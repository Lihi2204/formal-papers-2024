module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samapti Pratihar, K. C. Sivakumar, "Inverse
   $Z$-matrices with the bi-diagonal south-west structure", arXiv:2412.00003,
   https://arxiv.org/abs/2412.00003. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_00003/README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Data.EReal.Basic

import PaperLib.LinearAlgebra.Matrix.SmallGain
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Inverse $Z$-Matrices: Foundations, $L_s$ Classes, and $M$-Matrix Characterizations

This module formalizes the foundational definitions and $M$-matrix results from Section 1.1 of
Samapti Pratihar and K. C. Sivakumar, *Inverse $Z$-matrices with the bi-diagonal south-west
structure* (`arXiv:2412.00003`):

1. **Entrywise positivity, negativity, and matrix irreducibility**: `IsEntrywisePos`,
   `IsEntrywiseNeg`, the nonzero-entry digraph `nonzeroDigraph`, `IsStronglyConnectedMatrix`,
   equivalence with `Matrix.IsBlockIrreducible` on nonempty finite index types, and invariance of
   strong connectedness under matrix inversion (`isStronglyConnectedMatrix_inv_iff_of_isUnit`).
2. **Fiedler–Markham $L_s$ classification**: `maxPrincipalPerronRoot`, `maxPrincipalPerronRootReal`
   (with sentinel values `⊥` at order `0` and `⊤` above `Fintype.card ι`), monotonicity, additive
   diagonal-shift invariance (`maxPrincipalPerronRoot_add_smul_one`), and `InLClass` together with
   its exact `IsMMatrix` characterizations.
3. **Matrix classes**: `IsInverseZMatrix`, `IsInverseMMatrix`, `IsNMatrix`, `IsInverseNMatrix`,
   `IsN0Matrix`, `IsInverseN0Matrix`, and `IsF0Matrix`, including basic closure and `L_s`
   membership equivalences.
4. **Berman–Plemmons characterizations of $M$-matrices**: principal-minor characterization of
   `IsMMatrix`, `tfae_isNonsingularMMatrix` (`IsNonsingularMMatrix` iff positive principal minors
   iff invertible with nonnegative inverse), and `isNonsingularMMatrix_and_isStronglyConnected_iff`
   (irreducible nonsingular $M$-matrix iff invertible with strictly positive inverse).

## Main declarations

- `IsEntrywisePos`, `IsEntrywiseNeg`, `nonzeroDigraph`, `IsStronglyConnectedMatrix`,
  `isStronglyConnectedMatrix_iff_isBlockIrreducible`,
  `isStronglyConnectedMatrix_inv_iff_of_isUnit`
- `maxPrincipalPerronRoot`, `maxPrincipalPerronRootReal`, `InLClass`,
  `inLClass_card_iff_isMMatrix`, `inLClass_shift_iff`, `InLClass.perronRoot_bounds_of_eq`
- `IsInverseZMatrix`, `IsInverseMMatrix`, `IsNMatrix`, `IsInverseNMatrix`, `IsN0Matrix`,
  `IsInverseN0Matrix`, `IsF0Matrix`, `isN0Matrix_iff_inLClass`, `isF0Matrix_iff_inLClass`
- `isMMatrix_iff_forall_principalMinor_nonneg`, `tfae_isNonsingularMMatrix`,
  `isNonsingularMMatrix_iff_isUnit_and_inv_nonneg`, `isInverseMMatrix_iff_isUnit_and_Z_nonneg`,
  `isNonsingularMMatrix_and_isStronglyConnected_iff`

## Source correspondence

- `main.tex` (Section 1.1, lines 95–134):
  - Lines 99–103: `IsEntrywisePos`, `IsEntrywiseNeg`.
  - Lines 107–112: `nonzeroDigraph`, `IsStronglyConnectedMatrix`,
    `isStronglyConnectedMatrix_iff_isBlockIrreducible`.
  - Lines 113–117: `maxPrincipalPerronRoot`, `InLClass`, `IsInverseZMatrix`.
  - Lines 119–133: `IsInverseMMatrix`, `tfae_isNonsingularMMatrix`,
    `isNonsingularMMatrix_and_isStronglyConnected_iff`.
  - Lines 135–145: `IsNMatrix`, `IsInverseNMatrix`, `IsN0Matrix`, `IsInverseN0Matrix`,
    `IsF0Matrix`, `isStronglyConnectedMatrix_inv_iff_of_isUnit`.

## Formalization Notes

None in this foundational module (see `Papers/arxiv_2412_00003/ZSurveyNAndF0.lean` for the
missing nonsingularity assumption in Chen's $F_0$-matrix theorem).
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

open Matrix Filter
open scoped Topology

/-! ### 1. Entrywise Positivity, Negativity, and Strong Connectivity -/

section EntrywiseSigns

variable {m n R : Type*}

/-- A matrix `A : Matrix m n R` is entrywise strictly positive (`A > 0`) if `0 < A i j` for every
`i` and `j`. -/
def IsEntrywisePos [LT R] [Zero R] (A : Matrix m n R) : Prop :=
  ∀ i j, 0 < A i j

/-- Definitional expansion of `IsEntrywisePos`. -/
lemma isEntrywisePos_def [LT R] [Zero R] (A : Matrix m n R) :
    IsEntrywisePos A = ∀ i j, 0 < A i j := rfl

/-- Characterization of `IsEntrywisePos`. -/
@[simp, grind =]
theorem isEntrywisePos_iff [LT R] [Zero R] {A : Matrix m n R} :
    IsEntrywisePos A ↔ ∀ i j, 0 < A i j := Iff.rfl

/-- Extract the strict positivity `0 < A i j` from `IsEntrywisePos A`. -/
theorem IsEntrywisePos.apply [LT R] [Zero R] {A : Matrix m n R} (hA : IsEntrywisePos A)
    (i : m) (j : n) : 0 < A i j := hA i j

/-- Every entrywise strictly positive matrix is entrywise nonnegative. -/
theorem IsEntrywisePos.isEntrywiseNonneg [Preorder R] [Zero R] {A : Matrix m n R}
    (hA : IsEntrywisePos A) : A.IsEntrywiseNonneg :=
  fun i j ↦ (hA i j).le

/-- Transposition preserves entrywise strict positivity. -/
theorem IsEntrywisePos.transpose [LT R] [Zero R] {A : Matrix m n R} (hA : IsEntrywisePos A) :
    IsEntrywisePos Aᵀ := fun i j ↦ hA j i

/-- Entrywise strict positivity is invariant under transposition. -/
theorem isEntrywisePos_transpose_iff [LT R] [Zero R] {A : Matrix m n R} :
    IsEntrywisePos Aᵀ ↔ IsEntrywisePos A :=
  ⟨fun h i j ↦ h j i, IsEntrywisePos.transpose⟩

/-- Scaling an entrywise positive matrix by a strictly positive scalar preserves `IsEntrywisePos`.
-/
theorem IsEntrywisePos.smul [MulZeroClass R] [Preorder R] [PosMulStrictMono R]
    {A : Matrix m n R} (hA : IsEntrywisePos A) {c : R} (hc : 0 < c) :
    IsEntrywisePos (c • A) :=
  fun i j ↦ mul_pos hc (hA i j)

/-- A matrix `A : Matrix m n R` is entrywise strictly negative (`A < 0`) if `A i j < 0` for every
`i` and `j`. -/
def IsEntrywiseNeg [LT R] [Zero R] (A : Matrix m n R) : Prop :=
  ∀ i j, A i j < 0

/-- Definitional expansion of `IsEntrywiseNeg`. -/
lemma isEntrywiseNeg_def [LT R] [Zero R] (A : Matrix m n R) :
    IsEntrywiseNeg A = ∀ i j, A i j < 0 := rfl

/-- Characterization of `IsEntrywiseNeg`. -/
@[simp, grind =]
theorem isEntrywiseNeg_iff [LT R] [Zero R] {A : Matrix m n R} :
    IsEntrywiseNeg A ↔ ∀ i j, A i j < 0 := Iff.rfl

/-- Extract the strict negativity `A i j < 0` from `IsEntrywiseNeg A`. -/
theorem IsEntrywiseNeg.apply [LT R] [Zero R] {A : Matrix m n R} (hA : IsEntrywiseNeg A)
    (i : m) (j : n) : A i j < 0 := hA i j

/-- Every entrywise strictly negative matrix has entrywise nonnegative negation `-A`. -/
theorem IsEntrywiseNeg.neg_isEntrywiseNonneg [AddGroup R] [Preorder R] [AddLeftMono R]
    {A : Matrix m n R} (hA : IsEntrywiseNeg A) : (-A).IsEntrywiseNonneg :=
  fun i j ↦ neg_nonneg.mpr (hA i j).le

/-- A matrix is entrywise strictly negative iff its negation is entrywise strictly positive. -/
theorem isEntrywiseNeg_iff_neg_isEntrywisePos [AddGroup R] [Preorder R]
    [AddLeftStrictMono R] {A : Matrix m n R} :
    IsEntrywiseNeg A ↔ IsEntrywisePos (-A) := by
  simp only [IsEntrywiseNeg, IsEntrywisePos]
  constructor <;> intro h i j
  · exact neg_pos.mpr (h i j)
  · exact neg_pos.mp (h i j)

/-- Transposition preserves entrywise strict negativity. -/
theorem IsEntrywiseNeg.transpose [LT R] [Zero R] {A : Matrix m n R} (hA : IsEntrywiseNeg A) :
    IsEntrywiseNeg Aᵀ := fun i j ↦ hA j i

/-- Entrywise strict negativity is invariant under transposition. -/
theorem isEntrywiseNeg_transpose_iff [LT R] [Zero R] {A : Matrix m n R} :
    IsEntrywiseNeg Aᵀ ↔ IsEntrywiseNeg A :=
  ⟨fun h i j ↦ h j i, IsEntrywiseNeg.transpose⟩

end EntrywiseSigns

section StrongConnectivity

/-- The directed graph $\mathcal{D}(A)$ of a square matrix `A : Matrix ι ι R`, with an arc
`(i, j)` (including self-loops) whenever `A i j ≠ 0`. -/
def nonzeroDigraph {ι R : Type*} [Zero R] (A : Matrix ι ι R) : Digraph ι :=
  Digraph.ofArcSet {p | A p.1 p.2 ≠ 0}

/-- Definitional expansion of `nonzeroDigraph`. -/
lemma nonzeroDigraph_def {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    nonzeroDigraph A = Digraph.ofArcSet {p | A p.1 p.2 ≠ 0} := rfl

/-- Adjacency characterization for `nonzeroDigraph`. -/
@[simp, grind =]
theorem nonzeroDigraph_adj {ι R : Type*} [Zero R] (A : Matrix ι ι R) (i j : ι) :
    (nonzeroDigraph A).Adj i j ↔ A i j ≠ 0 := Iff.rfl

/-- A square matrix `A` is strongly connected (irreducible in the digraph sense) if its nonzero
digraph `nonzeroDigraph A` is strongly connected. -/
def IsStronglyConnectedMatrix {ι R : Type*} [Zero R] (A : Matrix ι ι R) : Prop :=
  (nonzeroDigraph A).IsStronglyConnected

/-- Definitional expansion of `IsStronglyConnectedMatrix`. -/
lemma isStronglyConnectedMatrix_def {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    IsStronglyConnectedMatrix A = (nonzeroDigraph A).IsStronglyConnected := rfl

/-- Characterization of `IsStronglyConnectedMatrix` via reflexive-transitive reachability in
`nonzeroDigraph A`. -/
@[grind =]
theorem isStronglyConnectedMatrix_iff {ι R : Type*} [Zero R] {A : Matrix ι ι R} :
    IsStronglyConnectedMatrix A ↔
      ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ A u v ≠ 0) i j := Iff.rfl

/-- Every entrywise strictly positive matrix has a strongly connected nonzero digraph. -/
theorem IsStronglyConnectedMatrix.of_isEntrywisePos {ι R : Type*} [Preorder R] [Zero R]
    {A : Matrix ι ι R} (hA : IsEntrywisePos A) : IsStronglyConnectedMatrix A :=
  fun i j ↦ Relation.ReflTransGen.single (hA i j).ne'

/-- Every entrywise strictly negative matrix has a strongly connected nonzero digraph. -/
theorem IsStronglyConnectedMatrix.of_isEntrywiseNeg {ι R : Type*} [Preorder R] [Zero R]
    {A : Matrix ι ι R} (hA : IsEntrywiseNeg A) : IsStronglyConnectedMatrix A :=
  fun i j ↦ Relation.ReflTransGen.single (hA i j).ne

/-- Strong connectedness of `nonzeroDigraph (-A)` agrees with that of `nonzeroDigraph A`. -/
@[simp]
theorem isStronglyConnectedMatrix_neg_iff {ι R : Type*} [AddGroup R] (A : Matrix ι ι R) :
    IsStronglyConnectedMatrix (-A) ↔ IsStronglyConnectedMatrix A := by
  simp [IsStronglyConnectedMatrix, nonzeroDigraph]

/-- Transposition preserves and reflects strong connectedness of `nonzeroDigraph A`. -/
@[simp]
theorem isStronglyConnectedMatrix_transpose_iff {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    IsStronglyConnectedMatrix Aᵀ ↔ IsStronglyConnectedMatrix A := by
  have hrev : nonzeroDigraph Aᵀ = (nonzeroDigraph A).reverse := by
    ext i j; simp
  rw [isStronglyConnectedMatrix_def, isStronglyConnectedMatrix_def, hrev]
  exact Digraph.isStronglyConnected_reverse_iff

/-- On a nonempty finite index type over a ring, strong connectedness of `nonzeroDigraph A` is
equivalent to `Matrix.IsBlockIrreducible A`. -/
theorem isStronglyConnectedMatrix_iff_isBlockIrreducible {ι R : Type*} [Fintype ι] [Nonempty ι]
    [Zero R] {A : Matrix ι ι R} :
    IsStronglyConnectedMatrix A ↔ A.IsBlockIrreducible := by
  classical
  constructor
  · intro hsc
    refine ⟨‹Nonempty ι›, ?_⟩
    rintro ⟨s, hs, hs_ne, hzero⟩
    have hcompl_ne : ((s : Set ι)ᶜ).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hEmp
      exact hs_ne (Finset.coe_eq_univ.mp hEmp)
    have hcompl_ne_univ : (s : Set ι)ᶜ ≠ Set.univ := by
      intro huniv
      obtain ⟨x, hx⟩ := hs
      have hx' : x ∈ (s : Set ι)ᶜ := huniv ▸ Set.mem_univ x
      exact hx' hx
    obtain ⟨i, hi, j, hj, hadj⟩ :=
      hsc.exists_adj_mem_notMem (S := (s : Set ι)ᶜ) hcompl_ne hcompl_ne_univ
    exact hadj (hzero i (by simpa using hi) j (by simpa using hj))
  · intro hirr
    refine fun i j ↦ ?_
    by_contra hij
    let S : Set ι := {k : ι | Relation.ReflTransGen (nonzeroDigraph A).Adj i k}
    let fs : Finset ι := Set.Finite.toFinset (Set.toFinite S)
    have hiS : i ∈ S := Relation.ReflTransGen.refl
    have hjS : j ∉ S := hij
    have hfs_ne : fs.Nonempty := ⟨i, (Set.Finite.mem_toFinset _).mpr hiS⟩
    have hfs_ne_univ : fs ≠ Finset.univ := fun huniv ↦ by
      have : j ∈ fs := huniv ▸ Finset.mem_univ j
      exact hjS ((Set.Finite.mem_toFinset _).mp this)
    have hfc_ne : fsᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
      exact hfs_ne_univ
    have hfc_ne_univ : fsᶜ ≠ Finset.univ := by
      intro huniv
      obtain ⟨x, hx⟩ := hfs_ne
      have hx' : x ∈ fsᶜ := huniv ▸ Finset.mem_univ x
      exact (Finset.mem_compl.mp hx') hx
    have hnot : ¬ (∀ u ∉ fsᶜ, ∀ v ∈ fsᶜ, A u v = 0) := by
      intro hcut
      exact hirr.not_isBlockReducible ⟨fsᶜ, hfc_ne, hfc_ne_univ, hcut⟩
    push Not at hnot
    obtain ⟨u, hu, v, hv, huv⟩ := hnot
    have huS : u ∈ S := (Set.Finite.mem_toFinset _).mp (by
      have : u ∈ fs := by simpa using hu
      exact this)
    have hvS : v ∉ S := fun h ↦ (Finset.mem_compl.mp hv) ((Set.Finite.mem_toFinset _).mpr h)
    exact hvS (Relation.ReflTransGen.tail huS huv)

private lemma isBlockReducible_inv_of_isBlockReducible {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {A : Matrix ι ι R} (hunit : IsUnit A) (hred : A.IsBlockReducible) :
    A⁻¹.IsBlockReducible := by
  obtain ⟨s, hs_ne, hs_ne_univ, hzero⟩ := hred
  refine ⟨s, hs_ne, hs_ne_univ, ?_⟩
  let e : {i : ι // i ∈ s} ⊕ {i : ι // i ∉ s} ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans (Equiv.Set.sumCompl (s : Set ι))
  let A' := A.submatrix e e
  let A₁₁ : Matrix {i : ι // i ∈ s} {i : ι // i ∈ s} R :=
    fun i j ↦ A i.1 j.1
  let A₁₂ : Matrix {i : ι // i ∈ s} {i : ι // i ∉ s} R :=
    fun i j ↦ A i.1 j.1
  let A₂₂ : Matrix {i : ι // i ∉ s} {i : ι // i ∉ s} R :=
    fun i j ↦ A i.1 j.1
  have hA' : A' = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hzero i.1 i.2 j.1 j.2
    · rfl
  have hunit' : IsUnit (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) := by
    rw [← hA']
    exact (Matrix.isUnit_submatrix_equiv e e).mpr hunit
  have hblocks := Matrix.isUnit_fromBlocks_zero₂₁.mp hunit'
  have hiff : IsUnit A₁₁ ↔ IsUnit A₂₂ := by simp [hblocks.1, hblocks.2]
  have hinv' : (A')⁻¹ =
      Matrix.fromBlocks A₁₁⁻¹ (-(A₁₁⁻¹ * A₁₂ * A₂₂⁻¹)) 0 A₂₂⁻¹ := by
    rw [hA']
    exact Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff A₁₁ A₁₂ A₂₂ hiff
  intro i hi j hj
  have hij : A⁻¹ i j = (A')⁻¹ (e.symm i) (e.symm j) := by
    have hsub : (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := Matrix.inv_submatrix_equiv A e e
    have h1 := congrArg (fun M : Matrix _ _ R ↦ M (e.symm i) (e.symm j)) hsub
    simp [A', Matrix.submatrix_apply]
  rw [hij, hinv']
  have hi' : e.symm i = Sum.inr ⟨i, hi⟩ := by
    apply e.injective
    simp [e]
    rfl
  have hj' : e.symm j = Sum.inl ⟨j, hj⟩ := by
    apply e.injective
    simp [e]
    rfl
  rw [hi', hj']
  rfl

/-- Over a commutative ring, a nonsingular finite square matrix has a strongly connected nonzero
digraph if and only if its inverse does. -/
theorem isStronglyConnectedMatrix_inv_iff_of_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {A : Matrix ι ι R} (hunit : IsUnit A) :
    IsStronglyConnectedMatrix A⁻¹ ↔ IsStronglyConnectedMatrix A := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [isStronglyConnectedMatrix_iff]
  rw [isStronglyConnectedMatrix_iff_isBlockIrreducible,
    isStronglyConnectedMatrix_iff_isBlockIrreducible]
  constructor
  · intro hirrInv
    refine ⟨‹Nonempty ι›, fun hred ↦ hirrInv.not_isBlockReducible ?_⟩
    exact isBlockReducible_inv_of_isBlockReducible hunit hred
  · intro hirr
    have hunitInv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hunit
    refine ⟨‹Nonempty ι›, fun hredInv ↦ hirr.not_isBlockReducible ?_⟩
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    have hinv2 := isBlockReducible_inv_of_isBlockReducible hunitInv hredInv
    rwa [Matrix.nonsing_inv_nonsing_inv A hdet] at hinv2

end StrongConnectivity

/-! ### 2. Fiedler–Markham $L_s$ Classification -/

section FiedlerMarkham

variable {ι : Type*} [Fintype ι]

/-- The maximum Perron root `ρ_r(B)` over all nonempty `r`-element principal submatrices of `B`
(`⊥` when `r = 0`, `⊤` when `r > Fintype.card ι`). -/
noncomputable def maxPrincipalPerronRoot (B : Matrix ι ι ℝ) (r : ℕ) : EReal :=
  if r = 0 then ⊥
  else if Fintype.card ι < r then ⊤
  else
    ⨆ (s : Finset ι) (_ : s.card = r),
      ((perronRoot (Matrix.submatrixClass B (s : Set ι)) : ℝ) : EReal)

/-- Definitional expansion of `maxPrincipalPerronRoot`. -/
lemma maxPrincipalPerronRoot_def (B : Matrix ι ι ℝ) (r : ℕ) :
    maxPrincipalPerronRoot B r =
      if r = 0 then ⊥
      else if Fintype.card ι < r then ⊤
      else
        ⨆ (s : Finset ι) (_ : s.card = r),
          ((perronRoot (Matrix.submatrixClass B (s : Set ι)) : ℝ) : EReal) := rfl

@[simp]
theorem maxPrincipalPerronRoot_zero (B : Matrix ι ι ℝ) :
    maxPrincipalPerronRoot B 0 = ⊥ := by
  simp [maxPrincipalPerronRoot]

/-- When `r > Fintype.card ι`, `maxPrincipalPerronRoot B r = ⊤`. -/
theorem maxPrincipalPerronRoot_eq_top_of_card_lt (B : Matrix ι ι ℝ) {r : ℕ}
    (hr : Fintype.card ι < r) : maxPrincipalPerronRoot B r = ⊤ := by
  have hr0 : r ≠ 0 := by omega
  simp [maxPrincipalPerronRoot, hr0, hr]

private lemma exists_finset_card_eq {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = r := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using hr)
  exact ⟨s, hs⟩

/-- Reindexing a square real matrix by an equivalence preserves its Perron root. -/
lemma perronRoot_reindex {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (e : κ₁ ≃ κ₂) (M : Matrix κ₂ κ₂ ℝ) :
    perronRoot (M.submatrix e e) = perronRoot M := by
  classical
  let _ : NormedRing (Matrix κ₁ κ₁ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix κ₂ κ₂ ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_def, perronRoot_def]
  have hmap : (M.submatrix e e).map Complex.ofReal =
      (M.map Complex.ofReal).submatrix e e := rfl
  have hre : (M.map Complex.ofReal).submatrix e e =
      Matrix.reindex e.symm e.symm (M.map Complex.ofReal) := rfl
  have hspec : spectrum ℂ ((M.submatrix e e).map Complex.ofReal) =
      spectrum ℂ (M.map Complex.ofReal) := by
    rw [hmap, hre]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (M.map Complex.ofReal)
  simp only [spectralRadius_eq_of_unital, hspec]

omit [Fintype ι] in
/-- For an entrywise nonnegative matrix `B`, principal-submatrix Perron roots are monotone with
respect to set inclusion. -/
lemma perronRoot_submatrixClass_mono {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    {s t : Finset ι} (hst : s ⊆ t) :
    perronRoot (Matrix.submatrixClass B (s : Set ι)) ≤
      perronRoot (Matrix.submatrixClass B (t : Set ι)) := by
  classical
  let Bs : Matrix (s : Set ι) (s : Set ι) ℝ := Matrix.submatrixClass B (s : Set ι)
  let Bt : Matrix (t : Set ι) (t : Set ι) ℝ := Matrix.submatrixClass B (t : Set ι)
  let U : Set (t : Set ι) := {y | y.1 ∈ s}
  let _ : Fintype U := Subtype.fintype (fun y : (t : Set ι) ↦ y.1 ∈ s)
  let e : (s : Set ι) ≃ U :=
    { toFun := fun x ↦ ⟨⟨x.1, hst x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : Bs = (Matrix.submatrixClass Bt U).submatrix e e := by
    ext x y; rfl
  have hre := perronRoot_reindex e (Matrix.submatrixClass Bt U)
  have hle := Matrix.perronRoot_submatrixClass_le (A := Bt) (fun a b ↦ hB.apply a.1 b.1) U
  calc perronRoot (Matrix.submatrixClass B (s : Set ι))
      = perronRoot Bs := rfl
    _ = perronRoot ((Matrix.submatrixClass Bt U).submatrix e e) := by rw [hsub]
    _ = perronRoot (Matrix.submatrixClass Bt U) := hre
    _ ≤ perronRoot Bt := hle

/-- Real-valued maximum Perron root over all `r`-element principal submatrices when `1 ≤ r ≤ #ι`
(returning `0` outside that range, though `maxPrincipalPerronRoot` uses `EReal` sentinels). -/
noncomputable def maxPrincipalPerronRootReal (B : Matrix ι ι ℝ) (r : ℕ) : ℝ :=
  ⨆ (s : {s : Finset ι // s.card = r}),
    perronRoot (Matrix.submatrixClass B (s.1 : Set ι))

/-- For `0 < r ≤ Fintype.card ι`, `maxPrincipalPerronRoot B r` is the coercion of
`maxPrincipalPerronRootReal B r` to `EReal`. -/
lemma maxPrincipalPerronRoot_eq_coe_of_pos_of_le (B : Matrix ι ι ℝ) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ Fintype.card ι) :
    maxPrincipalPerronRoot B r = (maxPrincipalPerronRootReal B r : EReal) := by
  have hne : r ≠ 0 := hr0.ne'
  have hnot : ¬ Fintype.card ι < r := not_lt.mpr hr
  rw [maxPrincipalPerronRoot_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq hr
  let _ : Nonempty {s : Finset ι // s.card = r} := ⟨⟨s₀, hs₀⟩⟩
  let f : {s : Finset ι // s.card = r} → ℝ :=
    fun s ↦ perronRoot (Matrix.submatrixClass B (s.1 : Set ι))
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  have hle : ∀ s : {s : Finset ι // s.card = r}, (f s : EReal) ≤ (⨆ s, f s : ℝ) := fun s ↦
    EReal.coe_le_coe_iff.mpr (le_ciSup hbdd s)
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s hs ↦ ?_
    exact hle ⟨s, hs⟩
  · obtain ⟨smax, hsmax⟩ := exists_eq_ciSup_of_finite (f := f)
    have hmax_le : (f smax : EReal) ≤
        ⨆ (s : Finset ι) (_ : s.card = r),
          ((perronRoot (Matrix.submatrixClass B (s : Set ι)) : ℝ) : EReal) :=
      le_iSup₂ (f := fun (s : Finset ι) (_ : s.card = r) ↦
        ((perronRoot (Matrix.submatrixClass B (s : Set ι)) : ℝ) : EReal)) smax.1 smax.2
    simpa [maxPrincipalPerronRootReal, f, hsmax] using hmax_le

/-- `maxPrincipalPerronRoot B (Fintype.card ι)` equals `perronRoot B` when `ι` is nonempty. -/
theorem maxPrincipalPerronRoot_card [Nonempty ι] (B : Matrix ι ι ℝ) :
    maxPrincipalPerronRoot B (Fintype.card ι) = (perronRoot B : EReal) := by
  rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B Fintype.card_pos le_rfl]
  congr 1
  let e : ((Finset.univ : Finset ι) : Set ι) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : Matrix.submatrixClass B ((Finset.univ : Finset ι) : Set ι) = B.submatrix e e := rfl
  have huniv : ∀ s : {s : Finset ι // s.card = Fintype.card ι}, s.1 = Finset.univ := fun s ↦
    Finset.eq_univ_of_card s.1 s.2
  let _ : Nonempty {s : Finset ι // s.card = Fintype.card ι} :=
    ⟨⟨Finset.univ, Finset.card_univ⟩⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun s ↦ ?_
    have hs1 : s.1 = Finset.univ := huniv s
    let e_s : (s.1 : Set ι) ≃ ι :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, hs1 ▸ Finset.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub_s : Matrix.submatrixClass B (s.1 : Set ι) = B.submatrix e_s e_s := rfl
    rw [hsub_s, perronRoot_reindex]
  · have hle := le_ciSup (f := fun s : {s : Finset ι // s.card = Fintype.card ι} ↦
        perronRoot (Matrix.submatrixClass B (s.1 : Set ι)))
      (Set.Finite.bddAbove (Set.finite_range _)) ⟨Finset.univ, Finset.card_univ⟩
    have heq' : perronRoot (Matrix.submatrixClass B ((Finset.univ : Finset ι) : Set ι)) =
        perronRoot B := by rw [heq, perronRoot_reindex]
    exact heq'.symm.trans_le hle

/-- Monotonicity of `maxPrincipalPerronRoot B r` in the order `r` for entrywise nonnegative `B`. -/
theorem maxPrincipalPerronRoot_mono {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg) :
    Monotone (maxPrincipalPerronRoot B) := by
  intro r₁ r₂ hr
  by_cases hr₁0 : r₁ = 0
  · subst hr₁0; simp
  by_cases hr₂card : Fintype.card ι < r₂
  · rw [maxPrincipalPerronRoot_eq_top_of_card_lt B hr₂card]; exact le_top
  have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero hr₁0
  have hr₂_le : r₂ ≤ Fintype.card ι := not_lt.mp hr₂card
  have hr₁_le : r₁ ≤ Fintype.card ι := hr.trans hr₂_le
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hr
  rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hr₁_pos hr₁_le,
    maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hr₂_pos hr₂_le, EReal.coe_le_coe_iff]
  obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq hr₁_le
  let _ : Nonempty {s : Finset ι // s.card = r₁} := ⟨⟨s₀, hs₀⟩⟩
  refine ciSup_le fun s ↦ ?_
  obtain ⟨t, hst, htc⟩ := Finset.exists_superset_card_eq (s.2.le.trans hr) hr₂_le
  refine (perronRoot_submatrixClass_mono hB hst).trans ?_
  exact le_ciSup (f := fun u : {u : Finset ι // u.card = r₂} ↦
      perronRoot (Matrix.submatrixClass B (u.1 : Set ι)))
    (Set.Finite.bddAbove (Set.finite_range _)) ⟨t, htc⟩

/-- For any entrywise nonnegative matrix `B` and `1 ≤ r ≤ Fintype.card ι`, if `t ≥ ρ_r(B)` then
every `r`-element principal submatrix of `B` has Perron root at most `t`. -/
theorem perronRoot_submatrixClass_le_of_coe_ge {B : Matrix ι ι ℝ} {r : ℕ} {t : ℝ}
    (hr0 : 0 < r) (hr : r ≤ Fintype.card ι) (ht : maxPrincipalPerronRoot B r ≤ (t : EReal))
    {s : Finset ι} (hs : s.card = r) :
    perronRoot (Matrix.submatrixClass B (s : Set ι)) ≤ t := by
  rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hr0 hr, EReal.coe_le_coe_iff] at ht
  let f : {u : Finset ι // u.card = r} → ℝ :=
    fun u ↦ perronRoot (Matrix.submatrixClass B (u.1 : Set ι))
  exact (le_ciSup (Set.Finite.bddAbove (Set.finite_range f))
    (⟨s, hs⟩ : {u : Finset ι // u.card = r})).trans ht

private lemma perronRoot_add_smul_one_real [Nonempty ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsEntrywiseNonneg) {d : ℝ} (hd : 0 ≤ d) :
    perronRoot (B + d • (1 : Matrix ι ι ℝ)) = perronRoot B + d := by
  obtain ⟨r, hr, hspec, v, _, hv0, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hB.apply
  have hr_eq : perronRoot B = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  have hBd : (B + d • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg :=
    hB.add (isEntrywiseNonneg_one.smul hd)
  obtain ⟨R, hR, hspecR, w, _, hw0, hBw⟩ := exists_mulVec_eq_smul_of_nonneg hBd.apply
  have hR_eq : perronRoot (B + d • (1 : Matrix ι ι ℝ)) = R := by
    rw [perronRoot_def, hspecR, ENNReal.toReal_ofReal hR]
  have le_pr : ∀ {M : Matrix ι ι ℝ} {u : ι → ℝ} {μ : ℝ}, u ≠ 0 → M *ᵥ u = μ • u →
      μ ≤ perronRoot M := by
    intro M u μ hu hMu
    classical
    have hz : (fun i ↦ (u i : ℂ)) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      exact fun h0 ↦ hi (by simpa using congrFun h0 i)
    have hMz : M.map Complex.ofReal *ᵥ (fun i ↦ (u i : ℂ)) = (μ : ℂ) • (fun i ↦ (u i : ℂ)) := by
      ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hMu i)
    have hmem : (μ : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz, hMz⟩
    have hle : (‖(μ : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le (μ : ℂ) hmem le_rfl
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot M, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle
    exact (le_abs_self μ).trans ((ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg M)).mp hle)
  have hle1 : r + d ≤ R := hR_eq ▸ le_pr hv0 (by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBv, add_smul])
  have hle2 : R - d ≤ r := hr_eq ▸ le_pr hw0 (by
    have h1 : (B + d • (1 : Matrix ι ι ℝ)) *ᵥ w = B *ᵥ w + d • w := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hBw] at h1
    ext i
    have h2 := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith)
  rw [hr_eq, hR_eq]; linarith

/-- Shifting an entrywise nonnegative matrix `B` by `d • 1` (`d ≥ 0`) shifts
`maxPrincipalPerronRoot B r` by `d` for `1 ≤ r ≤ Fintype.card ι`. -/
theorem maxPrincipalPerronRoot_add_smul_one [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsEntrywiseNonneg) {d : ℝ} (hd : 0 ≤ d) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ Fintype.card ι) :
    maxPrincipalPerronRoot (B + d • (1 : Matrix ι ι ℝ)) r =
      maxPrincipalPerronRoot B r + (d : EReal) := by
  rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le (B + d • 1) hr0 hr,
    maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hr0 hr, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  obtain ⟨s₀, hs₀⟩ := exists_finset_card_eq hr
  let _ : Nonempty {s : Finset ι // s.card = r} := ⟨⟨s₀, hs₀⟩⟩
  have hterm : ∀ s : Finset ι, s.card = r →
      perronRoot (Matrix.submatrixClass (B + d • (1 : Matrix ι ι ℝ)) (s : Set ι)) =
        perronRoot (Matrix.submatrixClass B (s : Set ι)) + d := fun s hs ↦ by
    have hne_s : s.Nonempty := Finset.card_pos.mp (hs ▸ hr0)
    have _ : Nonempty (s : Set ι) := hne_s.coe_sort
    let _ : DecidableEq (s : Set ι) := Subtype.instDecidableEq
    let Bs : Matrix (s : Set ι) (s : Set ι) ℝ := Matrix.submatrixClass B (s : Set ι)
    have hsub : Matrix.submatrixClass (B + d • (1 : Matrix ι ι ℝ)) (s : Set ι) =
        Bs + d • (1 : Matrix (s : Set ι) (s : Set ι) ℝ) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [Bs]
      · simp [Bs, hab, show (a : ι) ≠ b from fun h ↦ hab (Subtype.ext h)]
    have hBs : Bs.IsEntrywiseNonneg := fun a b ↦ hB.apply a.1 b.1
    rw [hsub]
    exact perronRoot_add_smul_one_real hBs hd
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun s ↦ ?_
    let f : {u : Finset ι // u.card = r} → ℝ :=
      fun u ↦ perronRoot (Matrix.submatrixClass B (u.1 : Set ι))
    have hle := le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) s
    change perronRoot (Matrix.submatrixClass B (s.1 : Set ι)) ≤
      maxPrincipalPerronRootReal B r at hle
    rw [hterm s.1 s.2]
    linarith
  · have hle : maxPrincipalPerronRootReal B r ≤
        maxPrincipalPerronRootReal (B + d • (1 : Matrix ι ι ℝ)) r - d := by
      refine ciSup_le fun s ↦ ?_
      let g : {u : Finset ι // u.card = r} → ℝ :=
        fun u ↦ perronRoot (Matrix.submatrixClass (B + d • (1 : Matrix ι ι ℝ)) (u.1 : Set ι))
      have hsle := le_ciSup (Set.Finite.bddAbove (Set.finite_range g)) s
      change perronRoot (Matrix.submatrixClass (B + d • (1 : Matrix ι ι ℝ)) (s.1 : Set ι)) ≤
        maxPrincipalPerronRootReal (B + d • (1 : Matrix ι ι ℝ)) r at hsle
      rw [hterm s.1 s.2] at hsle
      linarith
    linarith

/-- Fiedler–Markham class `L_s`: `A` belongs to `L_s` if it admits a representation `A = t • 1 - B`
with `B ≥ 0` and `ρ_s(B) ≤ t < ρ_{s+1}(B)` (in `EReal`, with `ρ_0(B) = ⊥` and `ρ_{n+1}(B) = ⊤`).
-/
def InLClass [DecidableEq ι] (s : ℕ) (A : Matrix ι ι ℝ) : Prop :=
  ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
    maxPrincipalPerronRoot B s ≤ (t : EReal) ∧ (t : EReal) < maxPrincipalPerronRoot B (s + 1) ∧
    A = t • (1 : Matrix ι ι ℝ) - B

/-- Definitional expansion of `InLClass`. -/
lemma inLClass_def [DecidableEq ι] (s : ℕ) (A : Matrix ι ι ℝ) :
    InLClass s A = ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B s ≤ (t : EReal) ∧ (t : EReal) < maxPrincipalPerronRoot B (s + 1) ∧
      A = t • (1 : Matrix ι ι ℝ) - B := rfl

/-- Characterization of `InLClass`. -/
@[simp, grind =]
theorem inLClass_iff [DecidableEq ι] (s : ℕ) (A : Matrix ι ι ℝ) :
    InLClass s A ↔ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B s ≤ (t : EReal) ∧ (t : EReal) < maxPrincipalPerronRoot B (s + 1) ∧
      A = t • (1 : Matrix ι ι ℝ) - B := Iff.rfl

/-- Every matrix in `L_s` is a Z-matrix. -/
theorem InLClass.isZMatrix [DecidableEq ι] {s : ℕ} {A : Matrix ι ι ℝ} (hA : InLClass s A) :
    A.IsZMatrix := by
  obtain ⟨t, B, hB, _, _, rfl⟩ := hA
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  change t * (1 : Matrix ι ι ℝ) i j - B i j ≤ 0
  rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonpos]
  exact hB.apply i j

/-- **Fiedler–Markham `L_n` = `M`-matrices**: on a nonempty finite index type of cardinality `n`,
`InLClass n A` holds if and only if `A.IsMMatrix`. -/
theorem inLClass_card_iff_isMMatrix [Nonempty ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    InLClass (Fintype.card ι) A ↔ A.IsMMatrix := by
  constructor
  · rintro ⟨t, B, hB, hle, _, rfl⟩
    rw [maxPrincipalPerronRoot_card, EReal.coe_le_coe_iff] at hle
    have ht0 : 0 ≤ t := (perronRoot_nonneg B).trans hle
    exact ⟨t, B, ht0, hB, hle, rfl⟩
  · rintro ⟨α, N, _, hN, hρ, rfl⟩
    refine ⟨α, N, hN, ?_, ?_, rfl⟩
    · rwa [maxPrincipalPerronRoot_card, EReal.coe_le_coe_iff]
    · rw [maxPrincipalPerronRoot_eq_top_of_card_lt N (Nat.lt_succ_self _)]
      exact EReal.coe_lt_top α

private lemma ereal_coe_add_lt_add_coe {a b : EReal} {d : ℝ} (h : a < b) :
    a + (d : EReal) < b + (d : EReal) := by
  induction a with
  | bot =>
    have h1 : (⊥ : EReal) + (d : EReal) = ⊥ := EReal.bot_add _
    rw [h1]
    induction b with
    | bot => exact absurd h not_lt_bot
    | coe y => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
    | top => rw [EReal.top_add_coe]; exact bot_lt_top
  | coe x =>
    induction b with
    | bot => exact absurd h not_lt_bot
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      rw [EReal.coe_lt_coe_iff] at h
      linarith
    | top =>
      rw [← EReal.coe_add, EReal.top_add_coe]
      exact EReal.coe_lt_top (x + d)
  | top => exact absurd h not_top_lt

/-- For any Z-matrix `A`, `InLClass s A` is equivalent to admitting a representation `A = t • 1 - B`
with `t ≥ 0` and `B ≥ 0` satisfying `ρ_s(B) ≤ t < ρ_{s+1}(B)`. -/
theorem inLClass_shift_iff [DecidableEq ι] {s : ℕ} {A : Matrix ι ι ℝ}
    (hs : s ≤ Fintype.card ι) :
    InLClass s A ↔
      ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧ 0 ≤ t ∧
        maxPrincipalPerronRoot B s ≤ (t : EReal) ∧
        (t : EReal) < maxPrincipalPerronRoot B (s + 1) ∧
        A = t • (1 : Matrix ι ι ℝ) - B := by
  constructor
  · rintro ⟨t, B, hB, hle, hlt, rfl⟩
    rcases le_or_gt 0 t with ht0 | ht_neg
    · exact ⟨t, B, hB, ht0, hle, hlt, rfl⟩
    · let d : ℝ := -t
      have hd : 0 ≤ d := (neg_pos.mpr ht_neg).le
      let B' : Matrix ι ι ℝ := B + d • (1 : Matrix ι ι ℝ)
      have hB' : B'.IsEntrywiseNonneg := hB.add (isEntrywiseNonneg_one.smul hd)
      have hEq : t • (1 : Matrix ι ι ℝ) - B = (0 : ℝ) • (1 : Matrix ι ι ℝ) - B' := by
        ext i j; simp [B', d]; ring
      refine ⟨0, B', hB', le_rfl, ?_, ?_, hEq⟩
      · rcases Nat.eq_zero_or_pos s with rfl | hs0
        · simp
        · rw [maxPrincipalPerronRoot_add_smul_one hB hd hs0 hs]
          rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hs0 hs, EReal.coe_le_coe_iff] at hle
          rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hs0 hs, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          linarith
      · by_cases hsc : s + 1 ≤ Fintype.card ι
        · rw [maxPrincipalPerronRoot_add_smul_one hB hd (Nat.succ_pos _) hsc]
          have hadd := ereal_coe_add_lt_add_coe hlt (d := d)
          have htd : (t : EReal) + (d : EReal) = 0 := by
            rw [← EReal.coe_add]; simp [d]
          rwa [htd] at hadd
        · rw [maxPrincipalPerronRoot_eq_top_of_card_lt B' (Nat.lt_of_not_ge hsc)]
          exact EReal.coe_lt_top 0
  · rintro ⟨t, B, hB, _, hle, hlt, rfl⟩
    exact ⟨t, B, hB, hle, hlt, rfl⟩

/-- When `InLClass s A` holds with `s ≤ Fintype.card ι`, *every* Z-matrix representation
`A = t • 1 - B` with `B ≥ 0` satisfies `ρ_s(B) ≤ t < ρ_{s+1}(B)`. -/
theorem InLClass.perronRoot_bounds_of_eq [DecidableEq ι] {s : ℕ} {A : Matrix ι ι ℝ}
    (hA : InLClass s A) (hs : s ≤ Fintype.card ι) {t : ℝ} {B : Matrix ι ι ℝ}
    (hB : B.IsEntrywiseNonneg) (hEq : A = t • (1 : Matrix ι ι ℝ) - B) :
    maxPrincipalPerronRoot B s ≤ (t : EReal) ∧ (t : EReal) < maxPrincipalPerronRoot B (s + 1) := by
  obtain ⟨t₀, B₀, hB₀, hle₀, hlt₀, hEq₀⟩ := hA
  have hsub : t • (1 : Matrix ι ι ℝ) - B = t₀ • (1 : Matrix ι ι ℝ) - B₀ := hEq.symm.trans hEq₀
  rcases le_or_gt t₀ t with hle | hlt
  · let d : ℝ := t - t₀
    have hd : 0 ≤ d := sub_nonneg.mpr hle
    have hBeq : B = B₀ + d • (1 : Matrix ι ι ℝ) := by
      ext i j
      have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsub
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, d]
      linarith
    rw [hBeq]
    constructor
    · rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp
      · rw [maxPrincipalPerronRoot_add_smul_one hB₀ hd hs0 hs,
          maxPrincipalPerronRoot_eq_coe_of_pos_of_le B₀ hs0 hs, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B₀ hs0 hs, EReal.coe_le_coe_iff] at hle₀
        linarith
    · by_cases hsc : s + 1 ≤ Fintype.card ι
      · rw [maxPrincipalPerronRoot_add_smul_one hB₀ hd (Nat.succ_pos _) hsc]
        have hadd := ereal_coe_add_lt_add_coe hlt₀ (d := d)
        have htd : (t₀ : EReal) + (d : EReal) = (t : EReal) := by
          rw [← EReal.coe_add]; simp [d]
        rwa [htd] at hadd
      · rw [maxPrincipalPerronRoot_eq_top_of_card_lt _ (Nat.lt_of_not_ge hsc)]
        exact EReal.coe_lt_top t
  · let d : ℝ := t₀ - t
    have hd : 0 < d := sub_pos.mpr hlt
    have hBeq : B₀ = B + d • (1 : Matrix ι ι ℝ) := by
      ext i j
      have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsub
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, d]
      linarith
    rw [hBeq] at hle₀ hlt₀
    constructor
    · rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp
      · rw [maxPrincipalPerronRoot_add_smul_one hB hd.le hs0 hs,
          maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hs0 hs, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hle₀
        rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hs0 hs, EReal.coe_le_coe_iff]
        linarith
    · by_cases hsc : s + 1 ≤ Fintype.card ι
      · rw [maxPrincipalPerronRoot_add_smul_one hB hd.le (Nat.succ_pos _) hsc,
          maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (Nat.succ_pos _) hsc,
          ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt₀
        rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (Nat.succ_pos _) hsc, EReal.coe_lt_coe_iff]
        linarith
      · rw [maxPrincipalPerronRoot_eq_top_of_card_lt B (Nat.lt_of_not_ge hsc)]
        exact EReal.coe_lt_top t

end FiedlerMarkham

/-! ### 3. Definitions of Inverse-$Z$, $N$-, $N_0$-, and $F_0$-Matrices -/

section MatrixClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix `A : Matrix ι ι ℝ` is an **inverse Z-matrix** if it is nonsingular and `A⁻¹`
is a Z-matrix. -/
def IsInverseZMatrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ A⁻¹.IsZMatrix

/-- Definitional expansion of `IsInverseZMatrix`. -/
lemma isInverseZMatrix_def (A : Matrix ι ι ℝ) :
    IsInverseZMatrix A = (IsUnit A ∧ A⁻¹.IsZMatrix) := rfl

/-- Characterization of `IsInverseZMatrix`. -/
@[simp, grind =]
theorem isInverseZMatrix_iff {A : Matrix ι ι ℝ} :
    IsInverseZMatrix A ↔ IsUnit A ∧ A⁻¹.IsZMatrix := Iff.rfl

/-- A square matrix `A : Matrix ι ι ℝ` is an **inverse M-matrix** if it is nonsingular and `A⁻¹`
is an M-matrix (equivalently, a nonsingular M-matrix). -/
def IsInverseMMatrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ A⁻¹.IsMMatrix

/-- Definitional expansion of `IsInverseMMatrix`. -/
lemma isInverseMMatrix_def (A : Matrix ι ι ℝ) :
    IsInverseMMatrix A = (IsUnit A ∧ A⁻¹.IsMMatrix) := rfl

/-- Characterization of `IsInverseMMatrix`. -/
@[simp, grind =]
theorem isInverseMMatrix_iff {A : Matrix ι ι ℝ} :
    IsInverseMMatrix A ↔ IsUnit A ∧ A⁻¹.IsMMatrix := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` (with `2 ≤ Fintype.card ι`) is an **$N$-matrix** if
`A = t • 1 - B` for some `B ≥ 0` and `t` with `ρ_{n-1}(B) < t < ρ(B)` (equivalently,
`maxPrincipalPerronRoot B (Fintype.card ι - 1) < t < perronRoot B`). -/
def IsNMatrix (A : Matrix ι ι ℝ) : Prop :=
  2 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
    maxPrincipalPerronRoot B (Fintype.card ι - 1) < (t : EReal) ∧
    (t : EReal) < (perronRoot B : EReal) ∧ A = t • (1 : Matrix ι ι ℝ) - B

/-- Definitional expansion of `IsNMatrix`. -/
lemma isNMatrix_def (A : Matrix ι ι ℝ) :
    IsNMatrix A = (2 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B (Fintype.card ι - 1) < (t : EReal) ∧
      (t : EReal) < (perronRoot B : EReal) ∧ A = t • (1 : Matrix ι ι ℝ) - B) := rfl

/-- Characterization of `IsNMatrix`. -/
@[simp, grind =]
theorem isNMatrix_iff {A : Matrix ι ι ℝ} :
    IsNMatrix A ↔ 2 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B (Fintype.card ι - 1) < (t : EReal) ∧
      (t : EReal) < (perronRoot B : EReal) ∧ A = t • (1 : Matrix ι ι ℝ) - B := Iff.rfl

/-- A square matrix `A` is an **inverse $N$-matrix** if it is nonsingular and `A⁻¹` is an
$N$-matrix. -/
def IsInverseNMatrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ IsNMatrix A⁻¹

/-- Definitional expansion of `IsInverseNMatrix`. -/
lemma isInverseNMatrix_def (A : Matrix ι ι ℝ) :
    IsInverseNMatrix A = (IsUnit A ∧ IsNMatrix A⁻¹) := rfl

/-- Characterization of `IsInverseNMatrix`. -/
@[simp, grind =]
theorem isInverseNMatrix_iff {A : Matrix ι ι ℝ} :
    IsInverseNMatrix A ↔ IsUnit A ∧ IsNMatrix A⁻¹ := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` (with `2 ≤ Fintype.card ι`) is an **$N_0$-matrix** if
`A = t • 1 - B` for some `B ≥ 0` and `t` with `ρ_{n-1}(B) ≤ t < ρ(B)` (i.e., `InLClass (n - 1) A`
when `2 ≤ n`). -/
def IsN0Matrix (A : Matrix ι ι ℝ) : Prop :=
  2 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
    maxPrincipalPerronRoot B (Fintype.card ι - 1) ≤ (t : EReal) ∧
    (t : EReal) < (perronRoot B : EReal) ∧ A = t • (1 : Matrix ι ι ℝ) - B

/-- Definitional expansion of `IsN0Matrix`. -/
lemma isN0Matrix_def (A : Matrix ι ι ℝ) :
    IsN0Matrix A = (2 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B (Fintype.card ι - 1) ≤ (t : EReal) ∧
      (t : EReal) < (perronRoot B : EReal) ∧ A = t • (1 : Matrix ι ι ℝ) - B) := rfl

/-- Characterization of `IsN0Matrix`. -/
@[simp, grind =]
theorem isN0Matrix_iff {A : Matrix ι ι ℝ} :
    IsN0Matrix A ↔ 2 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B (Fintype.card ι - 1) ≤ (t : EReal) ∧
      (t : EReal) < (perronRoot B : EReal) ∧ A = t • (1 : Matrix ι ι ℝ) - B := Iff.rfl

/-- A square matrix `A` is an **inverse $N_0$-matrix** if it is nonsingular and `A⁻¹` is an
$N_0$-matrix. -/
def IsInverseN0Matrix (A : Matrix ι ι ℝ) : Prop :=
  IsUnit A ∧ IsN0Matrix A⁻¹

/-- Definitional expansion of `IsInverseN0Matrix`. -/
lemma isInverseN0Matrix_def (A : Matrix ι ι ℝ) :
    IsInverseN0Matrix A = (IsUnit A ∧ IsN0Matrix A⁻¹) := rfl

/-- Characterization of `IsInverseN0Matrix`. -/
@[simp, grind =]
theorem isInverseN0Matrix_iff {A : Matrix ι ι ℝ} :
    IsInverseN0Matrix A ↔ IsUnit A ∧ IsN0Matrix A⁻¹ := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` (with `3 ≤ Fintype.card ι`) is an **$F_0$-matrix** if
`A = t • 1 - B` for some `B ≥ 0` and `t` with `ρ_{n-2}(B) ≤ t < ρ_{n-1}(B)`. -/
def IsF0Matrix (A : Matrix ι ι ℝ) : Prop :=
  3 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
    maxPrincipalPerronRoot B (Fintype.card ι - 2) ≤ (t : EReal) ∧
    (t : EReal) < maxPrincipalPerronRoot B (Fintype.card ι - 1) ∧
    A = t • (1 : Matrix ι ι ℝ) - B

/-- Definitional expansion of `IsF0Matrix`. -/
lemma isF0Matrix_def (A : Matrix ι ι ℝ) :
    IsF0Matrix A = (3 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B (Fintype.card ι - 2) ≤ (t : EReal) ∧
      (t : EReal) < maxPrincipalPerronRoot B (Fintype.card ι - 1) ∧
      A = t • (1 : Matrix ι ι ℝ) - B) := rfl

/-- Characterization of `IsF0Matrix`. -/
@[simp, grind =]
theorem isF0Matrix_iff {A : Matrix ι ι ℝ} :
    IsF0Matrix A ↔ 3 ≤ Fintype.card ι ∧ ∃ (t : ℝ) (B : Matrix ι ι ℝ), B.IsEntrywiseNonneg ∧
      maxPrincipalPerronRoot B (Fintype.card ι - 2) ≤ (t : EReal) ∧
      (t : EReal) < maxPrincipalPerronRoot B (Fintype.card ι - 1) ∧
      A = t • (1 : Matrix ι ι ℝ) - B := Iff.rfl

/-- For `2 ≤ Fintype.card ι`, `IsN0Matrix A` is equivalent to `InLClass (Fintype.card ι - 1) A`. -/
theorem isN0Matrix_iff_inLClass {A : Matrix ι ι ℝ} :
    IsN0Matrix A ↔ 2 ≤ Fintype.card ι ∧ InLClass (Fintype.card ι - 1) A := by
  constructor
  · rintro ⟨hn, t, B, hB, hle, hlt, rfl⟩
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hsucc : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
    refine ⟨hn, t, B, hB, hle, ?_, rfl⟩
    rwa [hsucc, maxPrincipalPerronRoot_card]
  · rintro ⟨hn, t, B, hB, hle, hlt, rfl⟩
    have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hsucc : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
    rw [hsucc, maxPrincipalPerronRoot_card] at hlt
    exact ⟨hn, t, B, hB, hle, hlt, rfl⟩

/-- For `3 ≤ Fintype.card ι`, `IsF0Matrix A` is equivalent to `InLClass (Fintype.card ι - 2) A`. -/
theorem isF0Matrix_iff_inLClass {A : Matrix ι ι ℝ} :
    IsF0Matrix A ↔ 3 ≤ Fintype.card ι ∧ InLClass (Fintype.card ι - 2) A := by
  constructor
  · rintro ⟨hn, t, B, hB, hle, hlt, rfl⟩
    have hsucc : Fintype.card ι - 2 + 1 = Fintype.card ι - 1 := by omega
    refine ⟨hn, t, B, hB, hle, ?_, rfl⟩
    rwa [hsucc]
  · rintro ⟨hn, t, B, hB, hle, hlt, rfl⟩
    have hsucc : Fintype.card ι - 2 + 1 = Fintype.card ι - 1 := by omega
    rw [hsucc] at hlt
    exact ⟨hn, t, B, hB, hle, hlt, rfl⟩

/-- Every $N$-matrix is an $N_0$-matrix. -/
theorem IsNMatrix.isN0Matrix {A : Matrix ι ι ℝ} (hA : IsNMatrix A) : IsN0Matrix A :=
  let ⟨hn, t, B, hB, hlt, hper, hEq⟩ := hA
  ⟨hn, t, B, hB, hlt.le, hper, hEq⟩

/-- Every $N_0$-matrix is a Z-matrix. -/
theorem IsN0Matrix.isZMatrix {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) : A.IsZMatrix :=
  (isN0Matrix_iff_inLClass.mp hA).2.isZMatrix

/-- Every $N$-matrix is a Z-matrix. -/
theorem IsNMatrix.isZMatrix {A : Matrix ι ι ℝ} (hA : IsNMatrix A) : A.IsZMatrix :=
  hA.isN0Matrix.isZMatrix

/-- Every $F_0$-matrix is a Z-matrix. -/
theorem IsF0Matrix.isZMatrix {A : Matrix ι ι ℝ} (hA : IsF0Matrix A) : A.IsZMatrix :=
  (isF0Matrix_iff_inLClass.mp hA).2.isZMatrix

/-- Every inverse M-matrix is an inverse Z-matrix. -/
theorem IsInverseMMatrix.isInverseZMatrix {A : Matrix ι ι ℝ} (hA : IsInverseMMatrix A) :
    IsInverseZMatrix A := ⟨hA.1, hA.2.isZMatrix⟩

/-- Every inverse $N$-matrix is an inverse $N_0$-matrix. -/
theorem IsInverseNMatrix.isInverseN0Matrix {A : Matrix ι ι ℝ} (hA : IsInverseNMatrix A) :
    IsInverseN0Matrix A := ⟨hA.1, hA.2.isN0Matrix⟩

/-- Every inverse $N_0$-matrix is an inverse Z-matrix. -/
theorem IsInverseN0Matrix.isInverseZMatrix {A : Matrix ι ι ℝ} (hA : IsInverseN0Matrix A) :
    IsInverseZMatrix A := ⟨hA.1, hA.2.isZMatrix⟩

/-- Every inverse $N$-matrix is an inverse Z-matrix. -/
theorem IsInverseNMatrix.isInverseZMatrix {A : Matrix ι ι ℝ} (hA : IsInverseNMatrix A) :
    IsInverseZMatrix A := hA.isInverseN0Matrix.isInverseZMatrix

end MatrixClasses

/-! ### 4. Berman–Plemmons Characterizations of $M$-Matrices -/

section BermanPlemmons

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma isZMatrix_smul_one (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  change c * (1 : Matrix ι ι ℝ) i j ≤ 0
  rw [Matrix.one_apply_ne hij, mul_zero]

/-- A real Z-matrix is an $M$-matrix if and only if all of its principal minors are nonnegative. -/
theorem isMMatrix_iff_forall_principalMinor_nonneg {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔ A.IsZMatrix ∧ ∀ s : Finset ι, 0 ≤ A.principalMinor s := by
  constructor
  · intro hA
    exact ⟨hA.isZMatrix, fun s ↦ hA.principalMinor_nonneg s⟩
  · rintro ⟨hZ, hmin⟩
    rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hZ, fun ε hε ↦ ?_⟩
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    refine ⟨hZ.add (isZMatrix_smul_one ε), ?_⟩
    rw [isPMatrix_iff]
    intro s _
    let As : Matrix (s : Set ι) (s : Set ι) ℝ := Matrix.submatrixClass A (s : Set ι)
    have hdiag : (A + ε • (1 : Matrix ι ι ℝ)).submatrix (Subtype.val : s → ι)
          (Subtype.val : s → ι) =
        As + Matrix.diagonal (fun _ : (s : Set ι) ↦ ε) := by
      ext r c; by_cases hrc : r = c
      · subst hrc; simp [As]
      · simp [As, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
    rw [Matrix.principalMinor_def]
    change 0 < ((A + ε • (1 : Matrix ι ι ℝ)).submatrix
      (Subtype.val : s → ι) (Subtype.val : s → ι)).det
    rw [hdiag, det_add_diagonal]
    have hnonneg : ∀ t : Finset (s : Set ι),
        0 ≤ (∏ _i ∈ t, ε) * As.principalMinor tᶜ := fun t ↦ by
      have hprod : 0 ≤ ∏ _i ∈ t, ε := Finset.prod_nonneg fun _ _ ↦ hε.le
      let emb : ↥(s : Set ι) ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      have hminor : As.principalMinor tᶜ = A.principalMinor (tᶜ.map emb) := by
        rw [← Matrix.principalMinor_submatrix A emb tᶜ]
        rfl
      rw [hminor]
      exact mul_nonneg hprod (hmin _)
    have hpos : 0 < (∏ _i ∈ (Finset.univ : Finset (s : Set ι)), ε) *
        As.principalMinor (Finset.univᶜ) := by
      rw [Finset.compl_univ, principalMinor_empty, mul_one, Finset.prod_const]
      exact pow_pos hε _
    exact Finset.sum_pos' (fun t _ ↦ hnonneg t) ⟨Finset.univ, Finset.mem_univ _, hpos⟩

/-- Any real Z-matrix admits a strictly positive shift `α` such that `A i i < α` for all `i` and
`α • 1 - A` is entrywise nonnegative. -/
lemma exists_shift_nonneg_of_isZMatrix {κ : Type*} [Finite κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix κ κ ℝ) - A).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite κ
  let α : ℝ := 1 + ∑ i : κ, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : κ, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : κ, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : κ, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, ?_⟩
  rw [isEntrywiseNonneg_iff]; intro i j
  change 0 ≤ α * (1 : Matrix κ κ ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij

/-- **Berman–Plemmons characterization of nonsingular $M$-matrices**: for a real Z-matrix `A`, the
following three statements are equivalent:
1. `A.IsNonsingularMMatrix`;
2. every nonempty principal minor of `A` is strictly positive;
3. `IsUnit A` and `A⁻¹.IsEntrywiseNonneg`. -/
theorem tfae_isNonsingularMMatrix {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE
      [ A.IsNonsingularMMatrix,
        ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s,
        IsUnit A ∧ A⁻¹.IsEntrywiseNonneg ] := by
  have h12 : A.IsNonsingularMMatrix ↔
      ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s := by
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix, isPMatrix_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hZ, h⟩⟩
  have h13 : A.IsNonsingularMMatrix → IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
    intro hM
    obtain ⟨α, N, _, hN, hρ, rfl⟩ := hM
    exact ⟨isUnit_smul_one_sub_of_perronRoot_lt hρ,
      inv_smul_one_sub_isEntrywiseNonneg_of_perronRoot_lt hN hρ⟩
  have h31 : IsUnit A ∧ A⁻¹.IsEntrywiseNonneg → A.IsNonsingularMMatrix := by
    rintro ⟨hunit, hinv⟩
    rcases isEmpty_or_nonempty ι with _ | _
    · rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
      exact ⟨hZ, fun s hs ↦ by obtain ⟨x, _⟩ := hs; exact isEmptyElim x⟩
    · obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
      let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
      have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
      have hunit' : IsUnit (α • (1 : Matrix ι ι ℝ) - N) := hAN ▸ hunit
      have hinv' : (α • (1 : Matrix ι ι ℝ) - N)⁻¹.IsEntrywiseNonneg := hAN ▸ hinv
      have hT := tfae_perronRoot_lt hN hα_pos
      have h32 : (IsUnit (α • (1 : Matrix ι ι ℝ) - N) ∧
          (α • (1 : Matrix ι ι ℝ) - N)⁻¹.IsEntrywiseNonneg) ↔
          (α • (1 : Matrix ι ι ℝ) - N).IsNonsingularMMatrix := hT.out 3 2
      have hM : (α • (1 : Matrix ι ι ℝ) - N).IsNonsingularMMatrix := h32.mp ⟨hunit', hinv'⟩
      rwa [← hAN] at hM
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

/-- For any Z-matrix `A`, `A.IsNonsingularMMatrix` holds iff `IsUnit A` and `A⁻¹` is entrywise
nonnegative. -/
theorem isNonsingularMMatrix_iff_isUnit_and_inv_nonneg {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  (tfae_isNonsingularMMatrix hZ).out 1 3

/-- For a Z-matrix `A` with `IsUnit A`, `A.IsMMatrix` is equivalent to `A.IsNonsingularMMatrix`. -/
theorem isMMatrix_iff_isNonsingularMMatrix_of_isUnit {A : Matrix ι ι ℝ} (hunit : IsUnit A) :
    A.IsMMatrix ↔ A.IsNonsingularMMatrix := by
  constructor
  · intro hM
    rcases isEmpty_or_nonempty ι with _ | _
    · rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
      exact ⟨hM.isZMatrix, fun s hs ↦ by obtain ⟨x, _⟩ := hs; exact isEmptyElim x⟩
    · obtain ⟨α, N, hα, hN, hρ, rfl⟩ := hM
      refine ⟨α, N, hα, hN, lt_of_le_of_ne hρ ?_, rfl⟩
      intro hEq
      have hdet0 : (α • (1 : Matrix ι ι ℝ) - N).det = 0 := by
        obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ := exists_mulVec_eq_smul_of_nonneg hN.apply
        have hr_eq : r = α := by
          have : perronRoot N = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
          linarith
        have hzero : (α • (1 : Matrix ι ι ℝ) - N) *ᵥ v = 0 := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, hr_eq, sub_self]
        exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hzero⟩
      have hdet_unit : IsUnit (α • (1 : Matrix ι ι ℝ) - N).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hunit
      exact hdet_unit.ne_zero hdet0
  · exact IsNonsingularMMatrix.isMMatrix

/-- A real matrix `A` is an inverse $M$-matrix iff `IsUnit A`, `A⁻¹` is a Z-matrix, and `A` is
entrywise nonnegative. -/
theorem isInverseMMatrix_iff_isUnit_and_Z_nonneg {A : Matrix ι ι ℝ} :
    IsInverseMMatrix A ↔ IsUnit A ∧ A⁻¹.IsZMatrix ∧ A.IsEntrywiseNonneg := by
  constructor
  · rintro ⟨hunit, hM⟩
    have hunitInv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hunit
    have hns : A⁻¹.IsNonsingularMMatrix :=
      (isMMatrix_iff_isNonsingularMMatrix_of_isUnit hunitInv).mp hM
    have hinv2 := (isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hM.isZMatrix).mp hns
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    rw [Matrix.nonsing_inv_nonsing_inv A hdet] at hinv2
    exact ⟨hunit, hM.isZMatrix, hinv2.2⟩
  · rintro ⟨hunit, hZ, hnn⟩
    have hunitInv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hunit
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
    have hinv2 : (A⁻¹)⁻¹.IsEntrywiseNonneg := by
      rwa [Matrix.nonsing_inv_nonsing_inv A hdet]
    have hns := (isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hZ).mpr ⟨hunitInv, hinv2⟩
    exact ⟨hunit, hns.isMMatrix⟩

/-- **Berman–Plemmons irreducible M-matrix theorem**: for a real Z-matrix `A`, `A` is a nonsingular
M-matrix whose digraph is strongly connected if and only if `IsUnit A` and `IsEntrywisePos A⁻¹`.
-/
theorem isNonsingularMMatrix_and_isStronglyConnected_iff {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    (A.IsNonsingularMMatrix ∧ IsStronglyConnectedMatrix A) ↔
      IsUnit A ∧ IsEntrywisePos A⁻¹ := by
  constructor
  · rintro ⟨hM, hsc⟩
    have hunit := hM.isUnit
    have hnn := (isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hZ).mp hM
    refine ⟨hunit, fun i j ↦ ?_⟩
    have hdiag_pos : ∀ k : ι, 0 < A⁻¹ k k := fun k ↦ by
      have hk := hnn.2.apply k k
      refine lt_of_le_of_ne hk ?_
      intro h0
      have hsum : ∑ l : ι, A⁻¹ k l * A l k = 1 := by
        have hmul := congrArg (fun M : Matrix ι ι ℝ ↦ M k k)
          (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit))
        simpa [Matrix.mul_apply] using hmul
      have hle0 : ∑ l : ι, A⁻¹ k l * A l k ≤ 0 := Finset.sum_nonpos fun l _ ↦ by
        by_cases hlk : l = k
        · subst hlk; rw [← h0, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (hnn.2.apply k l) (hZ.offDiag_nonpos hlk)
      linarith
    have hstep : ∀ u v : ι, (nonzeroDigraph A).Adj u v → 0 < A⁻¹ i u → 0 < A⁻¹ i v := by
      intro u v huv hiu
      by_cases huv_eq : u = v
      · subst huv_eq; exact hiu
      · have huv_neg : A u v < 0 := lt_of_le_of_ne (hZ.offDiag_nonpos huv_eq) huv
        have hdot : ∑ k : ι, A⁻¹ i k * A k v = (if i = v then (1 : ℝ) else 0) := by
          have hmul := congrArg (fun M : Matrix ι ι ℝ ↦ M i v)
            (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit))
          simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
        by_contra hiv_le
        have hiv0 : A⁻¹ i v = 0 := le_antisymm (not_lt.mp hiv_le) (hnn.2.apply i v)
        have hne_iv : i ≠ v := fun heq ↦ by
          rw [heq] at hiv0
          exact (hdiag_pos v).ne' hiv0
        simp only [hne_iv, ↓reduceIte] at hdot
        have hterm_u : A⁻¹ i u * A u v < 0 := mul_neg_of_pos_of_neg hiu huv_neg
        have hrest_nonpos : ∀ k ∈ Finset.univ.erase u, A⁻¹ i k * A k v ≤ 0 := fun k _ ↦ by
          by_cases hkv : k = v
          · subst hkv; simp [hiv0]
          · exact mul_nonpos_of_nonneg_of_nonpos (hnn.2.apply i k) (hZ.offDiag_nonpos hkv)
        have hsum_neg : ∑ k : ι, A⁻¹ i k * A k v < 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          linarith [Finset.sum_nonpos hrest_nonpos]
        linarith
    have hreach : ∀ v : ι, Relation.ReflTransGen (nonzeroDigraph A).Adj i v → 0 < A⁻¹ i v := by
      intro v hv
      induction hv with
      | refl => exact hdiag_pos i
      | tail _ hbc ih => exact hstep _ _ hbc ih
    exact hreach j (hsc i j)
  · rintro ⟨hunit, hpos⟩
    have hM := (isNonsingularMMatrix_iff_isUnit_and_inv_nonneg hZ).mpr
      ⟨hunit, hpos.isEntrywiseNonneg⟩
    refine ⟨hM, ?_⟩
    rw [← isStronglyConnectedMatrix_inv_iff_of_isUnit hunit]
    exact IsStronglyConnectedMatrix.of_isEntrywisePos hpos

end BermanPlemmons

end Papers.arxiv_2412_00003
