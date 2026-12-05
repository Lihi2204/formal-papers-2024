module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14249.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Classification of Restricted Structures on Heisenberg Lie Algebras (`arXiv:2402.14249`)

Formalization of Section 3 of Evans--Fialowski--Yang (`arXiv:2402.14249`): characterization of
Lie algebra automorphisms of the Heisenberg Lie algebra `h_m`, classification of restricted Lie
algebra structures `h_m^λ(p)` up to restricted isomorphism for odd prime characteristic `p > 2`
and characteristic `p = 2`, and the explicit 3-dimensional classifications over algebraically closed
fields, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_14249.eDual`: dual basis linear forms `e_i^*` on `Heisenberg F m`.
* `Papers.arxiv_2402_14249.heisenbergAutMatrix`,
  `Papers.arxiv_2402_14249.heisenbergAutVec`,
  `Papers.arxiv_2402_14249.heisenbergAutScale`,
  `Papers.arxiv_2402_14249.heisenbergEquivOfMatrix`: matrix-vector characterization and
  construction of Lie algebra automorphisms of `Heisenberg F m`.
* `Papers.arxiv_2402_14249.restrictedIso_iff_of_two_lt`,
  `Papers.arxiv_2402_14249.restrictedIso_iff_of_two_lt_pos`: classification criterion for
  restricted Heisenberg Lie algebras in characteristic `p > 2` (for all `m` and for `m ≥ 1`).
* `Papers.arxiv_2402_14249.pairwise_not_restrictedIso_dim3_of_two_lt`,
  `Papers.arxiv_2402_14249.classification_dim3_of_two_lt`: three-class classification of
  3-dimensional restricted Heisenberg Lie algebras in characteristic `p > 2`.
* `Papers.arxiv_2402_14249.restrictedIso_iff_char_two`,
  `Papers.arxiv_2402_14249.restrictedIso_iff_char_two_pos`: classification criterion for
  restricted Heisenberg Lie algebras in characteristic `p = 2` (for all `m` and for `m ≥ 1`).
* `Papers.arxiv_2402_14249.not_restrictedIso_zero_eDual_two_char_two`,
  `Papers.arxiv_2402_14249.classification_dim3_char_two`: two-class classification of
  3-dimensional restricted Heisenberg Lie algebras in characteristic `p = 2`.
-/

public section

namespace Papers.arxiv_2402_14249

open Matrix

/-! ### Coordinate Decompositions and Dual Basis Forms -/

section Coordinates

variable {F : Type*} [CommRing F] {m : ℕ}

/-- Decomposition of an element of `Heisenberg F m` into its first `2m` basis coordinates and its
central coordinate. -/
theorem heisenberg_eq_vecPart_add_centerCoord (x : Heisenberg F m) :
    x = (∑ i : Fin (2 * m), vecPart x i • eBasis F m ⟨i.1, by omega⟩) +
      x.centerCoord • eCenter F m := by
  conv_lhs => rw [heisenberg_eq_sum_eBasis F m x]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecPart_apply]
    rfl
  · rw [eCenter_def]
    have hlast : Fin.last (2 * m) = (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) := rfl
    rw [hlast, coordEquiv_apply_last]

@[simp]
theorem vecPart_zero : vecPart (0 : Heisenberg F m) = 0 := by
  ext i
  simp [vecPart_apply]

@[simp]
theorem vecPart_add (x y : Heisenberg F m) : vecPart (x + y) = vecPart x + vecPart y := by
  ext i
  simp [vecPart_apply]

@[simp]
theorem vecPart_smul (c : F) (x : Heisenberg F m) : vecPart (c • x) = c • vecPart x := by
  ext i
  simp [vecPart_apply]

theorem vecPart_sum {ι : Type*} (s : Finset ι) (f : ι → Heisenberg F m) :
    vecPart (∑ i ∈ s, f i) = ∑ i ∈ s, vecPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vecPart_add, ih]

@[simp]
theorem vecPart_eCenter : vecPart (eCenter F m) = 0 := by
  ext i
  rw [vecPart_apply, coordEquiv_apply_lt, eCenter_vec]
  rfl

@[simp]
theorem vecPart_eBasis_lt (i : Fin (2 * m)) :
    vecPart (eBasis F m ⟨i.1, by omega⟩) = Pi.single i 1 := by
  classical
  ext j
  rw [vecPart_apply, coordEquiv_eBasis, Pi.single_apply, Pi.single_apply]
  have hiff : (⟨j.1, by omega⟩ : Fin (2 * m + 1)) = ⟨i.1, by omega⟩ ↔ j = i := by
    constructor
    · intro h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro h
      subst h
      rfl
  simp [hiff]

@[simp]
theorem eBasis_lt_centerCoord (i : Fin (2 * m)) :
    (eBasis F m ⟨i.1, by omega⟩).centerCoord = 0 := by
  classical
  rw [← coordEquiv_apply_last, coordEquiv_eBasis, Pi.single_apply]
  have hne : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega
  simp [hne]

private lemma centerCoord_sum {ι : Type*} (s : Finset ι) (f : ι → Heisenberg F m) :
    (∑ i ∈ s, f i).centerCoord = ∑ i ∈ s, (f i).centerCoord := by
  rw [← coordEquiv_apply_last, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ coordEquiv_apply_last (f i)

private def mkHeisenberg (v : Fin (2 * m) → F) (c : F) : Heisenberg F m :=
  (coordEquiv F m).symm fun i ↦ if h : i.1 < 2 * m then v ⟨i.1, h⟩ else c

private lemma vecPart_mkHeisenberg (v : Fin (2 * m) → F) (c : F) :
    vecPart (mkHeisenberg v c) = v := by
  ext i
  simp [vecPart_apply, mkHeisenberg]

private lemma centerCoord_mkHeisenberg (v : Fin (2 * m) → F) (c : F) :
    (mkHeisenberg v c).centerCoord = c := by
  simp [mkHeisenberg]

private lemma heisenberg_ext_vecPart_centerCoord {x y : Heisenberg F m}
    (hv : vecPart x = vecPart y) (hc : x.centerCoord = y.centerCoord) : x = y := by
  apply (coordEquiv F m).injective
  ext i
  by_cases h : i.1 < 2 * m
  · have h' := congrFun hv ⟨i.1, h⟩
    simpa [vecPart_apply] using h'
  · have hi : i = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, coordEquiv_apply_last, coordEquiv_apply_last, hc]

private lemma mkHeisenberg_vecPart_centerCoord (x : Heisenberg F m) :
    mkHeisenberg (vecPart x) x.centerCoord = x :=
  heisenberg_ext_vecPart_centerCoord (vecPart_mkHeisenberg _ _) (centerCoord_mkHeisenberg _ _)

variable (F m)

/-- Dual basis linear form `e_i^* : Heisenberg F m →ₗ[F] F` extracting the `i`-th coordinate in the
canonical basis `eBasis F m`. -/
def eDual (i : Fin (2 * m + 1)) : Module.Dual F (Heisenberg F m) :=
  (LinearMap.proj i).comp (coordEquiv F m).toLinearMap

/-- Definitional expansion of `eDual`. -/
theorem eDual_def (i : Fin (2 * m + 1)) :
    eDual F m i = (LinearMap.proj i).comp (coordEquiv F m).toLinearMap := by rfl

variable {F m}

@[simp]
theorem eDual_apply (i : Fin (2 * m + 1)) (x : Heisenberg F m) :
    eDual F m i x = coordEquiv F m x i := by rfl

theorem eDual_eBasis (i j : Fin (2 * m + 1)) :
    eDual F m i (eBasis F m j) = if i = j then 1 else 0 := by
  classical
  rw [eDual_apply, coordEquiv_eBasis, Pi.single_apply]

theorem eDual_eCenter (i : Fin (2 * m + 1)) :
    eDual F m i (eCenter F m) = if i = ⟨2 * m, by omega⟩ then 1 else 0 := by
  rw [eCenter_def, eDual_eBasis]

@[simp]
theorem lamCenter_zero : lamCenter (0 : Module.Dual F (Heisenberg F m)) = 0 := by
  simp [lamCenter_def]

@[simp]
theorem lamVec_zero : lamVec (0 : Module.Dual F (Heisenberg F m)) = 0 := by
  ext i
  simp [lamVec_apply]

@[simp]
theorem lamCenter_eDual_last : lamCenter (eDual F m ⟨2 * m, by omega⟩) = 1 := by
  simp [lamCenter_def]

@[simp]
theorem lamCenter_eDual_lt (i : Fin (2 * m)) :
    lamCenter (eDual F m ⟨i.1, by omega⟩) = 0 := by
  rw [lamCenter_def, eDual_eCenter]
  have hne : (⟨i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega
  simp [hne]

@[simp]
theorem lamVec_eDual_last : lamVec (eDual F m ⟨2 * m, by omega⟩) = 0 := by
  ext j
  rw [lamVec_apply, eDual_eBasis]
  have hne : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨j.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega
  simp [hne]

theorem lamVec_eDual_lt_apply (i j : Fin (2 * m)) :
    lamVec (eDual F m ⟨i.1, by omega⟩) j = if i = j then 1 else 0 := by
  rw [lamVec_apply, eDual_eBasis]
  have hiff : (⟨i.1, by omega⟩ : Fin (2 * m + 1)) = ⟨j.1, by omega⟩ ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro h
      subst h
      rfl
  simp [hiff]

/-- The linear combination `∑ i, v i • E_{ii}` of matrix units equals `Matrix.diagonal v`. -/
theorem sum_smul_single_eq_diagonal (v : Fin (2 * m) → F) :
    (∑ i : Fin (2 * m), v i • Matrix.single i i (1 : F)) = Matrix.diagonal v := by
  classical
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
    Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [hir]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hrc
    · rfl

end Coordinates

/-! ### Lie Algebra Automorphisms of `Heisenberg F m` -/

section Automorphisms

section CommRingAut

variable {F : Type*} [CommRing F] {m : ℕ}

/-- The `2m × 2m` matrix `A = (a_{ij})` representing the action of a Lie algebra automorphism `Ψ` of
`Heisenberg F m` modulo the center, where `Ψ(e_i) = ∑_j a_{ij} e_j + k_i e_{2m+1}`. -/
noncomputable def heisenbergAutMatrix (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  fun i j ↦ vecPart (Ψ (eBasis F m ⟨i.1, by omega⟩)) j

/-- Definitional expansion of `heisenbergAutMatrix`. -/
theorem heisenbergAutMatrix_def (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    heisenbergAutMatrix Ψ = fun i j ↦ vecPart (Ψ (eBasis F m ⟨i.1, by omega⟩)) j := by rfl

@[simp]
theorem heisenbergAutMatrix_apply (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m)
    (i j : Fin (2 * m)) :
    heisenbergAutMatrix Ψ i j = vecPart (Ψ (eBasis F m ⟨i.1, by omega⟩)) j := by rfl

/-- The vector `k = (k_1, ..., k_{2m})` of central coordinates of `Ψ(e_1), ..., Ψ(e_{2m})`. -/
noncomputable def heisenbergAutVec (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) : Fin (2 * m) → F :=
  fun i ↦ (Ψ (eBasis F m ⟨i.1, by omega⟩)).centerCoord

/-- Definitional expansion of `heisenbergAutVec`. -/
theorem heisenbergAutVec_def (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    heisenbergAutVec Ψ = fun i ↦ (Ψ (eBasis F m ⟨i.1, by omega⟩)).centerCoord := by rfl

@[simp]
theorem heisenbergAutVec_apply (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) (i : Fin (2 * m)) :
    heisenbergAutVec Ψ i = (Ψ (eBasis F m ⟨i.1, by omega⟩)).centerCoord := by rfl

/-- The scalar `μ` by which a Lie algebra automorphism `Ψ` acts on the central vector
`eCenter F m`. -/
noncomputable def heisenbergAutScale (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) : F :=
  (Ψ (eCenter F m)).centerCoord

/-- Definitional expansion of `heisenbergAutScale`. -/
theorem heisenbergAutScale_def (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    heisenbergAutScale Ψ = (Ψ (eCenter F m)).centerCoord := by rfl

/-- Every Lie algebra automorphism of `Heisenberg F m` preserves the central line `F e_{2m+1}`
(for every `m : ℕ`, including `m = 0`). -/
theorem map_eCenter_eq_smul (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    Ψ (eCenter F m) = heisenbergAutScale Ψ • eCenter F m := by
  have hmem : Ψ (eCenter F m) ∈ LieAlgebra.center F (Heisenberg F m) := by
    intro y
    have h : ⁅Ψ (Ψ.symm y), Ψ (eCenter F m)⁆ = 0 := by
      rw [← Ψ.map_lie, bracket_eCenter_right, map_zero]
    simpa using h
  exact (mem_center_iff (Ψ (eCenter F m))).mp hmem

/-- Action of a Lie algebra automorphism on the first `2m` coordinates via `heisenbergAutMatrix`. -/
theorem vecPart_map_aut (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) (x : Heisenberg F m) :
    vecPart (Ψ x) = vecPart x ᵥ* heisenbergAutMatrix Ψ := by
  conv_lhs => rw [heisenberg_eq_vecPart_add_centerCoord x]
  rw [map_add, map_sum, map_smul, map_eCenter_eq_smul, vecPart_add, vecPart_sum, vecPart_smul,
    vecPart_smul, vecPart_eCenter, smul_zero, smul_zero, add_zero]
  ext j
  simp [Matrix.vecMul, dotProduct]

/-- Action of a Lie algebra automorphism on the central coordinate. -/
theorem centerCoord_map_aut (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) (x : Heisenberg F m) :
    (Ψ x).centerCoord =
      dotProduct (vecPart x) (heisenbergAutVec Ψ) + x.centerCoord * heisenbergAutScale Ψ := by
  conv_lhs => rw [heisenberg_eq_vecPart_add_centerCoord x]
  rw [map_add, map_sum, map_smul, map_eCenter_eq_smul]
  rw [← coordEquiv_apply_last, map_add, Pi.add_apply, coordEquiv_apply_last,
    coordEquiv_apply_last, centerCoord_sum]
  congr 1
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    simp [heisenbergAutVec_apply]
  · simp

/-- The central scaling factor `heisenbergAutScale Ψ` is a unit in `F`. -/
theorem isUnit_heisenbergAutScale (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    IsUnit (heisenbergAutScale Ψ) := by
  refine isUnit_iff_exists_inv.mpr ⟨heisenbergAutScale Ψ.symm, ?_⟩
  have h := congrArg LieAlgebra.SymplecticHeisenbergLie.centerCoord
    (Ψ.symm_apply_apply (eCenter F m))
  rw [map_eCenter_eq_smul Ψ, map_smul, map_eCenter_eq_smul Ψ.symm, smul_smul] at h
  simpa [mul_comm] using h

/-- The `2m × 2m` matrix `heisenbergAutMatrix Ψ` has unit determinant. -/
theorem isUnit_det_heisenbergAutMatrix (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    IsUnit (heisenbergAutMatrix Ψ).det := by
  have hmul : heisenbergAutMatrix Ψ * heisenbergAutMatrix Ψ.symm = 1 := by
    ext i j
    have h := congrFun (vecPart_map_aut Ψ.symm (Ψ (eBasis F m ⟨i.1, by omega⟩))) j
    rw [Ψ.symm_apply_apply, vecPart_eBasis_lt, vecPart_map_aut, vecPart_eBasis_lt,
      Matrix.vecMul_vecMul] at h
    simpa [Matrix.vecMul, single_dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
      using h.symm
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨(heisenbergAutMatrix Ψ.symm).det, hdet⟩

private lemma dotProduct_vecMul_sympMat (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F)
    (a b : Fin (2 * m) → F) :
    dotProduct (a ᵥ* A) (sympMat F m *ᵥ (b ᵥ* A)) =
      dotProduct a ((A * sympMat F m * Aᵀ) *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mulVec_transpose A b,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Every Lie algebra automorphism of `Heisenberg F m` satisfies the symplectic similitude relation
`A * sympMat F m * Aᵀ = μ • sympMat F m`. -/
theorem heisenbergAutMatrix_mul_sympMat_mul_transpose
    (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    heisenbergAutMatrix Ψ * sympMat F m * (heisenbergAutMatrix Ψ)ᵀ =
      heisenbergAutScale Ψ • sympMat F m := by
  ext i j
  have hlie := Ψ.map_lie (eBasis F m ⟨i.1, by omega⟩) (eBasis F m ⟨j.1, by omega⟩)
  rw [bracket_eq_dotProduct_sympMat, bracket_eq_dotProduct_sympMat, map_smul,
    map_eCenter_eq_smul, smul_smul, vecPart_map_aut, vecPart_map_aut,
    dotProduct_vecMul_sympMat, vecPart_eBasis_lt, vecPart_eBasis_lt] at hlie
  have hsc := smul_eCenter_inj.mp hlie
  have hlhs :
      dotProduct (Pi.single i (1 : F))
        ((heisenbergAutMatrix Ψ * sympMat F m * (heisenbergAutMatrix Ψ)ᵀ) *ᵥ
          Pi.single j (1 : F)) =
        (heisenbergAutMatrix Ψ * sympMat F m * (heisenbergAutMatrix Ψ)ᵀ) i j := by
    simp [single_dotProduct]
  have hrhs :
      dotProduct (Pi.single i (1 : F)) (sympMat F m *ᵥ Pi.single j (1 : F)) *
        heisenbergAutScale Ψ = (heisenbergAutScale Ψ • sympMat F m) i j := by
    simp [single_dotProduct, mul_comm]
  rw [hlhs, hrhs] at hsc
  exact hsc.symm

/-- Determinant relation `(det A)^2 = μ^(2m)` for any Lie algebra automorphism of
`Heisenberg F m`. -/
theorem heisenbergAutMatrix_det_sq (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    (heisenbergAutMatrix Ψ).det ^ 2 = heisenbergAutScale Ψ ^ (2 * m) :=
  det_sq_eq_pow_of_mul_sympMat_mul_transpose (heisenbergAutMatrix_mul_sympMat_mul_transpose Ψ)

end CommRingAut

section FieldAut

variable {F : Type*} [Field F] {m : ℕ}

/-- Over a field, the central scaling factor `heisenbergAutScale Ψ` is nonzero. -/
theorem heisenbergAutScale_ne_zero (Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m) :
    heisenbergAutScale Ψ ≠ 0 :=
  (isUnit_heisenbergAutScale Ψ).ne_zero

/-- Explicit construction of a Lie algebra automorphism of `Heisenberg F m` from a symplectic
similitude `(A, k, μ)` with `IsUnit A.det`, `μ ≠ 0`, and `A * sympMat F m * Aᵀ = μ • sympMat F m`.
-/
noncomputable def heisenbergEquivOfMatrix
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F)
    (hA : IsUnit A.det) (hμ : μ ≠ 0)
    (hSymp : A * sympMat F m * Aᵀ = μ • sympMat F m) :
    Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m where
  toFun x := mkHeisenberg (vecPart x ᵥ* A) (dotProduct (vecPart x) k + x.centerCoord * μ)
  invFun y :=
    mkHeisenberg (vecPart y ᵥ* A⁻¹) (μ⁻¹ * (y.centerCoord - dotProduct (vecPart y ᵥ* A⁻¹) k))
  map_add' x y := by
    apply heisenberg_ext_vecPart_centerCoord
    · simp only [vecPart_mkHeisenberg, vecPart_add, Matrix.add_vecMul]
    · simp only [LieAlgebra.SymplecticHeisenbergLie.centerCoord_add, centerCoord_mkHeisenberg,
        vecPart_add, add_dotProduct]
      ring
  map_smul' c x := by
    apply heisenberg_ext_vecPart_centerCoord
    · simp only [vecPart_mkHeisenberg, vecPart_smul, Matrix.smul_vecMul, RingHom.id_apply]
    · simp only [LieAlgebra.SymplecticHeisenbergLie.centerCoord_smul, centerCoord_mkHeisenberg,
        vecPart_smul, smul_dotProduct, smul_eq_mul, RingHom.id_apply]
      ring
  map_lie' {x y} := by
    apply heisenberg_ext_vecPart_centerCoord
    · rw [vecPart_mkHeisenberg, bracket_eq_dotProduct_sympMat, bracket_eq_dotProduct_sympMat,
        vecPart_smul, vecPart_smul, vecPart_eCenter, smul_zero, smul_zero, Matrix.zero_vecMul]
    · rw [centerCoord_mkHeisenberg, bracket_eq_dotProduct_sympMat, bracket_eq_dotProduct_sympMat,
        vecPart_smul, vecPart_eCenter, smul_zero, zero_dotProduct, zero_add,
        vecPart_mkHeisenberg, vecPart_mkHeisenberg, dotProduct_vecMul_sympMat, hSymp,
        Matrix.smul_mulVec, dotProduct_smul]
      simp [mul_comm]
  left_inv x := by
    apply heisenberg_ext_vecPart_centerCoord
    · rw [vecPart_mkHeisenberg, vecPart_mkHeisenberg, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv A hA, Matrix.vecMul_one]
    · rw [centerCoord_mkHeisenberg, centerCoord_mkHeisenberg, vecPart_mkHeisenberg,
        Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA, Matrix.vecMul_one]
      have h1 : dotProduct (vecPart x) k + x.centerCoord * μ - dotProduct (vecPart x) k =
          x.centerCoord * μ := by ring
      rw [h1, mul_comm (x.centerCoord), ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  right_inv y := by
    apply heisenberg_ext_vecPart_centerCoord
    · rw [vecPart_mkHeisenberg, vecPart_mkHeisenberg, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul A hA, Matrix.vecMul_one]
    · rw [centerCoord_mkHeisenberg, centerCoord_mkHeisenberg, vecPart_mkHeisenberg,
        mul_comm μ⁻¹, mul_assoc, inv_mul_cancel₀ hμ, mul_one]
      ring

@[simp]
theorem vecPart_heisenbergEquivOfMatrix
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F)
    (hA : IsUnit A.det) (hμ : μ ≠ 0)
    (hSymp : A * sympMat F m * Aᵀ = μ • sympMat F m) (x : Heisenberg F m) :
    vecPart (heisenbergEquivOfMatrix A k μ hA hμ hSymp x) = vecPart x ᵥ* A :=
  vecPart_mkHeisenberg _ _

@[simp]
theorem centerCoord_heisenbergEquivOfMatrix
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F)
    (hA : IsUnit A.det) (hμ : μ ≠ 0)
    (hSymp : A * sympMat F m * Aᵀ = μ • sympMat F m) (x : Heisenberg F m) :
    (heisenbergEquivOfMatrix A k μ hA hμ hSymp x).centerCoord =
      dotProduct (vecPart x) k + x.centerCoord * μ :=
  centerCoord_mkHeisenberg _ _

@[simp]
theorem heisenbergEquivOfMatrix_eCenter
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F)
    (hA : IsUnit A.det) (hμ : μ ≠ 0)
    (hSymp : A * sympMat F m * Aᵀ = μ • sympMat F m) :
    heisenbergEquivOfMatrix A k μ hA hμ hSymp (eCenter F m) = μ • eCenter F m := by
  apply heisenberg_ext_vecPart_centerCoord
  · simp
  · simp

@[simp]
theorem heisenbergAutScale_heisenbergEquivOfMatrix
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F)
    (hA : IsUnit A.det) (hμ : μ ≠ 0)
    (hSymp : A * sympMat F m * Aᵀ = μ • sympMat F m) :
    heisenbergAutScale (heisenbergEquivOfMatrix A k μ hA hμ hSymp) = μ := by
  rw [heisenbergAutScale_def, heisenbergEquivOfMatrix_eCenter]
  simp

theorem heisenbergEquivOfMatrix_eBasis_lt
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F)
    (hA : IsUnit A.det) (hμ : μ ≠ 0)
    (hSymp : A * sympMat F m * Aᵀ = μ • sympMat F m) (i : Fin (2 * m)) :
    heisenbergEquivOfMatrix A k μ hA hμ hSymp (eBasis F m ⟨i.1, by omega⟩) =
      (∑ j : Fin (2 * m), A i j • eBasis F m ⟨j.1, by omega⟩) + k i • eCenter F m := by
  apply heisenberg_ext_vecPart_centerCoord
  · rw [vecPart_heisenbergEquivOfMatrix, vecPart_eBasis_lt, vecPart_add, vecPart_sum,
      vecPart_smul, vecPart_eCenter, smul_zero, add_zero]
    ext j
    simp [Matrix.vecMul, single_dotProduct, Pi.single_apply]
  · rw [centerCoord_heisenbergEquivOfMatrix, vecPart_eBasis_lt, eBasis_lt_centerCoord,
      zero_mul, add_zero]
    rw [← coordEquiv_apply_last, map_add, Pi.add_apply, coordEquiv_apply_last,
      coordEquiv_apply_last, centerCoord_sum]
    simp [single_dotProduct]

/-- For `m = 1`, every `2 × 2` matrix `A` satisfies `A * sympMat F 1 * Aᵀ = A.det • sympMat F 1`.
-/
theorem mul_sympMat_one_mul_transpose {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A * sympMat R 1 * Aᵀ = A.det • sympMat R 1 := by
  have h00 : sympMat R 1 0 0 = 0 := sympMat_apply_left_left ⟨0, by omega⟩ ⟨0, by omega⟩
  have h01 : sympMat R 1 0 1 = 1 := by
    simpa using sympMat_apply_left_right (F := R) (m := 1) ⟨0, by omega⟩ ⟨0, by omega⟩
  have h10 : sympMat R 1 1 0 = -1 := by
    simpa using sympMat_apply_right_left (F := R) (m := 1) ⟨0, by omega⟩ ⟨0, by omega⟩
  have h11 : sympMat R 1 1 1 = 0 := sympMat_apply_right_right ⟨0, by omega⟩ ⟨0, by omega⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h00, h01, h10, h11] <;> ring

end FieldAut

end Automorphisms

/-! ### Shared Restricted-Isomorphism Bridge -/

section RestrictedBridge

private lemma restrictedIso_iff_exists_aut_pMapCoeff {p : ℕ} {F : Type*}
    [Field F] [Fact p.Prime] [CharP F p] {m : ℕ}
    {lam lam' : Module.Dual F (Heisenberg F m)} :
    RestrictedIso p F m lam lam' ↔
      ∃ Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m,
        ∀ x : Heisenberg F m,
          pMapCoeff p F m lam (ofHeisenberg x) * heisenbergAutScale Ψ =
            pMapCoeff p F m lam' (ofHeisenberg (Ψ x)) := by
  rw [restrictedIso_iff]
  constructor
  · rintro ⟨ΨR, hΨR⟩
    let Ψ : Heisenberg F m ≃ₗ⁅F⁆ Heisenberg F m :=
      (toHeisenbergEquiv p F m lam).symm.trans (ΨR.trans (toHeisenbergEquiv p F m lam'))
    refine ⟨Ψ, fun x ↦ ?_⟩
    have hΨ_apply : ∀ z : Heisenberg F m, Ψ z = (ΨR (ofHeisenberg z)).toHeisenberg := fun z ↦ by
      simp [Ψ]
    have hmap := congrArg RestrictedHeisenberg.toHeisenberg
      (hΨR.map_pMap p (ofHeisenberg (p := p) (lam := lam) x))
    rw [pMap_eq_ofHeisenberg_pMapCoeff, pMap_eq_ofHeisenberg_pMapCoeff,
      toHeisenberg_ofHeisenberg, LieEquiv.coe_toLieHom] at hmap
    have h1 :
        (ΨR (ofHeisenberg (pMapCoeff p F m lam (ofHeisenberg x) • eCenter F m))).toHeisenberg =
        (pMapCoeff p F m lam (ofHeisenberg x) * heisenbergAutScale Ψ) • eCenter F m := by
      rw [← hΨ_apply, map_smul, map_eCenter_eq_smul, smul_smul]
    have h2 : ΨR (ofHeisenberg x) = ofHeisenberg (Ψ x) := by
      apply RestrictedHeisenberg.ext
      rw [toHeisenberg_ofHeisenberg, hΨ_apply]
    rw [h1, h2] at hmap
    exact smul_eCenter_inj.mp hmap
  · rintro ⟨Ψ, hΨ⟩
    let ΨR : RestrictedHeisenberg p F m lam ≃ₗ⁅F⁆ RestrictedHeisenberg p F m lam' :=
      (toHeisenbergEquiv p F m lam).trans (Ψ.trans (toHeisenbergEquiv p F m lam').symm)
    have hΨR_apply : ∀ z : Heisenberg F m, ΨR (ofHeisenberg z) = ofHeisenberg (Ψ z) := fun z ↦ by
      simp [ΨR]
    refine ⟨ΨR, (LieHom.isRestricted_iff p).mpr fun y ↦ ?_⟩
    have hy : y = ofHeisenberg y.toHeisenberg := (ofHeisenberg_toHeisenberg y).symm
    rw [hy]
    apply RestrictedHeisenberg.ext
    rw [pMap_eq_ofHeisenberg_pMapCoeff, pMap_eq_ofHeisenberg_pMapCoeff,
      toHeisenberg_ofHeisenberg, LieEquiv.coe_toLieHom, hΨR_apply, hΨR_apply,
      toHeisenberg_ofHeisenberg, map_smul, map_eCenter_eq_smul, smul_smul, hΨ y.toHeisenberg]

private lemma sum_coordEquiv_pow_mul_lam {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (x : Heisenberg F m) :
    (∑ i : Fin (2 * m + 1), coordEquiv F m x i ^ p * lam (eBasis F m i)) =
      (∑ i : Fin (2 * m), vecPart x i ^ p * lamVec lam i) +
        x.centerCoord ^ p * lamCenter lam := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecPart_apply, lamVec_apply]
    rfl
  · have hlast : Fin.last (2 * m) = (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) := rfl
    rw [hlast, coordEquiv_apply_last, ← eCenter_def, ← lamCenter_def]

private lemma pMapCoeff_of_two_lt {p : ℕ} {F : Type*} [CommRing F] {m : ℕ} (hp : 2 < p)
    (lam : Module.Dual F (Heisenberg F m)) (x : Heisenberg F m) :
    pMapCoeff p F m lam (ofHeisenberg x) =
      (∑ i : Fin (2 * m), vecPart x i ^ p * lamVec lam i) +
        x.centerCoord ^ p * lamCenter lam := by
  have hpne : p ≠ 2 := by omega
  rw [pMapCoeff_def, toHeisenberg_ofHeisenberg, ite_eq_right_iff.mpr (fun h ↦ absurd h hpne),
    add_zero, sum_coordEquiv_pow_mul_lam]

private lemma dotProduct_diagonal_mulVec {F : Type*} [CommRing F] {n : ℕ}
    (v a : Fin n → F) :
    dotProduct a (Matrix.diagonal v *ᵥ a) = ∑ i : Fin n, a i ^ 2 * v i := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

private lemma pMapCoeff_of_eq_two {F : Type*} [CommRing F] {m : ℕ}
    (lam : Module.Dual F (Heisenberg F m)) (x : Heisenberg F m) :
    pMapCoeff 2 F m lam (ofHeisenberg x) =
      dotProduct (vecPart x) (Matrix.diagonal (lamVec lam) *ᵥ vecPart x) +
        x.centerCoord ^ 2 * lamCenter lam +
        dotProduct (partI (vecPart x)) (partII (vecPart x)) := by
  rw [pMapCoeff_def, toHeisenberg_ofHeisenberg, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    sum_coordEquiv_pow_mul_lam, dotProduct_diagonal_mulVec]
  congr 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [partI_apply, partII_apply, vecPart_apply]

private lemma ne_zero_of_isUnit_det_of_sq_eq_pow {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) F} {μ : F}
    (hA : IsUnit A.det) (hdet : A.det ^ 2 = μ ^ (2 * m)) : μ ≠ 0 := by
  intro hμ
  rw [hμ, zero_pow (by omega)] at hdet
  exact hA.ne_zero (sq_eq_zero_iff.mp hdet)

end RestrictedBridge

/-! ### Classification for Odd Prime Characteristic `p > 2` -/

section OddChar

/-- Classification of restricted Heisenberg Lie algebras in odd prime characteristic `p > 2`
(valid for every `m : ℕ`, including `m = 0` via the explicit nonvanishing condition `μ ≠ 0`). -/
theorem restrictedIso_iff_of_two_lt {p : ℕ} {F : Type*} [Field F] [Fact p.Prime] [CharP F p]
    {m : ℕ} (hp : 2 < p) {lam lam' : Module.Dual F (Heisenberg F m)} :
    RestrictedIso p F m lam lam' ↔
      ∃ (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F),
        IsUnit A.det ∧
        μ ≠ 0 ∧
        A * sympMat F m * Aᵀ = μ • sympMat F m ∧
        μ • lamVec lam =
          frobeniusMat p A *ᵥ lamVec lam' + lamCenter lam' • (fun i ↦ k i ^ p) ∧
        lamCenter lam = μ ^ (p - 1) * lamCenter lam' ∧
        A.det ^ 2 = μ ^ (2 * m) := by
  rw [restrictedIso_iff_exists_aut_pMapCoeff]
  constructor
  · rintro ⟨Ψ, hΨ⟩
    refine ⟨heisenbergAutMatrix Ψ, heisenbergAutVec Ψ, heisenbergAutScale Ψ,
      isUnit_det_heisenbergAutMatrix Ψ, heisenbergAutScale_ne_zero Ψ,
      heisenbergAutMatrix_mul_sympMat_mul_transpose Ψ, ?_, ?_,
      heisenbergAutMatrix_det_sq Ψ⟩
    · ext i
      have hi := hΨ (eBasis F m ⟨i.1, by omega⟩)
      rw [pMapCoeff_of_two_lt hp, pMapCoeff_of_two_lt hp, vecPart_eBasis_lt,
        eBasis_lt_centerCoord, zero_pow (by omega), zero_mul, add_zero,
        vecPart_map_aut, centerCoord_map_aut, vecPart_eBasis_lt, eBasis_lt_centerCoord,
        zero_mul, add_zero] at hi
      have hlhs :
          (∑ j : Fin (2 * m), (Pi.single i (1 : F) : Fin (2 * m) → F) j ^ p * lamVec lam j) *
            heisenbergAutScale Ψ = (heisenbergAutScale Ψ • lamVec lam) i := by
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji, zero_pow (by omega), zero_mul]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      have hvec : (Pi.single i (1 : F) ᵥ* heisenbergAutMatrix Ψ) =
          fun j ↦ heisenbergAutMatrix Ψ i j := by
        ext j
        simp [Matrix.vecMul, single_dotProduct]
      have hdot : dotProduct (Pi.single i (1 : F)) (heisenbergAutVec Ψ) =
          heisenbergAutVec Ψ i := by
        simp [single_dotProduct]
      rw [hlhs, hvec, hdot] at hi
      simpa [Matrix.mulVec, dotProduct, frobeniusMat_apply, mul_comm] using hi
    · have hc := hΨ (eCenter F m)
      rw [pMapCoeff_of_two_lt hp, pMapCoeff_of_two_lt hp, vecPart_eCenter, eCenter_centerCoord,
        one_pow, one_mul, map_eCenter_eq_smul, vecPart_smul, vecPart_eCenter, smul_zero] at hc
      simp only [Pi.zero_apply] at hc
      have hzero : (∑ i : Fin (2 * m), (0 : F) ^ p * lamVec lam i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [zero_pow (by omega), zero_mul]
      have hzero' : (∑ i : Fin (2 * m), (0 : F) ^ p * lamVec lam' i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [zero_pow (by omega), zero_mul]
      rw [hzero, hzero', zero_add, zero_add] at hc
      have hcenter : (heisenbergAutScale Ψ • eCenter F m).centerCoord = heisenbergAutScale Ψ := by
        simp
      rw [hcenter] at hc
      have hpow : heisenbergAutScale Ψ ^ p =
          heisenbergAutScale Ψ ^ (p - 1) * heisenbergAutScale Ψ := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      rw [hpow] at hc
      have hmul : lamCenter lam * heisenbergAutScale Ψ =
          (heisenbergAutScale Ψ ^ (p - 1) * lamCenter lam') * heisenbergAutScale Ψ := by
        rw [hc]
        ring
      exact mul_right_cancel₀ (heisenbergAutScale_ne_zero Ψ) hmul
  · rintro ⟨A, k, μ, hA, hμ, hSymp, hvec, hcenter, _⟩
    let Ψ := heisenbergEquivOfMatrix A k μ hA hμ hSymp
    refine ⟨Ψ, fun x ↦ ?_⟩
    rw [heisenbergAutScale_heisenbergEquivOfMatrix, pMapCoeff_of_two_lt hp,
      pMapCoeff_of_two_lt hp, vecPart_heisenbergEquivOfMatrix,
      centerCoord_heisenbergEquivOfMatrix]
    have hfrob_sum : ∀ (f : Fin (2 * m) → F),
        (∑ i : Fin (2 * m), f i) ^ p = ∑ i : Fin (2 * m), f i ^ p := fun f ↦ by
      simpa only [frobenius_def] using map_sum (frobenius F p) f Finset.univ
    have hrhs1 :
        (∑ j : Fin (2 * m), (vecPart x ᵥ* A) j ^ p * lamVec lam' j) =
          ∑ i : Fin (2 * m), vecPart x i ^ p * (frobeniusMat p A *ᵥ lamVec lam') i := by
      calc
        ∑ j : Fin (2 * m), (vecPart x ᵥ* A) j ^ p * lamVec lam' j
            = ∑ j : Fin (2 * m),
                (∑ i : Fin (2 * m), vecPart x i ^ p * A i j ^ p) * lamVec lam' j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.vecMul, dotProduct, hfrob_sum]
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ mul_pow _ _ _
        _ = ∑ j : Fin (2 * m),
              ∑ i : Fin (2 * m), vecPart x i ^ p * (A i j ^ p * lamVec lam' j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin (2 * m),
              ∑ j : Fin (2 * m), vecPart x i ^ p * (A i j ^ p * lamVec lam' j) :=
              Finset.sum_comm
        _ = ∑ i : Fin (2 * m), vecPart x i ^ p * (frobeniusMat p A *ᵥ lamVec lam') i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.mul_sum]
              simp [Matrix.mulVec, dotProduct, frobeniusMat_apply]
    have hrhs2 :
        (dotProduct (vecPart x) k + x.centerCoord * μ) ^ p * lamCenter lam' =
          (∑ i : Fin (2 * m), vecPart x i ^ p * (lamCenter lam' * k i ^ p)) +
            x.centerCoord ^ p * (μ ^ p * lamCenter lam') := by
      rw [add_pow_char, dotProduct, hfrob_sum, mul_pow, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow]
        ring
      · ring
    have hlhs :
        ((∑ i : Fin (2 * m), vecPart x i ^ p * lamVec lam i) +
            x.centerCoord ^ p * lamCenter lam) * μ =
          (∑ i : Fin (2 * m), vecPart x i ^ p * (μ • lamVec lam) i) +
            x.centerCoord ^ p * (μ ^ p * lamCenter lam') := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      · rw [hcenter]
        have hpow : μ ^ (p - 1) * μ = μ ^ p := by
          conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        calc
          x.centerCoord ^ p * (μ ^ (p - 1) * lamCenter lam') * μ
              = x.centerCoord ^ p * ((μ ^ (p - 1) * μ) * lamCenter lam') := by ring
          _ = x.centerCoord ^ p * (μ ^ p * lamCenter lam') := by rw [hpow]
    rw [hlhs, hrhs1, hrhs2, hvec, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Classification of restricted Heisenberg Lie algebras in odd prime characteristic `p > 2` for
`m ≥ 1`, where `μ ≠ 0` follows automatically from `IsUnit A.det` and `A.det ^ 2 = μ ^ (2 * m)`. -/
theorem restrictedIso_iff_of_two_lt_pos {p : ℕ} {F : Type*} [Field F] [Fact p.Prime] [CharP F p]
    (hp : 2 < p) {m : ℕ} (hm : 0 < m) {lam lam' : Module.Dual F (Heisenberg F m)} :
    RestrictedIso p F m lam lam' ↔
      ∃ (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F),
        IsUnit A.det ∧
        A * sympMat F m * Aᵀ = μ • sympMat F m ∧
        μ • lamVec lam =
          frobeniusMat p A *ᵥ lamVec lam' + lamCenter lam' • (fun i ↦ k i ^ p) ∧
        lamCenter lam = μ ^ (p - 1) * lamCenter lam' ∧
        A.det ^ 2 = μ ^ (2 * m) := by
  rw [restrictedIso_iff_of_two_lt hp]
  constructor
  · rintro ⟨A, k, μ, hA, _, hSymp, hvec, hcenter, hdet⟩
    exact ⟨A, k, μ, hA, hSymp, hvec, hcenter, hdet⟩
  · rintro ⟨A, k, μ, hA, hSymp, hvec, hcenter, hdet⟩
    exact ⟨A, k, μ, hA, ne_zero_of_isUnit_det_of_sq_eq_pow hm hA hdet, hSymp, hvec, hcenter, hdet⟩

/-- Over any field of odd prime characteristic `p > 2`, the 3-dimensional restricted Heisenberg Lie
algebras for `λ = 0` and `λ = e_1^*` are not isomorphic. -/
theorem not_restrictedIso_zero_eDual_zero_of_two_lt {p : ℕ} {F : Type*}
    [Field F] [Fact p.Prime] [CharP F p] (hp : 2 < p) :
    ¬ RestrictedIso p F 1 0 (eDual F 1 0) := by
  intro h
  obtain ⟨A, k, μ, hA, _, _, hvec, _, _⟩ := (restrictedIso_iff_of_two_lt hp).mp h
  have hcol : ∀ i : Fin 2, A i 0 = 0 := fun i ↦ by
    have hi := congrFun hvec i
    have h0 : lamCenter (eDual F 1 0) = 0 := lamCenter_eDual_lt ⟨0, by omega⟩
    simp [h0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, frobeniusMat_apply] at hi
    exact eq_zero_of_pow_eq_zero hi.symm
  have hdet0 : A.det = 0 := by
    rw [Matrix.det_fin_two, hcol 0, hcol 1]
    ring
  exact hA.ne_zero hdet0

/-- Over any field of odd prime characteristic `p > 2`, the 3-dimensional restricted Heisenberg Lie
algebras for `λ = 0` and `λ = e_3^*` are not isomorphic. -/
theorem not_restrictedIso_zero_eDual_two_of_two_lt {p : ℕ} {F : Type*}
    [Field F] [Fact p.Prime] [CharP F p] (hp : 2 < p) :
    ¬ RestrictedIso p F 1 0 (eDual F 1 2) := by
  intro h
  obtain ⟨_, _, μ, _, hμ, _, _, hcenter, _⟩ := (restrictedIso_iff_of_two_lt hp).mp h
  have h2 : lamCenter (eDual F 1 2) = 1 := lamCenter_eDual_last (F := F) (m := 1)
  rw [lamCenter_zero, h2, mul_one] at hcenter
  exact hμ (eq_zero_of_pow_eq_zero hcenter.symm)

/-- Over any field of odd prime characteristic `p > 2`, the 3-dimensional restricted Heisenberg Lie
algebras for `λ = e_1^*` and `λ = e_3^*` are not isomorphic. -/
theorem not_restrictedIso_eDual_zero_eDual_two_of_two_lt {p : ℕ} {F : Type*}
    [Field F] [Fact p.Prime] [CharP F p] (hp : 2 < p) :
    ¬ RestrictedIso p F 1 (eDual F 1 0) (eDual F 1 2) := by
  intro h
  obtain ⟨_, _, μ, _, hμ, _, _, hcenter, _⟩ := (restrictedIso_iff_of_two_lt hp).mp h
  have h0 : lamCenter (eDual F 1 0) = 0 := lamCenter_eDual_lt ⟨0, by omega⟩
  have h2 : lamCenter (eDual F 1 2) = 1 := lamCenter_eDual_last (F := F) (m := 1)
  rw [h0, h2, mul_one] at hcenter
  exact hμ (eq_zero_of_pow_eq_zero hcenter.symm)

/-- Pairwise non-isomorphism of the three canonical 3-dimensional restricted Heisenberg Lie
algebras `0`, `e_1^*`, `e_3^*` over any field of odd prime characteristic `p > 2`. -/
theorem pairwise_not_restrictedIso_dim3_of_two_lt {p : ℕ} {F : Type*}
    [Field F] [Fact p.Prime] [CharP F p] (hp : 2 < p) :
    ¬ RestrictedIso p F 1 0 (eDual F 1 0) ∧
    ¬ RestrictedIso p F 1 0 (eDual F 1 2) ∧
    ¬ RestrictedIso p F 1 (eDual F 1 0) (eDual F 1 2) :=
  ⟨not_restrictedIso_zero_eDual_zero_of_two_lt hp,
   not_restrictedIso_zero_eDual_two_of_two_lt hp,
   not_restrictedIso_eDual_zero_eDual_two_of_two_lt hp⟩

/-- Over an algebraically closed field of odd prime characteristic `p > 2`, every 3-dimensional
restricted Heisenberg Lie algebra is isomorphic to one of `λ = 0`, `λ = e_1^*`, or `λ = e_3^*`. -/
theorem classification_dim3_of_two_lt {p : ℕ} (F : Type*)
    [Field F] [IsAlgClosed F] [Fact p.Prime] [CharP F p] (hp : 2 < p)
    (lam : Module.Dual F (Heisenberg F 1)) :
    RestrictedIso p F 1 lam 0 ∨
    RestrictedIso p F 1 lam (eDual F 1 0) ∨
    RestrictedIso p F 1 lam (eDual F 1 2) := by
  by_cases hc : lamCenter lam ≠ 0
  · right; right
    obtain ⟨μ, hμpow⟩ := IsAlgClosed.exists_pow_nat_eq (lamCenter lam) (n := p - 1) (by omega)
    have hμ : μ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hμpow
      exact hc hμpow.symm
    obtain ⟨k₀, hk₀⟩ := IsAlgClosed.exists_pow_nat_eq (μ * lamVec lam 0) (n := p) (by omega)
    obtain ⟨k₁, hk₁⟩ := IsAlgClosed.exists_pow_nat_eq (μ * lamVec lam 1) (n := p) (by omega)
    let A : Matrix (Fin 2) (Fin 2) F := !![μ, 0; 0, 1]
    have hdet : A.det = μ := by simp [A, Matrix.det_fin_two_of]
    have hSymp : A * sympMat F 1 * Aᵀ = μ • sympMat F 1 := by
      rw [mul_sympMat_one_mul_transpose, hdet]
    refine (restrictedIso_iff_of_two_lt hp).mpr ⟨A, ![k₀, k₁], μ, by rw [hdet]; exact hμ.isUnit,
      hμ, hSymp, ?_, ?_, by rw [hdet]⟩
    · have h2v : lamVec (eDual F 1 2) = 0 := lamVec_eDual_last (F := F) (m := 1)
      have h2c : lamCenter (eDual F 1 2) = 1 := lamCenter_eDual_last (F := F) (m := 1)
      ext i
      fin_cases i
      · simp [h2v, h2c, hk₀]
      · simp [h2v, h2c, hk₁]
    · have h2c : lamCenter (eDual F 1 2) = 1 := lamCenter_eDual_last (F := F) (m := 1)
      rw [h2c, mul_one, hμpow]
  · push Not at hc
    by_cases hv : lamVec lam 0 = 0 ∧ lamVec lam 1 = 0
    · left
      have hlam0 : lam = 0 := by
        apply (eBasis F 1).ext
        intro i
        fin_cases i
        · simpa [lamVec_apply] using hv.1
        · simpa [lamVec_apply] using hv.2
        · simpa [lamCenter_def, eCenter_def] using hc
      rw [hlam0]
      exact RestrictedIso.refl 0
    · right; left
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (lamVec lam 0) (n := p) (by omega)
      obtain ⟨c, hc'⟩ := IsAlgClosed.exists_pow_nat_eq (lamVec lam 1) (n := p) (by omega)
      have hne : a ≠ 0 ∨ c ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hv
        exact ⟨by rw [← ha, hboth.1, zero_pow (by omega)],
               by rw [← hc', hboth.2, zero_pow (by omega)]⟩
      have h0c : lamCenter (eDual F 1 0) = 0 := lamCenter_eDual_lt ⟨0, by omega⟩
      rcases hne with ha0 | hc0
      · let A : Matrix (Fin 2) (Fin 2) F := !![a, 0; c, a⁻¹]
        have hdet : A.det = 1 := by
          simp [A, Matrix.det_fin_two_of, mul_inv_cancel₀ ha0]
        refine (restrictedIso_iff_of_two_lt hp).mpr ⟨A, 0, 1, by rw [hdet]; exact isUnit_one,
          one_ne_zero, by rw [mul_sympMat_one_mul_transpose, hdet], ?_, ?_, by rw [hdet]⟩
        · ext i
          fin_cases i <;>
            simp [A, h0c, Matrix.mulVec, dotProduct, Fin.sum_univ_two, frobeniusMat_apply, ha, hc']
        · simp [hc, h0c]
      · let A : Matrix (Fin 2) (Fin 2) F := !![a, -c⁻¹; c, 0]
        have hdet : A.det = 1 := by
          simp [A, Matrix.det_fin_two_of, inv_mul_cancel₀ hc0]
        refine (restrictedIso_iff_of_two_lt hp).mpr ⟨A, 0, 1, by rw [hdet]; exact isUnit_one,
          one_ne_zero, by rw [mul_sympMat_one_mul_transpose, hdet], ?_, ?_, by rw [hdet]⟩
        · ext i
          fin_cases i <;>
            simp [A, h0c, Matrix.mulVec, dotProduct, Fin.sum_univ_two, frobeniusMat_apply, ha, hc']
        · simp [hc, h0c]

end OddChar

/-! ### Classification for Characteristic `p = 2` -/

section CharTwo

private lemma charTwo_add_self {F : Type*} [CommRing F] [CharP F 2] (a : F) : a + a = 0 := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [← two_mul, h2, zero_mul]

private lemma charTwo_neg_eq {F : Type*} [CommRing F] [CharP F 2] (a : F) : -a = a := by
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, neg_add_eq_sub, sub_eq_add_neg]
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  calc
    -a + -a = -(2 * a) := by ring
    _ = 0 := by rw [h2, zero_mul, neg_zero]

/-- Classification of restricted Heisenberg Lie algebras in characteristic `p = 2` (valid for
every `m : ℕ`, including `m = 0` via the explicit nonvanishing condition `μ ≠ 0`). -/
theorem restrictedIso_iff_char_two {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {lam lam' : Module.Dual F (Heisenberg F m)} :
    RestrictedIso 2 F m lam lam' ↔
      ∃ (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F),
        IsUnit A.det ∧
        μ ≠ 0 ∧
        A * sympMat F m * Aᵀ = μ • sympMat F m ∧
        lamCenter lam = μ * lamCenter lam' ∧
        A.det ^ 2 = μ ^ (2 * m) ∧
        ∀ a : Fin (2 * m) → F,
          μ * dotProduct a (Matrix.diagonal (lamVec lam) *ᵥ a) +
              μ * dotProduct (partI a) (partII a) =
            dotProduct (a ᵥ* A) (Matrix.diagonal (lamVec lam') *ᵥ (a ᵥ* A)) +
              dotProduct (partI (a ᵥ* A)) (partII (a ᵥ* A)) +
              lamCenter lam' * (dotProduct a k) ^ 2 := by
  rw [restrictedIso_iff_exists_aut_pMapCoeff]
  constructor
  · rintro ⟨Ψ, hΨ⟩
    refine ⟨heisenbergAutMatrix Ψ, heisenbergAutVec Ψ, heisenbergAutScale Ψ,
      isUnit_det_heisenbergAutMatrix Ψ, heisenbergAutScale_ne_zero Ψ,
      heisenbergAutMatrix_mul_sympMat_mul_transpose Ψ, ?_,
      heisenbergAutMatrix_det_sq Ψ, ?_⟩
    · have hc := hΨ (eCenter F m)
      rw [pMapCoeff_of_eq_two, pMapCoeff_of_eq_two, vecPart_eCenter, eCenter_centerCoord,
        map_eCenter_eq_smul, vecPart_smul, vecPart_eCenter, smul_zero] at hc
      have hpart0 : dotProduct (partI (0 : Fin (2 * m) → F)) (partII (0 : Fin (2 * m) → F)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [partI_apply]
      have hcenter : (heisenbergAutScale Ψ • eCenter F m).centerCoord = heisenbergAutScale Ψ := by
        simp
      rw [hpart0, hcenter] at hc
      simp only [zero_dotProduct, one_pow, one_mul, zero_add, add_zero] at hc
      have hmul : lamCenter lam * heisenbergAutScale Ψ =
          (heisenbergAutScale Ψ * lamCenter lam') * heisenbergAutScale Ψ := by
        rw [hc]
        ring
      exact mul_right_cancel₀ (heisenbergAutScale_ne_zero Ψ) hmul
    · intro a
      have ha := hΨ (mkHeisenberg a 0)
      rw [pMapCoeff_of_eq_two, pMapCoeff_of_eq_two, vecPart_map_aut, centerCoord_map_aut,
        vecPart_mkHeisenberg, centerCoord_mkHeisenberg] at ha
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at ha
      calc
        heisenbergAutScale Ψ * dotProduct a (Matrix.diagonal (lamVec lam) *ᵥ a) +
            heisenbergAutScale Ψ * dotProduct (partI a) (partII a)
            = (dotProduct a (Matrix.diagonal (lamVec lam) *ᵥ a) +
                dotProduct (partI a) (partII a)) * heisenbergAutScale Ψ := by ring
        _ = dotProduct (a ᵥ* heisenbergAutMatrix Ψ)
                (Matrix.diagonal (lamVec lam') *ᵥ (a ᵥ* heisenbergAutMatrix Ψ)) +
              (dotProduct a (heisenbergAutVec Ψ)) ^ 2 * lamCenter lam' +
              dotProduct (partI (a ᵥ* heisenbergAutMatrix Ψ))
                (partII (a ᵥ* heisenbergAutMatrix Ψ)) := ha
        _ = dotProduct (a ᵥ* heisenbergAutMatrix Ψ)
                (Matrix.diagonal (lamVec lam') *ᵥ (a ᵥ* heisenbergAutMatrix Ψ)) +
              dotProduct (partI (a ᵥ* heisenbergAutMatrix Ψ))
                (partII (a ᵥ* heisenbergAutMatrix Ψ)) +
              lamCenter lam' * (dotProduct a (heisenbergAutVec Ψ)) ^ 2 := by ring
  · rintro ⟨A, k, μ, hA, hμ, hSymp, hcenter, _, hquad⟩
    let Ψ := heisenbergEquivOfMatrix A k μ hA hμ hSymp
    refine ⟨Ψ, fun x ↦ ?_⟩
    rw [heisenbergAutScale_heisenbergEquivOfMatrix, pMapCoeff_of_eq_two, pMapCoeff_of_eq_two,
      vecPart_heisenbergEquivOfMatrix, centerCoord_heisenbergEquivOfMatrix, add_pow_char, mul_pow]
    have hq := hquad (vecPart x)
    calc
      (dotProduct (vecPart x) (Matrix.diagonal (lamVec lam) *ᵥ vecPart x) +
          x.centerCoord ^ 2 * lamCenter lam +
          dotProduct (partI (vecPart x)) (partII (vecPart x))) * μ
          = (μ * dotProduct (vecPart x) (Matrix.diagonal (lamVec lam) *ᵥ vecPart x) +
              μ * dotProduct (partI (vecPart x)) (partII (vecPart x))) +
            x.centerCoord ^ 2 * (μ * lamCenter lam) := by ring
      _ = (dotProduct (vecPart x ᵥ* A)
              (Matrix.diagonal (lamVec lam') *ᵥ (vecPart x ᵥ* A)) +
            dotProduct (partI (vecPart x ᵥ* A)) (partII (vecPart x ᵥ* A)) +
            lamCenter lam' * dotProduct (vecPart x) k ^ 2) +
          x.centerCoord ^ 2 * (μ * (μ * lamCenter lam')) := by rw [hq, hcenter]
      _ = dotProduct (vecPart x ᵥ* A)
              (Matrix.diagonal (lamVec lam') *ᵥ (vecPart x ᵥ* A)) +
            (dotProduct (vecPart x) k ^ 2 + x.centerCoord ^ 2 * μ ^ 2) * lamCenter lam' +
            dotProduct (partI (vecPart x ᵥ* A)) (partII (vecPart x ᵥ* A)) := by ring

/-- Classification of restricted Heisenberg Lie algebras in characteristic `p = 2` for `m ≥ 1`,
where `μ ≠ 0` follows automatically from `IsUnit A.det` and `A.det ^ 2 = μ ^ (2 * m)`. -/
theorem restrictedIso_iff_char_two_pos {F : Type*} [Field F] [CharP F 2]
    {m : ℕ} (hm : 0 < m) {lam lam' : Module.Dual F (Heisenberg F m)} :
    RestrictedIso 2 F m lam lam' ↔
      ∃ (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F) (k : Fin (2 * m) → F) (μ : F),
        IsUnit A.det ∧
        A * sympMat F m * Aᵀ = μ • sympMat F m ∧
        lamCenter lam = μ * lamCenter lam' ∧
        A.det ^ 2 = μ ^ (2 * m) ∧
        ∀ a : Fin (2 * m) → F,
          μ * dotProduct a (Matrix.diagonal (lamVec lam) *ᵥ a) +
              μ * dotProduct (partI a) (partII a) =
            dotProduct (a ᵥ* A) (Matrix.diagonal (lamVec lam') *ᵥ (a ᵥ* A)) +
              dotProduct (partI (a ᵥ* A)) (partII (a ᵥ* A)) +
              lamCenter lam' * (dotProduct a k) ^ 2 := by
  rw [restrictedIso_iff_char_two]
  constructor
  · rintro ⟨A, k, μ, hA, _, hSymp, hcenter, hdet, hquad⟩
    exact ⟨A, k, μ, hA, hSymp, hcenter, hdet, hquad⟩
  · rintro ⟨A, k, μ, hA, hSymp, hcenter, hdet, hquad⟩
    exact ⟨A, k, μ, hA, ne_zero_of_isUnit_det_of_sq_eq_pow hm hA hdet, hSymp, hcenter, hdet, hquad⟩

/-- Over any field of characteristic `p = 2`, the 3-dimensional restricted Heisenberg Lie algebras
for `λ = 0` and `λ = e_3^*` are not isomorphic. -/
theorem not_restrictedIso_zero_eDual_two_char_two {F : Type*} [Field F] [CharP F 2] :
    ¬ RestrictedIso 2 F 1 0 (eDual F 1 2) := by
  intro h
  obtain ⟨_, _, μ, _, hμ, _, hcenter, _, _⟩ := restrictedIso_iff_char_two.mp h
  have h2 : lamCenter (eDual F 1 2) = 1 := lamCenter_eDual_last (F := F) (m := 1)
  rw [lamCenter_zero, h2, mul_one] at hcenter
  exact hμ hcenter.symm

private lemma exists_quad_root_char_two {F : Type*} [Field F] [IsAlgClosed F] [CharP F 2]
    (a b : F) : ∃ γ : F, a * γ ^ 2 + γ + b = 0 := by
  by_cases ha : a = 0
  · refine ⟨b, ?_⟩
    rw [ha, zero_mul, zero_add, charTwo_add_self]
  · let P : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C b
    have hcoeff : P.coeff 2 = a := by
      simp [P, Polynomial.coeff_X]
    have hdeg_le : (2 : WithBot ℕ) ≤ P.degree :=
      Polynomial.le_degree_of_ne_zero (by rw [hcoeff]; exact ha)
    have hdeg_ne : P.degree ≠ 0 := by
      intro h0
      rw [h0] at hdeg_le
      exact absurd hdeg_le (by decide)
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root P hdeg_ne
    refine ⟨γ, ?_⟩
    simpa [P, Polynomial.IsRoot.def] using hγ

/-- Over an algebraically closed field of characteristic `p = 2`, every 3-dimensional restricted
Heisenberg Lie algebra is isomorphic to either `λ = 0` or `λ = e_3^*`. -/
theorem classification_dim3_char_two (F : Type*) [Field F] [IsAlgClosed F] [CharP F 2]
    (lam : Module.Dual F (Heisenberg F 1)) :
    RestrictedIso 2 F 1 lam 0 ∨ RestrictedIso 2 F 1 lam (eDual F 1 2) := by
  by_cases hc : lamCenter lam ≠ 0
  · right
    let μ := lamCenter lam
    obtain ⟨k₀, hk₀⟩ := IsAlgClosed.exists_pow_nat_eq (μ * lamVec lam 0) (n := 2) (by omega)
    obtain ⟨k₁, hk₁⟩ := IsAlgClosed.exists_pow_nat_eq (μ * lamVec lam 1) (n := 2) (by omega)
    let A : Matrix (Fin 2) (Fin 2) F := !![μ, 0; 0, 1]
    have hdet : A.det = μ := by simp [A, Matrix.det_fin_two_of]
    have h2v : lamVec (eDual F 1 2) = 0 := lamVec_eDual_last (F := F) (m := 1)
    have h2c : lamCenter (eDual F 1 2) = 1 := lamCenter_eDual_last (F := F) (m := 1)
    refine restrictedIso_iff_char_two.mpr ⟨A, ![k₀, k₁], μ, by rw [hdet]; exact hc.isUnit, hc,
      by rw [mul_sympMat_one_mul_transpose, hdet], by rw [h2c, mul_one], by rw [hdet], ?_⟩
    intro a
    rw [h2v, h2c, Pi.zero_def, Matrix.diagonal_zero, Matrix.zero_mulVec, dotProduct_zero, zero_add,
      one_mul, dotProduct_diagonal_mulVec]
    have hsum1 : (∑ i : Fin (2 * 1), a i ^ 2 * lamVec lam i) =
        a 0 ^ 2 * lamVec lam 0 + a 1 ^ 2 * lamVec lam 1 := Fin.sum_univ_two _
    have hsum2 : (∑ i : Fin (2 * 1), a i * ![k₀, k₁] i) = a 0 * k₀ + a 1 * k₁ :=
      Fin.sum_univ_two _
    have hvm : ∀ j : Fin 2, (a ᵥ* A) j = a 0 * A 0 j + a 1 * A 1 j := fun j ↦
      Fin.sum_univ_two (fun i ↦ a i * A i j)
    have hpart : partI (m := 1) a ⬝ᵥ partII (m := 1) a = a 0 * a 1 := by
      simp [dotProduct, partI_apply, partII_apply]
    have hpartA : partI (m := 1) (a ᵥ* A) ⬝ᵥ partII (m := 1) (a ᵥ* A) =
        (a ᵥ* A) 0 * (a ᵥ* A) 1 := by
      simp [dotProduct, partI_apply, partII_apply]
    rw [hsum1, hpart, hpartA, hvm 0, hvm 1, dotProduct, hsum2, add_pow_char, mul_pow, mul_pow,
      hk₀, hk₁]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    ring
  · left
    push Not at hc
    obtain ⟨γ, hγ⟩ := exists_quad_root_char_two (lamVec lam 0) (lamVec lam 1)
    let A : Matrix (Fin 2) (Fin 2) F := !![1, lamVec lam 0; γ, 1 + lamVec lam 0 * γ]
    have hdet : A.det = 1 := by
      simp only [A, Matrix.det_fin_two_of]
      ring
    refine restrictedIso_iff_char_two.mpr ⟨A, 0, 1, by rw [hdet]; exact isUnit_one, one_ne_zero,
      by rw [mul_sympMat_one_mul_transpose, hdet], by simp [hc], by rw [hdet], ?_⟩
    intro a
    rw [lamVec_zero, lamCenter_zero, Pi.zero_def, Matrix.diagonal_zero, Matrix.zero_mulVec,
      dotProduct_zero, zero_add, zero_mul, add_zero, dotProduct_diagonal_mulVec]
    have hsum1 : (∑ i : Fin (2 * 1), a i ^ 2 * lamVec lam i) =
        a 0 ^ 2 * lamVec lam 0 + a 1 ^ 2 * lamVec lam 1 := Fin.sum_univ_two _
    have hvm : ∀ j : Fin 2, (a ᵥ* A) j = a 0 * A 0 j + a 1 * A 1 j := fun j ↦
      Fin.sum_univ_two (fun i ↦ a i * A i j)
    have hpart : partI (m := 1) a ⬝ᵥ partII (m := 1) a = a 0 * a 1 := by
      simp [dotProduct, partI_apply, partII_apply]
    have hpartA : partI (m := 1) (a ᵥ* A) ⬝ᵥ partII (m := 1) (a ᵥ* A) =
        (a ᵥ* A) 0 * (a ᵥ* A) 1 := by
      simp [dotProduct, partI_apply, partII_apply]
    rw [hsum1, hpart, hpartA, hvm 0, hvm 1]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    have hmid : lamVec lam 0 * γ + γ * lamVec lam 0 = 0 := by
      rw [mul_comm γ (lamVec lam 0), charTwo_add_self]
    have hquad2 : γ + lamVec lam 0 * γ ^ 2 = lamVec lam 1 := by
      have h1 : (γ + lamVec lam 0 * γ ^ 2) + lamVec lam 1 = 0 := by
        rw [← hγ]; ring
      have h2 := congrArg (· + lamVec lam 1) h1
      simpa [add_assoc, charTwo_add_self] using h2
    calc
      1 * (a 0 ^ 2 * lamVec lam 0 + a 1 ^ 2 * lamVec lam 1) + 1 * (a 0 * a 1)
          = a 0 ^ 2 * lamVec lam 0 + a 1 ^ 2 * (γ + lamVec lam 0 * γ ^ 2) +
              a 0 * a 1 * (1 + (lamVec lam 0 * γ + γ * lamVec lam 0)) := by
            rw [hquad2, hmid]
            ring
      _ = (a 0 * 1 + a 1 * γ) * (a 0 * lamVec lam 0 + a 1 * (1 + lamVec lam 0 * γ)) := by ring

end CharTwo

end Papers.arxiv_2402_14249
