module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gukyeong Bang, "The submodularity of the
   covolume function in global function fields", arXiv:2403.19453,
   https://arxiv.org/abs/2403.19453. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2403_19453.Basic

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Non-archimedean Orthogonality in Global Function Fields

Ultrametric orthogonality, non-archimedean orthogonal groups, exterior-power norm invariance,
subspace orthonormal bases, Hadamard's inequality, and transitivity up to homothety, proved under
standard Lean axioms.

## Main declarations

- `IsOrthogonal`, `IsOrthonormal`, `orthoGroup`, `specialOrthoGroup`, `IsOrthonormalBasisOf`.
- `isOrthonormal_cols_of_mem_orthoGroup`, `mem_orthoGroup_of_isOrthonormal`,
  `norm_exteriorPower_map_eq_of_mem_orthoGroup`, `norm_exteriorAlgebra_map_eq_of_mem_orthoGroup`,
  `norm_map_eq_of_isOrthonormal`, `exists_mem_specialOrthoGroup_cols_prefix`,
  `exists_isOrthonormalBasis_of_submodule`, `norm_ιMulti_append_le`, `norm_mul_ιMulti_le`,
  `exists_unit_smul_map_ιMulti_eq`.

## Source correspondence

Formalizes Section 2 of Gukyeong Bang, *The submodularity of the covolume function in global
function fields* (`arXiv:2403.19453`): Def. 2.1, Def. 2.2 & Rem. 2.3,
Lem. 2.4, Lem. 2.5, Cor. 2.6,
Lem. 2.7, Prop. 2.8,
Def. 2.9, Cor. 2.10, and Cor. 2.11.

## Formalization Notes

None.
-/
public section
noncomputable section
open scoped BigOperators Matrix NNReal Pointwise
namespace Papers.arxiv_2403_19453
open TauCeti TauCeti.FunctionField
section Orthogonality
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
/-- An indexed family `v : ι → V` is ultrametric-orthogonal if Parseval's identity
`‖∑ j, a j • v j‖ = sup_j ‖a j‖ * ‖v j‖` holds for every scalar tuple `a`. -/
def IsOrthogonal (ν : Place k K) {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ν.Completion V] (v : ι → V) : Prop :=
  ∀ a : ι → ν.Completion, ‖∑ j : ι, a j • v j‖ = ⨆ j : ι, ‖a j‖ * ‖v j‖
theorem isOrthogonal_iff (ν : Place k K) {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ν.Completion V] (v : ι → V) : IsOrthogonal ν v ↔
      ∀ a : ι → ν.Completion, ‖∑ j : ι, a j • v j‖ = ⨆ j : ι, ‖a j‖ * ‖v j‖ := Iff.rfl
/-- An orthogonal family of unit vectors. -/
def IsOrthonormal (ν : Place k K) {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ν.Completion V] (v : ι → V) : Prop :=
  IsOrthogonal ν v ∧ ∀ j : ι, ‖v j‖ = 1
theorem isOrthonormal_iff (ν : Place k K) {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ν.Completion V] (v : ι → V) :
    IsOrthonormal ν v ↔ IsOrthogonal ν v ∧ ∀ j : ι, ‖v j‖ = 1 := Iff.rfl
/-- An ultrametric-orthogonal family of nonzero vectors is linearly independent over `K_ν`. -/
theorem IsOrthogonal.linearIndependent {ν : Place k K} {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ν.Completion V] {v : ι → V} (hv : IsOrthogonal ν v)
    (hne : ∀ j : ι, v j ≠ 0) : LinearIndependent ν.Completion v := by
  rw [Fintype.linearIndependent_iff]; intro a ha j
  have hsup : (⨆ l : ι, ‖a l‖ * ‖v l‖) = 0 := by rw [← hv a, ha, norm_zero]
  have hle : ‖a j‖ * ‖v j‖ ≤ 0 := hsup ▸ le_ciSup (Finite.bddAbove_range fun l ↦ ‖a l‖ * ‖v l‖) j
  have hge : 0 ≤ ‖a j‖ * ‖v j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases mul_eq_zero.mp (le_antisymm hle hge) with haj | hvj
  · exact norm_eq_zero.mp haj
  · exact False.elim ((hne j) (norm_eq_zero.mp hvj))
/-- Every orthonormal family is linearly independent over `K_ν`. -/
theorem IsOrthonormal.linearIndependent {ν : Place k K} {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ν.Completion V] {v : ι → V} (hv : IsOrthonormal ν v) :
    LinearIndependent ν.Completion v :=
  hv.1.linearIndependent fun j ↦ norm_pos_iff.mp (by rw [hv.2 j]; exact zero_lt_one)
private lemma norm_stdBasis (ν : Place k K) (n : ℕ) (j : Fin n) : ‖stdBasis ν n j‖ = 1 := by
  rw [Pi.norm_def]
  change ((Finset.univ.sup fun i : Fin n ↦ ‖stdBasis ν n j i‖₊ : ℝ≥0) : ℝ) = 1
  have hsup : (Finset.univ.sup fun i : Fin n ↦ ‖stdBasis ν n j i‖₊) = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · by_cases hij : i = j <;> simp [hij, stdBasis_apply]
    · exact le_trans (by simp [stdBasis_apply])
        (Finset.le_sup (f := fun i : Fin n ↦ ‖stdBasis ν n j i‖₊) (Finset.mem_univ j))
  rw [hsup, NNReal.coe_one]
/-- The standard basis of `K_ν^n` is orthonormal. -/
theorem isOrthonormal_stdBasis (ν : Place k K) (n : ℕ) : IsOrthonormal ν (stdBasis ν n) := by
  refine ⟨fun a ↦ ?_, norm_stdBasis ν n⟩
  have hsum : (∑ j : Fin n, a j • stdBasis ν n j) = a := by
    ext i; simp [stdBasis_apply, Finset.sum_apply, Pi.single_apply]
  rw [hsum]; simp_rw [norm_stdBasis ν n, mul_one]
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · rw [Subsingleton.elim a 0, norm_zero, Real.iSup_of_isEmpty]
  · refine le_antisymm ?_ (ciSup_le fun j ↦ norm_le_pi_norm a j)
    obtain ⟨⟨j, hj⟩, -⟩ := IsGreatest.pi_norm a
    rw [← hj]; exact le_ciSup (Finite.bddAbove_range fun l : Fin n ↦ ‖a l‖) j
/-- Every matrix with entries in `𝒪_ν` has `‖det A‖ ≤ 1`. -/
theorem norm_det_le_one_of_mem_integers (ν : Place k K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ν.Completion)
    (hA : ∀ i j, A i j ∈ ν.completionPlace.integers) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ν.Completion)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hprod : ‖∏ i : Fin m, A (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ (mem_completionIntegers_iff_norm_le_one ν _).mp (hA (σ i) i)
  exact (mul_le_mul_of_nonneg_right hsgn (norm_nonneg _)).trans (by simpa using hprod)
/-- Every `r × r` minor of a matrix with entries in `𝒪_ν` has norm `≤ 1`. -/
theorem norm_submatrix_det_le_one_of_mem_integers (ν : Place k K) {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ν.Completion) (hA : ∀ i j, A i j ∈ ν.completionPlace.integers)
    (row : Fin r → Fin m) (col : Fin r → Fin n) : ‖(A.submatrix row col).det‖ ≤ 1 :=
  norm_det_le_one_of_mem_integers ν _ fun i j ↦ hA (row i) (col j)
/-- A matrix with entries in `𝒪_ν` maps vectors to vectors of at most the same norm. -/
theorem norm_mulVec_le_of_mem_integers (ν : Place k K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ν.Completion) (hA : ∀ i j, A i j ∈ ν.completionPlace.integers)
    (x : Fin n → ν.Completion) : ‖A.mulVec x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]; intro i
  rw [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun j _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul ((mem_completionIntegers_iff_norm_le_one ν _).mp (hA i j))
    (norm_le_pi_norm x j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
/-- The non-archimedean orthogonal group `O_n(K_ν) = {A ∈ M_n(𝒪_ν) | ‖det A‖ = 1}` as a subgroup
of `GL_n(K_ν)`. -/
def orthoGroup (ν : Place k K) (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ν.Completion) where
  carrier := { g | (∀ i j, (g : Matrix (Fin n) (Fin n) ν.Completion) i j ∈
    ν.completionPlace.integers) ∧ ‖(g : Matrix (Fin n) (Fin n) ν.Completion).det‖ = 1 }
  mul_mem' := by
    rintro a b ⟨ha_int, ha_det⟩ ⟨hb_int, hb_det⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
      exact sum_mem fun l _ ↦ mul_mem (ha_int i l) (hb_int l j)
    · rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, norm_mul, ha_det, hb_det, mul_one]
  one_mem' := ⟨fun i j ↦ by
    rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
    split_ifs <;> simp [one_mem, zero_mem], by simp⟩
  inv_mem' := by
    rintro g ⟨hg_int, hg_det⟩
    let A : Matrix (Fin n) (Fin n) ν.Completion := g
    have hdet_ne : A.det ≠ 0 := norm_pos_iff.mp (by rw [hg_det]; exact zero_lt_one)
    have hadj : ∀ i j, A.adjugate i j ∈ ν.completionPlace.integers := fun i j ↦ by
      rw [Matrix.adjugate_apply]
      refine (mem_completionIntegers_iff_norm_le_one ν _).mpr ?_
      rw [Matrix.det_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, norm_mul]
      have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ν.Completion)‖ ≤ 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hprod : ‖∏ l : Fin n, A.updateRow j (Pi.single i (1 : ν.Completion)) (σ l) l‖ ≤
          1 := by
        rw [norm_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_
        by_cases hσ : σ l = j
        · simp [hσ, Pi.single_apply]; split_ifs <;> simp
        · have hmem := (mem_completionIntegers_iff_norm_le_one ν _).mp (hg_int (σ l) l)
          simpa [Matrix.updateRow_apply, hσ, A] using hmem
      exact (mul_le_mul_of_nonneg_right hsgn (norm_nonneg _)).trans (by simpa using hprod)
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.coe_inv]
      change A⁻¹ i j ∈ ν.completionPlace.integers
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      exact mul_mem
        ((mem_completionIntegers_iff_norm_le_one ν _).mpr (by rw [norm_inv, hg_det, inv_one]))
        (hadj i j)
    · rw [Matrix.GeneralLinearGroup.coe_inv]
      change ‖A⁻¹.det‖ = 1
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hg_det, inv_one]
/-- The non-archimedean special orthogonal group `SO_n(K_ν) = O_n(K_ν) ∩ SL_n(K_ν)`. -/
def specialOrthoGroup (ν : Place k K) (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ν.Completion) where
  carrier := { g | g ∈ orthoGroup ν n ∧ (g : Matrix (Fin n) (Fin n) ν.Completion).det = 1 }
  mul_mem' := by
    rintro a b ⟨ha, had⟩ ⟨hb, hbd⟩
    exact ⟨(orthoGroup ν n).mul_mem ha hb, by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, had, hbd, mul_one]⟩
  one_mem' := ⟨(orthoGroup ν n).one_mem, by simp⟩
  inv_mem' := by
    rintro g ⟨hg, hgd⟩
    refine ⟨(orthoGroup ν n).inv_mem hg, ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_inv]
    change (g : Matrix (Fin n) (Fin n) ν.Completion)⁻¹.det = 1
    rw [Matrix.det_nonsing_inv, hgd]; simp
/-- `SO_n(K_ν)` is a subgroup of `O_n(K_ν)`. -/
theorem specialOrthoGroup_le_orthoGroup (ν : Place k K) (n : ℕ) :
    specialOrthoGroup ν n ≤ orthoGroup ν n := fun _ h ↦ h.1
theorem mem_orthoGroup_iff (ν : Place k K) {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ν.Completion) :
    g ∈ orthoGroup ν n ↔
      (∀ i j, (g : Matrix (Fin n) (Fin n) ν.Completion) i j ∈ ν.completionPlace.integers) ∧
        ‖(g : Matrix (Fin n) (Fin n) ν.Completion).det‖ = 1 := Iff.rfl
theorem mem_specialOrthoGroup_iff (ν : Place k K) {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ν.Completion) :
    g ∈ specialOrthoGroup ν n ↔
      (∀ i j, (g : Matrix (Fin n) (Fin n) ν.Completion) i j ∈ ν.completionPlace.integers) ∧
        (g : Matrix (Fin n) (Fin n) ν.Completion).det = 1 :=
  ⟨fun ⟨hg, hdet⟩ ↦ ⟨hg.1, hdet⟩, fun ⟨hint, hdet⟩ ↦ ⟨⟨hint, by rw [hdet, norm_one]⟩, hdet⟩⟩
/-- Construct an element of `GL_n(K_ν)` in `O_n(K_ν)` from a matrix over `𝒪_ν` with
`‖det A‖ = 1`. -/
def orthoGroup.mk (ν : Place k K) {n : ℕ} (A : Matrix (Fin n) (Fin n) ν.Completion)
    (hA : ∀ i j, A i j ∈ ν.completionPlace.integers) (hdet : ‖A.det‖ = 1) :
    orthoGroup ν n :=
  ⟨Matrix.GeneralLinearGroup.mk'' A (isUnit_iff_ne_zero.mpr
    (norm_pos_iff.mp (by rw [hdet]; exact zero_lt_one))), ⟨hA, hdet⟩⟩
@[simp] theorem orthoGroup.coe_mk (ν : Place k K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ν.Completion) (hA : ∀ i j, A i j ∈ ν.completionPlace.integers)
    (hdet : ‖A.det‖ = 1) : ((orthoGroup.mk ν A hA hdet :
      Matrix.GeneralLinearGroup (Fin n) ν.Completion) :
      Matrix (Fin n) (Fin n) ν.Completion) = A := by rfl
/-- The transpose of any matrix in `O_n(K_ν)` belongs to `O_n(K_ν)`. -/
theorem exists_transpose_mem_orthoGroup (ν : Place k K) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ν.Completion} (hg : g ∈ orthoGroup ν n) :
    ∃ g' ∈ orthoGroup ν n,
      (g' : Matrix (Fin n) (Fin n) ν.Completion) =
        (g : Matrix (Fin n) (Fin n) ν.Completion).transpose := by
  have hdet : ‖(g : Matrix (Fin n) (Fin n) ν.Completion).transpose.det‖ = 1 := by
    rw [Matrix.det_transpose]; exact hg.2
  exact ⟨(orthoGroup.mk ν (g : Matrix (Fin n) (Fin n) ν.Completion).transpose
    (fun i j ↦ hg.1 j i) hdet).1, (orthoGroup.mk ν _ _ hdet).2, rfl⟩

/-- `O_n(K_ν)` acts isometrically on `K_ν^n`. -/
theorem norm_mulVec_eq_of_mem_orthoGroup (ν : Place k K) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ν.Completion} (hg : g ∈ orthoGroup ν n)
    (x : Fin n → ν.Completion) :
    ‖(g : Matrix (Fin n) (Fin n) ν.Completion).mulVec x‖ = ‖x‖ := by
  refine le_antisymm (norm_mulVec_le_of_mem_integers ν _ hg.1 x) ?_
  have hinv := norm_mulVec_le_of_mem_integers ν _ ((orthoGroup ν n).inv_mem hg).1
    ((g : Matrix (Fin n) (Fin n) ν.Completion).mulVec x)
  have hcoe : (↑(g⁻¹) : Matrix (Fin n) (Fin n) ν.Completion).mulVec
      ((g : Matrix (Fin n) (Fin n) ν.Completion).mulVec x) = x := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.mulVec_mulVec]
    have hu : IsUnit (g : Matrix (Fin n) (Fin n) ν.Completion).det :=
      isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [hg.2]; exact zero_lt_one))
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rwa [hcoe] at hinv

/-- For `g ∈ O_n(K_ν)`, the columns of `g` form an orthonormal basis of `K_ν^n`. -/
theorem isOrthonormal_cols_of_mem_orthoGroup (ν : Place k K) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ν.Completion} (hg : g ∈ orthoGroup ν n) :
    IsOrthonormal ν (fun j i ↦ (g : Matrix (Fin n) (Fin n) ν.Completion) i j) := by
  have hcol : ∀ j : Fin n, (fun i ↦ (g : Matrix (Fin n) (Fin n) ν.Completion) i j) =
      (g : Matrix (Fin n) (Fin n) ν.Completion).mulVec (stdBasis ν n j) := fun j ↦ by
    ext i; simp [stdBasis_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨fun a ↦ ?_, fun j ↦ ?_⟩
  · have hsum : (∑ j : Fin n, a j • fun i ↦ (g : Matrix (Fin n) (Fin n) ν.Completion) i j) =
        (g : Matrix (Fin n) (Fin n) ν.Completion).mulVec a := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum, norm_mulVec_eq_of_mem_orthoGroup ν hg]
    have h1 := (isOrthonormal_stdBasis ν n).1 a
    have hsum_e : (∑ j : Fin n, a j • stdBasis ν n j) = a := by
      ext i; simp [stdBasis_apply, Finset.sum_apply, Pi.single_apply]
    rw [hsum_e] at h1
    rw [h1]; refine iSup_congr fun j ↦ ?_
    dsimp only; rw [hcol j, norm_mulVec_eq_of_mem_orthoGroup ν hg, (isOrthonormal_stdBasis ν n).2 j]
  · dsimp only; rw [hcol j, norm_mulVec_eq_of_mem_orthoGroup ν hg, (isOrthonormal_stdBasis ν n).2 j]

/-- Converse characterization of `O_n(K_ν)`: if `v : Fin n → Fin n → K_ν` is an orthonormal
basis of `K_ν^n`, then the matrix with columns `v` belongs to `O_n(K_ν)`. -/
theorem mem_orthoGroup_of_isOrthonormal (ν : Place k K) {n : ℕ}
    {v : Fin n → Fin n → ν.Completion} (hv : IsOrthonormal ν v) :
    ∃ g ∈ orthoGroup ν n, (g : Matrix (Fin n) (Fin n) ν.Completion) = (Matrix.of v).transpose := by
  let V : Matrix (Fin n) (Fin n) ν.Completion := (Matrix.of v).transpose
  have hV_int : ∀ i j, V i j ∈ ν.completionPlace.integers := fun i j ↦
    (mem_completionIntegers_iff_norm_le_one ν _).mpr
      ((norm_le_pi_norm (v j) i).trans (hv.2 j).le)
  have hV_mulVec : ∀ x : Fin n → ν.Completion, V.mulVec x = ∑ j : Fin n, x j • v j := fun x ↦ by
    ext i; simp [V, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hV_norm : ∀ x : Fin n → ν.Completion, ‖V.mulVec x‖ = ‖x‖ := fun x ↦ by
    rw [hV_mulVec, hv.1 x]
    simp_rw [hv.2, mul_one]
    rcases isEmpty_or_nonempty (Fin n) with hempty | hne
    · rw [Subsingleton.elim x 0, norm_zero, Real.iSup_of_isEmpty]
    · refine le_antisymm (ciSup_le fun j ↦ norm_le_pi_norm x j) ?_
      obtain ⟨⟨j, hj⟩, -⟩ := IsGreatest.pi_norm x
      rw [← hj]; exact le_ciSup (Finite.bddAbove_range fun l : Fin n ↦ ‖x l‖) j
  have hV_det_ne : V.det ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc0, hVc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hnorm : ‖c‖ = 0 := by rw [← hV_norm c, hVc, norm_zero]
    exact hc0 (norm_eq_zero.mp hnorm)
  have hV_u : IsUnit V.det := isUnit_iff_ne_zero.mpr hV_det_ne
  have hVinv_int : ∀ i j, V⁻¹ i j ∈ ν.completionPlace.integers := fun i j ↦ by
    have hcol : ‖V⁻¹.mulVec (stdBasis ν n j)‖ = 1 := by
      have := hV_norm (V⁻¹.mulVec (stdBasis ν n j))
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_u, Matrix.one_mulVec,
        (isOrthonormal_stdBasis ν n).2 j, eq_comm] at this
    have hent : V⁻¹ i j = (V⁻¹.mulVec (stdBasis ν n j)) i := by
      simp [stdBasis_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hent, mem_completionIntegers_iff_norm_le_one]
    exact (norm_le_pi_norm _ i).trans hcol.le
  have hdet_le1 : ‖V.det‖ ≤ 1 := norm_det_le_one_of_mem_integers ν V hV_int
  have hdet_le2 : ‖V⁻¹.det‖ ≤ 1 := norm_det_le_one_of_mem_integers ν V⁻¹ hVinv_int
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv] at hdet_le2
  have hpos : 0 < ‖V.det‖ := norm_pos_iff.mpr hV_det_ne
  have hdet_eq : ‖V.det‖ = 1 := le_antisymm hdet_le1 ((inv_le_one₀ hpos).mp hdet_le2)
  exact ⟨Matrix.GeneralLinearGroup.mk'' V hV_u, ⟨hV_int, hdet_eq⟩, rfl⟩

private lemma repr_stdExteriorBasis_ιMulti (ν : Place k K) {n i : ℕ}
    (x : Fin i → Fin n → ν.Completion) (s : Set.powersetCard (Fin n) i) :
    (stdExteriorBasis ν n i).repr (exteriorPower.ιMulti ν.Completion i x) s =
      TauCeti.plucker x s :=
  (TauCeti.plucker_eq_repr_ιMulti x s).symm

private lemma stdExteriorBasis_apply_eq (ν : Place k K) (n i : ℕ)
    (s : Set.powersetCard (Fin n) i) :
    stdExteriorBasis ν n i s = exteriorPower.ιMulti ν.Completion i
      (stdBasis ν n ∘ Set.powersetCard.ofFinEmbEquiv.symm s) :=
  show (stdBasis ν n).exteriorPower i s = _ by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]

private lemma repr_stdExteriorBasis_map_stdBasis (ν : Place k K) {n i : ℕ}
    (A : Matrix (Fin n) (Fin n) ν.Completion) (s t : Set.powersetCard (Fin n) i) :
    (stdExteriorBasis ν n i).repr
        (exteriorPower.map i A.mulVecLin (stdExteriorBasis ν n i s)) t =
      (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm t)
        (Set.powersetCard.ofFinEmbEquiv.symm s)).det := by
  have h1 : exteriorPower.map i A.mulVecLin (stdExteriorBasis ν n i s) =
      exteriorPower.ιMulti ν.Completion i
        (A.mulVecLin ∘ stdBasis ν n ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    rw [stdExteriorBasis_apply_eq, exteriorPower.map_apply_ιMulti]
  rw [h1, repr_stdExteriorBasis_ιMulti, TauCeti.plucker_apply, ← Matrix.det_transpose]
  congr 1; ext p q
  simp [stdBasis_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A matrix with entries in `𝒪_ν` does not increase the max-norm on `⋀^i (K_ν^n)`. -/
theorem norm_exteriorPower_map_le_of_mem_integers (ν : Place k K) {n i : ℕ}
    (A : Matrix (Fin n) (Fin n) ν.Completion) (hA : ∀ r s, A r s ∈ ν.completionPlace.integers)
    (v : ⋀[ν.Completion]^i (Fin n → ν.Completion)) :
    ‖exteriorPower.map i A.mulVecLin v‖ ≤ ‖v‖ := by
  have hbasis : ∀ s : Set.powersetCard (Fin n) i,
      ‖exteriorPower.map i A.mulVecLin (stdExteriorBasis ν n i s)‖ ≤ 1 := fun s ↦ by
    rw [norm_exteriorPower_eq_sup]
    have _ : Nonempty (Set.powersetCard (Fin n) i) := ⟨s⟩
    refine ciSup_le fun t ↦ ?_
    rw [repr_stdExteriorBasis_map_stdBasis]
    exact norm_submatrix_det_le_one_of_mem_integers ν A hA _ _
  have hv_sum : v = ∑ s : Set.powersetCard (Fin n) i,
      (stdExteriorBasis ν n i).repr v s • stdExteriorBasis ν n i s :=
    ((stdExteriorBasis ν n i).sum_repr v).symm
  conv_lhs => rw [hv_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun s _ ↦ ?_
  rw [map_smul, norm_smul]
  exact (mul_le_mul
    (by rw [norm_exteriorPower_eq_sup]
        have _ : Nonempty (Set.powersetCard (Fin n) i) := ⟨s⟩
        exact le_ciSup (Finite.bddAbove_range fun r ↦ ‖(stdExteriorBasis ν n i).repr v r‖) s)
    (hbasis s) (norm_nonneg _) (norm_nonneg v)).trans_eq (mul_one _)

/-- `O_n(K_ν)` preserves the max-norm on `⋀^i (K_ν^n)`. -/
theorem norm_exteriorPower_map_eq_of_mem_orthoGroup (ν : Place k K) {n i : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ν.Completion} (hg : g ∈ orthoGroup ν n)
    (v : ⋀[ν.Completion]^i (Fin n → ν.Completion)) :
    ‖exteriorPower.map i (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin v‖ = ‖v‖ := by
  refine le_antisymm (norm_exteriorPower_map_le_of_mem_integers ν _ hg.1 v) ?_
  have hinv := norm_exteriorPower_map_le_of_mem_integers ν _ ((orthoGroup ν n).inv_mem hg).1
    (exteriorPower.map i (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin v)
  have hid : exteriorPower.map i (↑(g⁻¹) : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
      (exteriorPower.map i (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin v) = v := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have hlin : (↑(g⁻¹) : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin.comp
        (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin = LinearMap.id := by
      ext x j
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        LinearMap.id_apply, Matrix.GeneralLinearGroup.coe_inv]
      have hu : IsUnit (g : Matrix (Fin n) (Fin n) ν.Completion).det :=
        isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [hg.2]; exact zero_lt_one))
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [hlin, exteriorPower.map_id]; rfl
  rwa [hid] at hinv

/-- A matrix over `𝒪_ν` does not increase the max-norm on `ExteriorAlgebra K_ν (K_ν^n)`. -/
theorem norm_exteriorAlgebra_map_le_of_mem_integers (ν : Place k K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ν.Completion) (hA : ∀ r s, A r s ∈ ν.completionPlace.integers)
    (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) :
    ‖ExteriorAlgebra.map A.mulVecLin v‖ ≤ ‖v‖ := by
  have hbasis : ∀ s : Finset (Fin n),
      ‖ExteriorAlgebra.map A.mulVecLin (stdExteriorAlgBasis ν n s)‖ ≤ 1 := fun s ↦ by
    let s_pc : Set.powersetCard (Fin n) s.card := ⟨s, rfl⟩
    have heq : ((stdExteriorBasis ν n s.card s_pc :
        ⋀[ν.Completion]^s.card (Fin n → ν.Completion)) :
        ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) = stdExteriorAlgBasis ν n s := by
      change ((stdBasis ν n).exteriorPower s.card s_pc : _) =
        (stdBasis ν n).ExteriorAlgebra s_pc.1
      rw [ExteriorAlgebra.basis_eq_coe_basis (stdBasis ν n) s_pc]
    let u_s : Fin s.card → Fin n → ν.Completion :=
      stdBasis ν n ∘ Set.powersetCard.ofFinEmbEquiv.symm s_pc
    have hbas_eq : stdExteriorBasis ν n s.card s_pc =
        exteriorPower.ιMulti ν.Completion s.card u_s :=
      stdExteriorBasis_apply_eq ν n s.card s_pc
    have hmap : ExteriorAlgebra.map A.mulVecLin (stdExteriorAlgBasis ν n s) =
        (exteriorPower.map s.card A.mulVecLin (stdExteriorBasis ν n s.card s_pc) :
          ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) := by
      rw [← heq, hbas_eq, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
        exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe]
    rw [hmap]
    change ‖exteriorPower.map s.card A.mulVecLin (stdExteriorBasis ν n s.card s_pc)‖ ≤ 1
    refine (norm_exteriorPower_map_le_of_mem_integers ν A hA _).trans ?_
    have _ : Nonempty (Set.powersetCard (Fin n) s.card) := ⟨s_pc⟩
    rw [norm_exteriorPower_eq_sup]; refine ciSup_le fun t ↦ ?_
    rw [Module.Basis.repr_self]; by_cases hts : s_pc = t
    · simp [hts]
    · simp [hts]
  have hv_sum : v = ∑ s : Finset (Fin n),
      (stdExteriorAlgBasis ν n).repr v s • stdExteriorAlgBasis ν n s :=
    ((stdExteriorAlgBasis ν n).sum_repr v).symm
  conv_lhs => rw [hv_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun s _ ↦ ?_
  rw [map_smul, norm_smul]
  exact (mul_le_mul
    (by rw [norm_exteriorAlgebra_eq]
        exact le_ciSup (Finite.bddAbove_range fun t ↦ ‖(stdExteriorAlgBasis ν n).repr v t‖) s)
    (hbasis s) (norm_nonneg _) (norm_nonneg v)).trans_eq (mul_one _)

/-- `O_n(K_ν)` preserves the max-norm on `ExteriorAlgebra K_ν (K_ν^n)`. -/
theorem norm_exteriorAlgebra_map_eq_of_mem_orthoGroup (ν : Place k K) {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ν.Completion} (hg : g ∈ orthoGroup ν n)
    (v : ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) :
    ‖ExteriorAlgebra.map (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin v‖ = ‖v‖ := by
  refine le_antisymm (norm_exteriorAlgebra_map_le_of_mem_integers ν _ hg.1 v) ?_
  have hinv := norm_exteriorAlgebra_map_le_of_mem_integers ν _ ((orthoGroup ν n).inv_mem hg).1
    (ExteriorAlgebra.map (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin v)
  have hid : ExteriorAlgebra.map (↑(g⁻¹) : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
      (ExteriorAlgebra.map (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin v) = v := by
    have hcomp : (ExteriorAlgebra.map (↑(g⁻¹) :
        Matrix (Fin n) (Fin n) ν.Completion).mulVecLin).comp
        (ExteriorAlgebra.map (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin) =
        AlgHom.id ν.Completion _ := by
      apply ExteriorAlgebra.hom_ext; apply LinearMap.ext; intro x
      change ExteriorAlgebra.map (↑(g⁻¹) : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
        (ExteriorAlgebra.map (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
          (ExteriorAlgebra.ι ν.Completion x)) = ExteriorAlgebra.ι ν.Completion x
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.GeneralLinearGroup.coe_inv, Matrix.mulVec_mulVec]
      have hu : IsUnit (g : Matrix (Fin n) (Fin n) ν.Completion).det :=
        isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [hg.2]; exact zero_lt_one))
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    exact AlgHom.congr_fun hcomp v
  rwa [hid] at hinv

/-- If `v : Fin n → K_ν^n` is an orthonormal basis of `K_ν^n` and `g` is the matrix with
columns `v`, then `‖g • w‖ = ‖w‖` for all `w ∈ ⋀^i (K_ν^n)`. -/
theorem norm_map_eq_of_isOrthonormal (ν : Place k K) {n i : ℕ}
    {v : Fin n → Fin n → ν.Completion} (hv : IsOrthonormal ν v)
    (w : ⋀[ν.Completion]^i (Fin n → ν.Completion)) :
    ‖exteriorPower.map i (Matrix.of v).transpose.mulVecLin w‖ = ‖w‖ := by
  obtain ⟨g, hg, hgv⟩ := mem_orthoGroup_of_isOrthonormal ν hv
  simpa [hgv] using norm_exteriorPower_map_eq_of_mem_orthoGroup ν hg w

/-- For `i < n`, unit vectors `v₀, ..., v_{i-1} ∈ K_ν^n` with `‖v₀ ∧ ⋯ ∧ v_{i-1}‖ = 1` extend to a
matrix `g ∈ SO_n(K_ν)` whose first `i` columns are `v₀, ..., v_{i-1}`. -/
theorem exists_mem_specialOrthoGroup_cols_prefix (ν : Place k K) {n i : ℕ} (hin : i < n)
    {v : Fin i → Fin n → ν.Completion} (hnorm : ∀ j : Fin i, ‖v j‖ = 1)
    (hwedge : ‖exteriorPower.ιMulti ν.Completion i v‖ = 1) :
    ∃ g ∈ specialOrthoGroup ν n, ∀ j : Fin i,
      (fun r ↦ (g : Matrix (Fin n) (Fin n) ν.Completion) r ⟨j.1, lt_trans j.2 hin⟩) = v j := by
  classical
  have hne_pc : (Finset.powersetCard i (Finset.univ : Finset (Fin n))).Nonempty :=
    ⟨Finset.image (fun j : Fin i ↦ ⟨j.1, lt_trans j.2 hin⟩) Finset.univ, by
      rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by simpa using h),
        Finset.card_fin]⟩
  obtain ⟨I₀_fin, hI₀_mem⟩ := hne_pc
  let _ : Nonempty (Set.powersetCard (Fin n) i) :=
    ⟨⟨I₀_fin, (Finset.mem_powersetCard.mp hI₀_mem).2⟩⟩
  obtain ⟨I₀, hI₀_max⟩ := Finite.exists_max
    (fun s : Set.powersetCard (Fin n) i ↦ ‖TauCeti.plucker v s‖)
  have hpl_I₀ : ‖TauCeti.plucker v I₀‖ = 1 := by
    have hsup : (⨆ s : Set.powersetCard (Fin n) i, ‖TauCeti.plucker v s‖) =
        ‖TauCeti.plucker v I₀‖ :=
      le_antisymm (ciSup_le hI₀_max)
        (le_ciSup (Finite.bddAbove_range fun s ↦ ‖TauCeti.plucker v s‖) I₀)
    rwa [norm_ιMulti_eq_iSup_plucker, hsup] at hwedge
  let I₀c : Finset (Fin n) := Finset.univ \ I₀.1
  have hcard_c : I₀c.card = n - i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      I₀.2]
  let e_c : Fin (n - i) ↪ Fin n := (Finset.orderEmbOfFin I₀c hcard_c).toEmbedding
  have he_c_mem : ∀ α : Fin (n - i), e_c α ∉ I₀.1 := fun α hmem ↦ by
    have := Finset.orderEmbOfFin_mem I₀c hcard_c α
    exact (Finset.mem_sdiff.mp this).2 hmem
  let e_I₀ : Fin i ↪ Fin n := (Set.powersetCard.ofFinEmbEquiv.symm I₀).toEmbedding
  have he_I₀_mem : ∀ j : Fin i, e_I₀ j ∈ I₀.1 := fun j ↦
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I₀ _).mp ⟨j, rfl⟩
  have hdisj_e : ∀ j : Fin i, ∀ α : Fin (n - i), e_I₀ j ≠ e_c α := fun j α h ↦
    he_c_mem α (h ▸ he_I₀_mem j)
  have he_bij : Function.Bijective (Sum.elim e_I₀ e_c) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨e_I₀.injective.sumElim e_c.injective hdisj_e, by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
          Nat.add_sub_of_le hin.le]⟩
  let σ_col : Fin i ⊕ Fin (n - i) ≃ Fin n := Equiv.ofBijective _ he_bij
  let w_raw : Fin (i + (n - i)) → Fin n → ν.Completion :=
    Fin.append v (fun α ↦ stdBasis ν n (e_c α))
  let w₀ : Fin n → Fin n → ν.Completion := w_raw ∘ Fin.cast (Nat.add_sub_cancel' hin.le).symm
  have hdet_w₀ : ‖(Matrix.of w₀).det‖ = 1 := by
    let M₁ : Matrix (Fin i ⊕ Fin (n - i)) (Fin i ⊕ Fin (n - i)) ν.Completion :=
      Matrix.of fun a b ↦ w_raw (finSumFinEquiv a) (σ_col b)
    have hM₁_blocks : M₁ = Matrix.fromBlocks
        (Matrix.of fun j l ↦ v j (e_I₀ l))
        (Matrix.of fun j β ↦ v j (e_c β))
        0
        (1 : Matrix (Fin (n - i)) (Fin (n - i)) ν.Completion) := by
      ext a b
      rcases a with j | α <;> rcases b with l | β
      · simp [M₁, w_raw, σ_col]
      · simp [M₁, w_raw, σ_col]
      · simp [M₁, w_raw, σ_col, stdBasis_apply, (hdisj_e l α).symm]
      · simp [M₁, w_raw, σ_col, stdBasis_apply, Matrix.one_apply, Pi.single_apply,
          e_c.injective.eq_iff, eq_comm]
    have hM₁_det : M₁.det = TauCeti.plucker v I₀ := by
      rw [hM₁_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, TauCeti.plucker_apply]
      rfl
    let τ : Fin n ≃ Fin i ⊕ Fin (n - i) :=
      (Equiv.cast (congrArg Fin (Nat.add_sub_cancel' hin.le).symm)).trans finSumFinEquiv.symm
    have hM₀_eq : Matrix.of w₀ = M₁.submatrix τ σ_col.symm := by
      ext a b
      have hval : ∀ {p q} (h : p = q) (x : Fin p), (cast (congrArg Fin h) x).1 = x.1 := by
        rintro p q rfl x; rfl
      have hτ : finSumFinEquiv (τ a) = Fin.cast (Nat.add_sub_cancel' hin.le).symm a := by
        dsimp [τ]; simp only [Equiv.apply_symm_apply]
        exact Fin.ext (by rw [hval (Nat.add_sub_cancel' hin.le).symm a]; rfl)
      simp only [Matrix.of_apply, w₀, Function.comp_apply, Matrix.submatrix_apply, M₁,
        Equiv.apply_symm_apply, hτ]
    let e_perm : Fin n ≃ Fin n := τ.trans σ_col
    have hM₀_perm : (Matrix.of w₀).submatrix id e_perm = M₁.submatrix τ τ := by
      ext a b; simp [hM₀_eq, e_perm]
    have hdet_abs : ‖(Matrix.of w₀).det‖ = ‖M₁.det‖ := by
      have h1 : ((Matrix.of w₀).submatrix id e_perm).det =
          (Equiv.Perm.sign e_perm : ν.Completion) * (Matrix.of w₀).det :=
        Matrix.det_permute' e_perm (Matrix.of w₀)
      have h2 : (M₁.submatrix τ τ).det = M₁.det := Matrix.det_submatrix_equiv_self τ M₁
      rw [hM₀_perm, h2] at h1
      have hsgn : ‖(Equiv.Perm.sign e_perm : ν.Completion)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign e_perm) with h | h <;> simp [h]
      have hn := congrArg norm h1
      rw [norm_mul, hsgn, one_mul] at hn; exact hn.symm
    rw [hdet_abs, hM₁_det, hpl_I₀]
  let d : ν.Completion := (Matrix.of w₀).det
  have hd_ne : d ≠ 0 := norm_pos_iff.mp (by rw [hdet_w₀]; exact zero_lt_one)
  let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i) hin) one_pos⟩
  let w : Fin n → Fin n → ν.Completion := Function.update w₀ last (d⁻¹ • w₀ last)
  have hdet_w : (Matrix.of w).det = 1 := by
    have hmat : Matrix.of w = (Matrix.of w₀).updateRow last (d⁻¹ • (Matrix.of w₀) last) := by
      ext a b; by_cases ha : a = last <;> simp [w, ha]
    rw [hmat, Matrix.det_updateRow_smul]
    have hself : (Matrix.of w₀).updateRow last ((Matrix.of w₀) last) = Matrix.of w₀ := by
      ext a b; by_cases ha : a = last <;> simp [ha]
    rw [hself]; exact inv_mul_cancel₀ hd_ne
  have hw_norm : ∀ j : Fin n, ‖w j‖ = 1 := fun j ↦ by
    have hw₀_norm : ∀ l : Fin n, ‖w₀ l‖ = 1 := fun l ↦ by
      rcases lt_or_ge l.1 i with hlt | hge
      · have hw_eq : w₀ l = v ⟨l.1, hlt⟩ := by
          change w_raw (Fin.cast _ l) = v ⟨l.1, hlt⟩
          rw [show Fin.cast (Nat.add_sub_cancel' hin.le).symm l =
            Fin.castAdd (n - i) ⟨l.1, hlt⟩ from Fin.ext rfl]
          exact Fin.append_left v (fun α ↦ stdBasis ν n (e_c α)) ⟨l.1, hlt⟩
        rw [hw_eq]; exact hnorm ⟨l.1, hlt⟩
      · have hw_eq : w₀ l = stdBasis ν n (e_c ⟨l.1 - i, by omega⟩) := by
          change w_raw (Fin.cast _ l) = stdBasis ν n (e_c ⟨l.1 - i, by omega⟩)
          rw [show Fin.cast (Nat.add_sub_cancel' hin.le).symm l =
            Fin.natAdd i ⟨l.1 - i, by omega⟩ from Fin.ext (by simp; omega)]
          exact Fin.append_right v (fun α ↦ stdBasis ν n (e_c α)) ⟨l.1 - i, by omega⟩
        rw [hw_eq]; exact (isOrthonormal_stdBasis ν n).2 (e_c ⟨l.1 - i, by omega⟩)
    by_cases hj : j = last
    · subst hj; dsimp [w]
      rw [Function.update_self, norm_smul, norm_inv]
      change ‖(Matrix.of w₀).det‖⁻¹ * ‖w₀ last‖ = 1
      rw [hdet_w₀, hw₀_norm last, inv_one, one_mul]
    · dsimp [w]; rw [Function.update_of_ne hj, hw₀_norm j]
  let V : Matrix (Fin n) (Fin n) ν.Completion := (Matrix.of w).transpose
  have hV_int : ∀ a b, V a b ∈ ν.completionPlace.integers := fun a b ↦
    (mem_completionIntegers_iff_norm_le_one ν _).mpr
      ((norm_le_pi_norm (w b) a).trans (hw_norm b).le)
  have hV_det : V.det = 1 := by rw [Matrix.det_transpose, hdet_w]
  let g : Matrix.GeneralLinearGroup (Fin n) ν.Completion :=
    Matrix.GeneralLinearGroup.mk'' V (by rw [hV_det]; exact isUnit_one)
  refine ⟨g, (mem_specialOrthoGroup_iff ν g).mpr ⟨hV_int, hV_det⟩, fun j ↦ ?_⟩
  ext r
  have hne_last : (⟨j.1, lt_trans j.2 hin⟩ : Fin n) ≠ last := by
    intro h; have : j.1 = n - 1 := congrArg Fin.val h; omega
  have hw_eq : w ⟨j.1, lt_trans j.2 hin⟩ = v j := by
    dsimp [w]; rw [Function.update_of_ne hne_last]
    change w_raw (Fin.cast _ ⟨j.1, lt_trans j.2 hin⟩) = v j
    rw [show Fin.cast (Nat.add_sub_cancel' hin.le).symm ⟨j.1, lt_trans j.2 hin⟩ =
      Fin.castAdd (n - i) j from Fin.ext rfl]
    exact Fin.append_left v (fun α ↦ stdBasis ν n (e_c α)) j
  change V r ⟨j.1, lt_trans j.2 hin⟩ = v j r
  simp [V, Function.swap, hw_eq]

/-- Normalized scalar witness: for any nonzero vector `v : Fin n → K_ν`, there exists `c : K_ν`
nonzero with `‖c‖ = ‖v‖`, so `‖c⁻¹ • v‖ = 1`. -/
private lemma exists_norm_eq_norm_pi (ν : Place k K) {n : ℕ} {v : Fin n → ν.Completion}
    (hv : v ≠ 0) : ∃ c : ν.Completion, c ≠ 0 ∧ ‖c‖ = ‖v‖ := by
  have hne : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  cases n with
  | zero => exact False.elim (hv (Subsingleton.elim v 0))
  | succ m =>
    obtain ⟨⟨j, hj⟩, -⟩ := IsGreatest.pi_norm v
    have hvj : v j ≠ 0 := norm_pos_iff.mp (by dsimp at hj; rw [hj]; exact hne)
    exact ⟨v j, hvj, hj⟩

/-- Multi-row matrix action on `exteriorPower.ιMulti`: replacing `x` by `A * x` scales
`ιMulti x` by `A.det`. -/
private lemma ιMulti_smul_matrix (ν : Place k K) {n i : ℕ}
    (A : Matrix (Fin i) (Fin i) ν.Completion) (x : Fin i → Fin n → ν.Completion) :
    exteriorPower.ιMulti ν.Completion i (fun p ↦ ∑ q, A p q • x q) =
      A.det • exteriorPower.ιMulti ν.Completion i x := by
  apply (stdExteriorBasis ν n i).repr.injective
  ext s
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    repr_stdExteriorBasis_ιMulti, repr_stdExteriorBasis_ιMulti]
  exact TauCeti.plucker_sum_smul A x s

/-- Every `i`-dimensional subspace `L ⊆ K_ν^n` admits a normalized basis `v : Fin i → K_ν^n`
satisfying `‖v₀ ∧ ⋯ ∧ v_{i-1}‖ = 1`. -/
theorem exists_isOrthonormalBasis_of_submodule (ν : Place k K) {n i : ℕ}
    (L : Submodule ν.Completion (Fin n → ν.Completion))
    (hL : Module.finrank ν.Completion L = i) :
    ∃ v : Fin i → Fin n → ν.Completion,
      LinearIndependent ν.Completion v ∧ Submodule.span ν.Completion (Set.range v) = L ∧
        (∀ j : Fin i, ‖v j‖ = 1) ∧ ‖exteriorPower.ιMulti ν.Completion i v‖ = 1 := by
  induction i generalizing L with
  | zero =>
    have hbot : L = ⊥ := Submodule.finrank_eq_zero.mp hL
    refine ⟨Fin.elim0, linearIndependent_empty_type, ?_, fun j ↦ j.elim0, norm_ιMulti_zero ν _⟩
    simp [hbot]
  | succ k ih =>
    rcases k with _ | k'
    · have h1 : Module.finrank ν.Completion L = 1 := hL
      have hne : L ≠ ⊥ := fun h ↦ by
        have : Module.finrank ν.Completion L = 0 := by rw [h, finrank_bot]
        omega
      obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨c, hc0, hcn⟩ := exists_norm_eq_norm_pi ν hu0
      let v : Fin 1 → Fin n → ν.Completion := fun _ ↦ c⁻¹ • u
      have hv_norm : ‖v 0‖ = 1 := by
        simp [v, norm_smul, norm_inv, hcn, inv_mul_cancel₀ (norm_pos_iff.mpr hu0).ne']
      have hv_ne : v 0 ≠ 0 := norm_pos_iff.mp (by rw [hv_norm]; exact zero_lt_one)
      have hv_li : LinearIndependent ν.Completion v :=
        linearIndependent_unique_iff.mpr hv_ne
      have hv_span : Submodule.span ν.Completion (Set.range v) = L := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          exact L.smul_mem c⁻¹ huL
        · rw [finrank_span_eq_card hv_li, Fintype.card_fin, h1]
      exact ⟨v, hv_li, hv_span, fun _ ↦ hv_norm, by rw [norm_ιMulti_one, hv_norm]⟩
    · let m := k' + 1
      change Module.finrank ν.Completion L = m + 1 at hL
      have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k')
      have hmn : m ≤ n := by
        have hle := Submodule.finrank_le L
        rw [hL, Module.finrank_fin_fun] at hle; omega
      let b : Module.Basis (Fin (m + 1)) ν.Completion L :=
        Module.finBasisOfFinrankEq ν.Completion L hL
      let L' : Submodule ν.Completion (Fin n → ν.Completion) :=
        Submodule.span ν.Completion
          (Set.range fun j : Fin m ↦ (b j.castSucc : Fin n → ν.Completion))
      have hL'_li : LinearIndependent ν.Completion
          (fun j : Fin m ↦ (b j.castSucc : Fin n → ν.Completion)) :=
        LinearIndependent.map' (b.linearIndependent.comp _ (Fin.castSucc_injective m))
          L.subtype (Submodule.ker_subtype L)
      have hL'_dim : Module.finrank ν.Completion L' = m := by
        rw [finrank_span_eq_card hL'_li, Fintype.card_fin]
      obtain ⟨v_prev, hv_prev_li, hv_prev_span, hv_prev_norm, hv_prev_wedge⟩ := ih L' hL'_dim
      have hL'_le : L' ≤ L := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (b j.castSucc).2
      let u_last : Fin n → ν.Completion := b (Fin.last m)
      have hu_last_mem : u_last ∈ L := (b (Fin.last m)).2
      have hu_last_not : u_last ∉ L' := by
        intro hmem
        have hli_all : LinearIndependent ν.Completion
            (fun j : Fin (m + 1) ↦ (b j : Fin n → ν.Completion)) :=
          LinearIndependent.map' b.linearIndependent L.subtype (Submodule.ker_subtype L)
        obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
        let f : Fin (m + 1) → ν.Completion := Fin.snoc d (-1)
        have hf0 : ∑ j : Fin (m + 1), f j • (b j : Fin n → ν.Completion) = 0 := by
          rw [Fin.sum_univ_castSucc]; simp [f, Fin.snoc_castSucc, Fin.snoc_last, hd, u_last]
        have hf_last := (Fintype.linearIndependent_iff.mp hli_all f hf0) (Fin.last m)
        simp [f] at hf_last
      have hu_last_ne : u_last ≠ 0 := fun h ↦ hu_last_not (h ▸ L'.zero_mem)
      obtain ⟨c_last, hc_last0, hc_last_norm⟩ := exists_norm_eq_norm_pi ν hu_last_ne
      let v_last : Fin n → ν.Completion := c_last⁻¹ • u_last
      have hv_last_norm : ‖v_last‖ = 1 := by
        simp [v_last, norm_smul, norm_inv, hc_last_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hu_last_ne).ne']
      have hv_last_mem : v_last ∈ L := L.smul_mem c_last⁻¹ hu_last_mem
      have hv_last_not : v_last ∉ L' := fun h ↦ hu_last_not (by
        have hmem := L'.smul_mem c_last h
        dsimp only [v_last] at hmem
        rwa [smul_smul, mul_inv_cancel₀ hc_last0, one_smul] at hmem)
      let v : Fin (m + 1) → Fin n → ν.Completion := Fin.snoc v_prev v_last
      have hv_li : LinearIndependent ν.Completion v := by
        rw [linearIndependent_finSnoc]; exact ⟨hv_prev_li, hv_prev_span ▸ hv_last_not⟩
      have hv_span : Submodule.span ν.Completion (Set.range v) = L := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          refine Fin.lastCases (by simpa [v, Fin.snoc_last] using hv_last_mem) (fun p ↦ by
            simpa [v, Fin.snoc_castSucc] using
              hL'_le (hv_prev_span ▸ Submodule.subset_span ⟨p, rfl⟩)) j
        · rw [finrank_span_eq_card hv_li, Fintype.card_fin, hL]
      have hv_norm : ∀ j : Fin (m + 1), ‖v j‖ = 1 :=
        Fin.lastCases (by simpa [v, Fin.snoc_last] using hv_last_norm)
          (fun p ↦ by simpa [v, Fin.snoc_castSucc] using hv_prev_norm p)
      have hv_int : ∀ j r, v j r ∈ ν.completionPlace.integers := fun j r ↦
        (mem_completionIntegers_iff_norm_le_one ν _).mpr ((norm_le_pi_norm (v j) r).trans
          (hv_norm j).le)
      have hwedge_le : ‖exteriorPower.ιMulti ν.Completion (m + 1) v‖ ≤ 1 := by
        rw [norm_ιMulti_eq_iSup_plucker]
        rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) (m + 1)) with hempty | hne
        · rw [Real.iSup_of_isEmpty]; exact zero_le_one
        · refine ciSup_le fun s ↦ ?_
          rw [TauCeti.plucker_apply]
          exact norm_det_le_one_of_mem_integers ν _ fun p q ↦ hv_int p _
      rcases eq_or_lt_of_le hwedge_le with hwedge_eq | hwedge_lt
      · exact ⟨v, hv_li, hv_span, hv_norm, hwedge_eq⟩
      · have hm_lt_n : m < n := by
          by_contra hnot
          have hmeq : m = n := le_antisymm hmn (Nat.le_of_not_lt hnot)
          have hdim_le : Module.finrank ν.Completion L ≤ n := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le L
          omega
        let D_prev := { J : Set.powersetCard (Fin n) m | ‖TauCeti.plucker v_prev J‖ = 1 }
        have hD_prev_ne : D_prev.Nonempty := by
          have hne_pc : (Finset.powersetCard m (Finset.univ : Finset (Fin n))).Nonempty :=
            ⟨Finset.image (fun j : Fin m ↦ ⟨j.1, lt_trans j.2 hm_lt_n⟩) Finset.univ, by
              rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
              rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by simpa using h),
                Finset.card_fin]⟩
          obtain ⟨J₀_fin, hJ₀_mem⟩ := hne_pc
          let _ : Nonempty (Set.powersetCard (Fin n) m) :=
            ⟨⟨J₀_fin, (Finset.mem_powersetCard.mp hJ₀_mem).2⟩⟩
          obtain ⟨J₀, hJ₀_max⟩ := Finite.exists_max
            (fun J : Set.powersetCard (Fin n) m ↦ ‖TauCeti.plucker v_prev J‖)
          refine ⟨J₀, ?_⟩
          have hsup : (⨆ J : Set.powersetCard (Fin n) m, ‖TauCeti.plucker v_prev J‖) =
              ‖TauCeti.plucker v_prev J₀‖ :=
            le_antisymm (ciSup_le hJ₀_max)
              (le_ciSup (Finite.bddAbove_range fun J ↦ ‖TauCeti.plucker v_prev J‖) J₀)
          rwa [norm_ιMulti_eq_iSup_plucker, hsup] at hv_prev_wedge
        have hclaim1 : ∃ I : Set.powersetCard (Fin n) m, ∃ ι ∈ I.1,
            ‖TauCeti.plucker v_prev I‖ = 1 ∧ ‖v_last ι‖ = 1 := by
          obtain ⟨J, hJ⟩ := hD_prev_ne
          by_cases hJhit : ∃ ι ∈ J.1, ‖v_last ι‖ = 1
          · obtain ⟨ι, hιJ, hι1⟩ := hJhit; exact ⟨J, ι, hιJ, hJ, hι1⟩
          · push Not at hJhit
            have _ : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_lt hm_lt_n⟩⟩
            obtain ⟨ι, hι1⟩ : ∃ ι : Fin n, ‖v_last ι‖ = 1 := by
              obtain ⟨⟨ι, hι⟩, -⟩ := IsGreatest.pi_norm v_last
              exact ⟨ι, by change ‖v_last ι‖ = ‖v_last‖ at hι; rw [hι, hv_last_norm]⟩
            have hι_notJ : ι ∉ J.1 := fun hmem ↦ (hJhit ι hmem) hι1
            let JI_fin : Finset (Fin n) := insert ι J.1
            have hJI_card : JI_fin.card = m + 1 := by
              rw [Finset.card_insert_of_notMem hι_notJ, J.2]
            let JI : Set.powersetCard (Fin n) (m + 1) := ⟨JI_fin, hJI_card⟩
            let _ : Nonempty (Set.powersetCard (Fin n) (m + 1)) := ⟨JI⟩
            let f_emb := Set.powersetCard.ofFinEmbEquiv.symm JI
            have hι_mem_range : ι ∈ Set.range f_emb :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem JI _).mpr
                (Finset.mem_insert_self _ _)
            obtain ⟨s₀, hs₀⟩ := hι_mem_range
            let M_JI : Matrix (Fin (m + 1)) (Fin (m + 1)) ν.Completion :=
              Matrix.of fun p q ↦ v p (f_emb q)
            have hdet_JI : M_JI.det = TauCeti.plucker v JI := (TauCeti.plucker_apply v JI).symm
            have hnorm_JI : ‖M_JI.det‖ < 1 := by
              rw [hdet_JI]
              calc ‖TauCeti.plucker v JI‖
                  ≤ ‖exteriorPower.ιMulti ν.Completion (m + 1) v‖ := by
                    rw [norm_ιMulti_eq_iSup_plucker]
                    exact le_ciSup (Finite.bddAbove_range fun s ↦ ‖TauCeti.plucker v s‖) JI
                _ < 1 := hwedge_lt
            have hexp := Matrix.det_succ_row M_JI (Fin.last m)
            let term : Fin (m + 1) → ν.Completion := fun q ↦
              (-1) ^ ((Fin.last m : ℕ) + (q : ℕ)) * M_JI (Fin.last m) q *
                (M_JI.submatrix (Fin.succAbove (Fin.last m)) (Fin.succAbove q)).det
            have hMJI_last : ∀ q, M_JI (Fin.last m) q = v_last (f_emb q) := fun q ↦ by
              simp [M_JI, v, Fin.snoc_last]
            have hsub_s₀ : (M_JI.submatrix (Fin.succAbove (Fin.last m))
                (Fin.succAbove s₀)).det = TauCeti.plucker v_prev J := by
              rw [TauCeti.plucker_apply]; congr 1; ext p q
              simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, M_JI, v,
                Fin.snoc_castSucc]
              have hmono : StrictMono (f_emb ∘ Fin.succAbove s₀) :=
                f_emb.strictMono.comp (Fin.strictMono_succAbove s₀)
              have hrg : Set.range (f_emb ∘ Fin.succAbove s₀) = (J.1 : Set (Fin n)) := by
                ext x; simp only [Set.mem_range, Function.comp_apply, SetLike.mem_coe]
                constructor
                · rintro ⟨q, rfl⟩
                  have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem JI _).mp
                    ⟨Fin.succAbove s₀ q, rfl⟩
                  rcases Finset.mem_insert.mp (show f_emb (s₀.succAbove q) ∈ insert ι J.1 from
                    hmem) with heq | hxJ
                  · exact False.elim
                      ((Fin.succAbove_ne s₀ q) (f_emb.injective (heq.trans hs₀.symm)))
                  · exact hxJ
                · intro hxJ
                  have hx_JI : x ∈ JI.1 := Finset.mem_insert_of_mem hxJ
                  obtain ⟨q', hq'⟩ :=
                    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem JI x).mpr hx_JI
                  have hq'_ne : q' ≠ s₀ := fun heq ↦ by
                    rw [heq, hs₀] at hq'; exact hι_notJ (hq' ▸ hxJ)
                  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hq'_ne
                  exact ⟨q, hq'⟩
              have heq_emb : (⟨f_emb ∘ Fin.succAbove s₀, hmono.injective⟩ : Fin m ↪ Fin n) =
                  (Set.powersetCard.ofFinEmbEquiv.symm J).toEmbedding := by
                ext q
                have hfin := Finset.orderEmbOfFin_unique (s := J.1) J.2
                  (fun a ↦ by
                    have hmem : (f_emb ∘ Fin.succAbove s₀) a ∈
                        Set.range (f_emb ∘ Fin.succAbove s₀) := Set.mem_range_self a
                    rwa [hrg] at hmem) hmono
                have hJ_emb := Set.powersetCard.ofFinEmbEquiv_symm_apply J
                exact congrArg Fin.val ((congrFun hfin q).trans
                  (congrFun (congrArg DFunLike.coe hJ_emb.symm) q))
              exact congrArg (fun x ↦ v_prev p x) (congrFun (congrArg DFunLike.coe heq_emb) q)
            have hterm_s₀ : ‖term s₀‖ = 1 := by
              dsimp [term]
              rw [hMJI_last s₀, hs₀, hsub_s₀, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
                one_pow, hι1, hJ, mul_one, mul_one]
            have hsum_eq : term s₀ = M_JI.det - ∑ q ∈ Finset.univ.erase s₀, term q := by
              rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
              ring
            have hle_sum : 1 ≤ ‖∑ q ∈ Finset.univ.erase s₀, term q‖ := by
              by_contra hlt_sum; push Not at hlt_sum
              have hlt1 : ‖term s₀‖ < 1 := by
                rw [hsum_eq, sub_eq_add_neg]
                exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
                  (max_lt hnorm_JI (by rwa [norm_neg]))
              linarith [hterm_s₀]
            have herase_ne : (Finset.univ.erase s₀).Nonempty := by
              refine ⟨if s₀ = 0 then 1 else 0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
              split_ifs with h0
              · rw [h0]; exact (Fin.zero_ne_one).symm
              · exact Ne.symm h0
            obtain ⟨q, hq_mem, hq_le⟩ :=
              IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty herase_ne term
            have hq_ne : q ≠ s₀ := (Finset.mem_erase.mp hq_mem).1
            have hterm_q_ge : 1 ≤ ‖term q‖ := hle_sum.trans hq_le
            have hq_sub_le : ‖(M_JI.submatrix (Fin.succAbove (Fin.last m))
                (Fin.succAbove q)).det‖ ≤ 1 := by
              refine norm_det_le_one_of_mem_integers ν _ fun p r ↦ ?_
              simpa [M_JI, Fin.succAbove_last] using hv_int p.castSucc (f_emb (q.succAbove r))
            have hq_vec_le : ‖M_JI (Fin.last m) q‖ ≤ 1 := by
              rw [hMJI_last q]
              exact (norm_le_pi_norm v_last (f_emb q)).trans hv_last_norm.le
            have hsub_q_ge : 1 ≤ ‖(M_JI.submatrix (Fin.succAbove (Fin.last m))
                (Fin.succAbove q)).det‖ := by
              by_contra hlt_sub; push Not at hlt_sub
              have hterm_lt : ‖term q‖ < 1 := by
                dsimp [term]
                rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                exact (mul_le_mul_of_nonneg_right hq_vec_le (norm_nonneg _)).trans_lt
                  (by simpa using hlt_sub)
              linarith [hterm_q_ge, hterm_lt]
            have hsub_q_eq : ‖(M_JI.submatrix (Fin.succAbove (Fin.last m))
                (Fin.succAbove q)).det‖ = 1 := le_antisymm hq_sub_le hsub_q_ge
            have hfemb_q_mem_J : f_emb q ∈ J.1 := by
              have hmem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem JI _).mp
                ⟨q, rfl⟩
              rcases Finset.mem_insert.mp (show f_emb q ∈ insert ι J.1 from hmem) with heq | hxJ
              · exact False.elim (hq_ne (f_emb.injective (heq.trans hs₀.symm)))
              · exact hxJ
            let e_sub : Fin m ↪ Fin n := (Fin.succAboveEmb q).trans f_emb.toEmbedding
            let I' := Set.powersetCard.ofFinEmb m (Fin n) e_sub
            have hI'_card : I'.1 = JI_fin.erase (f_emb q) := by
              ext x; change x ∈ Set.powersetCard.ofFinEmb m (Fin n) e_sub ↔ _
              rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range, Finset.mem_erase]
              simp only [e_sub, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
                RelEmbedding.coe_toEmbedding, Set.mem_range]
              constructor
              · rintro ⟨r, rfl⟩
                refine ⟨fun h ↦ (Fin.succAbove_ne q r) (f_emb.injective h), ?_⟩
                exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem JI _).mp
                  ⟨q.succAbove r, rfl⟩
              · rintro ⟨hne, hxJI⟩
                obtain ⟨r', hr'⟩ :=
                  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem JI x).mpr hxJI
                have hr'_ne : r' ≠ q := fun heq ↦ hne (hr' ▸ heq ▸ rfl)
                obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hr'_ne
                exact ⟨r, hr'⟩
            have hι_in_I' : ι ∈ I'.1 := by
              rw [hI'_card, Finset.mem_erase]
              refine ⟨fun h ↦ hι_notJ (h ▸ hfemb_q_mem_J), Finset.mem_insert_self _ _⟩
            obtain ⟨σ, hσ⟩ := (Matrix.of v_prev).exists_det_submatrix_eq_sign_mul_plucker e_sub
            have hsub_eq : (M_JI.submatrix (Fin.succAbove (Fin.last m)) (Fin.succAbove q)).det =
                ((Matrix.of v_prev).submatrix id e_sub).det := by
              congr 1; ext p r; dsimp [e_sub]; simp [M_JI, v, Fin.snoc_castSucc]
            have hpl_I' : ‖TauCeti.plucker v_prev I'‖ = 1 := by
              rw [hsub_eq, hσ, norm_mul] at hsub_q_eq
              have hsgn : ‖((σ.sign : ℤ) : ν.Completion)‖ = 1 := by
                rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
              rwa [hsgn, one_mul] at hsub_q_eq
            exact ⟨I', ι, hι_in_I', hpl_I', hι1⟩
        obtain ⟨I, t, htI, hI_pl, ht_norm⟩ := hclaim1
        have hne_pc1 : (Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin n))).Nonempty :=
          ⟨Finset.image (fun j : Fin (m + 1) ↦ ⟨j.1, by omega⟩) Finset.univ, by
            rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by simpa using h),
              Finset.card_fin]⟩
        obtain ⟨J₀_fin, hJ₀_mem⟩ := hne_pc1
        let _ : Nonempty (Set.powersetCard (Fin n) (m + 1)) :=
          ⟨⟨J₀_fin, (Finset.mem_powersetCard.mp hJ₀_mem).2⟩⟩
        obtain ⟨J_max, hJ_max⟩ := Finite.exists_max
          (fun s : Set.powersetCard (Fin n) (m + 1) ↦ ‖TauCeti.plucker v s‖)
        let π_l : ν.Completion := TauCeti.plucker v J_max
        have hπ_norm : ‖π_l‖ = ‖exteriorPower.ιMulti ν.Completion (m + 1) v‖ := by
          rw [norm_ιMulti_eq_iSup_plucker]
          exact (le_antisymm (ciSup_le hJ_max)
            (le_ciSup (Finite.bddAbove_range fun s ↦ ‖TauCeti.plucker v s‖) J_max)).symm
        have hπ_pos : 0 < ‖π_l‖ := by
          rw [hπ_norm, norm_pos_iff]
          exact (exteriorPower.ιMulti_ne_zero_iff v).mpr hv_li
        have hπ_ne : π_l ≠ 0 := norm_pos_iff.mp hπ_pos
        have hπ_lt : ‖π_l‖ < 1 := hπ_norm.symm ▸ hwedge_lt
        let e_I : Fin m ↪ Fin n := (Set.powersetCard.ofFinEmbEquiv.symm I).toEmbedding
        let V_I : Matrix (Fin m) (Fin m) ν.Completion := Matrix.of fun p q ↦ v_prev p (e_I q)
        have hVI_int : ∀ p q, V_I p q ∈ ν.completionPlace.integers := fun p q ↦ by
          simpa [V_I, v, Fin.snoc_castSucc] using hv_int p.castSucc (e_I q)
        have hVI_det : ‖V_I.det‖ = 1 := by
          have : V_I.det = TauCeti.plucker v_prev I := (TauCeti.plucker_apply v_prev I).symm
          rwa [this]
        have hVI_T_int : ∀ p q, V_I.transpose p q ∈ ν.completionPlace.integers := fun p q ↦
          hVI_int q p
        have hVI_T_det : ‖V_I.transpose.det‖ = 1 := by rw [Matrix.det_transpose, hVI_det]
        let g_I := orthoGroup.mk ν V_I hVI_int hVI_det
        let g_I_T := orthoGroup.mk ν V_I.transpose hVI_T_int hVI_T_det
        have hgI_cols := isOrthonormal_cols_of_mem_orthoGroup ν g_I.2
        obtain ⟨q₀, hq₀⟩ :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I t).mpr htI
        have hcol_q₀ : ‖fun p : Fin m ↦ v_prev p t‖ = 1 := by
          have h := hgI_cols.2 q₀
          simpa [g_I, V_I, e_I, hq₀] using h
        obtain ⟨⟨s, hs_norm⟩, -⟩ := IsGreatest.pi_norm (fun p : Fin m ↦ v_prev p t)
        have hvs_t : ‖v_prev s t‖ = 1 := by
          change ‖v_prev s t‖ = ‖fun p : Fin m ↦ v_prev p t‖ at hs_norm
          rw [hs_norm, hcol_q₀]
        let v_last_I : Fin m → ν.Completion := fun q ↦ v_last (e_I q)
        have hv_last_I_norm : ‖v_last_I‖ = 1 := by
          refine le_antisymm ?_ ?_
          · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro q
            exact (norm_le_pi_norm v_last (e_I q)).trans hv_last_norm.le
          · calc 1 = ‖v_last t‖ := ht_norm.symm
              _ = ‖v_last_I q₀‖ := by dsimp [v_last_I, e_I]; rw [hq₀]
              _ ≤ ‖v_last_I‖ := norm_le_pi_norm v_last_I q₀
        let α₀ : Fin m → ν.Completion :=
          -((↑(g_I_T.1⁻¹) : Matrix (Fin m) (Fin m) ν.Completion).mulVec v_last_I)
        have hα₀_norm : ‖α₀‖ = 1 := by
          rw [norm_neg, norm_mulVec_eq_of_mem_orthoGroup ν ((orthoGroup ν m).inv_mem g_I_T.2),
            hv_last_I_norm]
        have hα₀_eq : ∀ q : Fin m, (∑ p : Fin m, α₀ p * v_prev p (e_I q)) + v_last (e_I q) = 0 := by
          intro q
          have hmul : V_I.transpose.mulVec α₀ = -v_last_I := by
            dsimp [α₀]
            rw [Matrix.mulVec_neg, neg_inj]
            have hcoe : (↑(g_I_T.1) : Matrix (Fin m) (Fin m) ν.Completion) = V_I.transpose := rfl
            rw [← hcoe, Matrix.GeneralLinearGroup.coe_inv, Matrix.mulVec_mulVec]
            have hu : IsUnit (↑(g_I_T.1) : Matrix (Fin m) (Fin m) ν.Completion).det :=
              isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [g_I_T.2.2]; exact zero_lt_one))
            rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
          have hq := congrFun hmul q
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V_I, Matrix.of_apply,
            v_last_I, Pi.neg_apply] at hq
          rw [add_eq_zero_iff_eq_neg]
          simpa [mul_comm] using hq
        have hclaim2_bound : ∀ j : Fin n,
            ‖(∑ p : Fin m, α₀ p * v_prev p j) + v_last j‖ ≤ ‖π_l‖ := fun j ↦ by
          let col_idx : Fin (m + 1) → Fin n := Fin.snoc e_I j
          let M_j : Matrix (Fin (m + 1)) (Fin (m + 1)) ν.Completion :=
            Matrix.of fun p q ↦ v p (col_idx q)
          let L_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ν.Completion := fun a b ↦
            if ha : a = Fin.last m then (Fin.snoc α₀ (1 : ν.Completion) :
              Fin (m + 1) → ν.Completion) b else if a = b then 1 else 0
          have hL_tri : L_mat.BlockTriangular OrderDual.toDual := by
            intro a b hlt
            have hab : a < b := hlt
            have ha : a ≠ Fin.last m := (lt_of_lt_of_le hab (Fin.le_last b)).ne
            simp [L_mat, ha, hab.ne]
          have hL_det : L_mat.det = 1 := by
            rw [Matrix.det_of_isLowerTriangular L_mat hL_tri]
            rw [Finset.prod_eq_one]
            intro a _
            by_cases ha : a = Fin.last m
            · subst ha; simp [L_mat]
            · simp [L_mat, ha]
          have hLM_det : (L_mat * M_j).det =
              ((∑ p : Fin m, α₀ p * v_prev p j) + v_last j) * V_I.det := by
            rw [Matrix.det_succ_row (L_mat * M_j) (Fin.last m)]
            rw [Fin.sum_univ_castSucc]
            have hzero : ∀ q : Fin m, (L_mat * M_j) (Fin.last m) q.castSucc = 0 := fun q ↦ by
              rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
              simp [L_mat, M_j, col_idx, v, Fin.snoc_castSucc, Fin.snoc_last, hα₀_eq q]
            have hsum0 : ∑ q : Fin m, (-1) ^ ((Fin.last m : ℕ) + (q.castSucc : ℕ)) *
                (L_mat * M_j) (Fin.last m) q.castSucc *
                  ((L_mat * M_j).submatrix (Fin.succAbove (Fin.last m))
                    (Fin.succAbove q.castSucc)).det = 0 :=
              Finset.sum_eq_zero fun q _ ↦ by simp [hzero q]
            rw [hsum0, zero_add]
            have hlast_ent : (L_mat * M_j) (Fin.last m) (Fin.last m) =
                (∑ p : Fin m, α₀ p * v_prev p j) + v_last j := by
              rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
              simp [L_mat, M_j, col_idx, v, Fin.snoc_castSucc, Fin.snoc_last]
            have hsub_eq : (L_mat * M_j).submatrix (Fin.succAbove (Fin.last m))
                (Fin.succAbove (Fin.last m)) = V_I := by
              ext p q
              simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_apply,
                Fin.sum_univ_castSucc]
              have hp_ne : p.castSucc ≠ Fin.last m := Fin.castSucc_lt_last p |>.ne
              rw [Finset.sum_eq_single p]
              · simp [L_mat, M_j, hp_ne, col_idx, V_I, v, Fin.snoc_castSucc]
              · intro b _ hb
                simp [L_mat, hp_ne, Fin.castSucc_inj.ne.mpr hb.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hlast_ent, hsub_eq]
            have hsgn : (-1 : ν.Completion) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
              rw [← two_mul, pow_mul]; norm_num
            rw [hsgn, one_mul]
          have hMj_det : M_j.det =
              ((∑ p : Fin m, α₀ p * v_prev p j) + v_last j) * V_I.det := by
            rw [← one_mul M_j.det, ← hL_det, ← Matrix.det_mul, hLM_det]
          have hMj_norm : ‖M_j.det‖ ≤ ‖π_l‖ := by
            by_cases hjI : j ∈ I.1
            · obtain ⟨q₁, hq₁⟩ :=
                (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I j).mpr hjI
              have hcol_eq : ∀ a : Fin (m + 1), M_j a q₁.castSucc = M_j a (Fin.last m) := fun a ↦ by
                dsimp [M_j, col_idx]; rw [Fin.snoc_castSucc, Fin.snoc_last]
                exact congrArg (v a) (by dsimp [e_I]; exact hq₁)
              have hd0 : M_j.det = 0 := Matrix.det_zero_of_column_eq
                (Fin.castSucc_lt_last q₁).ne hcol_eq
              rw [hd0, norm_zero]; exact hπ_pos.le
            · have hinj : Function.Injective col_idx := by
                intro a b hab
                rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
                  rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
                · dsimp [col_idx] at hab; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
                  exact congrArg Fin.castSucc (e_I.injective hab)
                · exfalso; apply hjI
                  have ha_mem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I
                    (e_I a')).mp ⟨a', rfl⟩
                  dsimp [col_idx] at hab; rw [Fin.snoc_castSucc, Fin.snoc_last] at hab; rwa [← hab]
                · exfalso; apply hjI
                  have hb_mem := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I
                    (e_I b')).mp ⟨b', rfl⟩
                  dsimp [col_idx] at hab; rw [Fin.snoc_last, Fin.snoc_castSucc] at hab; rwa [hab]
                · rfl
              let emb : Fin (m + 1) ↪ Fin n := ⟨col_idx, hinj⟩
              obtain ⟨σ, hσ⟩ := (Matrix.of v).exists_det_submatrix_eq_sign_mul_plucker emb
              have hsub : ((Matrix.of v).submatrix id emb) = M_j := by ext a b; simp [M_j, emb]
              rw [← hsub, hσ, norm_mul]
              have hsgn : ‖((σ.sign : ℤ) : ν.Completion)‖ = 1 := by
                rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
              rw [hsgn, one_mul]; exact hJ_max (Set.powersetCard.ofFinEmb (m + 1) (Fin n) emb)
          rw [hMj_det, norm_mul, hVI_det, mul_one] at hMj_norm; exact hMj_norm
        let α : Fin m → ν.Completion := α₀ + π_l • stdBasis ν m s
        have hα_norm : ‖α‖ = 1 := by
          have hlt : ‖π_l • stdBasis ν m s‖ < ‖α₀‖ := by
            rw [norm_smul, (isOrthonormal_stdBasis ν m).2 s, mul_one, hα₀_norm]
            exact hπ_lt
          refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans
            (by rw [hα₀_norm]; exact max_le le_rfl (by rw [← hα₀_norm]; exact hlt.le))) ?_
          by_contra hlt1; push Not at hlt1
          have h0 : ‖α₀‖ < 1 := by
            have hsub : α₀ = α + -(π_l • stdBasis ν m s) := by simp [α]
            rw [hsub]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
              (max_lt hlt1 (by rwa [norm_neg, ← hα₀_norm]))
          linarith [hα₀_norm]
        let w_sum : Fin n → ν.Completion := (∑ p : Fin m, α p • v_prev p) + v_last
        have hw_sum_norm : ‖w_sum‖ = ‖π_l‖ := by
          refine le_antisymm ?_ ?_
          · rw [pi_norm_le_iff_of_nonneg hπ_pos.le]; intro j
            have hj_eq : w_sum j = ((∑ p : Fin m, α₀ p * v_prev p j) + v_last j) +
                π_l * v_prev s j := by
              simp only [w_sum, α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
                stdBasis_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib, mul_ite, mul_one,
                mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            rw [hj_eq]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hclaim2_bound j) ?_)
            rw [norm_mul]
            exact mul_le_of_le_one_right hπ_pos.le
              ((norm_le_pi_norm (v_prev s) j).trans (hv_prev_norm s).le)
          · have ht_eq : w_sum t = π_l * v_prev s t := by
              have h0 : (∑ p : Fin m, α₀ p * v_prev p t) + v_last t = 0 := by
                have h := hα₀_eq q₀
                dsimp [e_I] at h
                rwa [hq₀] at h
              have hj_eq : w_sum t = ((∑ p : Fin m, α₀ p * v_prev p t) + v_last t) +
                  π_l * v_prev s t := by
                simp only [w_sum, α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
                  stdBasis_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib, mul_ite,
                  mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte]
                ring
              rw [hj_eq, h0, zero_add]
            calc ‖π_l‖ = ‖π_l‖ * 1 := (mul_one _).symm
              _ = ‖π_l * v_prev s t‖ := by rw [norm_mul, hvs_t]
              _ = ‖w_sum t‖ := by rw [ht_eq]
              _ ≤ ‖w_sum‖ := norm_le_pi_norm w_sum t
        let v_last' : Fin n → ν.Completion := π_l⁻¹ • w_sum
        have hv_last'_norm : ‖v_last'‖ = 1 := by
          dsimp only [v_last']; rw [norm_smul, norm_inv, hw_sum_norm]
          exact inv_mul_cancel₀ (norm_pos_iff.mpr hπ_ne).ne'
        have hv_last'_mem : v_last' ∈ L := by
          refine L.smul_mem π_l⁻¹ (L.add_mem (L.sum_mem fun p _ ↦ ?_) hv_last_mem)
          exact L.smul_mem (α p) (hL'_le (hv_prev_span ▸ Submodule.subset_span ⟨p, rfl⟩))
        have hv_last'_not : v_last' ∉ L' := fun hmem ↦ hv_last_not (by
          have hw_mem : w_sum ∈ L' := by
            simpa [v_last', smul_smul, mul_inv_cancel₀ hπ_ne, one_smul] using
              L'.smul_mem π_l hmem
          have hsub_mem : (∑ p : Fin m, α p • v_prev p) ∈ L' :=
            L'.sum_mem fun p _ ↦ L'.smul_mem (α p) (hv_prev_span ▸ Submodule.subset_span ⟨p, rfl⟩)
          simpa [w_sum] using L'.sub_mem hw_mem hsub_mem)
        let v' : Fin (m + 1) → Fin n → ν.Completion := Fin.snoc v_prev v_last'
        have hv'_li : LinearIndependent ν.Completion v' := by
          rw [linearIndependent_finSnoc]; exact ⟨hv_prev_li, hv_prev_span ▸ hv_last'_not⟩
        have hv'_span : Submodule.span ν.Completion (Set.range v') = L := by
          refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
          · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
            refine Fin.lastCases (by simpa [v', Fin.snoc_last] using hv_last'_mem)
              (fun p ↦ by
                simpa [v', Fin.snoc_castSucc] using
                  hL'_le (hv_prev_span ▸ Submodule.subset_span ⟨p, rfl⟩)) j
          · rw [finrank_span_eq_card hv'_li, Fintype.card_fin, hL]
        have hv'_norm : ∀ j : Fin (m + 1), ‖v' j‖ = 1 :=
          Fin.lastCases (by simpa [v', Fin.snoc_last] using hv_last'_norm)
            (fun p ↦ by simpa [v', Fin.snoc_castSucc] using hv_prev_norm p)
        let v_mid : Fin (m + 1) → Fin n → ν.Completion := Fin.snoc v_prev w_sum
        have hι_mid : exteriorPower.ιMulti ν.Completion (m + 1) v_mid =
            exteriorPower.ιMulti ν.Completion (m + 1) v := by
          let s_idx : Finset (Fin (m + 1)) := Finset.univ.image Fin.castSucc
          have hs_card : Module.finrank ν.Completion L' ≤ s_idx.card := by
            rw [hL'_dim, Finset.card_image_of_injective _ (Fin.castSucc_injective m),
              Finset.card_univ, Fintype.card_fin]
          refine Submodule.ιMulti_eq_of_sub_mem L' s_idx hs_card ?_ ?_ ?_
          · intro j hj
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
            simpa [v_mid, Fin.snoc_castSucc] using
              (hv_prev_span ▸ Submodule.subset_span ⟨p, rfl⟩ : v_prev p ∈ L')
          · intro j hj
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
            simp [v_mid, v, Fin.snoc_castSucc]
          · intro j hj
            have hj_last : j = Fin.last m := by
              revert hj
              refine Fin.lastCases (fun _ ↦ rfl) (fun p hp ↦ ?_) j
              exfalso; exact hp (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
            subst hj_last
            simp only [v_mid, v, Fin.snoc_last, w_sum, add_sub_cancel_right]
            exact L'.sum_mem fun p _ ↦
              L'.smul_mem (α p) (hv_prev_span ▸ Submodule.subset_span ⟨p, rfl⟩)
        have hι_v' : exteriorPower.ιMulti ν.Completion (m + 1) v' =
            π_l⁻¹ • exteriorPower.ιMulti ν.Completion (m + 1) v := by
          have hupd : v' = Function.update v_mid (Fin.last m) (π_l⁻¹ • v_mid (Fin.last m)) := by
            ext j r
            refine Fin.lastCases ?_ (fun p ↦ ?_) j
            · simp [v', v_mid, v_last']
            · simp [v', v_mid, Fin.castSucc_lt_last p |>.ne, Fin.snoc_castSucc]
          rw [hupd, AlternatingMap.map_update_smul, Function.update_eq_self, hι_mid]
        have hv'_wedge : ‖exteriorPower.ιMulti ν.Completion (m + 1) v'‖ = 1 := by
          rw [hι_v', norm_smul, norm_inv, hπ_norm, inv_mul_cancel₀]
          rw [← hπ_norm]; exact (norm_pos_iff.mpr hπ_ne).ne'
        exact ⟨v', hv'_li, hv'_span, hv'_norm, hv'_wedge⟩

/-- A normalized basis `v : Fin i → K_ν^n` of a subspace `L` is exterior-orthonormal
if `‖v₀ ∧ ⋯ ∧ v_{i-1}‖ = 1`. -/
def IsOrthonormalBasisOf (ν : Place k K) {n i : ℕ}
    (L : Submodule ν.Completion (Fin n → ν.Completion))
    (v : Fin i → Fin n → ν.Completion) : Prop :=
  LinearIndependent ν.Completion v ∧ Submodule.span ν.Completion (Set.range v) = L ∧
    (∀ j : Fin i, ‖v j‖ = 1) ∧ ‖exteriorPower.ιMulti ν.Completion i v‖ = 1
theorem isOrthonormalBasisOf_iff (ν : Place k K) {n i : ℕ}
    (L : Submodule ν.Completion (Fin n → ν.Completion)) (v : Fin i → Fin n → ν.Completion) :
    IsOrthonormalBasisOf ν L v ↔ LinearIndependent ν.Completion v ∧
      Submodule.span ν.Completion (Set.range v) = L ∧ (∀ j : Fin i, ‖v j‖ = 1) ∧
        ‖exteriorPower.ιMulti ν.Completion i v‖ = 1 := Iff.rfl
/-- Every exterior-orthonormal basis of a subspace `L` is an orthonormal set in the Parseval
sense (`IsOrthonormal`). -/
theorem IsOrthonormalBasisOf.isOrthonormal (ν : Place k K) {n i : ℕ}
    {L : Submodule ν.Completion (Fin n → ν.Completion)} {v : Fin i → Fin n → ν.Completion}
    (hv : IsOrthonormalBasisOf ν L v) : IsOrthonormal ν v := by
  refine ⟨fun a ↦ ?_, hv.2.2.1⟩
  rcases lt_or_ge i n with hin | hni
  · obtain ⟨g, hg, hgv⟩ := exists_mem_specialOrthoGroup_cols_prefix ν hin hv.2.2.1 hv.2.2.2
    have hparse : ∑ j : Fin i, a j • v j = (g : Matrix (Fin n) (Fin n) ν.Completion).mulVec
        (∑ j : Fin i, a j • stdBasis ν n ⟨j.1, lt_trans j.2 hin⟩) := by
      rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul]; congr 1; ext r; rw [← hgv j]
      simp [stdBasis_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hparse, norm_mulVec_eq_of_mem_orthoGroup ν (specialOrthoGroup_le_orthoGroup ν n hg)]
    have hstd := (isOrthonormal_stdBasis ν n).1
      (fun l : Fin n ↦ if hl : l.1 < i then a ⟨l.1, hl⟩ else 0)
    have hsum_eq : (∑ l : Fin n,
        (if hl : l.1 < i then a ⟨l.1, hl⟩ else 0) • stdBasis ν n l) =
        ∑ j : Fin i, a j • stdBasis ν n ⟨j.1, lt_trans j.2 hin⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.1 < i)]
      have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ l.1 < i),
          (if hl : l.1 < i then a ⟨l.1, hl⟩ else 0) • stdBasis ν n l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun (l : Fin n) hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
        (fun l _ ↦ Finset.mem_univ _) (fun a₁ a₂ _ _ h ↦ Fin.ext (by simpa using h))
        (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2])
    rw [hsum_eq] at hstd; rw [hstd]
    rcases isEmpty_or_nonempty (Fin i) with hempty | hne
    · have hi0 : i = 0 := by simpa only [Fintype.card_fin] using Fintype.card_eq_zero_iff.mpr hempty
      subst hi0; simp
    · have _ : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_lt hin⟩⟩
      refine le_antisymm (ciSup_le fun l ↦ ?_) (ciSup_le fun j ↦ ?_)
      · split_ifs with hl
        · rw [(isOrthonormal_stdBasis ν n).2 l, mul_one]
          calc ‖a ⟨l.1, hl⟩‖ = ‖a ⟨l.1, hl⟩‖ * ‖v ⟨l.1, hl⟩‖ := by
                rw [hv.2.2.1 ⟨l.1, hl⟩, mul_one]
            _ ≤ ⨆ x : Fin i, ‖a x‖ * ‖v x‖ :=
                le_ciSup (Finite.bddAbove_range fun x : Fin i ↦ ‖a x‖ * ‖v x‖) ⟨l.1, hl⟩
        · simp only [norm_zero, zero_mul]
          exact Real.iSup_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · have hle := le_ciSup (Finite.bddAbove_range fun l : Fin n ↦
          ‖if hl : l.1 < i then a ⟨l.1, hl⟩ else 0‖ * ‖stdBasis ν n l‖)
            ⟨j.1, lt_trans j.2 hin⟩
        change ‖if hl : j.1 < i then a ⟨j.1, hl⟩ else 0‖ *
            ‖stdBasis ν n ⟨j.1, lt_trans j.2 hin⟩‖ ≤ _ at hle
        split_ifs at hle with hlt
        · rw [(isOrthonormal_stdBasis ν n).2 _, mul_one] at hle
          rwa [hv.2.2.1 j, mul_one]
        · exact absurd j.2 hlt
  · have hin_eq : i = n := le_antisymm
      (by simpa [Module.finrank_fin_fun] using hv.1.fintype_card_le_finrank) hni
    subst hin_eq
    let V : Matrix (Fin i) (Fin i) ν.Completion := (Matrix.of v).transpose
    have hV_int : ∀ r s, V r s ∈ ν.completionPlace.integers := fun r s ↦
      (mem_completionIntegers_iff_norm_le_one ν _).mpr
        ((norm_le_pi_norm (v s) r).trans (hv.2.2.1 s).le)
    have hV_det : ‖V.det‖ = 1 := by
      rw [Matrix.det_transpose, ← norm_ιMulti_top ν v]; exact hv.2.2.2
    let g := orthoGroup.mk ν V hV_int hV_det
    have hcols := isOrthonormal_cols_of_mem_orthoGroup ν g.2
    have hsum : (∑ j : Fin i, a j • v j) =
        ∑ j : Fin i, a j • fun r ↦ (g.1 : Matrix (Fin i) (Fin i) ν.Completion) r j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ext r; simp [g, V]
    rw [hsum, hcols.1 a]
    exact iSup_congr fun j ↦ by
      have h2 := hcols.2 j
      have h1 := hv.2.2.1 j
      rw [h1, h2]

/-- Conversely, any Parseval-orthonormal basis `v : Fin n → K_ν^n` of `K_ν^n` satisfies
`‖v₀ ∧ ⋯ ∧ v_{n-1}‖ = 1`. -/
theorem isOrthonormalBasisOf_top_of_isOrthonormal (ν : Place k K) {n : ℕ}
    {v : Fin n → Fin n → ν.Completion} (hv : IsOrthonormal ν v) :
    IsOrthonormalBasisOf ν ⊤ v := by
  refine ⟨hv.linearIndependent, ?_, hv.2, ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq le_top ?_
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, finrank_top,
      Module.finrank_fin_fun]
  · obtain ⟨g, hg, hgv⟩ := mem_orthoGroup_of_isOrthonormal ν hv
    rw [norm_ιMulti_top, ← Matrix.det_transpose, ← hgv]; exact hg.2

private lemma exists_matrix_eq_smul_basis (ν : Place k K) {n i : ℕ}
    {v x : Fin i → Fin n → ν.Completion}
    (hspan : Submodule.span ν.Completion (Set.range x) =
      Submodule.span ν.Completion (Set.range v)) :
    ∃ A : Matrix (Fin i) (Fin i) ν.Completion,
      ∀ p : Fin i, v p = ∑ q : Fin i, A p q • x q := by
  have h : ∀ p : Fin i, ∃ r : Fin i → ν.Completion, v p = ∑ q, r q • x q := fun p ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion (v := x)).mp
      (by rw [hspan]; exact Submodule.subset_span ⟨p, rfl⟩)
    exact ⟨c, hc.symm⟩
  choose A hA using h; exact ⟨Matrix.of A, hA⟩

private lemma norm_ιMulti_le_one_of_norm_le_one (ν : Place k K) {n m : ℕ}
    (z : Fin m → Fin n → ν.Completion) (hz : ∀ p, ‖z p‖ ≤ 1) :
    ‖exteriorPower.ιMulti ν.Completion m z‖ ≤ 1 := by
  rw [norm_ιMulti_eq_iSup_plucker]
  rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) m) with hempty | hne
  · rw [Real.iSup_of_isEmpty]; exact zero_le_one
  · refine ciSup_le fun s ↦ ?_
    rw [TauCeti.plucker_apply]
    refine norm_det_le_one_of_mem_integers ν _ fun p q ↦ ?_
    exact (mem_completionIntegers_iff_norm_le_one ν _).mpr ((norm_le_pi_norm (z p) _).trans (hz p))

private lemma norm_ιMulti_append_le_of_li (ν : Place k K) {n i j : ℕ}
    {v : Fin i → Fin n → ν.Completion} {w : Fin j → Fin n → ν.Completion}
    (hli : LinearIndependent ν.Completion (Fin.append v w)) :
    ‖exteriorPower.ιMulti ν.Completion (i + j) (Fin.append v w)‖ ≤
      ‖exteriorPower.ιMulti ν.Completion i v‖ * ‖exteriorPower.ιMulti ν.Completion j w‖ := by
  have hv_li : LinearIndependent ν.Completion v := by
    convert hli.comp (Fin.castAdd j) (Fin.castAdd_injective i j)
    ext p r; simp [Fin.append_left]
  have hw_li : LinearIndependent ν.Completion w := by
    convert hli.comp (Fin.natAdd i) (Fin.natAdd_injective j i)
    ext p r; simp [Fin.append_right]
  let L := Submodule.span ν.Completion (Set.range v)
  let L' := Submodule.span ν.Completion (Set.range w)
  have hL : Module.finrank ν.Completion L = i := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hL' : Module.finrank ν.Completion L' = j := by
    rw [finrank_span_eq_card hw_li, Fintype.card_fin]
  obtain ⟨x, _, hx_span, hx_norm, hx_wedge⟩ := exists_isOrthonormalBasis_of_submodule ν L hL
  obtain ⟨y, _, hy_span, hy_norm, hy_wedge⟩ := exists_isOrthonormalBasis_of_submodule ν L' hL'
  obtain ⟨MA, hA_eq⟩ := exists_matrix_eq_smul_basis ν hx_span
  obtain ⟨MB, hB_eq⟩ := exists_matrix_eq_smul_basis ν hy_span
  have hv_mat : v = fun p ↦ ∑ q, MA p q • x q := funext hA_eq
  have hw_mat : w = fun p ↦ ∑ q, MB p q • y q := funext hB_eq
  have hv_norm : ‖exteriorPower.ιMulti ν.Completion i v‖ = ‖MA.det‖ := by
    rw [hv_mat, norm_ιMulti_smul_matrix, hx_wedge, mul_one]
  have hw_norm : ‖exteriorPower.ιMulti ν.Completion j w‖ = ‖MB.det‖ := by
    rw [hw_mat, norm_ιMulti_smul_matrix, hy_wedge, mul_one]
  have hMA_mul : (MA * Matrix.of x).row = v := by ext p r; simp [Matrix.mul_apply, hv_mat]
  have hMB_mul : (MB * Matrix.of y).row = w := by ext p r; simp [Matrix.mul_apply, hw_mat]
  have hxy_norm : ‖exteriorPower.ιMulti ν.Completion (i + j) (Fin.append x y)‖ ≤ 1 :=
    norm_ιMulti_le_one_of_norm_le_one ν _
      (Fin.addCases (fun a ↦ by simpa using (hx_norm a).le)
        (fun b ↦ by simpa using (hy_norm b).le))
  rw [hv_norm, hw_norm, norm_ιMulti_eq_iSup_plucker]
  rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) (i + j)) with hempty | hne
  · rw [Real.iSup_of_isEmpty]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · refine ciSup_le fun s ↦ ?_
    have hpl := Matrix.plucker_append_mul MA MB (Matrix.of x) (Matrix.of y) s
    rw [hMA_mul, hMB_mul] at hpl; rw [hpl, norm_mul, norm_mul]
    have hs_le : ‖TauCeti.plucker (Fin.append x y) s‖ ≤ 1 :=
      (le_ciSup (Finite.bddAbove_range fun t ↦ ‖TauCeti.plucker (Fin.append x y) t‖) s).trans
        (by rwa [← norm_ιMulti_eq_iSup_plucker])
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs_le

/-- Hadamard's inequality for exterior products: for any `v : Fin i → K_ν^n` and
`w : Fin j → K_ν^n`,
`‖v₀ ∧ ⋯ ∧ v_{i-1} ∧ w₀ ∧ ⋯ ∧ w_{j-1}‖ ≤ ‖v₀ ∧ ⋯ ∧ v_{i-1}‖ * ‖w₀ ∧ ⋯ ∧ w_{j-1}‖`. -/
theorem norm_ιMulti_append_le (ν : Place k K) {n i j : ℕ}
    (v : Fin i → Fin n → ν.Completion) (w : Fin j → Fin n → ν.Completion) :
    ‖exteriorPower.ιMulti ν.Completion (i + j) (Fin.append v w)‖ ≤
      ‖exteriorPower.ιMulti ν.Completion i v‖ * ‖exteriorPower.ιMulti ν.Completion j w‖ := by
  by_cases hli : LinearIndependent ν.Completion (Fin.append v w)
  · exact norm_ιMulti_append_le_of_li ν hli
  · have hzero : exteriorPower.ιMulti ν.Completion (i + j) (Fin.append v w) = 0 :=
      (exteriorPower.ιMulti ν.Completion (i + j)).map_linearDependent _ hli
    rw [hzero, norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Hadamard's inequality in `ExteriorAlgebra K_ν (K_ν^n)`: for decomposable `i`- and `j`-vectors,
`‖v * w‖ ≤ ‖v‖ * ‖w‖`. -/
theorem norm_mul_ιMulti_le (ν : Place k K) {n i j : ℕ}
    (v : Fin i → Fin n → ν.Completion) (w : Fin j → Fin n → ν.Completion) :
    ‖(exteriorPower.ιMulti ν.Completion i v :
        ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) *
      (exteriorPower.ιMulti ν.Completion j w :
        ExteriorAlgebra ν.Completion (Fin n → ν.Completion))‖ ≤
      ‖exteriorPower.ιMulti ν.Completion i v‖ * ‖exteriorPower.ιMulti ν.Completion j w‖ := by
  have hcoe : (exteriorPower.ιMulti ν.Completion i v :
        ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) *
      (exteriorPower.ιMulti ν.Completion j w :
        ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) =
      (exteriorPower.ιMulti ν.Completion (i + j) (Fin.append v w) :
        ExteriorAlgebra ν.Completion (Fin n → ν.Completion)) := by
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  rw [hcoe]; exact norm_ιMulti_append_le ν v w

private lemma exists_unit_smul_map_ιMulti_eq_lt (ν : Place k K) {n i : ℕ} (hlt : i < n)
    {v w : Fin i → Fin n → ν.Completion} (hv : LinearIndependent ν.Completion v)
    (hw : LinearIndependent ν.Completion w)
    (hnorm : ‖exteriorPower.ιMulti ν.Completion i v‖ = ‖exteriorPower.ιMulti ν.Completion i w‖) :
    ∃ c : ν.Completion, ‖c‖ = 1 ∧ ∃ g ∈ specialOrthoGroup ν n,
      c • exteriorPower.map i (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
        (exteriorPower.ιMulti ν.Completion i v) = exteriorPower.ιMulti ν.Completion i w := by
  let L := Submodule.span ν.Completion (Set.range v)
  let L' := Submodule.span ν.Completion (Set.range w)
  have hL : Module.finrank ν.Completion L = i := by rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hL' : Module.finrank ν.Completion L' = i := by rw [finrank_span_eq_card hw, Fintype.card_fin]
  obtain ⟨x, _, hx_span, hx_norm, hx_wedge⟩ := exists_isOrthonormalBasis_of_submodule ν L hL
  obtain ⟨y, _, hy_span, hy_norm, hy_wedge⟩ := exists_isOrthonormalBasis_of_submodule ν L' hL'
  obtain ⟨MA, hA_eq⟩ := exists_matrix_eq_smul_basis ν hx_span
  obtain ⟨MB, hB_eq⟩ := exists_matrix_eq_smul_basis ν hy_span
  let c := MA.det; let c' := MB.det
  have hv_eq : exteriorPower.ιMulti ν.Completion i v =
      c • exteriorPower.ιMulti ν.Completion i x := by
    rw [show v = fun p ↦ ∑ q, MA p q • x q from funext hA_eq]; exact ιMulti_smul_matrix ν MA x
  have hw_eq : exteriorPower.ιMulti ν.Completion i w =
      c' • exteriorPower.ιMulti ν.Completion i y := by
    rw [show w = fun p ↦ ∑ q, MB p q • y q from funext hB_eq]; exact ιMulti_smul_matrix ν MB y
  have hc_norm : ‖c‖ = ‖exteriorPower.ιMulti ν.Completion i v‖ := by
    rw [hv_eq, norm_smul, hx_wedge, mul_one]
  have hc'_norm : ‖c'‖ = ‖exteriorPower.ιMulti ν.Completion i w‖ := by
    rw [hw_eq, norm_smul, hy_wedge, mul_one]
  have hc_ne : c ≠ 0 := by
    rw [← norm_pos_iff, hc_norm, norm_pos_iff]; exact (exteriorPower.ιMulti_ne_zero_iff v).mpr hv
  have hratio : ‖c' * c⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hc'_norm, hc_norm, hnorm, mul_inv_cancel₀]
    rw [← hnorm, norm_ne_zero_iff]; exact (exteriorPower.ιMulti_ne_zero_iff v).mpr hv
  obtain ⟨g, hg, hgx⟩ := exists_mem_specialOrthoGroup_cols_prefix ν hlt hx_norm hx_wedge
  obtain ⟨g', hg', hg'y⟩ := exists_mem_specialOrthoGroup_cols_prefix ν hlt hy_norm hy_wedge
  refine ⟨c' * c⁻¹, hratio, g' * g⁻¹, (specialOrthoGroup ν n).mul_mem hg'
    ((specialOrthoGroup ν n).inv_mem hg), ?_⟩
  have hmap_x : exteriorPower.map i
      ((g' * g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ν.Completion) :
        Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
      (exteriorPower.ιMulti ν.Completion i x) = exteriorPower.ιMulti ν.Completion i y := by
    rw [exteriorPower.map_apply_ιMulti]; congr 1; ext j r
    have hcol_g : x j = (g : Matrix (Fin n) (Fin n) ν.Completion).mulVec
        (stdBasis ν n ⟨j.1, lt_trans j.2 hlt⟩) := by
      rw [← hgx j]; ext s; rw [Matrix.mulVec_apply, stdBasis_apply, dotProduct_single, mul_one]; rfl
    have hcol_g' : y j = (g' : Matrix (Fin n) (Fin n) ν.Completion).mulVec
        (stdBasis ν n ⟨j.1, lt_trans j.2 hlt⟩) := by
      rw [← hg'y j]; ext s
      rw [Matrix.mulVec_apply, stdBasis_apply, dotProduct_single, mul_one]; rfl
    dsimp only [Function.comp_apply]
    rw [Matrix.mulVecLin_apply, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_inv]
    have hu : IsUnit (g : Matrix (Fin n) (Fin n) ν.Completion).det :=
      isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [hg.1.2]; exact zero_lt_one))
    have hmul : (g' : Matrix (Fin n) (Fin n) ν.Completion) *
        (g : Matrix (Fin n) (Fin n) ν.Completion)⁻¹ *
        (g : Matrix (Fin n) (Fin n) ν.Completion) =
        (g' : Matrix (Fin n) (Fin n) ν.Completion) := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    have hres : ((g' : Matrix (Fin n) (Fin n) ν.Completion) *
        (g : Matrix (Fin n) (Fin n) ν.Completion)⁻¹).mulVec (x j) = y j := by
      rw [hcol_g, Matrix.mulVec_mulVec (stdBasis ν n ⟨j.1, lt_trans j.2 hlt⟩)
        ((g' : Matrix (Fin n) (Fin n) ν.Completion) *
          (g : Matrix (Fin n) (Fin n) ν.Completion)⁻¹)
        (g : Matrix (Fin n) (Fin n) ν.Completion), hmul, ← hcol_g']
    exact congrFun hres r
  rw [hv_eq, map_smul, hmap_x, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one, ← hw_eq]

private lemma exists_unit_smul_map_ιMulti_eq_top (ν : Place k K) {i : ℕ}
    {v w : Fin i → Fin i → ν.Completion} (hv : LinearIndependent ν.Completion v)
    (hnorm : ‖exteriorPower.ιMulti ν.Completion i v‖ = ‖exteriorPower.ιMulti ν.Completion i w‖) :
    ∃ c : ν.Completion, ‖c‖ = 1 ∧ ∃ g ∈ specialOrthoGroup ν i,
      c • exteriorPower.map i (g : Matrix (Fin i) (Fin i) ν.Completion).mulVecLin
        (exteriorPower.ιMulti ν.Completion i v) = exteriorPower.ιMulti ν.Completion i w := by
  let e : Fin i → Fin i → ν.Completion := fun p q ↦ if p = q then 1 else 0
  have hdv : exteriorPower.ιMulti ν.Completion i v =
      (Matrix.of v).det • exteriorPower.ιMulti ν.Completion i e := by
    conv_lhs => rw [show v = fun p ↦ ∑ q, Matrix.of v p q • e q from funext fun p ↦ by
      ext r; simp [e, Finset.sum_apply]]
    exact ιMulti_smul_matrix ν (Matrix.of v) e
  have hdw : exteriorPower.ιMulti ν.Completion i w =
      (Matrix.of w).det • exteriorPower.ιMulti ν.Completion i e := by
    conv_lhs => rw [show w = fun p ↦ ∑ q, Matrix.of w p q • e q from funext fun p ↦ by
      ext r; simp [e, Finset.sum_apply]]
    exact ιMulti_smul_matrix ν (Matrix.of w) e
  have hd_ne : (Matrix.of v).det ≠ 0 := fun h0 ↦
    (exteriorPower.ιMulti_ne_zero_iff v).mpr hv (by rw [hdv, h0, zero_smul])
  have h1 : ‖exteriorPower.ιMulti ν.Completion i e‖ = 1 := by
    rw [norm_ιMulti_top,
      show Matrix.of e = 1 from Matrix.ext fun a b ↦ by simp [e, Matrix.one_apply],
      Matrix.det_one, norm_one]
  have hratio : ‖(Matrix.of w).det * (Matrix.of v).det⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv]
    have hv_n : ‖(Matrix.of v).det‖ = ‖exteriorPower.ιMulti ν.Completion i v‖ := by
      rw [hdv, norm_smul, h1, mul_one]
    have hw_n : ‖(Matrix.of w).det‖ = ‖exteriorPower.ιMulti ν.Completion i w‖ := by
      rw [hdw, norm_smul, h1, mul_one]
    rw [hv_n, hw_n, hnorm, mul_inv_cancel₀]
    rw [← hnorm, norm_ne_zero_iff]; exact (exteriorPower.ιMulti_ne_zero_iff v).mpr hv
  refine ⟨(Matrix.of w).det * (Matrix.of v).det⁻¹, hratio, 1, (specialOrthoGroup ν i).one_mem, ?_⟩
  have h1map : exteriorPower.map i ((1 : Matrix.GeneralLinearGroup (Fin i) ν.Completion) :
      Matrix (Fin i) (Fin i) ν.Completion).mulVecLin (exteriorPower.ιMulti ν.Completion i v) =
      exteriorPower.ιMulti ν.Completion i v := by
    rw [exteriorPower.map_apply_ιMulti]; congr 1; ext p r; simp
  have hscal : ((Matrix.of w).det * (Matrix.of v).det⁻¹) * (Matrix.of v).det =
      (Matrix.of w).det := by rw [mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
  rw [h1map, hdv, smul_smul, hscal, hdw]

/-- For `i ≤ n`, `O_n(K_ν)` (in fact `SO_n(K_ν)`) acts transitively up to unit-norm homothety
on nonzero decomposable `i`-vectors of equal norm. -/
theorem exists_unit_smul_map_ιMulti_eq (ν : Place k K) {n i : ℕ} (hin : i ≤ n)
    {v w : Fin i → Fin n → ν.Completion} (hv : LinearIndependent ν.Completion v)
    (hw : LinearIndependent ν.Completion w)
    (hnorm : ‖exteriorPower.ιMulti ν.Completion i v‖ = ‖exteriorPower.ιMulti ν.Completion i w‖) :
    ∃ c : ν.Completion, ‖c‖ = 1 ∧ ∃ g ∈ specialOrthoGroup ν n,
      c • exteriorPower.map i (g : Matrix (Fin n) (Fin n) ν.Completion).mulVecLin
        (exteriorPower.ιMulti ν.Completion i v) = exteriorPower.ιMulti ν.Completion i w := by
  rcases lt_or_eq_of_le hin with hlt | rfl
  · exact exists_unit_smul_map_ιMulti_eq_lt ν hlt hv hw hnorm
  · exact exists_unit_smul_map_ιMulti_eq_top ν hv hnorm

end Orthogonality

end Papers.arxiv_2403_19453
