module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "An RSA Cryptosystem over a
   Halidon Group Ring of a Dihedral Group", arXiv:2410.20912, https://arxiv.org/abs/2410.20912.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20912.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring

/-!
# Block-Circulant Matrix Representation of the Dihedral Group Algebra (Theorem 1)

Formalizes Theorem 1 of A. Telveenus, *An RSA Cryptosystem over a Halidon Group Ring of a Dihedral
Group* (`arXiv:2410.20912`, Section 2, lines 82–93), proving under standard Lean axioms that the
dihedral group algebra `R D_m = MonoidAlgebra R (DihedralGroup m)` is isomorphic as an `R`-algebra
to a `2m × 2m` block-circulant matrix subalgebra `V ≤ Matrix (Fin (2 * m)) (Fin (2 * m)) R`, and
consequently `(R D_m)ˣ ≃* Vˣ`.

## Main definitions

- `Papers.arxiv_2410_20912.dihedralMatrixAlgHom`: the faithful `R`-algebra homomorphism
  `R D_m →ₐ[R] Matrix (Fin (2 * m)) (Fin (2 * m)) R` sending `u` to `(dihedralMatrix u)ᵀ`
  (equivalently `dihedralMatrix (dihedralInvolution u)`).
- `Papers.arxiv_2410_20912.dihedralMatrixSubalgebra`: the matrix subalgebra
  `V = { dihedralMatrix u | u ∈ R D_m } ≤ Matrix (Fin (2 * m)) (Fin (2 * m)) R`.

## Main results

- `Papers.arxiv_2410_20912.dihedralMatrix_mul`: `A_{u * v} = A_v * A_u` (anti-multiplicativity
  of the matrix `A_u` of lines 87–92).
- `Papers.arxiv_2410_20912.theorem1_algebraEquiv`: `R D_m ≃ₐ[R] V` as `R`-algebras (Theorem 1).
- `Papers.arxiv_2410_20912.theorem1_unitsEquiv`: `(R D_m)ˣ ≃* Vˣ` (Theorem 1 units corollary).
- `Papers.arxiv_2410_20912.dihedralMatrix_antiEquiv`: `(R D_m)ᵐᵒᵖ ≃ₐ[R] V` showing that the
  literal map `u ↦ A_u` is an `R`-algebra anti-isomorphism onto the same subalgebra `V`, hence
  preserves `1`, invertibility, and inverses.
- `Papers.arxiv_2410_20912.dihedralMatrix_not_mulHom_three`: explicit compiling witness over
  `ℤ` for `m = 3` showing `A_{a * b} ≠ A_a * A_b`, documenting why `u ↦ A_u` is an
  anti-isomorphism while `u ↦ A_uᵀ = A_{ι(u)}` is an `R`-algebra isomorphism onto `V`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_20912

section RowCirculantLemmas

private lemma transpose_circulant_apply {R : Type*} {m : ℕ} (a : Fin m → R) (i j : Fin m) :
    (Matrix.circulant a)ᵀ i j = a (j - i) := rfl

private lemma transpose_circulant_mul {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (a b : Fin m → R) :
    (Matrix.circulant a)ᵀ * (Matrix.circulant b)ᵀ =
      (Matrix.circulant (fun d : Fin m ↦ ∑ r : Fin m, a r * b (d - r)))ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_circulant_apply]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
  simp only [Equiv.subRight_apply]
  congr 2
  abel

private lemma transpose_circulant_add {R : Type*} [Add R] {m : ℕ} (a b : Fin m → R) :
    (Matrix.circulant a)ᵀ + (Matrix.circulant b)ᵀ = (Matrix.circulant (a + b))ᵀ := by
  ext i j; rfl

private lemma transpose_circulant_zero {R : Type*} [Zero R] {m : ℕ} :
    (Matrix.circulant (0 : Fin m → R))ᵀ = 0 := by
  ext i j; rfl

private lemma transpose_circulant_single_one {R : Type*} [Semiring R] {m : ℕ} [NeZero m] :
    (Matrix.circulant (fun k : Fin m ↦ if k = 0 then (1 : R) else 0))ᵀ = 1 := by
  ext i j
  simp [Matrix.one_apply, sub_eq_zero, eq_comm]

private lemma transpose_transpose_circulant_eq {R : Type*} {m : ℕ} [NeZero m] (a : Fin m → R) :
    ((Matrix.circulant a)ᵀ)ᵀ = (Matrix.circulant (fun k : Fin m ↦ a (-k)))ᵀ := by
  ext i j
  change a (i - j) = a (-(j - i))
  congr 1
  abel

end RowCirculantLemmas

section MatrixRepresentation

/-- `dihedralBlockMatrix` sends `1` to the identity matrix. -/
theorem dihedralBlockMatrix_one {R : Type*} [Semiring R] {m : ℕ} [NeZero m] :
    dihedralBlockMatrix (1 : MonoidAlgebra R (DihedralGroup m)) = 1 := by
  rw [dihedralBlockMatrix_eq]
  have hneg : (fun k : Fin m ↦ rotCoeff (1 : MonoidAlgebra R (DihedralGroup m)) (-k)) =
      fun k : Fin m ↦ if k = 0 then (1 : R) else 0 := by
    ext k
    simp [rotCoeff_one, neg_eq_zero]
  have hpos : rotCoeff (1 : MonoidAlgebra R (DihedralGroup m)) =
      fun k : Fin m ↦ if k = 0 then (1 : R) else 0 := by
    ext k
    simp [rotCoeff_one]
  have href : refCoeff (1 : MonoidAlgebra R (DihedralGroup m)) = 0 := by
    ext k
    simp [refCoeff_one]
  have href_neg : (fun k : Fin m ↦ refCoeff (1 : MonoidAlgebra R (DihedralGroup m)) (-k)) = 0 := by
    ext k
    simp [refCoeff_one]
  rw [hneg, hpos, href_neg, href, transpose_circulant_single_one, transpose_circulant_zero,
    Matrix.fromBlocks_one]

/-- `dihedralBlockMatrix` is additive. -/
theorem dihedralBlockMatrix_add {R : Type*} [Semiring R] {m : ℕ}
    (u v : MonoidAlgebra R (DihedralGroup m)) :
    dihedralBlockMatrix (u + v) = dihedralBlockMatrix u + dihedralBlockMatrix v := by
  rw [dihedralBlockMatrix_eq, dihedralBlockMatrix_eq, dihedralBlockMatrix_eq,
    Matrix.fromBlocks_add]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

/-- `dihedralBlockMatrix` is `R`-linear. -/
theorem dihedralBlockMatrix_smul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (u : MonoidAlgebra R (DihedralGroup m)) :
    dihedralBlockMatrix (c • u) = c • dihedralBlockMatrix u := by
  rw [dihedralBlockMatrix_eq, dihedralBlockMatrix_eq, Matrix.fromBlocks_smul]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

/-- Anti-multiplicativity of `dihedralBlockMatrix`: `A_{u * v} = A_v * A_u`
over any commutative semiring `R`. -/
theorem dihedralBlockMatrix_mul {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
    (u v : MonoidAlgebra R (DihedralGroup m)) :
    dihedralBlockMatrix (u * v) = dihedralBlockMatrix v * dihedralBlockMatrix u := by
  rw [dihedralBlockMatrix_eq, dihedralBlockMatrix_eq, dihedralBlockMatrix_eq,
    Matrix.fromBlocks_multiply]
  simp only [transpose_circulant_mul, transpose_circulant_add]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine congrArg (fun f ↦ (Matrix.circulant f)ᵀ) (funext fun d ↦ ?_)
    change rotCoeff (u * v) (-d) =
      (∑ r : Fin m, rotCoeff v (-r) * rotCoeff u (-(d - r))) +
        (∑ r : Fin m, refCoeff v r * refCoeff u (-(d - r)))
    rw [rotCoeff_mul]
    congr 1
    · refine Fintype.sum_equiv (Equiv.addLeft d) _ _ fun i ↦ ?_
      change rotCoeff u i * rotCoeff v (-d - i) =
        rotCoeff v (-(d + i)) * rotCoeff u (-(d - (d + i)))
      rw [mul_comm (rotCoeff u i)]
      congr 2 <;> abel
    · refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun i ↦ ?_
      change refCoeff u i * refCoeff v (i - -d) =
        refCoeff v (i + d) * refCoeff u (-(d - (i + d)))
      rw [mul_comm (refCoeff u i)]
      congr 2 <;> abel
  · refine congrArg (fun f ↦ (Matrix.circulant f)ᵀ) (funext fun d ↦ ?_)
    change refCoeff (u * v) d =
      (∑ r : Fin m, rotCoeff v (-r) * refCoeff u (d - r)) +
        (∑ r : Fin m, refCoeff v r * rotCoeff u (d - r))
    rw [refCoeff_mul, add_comm]
    congr 1
    · refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun i ↦ ?_
      simp only [Equiv.subLeft_apply, mul_comm (refCoeff u i)]
      congr 2 <;> abel
    · refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun i ↦ ?_
      simp only [Equiv.subLeft_apply, mul_comm (rotCoeff u i)]
      congr 2; abel
  · refine congrArg (fun f ↦ (Matrix.circulant f)ᵀ) (funext fun d ↦ ?_)
    change refCoeff (u * v) (-d) =
      (∑ r : Fin m, refCoeff v (-r) * rotCoeff u (-(d - r))) +
        (∑ r : Fin m, rotCoeff v r * refCoeff u (-(d - r)))
    rw [refCoeff_mul]
    congr 1
    · refine Fintype.sum_equiv (Equiv.addLeft d) _ _ fun i ↦ ?_
      change rotCoeff u i * refCoeff v (-d - i) =
        refCoeff v (-(d + i)) * rotCoeff u (-(d - (d + i)))
      rw [mul_comm (rotCoeff u i)]
      congr 2 <;> abel
    · refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun i ↦ ?_
      change refCoeff u i * rotCoeff v (i - -d) =
        rotCoeff v (i + d) * refCoeff u (-(d - (i + d)))
      rw [mul_comm (refCoeff u i)]
      congr 2 <;> abel
  · refine congrArg (fun f ↦ (Matrix.circulant f)ᵀ) (funext fun d ↦ ?_)
    change rotCoeff (u * v) d =
      (∑ r : Fin m, refCoeff v (-r) * refCoeff u (d - r)) +
        (∑ r : Fin m, rotCoeff v r * rotCoeff u (d - r))
    rw [rotCoeff_mul, add_comm]
    congr 1
    · refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun i ↦ ?_
      simp only [Equiv.subLeft_apply, mul_comm (refCoeff u i)]
      congr 2 <;> abel
    · refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun i ↦ ?_
      simp only [Equiv.subLeft_apply, mul_comm (rotCoeff u i)]
      congr 2; abel

/-- Transposing `A_u` applies the group-inversion involution `dihedralInvolution`. -/
theorem dihedralBlockMatrix_transpose {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (u : MonoidAlgebra R (DihedralGroup m)) :
    (dihedralBlockMatrix u)ᵀ = dihedralBlockMatrix (dihedralInvolution u) := by
  rw [dihedralBlockMatrix_eq, dihedralBlockMatrix_eq, Matrix.fromBlocks_transpose]
  simp only [transpose_transpose_circulant_eq]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact congrArg (fun f ↦ (Matrix.circulant f)ᵀ) (funext fun k ↦ by simp)

/-- `dihedralBlockMatrix` is injective for `[NeZero m]`. -/
theorem dihedralBlockMatrix_injective {R : Type*} [Semiring R] {m : ℕ} [NeZero m] :
    Function.Injective (dihedralBlockMatrix (R := R) (m := m)) := by
  intro u v h
  refine dihedral_ext (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk := congrFun (congrFun h (Sum.inr 0)) (Sum.inr k)
    simpa [dihedralBlockMatrix_eq, transpose_circulant_apply] using hk
  · have hk := congrFun (congrFun h (Sum.inl 0)) (Sum.inr k)
    simpa [dihedralBlockMatrix_eq, transpose_circulant_apply] using hk

/-- `dihedralMatrix` sends `1` to `1`. -/
theorem dihedralMatrix_one {R : Type*} [Semiring R] {m : ℕ} [NeZero m] :
    dihedralMatrix (1 : MonoidAlgebra R (DihedralGroup m)) = 1 := by
  rw [dihedralMatrix_eq, dihedralBlockMatrix_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- `dihedralMatrix` is additive. -/
theorem dihedralMatrix_add {R : Type*} [Semiring R] {m : ℕ}
    (u v : MonoidAlgebra R (DihedralGroup m)) :
    dihedralMatrix (u + v) = dihedralMatrix u + dihedralMatrix v := by
  rw [dihedralMatrix_eq, dihedralMatrix_eq, dihedralMatrix_eq, dihedralBlockMatrix_add,
    Matrix.reindex_apply, Matrix.submatrix_add]
  rfl

/-- `dihedralMatrix` is `R`-linear. -/
theorem dihedralMatrix_smul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (u : MonoidAlgebra R (DihedralGroup m)) :
    dihedralMatrix (c • u) = c • dihedralMatrix u := by
  rw [dihedralMatrix_eq, dihedralMatrix_eq, dihedralBlockMatrix_smul,
    Matrix.reindex_apply, Matrix.submatrix_smul]
  rfl

/-- Anti-multiplicativity of the `2m × 2m` matrix `A_u`: `A_{u * v} = A_v * A_u`
(`arXiv:2410.20912`, Section 2, lines 87–92). -/
theorem dihedralMatrix_mul {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
    (u v : MonoidAlgebra R (DihedralGroup m)) :
    dihedralMatrix (u * v) = dihedralMatrix v * dihedralMatrix u := by
  rw [dihedralMatrix_eq, dihedralMatrix_eq, dihedralMatrix_eq, dihedralBlockMatrix_mul,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv (dihedralBlockMatrix v) (dihedralBlockMatrix u)
    (dihedralIndexEquiv m).symm (dihedralIndexEquiv m).symm (dihedralIndexEquiv m).symm).symm

/-- Transposing `dihedralMatrix u` equals `dihedralMatrix (dihedralInvolution u)`. -/
theorem dihedralMatrix_transpose {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
    (u : MonoidAlgebra R (DihedralGroup m)) :
    (dihedralMatrix u)ᵀ = dihedralMatrix (dihedralInvolution u) := by
  rw [dihedralMatrix_eq, dihedralMatrix_eq, ← dihedralBlockMatrix_transpose]
  ext i j
  rfl

/-- `dihedralMatrix` is injective for `[NeZero m]`. -/
theorem dihedralMatrix_injective {R : Type*} [Semiring R] {m : ℕ} [NeZero m] :
    Function.Injective (dihedralMatrix (R := R) (m := m)) := by
  intro u v h
  rw [dihedralMatrix_eq, dihedralMatrix_eq] at h
  exact dihedralBlockMatrix_injective
    ((Matrix.reindex (dihedralIndexEquiv m) (dihedralIndexEquiv m)).injective h)

/-- The faithful `R`-algebra homomorphism `R D_m →ₐ[R] Matrix (Fin (2 * m)) (Fin (2 * m)) R`
given by `u ↦ (dihedralMatrix u)ᵀ = dihedralMatrix (dihedralInvolution u)`. -/
noncomputable def dihedralMatrixAlgHom (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    MonoidAlgebra R (DihedralGroup m) →ₐ[R] Matrix (Fin (2 * m)) (Fin (2 * m)) R where
  toFun u := (dihedralMatrix u)ᵀ
  map_one' := by rw [dihedralMatrix_one, Matrix.transpose_one]
  map_mul' u v := by rw [dihedralMatrix_mul, Matrix.transpose_mul]
  map_zero' := by
    have h0 : dihedralMatrix (0 : MonoidAlgebra R (DihedralGroup m)) = 0 := by
      rw [← zero_smul R (0 : MonoidAlgebra R (DihedralGroup m)), dihedralMatrix_smul, zero_smul]
    rw [h0, Matrix.transpose_zero]
  map_add' u v := by rw [dihedralMatrix_add, Matrix.transpose_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, dihedralMatrix_smul,
      dihedralMatrix_one, Matrix.transpose_smul, Matrix.transpose_one]

/-- `dihedralMatrixAlgHom` is injective. -/
theorem dihedralMatrixAlgHom_injective (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    Function.Injective (dihedralMatrixAlgHom R m) := by
  intro u v h
  exact dihedralMatrix_injective (Matrix.transpose_injective h)

/-- The matrix subalgebra `V ≤ Mat_{2m}(R)` consisting of all block-circulant matrices `A_u`
(`arXiv:2410.20912`, Theorem 1). -/
noncomputable def dihedralMatrixSubalgebra (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    Subalgebra R (Matrix (Fin (2 * m)) (Fin (2 * m)) R) :=
  (dihedralMatrixAlgHom R m).range

/-- Membership in `V = dihedralMatrixSubalgebra R m` is exact equality with some `A_u`. -/
theorem mem_dihedralMatrixSubalgebra_iff {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    M ∈ dihedralMatrixSubalgebra R m ↔
      ∃ u : MonoidAlgebra R (DihedralGroup m), dihedralMatrix u = M := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨dihedralInvolution u, ?_⟩
    rw [← dihedralMatrix_transpose]
    exact hu
  · rintro ⟨u, rfl⟩
    refine ⟨dihedralInvolution u, ?_⟩
    change (dihedralMatrix (dihedralInvolution u))ᵀ = dihedralMatrix u
    rw [dihedralMatrix_transpose, dihedralInvolution_involutive]

/-- **Theorem 1** (`arXiv:2410.20912`, Section 2, lines 82–85):
`R D_m ≅ V` as `R`-algebras, where `V = dihedralMatrixSubalgebra R m ≤ Mat_{2m}(R)`. -/
noncomputable def theorem1_algebraEquiv (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    MonoidAlgebra R (DihedralGroup m) ≃ₐ[R] dihedralMatrixSubalgebra R m :=
  AlgEquiv.ofInjective (dihedralMatrixAlgHom R m) (dihedralMatrixAlgHom_injective R m)

/-- **Theorem 1, unit-group corollary** (`arXiv:2410.20912`, Section 2, line 84):
`U(R D_m) ≅ U(V)` as multiplicative groups. -/
noncomputable def theorem1_unitsEquiv (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    (MonoidAlgebra R (DihedralGroup m))ˣ ≃* (dihedralMatrixSubalgebra R m)ˣ :=
  Units.mapEquiv (theorem1_algebraEquiv R m).toRingEquiv.toMulEquiv

/-- The paper's literal assignment `u ↦ A_u` (`arXiv:2410.20912`, lines 86–92) is an `R`-algebra
anti-isomorphism `(R D_m)ᵐᵒᵖ ≃ₐ[R] V` onto the same subalgebra `V`. -/
noncomputable def dihedralMatrix_antiEquiv (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    (MonoidAlgebra R (DihedralGroup m))ᵐᵒᵖ ≃ₐ[R] dihedralMatrixSubalgebra R m := by
  let f : (MonoidAlgebra R (DihedralGroup m))ᵐᵒᵖ →ₐ[R] dihedralMatrixSubalgebra R m :=
    { toFun := fun u ↦
        ⟨dihedralMatrix u.unop, (mem_dihedralMatrixSubalgebra_iff _).mpr ⟨u.unop, rfl⟩⟩
      map_one' := Subtype.ext dihedralMatrix_one
      map_mul' := fun u v ↦ Subtype.ext (dihedralMatrix_mul v.unop u.unop)
      map_zero' := Subtype.ext (by
        change dihedralMatrix (0 : MonoidAlgebra R (DihedralGroup m)) = 0
        rw [← zero_smul R (0 : MonoidAlgebra R (DihedralGroup m)), dihedralMatrix_smul, zero_smul])
      map_add' := fun u v ↦ Subtype.ext (dihedralMatrix_add u.unop v.unop)
      commutes' := fun r ↦ Subtype.ext (by
        change dihedralMatrix (algebraMap R (MonoidAlgebra R (DihedralGroup m)) r) =
          algebraMap R (Matrix (Fin (2 * m)) (Fin (2 * m)) R) r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, dihedralMatrix_smul,
          dihedralMatrix_one]) }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    have hval : dihedralMatrix u.unop = dihedralMatrix v.unop := congrArg Subtype.val h
    exact MulOpposite.unop_injective (dihedralMatrix_injective hval)
  · rintro ⟨M, hM⟩
    rcases (mem_dihedralMatrixSubalgebra_iff M).mp hM with ⟨u, rfl⟩
    exact ⟨MulOpposite.op u, rfl⟩

/-- The literal assignment `u ↦ A_u` preserves inverses: if `u * v = 1` and `v * u = 1`, then
`A_u * A_v = 1` and `A_v * A_u = 1`. -/
theorem dihedralMatrix_mul_eq_one_of_mul_eq_one {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
    {u v : MonoidAlgebra R (DihedralGroup m)} (huv : u * v = 1) (hvu : v * u = 1) :
    dihedralMatrix u * dihedralMatrix v = 1 ∧ dihedralMatrix v * dihedralMatrix u = 1 := by
  constructor
  · rw [← dihedralMatrix_mul, hvu, dihedralMatrix_one]
  · rw [← dihedralMatrix_mul, huv, dihedralMatrix_one]

/-- Formalization-note witness for `arXiv:2410.20912`, Section 2 (lines 86–92): for `m = 3` over
`ℤ`, the literal map `u ↦ A_u` satisfies `A_{a * b} = A_b * A_a ≠ A_a * A_b`, showing that
`u ↦ A_u` is an algebra anti-isomorphism onto `V` whereas `u ↦ A_uᵀ = A_{ι(u)}` is an algebra
isomorphism onto the same subalgebra `V`. -/
theorem dihedralMatrix_not_mulHom_three :
    let a : MonoidAlgebra ℤ (DihedralGroup 3) := MonoidAlgebra.single (dihedralGenA 3) 1
    let b : MonoidAlgebra ℤ (DihedralGroup 3) := MonoidAlgebra.single (dihedralGenB 3) 1
    dihedralMatrix (a * b) = dihedralMatrix b * dihedralMatrix a ∧
      dihedralMatrix (a * b) ≠ dihedralMatrix a * dihedralMatrix b := by
  intro a b
  refine ⟨dihedralMatrix_mul a b, fun h ↦ ?_⟩
  have hba : dihedralMatrix (b * a) = dihedralMatrix a * dihedralMatrix b := dihedralMatrix_mul b a
  have heq : a * b = b * a := dihedralMatrix_injective (h.trans hba.symm)
  have hcoeff := congrArg (fun u ↦ refCoeff u (1 : Fin 3)) heq
  have h_ab : refCoeff (a * b) (1 : Fin 3) = 1 := by
    rw [refCoeff_eq]
    change (MonoidAlgebra.single (dihedralGenA 3) (1 : ℤ) *
      MonoidAlgebra.single (dihedralGenB 3) (1 : ℤ)).coeff
        (DihedralGroup.sr (-(1 : ZMod 3))) = 1
    rw [MonoidAlgebra.single_mul_single, one_mul]
    have hgen : dihedralGenA 3 * dihedralGenB 3 = DihedralGroup.sr (-(1 : ZMod 3)) := by
      simpa using dihedralGenA_pow_mul_b 3 1
    rw [hgen, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
  have h_ba : refCoeff (b * a) (1 : Fin 3) = 0 := by
    rw [refCoeff_eq]
    change (MonoidAlgebra.single (dihedralGenB 3) (1 : ℤ) *
      MonoidAlgebra.single (dihedralGenA 3) (1 : ℤ)).coeff
        (DihedralGroup.sr (-(1 : ZMod 3))) = 0
    rw [MonoidAlgebra.single_mul_single, one_mul, dihedralGen_ba (by decide),
      dihedralGenA_pow_mul_b, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro hsr
    have h12 : -((3 - 1 : ℕ) : ZMod 3) = -(1 : ZMod 3) := DihedralGroup.sr.inj hsr
    revert h12
    decide
  rw [h_ab, h_ba] at hcoeff
  norm_num at hcoeff

end MatrixRepresentation

end Papers.arxiv_2410_20912
