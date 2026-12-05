module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. Eshmirzayev, U. Bekbaev, "A description
   of automorphisms and derivations of all two-dimensional algebras over an arbitrary field",
   arXiv:2409.08814, https://arxiv.org/abs/2409.08814. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_08814/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix-Kronecker Characterizations of Structure Constants, Automorphisms, and Derivations

This module formalizes Section 2 (Definitions 2.1–2.4 and Equation (2.1)) of Sh. Eshmirzayev and
U. Bekbaev, *A Description of Automorphisms and Derivations of All Two-Dimensional Algebras over
an Arbitrary Field* (`arXiv:2409.08814`, under standard Lean axioms), together with the
two-dimensional $2 \times 2$ and $4 \times 4$ Kronecker matrix constructors connecting general
$m$-dimensional structure-constants matrices to `TwoDimAlgebra.StructMatrix`.

## Main declarations

- `Papers.arxiv_2409_08814.mscMatrix`: the $m \times m^2$ matrix of structure constants of an
  $m$-dimensional algebra with respect to a basis `b : Module.Basis (Fin m) F A`.
- `Papers.arxiv_2409_08814.repr_mul_eq_mscMatrix_mulVec`,
  `Papers.arxiv_2409_08814.map_mul_iff_toMatrix_mscMatrix`,
  `Papers.arxiv_2409_08814.automorph_iff_toMatrix_mscMatrix`,
  `Papers.arxiv_2409_08814.mem_derivationLieAlgebra_iff_toMatrix_mscMatrix`,
  `Papers.arxiv_2409_08814.nonempty_algEquiv_iff_exists_gl_mscMatrix`: Equation (2.1) and
  Definition 2.4 for general $m$-dimensional algebras via `Matrix.kroneckerMap (*)`.
- `Papers.arxiv_2409_08814.mat2Mk`, `Papers.arxiv_2409_08814.fin2ProdEquivFin4`,
  `Papers.arxiv_2409_08814.kron2x2`, `Papers.arxiv_2409_08814.reindex_mscMatrix_stdBasis`:
  two-dimensional $2 \times 2$ and $4 \times 4$ matrix constructors and Kronecker API.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 2,
Definitions 2.1–2.4 and Equation (2.1) (`\label{1}`, lines 58–96).

## Formalization Notes

None in Section 2 Definitions 2.1–2.4 or Equation (2.1).
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

/-! ### 1. General $m$-dimensional structure-constants matrix and Equation (2.1) -/

section MscMatrixDef

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]

/-- The $m \times m^2$ matrix of structure constants of an algebra `A` with respect to a basis
`b : Module.Basis (Fin m) F A`, with entry `(k, (i, j))` equal to the `k`-th coordinate of
`b i * b j`. -/
noncomputable def mscMatrix {m : ℕ} (b : Module.Basis (Fin m) F A) :
    Matrix (Fin m) (Fin m × Fin m) F :=
  Matrix.of fun k p ↦ b.repr (b p.1 * b p.2) k

/-- Definitional unfolding of `mscMatrix`. -/
theorem mscMatrix_def {m : ℕ} (b : Module.Basis (Fin m) F A) :
    mscMatrix b = Matrix.of fun k p ↦ b.repr (b p.1 * b p.2) k := (rfl)

@[simp, grind =]
theorem mscMatrix_apply {m : ℕ} (b : Module.Basis (Fin m) F A) (k : Fin m) (p : Fin m × Fin m) :
    mscMatrix b k p = b.repr (b p.1 * b p.2) k := (rfl)

end MscMatrixDef

section GeneralDimOneAlg

variable {F A : Type*} [Field F]
  [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]

/-- Coordinate formula for multiplication in `A` via `mscMatrix b` and the Kronecker vector of
coordinates. -/
theorem repr_mul_eq_mscMatrix_mulVec {m : ℕ} (b : Module.Basis (Fin m) F A) (u v : A) :
    ⇑(b.repr (u * v)) =
      (mscMatrix b).mulVec (fun p : Fin m × Fin m ↦ b.repr u p.1 * b.repr v p.2) := by
  ext k
  change ((Finsupp.lapply k : (Fin m →₀ F) →ₗ[F] F).comp b.repr.toLinearMap) (u * v) = _
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, mscMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Derivation matrix criterion for $m$-dimensional algebras: `D : Module.End F A` belongs to
`TauCeti.derivationLieAlgebra F A` if and only if its matrix `M_D = LinearMap.toMatrix b b D`
satisfies `M_D * A_msc = A_msc * (M_D ⊗ I + I ⊗ M_D)`. -/
theorem mem_derivationLieAlgebra_iff_toMatrix_mscMatrix {m : ℕ} (b : Module.Basis (Fin m) F A)
    (D : Module.End F A) :
    D ∈ TauCeti.derivationLieAlgebra F A ↔
      LinearMap.toMatrix b b D * mscMatrix b =
        mscMatrix b * (Matrix.kroneckerMap (· * ·) (LinearMap.toMatrix b b D) 1 +
          Matrix.kroneckerMap (· * ·) 1 (LinearMap.toMatrix b b D)) := by
  have hbasis : (∀ u v : A, D (u * v) = D u * v + u * D v) ↔
      ∀ i j : Fin m, D (b i * b j) = D (b i) * b j + b i * D (b j) := by
    refine ⟨fun h i j ↦ h (b i) (b j), fun h u v ↦ ?_⟩
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      h, smul_add, Finset.sum_add_distrib]
  rw [TauCeti.mem_derivationLieAlgebra, hbasis, ← Matrix.ext_iff]
  refine ⟨fun h k ⟨i, j⟩ ↦ ?_, fun h i j ↦ b.repr.injective <| Finsupp.ext fun k ↦ ?_⟩
  · have hk := congrArg (fun x ↦ b.repr x k) (h i j)
    have hlhs := congrFun (LinearMap.toMatrix_mulVec_repr b b D (b i * b j)) k
    have hr1 := congrFun (repr_mul_eq_mscMatrix_mulVec b (D (b i)) (b j)) k
    have hr2 := congrFun (repr_mul_eq_mscMatrix_mulVec b (b i) (D (b j))) k
    simp only [map_add, Finsupp.coe_add, Pi.add_apply] at hk
    simp only [Matrix.mulVec, dotProduct, b.repr_self, Finsupp.single_apply] at hlhs hr1 hr2
    simp only [Matrix.mul_apply, mscMatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [hlhs, hk, hr1, hr2, ← Finset.sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [LinearMap.toMatrix_apply, mscMatrix_apply, mul_boole, boole_mul]
    by_cases hri : r = i <;> by_cases hsj : s = j
    · subst hri hsj; simp only [ite_true]; ring
    · subst hri; simp only [ite_true, hsj, Ne.symm hsj, ite_false]; ring
    · subst hsj; simp only [ite_true, hri, Ne.symm hri, ite_false]; ring
    · simp only [hri, Ne.symm hri, hsj, Ne.symm hsj, ite_false]; ring
  · have hk := h k (i, j)
    have hlhs := congrFun (LinearMap.toMatrix_mulVec_repr b b D (b i * b j)) k
    have hr1 := congrFun (repr_mul_eq_mscMatrix_mulVec b (D (b i)) (b j)) k
    have hr2 := congrFun (repr_mul_eq_mscMatrix_mulVec b (b i) (D (b j))) k
    simp only [Matrix.mul_apply, mscMatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] at hk
    simp only [Matrix.mulVec, dotProduct, b.repr_self, Finsupp.single_apply] at hlhs hr1 hr2
    simp only [map_add, Finsupp.coe_add, Pi.add_apply]
    rw [← hlhs, hk, hr1, hr2, ← Finset.sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [LinearMap.toMatrix_apply, mscMatrix_apply, mul_boole, boole_mul]
    by_cases hri : r = i <;> by_cases hsj : s = j
    · subst hri hsj; simp only [ite_true]; ring
    · subst hri; simp only [ite_true, hsj, Ne.symm hsj, ite_false]; ring
    · subst hsj; simp only [ite_true, hri, Ne.symm hri, ite_false]; ring
    · simp only [hri, Ne.symm hri, hsj, Ne.symm hsj, ite_false]; ring

end GeneralDimOneAlg

section GeneralDimTwoAlgs

variable {F A B : Type*} [Field F]
  [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
  [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]

private theorem linearMap_map_mul_iff_basis {m : ℕ} (b : Module.Basis (Fin m) F A)
    (f : A →ₗ[F] B) :
    (∀ u v : A, f (u * v) = f u * f v) ↔
      ∀ i j : Fin m, f (b i * b j) = f (b i) * f (b j) := by
  refine ⟨fun h i j ↦ h (b i) (b j), fun h u v ↦ ?_⟩
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, h]

/-- A linear map `f : A →ₗ[F] B` between $m$-dimensional algebras preserves multiplication if and
only if its matrix `g = LinearMap.toMatrix b b' f` satisfies `g * A_msc = B_msc * (g ⊗ g)`. -/
theorem map_mul_iff_toMatrix_mscMatrix {m : ℕ} (b : Module.Basis (Fin m) F A)
    (b' : Module.Basis (Fin m) F B) (f : A →ₗ[F] B) :
    (∀ u v : A, f (u * v) = f u * f v) ↔
      LinearMap.toMatrix b b' f * mscMatrix b =
        mscMatrix b' * Matrix.kroneckerMap (· * ·)
          (LinearMap.toMatrix b b' f) (LinearMap.toMatrix b b' f) := by
  rw [linearMap_map_mul_iff_basis b f, ← Matrix.ext_iff]
  refine ⟨fun h k ⟨i, j⟩ ↦ ?_, fun h i j ↦ b'.repr.injective <| Finsupp.ext fun k ↦ ?_⟩
  · have hk := congrArg (fun x ↦ b'.repr x k) (h i j)
    have hlhs := congrFun (LinearMap.toMatrix_mulVec_repr b b' f (b i * b j)) k
    have hrhs := congrFun (repr_mul_eq_mscMatrix_mulVec b' (f (b i)) (f (b j))) k
    simp only [Matrix.mulVec, dotProduct] at hlhs hrhs
    simp only [Matrix.mul_apply, mscMatrix_apply, Matrix.kroneckerMap_apply]
    rw [hlhs, hk, hrhs, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [LinearMap.toMatrix_apply, mscMatrix_apply, mul_comm, mul_assoc]
  · have hk := h k (i, j)
    have hlhs := congrFun (LinearMap.toMatrix_mulVec_repr b b' f (b i * b j)) k
    have hrhs := congrFun (repr_mul_eq_mscMatrix_mulVec b' (f (b i)) (f (b j))) k
    simp only [Matrix.mul_apply, mscMatrix_apply, Matrix.kroneckerMap_apply] at hk
    simp only [Matrix.mulVec, dotProduct] at hlhs hrhs
    rw [← hlhs, hk, hrhs, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [LinearMap.toMatrix_apply, mscMatrix_apply, mul_comm, mul_assoc]

private theorem kronecker_mul_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) F) :
    Matrix.kroneckerMap (· * ·) M M * Matrix.kroneckerMap (· * ·) N N =
      Matrix.kroneckerMap (· * ·) (M * N) (M * N) := by
  ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

private theorem kronecker_one_one {m : ℕ} :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) F) (1 : Matrix (Fin m) (Fin m) F) =
      1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

/-- Two $m$-dimensional algebras `A` and `B` with bases `b` and `b'` are isomorphic if and only if
their matrices of structure constants satisfy `B_msc = g * A_msc * (g⁻¹ ⊗ g⁻¹)` for some
`g : GL (Fin m) F`. -/
theorem nonempty_algEquiv_iff_exists_gl_mscMatrix {m : ℕ} (b : Module.Basis (Fin m) F A)
    (b' : Module.Basis (Fin m) F B) :
    Nonempty (A ≃ₙₐ[F] B) ↔
      ∃ g : GL (Fin m) F,
        mscMatrix b' =
          g.val * mscMatrix b * Matrix.kroneckerMap (· * ·) (g⁻¹).val (g⁻¹).val := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · let f : A →ₗ[F] B := NonAssocAlgebra.toLinearEquiv e
    let finv : B →ₗ[F] A := (NonAssocAlgebra.toLinearEquiv e).symm
    let Mf := LinearMap.toMatrix b b' f
    let Minv := LinearMap.toMatrix b' b finv
    have hAB : Mf * Minv = 1 := by
      rw [← LinearMap.toMatrix_comp]
      have hc : f.comp finv = LinearMap.id := LinearMap.ext fun y ↦ e.apply_symm_apply y
      rw [hc, LinearMap.toMatrix_id]
    have hBA : Minv * Mf = 1 := by
      rw [← LinearMap.toMatrix_comp]
      have hc : finv.comp f = LinearMap.id := LinearMap.ext fun x ↦ e.symm_apply_apply x
      rw [hc, LinearMap.toMatrix_id]
    let g : GL (Fin m) F := ⟨Mf, Minv, hAB, hBA⟩
    have hmul : Mf * mscMatrix b = mscMatrix b' * Matrix.kroneckerMap (· * ·) Mf Mf :=
      (map_mul_iff_toMatrix_mscMatrix b b' f).mp (fun u v ↦ map_mul e u v)
    refine ⟨g, ?_⟩
    change mscMatrix b' = Mf * mscMatrix b * Matrix.kroneckerMap (· * ·) Minv Minv
    rw [hmul, Matrix.mul_assoc, kronecker_mul_mul, hAB, kronecker_one_one, Matrix.mul_one]
  · let f : A →ₗ[F] B := Matrix.toLin b b' g.val
    let finv : B →ₗ[F] A := Matrix.toLin b' b (g⁻¹).val
    have hfg : finv.comp f = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b' b, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
        LinearMap.toMatrix_id]
      exact g.inv_mul
    have hgf : f.comp finv = LinearMap.id := by
      apply (LinearMap.toMatrix b' b').injective
      rw [LinearMap.toMatrix_comp b' b b', LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
        LinearMap.toMatrix_id]
      exact g.mul_inv
    have hmul : ∀ u v : A, f (u * v) = f u * f v := by
      rw [map_mul_iff_toMatrix_mscMatrix b b' f, LinearMap.toMatrix_toLin, hg, Matrix.mul_assoc,
        kronecker_mul_mul, g.inv_mul, kronecker_one_one, Matrix.mul_one]
    exact ⟨{
      toFun := f
      invFun := finv
      left_inv := fun x ↦ LinearMap.congr_fun hfg x
      right_inv := fun y ↦ LinearMap.congr_fun hgf y
      map_mul' := hmul
      map_add' := map_add f
      map_smul' := map_smul f }⟩

end GeneralDimTwoAlgs

section GeneralDimAut

variable {F A : Type*} [Field F]
  [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]

/-- Automorphism matrix criterion for $m$-dimensional algebras: a linear endomorphism `f` of `A`
is an invertible algebra automorphism (is bijective and preserves multiplication) if and only if
its matrix `g` with respect to `b` has nonzero determinant and satisfies
`g * mscMatrix b = mscMatrix b * (g ⊗ g)`. -/
theorem automorph_iff_toMatrix_mscMatrix {m : ℕ} (b : Module.Basis (Fin m) F A)
    (f : A →ₗ[F] A) :
    (Function.Bijective f ∧ ∀ u v : A, f (u * v) = f u * f v) ↔
      (LinearMap.toMatrix b b f).det ≠ 0 ∧
        LinearMap.toMatrix b b f * mscMatrix b =
          mscMatrix b * Matrix.kroneckerMap (· * ·)
            (LinearMap.toMatrix b b f) (LinearMap.toMatrix b b f) := by
  rw [map_mul_iff_toMatrix_mscMatrix b b f]
  refine and_congr_left fun _ ↦ ?_
  have hbij : Function.Bijective f ↔ IsUnit (LinearMap.toMatrix b b f) := by
    refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · let e := LinearEquiv.ofBijective f h
      let Mf := LinearMap.toMatrix b b f
      let Minv := LinearMap.toMatrix b b e.symm.toLinearMap
      have h1 : Mf * Minv = 1 := by
        rw [← LinearMap.toMatrix_comp]
        have hc : f.comp e.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ e.apply_symm_apply x
        rw [hc, LinearMap.toMatrix_id]
      have h2 : Minv * Mf = 1 := by
        rw [← LinearMap.toMatrix_comp]
        have hc : e.symm.toLinearMap.comp f = LinearMap.id :=
          LinearMap.ext fun x ↦ e.symm_apply_apply x
        rw [hc, LinearMap.toMatrix_id]
      exact ⟨⟨Mf, Minv, h1, h2⟩, rfl⟩
    · let finv : A →ₗ[F] A := Matrix.toLin b b (u⁻¹).val
      have hfg : finv.comp f = LinearMap.id := by
        apply (LinearMap.toMatrix b b).injective
        rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, ← hu, LinearMap.toMatrix_id]
        exact u.inv_mul
      have hgf : f.comp finv = LinearMap.id := by
        apply (LinearMap.toMatrix b b).injective
        rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, ← hu, LinearMap.toMatrix_id]
        exact u.mul_inv
      exact Function.bijective_iff_has_inverse.mpr
        ⟨finv, fun x ↦ LinearMap.congr_fun hfg x, fun y ↦ LinearMap.congr_fun hgf y⟩
  rw [hbij, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end GeneralDimAut

/-! ### 2. Two-dimensional $2 \times 2$ and $4 \times 4$ matrix constructors and Kronecker API -/

section TwoDimMatrices

/-- Explicit constructor for a $2 \times 2$ matrix `((a, b), (c, d))`. -/
def mat2Mk {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- Lexicographic equivalence `Fin 2 × Fin 2 ≃ Fin 4` matching `StructMatrix.toMatrix2x4`. -/
def fin2ProdEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := match p.1, p.2 with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3
  invFun k := match k with
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- The $4 \times 4$ Kronecker product `A ⊗ B` of two $2 \times 2$ matrices, indexed on `Fin 4`
via `fin2ProdEquivFin4`. -/
def kron2x2 {R : Type*} [Mul R] (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4 (Matrix.kroneckerMap (· * ·) A B)

section Mat2API

variable {R : Type*}

@[simp, grind =] theorem mat2Mk_0_0 (a b c d : R) : mat2Mk a b c d 0 0 = a := (rfl)
@[simp, grind =] theorem mat2Mk_0_1 (a b c d : R) : mat2Mk a b c d 0 1 = b := (rfl)
@[simp, grind =] theorem mat2Mk_1_0 (a b c d : R) : mat2Mk a b c d 1 0 = c := (rfl)
@[simp, grind =] theorem mat2Mk_1_1 (a b c d : R) : mat2Mk a b c d 1 1 = d := (rfl)

/-- Every $2 \times 2$ matrix equals `mat2Mk (M 0 0) (M 0 1) (M 1 0) (M 1 1)`. -/
theorem eq_mat2Mk (M : Matrix (Fin 2) (Fin 2) R) :
    M = mat2Mk (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Equality criterion for `mat2Mk`. -/
@[simp, grind =]
theorem mat2Mk_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R} :
    mat2Mk a₁ b₁ c₁ d₁ = mat2Mk a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

@[simp]
theorem mat2Mk_zero [Zero R] : mat2Mk (0 : R) 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mat2Mk_one [Zero R] [One R] : mat2Mk (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem det_mat2Mk [CommRing R] (a b c d : R) :
    (mat2Mk a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

theorem mul_mat2Mk [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2Mk a₁ b₁ c₁ d₁ * mat2Mk a₂ b₂ c₂ d₂ =
      mat2Mk (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem gl2Mk_val {F : Type*} [Field F] (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    (gl2Mk a b c d hdet).val = mat2Mk a b c d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem fin2ProdEquivFin4_symm_0 : fin2ProdEquivFin4.symm 0 = (0, 0) := (rfl)
@[simp, grind =] theorem fin2ProdEquivFin4_symm_1 : fin2ProdEquivFin4.symm 1 = (0, 1) := (rfl)
@[simp, grind =] theorem fin2ProdEquivFin4_symm_2 : fin2ProdEquivFin4.symm 2 = (1, 0) := (rfl)
@[simp, grind =] theorem fin2ProdEquivFin4_symm_3 : fin2ProdEquivFin4.symm 3 = (1, 1) := (rfl)

theorem kron2x2_def [Mul R] (A B : Matrix (Fin 2) (Fin 2) R) :
    kron2x2 A B =
      Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4 (Matrix.kroneckerMap (· * ·) A B) := (rfl)

theorem kron2x2_apply [Mul R] (A B : Matrix (Fin 2) (Fin 2) R) (p q : Fin 4) :
    kron2x2 A B p q =
      A (fin2ProdEquivFin4.symm p).1 (fin2ProdEquivFin4.symm q).1 *
        B (fin2ProdEquivFin4.symm p).2 (fin2ProdEquivFin4.symm q).2 := (rfl)

/-- Reindexing `mscMatrix M.stdBasis` along `fin2ProdEquivFin4` yields `M.toMatrix2x4`. -/
theorem reindex_mscMatrix_stdBasis {F : Type*} [Field F] (M : StructMatrix F) :
    Matrix.reindex (Equiv.refl (Fin 2)) fin2ProdEquivFin4 (mscMatrix M.stdBasis) =
      M.toMatrix2x4 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.reindex_apply, fin2ProdEquivFin4]

end Mat2API

end TwoDimMatrices

end Papers.arxiv_2409_08814
