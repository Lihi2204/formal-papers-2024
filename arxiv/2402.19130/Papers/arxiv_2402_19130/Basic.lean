module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Foundations for Triple Jordan Product Ascent/Descent Preservers

Foundational operator, rank-one, and finite-dimensional matrix machinery for Hosseinzadeh and
Petek's classification of surjective maps on $\mathcal{B}(\mathcal{X})$ preserving the ascent or
descent of the triple Jordan product $ABA$, formalized under standard Lean axioms.

## Main declarations

- **Operator and matrix ascent/descent**: `operatorAscent`, `operatorDescent`,
  `operatorAscent_smul`, `operatorDescent_smul`, `operatorAscent_conjCLE`,
  `operatorDescent_conjCLE`, `operatorAscent_conjAntiCLE`, `operatorDescent_conjAntiCLE`,
  `ascent_conjSemilinear`, `descent_conjSemilinear`, `operatorAscent_prodMap`,
  `operatorDescent_prodMap`, `matrixAscent`, `matrixDescent`, `matrixAscent_smul`,
  `matrixDescent_smul`, `matrixAscent_conj`, `matrixDescent_conj`, `matrixAscent_map`,
  `matrixDescent_map`, `matrixAscent_transpose`, `matrixDescent_transpose`,
  `operatorAscent_eq_matrixAscent`, `operatorDescent_eq_matrixDescent`.
- **Rank-one operators and adjacency**: `rankOneOp`, `IsRankOneOp`,
  `isRankOneOp_iff_exists_rankOneOp`, `rankOneIdempotents`, `rankOneNilpotents`, `annihilatorSet`,
  `rankOneOp_mem_rankOneIdempotents_iff`, `rankOneOp_mem_rankOneNilpotents_iff`,
  `mem_rankOneNilpotents_iff_sq_eq_zero`, `mem_rankOneNilpotents_iff_operatorAscent_eq_two`,
  `mem_rankOneNilpotents_iff_operatorDescent_eq_two`, `RankOneAdj`, `rankOneAdj_rankOneOp_iff`.
- **Field rigidity and non-surjective preserver**: `ringEquiv_real_eq_refl`,
  `continuous_ringEquiv_complex_eq_refl_or_conj`, `blockDiagPreserver`, `lpTwoProdEquiv`,
  `zero_not_mem_range_blockDiagPreserver`, `not_surjective_blockDiagPreserver`.
- **Basic ascent/descent lemmas (Lemma 2.1)**: `injective_iff_operatorAscent_eq_zero`,
  `surjective_iff_operatorDescent_eq_zero`, `operatorAscent_and_descent_of_isNilpotent`,
  `matrixAscent_and_descent_of_isNilpotent`, `operatorAscent_and_descent_of_idempotent`,
  `operatorAscent_and_descent_zero`, `operatorAscent_and_descent_of_minpoly_sq_mul_sub`,
  `matrixAscent_and_descent_of_minpoly_sq_mul_sub`,
  `matrixAscent_and_descent_of_cube_eq_smul_sq`.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 1, Remark 1.2: `ringEquiv_real_eq_refl`,
  `continuous_ringEquiv_complex_eq_refl_or_conj`.
- Section 1, Example 1.3: `blockDiagPreserver`, `lpTwoProdEquiv`,
  `zero_not_mem_range_blockDiagPreserver`.
- Section 2, Preliminaries & Lemma 2.1: `rankOneOp`, `IsRankOneOp`,
  `rankOneIdempotents`, `rankOneNilpotents`, `annihilatorSet`, `RankOneAdj`,
  `injective_iff_operatorAscent_eq_zero`, `surjective_iff_operatorDescent_eq_zero`,
  `operatorAscent_and_descent_of_isNilpotent`, `operatorAscent_and_descent_of_idempotent`,
  `operatorAscent_and_descent_of_minpoly_sq_mul_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_19130

/-! ### 1. Operator and Matrix Ascent/Descent -/

section EndSemiconj

private lemma pow_apply_semiconj {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    {e : M ≃ N} {T : Module.End R M} {U : Module.End S N}
    (hconj : ∀ x, U (e x) = e (T x)) : ∀ (k : ℕ) (x : M), (U ^ k) (e x) = e ((T ^ k) x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      pow_apply_semiconj hconj k x, hconj]

private lemma ascent_eq_of_semiconj_equiv {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : M ≃ N) (he0 : e 0 = 0) {T : Module.End R M} {U : Module.End S N}
    (hconj : ∀ x, U (e x) = e (T x)) : Module.End.ascent U = Module.End.ascent T := by
  have hker : ∀ k y, y ∈ LinearMap.ker (U ^ k) ↔ e.symm y ∈ LinearMap.ker (T ^ k) := fun k y ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker,
      show (U ^ k) y = e ((T ^ k) (e.symm y)) by simpa using pow_apply_semiconj hconj k (e.symm y),
      ← he0]
    exact e.injective.eq_iff
  have hset : {p : ℕ | Module.End.HasAscentAt U p} = {p : ℕ | Module.End.HasAscentAt T p} := by
    ext p; simp only [Set.mem_ofPred_eq, Module.End.hasAscentAt_iff, Submodule.ext_iff, hker]
    exact ⟨fun h x ↦ by simpa using h (e x), fun h y ↦ h (e.symm y)⟩
  rw [Module.End.ascent_def, Module.End.ascent_def, hset]

private lemma descent_eq_of_semiconj_equiv {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : M ≃ N) {T : Module.End R M} {U : Module.End S N}
    (hconj : ∀ x, U (e x) = e (T x)) : Module.End.descent U = Module.End.descent T := by
  have hrng : ∀ k y, y ∈ LinearMap.range (U ^ k) ↔ e.symm y ∈ LinearMap.range (T ^ k) :=
    fun k y ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.injective <| by
        rw [← hz, e.apply_symm_apply, ← pow_apply_semiconj hconj k, e.apply_symm_apply]⟩,
      fun ⟨x, hx⟩ ↦ ⟨e x, by rw [pow_apply_semiconj hconj k x, hx, e.apply_symm_apply]⟩⟩
  have hset : {q : ℕ | Module.End.HasDescentAt U q} = {q : ℕ | Module.End.HasDescentAt T q} := by
    ext q; simp only [Set.mem_ofPred_eq, Module.End.hasDescentAt_iff, Submodule.ext_iff, hrng]
    exact ⟨fun h x ↦ by simpa using h (e x), fun h y ↦ h (e.symm y)⟩
  rw [Module.End.descent_def, Module.End.descent_def, hset]

private lemma end_ascent_smul {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {c : K} (hc : c ≠ 0) (f : Module.End K X) :
    Module.End.ascent (c • f) = Module.End.ascent f := by
  have hker (n : ℕ) : LinearMap.ker ((c • f) ^ n) = LinearMap.ker (f ^ n) := by
    ext x; rw [smul_pow, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero,
      or_iff_right (pow_ne_zero n hc)]
  simp only [Module.End.ascent_def, Module.End.hasAscentAt_iff, hker]

private lemma end_descent_smul {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {c : K} (hc : c ≠ 0) (f : Module.End K X) :
    Module.End.descent (c • f) = Module.End.descent f := by
  have hrng (n : ℕ) : LinearMap.range ((c • f) ^ n) = LinearMap.range (f ^ n) := by
    ext y; rw [smul_pow]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨c ^ n • x, by simpa [map_smul] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨(c ^ n)⁻¹ • x, ?_⟩⟩
    rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hc), one_smul, hx]
  simp only [Module.End.descent_def, Module.End.hasDescentAt_iff, hrng]

/-- Conjugation by an algebraic semilinear equivalence preserves endomorphism ascent. -/
theorem ascent_conjSemilinear {R S X Y : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module S Y]
    {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃ₛₗ[σ] Y) (T : Module.End R X) :
    Module.End.ascent ((e.toLinearMap.comp T).comp e.symm.toLinearMap : Module.End S Y) =
      Module.End.ascent T :=
  ascent_eq_of_semiconj_equiv e.toEquiv (map_zero e) fun x ↦ by simp

/-- Conjugation by an algebraic semilinear equivalence preserves endomorphism descent. -/
theorem descent_conjSemilinear {R S X Y : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module S Y]
    {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃ₛₗ[σ] Y) (T : Module.End R X) :
    Module.End.descent ((e.toLinearMap.comp T).comp e.symm.toLinearMap : Module.End S Y) =
      Module.End.descent T :=
  descent_eq_of_semiconj_equiv e.toEquiv fun x ↦ by simp

end EndSemiconj

section OperatorAscentDescent

section Semiring

variable {𝕜 X Y Z : Type*} [Semiring 𝕜]
  [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y]
  [AddCommMonoid Z] [Module 𝕜 Z] [TopologicalSpace Z]

/-- The ascent $\alpha(T) \in \mathbb{N}_\infty$ of a continuous linear operator $T : X \to X$. -/
noncomputable def operatorAscent (T : X →L[𝕜] X) : ℕ∞ := Module.End.ascent (T : Module.End 𝕜 X)
/-- Definitional expansion of `operatorAscent`. -/
theorem operatorAscent_def (T : X →L[𝕜] X) :
    operatorAscent T = Module.End.ascent (T : Module.End 𝕜 X) := rfl
/-- The descent $\delta(T) \in \mathbb{N}_\infty$ of a continuous linear operator $T : X \to X$. -/
noncomputable def operatorDescent (T : X →L[𝕜] X) : ℕ∞ := Module.End.descent (T : Module.End 𝕜 X)
/-- Definitional expansion of `operatorDescent`. -/
theorem operatorDescent_def (T : X →L[𝕜] X) :
    operatorDescent T = Module.End.descent (T : Module.End 𝕜 X) := rfl
/-- Ascent of the underlying linear map of $T$ equals `operatorAscent T`. -/
@[simp, grind =] theorem toLinearMap_ascent (T : X →L[𝕜] X) :
    Module.End.ascent (T : Module.End 𝕜 X) = operatorAscent T := rfl
/-- Descent of the underlying linear map of $T$ equals `operatorDescent T`. -/
@[simp, grind =] theorem toLinearMap_descent (T : X →L[𝕜] X) :
    Module.End.descent (T : Module.End 𝕜 X) = operatorDescent T := rfl

private lemma coe_pow_toLinearMap (T : X →L[𝕜] X) :
    ∀ n : ℕ, ((T ^ n : X →L[𝕜] X) : Module.End 𝕜 X) = (T : Module.End 𝕜 X) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ, pow_succ, ContinuousLinearMap.toLinearMap_mul, coe_pow_toLinearMap T n]

/-- The identity operator has ascent $0$. -/
@[simp, grind =] theorem operatorAscent_one : operatorAscent (1 : X →L[𝕜] X) = 0 :=
  Module.End.ascent_one
/-- The identity operator has descent $0$. -/
@[simp, grind =] theorem operatorDescent_one : operatorDescent (1 : X →L[𝕜] X) = 0 :=
  Module.End.descent_one
/-- On a nontrivial space, the zero operator has ascent $1$. -/
@[simp, grind =] theorem operatorAscent_zero [Nontrivial X] : operatorAscent (0 : X →L[𝕜] X) = 1 :=
  Module.End.ascent_zero
/-- On a nontrivial space, the zero operator has descent $1$. -/
@[simp, grind =] theorem operatorDescent_zero [Nontrivial X] :
    operatorDescent (0 : X →L[𝕜] X) = 1 := Module.End.descent_zero
/-- On any space, the zero operator has ascent at most $1$. -/
theorem operatorAscent_zero_le_one : operatorAscent (0 : X →L[𝕜] X) ≤ 1 := by
  rcases subsingleton_or_nontrivial X with h | h
  · rw [operatorAscent_def]; simp
  · simp
/-- On any space, the zero operator has descent at most $1$. -/
theorem operatorDescent_zero_le_one : operatorDescent (0 : X →L[𝕜] X) ≤ 1 := by
  rcases subsingleton_or_nontrivial X with h | h
  · rw [operatorDescent_def]; simp
  · simp
/-- Conjugation by a continuous linear equivalence preserves operator ascent. -/
@[simp, grind =] theorem operatorAscent_conjCLE (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    operatorAscent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) =
      operatorAscent T :=
  ascent_eq_of_semiconj_equiv e.toEquiv (map_zero e) fun x ↦ by simp
/-- Conjugation by a continuous linear equivalence preserves operator descent. -/
@[simp, grind =] theorem operatorDescent_conjCLE (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    operatorDescent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) =
      operatorDescent T :=
  descent_eq_of_semiconj_equiv e.toEquiv fun x ↦ by simp
/-- The ascent of a product operator equals the maximum of the component ascents. -/
@[simp, grind =] theorem operatorAscent_prodMap (T₁ : X →L[𝕜] X) (T₂ : Y →L[𝕜] Y) :
    operatorAscent (T₁.prodMap T₂) = max (operatorAscent T₁) (operatorAscent T₂) :=
  Module.End.ascent_prodMap (T₁ : Module.End 𝕜 X) (T₂ : Module.End 𝕜 Y)
/-- The descent of a product operator equals the maximum of the component descents. -/
@[simp, grind =] theorem operatorDescent_prodMap (T₁ : X →L[𝕜] X) (T₂ : Y →L[𝕜] Y) :
    operatorDescent (T₁.prodMap T₂) = max (operatorDescent T₁) (operatorDescent T₂) :=
  Module.End.descent_prodMap (T₁ : Module.End 𝕜 X) (T₂ : Module.End 𝕜 Y)
/-- Direct sum with $0$ on a nontrivial space takes the maximum of ascent with $1$. -/
theorem operatorAscent_prodMap_zero [Nontrivial Z] (T : X →L[𝕜] X) :
    operatorAscent (T.prodMap (0 : Z →L[𝕜] Z)) = max (operatorAscent T) 1 := by
  rw [operatorAscent_prodMap, operatorAscent_zero]
/-- Direct sum with $0$ on a nontrivial space takes the maximum of descent with $1$. -/
theorem operatorDescent_prodMap_zero [Nontrivial Z] (T : X →L[𝕜] X) :
    operatorDescent (T.prodMap (0 : Z →L[𝕜] Z)) = max (operatorDescent T) 1 := by
  rw [operatorDescent_prodMap, operatorDescent_zero]
/-- Direct sum with $0$ on any space preserves ascent when $\alpha(T) \ge 1$. -/
theorem operatorAscent_prodMap_zero_of_one_le {T : X →L[𝕜] X} (hT : 1 ≤ operatorAscent T) :
    operatorAscent (T.prodMap (0 : Z →L[𝕜] Z)) = operatorAscent T := by
  rw [operatorAscent_prodMap, max_eq_left (operatorAscent_zero_le_one.trans hT)]
/-- Direct sum with $0$ on any space preserves descent when $\delta(T) \ge 1$. -/
theorem operatorDescent_prodMap_zero_of_one_le {T : X →L[𝕜] X} (hT : 1 ≤ operatorDescent T) :
    operatorDescent (T.prodMap (0 : Z →L[𝕜] Z)) = operatorDescent T := by
  rw [operatorDescent_prodMap, max_eq_left (operatorDescent_zero_le_one.trans hT)]
/-- Direct sum with the identity operator preserves operator ascent. -/
theorem operatorAscent_prodMap_id (T : X →L[𝕜] X) :
    operatorAscent (T.prodMap (ContinuousLinearMap.id 𝕜 Z)) = operatorAscent T := by
  change operatorAscent (T.prodMap (1 : Z →L[𝕜] Z)) = operatorAscent T
  rw [operatorAscent_prodMap, operatorAscent_one, max_eq_left zero_le]
/-- Direct sum with the identity operator preserves operator descent. -/
theorem operatorDescent_prodMap_id (T : X →L[𝕜] X) :
    operatorDescent (T.prodMap (ContinuousLinearMap.id 𝕜 Z)) = operatorDescent T := by
  change operatorDescent (T.prodMap (1 : Z →L[𝕜] Z)) = operatorDescent T
  rw [operatorDescent_prodMap, operatorDescent_one, max_eq_left zero_le]

end Semiring

/-- Nonzero scalar multiplication preserves operator ascent over a field. -/
theorem operatorAscent_smul {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] {c : 𝕜} (hc : c ≠ 0) (T : X →L[𝕜] X) :
    operatorAscent (c • T) = operatorAscent T := end_ascent_smul hc (T : Module.End 𝕜 X)

/-- Nonzero scalar multiplication preserves operator descent over a field. -/
theorem operatorDescent_smul {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] {c : 𝕜} (hc : c ≠ 0) (T : X →L[𝕜] X) :
    operatorDescent (c • T) = operatorDescent T := end_descent_smul hc (T : Module.End 𝕜 X)

/-- Conjugation by a continuous conjugate-linear equivalence preserves operator ascent. -/
@[simp, grind =] theorem operatorAscent_conjAntiCLE {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (e : X ≃L⋆[𝕜] Y) (T : X →L[𝕜] X) :
    operatorAscent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) =
      operatorAscent T :=
  ascent_eq_of_semiconj_equiv e.toEquiv (map_zero e) fun x ↦ by simp

/-- Conjugation by a continuous conjugate-linear equivalence preserves operator descent. -/
@[simp, grind =] theorem operatorDescent_conjAntiCLE {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (e : X ≃L⋆[𝕜] Y) (T : X →L[𝕜] X) :
    operatorDescent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) =
      operatorDescent T :=
  descent_eq_of_semiconj_equiv e.toEquiv fun x ↦ by simp

end OperatorAscentDescent

section MatrixAscentDescent

/-- The ascent $\alpha(M) \in \mathbb{N}_\infty$ of a square matrix $M \in M_n(R)$. -/
noncomputable def matrixAscent {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : ℕ∞ := Module.End.ascent (Matrix.toLin' M)
/-- Definitional expansion of `matrixAscent`. -/
theorem matrixAscent_def {R : Type*} [CommSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    matrixAscent M = Module.End.ascent (Matrix.toLin' M) := rfl
/-- The descent $\delta(M) \in \mathbb{N}_\infty$ of a square matrix $M \in M_n(R)$. -/
noncomputable def matrixDescent {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : ℕ∞ := Module.End.descent (Matrix.toLin' M)
/-- Definitional expansion of `matrixDescent`. -/
theorem matrixDescent_def {R : Type*} [CommSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    matrixDescent M = Module.End.descent (Matrix.toLin' M) := rfl

/-- Powers commute with `Matrix.toLin'`. -/
theorem matrixToLin'_pow {R : Type*} [CommSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∀ k : ℕ, (Matrix.toLin' M) ^ k = Matrix.toLin' (M ^ k)
  | 0 => by simp [Module.End.one_eq_id]
  | k + 1 => by rw [pow_succ, pow_succ, matrixToLin'_pow M k, Matrix.toLin'_mul]; rfl

section CommRingMatrix

variable {R : Type*} [CommRing R] {n : ℕ}

private noncomputable def mulVecEquiv {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) :
    (Fin n → R) ≃ (Fin n → R) where
  toFun := A.mulVec
  invFun := A⁻¹.mulVec
  left_inv v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]
  right_inv v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]

private lemma mulVec_conj_semiconj {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A)
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix.toLin' (A * M * A⁻¹) (mulVecEquiv hA v) = mulVecEquiv hA (Matrix.toLin' M v) := by
  change (A * M * A⁻¹).mulVec (A.mulVec v) = A.mulVec (M.mulVec v)
  rw [Matrix.mulVec_mulVec, mul_assoc, mul_assoc,
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), mul_one, ← Matrix.mulVec_mulVec]

/-- Similarity by an invertible matrix preserves matrix ascent. -/
theorem matrixAscent_conj {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A)
    (M : Matrix (Fin n) (Fin n) R) : matrixAscent (A * M * A⁻¹) = matrixAscent M :=
  ascent_eq_of_semiconj_equiv (mulVecEquiv hA) (Matrix.mulVec_zero A) (mulVec_conj_semiconj hA M)

/-- Similarity by an invertible matrix preserves matrix descent. -/
theorem matrixDescent_conj {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A)
    (M : Matrix (Fin n) (Fin n) R) : matrixDescent (A * M * A⁻¹) = matrixDescent M :=
  descent_eq_of_semiconj_equiv (mulVecEquiv hA) (mulVec_conj_semiconj hA M)

end CommRingMatrix

section FieldMatrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Nonzero scalar multiplication preserves matrix ascent over a field. -/
theorem matrixAscent_smul {c : K} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) K) :
    matrixAscent (c • M) = matrixAscent M := by
  rw [matrixAscent_def, matrixAscent_def, map_smul]; exact end_ascent_smul hc (Matrix.toLin' M)

/-- Nonzero scalar multiplication preserves matrix descent over a field. -/
theorem matrixDescent_smul {c : K} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) K) :
    matrixDescent (c • M) = matrixDescent M := by
  rw [matrixDescent_def, matrixDescent_def, map_smul]; exact end_descent_smul hc (Matrix.toLin' M)

private lemma matrix_map_semiconj (τ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    Matrix.toLin' (M.map τ) (Equiv.piCongrRight (fun _ ↦ τ.toEquiv) v) =
      Equiv.piCongrRight (fun _ ↦ τ.toEquiv) (Matrix.toLin' M v) := by
  funext i; change ∑ j, τ (M i j) * τ (v j) = τ (∑ j, M i j * v j)
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_mul τ _ _).symm

/-- Applying a field automorphism entrywise preserves matrix ascent. -/
theorem matrixAscent_map (τ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K) :
    matrixAscent (M.map τ) = matrixAscent M :=
  ascent_eq_of_semiconj_equiv (Equiv.piCongrRight fun _ ↦ τ.toEquiv)
    (funext fun _ ↦ map_zero τ) (matrix_map_semiconj τ M)

/-- Applying a field automorphism entrywise preserves matrix descent. -/
theorem matrixDescent_map (τ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K) :
    matrixDescent (M.map τ) = matrixDescent M :=
  descent_eq_of_semiconj_equiv (Equiv.piCongrRight fun _ ↦ τ.toEquiv) (matrix_map_semiconj τ M)

/-- Over a field, every square matrix has equal ascent and descent. -/
theorem matrixAscent_eq_matrixDescent (M : Matrix (Fin n) (Fin n) K) :
    matrixAscent M = matrixDescent M :=
  Module.End.ascent_eq_descent
    (Module.End.hasFiniteAscent_of_isNoetherian (Matrix.toLin' M))
    (Module.End.hasFiniteDescent_of_isArtinian (Matrix.toLin' M))

private lemma hasAscentAt_matrix_iff_rank_eq (M : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    Module.End.HasAscentAt (Matrix.toLin' M) k ↔ (M ^ k).rank = (M ^ (k + 1)).rank := by
  rw [Module.End.hasAscentAt_iff]
  have hle := LinearMap.ker_pow_le_succ (Matrix.toLin' M) k
  have hr1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M ^ k))
  have hr2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M ^ (k + 1)))
  rw [matrixToLin'_pow, matrixToLin'_pow] at hle ⊢
  refine ⟨fun hker ↦ ?_, fun hrank ↦ Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  · have hfin : Module.finrank K (LinearMap.ker (Matrix.toLin' (M ^ k))) =
        Module.finrank K (LinearMap.ker (Matrix.toLin' (M ^ (k + 1)))) := by rw [hker]
    change Module.finrank K (LinearMap.range (Matrix.toLin' (M ^ k))) =
      Module.finrank K (LinearMap.range (Matrix.toLin' (M ^ (k + 1))))
    omega
  · change Module.finrank K (LinearMap.range (Matrix.toLin' (M ^ k))) =
      Module.finrank K (LinearMap.range (Matrix.toLin' (M ^ (k + 1)))) at hrank
    omega

/-- Matrix transposition preserves matrix ascent over a field. -/
@[simp, grind =] theorem matrixAscent_transpose (M : Matrix (Fin n) (Fin n) K) :
    matrixAscent M.transpose = matrixAscent M := by
  have hset : {p : ℕ | Module.End.HasAscentAt (Matrix.toLin' M.transpose) p} =
      {p : ℕ | Module.End.HasAscentAt (Matrix.toLin' M) p} := by
    ext p; simp only [Set.mem_ofPred_eq, hasAscentAt_matrix_iff_rank_eq, ← Matrix.transpose_pow,
      Matrix.rank_transpose]
  rw [matrixAscent_def, matrixAscent_def, Module.End.ascent_def, Module.End.ascent_def, hset]

/-- Matrix transposition preserves matrix descent over a field. -/
@[simp, grind =] theorem matrixDescent_transpose (M : Matrix (Fin n) (Fin n) K) :
    matrixDescent M.transpose = matrixDescent M := by
  rw [← matrixAscent_eq_matrixDescent, matrixAscent_transpose, matrixAscent_eq_matrixDescent]

end FieldMatrix

private lemma toMatrix_semiconj {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {n : ℕ} (b : Module.Basis (Fin n) 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    Matrix.toLin' (LinearMap.toMatrix b b (T : Module.End 𝕜 X)) (b.equivFun x) =
      b.equivFun ((T : Module.End 𝕜 X) x) := by
  rw [Matrix.toLin'_apply, b.equivFun_apply, LinearMap.toMatrix_mulVec_repr, ← b.equivFun_apply]

/-- Operator ascent agrees with matrix ascent along any finite basis. -/
theorem operatorAscent_eq_matrixAscent {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {n : ℕ} (b : Module.Basis (Fin n) 𝕜 X) (T : X →L[𝕜] X) :
    operatorAscent T = matrixAscent (LinearMap.toMatrix b b (T : Module.End 𝕜 X)) :=
  (ascent_eq_of_semiconj_equiv b.equivFun.toEquiv
    (map_zero b.equivFun) (toMatrix_semiconj b T)).symm

/-- Operator descent agrees with matrix descent along any finite basis. -/
theorem operatorDescent_eq_matrixDescent {𝕜 X : Type*} [CommSemiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {n : ℕ} (b : Module.Basis (Fin n) 𝕜 X) (T : X →L[𝕜] X) :
    operatorDescent T = matrixDescent (LinearMap.toMatrix b b (T : Module.End 𝕜 X)) :=
  (descent_eq_of_semiconj_equiv b.equivFun.toEquiv (toMatrix_semiconj b T)).symm

end MatrixAscentDescent

/-! ### 2. Rank-One Operators, Idempotents, Nilpotents, Annihilators, and Adjacency -/

section RankOne

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_apply_ne_zero {f : StrongDual 𝕜 X} (hf : f ≠ 0) : ∃ y : X, f y ≠ 0 := by
  by_contra hall; push Not at hall; exact hf (ContinuousLinearMap.ext hall)

/-- The rank-at-most-one operator $x \otimes f$ acting by $(x \otimes f)(y) = f(y) \cdot x$. -/
def rankOneOp (x : X) (f : StrongDual 𝕜 X) : X →L[𝕜] X := ContinuousLinearMap.smulRight f x
/-- Definitional expansion of `rankOneOp`. -/
theorem rankOneOp_def (x : X) (f : StrongDual 𝕜 X) :
    rankOneOp x f = ContinuousLinearMap.smulRight f x := rfl
/-- Evaluation of $x \otimes f$ on a vector $y$. -/
@[simp, grind =] theorem rankOneOp_apply (x : X) (f : StrongDual 𝕜 X) (y : X) :
    rankOneOp x f y = f y • x := rfl

/-- Multiplication of rank-one operators: $(x \otimes f)(y \otimes g) = f(y)(x \otimes g)$. -/
theorem rankOneOp_mul_rankOneOp (x y : X) (f g : StrongDual 𝕜 X) :
    rankOneOp x f * rankOneOp y g = f y • rankOneOp x g := by
  ext z
  simp only [_root_.mul_apply_eq_comp, rankOneOp_apply, smul_apply, map_smul, smul_smul, mul_comm]

/-- Left and right action on a rank-one operator: $A(x \otimes f)B = (Ax) \otimes (B'f)$. -/
theorem mul_rankOneOp_mul (A B : X →L[𝕜] X) (x : X) (f : StrongDual 𝕜 X) :
    A * rankOneOp x f * B = rankOneOp (A x) (B.precomp 𝕜 f) := by
  ext z
  simp only [_root_.mul_apply_eq_comp, rankOneOp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, map_smul]

/-- $x \otimes f = 0$ if and only if $x = 0$ or $f = 0$. -/
theorem rankOneOp_eq_zero_iff (x : X) (f : StrongDual 𝕜 X) :
    rankOneOp x f = 0 ↔ x = 0 ∨ f = 0 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> ext y <;> simp⟩
  by_cases hf : f = 0; · exact Or.inr hf
  obtain ⟨y, hy⟩ := exists_apply_ne_zero hf
  exact Or.inl ((smul_eq_zero.mp (by simpa using DFunLike.congr_fun h y)).resolve_left hy)

/-- Action of the Banach adjoint of $x \otimes f$ on a functional $g$. -/
theorem precomp_rankOneOp_apply (x : X) (f g : StrongDual 𝕜 X) :
    (rankOneOp x f).precomp 𝕜 g = g x • f := by
  ext y
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, rankOneOp_apply,
    map_smul, smul_eq_mul, smul_apply, mul_comm]

/-- The Banach adjoint $(x \otimes f)'$ equals $f \otimes \mathrm{ev}_x$. -/
theorem precomp_rankOneOp (x : X) (f : StrongDual 𝕜 X) :
    (rankOneOp x f).precomp 𝕜 = rankOneOp f (ContinuousLinearMap.apply 𝕜 𝕜 x) := by
  ext g y; simp [mul_comm]

/-- Range of $x \otimes f$ when $f \ne 0$. -/
theorem range_rankOneOp {x : X} {f : StrongDual 𝕜 X} (hf : f ≠ 0) :
    LinearMap.range (rankOneOp x f : Module.End 𝕜 X) = 𝕜 ∙ x := by
  obtain ⟨y₀, hy₀⟩ := exists_apply_ne_zero hf
  ext z; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨f y, hy⟩, fun ⟨c, hc⟩ ↦ ⟨(c * (f y₀)⁻¹) • y₀, ?_⟩⟩
  change f ((c * (f y₀)⁻¹) • y₀) • x = z
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy₀, mul_one, hc]

/-- Kernel of $x \otimes f$ when $x \ne 0$. -/
theorem ker_rankOneOp {x : X} {f : StrongDual 𝕜 X} (hx : x ≠ 0) :
    LinearMap.ker (rankOneOp x f : Module.End 𝕜 X) = LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
  ext z; simp only [LinearMap.mem_ker]; change f z • x = 0 ↔ f z = 0
  rw [smul_eq_zero, or_iff_left hx]

/-- A bounded operator $T$ has rank one if $\dim_{\mathbb{F}}(\mathrm{im}\,T) = 1$. -/
def IsRankOneOp (T : X →L[𝕜] X) : Prop :=
  Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) = 1
/-- Definitional expansion of `IsRankOneOp`. -/
theorem isRankOneOp_def (T : X →L[𝕜] X) :
    IsRankOneOp T = (Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) = 1) := rfl

/-- Every rank-one bounded operator has the form $x \otimes f$ with $x \ne 0$ and $f \ne 0$, and
conversely. -/
theorem isRankOneOp_iff_exists_rankOneOp (T : X →L[𝕜] X) :
    IsRankOneOp T ↔ ∃ x : X, ∃ f : StrongDual 𝕜 X, x ≠ 0 ∧ f ≠ 0 ∧ T = rankOneOp x f := by
  constructor
  · intro hT
    have hrank : Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) = 1 := hT
    have hne : LinearMap.range (T : Module.End 𝕜 X) ≠ ⊥ := fun hbot ↦
      zero_ne_one (by rwa [hbot, rank_bot] at hrank)
    obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have : FiniteDimensional 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) :=
      Module.finite_of_rank_eq_nat (n := 1) (by simpa using hrank)
    have hspan : LinearMap.range (T : Module.End 𝕜 X) = 𝕜 ∙ x :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hxmem)
        (by rw [finrank_span_singleton hx0, Module.finrank, hrank]; simp)).symm
    let e : 𝕜 ≃ₗ[𝕜] (𝕜 ∙ x) := LinearEquiv.toSpanNonzeroSingleton 𝕜 X x hx0
    have hmem : ∀ y : X, (T : Module.End 𝕜 X) y ∈ 𝕜 ∙ x := fun y ↦ hspan ▸ ⟨y, rfl⟩
    let f₀ : X →ₗ[𝕜] 𝕜 := e.symm.toLinearMap.comp ((T : Module.End 𝕜 X).codRestrict (𝕜 ∙ x) hmem)
    have hf₀_mul : ∀ y : X, f₀ y • x = T y := fun y ↦
      LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 X x hx0 ⟨T y, hmem y⟩
    let f : StrongDual 𝕜 X := f₀.mkContinuous (‖T‖ / ‖x‖) fun y ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hx0), ← norm_smul, hf₀_mul y]
      exact T.le_opNorm y
    have hTeq : T = rankOneOp x f := ContinuousLinearMap.ext fun y ↦ (hf₀_mul y).symm
    have hf0 : f ≠ 0 := fun hfzero ↦ by
      have hT0 : T = 0 := hTeq.trans (hfzero ▸ (rankOneOp_eq_zero_iff x 0).mpr (Or.inr rfl))
      obtain ⟨y, hy⟩ := hxmem; exact hx0 (by simpa [hT0] using hy.symm)
    exact ⟨x, f, hx0, hf0, hTeq⟩
  · rintro ⟨x, f, hx, hf, rfl⟩
    rw [isRankOneOp_def, range_rankOneOp hf]
    have : FiniteDimensional 𝕜 (𝕜 ∙ x) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x)
    rw [← Module.finrank_eq_rank, finrank_span_singleton hx, Nat.cast_one]

end RankOne

/-- The set $\mathcal{P}_1(X)$ of rank-one idempotent bounded operators on $X$. -/
def rankOneIdempotents (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Set (X →L[𝕜] X) := {T | IsRankOneOp T ∧ T * T = T}

/-- The set $\mathcal{N}_1(X)$ of rank-one nilpotent bounded operators on $X$. -/
def rankOneNilpotents (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Set (X →L[𝕜] X) := {T | IsRankOneOp T ∧ IsNilpotent T}

/-- The annihilator $M^\circ = \{f \in X^* : f(m) = 0 \text{ for all } m \in M\}$. -/
def annihilatorSet (𝕜 : Type*) {X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (M : Set X) : Set (StrongDual 𝕜 X) := {f | ∀ m ∈ M, f m = 0}

section RankOne

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Definitional expansion of `rankOneIdempotents`. -/
theorem rankOneIdempotents_def :
    rankOneIdempotents 𝕜 X = {T : X →L[𝕜] X | IsRankOneOp T ∧ T * T = T} := rfl
/-- Membership characterization of `rankOneIdempotents`. -/
@[simp, grind =] theorem mem_rankOneIdempotents_iff (T : X →L[𝕜] X) :
    T ∈ rankOneIdempotents 𝕜 X ↔ IsRankOneOp T ∧ T * T = T := Iff.rfl

/-- Definitional expansion of `rankOneNilpotents`. -/
theorem rankOneNilpotents_def :
    rankOneNilpotents 𝕜 X = {T : X →L[𝕜] X | IsRankOneOp T ∧ IsNilpotent T} := rfl
/-- Membership characterization of `rankOneNilpotents`. -/
@[simp, grind =] theorem mem_rankOneNilpotents_iff (T : X →L[𝕜] X) :
    T ∈ rankOneNilpotents 𝕜 X ↔ IsRankOneOp T ∧ IsNilpotent T := Iff.rfl

/-- Definitional expansion of `annihilatorSet`. -/
theorem annihilatorSet_def (M : Set X) :
    annihilatorSet 𝕜 M = {f : StrongDual 𝕜 X | ∀ m ∈ M, f m = 0} := rfl
/-- Membership characterization of `annihilatorSet`. -/
@[simp, grind =] theorem mem_annihilatorSet_iff (M : Set X) (f : StrongDual 𝕜 X) :
    f ∈ annihilatorSet 𝕜 M ↔ ∀ m ∈ M, f m = 0 := Iff.rfl

/-- $x \otimes f \in \mathcal{P}_1(X)$ if and only if $x \ne 0$, $f \ne 0$, and $f(x) = 1$. -/
theorem rankOneOp_mem_rankOneIdempotents_iff (x : X) (f : StrongDual 𝕜 X) :
    rankOneOp x f ∈ rankOneIdempotents 𝕜 X ↔ x ≠ 0 ∧ f ≠ 0 ∧ f x = 1 := by
  refine ⟨fun ⟨hro, hidem⟩ ↦ ?_, fun ⟨hx, hf, hfx⟩ ↦
    ⟨(isRankOneOp_iff_exists_rankOneOp _).mpr ⟨x, f, hx, hf, rfl⟩, by
      rw [rankOneOp_mul_rankOneOp, hfx, one_smul]⟩⟩
  have hne : rankOneOp x f ≠ 0 := fun h0 ↦ by rw [isRankOneOp_def, h0] at hro; simp at hro
  have ⟨hx, hf⟩ : x ≠ 0 ∧ f ≠ 0 := by simpa [rankOneOp_eq_zero_iff, not_or] using hne
  rw [rankOneOp_mul_rankOneOp] at hidem
  have hsub : (f x - 1) • rankOneOp x f = 0 := by rw [sub_smul, one_smul, hidem, sub_self]
  exact ⟨hx, hf, sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)⟩

private lemma rankOneOp_pow_succ (x : X) (f : StrongDual 𝕜 X) :
    ∀ n : ℕ, (rankOneOp x f) ^ (n + 1) = (f x) ^ n • rankOneOp x f
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rankOneOp_pow_succ x f n, smul_mul_assoc, rankOneOp_mul_rankOneOp, smul_smul,
      pow_succ]

/-- $x \otimes f \in \mathcal{N}_1(X)$ if and only if $x \ne 0$, $f \ne 0$, and $f(x) = 0$. -/
theorem rankOneOp_mem_rankOneNilpotents_iff (x : X) (f : StrongDual 𝕜 X) :
    rankOneOp x f ∈ rankOneNilpotents 𝕜 X ↔ x ≠ 0 ∧ f ≠ 0 ∧ f x = 0 := by
  refine ⟨fun ⟨hro, ⟨m, hm⟩⟩ ↦ ?_, fun ⟨hx, hf, hfx⟩ ↦
    ⟨(isRankOneOp_iff_exists_rankOneOp _).mpr ⟨x, f, hx, hf, rfl⟩, 2, by
      rw [sq, rankOneOp_mul_rankOneOp, hfx, zero_smul]⟩⟩
  have hne : rankOneOp x f ≠ 0 := fun h0 ↦ by rw [isRankOneOp_def, h0] at hro; simp at hro
  have ⟨hx, hf⟩ : x ≠ 0 ∧ f ≠ 0 := by simpa [rankOneOp_eq_zero_iff, not_or] using hne
  cases m with
  | zero => exact absurd (by simpa using DFunLike.congr_fun hm x) hx
  | succ n =>
    rw [rankOneOp_pow_succ, smul_eq_zero] at hm
    exact ⟨hx, hf, eq_zero_of_pow_eq_zero (hm.resolve_right hne)⟩

/-- An operator lies in $\mathcal{N}_1(X)$ if and only if it has rank one and square zero. -/
theorem mem_rankOneNilpotents_iff_sq_eq_zero (T : X →L[𝕜] X) :
    T ∈ rankOneNilpotents 𝕜 X ↔ IsRankOneOp T ∧ T ^ 2 = 0 := by
  refine ⟨fun hT ↦ ?_, fun ⟨hro, hsq⟩ ↦ ⟨hro, 2, hsq⟩⟩
  obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hT.1
  have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hT).2.2
  exact ⟨hT.1, by rw [sq, rankOneOp_mul_rankOneOp, hfx, zero_smul]⟩

/-- The adjacency relation $M \sim N$: the two operators share the same range or kernel. -/
def RankOneAdj (M N : X →L[𝕜] X) : Prop :=
  LinearMap.range (M : Module.End 𝕜 X) = LinearMap.range (N : Module.End 𝕜 X) ∨
    LinearMap.ker (M : Module.End 𝕜 X) = LinearMap.ker (N : Module.End 𝕜 X)
/-- Definitional expansion of `RankOneAdj`. -/
theorem rankOneAdj_def (M N : X →L[𝕜] X) :
    RankOneAdj M N =
      (LinearMap.range (M : Module.End 𝕜 X) = LinearMap.range (N : Module.End 𝕜 X) ∨
        LinearMap.ker (M : Module.End 𝕜 X) = LinearMap.ker (N : Module.End 𝕜 X)) := rfl
/-- Equivalence characterization of `RankOneAdj`. -/
@[simp, grind =] theorem rankOneAdj_iff (M N : X →L[𝕜] X) :
    RankOneAdj M N ↔
      LinearMap.range (M : Module.End 𝕜 X) = LinearMap.range (N : Module.End 𝕜 X) ∨
        LinearMap.ker (M : Module.End 𝕜 X) = LinearMap.ker (N : Module.End 𝕜 X) := Iff.rfl

private lemma span_singleton_eq_iff_not_linearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    (K ∙ x) = (K ∙ y) ↔ ¬ LinearIndependent K ![x, y] := by
  constructor
  · intro hspan hli
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self x)
    have hlin := Fintype.linearIndependent_iff.mp hli ![(-1 : K), c]
      (by simp [Fin.sum_univ_two, hc]) 0
    simp at hlin
  · intro hnli
    obtain ⟨g, hsum, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hnli
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
    have hg0 : g 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add, smul_eq_zero] at hsum
      fin_cases i <;> exact hgi (by first | exact h0 | exact hsum.resolve_right hy)
    have hg1 : g 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero, smul_eq_zero] at hsum; exact hg0 (hsum.resolve_right hx)
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨-(g 0)⁻¹ * g 1, by
        simpa [smul_smul, inv_mul_cancel₀ hg0, neg_smul] using
          (congrArg ((g 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)).symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨-(g 1)⁻¹ * g 0, by
        simpa [smul_smul, inv_mul_cancel₀ hg1, neg_smul] using
          (congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)).symm⟩

private lemma ker_eq_ker_iff_not_linearIndependent_dual {f g : StrongDual 𝕜 X}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    LinearMap.ker (f : X →ₗ[𝕜] 𝕜) = LinearMap.ker (g : X →ₗ[𝕜] 𝕜) ↔
      ¬ LinearIndependent 𝕜 ![f, g] := by
  constructor
  · intro hker hli
    obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hf
    set c : 𝕜 := g x₀ * (f x₀)⁻¹
    have hgeq : g = c • f := ContinuousLinearMap.ext fun z ↦ by
      have hmem : z - (f z * (f x₀)⁻¹) • x₀ ∈ LinearMap.ker (f : X →ₗ[𝕜] 𝕜) := by
        rw [LinearMap.mem_ker]; change f (z - (f z * (f x₀)⁻¹) • x₀) = 0
        rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one, sub_self]
      rw [hker, LinearMap.mem_ker] at hmem
      change g (z - (f z * (f x₀)⁻¹) • x₀) = 0 at hmem
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
      rw [smul_apply, smul_eq_mul, hmem]; dsimp only [c]; ring
    have hlin := Fintype.linearIndependent_iff.mp hli ![c, (-1 : 𝕜)]
      (by simp [Fin.sum_univ_two, hgeq]) 1
    simp at hlin
  · intro hnli
    have hspan := (span_singleton_eq_iff_not_linearIndependent hf hg).mpr hnli
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self f)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ Submodule.mem_span_singleton_self g)
    ext z; simp only [LinearMap.mem_ker]
    refine ⟨fun hfz ↦ ?_, fun hgz ↦ ?_⟩
    · have h1 : g z = d * f z := by simpa using DFunLike.congr_fun hd.symm z
      change g z = 0; rw [h1, show f z = 0 from hfz, mul_zero]
    · have h1 : f z = c * g z := by simpa using DFunLike.congr_fun hc.symm z
      change f z = 0; rw [h1, show g z = 0 from hgz, mul_zero]

/-- Two nonzero rank-one operators $x \otimes f$ and $y \otimes g$ satisfy $x \otimes f \sim
y \otimes g$ if and only if either $\{x, y\}$ or $\{f, g\}$ is linearly dependent. -/
theorem rankOneAdj_rankOneOp_iff {x y : X} {f g : StrongDual 𝕜 X}
    (hx : x ≠ 0) (hf : f ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) :
    RankOneAdj (rankOneOp x f) (rankOneOp y g) ↔
      ¬ LinearIndependent 𝕜 ![x, y] ∨ ¬ LinearIndependent 𝕜 ![f, g] := by
  rw [rankOneAdj_iff, range_rankOneOp hf, range_rankOneOp hg, ker_rankOneOp hx, ker_rankOneOp hy,
    span_singleton_eq_iff_not_linearIndependent hx hy,
    ker_eq_ker_iff_not_linearIndependent_dual hf hg]

end RankOne

/-! ### 3. Section 1 Remark 1.2 and Example 1.3 -/

section RemarkAndExample

/-- Every field automorphism of $\mathbb{R}$ is the identity. -/
theorem ringEquiv_real_eq_refl (τ : ℝ ≃+* ℝ) : τ = RingEquiv.refl ℝ :=
  RingEquiv.ext fun x ↦ RingHom.congr_fun (Subsingleton.elim τ.toRingHom (RingHom.id ℝ)) x

/-- Every continuous field automorphism of $\mathbb{C}$ is either the identity or conjugation. -/
theorem continuous_ringEquiv_complex_eq_refl_or_conj (τ : ℂ ≃+* ℂ) (hτ : Continuous τ) :
    τ = RingEquiv.refl ℂ ∨ τ.toRingHom = starRingEnd ℂ := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := τ.toRingHom) hτ with hid | hconj
  · exact Or.inl (RingEquiv.ext fun x ↦ RingHom.congr_fun hid x)
  · exact Or.inr hconj

section BlockDiag

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- The non-surjective multiplicative map $A \mapsto \mathrm{diag}(T A T^{-1}, I_X)$ on
$\mathcal{B}(X \times X)$ associated to a topological isomorphism $T : X \times X \simeq X$. -/
def blockDiagPreserver (T : (X × X) ≃L[𝕜] X) (A : (X × X) →L[𝕜] (X × X)) :
    (X × X) →L[𝕜] (X × X) :=
  (T.toContinuousLinearMap.comp (A.comp T.symm.toContinuousLinearMap)).prodMap
    (ContinuousLinearMap.id 𝕜 X)
/-- Definitional expansion of `blockDiagPreserver`. -/
theorem blockDiagPreserver_def (T : (X × X) ≃L[𝕜] X) (A : (X × X) →L[𝕜] (X × X)) :
    blockDiagPreserver T A =
      (T.toContinuousLinearMap.comp (A.comp T.symm.toContinuousLinearMap)).prodMap
        (ContinuousLinearMap.id 𝕜 X) := rfl
/-- Evaluation of `blockDiagPreserver T A` on a pair $(x, y)$. -/
@[simp, grind =] theorem blockDiagPreserver_apply (T : (X × X) ≃L[𝕜] X)
    (A : (X × X) →L[𝕜] (X × X)) (p : X × X) :
    blockDiagPreserver T A p = (T (A (T.symm p.1)), p.2) := rfl
/-- `blockDiagPreserver T` is multiplicative on operator composition. -/
theorem blockDiagPreserver_mul (T : (X × X) ≃L[𝕜] X) (A B : (X × X) →L[𝕜] (X × X)) :
    blockDiagPreserver T (A * B) = blockDiagPreserver T A * blockDiagPreserver T B :=
  ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp) rfl
/-- `blockDiagPreserver T` preserves the ascent of every operator. -/
theorem operatorAscent_blockDiagPreserver (T : (X × X) ≃L[𝕜] X) (A : (X × X) →L[𝕜] (X × X)) :
    operatorAscent (blockDiagPreserver T A) = operatorAscent A := by
  rw [blockDiagPreserver_def, operatorAscent_prodMap_id, operatorAscent_conjCLE]
/-- `blockDiagPreserver T` preserves the descent of every operator. -/
theorem operatorDescent_blockDiagPreserver (T : (X × X) ≃L[𝕜] X) (A : (X × X) →L[𝕜] (X × X)) :
    operatorDescent (blockDiagPreserver T A) = operatorDescent A := by
  rw [blockDiagPreserver_def, operatorDescent_prodMap_id, operatorDescent_conjCLE]
/-- `blockDiagPreserver T` preserves the ascent of every triple Jordan product $ABA$. -/
theorem operatorAscent_blockDiagPreserver_triple (T : (X × X) ≃L[𝕜] X)
    (A B : (X × X) →L[𝕜] (X × X)) :
    operatorAscent (blockDiagPreserver T A * blockDiagPreserver T B * blockDiagPreserver T A) =
      operatorAscent (A * B * A) := by
  rw [← blockDiagPreserver_mul, ← blockDiagPreserver_mul, operatorAscent_blockDiagPreserver]
/-- `blockDiagPreserver T` preserves the descent of every triple Jordan product $ABA$. -/
theorem operatorDescent_blockDiagPreserver_triple (T : (X × X) ≃L[𝕜] X)
    (A B : (X × X) →L[𝕜] (X × X)) :
    operatorDescent (blockDiagPreserver T A * blockDiagPreserver T B * blockDiagPreserver T A) =
      operatorDescent (A * B * A) := by
  rw [← blockDiagPreserver_mul, ← blockDiagPreserver_mul, operatorDescent_blockDiagPreserver]
/-- On a nontrivial space $X$, $0$ is not in the range of `blockDiagPreserver T`. -/
theorem zero_not_mem_range_blockDiagPreserver [Nontrivial X] (T : (X × X) ≃L[𝕜] X) :
    (0 : (X × X) →L[𝕜] (X × X)) ∉ Set.range (blockDiagPreserver T) := by
  rintro ⟨A, hA⟩; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (by simpa using congrArg Prod.snd (DFunLike.congr_fun hA (0, x)))
/-- On a nontrivial space $X$, `blockDiagPreserver T` is not surjective. -/
theorem not_surjective_blockDiagPreserver [Nontrivial X] (T : (X × X) ≃L[𝕜] X) :
    ¬ Function.Surjective (blockDiagPreserver T) := fun hsurj ↦
  zero_not_mem_range_blockDiagPreserver T (hsurj 0)

end BlockDiag

/-- Explicit even/odd topological linear isomorphism
$\ell^2(\mathbb{N}, \mathbb{F}) \times \ell^2(\mathbb{N}, \mathbb{F}) \simeq
\ell^2(\mathbb{N}, \mathbb{F})$, witnessing non-vacuity of `blockDiagPreserver`. -/
noncomputable def lpTwoProdEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    (lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := by
        rintro (n | n) <;> dsimp <;> split_ifs with h
        · exact congrArg Sum.inl (by omega)
        · omega
        · omega
        · exact congrArg Sum.inr (by omega)
      right_inv := fun n ↦ by dsimp; split_ifs with h <;> simp <;> omega }
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2eq : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  let toLin : (lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2) →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    { toFun := fun p ↦ ⟨fun n ↦ Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜) (e.symm n), by
        change Memℓp _ 2; rw [memℓp_gen_iff h2pos]
        exact e.symm.summable_iff.mpr (Summable.sum
          (fun s : ℕ ⊕ ℕ ↦ ‖Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜) s‖ ^ (2 : ENNReal).toReal)
          ((lp.memℓp p.1).summable h2pos) ((lp.memℓp p.2).summable h2pos))⟩
      map_add' := fun p q ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply]; cases e.symm n <;> rfl
      map_smul' := fun c p ↦ by
        ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases e.symm n <;> rfl }
  let invLin : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗ[𝕜] (lp (fun _ : ℕ ↦ 𝕜) 2 × lp (fun _ : ℕ ↦ 𝕜) 2) :=
    { toFun := fun w ↦
        (⟨fun n ↦ w (2 * n), by
            change Memℓp _ 2; rw [memℓp_gen_iff h2pos]
            exact ((lp.memℓp w).summable h2pos).comp_injective fun a b h ↦ by omega⟩,
         ⟨fun n ↦ w (2 * n + 1), by
            change Memℓp _ 2; rw [memℓp_gen_iff h2pos]
            exact ((lp.memℓp w).summable h2pos).comp_injective fun a b h ↦ by omega⟩)
      map_add' := fun _ _ ↦ Prod.ext (by ext n; rfl) (by ext n; rfl)
      map_smul' := fun _ _ ↦ Prod.ext (by ext n; rfl) (by ext n; rfl) }
  let toCLM := toLin.mkContinuous (Real.sqrt 2) fun p ↦ by
    have hsq : ‖toLin p‖ ^ (2 : ℝ) = ‖p.1‖ ^ (2 : ℝ) + ‖p.2‖ ^ (2 : ℝ) := by
      have h1 := lp.norm_rpow_eq_tsum h2pos (toLin p)
      have hu := lp.norm_rpow_eq_tsum h2pos p.1; have hv := lp.norm_rpow_eq_tsum h2pos p.2
      rw [h2eq] at h1 hu hv; rw [h1, hu, hv]
      have htsum := e.symm.tsum_eq fun s ↦ ‖Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜) s‖ ^ (2 : ℝ)
      change (∑' n : ℕ, ‖Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜) (e.symm n)‖ ^ (2 : ℝ)) = _
      rw [htsum]
      exact Summable.tsum_sum
        (f := fun s : ℕ ⊕ ℕ ↦ ‖Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜) s‖ ^ (2 : ℝ))
        (by simpa [Function.comp_def, h2eq] using (lp.memℓp p.1).summable h2pos)
        (by simpa [Function.comp_def, h2eq] using (lp.memℓp p.2).summable h2pos)
    have hsq' : ‖toLin p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by simpa only [Real.rpow_two] using hsq
    have hbound : ‖toLin p‖ ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq']
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _; have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hbound
  let invCLM := invLin.mkContinuous 1 fun w ↦ by
    have hsub : ∀ (f : ℕ → ℕ) (hf : Function.Injective f) (u : lp (fun _ : ℕ ↦ 𝕜) 2),
        (∀ n, u n = w (f n)) → ‖u‖ ≤ ‖w‖ := fun f hf u hu ↦ by
      have hle : ‖u‖ ^ (2 : ℝ) ≤ ‖w‖ ^ (2 : ℝ) := by
        have h1 := lp.norm_rpow_eq_tsum h2pos u; have hw := lp.norm_rpow_eq_tsum h2pos w
        rw [h2eq] at h1 hw; rw [h1, hw]
        rw [show (fun n ↦ ‖u n‖ ^ (2 : ℝ)) = (fun n ↦ ‖w n‖ ^ (2 : ℝ)) ∘ f from
          funext fun n ↦ by simp [hu n]]
        exact _root_.tsum_comp_le_tsum_of_inj
          (by simpa [h2eq] using (lp.memℓp w).summable h2pos)
          (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hf
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [Real.rpow_two] using hle)
    rw [one_mul, Prod.norm_def]
    exact max_le (hsub (2 * ·) (fun a b h ↦ by dsimp at h; omega) _ fun _ ↦ rfl)
      (hsub (fun n ↦ 2 * n + 1) (fun a b h ↦ by dsimp at h; omega) _ fun _ ↦ rfl)
  exact
    { toLinearEquiv :=
        { toLinearMap := toLin
          invFun := invLin
          left_inv := fun p ↦ Prod.ext
            (by ext n
                exact congrArg (Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜))
                  (e.symm_apply_apply (Sum.inl n)))
            (by ext n
                exact congrArg (Sum.elim (p.1 : ℕ → 𝕜) (p.2 : ℕ → 𝕜))
                  (e.symm_apply_apply (Sum.inr n)))
          right_inv := fun w ↦ by
            ext n; have h := e.apply_symm_apply n
            change Sum.elim (fun k ↦ w (2 * k)) (fun k ↦ w (2 * k + 1)) (e.symm n) = w n
            cases hs : e.symm n with
            | inl k => rw [hs] at h; change 2 * k = n at h; simp [h]
            | inr k => rw [hs] at h; change 2 * k + 1 = n at h; simp [h] }
      continuous_toFun := toCLM.continuous
      continuous_invFun := invCLM.continuous }

/-- The space $\ell^2(\mathbb{N}, \mathbb{F})$ is nontrivial over any nontrivially normed field. -/
theorem nontrivial_lpTwo (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  ⟨⟨lp.single 2 (0 : ℕ) (1 : 𝕜), 0, fun h ↦ by
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f 0) h; simp at h0⟩⟩

/-- On $\ell^2(\mathbb{N}, \mathbb{F}) \times \ell^2(\mathbb{N}, \mathbb{F})$,
`blockDiagPreserver (lpTwoProdEquiv 𝕜)` is a non-surjective multiplicative map preserving ascent
and descent of all triple Jordan products. -/
theorem blockDiagPreserver_lpTwo_nonvacuous (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    let Φ := blockDiagPreserver (lpTwoProdEquiv 𝕜)
    (∀ A B, Φ (A * B) = Φ A * Φ B) ∧
    (∀ A B, operatorAscent (Φ A * Φ B * Φ A) = operatorAscent (A * B * A)) ∧
    (∀ A B, operatorDescent (Φ A * Φ B * Φ A) = operatorDescent (A * B * A)) ∧
    ¬ Function.Surjective Φ := by
  have : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) := nontrivial_lpTwo 𝕜
  exact ⟨blockDiagPreserver_mul _, operatorAscent_blockDiagPreserver_triple _,
    operatorDescent_blockDiagPreserver_triple _, not_surjective_blockDiagPreserver _⟩

end RemarkAndExample

/-! ### 4. Basic Properties of Ascent and Descent (Lemma 2.1) -/

section BasicProperties

/-- An operator is injective if and only if its ascent is $0$. -/
theorem injective_iff_operatorAscent_eq_zero {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] (A : X →L[𝕜] X) :
    Function.Injective A ↔ operatorAscent A = 0 :=
  Module.End.injective_iff_ascent_eq_zero (f := (A : Module.End 𝕜 X))

/-- An operator is surjective if and only if its descent is $0$. -/
theorem surjective_iff_operatorDescent_eq_zero {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (A : X →L[𝕜] X) :
    Function.Surjective A ↔ operatorDescent A = 0 :=
  Module.End.surjective_iff_descent_eq_zero (f := (A : Module.End 𝕜 X))

private lemma end_ascent_and_descent_of_isNilpotent {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] {f : Module.End R M} (hf : IsNilpotent f) :
    Module.End.ascent f = nilpotencyClass f ∧ Module.End.descent f = nilpotencyClass f := by
  have : Nontrivial (Module.End R M) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact ⟨⟨1, 0, fun h ↦ hx (by simpa using LinearMap.congr_fun h x)⟩⟩
  set k := nilpotencyClass f
  have hfk : f ^ k = 0 := pow_nilpotencyClass hf
  have hlt : ∀ m < k, f ^ m ≠ 0 := fun m hm hfm ↦
    (Nat.sInf_le (s := {n : ℕ | f ^ n = 0}) hfm).not_gt hm
  refine ⟨(Module.End.ascent_eq_natCast_iff f k).mpr
      ⟨by rw [Module.End.hasAscentAt_iff, pow_succ, hfk, zero_mul], fun m hm hma ↦ ?_⟩,
    (Module.End.descent_eq_natCast_iff f k).mpr
      ⟨by rw [Module.End.hasDescentAt_iff, pow_succ, hfk, zero_mul], fun m hm hmd ↦ ?_⟩⟩
  · have hkm := hma.ker_pow_eq_of_le (Nat.le_of_lt hm)
    rw [hfk, LinearMap.ker_zero] at hkm; exact hlt m hm (LinearMap.ker_eq_top.mp hkm.symm)
  · have hkm := hmd.range_pow_eq_of_le (Nat.le_of_lt hm)
    rw [hfk, LinearMap.range_zero] at hkm; exact hlt m hm (LinearMap.range_eq_bot.mp hkm.symm)

/-- On a nontrivial space, a nilpotent operator has ascent and descent both equal to its
nilpotency class. -/
theorem operatorAscent_and_descent_of_isNilpotent {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [Nontrivial X] {A : X →L[𝕜] X} (hA : IsNilpotent A) :
    operatorAscent A = nilpotencyClass A ∧ operatorDescent A = nilpotencyClass A := by
  have hA' : IsNilpotent (A : Module.End 𝕜 X) :=
    let ⟨n, hn⟩ := hA; ⟨n, by rw [← coe_pow_toLinearMap, hn]; rfl⟩
  have hnc : nilpotencyClass (A : Module.End 𝕜 X) = nilpotencyClass A := by
    have hset : {k : ℕ | (A : Module.End 𝕜 X) ^ k = 0} = {k : ℕ | A ^ k = 0} := by
      ext k; simp only [Set.mem_ofPred_eq, ← coe_pow_toLinearMap]
      exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x, fun h ↦ by simp [h]⟩
    rw [nilpotencyClass, nilpotencyClass, hset]
  have h := end_ascent_and_descent_of_isNilpotent hA'; rwa [hnc] at h

/-- On a positive-size matrix space over a nontrivial commutative ring, a nilpotent matrix has
ascent and descent both equal to its nilpotency class. -/
theorem matrixAscent_and_descent_of_isNilpotent {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M) :
    matrixAscent M = nilpotencyClass M ∧ matrixDescent M = nilpotencyClass M := by
  have : Nontrivial (Fin n → R) :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ one_ne_zero (congrFun h ⟨0, NeZero.pos n⟩)⟩⟩
  have hM' : IsNilpotent (Matrix.toLin' M) :=
    let ⟨k, hk⟩ := hM; ⟨k, by rw [matrixToLin'_pow, hk, map_zero]⟩
  have hnc : nilpotencyClass (Matrix.toLin' M) = nilpotencyClass M := by
    have hset : {k : ℕ | (Matrix.toLin' M) ^ k = 0} = {k : ℕ | M ^ k = 0} := by
      ext k; simp only [Set.mem_ofPred_eq, matrixToLin'_pow]
      exact ⟨fun h ↦ Matrix.toLin'.injective (by simpa using h), fun h ↦ by simp [h]⟩
    rw [nilpotencyClass, nilpotencyClass, hset]
  have h := end_ascent_and_descent_of_isNilpotent hM'; rwa [hnc] at h

/-- Every non-identity idempotent operator has ascent $1$ and descent $1$. -/
theorem operatorAscent_and_descent_of_idempotent {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {A : X →L[𝕜] X} (hA : A ^ 2 = A) (hne : A ≠ 1) :
    operatorAscent A = 1 ∧ operatorDescent A = 1 := by
  have hA' : (A : Module.End 𝕜 X) ^ 2 = (A : Module.End 𝕜 X) := by rw [← coe_pow_toLinearMap, hA]
  have hne' : (A : Module.End 𝕜 X) ≠ 1 := fun h ↦
    hne (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x)
  rw [operatorAscent_def, operatorDescent_def]
  refine ⟨(Module.End.ascent_eq_natCast_iff (A : Module.End 𝕜 X) 1).mpr
      ⟨by rw [Module.End.hasAscentAt_iff, pow_one, hA'], fun m hm hma ↦ ?_⟩,
    (Module.End.descent_eq_natCast_iff (A : Module.End 𝕜 X) 1).mpr
      ⟨by rw [Module.End.hasDescentAt_iff, pow_one, hA'], fun m hm hmd ↦ ?_⟩⟩
  · obtain rfl := Nat.lt_one_iff.mp hm
    have hinj := Module.End.injective_iff_ascent_eq_zero.mpr
      (le_antisymm ((Module.End.ascent_le_natCast_iff (A : Module.End 𝕜 X) 0).mpr hma) zero_le)
    exact hne' <| LinearMap.ext fun x ↦ hinj <| by
      simpa [sq, _root_.mul_apply_eq_comp] using LinearMap.congr_fun hA' x
  · obtain rfl := Nat.lt_one_iff.mp hm
    have hsurj := Module.End.surjective_iff_descent_eq_zero.mpr
      (le_antisymm ((Module.End.descent_le_natCast_iff (A : Module.End 𝕜 X) 0).mpr hmd) zero_le)
    exact hne' <| LinearMap.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      simpa [sq, _root_.mul_apply_eq_comp] using LinearMap.congr_fun hA' x

/-- On a nontrivial space, the zero operator has ascent $1$ and descent $1$. -/
theorem operatorAscent_and_descent_zero {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [Nontrivial X] :
    operatorAscent (0 : X →L[𝕜] X) = 1 ∧ operatorDescent (0 : X →L[𝕜] X) = 1 :=
  ⟨operatorAscent_zero, operatorDescent_zero⟩

private lemma end_ascent_and_descent_eq_two_of_cube_eq_smul_sq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V} {μ : K} (hμ : μ ≠ 0)
    (h3 : f ^ 3 = μ • f ^ 2) (h2 : f ^ 2 ≠ μ • f) :
    Module.End.ascent f = 2 ∧ Module.End.descent f = 2 := by
  have hasc2 : Module.End.HasAscentAt f 2 := by
    rw [Module.End.hasAscentAt_iff, show (2 + 1 : ℕ) = 3 by rfl, h3]; ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero, or_iff_right hμ]
  have hdsc2 : Module.End.HasDescentAt f 2 := by
    rw [Module.End.hasDescentAt_iff, show (2 + 1 : ℕ) = 3 by rfl, h3]; ext y
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨μ⁻¹ • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨μ • x, by simpa [map_smul] using hx⟩⟩
    rw [LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul, hx]
  have hnot_asc1 : ¬ Module.End.HasAscentAt f 1 := fun h1 ↦ by
    rw [Module.End.hasAscentAt_iff, pow_one] at h1
    refine h2 (LinearMap.ext fun x ↦ ?_)
    have hmem : f x - μ • x ∈ LinearMap.ker (f ^ 2) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, ← _root_.mul_apply_eq_comp, ← pow_succ,
        show (2 + 1 : ℕ) = 3 by rfl, h3, LinearMap.smul_apply, sub_self]
    rw [← h1, LinearMap.mem_ker, map_sub, map_smul, ← _root_.mul_apply_eq_comp, ← sq] at hmem
    exact sub_eq_zero.mp hmem
  have hnot_dsc1 : ¬ Module.End.HasDescentAt f 1 := fun h1 ↦ by
    rw [Module.End.hasDescentAt_iff, pow_one] at h1
    refine h2 (LinearMap.ext fun x ↦ ?_)
    obtain ⟨y, hy⟩ : f x ∈ LinearMap.range (f ^ 2) := h1 ▸ ⟨x, rfl⟩
    have hstep : f ((f ^ 2) y) = f (f x) := congrArg f hy
    rw [← _root_.mul_apply_eq_comp, ← pow_succ', show (2 + 1 : ℕ) = 3 by rfl, h3,
      LinearMap.smul_apply, hy] at hstep
    simpa [sq, _root_.mul_apply_eq_comp] using hstep.symm
  exact ⟨(Module.End.ascent_eq_natCast_iff f 2).mpr
      ⟨hasc2, fun m hm hma ↦ hnot_asc1 (hma.mono (by omega))⟩,
    (Module.End.descent_eq_natCast_iff f 2).mpr
      ⟨hdsc2, fun m hm hmd ↦ hnot_dsc1 (hmd.mono (by omega))⟩⟩

private lemma minpoly_sq_mul_sub_cube_and_ne {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {a : A} {μ : K} (hmin : minpoly K a = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C μ)) :
    a ^ 3 = μ • a ^ 2 ∧ a ^ 2 ≠ μ • a := by
  have haeval : Polynomial.aeval a (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C μ)) = 0 :=
    hmin ▸ minpoly.aeval K a
  simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_sub] at haeval
  have h3 : a ^ 3 = μ • a ^ 2 := by
    have hmul : a ^ 2 * a - a ^ 2 * algebraMap K A μ = 0 := haeval
    rwa [← pow_succ, ← Algebra.commutes, ← Algebra.smul_def, sub_eq_zero] at hmul
  have h2 : a ^ 2 ≠ μ • a := fun hsq ↦ by
    let q : Polynomial K := Polynomial.X * (Polynomial.X - Polynomial.C μ)
    have hq_aeval : Polynomial.aeval a q = 0 := by
      simp only [q, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_sub]
      rw [← sq, ← Algebra.commutes, ← Algebra.smul_def, hsq, sub_self]
    have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd K a hq_aeval)
      (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C μ)).ne_zero
    have hdeg_min : (minpoly K a).natDegree = 3 := by
      rw [hmin, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
        (Polynomial.monic_X_sub_C μ).ne_zero, Polynomial.natDegree_X_pow,
        Polynomial.natDegree_X_sub_C]
    have hdeg_q : q.natDegree = 2 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C μ).ne_zero,
        Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
    omega
  exact ⟨h3, h2⟩

/-- If a bounded operator has minimal polynomial $X^2(X - \mu)$ with $\mu \ne 0$, then its ascent
and descent both equal $2$. -/
theorem operatorAscent_and_descent_of_minpoly_sq_mul_sub {𝕜 X : Type*} [Field 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousConstSMul 𝕜 X] {A : X →L[𝕜] X} {μ : 𝕜} (hμ : μ ≠ 0)
    (hmin : minpoly 𝕜 A = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C μ)) :
    operatorAscent A = 2 ∧ operatorDescent A = 2 := by
  obtain ⟨h3, h2⟩ := minpoly_sq_mul_sub_cube_and_ne hmin
  refine end_ascent_and_descent_eq_two_of_cube_eq_smul_sq hμ
    (by rw [← coe_pow_toLinearMap, ← coe_pow_toLinearMap, h3]; rfl)
    (fun h ↦ h2 (ContinuousLinearMap.ext fun x ↦ by
      have hx := LinearMap.congr_fun h x; rwa [← coe_pow_toLinearMap] at hx))

/-- Matrix analog: if a square matrix over a field has minimal polynomial $X^2(X - \mu)$ with
$\mu \ne 0$, then its ascent and descent both equal $2$. -/
theorem matrixAscent_and_descent_of_minpoly_sq_mul_sub {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {μ : K} (hμ : μ ≠ 0)
    (hmin : minpoly K M = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C μ)) :
    matrixAscent M = 2 ∧ matrixDescent M = 2 := by
  obtain ⟨h3, h2⟩ := minpoly_sq_mul_sub_cube_and_ne hmin
  refine end_ascent_and_descent_eq_two_of_cube_eq_smul_sq hμ
    (by rw [matrixToLin'_pow, matrixToLin'_pow, h3, map_smul])
    (fun h ↦ by rw [matrixToLin'_pow, ← map_smul] at h; exact h2 (Matrix.toLin'.injective h))

/-- If a square matrix $M$ over a field satisfies $M^3 = \mu M^2$ and $M^2 \ne \mu M$ with
$\mu \ne 0$, then its ascent and descent both equal $2$. -/
theorem matrixAscent_and_descent_of_cube_eq_smul_sq {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {μ : K} (hμ : μ ≠ 0)
    (h3 : M ^ 3 = μ • M ^ 2) (h2 : M ^ 2 ≠ μ • M) :
    matrixAscent M = 2 ∧ matrixDescent M = 2 :=
  end_ascent_and_descent_eq_two_of_cube_eq_smul_sq hμ
    (by rw [matrixToLin'_pow, matrixToLin'_pow, h3, map_smul])
    (fun h ↦ by rw [matrixToLin'_pow, ← map_smul] at h; exact h2 (Matrix.toLin'.injective h))

private lemma rankOne_nilpotent_or_le_one {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hrk : Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) ≤ 1) :
    (T ∈ rankOneNilpotents 𝕜 X ∧ operatorAscent T = 2 ∧ operatorDescent T = 2) ∨
      (T ∉ rankOneNilpotents 𝕜 X ∧ operatorAscent T ≤ 1 ∧ operatorDescent T ≤ 1) := by
  by_cases hT0 : T = 0
  · subst hT0
    exact Or.inr ⟨fun h ↦ by have h1 := h.1; rw [isRankOneOp_def] at h1; simp at h1,
      operatorAscent_zero_le_one, operatorDescent_zero_le_one⟩
  · have hne : LinearMap.range (T : Module.End 𝕜 X) ≠ ⊥ := fun hbot ↦
      hT0 (ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) y)
    have hro : IsRankOneOp T :=
      le_antisymm hrk (Cardinal.one_le_iff_pos.mpr
        (pos_iff_ne_zero.mpr (mt Submodule.rank_eq_zero.mp hne)))
    obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp T).mp hro
    by_cases hfx : f x = 0
    · have hmem := (rankOneOp_mem_rankOneNilpotents_iff x f).mpr ⟨hx, hf, hfx⟩
      have : Nontrivial X := ⟨⟨x, 0, hx⟩⟩
      have hsq : rankOneOp x f ^ 2 = 0 := by rw [sq, rankOneOp_mul_rankOneOp, hfx, zero_smul]
      have hne' : rankOneOp x f ≠ 0 := by simp [rankOneOp_eq_zero_iff, hx, hf]
      have hnc : nilpotencyClass (rankOneOp x f) = 2 :=
        nilpotencyClass_eq_succ_iff.mpr ⟨hsq, by simpa using hne'⟩
      exact Or.inl ⟨hmem, by simpa [hnc] using operatorAscent_and_descent_of_isNilpotent ⟨2, hsq⟩⟩
    · set P : X →L[𝕜] X := (f x)⁻¹ • rankOneOp x f
      have hP2 : P ^ 2 = P := by
        rw [sq, smul_mul_smul_comm, rankOneOp_mul_rankOneOp, smul_smul, mul_assoc,
          inv_mul_cancel₀ hfx, mul_one]
      have hPa : operatorAscent P ≤ 1 := by
        change Module.End.ascent (P : Module.End 𝕜 X) ≤ ((1 : ℕ) : ℕ∞)
        exact (Module.End.ascent_le_natCast_iff (P : Module.End 𝕜 X) 1).mpr
          (by rw [Module.End.hasAscentAt_iff, pow_one, ← coe_pow_toLinearMap, hP2])
      have hPd : operatorDescent P ≤ 1 := by
        change Module.End.descent (P : Module.End 𝕜 X) ≤ ((1 : ℕ) : ℕ∞)
        exact (Module.End.descent_le_natCast_iff (P : Module.End 𝕜 X) 1).mpr
          (by rw [Module.End.hasDescentAt_iff, pow_one, ← coe_pow_toLinearMap, hP2])
      refine Or.inr ⟨fun hm ↦ hfx ((rankOneOp_mem_rankOneNilpotents_iff x f).mp hm).2.2, ?_, ?_⟩
      · rwa [← operatorAscent_smul (inv_ne_zero hfx) (rankOneOp x f)]
      · rwa [← operatorDescent_smul (inv_ne_zero hfx) (rankOneOp x f)]

/-- For an operator of rank at most $1$, membership in $\mathcal{N}_1(X)$ is equivalent to having
ascent $2$. -/
theorem mem_rankOneNilpotents_iff_operatorAscent_eq_two {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hrk : Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) ≤ 1) :
    T ∈ rankOneNilpotents 𝕜 X ↔ operatorAscent T = 2 := by
  rcases rankOne_nilpotent_or_le_one hrk with ⟨hmem, hasc, _⟩ | ⟨hnmem, hle, _⟩
  · exact ⟨fun _ ↦ hasc, fun _ ↦ hmem⟩
  · exact ⟨fun h ↦ absurd h hnmem, fun h ↦ absurd (h ▸ hle) (by decide)⟩

/-- For an operator of rank at most $1$, membership in $\mathcal{N}_1(X)$ is equivalent to having
descent $2$. -/
theorem mem_rankOneNilpotents_iff_operatorDescent_eq_two {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hrk : Module.rank 𝕜 (LinearMap.range (T : Module.End 𝕜 X)) ≤ 1) :
    T ∈ rankOneNilpotents 𝕜 X ↔ operatorDescent T = 2 := by
  rcases rankOne_nilpotent_or_le_one hrk with ⟨hmem, _, hdsc⟩ | ⟨hnmem, _, hle⟩
  · exact ⟨fun _ ↦ hdsc, fun _ ↦ hmem⟩
  · exact ⟨fun h ↦ absurd h hnmem, fun h ↦ absurd (h ▸ hle) (by decide)⟩

end BasicProperties

end Papers.arxiv_2402_19130
