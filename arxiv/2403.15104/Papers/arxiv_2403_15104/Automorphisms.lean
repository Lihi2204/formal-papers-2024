module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Bekbaev, "On finite dimensional algebras
   with only trivial derivations(automorphisms) and simple algebras", arXiv:2403.15104,
   https://arxiv.org/abs/2403.15104. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15104/README.md.
-/

public import Papers.arxiv_2403_15104.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphisms of Finite-Dimensional Algebras (`arXiv:2403.15104`)

Matrix characterization of algebra automorphisms, trace invariance under automorphisms, the
inductive extension preserving trivial automorphisms, nonemptiness of algebras with only trivial
automorphisms in every dimension, and separation between trivial derivations and trivial
automorphisms.

## Main declarations

- `rightMulTrace`, `autMatrixEquiv`, `autMatrixEquiv_one`, `autMatrixEquiv_mulVec`,
  `hasTrivAut_iff_forall_matrix_eq_one`, `autMatrixEquiv_rightMulMat`,
  `leftMulTrace_transpose_mulVec_of_aut`, `rightMulTrace_transpose_mulVec_of_aut`
- `thm_4_1`, `trivAutConstrSet_eq_trivDerConstrSet`, `mscPaperA1_hasTrivAut`,
  `trivAutConstrSet_subset_trivAutSet`, `trivAutConstrSet_nonempty`
- `thm_4_2_1`, `not_hasTrivAut_of_diagIdemp`, `trivDerSet_subset_trivAutSet_dim_one`

## Source correspondence

- `main.tex` (`arXiv:2403.15104`):
  - Section 2 (L111, L169): matrix criterion `g A = A (g ⊗ g)` and trace invariance
    (`autMatrixEquiv`, `leftMulTrace_transpose_mulVec_of_aut`,
    `rightMulTrace_transpose_mulVec_of_aut`).
  - Section 4, Theorem 4.1 (L164–174): `thm_4_1`.
  - Section 4, constructed families (L176–183): `trivAutConstrSet_eq_trivDerConstrSet`,
    `mscPaperA1_hasTrivAut`, `trivAutConstrSet_subset_trivAutSet`.
  - Section 4, Theorem 4.2(1) and Theorem 4.2(3) (L188–199): `thm_4_2_1`,
    `not_hasTrivAut_of_diagIdemp`, and the dimension-1 boundary
    `trivDerSet_subset_trivAutSet_dim_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15104

open AlgebraVariety
open scoped Matrix

/-! ### 1. Matrix Criterion for Automorphisms and Trace Invariance -/

section MatrixCriterion

/-- Trace `tr(A^o_i) = ∑ r, c (r, i, r)` of the `i`-th right-multiplication matrix. -/
def rightMulTrace {R : Type*} [AddCommMonoid R] {n : ℕ} (c : AlgStruct R n) (i : Fin n) : R :=
  (rightMulMat c i).trace

/-- Definitional unfolding of `rightMulTrace`. -/
theorem rightMulTrace_def {R : Type*} [AddCommMonoid R] {n : ℕ} (c : AlgStruct R n)
    (i : Fin n) :
    rightMulTrace c i = (rightMulMat c i).trace := (rfl)

@[simp] theorem rightMulTrace_eq_sum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (c : AlgStruct R n) (i : Fin n) :
    rightMulTrace c i = ∑ r : Fin n, c (r, i, r) := by
  simp [rightMulTrace_def, Matrix.trace, Matrix.diag]

private lemma sum_val_eq {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n)
    {ι : Type*} (s : Finset ι) (f : ι → c.Alg) (k : Fin n) :
    (∑ i ∈ s, f i).val k = ∑ i ∈ s, (f i).val k := by
  have h : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) f s
  rw [h, Finset.sum_apply]

private lemma alg_eq_sum_basisElem {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (x : c.Alg) :
    x = ∑ i : Fin n, x.val i • c.basisElem i := by
  ext k; rw [sum_val_eq]; simp [AlgStruct.basisElem_val, Pi.single_apply]

private lemma autToMat_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) (x : c.Alg) :
    (Matrix.of fun j i ↦ (φ (c.basisElem i)).val j) *ᵥ x.val = (φ x).val := by
  ext j
  conv_rhs => rw [alg_eq_sum_basisElem c x, map_sum]
  rw [sum_val_eq, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.of_apply, map_smul, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul,
    mul_comm]

private def autToGL {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := Matrix.of fun j i ↦ (φ (c.basisElem i)).val j
  inv := Matrix.of fun j i ↦ (φ.symm (c.basisElem i)).val j
  val_inv := by
    ext j i; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (autToMat_mulVec c φ (φ.symm (c.basisElem i))) j
    rw [φ.apply_symm_apply, AlgStruct.basisElem_val, Pi.single_apply] at h
    simpa [Matrix.mulVec, dotProduct, eq_comm] using h
  inv_val := by
    ext j i; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (autToMat_mulVec c φ.symm (φ (c.basisElem i))) j
    rw [φ.symm_apply_apply, AlgStruct.basisElem_val, Pi.single_apply] at h
    simpa [Matrix.mulVec, dotProduct, eq_comm] using h

private lemma autToGL_spec {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) (i : Fin n) :
    (autToGL c φ).val * leftMulMat c i =
      ∑ j : Fin n, (autToGL c φ).val j i • (leftMulMat c j * (autToGL c φ).val) := by
  ext k m
  have hmul : (φ (c.basisElem i * c.basisElem m)).val k =
      (φ (c.basisElem i) * φ (c.basisElem m)).val k := by rw [map_mul]
  have hlhs : (φ (c.basisElem i * c.basisElem m)).val k =
      ((autToGL c φ).val * leftMulMat c i) k m := by
    rw [AlgStruct.basisElem_mul_basisElem, map_sum, sum_val_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_smul, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul,
      leftMulMat_apply, autToGL, Matrix.of_apply, mul_comm]
  have hrhs : (φ (c.basisElem i) * φ (c.basisElem m)).val k =
      (∑ j : Fin n, (autToGL c φ).val j i • (leftMulMat c j * (autToGL c φ).val)) k m := by
    rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      leftMulMat_apply, autToGL, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [← hlhs, ← hrhs, hmul]

private def glToAut {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n)
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hg : ∀ i : Fin n, g.val * leftMulMat c i =
      ∑ j : Fin n, g.val j i • (leftMulMat c j * g.val)) :
    c.Alg ≃ₙₐ[R] c.Alg where
  toFun x := LinearMap.toBilinAlg c.toBilinMap (g.val *ᵥ x.val)
  invFun y := LinearMap.toBilinAlg c.toBilinMap (g⁻¹.val *ᵥ y.val)
  left_inv x := by
    ext k; simp only [LinearMap.toBilinAlg_val, Matrix.mulVec_mulVec]
    rw [show (g⁻¹).val * g.val = 1 from g.inv_mul, Matrix.one_mulVec]
  right_inv y := by
    ext k; simp only [LinearMap.toBilinAlg_val, Matrix.mulVec_mulVec]
    rw [show g.val * (g⁻¹).val = 1 from g.mul_inv, Matrix.one_mulVec]
  map_add' x y := by ext k; simp [Matrix.mulVec_add]
  map_smul' r x := by ext k; simp [Matrix.mulVec_smul]
  map_mul' x y := by
    ext k
    simp only [LinearMap.BilinAlg.mul_val, LinearMap.toBilinAlg_val, AlgStruct.toBilinMap_apply]
    calc
      (g.val *ᵥ fun r ↦ ∑ i, ∑ m, x.val i * y.val m * c (i, m, r)) k
        = ∑ i, ∑ m, x.val i * y.val m * (g.val * leftMulMat c i) k m := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, leftMulMat_apply]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ i, ∑ m, x.val i * y.val m * (∑ j, g.val j i • (leftMulMat c j * g.val)) k m := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; rw [hg i]
      _ = ∑ j, ∑ s, (g.val *ᵥ x.val) j * (g.val *ᵥ y.val) s * c (j, s, k) := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            leftMulMat_apply, Matrix.mulVec, dotProduct]
          conv_lhs => simp only [Finset.mul_sum]; arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          conv_rhs =>
            simp only [Finset.sum_mul]
            simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Equivalence between `R`-algebra automorphisms of `c.Alg` and invertible matrices `g`
satisfying the structure-constant intertwining identity `g * A_i = ∑ j, g_{ji} • (A_j * g)`. -/
def autMatrixEquiv {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    (c.Alg ≃ₙₐ[R] c.Alg) ≃
      {g : Matrix.GeneralLinearGroup (Fin n) R //
        ∀ i : Fin n, g.val * leftMulMat c i =
          ∑ j : Fin n, g.val j i • (leftMulMat c j * g.val)} where
  toFun φ := ⟨autToGL c φ, autToGL_spec c φ⟩
  invFun g := glToAut c g.1 g.2
  left_inv φ := NonUnitalAlgEquiv.ext fun x ↦ LinearMap.BilinAlg.ext (autToMat_mulVec c φ x)
  right_inv g := by
    apply Subtype.ext; apply Units.ext; ext j i
    change (g.1.val *ᵥ (c.basisElem i).val) j = g.1.val j i
    rw [AlgStruct.basisElem_val, Matrix.mulVec, dotProduct]
    simp [Pi.single_apply]

@[simp] theorem autMatrixEquiv_apply {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) :
    (autMatrixEquiv c φ).1.val = Matrix.of fun j i ↦ (φ (c.basisElem i)).val j := (rfl)

@[simp] theorem autMatrixEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n)
    (g : {g : Matrix.GeneralLinearGroup (Fin n) R //
      ∀ i : Fin n, g.val * leftMulMat c i = ∑ j : Fin n, g.val j i • (leftMulMat c j * g.val)})
    (x : c.Alg) :
    (autMatrixEquiv c).symm g x = LinearMap.toBilinAlg c.toBilinMap (g.1.val *ᵥ x.val) := (rfl)

/-- The identity automorphism corresponds to the identity matrix under `autMatrixEquiv`. -/
theorem autMatrixEquiv_one {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    (autMatrixEquiv c (1 : c.Alg ≃ₙₐ[R] c.Alg)).1 = 1 := by
  apply Units.ext; ext j i
  simp [NonUnitalAlgEquiv.one_apply, AlgStruct.basisElem_val, Pi.single_apply, Matrix.one_apply]

/-- Multiplying the coordinate vector of `x : c.Alg` by the matrix of `φ` yields `(φ x).val`. -/
theorem autMatrixEquiv_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) (x : c.Alg) :
    (autMatrixEquiv c φ).1.val *ᵥ x.val = (φ x).val :=
  autToMat_mulVec c φ x

private lemma eq_one_of_autMatrixEquiv_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {c : AlgStruct R n} {φ : c.Alg ≃ₙₐ[R] c.Alg} (h : (autMatrixEquiv c φ).1 = 1) :
    φ = 1 :=
  (autMatrixEquiv c).injective (Subtype.ext (h.trans (autMatrixEquiv_one c).symm))

/-- An algebra `c.Alg` has only trivial automorphisms iff every `g ∈ GL_n(R)` intertwining the
left-multiplication matrices `leftMulMat c i` equals `1`. -/
theorem hasTrivAut_iff_forall_matrix_eq_one {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) :
    HasTrivAut R c.Alg ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin n) R,
        (∀ i : Fin n, g.val * leftMulMat c i =
          ∑ j : Fin n, g.val j i • (leftMulMat c j * g.val)) → g = 1 := by
  rw [hasTrivAut_iff]
  refine ⟨fun h g hg ↦ ?_, fun h φ ↦ eq_one_of_autMatrixEquiv_eq_one (h _ (autMatrixEquiv c φ).2)⟩
  have h1 := congrArg (fun ψ ↦ (autMatrixEquiv c ψ).1) (h ((autMatrixEquiv c).symm ⟨g, hg⟩))
  rwa [(autMatrixEquiv c).apply_symm_apply ⟨g, hg⟩, autMatrixEquiv_one] at h1

/-- Every automorphism `φ` of `c.Alg` also satisfies the intertwining identity for right
multiplication matrices `rightMulMat c i`. -/
theorem autMatrixEquiv_rightMulMat {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) (i : Fin n) :
    (autMatrixEquiv c φ).1.val * rightMulMat c i =
      ∑ j : Fin n, (autMatrixEquiv c φ).1.val j i •
        (rightMulMat c j * (autMatrixEquiv c φ).1.val) := by
  ext k m
  have hmul : (φ (c.basisElem m * c.basisElem i)).val k =
      (φ (c.basisElem m) * φ (c.basisElem i)).val k := by rw [map_mul]
  have hlhs : (φ (c.basisElem m * c.basisElem i)).val k =
      ((autMatrixEquiv c φ).1.val * rightMulMat c i) k m := by
    rw [AlgStruct.basisElem_mul_basisElem, map_sum, sum_val_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, rightMulMat_apply,
      autMatrixEquiv_apply, Matrix.of_apply, mul_comm]
  have hrhs : (φ (c.basisElem m) * φ (c.basisElem i)).val k =
      (∑ j : Fin n, (autMatrixEquiv c φ).1.val j i •
        (rightMulMat c j * (autMatrixEquiv c φ).1.val)) k m := by
    rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      rightMulMat_apply, autMatrixEquiv_apply, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [← hlhs, ← hrhs, hmul]

private lemma trace_transpose_mulVec_of_intertwine {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (B : Fin n → Matrix (Fin n) (Fin n) R)
    (hB : ∀ i : Fin n, g.val * B i = ∑ j : Fin n, g.val j i • (B j * g.val)) :
    g.valᵀ *ᵥ (fun i ↦ (B i).trace) = fun i ↦ (B i).trace := by
  ext i
  have hid := congrArg (fun M ↦ ((g⁻¹).val * M).trace) (hB i)
  have hlhs : ((g⁻¹).val * (g.val * B i)).trace = (B i).trace := by
    rw [← Matrix.mul_assoc]; have h1 : (g⁻¹).val * g.val = 1 := g.inv_mul; rw [h1, Matrix.one_mul]
  have hrhs : ((g⁻¹).val * ∑ j : Fin n, g.val j i • (B j * g.val)).trace =
      (g.valᵀ *ᵥ fun j ↦ (B j).trace) i := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have h1 : g.val * (g⁻¹).val = 1 := g.mul_inv; rw [h1, Matrix.one_mul]
  rw [← hlhs, ← hrhs]
  exact hid.symm

/-- The transpose of any automorphism matrix fixes `leftMulTrace c`. -/
theorem leftMulTrace_transpose_mulVec_of_aut {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) :
    (autMatrixEquiv c φ).1.valᵀ *ᵥ leftMulTrace c = leftMulTrace c := by
  have htr : leftMulTrace c = fun i ↦ (leftMulMat c i).trace :=
    funext fun i ↦ leftMulTrace_def c i
  rw [htr]
  exact trace_transpose_mulVec_of_intertwine (autMatrixEquiv c φ).1 (leftMulMat c)
    (autMatrixEquiv c φ).2

/-- The transpose of any automorphism matrix fixes `rightMulTrace c`. -/
theorem rightMulTrace_transpose_mulVec_of_aut {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (φ : c.Alg ≃ₙₐ[R] c.Alg) :
    (autMatrixEquiv c φ).1.valᵀ *ᵥ rightMulTrace c = rightMulTrace c := by
  have htr : rightMulTrace c = fun i ↦ (rightMulMat c i).trace :=
    funext fun i ↦ rightMulTrace_def c i
  rw [htr]
  exact trace_transpose_mulVec_of_intertwine (autMatrixEquiv c φ).1 (rightMulMat c)
    (autMatrixEquiv_rightMulMat c φ)

end MatrixCriterion

/-! ### 2. Inductive Extension and Two-Dimensional Anchor -/

section InductiveConstruction

private lemma rank_eq_card_ker_eq_bot {K : Type*} [Field K] {α : Type*} {m : ℕ}
    (M : Matrix α (Fin m) K) (hrank : M.rank = m) (v : Fin m → K) (hv : M *ᵥ v = 0) :
    v = 0 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = m at hdim
  have hker0 : Module.finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
  have hker : LinearMap.ker M.mulVecLin = ⊥ := (Submodule.finrank_eq_zero).mp hker0
  have hvmem : v ∈ LinearMap.ker M.mulVecLin := by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rwa [hker, Submodule.mem_bot] at hvmem

private lemma ker_eq_bot_imp_rank {K : Type*} [Field K] {α : Type*} {m : ℕ}
    (M : Matrix α (Fin m) K) (hker : ∀ v : Fin m → K, M *ᵥ v = 0 → v = 0) :
    M.rank = m := by
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = m at hdim
  have hbot : LinearMap.ker M.mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun v hv ↦
      hker v (by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv)
  rwa [hbot, finrank_bot, add_zero] at hdim

private lemma leftMulTrace_extend_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) :
    leftMulTrace (extendStructMatrix c' A₁ colVec) 0 = A₁.trace := by
  simp [leftMulTrace_eq_sum, Matrix.trace, Matrix.diag]

private lemma leftMulTrace_extend_succ {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i' : Fin m) :
    leftMulTrace (extendStructMatrix c' A₁ colVec) i'.succ = 0 := by
  rw [leftMulTrace_eq_sum, Fin.sum_univ_succ, extendStructMatrix_succ_zero_zero]
  simp [leftMulTrace_eq_sum]

private lemma gl1_eq_one {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 1) R)
    (h00 : g.val 0 0 = 1) : g = 1 := by
  apply Units.ext; ext i j
  fin_cases i; fin_cases j; simp [h00]

/-- If `c'` has only trivial automorphisms, `tr(A₁) ≠ 0`, and `blockColTraceShift c'` has full
column rank `m`, then the `(m + 1)`-dimensional extension `extendStructMatrix c' A₁ colVec`
also has only trivial automorphisms. -/
theorem thm_4_1 {K : Type*} [Field K] {m : ℕ}
    {c' : AlgStruct K m} {A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (colVec : Fin m → Fin m → K) (hc' : HasTrivAut K c'.Alg) (hA₁ : A₁.trace ≠ 0)
    (hrank : (blockColTraceShift c').rank = m) :
    HasTrivAut K (extendStructMatrix c' A₁ colVec).Alg := by
  let c := extendStructMatrix c' A₁ colVec
  rw [hasTrivAut_iff]
  intro φ
  let g := (autMatrixEquiv c φ).1
  have hg := (autMatrixEquiv c φ).2
  have htr := leftMulTrace_transpose_mulVec_of_aut c φ
  have htop0 : g.val 0 0 = 1 := by
    have h0 := congrFun htr 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0
    simp only [Matrix.transpose_apply, c, leftMulTrace_extend_zero, leftMulTrace_extend_succ,
      mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact mul_right_cancel₀ hA₁ (h0.trans (one_mul _).symm)
  have htop_succ : ∀ i' : Fin m, g.val 0 i'.succ = 0 := by
    intro i'
    have hi := congrFun htr i'.succ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
    simp only [Matrix.transpose_apply, c, leftMulTrace_extend_zero, leftMulTrace_extend_succ,
      mul_zero, Finset.sum_const_zero, add_zero] at hi
    exact mul_right_cancel₀ hA₁ (hi.trans (zero_mul _).symm)
  have hinv_top_succ : ∀ k' : Fin m, g⁻¹.val 0 k'.succ = 0 := by
    intro k'
    have h0k := congrFun (congrFun g.mul_inv 0) k'.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero k').symm]
      at h0k
    simpa [htop0, htop_succ] using h0k
  let g' : Matrix.GeneralLinearGroup (Fin m) K :=
    { val := Matrix.of fun i' j' ↦ g.val i'.succ j'.succ
      inv := Matrix.of fun i' j' ↦ g⁻¹.val i'.succ j'.succ
      val_inv := by
        ext i' k'
        have hik := congrFun (congrFun g.mul_inv i'.succ) k'.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hinv_top_succ k', mul_zero, zero_add] at hik
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hik
      inv_val := by
        ext i' k'
        have hik := congrFun (congrFun g.inv_mul i'.succ) k'.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ, htop_succ k', mul_zero, zero_add] at hik
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hik }
  have hg' : ∀ i' : Fin m, g'.val * leftMulMat c' i' =
      ∑ j' : Fin m, g'.val j' i' • (leftMulMat c' j' * g'.val) := by
    intro i'; ext k' s'
    have hks := congrFun (congrFun (hg i'.succ) k'.succ) s'.succ
    have hlhs : (g.val * leftMulMat c i'.succ) k'.succ s'.succ =
        (g'.val * leftMulMat c' i') k' s' := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [c, g', Matrix.mul_apply, Matrix.of_apply, leftMulMat_apply,
        extendStructMatrix_succ_succ_zero, mul_zero, zero_add, extendStructMatrix_succ_succ_succ]
    have hrhs : (∑ j : Fin (m + 1), g.val j i'.succ • (leftMulMat c j * g.val)) k'.succ s'.succ =
        (∑ j' : Fin m, g'.val j' i' • (leftMulMat c' j' * g'.val)) k' s' := by
      rw [Matrix.sum_apply, Matrix.sum_apply, Fin.sum_univ_succ, Matrix.smul_apply, htop_succ i',
        zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_succ, c, g',
        Matrix.of_apply, leftMulMat_apply, extendStructMatrix_succ_succ_succ]
      rw [htop_succ s', mul_zero, zero_add]
    rw [← hlhs, ← hrhs]
    exact hks
  have hg'_one : g' = 1 := (hasTrivAut_iff_forall_matrix_eq_one c').mp hc' g' hg'
  have hg'_val : g'.val = (1 : Matrix (Fin m) (Fin m) K) := congrArg Units.val hg'_one
  have hsub : ∀ i' j' : Fin m, g.val i'.succ j'.succ = if i' = j' then 1 else 0 := fun i' j' ↦ by
    simpa [g', Matrix.one_apply] using congrFun (congrFun hg'_val i') j'
  let g0 : Fin m → K := fun k' ↦ g.val k'.succ 0
  have hg0_ker : blockColTraceShift c' *ᵥ g0 = 0 := by
    ext ⟨i', k'⟩
    have hk0 := congrFun (congrFun (hg i'.succ) k'.succ) 0
    have hlhs : (g.val * leftMulMat c i'.succ) k'.succ 0 =
        -leftMulTrace c' i' * g0 k' + colVec i' k' := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [c, g0, hsub, mul_comm]
    have hrhs : (∑ j : Fin (m + 1), g.val j i'.succ • (leftMulMat c j * g.val)) k'.succ 0 =
        colVec i' k' + ∑ r' : Fin m, c' (i', r', k') * g0 r' := by
      rw [Matrix.sum_apply, Fin.sum_univ_succ, Matrix.smul_apply, htop_succ i', zero_smul,
        zero_add]
      have hterm : ∀ j' : Fin m,
          (g.val j'.succ i'.succ • (leftMulMat c j'.succ * g.val)) k'.succ 0 =
            if j' = i' then colVec i' k' + ∑ r' : Fin m, c' (i', r', k') * g0 r' else 0 := by
        intro j'; rw [Matrix.smul_apply, hsub j' i']
        split_ifs with hj
        · subst hj; rw [one_smul, Matrix.mul_apply, Fin.sum_univ_succ]; simp [c, g0, htop0]
        · rw [zero_smul]
      simp [hterm]
    rw [hlhs, hrhs] at hk0
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : ∑ j : Fin m, blockColTraceShift c' (i', k') j * g0 j =
        (∑ j : Fin m, c' (i', j, k') * g0 j) + leftMulTrace c' i' * g0 k' := by
      simp [blockColTraceShift_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [hsum]
    linear_combination -hk0
  have hg0 : g0 = 0 := rank_eq_card_ker_eq_bot (blockColTraceShift c') hrank g0 hg0_ker
  have hg_one : g = 1 := by
    apply Units.ext; ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa [Matrix.one_apply] using htop0
    · simp [htop_succ j', (Fin.succ_ne_zero j').symm]
    · have hi0 : g.val i'.succ 0 = 0 := congrFun hg0 i'
      simp [Fin.succ_ne_zero i', hi0]
    · simpa [Matrix.one_apply, Fin.succ_inj] using hsub i' j'
  exact eq_one_of_autMatrixEquiv_eq_one hg_one

/-- For every `n ≥ 2`, the inductively constructed sets of algebras with trivial automorphisms and
trivial derivations coincide. -/
theorem trivAutConstrSet_eq_trivDerConstrSet (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    trivAutConstrSet K n = trivDerConstrSet K n := by
  induction n, hn using Nat.le_induction with
  | base => rw [trivAutConstrSet_two, trivDerConstrSet_two]
  | succ m hm ih => rw [trivAutConstrSet_succ hm, trivDerConstrSet_succ hm, ih]

/-- Every algebra in the two-dimensional canonical family `mscPaperA1` over any commutative ring
has only trivial automorphisms. -/
theorem mscPaperA1_hasTrivAut {R : Type*} [CommRing R] (α₁ α₂ α₄ β₁ : R) :
    HasTrivAut R (structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)).Alg := by
  let c := structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)
  have hl0 : leftMulTrace c 0 = 0 := by simp [c, leftMulTrace_eq_sum, Fin.sum_univ_two]
  have hl1 : leftMulTrace c 1 = 1 := by simp [c, leftMulTrace_eq_sum, Fin.sum_univ_two]
  have hr0 : rightMulTrace c 0 = 1 := by simp [c, rightMulTrace_eq_sum, Fin.sum_univ_two]
  have hr1 : rightMulTrace c 1 = 0 := by simp [c, rightMulTrace_eq_sum, Fin.sum_univ_two]
  rw [hasTrivAut_iff]; intro φ
  let g := (autMatrixEquiv c φ).1
  have hl := congrFun (leftMulTrace_transpose_mulVec_of_aut c φ)
  have hr := congrFun (rightMulTrace_transpose_mulVec_of_aut c φ)
  have h10 : g.val 1 0 = 0 := by
    have h := hl 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simpa only [Matrix.transpose_apply, hl0, hl1, mul_zero, mul_one, zero_add] using h
  have h11 : g.val 1 1 = 1 := by
    have h := hl 1; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simpa only [Matrix.transpose_apply, hl0, hl1, mul_zero, mul_one, zero_add] using h
  have h00 : g.val 0 0 = 1 := by
    have h := hr 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simpa only [Matrix.transpose_apply, hr0, hr1, mul_one, mul_zero, add_zero] using h
  have h01 : g.val 0 1 = 0 := by
    have h := hr 1; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    simpa only [Matrix.transpose_apply, hr0, hr1, mul_one, mul_zero, add_zero] using h
  have hg : g = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  exact eq_one_of_autMatrixEquiv_eq_one hg

/-- Every inductively constructed algebra in `trivAutConstrSet K n` (`n ≥ 2`) has only trivial
automorphisms. -/
theorem trivAutConstrSet_subset_trivAutSet (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    trivAutConstrSet K n ⊆ trivAutSet K n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [trivAutConstrSet_two]; rintro c ⟨α₁, α₂, α₄, β₁, rfl⟩
    exact mem_trivAutSet_iff.mpr (mscPaperA1_hasTrivAut α₁ α₂ α₄ β₁)
  | succ m hm ih =>
    rw [trivAutConstrSet_succ hm]; rintro c ⟨c', A₁, colVec, hc', hA₁, hrank, rfl⟩
    exact mem_trivAutSet_iff.mpr (thm_4_1 colVec (mem_trivAutSet_iff.mp (ih hc')) hA₁ hrank)

private lemma rank_blockColTraceShift_mscA1_base {K : Type*} [Field K] :
    (blockColTraceShift (structMatrixToAlgStruct (mscPaperA1 (0 : K) 0 1 1))).rank = 2 := by
  let c := structMatrixToAlgStruct (mscPaperA1 (0 : K) 0 1 1)
  refine ker_eq_bot_imp_rank (blockColTraceShift c) fun v hv ↦ ?_
  have hl0 : leftMulTrace c 0 = 0 := by simp [c, leftMulTrace_eq_sum, Fin.sum_univ_two]
  have hl1 : leftMulTrace c 1 = 1 := by simp [c, leftMulTrace_eq_sum, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 := congrFun hv (0, 1); have h11 := congrFun hv (1, 1)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blockColTraceShift_apply, Pi.zero_apply,
    hl0, hl1, c, structMatrixToAlgStruct_001, structMatrixToAlgStruct_011,
    structMatrixToAlgStruct_101, structMatrixToAlgStruct_111, mscPaperA1_entries,
    h10, ↓reduceIte] at h01 h11
  have hv0 : v 0 = 0 := by linear_combination h01
  have hv1 : v 1 = 0 := by linear_combination h11 - h01
  ext i; fin_cases i <;> assumption

private lemma exists_trivAutConstrSet_full_rank (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ c ∈ trivAutConstrSet K n, (blockColTraceShift c).rank = n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [trivAutConstrSet_two]
    exact ⟨structMatrixToAlgStruct (mscPaperA1 (0 : K) 0 1 1),
      ⟨0, 0, 1, 1, rfl⟩, rank_blockColTraceShift_mscA1_base⟩
  | succ m hm ih =>
    rcases ih with ⟨c', hc', hrank⟩
    let j0 : Fin m := ⟨0, by omega⟩
    have hj0_succ : j0.succ = (1 : Fin (m + 1)) :=
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have h01 : (0 : Fin (m + 1)) ≠ 1 := by
      rw [← hj0_succ]; exact (Fin.succ_ne_zero j0).symm
    let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun k j ↦ if (k = 0 ∧ j = 0) ∨ (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) then 1 else 0
    have hA₁_diag : ∀ k : Fin (m + 1), A₁ k k = if k = 0 then 1 else 0 := fun k ↦ by
      by_cases hk : k = 0 <;> simp [A₁, hk]
    have hA₁_tr : A₁.trace = 1 := by simp [Matrix.trace, hA₁_diag]
    have hA₁_ne : A₁.trace ≠ 0 := by rw [hA₁_tr]; exact one_ne_zero
    let c := extendStructMatrix c' A₁ 0
    refine ⟨c, ?_, ?_⟩
    · rw [trivAutConstrSet_succ hm]; exact ⟨c', A₁, 0, hc', hA₁_ne, hrank, rfl⟩
    · refine ker_eq_bot_imp_rank (blockColTraceShift c) fun v hv ↦ ?_
      have htr0 : leftMulTrace c 0 = 1 := by rw [leftMulTrace_extend_zero, hA₁_tr]
      have hblock0 : ∀ k : Fin (m + 1), (∑ j : Fin (m + 1), A₁ k j * v j) + v k = 0 := fun k ↦ by
        have hkv := congrFun hv (0, k)
        simpa only [Matrix.mulVec, dotProduct, blockColTraceShift_apply, Pi.zero_apply, c,
          extendStructMatrix_zero, htr0, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hkv
      have hA00 : A₁ 0 0 = 1 := by simp [A₁]
      have hA01 : A₁ 0 1 = 1 := by simp [A₁]
      have hA10 : A₁ 1 0 = 1 := by simp [A₁]
      have heq0 : 2 * v 0 + v 1 = 0 := by
        have h0 := hblock0 0
        have hrest : ∑ j' : Fin m, A₁ 0 j'.succ * v j'.succ = v 1 := by
          rw [Finset.sum_eq_single j0]
          · simp [hj0_succ, hA01]
          · intro j' _ hj'
            have hne1 : j'.succ ≠ (1 : Fin (m + 1)) := by
              rw [← hj0_succ]; exact (Fin.succ_injective _).ne hj'
            simp [A₁, hne1, Fin.succ_ne_zero]
          · intro hmem; exact (hmem (Finset.mem_univ j0)).elim
        rw [Fin.sum_univ_succ, hrest, hA00, one_mul] at h0; linear_combination h0
      have heq1 : v 0 + v 1 = 0 := by
        have h1 := hblock0 1
        have hrest : ∑ j' : Fin m, A₁ 1 j'.succ * v j'.succ = 0 :=
          Finset.sum_eq_zero fun j' _ ↦ by simp [A₁, h01.symm, Fin.succ_ne_zero]
        rw [Fin.sum_univ_succ, hrest, hA10, one_mul] at h1; linear_combination h1
      have hv0 : v 0 = 0 := by linear_combination heq0 - heq1
      have hv1 : v 1 = 0 := by linear_combination heq1 - hv0
      ext k
      by_cases hk0 : k = 0
      · subst hk0; exact hv0
      · by_cases hk1 : k = 1
        · subst hk1; exact hv1
        · have hk := hblock0 k
          have hsumk : ∑ j : Fin (m + 1), A₁ k j * v j = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [A₁, hk0, hk1]
          rwa [hsumk, zero_add] at hk

/-- For every field `K` and every `n ≥ 2`, the inductively constructed family
`trivAutConstrSet K n` is nonempty. -/
theorem trivAutConstrSet_nonempty (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (trivAutConstrSet K n).Nonempty :=
  let ⟨c, hc, _⟩ := exists_trivAutConstrSet_full_rank K hn
  ⟨c, hc⟩

end InductiveConstruction

/-! ### 3. Nonemptiness, Diagonal-Idempotent Automorphisms, and Dimension-1 Inclusion -/

section ExistenceAndSharpness

/-- For every field `K` and every dimension `n : ℕ`, there exists an `n`-dimensional `K`-algebra
having only trivial automorphisms. -/
theorem thm_4_2_1 (K : Type*) [Field K] (n : ℕ) : (trivAutSet K n).Nonempty := by
  rcases n with _ | _ | m
  · refine ⟨0, mem_trivAutSet_iff.mpr <| hasTrivAut_iff.mpr fun φ ↦ ?_⟩
    exact NonUnitalAlgEquiv.ext fun x ↦ LinearMap.BilinAlg.ext <| funext fun i ↦ Fin.elim0 i
  · let c : AlgStruct K 1 := fun _ ↦ 1
    refine ⟨c, mem_trivAutSet_iff.mpr <| hasTrivAut_iff.mpr fun φ ↦ ?_⟩
    let g := (autMatrixEquiv c φ).1
    have h := congrFun (leftMulTrace_transpose_mulVec_of_aut c φ) 0
    have hl0 : leftMulTrace c 0 = 1 := by simp [c, leftMulTrace_eq_sum]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h
    have hg00 : g.val 0 0 = 1 := by simpa only [Matrix.transpose_apply, hl0, mul_one] using h
    exact eq_one_of_autMatrixEquiv_eq_one (gl1_eq_one g hg00)
  · obtain ⟨c, hc⟩ := trivAutConstrSet_nonempty K (n := m + 2) (by omega)
    exact ⟨c, trivAutConstrSet_subset_trivAutSet K (by omega) hc⟩

/-- In dimension `n ≥ 2`, any algebra whose standard basis vectors are pairwise orthogonal
idempotents admits a nontrivial automorphism swapping the first two basis vectors. -/
theorem not_hasTrivAut_of_diagIdemp {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (hn : 2 ≤ n) {c : AlgStruct K n}
    (hself : ∀ i : Fin n, c.basisElem i * c.basisElem i = c.basisElem i)
    (hne : ∀ i j : Fin n, i ≠ j → c.basisElem i * c.basisElem j = 0) :
    ¬ HasTrivAut K c.Alg := by
  have hc_val : ∀ i j k : Fin n, c (i, j, k) = if i = j ∧ j = k then 1 else 0 := by
    intro i j k
    have hmul := congrArg (fun x : c.Alg ↦ x.val k) (c.basisElem_mul_basisElem i j)
    rw [sum_val_eq] at hmul
    simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, AlgStruct.basisElem_val,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hmul
    by_cases hij : i = j
    · subst hij; rw [hself i, AlgStruct.basisElem_val, Pi.single_apply] at hmul
      simp [eq_comm, ← hmul]
    · rw [hne i j hij, LinearMap.BilinAlg.zero_val, Pi.zero_apply] at hmul
      simp [hij, ← hmul]
  have hmul_coord : ∀ (x y : c.Alg) (k : Fin n), (x * y).val k = x.val k * y.val k := by
    intro x y k
    rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
    simp only [hc_val, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite_eq']
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let φ : c.Alg ≃ₙₐ[K] c.Alg :=
    { toFun := fun x ↦ LinearMap.toBilinAlg c.toBilinMap (fun k ↦ x.val (σ k))
      invFun := fun x ↦ LinearMap.toBilinAlg c.toBilinMap (fun k ↦ x.val (σ k))
      left_inv := fun x ↦ by ext k; simp [σ]
      right_inv := fun x ↦ by ext k; simp [σ]
      map_add' := fun x y ↦ by ext k; rfl
      map_smul' := fun r x ↦ by ext k; rfl
      map_mul' := fun x y ↦ by ext k; simp only [LinearMap.toBilinAlg_val, hmul_coord] }
  intro htriv
  rw [hasTrivAut_iff] at htriv
  have h1 := congrArg (fun ψ : c.Alg ≃ₙₐ[K] c.Alg ↦ (ψ (c.basisElem i0)).val i1) (htriv φ)
  have hlhs : (φ (c.basisElem i0)).val i1 = 1 := by
    simp [φ, σ, Equiv.swap_apply_right, AlgStruct.basisElem_val, Pi.single_apply]
  have hrhs : ((1 : c.Alg ≃ₙₐ[K] c.Alg) (c.basisElem i0)).val i1 = 0 := by
    simp [NonUnitalAlgEquiv.one_apply, AlgStruct.basisElem_val, hi01.symm]
  rw [hlhs, hrhs] at h1
  exact one_ne_zero h1

/-- In dimension `1`, every algebra with only trivial derivations also has only trivial
automorphisms. -/
theorem trivDerSet_subset_trivAutSet_dim_one (K : Type*) [Field K] :
    trivDerSet K 1 ⊆ trivAutSet K 1 := by
  intro c hc
  rw [mem_trivDerSet_iff, hasTrivDer_iff] at hc
  rw [mem_trivAutSet_iff, hasTrivAut_iff]
  have ha : c (0, 0, 0) ≠ 0 := by
    intro h0
    have hmul0 : ∀ x y : c.Alg, x * y = 0 := by
      intro x y; ext k; fin_cases k
      simp [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, h0]
    have hmem : (LinearMap.id : Module.End K c.Alg) ∈ TauCeti.derivationLieAlgebra K c.Alg := by
      rw [TauCeti.mem_derivationLieAlgebra]; intro x y; simp [hmul0]
    have hD0 := congrArg (fun D : Module.End K c.Alg ↦ (D (c.basisElem 0)).val 0)
      (hc ⟨LinearMap.id, hmem⟩)
    simp [AlgStruct.basisElem_val] at hD0
  intro φ
  let g := (autMatrixEquiv c φ).1
  have htr := leftMulTrace_transpose_mulVec_of_aut c φ
  have hl0 : leftMulTrace c 0 = c (0, 0, 0) := by simp [leftMulTrace_eq_sum]
  have hg00 : g.val 0 0 = 1 := by
    have h := congrFun htr 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h
    simp only [Matrix.transpose_apply, hl0] at h
    exact mul_right_cancel₀ ha (h.trans (one_mul _).symm)
  exact eq_one_of_autMatrixEquiv_eq_one (gl1_eq_one g hg00)

end ExistenceAndSharpness

end Papers.arxiv_2403_15104
