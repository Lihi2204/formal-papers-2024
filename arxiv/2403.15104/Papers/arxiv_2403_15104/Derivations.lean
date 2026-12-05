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
public import PaperLib.Algebra.AlgebraVariety.Basic
public import PaperLib.Algebra.AlgebraVariety.DerivationBound
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trivial Derivations and Zariski Density in `arXiv:2403.15104`

Formalization of Sections 2 and 3 of U. Bekbaev, *"On finite dimensional algebras with only
trivial derivations(automorphisms) and simple algebras"* (`arXiv:2403.15104`).

## Main declarations

- Change of basis and matrix derivation criteria: `mscMatrix`, `mscMatrix_conjAction`,
  `leftMulMat_conjAction`, `conjActionAlgEquiv_symm_basisElem`,
  `mem_derivationLieAlgebra_iff_mscMatrix`, `mem_derivationLieAlgebra_iff_leftMulMat`,
  `mem_derivationLieAlgebra_iff_rightMulMat`, `hasTrivDer_iff_forall_matrix_eq_zero`,
  `hasTrivDer_iff_finrank_eq_zero`, `hasTrivDer_iff_rank_derivationSystemMatrix`.
- Zariski openness and density of trivial-derivation algebras: `diagIdempStruct`,
  `diagIdempStruct_hasTrivDer`, `diagIdempStruct_mem_trivDerSet`, `thm_3_1_nonempty`,
  `thm_3_1_isOpen`, `zariskiClosure_eq_univ_of_isOpen_nonempty`,
  `dense_zariskiTopology_of_isOpen_nonempty`, `thm_3_1_dense`, `thm_3_1_zariskiClosure_eq_univ`.
- Inductive construction of trivial-derivation algebras: `blockColTraceShift_rank_eq_iff`,
  `thm_3_2`, `hasTrivDer_of_traceDet_ne_zero`, `mscPaperA1_hasTrivDer`,
  `trivDerConstrSet_subset_trivDerSet`, `trivDerConstrSet_nonempty`.

## Source correspondence

- `main.tex` (`arXiv:2403.15104`, Sections 2–3, lines 81–155):
  - Section 2 (`\section{Preliminaries}`): basis change `A_f = g A_e (g^{-1})^{\otimes 2}` and
    derivation criteria `D A = A (D \otimes I + I \otimes D)` / `M(A)\,\mathrm{vec}(X) = 0`.
  - Section 3 (`\section{Derivations}`): first theorem (`thm_3_1_nonempty`, `thm_3_1_isOpen`,
    `thm_3_1_dense`) and second theorem with inductive family (`thm_3_2`, `mscPaperA1_hasTrivDer`,
    `trivDerConstrSet_subset_trivDerSet`, `trivDerConstrSet_nonempty`).

## Formalization Notes

None for Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2403_15104

open AlgebraVariety
open scoped Matrix TensorProduct Kronecker

/-! ### 1. Basis Change and Matrix Derivation Criteria (Section 2) -/

section MatrixCriteria

/-- The `n × n²` matrix of structure constants `A_e` of `c : AlgStruct R n`, with
`(k, (i, j))`-entry `c (i, j, k)`. -/
def mscMatrix {R : Type*} {n : ℕ} (c : AlgStruct R n) : Matrix (Fin n) (Fin n × Fin n) R :=
  Matrix.of fun k ij ↦ c (ij.1, ij.2, k)

theorem mscMatrix_def {R : Type*} {n : ℕ} (c : AlgStruct R n) :
    mscMatrix c = Matrix.of fun k ij ↦ c (ij.1, ij.2, k) := (rfl)

@[simp] theorem mscMatrix_apply {R : Type*} {n : ℕ} (c : AlgStruct R n) (k i j : Fin n) :
    mscMatrix c k (i, j) = c (i, j, k) := (rfl)

/-- Under `conjAction g c`, the `n × n²` structure-constants matrix transforms by
`A_f = g * A_e * (g⁻¹ ⊗ₖ g⁻¹)`, matching the basis change `f = e * g⁻¹`. -/
theorem mscMatrix_conjAction {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) :
    mscMatrix (conjAction g c) = g.val * mscMatrix c * ((g⁻¹).val ⊗ₖ (g⁻¹).val) := by
  ext k ⟨i, j⟩
  simp only [mscMatrix_apply, conjAction_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring

/-- Under `conjAction g c`, the left-multiplication matrices transform by
`A'_i = ∑ a, (g⁻¹) a i • (g * A_a * g⁻¹)`. -/
theorem leftMulMat_conjAction {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) (i : Fin n) :
    leftMulMat (conjAction g c) i =
      ∑ a : Fin n, (g⁻¹).val a i • (g.val * leftMulMat c a * (g⁻¹).val) := by
  ext k j
  simp only [leftMulMat_apply, conjAction_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring

/-- Under `conjActionAlgEquiv g c`, the `i`-th basis vector of `(conjAction g c).Alg` corresponds
to `∑ a, (g⁻¹) a i • c.basisElem a`, matching the change of basis `f = e * g⁻¹`. -/
theorem conjActionAlgEquiv_symm_basisElem {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) (i : Fin n) :
    (conjActionAlgEquiv g c).symm ((conjAction g c).basisElem i) =
      ∑ a : Fin n, (g⁻¹).val a i • c.basisElem a := by
  apply (conjActionAlgEquiv g c).injective
  ext k
  change ((conjActionAlgEquiv g c) ((conjActionAlgEquiv g c).symm
      ((conjAction g c).basisElem i))).val k =
    ((conjActionAlgEquiv g c) (∑ a : Fin n, (g⁻¹).val a i • c.basisElem a)).val k
  rw [NonUnitalAlgEquiv.apply_symm_apply, AlgStruct.basisElem_val, conjActionAlgEquiv_val]
  have hsum : (∑ a : Fin n, (g⁻¹).val a i • c.basisElem a).val =
      ∑ a : Fin n, (g⁻¹).val a i • (c.basisElem a).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) _ Finset.univ
  have hvec : (∑ a : Fin n, (g⁻¹).val a i • (c.basisElem a).val) = fun a ↦ (g⁻¹).val a i := by
    ext a
    simp [Pi.single_apply]
  rw [hsum, hvec, Matrix.mulVec, dotProduct]
  have hmul := congrFun (congrFun g.mul_inv k) i
  simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hmul

/-- A flattened matrix `D` lies in `LinearMap.ker (derivationSystemMatrix c).mulVecLin` iff
`D * A_i = A_i * D + ∑ j, D j i • A_j` for every `i : Fin n`. -/
theorem derivationSystemMatrix_mulVec_eq_zero_iff_leftMulMat {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R) :
    (fun pq : Fin n × Fin n ↦ D pq.1 pq.2) ∈
        LinearMap.ker (derivationSystemMatrix c).mulVecLin ↔
      ∀ i : Fin n,
        D * leftMulMat c i = leftMulMat c i * D + ∑ j : Fin n, D j i • leftMulMat c j := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [Prod.forall, Pi.zero_apply, derivationSystemMatrix_mulVec]
  constructor
  · intro h i
    ext k j
    simp only [Matrix.mul_apply, leftMulMat_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    have h0 := h i j k
    rw [sub_sub, sub_eq_zero] at h0
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · intro h i j k
    have hkj := congrFun (congrFun (h i) k) j
    simp only [Matrix.mul_apply, leftMulMat_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] at hkj
    rw [sub_sub, sub_eq_zero, hkj, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- A flattened matrix `D` lies in `LinearMap.ker (derivationSystemMatrix c).mulVecLin` iff
`D * A = A * (D ⊗ₖ 1 + 1 ⊗ₖ D)` for `A = mscMatrix c`. -/
theorem derivationSystemMatrix_mulVec_eq_zero_iff_mscMatrix {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R) :
    (fun pq : Fin n × Fin n ↦ D pq.1 pq.2) ∈
        LinearMap.ker (derivationSystemMatrix c).mulVecLin ↔
      D * mscMatrix c =
        mscMatrix c * (D ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) +
          (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ D) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [Prod.forall, Pi.zero_apply, derivationSystemMatrix_mulVec]
  have hrhs (i j k : Fin n) :
      (mscMatrix c * (D ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) +
          (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ D)) k (i, j) =
        ∑ r : Fin n, D r i * c (r, j, k) + ∑ r : Fin n, D r j * c (i, r, k) := by
    simp only [Matrix.mul_apply, mscMatrix_apply, Matrix.add_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_ite, mul_zero, mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [ite_mul, zero_mul, mul_comm]
  constructor
  · intro h
    ext k ⟨i, j⟩
    rw [hrhs i j k]
    simp only [Matrix.mul_apply, mscMatrix_apply]
    have h0 := h i j k
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  · intro h i j k
    have h0 := congrFun (congrFun h k) (i, j)
    rw [hrhs i j k] at h0
    simp only [Matrix.mul_apply, mscMatrix_apply] at h0
    rw [sub_sub, sub_eq_zero]
    exact h0

/-- A matrix `D` conjugates to a derivation in `TauCeti.derivationLieAlgebra R c.Alg` iff
`D * mscMatrix c = mscMatrix c * (D ⊗ₖ 1 + 1 ⊗ₖ D)`. -/
theorem mem_derivationLieAlgebra_iff_mscMatrix {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R) :
    ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D)) ∈
        TauCeti.derivationLieAlgebra R c.Alg ↔
      D * mscMatrix c =
        mscMatrix c * (D ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) +
          (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ D) :=
  (toLin'_mem_derivationLieAlgebra_iff c D).trans
    (derivationSystemMatrix_mulVec_eq_zero_iff_mscMatrix c D)

/-- A matrix `D` conjugates to a derivation in `TauCeti.derivationLieAlgebra R c.Alg` iff
`D * leftMulMat c i = leftMulMat c i * D + ∑ j, D j i • leftMulMat c j` for every `i`. -/
theorem mem_derivationLieAlgebra_iff_leftMulMat {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R) :
    ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D)) ∈
        TauCeti.derivationLieAlgebra R c.Alg ↔
      ∀ i : Fin n,
        D * leftMulMat c i = leftMulMat c i * D + ∑ j : Fin n, D j i • leftMulMat c j :=
  (toLin'_mem_derivationLieAlgebra_iff c D).trans
    (derivationSystemMatrix_mulVec_eq_zero_iff_leftMulMat c D)

/-- A matrix `D` conjugates to a derivation in `TauCeti.derivationLieAlgebra R c.Alg` iff
`D * rightMulMat c j = rightMulMat c j * D + ∑ i, D i j • rightMulMat c i` for every `j`. -/
theorem mem_derivationLieAlgebra_iff_rightMulMat {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (D : Matrix (Fin n) (Fin n) R) :
    ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D)) ∈
        TauCeti.derivationLieAlgebra R c.Alg ↔
      ∀ j : Fin n,
        D * rightMulMat c j = rightMulMat c j * D + ∑ i : Fin n, D i j • rightMulMat c i := by
  rw [toLin'_mem_derivationLieAlgebra_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [Prod.forall, Pi.zero_apply, derivationSystemMatrix_mulVec]
  constructor
  · intro h j
    ext k i
    simp only [Matrix.mul_apply, rightMulMat_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    have h0 := h i j k
    rw [sub_sub, sub_eq_zero] at h0
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · intro h i j k
    have hki := congrFun (congrFun (h j) k) i
    simp only [Matrix.mul_apply, rightMulMat_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] at hki
    rw [sub_sub, sub_eq_zero, hki]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- `c.Alg` has only trivial derivations iff every `n × n` matrix `D` satisfying
`D * leftMulMat c i = leftMulMat c i * D + ∑ j, D j i • leftMulMat c j` for all `i` is zero. -/
theorem hasTrivDer_iff_forall_matrix_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) :
    HasTrivDer R c.Alg ↔
      ∀ D : Matrix (Fin n) (Fin n) R,
        (∀ i : Fin n,
          D * leftMulMat c i = leftMulMat c i * D + ∑ j : Fin n, D j i • leftMulMat c j) →
        D = 0 := by
  rw [hasTrivDer_iff]
  constructor
  · intro h D hD
    have hmem : ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D)) ∈
        TauCeti.derivationLieAlgebra R c.Alg :=
      (mem_derivationLieAlgebra_iff_leftMulMat c D).mpr hD
    have hzero : ((LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D)) = 0 :=
      h ⟨_, hmem⟩
    exact (Matrix.toLin' (R := R) (n := Fin n) (m := Fin n)).injective
      ((LinearMap.toBilinAlg c.toBilinMap).conj.injective (by simpa using hzero))
  · intro h ⟨f, hf⟩
    let D : Matrix (Fin n) (Fin n) R :=
      LinearMap.toMatrix' ((LinearMap.toBilinAlg c.toBilinMap).conj.symm f)
    have hfEq : (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' D) = f := by
      simp [D]
    have hD : ∀ i : Fin n,
        D * leftMulMat c i = leftMulMat c i * D + ∑ j : Fin n, D j i • leftMulMat c j :=
      (mem_derivationLieAlgebra_iff_leftMulMat c D).mp (hfEq.symm ▸ hf)
    have hD0 : D = 0 := h D hD
    change f = 0
    rw [← hfEq, hD0, map_zero, map_zero]

/-- Over a field `K`, `c.Alg` has only trivial derivations iff its derivation Lie algebra has
dimension zero. -/
theorem hasTrivDer_iff_finrank_eq_zero {K : Type*} [Field K] {n : ℕ} (c : AlgStruct K n) :
    HasTrivDer K c.Alg ↔ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) = 0 := by
  have hfin : Module.Finite K (TauCeti.derivationLieAlgebra K c.Alg) :=
    Module.Finite.equiv (derivationLieAlgebraEquivKer c).symm
  rw [hasTrivDer_iff, Module.finrank_zero_iff]
  constructor
  · intro h
    exact ⟨fun D₁ D₂ ↦ Subtype.ext ((h D₁).trans (h D₂).symm)⟩
  · intro _ D
    exact congrArg Subtype.val (Subsingleton.elim D 0)

/-- Over a field `K`, `c.Alg` has only trivial derivations iff `derivationSystemMatrix c` has full
column rank `n ^ 2`. -/
theorem hasTrivDer_iff_rank_derivationSystemMatrix {K : Type*} [Field K] {n : ℕ}
    (c : AlgStruct K n) :
    HasTrivDer K c.Alg ↔ (derivationSystemMatrix c).rank = n ^ 2 := by
  rw [hasTrivDer_iff_finrank_eq_zero, finrank_derivationLieAlgebra_eq_sub_rank]
  have hle : (derivationSystemMatrix c).rank ≤ n ^ 2 := by
    have h := (derivationSystemMatrix c).rank_le_card_width
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using h
  omega

end MatrixCriteria

/-! ### 2. Openness and Zariski Density of Trivial-Derivation Algebras -/

section OpenAndDense

/-- The `n`-dimensional commutative associative algebra with orthonormal idempotent basis
`e_i * e_i = e_i` and `e_i * e_j = 0` for `i ≠ j`. -/
def diagIdempStruct (R : Type*) [CommRing R] (n : ℕ) : AlgStruct R n :=
  fun ⟨i, j, k⟩ ↦ if i = j ∧ j = k then 1 else 0

theorem diagIdempStruct_def (R : Type*) [CommRing R] (n : ℕ) :
    diagIdempStruct R n = fun ⟨i, j, k⟩ ↦ if i = j ∧ j = k then 1 else 0 := (rfl)

@[simp] theorem diagIdempStruct_apply (R : Type*) [CommRing R] (n : ℕ) (i j k : Fin n) :
    diagIdempStruct R n (i, j, k) = if i = j ∧ j = k then 1 else 0 := (rfl)

/-- Multiplication in `(diagIdempStruct R n).Alg` acts coordinatewise. -/
theorem diagIdempStruct_mul_val {R : Type*} [CommRing R] {n : ℕ}
    (x y : (diagIdempStruct R n).Alg) (k : Fin n) :
    (x * y).val k = x.val k * y.val k := by
  simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, diagIdempStruct_apply,
    mul_ite, mul_one, mul_zero]
  have hinner (i : Fin n) :
      (∑ j : Fin n, if i = j ∧ j = k then x.val i * y.val j else 0) =
        if i = k then x.val i * y.val k else 0 := by
    by_cases hik : i = k
    · subst hik
      have hsub (j : Fin n) :
          (if i = j ∧ j = i then x.val i * y.val j else 0) =
            if j = i then x.val i * y.val i else 0 := by
        by_cases hj : j = i <;> simp [hj]
      simp [hsub]
    · simp only [hik, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [ite_eq_right_iff, and_imp]
      intro h1 h2; exact absurd (h1.trans h2) hik
  simp [hinner]

@[simp] theorem diagIdempStruct_basisElem_mul_self (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    (diagIdempStruct R n).basisElem i * (diagIdempStruct R n).basisElem i =
      (diagIdempStruct R n).basisElem i := by
  ext k
  rw [diagIdempStruct_mul_val, AlgStruct.basisElem_val, Pi.single_apply]
  split_ifs <;> simp

@[simp] theorem diagIdempStruct_basisElem_mul_of_ne (R : Type*) [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) :
    (diagIdempStruct R n).basisElem i * (diagIdempStruct R n).basisElem j = 0 := by
  ext k
  rw [diagIdempStruct_mul_val, AlgStruct.basisElem_val, AlgStruct.basisElem_val,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hij
  · simp
  · simp
  · simp

/-- Over any commutative ring `R`, `diagIdempStruct R n` has only trivial derivations. -/
theorem diagIdempStruct_hasTrivDer (R : Type*) [CommRing R] (n : ℕ) :
    HasTrivDer R (diagIdempStruct R n).Alg := by
  rw [hasTrivDer_iff]
  intro D
  ext x k
  have hbasis (i : Fin n) :
      (D : Module.End R (diagIdempStruct R n).Alg) ((diagIdempStruct R n).basisElem i) = 0 := by
    have hleib := TauCeti.derivationLieAlgebra.leibniz D
      ((diagIdempStruct R n).basisElem i) ((diagIdempStruct R n).basisElem i)
    rw [diagIdempStruct_basisElem_mul_self] at hleib
    ext j
    rw [LinearMap.BilinAlg.zero_val, Pi.zero_apply]
    have hj := congrArg (fun u : (diagIdempStruct R n).Alg ↦ u.val j) hleib
    simp only [LinearMap.BilinAlg.add_val, Pi.add_apply, diagIdempStruct_mul_val,
      AlgStruct.basisElem_val, Pi.single_apply] at hj
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one] at hj
      linear_combination -hj
    · simp only [Ne.symm hij, ↓reduceIte, mul_zero, zero_mul, add_zero] at hj
      exact hj
  have hx : x = ∑ i : Fin n, x.val i • (diagIdempStruct R n).basisElem i := by
    ext j
    have hsum : (∑ i : Fin n, x.val i • (diagIdempStruct R n).basisElem i).val =
        ∑ i : Fin n, x.val i • ((diagIdempStruct R n).basisElem i).val :=
      map_sum (LinearMap.ofBilinAlg (diagIdempStruct R n).toBilinMap) _ Finset.univ
    rw [hsum]
    simp [Pi.single_apply]
  rw [hx, map_sum]
  simp only [map_smul, hbasis, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

/-- Over any field `K` and for every `n : ℕ`, `diagIdempStruct K n` lies in `trivDerSet K n`. -/
theorem diagIdempStruct_mem_trivDerSet (K : Type*) [Field K] (n : ℕ) :
    diagIdempStruct K n ∈ trivDerSet K n := by
  rw [mem_trivDerSet_iff]
  exact diagIdempStruct_hasTrivDer K n

/-- Over any field `K` and for every `n : ℕ`, `trivDerSet K n` is nonempty. -/
theorem thm_3_1_nonempty (K : Type*) [Field K] (n : ℕ) : (trivDerSet K n).Nonempty :=
  ⟨diagIdempStruct K n, diagIdempStruct_mem_trivDerSet K n⟩

/-- Over any field `K` and for every `n : ℕ`, `trivDerSet K n` is Zariski-open in
`AlgStruct K n`. -/
theorem thm_3_1_isOpen (K : Type*) [Field K] (n : ℕ) :
    @IsOpen _ (zariskiTopology K n) (trivDerSet K n) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  have heq : trivDerSet K n =
      {c : AlgStruct K n | 1 ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg)}ᶜ := by
    ext c
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Nat.lt_one_iff,
      mem_trivDerSet_iff, hasTrivDer_iff_finrank_eq_zero]
  rw [heq, isOpen_compl_iff, isClosed_zariskiTopology_iff]
  exact isZariskiClosed_finrank_derivationLieAlgebra_ge (K := K) (n := n) 1

/-- Over any infinite field `K`, every nonempty Zariski-open subset of `AlgStruct K n` has
`MvPolynomial.zariskiClosure` equal to `Set.univ`. -/
theorem zariskiClosure_eq_univ_of_isOpen_nonempty {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {U : Set (AlgStruct K n)} (hopen : @IsOpen _ (zariskiTopology K n) U)
    (hne : U.Nonempty) :
    MvPolynomial.zariskiClosure K U = Set.univ := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  have hcl : IsZariskiClosed Uᶜ := isClosed_zariskiTopology_iff.mp hopen.isClosed_compl
  rcases isZariskiClosed_iff_exists_ideal.mp hcl with ⟨I, hI⟩
  rcases hne with ⟨c₀, hc₀⟩
  have hc₀_not : c₀ ∉ MvPolynomial.zeroLocus K I := by
    rw [hI]
    exact Set.notMem_compl_iff.mpr hc₀
  rw [MvPolynomial.mem_zeroLocus_iff] at hc₀_not
  push Not at hc₀_not
  rcases hc₀_not with ⟨p, hpI, hp0⟩
  have hp_ne : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hvan : MvPolynomial.vanishingIdeal K U = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Ideal.mem_bot]
    have hpq : p * q ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (AlgStruct K n)) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro c _
      rw [map_mul]
      by_cases hc : c ∈ U
      · rw [MvPolynomial.mem_vanishingIdeal_iff.mp hq c hc, mul_zero]
      · have hcp : MvPolynomial.aeval c p = 0 := by
          have hc' : c ∈ MvPolynomial.zeroLocus K I := hI ▸ hc
          exact MvPolynomial.mem_zeroLocus_iff.mp hc' p hpI
        rw [hcp, zero_mul]
    have hbot : MvPolynomial.vanishingIdeal K (Set.univ : Set (AlgStruct K n)) = ⊥ := by
      have hpi : (Set.univ.pi fun _ : Fin n × Fin n × Fin n ↦ (Set.univ : Set K)) = Set.univ := by
        ext x; simp
      rw [← hpi]
      exact MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ)
    rw [hbot, Ideal.mem_bot, mul_eq_zero] at hpq
    exact hpq.resolve_left hp_ne
  rw [MvPolynomial.zariskiClosure_apply, hvan, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- Over any infinite field `K`, every nonempty Zariski-open subset of `AlgStruct K n` is dense
in `zariskiTopology K n`. -/
theorem dense_zariskiTopology_of_isOpen_nonempty {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {U : Set (AlgStruct K n)} (hopen : @IsOpen _ (zariskiTopology K n) U)
    (hne : U.Nonempty) :
    @Dense _ (zariskiTopology K n) U := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rw [dense_iff_closure_eq, closure_zariskiTopology_eq]
  exact zariskiClosure_eq_univ_of_isOpen_nonempty hopen hne

/-- Over any algebraically closed field `K` and every `n : ℕ`, `trivDerSet K n` is Zariski-dense
in `AlgStruct K n`. -/
theorem thm_3_1_dense (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) :
    @Dense _ (zariskiTopology K n) (trivDerSet K n) :=
  dense_zariskiTopology_of_isOpen_nonempty (thm_3_1_isOpen K n) (thm_3_1_nonempty K n)

/-- Over any algebraically closed field `K` and every `n : ℕ`, `MvPolynomial.zariskiClosure`
of `trivDerSet K n` equals `Set.univ`. -/
theorem thm_3_1_zariskiClosure_eq_univ (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) :
    MvPolynomial.zariskiClosure K (trivDerSet K n) = Set.univ :=
  zariskiClosure_eq_univ_of_isOpen_nonempty (thm_3_1_isOpen K n) (thm_3_1_nonempty K n)

end OpenAndDense

/-! ### 3. Inductive Construction of Trivial-Derivation Algebras (Section 3) -/

section InductiveConstruction

/-- `blockColTraceShift c'` has full column rank `m` iff the matrices
`leftMulMat c' i + leftMulTrace c' i • 1` have trivial common kernel. -/
theorem blockColTraceShift_rank_eq_iff {K : Type*} [Field K] {m : ℕ} (c' : AlgStruct K m) :
    (blockColTraceShift c').rank = m ↔
      ∀ v : Fin m → K,
        (∀ i : Fin m, (leftMulMat c' i + leftMulTrace c' i • 1) *ᵥ v = 0) → v = 0 := by
  have hrank := Matrix.rank_eq_card_iff_mulVec_injective (blockColTraceShift c')
  rw [Fintype.card_fin] at hrank
  rw [hrank]
  change Function.Injective (blockColTraceShift c').mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine forall_congr' fun v ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hmul : blockColTraceShift c' *ᵥ v = 0 ↔
      ∀ i : Fin m, (leftMulMat c' i + leftMulTrace c' i • 1) *ᵥ v = 0 := by
    simp only [funext_iff, Prod.forall, Matrix.mulVec, dotProduct, blockColTraceShift_apply,
      Pi.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      leftMulMat_apply, mul_ite, mul_one, mul_zero]
  rw [hmul]

private lemma leftMulTrace_extendStructMatrix_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) :
    leftMulTrace (extendStructMatrix c' A₁ colVec) 0 = A₁.trace := by
  simp [leftMulTrace_eq_sum, Matrix.trace]

private lemma leftMulTrace_extendStructMatrix_succ {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i' : Fin m) :
    leftMulTrace (extendStructMatrix c' A₁ colVec) i'.succ = 0 := by
  simp [leftMulTrace_eq_sum, Fin.sum_univ_succ]

/-- Inductive extension step: if `c' : AlgStruct K m` has only trivial derivations,
`blockColTraceShift c'` has full column rank `m`, and `A₁.trace ≠ 0`, then
`extendStructMatrix c' A₁ colVec` has only trivial derivations. -/
theorem thm_3_2 {K : Type*} [Field K] {m : ℕ} {c' : AlgStruct K m}
    {A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {colVec : Fin m → Fin m → K}
    (hc' : HasTrivDer K c'.Alg) (hA₁ : A₁.trace ≠ 0)
    (hrank : (blockColTraceShift c').rank = m) :
    HasTrivDer K (extendStructMatrix c' A₁ colVec).Alg := by
  rw [hasTrivDer_iff_forall_matrix_eq_zero]
  set c := extendStructMatrix c' A₁ colVec
  intro D hD
  have htrace_eq (i : Fin (m + 1)) :
      ∑ j : Fin (m + 1), D j i * leftMulTrace c j = 0 := by
    have htr := congrArg Matrix.trace (hD i)
    rw [Matrix.trace_mul_comm, Matrix.trace_add, Matrix.trace_sum] at htr
    simp only [Matrix.trace_smul, smul_eq_mul, ← leftMulTrace_def] at htr
    exact (add_left_cancel ((add_zero _).trans htr)).symm
  have hrow0 (i : Fin (m + 1)) : D 0 i = 0 := by
    have htr := htrace_eq i
    rw [Fin.sum_univ_succ] at htr
    simp only [c, leftMulTrace_extendStructMatrix_zero, leftMulTrace_extendStructMatrix_succ,
      mul_zero, Finset.sum_const_zero, add_zero] at htr
    exact (mul_eq_zero.mp htr).resolve_right hA₁
  let D' : Matrix (Fin m) (Fin m) K := Matrix.of fun p q ↦ D p.succ q.succ
  have hD' : ∀ i' : Fin m, D' * leftMulMat c' i' =
      leftMulMat c' i' * D' + ∑ j' : Fin m, D' j' i' • leftMulMat c' j' := by
    intro i'
    ext k' j'
    have hkj := congrFun (congrFun (hD i'.succ) k'.succ) j'.succ
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, leftMulMat_apply, Fin.sum_univ_succ, c, extendStructMatrix_succ_zero_succ,
      extendStructMatrix_succ_succ_zero, extendStructMatrix_succ_succ_succ, hrow0, mul_zero,
      zero_mul, zero_add] at hkj ⊢
    exact hkj
  have hD'0 : D' = 0 := (hasTrivDer_iff_forall_matrix_eq_zero c').mp hc' D' hD'
  have hblock0 (p q : Fin m) : D p.succ q.succ = 0 := congrFun (congrFun hD'0 p) q
  let d : Fin m → K := fun p ↦ D p.succ 0
  have hd_ker : ∀ i' : Fin m, (leftMulMat c' i' + leftMulTrace c' i' • 1) *ᵥ d = 0 := by
    intro i'
    ext k'
    have hk0 := congrFun (congrFun (hD i'.succ) k'.succ) 0
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, leftMulMat_apply, Fin.sum_univ_succ, c, extendStructMatrix_succ_zero_zero,
      extendStructMatrix_succ_zero_succ, extendStructMatrix_succ_succ_succ, hrow0, hblock0,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hk0
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, leftMulMat_apply, Pi.zero_apply, d]
    have hdiag : (∑ x : Fin m, (c' (i', x, k') + leftMulTrace c' i' * if k' = x then 1 else 0) *
        D x.succ 0) = (∑ x : Fin m, c' (i', x, k') * D x.succ 0) +
        leftMulTrace c' i' * D k'.succ 0 := by
      simp only [mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag]
    linear_combination -hk0
  have hd0 : d = 0 := (blockColTraceShift_rank_eq_iff c').mp hrank d hd_ker
  ext i j
  cases i using Fin.cases with
  | zero => exact hrow0 j
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact congrFun hd0 i'
    | succ j' => exact hblock0 i' j'

private lemma trace_leftMulMat_mul_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {c : AlgStruct R n} {D : Matrix (Fin n) (Fin n) R}
    (hD : ∀ i : Fin n,
      D * leftMulMat c i = leftMulMat c i * D + ∑ j : Fin n, D j i • leftMulMat c j)
    (i : Fin n) :
    ∑ j : Fin n, D j i * (leftMulMat c j).trace = 0 := by
  have htr := congrArg Matrix.trace (hD i)
  rw [Matrix.trace_mul_comm, Matrix.trace_add, Matrix.trace_sum] at htr
  simp only [Matrix.trace_smul, smul_eq_mul] at htr
  exact (add_left_cancel ((add_zero _).trans htr)).symm

private lemma trace_rightMulMat_mul_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {c : AlgStruct R n} {D : Matrix (Fin n) (Fin n) R}
    (hD : ∀ j : Fin n,
      D * rightMulMat c j = rightMulMat c j * D + ∑ i : Fin n, D i j • rightMulMat c i)
    (j : Fin n) :
    ∑ i : Fin n, D i j * (rightMulMat c i).trace = 0 := by
  have htr := congrArg Matrix.trace (hD j)
  rw [Matrix.trace_mul_comm, Matrix.trace_add, Matrix.trace_sum] at htr
  simp only [Matrix.trace_smul, smul_eq_mul] at htr
  exact (add_left_cancel ((add_zero _).trans htr)).symm

private lemma rightMulMat_trace_structMatrixToAlgStruct_zero {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) :
    (rightMulMat (structMatrixToAlgStruct M) 0).trace = M.rightTrace₁ := by
  simp [Matrix.trace, Fin.sum_univ_two, TwoDimAlgebra.StructMatrix.rightTrace₁_def]

private lemma rightMulMat_trace_structMatrixToAlgStruct_one {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) :
    (rightMulMat (structMatrixToAlgStruct M) 1).trace = M.rightTrace₂ := by
  simp [Matrix.trace, Fin.sum_univ_two, TwoDimAlgebra.StructMatrix.rightTrace₂_def]

/-- Over any field `K` (arbitrary characteristic), every two-dimensional structure-constants
matrix `M` with nonzero trace determinant `M.traceDet ≠ 0` has only trivial derivations. -/
theorem hasTrivDer_of_traceDet_ne_zero {K : Type*} [Field K]
    (M : TwoDimAlgebra.StructMatrix K) (hdet : M.traceDet ≠ 0) :
    HasTrivDer K (structMatrixToAlgStruct M).Alg := by
  rw [hasTrivDer_iff_forall_matrix_eq_zero]
  set c := structMatrixToAlgStruct M
  intro D hD
  have hD_right : ∀ j : Fin 2,
      D * rightMulMat c j = rightMulMat c j * D + ∑ i : Fin 2, D i j • rightMulMat c i :=
    (mem_derivationLieAlgebra_iff_rightMulMat c D).mp
      ((mem_derivationLieAlgebra_iff_leftMulMat c D).mpr hD)
  have hcol (i : Fin 2) : D 0 i = 0 ∧ D 1 i = 0 := by
    have hl := trace_leftMulMat_mul_eq_zero hD i
    have hr := trace_rightMulMat_mul_eq_zero hD_right i
    rw [Fin.sum_univ_two, ← leftMulTrace_def, ← leftMulTrace_def,
      leftMulTrace_structMatrixToAlgStruct_zero, leftMulTrace_structMatrixToAlgStruct_one] at hl
    rw [Fin.sum_univ_two, rightMulMat_trace_structMatrixToAlgStruct_zero,
      rightMulMat_trace_structMatrixToAlgStruct_one] at hr
    have h0 : M.traceDet * D 0 i = 0 := by
      rw [TwoDimAlgebra.StructMatrix.traceDet_def]
      linear_combination M.rightTrace₂ * hl - M.leftTrace₂ * hr
    have h1 : M.traceDet * D 1 i = 0 := by
      rw [TwoDimAlgebra.StructMatrix.traceDet_def]
      linear_combination M.leftTrace₁ * hr - M.rightTrace₁ * hl
    exact ⟨(mul_eq_zero.mp h0).resolve_left hdet, (mul_eq_zero.mp h1).resolve_left hdet⟩
  ext i j
  fin_cases i
  · exact (hcol j).1
  · exact (hcol j).2

/-- Over any field `K` (including characteristics `2` and `3`), the representative
`mscPaperA1 α₁ α₂ α₄ β₁` has only trivial derivations. -/
theorem mscPaperA1_hasTrivDer {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    HasTrivDer K (structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)).Alg := by
  refine hasTrivDer_of_traceDet_ne_zero (mscPaperA1 α₁ α₂ α₄ β₁) ?_
  have hdet : (mscPaperA1 α₁ α₂ α₄ β₁).traceDet = -1 := by
    simp [TwoDimAlgebra.StructMatrix.traceDet_def, TwoDimAlgebra.StructMatrix.leftTrace₁_def,
      TwoDimAlgebra.StructMatrix.leftTrace₂_def, TwoDimAlgebra.StructMatrix.rightTrace₁_def,
      TwoDimAlgebra.StructMatrix.rightTrace₂_def]
  rw [hdet]
  exact neg_ne_zero.mpr one_ne_zero

/-- Every algebra in `trivDerConstrSet K n` (`2 ≤ n`) has only trivial derivations. -/
theorem trivDerConstrSet_subset_trivDerSet {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    trivDerConstrSet K n ⊆ trivDerSet K n := by
  refine Nat.le_induction ?_ ?_ n hn
  · intro c hc
    rw [trivDerConstrSet_two] at hc
    rw [mem_trivDerSet_iff]
    rcases hc with ⟨α₁, α₂, α₄, β₁, rfl⟩
    exact mscPaperA1_hasTrivDer α₁ α₂ α₄ β₁
  · intro m hm ih c hc
    rw [trivDerConstrSet_succ hm] at hc
    rw [mem_trivDerSet_iff]
    rcases hc with ⟨c', A₁, colVec, hc', hA₁, hrank, rfl⟩
    exact thm_3_2 ((mem_trivDerSet_iff).mp (ih hc')) hA₁ hrank

/-- Over any field `K` and for every `n ≥ 2`, the inductively constructed family
`trivDerConstrSet K n` is nonempty. -/
theorem trivDerConstrSet_nonempty {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (trivDerConstrSet K n).Nonempty := by
  suffices h : ∃ c ∈ trivDerConstrSet K n, (blockColTraceShift c).rank = n from
    let ⟨c, hc, _⟩ := h; ⟨c, hc⟩
  refine Nat.le_induction ?_ ?_ n hn
  · let c₂ : AlgStruct K 2 := structMatrixToAlgStruct (mscPaperA1 0 0 1 1)
    refine ⟨c₂, ?_, ?_⟩
    · rw [trivDerConstrSet_two]
      exact ⟨0, 0, 1, 1, rfl⟩
    · rw [blockColTraceShift_rank_eq_iff]
      intro v hv
      have hv0 : v 0 = 0 := by
        have h := congrFun (hv 0) 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, leftMulTrace_eq_sum, c₂] using h
      have hv1 : v 0 + v 1 = 0 := by
        have h := congrFun (hv 1) 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, leftMulTrace_eq_sum, c₂] using h
      have hv1' : v 1 = 0 := by linear_combination hv1 - hv0
      funext i
      fin_cases i
      · exact hv0
      · exact hv1'
  · intro m hm ih
    rcases ih with ⟨c', hc', hrank'⟩
    have h01 : (0 : Fin (m + 1)) ≠ 1 := by
      intro h
      have hval := congrArg Fin.val h
      have hm1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [hm1] at hval
    let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun k j ↦
        if (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) ∨ (k = 1 ∧ j = 1) then 1 else 0
    have htr : A₁.trace = 1 := by
      have hdiag (r : Fin (m + 1)) : A₁ r r = if r = 1 then 1 else 0 := by
        by_cases hr1 : r = 1
        · subst hr1; simp [A₁]
        · simp [A₁, hr1]
      simp [Matrix.trace, hdiag]
    have htr_ne : A₁.trace ≠ 0 := by rw [htr]; exact one_ne_zero
    let c := extendStructMatrix c' A₁ 0
    refine ⟨c, ?_, ?_⟩
    · rw [trivDerConstrSet_succ hm]
      exact ⟨c', A₁, 0, hc', htr_ne, hrank', rfl⟩
    · rw [blockColTraceShift_rank_eq_iff]
      intro v hv
      have hleft0 : leftMulMat c 0 = A₁ := by ext k j; simp [c]
      have htr0 : leftMulTrace c 0 = 1 := by
        rw [leftMulTrace_extendStructMatrix_zero, htr]
      have h0eq : (A₁ + (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K)) *ᵥ v = 0 := by
        have h0 := hv 0
        rwa [hleft0, htr0, one_smul] at h0
      have hrow (k : Fin (m + 1)) : (∑ j : Fin (m + 1), A₁ k j * v j) + v k = 0 := by
        have hk := congrFun h0eq k
        simpa [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
          Matrix.one_apply, ite_mul, one_mul, zero_mul] using hk
      have hr0 : v 1 + v 0 = 0 := by
        have h := hrow 0
        have hsum : (∑ j : Fin (m + 1), A₁ 0 j * v j) = v 1 := by
          have hentry (j : Fin (m + 1)) : A₁ 0 j * v j = if j = 1 then v 1 else 0 := by
            by_cases hj1 : j = 1
            · subst hj1; simp [A₁]
            · simp [A₁, hj1, h01]
          simp [hentry]
        rwa [hsum] at h
      have hr1 : v 0 + v 1 + v 1 = 0 := by
        have h := hrow 1
        have hsum : (∑ j : Fin (m + 1), A₁ 1 j * v j) = v 0 + v 1 := by
          have hentry (j : Fin (m + 1)) :
              A₁ 1 j * v j = (if j = 0 then v 0 else 0) + (if j = 1 then v 1 else 0) := by
            by_cases hj0 : j = 0
            · subst hj0; simp [A₁, h01]
            · by_cases hj1 : j = 1
              · subst hj1; simp [A₁, hj0]
              · simp [A₁, hj0, hj1, h01.symm]
          simp [hentry, Finset.sum_add_distrib]
        rwa [hsum] at h
      have hv1 : v 1 = 0 := by linear_combination hr1 - hr0
      have hv0 : v 0 = 0 := by linear_combination hr0 - hv1
      ext k
      by_cases hk0 : k = 0
      · exact hk0 ▸ hv0
      · by_cases hk1 : k = 1
        · exact hk1 ▸ hv1
        · have h := hrow k
          have hsum : (∑ j : Fin (m + 1), A₁ k j * v j) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [A₁, hk0, hk1]
          simpa [hsum] using h

end InductiveConstruction

end Papers.arxiv_2403_15104
