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

import all Papers.arxiv_2403_15104.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Simple Algebras, Inductive Construction, and `k`-Local Maps for `arXiv:2403.15104`

Matrix-system invariance characterization of simple finite-dimensional algebras, the inductive
simplicity theorem via block-column trace-shift rank augmentation, simplicity characterization of
`mscPaperA1`, existence of rank-augmenting extension vectors, and equality of `k`-local and global
derivations and automorphisms when only trivial global maps exist.

## Main declarations

- **Matrix-system invariance & simplicity**: `IsMatSystemInvariant`,
  `isMatSystemInvariant_def`, `isMatSystemInvariant_iff`, `isMatSystemInvariant_sub_smul_iff`,
  `mulMatSystem`, `isMatSystemInvariant_mulMatSystem_iff`, `isNonZeroMul_alg_iff_ne_zero`,
  `isTwoSidedIdealSubmodule_iff_invariant`, `isTwoSidedIdealSubmodule_iff_left_right_invariant`,
  `isSimple_alg_iff_matrixSystem`.
- **Inductive simple algebras**: `thm_5_1`, `mscPaperA1_isSimple_iff`,
  `isSimple_mscPaperA1_zero_zero_one_one`, `rank_blockColTraceShift_mscPaperA1_zero_zero_one_one`,
  `simpleConstrSet_subset_simpleSet`, `exists_colVec_blockColTraceShiftAug_rank`.
- **Section 6 `k`-local maps**: `localDerEqDer_of_hasTrivDer`, `localAutEqAut_of_hasTrivAut`.

## Source correspondence

- `main.tex` (`arXiv:2403.15104`, Sections 5 and 6, lines 201–249):
  - Lines 204–209: `IsMatSystemInvariant`, `isMatSystemInvariant_sub_smul_iff`,
    `isTwoSidedIdealSubmodule_iff_invariant`, `isSimple_alg_iff_matrixSystem`.
  - Lines 211–226 (Theorem 5.1): `thm_5_1`.
  - Lines 235–241: `mscPaperA1_isSimple_iff`, `simpleConstrSet_subset_simpleSet`,
    `exists_colVec_blockColTraceShiftAug_rank`.
  - Lines 245–249 (`k`-local derivations and automorphisms): `localDerEqDer_of_hasTrivDer`,
    `localAutEqAut_of_hasTrivAut`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15104

open AlgebraVariety
open scoped Matrix

/-! ### 1. Matrix-system invariance criterion for two-sided ideals and simplicity -/

section MatrixSystemInvariance

/-- A submodule `V` of `Fin n → R` is invariant under a matrix family `B` if `B i *ᵥ v ∈ V`
for every index `i` and every `v ∈ V`. -/
def IsMatSystemInvariant {R : Type*} [Semiring R] {ι : Type*} {n : ℕ}
    (B : ι → Matrix (Fin n) (Fin n) R) (V : Submodule R (Fin n → R)) : Prop :=
  ∀ i : ι, ∀ v ∈ V, B i *ᵥ v ∈ V

/-- Unfolding characterization of `IsMatSystemInvariant`. -/
theorem isMatSystemInvariant_def {R : Type*} [Semiring R] {ι : Type*} {n : ℕ}
    (B : ι → Matrix (Fin n) (Fin n) R) (V : Submodule R (Fin n → R)) :
    IsMatSystemInvariant B V = (∀ i : ι, ∀ v ∈ V, B i *ᵥ v ∈ V) := (rfl)

@[simp] theorem isMatSystemInvariant_iff {R : Type*} [Semiring R] {ι : Type*} {n : ℕ}
    (B : ι → Matrix (Fin n) (Fin n) R) (V : Submodule R (Fin n → R)) :
    IsMatSystemInvariant B V ↔ ∀ i : ι, ∀ v ∈ V, B i *ᵥ v ∈ V := Iff.rfl

/-- Shifting a matrix family by scalar multiples of the identity preserves invariance of every
submodule. -/
theorem isMatSystemInvariant_sub_smul_iff {R : Type*} [Ring R] {ι : Type*} {n : ℕ}
    (B : ι → Matrix (Fin n) (Fin n) R) (lam : ι → R) (V : Submodule R (Fin n → R)) :
    IsMatSystemInvariant B V ↔ IsMatSystemInvariant (fun i ↦ B i - lam i • 1) V := by
  simp only [isMatSystemInvariant_iff]
  refine ⟨fun h i v hv ↦ ?_, fun h i v hv ↦ ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact V.sub_mem (h i v hv) (V.smul_mem (lam i) hv)
  · have hsub := h i v hv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
    simpa only [sub_add_cancel] using V.add_mem hsub (V.smul_mem (lam i) hv)

/-- Combined system `(A_1, ..., A_n, A^o_1, ..., A^o_n)` of left and right multiplication
matrices attached to `c : AlgStruct R n`. -/
def mulMatSystem {R : Type*} {n : ℕ} (c : AlgStruct R n) :
    Fin n ⊕ Fin n → Matrix (Fin n) (Fin n) R :=
  Sum.elim (leftMulMat c) (rightMulMat c)

@[simp] theorem mulMatSystem_inl {R : Type*} {n : ℕ} (c : AlgStruct R n) (i : Fin n) :
    mulMatSystem c (Sum.inl i) = leftMulMat c i := (rfl)

@[simp] theorem mulMatSystem_inr {R : Type*} {n : ℕ} (c : AlgStruct R n) (i : Fin n) :
    mulMatSystem c (Sum.inr i) = rightMulMat c i := (rfl)

/-- Invariance under `mulMatSystem c` holds iff invariance holds under both `leftMulMat c` and
`rightMulMat c`. -/
theorem isMatSystemInvariant_mulMatSystem_iff {R : Type*} [Semiring R] {n : ℕ}
    (c : AlgStruct R n) (V : Submodule R (Fin n → R)) :
    IsMatSystemInvariant (mulMatSystem c) V ↔
      IsMatSystemInvariant (leftMulMat c) V ∧ IsMatSystemInvariant (rightMulMat c) V := by
  simp only [isMatSystemInvariant_iff, Sum.forall, mulMatSystem_inl, mulMatSystem_inr]

private lemma algStruct_basisElem_mul_val {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (i : Fin n) (x : c.Alg) :
    (c.basisElem i * x).val = leftMulMat c i *ᵥ x.val := by
  ext k
  rw [LinearMap.BilinAlg.mul_val, AlgStruct.basisElem_val, AlgStruct.toBilinMap_apply,
    Matrix.mulVec, dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [leftMulMat_apply, mul_comm]
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma algStruct_mul_basisElem_val {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (x : c.Alg) (i : Fin n) :
    (x * c.basisElem i).val = rightMulMat c i *ᵥ x.val := by
  ext k
  rw [LinearMap.BilinAlg.mul_val, AlgStruct.basisElem_val, AlgStruct.toBilinMap_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [rightMulMat_apply, mul_comm]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma algStruct_eq_sum_smul_basisElem {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (a : c.Alg) :
    a = ∑ i : Fin n, a.val i • c.basisElem i := by
  ext k
  have hsum : (∑ i : Fin n, a.val i • c.basisElem i).val =
      ∑ i : Fin n, a.val i • (c.basisElem i).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) (fun i ↦ a.val i • c.basisElem i) Finset.univ
  rw [hsum]
  simp [Pi.single_apply]

/-- A structure-constants algebra `c.Alg` has nonzero multiplication iff `c ≠ 0`. -/
theorem isNonZeroMul_alg_iff_ne_zero {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    NonAssocAlgebra.IsNonZeroMul c.Alg ↔ c ≠ 0 := by
  rw [NonAssocAlgebra.isNonZeroMul_iff]
  constructor
  · rintro ⟨x, y, hxy⟩ rfl
    apply hxy
    ext k
    simp [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
  · intro hc
    by_contra hall
    push Not at hall
    apply hc
    funext ⟨i, j, k⟩
    have h0 := congrFun (congrArg LinearMap.BilinAlg.val (hall (c.basisElem i) (c.basisElem j))) k
    rw [LinearMap.BilinAlg.mul_val, AlgStruct.basisElem_val, AlgStruct.basisElem_val,
      AlgStruct.toBilinMap_single_single] at h0
    exact h0

/-- Under the canonical isomorphism `c.Alg ≃ₗ[R] (Fin n → R)`, a submodule `I` of `c.Alg` is a
two-sided ideal submodule iff its image is invariant under both `leftMulMat c` and
`rightMulMat c`. -/
theorem isTwoSidedIdealSubmodule_iff_left_right_invariant {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (I : Submodule R c.Alg) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R I ↔
      IsMatSystemInvariant (leftMulMat c)
          (I.map (LinearMap.ofBilinAlg c.toBilinMap).toLinearMap) ∧
        IsMatSystemInvariant (rightMulMat c)
          (I.map (LinearMap.ofBilinAlg c.toBilinMap).toLinearMap) := by
  let e := LinearMap.ofBilinAlg c.toBilinMap
  have hmem_map {x : c.Alg} : x.val ∈ I.map e.toLinearMap ↔ x ∈ I := by
    change e x ∈ I.map e.toLinearMap ↔ x ∈ I
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyEq⟩ ↦ e.injective hyEq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff,
    NonAssocAlgebra.isLeftIdealSubmodule_iff, NonAssocAlgebra.isRightIdealSubmodule_iff]
  simp only [isMatSystemInvariant_iff]
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨fun i v hv ↦ ?_, fun i v hv ↦ ?_⟩
    · rcases Submodule.mem_map.mp hv with ⟨x, hx, rfl⟩
      change (leftMulMat c i *ᵥ x.val) ∈ I.map e.toLinearMap
      rw [← algStruct_basisElem_mul_val]
      exact hmem_map.mpr (hl (c.basisElem i) x hx)
    · rcases Submodule.mem_map.mp hv with ⟨x, hx, rfl⟩
      change (rightMulMat c i *ᵥ x.val) ∈ I.map e.toLinearMap
      rw [← algStruct_mul_basisElem_val]
      exact hmem_map.mpr (hr x hx (c.basisElem i))
  · rintro ⟨hl, hr⟩
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · rw [algStruct_eq_sum_smul_basisElem c a, Finset.sum_mul]
      refine I.sum_mem fun i _ ↦ ?_
      rw [smul_mul_assoc]
      refine I.smul_mem (a.val i) (hmem_map.mp ?_)
      rw [algStruct_basisElem_mul_val]
      exact hl i x.val (hmem_map.mpr hx)
    · rw [algStruct_eq_sum_smul_basisElem c a, Finset.mul_sum]
      refine I.sum_mem fun i _ ↦ ?_
      rw [mul_smul_comm]
      refine I.smul_mem (a.val i) (hmem_map.mp ?_)
      rw [algStruct_mul_basisElem_val]
      exact hr i x.val (hmem_map.mpr hx)

/-- A submodule `I` of `c.Alg` is a two-sided ideal submodule iff its image in `Fin n → R` is
invariant under `mulMatSystem c`. -/
theorem isTwoSidedIdealSubmodule_iff_invariant {R : Type*} [CommRing R] {n : ℕ}
    (c : AlgStruct R n) (I : Submodule R c.Alg) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R I ↔
      IsMatSystemInvariant (mulMatSystem c)
        (I.map (LinearMap.ofBilinAlg c.toBilinMap).toLinearMap) := by
  rw [isTwoSidedIdealSubmodule_iff_left_right_invariant, isMatSystemInvariant_mulMatSystem_iff]

/-- A structure-constants algebra `c.Alg` is simple iff it has nonzero multiplication and
`⊥` and `⊤` are the only `mulMatSystem c`-invariant submodules of `Fin n → R`. -/
theorem isSimple_alg_iff_matrixSystem {R : Type*} [CommRing R] {n : ℕ} (c : AlgStruct R n) :
    NonAssocAlgebra.IsSimple R c.Alg ↔
      NonAssocAlgebra.IsNonZeroMul c.Alg ∧
        ∀ V : Submodule R (Fin n → R),
          IsMatSystemInvariant (mulMatSystem c) V → V = ⊥ ∨ V = ⊤ := by
  let φ := Submodule.orderIsoMapComap (LinearMap.ofBilinAlg c.toBilinMap)
  rw [NonAssocAlgebra.isSimple_iff]
  refine and_congr_right fun _ ↦ ⟨fun h V hV ↦ ?_, fun h I hI ↦ ?_⟩
  · have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R (φ.symm V) := by
      rw [isTwoSidedIdealSubmodule_iff_invariant]
      change IsMatSystemInvariant (mulMatSystem c) (φ (φ.symm V))
      rwa [φ.apply_symm_apply]
    rcases h (φ.symm V) hI with hbot | htop
    · exact Or.inl (by rw [← φ.apply_symm_apply V, hbot, map_bot])
    · exact Or.inr (by rw [← φ.apply_symm_apply V, htop, map_top])
  · have hV : IsMatSystemInvariant (mulMatSystem c) (φ I) :=
      (isTwoSidedIdealSubmodule_iff_invariant c I).mp hI
    rcases h (φ I) hV with hbot | htop
    · exact Or.inl (by rw [← φ.symm_apply_apply I, hbot, map_bot])
    · exact Or.inr (by rw [← φ.symm_apply_apply I, htop, map_top])

end MatrixSystemInvariance

/-! ### 2. Inductive construction of simple algebras and `mscPaperA1` -/

section InductiveSimple

private lemma extendStructMatrix_leftMulMat_succ_cons_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i : Fin m) (u' : Fin m → R) :
    leftMulMat (extendStructMatrix c' A₁ colVec) i.succ *ᵥ Fin.cons 0 u' =
      Fin.cons 0 (leftMulMat c' i *ᵥ u') := by
  ext k
  cases k using Fin.cases with
  | zero =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ k' =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma extendStructMatrix_rightMulMat_succ_cons_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i : Fin m) (u' : Fin m → R) :
    rightMulMat (extendStructMatrix c' A₁ colVec) i.succ *ᵥ Fin.cons 0 u' =
      Fin.cons 0 (rightMulMat c' i *ᵥ u') := by
  ext k
  cases k using Fin.cases with
  | zero =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ k' =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma extendStructMatrix_leftMulMat_succ_cons_one_sub {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i : Fin m) (v' : Fin m → R) :
    leftMulMat (extendStructMatrix c' A₁ colVec) i.succ *ᵥ Fin.cons 1 v' -
        (-leftMulTrace c' i) • Fin.cons 1 v' =
      Fin.cons 0 (fun k' ↦ colVec i k' + (blockColTraceShift c' *ᵥ v') (i, k')) := by
  ext k
  cases k using Fin.cases with
  | zero =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ k' =>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, leftMulMat_apply,
      extendStructMatrix_succ_zero_succ, extendStructMatrix_succ_succ_succ,
      blockColTraceShift_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

private lemma fin_cons_zero_tail {R : Type*} [Zero R] {m : ℕ} {v : Fin (m + 1) → R}
    (hv : v 0 = 0) :
    Fin.cons (α := fun _ ↦ R) 0 (Fin.tail v) = v := by
  ext k
  cases k using Fin.cases with
  | zero => exact hv.symm
  | succ _ => rfl

private lemma fin_cons_one_tail {R : Type*} [One R] {m : ℕ} {v : Fin (m + 1) → R}
    (hv : v 0 = 1) :
    Fin.cons (α := fun _ ↦ R) 1 (Fin.tail v) = v := by
  ext k
  cases k using Fin.cases with
  | zero => exact hv.symm
  | succ _ => rfl

/-- Inductive construction of simple `(m + 1)`-dimensional algebras from a simple
`m`-dimensional algebra `c'` whose `blockColTraceShift` matrix has rank `m`, a first left
multiplication matrix `A₁` with a nonzero off-diagonal entry in row `0`, and column vectors
`colVec` augmenting `blockColTraceShift c'` to rank `m + 1`. -/
theorem thm_5_1 {K : Type*} [Field K] {m : ℕ}
    {c' : AlgStruct K m} {A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {colVec : Fin m → Fin m → K}
    (hc' : NonAssocAlgebra.IsSimple K c'.Alg)
    (hbl : (blockColTraceShift c').rank = m)
    (hA₁ : ∃ j : Fin m, A₁ 0 j.succ ≠ 0)
    (haug : (blockColTraceShiftAug c' colVec).rank = m + 1) :
    NonAssocAlgebra.IsSimple K (extendStructMatrix c' A₁ colVec).Alg := by
  let c := extendStructMatrix c' A₁ colVec
  rw [isSimple_alg_iff_matrixSystem]
  refine ⟨?_, fun V hV ↦ ?_⟩
  · rw [isNonZeroMul_alg_iff_ne_zero]
    rcases hA₁ with ⟨j, hj⟩
    intro hc0
    have h0 := congrFun hc0 (0, j.succ, 0)
    rw [extendStructMatrix_zero] at h0
    exact hj h0
  · by_cases hzero : ∀ v ∈ V, v 0 = 0
    · left
      let tailLin : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) :=
        { toFun := Fin.tail
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let V' : Submodule K (Fin m → K) := V.map tailLin
      have hV' : IsMatSystemInvariant (mulMatSystem c') V' := by
        rw [isMatSystemInvariant_mulMatSystem_iff]
        have hVlr := (isMatSystemInvariant_mulMatSystem_iff c V).mp hV
        refine ⟨fun i v' hv' ↦ ?_, fun i v' hv' ↦ ?_⟩
        · rcases Submodule.mem_map.mp hv' with ⟨v, hvV, rfl⟩
          have hvcons : Fin.cons (α := fun _ ↦ K) 0 (Fin.tail v) = v :=
            fin_cons_zero_tail (hzero v hvV)
          refine Submodule.mem_map.mpr ⟨leftMulMat c i.succ *ᵥ v, hVlr.1 i.succ v hvV, ?_⟩
          rw [← hvcons, extendStructMatrix_leftMulMat_succ_cons_zero]
          rfl
        · rcases Submodule.mem_map.mp hv' with ⟨v, hvV, rfl⟩
          have hvcons : Fin.cons (α := fun _ ↦ K) 0 (Fin.tail v) = v :=
            fin_cons_zero_tail (hzero v hvV)
          refine Submodule.mem_map.mpr ⟨rightMulMat c i.succ *ᵥ v, hVlr.2 i.succ v hvV, ?_⟩
          rw [← hvcons, extendStructMatrix_rightMulMat_succ_cons_zero]
          rfl
      rcases ((isSimple_alg_iff_matrixSystem c').mp hc').2 V' hV' with hbot | htop
      · rw [Submodule.eq_bot_iff]
        intro v hvV
        have htv : tailLin v ∈ V' := Submodule.mem_map_of_mem hvV
        rw [hbot, Submodule.mem_bot] at htv
        have hvcons : Fin.cons (α := fun _ ↦ K) 0 (Fin.tail v) = v :=
          fin_cons_zero_tail (hzero v hvV)
        rw [← hvcons]
        change Fin.cons (α := fun _ ↦ K) 0 (tailLin v) = 0
        rw [htv]
        ext k
        cases k using Fin.cases <;> rfl
      · exfalso
        rcases hA₁ with ⟨j, hj⟩
        have hmem : (Pi.single j (1 : K) : Fin m → K) ∈ V' := by
          rw [htop]
          exact Submodule.mem_top
        rcases Submodule.mem_map.mp hmem with ⟨v, hvV, htv⟩
        have hvcons : Fin.cons (α := fun _ ↦ K) 0 (Pi.single j (1 : K)) = v := by
          rw [← htv]
          exact fin_cons_zero_tail (hzero v hvV)
        have hVlr := (isMatSystemInvariant_mulMatSystem_iff c V).mp hV
        have hmulV := hVlr.1 0 v hvV
        have h0 := hzero (leftMulMat c 0 *ᵥ v) hmulV
        rw [← hvcons] at h0
        simp only [c, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, leftMulMat_apply,
          extendStructMatrix_zero, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add,
          Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at h0
        exact hj h0
    · push Not at hzero
      rcases hzero with ⟨u, huV, hu0⟩
      let v : Fin (m + 1) → K := (u 0)⁻¹ • u
      have hvV : v ∈ V := V.smul_mem (u 0)⁻¹ huV
      have hv0 : v 0 = 1 := by simp [v, inv_mul_cancel₀ hu0]
      let v' : Fin m → K := Fin.tail v
      have hvcons : Fin.cons (α := fun _ ↦ K) 1 v' = v := fin_cons_one_tail hv0
      let consZeroLin : (Fin m → K) →ₗ[K] (Fin (m + 1) → K) :=
        { toFun := Fin.cons (α := fun _ ↦ K) 0
          map_add' := fun x y ↦ by
            ext k; cases k using Fin.cases <;> simp
          map_smul' := fun r x ↦ by
            ext k; cases k using Fin.cases <;> simp }
      let V₀ : Submodule K (Fin m → K) := V.comap consZeroLin
      have hV₀ : IsMatSystemInvariant (mulMatSystem c') V₀ := by
        rw [isMatSystemInvariant_mulMatSystem_iff]
        have hVlr := (isMatSystemInvariant_mulMatSystem_iff c V).mp hV
        refine ⟨fun i u' hu' ↦ ?_, fun i u' hu' ↦ ?_⟩
        · change Fin.cons (α := fun _ ↦ K) 0 (leftMulMat c' i *ᵥ u') ∈ V
          rw [← extendStructMatrix_leftMulMat_succ_cons_zero c' A₁ colVec i u']
          exact hVlr.1 i.succ (Fin.cons 0 u') hu'
        · change Fin.cons (α := fun _ ↦ K) 0 (rightMulMat c' i *ᵥ u') ∈ V
          rw [← extendStructMatrix_rightMulMat_succ_cons_zero c' A₁ colVec i u']
          exact hVlr.2 i.succ (Fin.cons 0 u') hu'
      rcases ((isSimple_alg_iff_matrixSystem c').mp hc').2 V₀ hV₀ with hbot | htop
      · exfalso
        have hcol_zero : ∀ i k' : Fin m,
            colVec i k' = -((blockColTraceShift c' *ᵥ v') (i, k')) := by
          intro i k'
          have hVlr := (isMatSystemInvariant_mulMatSystem_iff c V).mp hV
          have hwV : leftMulMat c i.succ *ᵥ v - (-leftMulTrace c' i) • v ∈ V :=
            V.sub_mem (hVlr.1 i.succ v hvV) (V.smul_mem (-leftMulTrace c' i) hvV)
          rw [← hvcons, extendStructMatrix_leftMulMat_succ_cons_one_sub] at hwV
          have hwV₀ : (fun k'' ↦ colVec i k'' + (blockColTraceShift c' *ᵥ v') (i, k'')) ∈ V₀ :=
            hwV
          rw [hbot, Submodule.mem_bot] at hwV₀
          have h0 := congrFun hwV₀ k'
          exact eq_neg_of_add_eq_zero_left h0
        have hsub : Submodule.span K (Set.range (blockColTraceShiftAug c' colVec).col) ≤
            Submodule.span K (Set.range (blockColTraceShift c').col) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          cases j using Fin.cases with
          | zero =>
            rw [← Matrix.range_mulVecLin]
            refine ⟨-v', ?_⟩
            ext ⟨i, k'⟩
            simp [Matrix.mulVec_neg, hcol_zero i k']
          | succ j' =>
            refine Submodule.subset_span ⟨j', ?_⟩
            ext ⟨i, k'⟩
            simp
        have hle : (blockColTraceShiftAug c' colVec).rank ≤ (blockColTraceShift c').rank := by
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          exact Submodule.finrank_mono hsub
        omega
      · right
        rw [Submodule.eq_top_iff']
        intro x
        let x' : Fin m → K := Fin.tail x - x 0 • v'
        have hx' : x' ∈ V₀ := by
          rw [htop]
          exact Submodule.mem_top
        have hx'V : Fin.cons (α := fun _ ↦ K) 0 x' ∈ V := hx'
        have hx_eq : x = x 0 • v + Fin.cons (α := fun _ ↦ K) 0 x' := by
          rw [← hvcons]
          ext k
          cases k using Fin.cases with
          | zero => simp
          | succ k' => simp [x']; rfl
        rw [hx_eq]
        exact V.add_mem (V.smul_mem (x 0) hvV) hx'V

/-- `mscPaperA1 α₁ α₂ α₄ β₁` yields a simple two-dimensional algebra iff
`β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂`. -/
theorem mscPaperA1_isSimple_iff {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    NonAssocAlgebra.IsSimple K (structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)).Alg ↔
      β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂ := by
  rw [NonAssocAlgebra.isSimple_congr (structMatrixAlgEquiv (mscPaperA1 α₁ α₂ α₄ β₁)),
    TwoDimAlgebra.StructMatrix.isSimple_alg_iff]
  have hα : (mscPaperA1 α₁ α₂ α₄ β₁).α₂ ≠ (mscPaperA1 α₁ α₂ α₄ β₁).α₃ := by
    simp only [mscPaperA1_entries]
    intro h
    have h01 : (0 : K) = 1 := by linear_combination h
    exact zero_ne_one h01
  constructor
  · rintro (⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, h1 | h2⟩ | ⟨hEq, _⟩)
    · exact absurd hEq hα
    · exact absurd hEq hα
    · left
      simp only [mscPaperA1_entries] at h1
      intro h
      apply h1
      rw [h]
      ring
    · right
      simp only [mscPaperA1_entries] at h2
      intro h
      apply h2
      rw [h]
      ring
    · exact absurd hEq hα
  · intro h
    refine Or.inr (Or.inr (Or.inl ⟨hα, ?_⟩))
    rcases h with h | h
    · left
      simp only [mscPaperA1_entries]
      intro h0
      apply h
      linear_combination -h0
    · right
      simp only [mscPaperA1_entries]
      intro h0
      apply h
      linear_combination h0

/-- Over any field `K`, `mscPaperA1 0 0 1 1` defines a simple two-dimensional algebra. -/
theorem isSimple_mscPaperA1_zero_zero_one_one (K : Type*) [Field K] :
    NonAssocAlgebra.IsSimple K
      (structMatrixToAlgStruct (mscPaperA1 (0 : K) 0 1 1)).Alg := by
  rw [mscPaperA1_isSimple_iff]
  left
  simp

/-- Over any field `K`, `blockColTraceShift` of `mscPaperA1 0 0 1 1` has full column rank `2`. -/
theorem rank_blockColTraceShift_mscPaperA1_zero_zero_one_one (K : Type*) [Field K] :
    (blockColTraceShift (structMatrixToAlgStruct (mscPaperA1 (0 : K) 0 1 1))).rank = 2 := by
  let B := blockColTraceShift (structMatrixToAlgStruct (mscPaperA1 (0 : K) 0 1 1))
  have hli : LinearIndependent K B.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := congrFun hg (0, 1)
    have h11 := congrFun hg (1, 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply,
      Fin.sum_univ_two] at h01 h11
    have hg0 : g 0 = 0 := by
      simpa [B, leftMulTrace_eq_sum, Fin.sum_univ_two] using h01
    have hg1 : g 1 = 0 := by
      have h11' : g 0 * 1 + g 1 * 1 = 0 := by
        simpa [B, leftMulTrace_eq_sum, Fin.sum_univ_two] using h11
      simpa [hg0] using h11'
    intro j
    fin_cases j <;> assumption
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every algebra in `simpleConstrSet K n` is simple. -/
theorem simpleConstrSet_subset_simpleSet (K : Type*) [Field K] (n : ℕ) :
    simpleConstrSet K n ⊆ simpleSet K n := by
  induction n with
  | zero =>
    intro c hc
    exact False.elim hc
  | succ m ih =>
    rcases m with _ | _ | k
    · intro c hc
      exact False.elim hc
    · intro c hc
      rw [simpleConstrSet_two] at hc
      exact mem_simpleSet_iff.mpr hc.1
    · intro c hc
      rw [simpleConstrSet_succ (by omega)] at hc
      rcases hc with ⟨c', A₁, colVec, hc', hA₁, hbl, haug, rfl⟩
      exact mem_simpleSet_iff.mpr (thm_5_1 (mem_simpleSet_iff.mp (ih hc')) hbl hA₁ haug)

/-- When `2 ≤ m` and `blockColTraceShift c'` has full column rank `m`, there exists `colVec`
such that `blockColTraceShiftAug c' colVec` has full column rank `m + 1`. -/
theorem exists_colVec_blockColTraceShiftAug_rank {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (c' : AlgStruct K m) (hbl : (blockColTraceShift c').rank = m) :
    ∃ colVec : Fin m → Fin m → K, (blockColTraceShiftAug c' colVec).rank = m + 1 := by
  let S : Submodule K (Fin m × Fin m → K) :=
    Submodule.span K (Set.range (blockColTraceShift c').col)
  have hS_finrank : Module.finrank K S = m := by
    dsimp only [S]
    rw [← Matrix.rank_eq_finrank_span_cols (blockColTraceShift c'), hbl]
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hcard : Module.finrank K S = m * m := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_fin]
    have hlt : m < m * m := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ < m * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hex : ∃ p : Fin m × Fin m, Pi.single p (1 : K) ∉ S := by
    by_contra hall
    push Not at hall
    apply hS_ne_top
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v = ∑ p : Fin m × Fin m, v p • Pi.single p (1 : K) := by
      ext q
      simp [Pi.single_apply]
    rw [hv]
    exact S.sum_mem fun p _ ↦ S.smul_mem (v p) (hall p)
  rcases hex with ⟨p, hp⟩
  let colVec : Fin m → Fin m → K := fun i k ↦ Pi.single (M := fun _ ↦ K) p 1 (i, k)
  refine ⟨colVec, ?_⟩
  have hcol0 : (blockColTraceShiftAug c' colVec).col 0 = Pi.single p (1 : K) := by
    ext ⟨i, k⟩
    simp [colVec]
  have hcol_succ : ∀ j : Fin m,
      (blockColTraceShiftAug c' colVec).col j.succ = (blockColTraceShift c').col j := by
    intro j
    ext ⟨i, k⟩
    simp
  have hli_base : LinearIndependent K (blockColTraceShift c').col := by
    rw [← Matrix.mulVec_injective_iff]
    change Function.Injective (blockColTraceShift c').mulVecLin
    rw [← LinearMap.ker_eq_bot]
    have hdim := LinearMap.finrank_range_add_finrank_ker (blockColTraceShift c').mulVecLin
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hbl,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hli : LinearIndependent K (blockColTraceShiftAug c' colVec).col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ, hcol0] at hg
    have hg' : g 0 • Pi.single p (1 : K) +
        ∑ j : Fin m, g j.succ • (blockColTraceShift c').col j = 0 := by
      simpa only [hcol_succ] using hg
    have hg0 : g 0 = 0 := by
      by_contra hne
      have hsingle : Pi.single p (1 : K) =
          (-(g 0)⁻¹) • ∑ j : Fin m, g j.succ • (blockColTraceShift c').col j := by
        have h1 : (g 0)⁻¹ • (g 0 • Pi.single p (1 : K) +
            ∑ j : Fin m, g j.succ • (blockColTraceShift c').col j) = 0 := by
          rw [hg', smul_zero]
        rw [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
        have h2 := eq_neg_of_add_eq_zero_left h1
        simpa [neg_smul] using h2
      apply hp
      rw [hsingle]
      exact S.smul_mem (-(g 0)⁻¹)
        (S.sum_mem fun j _ ↦ S.smul_mem (g j.succ) (Submodule.subset_span ⟨j, rfl⟩))
    have hsum : ∑ j : Fin m, g j.succ • (blockColTraceShift c').col j = 0 := by
      simpa [hg0, zero_smul, zero_add] using hg'
    have hg_succ : ∀ j : Fin m, g j.succ = 0 :=
      (Fintype.linearIndependent_iff.mp hli_base) (fun j ↦ g j.succ) hsum
    intro j
    cases j using Fin.cases with
    | zero => exact hg0
    | succ j' => exact hg_succ j'
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

end InductiveSimple

/-! ### 3. `k`-local derivations and `k`-local automorphisms -/

section KLocalMaps

/-- If an algebra `A` has only trivial derivations, then for any `1 ≤ k`, every `k`-local
derivation is a global derivation. -/
theorem localDerEqDer_of_hasTrivDer {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {k : ℕ} (hk : 1 ≤ k)
    (h : HasTrivDer R A) : LocalDerEqDer R A k := by
  rw [hasTrivDer_iff] at h
  rw [localDerEqDer_iff]
  intro B
  rw [isKLocalDerivation_iff]
  refine ⟨fun hB ↦ ⟨0, fun x ↦ ?_⟩, fun ⟨D, hD⟩ x ↦ ⟨D, fun i ↦ hD (x i)⟩⟩
  rcases hB (fun _ : Fin k ↦ x) with ⟨D, hD⟩
  have hx := hD ⟨0, hk⟩
  rw [h D] at hx
  simpa using hx

/-- If an algebra `A` has only trivial automorphisms, then for any `1 ≤ k`, every `k`-local
automorphism is a global automorphism. -/
theorem localAutEqAut_of_hasTrivAut {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] {k : ℕ} (hk : 1 ≤ k) (h : HasTrivAut R A) : LocalAutEqAut R A k := by
  rw [hasTrivAut_iff] at h
  rw [localAutEqAut_iff]
  intro B
  rw [isKLocalAutomorphism_iff]
  refine ⟨fun hB ↦ ⟨1, fun x ↦ ?_⟩, fun ⟨φ, hφ⟩ x ↦ ⟨φ, fun i ↦ hφ (x i)⟩⟩
  rcases hB (fun _ : Fin k ↦ x) with ⟨φ, hφ⟩
  have hx := hφ ⟨0, hk⟩
  rw [h φ] at hx
  exact hx

end KLocalMaps

end Papers.arxiv_2403_15104
