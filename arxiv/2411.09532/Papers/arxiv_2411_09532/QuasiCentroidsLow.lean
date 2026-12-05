module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.DirectSumQGamma
public import Papers.arxiv_2411_09532.ThreeDimClassification

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Quasi-Centroids of 2- and 3-Dimensional Complex Zinbiel Algebras

Formalization of Section 4 matrix equation (`main.tex:480-487`, Case-1 counterexample and exact
repair) and all 2-dimensional and 3-dimensional quasi-centroid results (`Theorem 4.2`,
`Corollary 4.3`, `Theorem 4.5`, and `Corollary 4.6`, `main.tex:497-642`) from Basdouri, Lerbet,
and Mosbahi (`arXiv:2411.09532`), together with standard-axiom disproofs of the erroneous matrix,
dimension, and smallness claims.

## Main results

- `eq1_counterexample`, `mem_zinbielQuasiCentroid_endMatrixEquiv_iff`,
  `mem_zinbielQuasiCentroid_eq1_repair_iff`, `mem_zinbielCentralDeriv_endMatrixEquiv_iff`:
  counterexample to literal equation `(1)` (`a_{tj}` vs `a_{jt}`) and exact coordinate criteria for
  `QΓ(Z)` and `C_d(Z)`.
- `isSmallQuasiCentroidIndec_of_endMatrixEquiv`, `zinbielQuasiCentroidCongr`,
  `finrank_zinbielQuasiCentroid_congr`: smallness criterion and isomorphism invariance of `QΓ(Z)`.
- Exact 2D characterizations for `z2Zero ℂ` and `z2One ℂ`,
  `isSmallQuasiCentroidIndec_of_finrank_le_two`, `cor_4_3_small_sound`, and
  `thm_4_2_and_cor_4_3_disproof`.
- Exact 3D characterizations for `z3One ℂ` through `z3Seven ℂ`, `cor_4_6_dim_range_sound`, and
  `thm_4_5_and_cor_4_6_disproof`.

## Source correspondence

- `main.tex` (`arXiv:2411.09532`):
  - `L480-487`: matrix equations for `QΓ(Z)`.
  - `L497-530`: 2-dimensional quasi-centroid theorem and corollary (`Thm 4.2`, `Cor 4.3`).
  - `L541-642`: 3-dimensional quasi-centroid theorem and corollary (`Thm 4.5`, `Cor 4.6`).
-/

public section

namespace Papers.arxiv_2411_09532

section MatrixCharacterization

private theorem basis_mul_left_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hprec : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (φ : Module.End R (algRing Z)) (i j k : Fin n) :
    (φ (structBasis Z i) * structBasis Z j).val k =
      ∑ t : Fin n, endMatrixEquiv Z φ t i * γ t j k := by
  rw [LinearMap.BilinAlg.mul_val, hprec, structBasis_val, structBil_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [endMatrixEquiv_apply]
  · intro b _ hbj; simp [hbj]
  · simp

private theorem basis_mul_right_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hprec : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (φ : Module.End R (algRing Z)) (i j k : Fin n) :
    (structBasis Z i * φ (structBasis Z j)).val k =
      ∑ t : Fin n, γ i t k * endMatrixEquiv Z φ t j := by
  rw [LinearMap.BilinAlg.mul_val, hprec, structBasis_val, structBil_apply, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun t _ ↦ by simp [endMatrixEquiv_apply, mul_comm]
  · intro a _ hai; simp [hai]
  · simp

private theorem mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec {n : ℕ} {R : Type*}
    [CommRing R] {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hprec : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (φ : Module.End R (algRing Z)) :
    φ ∈ zinbielQuasiCentroid Z ↔
      ∀ i j k : Fin n,
        ∑ t : Fin n, (γ i t k * endMatrixEquiv Z φ t j -
          endMatrixEquiv Z φ t i * γ t j k) = 0 := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
  constructor
  · intro hφ i j k
    have h1 := congrArg (fun x : algRing Z ↦ x.val k) (hφ (structBasis Z i) (structBasis Z j))
    rw [basis_mul_left_coord hprec, basis_mul_right_coord hprec] at h1
    simpa [Finset.sum_sub_distrib, sub_eq_zero] using h1.symm
  · intro hM p q
    rw [← (structBasis Z).sum_repr p, ← (structBasis Z).sum_repr q]
    simp only [map_sum, map_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : φ (structBasis Z i) * structBasis Z j =
        structBasis Z i * φ (structBasis Z j) := by
      ext k
      rw [basis_mul_left_coord hprec, basis_mul_right_coord hprec]
      have hk := hM i j k
      simp only [Finset.sum_sub_distrib, sub_eq_zero] at hk
      exact hk.symm
    rw [hij]

private theorem mem_zinbielCentralDeriv_endMatrixEquiv_iff_of_prec {n : ℕ} {R : Type*}
    [CommRing R] {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hprec : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (φ : Module.End R (algRing Z)) :
    φ ∈ zinbielCentralDeriv Z ↔
      ∀ i j k : Fin n,
        (∑ t : Fin n, endMatrixEquiv Z φ t i * γ t j k = 0) ∧
          (∑ t : Fin n, γ i t k * endMatrixEquiv Z φ t j = 0) := by
  rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
  constructor
  · intro hφ i j k
    have h1 := congrArg (fun x : algRing Z ↦ x.val k) (hφ (structBasis Z i) (structBasis Z j)).1
    have h2 := congrArg (fun x : algRing Z ↦ x.val k) (hφ (structBasis Z i) (structBasis Z j)).2
    rw [basis_mul_left_coord hprec] at h1
    rw [basis_mul_right_coord hprec] at h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  · intro hM p q
    rw [← (structBasis Z).sum_repr p, ← (structBasis Z).sum_repr q]
    simp only [map_sum, map_smul, Finset.sum_mul]
    constructor <;> refine Finset.sum_eq_zero fun i _ ↦ ?_ <;>
    · simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : (φ (structBasis Z i) * structBasis Z j = 0) ∧
          (structBasis Z i * φ (structBasis Z j) = 0) :=
        ⟨by ext k; rw [basis_mul_left_coord hprec, (hM i j k).1]; rfl,
         by ext k; rw [basis_mul_right_coord hprec, (hM i j k).2]; rfl⟩
      simp [hij.1, hij.2]

/-- Exact matrix characterization of `QΓ(Z)` for `Z = structZinbiel γ hγ`, repairing the
transposed entry index `a_{tj}` → `a_{jt}` (`M t j`) in `main.tex:486`. -/
theorem mem_zinbielQuasiCentroid_endMatrixEquiv_iff {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    {φ : Module.End R (algRing (structZinbiel γ hγ))} :
    φ ∈ zinbielQuasiCentroid (structZinbiel γ hγ) ↔
      ∀ i j k : Fin n,
        ∑ t : Fin n, (γ i t k * endMatrixEquiv (structZinbiel γ hγ) φ t j -
          endMatrixEquiv (structZinbiel γ hγ) φ t i * γ t j k) = 0 :=
  mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec
    (fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (structZinbiel_prec γ hγ) x) y) φ

/-- Equivalent repaired form of equation `(1)` (`main.tex:486`) in row-action coordinates
`a i j = M j i` (`φ(e_i) = ∑_j a_{ij} e_j`). -/
theorem mem_zinbielQuasiCentroid_eq1_repair_iff {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    {φ : Module.End R (algRing (structZinbiel γ hγ))} :
    φ ∈ zinbielQuasiCentroid (structZinbiel γ hγ) ↔
      let a : Fin n → Fin n → R := fun i j ↦ endMatrixEquiv (structZinbiel γ hγ) φ j i
      ∀ i j k : Fin n, ∑ t : Fin n, (γ i t k * a j t - a i t * γ t j k) = 0 :=
  mem_zinbielQuasiCentroid_endMatrixEquiv_iff hγ

/-- Exact matrix characterization of `C_d(Z)` for `Z = structZinbiel γ hγ`. -/
theorem mem_zinbielCentralDeriv_endMatrixEquiv_iff {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} (hγ : IsZinbielOp (structBil γ))
    {φ : Module.End R (algRing (structZinbiel γ hγ))} :
    φ ∈ zinbielCentralDeriv (structZinbiel γ hγ) ↔
      ∀ i j k : Fin n,
        (∑ t : Fin n, endMatrixEquiv (structZinbiel γ hγ) φ t i * γ t j k = 0) ∧
          (∑ t : Fin n, γ i t k * endMatrixEquiv (structZinbiel γ hγ) φ t j = 0) :=
  mem_zinbielCentralDeriv_endMatrixEquiv_iff_of_prec
    (fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (structZinbiel_prec γ hγ) x) y) φ

/-- Case-1 counterexample to literal equation `(1)` (`main.tex:486`): on `z2One ℂ`,
`φ = (endMatrixEquiv (z2One ℂ)).symm (Matrix.of ![![0, 0], ![1, 0]])` belongs to `QΓ(z2One ℂ)`
and has `a 0 1 = 1`, yet literal `(1)` evaluates to `1 ≠ 0` at `(i, j, k) = (0, 1, 1)`. -/
theorem eq1_counterexample :
    let φ : Module.End ℂ (algRing (z2One ℂ)) :=
      (endMatrixEquiv (z2One ℂ)).symm (Matrix.of ![![0, 0], ![1, 0]])
    let a : Fin 2 → Fin 2 → ℂ := fun i j ↦ endMatrixEquiv (z2One ℂ) φ j i
    φ ∈ zinbielQuasiCentroid (z2One ℂ) ∧ a 0 1 = 1 ∧
      (∑ t : Fin 2, (z2OneStruct ℂ 0 t 1 * a t 1 - a 0 t * z2OneStruct ℂ t 1 1)) = 1 ∧
      (∑ t : Fin 2, (z2OneStruct ℂ 0 t 1 * a t 1 - a 0 t * z2OneStruct ℂ t 1 1)) ≠ 0 := by
  intro φ a
  have ha : ∀ i j, a i j = (Matrix.of ![![0, 0], ![1, 0]]) j i := fun i j ↦ by simp [a, φ]
  refine ⟨?_, by simp [ha], by simp [ha], by simp [ha]⟩
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec (fun x y ↦ z2One_prec_apply ℂ x y)]
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [φ]

private theorem endMatrixEquiv_sub_smul_id {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (φ : Module.End R (algRing Z)) (c : R) (i j : Fin n) :
    endMatrixEquiv Z (φ - c • (LinearMap.id : Module.End R (algRing Z))) i j =
      endMatrixEquiv Z φ i j - if i = j then c else 0 := by
  rw [map_sub, map_smul, show (LinearMap.id : Module.End R (algRing Z)) = 1 from rfl,
    map_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- Criterion for `IsSmallQuasiCentroidIndec Z`: every `φ ∈ QΓ(Z)` equals `ψ + c • id` for some
scalar `c` and central derivation `ψ = φ - c • id ∈ C_d(Z)`. -/
theorem isSmallQuasiCentroidIndec_of_endMatrixEquiv {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] (Z : ZinbielAlgebra R A)
    (h : ∀ φ ∈ zinbielQuasiCentroid Z, ∃ c : R,
      φ - c • (LinearMap.id : Module.End R (algRing Z)) ∈ zinbielCentralDeriv Z) :
    IsSmallQuasiCentroidIndec Z := by
  rw [isSmallQuasiCentroidIndec_iff]
  intro φ hφ
  obtain ⟨c, hc⟩ := h φ hφ
  exact Submodule.mem_sup.mpr ⟨φ - c • LinearMap.id, hc, c • LinearMap.id,
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)), by simp⟩

/-- A `ZinbielEquiv Z₁ Z₂` induces an `R`-linear isomorphism `QΓ(Z₁) ≃ₗ[R] QΓ(Z₂)`. -/
noncomputable def zinbielQuasiCentroidCongr {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} (e : ZinbielEquiv Z₁ Z₂) :
    zinbielQuasiCentroid Z₁ ≃ₗ[R] zinbielQuasiCentroid Z₂ :=
  let fL := zinbielEquivToLinearEquiv e
  { toFun φ := ⟨fL.conj φ.1, by
      have hφ := φ.2
      rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
        PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hφ ⊢
      exact fun x y ↦ by
        simpa [fL, LinearEquiv.conj_apply_apply] using congrArg e (hφ (e.symm x) (e.symm y))⟩
    invFun ψ := ⟨fL.symm.conj ψ.1, by
      have hψ := ψ.2
      rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
        PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hψ ⊢
      exact fun x y ↦ by
        simpa [fL, LinearEquiv.conj_apply_apply] using congrArg e.symm (hψ (e x) (e y))⟩
    left_inv φ := Subtype.ext (by ext x; simp [fL])
    right_inv ψ := Subtype.ext (by ext y; simp [fL])
    map_add' φ₁ φ₂ := Subtype.ext (map_add fL.conj φ₁.1 φ₂.1)
    map_smul' r φ := Subtype.ext (map_smul fL.conj r φ.1) }

/-- Isomorphic Zinbiel algebras over a field `K` have equal `QΓ` dimensions. -/
theorem finrank_zinbielQuasiCentroid_congr {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {Z₁ : ZinbielAlgebra K A} {Z₂ : ZinbielAlgebra K B} (e : ZinbielEquiv Z₁ Z₂) :
    Module.finrank K (zinbielQuasiCentroid Z₁) = Module.finrank K (zinbielQuasiCentroid Z₂) :=
  (zinbielQuasiCentroidCongr e).finrank_eq

private theorem finrank_eq_sub_of_ker {K : Type*} [Field K] {n c : ℕ}
    (Z : ZinbielAlgebra K (Fin n → K)) (S : Submodule K (Module.End K (algRing Z)))
    (L : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin c → K))
    (hiff : ∀ φ : Module.End K (algRing Z), φ ∈ S ↔ L (endMatrixEquiv Z φ) = 0)
    (hsurj : Function.Surjective L) :
    Module.finrank K S = n * n - c := by
  let e : S ≃ₗ[K] LinearMap.ker L :=
    { toFun φ := ⟨endMatrixEquiv Z φ.1, (hiff φ.1).mp φ.2⟩
      invFun M := ⟨(endMatrixEquiv Z).symm M.1, (hiff _).mpr (by simp)⟩
      left_inv φ := Subtype.ext (AlgEquiv.symm_apply_apply _ _)
      right_inv M := Subtype.ext (AlgEquiv.apply_symm_apply _ _)
      map_add' φ ψ := Subtype.ext (map_add _ _ _)
      map_smul' r φ := Subtype.ext (map_smul _ _ _) }
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hsum
  rw [e.finrank_eq]; omega

private theorem isZinbielNilpotent_of_fin3_out2 {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 3 → R)} {γ : Fin 3 → Fin 3 → Fin 3 → R}
    (hprec : ∀ x y : Fin 3 → R, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k, k ≠ 2 → γ i j k = 0) (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0) :
    IsZinbielNilpotent Z := by
  refine (isZinbielNilpotent_iff Z).mpr ⟨3, by omega, ?_⟩
  have hmem2 : ∀ w ∈ zinbielPower Z 2, ∀ j : Fin 3, j ≠ 2 → w.val j = 0 := by
    rw [zinbielPower_succ_of_pos Z (by omega : 1 ≤ 1), zinbielPower_one]
    intro w hw
    refine Submodule.span_induction (p := fun u _ ↦ ∀ j : Fin 3, j ≠ 2 → u.val j = 0) ?_
      (fun _ _ ↦ rfl) (fun _ _ _ _ ha hb j hj ↦ by simp [ha j hj, hb j hj])
      (fun _ _ _ ha j hj ↦ by simp [ha j hj]) hw
    rintro _ ⟨x, _, y, _, rfl⟩ j hj
    rw [LinearMap.BilinAlg.mul_val, hprec, structBil_apply]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [h01 a b j hj, mul_zero]
  rw [eq_bot_iff, zinbielPower_succ_of_pos Z (by omega : 1 ≤ 2)]
  intro w hw
  rw [Submodule.mem_bot]
  refine Submodule.span_induction (p := fun u _ ↦ u = 0) ?_ rfl
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hw
  rintro _ ⟨x, _, y, hy, rfl⟩
  ext p
  rw [LinearMap.BilinAlg.mul_val, hprec, structBil_apply,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = 2
  · subst hj; rw [(h2 i p).2, mul_zero]
  · rw [hmem2 y hy j hj, mul_zero, zero_mul]

private theorem fin3_center_le_span_e2 {K : Type*} [Field K]
    (Z : ZinbielAlgebra K (Fin 3 → K))
    (h : ∀ w ∈ zinbielCenter Z, w.val 0 = 0 ∧ w.val 1 = 0) :
    zinbielCenter Z ≤ Submodule.span K {structBasis Z 2} := by
  intro w hw
  have h01 := h w hw
  have hw_eq : w = w.val 2 • structBasis Z 2 := by
    ext k; fin_cases k <;> simp [h01.1, h01.2]
  rw [hw_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private def coordProj {n : ℕ} {R : Type*} [CommRing R] (Z : ZinbielAlgebra R (Fin n → R))
    (k : Fin n) : algRing Z →ₗ[R] R where
  toFun x := x.val k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem basis_ne_bot_of_mem {n : ℕ} {Z : ZinbielAlgebra ℂ (Fin n → ℂ)}
    {W : Submodule ℂ (algRing Z)} (k : Fin n) (hk : structBasis Z k ∈ W) : W ≠ ⊥ := fun h ↦ by
  rw [h, Submodule.mem_bot] at hk
  simpa using congrArg (fun x : algRing Z ↦ x.val k) hk

private theorem fin3_isCompl_ker (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ))
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsCompl (LinearMap.ker (coordProj Z b) ⊓ LinearMap.ker (coordProj Z c))
      (LinearMap.ker (coordProj Z a)) := by
  have hcov : ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := fun k ↦ by
    simp only [ne_eq, Fin.ext_iff] at hab hac hbc ⊢; omega
  rw [isCompl_iff]
  refine ⟨Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · ext k
    rcases hcov k with rfl | rfl | rfl <;> simp_all [coordProj]
  · intro x _
    have hx : x = x.val a • structBasis Z a +
        (x.val b • structBasis Z b + x.val c • structBasis Z c) := by
      ext k
      rcases hcov k with rfl | rfl | rfl <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (by simp [coordProj, hab, hac]))
      (Submodule.mem_sup_right (Submodule.add_mem _
        (by simp [coordProj, hab.symm]) (by simp [coordProj, hac.symm])))

private theorem isIndecomposable_of_fin3_out2 {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    {γ : Fin 3 → Fin 3 → Fin 3 → ℂ} (hprec : ∀ x y : Fin 3 → ℂ, Z.prec x y = structBil γ x y)
    (h01 : ∀ i j k, k ≠ 2 → γ i j k = 0) (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0)
    (hc : ∀ w ∈ zinbielCenter Z, w.val 0 = 0 ∧ w.val 1 = 0) : IsIndecomposable Z :=
  isIndecomposable_of_nilpotent_center_le_span Z
    (isZinbielNilpotent_of_fin3_out2 hprec h01 h2) ⟨structBasis Z 2, fin3_center_le_span_e2 Z hc⟩

private theorem mem_zinbielQuasiCentroid_fin3_rows01_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 3 → R)} {γ : Fin 3 → Fin 3 → Fin 3 → R}
    (hprec : ∀ x y : Fin 3 → R, Z.prec x y = structBil γ x y)
    (h2 : ∀ i j k : Fin 3, γ 2 j k = 0 ∧ γ i 2 k = 0) {φ : Module.End R (algRing Z)}
    (hmp : (∀ i j k : Fin 3, ∑ t : Fin 3, (γ i t k * endMatrixEquiv Z φ t j -
        endMatrixEquiv Z φ t i * γ t j k) = 0) →
      endMatrixEquiv Z φ 0 1 = 0 ∧ endMatrixEquiv Z φ 0 2 = 0 ∧
        endMatrixEquiv Z φ 1 0 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0 ∧
        endMatrixEquiv Z φ 1 1 = endMatrixEquiv Z φ 0 0) :
    φ ∈ zinbielQuasiCentroid Z ↔
      endMatrixEquiv Z φ 0 1 = 0 ∧ endMatrixEquiv Z φ 0 2 = 0 ∧
        endMatrixEquiv Z φ 1 0 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0 ∧
        endMatrixEquiv Z φ 1 1 = endMatrixEquiv Z φ 0 0 := by
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec hprec]
  refine ⟨hmp, fun ⟨h01, h02, h10, h12, h11⟩ i j k ↦ ?_⟩
  have hl : ∀ b, γ 2 b k = 0 := fun b ↦ (h2 0 b k).1
  have hr : ∀ a, γ a 2 k = 0 := fun a ↦ (h2 a 0 k).2
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h12, h11, hl, hr] <;> ring

private theorem mem_zinbielCentralDeriv_fin3_rows01_iff {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin 3 → R)} {γ : Fin 3 → Fin 3 → Fin 3 → R}
    (hprec : ∀ x y : Fin 3 → R, Z.prec x y = structBil γ x y)
    (h2 : ∀ i j k : Fin 3, γ 2 j k = 0 ∧ γ i 2 k = 0) {φ : Module.End R (algRing Z)}
    (hmp : (∀ i j k : Fin 3, (∑ t : Fin 3, endMatrixEquiv Z φ t i * γ t j k = 0) ∧
        (∑ t : Fin 3, γ i t k * endMatrixEquiv Z φ t j = 0)) →
      endMatrixEquiv Z φ 0 0 = 0 ∧ endMatrixEquiv Z φ 0 1 = 0 ∧
        endMatrixEquiv Z φ 0 2 = 0 ∧ endMatrixEquiv Z φ 1 0 = 0 ∧
        endMatrixEquiv Z φ 1 1 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0) :
    φ ∈ zinbielCentralDeriv Z ↔
      endMatrixEquiv Z φ 0 0 = 0 ∧ endMatrixEquiv Z φ 0 1 = 0 ∧
        endMatrixEquiv Z φ 0 2 = 0 ∧ endMatrixEquiv Z φ 1 0 = 0 ∧
        endMatrixEquiv Z φ 1 1 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0 := by
  rw [mem_zinbielCentralDeriv_endMatrixEquiv_iff_of_prec hprec]
  refine ⟨hmp, fun ⟨h00, h01, h02, h10, h11, h12⟩ i j k ↦ ?_⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hm0 : endMatrixEquiv Z φ 0 i = 0 ∧ endMatrixEquiv Z φ 1 i = 0 := by
    fin_cases i; exacts [⟨h00, h10⟩, ⟨h01, h11⟩, ⟨h02, h12⟩]
  have hm1 : endMatrixEquiv Z φ 0 j = 0 ∧ endMatrixEquiv Z φ 1 j = 0 := by
    fin_cases j; exacts [⟨h00, h10⟩, ⟨h01, h11⟩, ⟨h02, h12⟩]
  simp [hm0.1, hm0.2, hm1.1, hm1.2, (h2 i j k).1, (h2 i j k).2]

private theorem isSmallQuasiCentroidIndec_of_rows01 {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin 3 → R))
    (hq : ∀ φ ∈ zinbielQuasiCentroid Z,
      endMatrixEquiv Z φ 0 1 = 0 ∧ endMatrixEquiv Z φ 0 2 = 0 ∧
        endMatrixEquiv Z φ 1 0 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0 ∧
        endMatrixEquiv Z φ 1 1 = endMatrixEquiv Z φ 0 0)
    (hcd : ∀ φ, endMatrixEquiv Z φ 0 0 = 0 → endMatrixEquiv Z φ 0 1 = 0 →
      endMatrixEquiv Z φ 0 2 = 0 → endMatrixEquiv Z φ 1 0 = 0 →
      endMatrixEquiv Z φ 1 1 = 0 → endMatrixEquiv Z φ 1 2 = 0 →
      φ ∈ zinbielCentralDeriv Z) :
    IsSmallQuasiCentroidIndec Z := by
  refine isSmallQuasiCentroidIndec_of_endMatrixEquiv Z fun φ hφ ↦ ?_
  obtain ⟨h01, h02, h10, h12, h11⟩ := hq φ hφ
  exact ⟨endMatrixEquiv Z φ 0 0, hcd _
    (by rw [endMatrixEquiv_sub_smul_id]; simp)
    (by rw [endMatrixEquiv_sub_smul_id]; simp [h01])
    (by rw [endMatrixEquiv_sub_smul_id]; simp [h02])
    (by rw [endMatrixEquiv_sub_smul_id]; simp [h10])
    (by rw [endMatrixEquiv_sub_smul_id]; simp [h11])
    (by rw [endMatrixEquiv_sub_smul_id]; simp [h12])⟩

end MatrixCharacterization

section TwoDimQuasiCentroids

/-- `QΓ(Z₂⁰) = End(Z₂⁰)` over any commutative ring `R`. -/
theorem zinbielQuasiCentroid_z2Zero (R : Type*) [CommRing R] :
    zinbielQuasiCentroid (z2Zero R) = ⊤ := by
  rw [eq_top_iff]; intro φ _
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec (fun x y ↦ z2Zero_prec_apply R x y)]
  intro i j k; simp

/-- `C_d(Z₂⁰) = End(Z₂⁰)` over any commutative ring `R`. -/
theorem zinbielCentralDeriv_z2Zero (R : Type*) [CommRing R] :
    zinbielCentralDeriv (z2Zero R) = ⊤ :=
  (isSmallQuasiCentroid_of_zero_mul (z2Zero R) (z2Zero_mul_eq_zero R)).1

/-- `dim QΓ(Z₂⁰) = 4` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z2Zero :
    Module.finrank ℂ (zinbielQuasiCentroid (z2Zero ℂ)) = 4 := by
  rw [zinbielQuasiCentroid_z2Zero ℂ, finrank_top,
    (endMatrixEquiv (z2Zero ℂ)).toLinearEquiv.finrank_eq, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self]

/-- `Z₂⁰` is decomposable (`U = ℂ e₀`, `V = ℂ e₁`). -/
theorem not_isIndecomposable_z2Zero : ¬ IsIndecomposable (z2Zero ℂ) := by
  rw [isIndecomposable_iff, not_not]
  let U := LinearMap.ker (coordProj (z2Zero ℂ) 1)
  let V := LinearMap.ker (coordProj (z2Zero ℂ) 0)
  have hideal (W : Submodule ℂ (algRing (z2Zero ℂ))) : IsZinbielIdeal (z2Zero ℂ) W :=
    ⟨fun _ _ _ ↦ by rw [z2Zero_mul_eq_zero]; exact W.zero_mem,
     fun _ _ _ ↦ by rw [z2Zero_mul_eq_zero]; exact W.zero_mem⟩
  have hcomp : IsCompl U V := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun x hxU hxV ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · ext k; fin_cases k <;> simp_all [U, V, coordProj]
    · intro x _
      have hx : x = x.val 0 • structBasis (z2Zero ℂ) 0 + x.val 1 • structBasis (z2Zero ℂ) 1 := by
        ext k; fin_cases k <;> simp
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (by simp [U, coordProj]))
        (Submodule.mem_sup_right (by simp [V, coordProj]))
  exact ⟨U, V, hideal U, hideal V, basis_ne_bot_of_mem 0 (by simp [U, coordProj]),
    basis_ne_bot_of_mem 1 (by simp [V, coordProj]), hcomp⟩

/-- `Z₂⁰` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R`. -/
theorem isSmallQuasiCentroidIndec_z2Zero (R : Type*) [CommRing R] :
    IsSmallQuasiCentroidIndec (z2Zero R) := by
  rw [isSmallQuasiCentroidIndec_iff, zinbielQuasiCentroid_z2Zero, zinbielCentralDeriv_z2Zero,
    top_sup_eq]

/-- `Z₂⁰` satisfies `IsSmallQuasiCentroid` over any commutative ring `R`. -/
theorem isSmallQuasiCentroid_z2Zero (R : Type*) [CommRing R] :
    IsSmallQuasiCentroid (z2Zero R) :=
  (isSmallQuasiCentroid_of_zero_mul (z2Zero R) (z2Zero_mul_eq_zero R)).2

/-- Exact matrix characterization of `QΓ(Z₂¹)`: `M 0 1 = 0`. -/
theorem mem_zinbielQuasiCentroid_z2One_iff (K : Type*) [CommRing K]
    {φ : Module.End K (algRing (z2One K))} :
    φ ∈ zinbielQuasiCentroid (z2One K) ↔ endMatrixEquiv (z2One K) φ 0 1 = 0 := by
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec (fun x y ↦ z2One_prec_apply K x y)]
  constructor
  · intro h; simp_rw [Fin.sum_univ_two] at h; simpa [-endMatrixEquiv_apply] using h 0 1 1
  · intro h01 i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_rw [Fin.sum_univ_two] <;> simp [-endMatrixEquiv_apply, h01]

/-- Exact matrix characterization of `C_d(Z₂¹)`: `M 0 0 = 0 ∧ M 0 1 = 0`. -/
theorem mem_zinbielCentralDeriv_z2One_iff (K : Type*) [CommRing K]
    {φ : Module.End K (algRing (z2One K))} :
    φ ∈ zinbielCentralDeriv (z2One K) ↔
      endMatrixEquiv (z2One K) φ 0 0 = 0 ∧ endMatrixEquiv (z2One K) φ 0 1 = 0 := by
  rw [mem_zinbielCentralDeriv_endMatrixEquiv_iff_of_prec (fun x y ↦ z2One_prec_apply K x y)]
  constructor
  · intro h; simp_rw [Fin.sum_univ_two] at h
    exact ⟨by simpa [-endMatrixEquiv_apply] using (h 0 0 1).1,
      by simpa [-endMatrixEquiv_apply] using (h 1 0 1).1⟩
  · rintro ⟨h00, h01⟩ i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_rw [Fin.sum_univ_two] <;> simp [-endMatrixEquiv_apply, h00, h01]

/-- `dim QΓ(Z₂¹) = 3` over `ℂ` (refuting `dim = 2` in `Theorem 4.2` and `Corollary 4.3`). -/
theorem finrank_zinbielQuasiCentroid_z2One :
    Module.finrank ℂ (zinbielQuasiCentroid (z2One ℂ)) = 3 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun M := ![M 0 1]
      map_add' A B := by ext i; fin_cases i; simp
      map_smul' r A := by ext i; fin_cases i; simp }
  refine finrank_eq_sub_of_ker (z2One ℂ) (zinbielQuasiCentroid (z2One ℂ)) L
    (fun φ ↦ by rw [mem_zinbielQuasiCentroid_z2One_iff]; simp [L, funext_iff])
    (fun v ↦ ⟨v 0 • Matrix.single 0 1 1, by ext i; fin_cases i; simp [L, Matrix.single]⟩)

/-- `Z₂¹` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z2One : IsIndecomposable (z2One ℂ) := by
  refine isIndecomposable_of_nilpotent_center_le_span (z2One ℂ)
    ((isZinbielNilpotent_iff _).mpr ⟨3, by omega, zinbielPower_z2One_three ℂ⟩)
    ⟨structBasis (z2One ℂ) 1, fun w hw ↦ ?_⟩
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  have h0 : w.val 0 = 0 := by
    simpa [Fin.sum_univ_two] using
      congrArg (fun x : algRing (z2One ℂ) ↦ x.val 1) (hw (structBasis (z2One ℂ) 0)).1
  have hw_eq : w = w.val 1 • structBasis (z2One ℂ) 1 := by ext k; fin_cases k <;> simp [h0]
  rw [hw_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- `Z₂¹` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `K`. -/
theorem isSmallQuasiCentroidIndec_z2One (K : Type*) [CommRing K] :
    IsSmallQuasiCentroidIndec (z2One K) := by
  refine isSmallQuasiCentroidIndec_of_endMatrixEquiv (z2One K) fun φ hφ ↦ ?_
  have h01 := (mem_zinbielQuasiCentroid_z2One_iff K).mp hφ
  refine ⟨endMatrixEquiv (z2One K) φ 0 0, (mem_zinbielCentralDeriv_z2One_iff K).mpr ?_⟩
  constructor <;> simp only [endMatrixEquiv_sub_smul_id] <;> simp [h01]

/-- `Z₂¹` satisfies `IsSmallQuasiCentroid` over `ℂ`. -/
theorem isSmallQuasiCentroid_z2One : IsSmallQuasiCentroid (z2One ℂ) :=
  (isSmallQuasiCentroid_iff_of_isIndecomposable (z2One ℂ) isIndecomposable_z2One).mpr
    (isSmallQuasiCentroidIndec_z2One ℂ)

private noncomputable def transportZinbiel {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (Z : ZinbielAlgebra K A) (e : algRing Z ≃ₗ[K] B) :
    Σ Z' : ZinbielAlgebra K B, ZinbielEquiv Z Z' :=
  let prec' : B →ₗ[K] B →ₗ[K] B :=
    LinearMap.mk₂ K (fun x y ↦ e (e.symm x * e.symm y))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
  have hprec' : IsZinbielOp prec' := fun x y z ↦ by
    change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
      e (e.symm x * e.symm (e (e.symm y * e.symm z) + e (e.symm z * e.symm y)))
    simp only [LinearEquiv.symm_apply_apply, map_add]
    exact congrArg e (zinbiel_mul_assoc_symm Z (e.symm x) (e.symm y) (e.symm z))
  let Z' : ZinbielAlgebra K B := ZinbielAlgebra.ofIsZinbielOp prec' hprec'
  have hZ'prec : Z'.prec = prec' := rfl
  let iso : ZinbielEquiv Z Z' :=
    { toFun u := LinearMap.toBilinAlg Z'.prec (e u)
      invFun w := e.symm w.val
      left_inv u := by simp
      right_inv w := by ext; simp
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      map_mul' _ _ := by
        ext; rw [LinearMap.BilinAlg.mul_val, hZ'prec]; simp [prec'] }
  ⟨Z', iso⟩

/-- Any finite-dimensional Zinbiel algebra of dimension `≤ 2` over a field `K` (`2 ≠ 0`)
satisfies `IsSmallQuasiCentroidIndec`. -/
theorem isSmallQuasiCentroidIndec_of_finrank_le_two {K A : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup A] [Module K A] [Module.Finite K A] (Z : ZinbielAlgebra K A)
    (hdim : Module.finrank K (algRing Z) ≤ 2) :
    IsSmallQuasiCentroidIndec Z := by
  rcases Nat.lt_or_eq_of_le hdim with hlt | h2
  · exact isSmallQuasiCentroidIndec_of_finrank_le_one Z (Nat.lt_succ_iff.mp hlt)
  · have : Module.Finite K (algRing Z) := Module.Finite.equiv (LinearMap.toBilinAlg Z.prec)
    let eL : algRing Z ≃ₗ[K] (Fin 2 → K) :=
      LinearEquiv.ofFinrankEq (algRing Z) (Fin 2 → K) (by rw [h2, Module.finrank_fin_fun])
    obtain ⟨Z', iso⟩ := transportZinbiel Z eL
    rcases zinbielEquiv_z2Zero_or_z2One K Z' with ⟨⟨e0⟩⟩ | ⟨⟨e1⟩⟩
    · exact (isSmallQuasiCentroidIndec_congr (iso.trans e0)).mpr
        (isSmallQuasiCentroidIndec_z2Zero K)
    · exact (isSmallQuasiCentroidIndec_congr (iso.trans e1)).mpr
        (isSmallQuasiCentroidIndec_z2One K)

/-- Any two-sided ideal of dimension `≤ 2` in a finite-dimensional Zinbiel algebra over `K`
(`2 ≠ 0`) satisfies `IsSmallQuasiCentroidIndec`. -/
theorem isSmallQuasiCentroidIndec_ideal_of_finrank_le_two {K A : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup A] [Module K A] [Module.Finite K A] (Z : ZinbielAlgebra K A)
    {U : Submodule K (algRing Z)} (hU : IsZinbielIdeal Z U) (hdim : Module.finrank K U ≤ 2) :
    IsSmallQuasiCentroidIndec (idealZinbiel Z hU) := by
  have hfinZ : Module.Finite K (algRing Z) := Module.Finite.equiv (LinearMap.toBilinAlg Z.prec)
  have : Module.Finite K U :=
    @FiniteDimensional.finiteDimensional_submodule K (algRing Z) _ _ _ hfinZ U
  have hdim' : Module.finrank K (algRing (idealZinbiel Z hU)) ≤ 2 := by
    rw [LinearEquiv.finrank_eq (LinearMap.ofBilinAlg (idealZinbiel Z hU).prec)]; exact hdim
  exact isSmallQuasiCentroidIndec_of_finrank_le_two (idealZinbiel Z hU) hdim'

/-- Sound half of `Corollary 4.3` (`main.tex:528`): every 2-dimensional complex Zinbiel algebra
has small quasi-centroid (`IsSmallQuasiCentroid Z`). -/
theorem cor_4_3_small_sound (Z : ZinbielAlgebra ℂ (Fin 2 → ℂ)) :
    IsSmallQuasiCentroid Z := by
  rcases (thm_t1_classification_repair ℂ).1 Z with ⟨⟨e0⟩⟩ | ⟨⟨e1⟩⟩
  · exact (isSmallQuasiCentroid_congr e0).mpr (isSmallQuasiCentroid_z2Zero ℂ)
  · exact (isSmallQuasiCentroid_congr e1).mpr isSmallQuasiCentroid_z2One

/-- Standard-axiom disproof of the false matrix and dimension claims in `Theorem 4.2`
(`main.tex:497-526`) and `Corollary 4.3` (`main.tex:527-530`): on `z2One ℂ`, `a₁₁ = a₂₂` and
`a₁₂ = 0` fail and `dim QΓ(Z₂¹) = 3 ≠ 2`, while `z2Zero ℂ` has `dim QΓ(Z₂⁰) = 4 ≠ 2`. -/
theorem thm_4_2_and_cor_4_3_disproof :
    (Nontrivial (algRing (z2One ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z2One ℂ)) ∧
      IsZinbielNilpotent (z2One ℂ)) ∧
    (∃ φ ∈ zinbielQuasiCentroid (z2One ℂ),
      endMatrixEquiv (z2One ℂ) φ 0 0 ≠ endMatrixEquiv (z2One ℂ) φ 1 1) ∧
    (∃ φ ∈ zinbielQuasiCentroid (z2One ℂ), endMatrixEquiv (z2One ℂ) φ 1 0 ≠ 0) ∧
    ((endMatrixEquiv (z2One ℂ)).symm (Matrix.single 0 1 1) ∉ zinbielQuasiCentroid (z2One ℂ)) ∧
    (Module.finrank ℂ (zinbielQuasiCentroid (z2One ℂ)) = 3 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z2One ℂ)) ≠ 2) ∧
    (Nontrivial (algRing (z2Zero ℂ)) ∧ IsZinbielNilpotent (z2Zero ℂ) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z2Zero ℂ)) = 4 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z2Zero ℂ)) ≠ 2) ∧
    (¬ ∀ Z : ZinbielAlgebra ℂ (Fin 2 → ℂ),
      Nontrivial (algRing Z) → NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z → Module.finrank ℂ (zinbielQuasiCentroid Z) = 2) := by
  have h1 : Nontrivial (algRing (z2One ℂ)) ∧
      NonAssocAlgebra.IsNonZeroMul (algRing (z2One ℂ)) ∧ IsZinbielNilpotent (z2One ℂ) :=
    ⟨(LinearMap.toBilinAlg (z2One ℂ).prec).symm.toEquiv.nontrivial, isNonZeroMul_z2One ℂ,
      (isZinbielNilpotent_iff _).mpr ⟨3, by omega, zinbielPower_z2One_three ℂ⟩⟩
  refine ⟨h1,
    ⟨(endMatrixEquiv (z2One ℂ)).symm (Matrix.of ![![1, 0], ![0, 0]]),
      (mem_zinbielQuasiCentroid_z2One_iff ℂ).mpr (by simp), by simp⟩,
    ⟨(endMatrixEquiv (z2One ℂ)).symm (Matrix.of ![![0, 0], ![1, 0]]),
      (mem_zinbielQuasiCentroid_z2One_iff ℂ).mpr (by simp), by simp⟩,
    by rw [mem_zinbielQuasiCentroid_z2One_iff]; simp [Matrix.single],
    ⟨finrank_zinbielQuasiCentroid_z2One, by rw [finrank_zinbielQuasiCentroid_z2One]; omega⟩,
    ⟨(LinearMap.toBilinAlg (z2Zero ℂ).prec).symm.toEquiv.nontrivial,
      isZinbielNilpotent_z2Zero ℂ, finrank_zinbielQuasiCentroid_z2Zero,
      by rw [finrank_zinbielQuasiCentroid_z2Zero]; omega⟩, fun hall ↦ ?_⟩
  have h2 := hall (z2One ℂ) h1.1 h1.2.1 h1.2.2
  rw [finrank_zinbielQuasiCentroid_z2One] at h2; omega

end TwoDimQuasiCentroids

section ThreeDimQuasiCentroids

/-- `QΓ(Z₃¹) = End(Z₃¹)` over any commutative ring `R`. -/
theorem zinbielQuasiCentroid_z3One (R : Type*) [CommRing R] :
    zinbielQuasiCentroid (z3One R) = ⊤ := by
  rw [eq_top_iff]; intro φ _
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec (fun x y ↦ z3One_prec_apply R x y)]
  intro i j k; simp

/-- `C_d(Z₃¹) = End(Z₃¹)` over any commutative ring `R`. -/
theorem zinbielCentralDeriv_z3One (R : Type*) [CommRing R] :
    zinbielCentralDeriv (z3One R) = ⊤ :=
  (isSmallQuasiCentroid_of_zero_mul (z3One R) fun x y ↦ by ext k; simp).1

/-- `dim QΓ(Z₃¹) = 9` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z3One :
    Module.finrank ℂ (zinbielQuasiCentroid (z3One ℂ)) = 9 := by
  rw [zinbielQuasiCentroid_z3One ℂ, finrank_top,
    (endMatrixEquiv (z3One ℂ)).toLinearEquiv.finrank_eq, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self]

/-- `Z₃¹` is decomposable (`U = ℂ e₀`, `V = span {e₁, e₂}`). -/
theorem not_isIndecomposable_z3One : ¬ IsIndecomposable (z3One ℂ) := by
  rw [isIndecomposable_iff, not_not]
  let U := LinearMap.ker (coordProj (z3One ℂ) 1) ⊓ LinearMap.ker (coordProj (z3One ℂ) 2)
  let V := LinearMap.ker (coordProj (z3One ℂ) 0)
  have hz : ∀ x y : algRing (z3One ℂ), x * y = 0 := fun x y ↦ by ext k; simp
  have hideal (W : Submodule ℂ (algRing (z3One ℂ))) : IsZinbielIdeal (z3One ℂ) W :=
    ⟨fun _ _ _ ↦ by rw [hz]; exact W.zero_mem, fun _ _ _ ↦ by rw [hz]; exact W.zero_mem⟩
  exact ⟨U, V, hideal U, hideal V, basis_ne_bot_of_mem 0 (by simp [U, coordProj]),
    basis_ne_bot_of_mem 1 (by simp [V, coordProj]),
    fin3_isCompl_ker (z3One ℂ) (by decide) (by decide) (by decide)⟩

/-- `Z₃¹` satisfies `IsSmallQuasiCentroid` over any commutative ring `R`. -/
theorem isSmallQuasiCentroid_z3One (R : Type*) [CommRing R] :
    IsSmallQuasiCentroid (z3One R) :=
  (isSmallQuasiCentroid_of_zero_mul (z3One R) fun x y ↦ by ext k; simp).2

/-- Exact matrix characterization of `QΓ(Z₃²)`: `M 0 1 = 0 ∧ M 0 2 = 0`. -/
theorem mem_zinbielQuasiCentroid_z3Two_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z3Two R))} :
    φ ∈ zinbielQuasiCentroid (z3Two R) ↔
      endMatrixEquiv (z3Two R) φ 0 1 = 0 ∧ endMatrixEquiv (z3Two R) φ 0 2 = 0 := by
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec (fun x y ↦ z3Two_prec_apply R x y)]
  constructor
  · intro h; simp_rw [Fin.sum_univ_three] at h
    exact ⟨by simpa [-endMatrixEquiv_apply] using h 0 1 2,
      by simpa [-endMatrixEquiv_apply] using h 0 2 2⟩
  · rintro ⟨h01, h02⟩ i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_rw [Fin.sum_univ_three] <;> simp [-endMatrixEquiv_apply, h01, h02]

/-- Exact matrix characterization of `C_d(Z₃²)`: `M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0`. -/
theorem mem_zinbielCentralDeriv_z3Two_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z3Two R))} :
    φ ∈ zinbielCentralDeriv (z3Two R) ↔
      endMatrixEquiv (z3Two R) φ 0 0 = 0 ∧ endMatrixEquiv (z3Two R) φ 0 1 = 0 ∧
        endMatrixEquiv (z3Two R) φ 0 2 = 0 := by
  rw [mem_zinbielCentralDeriv_endMatrixEquiv_iff_of_prec (fun x y ↦ z3Two_prec_apply R x y)]
  constructor
  · intro h; simp_rw [Fin.sum_univ_three] at h
    exact ⟨by simpa [-endMatrixEquiv_apply] using (h 0 0 2).1,
      by simpa [-endMatrixEquiv_apply] using (h 1 0 2).1,
      by simpa [-endMatrixEquiv_apply] using (h 2 0 2).1⟩
  · rintro ⟨h00, h01, h02⟩ i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_rw [Fin.sum_univ_three] <;> simp [-endMatrixEquiv_apply, h00, h01, h02]

/-- `dim QΓ(Z₃²) = 7` over `ℂ` (refuting `dim = 6` in `Theorem 4.5`). -/
theorem finrank_zinbielQuasiCentroid_z3Two :
    Module.finrank ℂ (zinbielQuasiCentroid (z3Two ℂ)) = 7 := by
  let L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun M := ![M 0 1, M 0 2]
      map_add' A B := by ext i; fin_cases i <;> simp
      map_smul' r A := by ext i; fin_cases i <;> simp }
  refine finrank_eq_sub_of_ker (z3Two ℂ) (zinbielQuasiCentroid (z3Two ℂ)) L
    (fun φ ↦ by
      rw [mem_zinbielQuasiCentroid_z3Two_iff]
      exact ⟨fun ⟨h01, h02⟩ ↦ by ext i; fin_cases i <;> simp [L, h01, h02],
        fun h ↦ ⟨by simpa [L] using congrFun h 0, by simpa [L] using congrFun h 1⟩⟩)
    (fun v ↦ ⟨v 0 • Matrix.single 0 1 1 + v 1 • Matrix.single 0 2 1, by
      ext i; fin_cases i <;> simp [L, Matrix.single]⟩)

/-- `Z₃²` is decomposable (`U = span {e₀, e₂}`, `V = span {e₁}`). -/
theorem not_isIndecomposable_z3Two : ¬ IsIndecomposable (z3Two ℂ) := by
  rw [isIndecomposable_iff, not_not]
  let U := LinearMap.ker (coordProj (z3Two ℂ) 1)
  let V := LinearMap.ker (coordProj (z3Two ℂ) 0) ⊓ LinearMap.ker (coordProj (z3Two ℂ) 2)
  have hU : IsZinbielIdeal (z3Two ℂ) U :=
    ⟨fun _ _ _ ↦ by simp [U, coordProj], fun _ _ _ ↦ by simp [U, coordProj]⟩
  have hV : IsZinbielIdeal (z3Two ℂ) V :=
    ⟨fun a x hx ↦ by
        have hx0 : x.val 0 = 0 := by simpa [V, coordProj] using hx.1
        simp [V, coordProj, Fin.sum_univ_three, hx0],
     fun x hx a ↦ by
        have hx0 : x.val 0 = 0 := by simpa [V, coordProj] using hx.1
        simp [V, coordProj, Fin.sum_univ_three, hx0]⟩
  exact ⟨U, V, hU, hV, basis_ne_bot_of_mem 0 (by simp [U, coordProj]),
    basis_ne_bot_of_mem 1 (by simp [V, coordProj]),
    (fin3_isCompl_ker (z3Two ℂ) (by decide) (by decide) (by decide)).symm⟩

private theorem isSmallQuasiCentroid_of_not_isIndecomposable_finrank_three {K A : Type*}
    [Field K] [NeZero (2 : K)] [AddCommGroup A] [Module K A] [Module.Finite K A]
    (Z : ZinbielAlgebra K A) (hdim : Module.finrank K (algRing Z) = 3)
    (hdec : ¬ IsIndecomposable Z) : IsSmallQuasiCentroid Z := by
  have hfinZ : Module.Finite K (algRing Z) := Module.Finite.equiv (LinearMap.toBilinAlg Z.prec)
  have hntZ : Nontrivial (algRing Z) := (Module.finrank_pos_iff (R := K)).mp (by rw [hdim]; omega)
  rw [isSmallQuasiCentroid_iff]
  intro m U hI hne hind hsup htop i
  have hm2 : 2 ≤ m := by
    by_contra hm
    have hm_lt : m < 2 := Nat.lt_of_not_ge hm
    interval_cases m
    · exact Fin.elim0 i
    · have hU0 : U 0 = ⊤ := le_antisymm le_top (htop ▸ iSup_le fun k ↦ by rw [Fin.eq_zero k])
      let e0 : ZinbielEquiv (idealZinbiel Z (hI 0)) Z :=
        { toFun x := x.1.1
          invFun x := LinearMap.toBilinAlg (idealZinbiel Z (hI 0)).prec
            ⟨x, hU0.symm ▸ Submodule.mem_top⟩
          left_inv x := by ext; simp [LinearMap.toBilinAlg_val]
          right_inv x := by simp [LinearMap.toBilinAlg_val]
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          map_mul' x y := LinearMap.BilinAlg.ext
            (congrArg LinearMap.BilinAlg.val (idealZinbiel_mul_val Z (hI 0) x y)) }
      exact hdec ((isIndecomposable_congr e0).mp (hind 0))
  have hsum : ∑ j : Fin m, Module.finrank K (U j) = 3 := by
    have h1 := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hsup
    rwa [htop, finrank_top, hdim, eq_comm] at h1
  let j : Fin m := ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hji : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [j] at hv; split_ifs at hv <;> omega
  have hj_pos : 1 ≤ Module.finrank K (U j) := by
    have : Module.Finite K (U j) :=
      @FiniteDimensional.finiteDimensional_submodule K (algRing Z) _ _ _ hfinZ (U j)
    exact (Module.finrank_pos_iff (R := K)).mpr (Submodule.nontrivial_iff_ne_bot.mpr (hne j))
  have hle_sum : Module.finrank K (U i) + Module.finrank K (U j) ≤
      ∑ k : Fin m, Module.finrank K (U k) := by
    have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ Module.finrank K (U k))
      (Finset.subset_univ ({i, j} : Finset (Fin m)))
    rwa [Finset.sum_pair hji.symm] at hle
  rw [hsum] at hle_sum
  exact isSmallQuasiCentroidIndec_ideal_of_finrank_le_two Z (hI i) (by omega)

/-- `Z₃²` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.5`
and `Corollary 4.6`). -/
theorem isSmallQuasiCentroid_z3Two : IsSmallQuasiCentroid (z3Two ℂ) :=
  isSmallQuasiCentroid_of_not_isIndecomposable_finrank_three (z3Two ℂ)
    (by rw [← (LinearMap.toBilinAlg (z3Two ℂ).prec).finrank_eq, Module.finrank_fin_fun])
    not_isIndecomposable_z3Two

/-- Exact matrix characterization of `QΓ(Z₃³)`: `M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 1 0 = M 0 1`. -/
theorem mem_zinbielQuasiCentroid_z3Three_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z3Three R))} :
    φ ∈ zinbielQuasiCentroid (z3Three R) ↔
      endMatrixEquiv (z3Three R) φ 0 2 = 0 ∧ endMatrixEquiv (z3Three R) φ 1 2 = 0 ∧
        endMatrixEquiv (z3Three R) φ 1 0 = endMatrixEquiv (z3Three R) φ 0 1 := by
  rw [mem_zinbielQuasiCentroid_endMatrixEquiv_iff_of_prec (fun x y ↦ z3Three_prec_apply R x y)]
  constructor
  · intro h; simp_rw [Fin.sum_univ_three] at h
    have h01 : endMatrixEquiv (z3Three R) φ 0 1 + -endMatrixEquiv (z3Three R) φ 1 0 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 1 2
    exact ⟨by simpa [-endMatrixEquiv_apply] using h 0 2 2,
      by simpa [-endMatrixEquiv_apply] using h 1 2 2, by linear_combination -h01⟩
  · rintro ⟨h02, h12, h10⟩ i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_rw [Fin.sum_univ_three] <;> simp [-endMatrixEquiv_apply, h02, h12, h10]

/-- Exact matrix characterization of `C_d(Z₃³)`: rows `0` and `1` are zero. -/
theorem mem_zinbielCentralDeriv_z3Three_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z3Three R))} :
    φ ∈ zinbielCentralDeriv (z3Three R) ↔
      endMatrixEquiv (z3Three R) φ 0 0 = 0 ∧ endMatrixEquiv (z3Three R) φ 0 1 = 0 ∧
        endMatrixEquiv (z3Three R) φ 0 2 = 0 ∧ endMatrixEquiv (z3Three R) φ 1 0 = 0 ∧
        endMatrixEquiv (z3Three R) φ 1 1 = 0 ∧ endMatrixEquiv (z3Three R) φ 1 2 = 0 := by
  refine mem_zinbielCentralDeriv_fin3_rows01_iff (fun x y ↦ z3Three_prec_apply R x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have r0 (j : Fin 3) : endMatrixEquiv (z3Three R) φ 0 j = 0 := by
    have hj := (h j 0 2).1; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  have r1 (j : Fin 3) : endMatrixEquiv (z3Three R) φ 1 j = 0 := by
    have hj := (h j 1 2).1; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  exact ⟨r0 0, r0 1, r0 2, r1 0, r1 1, r1 2⟩

/-- `dim QΓ(Z₃³) = 6` over `ℂ` (refuting `dim = 4` in `Theorem 4.5`). -/
theorem finrank_zinbielQuasiCentroid_z3Three :
    Module.finrank ℂ (zinbielQuasiCentroid (z3Three ℂ)) = 6 := by
  let L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun M := ![M 0 2, M 1 2, M 1 0 - M 0 1]
      map_add' A B := by ext i; fin_cases i <;> simp; ring
      map_smul' r A := by ext i; fin_cases i <;> simp; ring }
  refine finrank_eq_sub_of_ker (z3Three ℂ) (zinbielQuasiCentroid (z3Three ℂ)) L
    (fun φ ↦ by
      rw [mem_zinbielQuasiCentroid_z3Three_iff]
      exact ⟨fun ⟨h02, h12, h10⟩ ↦ by ext i; fin_cases i <;> simp [L, h02, h12, h10],
        fun h ↦ ⟨by simpa [L] using congrFun h 0, by simpa [L] using congrFun h 1,
          sub_eq_zero.mp (by simpa [L] using congrFun h 2)⟩⟩)
    (fun v ↦ ⟨v 0 • Matrix.single 0 2 1 + v 1 • Matrix.single 1 2 1 + v 2 • Matrix.single 1 0 1,
      by ext i; fin_cases i <;> simp [L, Matrix.single]⟩)

/-- `Z₃³` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z3Three : IsIndecomposable (z3Three ℂ) := by
  refine isIndecomposable_of_fin3_out2 (z3Three_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk])
    (fun _ _ ↦ by simp) fun w hw ↦ ?_
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  exact ⟨by simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Three ℂ) ↦ x.val 2) (hw (structBasis (z3Three ℂ) 0)).1,
    by simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Three ℂ) ↦ x.val 2) (hw (structBasis (z3Three ℂ) 1)).1⟩

/-- `Z₃³` does NOT have small quasi-centroid (refuting "small" in `Theorem 4.5` and
`Corollary 4.6`). -/
theorem not_isSmallQuasiCentroid_z3Three : ¬ IsSmallQuasiCentroid (z3Three ℂ) := by
  rw [isSmallQuasiCentroid_iff_of_isIndecomposable (z3Three ℂ) isIndecomposable_z3Three,
    isSmallQuasiCentroidIndec_iff]
  intro hle
  let φ : Module.End ℂ (algRing (z3Three ℂ)) :=
    (endMatrixEquiv (z3Three ℂ)).symm (Matrix.single 0 0 1)
  have hφ : φ ∈ zinbielQuasiCentroid (z3Three ℂ) :=
    (mem_zinbielQuasiCentroid_z3Three_iff ℂ).mpr (by simp [φ, Matrix.single])
  rcases Submodule.mem_sup.mp (hle hφ) with ⟨ψ, hψ, θ, hθ, hsum⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hθ
  have hψ_rows := (mem_zinbielCentralDeriv_z3Three_iff ℂ).mp hψ
  have heq : ψ = φ - c • LinearMap.id := eq_sub_of_add_eq hsum
  have h00 := congrArg (fun f ↦ endMatrixEquiv (z3Three ℂ) f 0 0) heq
  have h11 := congrArg (fun f ↦ endMatrixEquiv (z3Three ℂ) f 1 1) heq
  rw [hψ_rows.1, endMatrixEquiv_sub_smul_id] at h00
  rw [hψ_rows.2.2.2.2.1, endMatrixEquiv_sub_smul_id] at h11
  have h00' : (0 : ℂ) = 1 - c := by simpa [φ, Matrix.single] using h00
  have h11' : (0 : ℂ) = 0 - c := by simpa [φ, Matrix.single] using h11
  exact zero_ne_one (by linear_combination h00' - h11')

private theorem finrank_eq_four_of_rows01 {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)}
    (hiff : ∀ φ : Module.End ℂ (algRing Z), φ ∈ zinbielQuasiCentroid Z ↔
      endMatrixEquiv Z φ 0 1 = 0 ∧ endMatrixEquiv Z φ 0 2 = 0 ∧
        endMatrixEquiv Z φ 1 0 = 0 ∧ endMatrixEquiv Z φ 1 2 = 0 ∧
        endMatrixEquiv Z φ 1 1 = endMatrixEquiv Z φ 0 0) :
    Module.finrank ℂ (zinbielQuasiCentroid Z) = 4 := by
  let L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun M := ![M 0 1, M 0 2, M 1 0, M 1 2, M 1 1 - M 0 0]
      map_add' A B := by ext i; fin_cases i <;> simp; ring
      map_smul' r A := by ext i; fin_cases i <;> simp; ring }
  refine finrank_eq_sub_of_ker Z (zinbielQuasiCentroid Z) L
    (fun φ ↦ by
      rw [hiff]
      exact ⟨fun ⟨h01, h02, h10, h12, h11⟩ ↦ by
        ext i; fin_cases i <;> simp [L, h01, h02, h10, h12, h11],
        fun h ↦ ⟨by simpa [L] using congrFun h 0, by simpa [L] using congrFun h 1,
          by simpa [L] using congrFun h 2, by simpa [L] using congrFun h 3,
          sub_eq_zero.mp (by simpa [L] using congrFun h 4)⟩⟩)
    (fun v ↦ ⟨v 0 • Matrix.single 0 1 1 + v 1 • Matrix.single 0 2 1 +
      v 2 • Matrix.single 1 0 1 + v 3 • Matrix.single 1 2 1 + v 4 • Matrix.single 1 1 1,
      by ext i; fin_cases i <;> simp [L, Matrix.single]⟩)

/-- Exact matrix characterization of `QΓ(Z₃⁴)` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z3Four_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z3Four K))} :
    φ ∈ zinbielQuasiCentroid (z3Four K) ↔
      endMatrixEquiv (z3Four K) φ 0 1 = 0 ∧ endMatrixEquiv (z3Four K) φ 0 2 = 0 ∧
        endMatrixEquiv (z3Four K) φ 1 0 = 0 ∧ endMatrixEquiv (z3Four K) φ 1 2 = 0 ∧
        endMatrixEquiv (z3Four K) φ 1 1 = endMatrixEquiv (z3Four K) φ 0 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h2inv := mul_inv_cancel₀ h2
  refine mem_zinbielQuasiCentroid_fin3_rows01_iff (fun x y ↦ z3Four_prec_apply K x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have h11 : -(2 : K)⁻¹ * endMatrixEquiv (z3Four K) φ 0 1 -
      endMatrixEquiv (z3Four K) φ 0 1 * (2 : K)⁻¹ = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 1 1 2
  have h02 : endMatrixEquiv (z3Four K) φ 0 2 * (2 : K)⁻¹ = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 2 1 2
  have h00 : (2 : K)⁻¹ * endMatrixEquiv (z3Four K) φ 1 0 +
      endMatrixEquiv (z3Four K) φ 1 0 * (2 : K)⁻¹ = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 0 0 2
  have h12 : (2 : K)⁻¹ * endMatrixEquiv (z3Four K) φ 1 2 = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 0 2 2
  have h01 : (2 : K)⁻¹ * endMatrixEquiv (z3Four K) φ 1 1 -
      endMatrixEquiv (z3Four K) φ 0 0 * (2 : K)⁻¹ = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 0 1 2
  exact ⟨by linear_combination -h11 - endMatrixEquiv (z3Four K) φ 0 1 * h2inv,
    by linear_combination 2 * h02 - endMatrixEquiv (z3Four K) φ 0 2 * h2inv,
    by linear_combination h00 - endMatrixEquiv (z3Four K) φ 1 0 * h2inv,
    by linear_combination 2 * h12 - endMatrixEquiv (z3Four K) φ 1 2 * h2inv,
    by linear_combination 2 * h01 -
      (endMatrixEquiv (z3Four K) φ 1 1 - endMatrixEquiv (z3Four K) φ 0 0) * h2inv⟩

/-- Exact matrix characterization of `C_d(Z₃⁴)` over `K` (`2 ≠ 0`): rows `0` and `1` are zero. -/
theorem mem_zinbielCentralDeriv_z3Four_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z3Four K))} :
    φ ∈ zinbielCentralDeriv (z3Four K) ↔
      endMatrixEquiv (z3Four K) φ 0 0 = 0 ∧ endMatrixEquiv (z3Four K) φ 0 1 = 0 ∧
        endMatrixEquiv (z3Four K) φ 0 2 = 0 ∧ endMatrixEquiv (z3Four K) φ 1 0 = 0 ∧
        endMatrixEquiv (z3Four K) φ 1 1 = 0 ∧ endMatrixEquiv (z3Four K) φ 1 2 = 0 := by
  have h2inv := mul_inv_cancel₀ (NeZero.ne (2 : K))
  refine mem_zinbielCentralDeriv_fin3_rows01_iff (fun x y ↦ z3Four_prec_apply K x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have r0 (j : Fin 3) : endMatrixEquiv (z3Four K) φ 0 j = 0 := by
    have hj := (h j 1 2).1; simp_rw [Fin.sum_univ_three] at hj
    simp [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero] at hj
    linear_combination 2 * hj - endMatrixEquiv (z3Four K) φ 0 j * h2inv
  have r1 (j : Fin 3) : endMatrixEquiv (z3Four K) φ 1 j = 0 := by
    have hj := (h j 0 2).1; simp_rw [Fin.sum_univ_three] at hj
    simp [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero] at hj
    linear_combination 2 * hj - endMatrixEquiv (z3Four K) φ 1 j * h2inv
  exact ⟨r0 0, r0 1, r0 2, r1 0, r1 1, r1 2⟩

/-- `dim QΓ(Z₃⁴) = 4` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z3Four :
    Module.finrank ℂ (zinbielQuasiCentroid (z3Four ℂ)) = 4 :=
  finrank_eq_four_of_rows01 fun _ ↦ mem_zinbielQuasiCentroid_z3Four_iff ℂ

/-- `Z₃⁴` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z3Four : IsIndecomposable (z3Four ℂ) := by
  refine isIndecomposable_of_fin3_out2 (z3Four_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk])
    (fun _ _ ↦ by simp) fun w hw ↦ ?_
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  have h0 := congrArg (fun x : algRing (z3Four ℂ) ↦ x.val 2) (hw (structBasis (z3Four ℂ) 1)).1
  have h1 := congrArg (fun x : algRing (z3Four ℂ) ↦ x.val 2) (hw (structBasis (z3Four ℂ) 0)).1
  exact ⟨by simpa [Fin.sum_univ_three] using h0, by simpa [Fin.sum_univ_three] using h1⟩

/-- `Z₃⁴` satisfies `IsSmallQuasiCentroidIndec` over any field `K` (`2 ≠ 0`). -/
theorem isSmallQuasiCentroidIndec_z3Four (K : Type*) [Field K] [NeZero (2 : K)] :
    IsSmallQuasiCentroidIndec (z3Four K) :=
  isSmallQuasiCentroidIndec_of_rows01 (z3Four K)
    (fun _ ↦ (mem_zinbielQuasiCentroid_z3Four_iff K).mp)
    (fun _ a b c d e f ↦ (mem_zinbielCentralDeriv_z3Four_iff K).mpr ⟨a, b, c, d, e, f⟩)

/-- `Z₃⁴` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.5`
and `Corollary 4.6`). -/
theorem isSmallQuasiCentroid_z3Four : IsSmallQuasiCentroid (z3Four ℂ) :=
  (isSmallQuasiCentroid_iff_of_isIndecomposable (z3Four ℂ) isIndecomposable_z3Four).mpr
    (isSmallQuasiCentroidIndec_z3Four ℂ)

/-- Exact matrix characterization of `QΓ(Z₃⁵)`. -/
theorem mem_zinbielQuasiCentroid_z3Five_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z3Five R))} :
    φ ∈ zinbielQuasiCentroid (z3Five R) ↔
      endMatrixEquiv (z3Five R) φ 0 1 = 0 ∧ endMatrixEquiv (z3Five R) φ 0 2 = 0 ∧
        endMatrixEquiv (z3Five R) φ 1 0 = 0 ∧ endMatrixEquiv (z3Five R) φ 1 2 = 0 ∧
        endMatrixEquiv (z3Five R) φ 1 1 = endMatrixEquiv (z3Five R) φ 0 0 := by
  refine mem_zinbielQuasiCentroid_fin3_rows01_iff (fun x y ↦ z3Five_prec_apply R x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  simp_rw [Fin.sum_univ_three] at h
  have h10 : endMatrixEquiv (z3Five R) φ 0 0 - endMatrixEquiv (z3Five R) φ 1 1 = 0 := by
    simpa [-endMatrixEquiv_apply, sub_eq_add_neg] using h 1 0 2
  exact ⟨by simpa [-endMatrixEquiv_apply] using h 1 1 2,
    by simpa [-endMatrixEquiv_apply] using h 1 2 2,
    neg_eq_zero.mp (by simpa [-endMatrixEquiv_apply] using h 0 0 2),
    neg_eq_zero.mp (by simpa [-endMatrixEquiv_apply] using h 2 0 2),
    by linear_combination -h10⟩

/-- Exact matrix characterization of `C_d(Z₃⁵)`: rows `0` and `1` are zero. -/
theorem mem_zinbielCentralDeriv_z3Five_iff (R : Type*) [CommRing R]
    {φ : Module.End R (algRing (z3Five R))} :
    φ ∈ zinbielCentralDeriv (z3Five R) ↔
      endMatrixEquiv (z3Five R) φ 0 0 = 0 ∧ endMatrixEquiv (z3Five R) φ 0 1 = 0 ∧
        endMatrixEquiv (z3Five R) φ 0 2 = 0 ∧ endMatrixEquiv (z3Five R) φ 1 0 = 0 ∧
        endMatrixEquiv (z3Five R) φ 1 1 = 0 ∧ endMatrixEquiv (z3Five R) φ 1 2 = 0 := by
  refine mem_zinbielCentralDeriv_fin3_rows01_iff (fun x y ↦ z3Five_prec_apply R x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have r0 (j : Fin 3) : endMatrixEquiv (z3Five R) φ 0 j = 0 := by
    have hj := (h 1 j 2).2; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  have r1 (j : Fin 3) : endMatrixEquiv (z3Five R) φ 1 j = 0 := by
    have hj := (h j 0 2).1; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  exact ⟨r0 0, r0 1, r0 2, r1 0, r1 1, r1 2⟩

/-- `dim QΓ(Z₃⁵) = 4` over `ℂ` (refuting `dim = 8` in `Theorem 4.5`). -/
theorem finrank_zinbielQuasiCentroid_z3Five :
    Module.finrank ℂ (zinbielQuasiCentroid (z3Five ℂ)) = 4 :=
  finrank_eq_four_of_rows01 fun _ ↦ mem_zinbielQuasiCentroid_z3Five_iff ℂ

/-- `Z₃⁵` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z3Five : IsIndecomposable (z3Five ℂ) := by
  refine isIndecomposable_of_fin3_out2 (z3Five_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk])
    (fun _ _ ↦ by simp) fun w hw ↦ ?_
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  exact ⟨by simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Five ℂ) ↦ x.val 2) (hw (structBasis (z3Five ℂ) 1)).2,
    by simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Five ℂ) ↦ x.val 2) (hw (structBasis (z3Five ℂ) 0)).1⟩

/-- `Z₃⁵` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R`. -/
theorem isSmallQuasiCentroidIndec_z3Five (R : Type*) [CommRing R] :
    IsSmallQuasiCentroidIndec (z3Five R) :=
  isSmallQuasiCentroidIndec_of_rows01 (z3Five R)
    (fun _ ↦ (mem_zinbielQuasiCentroid_z3Five_iff R).mp)
    (fun _ a b c d e f ↦ (mem_zinbielCentralDeriv_z3Five_iff R).mpr ⟨a, b, c, d, e, f⟩)

/-- `Z₃⁵` satisfies `IsSmallQuasiCentroid` over `ℂ` (refuting "not small" in `Theorem 4.5`
and `Corollary 4.6`). -/
theorem isSmallQuasiCentroid_z3Five : IsSmallQuasiCentroid (z3Five ℂ) :=
  (isSmallQuasiCentroid_iff_of_isIndecomposable (z3Five ℂ) isIndecomposable_z3Five).mpr
    (isSmallQuasiCentroidIndec_z3Five ℂ)

/-- Exact matrix characterization of `QΓ(Z₃⁶(λ))` for EVERY `λ : R` (including `λ = 0`). -/
theorem mem_zinbielQuasiCentroid_z3Six_iff (R : Type*) [CommRing R] (lam : R)
    {φ : Module.End R (algRing (z3Six R lam))} :
    φ ∈ zinbielQuasiCentroid (z3Six R lam) ↔
      endMatrixEquiv (z3Six R lam) φ 0 1 = 0 ∧ endMatrixEquiv (z3Six R lam) φ 0 2 = 0 ∧
        endMatrixEquiv (z3Six R lam) φ 1 0 = 0 ∧ endMatrixEquiv (z3Six R lam) φ 1 2 = 0 ∧
        endMatrixEquiv (z3Six R lam) φ 1 1 = endMatrixEquiv (z3Six R lam) φ 0 0 := by
  refine mem_zinbielQuasiCentroid_fin3_rows01_iff (fun x y ↦ z3Six_prec_apply R lam x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have e10 : endMatrixEquiv (z3Six R lam) φ 1 0 = 0 := by
    simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
  have h10 : -endMatrixEquiv (z3Six R lam) φ 0 1 +
      lam * endMatrixEquiv (z3Six R lam) φ 1 0 = 0 := by
    simpa [-endMatrixEquiv_apply, Fin.sum_univ_three, sub_eq_add_neg] using h 1 0 2
  have e01 : endMatrixEquiv (z3Six R lam) φ 0 1 = 0 := by
    linear_combination -h10 + lam * e10
  have e02 : endMatrixEquiv (z3Six R lam) φ 0 2 = 0 := by
    simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 2 0 2
  have e12 : endMatrixEquiv (z3Six R lam) φ 1 2 = 0 := by
    simpa [-endMatrixEquiv_apply, Fin.sum_univ_three, e02] using h 0 2 2
  have h01 : -endMatrixEquiv (z3Six R lam) φ 0 0 + endMatrixEquiv (z3Six R lam) φ 1 1 = 0 := by
    simpa [-endMatrixEquiv_apply, Fin.sum_univ_three, e10, e01, sub_eq_add_neg] using h 0 1 2
  exact ⟨e01, e02, e10, e12, by linear_combination h01⟩

/-- Exact matrix characterization of `C_d(Z₃⁶(λ))`: rows `0` and `1` are zero. -/
theorem mem_zinbielCentralDeriv_z3Six_iff (R : Type*) [CommRing R] (lam : R)
    {φ : Module.End R (algRing (z3Six R lam))} :
    φ ∈ zinbielCentralDeriv (z3Six R lam) ↔
      endMatrixEquiv (z3Six R lam) φ 0 0 = 0 ∧ endMatrixEquiv (z3Six R lam) φ 0 1 = 0 ∧
        endMatrixEquiv (z3Six R lam) φ 0 2 = 0 ∧ endMatrixEquiv (z3Six R lam) φ 1 0 = 0 ∧
        endMatrixEquiv (z3Six R lam) φ 1 1 = 0 ∧ endMatrixEquiv (z3Six R lam) φ 1 2 = 0 := by
  refine mem_zinbielCentralDeriv_fin3_rows01_iff (fun x y ↦ z3Six_prec_apply R lam x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have r0 (j : Fin 3) : endMatrixEquiv (z3Six R lam) φ 0 j = 0 := by
    have hj := (h j 0 2).1; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  have r1 (j : Fin 3) : endMatrixEquiv (z3Six R lam) φ 1 j = 0 := by
    have hj := (h 0 j 2).2; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply, r0 j] using hj
  exact ⟨r0 0, r0 1, r0 2, r1 0, r1 1, r1 2⟩

/-- `dim QΓ(Z₃⁶(λ)) = 4` for all `λ : ℂ` (including `λ = 0`, refuting `dim = 5` in
`Theorem 4.5`). -/
theorem finrank_zinbielQuasiCentroid_z3Six (lam : ℂ) :
    Module.finrank ℂ (zinbielQuasiCentroid (z3Six ℂ lam)) = 4 :=
  finrank_eq_four_of_rows01 fun _ ↦ mem_zinbielQuasiCentroid_z3Six_iff ℂ lam

/-- `Z₃⁶(λ)` is indecomposable over `ℂ` for all `λ : ℂ`. -/
theorem isIndecomposable_z3Six (lam : ℂ) : IsIndecomposable (z3Six ℂ lam) := by
  refine isIndecomposable_of_fin3_out2 (z3Six_prec_apply ℂ lam) (fun _ _ _ hk ↦ by simp [hk])
    (fun _ _ ↦ by simp) fun w hw ↦ ?_
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  have h0 : w.val 0 = 0 := by
    simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Six ℂ lam) ↦ x.val 2) (hw (structBasis (z3Six ℂ lam) 0)).1
  have h1 : w.val 1 = 0 := by
    simpa [Fin.sum_univ_three, h0] using
      congrArg (fun x : algRing (z3Six ℂ lam) ↦ x.val 2) (hw (structBasis (z3Six ℂ lam) 0)).2
  exact ⟨h0, h1⟩

/-- `Z₃⁶(λ)` satisfies `IsSmallQuasiCentroidIndec` over any commutative ring `R` and `λ : R`. -/
theorem isSmallQuasiCentroidIndec_z3Six (R : Type*) [CommRing R] (lam : R) :
    IsSmallQuasiCentroidIndec (z3Six R lam) :=
  isSmallQuasiCentroidIndec_of_rows01 (z3Six R lam)
    (fun _ ↦ (mem_zinbielQuasiCentroid_z3Six_iff R lam).mp)
    (fun _ a b c d e f ↦ (mem_zinbielCentralDeriv_z3Six_iff R lam).mpr ⟨a, b, c, d, e, f⟩)

/-- `Z₃⁶(λ)` satisfies `IsSmallQuasiCentroid` over `ℂ` for all `λ : ℂ` (refuting "not small" in
`Theorem 4.5` and `Corollary 4.6`). -/
theorem isSmallQuasiCentroid_z3Six (lam : ℂ) : IsSmallQuasiCentroid (z3Six ℂ lam) :=
  (isSmallQuasiCentroid_iff_of_isIndecomposable (z3Six ℂ lam) (isIndecomposable_z3Six lam)).mpr
    (isSmallQuasiCentroidIndec_z3Six ℂ lam)

/-- Exact matrix characterization of `QΓ(Z₃⁷)` over any field `K` (`2 ≠ 0`). -/
theorem mem_zinbielQuasiCentroid_z3Seven_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z3Seven K))} :
    φ ∈ zinbielQuasiCentroid (z3Seven K) ↔
      endMatrixEquiv (z3Seven K) φ 0 1 = 0 ∧ endMatrixEquiv (z3Seven K) φ 0 2 = 0 ∧
        endMatrixEquiv (z3Seven K) φ 1 0 = 0 ∧ endMatrixEquiv (z3Seven K) φ 1 2 = 0 ∧
        endMatrixEquiv (z3Seven K) φ 1 1 = endMatrixEquiv (z3Seven K) φ 0 0 := by
  have h2inv := mul_inv_cancel₀ (NeZero.ne (2 : K))
  refine mem_zinbielQuasiCentroid_fin3_rows01_iff (fun x y ↦ z3Seven_prec_apply K x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have h002 : (2 : K)⁻¹ * endMatrixEquiv (z3Seven K) φ 1 0 -
      endMatrixEquiv (z3Seven K) φ 1 0 = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 0 0 2
  have h012 : (2 : K)⁻¹ * endMatrixEquiv (z3Seven K) φ 1 1 -
      endMatrixEquiv (z3Seven K) φ 0 0 * (2 : K)⁻¹ = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 0 1 2
  have h022 : (2 : K)⁻¹ * endMatrixEquiv (z3Seven K) φ 1 2 = 0 := by
    simpa [-endMatrixEquiv_apply, -mul_eq_zero, -inv_eq_zero, Fin.sum_univ_three] using h 0 2 2
  exact ⟨by simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 1 1,
    by simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 2 1,
    by linear_combination -2 * h002 + endMatrixEquiv (z3Seven K) φ 1 0 * h2inv,
    by linear_combination 2 * h022 - endMatrixEquiv (z3Seven K) φ 1 2 * h2inv,
    by linear_combination 2 * h012 -
      (endMatrixEquiv (z3Seven K) φ 1 1 - endMatrixEquiv (z3Seven K) φ 0 0) * h2inv⟩

/-- Exact matrix characterization of `C_d(Z₃⁷)` over `K` (`2 ≠ 0`): rows `0` and `1` are zero. -/
theorem mem_zinbielCentralDeriv_z3Seven_iff (K : Type*) [Field K] [NeZero (2 : K)]
    {φ : Module.End K (algRing (z3Seven K))} :
    φ ∈ zinbielCentralDeriv (z3Seven K) ↔
      endMatrixEquiv (z3Seven K) φ 0 0 = 0 ∧ endMatrixEquiv (z3Seven K) φ 0 1 = 0 ∧
        endMatrixEquiv (z3Seven K) φ 0 2 = 0 ∧ endMatrixEquiv (z3Seven K) φ 1 0 = 0 ∧
        endMatrixEquiv (z3Seven K) φ 1 1 = 0 ∧ endMatrixEquiv (z3Seven K) φ 1 2 = 0 := by
  refine mem_zinbielCentralDeriv_fin3_rows01_iff (fun x y ↦ z3Seven_prec_apply K x y)
    (fun _ _ _ ↦ by simp) fun h ↦ ?_
  have r0 (j : Fin 3) : endMatrixEquiv (z3Seven K) φ 0 j = 0 := by
    have hj := (h j 0 1).1; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  have r1 (j : Fin 3) : endMatrixEquiv (z3Seven K) φ 1 j = 0 := by
    have hj := (h j 0 2).1; simp_rw [Fin.sum_univ_three] at hj
    simpa [-endMatrixEquiv_apply] using hj
  exact ⟨r0 0, r0 1, r0 2, r1 0, r1 1, r1 2⟩

/-- `dim QΓ(Z₃⁷) = 4` over `ℂ`. -/
theorem finrank_zinbielQuasiCentroid_z3Seven :
    Module.finrank ℂ (zinbielQuasiCentroid (z3Seven ℂ)) = 4 :=
  finrank_eq_four_of_rows01 fun _ ↦ mem_zinbielQuasiCentroid_z3Seven_iff ℂ

private theorem isZinbielNilpotent_z3Seven : IsZinbielNilpotent (z3Seven ℂ) := by
  refine (isZinbielNilpotent_iff (z3Seven ℂ)).mpr ⟨4, by omega, ?_⟩
  rw [zinbielPower_succ_of_pos (z3Seven ℂ) (by omega : 1 ≤ 3),
    zinbielPower_succ_of_pos (z3Seven ℂ) (by omega : 1 ≤ 2),
    zinbielPower_succ_of_pos (z3Seven ℂ) (by omega : 1 ≤ 1), zinbielPower_one,
    eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro _ _ w hw
  have hw0 : w.val 0 = 0 ∧ w.val 1 = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0)
      ?_ ⟨rfl, rfl⟩
      (fun _ _ _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun _ _ _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hw
    rintro _ ⟨_, _, y, hy, rfl⟩
    have hy0 : y.val 0 = 0 := Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0)
      (by rintro _ ⟨_, _, _, _, rfl⟩; simp) rfl
      (fun _ _ _ _ hu hv ↦ by simp [hu, hv]) (fun _ _ _ hu ↦ by simp [hu]) hy
    exact ⟨by simp, by simp [Fin.sum_univ_three, hy0]⟩
  rw [Submodule.mem_bot]; ext k; fin_cases k <;> simp [Fin.sum_univ_three, hw0.1, hw0.2]

/-- `Z₃⁷` is indecomposable over `ℂ`. -/
theorem isIndecomposable_z3Seven : IsIndecomposable (z3Seven ℂ) := by
  refine isIndecomposable_of_nilpotent_center_le_span (z3Seven ℂ) isZinbielNilpotent_z3Seven
    ⟨structBasis (z3Seven ℂ) 2, fin3_center_le_span_e2 (z3Seven ℂ) fun w hw ↦ ?_⟩
  rw [NonAssocAlgebra.mem_annihilator_iff] at hw
  exact ⟨by simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Seven ℂ) ↦ x.val 1) (hw (structBasis (z3Seven ℂ) 0)).1,
    by simpa [Fin.sum_univ_three] using
      congrArg (fun x : algRing (z3Seven ℂ) ↦ x.val 2) (hw (structBasis (z3Seven ℂ) 0)).1⟩

/-- `Z₃⁷` satisfies `IsSmallQuasiCentroidIndec` over any field `K` (`2 ≠ 0`). -/
theorem isSmallQuasiCentroidIndec_z3Seven (K : Type*) [Field K] [NeZero (2 : K)] :
    IsSmallQuasiCentroidIndec (z3Seven K) :=
  isSmallQuasiCentroidIndec_of_rows01 (z3Seven K)
    (fun _ ↦ (mem_zinbielQuasiCentroid_z3Seven_iff K).mp)
    (fun _ a b c d e f ↦ (mem_zinbielCentralDeriv_z3Seven_iff K).mpr ⟨a, b, c, d, e, f⟩)

/-- `Z₃⁷` satisfies `IsSmallQuasiCentroid` over `ℂ`. -/
theorem isSmallQuasiCentroid_z3Seven : IsSmallQuasiCentroid (z3Seven ℂ) :=
  (isSmallQuasiCentroid_iff_of_isIndecomposable (z3Seven ℂ) isIndecomposable_z3Seven).mpr
    (isSmallQuasiCentroidIndec_z3Seven ℂ)

/-- Sound dimension-range claim in `Corollary 4.6` (`main.tex:641`): for every 3-dimensional
complex Zinbiel algebra `Z`, `4 ≤ dim QΓ(Z) ≤ 9`. -/
theorem cor_4_6_dim_range_sound (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) :
    4 ≤ Module.finrank ℂ (zinbielQuasiCentroid Z) ∧
      Module.finrank ℂ (zinbielQuasiCentroid Z) ≤ 9 := by
  rcases zinbielEquiv_threeDim_classification Z with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨lam, _, ⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3One]; omega
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3Two]; omega
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3Three]; omega
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3Four]; omega
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3Five]; omega
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3Six lam]; omega
  · rw [finrank_zinbielQuasiCentroid_congr e, finrank_zinbielQuasiCentroid_z3Seven]; omega

private theorem fin3_nonZeroMul {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)} {γ : Fin 3 → Fin 3 → Fin 3 → ℂ}
    (hprec : ∀ x y : Fin 3 → ℂ, Z.prec x y = structBil γ x y)
    (i j k : Fin 3) (h : γ i j k ≠ 0) :
    NonAssocAlgebra.IsNonZeroMul (algRing Z) := by
  refine ⟨structBasis Z i, structBasis Z j, fun heq ↦ h ?_⟩
  have hk := congrArg (fun x : algRing Z ↦ x.val k) heq
  rwa [LinearMap.BilinAlg.mul_val, hprec, structBasis_val, structBasis_val, structBil_basis,
    LinearMap.BilinAlg.zero_val, Pi.zero_apply] at hk

/-- Standard-axiom disproof of the false matrix tables, dimensions, and smallness claims in
`Theorem 4.5` (`main.tex:541-639`) and `Corollary 4.6` (`main.tex:640-642`). -/
theorem thm_4_5_and_cor_4_6_disproof :
    (Nontrivial (algRing (z3Two ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z3Two ℂ)) ∧
      IsZinbielNilpotent (z3Two ℂ) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Two ℂ)) = 7 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Two ℂ)) ≠ 6 ∧
      IsSmallQuasiCentroid (z3Two ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Two ℂ),
        endMatrixEquiv (z3Two ℂ) φ 0 0 ≠ endMatrixEquiv (z3Two ℂ) φ 2 2)) ∧
    (Nontrivial (algRing (z3Three ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z3Three ℂ)) ∧
      IsZinbielNilpotent (z3Three ℂ) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Three ℂ)) = 6 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Three ℂ)) ≠ 4 ∧
      ¬ IsSmallQuasiCentroid (z3Three ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Three ℂ),
        endMatrixEquiv (z3Three ℂ) φ 0 0 ≠ endMatrixEquiv (z3Three ℂ) φ 1 1 ∧
        endMatrixEquiv (z3Three ℂ) φ 0 0 ≠ endMatrixEquiv (z3Three ℂ) φ 2 2) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Three ℂ),
        endMatrixEquiv (z3Three ℂ) φ 1 0 ≠ 0 ∧ endMatrixEquiv (z3Three ℂ) φ 0 1 ≠ 0)) ∧
    (Nontrivial (algRing (z3Four ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z3Four ℂ)) ∧
      IsZinbielNilpotent (z3Four ℂ) ∧
      IsSmallQuasiCentroid (z3Four ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Four ℂ),
        endMatrixEquiv (z3Four ℂ) φ 0 0 ≠ endMatrixEquiv (z3Four ℂ) φ 2 2 ∧
        endMatrixEquiv (z3Four ℂ) φ 1 1 ≠ endMatrixEquiv (z3Four ℂ) φ 1 0)) ∧
    (Nontrivial (algRing (z3Five ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z3Five ℂ)) ∧
      IsZinbielNilpotent (z3Five ℂ) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Five ℂ)) = 4 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Five ℂ)) ≠ 8 ∧
      IsSmallQuasiCentroid (z3Five ℂ) ∧
      (endMatrixEquiv (z3Five ℂ)).symm (Matrix.single 0 2 1) ∉ zinbielQuasiCentroid (z3Five ℂ)) ∧
    (Nontrivial (algRing (z3Six ℂ 0)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z3Six ℂ 0)) ∧
      IsZinbielNilpotent (z3Six ℂ 0) ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Six ℂ 0)) = 4 ∧
      Module.finrank ℂ (zinbielQuasiCentroid (z3Six ℂ 0)) ≠ 5 ∧
      (∀ lam : ℂ, IsSmallQuasiCentroid (z3Six ℂ lam)) ∧
      (endMatrixEquiv (z3Six ℂ 0)).symm (Matrix.single 0 1 1) ∉
        zinbielQuasiCentroid (z3Six ℂ 0) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Six ℂ 1),
        endMatrixEquiv (z3Six ℂ 1) φ 0 0 ≠ endMatrixEquiv (z3Six ℂ 1) φ 2 2 ∧
        endMatrixEquiv (z3Six ℂ 1) φ 1 0 ≠
          -1 * endMatrixEquiv (z3Six ℂ 1) φ 1 1 + 1 * endMatrixEquiv (z3Six ℂ 1) φ 2 2)) ∧
    (Nontrivial (algRing (z3Seven ℂ)) ∧ NonAssocAlgebra.IsNonZeroMul (algRing (z3Seven ℂ)) ∧
      IsZinbielNilpotent (z3Seven ℂ) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Seven ℂ),
        endMatrixEquiv (z3Seven ℂ) φ 2 2 ≠ endMatrixEquiv (z3Seven ℂ) φ 0 0) ∧
      (∃ φ ∈ zinbielQuasiCentroid (z3Seven ℂ), endMatrixEquiv (z3Seven ℂ) φ 2 0 ≠ 0) ∧
      (endMatrixEquiv (z3Seven ℂ)).symm (Matrix.single 0 2 1) ∉
        zinbielQuasiCentroid (z3Seven ℂ) ∧
      (endMatrixEquiv (z3Seven ℂ)).symm (Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]) ∉
        zinbielQuasiCentroid (z3Seven ℂ)) := by
  have hnt (Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)) : Nontrivial (algRing Z) :=
    (LinearMap.toBilinAlg Z.prec).symm.toEquiv.nontrivial
  have hnil {Z : ZinbielAlgebra ℂ (Fin 3 → ℂ)} {γ : Fin 3 → Fin 3 → Fin 3 → ℂ}
      (hp : ∀ x y : Fin 3 → ℂ, Z.prec x y = structBil γ x y)
      (h01 : ∀ i j k, k ≠ 2 → γ i j k = 0) (h2 : ∀ k p, γ 2 k p = 0 ∧ γ k 2 p = 0) :
      IsZinbielNilpotent Z := isZinbielNilpotent_of_fin3_out2 hp h01 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hnt _, fin3_nonZeroMul (z3Two_prec_apply ℂ) 0 0 2 (by simp),
      hnil (z3Two_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
      finrank_zinbielQuasiCentroid_z3Two, by rw [finrank_zinbielQuasiCentroid_z3Two]; omega,
      isSmallQuasiCentroid_z3Two, (endMatrixEquiv (z3Two ℂ)).symm (Matrix.single 0 0 1),
      (mem_zinbielQuasiCentroid_z3Two_iff ℂ).mpr (by simp [Matrix.single]), by simp [Matrix.single]⟩
  · refine ⟨hnt _, fin3_nonZeroMul (z3Three_prec_apply ℂ) 0 0 2 (by simp),
      hnil (z3Three_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
      finrank_zinbielQuasiCentroid_z3Three, by rw [finrank_zinbielQuasiCentroid_z3Three]; omega,
      not_isSmallQuasiCentroid_z3Three,
      ⟨(endMatrixEquiv (z3Three ℂ)).symm (Matrix.single 0 0 1),
        (mem_zinbielQuasiCentroid_z3Three_iff ℂ).mpr (by simp [Matrix.single]),
        by simp [Matrix.single]⟩,
      ⟨(endMatrixEquiv (z3Three ℂ)).symm (Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]),
        (mem_zinbielQuasiCentroid_z3Three_iff ℂ).mpr (by simp), by simp⟩⟩
  · refine ⟨hnt _, fin3_nonZeroMul (z3Four_prec_apply ℂ) 0 1 2 (by norm_num),
      hnil (z3Four_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
      isSmallQuasiCentroid_z3Four,
      (endMatrixEquiv (z3Four ℂ)).symm (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]),
      (mem_zinbielQuasiCentroid_z3Four_iff ℂ).mpr (by simp), by simp⟩
  · refine ⟨hnt _, fin3_nonZeroMul (z3Five_prec_apply ℂ) 1 0 2 (by simp),
      hnil (z3Five_prec_apply ℂ) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
      finrank_zinbielQuasiCentroid_z3Five, by rw [finrank_zinbielQuasiCentroid_z3Five]; omega,
      isSmallQuasiCentroid_z3Five,
      by rw [mem_zinbielQuasiCentroid_z3Five_iff]; simp [Matrix.single]⟩
  · refine ⟨hnt _, fin3_nonZeroMul (z3Six_prec_apply ℂ 0) 0 0 2 (by simp),
      hnil (z3Six_prec_apply ℂ 0) (fun _ _ _ hk ↦ by simp [hk]) (fun _ _ ↦ by simp),
      finrank_zinbielQuasiCentroid_z3Six 0, by rw [finrank_zinbielQuasiCentroid_z3Six 0]; omega,
      isSmallQuasiCentroid_z3Six,
      by rw [mem_zinbielQuasiCentroid_z3Six_iff]; simp [Matrix.single],
      (endMatrixEquiv (z3Six ℂ 1)).symm (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]),
      (mem_zinbielQuasiCentroid_z3Six_iff ℂ 1).mpr (by simp), by simp⟩
  · refine ⟨hnt _, fin3_nonZeroMul (z3Seven_prec_apply ℂ) 0 0 1 (by simp),
      isZinbielNilpotent_z3Seven,
      ⟨(endMatrixEquiv (z3Seven ℂ)).symm (Matrix.single 2 2 1),
        (mem_zinbielQuasiCentroid_z3Seven_iff ℂ).mpr (by simp [Matrix.single]),
        by simp [Matrix.single]⟩,
      ⟨(endMatrixEquiv (z3Seven ℂ)).symm (Matrix.single 2 0 1),
        (mem_zinbielQuasiCentroid_z3Seven_iff ℂ).mpr (by simp [Matrix.single]),
        by simp [Matrix.single]⟩,
      by rw [mem_zinbielQuasiCentroid_z3Seven_iff]; simp [Matrix.single],
      by rw [mem_zinbielQuasiCentroid_z3Seven_iff]; simp⟩

end ThreeDimQuasiCentroids

end Papers.arxiv_2411_09532
