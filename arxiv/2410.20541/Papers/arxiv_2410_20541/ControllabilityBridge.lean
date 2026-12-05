module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.DiscreteH2.LqrSdp
public import PaperLib.Optimization.Control.UnknownInputObserver.Basic
public import Papers.arxiv_2410_20541.FourierSpectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Controlled TPDS Trajectory Steering and Block-Circulant Stabilizability Equivalence

This module establishes the foundational control-theoretic equivalences for third-order
T-product-based dynamical systems (TPDSs) `X(t+1) = A ⋆ X(t) + B ⋆ U(t)` in Section 3.3 of
Mao–Dong–He–Mei–Chen (`arXiv:2410.20541v1`):

1. **Trajectory-steering equivalence (`isControllableTPDS_iff_forall_exists_trajectory`)**:
   for `0 < h`, `IsControllableTPDS A B` holds if and only if every initial state tensor
   `X_init : Tensor3 ℝ n h r` can be steered in finite time to every target state tensor
   `X_target : Tensor3 ℝ n h r`.
2. **Fourier-slice linearity and transpose intertwining (`fourierSlice_add_tProd`,
   `transpose_blockCirculantDFT_mul_transpose_bcirc`)**: compatibility of `fourierSlice` with
   `A + B ⋆ K` and block-DFT conjugation of `(bcirc T)ᵀ`.
3. **TPDS state-feedback stabilizability equivalence
   (`isStabilizableTPDS_iff_isStabilizable_bcirc`)**: existence of a third-order state-feedback
   gain `K : Tensor3 ℝ m n r` making `A + B ⋆ K` Schur stable (`IsStabilizableTPDS A B`) is
   equivalent to `Matrix.IsStabilizable (bcirc A) (bcirc B)`.

## Main declarations

- `Papers.arxiv_2410_20541.isControllableTPDS_iff_forall_exists_trajectory`,
  `Papers.arxiv_2410_20541.fourierSlice_add_tProd`,
  `Papers.arxiv_2410_20541.transpose_blockCirculantDFT_mul_transpose_bcirc`,
  `Papers.arxiv_2410_20541.isStabilizableTPDS_iff_isStabilizable_bcirc`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- `\label{eq:tpdsc}` (lines 332–346): controlled TPDS model, trajectory controllability, and
  state-feedback stabilizability.

## Formalization Notes

None in this trajectory and feedback-stabilizability equivalence module.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_20541

open TubalTensor

/-! ### 1. Controlled TPDS Trajectory Steering Equivalence -/

section TrajectorySteering

variable {n m h r : ℕ} [NeZero r]

/-- Column-wise unfolding equivalence for a controlled TPDS trajectory. -/
private lemma isControlledTPDSTrajectory_iff_col_controlTrajectory
    (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r)
    (X : ℕ → Tensor3 ℝ n h r) (U : ℕ → Tensor3 ℝ m h r) :
    IsControlledTPDSTrajectory A B X U ↔
      ∀ (c : Fin h) (t : ℕ),
        (fun p ↦ unfold (X t) p c) =
          Matrix.controlTrajectory (bcirc A) (bcirc B)
            (fun p ↦ unfold (X 0) p c) (fun s p ↦ unfold (U s) p c) t := by
  constructor
  · intro htraj c t
    induction t with
    | zero =>
      ext p
      simp [Matrix.controlTrajectory_zero]
    | succ t ih =>
      ext p
      have hstep := congrArg unfold (htraj t)
      rw [unfold_add, unfold_tProd, unfold_tProd] at hstep
      have hp := congrFun (congrFun hstep p) c
      rw [Matrix.controlTrajectory_succ, Pi.add_apply, ← ih]
      exact hp
  · intro hcol t
    apply unfold_injective
    ext p c
    have h1 := congrFun (hcol c (t + 1)) p
    have h0 := congrFun (hcol c t) p
    rw [unfold_add, unfold_tProd, unfold_tProd, Matrix.add_apply]
    rw [Matrix.controlTrajectory_succ, Pi.add_apply] at h1
    have h0' : (fun q ↦ unfold (X t) q c) =
        Matrix.controlTrajectory (bcirc A) (bcirc B)
          (fun p ↦ unfold (X 0) p c) (fun s p ↦ unfold (U s) p c) t := hcol c t
    rw [← h0'] at h1
    exact h1
where
  unfold_add (Y Z : Tensor3 ℝ n h r) : unfold (Y + Z) = unfold Y + unfold Z := rfl
  unfold_injective : Function.Injective (unfold : Tensor3 ℝ n h r → _) := by
    intro Y Z h
    have := congrArg fold h
    simpa using this

/-- **Trajectory-steering characterization of TPDS controllability**:
for `0 < h`, `(A, B)` is controllable (`IsControllableTPDS A B`) if and only if for every initial
state tensor `X_init : Tensor3 ℝ n h r` and target state tensor `X_target : Tensor3 ℝ n h r`,
there exist a horizon `T : ℕ`, state trajectory `X`, and input sequence `U` solving
`X(t+1) = A ⋆ X(t) + B ⋆ U(t)` with `X 0 = X_init` and `X T = X_target`. -/
theorem isControllableTPDS_iff_forall_exists_trajectory (hh : 0 < h)
    (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) :
    IsControllableTPDS A B ↔
      ∀ (X_init X_target : Tensor3 ℝ n h r),
        ∃ (T : ℕ) (X : ℕ → Tensor3 ℝ n h r) (U : ℕ → Tensor3 ℝ m h r),
          IsControlledTPDSTrajectory A B X U ∧ X 0 = X_init ∧ X T = X_target := by
  rw [isControllableTPDS_iff]
  constructor
  · intro hctrl X_init X_target
    let N : ℕ := Fintype.card (Fin r × Fin n)
    have hreach : Matrix.reachableSubmoduleUpTo (bcirc A) (bcirc B) N = ⊤ :=
      (Matrix.isControllable_iff_reachableSubmoduleUpTo_card).mp hctrl
    have hex_col : ∀ c : Fin h, ∃ u_c : ℕ → (Fin r × Fin m) → ℝ,
        Matrix.controlTrajectory (bcirc A) (bcirc B)
          (fun p ↦ unfold X_init p c) u_c N = (fun p ↦ unfold X_target p c) := by
      intro c
      let x₀ : Fin r × Fin n → ℝ := fun p ↦ unfold X_init p c
      let xf : Fin r × Fin n → ℝ := fun p ↦ unfold X_target p c
      have hmem : xf - (bcirc A ^ N) *ᵥ x₀ ∈
          Matrix.reachableSubmoduleUpTo (bcirc A) (bcirc B) N := by
        rw [hreach]; exact Submodule.mem_top
      obtain ⟨u_c, hu_c⟩ := (Matrix.mem_reachableSubmoduleUpTo_iff_exists_control).mp hmem
      refine ⟨u_c, ?_⟩
      rw [Matrix.controlTrajectory_eq_zero_control_add_zero_init,
        Matrix.controlTrajectory_zero_control, hu_c]
      ext p
      dsimp only [x₀, xf]
      simp
    choose u_c hu_c using hex_col
    let U : ℕ → Tensor3 ℝ m h r := fun t ↦ fold (Matrix.of fun p c ↦ u_c c t p)
    let X : ℕ → Tensor3 ℝ n h r := fun t ↦
      fold (Matrix.of fun p c ↦
        Matrix.controlTrajectory (bcirc A) (bcirc B) (fun q ↦ unfold X_init q c) (u_c c) t p)
    have hX0 : X 0 = X_init := by
      ext i j t
      simp [X, fold_apply, Matrix.of_apply, Matrix.controlTrajectory_zero, unfold_apply]
    have hXN : X N = X_target := by
      ext i j t
      have hc := congrFun (hu_c j) (t, i)
      simpa [X, fold_apply, Matrix.of_apply, unfold_apply] using hc
    have htraj : IsControlledTPDSTrajectory A B X U := by
      rw [isControlledTPDSTrajectory_iff_col_controlTrajectory]
      intro c t
      ext p
      have hX0c : (fun q ↦ unfold (X 0) q c) = (fun q ↦ unfold X_init q c) := by rw [hX0]
      have hUc : (fun s q ↦ unfold (U s) q c) = u_c c := by
        ext s q
        simp [U, unfold_fold, Matrix.of_apply]
      rw [hX0c, hUc]
      simp [X, unfold_fold, Matrix.of_apply]
    exact ⟨N, X, U, htraj, hX0, hXN⟩
  · intro hsteer
    rw [Matrix.isControllable_iff_forall_exists_control]
    intro x₀ xf
    let c₀ : Fin h := ⟨0, hh⟩
    let X_init : Tensor3 ℝ n h r := fold (Matrix.of fun p c ↦ if c = c₀ then x₀ p else 0)
    let X_target : Tensor3 ℝ n h r := fold (Matrix.of fun p c ↦ if c = c₀ then xf p else 0)
    obtain ⟨T, X, U, htraj, hX0, hXT⟩ := hsteer X_init X_target
    have hcol := (isControlledTPDSTrajectory_iff_col_controlTrajectory A B X U).mp htraj c₀ T
    refine ⟨T, fun t p ↦ unfold (U t) p c₀, ?_⟩
    have hX0c : (fun p ↦ unfold (X 0) p c₀) = x₀ := by
      ext p; simp [hX0, X_init, unfold_fold, Matrix.of_apply]
    have hXTc : (fun p ↦ unfold (X T) p c₀) = xf := by
      ext p; simp [hXT, X_target, unfold_fold, Matrix.of_apply]
    rw [hX0c, hXTc] at hcol
    exact hcol.symm

end TrajectorySteering

/-! ### 2. Fourier-Slice Compatibility and Block-DFT Left Eigenvector Lifting -/

section StabilizabilityBridge

/-- Linearity of `fourierSlice` under addition and tensor product:
`fourierSlice (A + B ⋆ K) k = fourierSlice A k + fourierSlice B k * fourierSlice K k`. -/
theorem fourierSlice_add_tProd {n m h r : ℕ} [NeZero r]
    (A : Tensor3 ℝ n h r) (B : Tensor3 ℝ n m r) (K : Tensor3 ℝ m h r) (k : Fin r) :
    fourierSlice (A + tProd B K) k =
      fourierSlice A k + fourierSlice B k * fourierSlice K k := by
  have h1 := inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT
    (ofRealTensor (A + tProd B K))
  have h2 := inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT (ofRealTensor A)
  have h3 := inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT (ofRealTensor B)
  have h4 := inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT (ofRealTensor K)
  have hb : bcirc (ofRealTensor (A + tProd B K)) =
      bcirc (ofRealTensor A) + bcirc (ofRealTensor B) * bcirc (ofRealTensor K) := by
    ext p q
    have h := congrArg Complex.ofReal
      (congrFun (congrFun (by rw [bcirc_add, bcirc_tProd] :
        bcirc (A + tProd B K) = bcirc A + bcirc B * bcirc K) p) q)
    simp only [Matrix.add_apply, Matrix.mul_apply, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul] at h ⊢
    exact h
  have hDm_unit : IsUnit (Matrix.blockCirculantDFT r (Fin m)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin m))
  rw [hb, Matrix.mul_add, Matrix.add_mul] at h1
  have hmid :
      (Matrix.blockCirculantDFT r (Fin n))⁻¹ *
          (bcirc (ofRealTensor B) * bcirc (ofRealTensor K)) * Matrix.blockCirculantDFT r (Fin h) =
        ((Matrix.blockCirculantDFT r (Fin n))⁻¹ * bcirc (ofRealTensor B) *
            Matrix.blockCirculantDFT r (Fin m)) *
          ((Matrix.blockCirculantDFT r (Fin m))⁻¹ * bcirc (ofRealTensor K) *
            Matrix.blockCirculantDFT r (Fin h)) := by
    calc (Matrix.blockCirculantDFT r (Fin n))⁻¹ *
            (bcirc (ofRealTensor B) * bcirc (ofRealTensor K)) * Matrix.blockCirculantDFT r (Fin h)
        = (Matrix.blockCirculantDFT r (Fin n))⁻¹ * bcirc (ofRealTensor B) *
            (Matrix.blockCirculantDFT r (Fin m) *
              ((Matrix.blockCirculantDFT r (Fin m))⁻¹ * bcirc (ofRealTensor K) *
                Matrix.blockCirculantDFT r (Fin h))) := by
          rw [← Matrix.mul_assoc (Matrix.blockCirculantDFT r (Fin m))
              ((Matrix.blockCirculantDFT r (Fin m))⁻¹ * bcirc (ofRealTensor K)),
            ← Matrix.mul_assoc (Matrix.blockCirculantDFT r (Fin m)),
            Matrix.mul_nonsing_inv _ hDm_unit, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hmid, h2, h3, h4] at h1
  ext i j
  have hent := congrFun (congrFun h1 (k, i)) (k, j)
  simpa [fourierSlice_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply] using hent.symm

/-- Left transpose intertwining between `bcirc T` and `Matrix.blockDiagonal (fourierSlice T)`:
`D_mᵀ * ((bcirc T).map ofReal)ᵀ = (reindex (blockDiagonal (fourierSlice T)))ᵀ * D_nᵀ`. -/
theorem transpose_blockCirculantDFT_mul_transpose_bcirc {n m r : ℕ} [NeZero r]
    (T : Tensor3 ℝ n m r) :
    (Matrix.blockCirculantDFT r (Fin m))ᵀ * ((bcirc T).map Complex.ofRealHom)ᵀ =
      ((Matrix.blockDiagonal (fourierSlice T)).reindex
        (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)))ᵀ *
        (Matrix.blockCirculantDFT r (Fin n))ᵀ := by
  have hmap : (bcirc T).map Complex.ofRealHom = bcirc (ofRealTensor T) := rfl
  rw [hmap, ← Matrix.transpose_mul, ← Matrix.transpose_mul, bcirc_mul_blockCirculantDFT]
  rfl

/-- Entrywise conjugation symmetry `star (fourierSlice T k i j) = fourierSlice T (-k) i j` for any
real third-order tensor `T : Tensor3 ℝ n m r`. -/
private lemma star_fourierSlice_apply {n m r : ℕ}
    (T : Tensor3 ℝ n m r) (k : Fin r) (i : Fin n) (j : Fin m) :
    star (fourierSlice T k i j) = fourierSlice T (-k) i j := by
  rw [fourierSlice_def, fourierComplexSlice_eq_sum, fourierSlice_def, fourierComplexSlice_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, frontalSlice_apply,
    ofRealTensor_apply, star_sum, star_mul', star_pow, ← Matrix.circulantRoot_neg_eq_star,
    neg_neg, Complex.star_def, Complex.conj_ofReal]

/-- Determinant invertibility for `(Matrix.blockCirculantDFT r (Fin n))ᵀ`. -/
private lemma isUnit_det_transpose_blockCirculantDFT (r n : ℕ) [NeZero r] :
    IsUnit (Matrix.blockCirculantDFT r (Fin n))ᵀ.det := by
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin n))

/-- If `(bcirc A, bcirc B)` is stabilizable over `ℝ`, then for each Fourier slice `k : Fin r`,
`(fourierSlice A k, fourierSlice B k)` satisfies the complex PBH stabilizability condition. -/
private lemma fourierSlice_pbh_of_isStabilizable_bcirc {n m r : ℕ} [NeZero r]
    {A : Tensor3 ℝ n n r} {B : Tensor3 ℝ n m r}
    (hstab : Matrix.IsStabilizable (bcirc A) (bcirc B)) (k : Fin r) :
    ∀ (z : ℂ) (w : Fin n → ℂ), 1 ≤ ‖z‖ → w ≠ 0 →
      (fourierSlice A k)ᵀ *ᵥ w = z • w → (fourierSlice B k)ᵀ *ᵥ w ≠ 0 := by
  intro z w hz hw hAw hBw
  let Dn : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ := Matrix.blockCirculantDFT r (Fin n)
  let Dm : Matrix (Fin r × Fin m) (Fin r × Fin m) ℂ := Matrix.blockCirculantDFT r (Fin m)
  have hDnT_unit : IsUnit Dnᵀ.det := isUnit_det_transpose_blockCirculantDFT r n
  have hDmT_unit : IsUnit Dmᵀ.det := isUnit_det_transpose_blockCirculantDFT r m
  let u : Fin r × Fin n → ℂ := fun p ↦ if p.1 = k then w p.2 else 0
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hw
    ext i
    have hi := congrFun hu0 (k, i)
    simpa [u] using hi
  let v : Fin r × Fin n → ℂ := (Dnᵀ)⁻¹ *ᵥ u
  have hDnTv : Dnᵀ *ᵥ v = u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDnT_unit, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu_ne
    rw [← hDnTv, hv0, Matrix.mulVec_zero]
  have hdiagA :
      ((Matrix.blockDiagonal (fourierSlice A)).reindex
        (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin n) (Fin r)))ᵀ *ᵥ u = z • u := by
    ext ⟨t, i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.blockDiagonal_apply, u, Pi.smul_apply, smul_eq_mul]
    by_cases ht : t = k
    · subst ht
      simp only [↓reduceIte]
      have hrow : (∑ a : Fin r, ∑ b : Fin n,
          (if a = t then fourierSlice A a b i else 0) * if a = t then w b else 0) =
          ((fourierSlice A t)ᵀ *ᵥ w) i := by
        rw [Finset.sum_eq_single t
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [Matrix.mulVec, dotProduct]
      rw [hrow, hAw]
      rfl
    · simp only [ht, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        by_cases hat : t = a
        · subst hat; simp [ht]
        · simp [Ne.symm hat]
  have hAv : ((bcirc A)ᵀ.map Complex.ofRealHom) *ᵥ v = z • v := by
    have h1 := congrArg (fun x ↦ (Dnᵀ)⁻¹ *ᵥ x)
      (congrFun (congrArg Matrix.mulVec (transpose_blockCirculantDFT_mul_transpose_bcirc A)) v)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ (Matrix.blockCirculantDFT r (Fin n))ᵀ⁻¹
        (Matrix.blockCirculantDFT r (Fin n))ᵀ,
      Matrix.nonsing_inv_mul _ hDnT_unit, Matrix.one_mulVec, hDnTv, hdiagA,
      Matrix.mulVec_smul] at h1
    exact h1
  have hBv : ((bcirc B)ᵀ.map Complex.ofRealHom) *ᵥ v ≠ 0 :=
    PaperLib.Matrix.isStabilizable_real_iff_pbh.mp hstab z v hz hv_ne hAv
  have hdiagB :
      ((Matrix.blockDiagonal (fourierSlice B)).reindex
        (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)))ᵀ *ᵥ u = 0 := by
    ext ⟨t, j⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.blockDiagonal_apply, u, Pi.zero_apply]
    by_cases ht : t = k
    · subst ht
      rw [Finset.sum_eq_single t
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      have hBwj := congrFun hBw j
      simpa [Matrix.mulVec, dotProduct] using hBwj
    · exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        by_cases hat : t = a
        · subst hat; simp [ht]
        · simp [Ne.symm hat]
  have h2 := congrFun (congrArg Matrix.mulVec (transpose_blockCirculantDFT_mul_transpose_bcirc B)) v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h2
  dsimp only [Dn, Dm] at hDnTv
  rw [hDnTv, hdiagB] at h2
  apply hBv
  have h3 := congrArg (fun x ↦ (Dmᵀ)⁻¹ *ᵥ x) h2
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDmT_unit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h3
  exact h3

/-- Rank-one basis change matrix replacing column `j₀` of the identity with `v` (for `v j₀ ≠ 0`). -/
private noncomputable def basisChangeCol {n : ℕ} (j₀ : Fin n) (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i c ↦ if c = j₀ then v i else if i = c then 1 else 0

/-- Explicit inverse of `basisChangeCol j₀ v` when `v j₀ ≠ 0`. -/
private noncomputable def basisChangeColInv {n : ℕ} (j₀ : Fin n) (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r i ↦
    if r = j₀ then (v j₀)⁻¹ * (if i = j₀ then 1 else 0)
    else if i = j₀ then -(v j₀)⁻¹ * v r
    else if r = i then 1 else 0

private lemma basisChangeColInv_mul_basisChangeCol {n : ℕ} (j₀ : Fin n) (v : Fin n → ℂ)
    (hv : v j₀ ≠ 0) :
    basisChangeColInv j₀ v * basisChangeCol j₀ v = 1 := by
  ext r c
  simp only [basisChangeColInv, basisChangeCol, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hc : c = j₀
  · rw [hc]
    by_cases hr : r = j₀
    · rw [hr]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single j₀
        (fun i _ hi ↦ by simp [hi])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [inv_mul_cancel₀ hv]
    · simp only [hr, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp only [↓reduceIte]
      have hrest : (∑ i ∈ Finset.univ.erase j₀,
          (if i = j₀ then -(v j₀)⁻¹ * v r else if r = i then 1 else 0) * v i) = v r := by
        rw [Finset.sum_eq_single r
          (fun i hi hri ↦ by
            have hij₀ : i ≠ j₀ := (Finset.mem_erase.mp hi).1
            simp [hij₀, Ne.symm hri])
          (fun hm ↦ absurd (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) hm)]
        simp [hr]
      rw [hrest]
      have hcancel : -(v j₀)⁻¹ * v r * v j₀ = -v r := by
        calc -(v j₀)⁻¹ * v r * v j₀ = -((v j₀)⁻¹ * v j₀) * v r := by ring
          _ = -1 * v r := by rw [inv_mul_cancel₀ hv]
          _ = -v r := by ring
      rw [hcancel]
      ring
  · rw [Finset.sum_eq_single c
      (fun i _ hi ↦ by simp [hc, hi])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [hc, ↓reduceIte, mul_one]
    by_cases hr : r = j₀
    · simp [hr, Ne.symm hc]
    · by_cases hrc : r = c
      · simp [hrc, hc]
      · simp [hr, hrc]

/-- Submatrix deleting row `j₀` and column `j₀` of an `(n + 1) × (n + 1)` matrix. -/
private def deleteRowCol {n : ℕ} (j₀ : Fin (n + 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  M.submatrix j₀.succAbove j₀.succAbove

/-- Left inverse of `j₀.succAbove : Fin n → Fin (n + 1)` on elements `i ≠ j₀`. -/
private def predIdx {n : ℕ} (j₀ i : Fin (n + 1)) (hi : i ≠ j₀) : Fin n :=
  ⟨if (i : ℕ) < (j₀ : ℕ) then (i : ℕ) else (i : ℕ) - 1, by
    have hne : (i : ℕ) ≠ (j₀ : ℕ) := Fin.val_ne_of_ne hi
    rcases i with ⟨iv, hi'⟩
    rcases j₀ with ⟨jv, hj'⟩
    dsimp at hne ⊢
    by_cases hlt : iv < jv
    · simp [hlt]; omega
    · simp [hlt]; omega⟩

private lemma val_succAbove {n : ℕ} (j₀ : Fin (n + 1)) (k : Fin n) :
    (j₀.succAbove k : ℕ) = if (k : ℕ) < (j₀ : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma predIdx_succAbove {n : ℕ} (j₀ : Fin (n + 1)) (k : Fin n) :
    predIdx j₀ (j₀.succAbove k) (Fin.succAbove_ne j₀ k) = k := by
  ext
  dsimp only [predIdx]
  rw [val_succAbove]
  split_ifs <;> omega

private lemma succAbove_predIdx {n : ℕ} {j₀ i : Fin (n + 1)} (hi : i ≠ j₀) :
    j₀.succAbove (predIdx j₀ i hi) = i := by
  ext
  have hne : (i : ℕ) ≠ (j₀ : ℕ) := Fin.val_ne_of_ne hi
  rw [val_succAbove]
  dsimp only [predIdx]
  split_ifs <;> omega

/-- If column `j₀` of `M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ` is identically zero, then
`M.charpoly = Polynomial.X * (deleteRowCol j₀ M).charpoly`. -/
private lemma charpoly_eq_X_mul_deleteRowCol_of_col_zero {n : ℕ} (j₀ : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hcol : ∀ r, M r j₀ = 0) :
    M.charpoly = Polynomial.X * (deleteRowCol j₀ M).charpoly := by
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n :=
    { toFun := fun i ↦ if hi : i = j₀ then Sum.inl () else Sum.inr (predIdx j₀ i hi)
      invFun := Sum.elim (fun _ ↦ j₀) j₀.succAbove
      left_inv := fun i ↦ by
        by_cases hi : i = j₀
        · simp [hi]
        · simp [hi, succAbove_predIdx hi]
      right_inv := fun s ↦ by
        cases s with
        | inl u => cases u; simp
        | inr k =>
          have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
          simp [hne, predIdx_succAbove] }
  let M' : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ := M.reindex e e
  have hblocks : M' = Matrix.fromBlocks 0 (Matrix.of fun (_ : Unit) k ↦ M j₀ (j₀.succAbove k))
      0 (deleteRowCol j₀ M) := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, hcol]
    · simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, hcol]
    · simp [M', e, deleteRowCol, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hchar : M.charpoly = M'.charpoly := (Matrix.charpoly_reindex e M).symm
  rw [hchar, hblocks, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero,
    Fintype.card_unit, pow_one]

/-- Complex PBH stabilizability is invariant under state feedback `A ↦ A + B * K`. -/
private lemma complex_pbh_add_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin n) (Fin m) ℂ}
    (hpbh : ∀ (z : ℂ) (w : Fin n → ℂ), 1 ≤ ‖z‖ → w ≠ 0 → Aᵀ *ᵥ w = z • w → Bᵀ *ᵥ w ≠ 0)
    (K : Matrix (Fin m) (Fin n) ℂ) :
    ∀ (z : ℂ) (w : Fin n → ℂ), 1 ≤ ‖z‖ → w ≠ 0 → (A + B * K)ᵀ *ᵥ w = z • w → Bᵀ *ᵥ w ≠ 0 := by
  intro z w hz hw hAw hBw
  have hAw' : Aᵀ *ᵥ w = z • w := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      hBw, Matrix.mulVec_zero, add_zero] at hAw
    exact hAw
  exact hpbh z w hz hw hAw' hBw

/-- **Complex Hautus stabilizability theorem**: if `(A, B)` over `ℂ` satisfies the complex PBH
stabilizability condition (`1 ≤ ‖z‖`, `w ≠ 0`, `Aᵀ *ᵥ w = z • w → Bᵀ *ᵥ w ≠ 0`), then there exists
`K : Matrix (Fin m) (Fin n) ℂ` such that every eigenvalue of `A + B * K` has modulus `< 1`. -/
private lemma exists_complex_schur_feedback :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ),
      (∀ (z : ℂ) (w : Fin n → ℂ), 1 ≤ ‖z‖ → w ≠ 0 → Aᵀ *ᵥ w = z • w → Bᵀ *ᵥ w ≠ 0) →
      ∃ K : Matrix (Fin m) (Fin n) ℂ,
        ∀ μ ∈ spectrum ℂ (A + B * K), ‖μ‖ < 1
  | 0, m, A, B, _ => by
    refine ⟨0, fun μ hμ ↦ ?_⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv, _⟩ := hμ
    exact absurd (funext fun i ↦ Fin.elim0 i) hv
  | n + 1, m, A, B, hpbh => by
    by_cases hall : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1
    · refine ⟨0, fun μ hμ ↦ ?_⟩
      simpa using hall μ (by simpa using hμ)
    · push Not at hall
      obtain ⟨lam, hlam_spec, hlam_ge⟩ := hall
      obtain ⟨w, hw_ne, hAw⟩ :=
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul (A := Aᵀ) (μ := lam)).mp
          (by simpa [Matrix.spectrum_transpose] using hlam_spec)
      have hBw_ne : Bᵀ *ᵥ w ≠ 0 := hpbh lam w hlam_ge hw_ne hAw
      have hBw_coord : ∃ i₀ : Fin m, (Bᵀ *ᵥ w) i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hBw_ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hBw_coord
      let u : Fin m → ℂ := Pi.single i₀ (-lam / (Bᵀ *ᵥ w) i₀)
      let K₁ : Matrix (Fin m) (Fin (n + 1)) ℂ := Matrix.of fun i j ↦ u i * w j
      have hA₁w : (A + B * K₁)ᵀ *ᵥ w = 0 := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          hAw]
        ext j
        have hdot : (K₁ᵀ *ᵥ (Bᵀ *ᵥ w)) j = (-lam) * w j := by
          set vB : Fin m → ℂ := Bᵀ *ᵥ w
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, K₁, Matrix.of_apply]
          have hsum : (∑ i : Fin m, (u i * w j) * vB i) = u i₀ * w j * vB i₀ := by
            rw [Finset.sum_eq_single i₀
              (fun i _ hi ↦ by simp [u, hi])
              (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          rw [hsum]
          dsimp only [u]
          rw [Pi.single_eq_same]
          calc (-lam / vB i₀) * w j * vB i₀
              = (-lam * (vB i₀ / vB i₀)) * w j := by ring
            _ = (-lam * 1) * w j := by rw [div_self hi₀]
            _ = (-lam) * w j := by ring
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [hdot]
        ring
      have hdet0 : (A + B * K₁).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hA₁w⟩
      obtain ⟨v₀, hv₀_ne, hA₁v₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hv₀_coord : ∃ j₀ : Fin (n + 1), v₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv₀_ne (funext h)
      obtain ⟨j₀, hj₀⟩ := hv₀_coord
      let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := basisChangeCol j₀ v₀
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := basisChangeColInv j₀ v₀
      have hQP : Q * P = 1 := basisChangeColInv_mul_basisChangeCol j₀ v₀ hj₀
      have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
      let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q * (A + B * K₁) * P
      have hM₁_col : ∀ r : Fin (n + 1), M₁ r j₀ = 0 := by
        intro r
        have hAP : ∀ k : Fin (n + 1), ((A + B * K₁) * P) k j₀ = 0 := by
          intro k
          simp only [P, basisChangeCol, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
          exact congrFun hA₁v₀ k
        have hM₁_assoc : M₁ = Q * ((A + B * K₁) * P) := by
          simp only [M₁, Matrix.mul_assoc]
        rw [hM₁_assoc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hAP k, mul_zero]
      let A' : Matrix (Fin n) (Fin n) ℂ := deleteRowCol j₀ M₁
      let B' : Matrix (Fin n) (Fin m) ℂ := (Q * B).submatrix j₀.succAbove id
      have hpbh₁ := complex_pbh_add_mul hpbh K₁
      have hpbh' : ∀ (z : ℂ) (v' : Fin n → ℂ), 1 ≤ ‖z‖ → v' ≠ 0 →
          A'ᵀ *ᵥ v' = z • v' → B'ᵀ *ᵥ v' ≠ 0 := by
        intro z v' hz hv' hA'v' hB'v'
        let v_lift : Fin (n + 1) → ℂ := fun k ↦
          if hk : k = j₀ then 0 else v' (predIdx j₀ k hk)
        have hvlift_ne : v_lift ≠ 0 := by
          intro hv0
          apply hv'
          ext i
          have hi := congrFun hv0 (j₀.succAbove i)
          have hne : j₀.succAbove i ≠ j₀ := Fin.succAbove_ne j₀ i
          simpa [v_lift, hne, predIdx_succAbove] using hi
        have hM₁v : M₁ᵀ *ᵥ v_lift = z • v_lift := by
          ext c
          have hcol_split : ∀ f : Fin (n + 1) → ℂ,
              (∑ k : Fin (n + 1), f k) = f j₀ + ∑ i : Fin n, f (j₀.succAbove i) := by
            intro f
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)]
            congr 1
            refine (Finset.sum_bij (fun i _ ↦ j₀.succAbove i)
              (fun i _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ i, Finset.mem_univ _⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.succAbove_right_injective h)
              (fun k hk ↦ ⟨predIdx j₀ k (Finset.mem_erase.mp hk).1, Finset.mem_univ _,
                succAbove_predIdx (Finset.mem_erase.mp hk).1⟩)
              (fun i _ ↦ rfl)).symm
          by_cases hc : c = j₀
          · subst hc
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v_lift, ↓reduceDIte,
              Pi.smul_apply, smul_eq_mul, mul_zero, hM₁_col, zero_mul, Finset.sum_const_zero]
          · let r' : Fin n := predIdx j₀ c hc
            have hrc : c = j₀.succAbove r' := (succAbove_predIdx hc).symm
            have hA'r := congrFun hA'v' r'
            rw [hrc]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A', deleteRowCol,
              Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul, v_lift,
              Fin.succAbove_ne j₀ r', predIdx_succAbove, ↓reduceDIte] at hA'r ⊢
            rw [hcol_split]
            simp only [↓reduceDIte, mul_zero, zero_add]
            refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hA'r
            have hne : j₀.succAbove i ≠ j₀ := Fin.succAbove_ne j₀ i
            simp [hne, predIdx_succAbove]
        have hQBv : (Q * B)ᵀ *ᵥ v_lift = 0 := by
          ext i
          have hB'i := congrFun hB'v' i
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B',
            Matrix.submatrix_apply, id_eq, Pi.zero_apply, v_lift] at hB'i ⊢
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          simp only [↓reduceDIte, mul_zero, zero_add]
          rw [← hB'i]
          refine (Finset.sum_bij (fun k _ ↦ j₀.succAbove k)
            (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩)
            (fun k₁ _ k₂ _ h ↦ Fin.succAbove_right_injective h)
            (fun k hk ↦ ⟨predIdx j₀ k (Finset.mem_erase.mp hk).1, Finset.mem_univ _,
              succAbove_predIdx (Finset.mem_erase.mp hk).1⟩)
            (fun k _ ↦ ?_)).symm
          have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
          simp [hne, predIdx_succAbove]
        let w_lift : Fin (n + 1) → ℂ := Qᵀ *ᵥ v_lift
        have hwlift_ne : w_lift ≠ 0 := by
          intro hw0
          dsimp only [w_lift] at hw0
          apply hvlift_ne
          have h1 : Pᵀ *ᵥ (Qᵀ *ᵥ v_lift) = Pᵀ *ᵥ 0 := by rw [hw0]
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQP, Matrix.transpose_one,
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        have hA₁wlift : (A + B * K₁)ᵀ *ᵥ w_lift = z • w_lift := by
          have hM₁T : M₁ᵀ = Pᵀ * (A + B * K₁)ᵀ * Qᵀ := by
            simp only [M₁, Matrix.transpose_mul, Matrix.mul_assoc]
          have h1 := congrArg (fun x ↦ Qᵀ *ᵥ x) hM₁v
          rw [hM₁T, ← Matrix.mulVec_mulVec v_lift (Pᵀ * (A + B * K₁)ᵀ) Qᵀ] at h1
          change Qᵀ *ᵥ ((Pᵀ * (A + B * K₁)ᵀ) *ᵥ w_lift) = Qᵀ *ᵥ (z • v_lift) at h1
          rw [← Matrix.mulVec_mulVec w_lift Pᵀ (A + B * K₁)ᵀ,
            Matrix.mulVec_mulVec _ Qᵀ Pᵀ, ← Matrix.transpose_mul, hPQ,
            Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
          exact h1
        have hBwlift : Bᵀ *ᵥ w_lift = 0 := by
          dsimp only [w_lift]
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
          exact hQBv
        exact hpbh₁ z w_lift hz hwlift_ne hA₁wlift hBwlift
      obtain ⟨K', hK'⟩ := exists_complex_schur_feedback n m A' B' hpbh'
      let K'_ext : Matrix (Fin m) (Fin (n + 1)) ℂ := Matrix.of fun i c ↦
        if hc : c = j₀ then 0 else K' i (predIdx j₀ c hc)
      refine ⟨K₁ + K'_ext * Q, fun μ hμ ↦ ?_⟩
      let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q * (A + B * (K₁ + K'_ext * Q)) * P
      have hM₂_eq : M₂ = M₁ + (Q * B) * K'_ext := by
        simp only [M₂, M₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        rw [hQP, Matrix.mul_one, ← add_assoc]
      have hM₂_col : ∀ r : Fin (n + 1), M₂ r j₀ = 0 := by
        intro r
        rw [hM₂_eq, Matrix.add_apply, hM₁_col r, zero_add]
        simp only [Matrix.mul_apply, K'_ext, Matrix.of_apply, ↓reduceDIte, mul_zero,
          Finset.sum_const_zero]
      have hM₂_del : deleteRowCol j₀ M₂ = A' + B' * K' := by
        ext i j
        have hj : j₀.succAbove j ≠ j₀ := Fin.succAbove_ne j₀ j
        simp [deleteRowCol, Matrix.submatrix_apply, hM₂_eq, Matrix.add_apply, A', B',
          Matrix.mul_apply, K'_ext, hj, predIdx_succAbove]
      have hchar_sim : (A + B * (K₁ + K'_ext * Q)).charpoly = M₂.charpoly := by
        dsimp only [M₂]
        rw [Matrix.mul_assoc Q, Matrix.charpoly_mul_comm Q]
        congr 1
        rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      have hchar_fac : (A + B * (K₁ + K'_ext * Q)).charpoly =
          Polynomial.X * (A' + B' * K').charpoly := by
        rw [hchar_sim, charpoly_eq_X_mul_deleteRowCol_of_col_zero j₀ M₂ hM₂_col, hM₂_del]
      have hroot : (A + B * (K₁ + K'_ext * Q)).charpoly.IsRoot μ := by
        rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
        obtain ⟨x, hx_ne, hx⟩ := hμ
        rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨x, hx_ne, ?_⟩
        ext i
        have hxi := congrFun hx i
        simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
          Pi.zero_apply] at hxi ⊢
        exact sub_eq_zero.mpr hxi.symm
      rw [hchar_fac, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X,
        mul_eq_zero] at hroot
      rcases hroot with rfl | hroot'
      · simp
      · refine hK' μ ?_
        rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
        have hdet : (Matrix.scalar (Fin n) μ - (A' + B' * K')).det = 0 := by
          rw [← Matrix.eval_charpoly]; exact hroot'
        obtain ⟨x, hx_ne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        refine ⟨x, hx_ne, ?_⟩
        ext i
        have hxi := congrFun hx i
        simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
          Pi.zero_apply] at hxi ⊢
        exact (sub_eq_zero.mp hxi).symm

/-- **TPDS stabilizability equivalence**: `(A, B)` is stabilizable via a third-order state-feedback
tensor `K : Tensor3 ℝ m n r` (`IsStabilizableTPDS A B`) if and only if `(bcirc A, bcirc B)` is
stabilizable as a real matrix pair (`Matrix.IsStabilizable (bcirc A) (bcirc B)`). -/
theorem isStabilizableTPDS_iff_isStabilizable_bcirc {n m r : ℕ} [NeZero r]
    (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) :
    IsStabilizableTPDS A B ↔ Matrix.IsStabilizable (bcirc A) (bcirc B) := by
  constructor
  · rintro ⟨K, hK⟩
    refine PaperLib.Matrix.exists_isSchurStable_add_iff_isStabilizable.mp ⟨bcirc K, ?_⟩
    rw [← bcirc_tProd, ← bcirc_add]
    exact hK
  · intro hstab
    have hex_slice : ∀ k : Fin r, ∃ K_k : Matrix (Fin m) (Fin n) ℂ,
        (k = -k → ∀ i j, star (K_k i j) = K_k i j) ∧
        ∀ μ ∈ spectrum ℂ (fourierSlice A k + fourierSlice B k * K_k), ‖μ‖ < 1 := by
      intro k
      by_cases hneg : k = -k
      · let Ar : Matrix (Fin n) (Fin n) ℝ := (fourierSlice A k).map Complex.re
        let Br : Matrix (Fin n) (Fin m) ℝ := (fourierSlice B k).map Complex.re
        have hAr_map : Ar.map Complex.ofRealHom = fourierSlice A k := by
          ext i j
          have him : (fourierSlice A k i j).im = 0 := by
            have hs := star_fourierSlice_apply A k i j
            rw [← hneg] at hs
            exact Complex.conj_eq_iff_im.mp hs
          exact Complex.ext rfl him.symm
        have hBr_map : Br.map Complex.ofRealHom = fourierSlice B k := by
          ext i j
          have him : (fourierSlice B k i j).im = 0 := by
            have hs := star_fourierSlice_apply B k i j
            rw [← hneg] at hs
            exact Complex.conj_eq_iff_im.mp hs
          exact Complex.ext rfl him.symm
        have hstab_r : Matrix.IsStabilizable Ar Br := by
          rw [PaperLib.Matrix.isStabilizable_real_iff_pbh]
          intro z v hz hv hAv hBv
          have hAv' : (fourierSlice A k)ᵀ *ᵥ v = z • v := by
            have hT : (fourierSlice A k)ᵀ = Arᵀ.map Complex.ofRealHom := by
              rw [← hAr_map]; rfl
            rw [hT]; exact hAv
          have hBv' : (fourierSlice B k)ᵀ *ᵥ v = 0 := by
            have hT : (fourierSlice B k)ᵀ = Brᵀ.map Complex.ofRealHom := by
              rw [← hBr_map]; rfl
            rw [hT]; exact hBv
          exact fourierSlice_pbh_of_isStabilizable_bcirc hstab k z v hz hv hAv' hBv'
        obtain ⟨Kr, hKr⟩ :=
          PaperLib.Matrix.exists_isSchurStable_add_iff_isStabilizable.mpr hstab_r
        refine ⟨Kr.map Complex.ofRealHom, fun _ i j ↦ ?_, fun μ hμ ↦ ?_⟩
        · simp [Matrix.map_apply]
        · have hM : fourierSlice A k + fourierSlice B k * Kr.map Complex.ofRealHom =
              (Ar + Br * Kr).map Complex.ofRealHom := by
            rw [← hAr_map, ← hBr_map]
            ext i j
            simp [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
          rw [hM] at hμ
          exact (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one
            (A := Ar + Br * Kr)).mp hKr μ hμ
      · obtain ⟨K_k, hK_k⟩ := exists_complex_schur_feedback n m (fourierSlice A k)
          (fourierSlice B k) (fourierSlice_pbh_of_isStabilizable_bcirc hstab k)
        exact ⟨K_k, fun h ↦ absurd h hneg, hK_k⟩
    choose K_slice hK_self hK_spec using hex_slice
    let K_sym : Fin r → Matrix (Fin m) (Fin n) ℂ := fun k ↦
      if k = -k then
        K_slice k
      else if (k : ℕ) < ((-k : Fin r) : ℕ) then
        K_slice k
      else
        (K_slice (-k)).map star
    have hK_sym_eval : ∀ a : Fin r,
        (a = -a → K_sym a = K_slice a) ∧
        (a ≠ -a → (a : ℕ) < ((-a : Fin r) : ℕ) → K_sym a = K_slice a) ∧
        (a ≠ -a → ¬ ((a : ℕ) < ((-a : Fin r) : ℕ)) → K_sym a = (K_slice (-a)).map star) := by
      intro a
      dsimp only [K_sym]
      split_ifs with h1 h2
      · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h1 h, fun h ↦ absurd h1 h⟩
      · exact ⟨fun h ↦ absurd h h1, fun _ _ ↦ rfl, fun _ h ↦ absurd h2 h⟩
      · exact ⟨fun h ↦ absurd h h1, fun _ h ↦ absurd h h2, fun _ _ ↦ rfl⟩
    have hK_conj : ∀ (k : Fin r) (i : Fin m) (j : Fin n),
        star (K_sym k i j) = K_sym (-k) i j := by
      intro k i j
      by_cases hneg : k = -k
      · have hneg' : -k = -(-k) := congrArg Neg.neg hneg
        rw [(hK_sym_eval k).1 hneg, (hK_sym_eval (-k)).1 hneg', ← hneg]
        exact hK_self k hneg i j
      · have hneg' : -k ≠ -(-k) := fun h ↦ hneg (neg_inj.mp h)
        by_cases hlt : (k : ℕ) < ((-k : Fin r) : ℕ)
        · have hnotlt : ¬ (((-k : Fin r) : ℕ) < ((-(-k) : Fin r) : ℕ)) := by
            rw [neg_neg]; omega
          rw [(hK_sym_eval k).2.1 hneg hlt, (hK_sym_eval (-k)).2.2 hneg' hnotlt, neg_neg,
            Matrix.map_apply]
        · have hgt : ((-k : Fin r) : ℕ) < (k : ℕ) := by
            have hne_val : (k : ℕ) ≠ ((-k : Fin r) : ℕ) := fun h ↦ hneg (Fin.ext h)
            omega
          have hlt' : ((-k : Fin r) : ℕ) < ((-(-k) : Fin r) : ℕ) := by
            rw [neg_neg]; exact hgt
          rw [(hK_sym_eval k).2.2 hneg hlt, (hK_sym_eval (-k)).2.1 hneg' hlt',
            Matrix.map_apply, star_star]
    let Z : Tensor3 ℂ m n r := mode3IDFT (fun i j k ↦ K_sym k i j)
    have hZ_real : ∀ (i : Fin m) (j : Fin n) (t : Fin r), (Z i j t).im = 0 := by
      intro i j t
      have hconj : star (Z i j t) = Z i j t := by
        change star (mode3Prod (fun i j k ↦ K_sym k i j)
          (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) i j t) =
          mode3Prod (fun i j k ↦ K_sym k i j)
            (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) i j t
        simp only [mode3Prod_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
          star_sum, star_mul', star_inv₀, star_natCast, star_star]
        refine (Fintype.sum_equiv (Equiv.neg (Fin r)) _ _ fun k ↦ ?_).symm
        simp only [Equiv.neg_apply, hK_conj, neg_neg]
        congr 2
        change star (dftMatrix r k t) = dftMatrix r (-k) t
        symm
        change Complex.exp (-2 * Real.pi * Complex.I * (((-k : Fin r) : ℕ) : ℂ) *
            ((t : ℕ) : ℂ) / (r : ℂ)) =
          star (Complex.exp (-2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) *
            ((t : ℕ) : ℂ) / (r : ℂ)))
        by_cases hk0 : (k : ℕ) = 0
        · obtain rfl : k = 0 := Fin.ext hk0
          simp
        · have hval : ((-k : Fin r) : ℕ) = r - (k : ℕ) := by
            rw [Fin.val_neg' k]; exact Nat.mod_eq_of_lt (by omega)
          have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
          rw [hval, Nat.cast_sub k.isLt.le]
          have hsub :
              -2 * Real.pi * Complex.I * ((r : ℂ) - ((k : ℕ) : ℂ)) * ((t : ℕ) : ℂ) / (r : ℂ) =
                -(((t : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) +
                  (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) * ((t : ℕ) : ℂ) / (r : ℂ)) := by
            field_simp [hr0]
            ring
          rw [hsub, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one,
            one_mul, Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            Complex.conj_natCast]
          ring
      exact Complex.conj_eq_iff_im.mp hconj
    let K : Tensor3 ℝ m n r := fun i j t ↦ (Z i j t).re
    have hofReal : ofRealTensor K = Z := by
      ext i j t
      exact Complex.ext rfl (hZ_real i j t).symm
    have hK_fourier : ∀ k : Fin r, fourierSlice K k = K_sym k := by
      intro k
      rw [fourierSlice_def, hofReal, fourierComplexSlice_mode3IDFT]
      ext i j; rfl
    refine ⟨K, ?_⟩
    rw [isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one]
    intro k μ hμ
    rw [fourierSlice_add_tProd, hK_fourier] at hμ
    dsimp only [K_sym] at hμ
    split_ifs at hμ with hneg hlt
    · exact hK_spec k μ hμ
    · exact hK_spec k μ hμ
    · have hA_conj : fourierSlice A k = (fourierSlice A (-k)).map star := by
        ext i j
        rw [Matrix.map_apply, ← star_fourierSlice_apply, star_star]
      have hB_conj : fourierSlice B k = (fourierSlice B (-k)).map star := by
        ext i j
        rw [Matrix.map_apply, ← star_fourierSlice_apply, star_star]
      have hM_conj : fourierSlice A k + fourierSlice B k * (K_slice (-k)).map star =
          (fourierSlice A (-k) + fourierSlice B (-k) * K_slice (-k)).map star := by
        rw [hA_conj, hB_conj]
        ext i j
        simp [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
      rw [hM_conj, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
      obtain ⟨v, hv_ne, hv⟩ := hμ
      have hstar_spec : star μ ∈
          spectrum ℂ (fourierSlice A (-k) + fourierSlice B (-k) * K_slice (-k)) := by
        rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
        refine ⟨fun i ↦ star (v i), fun h0 ↦ hv_ne (funext fun i ↦ star_eq_zero.mp (congrFun h0 i)),
          ?_⟩
        ext i
        have hvi := congrArg star (congrFun hv i)
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul'] using hvi
      simpa using hK_spec (-k) (star μ) hstar_spec

end StabilizabilityBridge

end Papers.arxiv_2410_20541
