module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_13339.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.SourourFactorization
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13339.SL2Commutators
import Papers.arxiv_2409_13339.SL2LargeFields
import Papers.arxiv_2409_13339.SLnJordanBlocks
import Papers.arxiv_2409_13339.UnipotentPrelims

/-!
# Scalar Matrices, Nonscalar Factorization, and Main Bounds for `SL_n(F)`

Formalizes the remainder of Section 4 (`mainnonscalar`) and Section 4.2 (`F5`, `prop:finperf`,
`mainscalar`, `mainthm`, `cor:wangwu`) of Dela Rosa and Santos (`arXiv:2409.13339`):
1. Nonscalar matrices in `SL_n(F)` (`n > 2`, `|F| ≥ 4`) are products of at most `4`
   `U_2`-commutators via Sourour factorization and unipotent Jordan block reduction.
2. Over `F_5`, even-dimensional scalar matrices in `SL_n(F_5)` are products of at most `4`
   `U_2`-commutators.
3. Exact count of nonzero squares in a finite field (`prop:finperf`).
4. Scalar matrices in `SL_n(F)` (`n ≥ 2`, `|F| ≥ 4`) satisfy the commutator bounds `≤ 2` for
   odd `n` or characteristic `2`, and `≤ 4` for even `n`.
5. Main theorems (`mainthm`, `cor:wangwu`): every `A ∈ SL_n(F)` (`n > 2`, `|F| ≥ 4`) is a
   product of at most `4` `U_2`-commutators and at most `8` `U_2`-matrices (at most `6` for
   `n = 2`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups

private lemma isProdAtMostCommutators_one_of_comm {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentCommutator 2 A) :
    IsProdAtMostCommutators 2 1 A :=
  isProdAtMostCommutators_iff.mpr ⟨1, le_rfl, isProdOfCommutators_one_iff.mpr hA⟩

/-! ### 1. Nonscalar matrices in `SL_n(F)` (`mainnonscalar`) -/

section NonscalarSLn

private lemma isProdAtMostCommutators_two_upperJordanBlock_one_all {m : ℕ} (hm : 0 < m)
    {F : Type*} [Field F] (h4 : 4 ≤ ENat.card F) :
    IsProdAtMostCommutators 2 2 (upperJordanBlock m (1 : F)) := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ 2 < m) with rfl | rfl | hm2
  · rw [upperJordanBlock_one, Matrix.diagonal_one]; exact one_isProdAtMostCommutators 2 2
  · let J : SL(2, F) := ⟨upperJordanBlock 2 (1 : F), by
      rw [← jordanFormBlock_eq_upperJordanBlock, Matrix.det_jordanFormBlock]; ring⟩
    refine isProdAtMostCommutators_two_of_not_scalar h4 (A := J) fun ⟨a, ha⟩ ↦ ?_
    have h01 := congrFun (congrFun ha 0) 1
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact one_ne_zero ((upperJordanBlock_apply_superdiag 2 (1 : F) rfl).symm.trans h01.symm)
  · exact isProdAtMostCommutators_two_upperJordanBlock_one hm2

private lemma isProdAtMostCommutators_two_of_isSimilar_upperTriangular_diag_one {n : ℕ}
    {F : Type*} [Field F] (h4 : 4 ≤ ENat.card F) {M U : Matrix (Fin n) (Fin n) F}
    (hsim : IsSimilar M U) (hU : U.IsUpperTriangular) (hdiag : ∀ i, U i i = 1) :
    IsProdAtMostCommutators 2 2 M := by
  classical
  have hpow : (M - 1) ^ n = 0 := by
    simpa using
      Matrix.sub_one_pow_card_eq_zero_of_isSimilar_upperTriangular_diag_one hsim hU hdiag
  have hsplit : ⨆ lam : F,
      Module.End.maxGenEigenspace (M.mulVecLin : Module.End F (Fin n → F)) lam = ⊤ := by
    rw [eq_top_iff]
    refine le_trans (fun v _ ↦ (Module.End.mem_maxGenEigenspace _ 1 v).mpr ⟨n, ?_⟩)
      (le_iSup _ (1 : F))
    have hlin : (M.mulVecLin - (1 : F) • (1 : Module.End F (Fin n → F))) ^ n =
        ((M - 1) ^ n).mulVecLin := by
      rw [show (M.mulVecLin - (1 : F) • (1 : Module.End F (Fin n → F))) = (M - 1).mulVecLin by
        ext w i; simp]
      exact (map_pow (Matrix.toLinAlgEquiv' (n := Fin n) (R := F)) (M - 1) n).symm
    rw [hlin, hpow, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  obtain ⟨p, r, μ, hsum, hrpos, hMJ⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top M hsplit
  have hJ_pow : (jordanNormalMatrix r μ hsum - 1) ^ n = 0 := by
    have h1 := (hMJ.sub_algebraMap (1 : F)).pow n
    rw [Algebra.algebraMap_eq_smul_one, one_smul, hpow] at h1
    exact h1.symm.eq_zero_of_isSimilar_zero
  have hμ : ∀ i : Fin p, μ i = 1 := fun i ↦ by
    have hsub : jordanNormalMatrix r μ hsum - 1 =
        sigmaBlockDiag r hsum (fun j ↦ upperJordanBlock (r j) (μ j - 1)) := by
      rw [jordanNormalMatrix_def, ← sigmaBlockDiag_one r hsum, ← sigmaBlockDiag_sub]
      congr 1; funext j; ext a b; by_cases hab : a = b <;> simp [upperJordanBlock_apply, hab]
    have hp0 : sigmaBlockDiag r hsum (fun j ↦ (upperJordanBlock (r j) (μ j - 1)) ^ n) = 0 := by
      rw [sigmaBlockDiag_pow, ← hsub, hJ_pow]
    have h00 := congrFun (congrFun hp0 (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hrpos i⟩⟩)))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hrpos i⟩⟩))
    rw [sigmaBlockDiag_apply_same, upperJordanBlock_pow_apply, Matrix.zero_apply] at h00
    simp only [le_refl, ↓reduceIte, tsub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h00
    by_contra hne; exact pow_ne_zero n (sub_ne_zero.mpr hne) h00
  have hJ_eq : jordanNormalMatrix r μ hsum =
      sigmaBlockDiag r hsum (fun i ↦ upperJordanBlock (r i) (1 : F)) := by
    rw [jordanNormalMatrix_def]; congr 1; funext i; rw [hμ i]
  refine isProdAtMostCommutators_of_isSimilar hMJ.symm ?_
  rw [hJ_eq]
  exact isProdAtMostCommutators_sigmaBlockDiag r hsum _ fun i ↦
    isProdAtMostCommutators_two_upperJordanBlock_one_all (hrpos i) h4

/-- **Proposition `mainnonscalar`**: for `n > 2` and `|F| ≥ 4`, every nonscalar matrix in
`SL_n(F)` is a product of at most four commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_four_of_not_scalar {n : ℕ} (hn : 2 < n)
    {F : Type*} [Field F] (h4 : 4 ≤ ENat.card F) {A : SL(n, F)}
    (hns : (A : Matrix (Fin n) (Fin n) F) ∉ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 4 (A : Matrix (Fin n) (Fin n) F) := by
  have hdet : (∏ _i : Fin n, (1 : F) * 1) = (A : Matrix (Fin n) (Fin n) F).det := by
    simp [A.det_coe]
  obtain ⟨B, C, hBC, ⟨U, hUtri, hUdiag, hBsim⟩, ⟨V, hVtri, hVdiag, hCsim⟩⟩ :=
    Matrix.sourour_factorization (by omega : 2 ≤ n) hns
      (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) hdet
  rw [hBC]
  exact isProdAtMostCommutators_mul
    (isProdAtMostCommutators_two_of_isSimilar_upperTriangular_diag_one h4 hBsim hUtri hUdiag)
    (isProdAtMostCommutators_two_of_isSimilar_upperTriangular_diag_one h4 hCsim hVtri hVdiag)

end NonscalarSLn

/-! ### 2. Block-diagonal, permutation, and `F_5` scalar reductions (`F5`) -/

section BlockAndF5

private lemma scalar_eq_diagonal {n : ℕ} {R : Type*} [Semiring R] (c : R) :
    Matrix.scalar (Fin n) c = Matrix.diagonal (fun _ : Fin n ↦ c) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma scalar_reindex {m n : ℕ} {R : Type*} [Semiring R] (e : Fin m ≃ Fin n) (c : R) :
    (Matrix.scalar (Fin m) c).reindex e e = Matrix.scalar (Fin n) c := by
  ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma reindex_diagonal {m n : ℕ} {R : Type*} [Semiring R]
    (e : Fin m ≃ Fin n) (d : Fin m → R) :
    (Matrix.diagonal d).reindex e e = Matrix.diagonal (d ∘ e.symm) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply, h]

private lemma smul_diagonal {n : ℕ} {R : Type*} [Semiring R] (c : R) (d : Fin n → R) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.smul_apply, smul_eq_mul, h]

private lemma scalar_pow_eq_one_of_sl {n : ℕ} {F : Type*} [Field F] {A : SL(n, F)} {lam : F}
    (hlam : (A : Matrix (Fin n) (Fin n) F) = Matrix.scalar (Fin n) lam) : lam ^ n = 1 := by
  have hdet := A.det_coe
  rwa [hlam, scalar_eq_diagonal, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hdet

private lemma blockDiagConst_scalar {k d : ℕ} {R : Type*} [Semiring R] (c : R) :
    blockDiagConst k d (fun _ ↦ Matrix.scalar (Fin d) c) = Matrix.scalar (Fin (k * d)) c := by
  ext x y
  let e : (Σ _ : Fin k, Fin d) ≃ Fin (k * d) := finSigmaFinEquiv.trans (finCongr (by simp))
  obtain ⟨⟨p₁, a₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨p₂, a₂⟩, rfl⟩ := e.surjective y
  have he (p : Fin k) (a : Fin d) :
      e ⟨p, a⟩ = Fin.cast (by simp) (finSigmaFinEquiv (⟨p, a⟩ : Σ _ : Fin k, Fin d)) := rfl
  rcases eq_or_ne p₁ p₂ with rfl | hp
  · have hblk := blockDiagConst_apply_same (fun _ : Fin k ↦ Matrix.scalar (Fin d) c) p₁ a₁ a₂
    rw [← he p₁ a₁, ← he p₁ a₂] at hblk; rw [hblk]
    by_cases ha : a₁ = a₂
    · subst ha; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, ha,
        show e ⟨p₁, a₁⟩ ≠ e ⟨p₁, a₂⟩ from fun h ↦ ha (by simpa using e.injective h)]
  · have hblk := blockDiagConst_apply_ne (fun _ : Fin k ↦ Matrix.scalar (Fin d) c) hp a₁ a₂
    rw [← he p₁ a₁, ← he p₂ a₂] at hblk; rw [hblk]
    simp [Matrix.scalar_apply,
      show e ⟨p₁, a₁⟩ ≠ e ⟨p₂, a₂⟩ from fun h ↦ hp (congrArg Sigma.fst (e.injective h))]

private lemma isProdAtMostCommutators_scalar_of_block_eq {n k d r : ℕ} {F : Type*} [Field F]
    (hnd : k * d = n) (c : F)
    (hc : IsProdAtMostCommutators 2 r (Matrix.scalar (Fin d) c)) :
    IsProdAtMostCommutators 2 r (Matrix.scalar (Fin n) c) := by
  have hb : IsProdAtMostCommutators 2 r (Matrix.scalar (Fin (k * d)) c) := by
    rw [← blockDiagConst_scalar]; exact isProdAtMostCommutators_blockDiagConst _ (fun _ ↦ hc)
  rw [← scalar_reindex (finCongr hnd) c]; exact isProdAtMostCommutators_reindex (finCongr hnd) hb

private lemma card_eq_five_zmod_equiv {F : Type*} [Field F] (h5 : ENat.card F = 5) :
    Nonempty (ZMod 5 ≃+* F) := by
  have : Finite F := ENat.card_lt_top.mp (by rw [h5]; decide)
  have : Fintype F := Fintype.ofFinite F
  have hfc : Fintype.card F = 5 :=
    Nat.cast_injective (by rw [← ENat.card_eq_coe_fintype_card, h5]; rfl)
  exact ⟨ZMod.ringEquivOfPrime F (by decide : Nat.Prime 5) hfc⟩

private lemma two_cdot_I4_card_five {F : Type*} [Field F] (h5 : ENat.card F = 5) :
    IsProdAtMostCommutators 2 4 (Matrix.scalar (Fin 4) (2 : F)) := by
  obtain ⟨e⟩ := card_eq_five_zmod_equiv h5
  have h5z : (5 : F) = 0 := by simpa [map_ofNat] using congrArg e (by decide : (5 : ZMod 5) = 0)
  have h2ne : (2 : F) ≠ 0 :=
    fun h ↦ absurd (e.injective (by simpa [map_ofNat] using h)) (by decide : (2 : ZMod 5) ≠ 0)
  have h2ne3 : (2 : F) ≠ 3 :=
    fun h ↦ absurd (e.injective (by simpa [map_ofNat] using h)) (by decide : (2 : ZMod 5) ≠ 3)
  have h2mul3 : (2 : F) * 3 = 1 := by
    simpa [map_ofNat] using congrArg e (by decide : (2 : ZMod 5) * 3 = 1)
  have hneg1 : (-1 : F) = (2 : F) ^ 2 := by
    simpa [map_ofNat] using congrArg e (by decide : (-1 : ZMod 5) = (2 : ZMod 5) ^ 2)
  let B : SL(2, F) := ⟨Matrix.diagonal ![2, 3], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simpa using h2mul3⟩
  have hBns : (B : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨a, ha⟩
    have h00 := congrFun (congrFun ha 0) 0; have h11 := congrFun (congrFun ha 1) 1
    simp only [B, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h11
    exact h2ne3 (h00.symm.trans h11)
  have hBB : IsProdAtMostCommutators 2 2
      (blockDirectSum (B : Matrix (Fin 2) (Fin 2) F) (B : Matrix (Fin 2) (Fin 2) F)) := by
    have hBc := isProdAtMostCommutators_two_of_not_scalar (by rw [h5]; decide) hBns
    simpa using isProdAtMostCommutators_blockDirectSum hBc hBc
  let C : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal ![1, -1, 1, -1]
  have hs0 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 0 = Sum.inl 0 := by decide
  have hs1 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 1 = Sum.inl 1 := by decide
  have hs2 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 2 = Sum.inr 0 := by decide
  have hs3 : (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 3 = Sum.inr 1 := by decide
  have hBBC : blockDirectSum (B : Matrix (Fin 2) (Fin 2) F) (B : Matrix (Fin 2) (Fin 2) F) * C =
      Matrix.scalar (Fin 4) (2 : F) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [B, C, blockDirectSum_apply, Matrix.scalar_apply, hs0, hs1, hs2, hs3] <;>
      linear_combination -h5z
  let D_ref : Matrix (Fin 4) (Fin 4) F :=
    blockDirectSum (1 : Matrix (Fin 2) (Fin 2) F) (upperJordanBlock 2 (-1 : F))
  have hD_ref : IsUnipotentCommutator 2 D_ref := by
    rw [← isProdOfCommutators_one_iff]
    simpa using isProdOfCommutators_blockDirectSum (one_isProdOfCommutators_zero 2)
      (isProdOfCommutators_one_iff.mpr
        ((isUnipotentCommutator_two_upperJordanBlock_two_neg_one_iff h2ne).mpr ⟨2, hneg1⟩))
  let σD : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let σE : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
  have hDEc : IsProdAtMostCommutators 2 2 (D_ref.reindex σD σD * D_ref.reindex σE.symm σE.symm) :=
    isProdAtMostCommutators_mul
      (isProdAtMostCommutators_one_of_comm (isUnipotentCommutator_reindex σD hD_ref))
      (isProdAtMostCommutators_one_of_comm (isUnipotentCommutator_reindex σE.symm hD_ref))
  let D_ref_Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 2, 3 => 1 | 2, 2 | 3, 3 => -1 | _, _ => 0
  let Q_Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 | 1, 2 | 1, 3 => 1 | 2, 1 => 2 | 3, 3 => -2 | _, _ => 0
  let Qinv_Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 2, 1 => 1 | 1, 2 | 2, 3 => 3 | 2, 2 | 3, 3 => 2 | _, _ => 0
  let C_Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1, -1, 1, -1]
  let R1_Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ match i, j with
    | 1, 2 | 1, 3 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0
  let R2_Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ match i, j with
    | 1, 1 | 2, 1 => 1 | 2, 3 | 3, 3 => -1 | _, _ => 0
  let Qmat := (Int.castRingHom F).mapMatrix Q_Z
  let Qinv := (Int.castRingHom F).mapMatrix Qinv_Z
  have h5m : (5 : Matrix (Fin 4) (Fin 4) F) = 0 := by
    rw [← Nat.cast_ofNat (R := Matrix (Fin 4) (Fin 4) F), ← nsmul_one,
      ← Nat.cast_smul_eq_nsmul F, Nat.cast_ofNat, h5z, zero_smul]
  have hQ1 : Qmat * Qinv = 1 := by
    have hZ : Q_Z * Qinv_Z = 1 + 5 * R1_Z := by ext i j; fin_cases i <;> fin_cases j <;> decide
    dsimp only [Qmat, Qinv]
    rw [← map_mul, hZ, map_add, map_one, map_mul, map_ofNat, h5m, zero_mul, add_zero]
  have hQ2 : Qinv * Qmat = 1 := by
    have hZ : Qinv_Z * Q_Z = 1 + 5 * R2_Z := by ext i j; fin_cases i <;> fin_cases j <;> decide
    dsimp only [Qmat, Qinv]
    rw [← map_mul, hZ, map_add, map_one, map_mul, map_ofNat, h5m, zero_mul, add_zero]
  have hD_ref_Z : D_ref = (Int.castRingHom F).mapMatrix D_ref_Z := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D_ref, D_ref_Z, blockDirectSum_apply, upperJordanBlock_apply, hs0, hs1, hs2, hs3]
  have hCZ : C = (Int.castRingHom F).mapMatrix C_Z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, C_Z]
  have hsimC : IsSimilar (D_ref.reindex σD σD * D_ref.reindex σE.symm σE.symm) C := by
    refine ⟨(⟨Qmat, Qinv, hQ1, hQ2⟩ : GL (Fin 4) F)⁻¹, ?_⟩
    change Qinv * (D_ref.reindex σD σD * D_ref.reindex σE.symm σE.symm) * Qmat = C
    have hDEQ_Z : (D_ref_Z.reindex σD σD * D_ref_Z.reindex σE.symm σE.symm) * Q_Z = Q_Z * C_Z := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hDEQ : (D_ref.reindex σD σD * D_ref.reindex σE.symm σE.symm) * Qmat = Qmat * C := by
      rw [hD_ref_Z, hCZ]; dsimp only [Qmat]
      change ((Int.castRingHom F).mapMatrix (D_ref_Z.reindex σD σD) *
          (Int.castRingHom F).mapMatrix (D_ref_Z.reindex σE.symm σE.symm)) *
          (Int.castRingHom F).mapMatrix Q_Z =
        (Int.castRingHom F).mapMatrix Q_Z * (Int.castRingHom F).mapMatrix C_Z
      rw [← map_mul, ← map_mul, ← map_mul, hDEQ_Z]
    rw [Matrix.mul_assoc, hDEQ, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  rw [← hBBC]
  exact isProdAtMostCommutators_mul hBB (isProdAtMostCommutators_of_isSimilar hsimC hDEc)

/-- **Lemma `F5`**: if `n ≥ 2` is even and `|F| = 5`, then every scalar matrix in `SL_n(F)` is
a product of at most four commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_four_of_scalar_of_card_eq_five {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {F : Type*} [Field F] (h5 : ENat.card F = 5) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 4 (A : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨e⟩ := card_eq_five_zmod_equiv h5
  obtain ⟨lam, hlam⟩ := hscal
  have h2ne : (2 : F) ≠ 0 :=
    fun h ↦ absurd (e.injective (by simpa [map_ofNat] using h)) (by decide : (2 : ZMod 5) ≠ 0)
  have hpow : lam ^ n = 1 := scalar_pow_eq_one_of_sl hlam.symm
  have htwo : (2 : F) ^ n = 1 → IsProdAtMostCommutators 2 4 (Matrix.scalar (Fin n) (2 : F)) := by
    intro h2pow; obtain ⟨m, rfl⟩ := heven
    have hneg1 : (-1 : F) ^ m = 1 := by
      have hsq : (2 : F) ^ 2 = -1 := by
        simpa [map_ofNat] using congrArg e (by decide : (2 : ZMod 5) ^ 2 = -1)
      rw [← hsq, ← pow_mul, two_mul, h2pow]
    have hm_even : Even m := by
      rcases Nat.even_or_odd m with hm | ⟨t, rfl⟩
      · exact hm
      · exfalso; rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hneg1
        exact h2ne (by linear_combination -hneg1)
    obtain ⟨t, rfl⟩ := hm_even
    exact isProdAtMostCommutators_scalar_of_block_eq (by omega : t * 4 = (t + t) + (t + t))
      (2 : F) (two_cdot_I4_card_five h5)
  obtain ⟨z, hz⟩ : ∃ z : ZMod 5, lam = e z := ⟨e.symm lam, (e.apply_symm_apply lam).symm⟩
  have hz5 : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hz5 with rfl | rfl | rfl | rfl | rfl
  · have hl0 : lam = 0 := by simpa using hz
    rw [hl0, zero_pow (by omega)] at hpow; exact absurd hpow zero_ne_one
  · have hl1 : lam = 1 := by simpa using hz
    rw [← hlam, hl1, scalar_eq_diagonal, Matrix.diagonal_one]; exact one_isProdAtMostCommutators 2 4
  · have hl2 : lam = 2 := by simpa [map_ofNat] using hz
    rw [← hlam, hl2]; exact htwo (hl2 ▸ hpow)
  · have hl3 : lam = 3 := by simpa [map_ofNat] using hz
    have h32 : (3 : F) * 2 = 1 := by
      simpa [map_ofNat] using congrArg e (by decide : (3 : ZMod 5) * 2 = 1)
    have hmul : (A : Matrix (Fin n) (Fin n) F) * Matrix.scalar (Fin n) (2 : F) = 1 := by
      rw [← hlam, hl3, scalar_eq_diagonal, scalar_eq_diagonal, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun _ ↦ h32)
    have hinv_mat : (((SpecialLinearGroup.toGL A)⁻¹ : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) = Matrix.scalar (Fin n) (2 : F) := by
      rw [← mul_one ((SpecialLinearGroup.toGL A)⁻¹.val), ← hmul, ← Matrix.mul_assoc]
      change ((SpecialLinearGroup.toGL A)⁻¹.val * (SpecialLinearGroup.toGL A).val) * _ = _
      rw [(SpecialLinearGroup.toGL A).inv_mul, one_mul]
    have h2pow : (2 : F) ^ n = 1 :=
      scalar_pow_eq_one_of_sl (A := A⁻¹) (by rw [← hinv_mat, ← map_inv]; rfl)
    exact (isProdAtMostCommutators_inv_iff (SpecialLinearGroup.toGL A)).mp (hinv_mat ▸ htwo h2pow)
  · have hl4 : lam = -1 := by
      simpa [map_ofNat] using hz.trans (congrArg e (by decide : (4 : ZMod 5) = (-1 : ZMod 5)))
    obtain ⟨k, hk⟩ := heven; rw [← hlam, hl4]
    refine isProdAtMostCommutators_mono (by decide : 3 ≤ 4)
      (isProdAtMostCommutators_scalar_of_block_eq (k := k) (d := 2) (by omega) (-1) ?_)
    rw [scalar_eq_diagonal, show Matrix.diagonal (fun _ : Fin 2 ↦ (-1 : F)) = -1 by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact isProdAtMostCommutators_three_neg_one (by rw [h5]) h2ne

end BlockAndF5

/-! ### 3. Counting nonzero squares in finite fields (`prop:finperf`) -/

section NonzeroSquares

/-- The set `{a ^ 2 | a ∈ F \ {0}}` of nonzero squares in a field `F`. -/
def nonzeroSquares (F : Type*) [Field F] : Set F := {x : F | ∃ a : F, a ≠ 0 ∧ x = a ^ 2}

theorem nonzeroSquares_def (F : Type*) [Field F] :
    nonzeroSquares F = {x : F | ∃ a : F, a ≠ 0 ∧ x = a ^ 2} := by rfl

@[simp] theorem mem_nonzeroSquares_iff {F : Type*} [Field F] {x : F} :
    x ∈ nonzeroSquares F ↔ ∃ a : F, a ≠ 0 ∧ x = a ^ 2 := by rfl

private lemma even_natCard_iff_two_eq_zero {F : Type*} [Field F] [Finite F] :
    Even (Nat.card F) ↔ (2 : F) = 0 := by
  let := Fintype.ofFinite F
  obtain ⟨p, hcharp, k, hp, hpow⟩ := FiniteField.card' (K := F)
  have hcard : Nat.card F = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hpow]
  constructor
  · intro heven
    have hp2 : p = 2 := ((Nat.dvd_prime hp).mp
      (Nat.prime_two.dvd_of_dvd_pow (hcard ▸ even_iff_two_dvd.mp heven))).resolve_left
      (by decide) |>.symm
    have hchar2 : CharP F 2 := hp2 ▸ hcharp
    simpa using CharP.cast_eq_zero F 2
  · intro h2z
    have h2p : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2z)
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h2p |>.resolve_left hp.ne_one
    rw [hcard, hp2]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 k.pos.ne')

private lemma natCard_nonzeroSquares_eq_of_ker {F : Type*} [Field F] [Finite F] :
    let φ : Fˣ →* Fˣ := powMonoidHom 2
    Nat.card (nonzeroSquares F) * Nat.card φ.ker = Nat.card F - 1 := by
  intro φ; classical
  let := Fintype.ofFinite F
  let eS : nonzeroSquares F ≃ φ.range :=
    { toFun := fun x ↦ ⟨Units.mk0 x.1 (by
        obtain ⟨a, ha, hax⟩ := x.2; rw [hax]; exact pow_ne_zero 2 ha), by
        obtain ⟨a, ha, hax⟩ := x.2; exact ⟨Units.mk0 a ha, Units.ext (by simp [φ, hax])⟩⟩
      invFun := fun y ↦ ⟨y.1.val, by
        obtain ⟨u, hu⟩ := y.2
        exact ⟨u.val, u.ne_zero, by simpa [φ] using (congrArg Units.val hu).symm⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  rw [(Nat.card_congr eS).trans
      (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv).symm,
    ← Subgroup.index_eq_card, Subgroup.index_mul_card, Nat.card_eq_fintype_card,
    Fintype.card_units, Nat.card_eq_fintype_card]

/-- **Lemma `prop:finperf` (even field size)**: if `|F|` is even, then
`|nonzeroSquares F| = |F| - 1`. -/
theorem natCard_nonzeroSquares_of_even {F : Type*} [Field F] [Finite F]
    (heven : Even (Nat.card F)) : Nat.card (nonzeroSquares F) = Nat.card F - 1 := by
  have h2z : (2 : F) = 0 := even_natCard_iff_two_eq_zero.mp heven
  let φ : Fˣ →* Fˣ := powMonoidHom 2
  have hker : φ.ker = ⊥ := by
    rw [eq_bot_iff]; intro u hu; rw [Subgroup.mem_bot]
    have hu2 : u.val ^ 2 = 1 := by simpa [φ] using congrArg Units.val hu
    have hsq : (u.val - 1) ^ 2 = 0 := by
      rw [show (u.val - 1) ^ 2 = (u.val ^ 2 - 1) - 2 * (u.val - 1) by ring, hu2, h2z]; ring
    exact Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have heq := natCard_nonzeroSquares_eq_of_ker (F := F)
  dsimp only at heq; rwa [show Nat.card φ.ker = 1 by rw [hker]; simp, mul_one] at heq

/-- **Lemma `prop:finperf` (odd field size)**: if `|F|` is odd, then
`|nonzeroSquares F| = (|F| - 1) / 2`. -/
theorem natCard_nonzeroSquares_of_odd {F : Type*} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) : Nat.card (nonzeroSquares F) = (Nat.card F - 1) / 2 := by
  classical
  have h2ne : (2 : F) ≠ 0 := fun h2z ↦
    (Nat.not_even_iff_odd.mpr hodd) (even_natCard_iff_two_eq_zero.mpr h2z)
  let φ : Fˣ →* Fˣ := powMonoidHom 2
  have hn1 : (-1 : Fˣ) ≠ 1 := fun h ↦ by
    have h' : (-1 : F) = 1 := congrArg Units.val h
    exact h2ne (by linear_combination -h')
  have hmem : ∀ u : Fˣ, u ∈ φ.ker ↔ u = 1 ∨ u = -1 := fun u ↦ by
    rw [MonoidHom.mem_ker]
    refine ⟨fun hu ↦ ?_, by rintro (rfl | rfl) <;> simp [φ]⟩
    have hu2 : u.val ^ 2 = 1 := by simpa [φ] using congrArg Units.val hu
    exact (mul_eq_zero.mp (by linear_combination hu2 : (u.val - 1) * (u.val + 1) = 0)).elim
      (fun h ↦ Or.inl (Units.ext (sub_eq_zero.mp h)))
      (fun h ↦ Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h)))
  let eK : φ.ker ≃ Fin 2 :=
    { toFun := fun u ↦ if u.1 = 1 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨1, (hmem 1).mpr (Or.inl rfl)⟩
        else ⟨-1, (hmem (-1)).mpr (Or.inr rfl)⟩
      left_inv := fun u ↦ (hmem u.1).mp u.2 |>.elim (fun hu ↦ Subtype.ext (by simp [hu]))
        (fun hu ↦ Subtype.ext (by simp [hu, hn1]))
      right_inv := fun i ↦ by fin_cases i <;> simp [hn1] }
  have heq := natCard_nonzeroSquares_eq_of_ker (F := F)
  dsimp only at heq; rw [show Nat.card φ.ker = 2 by rw [Nat.card_congr eK, Nat.card_fin]] at heq
  omega

/-- **Lemma `prop:finperf`**: exact cardinality of `nonzeroSquares F` in a finite field `F`. -/
theorem natCard_nonzeroSquares {F : Type*} [Field F] [Finite F] :
    (Even (Nat.card F) → Nat.card (nonzeroSquares F) = Nat.card F - 1) ∧
      (Odd (Nat.card F) → Nat.card (nonzeroSquares F) = (Nat.card F - 1) / 2) :=
  ⟨natCard_nonzeroSquares_of_even, natCard_nonzeroSquares_of_odd⟩

end NonzeroSquares

/-! ### 4. Scalar matrices in `SL_n(F)` (`mainscalar`) and main bounds (`mainthm`, `cor:wangwu`) -/

section ScalarAndMain

private lemma isSquare_of_pow_eq_one_of_two_eq_zero {F : Type*} [Field F]
    (hchar : (2 : F) = 0) {lam : F} :
    ∀ {n : ℕ}, 1 ≤ n → lam ^ n = 1 → ∃ b : F, lam = b ^ 2
  | n, hn, hpow => by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hsq1 : (lam ^ k) ^ 2 = 1 := by rw [sq, ← pow_add, ← hk, hpow]
      have hsub : (lam ^ k - 1) ^ 2 = 0 := by
        rw [show (lam ^ k - 1) ^ 2 = (lam ^ k) ^ 2 - 1 - 2 * (lam ^ k - 1) by ring, hsq1, hchar]
        ring
      exact isSquare_of_pow_eq_one_of_two_eq_zero hchar (by omega)
        (sub_eq_zero.mp (sq_eq_zero_iff.mp hsub))
    · refine ⟨lam ^ (k + 1), ?_⟩
      calc lam = lam ^ n * lam := by rw [hpow, one_mul]
        _ = (lam ^ (k + 1)) ^ 2 := by rw [← pow_succ, hk, sq, ← pow_add]; congr 1; omega

private def diagPowPair {F : Type*} [Field F] (n : ℕ) (lam : F) (i : ℕ) :
    Matrix (Fin 2) (Fin 2) F :=
  Matrix.diagonal ![lam ^ i, lam ^ (n - i)]

private lemma diagPowPair_det {n : ℕ} {F : Type*} [Field F] {lam : F}
    (hpow : lam ^ n = 1) {i : ℕ} (hi : i ≤ n) : (diagPowPair n lam i).det = 1 := by
  rw [diagPowPair, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_add, Nat.add_sub_cancel' hi, hpow]

private lemma diagPowPair_mul_smul {n : ℕ} {F : Type*} [Field F] {lam : F}
    (hpow : lam ^ n = 1) {i : ℕ} (hi : i ≤ n) :
    diagPowPair n lam i * (lam • diagPowPair n lam (n - i)) = Matrix.scalar (Fin 2) lam := by
  rw [diagPowPair, diagPowPair, smul_diagonal, Matrix.diagonal_mul_diagonal, scalar_eq_diagonal]
  congr 1; funext a; fin_cases a <;> dsimp
  · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hi, hpow, mul_one]
  · rw [Nat.sub_sub_self hi, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi, hpow, mul_one]

private lemma isUnipotentCommutator_two_diagPowPair {n : ℕ} {F : Type*} [Field F] {lam : F}
    (hpow : lam ^ n = 1) {i : ℕ} (hi : i ≤ n) (hsq : ∃ b : F, lam ^ i = b ^ 2)
    (hne : (2 : F) = 0 ∨ lam ^ i ≠ -1) :
    IsUnipotentCommutator 2 (diagPowPair n lam i) := by
  have hmul1 : lam ^ i * lam ^ (n - i) = 1 := by rw [← pow_add, Nat.add_sub_cancel' hi, hpow]
  have ha0 : lam ^ i ≠ 0 := left_ne_zero_of_mul_eq_one hmul1
  rw [diagPowPair, eq_inv_of_mul_eq_one_right hmul1]
  by_cases ha1 : lam ^ i = 1
  · rw [ha1, inv_one, show Matrix.diagonal ![(1 : F), 1] = 1 by
      ext a b; fin_cases a <;> fin_cases b <;> simp]
    exact one_isUnipotentCommutator_of_le (by omega) le_rfl
  · have han1 : lam ^ i ≠ -1 := hne.elim
      (fun hchar h ↦ ha1 (h ▸ neg_eq_iff_add_eq_zero.mpr (by linear_combination hchar))) id
    exact (isUnipotentCommutator_two_diagonal_fin_two_iff ha0 ha1 han1).mpr hsq

private lemma div_two_lt {k m : ℕ} (h : m < k * 2) : m / 2 < k := by omega

private lemma blockDiagConst_fin_two_diagonal {k : ℕ} {R : Type*} [Semiring R]
    (g : Fin k → Fin 2 → R) :
    blockDiagConst k 2 (fun p ↦ Matrix.diagonal (g p)) = Matrix.diagonal (fun x : Fin (k * 2) ↦
        g ⟨x.val / 2, div_two_lt x.isLt⟩ ⟨x.val % 2, Nat.mod_lt x.val (by decide)⟩) := by
  let e : (Σ _ : Fin k, Fin 2) ≃ Fin (k * 2) := finSigmaFinEquiv.trans (finCongr (by simp))
  have he (p : Fin k) (a : Fin 2) :
      e ⟨p, a⟩ = Fin.cast (by simp) (finSigmaFinEquiv (⟨p, a⟩ : Σ _ : Fin k, Fin 2)) := rfl
  have hval (p : Fin k) (a : Fin 2) : (e ⟨p, a⟩ : ℕ) = p.val * 2 + a.val := by
    simp [e, finSigmaFinEquiv_apply, smul_eq_mul]
  ext x y; obtain ⟨⟨p₁, a₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨p₂, a₂⟩, rfl⟩ := e.surjective y
  rcases eq_or_ne p₁ p₂ with rfl | hp
  · have hblk := blockDiagConst_apply_same (fun p ↦ Matrix.diagonal (g p)) p₁ a₁ a₂
    rw [← he p₁ a₁, ← he p₁ a₂] at hblk; rw [hblk]
    by_cases ha : a₁ = a₂
    · subst ha; simp only [Matrix.diagonal_apply_eq]; have ha1 := a₁.isLt
      rw [show (⟨(e ⟨p₁, a₁⟩).val / 2, div_two_lt (e ⟨p₁, a₁⟩).isLt⟩ : Fin k) = p₁ from
          Fin.ext (by dsimp only; rw [hval]; omega),
        show (⟨(e ⟨p₁, a₁⟩).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = a₁ from
          Fin.ext (by dsimp only; rw [hval]; omega)]
    · have hne : e ⟨p₁, a₁⟩ ≠ e ⟨p₁, a₂⟩ := fun h ↦ ha (by simpa using e.injective h)
      simp [ha, hne]
  · have hblk := blockDiagConst_apply_ne (fun p ↦ Matrix.diagonal (g p)) hp a₁ a₂
    rw [← he p₁ a₁, ← he p₂ a₂] at hblk; rw [hblk]
    simp [show e ⟨p₁, a₁⟩ ≠ e ⟨p₂, a₂⟩ from fun h ↦ hp (congrArg Sigma.fst (e.injective h))]

private lemma blockDirectSum_diagonal {m n : ℕ} {R : Type*} [Semiring R]
    (d₁ : Fin m → R) (d₂ : Fin n → R) :
    blockDirectSum (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal (fun x : Fin (m + n) ↦
        if h : x.val < m then d₁ ⟨x.val, h⟩ else d₂ ⟨x.val - m, by omega⟩) := by
  ext x y
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective x <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective y <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      blockDirectSum_apply_castAdd_castAdd, blockDirectSum_apply_castAdd_natAdd,
      blockDirectSum_apply_natAdd_castAdd, blockDirectSum_apply_natAdd_natAdd]
  · by_cases hab : a = b
    · subst hab; simp [a.isLt]
    · simp [hab, show Fin.castAdd n a ≠ Fin.castAdd n b from
        fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))]
  · simp [show Fin.castAdd n a ≠ Fin.natAdd m b from
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
  · simp [show Fin.natAdd m a ≠ Fin.castAdd n b from
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
  · by_cases hab : a = b
    · subst hab; simp [show ¬ (m + (a : ℕ) < m) by omega]
    · simp [hab, show Fin.natAdd m a ≠ Fin.natAdd m b from
        fun h ↦ hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]

private def oddSwapFun (k : ℕ) (x : Fin (k * 2 + 1)) : Fin (k * 2 + 1) :=
  if _ : x.val = 0 then ⟨k * 2, by omega⟩
  else if _ : x.val = k * 2 then ⟨0, by omega⟩
  else if _ : x.val = k * 2 - 1 then x
  else if _ : x.val % 2 = 0 then ⟨x.val - 1, by have := x.isLt; omega⟩
  else ⟨x.val + 1, by have := x.isLt; omega⟩

private lemma oddSwapFun_val {k : ℕ} (x : Fin (k * 2 + 1)) :
    (oddSwapFun k x).val = if x.val = 0 then k * 2 else if x.val = k * 2 then 0
      else if x.val = k * 2 - 1 then x.val
      else if x.val % 2 = 0 then x.val - 1 else x.val + 1 := by
  dsimp only [oddSwapFun]; split_ifs <;> rfl

private lemma oddSwapFun_involutive {k : ℕ} (hk : 1 ≤ k) : Function.Involutive (oddSwapFun k) := by
  intro x; have hx := x.isLt; apply Fin.ext
  by_cases c0 : x.val = 0
  · have h1 : (oddSwapFun k x).val = k * 2 := by
      rw [oddSwapFun_val]; simp only [eq_true c0, ↓reduceIte]
    rw [oddSwapFun_val, h1]; simp only [eq_false (by omega : k * 2 ≠ 0), ↓reduceIte, c0]
  · by_cases c1 : x.val = k * 2
    · have h1 : (oddSwapFun k x).val = 0 := by
        rw [oddSwapFun_val]; simp only [eq_false c0, eq_true c1, ↓reduceIte]
      rw [oddSwapFun_val, h1]; simp only [↓reduceIte, c1]
    · by_cases c2 : x.val = k * 2 - 1
      · have h1 : (oddSwapFun k x).val = x.val := by
          rw [oddSwapFun_val]; simp only [eq_false c0, eq_false c1, eq_true c2, ↓reduceIte]
        rw [oddSwapFun_val, h1]; simp only [eq_false c0, eq_false c1, eq_true c2, ↓reduceIte]
      · by_cases c3 : x.val % 2 = 0
        · have h1 : (oddSwapFun k x).val = x.val - 1 := by
            rw [oddSwapFun_val]
            simp only [eq_false c0, eq_false c1, eq_false c2, eq_true c3, ↓reduceIte]
          rw [oddSwapFun_val, h1]
          simp only [eq_false (by omega : x.val - 1 ≠ 0), eq_false (by omega : x.val - 1 ≠ k * 2),
            eq_false (by omega : x.val - 1 ≠ k * 2 - 1),
            eq_false (by omega : (x.val - 1) % 2 ≠ 0), ↓reduceIte]; omega
        · have h1 : (oddSwapFun k x).val = x.val + 1 := by
            rw [oddSwapFun_val]
            simp only [eq_false c0, eq_false c1, eq_false c2, eq_false c3, ↓reduceIte]
          rw [oddSwapFun_val, h1]
          simp only [eq_false (by omega : x.val + 1 ≠ 0), eq_false (by omega : x.val + 1 ≠ k * 2),
            eq_false (by omega : x.val + 1 ≠ k * 2 - 1),
            eq_true (by omega : (x.val + 1) % 2 = 0), ↓reduceIte]; omega

private def evenCycleFun (k : ℕ) (hk : 1 ≤ k) (x : Fin (k * 2)) : Fin (k * 2) :=
  if _ : x.val = 0 then ⟨0, by omega⟩
  else if _ : x.val = k * 2 - 1 then ⟨1, by omega⟩
  else ⟨x.val + 1, by have := x.isLt; omega⟩

private def evenCycleInv (k : ℕ) (hk : 1 ≤ k) (y : Fin (k * 2)) : Fin (k * 2) :=
  if _ : y.val = 0 then ⟨0, by omega⟩
  else if _ : y.val = 1 then ⟨k * 2 - 1, by omega⟩
  else ⟨y.val - 1, by have := y.isLt; omega⟩

private lemma evenCycleFun_val {k : ℕ} (hk : 1 ≤ k) (x : Fin (k * 2)) :
    (evenCycleFun k hk x).val =
      if x.val = 0 then 0 else if x.val = k * 2 - 1 then 1 else x.val + 1 := by
  dsimp only [evenCycleFun]; split_ifs <;> rfl

private lemma evenCycleInv_val {k : ℕ} (hk : 1 ≤ k) (y : Fin (k * 2)) :
    (evenCycleInv k hk y).val =
      if y.val = 0 then 0 else if y.val = 1 then k * 2 - 1 else y.val - 1 := by
  dsimp only [evenCycleInv]; split_ifs <;> rfl

private def evenCycleEquiv (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin (k * 2)) where
  toFun := evenCycleFun k hk
  invFun := evenCycleInv k hk
  left_inv x := by
    have hx := x.isLt; apply Fin.ext
    by_cases c0 : x.val = 0
    · have h1 : (evenCycleFun k hk x).val = 0 := by
        rw [evenCycleFun_val]; simp only [eq_true c0, ↓reduceIte]
      rw [evenCycleInv_val, h1]; simp only [↓reduceIte, c0]
    · by_cases c1 : x.val = k * 2 - 1
      · have h1 : (evenCycleFun k hk x).val = 1 := by
          rw [evenCycleFun_val]; simp only [eq_false c0, eq_true c1, ↓reduceIte]
        rw [evenCycleInv_val, h1]; simp only [eq_false (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, c1]
      · have h1 : (evenCycleFun k hk x).val = x.val + 1 := by
          rw [evenCycleFun_val]; simp only [eq_false c0, eq_false c1, ↓reduceIte]
        rw [evenCycleInv_val, h1]
        simp only [eq_false (by omega : x.val + 1 ≠ 0), eq_false (by omega : x.val + 1 ≠ 1),
          ↓reduceIte]; omega
  right_inv y := by
    have hy := y.isLt; apply Fin.ext
    by_cases c0 : y.val = 0
    · have h1 : (evenCycleInv k hk y).val = 0 := by
        rw [evenCycleInv_val]; simp only [eq_true c0, ↓reduceIte]
      rw [evenCycleFun_val, h1]; simp only [↓reduceIte, c0]
    · by_cases c1 : y.val = 1
      · have h1 : (evenCycleInv k hk y).val = k * 2 - 1 := by
          rw [evenCycleInv_val]; simp only [eq_false c0, eq_true c1, ↓reduceIte]
        rw [evenCycleFun_val, h1]; simp only [eq_false (by omega : k * 2 - 1 ≠ 0), ↓reduceIte, c1]
      · have h1 : (evenCycleInv k hk y).val = y.val - 1 := by
          rw [evenCycleInv_val]; simp only [eq_false c0, eq_false c1, ↓reduceIte]
        rw [evenCycleFun_val, h1]
        simp only [eq_false (by omega : y.val - 1 ≠ 0),
          eq_false (by omega : y.val - 1 ≠ k * 2 - 1), ↓reduceIte]; omega

private lemma blockDiagConst_smul_diagPowPair_sub {k n : ℕ} {F : Type*} [Field F] (lam : F)
    (f : Fin k → ℕ) (hf : ∀ i, f i ≤ n) :
    blockDiagConst k 2 (fun i ↦ lam • diagPowPair n lam (n - f i)) =
      Matrix.diagonal (fun x : Fin (k * 2) ↦
        if x.val % 2 = 0 then lam * lam ^ (n - f ⟨x.val / 2, div_two_lt x.isLt⟩)
        else lam * lam ^ f ⟨x.val / 2, div_two_lt x.isLt⟩) := by
  have hfn : (fun i : Fin k ↦ lam • diagPowPair n lam (n - f i)) =
      (fun i : Fin k ↦ Matrix.diagonal ![lam * lam ^ (n - f i), lam * lam ^ f i]) := by
    funext i; rw [diagPowPair, smul_diagonal]
    congr 1; funext a; fin_cases a <;> simp [Nat.sub_sub_self (hf i)]
  rw [hfn, blockDiagConst_fin_two_diagonal]
  congr 1; funext x; rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm <;> simp [hm]

private lemma blockDiagConst_diagPowPair {k n : ℕ} {F : Type*} [Field F] (lam : F)
    (f : Fin k → ℕ) :
    blockDiagConst k 2 (fun i ↦ diagPowPair n lam (f i)) =
      Matrix.diagonal (fun x : Fin (k * 2) ↦
        if x.val % 2 = 0 then lam ^ f ⟨x.val / 2, div_two_lt x.isLt⟩
        else lam ^ (n - f ⟨x.val / 2, div_two_lt x.isLt⟩)) := by
  rw [show (fun i : Fin k ↦ diagPowPair n lam (f i)) =
      (fun i : Fin k ↦ Matrix.diagonal ![lam ^ f i, lam ^ (n - f i)]) from rfl,
    blockDiagConst_fin_two_diagonal]
  congr 1; funext x; rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm <;> simp [hm]

/-- **Proposition `mainscalar` (odd `n`)**: if `n ≥ 2` is odd, then every scalar matrix in
`SL_n(F)` is a product of at most two commutators of `U_2`-matrices (sharpening to all fields). -/
theorem isProdAtMostCommutators_two_of_scalar_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {F : Type*} [Field F] {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨lam, hlam⟩ := hscal
  have hpow : lam ^ n = 1 := scalar_pow_eq_one_of_sl hlam.symm
  obtain ⟨k, hkn⟩ := hodd; have hk1 : 1 ≤ k := by omega
  let b : F := lam ^ ((n + 1) / 2)
  have hb2 : b ^ 2 = lam := by
    rw [← pow_mul, show ((n + 1) / 2) * 2 = n + 1 by omega, pow_succ, hpow, one_mul]
  have hlam_comm : ∀ i : ℕ, i ≤ n → IsUnipotentCommutator 2 (diagPowPair n lam i) := fun i hi ↦ by
    have hsq : ∃ a : F, lam ^ i = a ^ 2 := ⟨b ^ i, by rw [← pow_mul, mul_comm i 2, pow_mul, hb2]⟩
    by_cases hchar : (2 : F) = 0
    · exact isUnipotentCommutator_two_diagPowPair hpow hi hsq (Or.inl hchar)
    · refine isUnipotentCommutator_two_diagPowPair hpow hi hsq (Or.inr fun heq ↦ ?_)
      have h1 : (lam ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm i n, pow_mul, hpow, one_pow]
      rw [heq, hkn, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at h1
      exact hchar (by linear_combination -h1)
  let B_odd := blockDirectSum (blockDiagConst k 2 fun i : Fin k ↦ diagPowPair n lam (i.val + 1))
    (1 : Matrix (Fin 1) (Fin 1) F)
  let C_odd := blockDirectSum
    (blockDiagConst k 2 fun i : Fin k ↦ lam • diagPowPair n lam (n - (i.val + 1)))
    (Matrix.scalar (Fin 1) lam)
  have hB_odd : IsProdAtMostCommutators 2 1 B_odd :=
    isProdAtMostCommutators_blockDirectSum_one_right (isProdAtMostCommutators_blockDiagConst _
      fun i ↦ isProdAtMostCommutators_one_of_comm (hlam_comm (i.val + 1) (by omega)))
  let π : Equiv.Perm (Fin (k * 2 + 1)) := (oddSwapFun_involutive hk1).toPerm
  have hπ : B_odd.reindex π π = C_odd := by
    have hBd : B_odd = Matrix.diagonal (fun x : Fin (k * 2 + 1) ↦ if x.val < k * 2 then
        if x.val % 2 = 0 then lam ^ (x.val / 2 + 1) else lam ^ (n - (x.val / 2 + 1)) else 1) := by
      dsimp only [B_odd]; rw [blockDiagConst_diagPowPair, ← Matrix.diagonal_one (n := Fin 1),
        blockDirectSum_diagonal]; congr 1
    have hCd : C_odd = Matrix.diagonal (fun x : Fin (k * 2 + 1) ↦ if x.val < k * 2 then
        if x.val % 2 = 0 then lam * lam ^ (n - (x.val / 2 + 1)) else lam * lam ^ (x.val / 2 + 1)
        else lam) := by
      dsimp only [C_odd]; rw [blockDiagConst_smul_diagPowPair_sub lam (fun i : Fin k ↦ i.val + 1)
        (fun _ ↦ by omega), scalar_eq_diagonal, blockDirectSum_diagonal]; congr 1
    rw [hBd, hCd, reindex_diagonal]; congr 1; funext x
    dsimp only [Function.comp_apply]; rw [show (π.symm x).val = (oddSwapFun k x).val from rfl]
    have hx := x.isLt; have hqx := Nat.div_add_mod x.val 2
    by_cases h0 : x.val = 0
    · rw [oddSwapFun_val, show (if x.val = 0 then k * 2 else _) = k * 2 by
        simp only [eq_true h0, ↓reduceIte], h0]; split_ifs <;> try omega
      rw [Nat.zero_div, zero_add, ← pow_succ', show n - 1 + 1 = n by omega, hpow]
    · by_cases htop : x.val = k * 2
      · rw [oddSwapFun_val, show (if x.val = 0 then k * 2 else _) = 0 by
          simp only [eq_false h0, eq_true htop, ↓reduceIte], htop]; split_ifs <;> try omega
        rw [Nat.zero_div, zero_add, pow_one]
      · by_cases hmid : x.val = k * 2 - 1
        · rw [oddSwapFun_val, show (if x.val = 0 then k * 2 else _) = x.val by
            simp only [eq_false h0, eq_false htop, eq_true hmid, ↓reduceIte]]
          split_ifs <;> try omega
          have hdiv : (k * 2 - 1) / 2 = k - 1 := by omega
          rw [← pow_succ']; congr 1; rw [hmid, hdiv]; omega
        · by_cases hev : x.val % 2 = 0
          · rw [oddSwapFun_val, show (if x.val = 0 then k * 2 else _) = x.val - 1 by
              simp only [eq_false h0, eq_false htop, eq_false hmid, eq_true hev, ↓reduceIte]]
            split_ifs <;> try omega
            rw [← pow_succ', show (x.val - 1) / 2 = x.val / 2 - 1 by omega]; congr 1; omega
          · rw [oddSwapFun_val, show (if x.val = 0 then k * 2 else _) = x.val + 1 by
              simp only [eq_false h0, eq_false htop, eq_false hmid, eq_false hev, ↓reduceIte]]
            split_ifs <;> try omega
            rw [← pow_succ', show (x.val + 1) / 2 = x.val / 2 + 1 by omega]
  have hC_odd : IsProdAtMostCommutators 2 1 C_odd := hπ ▸ isProdAtMostCommutators_reindex π hB_odd
  have hprod : B_odd * C_odd = Matrix.scalar (Fin (k * 2 + 1)) lam := by
    dsimp only [B_odd, C_odd]; rw [← blockDirectSum_mul, ← blockDiagConst_mul, one_mul]
    rw [show (fun i : Fin k ↦ diagPowPair n lam (i.val + 1) * (lam • diagPowPair n lam
        (n - (i.val + 1)))) = fun _ ↦ Matrix.scalar (Fin 2) lam from funext fun i ↦
      diagPowPair_mul_smul hpow (by omega), blockDiagConst_scalar, scalar_eq_diagonal,
      scalar_eq_diagonal, blockDirectSum_diagonal]
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hre : (Matrix.scalar (Fin (k * 2 + 1)) lam).reindex (finCongr (by omega : k * 2 + 1 = n))
      (finCongr (by omega : k * 2 + 1 = n)) = (A : Matrix (Fin n) (Fin n) F) := by
    rw [scalar_reindex, hlam]
  rw [← hre, ← hprod]
  exact isProdAtMostCommutators_reindex _ (isProdAtMostCommutators_mul hB_odd hC_odd)

private lemma even_scalar_factor_and_perm {n k : ℕ} (hk : 1 ≤ k) (hkn : k * 2 = n)
    {F : Type*} [Field F] {lam : F} (hpow : lam ^ n = 1) :
    let B := blockDiagConst k 2 (fun i : Fin k ↦ diagPowPair n lam (2 * i.val + 1))
    let C := blockDiagConst k 2 (fun i : Fin k ↦ lam • diagPowPair n lam (n - (2 * i.val + 1)))
    let C_target : Matrix (Fin (2 + (k - 1) * 2)) (Fin (2 + (k - 1) * 2)) F :=
      blockDirectSum 1 (blockDiagConst (k - 1) 2 fun i ↦ diagPowPair n lam (2 * (i.val + 1)))
    B * C = Matrix.scalar (Fin (k * 2)) lam ∧
      ∃ e : Fin (k * 2) ≃ Fin (2 + (k - 1) * 2), C = C_target.reindex e.symm e.symm := by
  intro B C C_target; refine ⟨?_, ?_⟩
  · dsimp only [B, C]; rw [← blockDiagConst_mul]
    rw [show (fun i : Fin k ↦ diagPowPair n lam (2 * i.val + 1) * (lam • diagPowPair n lam
        (n - (2 * i.val + 1)))) = fun _ ↦ Matrix.scalar (Fin 2) lam from funext fun i ↦
      diagPowPair_mul_smul hpow (by omega), blockDiagConst_scalar]
  · let e : Fin (k * 2) ≃ Fin (2 + (k - 1) * 2) := (evenCycleEquiv k hk).trans (finCongr (by omega))
    refine ⟨e, ?_⟩
    have hC_diag : C = Matrix.diagonal (fun x : Fin (k * 2) ↦
        if x.val % 2 = 0 then lam * lam ^ (n - (2 * (x.val / 2) + 1))
        else lam * lam ^ (2 * (x.val / 2) + 1)) :=
      blockDiagConst_smul_diagPowPair_sub lam (fun i : Fin k ↦ 2 * i.val + 1) (fun _ ↦ by omega)
    have hT_diag : C_target = Matrix.diagonal (fun y : Fin (2 + (k - 1) * 2) ↦ if y.val < 2 then 1
        else if (y.val - 2) % 2 = 0 then lam ^ (2 * ((y.val - 2) / 2 + 1))
        else lam ^ (n - 2 * ((y.val - 2) / 2 + 1))) := by
      dsimp only [C_target]; rw [blockDiagConst_diagPowPair, ← Matrix.diagonal_one (n := Fin 2),
        blockDirectSum_diagonal]; congr 1
    rw [hC_diag, hT_diag, reindex_diagonal]; congr 1; funext x; dsimp only [Function.comp_apply]
    rw [show (e.symm.symm x).val = (evenCycleFun k hk x).val from rfl]
    have hx := x.isLt; have hqx := Nat.div_add_mod x.val 2
    by_cases h0 : x.val = 0
    · rw [evenCycleFun_val, show (if x.val = 0 then 0 else _) = 0 by
        simp only [eq_true h0, ↓reduceIte], h0]; split_ifs <;> try omega
      rw [Nat.zero_div, mul_zero, zero_add, ← pow_succ', show n - 1 + 1 = n by omega, hpow]
    · by_cases htop : x.val = k * 2 - 1
      · rw [evenCycleFun_val, show (if x.val = 0 then 0 else _) = 1 by
          simp only [eq_false h0, eq_true htop, ↓reduceIte], htop]; split_ifs <;> try omega
        rw [← pow_succ', show (k * 2 - 1) / 2 = k - 1 by omega,
          show 2 * (k - 1) + 1 + 1 = n by omega, hpow]
      · rw [evenCycleFun_val, show (if x.val = 0 then 0 else _) = x.val + 1 by
          simp only [eq_false h0, eq_false htop, ↓reduceIte]]
        rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm <;> (split_ifs <;> try omega)
        · rw [← pow_succ', show (x.val + 1 - 2) / 2 = x.val / 2 - 1 by omega]; congr 1; omega
        · rw [← pow_succ', show (x.val + 1 - 2) / 2 = x.val / 2 by omega]; congr 1

/-- **Proposition `mainscalar` (even `n`, characteristic `2`)**: if `n ≥ 2` is even and
`char(F) = 2`, then every scalar matrix in `SL_n(F)` is a product of at most two commutators of
`U_2`-matrices (sharpening to all characteristic-`2` fields). -/
theorem isProdAtMostCommutators_two_of_scalar_of_even_of_char_two {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {F : Type*} [Field F] (hchar : (2 : F) = 0) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨lam, hlam⟩ := hscal
  have hpow : lam ^ n = 1 := scalar_pow_eq_one_of_sl hlam.symm
  obtain ⟨b, hb⟩ := isSquare_of_pow_eq_one_of_two_eq_zero hchar (by omega : 1 ≤ n) hpow
  obtain ⟨k, hk⟩ := heven; have hk1 : 1 ≤ k := (by omega); have hkn : k * 2 = n := (by omega)
  obtain ⟨hprod, e, hCeq⟩ := even_scalar_factor_and_perm hk1 hkn hpow
  have hblk_comm : ∀ j ≤ n, IsUnipotentCommutator 2 (diagPowPair n lam j) := fun j hj ↦
    isUnipotentCommutator_two_diagPowPair hpow hj
      ⟨b ^ j, by rw [← pow_mul, mul_comm j 2, pow_mul, hb]⟩ (Or.inl hchar)
  have hB : IsProdAtMostCommutators 2 1
      (blockDiagConst k 2 fun i ↦ diagPowPair n lam (2 * i.val + 1)) :=
    isProdAtMostCommutators_blockDiagConst _ fun i ↦
      isProdAtMostCommutators_one_of_comm (hblk_comm (2 * i.val + 1) (by omega))
  have hC : IsProdAtMostCommutators 2 1
      (blockDiagConst k 2 fun i ↦ lam • diagPowPair n lam (n - (2 * i.val + 1))) := by
    rw [hCeq]
    exact isProdAtMostCommutators_reindex e.symm (isProdAtMostCommutators_blockDirectSum_one_left
      (isProdAtMostCommutators_blockDiagConst _ fun i ↦
        isProdAtMostCommutators_one_of_comm (hblk_comm (2 * (i.val + 1)) (by omega))))
  have hre : (Matrix.scalar (Fin (k * 2)) lam).reindex (finCongr hkn) (finCongr hkn) =
      (A : Matrix (Fin n) (Fin n) F) := by rw [scalar_reindex, hlam]
  rw [← hre, ← hprod]; exact isProdAtMostCommutators_reindex _ (isProdAtMostCommutators_mul hB hC)

/-- **Proposition `mainscalar` (even `n`, general field)**: if `n ≥ 2` is even and `|F| ≥ 4`,
then every scalar matrix in `SL_n(F)` is a product of at most four commutators of
`U_2`-matrices. -/
theorem isProdAtMostCommutators_four_of_scalar_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {F : Type*} [Field F] (h4 : 4 ≤ ENat.card F) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 4 (A : Matrix (Fin n) (Fin n) F) := by
  by_cases hchar : (2 : F) = 0
  · exact isProdAtMostCommutators_mono (by decide : 2 ≤ 4)
      (isProdAtMostCommutators_two_of_scalar_of_even_of_char_two hn heven hchar hscal)
  · by_cases h5 : ENat.card F = 5
    · exact isProdAtMostCommutators_four_of_scalar_of_card_eq_five hn heven h5 hscal
    · obtain ⟨lam, hlam⟩ := hscal
      have hpow : lam ^ n = 1 := scalar_pow_eq_one_of_sl hlam.symm
      obtain ⟨k, hk⟩ := heven; have hk1 : 1 ≤ k := (by omega); have hkn : k * 2 = n := (by omega)
      obtain ⟨hprod, e, hCeq⟩ := even_scalar_factor_and_perm hk1 hkn hpow
      let B_mat := blockDiagConst k 2 (fun i : Fin k ↦ diagPowPair n lam (2 * i.val + 1))
      let C_mat :=
        blockDiagConst k 2 (fun i : Fin k ↦ lam • diagPowPair n lam (n - (2 * i.val + 1)))
      let C_tgt := blockDirectSum (1 : Matrix (Fin 2) (Fin 2) F)
        (blockDiagConst (k - 1) 2 fun i : Fin (k - 1) ↦ diagPowPair n lam (2 * (i.val + 1)))
      have hre : (Matrix.scalar (Fin (k * 2)) lam).reindex (finCongr hkn) (finCongr hkn) =
          (A : Matrix (Fin n) (Fin n) F) := by rw [scalar_reindex, hlam]
      by_cases hneg : ∃ i : Fin (k - 1), diagPowPair n lam (2 * (i.val + 1)) = -1
      · obtain ⟨i, hi⟩ := hneg
        have h00 := congrFun (congrFun hi 0) 0
        simp only [diagPowPair, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
          Matrix.neg_apply, Matrix.one_apply_eq] at h00
        have hsq : ∃ a : F, (-1 : F) = a ^ 2 :=
          ⟨lam ^ (i.val + 1), by rw [← h00, ← pow_mul, mul_comm (i.val + 1) 2]⟩
        have hneg_c := isProdAtMostCommutators_two_neg_one_of_isSquare
          (fun h ↦ by rw [h] at h4; contradiction) (fun h ↦ by rw [h] at h4; contradiction) h5 hsq
        have hsl2 : ∀ M : SL(2, F), IsProdAtMostCommutators 2 2 (M : Matrix (Fin 2) (Fin 2) F) := by
          intro M
          by_cases hns : (M : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))
          · exact isProdAtMostCommutators_two_of_not_scalar h4 hns
          · obtain ⟨c, hc⟩ := not_not.mp hns
            have hdet := M.det_coe
            rw [← hc, scalar_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
            rcases mul_eq_zero.mp (by linear_combination hdet : (c - 1) * (c + 1) = 0) with h1 | hn1
            · rw [← hc, sub_eq_zero.mp h1, scalar_eq_diagonal, Matrix.diagonal_one]
              exact one_isProdAtMostCommutators 2 2
            · rw [← hc, eq_neg_of_add_eq_zero_left hn1, scalar_eq_diagonal,
                show Matrix.diagonal (fun _ : Fin 2 ↦ (-1 : F)) = -1 by
                  ext a b; by_cases hab : a = b <;> simp [hab]]
              exact hneg_c
        have hB2 : IsProdAtMostCommutators 2 2 B_mat := isProdAtMostCommutators_blockDiagConst _
          fun i ↦ hsl2 ⟨diagPowPair n lam (2 * i.val + 1), diagPowPair_det hpow (by omega)⟩
        have hC2 : IsProdAtMostCommutators 2 2 C_mat := by
          dsimp only [C_mat]; rw [hCeq]
          exact isProdAtMostCommutators_reindex e.symm
            (isProdAtMostCommutators_blockDirectSum_one_left
              (isProdAtMostCommutators_blockDiagConst _ fun i ↦
                hsl2 ⟨diagPowPair n lam (2 * (i.val + 1)), diagPowPair_det hpow (by omega)⟩))
        rw [← hre, ← hprod]
        exact isProdAtMostCommutators_reindex _ (isProdAtMostCommutators_mul hB2 hC2)
      · push Not at hneg
        have hB3 : IsProdAtMostCommutators 2 3 B_mat := isProdAtMostCommutators_blockDiagConst _
          fun i ↦ isProdAtMostCommutators_three_of_sl2 h4
            ⟨diagPowPair n lam (2 * i.val + 1), diagPowPair_det hpow (by omega)⟩
        have hCt : IsProdAtMostCommutators 2 1 C_tgt := by
          refine isProdAtMostCommutators_blockDirectSum_one_left
            (isProdAtMostCommutators_blockDiagConst _ fun i ↦
              isProdAtMostCommutators_one_of_comm ?_)
          refine isUnipotentCommutator_two_diagPowPair hpow (by omega)
            ⟨lam ^ (i.val + 1), by rw [← pow_mul, mul_comm (i.val + 1) 2]⟩ (Or.inr fun heq ↦ ?_)
          have hmul1 : lam ^ (2 * (i.val + 1)) * lam ^ (n - 2 * (i.val + 1)) = 1 := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega : 2 * (i.val + 1) ≤ n), hpow]
          have hr : lam ^ (n - 2 * (i.val + 1)) = -1 := by
            rw [heq] at hmul1; linear_combination -hmul1
          apply hneg i; rw [diagPowPair, heq, hr]; ext a b; fin_cases a <;> fin_cases b <;> simp
        have hC1 : IsProdAtMostCommutators 2 1 C_mat := by
          dsimp only [C_mat]; rw [hCeq]; exact isProdAtMostCommutators_reindex e.symm hCt
        rw [← hre, ← hprod]
        exact isProdAtMostCommutators_reindex _ (isProdAtMostCommutators_mul hB3 hC1)

/-- **Proposition `mainscalar`**: combined commutator-factor bounds for scalar matrices in
`SL_n(F)` (`n ≥ 2`, `|F| ≥ 4`). -/
theorem sl_scalar_isProdAtMostCommutators {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    (Odd n → IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F)) ∧
      (Even n → IsProdAtMostCommutators 2 4 (A : Matrix (Fin n) (Fin n) F)) ∧
      (Even n → (2 : F) = 0 → IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F)) :=
  ⟨fun hodd ↦ isProdAtMostCommutators_two_of_scalar_of_odd hn hodd hscal,
    fun heven ↦ isProdAtMostCommutators_four_of_scalar_of_even hn heven h4 hscal,
    fun heven hchar ↦
      isProdAtMostCommutators_two_of_scalar_of_even_of_char_two hn heven hchar hscal⟩

/-- **Theorem `mainthm`**: if `n > 2` and `|F| ≥ 4`, then every matrix in `SL_n(F)` is a
product of at most four commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_four_of_sl {n : ℕ} (hn : 2 < n) {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (A : SL(n, F)) :
    IsProdAtMostCommutators 2 4 (A : Matrix (Fin n) (Fin n) F) := by
  by_cases hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))
  · rcases Nat.even_or_odd n with heven | hodd
    · exact isProdAtMostCommutators_four_of_scalar_of_even (by omega) heven h4 hscal
    · exact isProdAtMostCommutators_mono (by decide : 2 ≤ 4)
        (isProdAtMostCommutators_two_of_scalar_of_odd (by omega) hodd hscal)
  · exact isProdAtMostCommutators_four_of_not_scalar hn h4 hscal

/-- **Corollary `cor:wangwu` (`n = 2`)**: if `|F| ≥ 4`, then every matrix in `SL_2(F)` is a
product of at most six `U_2`-matrices. -/
theorem isProdAtMostUnipotents_six_of_sl2 {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (A : SL(2, F)) :
    IsProdAtMostUnipotents 2 6 (A : Matrix (Fin 2) (Fin 2) F) :=
  isProdAtMostUnipotents_mul_two_of_isProdAtMostCommutators
    (isProdAtMostCommutators_three_of_sl2 h4 A)

/-- **Corollary `cor:wangwu` (`n > 2`)**: if `n > 2` and `|F| ≥ 4`, then every matrix in
`SL_n(F)` is a product of at most eight `U_2`-matrices. -/
theorem isProdAtMostUnipotents_eight_of_sl {n : ℕ} (hn : 2 < n) {F : Type*} [Field F]
    (h4 : 4 ≤ ENat.card F) (A : SL(n, F)) :
    IsProdAtMostUnipotents 2 8 (A : Matrix (Fin n) (Fin n) F) :=
  isProdAtMostUnipotents_mul_two_of_isProdAtMostCommutators
    (isProdAtMostCommutators_four_of_sl hn h4 A)

end ScalarAndMain

end Papers.arxiv_2409_13339
