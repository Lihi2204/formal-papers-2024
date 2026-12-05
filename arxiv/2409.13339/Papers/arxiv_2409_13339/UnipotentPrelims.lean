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

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2409_13339.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Preliminaries on Unipotent Matrices and Their Commutators

Formalizes Section 2 (`prop:evalue`, `prop:papinv`, `rmk:houtowang`, `id`, `prop:rmk2.1`,
`prop:I_2+prod`) of Dela Rosa and Santos (`arXiv:2409.13339`), together with `n`-ary block
direct-sum and reindexing helpers for products of commutators of unipotent matrices.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups

/-! ### 1. Jordan canonical form and spectral invariants (`prop:evalue`) -/

section JordanAndSpectrum

variable {n k : ℕ} {F : Type*} [Field F]

private lemma upperJordanBlock_zero_pow_eq_zero_iff (s m : ℕ) (hs : 0 < s) :
    (upperJordanBlock s (0 : F)) ^ m = 0 ↔ s ≤ m := by
  constructor
  · intro hpow
    by_contra hlt
    have hm : m < s := Nat.lt_of_not_ge hlt
    have h0m := congrFun (congrFun hpow ⟨0, hs⟩) ⟨m, hm⟩
    rw [upperJordanBlock_pow_apply] at h0m
    simp only [zero_le, ↓reduceIte, tsub_zero, Nat.choose_self, Nat.cast_one, tsub_self,
      pow_zero, mul_one, Matrix.zero_apply] at h0m
    exact one_ne_zero h0m
  · intro hsm
    ext i j
    rw [upperJordanBlock_pow_apply, Matrix.zero_apply]
    split_ifs with hij
    · have hj : (j : ℕ) < s := j.isLt
      have hpos : 0 < m - ((j : ℕ) - (i : ℕ)) := by omega
      simp [zero_pow hpos.ne']
    · rfl

private lemma antitone_perm_exists {p : ℕ} (r : Fin p → ℕ) :
    ∃ σ : Equiv.Perm (Fin p), Antitone (r ∘ σ) := by
  classical
  let score : Equiv.Perm (Fin p) → ℕ := fun σ ↦ ∑ k : Fin p, (p - k.val) * r (σ k)
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin p)))
    score Finset.univ_nonempty
  refine ⟨σ, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    have hgt' : r (σ i) < r (σ j) := Nat.lt_of_not_ge hgt
    let τ : Equiv.Perm (Fin p) := σ * Equiv.swap i j
    have hle := hmax τ (Finset.mem_univ τ)
    change ∑ k : Fin p, (p - k.val) * r (τ k) ≤ ∑ k : Fin p, (p - k.val) * r (σ k) at hle
    have hne : i ≠ j := hlt.ne
    have hsum : ∀ f : Fin p → ℕ,
        ∑ k : Fin p, f k = f i + f j +
          ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
      intro f
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
        ← Finset.add_sum_erase _ f hmem]
      ac_rfl
    have hτ := hsum (fun k ↦ (p - k.val) * r (τ k))
    have hσ := hsum (fun k ↦ (p - k.val) * r (σ k))
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (p - k.val) * r (τ k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, (p - k.val) * r (σ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hτi : τ i = σ j := by simp [τ]
    have hτj : τ j = σ i := by simp [τ]
    rw [hτ, hσ, hτi, hτj, hrest] at hle
    have hltval : (i : ℕ) < (j : ℕ) := hlt
    have hjp : (j : ℕ) < p := j.isLt
    set d : ℕ := j.val - i.val
    set b : ℕ := p - j.val
    have hpi : p - i.val = b + d := by omega
    have hd : 0 < d := by omega
    rw [hpi] at hle
    nlinarith

private lemma isUnit_sub_one_add_nilpotent {A : Matrix (Fin n) (Fin n) F}
    (hk : (A - 1) ^ k = 0) {μ : F} (hμ : μ ≠ 1) :
    IsUnit (μ • (1 : Matrix (Fin n) (Fin n) F) - A) := by
  let c : F := (μ - 1)⁻¹
  have hcm : (μ - 1) * c = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hμ)
  have hmc : c * (μ - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hμ)
  let N : Matrix (Fin n) (Fin n) F := c • (A - 1)
  have hNk : N ^ k = 0 := by simp [N, smul_pow, hk]
  have hid : μ • (1 : Matrix (Fin n) (Fin n) F) - A = (μ - 1) • (1 - N) := by
    simp only [N, smul_sub, ← smul_assoc, smul_eq_mul, hcm, one_smul, sub_smul]
    abel
  let S : Matrix (Fin n) (Fin n) F := ∑ i ∈ Finset.range k, N ^ i
  have hgeom : (1 - N) * S = 1 ∧ S * (1 - N) = 1 := by
    have hrec : ∀ m : ℕ, (1 - N) * ∑ i ∈ Finset.range m, N ^ i = 1 - N ^ m ∧
        (∑ i ∈ Finset.range m, N ^ i) * (1 - N) = 1 - N ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2]
        exact ⟨by rw [sub_mul, one_mul, ← pow_succ']; abel,
          by rw [mul_sub, mul_one, ← pow_succ]; abel⟩
    simpa [S, hNk] using hrec k
  rw [hid]
  exact ⟨⟨(μ - 1) • (1 - N), c • S,
    by rw [smul_mul_smul_comm, hcm, hgeom.1, one_smul],
    by rw [smul_mul_smul_comm, hmc, hgeom.2, one_smul]⟩, rfl⟩

private lemma isSimilar_eq_zero_iff {A : Matrix (Fin n) (Fin n) F} :
    IsSimilar A 0 ↔ A = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    have h := congrArg (fun M ↦ P⁻¹.val * M * P.val) hP
    simpa [mul_assoc] using h
  · rintro rfl
    exact IsSimilar.refl 0

private lemma isSimilar_zero_iff_left {A B : Matrix (Fin n) (Fin n) F} (h : IsSimilar A B) :
    A = 0 ↔ B = 0 := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨fun hA ↦ by simp [hA], fun hB ↦ ?_⟩
  have := congrArg (fun M ↦ P⁻¹.val * M * P.val) hB
  simpa [mul_assoc] using this

/-- Every `U_k`-matrix over a field has eigenvalue `1` as its sole spectrum element. -/
theorem spectrum_eq_singleton_one_of_isUnipotentOfIndex {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) : spectrum F A = {(1 : F)} := by
  have hk := (isUnipotentOfIndex_iff.mp hA).1
  ext μ
  rw [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hnu
    by_contra hne
    exact hnu (isUnit_sub_one_add_nilpotent hk hne)
  · rintro rfl hunit
    rw [one_smul] at hunit
    have hpow : ((1 : Matrix (Fin n) (Fin n) F) - A) ^ k = 0 := by
      rw [show (1 : Matrix (Fin n) (Fin n) F) - A = -(A - 1) by abel,
        neg_pow, hk, mul_zero]
    obtain ⟨u, hu⟩ := hunit.pow k
    rw [hpow] at hu
    have hzero : (1 : Matrix (Fin n) (Fin n) F) = 0 := by
      rw [← u.mul_inv, hu, zero_mul]
    have hdim := hA.one_le_dim
    have h10 := congrFun (congrFun hzero ⟨0, hdim⟩) ⟨0, hdim⟩
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at h10
    exact one_ne_zero h10

/-- Every `U_k`-matrix over a field has `1` as its only eigenvalue on `Fin n → F`. -/
theorem hasEigenvalue_iff_eq_one_of_isUnipotentOfIndex {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) (μ : F) :
    Module.End.HasEigenvalue A.mulVecLin μ ↔ μ = 1 := by
  constructor
  · intro hμ
    have hsp : μ ∈ spectrum F A := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      exact ⟨v, hv.2, by simpa [Module.End.mem_eigenspace_iff] using hv.1⟩
    rwa [spectrum_eq_singleton_one_of_isUnipotentOfIndex hA, Set.mem_singleton_iff] at hsp
  · rintro rfl
    have hsp : (1 : F) ∈ spectrum F A := by
      rw [spectrum_eq_singleton_one_of_isUnipotentOfIndex hA]; exact Set.mem_singleton 1
    obtain ⟨v, hv0, hv1⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hsp
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hv1), hv0⟩

/-- **Jordan canonical form of a `U_k`-matrix (`prop:evalue`, Jordan form part)**: `A` is similar
to `⨁_{i=1}^l J_{r_i}(1)` with `0 < l`, `k = r_0 ≥ r_1 ≥ ⋯ ≥ r_{l-1} > 0`. -/
theorem isSimilar_jordanNormalMatrix_of_isUnipotentOfIndex {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) :
    ∃ (l : ℕ) (r : Fin l → ℕ) (h0 : 0 < l) (hsum : ∑ i, r i = n),
      r ⟨0, h0⟩ = k ∧ Antitone r ∧ (∀ i, 0 < r i) ∧
        IsSimilar A (jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum) := by
  classical
  obtain ⟨hAk, hAk1⟩ := isUnipotentOfIndex_iff.mp hA
  have hsplit : ⨆ lam : F,
      Module.End.maxGenEigenspace (A.mulVecLin : Module.End F (Fin n → F)) lam = ⊤ := by
    rw [eq_top_iff]
    refine le_trans ?_ (le_iSup _ (1 : F))
    intro v _
    refine (Module.End.mem_maxGenEigenspace _ 1 v).mpr ⟨k, ?_⟩
    have hlin : (A.mulVecLin - (1 : F) • (1 : Module.End F (Fin n → F))) ^ k =
        ((A - 1) ^ k).mulVecLin := by
      rw [show (A.mulVecLin - (1 : F) • (1 : Module.End F (Fin n → F))) = (A - 1).mulVecLin by
        ext w i; simp]
      exact (map_pow (Matrix.toLinAlgEquiv' (n := Fin n) (R := F)) (A - 1) k).symm
    rw [hlin, hAk, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  obtain ⟨l, r₀, μ₀, hsum₀, hr₀pos, hsim₀⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top A hsplit
  have hμ_one : ∀ i : Fin l, μ₀ i = 1 := by
    intro i
    have heig := (hasEigenvalue_jordanNormalMatrix_iff r₀ μ₀ hsum₀ hr₀pos (μ₀ i)).mpr ⟨i, rfl⟩
    exact (hasEigenvalue_iff_eq_one_of_isUnipotentOfIndex hA (μ₀ i)).mp
      ((hsim₀.hasEigenvalue_iff (μ₀ i)).mpr heig)
  obtain ⟨σ, hanti⟩ := antitone_perm_exists r₀
  let r : Fin l → ℕ := r₀ ∘ σ
  have hsum : ∑ i, r i = n := by
    change ∑ i, r₀ (σ i) = n
    rw [Equiv.sum_comp σ r₀]
    exact hsum₀
  have hsim_perm : IsSimilar (jordanNormalMatrix r₀ μ₀ hsum₀)
      (jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum) := by
    refine isSimilar_jordanNormalMatrix_equiv hsum₀ hsum σ.symm (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [r, Function.comp_apply, Equiv.apply_symm_apply]
    · exact (hμ_one i).symm
  have hsim : IsSimilar A (jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum) := hsim₀.trans hsim_perm
  have hrpos : ∀ i, 0 < r i := fun i ↦ hr₀pos (σ i)
  have h0 : 0 < l := by
    by_contra hl
    obtain rfl : l = 0 := Nat.eq_zero_of_not_pos hl
    have hn0 : n = 0 := by simpa using hsum.symm
    exact absurd hA.one_le_dim (by omega)
  have hpow_iff (m : ℕ) : (A - 1) ^ m = 0 ↔ ∀ i : Fin l, r i ≤ m := by
    have hj_sub : jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum - 1 =
        jordanNormalMatrix r (fun _ ↦ (0 : F)) hsum := by
      rw [jordanNormalMatrix_def, jordanNormalMatrix_def,
        ← sigmaBlockDiag_one r hsum, ← sigmaBlockDiag_sub]
      congr 1; funext i; ext a b
      by_cases hab : a = b <;> simp [upperJordanBlock_apply, hab]
    have hsim_pow : IsSimilar ((A - 1) ^ m)
        ((jordanNormalMatrix r (fun _ ↦ (0 : F)) hsum) ^ m) := by
      have h1 := hsim.sub_algebraMap (1 : F)
      rw [Algebra.algebraMap_eq_smul_one, one_smul, hj_sub] at h1
      exact h1.pow m
    rw [isSimilar_zero_iff_left hsim_pow]
    rw [jordanNormalMatrix_def, ← sigmaBlockDiag_pow]
    constructor
    · intro hz i
      rw [← upperJordanBlock_zero_pow_eq_zero_iff (F := F) (r i) m (hrpos i)]
      ext a b
      have hblk := congrFun (congrFun hz
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, a⟩)))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, b⟩))
      simpa only [sigmaBlockDiag_apply_same, Matrix.zero_apply] using hblk
    · intro hle
      have hblk_zero : (fun i : Fin l ↦ (upperJordanBlock (r i) (0 : F)) ^ m) = 0 := by
        funext i
        exact (upperJordanBlock_zero_pow_eq_zero_iff (F := F) (r i) m (hrpos i)).mpr (hle i)
      rw [hblk_zero, sigmaBlockDiag_zero]
  have hk_le_r0 : k ≤ r ⟨0, h0⟩ := by
    by_contra hlt
    have hk_sub : ∀ i : Fin l, r i ≤ k - 1 := fun i ↦ by
      have hi : r i ≤ r ⟨0, h0⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))
      omega
    exact hAk1 ((hpow_iff (k - 1)).mpr hk_sub)
  have hr0_le_k : r ⟨0, h0⟩ ≤ k := (hpow_iff k).mp hAk ⟨0, h0⟩
  exact ⟨l, r, h0, hsum, le_antisymm hr0_le_k hk_le_r0, hanti, hrpos, hsim⟩

/-- The trace of an `n × n` `U_k`-matrix over a field equals `(n : F)`. -/
theorem trace_eq_dim_of_isUnipotentOfIndex {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) : A.trace = (n : F) := by
  obtain ⟨l, r, _, hsum, _, _, _, hsim⟩ := isSimilar_jordanNormalMatrix_of_isUnipotentOfIndex hA
  rw [hsim.trace_eq]
  change ∑ a : Fin n, jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum a a = (n : F)
  have hdiag (a : Fin n) : jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum a a = 1 := by
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
    have hcast : e ⟨p, i⟩ = Fin.cast hsum (finSigmaFinEquiv ⟨p, i⟩) := rfl
    rw [hcast, jordanNormalMatrix_apply_same, upperJordanBlock_apply_diag]
  simp [hdiag]

/-- **Proposition `prop:evalue`**: every `U_k`-matrix `A ∈ M_n(F)` is similar to
`⨁_{i=1}^l J_{r_i}(1)` with `k = r_0 ≥ ⋯ ≥ r_{l-1} > 0`, `k ≤ n`, `σ(A) = {1}`,
`det(A) = 1`, and `tr(A) = n`. -/
theorem isUnipotentOfIndex_jordanNormalForm_and_invariants {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) :
    (∃ (l : ℕ) (r : Fin l → ℕ) (h0 : 0 < l) (hsum : ∑ i, r i = n),
      r ⟨0, h0⟩ = k ∧ Antitone r ∧ (∀ i, 0 < r i) ∧
        IsSimilar A (jordanNormalMatrix r (fun _ ↦ (1 : F)) hsum)) ∧
      k ≤ n ∧ spectrum F A = {(1 : F)} ∧ A.det = 1 ∧ A.trace = (n : F) :=
  ⟨isSimilar_jordanNormalMatrix_of_isUnipotentOfIndex hA,
    hA.index_le_dim,
    spectrum_eq_singleton_one_of_isUnipotentOfIndex hA,
    hA.det_eq_one,
    trace_eq_dim_of_isUnipotentOfIndex hA⟩

end JordanAndSpectrum

/-! ### 2. Reindexing preservation and Section 2 TFAE / scalar results -/

section Reindexing

variable {m n k r : ℕ} {R : Type*} [Ring R]

/-- Reindexing a `U_k`-matrix by an index equivalence preserves `IsUnipotentOfIndex k`. -/
theorem isUnipotentOfIndex_reindex (e : Fin m ≃ Fin n) {A : Matrix (Fin m) (Fin m) R}
    (hA : IsUnipotentOfIndex k A) : IsUnipotentOfIndex k (A.reindex e e) := by
  let φ := Matrix.reindexRingEquiv R e
  obtain ⟨hk, hk1⟩ := isUnipotentOfIndex_iff.mp hA
  rw [isUnipotentOfIndex_iff]
  change (φ A - 1) ^ k = 0 ∧ (φ A - 1) ^ (k - 1) ≠ 0
  have hpow (t : ℕ) : (φ A - 1) ^ t = φ ((A - 1) ^ t) := by
    rw [← map_one φ, ← map_sub φ, ← map_pow φ]
  rw [hpow k, hpow (k - 1)]
  refine ⟨by rw [hk, map_zero], fun h ↦ hk1 (φ.injective (by simpa using h))⟩

/-- Reindexing a commutator of `U_k`-matrices preserves `IsUnipotentCommutator k`. -/
theorem isUnipotentCommutator_reindex (e : Fin m ≃ Fin n) {A : Matrix (Fin m) (Fin m) R}
    (hA : IsUnipotentCommutator k A) : IsUnipotentCommutator k (A.reindex e e) := by
  let φ := Matrix.reindexRingEquiv R e
  obtain ⟨X, Y, hX, hY, rfl⟩ := isUnipotentCommutator_iff.mp hA
  rw [isUnipotentCommutator_iff]
  refine ⟨Units.map φ.toMonoidHom X, Units.map φ.toMonoidHom Y,
    isUnipotentOfIndex_reindex e hX, isUnipotentOfIndex_reindex e hY, ?_⟩
  change φ (X.val * Y.val * X⁻¹.val * Y⁻¹.val) =
    φ X.val * φ Y.val * φ X⁻¹.val * φ Y⁻¹.val
  simp [map_mul]

/-- Reindexing preserves `IsProdAtMostCommutators k r`. -/
theorem isProdAtMostCommutators_reindex (e : Fin m ≃ Fin n) {A : Matrix (Fin m) (Fin m) R}
    (hA : IsProdAtMostCommutators k r A) : IsProdAtMostCommutators k r (A.reindex e e) := by
  let φ := Matrix.reindexRingEquiv R e
  obtain ⟨t, ht, hAt⟩ := isProdAtMostCommutators_iff.mp hA
  obtain ⟨cs, hlen, hcs, rfl⟩ := isProdOfCommutators_iff.mp hAt
  rw [isProdAtMostCommutators_iff]
  refine ⟨t, ht, ?_⟩
  rw [isProdOfCommutators_iff]
  refine ⟨cs.map (fun C ↦ C.reindex e e), by simpa using hlen, fun D hD ↦ ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
    exact isUnipotentCommutator_reindex e (hcs C hC)
  · change φ cs.prod = (cs.map (fun C ↦ φ C)).prod
    exact map_list_prod φ cs

end Reindexing

section ConjugationAndScalar

private lemma sl_inv_conj_tfae {n : ℕ} {F : Type*} [Field F]
    (Q : Matrix (Fin n) (Fin n) F → Prop)
    (hinv : ∀ u : GL (Fin n) F, Q (u⁻¹ : GL (Fin n) F).val ↔ Q u.val)
    (hconj : ∀ P : GL (Fin n) F, ∀ M, Q (P.val * M * P⁻¹.val) ↔ Q M)
    (A : SL(n, F)) (P : GL (Fin n) F) :
    List.TFAE [
      Q (A : Matrix (Fin n) (Fin n) F),
      Q ((A⁻¹ : SL(n, F)) : Matrix (Fin n) (Fin n) F),
      Q ((P : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) *
        ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))
    ] := by
  have h12 : Q (A : Matrix (Fin n) (Fin n) F) ↔
      Q ((A⁻¹ : SL(n, F)) : Matrix (Fin n) (Fin n) F) := by
    have hi := (hinv (SpecialLinearGroup.toGL A)).symm
    have hcoe : (SpecialLinearGroup.toGL A : GL (Fin n) F).val =
        (A : Matrix (Fin n) (Fin n) F) := rfl
    have hcoei : ((SpecialLinearGroup.toGL A)⁻¹ : GL (Fin n) F).val =
        ((A⁻¹ : SL(n, F)) : Matrix (Fin n) (Fin n) F) := by
      rw [← map_inv]; rfl
    simpa only [hcoe, hcoei] using hi
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := (hconj P (A : Matrix (Fin n) (Fin n) F)).symm
  tfae_finish

/-- **Proposition `prop:papinv`**: for `A ∈ SL_n(F)` and `P ∈ GL_n(F)`, being a `U_k`-matrix is
equivalent for `A`, `A⁻¹`, and `P A P⁻¹`. -/
theorem isUnipotentOfIndex_tfae {n k : ℕ} {F : Type*} [Field F]
    (A : SL(n, F)) (P : GL (Fin n) F) :
    List.TFAE [
      IsUnipotentOfIndex k (A : Matrix (Fin n) (Fin n) F),
      IsUnipotentOfIndex k ((A⁻¹ : SL(n, F)) : Matrix (Fin n) (Fin n) F),
      IsUnipotentOfIndex k ((P : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) *
        ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))
    ] :=
  sl_inv_conj_tfae (IsUnipotentOfIndex k) IsUnipotentOfIndex.inv_iff
    IsUnipotentOfIndex.conj_iff A P

/-- **Proposition `rmk:houtowang`**: every commutator of `U_k`-matrices is a product of at most
two `U_k`-matrices. -/
theorem isProdAtMostUnipotents_two_of_isUnipotentCommutator {n k : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentCommutator k A) :
    IsProdAtMostUnipotents k 2 A := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isUnipotentCommutator_iff.mp hA
  rw [isProdAtMostUnipotents_iff]
  refine ⟨[X.val, (Y * X⁻¹ * Y⁻¹ : GL (Fin n) R).val], by simp, fun U hU ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact hX
    · have hXinv : IsUnipotentOfIndex k (X⁻¹ : GL (Fin n) R).val :=
        (IsUnipotentOfIndex.inv_iff X).mpr hX
      simpa only [Units.val_mul, mul_assoc] using (IsUnipotentOfIndex.conj_iff Y X⁻¹.val).mpr hXinv
  · simp only [List.prod_cons, List.prod_nil, mul_one, Units.val_mul, mul_assoc]

/-- Any product of at most `r` commutators of `U_k`-matrices is a product of at most `2 * r`
`U_k`-matrices. -/
theorem isProdAtMostUnipotents_mul_two_of_isProdAtMostCommutators {n k r : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsProdAtMostCommutators k r A) :
    IsProdAtMostUnipotents k (2 * r) A := by
  obtain ⟨t, ht, hAt⟩ := isProdAtMostCommutators_iff.mp hA
  obtain ⟨cs, hlen, hcs, rfl⟩ := isProdOfCommutators_iff.mp hAt
  suffices h : ∀ ds : List (Matrix (Fin n) (Fin n) R),
      (∀ C ∈ ds, IsUnipotentCommutator k C) →
      IsProdAtMostUnipotents k (2 * ds.length) ds.prod by
    exact isProdAtMostUnipotents_mono (by omega) (h cs hcs)
  intro ds hds
  induction ds with
  | nil => exact one_isProdAtMostUnipotents k 0
  | cons C ds ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (2 * ds.length) 2, List.prod_cons]
    exact isProdAtMostUnipotents_mul
      (isProdAtMostUnipotents_two_of_isUnipotentCommutator (hds C List.mem_cons_self))
      (ih fun D hD ↦ hds D (List.mem_cons_of_mem C hD))

/-- **Proposition `id` (uniqueness)**: the only scalar matrix that can be a commutator of
`U_k`-matrices over a field is `1`. -/
theorem eq_one_of_mem_range_scalar_of_isUnipotentCommutator {n k : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hscal : A ∈ Set.range (Matrix.scalar (Fin n)))
    (hcomm : IsUnipotentCommutator k A) : A = 1 := by
  obtain ⟨lam, rfl⟩ := hscal
  obtain ⟨X, Y, hX, _, hXY⟩ := isUnipotentCommutator_iff.mp hcomm
  have hlam : (lam • (X : Matrix (Fin n) (Fin n) F)) =
      ((Y⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * X.val *
        (Y : Matrix (Fin n) (Fin n) F) := by
    have hmul : (Matrix.scalar (Fin n) lam) * (Y * X * Y⁻¹ : GL (Fin n) F).val = X.val := by
      rw [hXY]; simp [mul_assoc]
    have hmul' : (Y : Matrix (Fin n) (Fin n) F) * (lam • X.val) *
        ((Y⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = X.val := by
      calc
        Y.val * (lam • X.val) * Y⁻¹.val = lam • (Y.val * X.val * Y⁻¹.val) := by simp
        _ = (Matrix.scalar (Fin n) lam) * (Y * X * Y⁻¹ : GL (Fin n) F).val := by
          ext i j; simp [Matrix.scalar_apply, Units.val_mul, mul_assoc]
        _ = X.val := hmul
    calc
      lam • X.val = Y⁻¹.val * (Y.val * (lam • X.val) * Y⁻¹.val) * Y.val := by
        simp [mul_assoc]
      _ = Y⁻¹.val * X.val * Y.val := by rw [hmul']
  have hlamU : IsUnipotentOfIndex k (lam • (X : Matrix (Fin n) (Fin n) F)) := by
    rw [hlam]
    simpa only [inv_inv] using (IsUnipotentOfIndex.conj_iff Y⁻¹ X.val).mpr hX
  have h1 := (hasEigenvalue_iff_eq_one_of_isUnipotentOfIndex hX 1).mpr rfl
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hv1 : X.val *ᵥ v = v := by simpa [Module.End.mem_eigenspace_iff] using hv.1
  have heig_lam : Module.End.HasEigenvalue (lam • X.val).mulVecLin lam :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by
        change (lam • X.val) *ᵥ v = lam • v; rw [Matrix.smul_mulVec, hv1]), hv0⟩
  have hlam_eq : lam = 1 :=
    (hasEigenvalue_iff_eq_one_of_isUnipotentOfIndex hlamU lam).mp heig_lam
  rw [hlam_eq]
  exact Matrix.diagonal_one

/-- When `1 ≤ k ≤ n`, `1 : Matrix (Fin n) (Fin n) F` is a commutator of `U_k`-matrices
(via `[I_{n-k} ⊕ J_k(1), I_{n-k} ⊕ J_k(1)]`). -/
theorem one_isUnipotentCommutator_of_le {n k : ℕ} {F : Type*} [Field F]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsUnipotentCommutator k (1 : Matrix (Fin n) (Fin n) F) := by
  have hJ : IsUnipotentOfIndex k (upperJordanBlock k (1 : F)) := by
    rw [isUnipotentOfIndex_iff,
      show (1 : Matrix (Fin k) (Fin k) F) = Matrix.scalar (Fin k) 1 from Matrix.diagonal_one.symm,
      upperJordanBlock_sub_scalar, ← upperJordanBlock_zero]
    refine ⟨(upperJordanBlock_zero_pow_eq_zero_iff k k hk1).mpr le_rfl, fun hzero ↦ ?_⟩
    have hle := (upperJordanBlock_zero_pow_eq_zero_iff k (k - 1) hk1).mp hzero
    omega
  let e : Fin (n - k + k) ≃ Fin n := finCongr (Nat.sub_add_cancel hkn)
  let Z0 : Matrix (Fin (n - k + k)) (Fin (n - k + k)) F :=
    blockDirectSum (1 : Matrix (Fin (n - k)) (Fin (n - k)) F) (upperJordanBlock k 1)
  have hZ0 : IsUnipotentOfIndex k Z0 := isUnipotentOfIndex_blockDirectSum_one_left hJ
  exact (isUnipotentOfIndex_reindex e hZ0).one_isUnipotentCommutator

/-- **Proposition `id` (complete characterization for `1 ≤ k ≤ n`)**: a scalar matrix over a
field is a commutator of `U_k`-matrices if and only if it is the identity matrix. -/
theorem mem_range_scalar_isUnipotentCommutator_iff {n k : ℕ} {F : Type*} [Field F]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {A : Matrix (Fin n) (Fin n) F}
    (hscal : A ∈ Set.range (Matrix.scalar (Fin n))) :
    IsUnipotentCommutator k A ↔ A = 1 :=
  ⟨eq_one_of_mem_range_scalar_of_isUnipotentCommutator hscal,
    fun h ↦ h ▸ one_isUnipotentCommutator_of_le hk1 hkn⟩

/-- **Proposition `prop:rmk2.1`**: for `A ∈ SL_n(F)` and `P ∈ GL_n(F)`, being a product of `r`
commutators of `U_k`-matrices is equivalent for `A`, `A⁻¹`, and `P A P⁻¹`. -/
theorem isProdOfCommutators_tfae {n k r : ℕ} {F : Type*} [Field F]
    (A : SL(n, F)) (P : GL (Fin n) F) :
    List.TFAE [
      IsProdOfCommutators k r (A : Matrix (Fin n) (Fin n) F),
      IsProdOfCommutators k r ((A⁻¹ : SL(n, F)) : Matrix (Fin n) (Fin n) F),
      IsProdOfCommutators k r ((P : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) *
        ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))
    ] :=
  sl_inv_conj_tfae (IsProdOfCommutators k r) isProdOfCommutators_inv_iff
    isProdOfCommutators_conj_iff A P

/-- Variant of `prop:rmk2.1` for products of at most `r` commutators of `U_k`-matrices. -/
theorem isProdAtMostCommutators_tfae {n k r : ℕ} {F : Type*} [Field F]
    (A : SL(n, F)) (P : GL (Fin n) F) :
    List.TFAE [
      IsProdAtMostCommutators k r (A : Matrix (Fin n) (Fin n) F),
      IsProdAtMostCommutators k r ((A⁻¹ : SL(n, F)) : Matrix (Fin n) (Fin n) F),
      IsProdAtMostCommutators k r ((P : Matrix (Fin n) (Fin n) F) *
        (A : Matrix (Fin n) (Fin n) F) * ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))
    ] :=
  sl_inv_conj_tfae (IsProdAtMostCommutators k r) isProdAtMostCommutators_inv_iff
    isProdAtMostCommutators_conj_iff A P

end ConjugationAndScalar

/-! ### 3. Block direct sums of commutator products (`prop:I_2+prod`) -/

section BlockDirectSumCommutators

variable {m n k r s : ℕ} {R : Type*} [Ring R]

private lemma list_prod_blockDirectSum
    (l₁ : List (Matrix (Fin m) (Fin m) R)) (l₂ : List (Matrix (Fin n) (Fin n) R))
    (hlen : l₁.length = l₂.length) :
    (List.zipWith blockDirectSum l₁ l₂).prod = blockDirectSum l₁.prod l₂.prod := by
  induction l₁ generalizing l₂ with
  | nil =>
    obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp hlen.symm
    simp [blockDirectSum_one]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.prod_cons, ih l₂ hlen, blockDirectSum_mul]

private lemma isUnipotentCommutator_blockDirectSum_comm
    {C : Matrix (Fin m) (Fin m) R} {D : Matrix (Fin n) (Fin n) R}
    (hC : IsUnipotentCommutator k C) (hD : IsUnipotentCommutator k D) :
    IsUnipotentCommutator k (blockDirectSum C D) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isUnipotentCommutator_iff.mp hC
  obtain ⟨V, W, hV, hW, rfl⟩ := isUnipotentCommutator_iff.mp hD
  rw [isUnipotentCommutator_iff]
  refine ⟨blockDirectSum_toGL X V, blockDirectSum_toGL Y W, ?_, ?_, ?_⟩
  · rw [coe_blockDirectSum_toGL]; exact isUnipotentOfIndex_blockDirectSum_both hX hV
  · rw [coe_blockDirectSum_toGL]; exact isUnipotentOfIndex_blockDirectSum_both hY hW
  · simp only [blockDirectSum_toGL_inv, ← blockDirectSum_toGL_mul, coe_blockDirectSum_toGL,
      Units.val_mul]

private lemma isUnipotentCommutator_blockDirectSum_one_left
    {D : Matrix (Fin n) (Fin n) R} (hD : IsUnipotentCommutator k D) :
    IsUnipotentCommutator k (blockDirectSum (1 : Matrix (Fin m) (Fin m) R) D) := by
  obtain ⟨V, W, hV, hW, rfl⟩ := isUnipotentCommutator_iff.mp hD
  rw [isUnipotentCommutator_iff]
  refine ⟨blockDirectSum_toGL 1 V, blockDirectSum_toGL 1 W, ?_, ?_, ?_⟩
  · rw [coe_blockDirectSum_toGL, Units.val_one]
    exact isUnipotentOfIndex_blockDirectSum_one_left hV
  · rw [coe_blockDirectSum_toGL, Units.val_one]
    exact isUnipotentOfIndex_blockDirectSum_one_left hW
  · simp only [blockDirectSum_toGL_inv, inv_one, ← blockDirectSum_toGL_mul, mul_one,
      coe_blockDirectSum_toGL, Units.val_one, Units.val_mul]

private lemma isUnipotentCommutator_blockDirectSum_one_right
    {C : Matrix (Fin m) (Fin m) R} (hC : IsUnipotentCommutator k C) :
    IsUnipotentCommutator k (blockDirectSum C (1 : Matrix (Fin n) (Fin n) R)) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isUnipotentCommutator_iff.mp hC
  rw [isUnipotentCommutator_iff]
  refine ⟨blockDirectSum_toGL X 1, blockDirectSum_toGL Y 1, ?_, ?_, ?_⟩
  · rw [coe_blockDirectSum_toGL, Units.val_one]
    exact isUnipotentOfIndex_blockDirectSum_one_right hX
  · rw [coe_blockDirectSum_toGL, Units.val_one]
    exact isUnipotentOfIndex_blockDirectSum_one_right hY
  · simp only [blockDirectSum_toGL_inv, inv_one, ← blockDirectSum_toGL_mul, mul_one,
      coe_blockDirectSum_toGL, Units.val_one, Units.val_mul]

/-- **Proposition `prop:I_2+prod` (exact-length version)**: if `A` and `B` are products of `r`
and `s` commutators of `U_k`-matrices respectively, then `A ⊕ B` is a product of `max r s`
commutators of `U_k`-matrices. -/
theorem isProdOfCommutators_blockDirectSum {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin n) (Fin n) R}
    (hA : IsProdOfCommutators k r A) (hB : IsProdOfCommutators k s B) :
    IsProdOfCommutators k (max r s) (blockDirectSum A B) := by
  obtain ⟨cs, hlenC, hcs, rfl⟩ := isProdOfCommutators_iff.mp hA
  obtain ⟨ds, hlenD, hds, rfl⟩ := isProdOfCommutators_iff.mp hB
  rw [isProdOfCommutators_iff]
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs]
    let pad : List (Matrix (Fin m) (Fin m) R) := cs ++ List.replicate (s - r) 1
    have hpad_len : pad.length = ds.length := by
      simp [pad, hlenC, hlenD]; omega
    have hpad_prod : pad.prod = cs.prod := by simp [pad]
    refine ⟨List.zipWith blockDirectSum pad ds, by simp [hpad_len, hlenD], fun E hE ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE
      have hip : i < pad.length := by simpa [hpad_len] using hi
      have hid : i < ds.length := by simpa [hpad_len] using hip
      rw [List.getElem_zipWith]
      by_cases hic : i < cs.length
      · have hC : pad[i] = cs[i] := by simp [pad, hic]
        rw [hC]
        exact isUnipotentCommutator_blockDirectSum_comm
          (hcs _ (List.getElem_mem hic)) (hds _ (List.getElem_mem hid))
      · have h1 : pad[i] = (1 : Matrix (Fin m) (Fin m) R) := by
          simp [pad, List.getElem_append_right (Nat.le_of_not_lt hic)]
        rw [h1]
        exact isUnipotentCommutator_blockDirectSum_one_left (hds _ (List.getElem_mem hid))
    · rw [list_prod_blockDirectSum pad ds hpad_len, hpad_prod]
  · rw [max_eq_left hsr]
    let pad : List (Matrix (Fin n) (Fin n) R) := ds ++ List.replicate (r - s) 1
    have hpad_len : cs.length = pad.length := by
      simp [pad, hlenC, hlenD]; omega
    have hpad_prod : pad.prod = ds.prod := by simp [pad]
    refine ⟨List.zipWith blockDirectSum cs pad,
      by simp [pad, hlenD]; omega, fun E hE ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE
      have hic : i < cs.length := by simpa [hpad_len] using hi
      have hip : i < pad.length := by simpa [hpad_len] using hic
      rw [List.getElem_zipWith]
      by_cases hid : i < ds.length
      · have hD : pad[i] = ds[i] := by simp [pad, hid]
        rw [hD]
        exact isUnipotentCommutator_blockDirectSum_comm
          (hcs _ (List.getElem_mem hic)) (hds _ (List.getElem_mem hid))
      · have h1 : pad[i] = (1 : Matrix (Fin n) (Fin n) R) := by
          simp [pad, List.getElem_append_right (Nat.le_of_not_lt hid)]
        rw [h1]
        exact isUnipotentCommutator_blockDirectSum_one_right (hcs _ (List.getElem_mem hic))
    · rw [list_prod_blockDirectSum cs pad hpad_len, hpad_prod]

/-- **Proposition `prop:I_2+prod`**: if `A` and `B` are products of at most `r` and `s` commutators
of `U_k`-matrices, then `A ⊕ B` is a product of at most `max r s` commutators of `U_k`-matrices. -/
theorem isProdAtMostCommutators_blockDirectSum {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin n) (Fin n) R}
    (hA : IsProdAtMostCommutators k r A) (hB : IsProdAtMostCommutators k s B) :
    IsProdAtMostCommutators k (max r s) (blockDirectSum A B) := by
  obtain ⟨t₁, ht₁, hAt₁⟩ := isProdAtMostCommutators_iff.mp hA
  obtain ⟨t₂, ht₂, hAt₂⟩ := isProdAtMostCommutators_iff.mp hB
  rw [isProdAtMostCommutators_iff]
  exact ⟨max t₁ t₂, max_le_max ht₁ ht₂, isProdOfCommutators_blockDirectSum hAt₁ hAt₂⟩

/-- `prop:I_2+prod` specialization: `A ⊕ I_n` is a product of at most `r` commutators of
`U_k`-matrices whenever `A` is. -/
theorem isProdAtMostCommutators_blockDirectSum_one_right {A : Matrix (Fin m) (Fin m) R}
    (hA : IsProdAtMostCommutators k r A) :
    IsProdAtMostCommutators k r (blockDirectSum A (1 : Matrix (Fin n) (Fin n) R)) := by
  simpa using isProdAtMostCommutators_blockDirectSum hA (one_isProdAtMostCommutators (n := n) k 0)

/-- `prop:I_2+prod` specialization: `I_m ⊕ B` is a product of at most `s` commutators of
`U_k`-matrices whenever `B` is. -/
theorem isProdAtMostCommutators_blockDirectSum_one_left {B : Matrix (Fin n) (Fin n) R}
    (hB : IsProdAtMostCommutators k s B) :
    IsProdAtMostCommutators k s (blockDirectSum (1 : Matrix (Fin m) (Fin m) R) B) := by
  simpa using isProdAtMostCommutators_blockDirectSum (one_isProdAtMostCommutators (n := m) k 0) hB

/-- `n`-ary block-diagonal form of `prop:I_2+prod` for `sigmaBlockDiag`: if every block `B i` is
a product of at most `r` commutators of `U_k`-matrices, then so is `sigmaBlockDiag d hsum B`. -/
theorem isProdAtMostCommutators_sigmaBlockDiag {p n : ℕ} (d : Fin p → ℕ)
    (hsum : ∑ i, d i = n) (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
    (hB : ∀ i, IsProdAtMostCommutators k r (B i)) :
    IsProdAtMostCommutators k r (sigmaBlockDiag d hsum B) := by
  induction p generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hsum.symm
    rw [show sigmaBlockDiag d hsum B = 1 from Subsingleton.elim _ _]
    exact one_isProdAtMostCommutators k r
  | succ p ih =>
    let d₀ : Fin p → ℕ := fun i ↦ d i.castSucc
    have hsum_split : ∑ i : Fin p, d₀ i + d (Fin.last p) = n := by
      simpa [d₀, Fin.sum_univ_castSucc] using hsum
    let D₀ := sigmaBlockDiag d₀ rfl (fun i ↦ B i.castSucc)
    have hD₀ : IsProdAtMostCommutators k r D₀ := ih d₀ rfl (fun i ↦ B i.castSucc) fun i ↦ hB _
    have hDS : IsProdAtMostCommutators k r (blockDirectSum D₀ (B (Fin.last p))) := by
      simpa using isProdAtMostCommutators_blockDirectSum hD₀ (hB (Fin.last p))
    let e : Fin (∑ i : Fin p, d₀ i + d (Fin.last p)) ≃ Fin n := finCongr hsum_split
    have heq : (blockDirectSum D₀ (B (Fin.last p))).reindex e e =
        sigmaBlockDiag d hsum B := by
      let ep : (Σ q : Fin p, Fin (d₀ q)) ≃ Fin (∑ i : Fin p, d₀ i) := finSigmaFinEquiv
      have hc (q : Fin p) (a : Fin (d₀ q)) :
          e (Fin.castAdd (d (Fin.last p)) (ep ⟨q, a⟩)) =
            Fin.cast hsum (finSigmaFinEquiv ⟨q.castSucc, a⟩) := by
        refine Fin.ext ?_
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, ep,
          finSigmaFinEquiv_apply]
        rfl
      have hn (a : Fin (d (Fin.last p))) :
          e (Fin.natAdd (∑ i : Fin p, d₀ i) a) =
            Fin.cast hsum (finSigmaFinEquiv ⟨Fin.last p, a⟩) := by
        refine Fin.ext ?_
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
        rfl
      have hre : ∀ x y, ((blockDirectSum D₀ (B (Fin.last p))).reindex e e) (e x) (e y) =
          sigmaBlockDiag d hsum B (e x) (e y) := by
        intro x y
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
        obtain ⟨x₁ | x₂, rfl⟩ := finSumFinEquiv.surjective x <;>
          obtain ⟨y₁ | y₂, rfl⟩ := finSumFinEquiv.surjective y <;>
          simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
            blockDirectSum_apply_castAdd_castAdd, blockDirectSum_apply_castAdd_natAdd,
            blockDirectSum_apply_natAdd_castAdd, blockDirectSum_apply_natAdd_natAdd]
        · obtain ⟨⟨q₁, a₁⟩, rfl⟩ := ep.surjective x₁
          obtain ⟨⟨q₂, a₂⟩, rfl⟩ := ep.surjective y₁
          rw [hc, hc]
          rcases eq_or_ne q₁ q₂ with rfl | hq
          · simp only [sigmaBlockDiag_apply_same]
            simpa [D₀] using sigmaBlockDiag_apply_same d₀ rfl (fun i ↦ B i.castSucc) q₁ a₁ a₂
          · rw [sigmaBlockDiag_apply_ne d hsum B (Fin.castSucc_inj.ne.mpr hq)]
            simpa [D₀] using sigmaBlockDiag_apply_ne d₀ rfl (fun i ↦ B i.castSucc) hq a₁ a₂
        · obtain ⟨⟨q₁, a₁⟩, rfl⟩ := ep.surjective x₁
          rw [hc, hn]
          exact (sigmaBlockDiag_apply_ne d hsum B (Fin.castSucc_lt_last q₁).ne a₁ y₂).symm
        · obtain ⟨⟨q₂, a₂⟩, rfl⟩ := ep.surjective y₁
          rw [hn, hc]
          exact (sigmaBlockDiag_apply_ne d hsum B (Fin.castSucc_lt_last q₂).ne.symm x₂ a₂).symm
        · rw [hn, hn, sigmaBlockDiag_apply_same]
      ext a b
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      exact hre x y
    rw [← heq]
    exact isProdAtMostCommutators_reindex e hDS

/-- Uniform-size block-diagonal form of `prop:I_2+prod`: if each `B i` is a product of at most `r`
commutators of `U_k`-matrices, then so is `blockDiagConst p d B`. -/
theorem isProdAtMostCommutators_blockDiagConst {p d : ℕ}
    (B : Fin p → Matrix (Fin d) (Fin d) R)
    (hB : ∀ i, IsProdAtMostCommutators k r (B i)) :
    IsProdAtMostCommutators k r (blockDiagConst p d B) := by
  rw [blockDiagConst_def]
  exact isProdAtMostCommutators_sigmaBlockDiag (fun _ : Fin p ↦ d) (by simp) B hB

end BlockDirectSumCommutators

end Papers.arxiv_2409_13339
