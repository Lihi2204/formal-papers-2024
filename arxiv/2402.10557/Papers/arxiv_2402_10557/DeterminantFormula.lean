module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10557.DeterminantFormula.BlockAlgebra
public import Papers.arxiv_2402_10557.DeterminantFormula.SpectralPhiPoly

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Determinant Formula and Spectral Decomposition for $H_m$-Joins

This module formalizes Subsection 2.3 (`premain`) and Section 3 (`lem2`, `lem3`, `mainn`,
Remark `\ref{defnfg}`, and `mainnn`) of R. Ganeshbabu and G. Arunkumar, *"On the spectrum of
generalized $H$-join operation constrained by indexing maps -- I"* (`arXiv:2402.10557`).

Submodules `DeterminantFormula.BlockAlgebra` and `DeterminantFormula.SpectralPhiPoly` are
`public import`ed above and contain Sections 1–5; this leaf proves Section 6 (`mainnn`,
Theorem 3). All determinant formulas, `PhiPoly` identities, and eigenspace multiplicity theorems
hold for arbitrary real Hermitian blocks `M : ∀ i, Matrix (V i) (V i) ℝ` with arbitrary couplings
`W : Matrix ι ι ℝ` (`blockWeightJoin_*`, `blockHmJoin_*`) and specialize to `hmJoin H G I`.

## Source correspondence

* Subsection 2.3 (`\label{premain}`, `\eqref{maineqn}`, L455–476): `premainMatrix`,
  `premainTildeRat`, `premainTildeScalar`, `premain_det_ratFunc`, `premain_det_scalar`
  (in `DeterminantFormula.BlockAlgebra`).
* Subsection 3.1 (`\label{lem2}`, L584–625): `det_fromBlocks_topLeft_unit`,
  `det_fromBlocks_botRight_unit`, `det_one_add_mul_comm'`, `det_add_mul_comm'`
  (in `DeterminantFormula.BlockAlgebra`).
* Subsection 3.1 (`\label{mainn}`, `\eqref{maine}`, L628–820):
  `det_blockDiagonal_add_mul_blockDiagonal`, `blockWeightJoinMatrix`, `blockJoinMatrix`,
  `blockHmJoin_det_ratFunc`, `blockHmJoin_det_scalar`, `hmJoin_charpoly_ratFunc`,
  `hmJoin_det_scalar` (in `DeterminantFormula.BlockAlgebra`).
* Subsection 3.1 (Remark `\ref{defnfg}`, `\eqref{4.7}`–`\eqref{4.8}`, L821–859):
  `transpose_mul_eigenspaceProj_mul_ne_zero_iff`,
  `eigenspaceProj_mul_ne_zero_iff_isEMainEigenvalue`, `ratMainFuncDiag_eq_sum_isEMainEigenvalue`,
  `mainMinimalPoly`, `mainNumerMatrix`, `mainMinimalPoly_smul_ratMainFuncDiag`, `PhiPoly`,
  `blockHmJoin_charpoly_mul_eq`, `hmJoin_charpoly_mul_eq`
  (in `DeterminantFormula.SpectralPhiPoly`).
* Subsection 3.1 (`\label{mainnn}`, L860–867): `blockHmJoin_eigenvalueMultiplicity_nonmain_ge`,
  `hmJoin_eigenvalueMultiplicity_nonmain_ge`, `blockHmJoin_eigenvalueMultiplicity_main_ge`,
  `hmJoin_eigenvalueMultiplicity_main_ge`, `blockHmJoin_eigenvalueMultiplicity_sum_ge`,
  `hmJoin_eigenvalueMultiplicity_sum_ge`, `blockHmJoin_remaining_root_Phi`,
  `hmJoin_remaining_root_Phi`.

## Formalization Notes

None for these sections.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_10557

/-! ### 6. Eigenvalue multiplicities and remaining roots (Theorem 3 / `mainnn`) -/

section Mainnn

/-- Guaranteed carried integer multiplicity `(mult_i(λ) - m)` if `λ` is `E`-main and `mult_i(λ)`
otherwise, avoiding `ℕ` underflow. -/
noncomputable def carriedMultiplicity {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ]
    (M : Matrix U U ℝ) (E : Matrix U κ ℝ) (lam : ℝ) : ℤ := by
  classical
  exact if IsEMainEigenvalue M E lam then (M.charpoly.roots.count lam : ℤ) - Fintype.card κ
    else (M.charpoly.roots.count lam : ℤ)

@[simp]
theorem carriedMultiplicity_of_isEMain {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ]
    {M : Matrix U U ℝ} {E : Matrix U κ ℝ} {lam : ℝ} (h : IsEMainEigenvalue M E lam) :
    carriedMultiplicity M E lam = (M.charpoly.roots.count lam : ℤ) - Fintype.card κ := by
  classical
  simp [carriedMultiplicity, h]

@[simp]
theorem carriedMultiplicity_of_not_isEMain {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ]
    {M : Matrix U U ℝ} {E : Matrix U κ ℝ} {lam : ℝ} (h : ¬ IsEMainEigenvalue M E lam) :
    carriedMultiplicity M E lam = (M.charpoly.roots.count lam : ℤ) := by
  classical
  simp [carriedMultiplicity, h]

theorem carriedMultiplicity_eq_ite {U κ : Type*} [Fintype U] [DecidableEq U] [Fintype κ]
    (M : Matrix U U ℝ) (E : Matrix U κ ℝ) (lam : ℝ) [Decidable (IsEMainEigenvalue M E lam)] :
    carriedMultiplicity M E lam =
      if IsEMainEigenvalue M E lam then (M.charpoly.roots.count lam : ℤ) - Fintype.card κ
      else (M.charpoly.roots.count lam : ℤ) := by
  by_cases h : IsEMainEigenvalue M E lam <;> simp [h]

/-- For any real Hermitian matrix `M`, the geometric multiplicity of `μ` equals its root
multiplicity in `M.charpoly`. -/
theorem isHermitian_finrank_eigenspace_eq_count_roots {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace M.toLin' μ) = M.charpoly.roots.count μ := by
  classical
  let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  have hmap : Submodule.map e.toLinearMap (Module.End.eigenspace (Matrix.toEuclideanLin M) μ) =
      Module.End.eigenspace M.toLin' μ := by
    ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Module.End.mem_eigenspace_iff,
      Matrix.toLpLin_apply, Matrix.toLin'_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [e] using congrArg WithLp.ofLp hx
    · intro hv; refine ⟨WithLp.toLp 2 v, ?_, rfl⟩; ext u; simpa using congrFun hv u
  rw [← hmap, LinearEquiv.finrank_map_eq,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).card_filter_eigenvalues_eq
      finrank_euclideanSpace μ,
    hM.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma finrank_eigenspace_le_count_roots {U : Type*} [Fintype U] [DecidableEq U]
    (A : Matrix U U ℝ) (lam : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace A.toLin' lam) ≤ A.charpoly.roots.count lam :=
  by simpa [Matrix.charpoly_toLin', Polynomial.count_roots] using
    LinearMap.finrank_eigenspace_le A.toLin' lam

private lemma finrank_eigenspace_inf_ker_ge_nonmain {U κ : Type*} [Fintype U] [DecidableEq U]
    {M : Matrix U U ℝ} (hM : M.IsHermitian) {E : Matrix U κ ℝ} {lam : ℝ}
    (hnon : ¬ IsEMainEigenvalue M E lam) :
    M.charpoly.roots.count lam ≤
      Module.finrank ℝ ↥(Module.End.eigenspace M.toLin' lam ⊓ LinearMap.ker Eᵀ.toLin') := by
  have hle : Module.End.eigenspace M.toLin' lam ≤ LinearMap.ker Eᵀ.toLin' := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    by_contra hne; exact hnon (isEMainEigenvalue_iff_transpose.mpr ⟨v, hv, hne⟩)
  rw [inf_of_le_left hle, isHermitian_finrank_eigenspace_eq_count_roots hM lam]

private lemma finrank_eigenspace_inf_ker_ge_main {U κ : Type*} [Fintype U] [DecidableEq U]
    [Fintype κ] {M : Matrix U U ℝ} (hM : M.IsHermitian) (E : Matrix U κ ℝ) (lam : ℝ) :
    (M.charpoly.roots.count lam : ℤ) - Fintype.card κ ≤
      Module.finrank ℝ ↥(Module.End.eigenspace M.toLin' lam ⊓ LinearMap.ker Eᵀ.toLin') := by
  let φ : (Module.End.eigenspace M.toLin' lam) →ₗ[ℝ] (κ → ℝ) :=
    Eᵀ.toLin'.comp (Module.End.eigenspace M.toLin' lam).subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ Fintype.card κ :=
    le_trans (Submodule.finrank_le (LinearMap.range φ)) (Module.finrank_fintype_fun_eq_card ℝ).le
  have hker : Module.finrank ℝ (LinearMap.ker φ) ≤
      Module.finrank ℝ ↥(Module.End.eigenspace M.toLin' lam ⊓ LinearMap.ker Eᵀ.toLin') := by
    rw [← Submodule.finrank_map_subtype_eq _ (LinearMap.ker φ)]
    refine Submodule.finrank_mono ?_
    rintro v ⟨⟨x, hxS⟩, hxker, rfl⟩
    exact ⟨hxS, by simpa [φ] using hxker⟩
  have hS : Module.finrank ℝ (Module.End.eigenspace M.toLin' lam) = M.charpoly.roots.count lam :=
    isHermitian_finrank_eigenspace_eq_count_roots hM lam
  omega

private noncomputable def zeroExtendLin {ι : Type*} {V : ι → Type*} [DecidableEq ι] (i : ι) :
    (V i → ℝ) →ₗ[ℝ] ((Σ j, V j) → ℝ) where
  toFun v x := if h : x.1 = i then v (h ▸ x.2) else 0
  map_add' u v := by ext ⟨j, y⟩; by_cases hj : j = i <;> simp [hj]
  map_smul' c v := by ext ⟨j, y⟩; by_cases hj : j = i <;> simp [hj]

private lemma zeroExtendLin_apply_same {ι : Type*} {V : ι → Type*} [DecidableEq ι] (i : ι)
    (v : V i → ℝ) (y : V i) : zeroExtendLin i v ⟨i, y⟩ = v y := by simp [zeroExtendLin]

private lemma zeroExtendLin_apply_ne {ι : Type*} {V : ι → Type*} [DecidableEq ι] {i j : ι}
    (hij : j ≠ i) (v : V i → ℝ) (y : V j) : zeroExtendLin i v ⟨j, y⟩ = 0 := by
  simp [zeroExtendLin, hij]

private lemma zeroExtendLin_injective {ι : Type*} {V : ι → Type*} [DecidableEq ι] (i : ι) :
    Function.Injective (zeroExtendLin (V := V) i) := by
  intro u v huv; ext y; simpa [zeroExtendLin_apply_same] using congrFun huv ⟨i, y⟩

private lemma blockDiagonal'_mulVec_zeroExtendLin {ι₀ : Type*} {V₀ W₀ : ι₀ → Type*}
    [Fintype ι₀] [DecidableEq ι₀] [∀ j, Fintype (V₀ j)] (B : ∀ j, Matrix (W₀ j) (V₀ j) ℝ)
    (i : ι₀) (v : V₀ i → ℝ) :
    Matrix.blockDiagonal' B *ᵥ zeroExtendLin i v = zeroExtendLin i (B i *ᵥ v) := by
  ext ⟨j, a⟩
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    by_cases hji : j = i
    · subst hji; simp [zeroExtendLin_apply_same, Matrix.mulVec, dotProduct]
    · simp [zeroExtendLin_apply_ne hji]
  · intro k _ hk
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

variable {ι κ : Type*} {V : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (V i)] [DecidableEq κ]

private lemma zeroExtendLin_mulVec_blockWeightJoinMatrix [Fintype κ] (W : Matrix ι ι ℝ)
    (M : ∀ j, Matrix (V j) (V j) ℝ) (E : ∀ j, Matrix (V j) κ ℝ) {i : ι} {lam : ℝ}
    {v : V i → ℝ} (hv : M i *ᵥ v = lam • v) (hE : (E i)ᵀ *ᵥ v = 0) :
    blockWeightJoinMatrix W M E *ᵥ zeroExtendLin i v = lam • zeroExtendLin i v := by
  rw [blockWeightJoinMatrix_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.blockDiagonal'_transpose, blockDiagonal'_mulVec_zeroExtendLin (fun k ↦ (E k)ᵀ), hE,
    map_zero, Matrix.mulVec_zero, add_zero, blockDiagonal'_mulVec_zeroExtendLin, hv, map_smul]

/-- Direct-sum kernel embedding lower bound on geometric multiplicity of `blockWeightJoinMatrix`. -/
theorem finrank_eigenspace_blockWeightJoinMatrix_ge_sum [∀ i, DecidableEq (V i)] [Fintype κ]
    (W : Matrix ι ι ℝ) (M : ∀ i, Matrix (V i) (V i) ℝ) (E : ∀ i, Matrix (V i) κ ℝ) (lam : ℝ) :
    ∑ i : ι,
        Module.finrank ℝ
          ↥(Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin') ≤
      Module.finrank ℝ (Module.End.eigenspace (blockWeightJoinMatrix W M E).toLin' lam) := by
  let S : ι → Submodule ℝ ((Σ j, V j) → ℝ) := fun i ↦
    (Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin').map (zeroExtendLin i)
  have hle : ∀ i, S i ≤ Module.End.eigenspace (blockWeightJoinMatrix W M E).toLin' lam := by
    intro i w ⟨v, ⟨hvM, hvE⟩, hw⟩
    subst hw
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hvM
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply] at hvE
    exact zeroExtendLin_mulVec_blockWeightJoinMatrix W M E hvM hvE
  have hind : iSupIndep S := by
    rw [iSupIndep_def]; intro i
    let Z : Submodule ℝ ((Σ j, V j) → ℝ) :=
      { carrier := {w | ∀ y : V i, w ⟨i, y⟩ = 0}
        zero_mem' := fun _ ↦ rfl
        add_mem' := fun ha hb y ↦ by simp [ha y, hb y]
        smul_mem' := fun c _ ha y ↦ by simp [ha y] }
    have hZ : (⨆ (j) (_ : j ≠ i), S j) ≤ Z := by
      refine iSup₂_le fun j hij w ⟨v, _, hw⟩ y ↦ ?_
      rw [← hw]; exact zeroExtendLin_apply_ne (Ne.symm hij) v y
    rw [Submodule.disjoint_def]; intro w ⟨v, _, hw1⟩ hw2
    have hv0 : v = 0 := by ext y; have hy := hZ hw2 y; rwa [← hw1, zeroExtendLin_apply_same] at hy
    rw [← hw1, hv0, map_zero]
  have hfin : ∀ i, Module.finrank ℝ (S i) =
      Module.finrank ℝ
        ↥(Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin') :=
    fun i ↦ (Submodule.equivMapOfInjective (zeroExtendLin i) (zeroExtendLin_injective i)
      _).symm.finrank_eq
  calc
    ∑ i : ι,
        Module.finrank ℝ
          ↥(Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin') =
        ∑ i : ι, Module.finrank ℝ (S i) := Finset.sum_congr rfl fun i _ ↦ (hfin i).symm
    _ = Module.finrank ℝ ↥(⨆ i, S i) :=
          (TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind).symm
    _ ≤ Module.finrank ℝ (Module.End.eigenspace (blockWeightJoinMatrix W M E).toLin' lam) :=
          Submodule.finrank_mono (iSup_le hle)

private lemma finrank_eigenspace_inf_ker_le_count_roots [∀ i, DecidableEq (V i)] [Fintype κ]
    (W : Matrix ι ι ℝ) (M : ∀ i, Matrix (V i) (V i) ℝ) (E : ∀ i, Matrix (V i) κ ℝ)
    (i : ι) (lam : ℝ) :
    Module.finrank ℝ ↥(Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin') ≤
      (blockWeightJoinMatrix W M E).charpoly.roots.count lam :=
  calc
    Module.finrank ℝ ↥(Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin')
        ≤ ∑ j : ι, Module.finrank ℝ
            ↥(Module.End.eigenspace (M j).toLin' lam ⊓ LinearMap.ker (E j)ᵀ.toLin') :=
          Finset.single_le_sum (f := fun j : ι ↦
              Module.finrank ℝ ↥(Module.End.eigenspace (M j).toLin' lam ⊓
                LinearMap.ker (E j)ᵀ.toLin'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ Module.finrank ℝ (Module.End.eigenspace (blockWeightJoinMatrix W M E).toLin' lam) :=
          finrank_eigenspace_blockWeightJoinMatrix_ge_sum W M E lam
    _ ≤ (blockWeightJoinMatrix W M E).charpoly.roots.count lam :=
          finrank_eigenspace_le_count_roots _ lam

/-- Theorem `\ref{mainnn}` part 1 (general weighted block join). -/
theorem blockWeightJoin_eigenvalueMultiplicity_nonmain_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (W : Matrix ι ι ℝ) {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) {i : ι} {lam : ℝ}
    (hnon : IsENonMainEigenvalue (M i) (E i) lam) :
    (M i).charpoly.roots.count lam ≤ (blockWeightJoinMatrix W M E).charpoly.roots.count lam :=
  le_trans
    (finrank_eigenspace_inf_ker_ge_nonmain (hM i)
      (isENonMainEigenvalue_def (M i) (E i) lam ▸ hnon).2)
    (finrank_eigenspace_inf_ker_le_count_roots W M E i lam)

/-- Theorem `\ref{mainnn}` part 1 for `blockJoinMatrix H M E`. -/
theorem blockHmJoin_eigenvalueMultiplicity_nonmain_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (H : SimpleGraph ι) [DecidableRel H.Adj] {M : ∀ i, Matrix (V i) (V i) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (E : ∀ i, Matrix (V i) κ ℝ) {i : ι} {lam : ℝ}
    (hnon : IsENonMainEigenvalue (M i) (E i) lam) :
    (M i).charpoly.roots.count lam ≤ (blockJoinMatrix H M E).charpoly.roots.count lam :=
  blockWeightJoin_eigenvalueMultiplicity_nonmain_ge (H.adjMatrix ℝ) hM E hnon

/-- Theorem `\ref{mainnn}` part 1 for `hmJoin H G I`. -/
theorem hmJoin_eigenvalueMultiplicity_nonmain_ge [∀ i, DecidableEq (V i)] [Finite κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ)
    [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] {i : ι} {lam : ℝ}
    (hnon : IsENonMainEigenvalue ((G i).adjMatrix ℝ) (indexingMatrix (I i) ℝ) lam) :
    (G i).eigenvalueMultiplicity lam ≤ (hmJoin H G I).eigenvalueMultiplicity lam := by
  let _ := Fintype.ofFinite κ
  simp only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_eigenvalueMultiplicity_nonmain_ge H
    (fun j ↦ (G j).isHermitian_adjMatrix_real) (fun j ↦ indexingMatrix (I j) ℝ) hnon

/-- Theorem `\ref{mainnn}` part 2 (general weighted block join). -/
theorem blockWeightJoin_eigenvalueMultiplicity_main_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (W : Matrix ι ι ℝ) {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) (i : ι) (lam : ℝ) :
    ((M i).charpoly.roots.count lam : ℤ) - Fintype.card κ ≤
      ((blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) := by
  have := finrank_eigenspace_inf_ker_ge_main (hM i) (E i) lam
  have := finrank_eigenspace_inf_ker_le_count_roots W M E i lam; omega

/-- Theorem `\ref{mainnn}` part 2 for `blockJoinMatrix H M E`. -/
theorem blockHmJoin_eigenvalueMultiplicity_main_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (H : SimpleGraph ι) [DecidableRel H.Adj] {M : ∀ i, Matrix (V i) (V i) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (E : ∀ i, Matrix (V i) κ ℝ) (i : ι) (lam : ℝ) :
    ((M i).charpoly.roots.count lam : ℤ) - Fintype.card κ ≤
      ((blockJoinMatrix H M E).charpoly.roots.count lam : ℤ) :=
  blockWeightJoin_eigenvalueMultiplicity_main_ge (H.adjMatrix ℝ) hM E i lam

/-- Theorem `\ref{mainnn}` part 2 for `hmJoin H G I`. -/
theorem hmJoin_eigenvalueMultiplicity_main_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ)
    [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] (i : ι) (lam : ℝ) :
    ((G i).eigenvalueMultiplicity lam : ℤ) - Fintype.card κ ≤
      ((hmJoin H G I).eigenvalueMultiplicity lam : ℤ) := by
  simp only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_eigenvalueMultiplicity_main_ge H
    (fun j ↦ (G j).isHermitian_adjMatrix_real) (fun j ↦ indexingMatrix (I j) ℝ) i lam

/-- Combined carried-multiplicity sum lower bound across all blocks `i : ι`. -/
theorem blockWeightJoin_eigenvalueMultiplicity_sum_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (W : Matrix ι ι ℝ) {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) (lam : ℝ) :
    ∑ i : ι, Int.toNat (carriedMultiplicity (M i) (E i) lam) ≤
      (blockWeightJoinMatrix W M E).charpoly.roots.count lam := by
  classical
  have hsum : ∑ i : ι, Int.toNat (carriedMultiplicity (M i) (E i) lam) ≤ ∑ i : ι,
      Module.finrank ℝ ↥(Module.End.eigenspace (M i).toLin' lam ⊓ LinearMap.ker (E i)ᵀ.toLin') :=
    Finset.sum_le_sum fun i _ ↦ by
      by_cases hmain : IsEMainEigenvalue (M i) (E i) lam
      · rw [carriedMultiplicity_of_isEMain hmain]
        have hge := finrank_eigenspace_inf_ker_ge_main (hM i) (E i) lam; omega
      · rw [carriedMultiplicity_of_not_isEMain hmain]
        simpa using finrank_eigenspace_inf_ker_ge_nonmain (hM i) hmain
  exact hsum.trans ((finrank_eigenspace_blockWeightJoinMatrix_ge_sum W M E lam).trans
    (finrank_eigenspace_le_count_roots _ lam))

/-- Combined carried-multiplicity sum lower bound for `blockJoinMatrix H M E`. -/
theorem blockHmJoin_eigenvalueMultiplicity_sum_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (H : SimpleGraph ι) [DecidableRel H.Adj] {M : ∀ i, Matrix (V i) (V i) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (E : ∀ i, Matrix (V i) κ ℝ) (lam : ℝ) :
    ∑ i : ι, Int.toNat (carriedMultiplicity (M i) (E i) lam) ≤
      (blockJoinMatrix H M E).charpoly.roots.count lam :=
  blockWeightJoin_eigenvalueMultiplicity_sum_ge (H.adjMatrix ℝ) hM E lam

/-- Combined carried-multiplicity sum lower bound for `hmJoin H G I`. -/
theorem hmJoin_eigenvalueMultiplicity_sum_ge [∀ i, DecidableEq (V i)] [Fintype κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ)
    [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] (lam : ℝ) :
    ∑ i : ι, Int.toNat (carriedMultiplicity ((G i).adjMatrix ℝ) (indexingMatrix (I i) ℝ) lam) ≤
      (hmJoin H G I).eigenvalueMultiplicity lam := by
  simp only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_eigenvalueMultiplicity_sum_ge H
    (fun j ↦ (G j).isHermitian_adjMatrix_real) (fun j ↦ indexingMatrix (I j) ℝ) lam

private lemma count_roots_prod {α : Type*} (s : Finset α) (f : α → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (lam : ℝ) :
    (∏ i ∈ s, f i).roots.count lam = ∑ i ∈ s, (f i).roots.count lam := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (mul_ne_zero (hf a (Finset.mem_insert_self a s)) hp),
      Multiset.count_add, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Exact integer root-multiplicity identity for `PhiPolyWeight W M E` at `lam : ℝ`. -/
theorem blockWeightJoin_count_roots_PhiPoly [∀ i, DecidableEq (V i)] [Fintype κ] (W : Matrix ι ι ℝ)
    {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) (lam : ℝ) :
    ((PhiPolyWeight W M E).roots.count lam : ℤ) =
      ((blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) -
        ∑ i : ι, carriedMultiplicity (M i) (E i) lam := by
  classical
  have hid := blockWeightJoin_charpoly_mul_eq W hM E
  have hgne : ∀ i : ι, (mainMinimalPoly (M i) (E i)) ^ Fintype.card κ ≠ 0 :=
    fun i ↦ pow_ne_zero _ (mainMinimalPoly_ne_zero (M i) (E i))
  have hlhs : (∏ i : ι, (mainMinimalPoly (M i) (E i)) ^ Fintype.card κ) *
      (blockWeightJoinMatrix W M E).charpoly ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hgne i) (Matrix.charpoly_monic _).ne_zero
  have hcnt := congrArg (fun p : ℝ[X] ↦ p.roots.count lam) hid
  rw [Polynomial.roots_mul hlhs, Polynomial.roots_mul (hid ▸ hlhs), Multiset.count_add,
    Multiset.count_add, count_roots_prod _ _ (fun i _ ↦ hgne i),
    count_roots_prod _ _ (fun i _ ↦ (Matrix.charpoly_monic (M i)).ne_zero)] at hcnt
  have hmin : ∀ i : ι, ((mainMinimalPoly (M i) (E i)) ^ Fintype.card κ).roots.count lam =
      if IsEMainEigenvalue (M i) (E i) lam then Fintype.card κ else 0 := fun i ↦ by
    rw [Polynomial.roots_pow, roots_mainMinimalPoly, Multiset.count_nsmul]
    by_cases hm : IsEMainEigenvalue (M i) (E i) lam
    · simp [hm, Multiset.count_eq_one_of_mem (eMainFinset (M i) (E i)).nodup
        (mem_eMainFinset_iff.mpr hm)]
    · simp [hm, show lam ∉ (eMainFinset (M i) (E i)).val by simpa [mem_eMainFinset_iff] using hm]
  simp_rw [hmin] at hcnt
  have hz : (∑ i : ι, if IsEMainEigenvalue (M i) (E i) lam then (Fintype.card κ : ℤ) else 0) +
      ((blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) =
      (∑ i : ι, ((M i).charpoly.roots.count lam : ℤ)) +
        ((PhiPolyWeight W M E).roots.count lam : ℤ) := by
    have hcntz : ((∑ i : ι, if IsEMainEigenvalue (M i) (E i) lam then Fintype.card κ else 0) +
          (blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) =
        ((∑ i : ι, (M i).charpoly.roots.count lam) +
          (PhiPolyWeight W M E).roots.count lam : ℤ) := by exact_mod_cast hcnt
    simpa [Nat.cast_sum, apply_ite Nat.cast] using hcntz
  have hsum : ∑ i : ι, carriedMultiplicity (M i) (E i) lam =
      ∑ i : ι, ((M i).charpoly.roots.count lam : ℤ) -
        ∑ i : ι, if IsEMainEigenvalue (M i) (E i) lam then (Fintype.card κ : ℤ) else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [carriedMultiplicity_eq_ite]; split_ifs <;> ring
  omega

/-- Exact integer root-multiplicity identity for `PhiPoly H M E`. -/
theorem blockHmJoin_count_roots_PhiPoly [∀ i, DecidableEq (V i)] [Fintype κ] (H : SimpleGraph ι)
    [DecidableRel H.Adj] {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) (lam : ℝ) :
    ((PhiPoly H M E).roots.count lam : ℤ) =
      ((blockJoinMatrix H M E).charpoly.roots.count lam : ℤ) -
        ∑ i : ι, carriedMultiplicity (M i) (E i) lam :=
  blockWeightJoin_count_roots_PhiPoly (H.adjMatrix ℝ) hM E lam

/-- Exact integer root-multiplicity identity for `PhiPoly` on `hmJoin H G I`. -/
theorem hmJoin_count_roots_PhiPoly [∀ i, DecidableEq (V i)] [Fintype κ] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] (lam : ℝ) :
    ((PhiPoly H (fun i ↦ (G i).adjMatrix ℝ) (fun i ↦ indexingMatrix (I i) ℝ)).roots.count lam :
        ℤ) =
      ((hmJoin H G I).eigenvalueMultiplicity lam : ℤ) -
        ∑ i : ι, carriedMultiplicity ((G i).adjMatrix ℝ) (indexingMatrix (I i) ℝ) lam := by
  rw [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_eq_blockJoinMatrix]
  exact blockHmJoin_count_roots_PhiPoly H (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ indexingMatrix (I j) ℝ) lam

/-- Theorem `\ref{mainnn}` part 3 (general weighted block join). -/
theorem blockWeightJoin_remaining_root_Phi [∀ i, DecidableEq (V i)] [Fintype κ] (W : Matrix ι ι ℝ)
    {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) {lam : ℝ}
    (htot : ((blockWeightJoinMatrix W M E).charpoly).IsRoot lam)
    (hrem : (∀ i, ¬ (M i).charpoly.IsRoot lam) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity (M i) (E i) lam) <
        (blockWeightJoinMatrix W M E).charpoly.roots.count lam) :
    (PhiPolyWeight W M E).eval lam = 0 := by
  have hpos_tot : 0 < (blockWeightJoinMatrix W M E).charpoly.roots.count lam := by
    rw [Polynomial.count_roots, Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]
    exact htot
  have hcnt := blockWeightJoin_count_roots_PhiPoly W hM E lam
  have hlt : ∑ i : ι, carriedMultiplicity (M i) (E i) lam <
      ((blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) := by
    rcases hrem with hnone | hstrict
    · have hzero : ∀ i : ι, carriedMultiplicity (M i) (E i) lam = 0 := fun i ↦ by
        have hc0 : (M i).charpoly.roots.count lam = 0 := by
          rw [Multiset.count_eq_zero, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
          exact hnone i
        rw [carriedMultiplicity_of_not_isEMain
          (fun hm ↦ hnone i (isRoot_of_isEMainEigenvalue hm)), hc0, Nat.cast_zero]
      simp_rw [hzero, Finset.sum_const_zero]; omega
    · have hle : ∑ i : ι, carriedMultiplicity (M i) (E i) lam ≤
          ∑ i : ι, (Int.toNat (carriedMultiplicity (M i) (E i) lam) : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ Int.self_le_toNat _
      have hcast : (∑ i : ι, (Int.toNat (carriedMultiplicity (M i) (E i) lam) : ℤ)) <
          ((blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) := by exact_mod_cast hstrict
      omega
  exact Polynomial.isRoot_of_mem_roots (Multiset.count_pos.mp (by omega))

/-- Theorem `\ref{mainnn}` part 3 for `blockJoinMatrix H M E`. -/
theorem blockHmJoin_remaining_root_Phi [∀ i, DecidableEq (V i)] [Fintype κ] (H : SimpleGraph ι)
    [DecidableRel H.Adj] {M : ∀ i, Matrix (V i) (V i) ℝ} (hM : ∀ i, (M i).IsHermitian)
    (E : ∀ i, Matrix (V i) κ ℝ) {lam : ℝ}
    (htot : ((blockJoinMatrix H M E).charpoly).IsRoot lam)
    (hrem : (∀ i, ¬ (M i).charpoly.IsRoot lam) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity (M i) (E i) lam) <
        (blockJoinMatrix H M E).charpoly.roots.count lam) :
    (PhiPoly H M E).eval lam = 0 :=
  blockWeightJoin_remaining_root_Phi (H.adjMatrix ℝ) hM E htot hrem

/-- Theorem `\ref{mainnn}` part 3 for `hmJoin H G I`. -/
theorem hmJoin_remaining_root_Phi [∀ i, DecidableEq (V i)] [Fintype κ] (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] {lam : ℝ}
    (htot : lam ∈ (hmJoin H G I).spectrumMultiset)
    (hrem : (∀ i, lam ∉ (G i).spectrumMultiset) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity ((G i).adjMatrix ℝ) (indexingMatrix (I i) ℝ) lam) <
        (hmJoin H G I).eigenvalueMultiplicity lam) :
    (PhiPoly H (fun i ↦ (G i).adjMatrix ℝ) (fun i ↦ indexingMatrix (I i) ℝ)).eval lam = 0 := by
  rw [SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero,
    hmJoin_adjMatrix_eq_blockJoinMatrix] at htot
  refine blockHmJoin_remaining_root_Phi H (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ indexingMatrix (I j) ℝ) htot ?_
  rcases hrem with hnone | hstrict
  · exact Or.inl fun i ↦ by
      simpa [← SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero] using hnone i
  · exact Or.inr <| by
      simpa only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
        SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_eq_blockJoinMatrix] using hstrict

end Mainnn

end Papers.arxiv_2402_10557
