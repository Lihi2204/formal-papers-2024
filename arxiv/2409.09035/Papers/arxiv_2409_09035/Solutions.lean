module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Papers.arxiv_2409_09035.HermitianDefiniteness
public import Papers.arxiv_2409_09035.Stability

/-!
# Unique Stabilizing and Loewner-Maximal Hermitian Riccati Solutions

Formalizes the stabilizing and Loewner-maximal characterizations in Section 8 (*Stabilizing and
Maximal Solutions*, `solutions.tex:22-31`) of Oskar Kędzierski, *The Reverse Order Law and the
Riccati Equation* (`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>):

1. **Unique stabilizing Hermitian Riccati solution**: `isStabilizingHermitianRiccati_iff_eq_inv`
   proving that for **every** invertible Hermitian matrix `W`, `X = W⁻¹` (`= W.pinv`) is the unique
   stabilizing Hermitian Riccati solution.
2. **Loewner-maximal Hermitian Riccati solution (`solutions.tex:22-31`, repaired)**:
   `isMaximalHermitianRiccati_pinv_of_posDef` and `isMaximalHermitianRiccati_inv_iff_posDef`
   proving that for invertible Hermitian `W`, `W⁻¹` is the maximal Hermitian Riccati solution in the
   Loewner order if and only if `W.PosDef`.
3. **Counterexample to unguarded Loewner maximality**: `solutions_maximal_erratum_counterexample`.

## Source correspondence

- `solutions.tex` (`arXiv:2409.09035v1`, Section *Stabilizing and
  Maximal Solutions*):
  - Lemma (`solutions.tex:22-31`, stabilizing unconditional + maximal repaired):
    `isStabilizingHermitianRiccati_iff_eq_inv`, `isMaximalHermitianRiccati_pinv_of_posDef`,
    `isMaximalHermitianRiccati_inv_iff_posDef`, `solutions_maximal_erratum_counterexample`.

## Formalization notes

- Statement discrepancy in `solutions.tex:22-31` (`arXiv:2409.09035v1`): for invertible Hermitian
  `W`, `X = W⁻¹ = W.pinv` is indeed always the unique stabilizing Hermitian Riccati solution
  (`isStabilizingHermitianRiccati_iff_eq_inv`), because `-(W ^ 3 * W⁻¹) = -W ^ 2` is negative
  definite while any nontrivial involution core `M ≠ 1` introduces a positive eigenvalue on the
  `(-1)`-eigenspace of `M`. However, `W⁻¹` is Loewner-maximal among Hermitian Riccati solutions if
  and only if `W` is positive definite (`isMaximalHermitianRiccati_inv_iff_posDef`), as witnessed
  by `W = diagonal ![-2, -1]` and `X = -W⁻¹` in `solutions_maximal_erratum_counterexample`.
-/

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder
open Matrix

namespace Papers.arxiv_2409_09035

/-! ### 1. Stabilizing and Maximal Hermitian Solutions (`solutions.tex:22-31`) -/

section StabilizingAndMaximal

private lemma map_rclikeToComplex_conjTranspose {𝕜 n : Type*} [RCLike 𝕜]
    (A : Matrix n n 𝕜) :
    (Aᴴ).map rclikeToComplex = (A.map rclikeToComplex)ᴴ := by
  ext i j
  simp only [Matrix.map_apply, conjTranspose_apply, map_star_rclikeToComplex]

private lemma map_rclikeToComplex_mul {𝕜 m k n : Type*} [RCLike 𝕜] [Fintype k]
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    (A * B).map rclikeToComplex = A.map rclikeToComplex * B.map rclikeToComplex := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma map_rclikeToComplex_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n] :
    (1 : Matrix n n 𝕜).map rclikeToComplex = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne h]

private lemma hasEigenvalue_conj_unitary_iff {n : ℕ}
    {U A : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (U * A * Uᴴ).mulVecLin μ ↔
      Module.End.HasEigenvalue A.mulVecLin μ := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hUHU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_mem := Module.End.mem_eigenspace_iff.mp hv.1
    have hv_ne : v ≠ 0 := hv.2
    have hw_ne : Uᴴ *ᵥ v ≠ 0 := by
      intro hw0
      apply hv_ne
      calc v = (U * Uᴴ) *ᵥ v := by rw [hUU, one_mulVec]
        _ = U *ᵥ (Uᴴ *ᵥ v) := (mulVec_mulVec v U Uᴴ).symm
        _ = 0 := by rw [hw0, mulVec_zero]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw_ne⟩
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    have hmul := congrArg (Uᴴ *ᵥ ·) hv_mem
    rw [mulVecLin_apply, mulVec_smul] at hmul
    have hsimp : Uᴴ *ᵥ ((U * A * Uᴴ) *ᵥ v) = A *ᵥ (Uᴴ *ᵥ v) := by
      calc Uᴴ *ᵥ ((U * A * Uᴴ) *ᵥ v)
          = (Uᴴ * (U * A * Uᴴ)) *ᵥ v := mulVec_mulVec v Uᴴ (U * A * Uᴴ)
        _ = ((Uᴴ * U) * A * Uᴴ) *ᵥ v := by simp only [Matrix.mul_assoc]
        _ = (A * Uᴴ) *ᵥ v := by rw [hUHU, Matrix.one_mul]
        _ = A *ᵥ (Uᴴ *ᵥ v) := (mulVec_mulVec v A Uᴴ).symm
    rwa [hsimp] at hmul
  · intro hμ
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hw_mem := Module.End.mem_eigenspace_iff.mp hw.1
    rw [mulVecLin_apply] at hw_mem
    have hw_ne : w ≠ 0 := hw.2
    have hv_ne : U *ᵥ w ≠ 0 := by
      intro hv0
      apply hw_ne
      calc w = (Uᴴ * U) *ᵥ w := by rw [hUHU, one_mulVec]
        _ = Uᴴ *ᵥ (U *ᵥ w) := (mulVec_mulVec w Uᴴ U).symm
        _ = 0 := by rw [hv0, mulVec_zero]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    have hsimp : (U * A * Uᴴ) *ᵥ (U *ᵥ w) = U *ᵥ (A *ᵥ w) := by
      calc (U * A * Uᴴ) *ᵥ (U *ᵥ w)
          = (U * A * (Uᴴ * U)) *ᵥ w := by rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = (U * A) *ᵥ w := by rw [hUHU, Matrix.mul_one]
        _ = U *ᵥ (A *ᵥ w) := (mulVec_mulVec w U A).symm
    rw [hsimp, hw_mem, mulVec_smul]

private lemma square_eq_conj_sigmaSq_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {D : UnitarySVD 𝕜 n n} {W : Matrix (Fin n) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) (hW : W.IsHermitian) :
    W ^ 2 = D.U * (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜)) * D.Uᴴ := by
  have hW2 : W ^ 2 = W * Wᴴ := by rw [sq, hW.eq]
  rw [hW2, hD.eq_eval, UnitarySVD.eval_def]
  have hS_eq : D.sigmaMatrix = diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜) := by
    ext a b; rw [UnitarySVD.sigmaMatrix_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [dite_eq_right (fun h ↦ hab (Fin.ext h)), ite_eq_right hab]
  rw [hS_eq]
  calc D.U * (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) * D.Vᴴ *
        (D.U * (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) * D.Vᴴ)ᴴ
      = D.U * (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) * (D.Vᴴ * D.V) *
          (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜))ᴴ * D.Uᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
    _ = D.U * (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜)) * D.Uᴴ := by
          rw [hD.conjTranspose_mul_right, Matrix.mul_one]
          have hSH : (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)).IsHermitian :=
            isHermitian_diagonal_iff.mpr fun i ↦ RCLike.conj_ofReal _
          rw [hSH.eq]
          have hmul_diag :
              (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) *
                (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) =
                diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i; rw [sq, RCLike.ofReal_mul]
          calc D.U * (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) *
                (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) * D.Uᴴ
              = D.U * ((diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜)) *
                  (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ : ℝ) : 𝕜))) * D.Uᴴ := by
                    simp only [Matrix.mul_assoc]
            _ = D.U *
                  (diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜)) * D.Uᴴ := by
                  rw [hmul_diag]

private lemma M_eq_one_of_stabilizing_core {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {D : UnitarySVD 𝕜 n n} {W X M : Matrix (Fin n) (Fin n) 𝕜}
    (hD : D.IsUnitarySVD W) (hrank : W.rank = n) (hM_sq : M * M = 1)
    (hM_comm : IsRiccatiBlockDiag D W M)
    (hW3X_stab : IsAsymptoticallyStable (-(W ^ 3 * X)))
    (hW3X : -(W ^ 3 * X) =
      D.U * (-((diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜)) * M)) * D.Uᴴ) :
    M = 1 := by
  let S₂ : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜)
  have hcomm_S₂ : S₂ * M = M * S₂ := by
    ext i j; dsimp only [S₂]; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hs : D.σ ⟨i.1, by omega⟩ = D.σ ⟨j.1, by omega⟩
    · rw [hs, mul_comm]
    · have h0 := hM_comm.2.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hs
      have h0' : M i j = 0 := by
        simpa only [show Fin.castLE (min_le_left n n) ⟨i.1, by omega⟩ = i from Fin.ext rfl,
          show Fin.castLE (min_le_left n n) ⟨j.1, by omega⟩ = j from Fin.ext rfl] using h0
      simp [h0']
  by_contra hM_ne
  let MC : Matrix (Fin n) (Fin n) ℂ := M.map rclikeToComplex
  let SC : Matrix (Fin n) (Fin n) ℂ := S₂.map rclikeToComplex
  let UC : Matrix (Fin n) (Fin n) ℂ := D.U.map rclikeToComplex
  have hUC_unit : UC ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff']
    calc star UC * UC = (D.Uᴴ).map rclikeToComplex * D.U.map rclikeToComplex := by
          rw [star_eq_conjTranspose, ← map_rclikeToComplex_conjTranspose]
      _ = (D.Uᴴ * D.U).map rclikeToComplex := (map_rclikeToComplex_mul D.Uᴴ D.U).symm
      _ = 1 := by rw [hD.conjTranspose_mul_left, map_rclikeToComplex_one]
  have hMC_sq : MC * MC = 1 := by
    calc MC * MC = (M * M).map rclikeToComplex := (map_rclikeToComplex_mul M M).symm
      _ = 1 := by rw [hM_sq, map_rclikeToComplex_one]
  have hSC_comm : SC * MC = MC * SC := by
    calc SC * MC = (S₂ * M).map rclikeToComplex := (map_rclikeToComplex_mul S₂ M).symm
      _ = (M * S₂).map rclikeToComplex := by rw [hcomm_S₂]
      _ = MC * SC := map_rclikeToComplex_mul M S₂
  let E : Submodule ℂ (Fin n → ℂ) := Module.End.eigenspace MC.mulVecLin (-1)
  have hE_nontriv : Nontrivial E := by
    have h1M_ne : (1 : Matrix (Fin n) (Fin n) 𝕜) - M ≠ 0 := sub_ne_zero.mpr (Ne.symm hM_ne)
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, (1 - M) i j ≠ 0 := by
      by_contra hall; push Not at hall; exact h1M_ne (Matrix.ext hall)
    let v₀ : Fin n → ℂ := ((1 : Matrix (Fin n) (Fin n) ℂ) - MC) *ᵥ Pi.single j₀ 1
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0; have hi := congrFun hv0 i₀; dsimp only [v₀] at hi
      rw [mulVec_single_one, col_apply, Pi.zero_apply] at hi
      have hmap_ij : ((1 : Matrix (Fin n) (Fin n) ℂ) - MC) i₀ j₀ =
          rclikeToComplex ((1 - M) i₀ j₀) := by
        by_cases h : i₀ = j₀ <;> simp [MC, h]
      rw [hmap_ij] at hi
      exact hij₀ (rclikeToComplex_injective (by simpa using hi))
    have hv₀_mem : v₀ ∈ E := by
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]; dsimp only [v₀]
      rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hMC_sq]
      have hsub : MC - 1 = -(1 - MC) := by abel
      rw [hsub, neg_mulVec, neg_one_smul]
    exact ⟨⟨0, ⟨v₀, hv₀_mem⟩, fun h ↦ hv₀_ne (congrArg Subtype.val h).symm⟩⟩
  have hSC_inv : ∀ x ∈ E, SC.mulVecLin x ∈ E := by
    intro x hx; rw [Module.End.mem_eigenspace_iff] at hx ⊢; rw [mulVecLin_apply] at hx
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hSC_comm, ← mulVec_mulVec, hx,
      mulVec_smul]
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (SC.mulVecLin.restrict hSC_inv)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw_eig := Module.End.mem_eigenspace_iff.mp hw.1
  have hw_ne : (w : Fin n → ℂ) ≠ 0 := fun h ↦ hw.2 (Subtype.ext h)
  have hSC_w : SC *ᵥ (w : Fin n → ℂ) = μ • (w : Fin n → ℂ) := by
    simpa [LinearMap.restrict_apply] using congrArg Subtype.val hw_eig
  have hMC_w : MC *ᵥ (w : Fin n → ℂ) = -(w : Fin n → ℂ) := by
    simpa [mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp w.2
  have hμ_pos : 0 < μ.re := by
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, (w : Fin n → ℂ) k ≠ 0 := Function.ne_iff.mp hw_ne
    have hk_eq := congrFun hSC_w k₀
    have hSC_diag : SC = diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [SC, S₂, hab]
    rw [hSC_diag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk_eq
    have hμ_eq : μ = ((D.σ ⟨k₀.1, by omega⟩ ^ 2 : ℝ) : ℂ) := mul_right_cancel₀ hk₀ hk_eq.symm
    rw [hμ_eq, Complex.ofReal_re]
    exact sq_pos_of_pos
      ((hD.sigma_pos_iff_lt_rank ⟨k₀.1, by omega⟩).mpr (by rw [hrank]; exact k₀.2))
  have heig_negSM : Module.End.HasEigenvalue ((-(S₂ * M)).map rclikeToComplex).mulVecLin μ := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hw_ne⟩
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    have hmap_neg : (-(S₂ * M)).map rclikeToComplex = -(SC * MC) := by
      have h1 : (-(S₂ * M)).map rclikeToComplex = -((S₂ * M).map rclikeToComplex) := by
        ext i j; simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
      rw [h1, map_rclikeToComplex_mul]
    rw [hmap_neg, neg_mulVec, ← mulVec_mulVec, hMC_w, mulVec_neg, neg_neg, hSC_w]
  have hmap_conj : (-(W ^ 3 * X)).map rclikeToComplex =
      UC * ((-(S₂ * M)).map rclikeToComplex) * UCᴴ := by
    rw [hW3X, map_rclikeToComplex_mul, map_rclikeToComplex_mul, map_rclikeToComplex_conjTranspose]
  have heig_W3X : Module.End.HasEigenvalue ((-(W ^ 3 * X)).map rclikeToComplex).mulVecLin μ := by
    rw [hmap_conj]; exact (hasEigenvalue_conj_unitary_iff hUC_unit μ).mpr heig_negSM
  linarith [hW3X_stab μ heig_W3X]

private lemma eq_inv_of_isStabilizingHermitianRiccati {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W X : Matrix (Fin n) (Fin n) 𝕜} (hW : W.IsHermitian) (hU : IsUnit W)
    (hX : IsStabilizingHermitianRiccati W X) : X = W⁻¹ := by
  rcases hX with ⟨_, hric, hstab⟩
  have hMW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hU)
  have hpinv : W.pinv = W⁻¹ := pinv_eq_inv_of_isUnit hU
  obtain ⟨D, hD⟩ := exists_unitarySVD W
  have hrank : W.rank = n := by
    have hinj : Function.Injective W.mulVecLin := (Matrix.mulVec_injective_iff_isUnit).mpr hU
    simpa only [Matrix.rank, Module.finrank_fin_fun] using LinearMap.finrank_range_of_inj hinj
  have hP0 : 1 - W.pinv * W = 0 := by rw [hpinv, hMW, sub_self]
  obtain ⟨M, Y, hM, hX_eq⟩ := (riccati_iff_exists_svd_blockDiag hD X).mp hric
  rw [hP0, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hX_eq
  have hM_sq : M * M = 1 := by
    rw [hM.2.2, hrank]; ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  have hWX : W * X = D.U * M * D.Uᴴ := by
    rw [hX_eq]
    have h1 : W * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ) =
        D.U * ((D.sigmaMatrix * D.pinvSigmaMatrix) * M) * D.Uᴴ := by
      conv_lhs => rw [hD.eq_eval, UnitarySVD.eval_def]
      calc (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * D.pinvSigmaMatrix * M * D.Uᴴ)
          = D.U * (D.sigmaMatrix * (D.Vᴴ * D.V) * D.pinvSigmaMatrix * M) * D.Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = D.U * ((D.sigmaMatrix * D.pinvSigmaMatrix) * M) * D.Uᴴ := by
              rw [hD.conjTranspose_mul_right]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, hD.sigmaMatrix_mul_pinvSigmaMatrix_eq, hrank]
    have hdiag1 : (diagonal fun i : Fin n ↦ if i.1 < n then (1 : 𝕜) else 0) = 1 := by
      ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag1, Matrix.one_mul]
  let S₂ : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal fun i : Fin n ↦ ((D.σ ⟨i.1, by omega⟩ ^ 2 : ℝ) : 𝕜)
  have hW3X : -(W ^ 3 * X) = D.U * (-(S₂ * M)) * D.Uᴴ := by
    have hp3 : W ^ 3 * X = W ^ 2 * (W * X) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Matrix.mul_assoc]
    rw [hp3, square_eq_conj_sigmaSq_of_isHermitian hD hW, hWX]
    calc -(D.U * S₂ * D.Uᴴ * (D.U * M * D.Uᴴ))
        = -(D.U * S₂ * (D.Uᴴ * D.U) * M * D.Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = -(D.U * (S₂ * M) * D.Uᴴ) := by
            rw [hD.conjTranspose_mul_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * (-(S₂ * M)) * D.Uᴴ := by simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hM_eq_one := M_eq_one_of_stabilizing_core hD hrank hM_sq hM hstab hW3X
  rw [hX_eq, hM_eq_one, Matrix.mul_one, ← hD.pinv_eq, hpinv]

private lemma isStabilizingHermitianRiccati_inv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) 𝕜} (hW : W.IsHermitian) (hU : IsUnit W) :
    IsStabilizingHermitianRiccati W W⁻¹ := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hU
  have hWM : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hdet
  have hMW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdet
  have hinvH : W⁻¹.IsHermitian := by
    have hdetH : IsUnit Wᴴ.det := by rwa [hW.eq]
    rw [IsHermitian, Matrix.conjTranspose_nonsing_inv, hW.eq]
  have hric_inv : W⁻¹ * W * Wᴴ * W * W⁻¹ = Wᴴ := by
    rw [hMW, Matrix.one_mul, Matrix.mul_assoc, hWM, Matrix.mul_one]
  refine ⟨hinvH, hric_inv, fun μ hμ ↦ ?_⟩
  have hW3inv : -(W ^ 3 * W⁻¹) = -(W * Wᴴ) := by
    calc -(W ^ 3 * W⁻¹) = -(W * W * (W * W⁻¹)) := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, sq, pow_one]; simp only [Matrix.mul_assoc]
      _ = -(W * Wᴴ) := by rw [hWM, Matrix.mul_one, hW.eq]
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eig := Module.End.mem_eigenspace_iff.mp hv.1
  have hv_ne : v ≠ 0 := hv.2
  let WC : Matrix (Fin n) (Fin n) ℂ := W.map rclikeToComplex
  have hmap_eq : (-(W ^ 3 * W⁻¹)).map rclikeToComplex = -(WC * WCᴴ) := by
    rw [hW3inv]
    have h1 : (-(W * Wᴴ)).map rclikeToComplex = -((W * Wᴴ).map rclikeToComplex) := by
      ext i j; simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
    rw [h1, map_rclikeToComplex_mul, map_rclikeToComplex_conjTranspose]
  rw [hmap_eq, mulVecLin_apply, neg_mulVec, ← mulVec_mulVec] at hv_eig
  have hdot := congrArg (star v ⬝ᵥ ·) hv_eig
  rw [dotProduct_neg, dotProduct_smul, smul_eq_mul] at hdot
  have hWC_inv_mul : (W⁻¹.map rclikeToComplex) * WC = 1 := by
    calc W⁻¹.map rclikeToComplex * WC = (W⁻¹ * W).map rclikeToComplex :=
          (map_rclikeToComplex_mul W⁻¹ W).symm
      _ = 1 := by rw [hMW, map_rclikeToComplex_one]
  have hWCH_v_ne : WCᴴ *ᵥ v ≠ 0 := by
    intro h0; apply hv_ne
    have hWH : WCᴴ = WC := by dsimp only [WC]; rw [← map_rclikeToComplex_conjTranspose, hW.eq]
    rw [hWH] at h0
    calc v = 1 *ᵥ v := (one_mulVec v).symm
      _ = ((W⁻¹.map rclikeToComplex) * WC) *ᵥ v := by rw [hWC_inv_mul]
      _ = (W⁻¹.map rclikeToComplex) *ᵥ (WC *ᵥ v) := (mulVec_mulVec v _ WC).symm
      _ = 0 := by rw [h0, mulVec_zero]
  let u : Fin n → ℂ := WCᴴ *ᵥ v
  have hlhs : star v ⬝ᵥ (WC *ᵥ u) = star u ⬝ᵥ u := by
    dsimp only [u]
    rw [star_mulVec WCᴴ v, Matrix.conjTranspose_conjTranspose, ← dotProduct_mulVec (star v) WC]
  rw [hlhs] at hdot
  have hnorm_v_pos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hnorm_u_pos : 0 < ∑ i : Fin n, ‖u i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hWCH_v_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hdot_norm : ∀ x : Fin n → ℂ, star x ⬝ᵥ x = ((∑ i : Fin n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    intro x; rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hdot_norm u, hdot_norm v] at hdot
  have hre := congrArg Complex.re hdot
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  nlinarith

/-- **Unique stabilizing Hermitian Riccati solution (`solutions.tex:22-31`)**: for every invertible
Hermitian matrix `W : Matrix (Fin n) (Fin n) 𝕜`, `X = W⁻¹` (`= W.pinv`) is the unique stabilizing
Hermitian solution of `X * W * Wᴴ * W * X = Wᴴ`. -/
theorem isStabilizingHermitianRiccati_iff_eq_inv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W X : Matrix (Fin n) (Fin n) 𝕜} (hW : W.IsHermitian) (hU : IsUnit W) :
    IsStabilizingHermitianRiccati W X ↔ X = W⁻¹ :=
  ⟨eq_inv_of_isStabilizingHermitianRiccati hW hU, fun h ↦
    h ▸ isStabilizingHermitianRiccati_inv hW hU⟩

/-- **Maximal Hermitian Riccati solution for positive-definite `W` (`solutions.tex:22-31`,
repaired)**: when `W : Matrix (Fin n) (Fin n) 𝕜` is positive definite, `W.pinv` (`= W⁻¹`) is the
maximal Hermitian solution of `X * W * Wᴴ * W * X = Wᴴ` in the Loewner partial order. -/
theorem isMaximalHermitianRiccati_pinv_of_posDef {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) 𝕜} (hW : W.PosDef) :
    IsMaximalHermitianRiccati W W.pinv := by
  have hU : IsUnit W := hW.isUnit
  have hpinv : W.pinv = W⁻¹ := pinv_eq_inv_of_isUnit hU
  obtain ⟨hinvH, hric_inv, _⟩ :=
    (isStabilizingHermitianRiccati_iff_eq_inv hW.isHermitian hU).mpr rfl
  refine ⟨hpinv ▸ hinvH, riccati_pinv W, ?_⟩
  intro X hXH hric
  obtain ⟨D, hD, hVU⟩ := hW.posSemidef.exists_unitarySVD_eq_self
  have hrank : W.rank = n := by
    have hinj : Function.Injective W.mulVecLin := (Matrix.mulVec_injective_iff_isUnit).mpr hU
    simpa only [Matrix.rank, Module.finrank_fin_fun] using LinearMap.finrank_range_of_inj hinj
  have hP0 : 1 - W.pinv * W = 0 := by
    rw [hpinv, Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hU), sub_self]
  obtain ⟨M, Y, hM, hX_eq⟩ := (riccati_iff_exists_svd_blockDiag hD X).mp hric
  have hMH : M.IsHermitian := by
    have hX_eq' : X = D.V * D.pinvSigmaMatrix * M * D.Uᴴ +
        (1 - W.pinv * W) * (0 : Matrix (Fin n) (Fin n) 𝕜) * (1 - W * W.pinv) := by
      rw [hX_eq, hP0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    exact (isHermitian_riccati_of_eq_U hD hVU hM isHermitian_zero).mp (hX_eq' ▸ hXH)
  rw [hP0, Matrix.zero_mul, Matrix.zero_mul, add_zero, hVU] at hX_eq
  have hM_sq : M * M = 1 := by
    rw [hM.2.2, hrank]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let S_half : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal fun i : Fin n ↦ ((Real.sqrt (D.σ ⟨i.1, by omega⟩)⁻¹ : ℝ) : 𝕜)
  have hS_half_H : S_half.IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i ↦ RCLike.conj_ofReal _
  have hS_half_sq : S_half * S_half = D.pinvSigmaMatrix := by
    dsimp only [S_half]
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    rw [diagonal_apply, UnitarySVD.pinvSigmaMatrix_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, dite_eq_left rfl, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt (inv_nonneg.mpr (hD.2.2.1 ⟨a.1, by omega⟩)), RCLike.ofReal_inv]
    · have hval : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      rw [ite_eq_right hab, dite_eq_right hval]
  have hcomm_half : S_half * M = M * S_half := by
    ext i j
    dsimp only [S_half]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hs : D.σ ⟨i.1, by omega⟩ = D.σ ⟨j.1, by omega⟩
    · rw [hs, mul_comm]
    · have h0 := hM.2.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hs
      have h0' : M i j = 0 := by
        simpa only [show Fin.castLE (min_le_left n n) ⟨i.1, by omega⟩ = i from Fin.ext rfl,
          show Fin.castLE (min_le_left n n) ⟨j.1, by omega⟩ = j from Fin.ext rfl] using h0
      simp [h0']
  let c : 𝕜 := ((Real.sqrt (2⁻¹ : ℝ) : ℝ) : 𝕜)
  let B : Matrix (Fin n) (Fin n) 𝕜 := c • (S_half * (1 - M) * D.Uᴴ)
  rw [Matrix.le_iff]
  have hBB : W.pinv - X = Bᴴ * B := by
    have hc_H : star c = c := RCLike.conj_ofReal _
    have hc_sq : c * c = (2⁻¹ : 𝕜) := by
      dsimp only [c]
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num), RCLike.ofReal_inv,
        RCLike.ofReal_ofNat]
    have h1M_H : (1 - M).IsHermitian := isHermitian_one.sub hMH
    have h1M_sq : (1 - M) * (1 - M) = (2 : 𝕜) • (1 - M) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hM_sq, two_smul]
      abel
    have hcomm_1M : (1 - M) * S_half = S_half * (1 - M) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm_half]
    have hB_prod : Bᴴ * B = D.U * (D.pinvSigmaMatrix * (1 - M)) * D.Uᴴ := by
      dsimp only [B]
      rw [conjTranspose_smul, hc_H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq,
        conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_mul,
        h1M_H.eq, hS_half_H.eq]
      have hmid :
          D.U * ((1 - M) * S_half) * (S_half * (1 - M) * D.Uᴴ) =
            (2 : 𝕜) • (D.U * (D.pinvSigmaMatrix * (1 - M)) * D.Uᴴ) := by
        have hcore : ((1 - M) * S_half) * (S_half * (1 - M)) =
            (S_half * S_half) * ((1 - M) * (1 - M)) := by
          calc ((1 - M) * S_half) * (S_half * (1 - M))
              = S_half * (((1 - M) * S_half) * (1 - M)) := by
                  nth_rw 1 [hcomm_1M]
                  simp only [Matrix.mul_assoc]
            _ = (S_half * S_half) * ((1 - M) * (1 - M)) := by
                  rw [hcomm_1M]; simp only [Matrix.mul_assoc]
        have hassoc : D.U * ((1 - M) * S_half) * (S_half * (1 - M) * D.Uᴴ) =
            D.U * (((1 - M) * S_half) * (S_half * (1 - M))) * D.Uᴴ := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hcore, hS_half_sq, h1M_sq, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hmid, smul_smul]
      have h2 : (2⁻¹ : 𝕜) * 2 = 1 := inv_mul_cancel₀ two_ne_zero
      rw [h2, one_smul]
    rw [hB_prod, hD.pinv_eq, hVU, hX_eq]
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hBB]
  exact posSemidef_conjTranspose_mul_self B

/-- **Sharp characterization of when `W⁻¹` is the maximal Hermitian Riccati solution
(`solutions.tex:22-31`, repaired)**: for an invertible Hermitian matrix `W`, `W⁻¹` is the maximal
Hermitian Riccati solution in the Loewner partial order if and only if `W` is positive definite. -/
theorem isMaximalHermitianRiccati_inv_iff_posDef {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) 𝕜} (hW : W.IsHermitian) (hU : IsUnit W) :
    IsMaximalHermitianRiccati W W⁻¹ ↔ W.PosDef := by
  have hpinv : W.pinv = W⁻¹ := pinv_eq_inv_of_isUnit hU
  constructor
  · intro hmax
    have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hU
    have hWM : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hdet
    have hMW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdet
    have hneg_H : (-W⁻¹).IsHermitian := hmax.1.neg
    have hneg_ric : (-W⁻¹) * W * Wᴴ * W * (-W⁻¹) = Wᴴ := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact hmax.2.1
    have hle := hmax.2.2 (-W⁻¹) hneg_H hneg_ric
    rw [Matrix.le_iff, sub_neg_eq_add, ← two_smul 𝕜 W⁻¹] at hle
    have hinv_psd : W⁻¹.PosSemidef := by
      have hhalf : ((2⁻¹ : ℝ) : 𝕜) • ((2 : 𝕜) • W⁻¹) = W⁻¹ := by
        rw [smul_smul, RCLike.ofReal_inv, RCLike.ofReal_ofNat, inv_mul_cancel₀ two_ne_zero,
          one_smul]
      rw [← hhalf]
      exact hle.smul (by positivity)
    have hW_psd : W.PosSemidef := by
      have hconj : W = Wᴴ * W⁻¹ * W := by rw [hW.eq, hWM, Matrix.one_mul]
      rw [hconj]
      exact hinv_psd.conjTranspose_mul_mul_same W
    exact hW_psd.posDef_iff_isUnit.mpr hU
  · intro hpos
    rw [← hpinv]
    exact isMaximalHermitianRiccati_pinv_of_posDef hpos

end StabilizingAndMaximal

/-! ### 2. Counterexample for `solutions.tex:22-31` -/

section Counterexamples

/-- Counterexample to Loewner maximality of `W⁻¹` for general invertible Hermitian `W` in
`solutions.tex:22-31` (`arXiv:2409.09035v1`): for `W = diagonal ![-2, -1]`, `W` is invertible and
Hermitian, `X = diagonal ![1 / 2, 1]` is a Hermitian Riccati solution, yet `¬ (X ≤ W⁻¹)` in the
Loewner order (while `W⁻¹` is still the unique stabilizing Hermitian Riccati solution). -/
theorem solutions_maximal_erratum_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, -1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]
    W.IsHermitian ∧ IsUnit W ∧
      IsStabilizingHermitianRiccati W W⁻¹ ∧
      X.IsHermitian ∧ X * W * Wᴴ * W * X = Wᴴ ∧
      ¬ (X ≤ W⁻¹) ∧ ¬ IsMaximalHermitianRiccati W W⁻¹ := by
  intro W X
  have hWH : W.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hWU : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : W.det = 2 := by norm_num [W, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hstab : IsStabilizingHermitianRiccati W W⁻¹ :=
    (isStabilizingHermitianRiccati_iff_eq_inv hWH hWU).mpr rfl
  have hXH : X.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hric : X * W * Wᴴ * W * X = Wᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, W, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hnpos : ¬ W.PosDef := by
    intro hp
    have hd := hp.re_dotProduct_pos (x := ![1, 0]) (by
      intro h; have h0 := congrFun h 0; norm_num at h0)
    norm_num [W, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hd
  have hnmax : ¬ IsMaximalHermitianRiccati W W⁻¹ :=
    fun hm ↦ hnpos ((isMaximalHermitianRiccati_inv_iff_posDef hWH hWU).mp hm)
  have hnle : ¬ (X ≤ W⁻¹) := by
    intro hle
    rw [Matrix.le_iff] at hle
    have hd0 := hle.diag_nonneg (i := 0)
    have hWinv : W⁻¹ 0 0 = -(1 / 2 : ℝ) := by
      have hmul := Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hWU)
      have h00 := congrFun (congrFun hmul 0) 0
      have h01 := congrFun (congrFun hmul 0) 1
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
      linarith
    simp only [Matrix.sub_apply, hWinv] at hd0
    norm_num [X] at hd0
  exact ⟨hWH, hWU, hstab, hXH, hric, hnle, hnmax⟩

end Counterexamples

end Papers.arxiv_2409_09035
