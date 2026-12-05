module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07979.CRDDesign

/-!
# Completely Randomized Designs: Unit-to-Cluster Bridge, Column-Space Obstruction, and Bias

Unit-to-cluster `GCR_Comp(C, k)` estimator bridge in the invertible regime, null-space obstruction
to unbiased estimation when `#(clusterNbhd G C i) = #C.parts`, two-cluster rank-deficient
column-space characterization, unbiasedness in the invertible regime (for both `clusterTteHat` and
unit-level `tteHat`), exact bias formula and uniform bias bound under bounded outcomes, and a
genuine-carrier witness distinguishing `m = #C.parts` from `n = Fintype.card V` in the
invertible-regime denominator (`a2_CRD.tex`). All proofs rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07979.unitEst_crdGcrMeasure_clusterToUnit_of_lt`,
  `tteHat_crdGcrMeasure_clusterToUnit_eq_of_lt` — unit-to-cluster `GCR_Comp(C, k)` estimator
  equivalence in the invertible regime `#(clusterNbhd G C i) < #C.parts`.
* `Papers.arxiv_2405_07979.pinv_mul_self_sub_one_mulVec_psiVec_crd_of_eq`,
  `not_exists_clusterDesignMatrix_crd_mulVec_eq_psiVec` — residual projection vector and
  column-space obstruction when `#(clusterNbhd G C i) = #C.parts`.
* `Papers.arxiv_2405_07979.crd_two_clusters_colSpace_zero_first_iff` — rank-deficient `3 × 3`
  column-space characterization for `#C.parts = 2, k = 1`.
* `Papers.arxiv_2405_07979.unbiased_clusterTteHat_crd_of_lt`,
  `unbiased_tteHat_crdGcrMeasure_of_lt`, `bias_clusterTteHat_crd_eq`,
  `abs_bias_clusterTteHat_crd_le` — unbiasedness, exact bias formula, and uniform bias bound
  (`lem:crd_bias`).
* `Papers.arxiv_2405_07979.crd_n_vs_m_counterexample` — counterexample on `Fin 3` (`n = 3, m = 2`)
  showing `n - |C(N_i)|` in place of `m - |C(N_i)|` halves the estimator expectation.

## Source correspondence

* `a2_CRD.tex` (`arXiv:2405.07979v1`): `subsec:crd_pseudo`,
  `subsec:crd_bias`, `lem:crd_bias`.

## Formalization Notes

In `a2_CRD.tex:52-61` and `a2_CRD.tex:137` (`lem:pi_crd_form`), `n` appears in place of
`m = #C.parts` (whereas `a2_CRD.tex:165` writes `m - |C(N_i)|`). On `Fin 3` (`n = 3`) with `m = 2`
clusters `{0, 1}` and `{2}`, `k = 1`, and self-loop graph (`crd_n_vs_m_counterexample`),
`m - 1 = 1` is unbiased (`1 = TTE`), whereas `n - 1 = 2` yields expectation `1 / 2 ≠ 1`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset

section CRDGcrBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zTilde_clusterToUnit_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool)
    (S : nbhdSubsets G β i) :
    zTilde G β i (clusterToUnit C w) S =
      wTilde G C β i w ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩ := by
  simp only [zTilde_apply, clusterToUnit_apply, wTilde_apply]
  by_cases hall : ∀ j ∈ S.1, w ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ = true
  · rw [Finset.prod_eq_one fun j hj ↦ by simp [hall j hj], eq_comm]
    refine Finset.prod_eq_one fun K _ ↦ ?_
    obtain ⟨j, hjS, hcj⟩ := mem_clusterImage_iff.mp K.2
    have hsub : (⟨K.1, subset_parts_of_mem_clusterNbhd
        ((mem_clusterSubsets_iff.mp (clusterImage_mem_clusterSubsets S)).1 K.2)⟩ : C.parts) =
        ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ := Subtype.ext hcj.symm
    simp [hsub, hall j hjS]
  · push Not at hall; obtain ⟨j₀, hj₀, hne⟩ := hall
    have hf : w ⟨C.part j₀, C.part_mem.mpr (Finset.mem_univ j₀)⟩ = false :=
      Bool.eq_false_iff.mpr hne
    have hm : C.part j₀ ∈ clusterImage C S.1 := mem_clusterImage_iff.mpr ⟨j₀, hj₀, rfl⟩
    rw [Finset.prod_eq_zero hj₀ (by simp [hf]),
      Finset.prod_eq_zero (Finset.mem_attach _ ⟨C.part j₀, hm⟩) (by simp [hf])]

/-- Cluster-to-unit monomial identity `D_i^β *ᵥ w̃_i^β(w) = z̃_i^β(clusterToUnit C w)`. -/
theorem clusterTransformMatrix_mulVec_wTilde (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool) :
    clusterTransformMatrix G C β i *ᵥ wTilde G C β i w = zTilde G β i (clusterToUnit C w) := by
  ext S; rw [zTilde_clusterToUnit_apply, mulVec, dotProduct,
    Finset.sum_eq_single ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩]
  · simp [clusterTransformMatrix_apply]
  · exact fun U _ hU ↦ by simp [clusterTransformMatrix_apply,
      show clusterImage C S.1 ≠ U.1 from fun h ↦ hU (Subtype.ext h.symm)]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Cluster-to-unit estimand contrast identity `D_i^β *ᵥ ψ_i^β = θ_i^β`. -/
theorem clusterTransformMatrix_mulVec_psiVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    clusterTransformMatrix G C β i *ᵥ psiVec G C β i = thetaVec G β i := by
  ext S; rw [mulVec, dotProduct,
    Finset.sum_eq_single ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩]
  · simp [clusterTransformMatrix_apply, psiVec_apply, thetaVec_apply, clusterImage_eq_empty_iff]
  · exact fun U _ hU ↦ by simp [clusterTransformMatrix_apply,
      show clusterImage C S.1 ≠ U.1 from fun h ↦ hU (Subtype.ext h.symm)]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private noncomputable def crdBlockInvDiag (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    Matrix (clusterSubsets G C β i) (clusterSubsets G C β i) ℝ :=
  Matrix.diagonal fun U ↦ (blockHeight G C β i U.1 : ℝ)⁻¹

private lemma transpose_clusterTransformMatrix_mul_crdBlockInvDiag (G : Digraph V)
    [DecidableRel G.Adj] (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    (clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i *
      crdBlockInvDiag G C β i = 1 := by
  have hdiag : (clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i =
      Matrix.diagonal fun U ↦ (blockHeight G C β i U.1 : ℝ) := by
    ext U W; simp only [Matrix.mul_apply, Matrix.transpose_apply, clusterTransformMatrix_apply,
      Matrix.diagonal_apply]
    by_cases hUW : U = W
    · subst hUW; simp only [↓reduceIte, blockHeight_def]
      simp_rw [show ∀ S : nbhdSubsets G β i, (if clusterImage C S.1 = U.1 then (1 : ℝ) else 0) *
        (if clusterImage C S.1 = U.1 then 1 else 0) = if clusterImage C S.1 = U.1 then 1 else 0
        from fun S ↦ by split_ifs <;> ring, Finset.sum_boole]
      congr 1; rw [Finset.univ_eq_attach]
      refine Finset.card_bij (fun S _ ↦ S.1)
        (fun ⟨S, hS⟩ hm ↦ Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp hm).2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Subtype.ext h) fun S hm ↦ ?_
      exact ⟨⟨S, (Finset.mem_filter.mp hm).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hm).2⟩, rfl⟩
    · simp only [hUW, ↓reduceIte]; refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hSU : clusterImage C S.1 = U.1
      · simp only [hSU, show U.1 ≠ W.1 from fun h ↦ hUW (Subtype.ext h), ↓reduceIte, mul_zero]
      · simp only [hSU, ↓reduceIte, zero_mul]
  have hne : ∀ U : clusterSubsets G C β i, (blockHeight G C β i U.1 : ℝ) ≠ 0 :=
    fun U ↦ Nat.cast_ne_zero.mpr (blockHeight_pos U.2).ne'
  rw [hdiag, crdBlockInvDiag, Matrix.diagonal_mul_diagonal]
  ext U W; by_cases h : U = W <;> simp [h, Matrix.one_apply, mul_inv_cancel₀ (hne _)]

private lemma designMatrix_crdGcrMeasure_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (k β : ℕ) (i : V) :
    designMatrix G (crdGcrMeasure C k) β i = clusterTransformMatrix G C β i *
      clusterDesignMatrix G C (crdClusterMeasure C k) β i * (clusterTransformMatrix G C β i)ᵀ := by
  ext S T
  let U_S : clusterSubsets G C β i := ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
  let U_T : clusterSubsets G C β i := ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩
  rw [designMatrix_apply, integral_crdGcrMeasure]
  simp_rw [zTilde_clusterToUnit_apply G C β i _ S, zTilde_clusterToUnit_apply G C β i _ T]
  rw [← clusterDesignMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single U_T]
  · rw [Matrix.mul_apply, Finset.sum_eq_single U_S]
    · simp [clusterTransformMatrix_apply, U_S, U_T]
    · exact fun U _ hU ↦ by simp [clusterTransformMatrix_apply,
        show clusterImage C S.1 ≠ U.1 from fun h ↦ hU (Subtype.ext h.symm)]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · exact fun U _ hU ↦ by simp [Matrix.transpose_apply, clusterTransformMatrix_apply,
      show clusterImage C T.1 ≠ U.1 from fun h ↦ hU (Subtype.ext h.symm)]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- In the invertible regime `#(clusterNbhd G C i) < #C.parts` (`0 < k < #C.parts`), the
unit-level `GCR_Comp(C, k)` contrast weight equals the cluster-reduced `CRD(k)` contrast weight. -/
theorem pinv_designMatrix_crdGcrMeasure_mulVec_thetaVec_dotProduct_of_lt
    {G : Digraph V} [DecidableRel G.Adj] {C : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) {i : V} (hd : #(clusterNbhd G C i) < #C.parts)
    (w : C.parts → Bool) :
    ((designMatrix G (crdGcrMeasure C k) 1 i).pinv *ᵥ thetaVec G 1 i) ⬝ᵥ
        zTilde G 1 i (clusterToUnit C w) =
      ((clusterDesignMatrix G C (crdClusterMeasure C k) 1 i).pinv *ᵥ psiVec G C 1 i) ⬝ᵥ
        wTilde G C 1 i w := by
  let D := clusterTransformMatrix G C 1 i; let M_inv := crdBlockInvDiag G C 1 i
  let W := clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
  let W_inv := crdClusterInvLt G C k i; let G_mat := D * M_inv * W_inv * M_inv * Dᵀ
  have hDM : Dᵀ * D * M_inv = 1 := transpose_clusterTransformMatrix_mul_crdBlockInvDiag G C 1 i
  have hMD : M_inv * (Dᵀ * D) = 1 := mul_eq_one_comm.mp hDM
  have hWW_inv : W * W_inv = 1 := clusterDesignMatrix_crd_mul_crdClusterInvLt hk0 hkm hd
  have hW_inv_W : W_inv * W = 1 := mul_eq_one_comm.mp hWW_inv
  have hpinv : (designMatrix G (crdGcrMeasure C k) 1 i).pinv = G_mat := by
    have hPD : (D * M_inv * Dᵀ).IsHermitian := by
      change (D * M_inv * Dᵀ)ᴴ = D * M_inv * Dᵀ
      have hDH : Dᴴ = Dᵀ := by ext U S; simp
      have hMH : M_invᴴ = M_inv := by
        ext U U'
        by_cases h : U = U' <;> simp [h, M_inv, crdBlockInvDiag, conjTranspose_apply, eq_comm]
      rw [← hDH, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hMH,
        Matrix.mul_assoc]
    have hAG : D * W * Dᵀ * G_mat = D * M_inv * Dᵀ := by
      calc D * W * Dᵀ * (D * M_inv * W_inv * M_inv * Dᵀ)
          = D * W * (Dᵀ * D * M_inv) * W_inv * M_inv * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = D * (W * W_inv) * M_inv * Dᵀ := by
            rw [hDM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D * M_inv * Dᵀ := by rw [hWW_inv, Matrix.mul_one]
    have hGA : G_mat * (D * W * Dᵀ) = D * M_inv * Dᵀ := by
      calc D * M_inv * W_inv * M_inv * Dᵀ * (D * W * Dᵀ)
          = D * M_inv * W_inv * (M_inv * (Dᵀ * D)) * W * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = D * M_inv * (W_inv * W) * Dᵀ := by
            rw [hMD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = D * M_inv * Dᵀ := by rw [hW_inv_W, Matrix.mul_one]
    rw [designMatrix_crdGcrMeasure_eq G C k 1 i]
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
      ⟨?_, ?_, hAG ▸ hPD, hGA ▸ hPD⟩)
    · rw [hAG]; calc D * M_inv * Dᵀ * (D * W * Dᵀ)
          = D * (M_inv * (Dᵀ * D)) * W * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = D * W * Dᵀ := by rw [hMD, Matrix.mul_one]
    · rw [hGA]; calc D * M_inv * Dᵀ * (D * M_inv * W_inv * M_inv * Dᵀ)
          = D * (M_inv * (Dᵀ * D)) * M_inv * W_inv * M_inv * Dᵀ := by simp only [Matrix.mul_assoc]
        _ = G_mat := by rw [hMD, Matrix.mul_one]
  rw [hpinv, pinv_clusterDesignMatrix_crd_of_lt hk0 hkm hd,
    ← clusterTransformMatrix_mulVec_psiVec G C 1 i,
    ← clusterTransformMatrix_mulVec_wTilde G C 1 i w, Matrix.mulVec_mulVec]
  have hGD : G_mat * D = D * M_inv * W_inv := by
    calc D * M_inv * W_inv * M_inv * Dᵀ * D
        = D * M_inv * W_inv * (M_inv * (Dᵀ * D)) := by simp only [Matrix.mul_assoc]
      _ = D * M_inv * W_inv := by rw [hMD, Matrix.mul_one]
  rw [hGD, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  have hDG : Dᵀ * (D * M_inv * W_inv) = W_inv := by
    calc Dᵀ * (D * M_inv * W_inv) = Dᵀ * D * M_inv * W_inv := by simp only [Matrix.mul_assoc]
      _ = W_inv := by rw [hDM, Matrix.one_mul]
  rw [hDG]

/-- In the invertible regime `#(clusterNbhd G C i) < #C.parts` (`0 < k < #C.parts`), the
unit-level `unitEst` under `crdGcrMeasure C k` coincides with `clusterUnitEst` under
`crdClusterMeasure C k`. -/
theorem unitEst_crdGcrMeasure_clusterToUnit_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) {i : V} (hd : #(clusterNbhd G C i) < #C.parts)
    (w : C.parts → Bool) :
    unitEst G Y (crdGcrMeasure C k) 1 i (clusterToUnit C w) =
      clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w := by
  rw [unitEst_eq_outcome_mul_dotProduct, clusterUnitEst_def,
    pinv_designMatrix_crdGcrMeasure_mulVec_thetaVec_dotProduct_of_lt hk0 hkm hd w]

/-- When `#(clusterNbhd G C i) < #C.parts` for every individual `i` (`0 < k < #C.parts`), the
unit-level pseudoinverse estimator `tteHat` under `crdGcrMeasure C k` coincides with
`clusterTteHat` under `crdClusterMeasure C k`. -/
theorem tteHat_crdGcrMeasure_clusterToUnit_eq_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) (hd : ∀ i : V, #(clusterNbhd G C i) < #C.parts)
    (w : C.parts → Bool) :
    tteHat G Y (crdGcrMeasure C k) 1 (clusterToUnit C w) =
      clusterTteHat G C Y (crdClusterMeasure C k) 1 w := by
  rw [tteHat_def, clusterTteHat_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    unitEst_crdGcrMeasure_clusterToUnit_of_lt Y hk0 hkm (hd i) w

end CRDGcrBridge

section CRDBias

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Residual projection vector `(W† W - I) ψ_i = (m / (k^2 + m)) [k, -1, ..., -1]ᵀ` when
`#(clusterNbhd G C i) = #C.parts` and `0 < k < #C.parts`. -/
theorem pinv_mul_self_sub_one_mulVec_psiVec_crd_of_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) (U : clusterSubsets G C 1 i) :
    let m : ℝ := #C.parts
    let W := clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
    ((W.pinv * W - 1) *ᵥ psiVec G C 1 i) U =
      m / ((k : ℝ) ^ 2 + m) * if U.1 = ∅ then (k : ℝ) else -1 := by
  intro m W
  have hP : W.pinv * W - 1 =
      (-((k : ℝ) ^ 2 + m)⁻¹) • vecMulVec (crdNullVec G C k i) (crdNullVec G C k i) := by
    dsimp only [W, m]
    rw [pinv_clusterDesignMatrix_crd_of_eq hk0 hkm hd,
      crdClusterPinvEq_mul_clusterDesignMatrix hk0 hkm hd]
    ext x y; simp
  have hdot : crdNullVec G C k i ⬝ᵥ psiVec G C 1 i = -m := by
    rw [dotProduct, sum_clusterSubsets_one]
    simp [crdNullVec_apply, psiVec_apply, Finset.singleton_ne_empty, hd, m]
  have hmv : (vecMulVec (crdNullVec G C k i) (crdNullVec G C k i) *ᵥ psiVec G C 1 i) U =
      crdNullVec G C k i U * (crdNullVec G C k i ⬝ᵥ psiVec G C 1 i) := by
    simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  rw [hP, Matrix.smul_mulVec, Pi.smul_apply, hmv, hdot, smul_eq_mul, crdNullVec_apply]
  ring

/-- Whenever `#(clusterNbhd G C i) = #C.parts` and `0 < k < #C.parts`, `psiVec G C 1 i` never
lies in the column space of `clusterDesignMatrix G C (crdClusterMeasure C k) 1 i`. -/
theorem not_exists_clusterDesignMatrix_crd_mulVec_eq_psiVec {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) :
    ¬ ∃ v, clusterDesignMatrix G C (crdClusterMeasure C k) 1 i *ᵥ v = psiVec G C 1 i := by
  rintro ⟨v, hv⟩
  let W := clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
  have hW : Wᵀ = W := isHermitian_clusterDesignMatrix G C (crdClusterMeasure C k) 1 i
  have h1 : crdNullVec G C k i ⬝ᵥ (W *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW,
      clusterDesignMatrix_crd_mulVec_crdNullVec hk0 hkm hd, zero_dotProduct]
  have h2 : crdNullVec G C k i ⬝ᵥ psiVec G C 1 i = -(#C.parts : ℝ) := by
    rw [dotProduct, sum_clusterSubsets_one]
    simp [crdNullVec_apply, psiVec_apply, Finset.singleton_ne_empty, hd]
  rw [hv, h2] at h1
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  linarith

/-- Two-cluster (`#C.parts = 2, k = 1`) rank-deficient column-space characterization: when
`clusterNbhd G C i = {K₁, K₂}` (`K₁ ≠ K₂`), a vector `y` with `y ∅ = 0` lies in the column space
of the `3 × 3` CRD design matrix iff `y {K₁} = -c` and `y {K₂} = c` for some `c : ℝ`. -/
theorem crd_two_clusters_colSpace_zero_first_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (hm : #C.parts = 2) {i : V}
    {K₁ K₂ : Finset V} (hK : K₁ ≠ K₂) (hnb : clusterNbhd G C i = {K₁, K₂})
    (y : clusterSubsets G C 1 i → ℝ) :
    let U₀ : clusterSubsets G C 1 i := ⟨∅, empty_mem_clusterSubsets G C 1 i⟩
    let U₁ : clusterSubsets G C 1 i :=
      ⟨{K₁}, singleton_mem_clusterSubsets_one (hnb ▸ Finset.mem_insert_self K₁ {K₂})⟩
    let U₂ : clusterSubsets G C 1 i :=
      ⟨{K₂}, singleton_mem_clusterSubsets_one
        (hnb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self K₂))⟩
    ((∃ v, clusterDesignMatrix G C (crdClusterMeasure C 1) 1 i *ᵥ v = y) ∧ y U₀ = 0) ↔
      ∃ c : ℝ, y U₀ = 0 ∧ y U₁ = -c ∧ y U₂ = c := by
  intro U₀ U₁ U₂
  have hd : #(clusterNbhd G C i) = #C.parts := by rw [hnb, Finset.card_pair hK, hm]
  have hkm : 1 < #C.parts := by omega
  let W := clusterDesignMatrix G C (crdClusterMeasure C 1) 1 i
  let u := crdNullVec G C 1 i
  have hdot_u : u ⬝ᵥ y = y U₀ - y U₁ - y U₂ := by
    rw [dotProduct, sum_clusterSubsets_one]
    let g : Finset V → ℝ := fun K ↦ if K = K₁ then -y U₁ else -y U₂
    have hatt : (∑ K ∈ (clusterNbhd G C i).attach,
        u ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ *
          y ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩) = ∑ K ∈ clusterNbhd G C i, g K := by
      rw [← Finset.sum_attach (clusterNbhd G C i) g]
      refine Finset.sum_congr rfl fun ⟨K, hKm⟩ _ ↦ ?_
      rcases (by simpa [hnb] using hKm : K = K₁ ∨ K = K₂) with rfl | rfl
      · simp [u, crdNullVec_apply, Finset.singleton_ne_empty, g, U₁]
      · simp [u, crdNullVec_apply, Finset.singleton_ne_empty, g, hK.symm, U₂]
    rw [hatt, hnb, Finset.sum_pair hK]
    simp only [u, crdNullVec_apply, ↓reduceIte, Nat.cast_one, one_mul, g, hK.symm, U₀]; ring
  constructor
  · rintro ⟨⟨v, rfl⟩, hy0⟩
    have hW : Wᵀ = W := isHermitian_clusterDesignMatrix G C (crdClusterMeasure C 1) 1 i
    have h0 : u ⬝ᵥ (W *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW,
        clusterDesignMatrix_crd_mulVec_crdNullVec zero_lt_one hkm hd, zero_dotProduct]
    rw [hdot_u, hy0] at h0
    exact ⟨(W *ᵥ v) U₂, hy0, by linarith, rfl⟩
  · rintro ⟨c, hy0, hy1, hy2⟩
    refine ⟨⟨crdClusterPinvEq G C 1 i *ᵥ y, ?_⟩, hy0⟩
    have hWG : W * crdClusterPinvEq G C 1 i =
        1 - ((1 : ℝ) ^ 2 + (#C.parts : ℝ))⁻¹ • vecMulVec u u := by
      have hW : W.IsHermitian := isHermitian_clusterDesignMatrix G C (crdClusterMeasure C 1) 1 i
      have hG : (crdClusterPinvEq G C 1 i).IsHermitian := isHermitian_crdClusterPinvEq G C 1 i
      have hGW : crdClusterPinvEq G C 1 i * W =
          1 - ((1 : ℝ) ^ 2 + (#C.parts : ℝ))⁻¹ • vecMulVec u u := by
        simpa [Nat.cast_one] using crdClusterPinvEq_mul_clusterDesignMatrix zero_lt_one hkm hd
      have hP : (1 - ((1 : ℝ) ^ 2 + (#C.parts : ℝ))⁻¹ • vecMulVec u u).IsHermitian := by
        ext x z; simp [conjTranspose_apply, Matrix.one_apply, vecMulVec_apply, mul_comm, eq_comm]
      rw [← hW.eq, ← hG.eq, ← conjTranspose_mul, hGW, hP.eq]
    have huy : vecMulVec u u *ᵥ y = 0 := by
      ext U
      have h0 : u ⬝ᵥ y = 0 := by rw [hdot_u, hy0, hy1, hy2]; ring
      simp only [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, Pi.zero_apply]
      change u U * (u ⬝ᵥ y) = 0; rw [h0, mul_zero]
    change (W *ᵥ (crdClusterPinvEq G C 1 i *ᵥ y)) = y
    rw [Matrix.mulVec_mulVec, hWG, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, huy,
      smul_zero, sub_zero]

/-- Under neighborhood interference and `β`-order interactions, `Y_i(clusterToUnit C w) =
w̃_i^β(w) ⬝ᵥ x_i^β`. -/
theorem outcome_clusterToUnit_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {β : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β)
    (i : V) (w : C.parts → Bool) :
    Y i (clusterToUnit C w) = wTilde G C β i w ⬝ᵥ xVec G C Y β i := by
  rw [outcome_eq_dotProduct_zTilde hNI hLow i (clusterToUnit C w),
    ← clusterTransformMatrix_mulVec_wTilde, xVec_def, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Under neighborhood interference and first-order (`β = 1`) interactions,
`Y_i(clusterToUnit C w) = w̃_i^1(w) ⬝ᵥ x_i^1` and `totalTreatmentEffect Y =
|V|⁻¹ ∑_i ψ_i^1 ⬝ᵥ x_i^1`. -/
theorem outcome_clusterToUnit_one_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y 1)
    (i : V) (w : C.parts → Bool) :
    Y i (clusterToUnit C w) = wTilde G C 1 i w ⬝ᵥ xVec G C Y 1 i ∧
      totalTreatmentEffect Y =
        (Fintype.card V : ℝ)⁻¹ * ∑ j : V, psiVec G C 1 j ⬝ᵥ xVec G C Y 1 j := by
  refine ⟨outcome_clusterToUnit_eq hNI hLow i w, ?_⟩
  rw [totalTreatmentEffect_eq_dotProduct_thetaVec hNI hLow]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← clusterTransformMatrix_mulVec_psiVec G C 1 j, xVec_def, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- General cluster-level unit bias identity: `E_ν[clusterUnitEst] - ψ_i^β ⬝ᵥ x_i^β =
x_i^β ⬝ᵥ ((W† W - I) *ᵥ ψ_i^β)`. -/
theorem integral_clusterUnitEst_sub_dotProduct {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ}
    (ν : Measure (C.parts → Bool)) [IsFiniteMeasure ν] {β : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β) (i : V) :
    (∫ w, clusterUnitEst G C Y ν β i w ∂ν) - psiVec G C β i ⬝ᵥ xVec G C Y β i =
      xVec G C Y β i ⬝ᵥ
        (((clusterDesignMatrix G C ν β i).pinv * clusterDesignMatrix G C ν β i - 1) *ᵥ
          psiVec G C β i) := by
  let W := clusterDesignMatrix G C ν β i
  let v := W.pinv *ᵥ psiVec G C β i
  have hcomm : W * W.pinv = W.pinv * W := by
    have h := (Matrix.isHermitian_mul_pinv W).eq.symm
    have hW : Wᵀ = W := isHermitian_clusterDesignMatrix G C ν β i
    have hWp : W.pinvᵀ = W.pinv := transpose_pinv_clusterDesignMatrix G C ν β i
    simpa [Matrix.conjTranspose_mul, hW, hWp] using h
  have hint : (∫ w, clusterUnitEst G C Y ν β i w ∂ν) = xVec G C Y β i ⬝ᵥ (W *ᵥ v) := by
    have hcongr : (fun w ↦ clusterUnitEst G C Y ν β i w) =
        fun w ↦ ∑ U : clusterSubsets G C β i, ∑ U' : clusterSubsets G C β i,
          xVec G C Y β i U * v U' * (wTilde G C β i w U * wTilde G C β i w U') := by
      ext w
      rw [clusterUnitEst_def, outcome_clusterToUnit_eq hNI hLow i w]
      change (wTilde G C β i w ⬝ᵥ xVec G C Y β i) * (v ⬝ᵥ wTilde G C β i w) = _
      rw [dotProduct, dotProduct, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun U' _ ↦ by ring
    rw [hcongr, integral_finsetSum _ fun U _ ↦ Integrable.of_finite]
    simp only [dotProduct, mulVec, W, clusterDesignMatrix_apply]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [integral_finsetSum _ fun U' _ ↦ Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U' _ ↦ ?_
    rw [integral_const_mul]; ring
  rw [hint, dotProduct_comm (psiVec G C β i) (xVec G C Y β i), ← dotProduct_sub]; congr 1
  dsimp only [v]; rw [Matrix.mulVec_mulVec, hcomm, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Unbiasedness of `clusterUnitEst` under `crdClusterMeasure C k` when `#(clusterNbhd G C i) <
#C.parts` (`0 < k < #C.parts`). -/
theorem integral_clusterUnitEst_crd_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y 1)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) :
    ∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w ∂crdClusterMeasure C k =
      psiVec G C 1 i ⬝ᵥ xVec G C Y 1 i := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hsub := integral_clusterUnitEst_sub_dotProduct (crdClusterMeasure C k) hNI hLow i
  have hUnit := (isUnit_clusterDesignMatrix_crd_iff hk0 hkm i).mpr hd
  rw [hUnit.pinv_eq_inv,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), sub_self,
    Matrix.zero_mulVec, dotProduct_zero, sub_eq_zero] at hsub
  exact hsub

/-- Unbiasedness of `clusterTteHat` under `crdClusterMeasure C k` (`0 < k < #C.parts`) when
`#(clusterNbhd G C i) < #C.parts` for every individual `i`. -/
theorem unbiased_clusterTteHat_crd_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y 1)
    (hd : ∀ i : V, #(clusterNbhd G C i) < #C.parts) :
    ∫ w, clusterTteHat G C Y (crdClusterMeasure C k) 1 w ∂crdClusterMeasure C k =
      totalTreatmentEffect Y := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp (lt_trans hk0 hkm)
  obtain ⟨v₀, _⟩ := C.nonempty_of_mem_parts hK₀
  have htte := (outcome_clusterToUnit_one_eq (C := C) hNI hLow v₀ (fun _ ↦ false)).2
  simp_rw [clusterTteHat_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ Integrable.of_finite, htte]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_clusterUnitEst_crd_of_lt hk0 hkm hNI hLow (hd i)

/-- Unbiasedness of the unit-level `tteHat` estimator under `crdGcrMeasure C k` (`0 < k <
#C.parts`) when `#(clusterNbhd G C i) < #C.parts` for every individual `i`. -/
theorem unbiased_tteHat_crdGcrMeasure_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y 1)
    (hd : ∀ i : V, #(clusterNbhd G C i) < #C.parts) :
    ∫ z, tteHat G Y (crdGcrMeasure C k) 1 z ∂crdGcrMeasure C k =
      totalTreatmentEffect Y := by
  rw [integral_crdGcrMeasure]
  simp_rw [tteHat_crdGcrMeasure_clusterToUnit_eq_of_lt Y hk0 hkm hd]
  exact unbiased_clusterTteHat_crd_of_lt hk0 hkm hNI hLow hd

/-- Exact bias formula for `clusterTteHat` under `crdClusterMeasure C k` (`0 < k < #C.parts`) and
first-order (`β = 1`) interactions. -/
theorem bias_clusterTteHat_crd_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y 1) :
    (∫ w, clusterTteHat G C Y (crdClusterMeasure C k) 1 w ∂crdClusterMeasure C k) -
        totalTreatmentEffect Y =
      (#C.parts : ℝ) / (((k : ℝ) ^ 2 + (#C.parts : ℝ)) * (Fintype.card V : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i : V ↦ #(clusterNbhd G C i) = #C.parts),
          ((k : ℝ) * xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ -
            ∑ K ∈ (clusterNbhd G C i).attach,
              xVec G C Y 1 i ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp (lt_trans hk0 hkm)
  obtain ⟨v₀, _⟩ := C.nonempty_of_mem_parts hK₀
  have htte := (outcome_clusterToUnit_one_eq (C := C) hNI hLow v₀ (fun _ ↦ false)).2
  simp_rw [clusterTteHat_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ Integrable.of_finite, htte,
    ← mul_sub, ← Finset.sum_sub_distrib]
  let m : ℝ := #C.parts
  have hterm : ∀ i : V,
      (∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w ∂crdClusterMeasure C k) -
        psiVec G C 1 i ⬝ᵥ xVec G C Y 1 i =
      if #(clusterNbhd G C i) = #C.parts then
        m / ((k : ℝ) ^ 2 + m) *
          ((k : ℝ) * xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ -
            ∑ K ∈ (clusterNbhd G C i).attach,
              xVec G C Y 1 i ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩)
      else 0 := by
    intro i
    by_cases hd : #(clusterNbhd G C i) = #C.parts
    · simp only [hd, ↓reduceIte]
      rw [integral_clusterUnitEst_sub_dotProduct (crdClusterMeasure C k) hNI hLow i, dotProduct,
        sum_clusterSubsets_one]
      simp_rw [pinv_mul_self_sub_one_mulVec_psiVec_crd_of_eq hk0 hkm hd]
      simp only [↓reduceIte, Finset.singleton_ne_empty, mul_neg, mul_one, Finset.sum_neg_distrib,
        ← Finset.sum_mul]
      dsimp only [m]; ring
    · simp only [hd, ↓reduceIte]
      rw [integral_clusterUnitEst_crd_of_lt hk0 hkm hNI hLow
        (lt_of_le_of_ne (card_clusterNbhd_le_parts G C i) hd), sub_self]
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]; dsimp only [m]
  rw [div_mul_eq_div_div]; ring

/-- Absolute bias bound for `clusterTteHat` under `crdClusterMeasure C k` (`0 < k < #C.parts`),
first-order (`β = 1`) interactions, and bounded outcomes `|Y_i(z)| ≤ B`. -/
theorem abs_bias_clusterTteHat_crd_le {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ} {B : ℝ}
    (hk0 : 0 < k) (hkm : k < #C.parts)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y 1)
    (hB : HasBoundedOutcomes Y B) :
    |(∫ w, clusterTteHat G C Y (crdClusterMeasure C k) 1 w ∂crdClusterMeasure C k) -
        totalTreatmentEffect Y| ≤
      (#(Finset.univ.filter fun i : V ↦ #(clusterNbhd G C i) = #C.parts) : ℝ) /
        (Fintype.card V : ℝ) *
        ((#C.parts : ℝ) * ((k : ℝ) + 2) * B / ((k : ℝ) ^ 2 + (#C.parts : ℝ))) := by
  have hneV : Nonempty V := by
    obtain ⟨K, hK⟩ := Finset.card_pos.mp (lt_trans hk0 hkm)
    obtain ⟨v, _⟩ := C.nonempty_of_mem_parts hK; exact ⟨v⟩
  have hB0 : 0 ≤ B := hB.nonneg
  have hB_le := hasBoundedOutcomes_iff.mp hB
  rw [bias_clusterTteHat_crd_eq hk0 hkm hNI hLow, abs_mul]
  let m : ℝ := #C.parts; let n : ℝ := Fintype.card V
  let F : Finset V := Finset.univ.filter fun i : V ↦ #(clusterNbhd G C i) = #C.parts
  have hm_pos : 0 < m := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpref : 0 ≤ m / (((k : ℝ) ^ 2 + m) * n) := by positivity
  rw [abs_of_nonneg hpref]
  have hunit : ∀ i ∈ F,
      |(k : ℝ) * xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ -
        ∑ K ∈ (clusterNbhd G C i).attach,
          xVec G C Y 1 i ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩| ≤ ((k : ℝ) + 2) * B := by
    intro i _
    have h0 : Y i allControl = xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ := by
      rw [← clusterToUnit_allFalse C, (outcome_clusterToUnit_one_eq (C := C) hNI hLow i _).1,
        dotProduct, sum_clusterSubsets_one, wTilde_empty]; simp_rw [wTilde_singleton_one]; simp
    have h1 : Y i allTreat = xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ +
        ∑ K ∈ (clusterNbhd G C i).attach,
          xVec G C Y 1 i ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ := by
      rw [← clusterToUnit_allTrue C, (outcome_clusterToUnit_one_eq (C := C) hNI hLow i _).1,
        dotProduct, sum_clusterSubsets_one, wTilde_empty]; simp_rw [wTilde_singleton_one]; simp
    have hrew : (k : ℝ) * xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ -
        ∑ K ∈ (clusterNbhd G C i).attach,
          xVec G C Y 1 i ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩ =
        ((k : ℝ) + 1) * Y i allControl - Y i allTreat := by rw [h0, h1]; ring
    have hk1 : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [hrew]
    calc |((k : ℝ) + 1) * Y i allControl - Y i allTreat|
        ≤ |((k : ℝ) + 1) * Y i allControl| + |Y i allTreat| := abs_sub _ _
      _ = ((k : ℝ) + 1) * |Y i allControl| + |Y i allTreat| := by rw [abs_mul, abs_of_nonneg hk1]
      _ ≤ ((k : ℝ) + 1) * B + B :=
          add_le_add (mul_le_mul_of_nonneg_left (hB_le i allControl) hk1) (hB_le i allTreat)
      _ = ((k : ℝ) + 2) * B := by ring
  have hsum_le : |∑ i ∈ F, ((k : ℝ) * xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ -
        ∑ K ∈ (clusterNbhd G C i).attach,
          xVec G C Y 1 i ⟨{K.1}, singleton_mem_clusterSubsets_one K.2⟩)| ≤
      (#F : ℝ) * (((k : ℝ) + 2) * B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hunit).trans (by simp [nsmul_eq_mul]))
  calc m / (((k : ℝ) ^ 2 + m) * n) * |∑ i ∈ F, _|
      ≤ m / (((k : ℝ) ^ 2 + m) * n) * ((#F : ℝ) * (((k : ℝ) + 2) * B)) :=
        mul_le_mul_of_nonneg_left hsum_le hpref
    _ = (#F : ℝ) / n * (m * ((k : ℝ) + 2) * B / ((k : ℝ) ^ 2 + m)) := by
        dsimp only [m, n]; field_simp [hn_pos.ne']

/-- Counterexample showing that replacing `m - |C(N_i)|` (`m = #C.parts`) by `n - |C(N_i)|`
(`n = Fintype.card V`) in the invertible-regime denominator makes the estimator biased: on `Fin 3`
(`n = 3`) with `m = 2` clusters `{0, 1}` and `{2}`, `k = 1`, self-loop graph `G`, and
`Y i z = treatInd (z i)`, `clusterTteHat` (`m - 1 = 1`) has expectation `1 = TTE`, whereas
dividing by `n - 1 = 2` halves the expectation to `1 / 2 ≠ 1`. -/
theorem crd_n_vs_m_counterexample :
    let G : Digraph (Fin 3) := { Adj := Eq }
    let C : Finpartition (Finset.univ : Finset (Fin 3)) :=
      { parts := {{0, 1}, {2}}, supIndep := by decide,
        sup_parts := by decide, bot_notMem := by decide }
    let Y : Fin 3 → (Fin 3 → Bool) → ℝ := fun i z ↦ treatInd (z i)
    let m : ℝ := #C.parts; let n : ℝ := Fintype.card (Fin 3)
    let wrongEst : (C.parts → Bool) → ℝ := fun w ↦ n⁻¹ * ∑ i : Fin 3, Y i (clusterToUnit C w) *
      (m ^ 2 * (m - 1) / (1 * (m - 1) * (n - #(clusterNbhd G C i))) *
        ∑ K ∈ (clusterNbhd G C i).attach,
          (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) - 1 / m))
    HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 1 ∧ #C.parts = 2 ∧
      (∀ i : Fin 3, #(clusterNbhd G C i) = 1) ∧ totalTreatmentEffect Y = 1 ∧
      ∫ w, clusterTteHat G C Y (crdClusterMeasure C 1) 1 w ∂crdClusterMeasure C 1 = 1 ∧
      ∫ w, wrongEst w ∂crdClusterMeasure C 1 = 1 / 2 := by
  intro G C Y m n wrongEst
  have hin : ∀ i : Fin 3, inNbhd G i = {i} := fun i ↦ by ext j; simp [inNbhd_def, G, eq_comm]
  have hNI : HasNeighborhoodInterference G Y := hasNeighborhoodInterference_iff.mpr
    fun i z z' hzz' ↦ by simp [Y, hzz' i (by simp [hin])]
  have hLow : HasLowOrderInteractions G Y 1 := hasLowOrderInteractions_iff.mpr fun i S hS hgt ↦ by
    have hle : #S ≤ 1 := by simpa [hin i] using Finset.card_le_card hS
    omega
  have hm : #C.parts = 2 := by decide
  have hd : ∀ i : Fin 3, #(clusterNbhd G C i) = 1 := fun i ↦ by
    rw [clusterNbhd_def, clusterImage_def, hin i, Finset.image_singleton, Finset.card_singleton]
  have hd_lt : ∀ i : Fin 3, #(clusterNbhd G C i) < #C.parts := fun i ↦ by rw [hd i, hm]; norm_num
  have htte : totalTreatmentEffect Y = 1 := by rw [totalTreatmentEffect_def]; simp [Y]
  have hunb : ∫ w, clusterTteHat G C Y (crdClusterMeasure C 1) 1 w ∂crdClusterMeasure C 1 = 1 := by
    rw [unbiased_clusterTteHat_crd_of_lt (by norm_num) (by rw [hm]; norm_num) hNI hLow hd_lt, htte]
  have hhalf : wrongEst =
      fun w ↦ (1 / 2 : ℝ) * clusterTteHat G C Y (crdClusterMeasure C 1) 1 w := by
    ext w
    rw [clusterTteHat_crd_eq Y (by norm_num) (by rw [hm]; norm_num) w,
      ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    dsimp only [wrongEst, m, n]
    have hn_real : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hd i, hm, hn_real, Nat.cast_one, Nat.one_lt_ofNat, ↓reduceIte]; ring
  have hwrong : ∫ w, wrongEst w ∂crdClusterMeasure C 1 = 1 / 2 := by
    rw [hhalf, integral_const_mul, hunb]; ring
  exact ⟨hNI, hLow, hm, hd, htte, hunb, hwrong⟩

end CRDBias

end Papers.arxiv_2405_07979
