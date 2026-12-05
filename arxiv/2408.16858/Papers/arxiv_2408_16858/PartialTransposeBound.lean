module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Paupa, Piotr M. Sołtan,
   "Invariants of the quantum graph of the partial trace", arXiv:2408.16858 (v1),
   https://arxiv.org/abs/2408.16858v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Papers.arxiv_2408_16858.PartialTraceSystem
import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Partial-Transpose Bounds, Repaired Choi Inequality, and Lemma 2.3

Formalization of Section 2.3 and the complementary right-trace bound used in Theorem 2.4 of
Paupa and Sołtan (*Invariants of the quantum graph of the partial trace*, `arXiv:2408.16858v1`),
under standard Lean axioms: `opTranspose` ($\mathsf{T}_k$), `partialTransposeRight`
($\mathrm{id}_n \otimes \mathsf{T}_k$, `main.tex:157`), Tomiyama's bound and sharpness
(`main.tex:248`), the repaired Choi inequality and counterexamples to literal `main.tex:242`,
Lemma 2.3, and the complementary right-trace bound (`main.tex:270`).

## Main declarations

- `Papers.arxiv_2408_16858.opTranspose`, `Papers.arxiv_2408_16858.partialTransposeRight`
- `Papers.arxiv_2408_16858.norm_partialTransposeRight_le`,
  `Papers.arxiv_2408_16858.exists_norm_partialTransposeRight_eq_card_mul`
- `Papers.arxiv_2408_16858.neg_one_mapL_opTranspose_partialTraceLeft_le_partialTransposeRight`,
  `Papers.arxiv_2408_16858.partialTransposeRight_le_one_mapL_opTranspose_partialTraceLeft`,
  `Papers.arxiv_2408_16858.norm_partialTransposeRight_le_norm_partialTraceLeft`
- `Papers.arxiv_2408_16858.not_partialTransposeRight_le_one_mapL_partialTraceLeft_fin_two`,
  `Papers.arxiv_2408_16858.exists_nonneg_not_partialTransposeRight_le_one_mapL_partialTraceLeft`
- `Papers.arxiv_2408_16858.norm_le_card_mul_norm_partialTraceLeft`
- `Papers.arxiv_2408_16858.le_card_smul_partialTraceRight_mapL_one`,
  `Papers.arxiv_2408_16858.norm_le_card_mul_norm_partialTraceRight`,
  `Papers.arxiv_2408_16858.exists_nonneg_norm_partialTraceRight_lt_partialTraceLeft`

## Source correspondence & errata

- `main.tex`, lines 157, 235–249, and 268–271.
- Erratum at `main.tex:242`: the printed inequality
  $\mathds{1}_n \otimes ((\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)) \ge
  (\mathrm{id}_n \otimes \mathsf{T}_k)(X)$ omits $\mathsf{T}_k$ on the left and fails for
  $n \ge 1, k \ge 2$ (`not_partialTransposeRight_le_one_mapL_partialTraceLeft_fin_two`,
  `exists_nonneg_not_partialTransposeRight_le_one_mapL_partialTraceLeft`); restoring $\mathsf{T}_k$
  yields the two-sided bound and `norm_partialTransposeRight_le_norm_partialTraceLeft`.
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct CStarAlgebra ComplexOrder

/-! ### Standard-basis transposition $\mathsf{T}_k$ on $B(\mathbb{C}^k)$ -/

section OpTranspose

private theorem eq_of_inner_stdCk {k : ℕ} {A B : Ck k →L[ℂ] Ck k}
    (h : ∀ i j : Fin k, ⟪stdCk k i, A (stdCk k j)⟫_ℂ = ⟪stdCk k i, B (stdCk k j)⟫_ℂ) :
    A = B := by
  have hmat : cstarMatrixEquivOfBasis (stdCk k) A = cstarMatrixEquivOfBasis (stdCk k) B := by
    ext i j; rw [cstarMatrixEquivOfBasis_apply_entry, cstarMatrixEquivOfBasis_apply_entry]
    exact h i j
  exact (cstarMatrixEquivOfBasis (stdCk k)).injective hmat

/-- Standard-basis transposition map $\mathsf{T}_k : B(\mathbb{C}^k) \to B(\mathbb{C}^k)$
(`main.tex:157`), induced by matrix transposition via `cstarMatrixEquivOfBasis (stdCk k)`. -/
noncomputable def opTranspose (k : ℕ) : (Ck k →L[ℂ] Ck k) →L[ℂ] (Ck k →L[ℂ] Ck k) :=
  let e := cstarMatrixEquivOfBasis (stdCk k)
  e.symm.toNonUnitalStarAlgHom.toContinuousLinearMap ∘L
    CStarMatrix.transposeCLM (Fin k) ∘L e.toNonUnitalStarAlgHom.toContinuousLinearMap

/-- Unfolding identity for `opTranspose`. -/
theorem opTranspose_def (k : ℕ) :
    opTranspose k =
      (cstarMatrixEquivOfBasis (stdCk k)).symm.toNonUnitalStarAlgHom.toContinuousLinearMap ∘L
        CStarMatrix.transposeCLM (Fin k) ∘L
        (cstarMatrixEquivOfBasis (stdCk k)).toNonUnitalStarAlgHom.toContinuousLinearMap := by rfl

/-- Evaluation formula for `opTranspose` in terms of `cstarMatrixEquivOfBasis (stdCk k)`. -/
@[simp]
theorem opTranspose_apply (k : ℕ) (B : Ck k →L[ℂ] Ck k) :
    opTranspose k B =
      (cstarMatrixEquivOfBasis (stdCk k)).symm
        (cstarMatrixEquivOfBasis (stdCk k) B).transpose := by rw [opTranspose_def]; rfl

theorem inner_stdCk_opTranspose (k : ℕ) (B : Ck k →L[ℂ] Ck k) (i j : Fin k) :
    ⟪stdCk k i, opTranspose k B (stdCk k j)⟫_ℂ = ⟪stdCk k j, B (stdCk k i)⟫_ℂ := by
  let e := cstarMatrixEquivOfBasis (stdCk k)
  calc ⟪stdCk k i, opTranspose k B (stdCk k j)⟫_ℂ
      = e (e.symm (e B).transpose) i j := by
        rw [opTranspose_apply, cstarMatrixEquivOfBasis_apply_entry]
    _ = (e B).transpose i j := by rw [StarAlgEquiv.apply_symm_apply]
    _ = ⟪stdCk k j, B (stdCk k i)⟫_ℂ := cstarMatrixEquivOfBasis_apply_entry (stdCk k) B j i

theorem opTranspose_involutive (k : ℕ) (B : Ck k →L[ℂ] Ck k) :
    opTranspose k (opTranspose k B) = B := by
  apply eq_of_inner_stdCk; intro i j; rw [inner_stdCk_opTranspose, inner_stdCk_opTranspose]

theorem opTranspose_one (k : ℕ) : opTranspose k 1 = 1 := by
  apply eq_of_inner_stdCk; intro i j; rw [inner_stdCk_opTranspose]
  change ⟪stdCk k j, stdCk k i⟫_ℂ = ⟪stdCk k i, stdCk k j⟫_ℂ
  rw [orthonormal_iff_ite.mp (stdCk k).orthonormal, orthonormal_iff_ite.mp (stdCk k).orthonormal]
  simp [eq_comm]

theorem opTranspose_nonneg_iff (k : ℕ) (B : Ck k →L[ℂ] Ck k) : 0 ≤ opTranspose k B ↔ 0 ≤ B := by
  let e := cstarMatrixEquivOfBasis (stdCk k); rw [opTranspose_apply]
  have h1 : 0 ≤ e.symm (e B).transpose ↔ 0 ≤ (e B).transpose := by
    simpa only [map_zero] using NonUnitalStarAlgHom.map_le_map_iff
      e.symm e.symm.injective (x := 0) (y := (e B).transpose)
  have h2 : 0 ≤ e B ↔ 0 ≤ B := by
    simpa only [map_zero] using NonUnitalStarAlgHom.map_le_map_iff e e.injective (x := 0) (y := B)
  exact h1.trans ((CStarMatrix.transpose_nonneg_iff (e B)).trans h2)

theorem norm_opTranspose (k : ℕ) (B : Ck k →L[ℂ] Ck k) : ‖opTranspose k B‖ = ‖B‖ := by
  let e := cstarMatrixEquivOfBasis (stdCk k)
  rw [opTranspose_apply, StarAlgEquiv.norm_map e.symm _, CStarMatrix.norm_transpose,
    StarAlgEquiv.norm_map e B]

theorem opTranspose_star (k : ℕ) (B : Ck k →L[ℂ] Ck k) :
    opTranspose k (star B) = star (opTranspose k B) := by
  apply eq_of_inner_stdCk; intro i j; rw [inner_stdCk_opTranspose]
  change ⟪stdCk k j, B.adjoint (stdCk k i)⟫_ℂ =
    ⟪stdCk k i, (opTranspose k B).adjoint (stdCk k j)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (B (stdCk k j)) (stdCk k i),
    ← inner_conj_symm (opTranspose k B (stdCk k i)) (stdCk k j), inner_stdCk_opTranspose]

theorem opTranspose_ketBra (k : ℕ) (u v : Ck k) :
    opTranspose k (ketBra u v) =
      ketBra (WithLp.toLp 2 fun i ↦ star (v i)) (WithLp.toLp 2 fun i ↦ star (u i)) := by
  apply eq_of_inner_stdCk; intro i j
  rw [inner_stdCk_opTranspose, ketBra_apply, ketBra_apply, inner_smul_right, inner_smul_right]
  have hvi : ⟪v, stdCk k i⟫_ℂ = star (v i) := by rw [← inner_conj_symm, inner_stdCk_left]; rfl
  have hw2 : ⟪WithLp.toLp 2 fun a : Fin k ↦ star (u a), stdCk k j⟫_ℂ = u j := by
    rw [← inner_conj_symm, inner_stdCk_left]; exact star_star (u j)
  rw [hvi, inner_stdCk_left k j u, hw2,
    inner_stdCk_left k i (WithLp.toLp 2 fun a : Fin k ↦ star (v a)), mul_comm]

theorem opTranspose_ketBra_stdCk (k : ℕ) (i j : Fin k) :
    opTranspose k (ketBra (stdCk k i) (stdCk k j)) = ketBra (stdCk k j) (stdCk k i) := by
  apply eq_of_inner_stdCk; intro a b
  rw [inner_stdCk_opTranspose, ketBra_apply, ketBra_apply, inner_smul_right, inner_smul_right,
    orthonormal_iff_ite.mp (stdCk k).orthonormal j a,
    orthonormal_iff_ite.mp (stdCk k).orthonormal b i,
    orthonormal_iff_ite.mp (stdCk k).orthonormal i b,
    orthonormal_iff_ite.mp (stdCk k).orthonormal a j]
  simp only [eq_comm (a := i) (b := b), eq_comm (a := a) (b := j)]; rw [mul_comm]

end OpTranspose

/-! ### Partial transposition $\mathrm{id}_n \otimes \mathsf{T}_k$ on
$B(\mathbb{C}^n \otimes \mathbb{C}^k)$ -/

section PartialTransposeRight

private theorem eq_of_inner_tensorBasis {n k : ℕ}
    {X Y : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)}
    (h : ∀ i₁ i₂ : Fin n, ∀ j₁ j₂ : Fin k,
      ⟪tensorBasis n k (i₁, j₁), X (tensorBasis n k (i₂, j₂))⟫_ℂ =
        ⟪tensorBasis n k (i₁, j₁), Y (tensorBasis n k (i₂, j₂))⟫_ℂ) :
    X = Y := by
  have hmat : cstarMatrixEquivOfBasis (tensorBasis n k) X =
      cstarMatrixEquivOfBasis (tensorBasis n k) Y := by
    ext p q; rw [cstarMatrixEquivOfBasis_apply_entry, cstarMatrixEquivOfBasis_apply_entry]
    exact h p.1 q.1 p.2 q.2
  exact (cstarMatrixEquivOfBasis (tensorBasis n k)).injective hmat

private noncomputable def partialTransposeRightFun (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k) :=
  let e := cstarMatrixEquivOfBasis (tensorBasis n k)
  let bflat : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin n × Fin k) (Fin n × Fin k) ℂ := CStarMatrix.blockNonUnitalStarAlgEquiv
  e.symm (bflat (CStarMatrix.ofMatrix
    ((CStarMatrix.ofMatrix.symm (bflat.symm (e X))).map (CStarMatrix.transposeCLM (Fin k)))))

private theorem norm_partialTransposeRightFun_le (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    ‖partialTransposeRightFun n k X‖ ≤ (k : ℝ) * ‖X‖ := by
  let e := cstarMatrixEquivOfBasis (tensorBasis n k)
  let bflat : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin n × Fin k) (Fin n × Fin k) ℂ := CStarMatrix.blockNonUnitalStarAlgEquiv
  let M : Matrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix.symm (bflat.symm (e X))
  have hsymm (A) : ‖e.symm A‖ = ‖A‖ :=
    NonUnitalStarAlgHom.norm_map e.symm.toNonUnitalStarAlgHom e.symm.injective A
  have he (T) : ‖e T‖ = ‖T‖ :=
    NonUnitalStarAlgHom.norm_map e.toNonUnitalStarAlgHom e.injective T
  calc ‖partialTransposeRightFun n k X‖
      = ‖CStarMatrix.ofMatrix (M.map (CStarMatrix.transposeCBMap (Fin k)))‖ := by
        rw [partialTransposeRightFun, hsymm, CStarMatrix.norm_blockNonUnitalStarAlgEquiv]; rfl
    _ = OperatorSpace.matrixNorm ℂ n n (M.map (CStarMatrix.transposeCBMap (Fin k))) := by
        rw [CStarAlgebra.cstar_matrixNorm_eq]
    _ ≤ ‖CStarMatrix.transposeCBMap (Fin k)‖ * OperatorSpace.matrixNorm ℂ n n M :=
        CompletelyBoundedMap.matrixNorm_map_le n n (CStarMatrix.transposeCBMap (Fin k)) M
    _ = (k : ℝ) * ‖bflat.symm (e X)‖ := by
        rw [CStarMatrix.norm_transposeCBMap_fin k, CStarAlgebra.cstar_matrixNorm_eq,
          show CStarMatrix.ofMatrix M = bflat.symm (e X) from Equiv.apply_symm_apply _ _]
    _ = (k : ℝ) * ‖X‖ := by rw [CStarMatrix.norm_blockNonUnitalStarAlgEquiv_symm, he]

/-- Partial transposition $\mathrm{id}_n \otimes \mathsf{T}_k$ on
$B(\mathbb{C}^n \otimes \mathbb{C}^k)$ in the tensor product basis `tensorBasis n k`. -/
noncomputable def partialTransposeRight (n k : ℕ) :
    ((Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) →L[ℂ]
      ((Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :=
  let e := cstarMatrixEquivOfBasis (tensorBasis n k)
  let bflat : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin n × Fin k) (Fin n × Fin k) ℂ := CStarMatrix.blockNonUnitalStarAlgEquiv
  LinearMap.mkContinuous
    { toFun := partialTransposeRightFun n k
      map_add' := fun X₁ X₂ ↦ by
        dsimp only [partialTransposeRightFun]
        have he1 : e (X₁ + X₂) = e X₁ + e X₂ := (e.toNonUnitalStarAlgHom).map_add X₁ X₂
        have hb1 : bflat.symm (e X₁ + e X₂) = bflat.symm (e X₁) + bflat.symm (e X₂) :=
          (bflat.symm.toNonUnitalStarAlgHom).map_add _ _
        have hM : CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm
            (bflat.symm (e X₁) + bflat.symm (e X₂))).map (CStarMatrix.transposeCLM (Fin k))) =
            CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (bflat.symm (e X₁))).map
              (CStarMatrix.transposeCLM (Fin k))) +
            CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (bflat.symm (e X₂))).map
              (CStarMatrix.transposeCLM (Fin k))) := by ext i j a b; simp
        have hb2 : ∀ A B, bflat (A + B) = bflat A + bflat B := (bflat.toNonUnitalStarAlgHom).map_add
        have he2 : ∀ A B, e.symm (A + B) = e.symm A + e.symm B :=
          (e.symm.toNonUnitalStarAlgHom).map_add
        rw [he1, hb1, hM, hb2, he2]
      map_smul' := fun c X ↦ by
        dsimp only [partialTransposeRightFun]
        have he1 : e (c • X) = c • e X := (e.toNonUnitalStarAlgHom).map_smul c X
        have hb1 : bflat.symm (c • e X) = c • bflat.symm (e X) :=
          (bflat.symm.toNonUnitalStarAlgHom).map_smul c _
        have hM : CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (c • bflat.symm (e X))).map
            (CStarMatrix.transposeCLM (Fin k))) =
            c • CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (bflat.symm (e X))).map
              (CStarMatrix.transposeCLM (Fin k))) := by ext i j a b; simp
        have hb2 : ∀ A, bflat (c • A) = c • bflat A := (bflat.toNonUnitalStarAlgHom).map_smul c
        have he2 : ∀ A, e.symm (c • A) = c • e.symm A := (e.symm.toNonUnitalStarAlgHom).map_smul c
        rw [he1, hb1, hM, hb2, he2, RingHom.id_apply] }
    (k : ℝ) (norm_partialTransposeRightFun_le n k)

/-- Unfolding identity for `partialTransposeRight`. -/
theorem partialTransposeRight_def (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTransposeRight n k X =
      (cstarMatrixEquivOfBasis (tensorBasis n k)).symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv.symm
            (cstarMatrixEquivOfBasis (tensorBasis n k) X))).map
            (CStarMatrix.transposeCLM (Fin k))))) := by rfl

theorem inner_tensorBasis_partialTransposeRight (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) (i₁ i₂ : Fin n) (j₁ j₂ : Fin k) :
    ⟪tensorBasis n k (i₁, j₁), partialTransposeRight n k X (tensorBasis n k (i₂, j₂))⟫_ℂ =
      ⟪tensorBasis n k (i₁, j₂), X (tensorBasis n k (i₂, j₁))⟫_ℂ := by
  let e := cstarMatrixEquivOfBasis (tensorBasis n k)
  calc ⟪tensorBasis n k (i₁, j₁), partialTransposeRight n k X (tensorBasis n k (i₂, j₂))⟫_ℂ
      = e (partialTransposeRight n k X) (i₁, j₁) (i₂, j₂) :=
        (cstarMatrixEquivOfBasis_apply_entry (tensorBasis n k) _ _ _).symm
    _ = (e X) (i₁, j₂) (i₂, j₁) := by
        rw [partialTransposeRight_def, StarAlgEquiv.apply_symm_apply]
        simp [CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
          CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply]; rfl
    _ = ⟪tensorBasis n k (i₁, j₂), X (tensorBasis n k (i₂, j₁))⟫_ℂ :=
        cstarMatrixEquivOfBasis_apply_entry (tensorBasis n k) X _ _

theorem partialTransposeRight_involutive (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTransposeRight n k (partialTransposeRight n k X) = X := by
  apply eq_of_inner_tensorBasis; intro i₁ i₂ j₁ j₂
  rw [inner_tensorBasis_partialTransposeRight, inner_tensorBasis_partialTransposeRight]

theorem partialTransposeRight_mapL (n k : ℕ) (A : Cn n →L[ℂ] Cn n) (B : Ck k →L[ℂ] Ck k) :
    partialTransposeRight n k (TensorProduct.mapL A B) =
      TensorProduct.mapL A (opTranspose k B) := by
  apply eq_of_inner_tensorBasis; intro i₁ i₂ j₁ j₂
  rw [inner_tensorBasis_partialTransposeRight]
  simp only [tensorBasis_apply, TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
    inner_stdCk_opTranspose]

theorem partialTransposeRight_one (n k : ℕ) : partialTransposeRight n k 1 = 1 := by
  rw [show (1 : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) =
      TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (1 : Ck k →L[ℂ] Ck k) from
    TensorProduct.mapL_id_id.symm, partialTransposeRight_mapL, opTranspose_one]

theorem partialTransposeRight_star (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTransposeRight n k (star X) = star (partialTransposeRight n k X) := by
  apply eq_of_inner_tensorBasis; intro i₁ i₂ j₁ j₂; rw [inner_tensorBasis_partialTransposeRight]
  change ⟪tensorBasis n k (i₁, j₂), X.adjoint (tensorBasis n k (i₂, j₁))⟫_ℂ =
    ⟪tensorBasis n k (i₁, j₁), (partialTransposeRight n k X).adjoint (tensorBasis n k (i₂, j₂))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (X (tensorBasis n k (i₁, j₂))) (tensorBasis n k (i₂, j₁)),
    ← inner_conj_symm (partialTransposeRight n k X (tensorBasis n k (i₁, j₁)))
      (tensorBasis n k (i₂, j₂)), inner_tensorBasis_partialTransposeRight]

theorem isSelfAdjoint_partialTransposeRight_of_nonneg (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    IsSelfAdjoint (partialTransposeRight n k X) := by
  change star (partialTransposeRight n k X) = partialTransposeRight n k X
  rw [← partialTransposeRight_star, (IsSelfAdjoint.of_nonneg hX).star_eq]

end PartialTransposeRight

/-! ### Tomiyama's CB norm bound and sharpness (`main.tex:248`) -/

section TomiyamaBound

/-- **Tomiyama's bound (`main.tex:248`)**: the partial transpose
$\mathrm{id}_n \otimes \mathsf{T}_k$ has operator norm bounded by
$k = \|\mathsf{T}_k\|_{\mathrm{cb}}$. -/
theorem norm_partialTransposeRight_le (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    ‖partialTransposeRight n k X‖ ≤ (k : ℝ) * ‖X‖ :=
  norm_partialTransposeRightFun_le n k X

private theorem norm_sq_sum_tensorBasis_sub {n k : ℕ}
    {emb : Fin k → Fin n} (hemb : Function.Injective emb) (g : Fin k × Fin k → ℂ) :
    ‖∑ p : Fin k × Fin k, g p • tensorBasis n k (emb p.1, p.2)‖ ^ 2 =
      ∑ p : Fin k × Fin k, ‖g p‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [show ((‖∑ p : Fin k × Fin k, g p • tensorBasis n k (emb p.1, p.2)‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ p : Fin k × Fin k, g p • tensorBasis n k (emb p.1, p.2),
        ∑ q : Fin k × Fin k, g q • tensorBasis n k (emb q.1, q.2)⟫_ℂ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    orthonormal_iff_ite.mp (tensorBasis n k).orthonormal, Prod.mk.injEq, hemb.eq_iff]
  have hterm (p : Fin k × Fin k) : (∑ q : Fin k × Fin k,
      star (g p) * (g q * if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0)) =
      ((‖g p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single p]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), mul_one, mul_comm,
        ← starRingEnd_apply, Complex.mul_conj', Complex.ofReal_pow]
    · intro q _ hqp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Prod.ext h.1 h.2).symm hqp), mul_zero, mul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [hterm, Complex.ofReal_sum]

/-- **Sharpness of Tomiyama's bound (`main.tex:248`)**: whenever $0 < k \le n$, the partial
transpose $\mathrm{id}_n \otimes \mathsf{T}_k$ attains operator norm $k$. -/
theorem exists_norm_partialTransposeRight_eq_card_mul (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ∃ W : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k),
      ‖W‖ = 1 ∧ ‖partialTransposeRight n k W‖ = (k : ℝ) * ‖W‖ := by
  let emb : Fin k → Fin n := Fin.castLE hkn
  have hemb : Function.Injective emb := fun _ _ h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let W : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k) :=
    ∑ i : Fin k, ∑ j : Fin k, ketBra (tensorBasis n k (emb i, j)) (tensorBasis n k (emb j, i))
  have hW_norm_le : ‖W‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_; rw [one_mul]
    have hWv : W v = ∑ p : Fin k × Fin k,
        ⟪tensorBasis n k (emb p.2, p.1), v⟫_ℂ • tensorBasis n k (emb p.1, p.2) := by
      simp only [W, sum_apply, ketBra_apply, Fintype.sum_prod_type]
    have hf : Function.Injective (fun p : Fin k × Fin k ↦ (emb p.2, p.1)) := fun _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 (hemb h1)
    have hsq : ‖W v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hWv, norm_sq_sum_tensorBasis_sub hemb, ← (tensorBasis n k).sum_sq_norm_inner_right v,
        ← Finset.sum_image (f := fun q ↦ ‖⟪tensorBasis n k q, v⟫_ℂ‖ ^ 2) (fun _ _ _ _ h ↦ hf h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hW_norm_ge : 1 ≤ ‖W‖ := by
    let i₀ : Fin k := ⟨0, hk⟩; let v₀ : Cn n ⊗[ℂ] Ck k := tensorBasis n k (emb i₀, i₀)
    have hWv₀ : W v₀ = v₀ := by
      simp only [W, sum_apply, ketBra_apply, v₀,
        orthonormal_iff_ite.mp (tensorBasis n k).orthonormal, Prod.mk.injEq, hemb.eq_iff]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j = i₀ <;> simp [hj, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hle := W.le_opNorm v₀
    rwa [hWv₀, (tensorBasis n k).norm_eq_one (emb i₀, i₀), mul_one] at hle
  have hW_norm : ‖W‖ = 1 := le_antisymm hW_norm_le hW_norm_ge
  let ψ : Cn n ⊗[ℂ] Ck k := ∑ i : Fin k, tensorBasis n k (emb i, i)
  have hPT : partialTransposeRight n k W = ketBra ψ ψ := by
    have hswap : partialTransposeRight n k W = ∑ i : Fin k, ∑ j : Fin k,
        ketBra (tensorBasis n k (emb i, i)) (tensorBasis n k (emb j, j)) := by
      simp only [W, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tensorBasis_apply, tensorBasis_apply, ← mapL_ketBra, partialTransposeRight_mapL,
        opTranspose_ketBra_stdCk, mapL_ketBra, ← tensorBasis_apply, ← tensorBasis_apply]
    have hL : ketBra ψ ψ = ∑ i : Fin k, ketBra (tensorBasis n k (emb i, i)) ψ := by
      ext φ; simp [ψ, ketBra_apply, Finset.smul_sum]
    have hR (i : Fin k) : ketBra (tensorBasis n k (emb i, i)) ψ =
        ∑ j : Fin k, ketBra (tensorBasis n k (emb i, i)) (tensorBasis n k (emb j, j)) := by
      ext φ; simp [ψ, ketBra_apply, Finset.sum_smul]
    rw [hswap]; simp_rw [← hR, ← hL]
  have hψ_sq : ‖ψ‖ ^ 2 = (k : ℝ) := by
    apply Complex.ofReal_injective
    rw [show ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ by rw [inner_self_eq_norm_sq_to_K]; norm_cast]
    simp only [ψ, sum_inner, inner_sum, orthonormal_iff_ite.mp (tensorBasis n k).orthonormal,
      Prod.mk.injEq, hemb.eq_iff, and_self]; simp
  refine ⟨W, hW_norm, ?_⟩; rw [hPT, norm_ketBra, ← sq, hψ_sq, hW_norm, mul_one]

end TomiyamaBound

/-! ### Repaired Choi inequality (`main.tex:240-246`) and literal `main.tex:242` counterexample -/

section ChoiInequality

private theorem mapL_sum_left {H₁ H₂ ι : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    TensorProduct.mapL (∑ i ∈ s, f i) B = ∑ i ∈ s, TensorProduct.mapL (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

private theorem mapL_sum_right {H₁ H₂ ι : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₁) (s : Finset ι) (g : ι → H₂ →L[ℂ] H₂) :
    TensorProduct.mapL A (∑ j ∈ s, g j) = ∑ j ∈ s, TensorProduct.mapL A (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_right, ih]

private theorem exists_eq_sum_ketBra_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {X : H →L[ℂ] H} (hX : 0 ≤ X) :
    ∃ (M : ℕ) (u : Fin M → H), X = ∑ m : Fin M, ketBra (u m) (u m) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne] at hX
  obtain ⟨M, u, rfl⟩ := hX; exact ⟨M, u, by simp_rw [ketBra_def]⟩

private theorem inner_tensorBasis_expand {n k : ℕ}
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) (ψ : Cn n ⊗[ℂ] Ck k) :
    ⟪ψ, T ψ⟫_ℂ = ∑ i₁ : Fin n, ∑ j₁ : Fin k, ∑ i₂ : Fin n, ∑ j₂ : Fin k,
      star ⟪tensorBasis n k (i₁, j₁), ψ⟫_ℂ * ⟪tensorBasis n k (i₂, j₂), ψ⟫_ℂ *
        ⟪tensorBasis n k (i₁, j₁), T (tensorBasis n k (i₂, j₂))⟫_ℂ := by
  have hL : ⟪ψ, T ψ⟫_ℂ = ∑ p : Fin n × Fin k, ∑ q : Fin n × Fin k,
      star ⟪tensorBasis n k p, ψ⟫_ℂ * ⟪tensorBasis n k q, ψ⟫_ℂ *
        ⟪tensorBasis n k p, T (tensorBasis n k q)⟫_ℂ := by
    conv_lhs => rw [← (tensorBasis n k).sum_repr' ψ, map_sum, sum_inner]
    simp_rw [map_smul, inner_smul_left, inner_sum, inner_smul_right, starRingEnd_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [hL, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem inner_partialTransposeRight_ketBra {n k : ℕ} (v ψ : Cn n ⊗[ℂ] Ck k) :
    let w : Fin n → Fin n → ℂ := fun i₁ i₂ ↦
      ∑ j : Fin k, ⟪tensorBasis n k (i₁, j), ψ⟫_ℂ * ⟪tensorBasis n k (i₂, j), v⟫_ℂ
    ⟪ψ, partialTransposeRight n k (ketBra v v) ψ⟫_ℂ =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₂ i₁ := by
  intro w; rw [inner_tensorBasis_expand]
  have hentry (i₁ i₂ : Fin n) (j₁ j₂ : Fin k) :
      ⟪tensorBasis n k (i₁, j₁), partialTransposeRight n k (ketBra v v)
          (tensorBasis n k (i₂, j₂))⟫_ℂ =
        star ⟪tensorBasis n k (i₂, j₁), v⟫_ℂ * ⟪tensorBasis n k (i₁, j₂), v⟫_ℂ := by
    rw [inner_tensorBasis_partialTransposeRight, ketBra_apply, inner_smul_right,
      ← inner_conj_symm v (tensorBasis n k (i₂, j₁))]; rfl
  simp_rw [hentry]
  have hrhs (i₁ i₂ : Fin n) :
      star (w i₁ i₂) * w i₂ i₁ = ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        star ⟪tensorBasis n k (i₁, j₁), ψ⟫_ℂ * ⟪tensorBasis n k (i₂, j₂), ψ⟫_ℂ *
          (star ⟪tensorBasis n k (i₂, j₁), v⟫_ℂ * ⟪tensorBasis n k (i₁, j₂), v⟫_ℂ) := by
    simp only [w, star_sum, star_mul]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  simp_rw [hrhs]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem inner_one_mapL_opTranspose_partialTraceLeft_ketBra {n k : ℕ}
    (v ψ : Cn n ⊗[ℂ] Ck k) :
    let w : Fin n → Fin n → ℂ := fun i₁ i₂ ↦
      ∑ j : Fin k, ⟪tensorBasis n k (i₁, j), ψ⟫_ℂ * ⟪tensorBasis n k (i₂, j), v⟫_ℂ
    ⟪ψ, TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n)
        (opTranspose k (partialTraceLeft n k (ketBra v v))) ψ⟫_ℂ =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₁ i₂ := by
  intro w; rw [inner_tensorBasis_expand]
  have hentry (i₁ i₂ : Fin n) (j₁ j₂ : Fin k) :
      ⟪tensorBasis n k (i₁, j₁), TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n)
          (opTranspose k (partialTraceLeft n k (ketBra v v))) (tensorBasis n k (i₂, j₂))⟫_ℂ =
        (if i₁ = i₂ then (1 : ℂ) else 0) *
          ∑ i : Fin n, star ⟪tensorBasis n k (i, j₁), v⟫_ℂ * ⟪tensorBasis n k (i, j₂), v⟫_ℂ := by
    rw [tensorBasis_apply, tensorBasis_apply, TensorProduct.mapL_tmul, one_apply_eq_self,
      TensorProduct.inner_tmul, orthonormal_iff_ite.mp (stdCn n).orthonormal i₁ i₂,
      inner_stdCk_opTranspose, inner_stdCk_partialTraceLeft]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ketBra_apply, inner_smul_right, ← inner_conj_symm v (tensorBasis n k (i, j₁))]; rfl
  simp_rw [hentry]
  have hcollapse (i₁ : Fin n) (j₁ : Fin k) :
      (∑ i₂ : Fin n, ∑ j₂ : Fin k, star ⟪tensorBasis n k (i₁, j₁), ψ⟫_ℂ *
          ⟪tensorBasis n k (i₂, j₂), ψ⟫_ℂ * ((if i₁ = i₂ then (1 : ℂ) else 0) *
            ∑ i : Fin n, star ⟪tensorBasis n k (i, j₁), v⟫_ℂ * ⟪tensorBasis n k (i, j₂), v⟫_ℂ)) =
        ∑ j₂ : Fin k, ∑ i : Fin n, star ⟪tensorBasis n k (i₁, j₁), ψ⟫_ℂ *
          ⟪tensorBasis n k (i₁, j₂), ψ⟫_ℂ *
          (star ⟪tensorBasis n k (i, j₁), v⟫_ℂ * ⟪tensorBasis n k (i, j₂), v⟫_ℂ) := by
    rw [Finset.sum_eq_single i₁]
    · simp [Finset.mul_sum]
    · intro i₂ _ hi₂; simp [hi₂.symm]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  simp_rw [hcollapse]
  have hrhs (i₁ i : Fin n) :
      star (w i₁ i) * w i₁ i = ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        star ⟪tensorBasis n k (i₁, j₁), ψ⟫_ℂ * ⟪tensorBasis n k (i₁, j₂), ψ⟫_ℂ *
          (star ⟪tensorBasis n k (i, j₁), v⟫_ℂ * ⟪tensorBasis n k (i, j₂), v⟫_ℂ) := by
    simp only [w, star_sum, star_mul]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  simp_rw [hrhs]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
  exact Finset.sum_comm

private theorem symmetrize_eq_norm_sq {n : ℕ} (s : ℝ) (hs : s * s = 1) (w : Fin n → Fin n → ℂ) :
    (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₁ i₂) +
        (s : ℂ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₂ i₁) =
      (((∑ i₁ : Fin n, ∑ i₂ : Fin n, ‖w i₁ i₂ + (s : ℂ) * w i₂ i₁‖ ^ 2) / 2 : ℝ) : ℂ) := by
  have hs2 : (s : ℂ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hs
  have hconj : star (s : ℂ) = (s : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  have hpt (i₁ i₂ : Fin n) :
      star (w i₁ i₂) * w i₁ i₂ + star (w i₂ i₁) * w i₂ i₁ +
        ((s : ℂ) * (star (w i₁ i₂) * w i₂ i₁) + (s : ℂ) * (star (w i₂ i₁) * w i₁ i₂)) =
      ((‖w i₁ i₂ + (s : ℂ) * w i₂ i₁‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : star (w i₁ i₂) * w i₁ i₂ + star (w i₂ i₁) * w i₂ i₁ +
          ((s : ℂ) * (star (w i₁ i₂) * w i₂ i₁) + (s : ℂ) * (star (w i₂ i₁) * w i₁ i₂)) =
        star (w i₁ i₂ + (s : ℂ) * w i₂ i₁) * (w i₁ i₂ + (s : ℂ) * w i₂ i₁) := by
      rw [star_add, star_mul, hconj, ← one_mul (star (w i₂ i₁) * w i₂ i₁), ← hs2]; ring
    rw [hexp, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hdouble :
      (2 : ℂ) * ((∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₁ i₂) +
          (s : ℂ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₂ i₁)) =
        ((∑ i₁ : Fin n, ∑ i₂ : Fin n, ‖w i₁ i₂ + (s : ℂ) * w i₂ i₁‖ ^ 2 : ℝ) : ℂ) := by
    have hdiag : (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₁ i₂) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₂ i₁) * w i₂ i₁ := Finset.sum_comm
    have hcross : (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₂ i₁) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₂ i₁) * w i₁ i₂ := Finset.sum_comm
    calc (2 : ℂ) * ((∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₁ i₂) +
          (s : ℂ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₂ i₁))
        = ((∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₁ i₂) +
            (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₂ i₁) * w i₂ i₁)) +
          ((s : ℂ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₁ i₂) * w i₂ i₁) +
            (s : ℂ) * (∑ i₁ : Fin n, ∑ i₂ : Fin n, star (w i₂ i₁) * w i₁ i₂)) := by
          rw [← hdiag, ← hcross]; ring
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            (star (w i₁ i₂) * w i₁ i₂ + star (w i₂ i₁) * w i₂ i₁ +
              ((s : ℂ) * (star (w i₁ i₂) * w i₂ i₁) + (s : ℂ) * (star (w i₂ i₁) * w i₁ i₂))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ((∑ i₁ : Fin n, ∑ i₂ : Fin n, ‖w i₁ i₂ + (s : ℂ) * w i₂ i₁‖ ^ 2 : ℝ) : ℂ) := by
          simp_rw [hpt, Complex.ofReal_sum]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← hdouble]; ring

private theorem signed_partialTransposeRight_le_ketBra (n k : ℕ) (s : ℝ) (hs : s * s = 1)
    (v : Cn n ⊗[ℂ] Ck k) :
    0 ≤ TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n)
        (opTranspose k (partialTraceLeft n k (ketBra v v))) +
      s • partialTransposeRight n k (ketBra v v) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro ψ
  let w : Fin n → Fin n → ℂ := fun i₁ i₂ ↦
    ∑ j : Fin k, ⟪tensorBasis n k (i₁, j), ψ⟫_ℂ * ⟪tensorBasis n k (i₂, j), v⟫_ℂ
  let r : ℝ := (∑ i₁ : Fin n, ∑ i₂ : Fin n, ‖w i₁ i₂ + (s : ℂ) * w i₂ i₁‖ ^ 2) / 2
  have hr : 0 ≤ r := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  let A := TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n)
    (opTranspose k (partialTraceLeft n k (ketBra v v))) + s • partialTransposeRight n k (ketBra v v)
  have hsum : ⟪ψ, A ψ⟫_ℂ = (r : ℂ) := by
    simp only [A, add_apply, smul_apply, inner_add_right, ← Complex.coe_smul, inner_smul_right]
    rw [inner_one_mapL_opTranspose_partialTraceLeft_ketBra, inner_partialTransposeRight_ketBra]
    exact symmetrize_eq_norm_sq s hs w
  rw [← inner_conj_symm (A ψ) ψ, hsum, Complex.conj_ofReal]; exact ⟨by simp, by simpa using hr⟩

/-- **Repaired D. Choi inequality (lower bound)**: for every positive operator
$X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
$-\bigl(\mathds{1}_n \otimes \mathsf{T}_k((\mathrm{Tr}_n \otimes \mathrm{id}_k)(X))\bigr) \le
(\mathrm{id}_n \otimes \mathsf{T}_k)(X)$. -/
theorem neg_one_mapL_opTranspose_partialTraceLeft_le_partialTransposeRight (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    -(TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (opTranspose k (partialTraceLeft n k X))) ≤
      partialTransposeRight n k X := by
  obtain ⟨M, u, rfl⟩ := exists_eq_sum_ketBra_of_nonneg hX
  rw [partialTraceLeft_sum, map_sum, map_sum, mapL_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h := signed_partialTransposeRight_le_ketBra n k 1 (by norm_num) (u m)
  rw [one_smul] at h; exact le_of_sub_nonneg (by simpa [sub_neg_eq_add, add_comm] using h)

/-- **Repaired D. Choi inequality (upper bound, `main.tex:242` repaired)**: for every positive
operator $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
$(\mathrm{id}_n \otimes \mathsf{T}_k)(X) \le
\mathds{1}_n \otimes \mathsf{T}_k((\mathrm{Tr}_n \otimes \mathrm{id}_k)(X))$. -/
theorem partialTransposeRight_le_one_mapL_opTranspose_partialTraceLeft (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    partialTransposeRight n k X ≤
      TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (opTranspose k (partialTraceLeft n k X)) := by
  obtain ⟨M, u, rfl⟩ := exists_eq_sum_ketBra_of_nonneg hX
  rw [partialTraceLeft_sum, map_sum, map_sum, mapL_sum_right]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h := signed_partialTransposeRight_le_ketBra n k (-1) (by norm_num) (u m)
  rw [neg_smul, one_smul, ← sub_eq_add_neg] at h; exact sub_nonneg.mp h

/-- **Repaired norm consequence (`main.tex:246`)**: for every positive operator
$X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
$\|(\mathrm{id}_n \otimes \mathsf{T}_k)(X)\| \le \|(\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\|$. -/
theorem norm_partialTransposeRight_le_norm_partialTraceLeft (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    ‖partialTransposeRight n k X‖ ≤ ‖partialTraceLeft n k X‖ := by
  let Y := TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (opTranspose k (partialTraceLeft n k X))
  calc ‖partialTransposeRight n k X‖
      ≤ max ‖-Y‖ ‖Y‖ := IsSelfAdjoint.norm_le_max_of_le_of_le
        (neg_one_mapL_opTranspose_partialTraceLeft_le_partialTransposeRight n k hX)
        (partialTransposeRight_le_one_mapL_opTranspose_partialTraceLeft n k hX)
        (isSelfAdjoint_partialTransposeRight_of_nonneg n k hX)
    _ = ‖Y‖ := by rw [norm_neg, max_self]
    _ ≤ 1 * ‖opTranspose k (partialTraceLeft n k X)‖ :=
        (TensorProduct.norm_mapL_le _ _).trans
          (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _))
    _ = ‖partialTraceLeft n k X‖ := by rw [one_mul, norm_opTranspose]

private theorem not_partialTransposeRight_le_one_mapL_partialTraceLeft_of_dim (n k : ℕ)
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    let e₀n := stdCn n ⟨0, hn⟩
    let u : Ck k := stdCk k ⟨0, by omega⟩ + Complex.I • stdCk k ⟨1, hk⟩
    let X₀ : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k) := ketBra (e₀n ⊗ₜ[ℂ] u) (e₀n ⊗ₜ[ℂ] u)
    0 ≤ X₀ ∧ ¬ (partialTransposeRight n k X₀ ≤
      TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (partialTraceLeft n k X₀)) := by
  intro e₀n u X₀; refine ⟨ketBra_self_nonneg _, fun hle ↦ ?_⟩
  let j₀ : Fin k := ⟨0, by omega⟩; let j₁ : Fin k := ⟨1, hk⟩
  have hjne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let u' : Ck k := stdCk k j₀ - Complex.I • stdCk k j₁; let w : Cn n ⊗[ℂ] Ck k := e₀n ⊗ₜ[ℂ] u'
  have hquad : 0 ≤ (⟪w, (TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (partialTraceLeft n k X₀) -
      partialTransposeRight n k X₀) w⟫_ℂ).re := by
    rw [ContinuousLinearMap.le_def] at hle; exact hle.re_inner_nonneg_right w
  have hee : ⟪e₀n, e₀n⟫_ℂ = 1 := by
    rw [orthonormal_iff_ite.mp (stdCn n).orthonormal ⟨0, hn⟩ ⟨0, hn⟩]; simp
  have hstd (a b : Fin k) : ⟪stdCk k a, stdCk k b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (stdCk k).orthonormal a b
  have huu' : ⟪u, u'⟫_ℂ = 0 := by
    change ⟪stdCk k j₀ + Complex.I • stdCk k j₁, stdCk k j₀ - Complex.I • stdCk k j₁⟫_ℂ = 0
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, hstd, hjne, hjne.symm, ite_true, ite_false]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hu'u' : ⟪u', u'⟫_ℂ = 2 := by
    simp only [u', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, hstd, hjne, hjne.symm, ite_true, ite_false]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hB : ⟪w, TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (partialTraceLeft n k X₀) w⟫_ℂ = 0 := by
    rw [show partialTraceLeft n k X₀ = ketBra u u by
      simp only [X₀, partialTraceLeft_ketBra_tmul, hee, one_smul]]
    simp only [w, TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul,
      hee, one_mul, ketBra_apply, inner_smul_right, huu', zero_mul]
  have hA : ⟪w, partialTransposeRight n k X₀ w⟫_ℂ = 4 := by
    have hopT : opTranspose k (ketBra u u) = ketBra u' u' := by
      rw [opTranspose_ketBra]; congr 1 <;>
      · ext a; change star (u a) = u' a
        have hreal (j : Fin k) : star (stdCk k j a) = stdCk k j a := by
          rw [stdCk_eq_single]; simp [EuclideanSpace.single, PiLp.single_apply, apply_ite]
        simp only [u, u', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [star_add, star_mul, hreal j₀, hreal j₁, Complex.star_def, Complex.conj_I]; ring
    rw [show X₀ = TensorProduct.mapL (ketBra e₀n e₀n) (ketBra u u) from (mapL_ketBra _ _ _ _).symm,
      partialTransposeRight_mapL, hopT]
    simp only [w, TensorProduct.mapL_tmul, TensorProduct.inner_tmul, ketBra_apply,
      inner_smul_right, hee, hu'u']; norm_num
  have hdiff : (⟪w, (TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (partialTraceLeft n k X₀) -
      partialTransposeRight n k X₀) w⟫_ℂ).re = -4 := by
    simp only [sub_apply, inner_sub_right, hB, hA, zero_sub, Complex.neg_re, Complex.re_ofNat]
  linarith

/-- Concrete counterexample on $\mathbb{C}^2 \otimes \mathbb{C}^2$ refuting the literal
untransposed inequality printed at `main.tex:242`. -/
theorem not_partialTransposeRight_le_one_mapL_partialTraceLeft_fin_two :
    let X₀ : (Cn 2 ⊗[ℂ] Ck 2) →L[ℂ] (Cn 2 ⊗[ℂ] Ck 2) :=
      ketBra (stdCn 2 0 ⊗ₜ[ℂ] (stdCk 2 0 + Complex.I • stdCk 2 1))
        (stdCn 2 0 ⊗ₜ[ℂ] (stdCk 2 0 + Complex.I • stdCk 2 1))
    0 ≤ X₀ ∧ ¬ (partialTransposeRight 2 2 X₀ ≤
      TensorProduct.mapL (1 : Cn 2 →L[ℂ] Cn 2) (partialTraceLeft 2 2 X₀)) :=
  not_partialTransposeRight_le_one_mapL_partialTraceLeft_of_dim 2 2 (by omega) (by omega)

/-- For all dimensions $n \ge 1$ and $k \ge 2$, there exists a positive operator $X \ge 0$
violating the literal untransposed inequality printed at `main.tex:242`. -/
theorem exists_nonneg_not_partialTransposeRight_le_one_mapL_partialTraceLeft
    (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∃ X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k),
      0 ≤ X ∧ ¬ (partialTransposeRight n k X ≤
        TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (partialTraceLeft n k X)) :=
  ⟨_, not_partialTransposeRight_le_one_mapL_partialTraceLeft_of_dim n k hn hk⟩

end ChoiInequality

/-! ### Lemma 2.3 (`lem:cbnormk`, `main.tex:235-237`) -/

section Lemma23

/-- **Lemma 2.3 (`lem:cbnormk`, `main.tex:235-237`)**: for every positive operator
$X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
$\|X\| \le k \|(\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\|$. -/
theorem norm_le_card_mul_norm_partialTraceLeft (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    ‖X‖ ≤ (k : ℝ) * ‖partialTraceLeft n k X‖ := by
  calc ‖X‖
      = ‖partialTransposeRight n k (partialTransposeRight n k X)‖ := by
        rw [partialTransposeRight_involutive]
    _ ≤ (k : ℝ) * ‖partialTransposeRight n k X‖ :=
        norm_partialTransposeRight_le n k (partialTransposeRight n k X)
    _ ≤ (k : ℝ) * ‖partialTraceLeft n k X‖ := by
        gcongr; exact norm_partialTransposeRight_le_norm_partialTraceLeft n k hX

end Lemma23

/-! ### Complementary right-trace bound (`main.tex:270`) -/

section RightPartialTraceBound

private theorem le_card_smul_partialTraceRight_mapL_one_ketBra (n k : ℕ) (v : Cn n ⊗[ℂ] Ck k) :
    ketBra v v ≤
      (k : ℝ) • TensorProduct.mapL (partialTraceRight n k (ketBra v v)) (1 : Ck k →L[ℂ] Ck k) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]; intro ψ
  let u : Fin k → Cn n := fun a ↦ krausProjRight n k a v
  let w : Fin k → Cn n := fun a ↦ krausProjRight n k a ψ
  have hproj (z : Cn n ⊗[ℂ] Ck k) :
      (∑ a : Fin k, (krausProjRight n k a).adjoint ∘L krausProjRight n k a) z = z := by
    rw [sum_adjoint_comp_krausProjRight]; rfl
  have hpt : partialTraceRight n k (ketBra v v) = ∑ a : Fin k, ketBra (u a) (u a) := by
    rw [partialTraceRight_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← ContinuousLinearMap.comp_assoc, comp_ketBra, ketBra_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hinner_vψ : ⟪v, ψ⟫_ℂ = ∑ a : Fin k, ⟪u a, w a⟫_ℂ := by
    conv_lhs => rw [← hproj ψ]; rw [sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun a _ ↦ ContinuousLinearMap.adjoint_inner_right _ _ _
  have hA : ⟪ψ, ketBra v v ψ⟫_ℂ = ((‖⟪v, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [ketBra_apply, inner_smul_right, norm_inner_symm v ψ, ← inner_conj_symm v ψ, mul_comm,
      Complex.mul_conj', Complex.ofReal_pow]
  have hB :
      ⟪ψ, TensorProduct.mapL (partialTraceRight n k (ketBra v v)) (1 : Ck k →L[ℂ] Ck k) ψ⟫_ℂ =
        ((∑ b : Fin k, ∑ a : Fin k, ‖⟪u a, w b⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← hproj (TensorProduct.mapL (partialTraceRight n k (ketBra v v)) 1 ψ)]
    rw [sum_apply, inner_sum]
    have hterm (b : Fin k) :
        ⟪ψ, ((krausProjRight n k b).adjoint ∘L krausProjRight n k b)
          (TensorProduct.mapL (partialTraceRight n k (ketBra v v)) (1 : Ck k →L[ℂ] Ck k) ψ)⟫_ℂ =
          ((∑ a : Fin k, ‖⟪u a, w b⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, krausProjRight_comp_mapL_one,
        ContinuousLinearMap.comp_apply, hpt, sum_apply, inner_sum]
      have hsq (a : Fin k) :
          ⟪krausProjRight n k b ψ, ketBra (u a) (u a) (krausProjRight n k b ψ)⟫_ℂ =
            ((‖⟪u a, w b⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪w b, ketBra (u a) (u a) (w b)⟫_ℂ = _
        rw [ketBra_apply, inner_smul_right, norm_inner_symm (u a) (w b),
          ← inner_conj_symm (u a) (w b), mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hsq, Complex.ofReal_sum]
    simp_rw [hterm, Complex.ofReal_sum]
  have hcs : ‖⟪v, ψ⟫_ℂ‖ ^ 2 ≤ (k : ℝ) * ∑ b : Fin k, ∑ a : Fin k, ‖⟪u a, w b⟫_ℂ‖ ^ 2 := by
    calc ‖⟪v, ψ⟫_ℂ‖ ^ 2 = ‖∑ a : Fin k, ⟪u a, w a⟫_ℂ‖ ^ 2 := by rw [hinner_vψ]
      _ ≤ (∑ a : Fin k, ‖⟪u a, w a⟫_ℂ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (k : ℝ) * ∑ a : Fin k, ‖⟪u a, w a⟫_ℂ‖ ^ 2 := by
          simpa using (sq_sum_le_card_mul_sum_sq : (∑ a : Fin k, ‖⟪u a, w a⟫_ℂ‖) ^ 2 ≤
            (Finset.univ : Finset (Fin k)).card * ∑ a : Fin k, ‖⟪u a, w a⟫_ℂ‖ ^ 2)
      _ ≤ (k : ℝ) * ∑ a : Fin k, ∑ b : Fin k, ‖⟪u a, w b⟫_ℂ‖ ^ 2 := by
          gcongr with a
          exact Finset.single_le_sum (f := fun b : Fin k ↦ ‖⟪u a, w b⟫_ℂ‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
      _ = (k : ℝ) * ∑ b : Fin k, ∑ a : Fin k, ‖⟪u a, w b⟫_ℂ‖ ^ 2 := by rw [Finset.sum_comm]
  let r : ℝ := (k : ℝ) * (∑ b : Fin k, ∑ a : Fin k, ‖⟪u a, w b⟫_ℂ‖ ^ 2) - ‖⟪v, ψ⟫_ℂ‖ ^ 2
  have hr : 0 ≤ r := sub_nonneg.mpr hcs
  let B := (k : ℝ) • TensorProduct.mapL (partialTraceRight n k (ketBra v v))
    (1 : Ck k →L[ℂ] Ck k) - ketBra v v
  have hsub : ⟪ψ, B ψ⟫_ℂ = (r : ℂ) := by
    simp only [B, sub_apply, smul_apply, inner_sub_right, ← Complex.coe_smul, inner_smul_right,
      hA, hB]; push_cast [r]; rfl
  rw [← inner_conj_symm (B ψ) ψ, hsub, Complex.conj_ofReal]; exact ⟨by simp, by simpa using hr⟩

/-- Complementary right-trace operator inequality used in Theorem 2.4 (`main.tex:270`):
for every positive operator $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
$X \le k \bigl((\mathrm{id}_n \otimes \mathrm{Tr}_k)(X) \otimes \mathds{1}_k\bigr)$. -/
theorem le_card_smul_partialTraceRight_mapL_one (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    X ≤ (k : ℝ) • TensorProduct.mapL (partialTraceRight n k X) (1 : Ck k →L[ℂ] Ck k) := by
  obtain ⟨M, u, rfl⟩ := exists_eq_sum_ketBra_of_nonneg hX
  rw [partialTraceRight_sum, mapL_sum_left, Finset.smul_sum]
  exact Finset.sum_le_sum fun m _ ↦ le_card_smul_partialTraceRight_mapL_one_ketBra n k (u m)

/-- Complementary right-trace norm bound used in Theorem 2.4 (`main.tex:270`): for every
positive operator $X \in B(\mathbb{C}^n \otimes \mathbb{C}^k)$,
$\|X\| \le k \|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\|$. -/
theorem norm_le_card_mul_norm_partialTraceRight (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    ‖X‖ ≤ (k : ℝ) * ‖partialTraceRight n k X‖ := by
  calc ‖X‖
      ≤ ‖(k : ℝ) • TensorProduct.mapL (partialTraceRight n k X) (1 : Ck k →L[ℂ] Ck k)‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg
          (le_card_smul_partialTraceRight_mapL_one n k hX) hX
    _ = (k : ℝ) * ‖TensorProduct.mapL (partialTraceRight n k X) (1 : Ck k →L[ℂ] Ck k)‖ := by
        rw [norm_smul, Real.norm_natCast]
    _ ≤ (k : ℝ) * (‖partialTraceRight n k X‖ * ‖(1 : Ck k →L[ℂ] Ck k)‖) := by
        gcongr; exact TensorProduct.norm_mapL_le _ _
    _ ≤ (k : ℝ) * (‖partialTraceRight n k X‖ * 1) := by
        gcongr; exact ContinuousLinearMap.norm_id_le
    _ = (k : ℝ) * ‖partialTraceRight n k X‖ := by rw [mul_one]

/-- Quantitative separation witness for `main.tex:270`: for $n \ge 2$ and $k \ge 1$, taking
$X = \mathds{1}_n \otimes |e_0^k\rangle\langle e_0^k| \ge 0$ yields
$\|(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)\| = 1$ and
$1 < n = \|(\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)\|$,
showing why Lemma 2.3 applied to the swapped tensor factor produces $n$ rather than $k$. -/
theorem exists_nonneg_norm_partialTraceRight_lt_partialTraceLeft
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∃ X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k),
      0 ≤ X ∧ ‖partialTraceRight n k X‖ = 1 ∧ ‖partialTraceLeft n k X‖ = (n : ℝ) ∧
        ‖partialTraceRight n k X‖ < ‖partialTraceLeft n k X‖ := by
  let j₀ : Fin k := ⟨0, hk⟩
  let P : Ck k →L[ℂ] Ck k := ketBra (stdCk k j₀) (stdCk k j₀)
  let X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k) :=
    TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) P
  have hX_pos : 0 ≤ X := by
    have h1 : (1 : Cn n →L[ℂ] Cn n) = ∑ i : Fin n, ketBra (stdCn n i) (stdCn n i) :=
      (sum_ketBra_orthonormalBasis (stdCn n)).symm
    change 0 ≤ TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) P
    rw [h1, mapL_sum_left]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mapL_ketBra]
    exact ketBra_self_nonneg _
  have hR_eq : partialTraceRight n k X = (1 : Cn n →L[ℂ] Cn n) := by
    change partialTraceRight n k (TensorProduct.mapL 1 P) = 1
    rw [partialTraceRight_mapL]
    have htr : opTrace P = 1 := by
      simp only [P, opTrace_ketBra, orthonormal_iff_ite.mp (stdCk k).orthonormal, ite_true]
    rw [htr, one_smul]
  have hR_norm : ‖partialTraceRight n k X‖ = 1 := by
    rw [hR_eq]
    refine le_antisymm ContinuousLinearMap.norm_id_le ?_
    have h1 := (1 : Cn n →L[ℂ] Cn n).le_opNorm (stdCn n ⟨0, by omega⟩)
    simpa [(stdCn n).norm_eq_one ⟨0, by omega⟩] using h1
  have hL_eq : partialTraceLeft n k X = (n : ℂ) • P := by
    change partialTraceLeft n k (TensorProduct.mapL 1 P) = (n : ℂ) • P
    rw [partialTraceLeft_mapL, opTrace_one, finrank_euclideanSpace_fin]
  have hL_norm : ‖partialTraceLeft n k X‖ = (n : ℝ) := by
    rw [hL_eq, norm_smul, Complex.norm_natCast]
    simp only [P, norm_ketBra, (stdCk k).norm_eq_one j₀, mul_one]
  refine ⟨X, hX_pos, hR_norm, hL_norm, ?_⟩
  rw [hR_norm, hL_norm]
  exact_mod_cast (by omega : 1 < n)

end RightPartialTraceBound

end Papers.arxiv_2408_16858
