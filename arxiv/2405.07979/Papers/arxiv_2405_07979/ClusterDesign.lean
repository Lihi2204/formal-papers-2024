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

public import Papers.arxiv_2405_07979.ClusterDefs
import Mathlib.Data.Fintype.BigOperators

/-!
# Cluster Design Matrix Factorization and Moore–Penrose Pseudoinverse Reduction

Cluster transformation identities, design matrix block factorizations, combinatorial block-height
formula, Moore–Penrose pseudoinverse normalization, cluster-reduced estimator identities, and the
singular `CRD(1)` counterexample (`3_estimator.tex`, `a1_proof_details.tex` in
`arXiv:2405.07979v1`).

## Main declarations

* `Papers.arxiv_2405_07979.clusterTreat`, `unitToCluster`, `clusterTransformMatrixGt`,
  `clusterTransformMatrixGtLow`, `clusterCrossDesignMatrix`, `blockHeightInvDiag`
* `Papers.arxiv_2405_07979.zTilde_clusterToUnit_eq_mulVec`, `blockHeight_eq_sum_prod_choose`,
  `transpose_mul_clusterTransformMatrix`, `designMatrix_map_clusterToUnit`,
  `crossDesignMatrix_map_clusterToUnit`
* `Papers.arxiv_2405_07979.pinv_designMatrix_map_clusterToUnit_eq_iff_commute`,
  `pinv_designMatrix_map_clusterToUnit_of_commute`,
  `pinv_designMatrix_map_clusterToUnit_of_isUnit`, `tteHat_map_clusterToUnit_of_isUnit`,
  `gammaParam_map_clusterToUnit_of_isUnit`, `not_pinv_designMatrix_crd_counterexample`

## Source correspondence

* `3_estimator.tex` (`arXiv:2405.07979v1`): `lem:gcr_pi_design`,
  `eq:inverse_design_GCR`, `lem:pi_gcr_est_form`.
* `a1_proof_details.tex` (`arXiv:2405.07979v1`): cross-order
  cluster transformation decomposition.

## Formalization Notes

* For general cluster designs (`lem:gcr_pi_design`, `eq:inverse_design_GCR`),
  `E[z̃_i z̃_iᵀ]† = D_i M⁻¹ W† M⁻¹ D_iᵀ` holds iff `W * W†` commutes with `D_iᵀ D_i` (automatic
  when `W` is invertible, e.g. `GCR(C, p)` for `0 < p < 1`, or for equal block heights); see
  `not_pinv_designMatrix_crd_counterexample` and `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2405_07979
open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory
section ClusterTransformations
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real `{0, 1}` treatment value assigned to `K : Finset V` by `w : C.parts → Bool`. -/
def clusterTreat (C : Finpartition (Finset.univ : Finset V)) (w : C.parts → Bool)
    (K : Finset V) : ℝ :=
  if hK : K ∈ C.parts then treatInd (w ⟨K, hK⟩) else 0
lemma clusterTreat_def (C : Finpartition (Finset.univ : Finset V)) (w : C.parts → Bool) (K) :
    clusterTreat C w K = if hK : K ∈ C.parts then treatInd (w ⟨K, hK⟩) else 0 := by rfl
@[simp] theorem clusterTreat_coe (C : Finpartition (Finset.univ : Finset V)) (w : C.parts → Bool)
    (K : C.parts) : clusterTreat C w K.1 = treatInd (w K) := by simp [clusterTreat, K.2]
theorem clusterTreat_of_mem {C : Finpartition (Finset.univ : Finset V)} (w : C.parts → Bool)
    {K : Finset V} (hK : K ∈ C.parts) : clusterTreat C w K = treatInd (w ⟨K, hK⟩) := by
  simp [clusterTreat, hK]
@[simp] theorem clusterTreat_mul_self (C : Finpartition (Finset.univ : Finset V))
    (w : C.parts → Bool) (K) : clusterTreat C w K * clusterTreat C w K = clusterTreat C w K := by
  by_cases hK : K ∈ C.parts <;> simp [clusterTreat, hK]
/-- Computable left inverse of `clusterToUnit C` via unanimity across cluster members. -/
def unitToCluster (C : Finpartition (Finset.univ : Finset V)) (z : V → Bool) : C.parts → Bool :=
  fun K ↦ decide (∀ j ∈ K.1, z j = true)
lemma unitToCluster_def (C : Finpartition (Finset.univ : Finset V)) (z : V → Bool) :
    unitToCluster C z = fun K ↦ decide (∀ j ∈ K.1, z j = true) := by rfl
@[simp] theorem unitToCluster_apply (C : Finpartition (Finset.univ : Finset V)) (z : V → Bool)
    (K : C.parts) : unitToCluster C z K = decide (∀ j ∈ K.1, z j = true) := by rfl
@[simp] theorem unitToCluster_clusterToUnit (C : Finpartition (Finset.univ : Finset V))
    (w : C.parts → Bool) : unitToCluster C (clusterToUnit C w) = w := by
  ext ⟨K, hK⟩; obtain ⟨j₀, hj₀⟩ := C.nonempty_of_mem_parts hK
  have hc : ∀ j ∈ K, clusterToUnit C w j = w ⟨K, hK⟩ := fun j hj ↦ by
    rw [clusterToUnit_apply]; exact congrArg w (Subtype.ext (C.part_eq_of_mem hK hj))
  cases hw : w ⟨K, hK⟩
  · simp only [unitToCluster_apply, decide_eq_false_iff_not, not_forall]
    exact ⟨j₀, hj₀, by rw [hc j₀ hj₀, hw]; decide⟩
  · simp only [unitToCluster_apply, decide_eq_true_eq]; intro j hj; rw [hc j hj, hw]
theorem clusterToUnit_injective (C : Finpartition (Finset.univ : Finset V)) :
    Function.Injective (clusterToUnit C) :=
  Function.LeftInverse.injective (unitToCluster_clusterToUnit C)
theorem wTilde_eq_prod_clusterTreat (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) (w : C.parts → Bool)
    (U : clusterSubsets G C β i) : wTilde G C β i w U = ∏ K ∈ U.1, clusterTreat C w K := by
  rw [wTilde_apply, ← Finset.prod_attach U.1]
  exact Finset.prod_congr rfl fun K _ ↦ (clusterTreat_of_mem w _).symm
theorem wTildeGt_eq_prod_clusterTreat (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) (w : C.parts → Bool)
    (U : clusterSubsetsGt G C β βStar i) :
    wTildeGt G C β βStar i w U = ∏ K ∈ U.1, clusterTreat C w K := by
  rw [wTildeGt_apply, ← Finset.prod_attach U.1]
  exact Finset.prod_congr rfl fun K _ ↦ (clusterTreat_of_mem w _).symm
private lemma prod_treatInd_clusterToUnit_eq (C : Finpartition (Finset.univ : Finset V))
    (w : C.parts → Bool) (S : Finset V) :
    (∏ j ∈ S, treatInd (clusterToUnit C w j)) = ∏ K ∈ clusterImage C S, clusterTreat C w K := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, ih, clusterImage_def C (insert j S), Finset.image_insert,
      ← clusterImage_def, clusterToUnit_apply,
      ← clusterTreat_of_mem w (C.part_mem.mpr (Finset.mem_univ j))]
    by_cases hmem : C.part j ∈ clusterImage C S
    · rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase _ _ hmem, ← mul_assoc,
        clusterTreat_mul_self]
    · rw [Finset.prod_insert hmem]
theorem prod_clusterTreat_mul_prod_clusterTreat (C : Finpartition (Finset.univ : Finset V))
    (w : C.parts → Bool) (A B : Finset (Finset V)) :
    (∏ K ∈ A, clusterTreat C w K) * (∏ K ∈ B, clusterTreat C w K) =
      ∏ K ∈ A ∪ B, clusterTreat C w K := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert K A hKA ih =>
    rw [Finset.prod_insert hKA, Finset.insert_union]
    by_cases hKB : K ∈ B
    · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ hKB), mul_assoc, ← ih,
        ← Finset.mul_prod_erase B _ hKB]
      have h1 : clusterTreat C w K * ((∏ X ∈ A, clusterTreat C w X) *
          (clusterTreat C w K * ∏ X ∈ B.erase K, clusterTreat C w X)) =
          (clusterTreat C w K * clusterTreat C w K) * (∏ X ∈ A, clusterTreat C w X) *
          ∏ X ∈ B.erase K, clusterTreat C w X := by ring
      rw [h1, clusterTreat_mul_self]; ring
    · rw [Finset.prod_insert (by simp [hKA, hKB]), ← ih, mul_assoc]
/-- Higher-order cluster transformation matrix `D_i^{>β}`. -/
def clusterTransformMatrixGt (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition Finset.univ)
    (β βStar : ℕ) (i : V) :
    Matrix (nbhdSubsetsGt G β βStar i) (clusterSubsetsGt G C β βStar i) ℝ :=
  Matrix.of fun S U ↦ if clusterImage C S.1 = U.1 then 1 else 0
lemma clusterTransformMatrixGt_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) :
    clusterTransformMatrixGt G C β βStar i =
      Matrix.of fun S U ↦ if clusterImage C S.1 = U.1 then 1 else 0 := by rfl
@[simp] theorem clusterTransformMatrixGt_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) (S : nbhdSubsetsGt G β βStar i)
    (U : clusterSubsetsGt G C β βStar i) :
    clusterTransformMatrixGt G C β βStar i S U =
      if clusterImage C S.1 = U.1 then 1 else 0 := by rfl
/-- Off-diagonal cluster transformation block for `S ∈ S_i^{β*} \ S_i^β` with `C(S) ∈ C_i^β`. -/
def clusterTransformMatrixGtLow (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) :
    Matrix (nbhdSubsetsGt G β βStar i) (clusterSubsets G C β i) ℝ :=
  Matrix.of fun S U ↦ if clusterImage C S.1 = U.1 then 1 else 0
lemma clusterTransformMatrixGtLow_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) :
    clusterTransformMatrixGtLow G C β βStar i =
      Matrix.of fun S U ↦ if clusterImage C S.1 = U.1 then 1 else 0 := by rfl
@[simp] theorem clusterTransformMatrixGtLow_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) (S : nbhdSubsetsGt G β βStar i)
    (U : clusterSubsets G C β i) :
    clusterTransformMatrixGtLow G C β βStar i S U =
      if clusterImage C S.1 = U.1 then 1 else 0 := by rfl
/-- Cross-order cluster design moment matrix `E_ν[w̃_i^{>β} (w̃_i^β)ᵀ]`. -/
noncomputable def clusterCrossDesignMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (ν : Measure (C.parts → Bool)) (β βStar : ℕ) (i : V) :
    Matrix (clusterSubsetsGt G C β βStar i) (clusterSubsets G C β i) ℝ :=
  Matrix.of fun U W ↦ ∫ w, wTildeGt G C β βStar i w U * wTilde G C β i w W ∂ν
lemma clusterCrossDesignMatrix_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (ν : Measure (C.parts → Bool)) (β βStar : ℕ) (i : V) :
    clusterCrossDesignMatrix G C ν β βStar i =
      Matrix.of fun U W ↦ ∫ w, wTildeGt G C β βStar i w U * wTilde G C β i w W ∂ν := by rfl
@[simp] theorem clusterCrossDesignMatrix_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (ν : Measure (C.parts → Bool)) (β βStar : ℕ) (i : V)
    (U : clusterSubsetsGt G C β βStar i) (W : clusterSubsets G C β i) :
    clusterCrossDesignMatrix G C ν β βStar i U W =
      ∫ w, wTildeGt G C β βStar i w U * wTilde G C β i w W ∂ν := by rfl
private lemma clusterTransformMatrix_mulVec_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) (v : clusterSubsets G C β i → ℝ)
    (S : nbhdSubsets G β i) :
    (clusterTransformMatrix G C β i *ᵥ v) S =
      v ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩ := by
  simp only [mulVec, dotProduct, clusterTransformMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
    (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
/-- Cluster-to-unit monomial transformation `z̃_i^β(clusterToUnit C w) = D_i^β *ᵥ w̃_i^β(w)`. -/
theorem zTilde_clusterToUnit_eq_mulVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) (w : C.parts → Bool) :
    zTilde G β i (clusterToUnit C w) = clusterTransformMatrix G C β i *ᵥ wTilde G C β i w := by
  ext S; rw [clusterTransformMatrix_mulVec_apply, zTilde_apply, wTilde_eq_prod_clusterTreat,
    prod_treatInd_clusterToUnit_eq]
private lemma clusterImage_subset_clusterNbhd {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {i : V} {S : Finset V} (hSN : S ⊆ inNbhd G i) :
    clusterImage C S ⊆ clusterNbhd G C i := by
  rw [clusterImage_def, clusterNbhd_def, clusterImage_def]; exact Finset.image_subset_image hSN
/-- Higher-order cluster-to-unit monomial split into `|C(S)| ≤ β` and `|C(S)| > β` parts. -/
theorem zTildeGt_clusterToUnit_eq_mulVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β βStar : ℕ) (i : V) (w : C.parts → Bool) :
    zTildeGt G β βStar i (clusterToUnit C w) =
      clusterTransformMatrixGtLow G C β βStar i *ᵥ wTilde G C β i w +
        clusterTransformMatrixGt G C β βStar i *ᵥ wTildeGt G C β βStar i w := by
  ext S; obtain ⟨hSN, _, hSle⟩ := mem_nbhdSubsetsGt_iff.mp S.2
  have hUsub := clusterImage_subset_clusterNbhd (C := C) hSN
  have hUle : #(clusterImage C S.1) ≤ βStar := (card_clusterImage_le C S.1).trans hSle
  simp only [Pi.add_apply, mulVec, dotProduct, clusterTransformMatrixGtLow_apply,
    clusterTransformMatrixGt_apply, zTildeGt_apply, prod_treatInd_clusterToUnit_eq, ite_mul,
    one_mul, zero_mul]
  by_cases hcard : #(clusterImage C S.1) ≤ β
  · have hmem := mem_clusterSubsets_iff.mpr ⟨hUsub, hcard⟩
    rw [Finset.sum_eq_single ⟨clusterImage C S.1, hmem⟩
        (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_zero (fun U _ ↦ by
        have hUgt := (mem_clusterSubsetsGt_iff.mp U.2).2.1
        simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ not_lt_of_ge hcard (h ▸ hUgt)])]
    simp only [↓reduceIte, add_zero, wTilde_eq_prod_clusterTreat]
  · have hmem := mem_clusterSubsetsGt_iff.mpr ⟨hUsub, Nat.lt_of_not_le hcard, hUle⟩
    rw [Finset.sum_eq_zero (fun U _ ↦ by
        have hUle' := (mem_clusterSubsets_iff.mp U.2).2
        simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ hcard (h ▸ hUle')]),
      Finset.sum_eq_single ⟨clusterImage C S.1, hmem⟩
        (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, zero_add, wTildeGt_eq_prod_clusterTreat]
/-- Higher-order aggregated coefficient identity `(D_i^{>β})ᵀ *ᵥ c_i^{>β} = x_i^{>β}`. -/
theorem transpose_clusterTransformMatrixGt_mulVec_cVecGt (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (Y : V → (V → Bool) → ℝ) (β βStar : ℕ) (i : V) :
    (clusterTransformMatrixGt G C β βStar i)ᵀ *ᵥ cVecGt G Y β βStar i =
      xVecGt G C Y β βStar i := by
  ext U; rw [xVecGt_apply, xVec_apply]
  simp only [mulVec, dotProduct, transpose_apply, clusterTransformMatrixGt_apply, cVecGt_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.univ_eq_attach, ← Finset.sum_filter (p := fun S : nbhdSubsetsGt G β βStar i ↦
    clusterImage C S.1 = U.1)]
  have hUgt : β < #U.1 := (mem_clusterSubsetsGt_iff.mp U.2).2.1
  refine Finset.sum_bij (fun S _ ↦ S.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  · intro ⟨S, hS⟩ hmem; rw [Finset.mem_filter] at hmem ⊢
    exact ⟨mem_nbhdSubsets_iff.mpr ⟨(mem_nbhdSubsetsGt_iff.mp hS).1,
      (mem_nbhdSubsetsGt_iff.mp hS).2.2⟩, hmem.2⟩
  · intro S hmem; rw [Finset.mem_filter] at hmem
    obtain ⟨hSN, hSle⟩ := mem_nbhdSubsets_iff.mp hmem.1
    exact ⟨⟨S, mem_nbhdSubsetsGt_iff.mpr ⟨hSN,
        lt_of_lt_of_le (hmem.2 ▸ hUgt) (card_clusterImage_le C S), hSle⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem.2⟩, rfl⟩
/-- Contrast vector identity `θ_i^β = D_i^β *ᵥ ψ_i^β`. -/
theorem thetaVec_eq_mulVec_psiVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    thetaVec G β i = clusterTransformMatrix G C β i *ᵥ psiVec G C β i := by
  ext S; rw [clusterTransformMatrix_mulVec_apply, thetaVec_apply, psiVec_apply]
  simp [clusterImage_eq_empty_iff]
/-- Cluster-level potential outcome inner-product representation `Y_i(z) = (w̃_i^β)ᵀ x_i^β`. -/
theorem outcome_clusterToUnit_eq_dotProduct_xVec {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {Y : V → (V → Bool) → ℝ} {β : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β)
    (i : V) (w : C.parts → Bool) :
    Y i (clusterToUnit C w) = wTilde G C β i w ⬝ᵥ xVec G C Y β i := by
  rw [outcome_eq_dotProduct_zTilde hNI hLow i (clusterToUnit C w), zTilde_clusterToUnit_eq_mulVec,
    xVec_def, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
/-- Column orthogonality `(D_i^β)ᵀ * D_i^β = \mathrm{diag}(M_i^β(U))`. -/
theorem transpose_mul_clusterTransformMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    (clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i =
      Matrix.diagonal fun U ↦ (blockHeight G C β i U.1 : ℝ) := by
  ext U W
  simp only [Matrix.mul_apply, transpose_apply, clusterTransformMatrix_apply,
    Matrix.diagonal_apply]
  by_cases hUW : U = W
  · subst hUW; simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.univ_eq_attach, ← Finset.sum_filter (p := fun S : nbhdSubsets G β i ↦
      clusterImage C S.1 = U.1),
      Finset.sum_congr rfl (fun S hS ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hS).2 h),
      Finset.sum_const, nsmul_eq_mul, mul_one, blockHeight_def]
    congr 1; refine Finset.card_bij (fun S _ ↦ S.1)
      (fun ⟨S, hS⟩ hm ↦ by rw [Finset.mem_filter] at hm ⊢; exact ⟨hS, hm.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun S hm ↦ ?_)
    rw [Finset.mem_filter] at hm
    exact ⟨⟨S, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hm.2⟩, rfl⟩
  · simp only [hUW, ↓reduceIte]; refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hSU : clusterImage C S.1 = U.1
    · simp only [hSU, show U.1 ≠ W.1 from fun h ↦ hUW (Subtype.ext h), ↓reduceIte, mul_zero]
    · simp only [hSU, ↓reduceIte, zero_mul]
theorem isUnit_transpose_mul_clusterTransformMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    IsUnit ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i) := by
  rw [transpose_mul_clusterTransformMatrix, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    IsUnit.prod_univ_iff]
  exact fun U ↦ Ne.isUnit (Nat.cast_ne_zero.mpr (blockHeight_pos U.2).ne')
/-- Combinatorial block-height formula for `U ∈ C_i^β`:
`M_i^β(U) = ∑_{k : U → {1, …, β}, ∑ k ≤ β} ∏_{K ∈ U} |N_i ∩ K|.choose (k K)`. -/
theorem blockHeight_eq_sum_prod_choose (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) {U : Finset (Finset V)}
    (hU : U ∈ clusterSubsets G C β i) : blockHeight G C β i U =
      ∑ k ∈ (Fintype.piFinset fun _ : U ↦ Finset.Icc 1 β).filter (fun k ↦ ∑ K : U, k K ≤ β),
        ∏ K : U, (#(inNbhd G i ∩ K.1)).choose (k K) := by
  have hUp : ∀ K : U, K.1 ∈ C.parts :=
    fun K ↦ subset_parts_of_mem_clusterNbhd ((mem_clusterSubsets_iff.mp hU).1 K.2)
  let fam : Finset (∀ _ : U, Finset V) :=
    (Fintype.piFinset fun K : U ↦ ((inNbhd G i ∩ K.1).powerset).filter Finset.Nonempty).filter
      (fun f ↦ ∑ K : U, #(f K) ≤ β)
  have hcard1 : blockHeight G C β i U = #fam := by
    rw [blockHeight_def]; refine Finset.card_bij (fun S _ K ↦ S ∩ K.1) ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_filter, mem_nbhdSubsets_iff] at hS
      obtain ⟨⟨hSN, hSle⟩, hCS⟩ := hS
      have hdisj : ((Finset.univ : Finset U) : Set U).PairwiseDisjoint (fun K : U ↦ S ∩ K.1) :=
        fun K₁ _ K₂ _ hne ↦ (C.disjoint (hUp K₁) (hUp K₂)
          (Subtype.coe_ne_coe.mpr hne)).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [Finset.mem_filter, Fintype.mem_piFinset]; refine ⟨fun K ↦ ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        obtain ⟨x, hxS, hxK⟩ := mem_clusterImage_iff.mp (hCS ▸ K.2 : K.1 ∈ clusterImage C S)
        exact ⟨Finset.inter_subset_inter hSN subset_rfl,
          x, Finset.mem_inter.mpr ⟨hxS, (C.part_eq_iff_mem (hUp K)).mp hxK⟩⟩
      · exact (Finset.card_biUnion hdisj).symm.le.trans
          ((Finset.card_le_card (Finset.biUnion_subset.mpr
            fun _ _ ↦ Finset.inter_subset_left)).trans hSle)
    · intro S₁ hS₁ S₂ hS₂ hEq; rw [Finset.mem_filter] at hS₁ hS₂; ext x; constructor <;> intro hx
      · have hm : C.part x ∈ U := by rw [← hS₁.2, mem_clusterImage_iff]; exact ⟨x, hx, rfl⟩
        exact (Finset.mem_inter.mp (congrFun hEq ⟨C.part x, hm⟩ ▸
          Finset.mem_inter.mpr ⟨hx, C.mem_part (Finset.mem_univ x)⟩)).1
      · have hm : C.part x ∈ U := by rw [← hS₂.2, mem_clusterImage_iff]; exact ⟨x, hx, rfl⟩
        exact (Finset.mem_inter.mp ((congrFun hEq ⟨C.part x, hm⟩).symm ▸
          Finset.mem_inter.mpr ⟨hx, C.mem_part (Finset.mem_univ x)⟩)).1
    · intro f hf; rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
      have hsub : ∀ K : U, f K ⊆ inNbhd G i ∩ K.1 :=
        fun K ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp (hf.1 K)).1
      let S : Finset V := Finset.univ.biUnion f
      have hdisj : ((Finset.univ : Finset U) : Set U).PairwiseDisjoint f :=
        fun K₁ _ K₂ _ hne ↦ (C.disjoint (hUp K₁) (hUp K₂) (Subtype.coe_ne_coe.mpr hne)).mono
          ((hsub K₁).trans Finset.inter_subset_right) ((hsub K₂).trans Finset.inter_subset_right)
      have hSN : S ⊆ inNbhd G i :=
        Finset.biUnion_subset.mpr fun K _ ↦ (hsub K).trans Finset.inter_subset_left
      have hCS : clusterImage C S = U := by
        ext K; simp only [mem_clusterImage_iff, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Subtype.exists]
        refine ⟨fun ⟨x, ⟨K', hK', hx⟩, hEq⟩ ↦ hEq ▸ ?_, fun hK ↦ ?_⟩
        · rwa [C.part_eq_of_mem (hUp ⟨K', hK'⟩) (Finset.mem_inter.mp (hsub ⟨K', hK'⟩ hx)).2]
        · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hf.1 ⟨K, hK⟩)).2
          exact ⟨x, ⟨K, hK, hx⟩,
            C.part_eq_of_mem (hUp ⟨K, hK⟩) (Finset.mem_inter.mp (hsub ⟨K, hK⟩ hx)).2⟩
      refine ⟨S, Finset.mem_filter.mpr ⟨mem_nbhdSubsets_iff.mpr
        ⟨hSN, (Finset.card_biUnion hdisj).le.trans hf.2⟩, hCS⟩, ?_⟩
      ext K x; simp only [S, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨K', hx'⟩, hxK⟩ ↦ ?_,
        fun hx ↦ ⟨⟨K, hx⟩, (Finset.mem_inter.mp (hsub K hx)).2⟩⟩
      by_contra hfx
      exact Finset.disjoint_left.mp
        (C.disjoint (hUp K') (hUp K) (Subtype.coe_ne_coe.mpr fun h ↦ hfx (h ▸ hx')))
        (Finset.mem_inter.mp (hsub K' hx')).2 hxK
  rw [hcard1]
  let kSet := (Fintype.piFinset fun _ : U ↦ Finset.Icc 1 β).filter (fun k ↦ ∑ K : U, k K ≤ β)
  have hmaps : (fam : Set (∀ _ : U, Finset V)).MapsTo (fun f K ↦ #(f K)) kSet := by
    intro f hf; rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
    exact ⟨fun K ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp (hf.1 K)).2,
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ K)).trans hf.2⟩, hf.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hk
  have hfib : fam.filter (fun f ↦ (fun K ↦ #(f K)) = k) =
      Fintype.piFinset fun K : U ↦ (inNbhd G i ∩ K.1).powersetCard (k K) := by
    ext f; simp only [fam, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
      Finset.mem_powersetCard, funext_iff]
    refine ⟨fun h K ↦ ⟨(h.1.1 K).1, h.2 K⟩,
      fun h ↦ ⟨⟨fun K ↦ ⟨(h K).1, ?_⟩, ?_⟩, fun K ↦ (h K).2⟩⟩
    · rw [← Finset.card_pos, (h K).2]; exact (Finset.mem_Icc.mp (hk.1 K)).1
    · simpa only [(h _).2] using hk.2
  rw [hfib, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun K _ ↦ Finset.card_powersetCard (k K) _
theorem clusterTransformMatrix_mul_transpose_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V)
    (M : Matrix (clusterSubsets G C β i) (clusterSubsets G C β i) ℝ) (S T : nbhdSubsets G β i) :
    (clusterTransformMatrix G C β i * M * (clusterTransformMatrix G C β i)ᵀ) S T =
      M ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
        ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩ := by
  let US : clusterSubsets G C β i := ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
  let UT : clusterSubsets G C β i := ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single UT
    (fun U _ hne ↦ by
      dsimp [UT] at hne; simp [transpose_apply, (Subtype.coe_ne_coe.mpr hne).symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [UT, transpose_apply, clusterTransformMatrix_apply, ↓reduceIte, mul_one,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single US
    (fun U _ hne ↦ by dsimp [US] at hne; simp [(Subtype.coe_ne_coe.mpr hne).symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [US]
/-- Pushforward design matrix factorization `E[z̃_i z̃_iᵀ] = D_i^β E[w̃_i w̃_iᵀ] (D_i^β)ᵀ`. -/
theorem designMatrix_map_clusterToUnit (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (ν : Measure (C.parts → Bool)) (β : ℕ) (i : V) :
    designMatrix G (ν.map (clusterToUnit C)) β i =
      clusterTransformMatrix G C β i * clusterDesignMatrix G C ν β i *
        (clusterTransformMatrix G C β i)ᵀ := by
  ext S T; rw [clusterTransformMatrix_mul_transpose_apply, designMatrix_apply,
    integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable, clusterDesignMatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
  rw [zTilde_clusterToUnit_eq_mulVec, clusterTransformMatrix_mulVec_apply,
    clusterTransformMatrix_mulVec_apply]
/-- Pushforward cross-order moment factorization into `|C(S)| ≤ β` and `|C(S)| > β` rows. -/
theorem crossDesignMatrix_map_clusterToUnit (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (ν : Measure (C.parts → Bool)) (β βStar : ℕ) (i : V) :
    crossDesignMatrix G (ν.map (clusterToUnit C)) β βStar i =
      (clusterTransformMatrixGtLow G C β βStar i * clusterDesignMatrix G C ν β i +
        clusterTransformMatrixGt G C β βStar i * clusterCrossDesignMatrix G C ν β βStar i) *
        (clusterTransformMatrix G C β i)ᵀ := by
  ext S T; obtain ⟨hSN, _, hSle⟩ := mem_nbhdSubsetsGt_iff.mp S.2
  have hUsub := clusterImage_subset_clusterNbhd (C := C) hSN
  have hUle : #(clusterImage C S.1) ≤ βStar := (card_clusterImage_le C S.1).trans hSle
  let UT : clusterSubsets G C β i := ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩
  rw [crossDesignMatrix_apply, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable, Matrix.mul_apply,
    Finset.sum_eq_single UT
      (fun U _ hne ↦ by
        dsimp [UT] at hne; simp [transpose_apply, (Subtype.coe_ne_coe.mpr hne).symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [UT, transpose_apply, clusterTransformMatrix_apply, ↓reduceIte, mul_one,
    Matrix.add_apply]
  by_cases hcard : #(clusterImage C S.1) ≤ β
  · have hmem := mem_clusterSubsets_iff.mpr ⟨hUsub, hcard⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨clusterImage C S.1, hmem⟩
        (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Matrix.mul_apply, Finset.sum_eq_zero (fun U _ ↦ by
        have hUgt := (mem_clusterSubsetsGt_iff.mp U.2).2.1
        simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ not_lt_of_ge hcard (h ▸ hUgt)])]
    simp only [clusterTransformMatrixGtLow_apply, ↓reduceIte, one_mul, add_zero,
      clusterDesignMatrix_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
    rw [zTildeGt_apply, zTilde_apply, prod_treatInd_clusterToUnit_eq,
      prod_treatInd_clusterToUnit_eq, wTilde_eq_prod_clusterTreat, wTilde_eq_prod_clusterTreat]
  · have hmem := mem_clusterSubsetsGt_iff.mpr ⟨hUsub, Nat.lt_of_not_le hcard, hUle⟩
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun U _ ↦ by
        have hUle' := (mem_clusterSubsets_iff.mp U.2).2
        simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ hcard (h ▸ hUle')]),
      Matrix.mul_apply, Finset.sum_eq_single ⟨clusterImage C S.1, hmem⟩
        (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp only [clusterTransformMatrixGt_apply, ↓reduceIte, one_mul, zero_add,
      clusterCrossDesignMatrix_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
    rw [zTildeGt_apply, zTilde_apply, prod_treatInd_clusterToUnit_eq,
      prod_treatInd_clusterToUnit_eq, wTildeGt_eq_prod_clusterTreat, wTilde_eq_prod_clusterTreat]
/-! ### Pseudoinverse Block Normalization and Estimator Reduction -/
/-- Inverse block-height diagonal matrix `((D_i^β)ᵀ D_i^β)⁻¹ = \mathrm{diag}(M_i^β(U)⁻¹)`. -/
noncomputable def blockHeightInvDiag (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    Matrix (clusterSubsets G C β i) (clusterSubsets G C β i) ℝ :=
  Matrix.diagonal fun U ↦ (blockHeight G C β i U.1 : ℝ)⁻¹
lemma blockHeightInvDiag_def (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition Finset.univ)
    (β : ℕ) (i : V) :
    blockHeightInvDiag G C β i = Matrix.diagonal fun U ↦ (blockHeight G C β i U.1 : ℝ)⁻¹ := by rfl
@[simp] theorem blockHeightInvDiag_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) (U W : clusterSubsets G C β i) :
    blockHeightInvDiag G C β i U W = if U = W then (blockHeight G C β i U.1 : ℝ)⁻¹ else 0 :=
  Matrix.diagonal_apply _ U W
@[simp] theorem transpose_blockHeightInvDiag (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    (blockHeightInvDiag G C β i)ᵀ = blockHeightInvDiag G C β i := Matrix.diagonal_transpose _
theorem transpose_mul_clusterTransformMatrix_mul_blockHeightInvDiag (G : Digraph V)
    [DecidableRel G.Adj] (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    (clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i *
      blockHeightInvDiag G C β i = 1 := by
  rw [transpose_mul_clusterTransformMatrix, blockHeightInvDiag_def, Matrix.diagonal_mul_diagonal]
  ext U W; by_cases h : U = W
  · subst h; simp [Nat.cast_ne_zero.mpr (blockHeight_pos U.2).ne']
  · simp [h]
theorem blockHeightInvDiag_mul_transpose_mul_clusterTransformMatrix (G : Digraph V)
    [DecidableRel G.Adj] (C : Finpartition Finset.univ) (β : ℕ) (i : V) :
    blockHeightInvDiag G C β i *
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i) = 1 := by
  rw [transpose_mul_clusterTransformMatrix, blockHeightInvDiag_def, Matrix.diagonal_mul_diagonal]
  ext U W; by_cases h : U = W
  · subst h; simp [Nat.cast_ne_zero.mpr (blockHeight_pos U.2).ne']
  · simp [h]
theorem commute_blockHeightInvDiag_iff (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V)
    (P : Matrix (clusterSubsets G C β i) (clusterSubsets G C β i) ℝ) :
    Commute P ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i) ↔
      Commute P (blockHeightInvDiag G C β i) := by
  set M := (clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i
  set Minv := blockHeightInvDiag G C β i
  have h1 : M * Minv = 1 := transpose_mul_clusterTransformMatrix_mul_blockHeightInvDiag G C β i
  have h2 : Minv * M = 1 := blockHeightInvDiag_mul_transpose_mul_clusterTransformMatrix G C β i
  simp only [Commute, SemiconjBy]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc P * Minv = Minv * ((M * P) * Minv) := by
          rw [← Matrix.one_mul (P * Minv), ← h2]; simp only [Matrix.mul_assoc]
      _ = Minv * P := by rw [← h, Matrix.mul_assoc P M Minv, h1, Matrix.mul_one]
  · calc P * M = M * ((Minv * P) * M) := by
          rw [← Matrix.one_mul (P * M), ← h1]; simp only [Matrix.mul_assoc]
      _ = M * P := by rw [← h, Matrix.mul_assoc P Minv M, h2, Matrix.mul_one]
/-- Projection-commutativity characterization of `E[z̃_i^β (z̃_i^β)ᵀ]† = D_i M⁻¹ W† M⁻¹ D_iᵀ`. -/
theorem pinv_designMatrix_map_clusterToUnit_eq_iff_commute (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (ν : Measure (C.parts → Bool)) (β : ℕ) (i : V) :
    (designMatrix G (ν.map (clusterToUnit C)) β i).pinv =
        clusterTransformMatrix G C β i * blockHeightInvDiag G C β i *
          (clusterDesignMatrix G C ν β i).pinv * blockHeightInvDiag G C β i *
          (clusterTransformMatrix G C β i)ᵀ ↔
      Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
        ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i) := by
  rw [commute_blockHeightInvDiag_iff, designMatrix_map_clusterToUnit,
    Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  set D := clusterTransformMatrix G C β i; set W := clusterDesignMatrix G C ν β i
  set Minv := blockHeightInvDiag G C β i
  have hDM := transpose_mul_clusterTransformMatrix_mul_blockHeightInvDiag G C β i
  have hMD := blockHeightInvDiag_mul_transpose_mul_clusterTransformMatrix G C β i
  have hW_tr : Wᵀ = W := (isHermitian_clusterDesignMatrix G C ν β i).eq
  have hWp_tr : W.pinvᵀ = W.pinv := transpose_pinv_clusterDesignMatrix G C ν β i
  have hMinv_tr : Minvᵀ = Minv := transpose_blockHeightInvDiag G C β i
  have hWP : W * W.pinv = W.pinv * W := by
    calc _ = (W * W.pinv)ᵀ := (Matrix.isHermitian_mul_pinv W).eq.symm
      _ = W.pinv * W := by rw [Matrix.transpose_mul, hWp_tr, hW_tr]
  have hAG : (D * W * Dᵀ) * (D * Minv * W.pinv * Minv * Dᵀ) = D * (W * W.pinv * Minv) * Dᵀ := by
    calc _ = D * W * (Dᵀ * D * Minv) * W.pinv * Minv * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = D * (W * W.pinv * Minv) * Dᵀ := by
          rw [hDM, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGA : (D * Minv * W.pinv * Minv * Dᵀ) * (D * W * Dᵀ) = D * (Minv * (W * W.pinv)) * Dᵀ := by
    calc _ = D * Minv * W.pinv * (Minv * (Dᵀ * D)) * W * Dᵀ := by simp only [Matrix.mul_assoc]
      _ = D * (Minv * (W * W.pinv)) * Dᵀ := by
          rw [hMD, Matrix.mul_one, Matrix.mul_assoc (D * Minv) W.pinv W, ← hWP]
          simp only [Matrix.mul_assoc]
  have hAGA : (D * W * Dᵀ) * (D * Minv * W.pinv * Minv * Dᵀ) * (D * W * Dᵀ) = D * W * Dᵀ := by
    calc _ = D * (W * W.pinv) * (Minv * (Dᵀ * D)) * W * Dᵀ := by
          rw [hAG]; simp only [Matrix.mul_assoc]
      _ = D * W * Dᵀ := by
          rw [hMD, Matrix.mul_one, Matrix.mul_assoc D (W * W.pinv) W, Matrix.mul_pinv_mul_self]
  have hGAG : (D * Minv * W.pinv * Minv * Dᵀ) * (D * W * Dᵀ) * (D * Minv * W.pinv * Minv * Dᵀ) =
      D * Minv * W.pinv * Minv * Dᵀ := by
    calc _ = D * Minv * (W.pinv * W) * (Dᵀ * D * Minv) * W.pinv * Minv * Dᵀ := by
          rw [hGA, hWP]; simp only [Matrix.mul_assoc]
      _ = D * Minv * W.pinv * Minv * Dᵀ := by
          rw [hDM, Matrix.mul_one, Matrix.mul_assoc (D * Minv) (W.pinv * W) W.pinv,
            Matrix.pinv_mul_self_mul_pinv]
  have hAG_tr : (D * (W * W.pinv * Minv) * Dᵀ)ᵀ = D * (Minv * (W * W.pinv)) * Dᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW_tr, hWp_tr, hMinv_tr,
      ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (D * Minv) W.pinv W, ← hWP]; simp only [Matrix.mul_assoc]
  refine ⟨fun ⟨_, _, hHerm, _⟩ ↦ ?_, fun hcomm ↦ ⟨hAGA, hGAG, ?_, ?_⟩⟩
  · have hEq : D * (Minv * (W * W.pinv)) * Dᵀ = D * (W * W.pinv * Minv) * Dᵀ := by
      rw [← hAG_tr]; have h1 := hHerm.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hAG] at h1
    have hsimp : ∀ Y, Minv * Dᵀ * (D * Y * Dᵀ) * D * Minv = Y := fun Y ↦ by
      calc _ = (Minv * (Dᵀ * D)) * Y * (Dᵀ * D * Minv) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hMD, hDM, Matrix.one_mul, Matrix.mul_one]
    change W * W.pinv * Minv = Minv * (W * W.pinv)
    simpa only [hsimp] using (congrArg (fun X ↦ Minv * Dᵀ * X * D * Minv) hEq).symm
  · rw [hAG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAG_tr, hcomm.eq]
  · rw [hGA, ← hcomm.eq, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAG_tr,
      hcomm.eq]
/-- Block-normalized Moore–Penrose pseudoinverse formula under projection commutativity. -/
theorem pinv_designMatrix_map_clusterToUnit_of_commute {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hcomm : Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i)) :
    (designMatrix G (ν.map (clusterToUnit C)) β i).pinv =
      clusterTransformMatrix G C β i * blockHeightInvDiag G C β i *
        (clusterDesignMatrix G C ν β i).pinv * blockHeightInvDiag G C β i *
        (clusterTransformMatrix G C β i)ᵀ :=
  (pinv_designMatrix_map_clusterToUnit_eq_iff_commute G C ν β i).mpr hcomm
theorem pinv_designMatrix_map_clusterToUnit_apply_of_commute {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hcomm : Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i))
    (S T : nbhdSubsets G β i) : (designMatrix G (ν.map (clusterToUnit C)) β i).pinv S T =
      ((blockHeight G C β i (clusterImage C S.1) : ℝ) *
        (blockHeight G C β i (clusterImage C T.1) : ℝ))⁻¹ *
        (clusterDesignMatrix G C ν β i).pinv
          ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
          ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩ := by
  rw [pinv_designMatrix_map_clusterToUnit_of_commute hcomm]
  calc _ = (clusterTransformMatrix G C β i * (blockHeightInvDiag G C β i *
          (clusterDesignMatrix G C ν β i).pinv * blockHeightInvDiag G C β i) *
          (clusterTransformMatrix G C β i)ᵀ) S T := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [clusterTransformMatrix_mul_transpose_apply, Matrix.mul_apply,
        Finset.sum_eq_single ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩
          (fun X _ hne ↦ by simp [blockHeightInvDiag_apply, hne])
          (fun h ↦ False.elim (h (Finset.mem_univ _))), Matrix.mul_apply,
        Finset.sum_eq_single ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
          (fun X _ hne ↦ by simp [blockHeightInvDiag_apply, hne.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [blockHeightInvDiag_apply, ↓reduceIte, mul_inv]; ring
theorem commute_clusterDesignMatrix_mul_pinv_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hW : IsUnit (clusterDesignMatrix G C ν β i)) :
    Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i) := by
  rw [hW.pinv_eq_inv, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW)]
  exact Commute.one_left _
theorem pinv_designMatrix_map_clusterToUnit_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hW : IsUnit (clusterDesignMatrix G C ν β i)) :
    (designMatrix G (ν.map (clusterToUnit C)) β i).pinv =
      clusterTransformMatrix G C β i * blockHeightInvDiag G C β i *
        (clusterDesignMatrix G C ν β i).pinv * blockHeightInvDiag G C β i *
        (clusterTransformMatrix G C β i)ᵀ :=
  pinv_designMatrix_map_clusterToUnit_of_commute
    (commute_clusterDesignMatrix_mul_pinv_of_isUnit hW)
theorem pinv_designMatrix_map_clusterToUnit_apply_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hW : IsUnit (clusterDesignMatrix G C ν β i)) (S T : nbhdSubsets G β i) :
    (designMatrix G (ν.map (clusterToUnit C)) β i).pinv S T =
      ((blockHeight G C β i (clusterImage C S.1) : ℝ) *
        (blockHeight G C β i (clusterImage C T.1) : ℝ))⁻¹ *
        (clusterDesignMatrix G C ν β i).pinv
          ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
          ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩ :=
  pinv_designMatrix_map_clusterToUnit_apply_of_commute
    (commute_clusterDesignMatrix_mul_pinv_of_isUnit hW) S T
private lemma pinv_map_mulVec_clusterTransform_mulVec {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hcomm : Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i))
    (v : clusterSubsets G C β i → ℝ) :
    (designMatrix G (ν.map (clusterToUnit C)) β i).pinv *ᵥ (clusterTransformMatrix G C β i *ᵥ v) =
      clusterTransformMatrix G C β i *ᵥ
        (blockHeightInvDiag G C β i *ᵥ ((clusterDesignMatrix G C ν β i).pinv *ᵥ v)) := by
  rw [pinv_designMatrix_map_clusterToUnit_of_commute hcomm, Matrix.mulVec_mulVec]
  calc _ = (clusterTransformMatrix G C β i * blockHeightInvDiag G C β i *
        (clusterDesignMatrix G C ν β i).pinv *
        (blockHeightInvDiag G C β i * ((clusterTransformMatrix G C β i)ᵀ *
          clusterTransformMatrix G C β i))) *ᵥ v := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [blockHeightInvDiag_mul_transpose_mul_clusterTransformMatrix, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
private lemma clusterTransform_mulVec_dotProduct_mulVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (β : ℕ) (i : V) (u v : clusterSubsets G C β i → ℝ) :
    (clusterTransformMatrix G C β i *ᵥ (blockHeightInvDiag G C β i *ᵥ u)) ⬝ᵥ
      (clusterTransformMatrix G C β i *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, transpose_mul_clusterTransformMatrix_mul_blockHeightInvDiag,
    Matrix.one_mulVec]
theorem unitEst_map_clusterToUnit_of_commute {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} (Y : V → (V → Bool) → ℝ) {ν : Measure (C.parts → Bool)}
    {β : ℕ} {i : V}
    (hcomm : Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i))
    (w : C.parts → Bool) :
    unitEst G Y (ν.map (clusterToUnit C)) β i (clusterToUnit C w) =
      clusterUnitEst G C Y ν β i w := by
  rw [unitEst_eq_outcome_mul_dotProduct, clusterUnitEst_def, thetaVec_eq_mulVec_psiVec G C β i,
    pinv_map_mulVec_clusterTransform_mulVec hcomm, zTilde_clusterToUnit_eq_mulVec,
    clusterTransform_mulVec_dotProduct_mulVec]
theorem unitEst_map_clusterToUnit_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} (Y : V → (V → Bool) → ℝ) {ν : Measure (C.parts → Bool)} {β : ℕ}
    {i : V} (hW : IsUnit (clusterDesignMatrix G C ν β i)) (w : C.parts → Bool) :
    unitEst G Y (ν.map (clusterToUnit C)) β i (clusterToUnit C w) =
      clusterUnitEst G C Y ν β i w :=
  unitEst_map_clusterToUnit_of_commute Y (commute_clusterDesignMatrix_mul_pinv_of_isUnit hW) w
theorem tteHat_map_clusterToUnit_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} (Y : V → (V → Bool) → ℝ) {ν : Measure (C.parts → Bool)} {β : ℕ}
    (hW : ∀ i, IsUnit (clusterDesignMatrix G C ν β i)) (w : C.parts → Bool) :
    tteHat G Y (ν.map (clusterToUnit C)) β (clusterToUnit C w) = clusterTteHat G C Y ν β w := by
  rw [tteHat_def, clusterTteHat_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ unitEst_map_clusterToUnit_of_isUnit Y (hW i) w
theorem ae_clusterToUnit_unitToCluster (C : Finpartition (Finset.univ : Finset V))
    (ν : Measure (C.parts → Bool)) :
    ∀ᵐ z ∂ν.map (clusterToUnit C), clusterToUnit C (unitToCluster C z) = z := by
  rw [ae_iff, Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
  have hpre : clusterToUnit C ⁻¹' {z | ¬clusterToUnit C (unitToCluster C z) = z} = ∅ := by
    ext w; simp
  simp [hpre]
theorem gammaParam_map_clusterToUnit_of_commute {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hcomm : Commute (clusterDesignMatrix G C ν β i * (clusterDesignMatrix G C ν β i).pinv)
      ((clusterTransformMatrix G C β i)ᵀ * clusterTransformMatrix G C β i)) :
    gammaParam G (ν.map (clusterToUnit C)) β i = clusterGammaParam G C ν β i := by
  rw [gammaParam_def, clusterGammaParam_def, thetaVec_eq_mulVec_psiVec G C β i,
    pinv_map_mulVec_clusterTransform_mulVec hcomm, dotProduct_comm,
    clusterTransform_mulVec_dotProduct_mulVec, dotProduct_comm]
theorem gammaParam_map_clusterToUnit_of_isUnit {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {ν : Measure (C.parts → Bool)} {β : ℕ} {i : V}
    (hW : IsUnit (clusterDesignMatrix G C ν β i)) :
    gammaParam G (ν.map (clusterToUnit C)) β i = clusterGammaParam G C ν β i :=
  gammaParam_map_clusterToUnit_of_commute (commute_clusterDesignMatrix_mul_pinv_of_isUnit hW)
/-- Counterexample showing block-normalized pseudoinversion fails on singular `CRD(1)` with
unequal block heights (`Fin 3`, `G = ⊤`, `C = {{0, 1}, {2}}`, `β = 1`). -/
theorem not_pinv_designMatrix_crd_counterexample :
    let G : Digraph (Fin 3) := ⊤
    let C : Finpartition (Finset.univ : Finset (Fin 3)) :=
      { parts := {{0, 1}, {2}}, supIndep := by decide,
        sup_parts := by decide, bot_notMem := by decide }
    inNbhd G 0 = {0, 1, 2} ∧ blockHeight G C 1 0 ∅ = 1 ∧
      blockHeight G C 1 0 {{0, 1}} = 2 ∧ blockHeight G C 1 0 {{2}} = 1 ∧
      (designMatrix G (crdGcrMeasure C 1) 1 0).pinv ≠
        clusterTransformMatrix G C 1 0 * blockHeightInvDiag G C 1 0 *
          (clusterDesignMatrix G C (crdClusterMeasure C 1) 1 0).pinv *
          blockHeightInvDiag G C 1 0 * (clusterTransformMatrix G C 1 0)ᵀ := by
  intro G C
  have hp0 : C.part 0 = {0, 1} := C.part_eq_of_mem (by decide) (by decide)
  have hp1 : C.part 1 = {0, 1} := C.part_eq_of_mem (by decide) (by decide)
  have hp2 : C.part 2 = {2} := C.part_eq_of_mem (by decide) (by decide)
  have hin : inNbhd G 0 = {0, 1, 2} :=
    (show inNbhd G 0 = Finset.univ by ext j; simp [G]).trans (by decide)
  have hcnbhd : clusterNbhd G C 0 = {{0, 1}, {2}} := by
    rw [clusterNbhd_def, clusterImage_def, hin]; ext K; simp [hp0, hp1, hp2]
  have hcsub : clusterSubsets G C 1 0 = {∅, {{0, 1}}, {{2}}} := by
    rw [clusterSubsets_def, hcnbhd]; decide
  have hnsub : nbhdSubsets G 1 0 = {∅, {0}, {1}, {2}} := by rw [nbhdSubsets_def, hin]; decide
  have hci0 : clusterImage C {0} = {{0, 1}} := by simp [clusterImage_def, hp0]
  have hci1 : clusterImage C {1} = {{0, 1}} := by simp [clusterImage_def, hp1]
  have hci2 : clusterImage C {2} = {{2}} := by simp [clusterImage_def, hp2]
  have hM1 : blockHeight G C 1 0 {{0, 1}} = 2 := by
    simp only [blockHeight_def, hnsub, Finset.filter_insert, Finset.filter_singleton,
      clusterImage_empty, hci0, hci1, hci2]; decide
  have hM2 : blockHeight G C 1 0 {{2}} = 1 := by
    simp only [blockHeight_def, hnsub, Finset.filter_insert, Finset.filter_singleton,
      clusterImage_empty, hci0, hci1, hci2]; decide
  refine ⟨hin, blockHeight_empty G C 1 0, hM1, hM2, ?_⟩
  rw [crdGcrMeasure_def, Ne, pinv_designMatrix_map_clusterToUnit_eq_iff_commute]; intro hcomm
  set W := clusterDesignMatrix G C (crdClusterMeasure C 1) 1 0
  set Mdiag := (clusterTransformMatrix G C 1 0)ᵀ * clusterTransformMatrix G C 1 0
  let U₀ : clusterSubsets G C 1 0 := ⟨∅, empty_mem_clusterSubsets G C 1 0⟩
  let U₁ : clusterSubsets G C 1 0 := ⟨{{0, 1}}, by rw [hcsub]; decide⟩
  let U₂ : clusterSubsets G C 1 0 := ⟨{{2}}, by rw [hcsub]; decide⟩
  have hsum_sub : ∀ f : clusterSubsets G C 1 0 → ℝ,
      (∑ U : clusterSubsets G C 1 0, f U) = f U₀ + f U₁ + f U₂ := fun f ↦ by
    have h01 : U₀ ≠ U₁ := fun h ↦ absurd (congrArg Subtype.val h) (by dsimp [U₀, U₁]; decide)
    have h02 : U₀ ≠ U₂ := fun h ↦ absurd (congrArg Subtype.val h) (by dsimp [U₀, U₂]; decide)
    have h12 : U₁ ≠ U₂ := fun h ↦ absurd (congrArg Subtype.val h) (by dsimp [U₁, U₂]; decide)
    have huniv : (Finset.univ : Finset (clusterSubsets G C 1 0)) = {U₀, U₁, U₂} := by
      ext U; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hU : U.1 ∈ ({∅, {{0, 1}}, {{2}}} : Finset (Finset (Finset (Fin 3)))) := hcsub ▸ U.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, add_assoc]
  have hpow : C.parts.powersetCard 1 = {{{0, 1}}, {{2}}} := by decide
  have hcp : #C.parts = 2 := by decide
  have hpair : ({{0, 1}} : Finset (Finset (Fin 3))) ≠ {{2}} := by decide
  have hct11 : clusterTreat C (subsetToClusterTreat C {{0, 1}}) {0, 1} = 1 := by
    rw [clusterTreat_of_mem _ (by decide)]; simp
  have hct12 : clusterTreat C (subsetToClusterTreat C {{0, 1}}) {2} = 0 := by
    rw [clusterTreat_of_mem _ (by decide)]
    simp [show ({2} : Finset (Fin 3)) ∉ ({{0, 1}} : Finset _) by decide]
  have hct21 : clusterTreat C (subsetToClusterTreat C {{2}}) {0, 1} = 0 := by
    rw [clusterTreat_of_mem _ (by decide)]
    simp [show ({0, 1} : Finset (Fin 3)) ∉ ({{2}} : Finset _) by decide]
  have hct22 : clusterTreat C (subsetToClusterTreat C {{2}}) {2} = 1 := by
    rw [clusterTreat_of_mem _ (by decide)]; simp
  have hne1 : ({{0, 1}} : Finset (Finset (Fin 3))) ≠ ∅ := by decide
  have hne2 : ({{2}} : Finset (Finset (Fin 3))) ≠ ∅ := by decide
  let v : clusterSubsets G C 1 0 → ℝ := fun U ↦ if U.1 = ∅ then 1 else -1
  have hWv : W *ᵥ v = 0 := by
    ext U; rw [Pi.zero_apply, mulVec, dotProduct, hsum_sub]
    change clusterDesignMatrix G C (crdClusterMeasure C 1) 1 0 U U₀ * v U₀ +
      clusterDesignMatrix G C (crdClusterMeasure C 1) 1 0 U U₁ * v U₁ +
      clusterDesignMatrix G C (crdClusterMeasure C 1) 1 0 U U₂ * v U₂ = 0
    simp only [clusterDesignMatrix_apply, integral_crdClusterMeasure, hcp, hpow,
      Finset.sum_pair hpair, U₀, U₁, U₂, v, hne1, hne2, ↓reduceIte, wTilde_eq_prod_clusterTreat,
      Finset.prod_empty, Finset.prod_singleton, hct11, hct12, hct21, hct22]; ring
  let u : clusterSubsets G C 1 0 → ℝ := W *ᵥ Pi.single U₁ 1
  have hPv : (W * W.pinv)ᵀ *ᵥ v = 0 := by
    have hW_tr : Wᵀ = W := (isHermitian_clusterDesignMatrix G C _ 1 0).eq
    rw [Matrix.transpose_mul, transpose_pinv_clusterDesignMatrix G C _ 1 0, hW_tr,
      ← Matrix.mulVec_mulVec, hWv, Matrix.mulVec_zero]
  have hPu : (W * W.pinv) *ᵥ u = u := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hzero : v ⬝ᵥ (Mdiag *ᵥ u) = 0 := by
    calc v ⬝ᵥ (Mdiag *ᵥ u) = v ⬝ᵥ ((Mdiag * (W * W.pinv)) *ᵥ u) := by
          conv_lhs => rw [← hPu, Matrix.mulVec_mulVec]
      _ = ((W * W.pinv)ᵀ *ᵥ v) ⬝ᵥ (Mdiag *ᵥ u) := by
          rw [← hcomm.eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
      _ = 0 := by rw [hPv, zero_dotProduct]
  have hval : v ⬝ᵥ (Mdiag *ᵥ u) = -(1 / 2 : ℝ) := by
    have hW1 : ∀ U : clusterSubsets G C 1 0, W U U₁ =
        (2 : ℝ)⁻¹ * ∏ K ∈ U.1, clusterTreat C (subsetToClusterTreat C {{0, 1}}) K := fun U ↦ by
      change clusterDesignMatrix G C (crdClusterMeasure C 1) 1 0 U U₁ = _
      rw [clusterDesignMatrix_apply, integral_crdClusterMeasure, hcp, hpow, Finset.sum_pair hpair]
      simp only [Nat.choose_one_right, Nat.cast_ofNat, wTilde_eq_prod_clusterTreat, U₁,
        Finset.prod_singleton, hct11, hct21, mul_one, mul_zero, add_zero]
    change v ⬝ᵥ (((clusterTransformMatrix G C 1 0)ᵀ * clusterTransformMatrix G C 1 0) *ᵥ u) = _
    rw [transpose_mul_clusterTransformMatrix G C 1 0, dotProduct, hsum_sub]
    simp only [Matrix.mulVec_diagonal, u, Matrix.mulVec_single_one, Matrix.col_apply, hW1,
      U₀, U₁, U₂, v, blockHeight_empty, hM1, hM2, hne1, hne2, ↓reduceIte, Finset.prod_empty,
      Finset.prod_singleton, hct11, hct12, Nat.cast_one, Nat.cast_ofNat]; ring
  linarith
end ClusterTransformations
end Papers.arxiv_2405_07979
