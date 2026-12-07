module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v5),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2405_07979.BernoulliGCR
public import Papers.arxiv_2405_07979.GeneralBounds
public import Papers.arxiv_2405_07979.HorvitzThompsonGeneral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Bernoulli GCR Bias Bounds, Horvitz–Thompson Equivalence, and Variance Comparison

Bernoulli graph cluster randomization (`GCR(C, p)`) specialization of Sections 3.3, 4, 5.3, and
Appendix A.1 (`3_estimator.tex`, `4_bias.tex`, `5_variance.tex`, `a1_proof_details.tex`) of
`arXiv:2405.07979v5`. All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07979.thetaVec_mem_col_designMatrix_gcrMeasure`,
  `unbiased_tteHat_gcrMeasure`, `unbiased_tteHat_gcrMeasure_of_lowOrder`,
  `not_isUnit_designMatrix_gcrMeasure_of_same_cluster` — Section 4 Corollary 1 (`cor:gcr_unbiased`).
* `Papers.arxiv_2405_07979.norm_xVecGt_one_le_norm_cVecGt_one`,
  `unitBias_gcrMeasure_eq_dotProduct_xVecGt`,
  `clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_eq_sum_choose`,
  `clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_mem_Icc`,
  `abs_unitBias_gcrMeasure_le`, `abs_bias_tteHat_gcrMeasure_le`,
  `abs_bias_tteHat_gcrMeasure_le_of_forall_le` — Section 4 Corollary 2 (`cor:gcr_bias_bound`).
* `Papers.arxiv_2405_07979.not_bias_tteHat_gcrMeasure_le_of_p_gt_half`,
  `not_bias_tteHat_gcrMeasure_le_single_unit_counterexample` — `cor:gcr_bias_bound` errata.
* `Papers.arxiv_2405_07979.tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson`,
  `tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson_of_maxInDegree_le`,
  `tteHat_gcrMeasure_ae_eq_tteHorvitzThompson`,
  `tteHat_gcrMeasure_ae_eq_tteHorvitzThompson_of_maxInDegree_le` — §3.3 full-order equivalence.
* `Papers.arxiv_2405_07979.bernoulliClusterMeasure_prod_centered_cov_nonneg`,
  `variance_tteHat_le_variance_tteHorvitzThompson_gcrMeasure_of_xVec_sign`,
  `variance_tteHat_le_variance_tteHorvitzThompson_gcrMeasure` — Section 5.3 Remark 3
  (`rem:gcr_pi_better`).

## Formalization Notes

* `4_bias.tex` (`cor:gcr_bias_bound`, `eq:gcr_bias_bound`) omits `0 < p ≤ 1 / 2` from the statement
  and omits averaging over units `i` (`not_bias_tteHat_gcrMeasure_le_of_p_gt_half`,
  `not_bias_tteHat_gcrMeasure_le_single_unit_counterexample`).
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

private lemma memLp_of_fintype {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω}
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ)
    (p : ℝ≥0∞) : MemLp f p μ := by
  cases nonempty_fintype Ω
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ ω : Ω, ‖f ω‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma integral_dotProduct_mul_dotProduct {Ω ι₁ ι₂ : Type*} [Finite Ω] [Fintype ι₁]
    [Fintype ι₂] {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (u : ι₁ → ℝ) (v : ι₂ → ℝ) (f : Ω → ι₁ → ℝ) (g : Ω → ι₂ → ℝ) :
    ∫ ω, (u ⬝ᵥ f ω) * (v ⬝ᵥ g ω) ∂μ =
      u ⬝ᵥ ((Matrix.of fun a b ↦ ∫ ω, f ω a * g ω b ∂μ) *ᵥ v) := by
  have hpull : (∑ a : ι₁, ∑ b : ι₂, u a * v b * ∫ ω, f ω a * g ω b ∂μ) =
      ∫ ω, (u ⬝ᵥ f ω) * (v ⬝ᵥ g ω) ∂μ := by
    simp_rw [← integral_const_mul]
    have hsum : ∀ a : ι₁, (∑ b : ι₂, ∫ ω, (u a * v b) * (f ω a * g ω b) ∂μ) =
        ∫ ω, ∑ b : ι₂, (u a * v b) * (f ω a * g ω b) ∂μ :=
      fun _ ↦ (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).symm
    simp_rw [hsum, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hpull]; simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma prod_clusterTreat_eq_pi {V : Type*} [Fintype V] [DecidableEq V]
    {C : Finpartition (Finset.univ : Finset V)} {A : Finset (Finset V)} (hA : A ⊆ C.parts)
    (f : ℝ → ℝ) (w : C.parts → Bool) :
    (∏ K ∈ A, f (clusterTreat C w K)) =
      ∏ K : C.parts, if K.1 ∈ A then f (treatInd (w K)) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  exact (Finset.prod_bij (fun (K : C.parts) _ ↦ K.1)
    (fun K hK ↦ (Finset.mem_filter.mp hK).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun K hK ↦ ⟨⟨K, hA hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩)
    (fun K _ ↦ by rw [clusterTreat_coe])).symm

private lemma prod_clusterTreat_eq_pi_id {V : Type*} [Fintype V] [DecidableEq V]
    {C : Finpartition (Finset.univ : Finset V)} {A : Finset (Finset V)} (hA : A ⊆ C.parts)
    (w : C.parts → Bool) :
    (∏ K ∈ A, clusterTreat C w K) = ∏ K : C.parts, if K.1 ∈ A then treatInd (w K) else 1 :=
  prod_clusterTreat_eq_pi hA id w

/-! ### Section 4 Corollary 1: Unbiasedness and Rank Deficiency under `GCR(C, p)` -/

section GCRUnbiasedness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `GCR(C, p)` with `0 < p < 1`, `thetaVec G β i` lies in the column space of
`designMatrix G (gcrMeasure C p) β i`. -/
theorem thetaVec_mem_col_designMatrix_gcrMeasure (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β : ℕ) (i : V) :
    ∃ v, designMatrix G (gcrMeasure C p) β i *ᵥ v = thetaVec G β i := by
  let D := clusterTransformMatrix G C β i
  let Minv := blockHeightInvDiag G C β i
  let W := clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i
  let Winv := bernoulliClusterInv G C p β i
  refine ⟨D *ᵥ (Minv *ᵥ (Winv *ᵥ psiVec G C β i)), ?_⟩
  rw [gcrMeasure_def, designMatrix_map_clusterToUnit, thetaVec_eq_mulVec_psiVec G C β i]
  calc
    (D * W * Dᵀ) *ᵥ (D *ᵥ (Minv *ᵥ (Winv *ᵥ psiVec G C β i)))
        = (D * W * (Dᵀ * D * Minv) * Winv) *ᵥ psiVec G C β i := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (D * (W * Winv)) *ᵥ psiVec G C β i := by
          rw [transpose_mul_clusterTransformMatrix_mul_blockHeightInvDiag, Matrix.mul_one,
            Matrix.mul_assoc]
    _ = D *ᵥ psiVec G C β i := by
          rw [clusterDesignMatrix_bernoulli_mul_bernoulliClusterInv G C hp0 hp1,
            Matrix.mul_one]

/-- Section 4 Corollary 1 (`cor:gcr_unbiased`) for `GCR(C, p)`: whenever `0 < p < 1` and
`β* ≤ β`, `tteHat G Y (gcrMeasure C p) β` is unbiased for `totalTreatmentEffect Y`. -/
theorem unbiased_tteHat_gcrMeasure {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {β βStar : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hβ : βStar ≤ β) :
    ∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p = totalTreatmentEffect Y :=
  unbiased_tteHat_of_le_of_thetaVec_mem_col hNI hLow hβ
    (thetaVec_mem_col_designMatrix_gcrMeasure G C hp0 hp1 β)

/-- Single-order (`β* = β`) unbiasedness of `tteHat` under `GCR(C, p)` for `0 < p < 1`. -/
theorem unbiased_tteHat_gcrMeasure_of_lowOrder {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {β : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y β) :
    ∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p = totalTreatmentEffect Y :=
  unbiased_tteHat_gcrMeasure hp0 hp1 hNI hLow le_rfl

/-- When `1 ≤ β` and `inNbhd G i` contains two distinct units `j₁ ≠ j₂` in the same cluster,
`designMatrix G (gcrMeasure C p) β i` is singular (`¬ IsUnit`). -/
theorem not_isUnit_designMatrix_gcrMeasure_of_same_cluster {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (p : ℝ) {β : ℕ} (hβ : 1 ≤ β) {i j₁ j₂ : V}
    (hj₁ : j₁ ∈ inNbhd G i) (hj₂ : j₂ ∈ inNbhd G i) (hne : j₁ ≠ j₂)
    (hpart : C.part j₁ = C.part j₂) :
    ¬ IsUnit (designMatrix G (gcrMeasure C p) β i) := by
  intro hU
  let S₁ : nbhdSubsets G β i :=
    ⟨{j₁}, mem_nbhdSubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr hj₁, by simp [hβ]⟩⟩
  let S₂ : nbhdSubsets G β i :=
    ⟨{j₂}, mem_nbhdSubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr hj₂, by simp [hβ]⟩⟩
  have hS : S₁ ≠ S₂ := fun h ↦ hne (Finset.singleton_injective (congrArg Subtype.val h))
  let v : nbhdSubsets G β i → ℝ := Pi.single S₁ 1 - Pi.single S₂ 1
  have hDv : (clusterTransformMatrix G C β i)ᵀ *ᵥ v = 0 := by
    ext U
    simp only [v, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      transpose_apply, clusterTransformMatrix_apply, Pi.zero_apply]
    rw [show clusterImage C S₁.1 = clusterImage C S₂.1 by simp [clusterImage_def, S₁, S₂, hpart],
      sub_self]
  have hMv : designMatrix G (gcrMeasure C p) β i *ᵥ v = 0 := by
    rw [gcrMeasure_def, designMatrix_map_clusterToUnit, ← Matrix.mulVec_mulVec, hDv,
      Matrix.mulVec_zero]
  have hv0 : v = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hU) (hMv.trans (Matrix.mulVec_zero _).symm)
  have hvS₁ : v S₁ = 1 := by simp [v, hS]
  have hvS₁' : v S₁ = 0 := congrFun hv0 S₁
  linarith

end GCRUnbiasedness

/-! ### Section 4 Corollary 2: Higher-Order Bias Bounds under `GCR(C, p)` -/

section GCRBiasBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise `ℓ¹` contraction `‖x_i^{>β}‖₁ ≤ ‖c_i^{>β}‖₁`. -/
theorem norm_xVecGt_one_le_norm_cVecGt_one (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ)
    (β βStar : ℕ) (i : V) :
    ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ≤ ‖WithLp.toLp 1 (cVecGt G Y β βStar i)‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]
  calc
    ∑ U : clusterSubsetsGt G C β βStar i, |xVecGt G C Y β βStar i U|
        = ∑ U : clusterSubsetsGt G C β βStar i,
            |((clusterTransformMatrixGt G C β βStar i)ᵀ *ᵥ cVecGt G Y β βStar i) U| := by
          simp_rw [transpose_clusterTransformMatrixGt_mulVec_cVecGt]
    _ ≤ ∑ U : clusterSubsetsGt G C β βStar i, ∑ S : nbhdSubsetsGt G β βStar i,
          (if clusterImage C S.1 = U.1 then 1 else 0) * |cVecGt G Y β βStar i S| := by
          refine Finset.sum_le_sum fun U _ ↦ ?_
          simp only [mulVec, dotProduct, transpose_apply, clusterTransformMatrixGt_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun S _ ↦ ?_)
          split_ifs <;> simp
    _ = ∑ S : nbhdSubsetsGt G β βStar i, ∑ U : clusterSubsetsGt G C β βStar i,
          (if clusterImage C S.1 = U.1 then 1 else 0) * |cVecGt G Y β βStar i S| := Finset.sum_comm
    _ ≤ ∑ S : nbhdSubsetsGt G β βStar i, |cVecGt G Y β βStar i S| := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hmem : clusterImage C S.1 ∈ clusterSubsetsGt G C β βStar i
          · rw [Finset.sum_eq_single ⟨clusterImage C S.1, hmem⟩]
            · simp
            · intro U _ hU
              simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ hU (Subtype.ext h.symm)]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · have h0 : (∑ U : clusterSubsetsGt G C β βStar i,
                (if clusterImage C S.1 = U.1 then 1 else 0) * |cVecGt G Y β βStar i S|) = 0 :=
              Finset.sum_eq_zero fun U _ ↦ by
                simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ hmem (h ▸ U.2)]
            rw [h0]; exact abs_nonneg _

/-- Exact cluster-domain representation of unit bias under `GCR(C, p)` for `0 < p < 1`
(`eq:w_inner_prod`, `a1_proof_details.tex:12-17`). -/
theorem unitBias_gcrMeasure_eq_dotProduct_xVecGt {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (β βStar : ℕ) (i : V)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar) :
    (∫ z, unitEst G Y (gcrMeasure C p) β i z ∂gcrMeasure C p) -
        (Y i allTreat - Y i allControl) =
      xVecGt G C Y β βStar i ⬝ᵥ
        (clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i *ᵥ
          ((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ
            psiVec G C β i) - 1) := by
  let ν := bernoulliClusterMeasure C p
  let v := (clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i
  let D := clusterTransformMatrix G C β i
  let DgtLow := clusterTransformMatrixGtLow G C β βStar i
  let Dgt := clusterTransformMatrixGt G C β βStar i
  have hW_unit : IsUnit (clusterDesignMatrix G C ν β i) :=
    isUnit_clusterDesignMatrix_bernoulli G C hp0 hp1 β i
  have hWv : clusterDesignMatrix G C ν β i *ᵥ v = psiVec G C β i := by
    dsimp only [v]
    rw [hW_unit.pinv_eq_inv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit), Matrix.one_mulVec]
  have hfun : (fun w ↦ unitEst G Y (gcrMeasure C p) β i (clusterToUnit C w)) =
      fun w ↦
        ((Dᵀ *ᵥ cVec G Y β i + DgtLowᵀ *ᵥ cVecGt G Y β βStar i) ⬝ᵥ wTilde G C β i w) *
            (v ⬝ᵥ wTilde G C β i w) +
          (xVecGt G C Y β βStar i ⬝ᵥ wTildeGt G C β βStar i w) * (v ⬝ᵥ wTilde G C β i w) := by
    ext w
    rw [gcrMeasure_def, unitEst_map_clusterToUnit_of_isUnit Y hW_unit w, clusterUnitEst_def,
      outcome_eq_dotProduct_add_gt hNI hLow i (clusterToUnit C w),
      zTilde_clusterToUnit_eq_mulVec, zTildeGt_clusterToUnit_eq_mulVec,
      Matrix.dotProduct_mulVec (cVec G Y β i) D, ← Matrix.mulVec_transpose, dotProduct_add,
      Matrix.dotProduct_mulVec (cVecGt G Y β βStar i) DgtLow, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec (cVecGt G Y β βStar i) Dgt, ← Matrix.mulVec_transpose,
      transpose_clusterTransformMatrixGt_mulVec_cVecGt]
    change (_ + (_ + _)) * (v ⬝ᵥ wTilde G C β i w) = _
    rw [← add_assoc, ← add_dotProduct, add_mul]
  have hexp : ∫ z, unitEst G Y (gcrMeasure C p) β i z ∂gcrMeasure C p =
      (Dᵀ *ᵥ cVec G Y β i + DgtLowᵀ *ᵥ cVecGt G Y β βStar i) ⬝ᵥ psiVec G C β i +
        xVecGt G C Y β βStar i ⬝ᵥ (clusterCrossDesignMatrix G C ν β βStar i *ᵥ v) := by
    rw [integral_gcrMeasure C p _, hfun, integral_add Integrable.of_finite Integrable.of_finite,
      integral_dotProduct_mul_dotProduct, integral_dotProduct_mul_dotProduct,
      ← clusterDesignMatrix_def, ← clusterCrossDesignMatrix_def, hWv]
  have hdiff_tte : Y i allTreat - Y i allControl =
      cVec G Y β i ⬝ᵥ thetaVec G β i + cVecGt G Y β βStar i ⬝ᵥ 1 := by
    rw [outcome_eq_dotProduct_add_gt (β := β) hNI hLow i allTreat,
      outcome_eq_dotProduct_add_gt (β := β) hNI hLow i allControl]
    have hsep : (cVec G Y β i ⬝ᵥ zTilde G β i allTreat +
          cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i allTreat) -
        (cVec G Y β i ⬝ᵥ zTilde G β i allControl +
          cVecGt G Y β βStar i ⬝ᵥ zTildeGt G β βStar i allControl) =
        cVec G Y β i ⬝ᵥ (zTilde G β i allTreat - zTilde G β i allControl) +
          cVecGt G Y β βStar i ⬝ᵥ
            (zTildeGt G β βStar i allTreat - zTildeGt G β βStar i allControl) := by
      rw [dotProduct_sub, dotProduct_sub]; ring
    rw [hsep]; congr 1
    · congr 1; ext S; simp only [Pi.sub_apply, zTilde_apply, thetaVec_apply]
      by_cases hS0 : S.1 = ∅
      · simp [hS0]
      · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS0,
          Finset.prod_eq_one fun _ _ ↦ by simp, Finset.prod_eq_zero hj (by simp), sub_zero]
    · congr 1; ext S; simp only [Pi.sub_apply, zTildeGt_apply, Pi.one_apply]
      obtain ⟨j, hj⟩ := Finset.card_pos.mp
        (Nat.zero_le β |>.trans_lt (mem_nbhdSubsetsGt_iff.mp S.2).2.1)
      rw [Finset.prod_eq_one fun _ _ ↦ by simp, Finset.prod_eq_zero hj (by simp), sub_zero]
  have h1_split : DgtLow *ᵥ psiVec G C β i + Dgt *ᵥ 1 = 1 := by
    ext S; obtain ⟨hSN, hSgt, hSle⟩ := mem_nbhdSubsetsGt_iff.mp S.2
    have hSne : S.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (Nat.zero_le β |>.trans_lt hSgt))
    have hCne : clusterImage C S.1 ≠ ∅ := by simpa [clusterImage_eq_empty_iff] using hSne
    have hCsub : clusterImage C S.1 ⊆ clusterNbhd G C i := by
      rw [clusterImage_def, clusterNbhd_def, clusterImage_def]; exact Finset.image_subset_image hSN
    simp only [Pi.add_apply, mulVec, dotProduct, DgtLow, Dgt, clusterTransformMatrixGtLow_apply,
      clusterTransformMatrixGt_apply, psiVec_apply, Pi.one_apply, ite_mul, one_mul, zero_mul]
    by_cases hle : #(clusterImage C S.1) ≤ β
    · rw [Finset.sum_eq_single ⟨clusterImage C S.1, mem_clusterSubsets_iff.mpr ⟨hCsub, hle⟩⟩
          (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _))),
        Finset.sum_eq_zero fun U _ ↦ by
          have hgt := (mem_clusterSubsetsGt_iff.mp U.2).2.1
          simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ not_lt_of_ge hle (h ▸ hgt)]]
      simp [hCne]
    · have hmem : clusterImage C S.1 ∈ clusterSubsetsGt G C β βStar i :=
        mem_clusterSubsetsGt_iff.mpr
          ⟨hCsub, Nat.lt_of_not_le hle, (card_clusterImage_le C S.1).trans hSle⟩
      rw [Finset.sum_eq_zero fun U _ ↦ by
          have hUle := (mem_clusterSubsets_iff.mp U.2).2
          simp [show clusterImage C S.1 ≠ U.1 from fun h ↦ hle (h ▸ hUle)],
        Finset.sum_eq_single ⟨clusterImage C S.1, hmem⟩
          (fun U _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
  have h1_dot : cVec G Y β i ⬝ᵥ thetaVec G β i = (Dᵀ *ᵥ cVec G Y β i) ⬝ᵥ psiVec G C β i := by
    rw [thetaVec_eq_mulVec_psiVec G C β i, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2_dot : cVecGt G Y β βStar i ⬝ᵥ 1 =
      (DgtLowᵀ *ᵥ cVecGt G Y β βStar i) ⬝ᵥ psiVec G C β i + xVecGt G C Y β βStar i ⬝ᵥ 1 := by
    rw [← h1_split, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_clusterTransformMatrixGt_mulVec_cVecGt]
  rw [hexp, hdiff_tte, h1_dot, h2_dot, add_dotProduct, dotProduct_sub]; ring

omit [Fintype V] [DecidableEq V] in
private lemma prod_ite_eq_mem_card_eq {U : Finset (Finset V)} {β : ℕ} (f : ℕ → ℝ) :
    (∑ X ∈ U.powerset.filter (fun X ↦ #X ≤ β), f #X) =
      ∑ k ∈ Finset.range (β + 1), ((#U).choose k : ℝ) * f k := by
  classical
  have hbi : U.powerset.filter (fun X ↦ #X ≤ β) =
      (Finset.range (β + 1)).biUnion (fun k ↦ U.powersetCard k) := by
    ext X; simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hXU, hk⟩
      exact Finset.mem_biUnion.mpr ⟨#X, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        Finset.mem_powersetCard.mpr ⟨hXU, rfl⟩⟩
    · intro hX
      rcases Finset.mem_biUnion.mp hX with ⟨k, hk, hXk⟩
      rcases Finset.mem_powersetCard.mp hXk with ⟨hXU, rfl⟩
      exact ⟨hXU, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun X hX ↦ by rw [(Finset.mem_powersetCard.mp hX).2]),
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  · intro k₁ _ k₂ _ hne s hs₁ hs₂ x hx
    exact absurd (((Finset.mem_powersetCard.mp (hs₁ hx)).2).symm.trans
      (Finset.mem_powersetCard.mp (hs₂ hx)).2) hne

/-- Closed-form binomial expansion of the cross-order product entry (`eq:mat_times_psi_1`,
`a1_proof_details.tex:39`) showing dependence solely on `#U.1`. -/
theorem clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_eq_sum_choose
    (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition (Finset.univ : Finset V))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β βStar : ℕ) (i : V)
    (U : clusterSubsetsGt G C β βStar i) :
    (clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i *ᵥ
        ((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ
          psiVec G C β i)) U =
      p ^ #U.1 * ∑ k ∈ Finset.range (β + 1),
        ((#U.1).choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k) := by
  rw [clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_apply G C hp0 hp1]
  have hUsub : U.1 ⊆ clusterNbhd G C i := (mem_clusterSubsetsGt_iff.mp U.2).1
  have hflt : (clusterSubsets G C β i).filter (fun X ↦ X ⊆ U.1) =
      U.1.powerset.filter (fun X ↦ #X ≤ β) := by
    ext X; simp only [Finset.mem_filter, mem_clusterSubsets_iff, Finset.mem_powerset]
    exact ⟨fun ⟨⟨_, hXle⟩, hXU⟩ ↦ ⟨hXU, hXle⟩, fun ⟨hXU, hXle⟩ ↦ ⟨⟨hXU.trans hUsub, hXle⟩, hXU⟩⟩
  rw [hflt, prod_ite_eq_mem_card_eq (fun k ↦ ((1 - p) / p) ^ k - (-1 : ℝ) ^ k)]

private lemma weight_sum_choose_mem_Icc {p : ℝ} (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2)
    (m l : ℕ) :
    0 ≤ p ^ l * ∑ k ∈ Finset.range (m + 1),
        ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k)) ∧
      p ^ l * ∑ k ∈ Finset.range (m + 1),
        ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k)) ≤ 1 := by
  have hr_ge : (1 : ℝ) ≤ (1 - p) / p := by rw [one_le_div hp0]; linarith
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ (l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k) :=
    fun k ↦ mul_nonneg (Nat.cast_nonneg _) <| by
      have hpow : (1 : ℝ) ≤ ((1 - p) / p) ^ k := one_le_pow₀ hr_ge
      have hneg : (-1 : ℝ) ^ k ≤ 1 := by rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith
      linarith
  refine ⟨mul_nonneg (pow_nonneg hp0.le _) (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k), ?_⟩
  have hle_full : (∑ k ∈ Finset.range (m + 1),
        ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k))) ≤
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k)) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k ↦ (l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k))
      (Finset.range_mono (Nat.succ_le_succ (le_max_left m l))) fun k _ _ ↦ hterm_nonneg k
    have heq : (∑ k ∈ Finset.range (max m l + 1),
          ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k))) =
        ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right m l))) ?_
      intro k hk hkn; simp only [Finset.mem_range, not_lt] at hk hkn
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hkn)]
    exact hsub.trans_eq heq
  have hbin : (∑ k ∈ Finset.range (l + 1),
        ((l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k))) = (1 / p) ^ l - 0 ^ l := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * ((1 - p) / p) ^ k) =
        ((1 - p) / p + 1) ^ l := by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    have h2 : (∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * (-1 : ℝ) ^ k) = (-1 + 1) ^ l := by
      rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [h1, h2, show (1 - p) / p + 1 = 1 / p by field_simp [hp0.ne']; ring,
      show (-1 + 1 : ℝ) = 0 by ring]
  have hmul : p ^ l * ((1 / p) ^ l - 0 ^ l) ≤ 1 := by
    rw [mul_sub, ← mul_pow, mul_one_div_cancel hp0.ne', one_pow]
    linarith [mul_nonneg (pow_nonneg hp0.le l) (pow_nonneg (le_refl (0 : ℝ)) l)]
  exact (mul_le_mul_of_nonneg_left (hle_full.trans_eq hbin) (pow_nonneg hp0.le _)).trans hmul

/-- For `0 < p ≤ 1 / 2`, every entry of the cross-order weight vector lies in `[0, 1]`
(`a1_proof_details.tex:41-44`). -/
theorem clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_mem_Icc
    (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition (Finset.univ : Finset V))
    {p : ℝ} (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (β βStar : ℕ) (i : V)
    (U : clusterSubsetsGt G C β βStar i) :
    let wU := (clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i *ᵥ
        ((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ
          psiVec G C β i)) U
    0 ≤ wU ∧ wU ≤ 1 := by
  have hp1 : p < 1 := lt_of_le_of_lt hpHalf (by norm_num)
  rw [clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_eq_sum_choose G C hp0 hp1]
  exact weight_sum_choose_mem_Icc hp0 hpHalf β #U.1

/-- Unit-level bias bound chain for `GCR(C, p)` with `0 < p ≤ 1 / 2`: grouped cardinality bound,
`‖x_i^{>β}‖₁`, and `‖c_i^{>β}‖₁`. -/
theorem abs_unitBias_gcrMeasure_le {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (β βStar : ℕ) (i : V)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar) :
    |(∫ z, unitEst G Y (gcrMeasure C p) β i z ∂gcrMeasure C p) -
          (Y i allTreat - Y i allControl)| ≤
        ∑ l ∈ Finset.Icc (β + 1) βStar,
          |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
            xVecGt G C Y β βStar i U| ∧
      (∑ l ∈ Finset.Icc (β + 1) βStar,
          |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
            xVecGt G C Y β βStar i U|) ≤
        ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ∧
      ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ≤
        ‖WithLp.toLp 1 (cVecGt G Y β βStar i)‖ := by
  have hp1 : p < 1 := lt_of_le_of_lt hpHalf (by norm_num)
  let phi : ℕ → ℝ := fun l ↦
    p ^ l * ∑ k ∈ Finset.range (β + 1), (l.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k)
  have hmaps : Set.MapsTo (fun U : clusterSubsetsGt G C β βStar i ↦ #U.1)
      ((clusterSubsetsGt G C β βStar i).attach : Set (clusterSubsetsGt G C β βStar i))
      (Finset.Icc (β + 1) βStar) := fun U _ ↦ by
    have h := (mem_clusterSubsetsGt_iff.mp U.2).2; exact Finset.mem_Icc.mpr ⟨h.1, h.2⟩
  have h1 : |(∫ z, unitEst G Y (gcrMeasure C p) β i z ∂gcrMeasure C p) -
        (Y i allTreat - Y i allControl)| ≤
      ∑ l ∈ Finset.Icc (β + 1) βStar,
        |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
          xVecGt G C Y β βStar i U| := by
    rw [unitBias_gcrMeasure_eq_dotProduct_xVecGt C hp0 hp1 β βStar i hNI hLow, dotProduct]
    have hrew : (∑ U : clusterSubsetsGt G C β βStar i,
          xVecGt G C Y β βStar i U *
            (clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i *ᵥ
              ((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ
                psiVec G C β i) - 1) U) =
        ∑ U ∈ (clusterSubsetsGt G C β βStar i).attach,
          (phi #U.1 - 1) * xVecGt G C Y β βStar i U := by
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Pi.sub_apply, Pi.one_apply,
        clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_eq_sum_choose G C hp0 hp1]
      dsimp only [phi]; ring
    have hfib : (∑ U ∈ (clusterSubsetsGt G C β βStar i).attach,
          (phi #U.1 - 1) * xVecGt G C Y β βStar i U) =
        ∑ l ∈ Finset.Icc (β + 1) βStar,
          (phi l - 1) * ∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
            xVecGt G C Y β βStar i U := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (clusterSubsetsGt G C β βStar i).attach)
        (t := Finset.Icc (β + 1) βStar) (g := fun U ↦ #U.1)
        (fun U _ ↦ hmaps (Finset.mem_coe.mpr (Finset.mem_attach _ _)))
        (fun U ↦ (phi #U.1 - 1) * xVecGt G C Y β βStar i U)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2]
    rw [hrew, hfib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [abs_mul]
    have hphi : |phi l - 1| ≤ 1 := by
      have hm := weight_sum_choose_mem_Icc hp0 hpHalf β l
      exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    exact (mul_le_mul_of_nonneg_right hphi (abs_nonneg _)).trans_eq (one_mul _)
  have h2 : (∑ l ∈ Finset.Icc (β + 1) βStar,
        |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
          xVecGt G C Y β βStar i U|) ≤ ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ := by
    rw [PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs, Finset.univ_eq_attach]
    calc
      ∑ l ∈ Finset.Icc (β + 1) βStar,
          |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
            xVecGt G C Y β βStar i U|
          ≤ ∑ l ∈ Finset.Icc (β + 1) βStar,
              ∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
                |xVecGt G C Y β βStar i U| :=
            Finset.sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ U ∈ (clusterSubsetsGt G C β βStar i).attach, |xVecGt G C Y β βStar i U| :=
            Finset.sum_fiberwise_of_maps_to (s := (clusterSubsetsGt G C β βStar i).attach)
              (t := Finset.Icc (β + 1) βStar) (g := fun U ↦ #U.1)
              (fun U _ ↦ hmaps (Finset.mem_coe.mpr (Finset.mem_attach _ _)))
              (fun U ↦ |xVecGt G C Y β βStar i U|)
  exact ⟨h1, h2, norm_xVecGt_one_le_norm_cVecGt_one G C Y β βStar i⟩

/-- Population bias bound chain for `tteHat` under `GCR(C, p)` (`0 < p ≤ 1 / 2`,
`cor:gcr_bias_bound` and `a1_proof_details.tex:58-60`). -/
theorem abs_bias_tteHat_gcrMeasure_le {G : Digraph V} [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (β βStar : ℕ)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar) :
    |(∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p) - totalTreatmentEffect Y| ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ l ∈ Finset.Icc (β + 1) βStar,
          |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
            xVecGt G C Y β βStar i U| ∧
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ l ∈ Finset.Icc (β + 1) βStar,
          |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
            xVecGt G C Y β βStar i U| ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ∧
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (cVecGt G Y β βStar i)‖ := by
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1 : |(∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p) -
        totalTreatmentEffect Y| ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ l ∈ Finset.Icc (β + 1) βStar,
        |∑ U ∈ (clusterSubsetsGt G C β βStar i).attach.filter (fun U ↦ #U.1 = l),
          xVecGt G C Y β βStar i U| := by
    simp_rw [tteHat_def]
    rw [totalTreatmentEffect_def, integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn
    exact Finset.sum_le_sum fun i _ ↦
      (abs_unitBias_gcrMeasure_le C hp0 hpHalf β βStar i hNI hLow).1
  exact ⟨h1,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (abs_unitBias_gcrMeasure_le C hp0 hpHalf β βStar i hNI hLow).2.1) hn,
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (abs_unitBias_gcrMeasure_le C hp0 hpHalf β βStar i hNI hLow).2.2) hn⟩

/-- Uniform `ℓ¹` bound on `cVecGt` yields a uniform bound on the `GCR(C, p)` bias
(`0 < p ≤ 1 / 2`). -/
theorem abs_bias_tteHat_gcrMeasure_le_of_forall_le [Nonempty V] {G : Digraph V}
    [DecidableRel G.Adj] (C : Finpartition (Finset.univ : Finset V))
    {Y : V → (V → Bool) → ℝ} {p M : ℝ} (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) (β βStar : ℕ)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hM : ∀ i : V, ‖WithLp.toLp 1 (cVecGt G Y β βStar i)‖ ≤ M) :
    |(∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p) - totalTreatmentEffect Y| ≤ M := by
  have hchain := abs_bias_tteHat_gcrMeasure_le C hp0 hpHalf β βStar hNI hLow
  have hle := (hchain.1.trans hchain.2.1).trans hchain.2.2
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine hle.trans (le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hM i) (inv_nonneg.mpr hn_pos.le)) ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

private lemma xVecGt_bot_top_eq {n : ℕ} {Y : Fin n → (Fin n → Bool) → ℝ} {β βStar : ℕ} {i : Fin n}
    (hmc : ∀ S : Finset (Fin n), monomialCoeff (⊤ : Digraph (Fin n)) Y i S =
      if S = Finset.univ then 1 else 0)
    (U : clusterSubsetsGt (⊤ : Digraph (Fin n)) (⊥ : Finpartition Finset.univ) β βStar i) :
    xVecGt (⊤ : Digraph (Fin n)) (⊥ : Finpartition Finset.univ) Y β βStar i U =
      if U.1 = Finset.univ.image ({·}) then 1 else 0 := by
  have hin : inNbhd (⊤ : Digraph (Fin n)) i = Finset.univ := by ext j; simp [inNbhd_def]
  have hpart : ∀ j : Fin n, (⊥ : Finpartition (Finset.univ : Finset (Fin n))).part j = {j} :=
    fun j ↦ Finpartition.part_bot (Finset.mem_univ j)
  have hci : ∀ S : Finset (Fin n),
      clusterImage (⊥ : Finpartition (Finset.univ : Finset (Fin n))) S = S.image ({·}) :=
    fun S ↦ by ext K; simp [clusterImage_def, hpart]
  rw [← transpose_clusterTransformMatrixGt_mulVec_cVecGt, mulVec, dotProduct]
  simp only [transpose_apply, clusterTransformMatrixGt_apply, cVecGt_apply, hmc, hci]
  by_cases hU : U.1 = Finset.univ.image ({·})
  · have hmem : (Finset.univ : Finset (Fin n)) ∈ nbhdSubsetsGt (⊤ : Digraph (Fin n)) β βStar i :=
      mem_nbhdSubsetsGt_iff.mpr ⟨by rw [hin],
        by have := (mem_clusterSubsetsGt_iff.mp U.2).2.1
           rwa [hU, Finset.card_image_of_injective _ Finset.singleton_injective] at this,
        by have := (mem_clusterSubsetsGt_iff.mp U.2).2.2
           rwa [hU, Finset.card_image_of_injective _ Finset.singleton_injective] at this⟩
    rw [Finset.sum_eq_single ⟨Finset.univ, hmem⟩]
    · simp [hU]
    · intro S _ hS; simp [show S.1 ≠ Finset.univ from fun h ↦ hS (Subtype.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [Finset.sum_eq_zero fun S _ ↦ ?_, ite_eq_right_iff.mpr fun h ↦ absurd h hU]
    by_cases hS : S.1 = Finset.univ <;> simp [hS, Ne.symm hU]

private lemma unitBias_bot_top_of_mc_univ {n : ℕ} {Y : Fin n → (Fin n → Bool) → ℝ}
    {β : ℕ} (hβ : β < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {i : Fin n}
    (hNI : HasNeighborhoodInterference (⊤ : Digraph (Fin n)) Y)
    (hmc : ∀ S : Finset (Fin n), monomialCoeff (⊤ : Digraph (Fin n)) Y i S =
      if S = Finset.univ then 1 else 0) :
    (∫ z, unitEst (⊤ : Digraph (Fin n)) Y (gcrMeasure (⊥ : Finpartition Finset.univ) p) β i z
        ∂gcrMeasure (⊥ : Finpartition Finset.univ) p) - (Y i allTreat - Y i allControl) =
      p ^ n * ∑ k ∈ Finset.range (β + 1),
        (n.choose k : ℝ) * (((1 - p) / p) ^ k - (-1 : ℝ) ^ k) - 1 := by
  let G : Digraph (Fin n) := ⊤
  let C : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
  have hin : inNbhd G i = Finset.univ := by ext j; simp [inNbhd_def, G]
  have hLow : HasLowOrderInteractions G Y n :=
    hasLowOrderInteractions_iff.mpr fun _ S _ hgt ↦ by
      have hcard : #S ≤ n := (Finset.card_le_univ S).trans (by simp)
      omega
  have hpart : ∀ j : Fin n, C.part j = {j} := fun j ↦ Finpartition.part_bot (Finset.mem_univ j)
  have hci : ∀ S : Finset (Fin n), clusterImage C S = S.image ({·}) :=
    fun S ↦ by ext K; simp [clusterImage_def, hpart]
  have hmemU : (Finset.univ : Finset (Fin n)).image ({·}) ∈ clusterSubsetsGt G C β n i := by
    rw [mem_clusterSubsetsGt_iff, clusterNbhd_def, hin, hci]
    exact ⟨subset_rfl, by simpa [Finset.card_image_of_injective _ Finset.singleton_injective],
      by simp [Finset.card_image_of_injective _ Finset.singleton_injective]⟩
  rw [unitBias_gcrMeasure_eq_dotProduct_xVecGt C hp0 hp1 β n i hNI hLow, dotProduct,
    Finset.sum_eq_single ⟨Finset.univ.image ({·}), hmemU⟩]
  · rw [xVecGt_bot_top_eq hmc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, Pi.sub_apply,
      Pi.one_apply, clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_eq_sum_choose G C hp0 hp1,
      show #((Finset.univ : Finset (Fin n)).image ({·})) = n by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective]; simp]
  · intro U _ hU
    rw [xVecGt_bot_top_eq hmc, ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hU, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Erratum witness for `4_bias.tex` (`cor:gcr_bias_bound`): without `p ≤ 1 / 2`, the bias of
`tteHat` can strictly exceed `‖x_i^{>β}‖₁ = ‖c_i^{>β}‖₁ = 1` (`p = 9 / 10` on `Fin 3`,
giving `143 / 100 > 1`). -/
theorem not_bias_tteHat_gcrMeasure_le_of_p_gt_half :
    let G : Digraph (Fin 3) := ⊤
    let C : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
    let Y : Fin 3 → (Fin 3 → Bool) → ℝ :=
      fun _ z ↦ treatInd (z 0) * treatInd (z 1) * treatInd (z 2)
    HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 3 ∧ (∀ i : Fin 3, G.Adj i i) ∧
      (∀ i : Fin 3, ‖WithLp.toLp 1 (cVecGt G Y 1 3 i)‖ = 1) ∧
      (∀ i : Fin 3, ‖WithLp.toLp 1 (xVecGt G C Y 1 3 i)‖ = 1) ∧
      totalTreatmentEffect Y = 1 ∧
      |(∫ z, tteHat G Y (gcrMeasure C (9 / 10)) 1 z ∂gcrMeasure C (9 / 10)) -
        totalTreatmentEffect Y| = 143 / 100 := by
  intro G C Y
  have hin : ∀ i : Fin 3, inNbhd G i = Finset.univ := fun i ↦ by ext j; simp [inNbhd_def, G]
  have hNI : HasNeighborhoodInterference G Y :=
    hasNeighborhoodInterference_iff.mpr fun _ z₁ z₂ hz ↦ by
      rw [show z₁ = z₂ by ext j; exact hz j (by simp [G, mem_inNbhd_iff])]
  have hmc : ∀ (i : Fin 3) (S : Finset (Fin 3)),
      monomialCoeff G Y i S = if S = Finset.univ then 1 else 0 := fun i S ↦ by
    refine monomialCoeff_eq_of_outcome_eq_sum (c := fun T ↦ if T = Finset.univ then 1 else 0)
      (fun z ↦ ?_) (by rw [hin i]; exact Finset.subset_univ S)
    rw [hin i, Finset.sum_eq_single Finset.univ]
    · simp [Y, Fin.prod_univ_three, mul_assoc]
    · intro T _ hT; simp [hT]
    · intro h; exact False.elim (h (Finset.mem_powerset.mpr subset_rfl))
  have hLow : HasLowOrderInteractions G Y 3 :=
    hasLowOrderInteractions_iff.mpr fun i S _ hgt ↦ by
      have hcard : #S ≤ 3 := (Finset.card_le_univ S).trans (by simp)
      omega
  have hmc_norm : ∀ i : Fin 3, ‖WithLp.toLp 1 (cVecGt G Y 1 3 i)‖ = 1 := fun i ↦ by
    rw [PiLp.norm_eq_of_L1]; simp only [Real.norm_eq_abs, cVecGt_apply]
    have hmem : (Finset.univ : Finset (Fin 3)) ∈ nbhdSubsetsGt G 1 3 i :=
      mem_nbhdSubsetsGt_iff.mpr ⟨by rw [hin i], by simp, by simp⟩
    rw [Finset.sum_eq_single ⟨Finset.univ, hmem⟩]
    · simp [hmc i]
    · intro S _ hS; simp [hmc i, show S.1 ≠ Finset.univ from fun h ↦ hS (Subtype.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hpart : ∀ j : Fin 3, C.part j = {j} := fun j ↦ Finpartition.part_bot (Finset.mem_univ j)
  have hci : ∀ S : Finset (Fin 3), clusterImage C S = S.image ({·}) :=
    fun S ↦ by ext K; simp [clusterImage_def, hpart]
  have hx_norm : ∀ i : Fin 3, ‖WithLp.toLp 1 (xVecGt G C Y 1 3 i)‖ = 1 := fun i ↦ by
    rw [PiLp.norm_eq_of_L1]; simp only [Real.norm_eq_abs]
    dsimp only [G, C] at *
    simp_rw [xVecGt_bot_top_eq (β := 1) (βStar := 3) (hmc i)]
    have hmemU : (Finset.univ : Finset (Fin 3)).image ({·}) ∈ clusterSubsetsGt G C 1 3 i := by
      rw [mem_clusterSubsetsGt_iff, clusterNbhd_def, hin i, hci]
      exact ⟨subset_rfl, by simp [Finset.card_image_of_injective _ Finset.singleton_injective],
        by simp [Finset.card_image_of_injective _ Finset.singleton_injective]⟩
    rw [Finset.sum_eq_single ⟨Finset.univ.image ({·}), hmemU⟩]
    · simp
    · intro U _ hU; simp [show U.1 ≠ Finset.univ.image ({·}) from fun h ↦ hU (Subtype.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have htte : totalTreatmentEffect Y = 1 := by rw [totalTreatmentEffect_def]; simp [Y]
  have hbias_unit : ∀ i : Fin 3,
      (∫ z, unitEst G Y (gcrMeasure C (9 / 10)) 1 i z ∂gcrMeasure C (9 / 10)) -
        (Y i allTreat - Y i allControl) = 143 / 100 := fun i ↦ by
    rw [unitBias_bot_top_of_mc_univ (by norm_num) (by norm_num) (by norm_num) hNI (hmc i)]
    norm_num [Finset.sum_range_succ]
  have hbias_pop : |(∫ z, tteHat G Y (gcrMeasure C (9 / 10)) 1 z ∂gcrMeasure C (9 / 10)) -
      totalTreatmentEffect Y| = 143 / 100 := by
    simp_rw [tteHat_def]
    rw [totalTreatmentEffect_def, integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hbias_unit]; norm_num
  exact ⟨hNI, hLow, fun _ ↦ trivial, hmc_norm, hx_norm, htte, hbias_pop⟩

/-- Erratum witness for `4_bias.tex` (`eq:gcr_bias_bound`): a single unit's `‖c_i^{>β}‖₁` does
not bound `|E[tteHat] - TTE|` even when `0 < p ≤ 1 / 2` (`Fin 2`, `p = 1 / 3`,
`‖cVecGt 0‖₁ = 0 < 1 / 6 = |bias|`). -/
theorem not_bias_tteHat_gcrMeasure_le_single_unit_counterexample :
    let G : Digraph (Fin 2) := ⊤
    let C : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
    let Y : Fin 2 → (Fin 2 → Bool) → ℝ :=
      fun i z ↦ if i = 0 then 0 else treatInd (z 0) * treatInd (z 1)
    0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 1 / 2 ∧
      HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 2 ∧
      ‖WithLp.toLp 1 (cVecGt G Y 1 2 0)‖ = 0 ∧
      0 < |(∫ z, tteHat G Y (gcrMeasure C (1 / 3)) 1 z ∂gcrMeasure C (1 / 3)) -
        totalTreatmentEffect Y| := by
  intro G C Y
  have hin : ∀ i : Fin 2, inNbhd G i = Finset.univ := fun i ↦ by ext j; simp [inNbhd_def, G]
  have hNI : HasNeighborhoodInterference G Y :=
    hasNeighborhoodInterference_iff.mpr fun _ z₁ z₂ hz ↦ by
      rw [show z₁ = z₂ by ext j; exact hz j (by simp [G, mem_inNbhd_iff])]
  have hmc0 : ∀ S : Finset (Fin 2), monomialCoeff G Y 0 S = 0 := fun S ↦ by
    by_cases hS : S ⊆ inNbhd G 0
    · rw [monomialCoeff_of_subset Y 0 hS]
      exact Finset.sum_eq_zero fun T _ ↦ by simp [exposureCoeff_apply, Y]
    · exact monomialCoeff_of_not_subset Y 0 hS
  have hmc1 : ∀ S : Finset (Fin 2),
      monomialCoeff G Y 1 S = if S = Finset.univ then 1 else 0 := fun S ↦ by
    refine monomialCoeff_eq_of_outcome_eq_sum (c := fun T ↦ if T = Finset.univ then 1 else 0)
      (fun z ↦ ?_) (by rw [hin 1]; exact Finset.subset_univ S)
    rw [hin 1, Finset.sum_eq_single Finset.univ]
    · simp [Y, Fin.prod_univ_two]
    · intro T _ hT; simp [hT]
    · intro h; exact False.elim (h (Finset.mem_powerset.mpr subset_rfl))
  have hLow : HasLowOrderInteractions G Y 2 :=
    hasLowOrderInteractions_iff.mpr fun i S _ hgt ↦ by
      have hcard : #S ≤ 2 := (Finset.card_le_univ S).trans (by simp)
      omega
  have hc0 : ‖WithLp.toLp 1 (cVecGt G Y 1 2 0)‖ = 0 := by rw [PiLp.norm_eq_of_L1]; simp [hmc0]
  have hb0 : (∫ z, unitEst G Y (gcrMeasure C (1 / 3)) 1 0 z ∂gcrMeasure C (1 / 3)) -
      (Y 0 allTreat - Y 0 allControl) = 0 := by
    rw [unitBias_gcrMeasure_eq_dotProduct_xVecGt C (by norm_num) (by norm_num) 1 2 0 hNI hLow,
      dotProduct]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    have hx0 : xVecGt G C Y 1 2 0 U = 0 := by
      rw [← transpose_clusterTransformMatrixGt_mulVec_cVecGt, mulVec, dotProduct]
      exact Finset.sum_eq_zero fun S _ ↦ by simp [hmc0]
    rw [hx0, zero_mul]
  have hb1 : (∫ z, unitEst G Y (gcrMeasure C (1 / 3)) 1 1 z ∂gcrMeasure C (1 / 3)) -
      (Y 1 allTreat - Y 1 allControl) = -(1 / 3) := by
    rw [unitBias_bot_top_of_mc_univ (by norm_num) (by norm_num) (by norm_num) hNI hmc1]
    norm_num [Finset.sum_range_succ]
  have hbias_pos : 0 < |(∫ z, tteHat G Y (gcrMeasure C (1 / 3)) 1 z ∂gcrMeasure C (1 / 3)) -
      totalTreatmentEffect Y| := by
    simp_rw [tteHat_def]
    rw [totalTreatmentEffect_def, integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, ← mul_sub,
      ← Finset.sum_sub_distrib, Fin.sum_univ_two, hb0, hb1]
    norm_num
  exact ⟨by norm_num, by norm_num, hNI, hLow, hc0, hbias_pos⟩

end GCRBiasBounds

/-! ### Section 3.3 & Section 5.3: Horvitz–Thompson Equivalence and Remark 3 -/

section GCRHorvitzThompson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-order equivalence (`§3.3`): when every individual's cluster neighborhood has size at most
`β`, `tteHat` equals `tteHorvitzThompson` on `clusterToUnit C w` under `GCR(C, p)` (`0 < p < 1`). -/
theorem tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {β : ℕ} (hβ : ∀ i : V, #(clusterNbhd G C i) ≤ β)
    (w : C.parts → Bool) :
    tteHat G Y (gcrMeasure C p) β (clusterToUnit C w) =
      tteHorvitzThompson G Y (gcrMeasure C p) (clusterToUnit C w) := by
  rw [tteHat_gcrMeasure_eq_clusterTteHat G C Y hp0 hp1 β w, clusterTteHat_def,
    tteHorvitzThompson_gcrMeasure_eq G C Y hp0 hp1 w]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clusterUnitEst_def,
    pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde_factored G C hp0 hp1]
  congr 1
  have hfam : clusterSubsets G C β i = (clusterNbhd G C i).powerset := by
    ext U; simp only [mem_clusterSubsets_iff, Finset.mem_powerset]
    exact ⟨And.left, fun hU ↦ ⟨hU, (Finset.card_le_card hU).trans (hβ i)⟩⟩
  let term : Finset (Finset V) → ℝ := fun U ↦
    ((1 - p) ^ #U - (-p) ^ #U) * ∏ K ∈ U, (clusterTreat C w K - p) / (p * (1 - p))
  have hL := Finset.sum_coe_sort (clusterSubsets G C β i) term
  have hR : (∑ U : (clusterNbhd G C i).powerset, ((1 - p) ^ #U.1 - (-p) ^ #U.1) *
        ∏ K ∈ U.1.attach, (treatInd (w ⟨K.1,
          subset_parts_of_mem_clusterNbhd (Finset.mem_powerset.mp U.2 K.2)⟩) - p) /
            (p * (1 - p))) = ∑ U ∈ (clusterNbhd G C i).powerset, term U := by
    rw [← Finset.sum_coe_sort (clusterNbhd G C i).powerset term]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    dsimp only [term]; congr 1; rw [← Finset.prod_attach U.1]
    exact Finset.prod_congr rfl fun K _ ↦ by
      rw [clusterTreat_of_mem w
        (subset_parts_of_mem_clusterNbhd (Finset.mem_powerset.mp U.2 K.2))]
  change (∑ U : clusterSubsets G C β i, term U.1) = _
  rw [hL, hR, hfam]

/-- Specialization of `tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson` to
`maxInDegree G ≤ β`. -/
theorem tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson_of_maxInDegree_le
    {G : Digraph V} [DecidableRel G.Adj] {C : Finpartition (Finset.univ : Finset V)}
    (Y : V → (V → Bool) → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : ℕ}
    (hβ : maxInDegree G ≤ β) (w : C.parts → Bool) :
    tteHat G Y (gcrMeasure C p) β (clusterToUnit C w) =
      tteHorvitzThompson G Y (gcrMeasure C p) (clusterToUnit C w) :=
  tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson Y hp0 hp1
    (fun i ↦ (card_clusterNbhd_le_inDegree G C i).trans ((inDegree_le_maxInDegree G i).trans hβ)) w

/-- Almost-everywhere equivalence between `tteHat G Y (gcrMeasure C p) β` and
`tteHorvitzThompson G Y (gcrMeasure C p)` when `∀ i, #(clusterNbhd G C i) ≤ β` and `0 < p < 1`. -/
theorem tteHat_gcrMeasure_ae_eq_tteHorvitzThompson {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} (Y : V → (V → Bool) → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {β : ℕ} (hβ : ∀ i : V, #(clusterNbhd G C i) ≤ β) :
    tteHat G Y (gcrMeasure C p) β =ᵐ[gcrMeasure C p]
      tteHorvitzThompson G Y (gcrMeasure C p) := by
  rw [gcrMeasure_def]
  filter_upwards [ae_clusterToUnit_unitToCluster C (bernoulliClusterMeasure C p)] with z hz
  conv_lhs => rw [← hz, ← gcrMeasure_def]
  conv_rhs => rw [← hz, ← gcrMeasure_def]
  exact tteHat_gcrMeasure_clusterToUnit_eq_tteHorvitzThompson Y hp0 hp1 hβ (unitToCluster C z)

/-- Almost-everywhere equivalence between `tteHat G Y (gcrMeasure C p) β` and
`tteHorvitzThompson G Y (gcrMeasure C p)` when `maxInDegree G ≤ β` and `0 < p < 1`. -/
theorem tteHat_gcrMeasure_ae_eq_tteHorvitzThompson_of_maxInDegree_le
    {G : Digraph V} [DecidableRel G.Adj] {C : Finpartition (Finset.univ : Finset V)}
    (Y : V → (V → Bool) → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {β : ℕ}
    (hβ : maxInDegree G ≤ β) :
    tteHat G Y (gcrMeasure C p) β =ᵐ[gcrMeasure C p]
      tteHorvitzThompson G Y (gcrMeasure C p) :=
  tteHat_gcrMeasure_ae_eq_tteHorvitzThompson Y hp0 hp1
    (fun i ↦ (card_clusterNbhd_le_inDegree G C i).trans ((inDegree_le_maxInDegree G i).trans hβ))

/-- Core Bernoulli cluster product-expectation vanishing and covariance nonnegativity for Remark 3
(`rem:gcr_pi_better`, `a1_proof_details.tex:227-241`): whenever `0 < p < 1` and `#S' < #U'`,
`f₂` has expectation `0` and `0 ≤ covariance f₁ f₂ (bernoulliClusterMeasure C p)`. -/
theorem bernoulliClusterMeasure_prod_centered_cov_nonneg
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {S S' U U' : Finset (Finset V)} (hS : S ⊆ C.parts) (hS' : S' ⊆ C.parts)
    (hU : U ⊆ C.parts) (hU' : U' ⊆ C.parts) (hlt : #S' < #U') :
    let f₁ : (C.parts → Bool) → ℝ := fun w ↦
      (∏ K ∈ S, clusterTreat C w K) * ∏ K ∈ U, (clusterTreat C w K - p) / (p * (1 - p))
    let f₂ : (C.parts → Bool) → ℝ := fun w ↦
      (∏ K ∈ S', clusterTreat C w K) * ∏ K ∈ U', (clusterTreat C w K - p) / (p * (1 - p))
    ∫ w, f₂ w ∂bernoulliClusterMeasure C p = 0 ∧
      0 ≤ covariance f₁ f₂ (bernoulliClusterMeasure C p) := by
  intro f₁ f₂
  have hp_ne : p ≠ 0 := hp0.ne'
  have hp1_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  let g₂ : C.parts → Bool → ℝ := fun K b ↦
    (if K.1 ∈ S' then treatInd b else 1) *
      (if K.1 ∈ U' then (treatInd b - p) / (p * (1 - p)) else 1)
  have hf₂_prod : ∀ w : C.parts → Bool, f₂ w = ∏ K : C.parts, g₂ K (w K) := fun w ↦ by
    dsimp only [f₂, g₂]
    rw [Finset.prod_mul_distrib, prod_clusterTreat_eq_pi_id hS' w,
      prod_clusterTreat_eq_pi hU' (fun x ↦ (x - p) / (p * (1 - p))) w]
  have hint2 : ∫ w, f₂ w ∂bernoulliClusterMeasure C p = 0 := by
    simp_rw [hf₂_prod]; rw [integral_prod_bernoulliClusterMeasure C hp0.le hp1.le g₂]
    obtain ⟨K₀, hK₀U', hK₀S'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨K₀, hU' hK₀U'⟩) ?_
    dsimp only [g₂]; simp only [hK₀S', hK₀U', ↓reduceIte, treatInd_true, treatInd_false]
    field_simp [hp_ne, hp1_ne]; ring
  let g₁₂ : C.parts → Bool → ℝ := fun K b ↦
    (if K.1 ∈ S ∪ S' then treatInd b else 1) *
      ((if K.1 ∈ U then (treatInd b - p) / (p * (1 - p)) else 1) *
       (if K.1 ∈ U' then (treatInd b - p) / (p * (1 - p)) else 1))
  have hf₁₂_prod : ∀ w : C.parts → Bool, f₁ w * f₂ w = ∏ K : C.parts, g₁₂ K (w K) := fun w ↦ by
    dsimp only [f₁, f₂, g₁₂]
    calc
      ((∏ K ∈ S, clusterTreat C w K) * ∏ K ∈ U, (clusterTreat C w K - p) / (p * (1 - p))) *
          ((∏ K ∈ S', clusterTreat C w K) * ∏ K ∈ U', (clusterTreat C w K - p) / (p * (1 - p)))
          = (∏ K ∈ S ∪ S', clusterTreat C w K) *
              ((∏ K ∈ U, (clusterTreat C w K - p) / (p * (1 - p))) *
               (∏ K ∈ U', (clusterTreat C w K - p) / (p * (1 - p)))) := by
            rw [← prod_clusterTreat_mul_prod_clusterTreat]; ring
      _ = ∏ K : C.parts, g₁₂ K (w K) := by
            rw [prod_clusterTreat_eq_pi_id (Finset.union_subset hS hS') w,
              prod_clusterTreat_eq_pi hU (fun x ↦ (x - p) / (p * (1 - p))) w,
              prod_clusterTreat_eq_pi hU' (fun x ↦ (x - p) / (p * (1 - p))) w,
              ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hcov : 0 ≤ covariance f₁ f₂ (bernoulliClusterMeasure C p) := by
    rw [covariance_eq_sub (memLp_of_fintype _ 2) (memLp_of_fintype _ 2), hint2, mul_zero, sub_zero]
    change 0 ≤ ∫ w, f₁ w * f₂ w ∂bernoulliClusterMeasure C p
    simp_rw [hf₁₂_prod]; rw [integral_prod_bernoulliClusterMeasure C hp0.le hp1.le g₁₂]
    refine Finset.prod_nonneg fun K _ ↦ ?_
    dsimp only [g₁₂]
    by_cases hKS : K.1 ∈ S ∪ S' <;> by_cases hKU : K.1 ∈ U <;> by_cases hKU' : K.1 ∈ U'
    all_goals
      simp only [hKS, hKU, hKU', ↓reduceIte, treatInd_true, treatInd_false, mul_one, one_mul,
        zero_mul, mul_zero, add_zero]
    · rw [show p * ((1 - p) / (p * (1 - p)) * ((1 - p) / (p * (1 - p)))) = p⁻¹ by
        field_simp [hp_ne, hp1_ne]]; positivity
    · rw [show p * ((1 - p) / (p * (1 - p))) = 1 by field_simp [hp_ne, hp1_ne]]; positivity
    · rw [show p * ((1 - p) / (p * (1 - p))) = 1 by field_simp [hp_ne, hp1_ne]]; positivity
    · exact hp0.le
    · rw [show p * ((1 - p) / (p * (1 - p)) * ((1 - p) / (p * (1 - p)))) +
          (1 - p) * ((0 - p) / (p * (1 - p)) * ((0 - p) / (p * (1 - p)))) =
          (p * (1 - p))⁻¹ by field_simp [hp_ne, hp1_ne]; ring]; positivity
    · rw [show p * ((1 - p) / (p * (1 - p))) + (1 - p) * ((0 - p) / (p * (1 - p))) = 0 by
        field_simp [hp_ne, hp1_ne]; ring]
    · rw [show p * ((1 - p) / (p * (1 - p))) + (1 - p) * ((0 - p) / (p * (1 - p))) = 0 by
        field_simp [hp_ne, hp1_ne]; ring]
    · linarith
  exact ⟨hint2, hcov⟩

/-- Section 5.3 Remark 3 (`rem:gcr_pi_better`, `xVec` sign form): when `0 < p ≤ 1 / 2`, outcomes
have `β*`-order interactions with `β* ≤ β`, and `xVec` at order `β*` has constant sign,
`variance (tteHat G Y (gcrMeasure C p) β) ≤ variance (tteHorvitzThompson G Y (gcrMeasure C p))`. -/
theorem variance_tteHat_le_variance_tteHorvitzThompson_gcrMeasure_of_xVec_sign
    {G : Digraph V} [DecidableRel G.Adj] {C : Finpartition (Finset.univ : Finset V)}
    {Y : V → (V → Bool) → ℝ} {p : ℝ} (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) {β βStar : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hβ : βStar ≤ β)
    (hSign : (∀ i (U : clusterSubsets G C βStar i), 0 ≤ xVec G C Y βStar i U) ∨
      (∀ i (U : clusterSubsets G C βStar i), xVec G C Y βStar i U ≤ 0)) :
    variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
      variance (tteHorvitzThompson G Y (gcrMeasure C p)) (gcrMeasure C p) := by
  have hp1 : p < 1 := lt_of_le_of_lt hpHalf (by norm_num)
  let ν := bernoulliClusterMeasure C p
  let tte : (C.parts → Bool) → ℝ := fun w ↦ tteHat G Y (gcrMeasure C p) β (clusterToUnit C w)
  let ht : (C.parts → Bool) → ℝ :=
    fun w ↦ tteHorvitzThompson G Y (gcrMeasure C p) (clusterToUnit C w)
  let centProd : Finset (Finset V) → (C.parts → Bool) → ℝ :=
    fun U w ↦ ∏ K ∈ U, (clusterTreat C w K - p) / (p * (1 - p))
  let diff : (C.parts → Bool) → ℝ := fun w ↦
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i (clusterToUnit C w) *
      ∑ U ∈ (clusterNbhd G C i).powerset \ clusterSubsets G C β i,
        ((1 - p) ^ #U - (-p) ^ #U) * centProd U w
  have hht_eq : ht = tte + diff := by
    ext w; change tteHorvitzThompson G Y (gcrMeasure C p) (clusterToUnit C w) = tte w + diff w
    rw [tteHorvitzThompson_gcrMeasure_eq G C Y hp0 hp1 w]
    dsimp only [tte, diff]
    rw [tteHat_gcrMeasure_eq_clusterTteHat G C Y hp0 hp1 β w, clusterTteHat_def,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clusterUnitEst_def,
      pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde_factored G C hp0 hp1,
      ← mul_add]
    congr 1
    have hsub : clusterSubsets G C β i ⊆ (clusterNbhd G C i).powerset := fun U hU ↦
      Finset.mem_powerset.mpr (mem_clusterSubsets_iff.mp hU).1
    have hL : (∑ U : (clusterNbhd G C i).powerset,
          ((1 - p) ^ #U.1 - (-p) ^ #U.1) *
            ∏ K ∈ U.1.attach, (treatInd (w ⟨K.1,
              subset_parts_of_mem_clusterNbhd (Finset.mem_powerset.mp U.2 K.2)⟩) - p) /
                (p * (1 - p))) =
        ∑ U ∈ (clusterNbhd G C i).powerset, ((1 - p) ^ #U - (-p) ^ #U) * centProd U w := by
      rw [← Finset.sum_coe_sort (clusterNbhd G C i).powerset
        (fun U ↦ ((1 - p) ^ #U - (-p) ^ #U) * centProd U w)]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      dsimp only [centProd]; congr 1; rw [← Finset.prod_attach U.1]
      exact Finset.prod_congr rfl fun K _ ↦ by
        rw [clusterTreat_of_mem w
          (subset_parts_of_mem_clusterNbhd (Finset.mem_powerset.mp U.2 K.2))]
    have hR := Finset.sum_coe_sort (clusterSubsets G C β i)
      (fun U ↦ ((1 - p) ^ #U - (-p) ^ #U) * centProd U w)
    change _ = (∑ U : clusterSubsets G C β i, ((1 - p) ^ #U.1 - (-p) ^ #U.1) * centProd U.1 w) + _
    rw [hL, hR, ← Finset.sum_sdiff hsub, add_comm]
  have hvar_tte : variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) = variance tte ν := by
    nth_rw 2 [gcrMeasure_def]
    rw [ProbabilityTheory.variance_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable]; rfl
  have hvar_ht : variance (tteHorvitzThompson G Y (gcrMeasure C p)) (gcrMeasure C p) =
      variance ht ν := by
    nth_rw 2 [gcrMeasure_def]
    rw [ProbabilityTheory.variance_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable]; rfl
  rw [hvar_tte, hvar_ht, hht_eq, variance_add (memLp_of_fintype tte 2) (memLp_of_fintype diff 2)]
  have hg_nonneg : ∀ k : ℕ, 0 ≤ (1 - p) ^ k - (-p) ^ k := fun k ↦ by
    have hle : |(-p) ^ k| ≤ (1 - p) ^ k := by
      rw [abs_pow, abs_neg, abs_of_nonneg hp0.le]; exact pow_le_pow_left₀ hp0.le (by linarith) k
    linarith [(le_abs_self _).trans hle]
  let fTerm : Finset (Finset V) → Finset (Finset V) → (C.parts → Bool) → ℝ :=
    fun S U w ↦ (∏ K ∈ S, clusterTreat C w K) * centProd U w
  have htte_exp : tte = fun w ↦
      ∑ i : V, ∑ U : clusterSubsets G C β i, ∑ S : clusterSubsets G C βStar i,
        ((Fintype.card V : ℝ)⁻¹ * xVec G C Y βStar i S * ((1 - p) ^ #U.1 - (-p) ^ #U.1)) *
          fTerm S.1 U.1 w := by
    ext w; dsimp only [tte]
    rw [tteHat_gcrMeasure_eq_clusterTteHat G C Y hp0 hp1 β w, clusterTteHat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clusterUnitEst_def, outcome_clusterToUnit_eq_dotProduct_xVec C hNI hLow i w, dotProduct,
      pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde_factored G C hp0 hp1]
    simp_rw [wTilde_eq_prod_clusterTreat, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp only [fTerm, centProd]; ring
  have hdiff_exp : diff = fun w ↦
      ∑ i' : V, ∑ U' ∈ (clusterNbhd G C i').powerset \ clusterSubsets G C β i',
        ∑ S' : clusterSubsets G C βStar i',
          ((Fintype.card V : ℝ)⁻¹ * xVec G C Y βStar i' S' * ((1 - p) ^ #U' - (-p) ^ #U')) *
            fTerm S'.1 U' w := by
    ext w; dsimp only [diff]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [outcome_clusterToUnit_eq_dotProduct_xVec C hNI hLow i' w, dotProduct]
    simp_rw [wTilde_eq_prod_clusterTreat, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S' _ ↦ by dsimp only [fTerm, centProd]; ring
  have hcov_nonneg : 0 ≤ covariance tte diff ν := by
    rw [htte_exp, hdiff_exp,
      covariance_fun_sum_left' (fun _ _ ↦ memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [covariance_fun_sum_left' (fun _ _ ↦ memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    refine Finset.sum_nonneg fun U _ ↦ ?_
    rw [covariance_fun_sum_left' (fun _ _ ↦ memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    rw [covariance_fun_sum_right' (fun _ _ ↦ memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    refine Finset.sum_nonneg fun i' _ ↦ ?_
    rw [covariance_fun_sum_right' (fun _ _ ↦ memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    refine Finset.sum_nonneg fun U' hU' ↦ ?_
    rw [covariance_fun_sum_right' (fun _ _ ↦ memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    refine Finset.sum_nonneg fun S' _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have hU'mem := Finset.mem_sdiff.mp hU'
    have hlt : #S'.1 < #U' := by
      have h1 : #S'.1 ≤ βStar := (mem_clusterSubsets_iff.mp S'.2).2
      have h2 : β < #U' := by
        have hnot := hU'mem.2; rw [mem_clusterSubsets_iff, not_and, not_le] at hnot
        exact hnot (Finset.mem_powerset.mp hU'mem.1)
      omega
    have hcov_f := (bernoulliClusterMeasure_prod_centered_cov_nonneg C hp0 hp1
      ((mem_clusterSubsets_iff.mp S.2).1.trans (clusterNbhd_subset_parts G C i))
      ((mem_clusterSubsets_iff.mp S'.2).1.trans (clusterNbhd_subset_parts G C i'))
      ((mem_clusterSubsets_iff.mp U.2).1.trans (clusterNbhd_subset_parts G C i))
      ((Finset.mem_powerset.mp hU'mem.1).trans (clusterNbhd_subset_parts G C i')) hlt).2
    have hxx : 0 ≤ xVec G C Y βStar i S * xVec G C Y βStar i' S' := by
      rcases hSign with hpos | hneg
      · exact mul_nonneg (hpos i S) (hpos i' S')
      · exact mul_nonneg_of_nonpos_of_nonpos (hneg i S) (hneg i' S')
    have hscal : 0 ≤ ((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹) *
        (xVec G C Y βStar i S * xVec G C Y βStar i' S') *
        (((1 - p) ^ #U.1 - (-p) ^ #U.1) * ((1 - p) ^ #U' - (-p) ^ #U')) :=
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))) hxx)
        (mul_nonneg (hg_nonneg #U.1) (hg_nonneg #U'))
    rw [show ((Fintype.card V : ℝ)⁻¹ * xVec G C Y βStar i S * ((1 - p) ^ #U.1 - (-p) ^ #U.1)) *
          (((Fintype.card V : ℝ)⁻¹ * xVec G C Y βStar i' S' *
            ((1 - p) ^ #U' - (-p) ^ #U')) * covariance (fTerm S.1 U.1) (fTerm S'.1 U') ν) =
        (((Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹) *
          (xVec G C Y βStar i S * xVec G C Y βStar i' S') *
          (((1 - p) ^ #U.1 - (-p) ^ #U.1) * ((1 - p) ^ #U' - (-p) ^ #U'))) *
          covariance (fTerm S.1 U.1) (fTerm S'.1 U') ν by ring]
    exact mul_nonneg hscal hcov_f
  linarith [variance_nonneg diff ν]

/-- Section 5.3 Remark 3 (`rem:gcr_pi_better`): under `0 < p ≤ 1 / 2`, `β* ≤ β`, and constant sign
of `cVec G Y β i S` across all `i` and `S : nbhdSubsets G β i`,
`variance (tteHat G Y (gcrMeasure C p) β) ≤ variance (tteHorvitzThompson G Y (gcrMeasure C p))`. -/
theorem variance_tteHat_le_variance_tteHorvitzThompson_gcrMeasure
    {G : Digraph V} [DecidableRel G.Adj] {C : Finpartition (Finset.univ : Finset V)}
    {Y : V → (V → Bool) → ℝ} {p : ℝ} (hp0 : 0 < p) (hpHalf : p ≤ 1 / 2) {β βStar : ℕ}
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hβ : βStar ≤ β)
    (hSign : (∀ i (S : nbhdSubsets G β i), 0 ≤ cVec G Y β i S) ∨
      (∀ i (S : nbhdSubsets G β i), cVec G Y β i S ≤ 0)) :
    variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
      variance (tteHorvitzThompson G Y (gcrMeasure C p)) (gcrMeasure C p) := by
  have hxSign : (∀ i (U : clusterSubsets G C βStar i), 0 ≤ xVec G C Y βStar i U) ∨
      (∀ i (U : clusterSubsets G C βStar i), xVec G C Y βStar i U ≤ 0) := by
    rcases hSign with hpos | hneg
    · left; intro i U; rw [xVec_apply]
      refine Finset.sum_nonneg fun S hS ↦ ?_
      obtain ⟨hSN, hSle⟩ := mem_nbhdSubsets_iff.mp (Finset.mem_filter.mp hS).1
      simpa only [cVec_apply] using hpos i ⟨S, mem_nbhdSubsets_iff.mpr ⟨hSN, hSle.trans hβ⟩⟩
    · right; intro i U; rw [xVec_apply]
      refine Finset.sum_nonpos fun S hS ↦ ?_
      obtain ⟨hSN, hSle⟩ := mem_nbhdSubsets_iff.mp (Finset.mem_filter.mp hS).1
      simpa only [cVec_apply] using hneg i ⟨S, mem_nbhdSubsets_iff.mpr ⟨hSN, hSle.trans hβ⟩⟩
  exact variance_tteHat_le_variance_tteHorvitzThompson_gcrMeasure_of_xVec_sign
    hp0 hpHalf hNI hLow hβ hxSign

end GCRHorvitzThompson

end Papers.arxiv_2405_07979
