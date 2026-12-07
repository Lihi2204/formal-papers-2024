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

public import Papers.arxiv_2405_07979.ClusterDesign
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Data.Finset.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# Bernoulli Graph Cluster Randomization: Inverse Design Matrix and Closed-Form Estimator

Moment identities, Example 1 design-matrix verification, explicit cluster design matrix inverse,
cross-order matrix products, and the closed-form SNIPE-type pseudoinverse estimator for Bernoulli
graph cluster randomized designs `GCR(C, p)` from Section 3.2 and Appendix A.1 (`3_estimator.tex`,
`a1_proof_details.tex`).

## Main declarations

* `Papers.arxiv_2405_07979.integral_prod_bernoulliClusterMeasure`,
  `integral_prod_clusterTreat_bernoulli`, `clusterDesignMatrix_bernoulli_apply`,
  `clusterCrossDesignMatrix_bernoulli_apply`, `designMatrix_gcrMeasure_apply`,
  `example1_gcr_design_matrix` — Bernoulli cluster moments and design matrix examples.
* `Papers.arxiv_2405_07979.bernoulliClusterInv`,
  `clusterDesignMatrix_bernoulli_mul_bernoulliClusterInv`,
  `isUnit_clusterDesignMatrix_bernoulli`, `pinv_clusterDesignMatrix_bernoulli`,
  `pinv_designMatrix_gcrMeasure` — closed-form inverse of `E[w̃_i^β (w̃_i^β)ᵀ]` and
  unconditional `GCR(C, p)` pseudoinverse block normalization.
* `Papers.arxiv_2405_07979.clusterCrossDesignMatrix_bernoulli_mul_pinv_apply`,
  `clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_apply` — cross-order matrix product
  identities.
* `Papers.arxiv_2405_07979.pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde`,
  `pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde_factored`,
  `clusterUnitEst_bernoulli_eq`, `clusterTteHat_bernoulli_eq`,
  `tteHat_gcrMeasure_clusterToUnit_eq`, `tteHat_gcrMeasure_ae_eq`,
  `gammaParam_gcrMeasure_eq_clusterGammaParam` — closed-form SNIPE-type `GCR(C, p)` estimator.

## Source correspondence

* `3_estimator.tex` (`arXiv:2405.07979v5`):
  `ex:gcr_design_matrix_1`, `lem:gcr_pi_design`, `lem:pi_gcr_est_form`, `eq:gcr_bern_tte_hat`.
* `a1_proof_details.tex` (`arXiv:2405.07979v5`):
  `eq:pseudo_entry`, `eq:mat_prod_term`, `eq:mat_times_psi_1`.

## Formalization Notes

None in this module; for `0 < p < 1`, `clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i`
is invertible, so `pinv_designMatrix_gcrMeasure` holds unconditionally.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

/-! ### Bernoulli Cluster Moments and Example 1 -/

section BernoulliMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expectation of a product of independent cluster-coordinate functions under `Bern(p)^C`. -/
theorem integral_prod_bernoulliClusterMeasure (C : Finpartition (Finset.univ : Finset V))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : C.parts → Bool → ℝ) :
    ∫ w, (∏ K : C.parts, g K (w K)) ∂bernoulliClusterMeasure C p =
      ∏ K : C.parts, (p * g K true + (1 - p) * g K false) := by
  rw [bernoulliClusterMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl fun K _ ↦ integral_bernoulliBoolMeasure hp0 hp1 (g K)

/-- Under `Bern(p)^C`, the expectation of `∏_{K ∈ A} w_K` for `A ⊆ C.parts` is `p ^ #A`. -/
theorem integral_prod_clusterTreat_bernoulli (C : Finpartition (Finset.univ : Finset V))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A : Finset (Finset V)} (hA : A ⊆ C.parts) :
    ∫ w, (∏ K ∈ A, clusterTreat C w K) ∂bernoulliClusterMeasure C p = p ^ #A := by
  let g : C.parts → Bool → ℝ := fun K b ↦ if K.1 ∈ A then treatInd b else 1
  have hprod : ∀ w : C.parts → Bool, (∏ K ∈ A, clusterTreat C w K) =
      ∏ K : C.parts, g K (w K) := fun w ↦ by
    dsimp [g]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact (Finset.prod_bij (fun (K : C.parts) _ ↦ K.1)
      (fun K hK ↦ (Finset.mem_filter.mp hK).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun K hK ↦ ⟨⟨K, hA hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩)
      (fun K _ ↦ (clusterTreat_coe C w K).symm)).symm
  simp_rw [hprod]
  rw [integral_prod_bernoulliClusterMeasure C hp0 hp1 g]
  have hval : ∀ K : C.parts, p * g K true + (1 - p) * g K false =
      if K.1 ∈ A then p else 1 := fun K ↦ by
    dsimp [g]; by_cases hK : K.1 ∈ A <;> simp [hK]
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  exact Finset.card_bij (fun (K : C.parts) _ ↦ K.1)
    (fun K hK ↦ (Finset.mem_filter.mp hK).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun K hK ↦ ⟨⟨K, hA hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩)

/-- Entrywise formula `E[w̃_i^β (w̃_i^β)ᵀ]_{U, W} = p ^ |U ∪ W|` under `Bern(p)^C`. -/
theorem clusterDesignMatrix_bernoulli_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (β : ℕ) (i : V) (U W : clusterSubsets G C β i) :
    clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i U W = p ^ #(U.1 ∪ W.1) := by
  rw [clusterDesignMatrix_apply]
  simp_rw [wTilde_eq_prod_clusterTreat, prod_clusterTreat_mul_prod_clusterTreat]
  exact integral_prod_clusterTreat_bernoulli C hp0 hp1 (Finset.union_subset
    ((mem_clusterSubsets_iff.mp U.2).1.trans (clusterNbhd_subset_parts G C i))
    ((mem_clusterSubsets_iff.mp W.2).1.trans (clusterNbhd_subset_parts G C i)))

/-- Entrywise formula `E[w̃_i^{>β} (w̃_i^β)ᵀ]_{U, W} = p ^ |U ∪ W|` under `Bern(p)^C`. -/
theorem clusterCrossDesignMatrix_bernoulli_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (β βStar : ℕ) (i : V) (U : clusterSubsetsGt G C β βStar i) (W : clusterSubsets G C β i) :
    clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i U W =
      p ^ #(U.1 ∪ W.1) := by
  rw [clusterCrossDesignMatrix_apply]
  simp_rw [wTildeGt_eq_prod_clusterTreat, wTilde_eq_prod_clusterTreat,
    prod_clusterTreat_mul_prod_clusterTreat]
  exact integral_prod_clusterTreat_bernoulli C hp0 hp1 (Finset.union_subset
    ((mem_clusterSubsetsGt_iff.mp U.2).1.trans (clusterNbhd_subset_parts G C i))
    ((mem_clusterSubsets_iff.mp W.2).1.trans (clusterNbhd_subset_parts G C i)))

/-- Entrywise formula `E[z̃_i^β (z̃_i^β)ᵀ]_{S, T} = p ^ |C(S) ∪ C(T)|` under `GCR(C, p)`. -/
theorem designMatrix_gcrMeasure_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (β : ℕ) (i : V) (S T : nbhdSubsets G β i) :
    designMatrix G (gcrMeasure C p) β i S T =
      p ^ #(clusterImage C S.1 ∪ clusterImage C T.1) := by
  rw [gcrMeasure_def, designMatrix_map_clusterToUnit, clusterTransformMatrix_mul_transpose_apply,
    clusterDesignMatrix_bernoulli_apply G C hp0 hp1]

/-- Explicit `4 × 4` unit-randomization (`Fin 2`, `β = 2`) and `7 × 7` clustered (`Fin 3`,
`C = {{0, 1}, {2}}`, `β = 2`) design matrices and block heights `1, 3, 1, 2` under `GCR(C, p)`
for `0 ≤ p ≤ 1`. -/
theorem example1_gcr_design_matrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G₁ : Digraph (Fin 2)) [DecidableRel G₁.Adj] (hin₁ : inNbhd G₁ 0 = {0, 1})
    (G₂ : Digraph (Fin 3)) [DecidableRel G₂.Adj] (hin₂ : inNbhd G₂ 0 = {0, 1, 2}) :
    let C₁ : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
    let C₂ : Finpartition (Finset.univ : Finset (Fin 3)) :=
      { parts := {{0, 1}, {2}}, supIndep := by decide,
        sup_parts := by decide, bot_notMem := by decide }
    (#(nbhdSubsets G₁ 2 0) = 4 ∧
      ∀ S T : nbhdSubsets G₁ 2 0,
        designMatrix G₁ (gcrMeasure C₁ p) 2 0 S T = p ^ #(S.1 ∪ T.1)) ∧
    (#(nbhdSubsets G₂ 2 0) = 7 ∧
      blockHeight G₂ C₂ 2 0 ∅ = 1 ∧
      blockHeight G₂ C₂ 2 0 {{0, 1}} = 3 ∧
      blockHeight G₂ C₂ 2 0 {{2}} = 1 ∧
      blockHeight G₂ C₂ 2 0 {{0, 1}, {2}} = 2 ∧
      ∀ S T : nbhdSubsets G₂ 2 0,
        designMatrix G₂ (gcrMeasure C₂ p) 2 0 S T =
          p ^ #(clusterImage C₂ S.1 ∪ clusterImage C₂ T.1)) := by
  intro C₁ C₂
  have hpart₁ : C₁.part = fun x : Fin 2 ↦ ({x} : Finset (Fin 2)) :=
    funext fun x ↦ Finpartition.part_bot (Finset.mem_univ x)
  have hcard₁ : #(nbhdSubsets G₁ 2 0) = 4 := by rw [nbhdSubsets_def, hin₁]; decide
  have hmat₁ : ∀ S T : nbhdSubsets G₁ 2 0,
      designMatrix G₁ (gcrMeasure C₁ p) 2 0 S T = p ^ #(S.1 ∪ T.1) := fun S T ↦ by
    rw [designMatrix_gcrMeasure_apply G₁ C₁ hp0 hp1, clusterImage_def, clusterImage_def, hpart₁,
      ← Finset.image_union, Finset.card_image_of_injective _ Finset.singleton_injective]
  have hnsub₂ : nbhdSubsets G₂ 2 0 = {∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}} := by
    rw [nbhdSubsets_def, hin₂]; decide
  have hcard₂ : #(nbhdSubsets G₂ 2 0) = 7 := by rw [hnsub₂]; decide
  have hp0' : C₂.part 0 = {0, 1} := C₂.part_eq_of_mem (by decide) (by decide)
  have hp1' : C₂.part 1 = {0, 1} := C₂.part_eq_of_mem (by decide) (by decide)
  have hp2' : C₂.part 2 = {2} := C₂.part_eq_of_mem (by decide) (by decide)
  have hci_0 : clusterImage C₂ {0} = {{0, 1}} := by simp [clusterImage_def, hp0']
  have hci_1 : clusterImage C₂ {1} = {{0, 1}} := by simp [clusterImage_def, hp1']
  have hci_01 : clusterImage C₂ {0, 1} = {{0, 1}} := by simp [clusterImage_def, hp0', hp1']
  have hci_2 : clusterImage C₂ {2} = {{2}} := by simp [clusterImage_def, hp2']
  have hci_02 : clusterImage C₂ {0, 2} = {{0, 1}, {2}} := by simp [clusterImage_def, hp0', hp2']
  have hci_12 : clusterImage C₂ {1, 2} = {{0, 1}, {2}} := by simp [clusterImage_def, hp1', hp2']
  refine ⟨⟨hcard₁, hmat₁⟩, hcard₂, blockHeight_empty G₂ C₂ 2 0, ?_, ?_, ?_,
    designMatrix_gcrMeasure_apply G₂ C₂ hp0 hp1 2 0⟩
  · simp only [blockHeight_def, hnsub₂, Finset.filter_insert, Finset.filter_singleton,
      clusterImage_empty, hci_0, hci_1, hci_01, hci_2, hci_02, hci_12]; decide
  · simp only [blockHeight_def, hnsub₂, Finset.filter_insert, Finset.filter_singleton,
      clusterImage_empty, hci_0, hci_1, hci_01, hci_2, hci_02, hci_12]; decide
  · simp only [blockHeight_def, hnsub₂, Finset.filter_insert, Finset.filter_singleton,
      clusterImage_empty, hci_0, hci_1, hci_01, hci_2, hci_02, hci_12]; decide

/-! ### Explicit Bernoulli Cluster Design Matrix Inverse -/

/-- Closed-form inverse of the Bernoulli cluster design matrix `E[w̃_i^β (w̃_i^β)ᵀ]`. -/
noncomputable def bernoulliClusterInv (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (p : ℝ) (β : ℕ) (i : V) :
    Matrix (clusterSubsets G C β i) (clusterSubsets G C β i) ℝ :=
  Matrix.of fun V_sub W_sub ↦ (-p⁻¹) ^ (#V_sub.1 + #W_sub.1) *
    ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub.1 ∪ W_sub.1 ⊆ X),
      (p / (1 - p)) ^ #X

lemma bernoulliClusterInv_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (p : ℝ) (β : ℕ) (i : V) :
    bernoulliClusterInv G C p β i =
      Matrix.of fun V_sub W_sub ↦ (-p⁻¹) ^ (#V_sub.1 + #W_sub.1) *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub.1 ∪ W_sub.1 ⊆ X),
          (p / (1 - p)) ^ #X := by rfl

@[simp]
theorem bernoulliClusterInv_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (p : ℝ) (β : ℕ) (i : V)
    (V_sub W_sub : clusterSubsets G C β i) :
    bernoulliClusterInv G C p β i V_sub W_sub = (-p⁻¹) ^ (#V_sub.1 + #W_sub.1) *
      ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub.1 ∪ W_sub.1 ⊆ X),
        (p / (1 - p)) ^ #X := by rfl

private lemma transpose_bernoulliClusterInv (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (p : ℝ) (β : ℕ) (i : V) :
    (bernoulliClusterInv G C p β i)ᵀ = bernoulliClusterInv G C p β i := by
  ext V_sub W_sub
  simp only [transpose_apply, bernoulliClusterInv_apply, add_comm #W_sub.1 #V_sub.1,
    Finset.union_comm W_sub.1 V_sub.1]

private lemma subset_mem_clusterSubsets {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition Finset.univ} {β : ℕ} {i : V} {A X : Finset (Finset V)}
    (hAX : A ⊆ X) (hX : X ∈ clusterSubsets G C β i) : A ∈ clusterSubsets G C β i := by
  obtain ⟨hXsub, hXle⟩ := mem_clusterSubsets_iff.mp hX
  exact mem_clusterSubsets_iff.mpr ⟨hAX.trans hXsub, (Finset.card_le_card hAX).trans hXle⟩

omit [Fintype V] in
private lemma prod_ite_mem_eq_pow_sdiff_mul {p : ℝ} (hp0 : p ≠ 0) (U A : Finset (Finset V)) :
    (∏ K ∈ A, (if K ∈ U then (-p⁻¹ : ℝ) else -1)) = p ^ #(A \ U) * (-p⁻¹) ^ #A := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert K A hKA ih =>
    rw [Finset.prod_insert hKA, ih, Finset.card_insert_of_notMem hKA]
    by_cases hKU : K ∈ U
    · simp only [hKU, ↓reduceIte, Finset.insert_sdiff_of_mem _ hKU, pow_succ]
      ring
    · have hKdiff : K ∉ A \ U := fun h ↦ hKA (Finset.mem_sdiff.mp h).1
      simp only [hKU, ↓reduceIte, Finset.insert_sdiff_of_notMem _ hKU,
        Finset.card_insert_of_notMem hKdiff, pow_succ]
      have hmul : p * (-p⁻¹) = -1 := by field_simp [hp0]
      calc (-1 : ℝ) * (p ^ #(A \ U) * (-p⁻¹) ^ #A)
          = p ^ #(A \ U) * (p * (-p⁻¹)) * (-p⁻¹) ^ #A := by rw [hmul]; ring
        _ = p ^ #(A \ U) * p * ((-p⁻¹) ^ #A * -p⁻¹) := by ring

private lemma sum_pow_union_mul_bernoulliClusterInv (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β : ℕ) (i : V) (U : Finset (Finset V)) (W : clusterSubsets G C β i) :
    (∑ V_sub : clusterSubsets G C β i,
      p ^ #(U ∪ V_sub.1) * bernoulliClusterInv G C p β i V_sub W) =
      (-p⁻¹) ^ #W.1 * p ^ #U *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ W.1 ⊆ X ∧ X ⊆ U), (-1 : ℝ) ^ #X := by
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  simp_rw [bernoulliClusterInv_apply]
  rw [Finset.sum_coe_sort (clusterSubsets G C β i) (fun V ↦
    p ^ #(U ∪ V) * ((-p⁻¹) ^ (#V + #W.1) *
      ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V ∪ W.1 ⊆ X), (p / (1 - p)) ^ #X))]
  have hinner : ∀ V ∈ clusterSubsets G C β i,
      p ^ #(U ∪ V) * ((-p⁻¹) ^ (#V + #W.1) *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V ∪ W.1 ⊆ X), (p / (1 - p)) ^ #X) =
      ∑ X ∈ clusterSubsets G C β i,
        if V ⊆ X ∧ W.1 ⊆ X then
          (-p⁻¹) ^ #W.1 * p ^ #U * (p / (1 - p)) ^ #X * (p ^ #(V \ U) * (-p⁻¹) ^ #V)
        else 0 := fun V _ ↦ by
    rw [Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    simp only [Finset.union_subset_iff]
    split_ifs with h
    · have hcard : #(U ∪ V) = #U + #(V \ U) := by
        have h1 := Finset.card_union_add_card_inter U V
        have h2 := Finset.card_sdiff_add_card_inter V U
        rw [Finset.inter_comm] at h2; omega
      rw [hcard, pow_add, pow_add]; ring
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have heval : ∀ X ∈ clusterSubsets G C β i,
      (∑ V ∈ clusterSubsets G C β i,
        if V ⊆ X ∧ W.1 ⊆ X then
          (-p⁻¹) ^ #W.1 * p ^ #U * (p / (1 - p)) ^ #X * (p ^ #(V \ U) * (-p⁻¹) ^ #V)
        else 0) =
      if W.1 ⊆ X ∧ X ⊆ U then (-p⁻¹) ^ #W.1 * p ^ #U * (-1 : ℝ) ^ #X else 0 := fun X hX ↦ by
    by_cases hWX : W.1 ⊆ X
    · simp_rw [and_iff_left hWX, ← Finset.sum_filter]
      have hflt : (clusterSubsets G C β i).filter (fun V ↦ V ⊆ X) = X.powerset := by
        ext V; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨And.right, fun hVX ↦ ⟨subset_mem_clusterSubsets hVX hX, hVX⟩⟩
      rw [hflt, ← Finset.mul_sum]
      simp_rw [← prod_ite_mem_eq_pow_sdiff_mul hp0' U]
      rw [← Finset.prod_add_one]
      by_cases hXU : X ⊆ U
      · have hprod : (∏ K ∈ X, ((if K ∈ U then (-p⁻¹ : ℝ) else -1) + 1)) =
            ((p - 1) / p) ^ #X := by
          have hKeq : ∀ K ∈ X, (if K ∈ U then (-p⁻¹ : ℝ) else -1) + 1 = (p - 1) / p :=
            fun K hKX ↦ by simp only [hXU hKX, ↓reduceIte]; field_simp [hp0']; ring
          rw [Finset.prod_congr rfl hKeq, Finset.prod_const]
        have hcancel : (p / (1 - p)) * ((p - 1) / p) = -1 := by field_simp [hp0', hp1']; ring
        simp only [hWX, hXU, and_self, ↓reduceIte, hprod]
        rw [mul_assoc ((-p⁻¹) ^ #W.1 * p ^ #U), ← mul_pow, hcancel]
      · obtain ⟨K, hKX, hKU⟩ := Finset.not_subset.mp hXU
        simp only [hXU, and_false, ↓reduceIte]
        rw [Finset.prod_eq_zero hKX (by simp [hKU]), mul_zero]
    · simp [hWX]
  rw [Finset.sum_congr rfl heval, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ by split_ifs <;> ring

/-- Right-inverse identity `E[w̃_i^β (w̃_i^β)ᵀ] * bernoulliClusterInv = 1` for `0 < p < 1`. -/
theorem clusterDesignMatrix_bernoulli_mul_bernoulliClusterInv (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i *
      bernoulliClusterInv G C p β i = 1 := by
  ext U W
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [clusterDesignMatrix_bernoulli_apply G C hp0.le hp1.le]
  rw [sum_pow_union_mul_bernoulliClusterInv G C hp0 hp1 β i U.1 W]
  by_cases hWU : W.1 ⊆ U.1
  · have hbij : (∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ W.1 ⊆ X ∧ X ⊆ U.1),
        (-1 : ℝ) ^ #X) = (-1 : ℝ) ^ #W.1 * ∑ Y ∈ (U.1 \ W.1).powerset, (-1 : ℝ) ^ #Y := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun X _ ↦ X \ W.1) ?_ ?_ ?_ ?_
      · intro X hX; rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hX).2.2 subset_rfl
      · intro X₁ hX₁ X₂ hX₂ hEq
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hX₁).2.1, hEq,
          Finset.union_sdiff_of_subset (Finset.mem_filter.mp hX₂).2.1]
      · intro Y hY
        have hYU : Y ⊆ U.1 \ W.1 := Finset.mem_powerset.mp hY
        have hWU_sub : W.1 ∪ Y ⊆ U.1 :=
          Finset.union_subset hWU (hYU.trans Finset.sdiff_subset)
        have hdisj : Disjoint Y W.1 :=
          Disjoint.mono_left hYU Finset.sdiff_disjoint
        refine ⟨W.1 ∪ Y, Finset.mem_filter.mpr
          ⟨subset_mem_clusterSubsets hWU_sub U.2, Finset.subset_union_left, hWU_sub⟩, ?_⟩
        rw [Finset.union_sdiff_cancel_left hdisj.symm]
      · intro X hX
        have hWX := (Finset.mem_filter.mp hX).2.1
        rw [← pow_add, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hWX]
    rw [hbij, Finset.sum_powerset_neg_one_pow_card_of_ring]
    simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases hUW : U = W
    · subst hUW; simp only [subset_rfl, ↓reduceIte, mul_one]
      have hc : (-p⁻¹) * p * (-1 : ℝ) = 1 := by field_simp [hp0.ne']
      calc (-p⁻¹) ^ #U.1 * p ^ #U.1 * (-1 : ℝ) ^ #U.1
          = ((-p⁻¹) * p * (-1 : ℝ)) ^ #U.1 := by rw [← mul_pow, ← mul_pow]
        _ = 1 := by rw [hc, one_pow]
    · have hnot : ¬ U.1 ⊆ W.1 := fun h ↦ hUW (Subtype.ext (Finset.Subset.antisymm h hWU))
      simp [hUW, hnot]
  · have hUW : U ≠ W := fun h ↦ hWU (h ▸ subset_rfl)
    simp only [hUW, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun X hX ↦
      False.elim (hWU ((Finset.mem_filter.mp hX).2.1.trans (Finset.mem_filter.mp hX).2.2))),
      mul_zero]

theorem bernoulliClusterInv_mul_clusterDesignMatrix_bernoulli (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    bernoulliClusterInv G C p β i *
      clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i = 1 := by
  have hM : (clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i)ᵀ =
      clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i :=
    (isHermitian_clusterDesignMatrix G C _ β i).eq
  rw [← transpose_bernoulliClusterInv G C p β i, ← hM, ← Matrix.transpose_mul,
    clusterDesignMatrix_bernoulli_mul_bernoulliClusterInv G C hp0 hp1, Matrix.transpose_one]

theorem isUnit_clusterDesignMatrix_bernoulli (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    IsUnit (clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i) :=
  ⟨⟨_, bernoulliClusterInv G C p β i,
    clusterDesignMatrix_bernoulli_mul_bernoulliClusterInv G C hp0 hp1 β i,
    bernoulliClusterInv_mul_clusterDesignMatrix_bernoulli G C hp0 hp1 β i⟩, rfl⟩

theorem inv_clusterDesignMatrix_bernoulli (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    (clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i)⁻¹ =
      bernoulliClusterInv G C p β i :=
  Matrix.inv_eq_right_inv (clusterDesignMatrix_bernoulli_mul_bernoulliClusterInv G C hp0 hp1 β i)

/-- Explicit entrywise pseudoinverse of `E[w̃_i^β (w̃_i^β)ᵀ]` under `Bern(p)^C` (`0 < p < 1`). -/
theorem pinv_clusterDesignMatrix_bernoulli (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    (clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv =
      bernoulliClusterInv G C p β i :=
  (isUnit_clusterDesignMatrix_bernoulli G C hp0 hp1 β i).pinv_eq_inv.trans
    (inv_clusterDesignMatrix_bernoulli G C hp0 hp1 β i)

/-- Unconditional block-normalized Moore–Penrose pseudoinverse formula for `GCR(C, p)` designs
with `0 < p < 1`. -/
theorem pinv_designMatrix_gcrMeasure (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    (designMatrix G (gcrMeasure C p) β i).pinv =
      clusterTransformMatrix G C β i * blockHeightInvDiag G C β i *
        (clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *
        blockHeightInvDiag G C β i * (clusterTransformMatrix G C β i)ᵀ := by
  rw [gcrMeasure_def]
  exact pinv_designMatrix_map_clusterToUnit_of_isUnit
    (isUnit_clusterDesignMatrix_bernoulli G C hp0 hp1 β i)

theorem pinv_designMatrix_gcrMeasure_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β : ℕ) (i : V) (S T : nbhdSubsets G β i) :
    (designMatrix G (gcrMeasure C p) β i).pinv S T =
      ((blockHeight G C β i (clusterImage C S.1) : ℝ) *
        (blockHeight G C β i (clusterImage C T.1) : ℝ))⁻¹ *
        bernoulliClusterInv G C p β i
          ⟨clusterImage C S.1, clusterImage_mem_clusterSubsets S⟩
          ⟨clusterImage C T.1, clusterImage_mem_clusterSubsets T⟩ := by
  rw [gcrMeasure_def, pinv_designMatrix_map_clusterToUnit_apply_of_isUnit
    (isUnit_clusterDesignMatrix_bernoulli G C hp0 hp1 β i),
    pinv_clusterDesignMatrix_bernoulli G C hp0 hp1]

/-! ### Cross-Order Matrix Products -/

/-- Entrywise cross-order product `E[w̃_i^{>β} (w̃_i^β)ᵀ] * E[w̃_i^β (w̃_i^β)ᵀ]†` under
`Bern(p)^C` for `0 < p < 1`. -/
theorem clusterCrossDesignMatrix_bernoulli_mul_pinv_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (β βStar : ℕ) (i : V) (U : clusterSubsetsGt G C β βStar i) (W : clusterSubsets G C β i) :
    (clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i *
      (clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv) U W =
      (-p⁻¹) ^ #W.1 * p ^ #U.1 *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ W.1 ⊆ X ∧ X ⊆ U.1), (-1 : ℝ) ^ #X := by
  rw [pinv_clusterDesignMatrix_bernoulli G C hp0 hp1, Matrix.mul_apply]
  simp_rw [clusterCrossDesignMatrix_bernoulli_apply G C hp0.le hp1.le]
  exact sum_pow_union_mul_bernoulliClusterInv G C hp0 hp1 β i U.1 W

omit [Fintype V] in
private lemma sum_powerset_erase_empty_neg_inv_pow {p : ℝ} (hp0 : p ≠ 0) (X : Finset (Finset V)) :
    (∑ W ∈ X.powerset.erase ∅, (-p⁻¹ : ℝ) ^ #W) = ((p - 1) / p) ^ #X - 1 := by
  have hsum : (∑ W ∈ X.powerset, (-p⁻¹ : ℝ) ^ #W) = ((p - 1) / p) ^ #X := by
    have h1 : (∑ W ∈ X.powerset, (-p⁻¹ : ℝ) ^ #W) = ∑ W ∈ X.powerset, ∏ _ ∈ W, (-p⁻¹ : ℝ) :=
      Finset.sum_congr rfl fun W _ ↦ (Finset.prod_const _).symm
    rw [h1, ← Finset.prod_add_one, Finset.prod_const]
    congr 1; field_simp [hp0]; ring
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset X), hsum, Finset.card_empty, pow_zero]

/-- Entrywise contrast product `E[w̃_i^{>β} (w̃_i^β)ᵀ] *ᵥ (E[w̃_i^β (w̃_i^β)ᵀ]† *ᵥ ψ_i^β)` under
`Bern(p)^C` for `0 < p < 1`. -/
theorem clusterCrossDesignMatrix_bernoulli_mulVec_pinv_psiVec_apply
    (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition Finset.univ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β βStar : ℕ) (i : V)
    (U : clusterSubsetsGt G C β βStar i) :
    (clusterCrossDesignMatrix G C (bernoulliClusterMeasure C p) β βStar i *ᵥ
      ((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ
        psiVec G C β i)) U =
      p ^ #U.1 * ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ X ⊆ U.1),
        (((1 - p) / p) ^ #X - (-1 : ℝ) ^ #X) := by
  rw [Matrix.mulVec_mulVec, mulVec, dotProduct]
  simp_rw [clusterCrossDesignMatrix_bernoulli_mul_pinv_apply G C hp0 hp1, psiVec_apply]
  rw [Finset.sum_coe_sort (clusterSubsets G C β i) (fun W ↦
    ((-p⁻¹) ^ #W * p ^ #U.1 *
      ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ W ⊆ X ∧ X ⊆ U.1), (-1 : ℝ) ^ #X) *
      if W = ∅ then 0 else 1)]
  have hrew : ∀ W ∈ clusterSubsets G C β i,
      ((-p⁻¹) ^ #W * p ^ #U.1 *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ W ⊆ X ∧ X ⊆ U.1), (-1 : ℝ) ^ #X) *
        (if W = ∅ then 0 else 1) =
      ∑ X ∈ clusterSubsets G C β i,
        if X ⊆ U.1 ∧ W ≠ ∅ ∧ W ⊆ X then p ^ #U.1 * (-1 : ℝ) ^ #X * (-p⁻¹) ^ #W else 0 :=
    fun W _ ↦ by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hW : W = ∅ <;> by_cases hWX : W ⊆ X <;> by_cases hXU : X ⊆ U.1 <;>
        simp [hW, hWX, hXU]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  by_cases hXU : X ⊆ U.1
  · simp only [hXU, true_and, ↓reduceIte]
    rw [← Finset.sum_filter]
    have hflt : (clusterSubsets G C β i).filter (fun W ↦ W ≠ ∅ ∧ W ⊆ X) =
        X.powerset.erase ∅ := by
      ext W; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨fun ⟨_, hne, hWX⟩ ↦ ⟨hne, hWX⟩,
        fun ⟨hne, hWX⟩ ↦ ⟨subset_mem_clusterSubsets hWX hX, hne, hWX⟩⟩
    rw [hflt, ← Finset.mul_sum, sum_powerset_erase_empty_neg_inv_pow hp0.ne', mul_assoc, mul_sub,
      mul_one, ← mul_pow]
    have hc : (-1 : ℝ) * ((p - 1) / p) = (1 - p) / p := by ring
    rw [hc]
  · simp [hXU]

/-! ### Closed-Form `GCR(C, p)` Pseudoinverse Estimator -/

/-- Closed-form SNIPE-type inner product `(E[w̃_i^β (w̃_i^β)ᵀ]† *ᵥ ψ_i^β) ⬝ᵥ w̃_i^β` under
`Bern(p)^C` for `0 < p < 1`. -/
theorem pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde
    (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition Finset.univ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) (w : C.parts → Bool) :
    (((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ psiVec G C β i) ⬝ᵥ
      wTilde G C β i w) =
      ∑ U : clusterSubsets G C β i,
        ((∏ K ∈ U.1, (clusterTreat C w K - p) / p) -
          (∏ K ∈ U.1, (clusterTreat C w K - p) / (p - 1))) := by
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  rw [pinv_clusterDesignMatrix_bernoulli G C hp0 hp1, dotProduct]
  simp_rw [mulVec, dotProduct, bernoulliClusterInv_apply, psiVec_apply,
    wTilde_eq_prod_clusterTreat]
  rw [Finset.sum_coe_sort (clusterSubsets G C β i) (fun V_sub ↦
    (∑ W_sub : clusterSubsets G C β i,
      ((-p⁻¹) ^ (#V_sub + #W_sub.1) *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub ∪ W_sub.1 ⊆ X),
          (p / (1 - p)) ^ #X) * if W_sub.1 = ∅ then 0 else 1) *
      ∏ K ∈ V_sub, clusterTreat C w K),
    Finset.sum_coe_sort (clusterSubsets G C β i) (fun X ↦
      (∏ K ∈ X, (clusterTreat C w K - p) / p) - (∏ K ∈ X, (clusterTreat C w K - p) / (p - 1)))]
  have houter : ∀ V_sub ∈ clusterSubsets G C β i,
      (∑ W_sub : clusterSubsets G C β i,
        ((-p⁻¹) ^ (#V_sub + #W_sub.1) *
           ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub ∪ W_sub.1 ⊆ X),
            (p / (1 - p)) ^ #X) * if W_sub.1 = ∅ then 0 else 1) *
        (∏ K ∈ V_sub, clusterTreat C w K) =
      ∑ X ∈ clusterSubsets G C β i,
        if V_sub ⊆ X then
          (p / (1 - p)) ^ #X * ((-p⁻¹) ^ #V_sub * ∏ K ∈ V_sub, clusterTreat C w K) *
            ∑ W_sub ∈ X.powerset.erase ∅, (-p⁻¹) ^ #W_sub
        else 0 := fun V_sub _ ↦ by
    rw [Finset.sum_coe_sort (clusterSubsets G C β i) (fun W_sub ↦
      ((-p⁻¹) ^ (#V_sub + #W_sub) *
        ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub ∪ W_sub ⊆ X),
          (p / (1 - p)) ^ #X) * if W_sub = ∅ then 0 else 1), Finset.sum_mul]
    have hW : ∀ W_sub ∈ clusterSubsets G C β i,
        ((-p⁻¹) ^ (#V_sub + #W_sub) *
          ∑ X ∈ (clusterSubsets G C β i).filter (fun X ↦ V_sub ∪ W_sub ⊆ X),
            (p / (1 - p)) ^ #X) * (if W_sub = ∅ then 0 else 1) *
          (∏ K ∈ V_sub, clusterTreat C w K) =
        ∑ X ∈ clusterSubsets G C β i,
          if V_sub ⊆ X ∧ W_sub ≠ ∅ ∧ W_sub ⊆ X then
            (p / (1 - p)) ^ #X * ((-p⁻¹) ^ #V_sub * ∏ K ∈ V_sub, clusterTreat C w K) *
              (-p⁻¹) ^ #W_sub
          else 0 := fun W_sub _ ↦ by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      simp only [Finset.union_subset_iff, pow_add]
      by_cases hV : V_sub ⊆ X <;> by_cases hW0 : W_sub = ∅ <;> by_cases hWX : W_sub ⊆ X <;>
        simp [hV, hW0, hWX]; ring
    rw [Finset.sum_congr rfl hW, Finset.sum_comm]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    by_cases hVX : V_sub ⊆ X
    · simp only [hVX, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hflt : (clusterSubsets G C β i).filter (fun W_sub ↦ W_sub ≠ ∅ ∧ W_sub ⊆ X) =
          X.powerset.erase ∅ := by
        ext W_sub; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
        exact ⟨fun ⟨_, hne, hWX⟩ ↦ ⟨hne, hWX⟩,
          fun ⟨hne, hWX⟩ ↦ ⟨subset_mem_clusterSubsets hWX hX, hne, hWX⟩⟩
      rw [hflt, ← Finset.mul_sum]
    · simp [hVX]
  rw [Finset.sum_congr rfl houter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [← Finset.sum_filter]
  have hfltV : (clusterSubsets G C β i).filter (fun V_sub ↦ V_sub ⊆ X) = X.powerset := by
    ext V_sub; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun hVX ↦ ⟨subset_mem_clusterSubsets hVX hX, hVX⟩⟩
  have hVsum : (∑ V_sub ∈ X.powerset, (-p⁻¹) ^ #V_sub * ∏ K ∈ V_sub, clusterTreat C w K) =
      ∏ K ∈ X, ((p - clusterTreat C w K) / p) := by
    have h1 : ∀ V_sub ∈ X.powerset,
        (-p⁻¹) ^ #V_sub * (∏ K ∈ V_sub, clusterTreat C w K) =
        ∏ K ∈ V_sub, (-p⁻¹ * clusterTreat C w K) := fun V_sub _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.sum_congr rfl h1, ← Finset.prod_add_one]
    refine Finset.prod_congr rfl fun K _ ↦ by field_simp [hp0']; ring
  rw [hfltV, sum_powerset_erase_empty_neg_inv_pow hp0', ← Finset.sum_mul, ← Finset.mul_sum, hVsum]
  have hterm1 : (p / (1 - p)) ^ #X * (∏ K ∈ X, (p - clusterTreat C w K) / p) *
      ((p - 1) / p) ^ #X = ∏ K ∈ X, (clusterTreat C w K - p) / p := by
    have hc : (p / (1 - p)) * ((p - 1) / p) = -1 := by field_simp [hp0', hp1']; ring
    calc (p / (1 - p)) ^ #X * (∏ K ∈ X, (p - clusterTreat C w K) / p) * ((p - 1) / p) ^ #X
        = ((p / (1 - p)) * ((p - 1) / p)) ^ #X * ∏ K ∈ X, (p - clusterTreat C w K) / p := by
          rw [mul_pow]; ring
      _ = (∏ K ∈ X, (-1 : ℝ)) * ∏ K ∈ X, (p - clusterTreat C w K) / p := by
          rw [hc, Finset.prod_const]
      _ = ∏ K ∈ X, (clusterTreat C w K - p) / p := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun K _ ↦ by ring
  have hterm2 : (p / (1 - p)) ^ #X * (∏ K ∈ X, (p - clusterTreat C w K) / p) * 1 =
      ∏ K ∈ X, (clusterTreat C w K - p) / (p - 1) := by
    have hp1'' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
    rw [mul_one, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun K _ ↦ by field_simp [hp0', hp1', hp1'']; ring
  rw [mul_sub, hterm1, hterm2]

/-- Factored representation `∑_U ((1 - p)^|U| - (-p)^|U|) ∏_{K ∈ U} (w_K - p) / (p (1 - p))`
for `0 < p < 1`. -/
theorem pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde_factored
    (G : Digraph V) [DecidableRel G.Adj] (C : Finpartition Finset.univ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) (w : C.parts → Bool) :
    (((clusterDesignMatrix G C (bernoulliClusterMeasure C p) β i).pinv *ᵥ psiVec G C β i) ⬝ᵥ
      wTilde G C β i w) =
      ∑ U : clusterSubsets G C β i, ((1 - p) ^ #U.1 - (-p) ^ #U.1) *
        ∏ K ∈ U.1, (clusterTreat C w K - p) / (p * (1 - p)) := by
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hp1'' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
  rw [pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde G C hp0 hp1]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [sub_mul, ← Finset.prod_const (1 - p), ← Finset.prod_mul_distrib,
    ← Finset.prod_const (-p), ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun K _ ↦ by field_simp [hp0', hp1']
  · refine Finset.prod_congr rfl fun K _ ↦ by field_simp [hp0', hp1', hp1'']; ring

theorem clusterUnitEst_bernoulli_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (Y : V → (V → Bool) → ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) (w : C.parts → Bool) :
    clusterUnitEst G C Y (bernoulliClusterMeasure C p) β i w =
      Y i (clusterToUnit C w) * ∑ U : clusterSubsets G C β i,
        ((∏ K ∈ U.1, (clusterTreat C w K - p) / p) -
          (∏ K ∈ U.1, (clusterTreat C w K - p) / (p - 1))) := by
  rw [clusterUnitEst_def,
    pinv_clusterDesignMatrix_bernoulli_mulVec_psiVec_dotProduct_wTilde G C hp0 hp1]

/-- Closed-form cluster-reduced estimator `clusterTteHat` under `Bern(p)^C` (`0 < p < 1`). -/
theorem clusterTteHat_bernoulli_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (Y : V → (V → Bool) → ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (w : C.parts → Bool) :
    clusterTteHat G C Y (bernoulliClusterMeasure C p) β w =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i (clusterToUnit C w) *
        ∑ U : clusterSubsets G C β i,
          ((∏ K ∈ U.1, (clusterTreat C w K - p) / p) -
            (∏ K ∈ U.1, (clusterTreat C w K - p) / (p - 1))) := by
  rw [clusterTteHat_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ clusterUnitEst_bernoulli_eq G C Y hp0 hp1 β i w

theorem tteHat_gcrMeasure_eq_clusterTteHat (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (Y : V → (V → Bool) → ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (w : C.parts → Bool) :
    tteHat G Y (gcrMeasure C p) β (clusterToUnit C w) =
      clusterTteHat G C Y (bernoulliClusterMeasure C p) β w := by
  rw [gcrMeasure_def]
  exact tteHat_map_clusterToUnit_of_isUnit Y
    (fun i ↦ isUnit_clusterDesignMatrix_bernoulli G C hp0 hp1 β i) w

/-- Closed-form SNIPE-type pseudoinverse estimator `tteHat` on cluster-constant assignments under
`GCR(C, p)` for `0 < p < 1`. -/
theorem tteHat_gcrMeasure_clusterToUnit_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (Y : V → (V → Bool) → ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (w : C.parts → Bool) :
    tteHat G Y (gcrMeasure C p) β (clusterToUnit C w) =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i (clusterToUnit C w) *
        ∑ U : clusterSubsets G C β i,
          ((∏ K ∈ U.1, (clusterTreat C w K - p) / p) -
            (∏ K ∈ U.1, (clusterTreat C w K - p) / (p - 1))) :=
  (tteHat_gcrMeasure_eq_clusterTteHat G C Y hp0 hp1 β w).trans
    (clusterTteHat_bernoulli_eq G C Y hp0 hp1 β w)

/-- Almost-everywhere closed-form representation of `tteHat` on `z ∼ GCR(C, p)` (`0 < p < 1`). -/
theorem tteHat_gcrMeasure_ae_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) (Y : V → (V → Bool) → ℝ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) :
    ∀ᵐ z ∂gcrMeasure C p,
      tteHat G Y (gcrMeasure C p) β z =
        clusterTteHat G C Y (bernoulliClusterMeasure C p) β (unitToCluster C z) := by
  rw [gcrMeasure_def]
  filter_upwards [ae_clusterToUnit_unitToCluster C (bernoulliClusterMeasure C p)] with z hz
  conv_lhs => rw [← hz, ← gcrMeasure_def]
  exact tteHat_gcrMeasure_eq_clusterTteHat G C Y hp0 hp1 β (unitToCluster C z)

/-- Equality of unit and cluster variance proxies `γ_i` under `GCR(C, p)` (`0 < p < 1`). -/
theorem gammaParam_gcrMeasure_eq_clusterGammaParam (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition Finset.univ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (β : ℕ) (i : V) :
    gammaParam G (gcrMeasure C p) β i =
      clusterGammaParam G C (bernoulliClusterMeasure C p) β i := by
  rw [gcrMeasure_def]
  exact gammaParam_map_clusterToUnit_of_isUnit
    (isUnit_clusterDesignMatrix_bernoulli G C hp0 hp1 β i)

end BernoulliMoments

end Papers.arxiv_2405_07979
