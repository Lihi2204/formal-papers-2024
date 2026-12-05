module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2402_03254.Defs

import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Papers.arxiv_2402_03254.EmpiricalL1

/-!
# Type-I Symmetric Conditional Priors: Variational Identity, Expectation, and Tail Bounds

This module formalizes under standard Lean axioms the core generalization guarantees obtained
from Type-I symmetric conditional priors in supervised $K$-class classification
(`\label{th:labelExpI}` of `main.tex`) on arbitrary feature and
hypothesis measurable spaces without standard-Borel restrictions. Data-dependent priors,
VC-dimension, and threshold-classifier applications live in
`Papers.arxiv_2402_03254.TypeIApplications`, and lossy Type-I bounds live in
`Papers.arxiv_2402_03254.TypeILossyBounds`.

## Main declarations

* `Papers.arxiv_2402_03254.expectedLabelKL`,
  `Papers.arxiv_2402_03254.iInf_typeIPriorSet_expectedLabelKL_eq_condMutualInfoJ`,
  `Papers.arxiv_2402_03254.condMutualInfoJ_le_mul_log_two`,
  `Papers.arxiv_2402_03254.condMutualInfoJ_ne_top`: variational equality between the infimum of
  expected label-conditioned KL divergence over $\mathcal{Q}_i$ and $I(\mathbf{J}; \hat{Y}^{2n}
  \mid Y^{2n})$, attained at `symmetrizeTypeI (condPredKernel μ alg pred)`.
* `Papers.arxiv_2402_03254.genError_expectation_le_of_isTypeISymmetric`,
  `Papers.arxiv_2402_03254.ereal_genError_expectation_le_of_isTypeISymmetric`,
  `Papers.arxiv_2402_03254.label_gen_bound_typeI`,
  `Papers.arxiv_2402_03254.label_gen_bound_typeI_iInf`,
  `Papers.arxiv_2402_03254.label_tail_bound_typeI`,
  `Papers.arxiv_2402_03254.label_tail_bound_typeI_real`: lossless in-expectation and
  high-probability generalization bounds under Type-I symmetric conditional priors.

## Source correspondence

* `\label{th:labelExpI}`, and `\label{pr:labelExpI}` in
  `main.tex`: `expectedLabelKL`,
  `iInf_typeIPriorSet_expectedLabelKL_eq_condMutualInfoJ`,
  `genError_expectation_le_of_isTypeISymmetric`, `label_gen_bound_typeI`,
  `label_gen_bound_typeI_iInf`, `label_tail_bound_typeI`, `label_tail_bound_typeI_real`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2402_03254

/-! ### 1. Variational Identity for Type-I Symmetric Conditional Priors -/

section VariationalIdentity
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]

/-- Expected conditional relative entropy
$\mathbb{E}_{\mathbf{Y}, \mathbf{Y}'}[D_{\mathrm{KL}}(P_{\hat{\mathbf{Y}}, \hat{\mathbf{Y}}' \mid
\mathbf{Y}, \mathbf{Y}'} \Vert \mathbf{Q})]$ of `condPredKernel μ alg pred` against `Q`. -/
def expectedLabelKL (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) : ℝ≥0∞ :=
  ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n))

theorem expectedLabelKL_def (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) :
    expectedLabelKL μ alg pred Q =
      ∫⁻ y2n, klDiv (condPredKernel μ alg pred y2n) (Q y2n) ∂(labelVecMeasure μ (2 * n)) := by
  rfl

private def rearrangedPredKernel (μ : Measure (X × Fin K)) (alg : Kernel (Fin n → X × Fin K) W)
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (y2n : Fin (2 * n) → Fin K) :
    Kernel (Fin n → Bool) (Fin (2 * n) → Fin K) where
  toFun j := (condPredKernel μ alg pred (permuteVec (swapPerm j) y2n)).map (permuteVec (swapPerm j))
  measurable' := measurable_of_countable _

private instance (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (y2n : Fin (2 * n) → Fin K) :
    IsMarkovKernel (rearrangedPredKernel μ alg pred y2n) where
  isProbabilityMeasure j := ⟨by
    change ((condPredKernel μ alg pred (permuteVec (swapPerm j) y2n)).map
      (permuteVec (swapPerm j))) Set.univ = 1
    rw [Measure.map_apply (measurable_permuteVec _) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩

private lemma uniformJMeasure_singleton (n : ℕ) (j : Fin n → Bool) :
    uniformJMeasure n {j} = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [uniformJMeasure_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton' (measurableSet_singleton j), one_div]
  simp [Fintype.card_pi]

private lemma snd_compProd_rearrangedPredKernel (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (y2n : Fin (2 * n) → Fin K) :
    (uniformJMeasure n ⊗ₘ rearrangedPredKernel μ alg pred y2n).snd =
      symmetrizeTypeI (condPredKernel μ alg pred) y2n := by
  ext s hs
  rw [Measure.snd_apply hs, Measure.compProd_apply (measurable_snd hs), lintegral_fintype,
    symmetrizeTypeI_apply]
  simp only [rearrangedPredKernel, Kernel.coe_mk, uniformJMeasure_singleton, smul_apply, sum_apply,
    smul_eq_mul, Finset.mul_sum, show ∀ j : Fin n → Bool, Prod.mk j ⁻¹' (Prod.snd ⁻¹' s) = s from
      fun _ ↦ rfl]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma klDiv_map_permuteVec {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (Fin m → α)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Equiv.Perm (Fin m)) :
    klDiv (μ.map (permuteVec π)) (ν.map (permuteVec π)) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν (measurable_permuteVec π)) ?_
  have h := klDiv_map_le (μ.map (permuteVec π)) (ν.map (permuteVec π)) (measurable_permuteVec π⁻¹)
  rwa [Measure.map_map (measurable_permuteVec π⁻¹) (measurable_permuteVec π),
    Measure.map_map (measurable_permuteVec π⁻¹) (measurable_permuteVec π),
    show (permuteVec π⁻¹ : (Fin m → α) → Fin m → α) ∘ permuteVec π = id by
      ext v i; simp, Measure.map_id, Measure.map_id] at h

private lemma mutualInfo_rearrangedPredKernel_eq_avg (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (y2n : Fin (2 * n) → Fin K) :
    mutualInfo (uniformJMeasure n ⊗ₘ rearrangedPredKernel μ alg pred y2n) =
      ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ j : Fin n → Bool,
        klDiv (rearrangedPredKernel μ alg pred y2n j)
          (symmetrizeTypeI (condPredKernel μ alg pred) y2n) := by
  rw [mutualInfo_def, Measure.fst_compProd, snd_compProd_rearrangedPredKernel,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right, lintegral_fintype]
  simp only [Kernel.const_apply, uniformJMeasure_singleton, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma expectedLabelKL_eq_condMutualInfoJ_add_of_isTypeISymmetric
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) :
    expectedLabelKL μ alg pred Q = condMutualInfoJ μ alg pred +
      ∫⁻ y2n, klDiv (symmetrizeTypeI (condPredKernel μ alg pred) y2n) (Q y2n)
        ∂(labelVecMeasure μ (2 * n)) := by
  have hpt : ∀ y2n : Fin (2 * n) → Fin K,
      ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ j : Fin n → Bool,
          klDiv (rearrangedPredKernel μ alg pred y2n j) (Q y2n) =
        mutualInfo (uniformJMeasure n ⊗ₘ rearrangedPredKernel μ alg pred y2n) +
          klDiv (symmetrizeTypeI (condPredKernel μ alg pred) y2n) (Q y2n) := fun y2n ↦ by
    have hgold := klDiv_fst_prod_eq_mutualInfo_add
      (uniformJMeasure n ⊗ₘ rearrangedPredKernel μ alg pred y2n) (Q y2n)
    rw [Measure.fst_compProd, snd_compProd_rearrangedPredKernel, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right, lintegral_fintype] at hgold
    rw [← hgold]
    simp only [Kernel.const_apply, uniformJMeasure_singleton, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hRHS : condMutualInfoJ μ alg pred +
      ∫⁻ y2n, klDiv (symmetrizeTypeI (condPredKernel μ alg pred) y2n) (Q y2n)
        ∂(labelVecMeasure μ (2 * n)) =
      ∫⁻ y2n, (((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ j : Fin n → Bool,
        klDiv (rearrangedPredKernel μ alg pred y2n j) (Q y2n)) ∂(labelVecMeasure μ (2 * n)) := by
    rw [condMutualInfoJ_def]
    change (∫⁻ y2n, mutualInfo (uniformJMeasure n ⊗ₘ rearrangedPredKernel μ alg pred y2n)
        ∂(labelVecMeasure μ (2 * n))) + _ = _
    rw [← lintegral_add_left (measurable_of_countable _)]
    exact lintegral_congr fun y2n ↦ (hpt y2n).symm
  rw [eq_comm, hRHS, lintegral_const_mul _ (measurable_of_countable _),
    lintegral_finsetSum _ fun _ _ ↦ measurable_of_countable _]
  have hj : ∀ j : Fin n → Bool,
      (∫⁻ y2n, klDiv (rearrangedPredKernel μ alg pred y2n j) (Q y2n)
        ∂(labelVecMeasure μ (2 * n))) = expectedLabelKL μ alg pred Q := fun j ↦ by
    have hterm : ∀ y2n : Fin (2 * n) → Fin K,
        klDiv (rearrangedPredKernel μ alg pred y2n j) (Q y2n) =
          klDiv (condPredKernel μ alg pred (permuteVec (swapPerm j) y2n))
            (Q (permuteVec (swapPerm j) y2n)) := fun y2n ↦ by
      have hQy : Q y2n = (Q (permuteVec (swapPerm j) y2n)).map (permuteVec (swapPerm j)) := by
        rw [isTypeISymmetric_iff_swapPerm.mp hQ j (permuteVec (swapPerm j) y2n),
          permuteVec_mul, swapPerm_mul_self, permuteVec_one]
      change klDiv ((condPredKernel μ alg pred (permuteVec (swapPerm j) y2n)).map
        (permuteVec (swapPerm j))) (Q y2n) = _
      rw [hQy, klDiv_map_permuteVec]
    simp_rw [hterm]
    have hinv : (labelVecMeasure μ (2 * n)).map (permuteVec (swapPerm j)) =
        labelVecMeasure μ (2 * n) := by
      rw [labelVecMeasure_def]
      exact map_permuteVec_pi_const (labelMarginal μ) (swapPerm j)
    rw [expectedLabelKL_def, ← hinv,
      lintegral_map (measurable_of_countable _) (measurable_permuteVec (swapPerm j)), hinv]
    simp_rw [permuteVec_mul, swapPerm_mul_self, permuteVec_one]
  simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- The symmetrized conditional prediction kernel achieves `condMutualInfoJ` exactly. -/
theorem expectedLabelKL_symmetrizeTypeI_eq_condMutualInfoJ
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    expectedLabelKL μ alg pred (symmetrizeTypeI (condPredKernel μ alg pred)) =
      condMutualInfoJ μ alg pred := by
  rw [expectedLabelKL_eq_condMutualInfoJ_add_of_isTypeISymmetric μ alg pred _
    (isTypeISymmetric_symmetrizeTypeI _)]
  simp only [klDiv_self, lintegral_zero, add_zero]

/-- Every Type-I symmetric Markov conditional prior upper-bounds `condMutualInfoJ`. -/
theorem condMutualInfoJ_le_expectedLabelKL_of_isTypeISymmetric
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) :
    condMutualInfoJ μ alg pred ≤ expectedLabelKL μ alg pred Q := by
  rw [expectedLabelKL_eq_condMutualInfoJ_add_of_isTypeISymmetric μ alg pred Q hQ]
  exact le_self_add

/-- Variational characterization of `condMutualInfoJ` as the infimum of `expectedLabelKL` over the
class `typeIPriorSet n (Fin K) (Fin K)` of Type-I symmetric Markov priors. -/
theorem iInf_typeIPriorSet_expectedLabelKL_eq_condMutualInfoJ
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    (⨅ Q ∈ typeIPriorSet n (Fin K) (Fin K), expectedLabelKL μ alg pred Q) =
      condMutualInfoJ μ alg pred := by
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le (symmetrizeTypeI (condPredKernel μ alg pred)) ?_
      (expectedLabelKL_symmetrizeTypeI_eq_condMutualInfoJ μ alg pred).le
    rw [mem_typeIPriorSet]
    exact ⟨inferInstance, isTypeISymmetric_symmetrizeTypeI _⟩
  · refine le_iInf₂ fun Q hQ ↦ ?_
    rw [mem_typeIPriorSet] at hQ
    let _ : IsMarkovKernel Q := hQ.1
    exact condMutualInfoJ_le_expectedLabelKL_of_isTypeISymmetric μ alg pred Q hQ.2

/-- Universal upper bound `condMutualInfoJ μ alg pred ≤ n * log 2` from the `2^n` support size of
`uniformJMeasure n`. -/
theorem condMutualInfoJ_le_mul_log_two (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    condMutualInfoJ μ alg pred ≤ (n : ℝ≥0∞) * ENNReal.ofReal (Real.log 2) := by
  have hpt : ∀ y2n : Fin (2 * n) → Fin K,
      mutualInfo (uniformJMeasure n ⊗ₘ rearrangedPredKernel μ alg pred y2n) ≤
        (n : ℝ≥0∞) * ENNReal.ofReal (Real.log 2) := fun y2n ↦ by
    rw [mutualInfo_rearrangedPredKernel_eq_avg]
    have hmix : symmetrizeTypeI (condPredKernel μ alg pred) y2n =
        uniformMixture (Finset.univ : Finset (Fin n → Bool))
          (fun j ↦ rearrangedPredKernel μ alg pred y2n j) := by
      ext s hs
      simp [symmetrizeTypeI_apply, uniformMixture_apply, rearrangedPredKernel, Fintype.card_pi]
    have hterm : ∀ j : Fin n → Bool,
        klDiv (rearrangedPredKernel μ alg pred y2n j)
            (symmetrizeTypeI (condPredKernel μ alg pred) y2n) ≤
          (n : ℝ≥0∞) * ENNReal.ofReal (Real.log 2) := fun j ↦ by
      rw [hmix]
      refine (klDiv_uniformMixture_self_le (Finset.mem_univ j)
        (fun _ _ ↦ inferInstance)).trans_eq ?_
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    calc ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ j : Fin n → Bool,
            klDiv (rearrangedPredKernel μ alg pred y2n j)
              (symmetrizeTypeI (condPredKernel μ alg pred) y2n)
        ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ _j : Fin n → Bool,
            ((n : ℝ≥0∞) * ENNReal.ofReal (Real.log 2)) :=
          mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ hterm j) _
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (Real.log 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← mul_assoc]
          rw [ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
  rw [condMutualInfoJ_def]
  exact (lintegral_mono hpt).trans_eq (by simp)

/-- `condMutualInfoJ` is always finite. -/
theorem condMutualInfoJ_ne_top (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] :
    condMutualInfoJ μ alg pred ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
    (condMutualInfoJ_le_mul_log_two μ alg pred)

end VariationalIdentity

/-! ### 2. Lossless In-Expectation and Tail Generalization Bounds for Type-I Priors -/

section LosslessTypeIBounds
variable {X W : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]

private def labelLossCoord {K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K) (i : Fin n) : ℝ :=
  (if y2n (idx₂ n i) ≠ yhat2n (idx₂ n i) then (1 : ℝ) else 0) -
    (if y2n (idx₁ n i) ≠ yhat2n (idx₁ n i) then (1 : ℝ) else 0)

private def labelLossDiff {K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, labelLossCoord y2n yhat2n i

private lemma abs_labelLossCoord_le_one {K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K) (i : Fin n) :
    |labelLossCoord y2n yhat2n i| ≤ 1 := by
  dsimp [labelLossCoord]
  split_ifs <;> norm_num

private lemma abs_labelLossDiff_le_one {K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K) :
    |labelLossDiff (n := n) y2n yhat2n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [labelLossDiff]
  · rw [labelLossDiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : |∑ i : Fin n, labelLossCoord y2n yhat2n i| ≤ (n : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ abs_labelLossCoord_le_one y2n yhat2n i).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'))

private lemma labelLossDiff_permuteVec_swapPerm {K : ℕ} (y2n yhat2n : Fin (2 * n) → Fin K)
    (j : Fin n → Bool) :
    labelLossDiff (permuteVec (swapPerm j) y2n) (permuteVec (swapPerm j) yhat2n) =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if j i then -labelLossCoord y2n yhat2n i else labelLossCoord y2n yhat2n i := by
  unfold labelLossDiff
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hj : j i <;> simp [labelLossCoord, hj]

@[fun_prop]
private lemma measurable_labelLossDiff {K : ℕ} :
    Measurable fun yyhat : (Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K) ↦
      labelLossDiff yyhat.1 yyhat.2 :=
  measurable_of_finite _

private lemma map_prodMap_swapPerm_compProd_eq {V U : Type*} [MeasurableSpace V] [MeasurableSpace U]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → U)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (j : Fin n → Bool) :
    ((Measure.pi fun _ : Fin (2 * n) ↦ ν) ⊗ₘ Q).map
        (Prod.map (permuteVec (swapPerm j)) (permuteVec (swapPerm j))) =
      (Measure.pi fun _ : Fin (2 * n) ↦ ν) ⊗ₘ Q := by
  let ν2n : Measure (Fin (2 * n) → V) := Measure.pi fun _ : Fin (2 * n) ↦ ν
  ext S hS
  have hm1 : Measurable (permuteVec (swapPerm j) : (Fin (2 * n) → V) → Fin (2 * n) → V) :=
    measurable_permuteVec _
  have hm2 : Measurable (permuteVec (swapPerm j) : (Fin (2 * n) → U) → Fin (2 * n) → U) :=
    measurable_permuteVec _
  rw [Measure.map_apply (hm1.prodMap hm2) hS,
    Measure.compProd_apply (hS.preimage (hm1.prodMap hm2)), Measure.compProd_apply hS]
  have hstep : ∀ v : Fin (2 * n) → V,
      Q v (Prod.mk v ⁻¹' (Prod.map (permuteVec (swapPerm j)) (permuteVec (swapPerm j)) ⁻¹' S)) =
        Q (permuteVec (swapPerm j) v) (Prod.mk (permuteVec (swapPerm j) v) ⁻¹' S) := fun v ↦ by
    have hpre : Prod.mk v ⁻¹'
        (Prod.map (permuteVec (swapPerm j)) (permuteVec (swapPerm j)) ⁻¹' S) =
        permuteVec (swapPerm j) ⁻¹' (Prod.mk (permuteVec (swapPerm j) v) ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply hm2 (measurable_prodMk_left hS),
      isTypeISymmetric_iff_swapPerm.mp hQ j v]
  simp_rw [hstep]
  have hinv : ν2n.map (permuteVec (swapPerm j)) = ν2n := map_permuteVec_pi_const ν (swapPerm j)
  rw [← lintegral_map (Q.measurable_kernel_prodMk_left hS) hm1, hinv]

private lemma integral_comp_labelLossDiff_compProd_le {V : Type*} [MeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] (proj : V → Fin K) (hproj : Measurable proj)
    (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) {B M : ℝ}
    (hbdd : ∀ x : ℝ, |x| ≤ 1 → |ϕ x| ≤ M)
    (hradem : ∀ d : Fin n → ℝ, (∀ i, |d i| ≤ 1) →
      ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Bool,
        ϕ ((n : ℝ)⁻¹ * ∑ i : Fin n, if j i then -d i else d i) ≤ B) :
    ∫ vu, ϕ (labelLossDiff (fun k ↦ proj (vu.1 k)) vu.2)
        ∂((Measure.pi fun _ : Fin (2 * n) ↦ ν) ⊗ₘ Q) ≤ B := by
  set P := (Measure.pi fun _ : Fin (2 * n) ↦ ν) ⊗ₘ Q
  let f : (Fin (2 * n) → V) × (Fin (2 * n) → Fin K) → ℝ :=
    fun vu ↦ ϕ (labelLossDiff (fun k ↦ proj (vu.1 k)) vu.2)
  have hf_meas : Measurable f :=
    hϕ.measurable.comp (measurable_labelLossDiff.comp
      ((measurable_pi_iff.mpr fun k ↦
        hproj.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk measurable_snd))
  have hf_int : Integrable f P := Integrable.of_bound hf_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun vu ↦ by
      rw [Real.norm_eq_abs]; exact hbdd _ (abs_labelLossDiff_le_one _ _))
  let T : (Fin n → Bool) → (Fin (2 * n) → V) × (Fin (2 * n) → Fin K) →
      (Fin (2 * n) → V) × (Fin (2 * n) → Fin K) :=
    fun j ↦ Prod.map (permuteVec (swapPerm j)) (permuteVec (swapPerm j))
  have hT_meas : ∀ j, Measurable (T j) := fun _ ↦
    (measurable_permuteVec _).prodMap (measurable_permuteVec _)
  have hfT_int : ∀ j, Integrable (f ∘ T j) P := fun j ↦ by
    have h := hf_int
    dsimp only [P] at h
    rw [← map_prodMap_swapPerm_compProd_eq ν Q hQ j] at h
    exact h.comp_measurable (hT_meas j)
  have hj_eq : ∀ j : Fin n → Bool, ∫ vu, f vu ∂P = ∫ vu, (f ∘ T j) vu ∂P := fun j ↦ by
    have hmap : P.map (T j) = P := map_prodMap_swapPerm_compProd_eq ν Q hQ j
    calc ∫ vu, f vu ∂P = ∫ vu, f vu ∂(P.map (T j)) := by rw [hmap]
      _ = ∫ vu, (f ∘ T j) vu ∂P :=
        integral_map (hT_meas j).aemeasurable (hmap.symm ▸ hf_int.aestronglyMeasurable)
  have hcard : (∑ _j : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by simp [Fintype.card_pi]
  have havg : ∫ vu, f vu ∂P = ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Bool, ∫ vu, (f ∘ T j) vu ∂P := by
    simp_rw [← hj_eq]
    rw [show (∑ _j : Fin n → Bool, ∫ vu, f vu ∂P) = (∑ _j : Fin n → Bool, (1 : ℝ)) * ∫ vu, f vu ∂P
      by rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one],
      hcard, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  change ∫ vu, f vu ∂P ≤ B
  rw [havg, ← integral_finsetSum _ fun j _ ↦ hfT_int j, ← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum _ fun j _ ↦ hfT_int j).const_mul _)
    (integrable_const B) fun vu ↦ ?_).trans_eq (by simp [P])
  have hpt : ∀ j : Fin n → Bool, (f ∘ T j) vu = ϕ ((n : ℝ)⁻¹ * ∑ i : Fin n,
      if j i then -labelLossCoord (fun k ↦ proj (vu.1 k)) vu.2 i
      else labelLossCoord (fun k ↦ proj (vu.1 k)) vu.2 i) := fun j ↦ by
    dsimp [f, T]
    have hcomm : (fun k ↦ proj (permuteVec (swapPerm j) vu.1 k)) =
        permuteVec (swapPerm j) (fun k ↦ proj (vu.1 k)) := by ext k; simp
    rw [hcomm, labelLossDiff_permuteVec_swapPerm]
  simp_rw [hpt]
  exact hradem _ fun i ↦ abs_labelLossCoord_le_one _ _ i

private lemma integral_exp_labelLossDiff_compProd_le {V : Type*} [MeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] (proj : V → Fin K) (hproj : Measurable proj)
    (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (hn : 0 < n) (lam : ℝ) :
    ∫ vu, Real.exp (lam * labelLossDiff (fun k ↦ proj (vu.1 k)) vu.2)
        ∂((Measure.pi fun _ : Fin (2 * n) ↦ ν) ⊗ₘ Q) ≤
      Real.exp (lam ^ 2 / (2 * (n : ℝ))) :=
  integral_comp_labelLossDiff_compProd_le ν proj hproj Q hQ
    (ϕ := fun x ↦ Real.exp (lam * x)) (by fun_prop) (M := Real.exp |lam|)
    (fun x hx ↦ by
      rw [Real.abs_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg lam) hx)))
    fun d hd ↦ by
      have hrew : ∀ j : Fin n → Bool,
          lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, if j i then -d i else d i) =
            (lam / (n : ℝ)) * ∑ i : Fin n, if j i then -d i else d i := fun _ ↦ by ring
      simp_rw [hrew]
      exact rademacher_exp_sum_le hn hd lam

private lemma integral_exp_sq_labelLossDiff_compProd_le {V : Type*} [MeasurableSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] (proj : V → Fin K) (hproj : Measurable proj)
    (Q : Kernel (Fin (2 * n) → V) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (hn : 0 < n) :
    ∫ vu, Real.exp (((2 * (n : ℝ) - 1) / 4) *
          (labelLossDiff (fun k ↦ proj (vu.1 k)) vu.2) ^ 2)
        ∂((Measure.pi fun _ : Fin (2 * n) ↦ ν) ⊗ₘ Q) ≤
      √(2 * (n : ℝ)) := by
  have ha0 : 0 ≤ (2 * (n : ℝ) - 1) / 4 := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    linarith
  exact integral_comp_labelLossDiff_compProd_le ν proj hproj Q hQ
    (ϕ := fun x ↦ Real.exp (((2 * (n : ℝ) - 1) / 4) * x ^ 2)) (by fun_prop)
    (M := Real.exp ((2 * (n : ℝ) - 1) / 4))
    (fun x hx ↦ by
      rw [Real.abs_exp]
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ha0 ((sq_le_one_iff_abs_le_one x).mpr hx)))
    fun _ hd ↦ rademacher_exp_sq_sum_le_sqrt_two_mul hn hd

private lemma integral_genError_eq_integral_labelLossDiff (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) =
      ∫ yyhat, labelLossDiff yyhat.1 yyhat.2
        ∂(labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred) := by
  let projX : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) → (Fin (2 * n) → X) × W :=
    fun q ↦ (concatVec (fun i ↦ (q.2.1 i).1) (fun i ↦ (q.1 i).1), q.2.2)
  let projY : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) → Fin (2 * n) → Fin K :=
    fun q ↦ concatVec (fun i ↦ (q.2.1 i).2) (fun i ↦ (q.1 i).2)
  let κX : Kernel ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) (Fin (2 * n) → Fin K) :=
    (predVecKernel pred).comap projX (by fun_prop)
  have : IsMarkovKernel κX := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  have hm_κ : Measurable fun q ↦
      (predVecKernel pred (projX q)).map fun yhat2n ↦ (projY q, yhat2n) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    rw [show (fun q ↦ ((predVecKernel pred (projX q)).map (fun yhat2n ↦ (projY q, yhat2n))) S) =
        fun q ↦ ∫⁻ yhat2n, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (projY q, yhat2n) ∂(κX q) by
      ext q
      have hp : Measurable fun yhat2n : Fin (2 * n) → Fin K ↦ (projY q, yhat2n) := by fun_prop
      rw [Measure.map_apply hp hS, Kernel.comap_apply, lintegral_indicator_const_comp hp hS,
        one_mul]]
    exact Measurable.lintegral_kernel_prod_right
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS.preimage (by fun_prop)))
  let η : Kernel ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W))
      ((Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K)) :=
    ⟨fun q ↦ (predVecKernel pred (projX q)).map fun yhat2n ↦ (projY q, yhat2n), hm_κ⟩
  have : IsMarkovKernel η := ⟨fun q ↦ ⟨by
    change ((predVecKernel pred (projX q)).map (fun yhat2n ↦ (projY q, yhat2n))) Set.univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hcomp : labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred =
      (ghostTrainModelMeasure μ alg ⊗ₘ η).snd := by
    rw [Measure.snd_compProd, compProd_condPredKernel_eq]; rfl
  have hint_prod : Integrable
      (fun p : ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) ×
          ((Fin (2 * n) → Fin K) × (Fin (2 * n) → Fin K)) ↦ labelLossDiff p.2.1 p.2.2)
      (ghostTrainModelMeasure μ alg ⊗ₘ η) :=
    Integrable.of_bound (measurable_labelLossDiff.comp measurable_snd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_labelLossDiff_le_one _ _)
  rw [hcomp, integral_genError_eq_integral_empiricalRisk_sub μ alg pred hn, Measure.snd,
    integral_map measurable_snd.aemeasurable Integrable.of_finite.aestronglyMeasurable,
    Measure.integral_compProd hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  change empiricalRisk pred q.1 q.2.2 - empiricalRisk pred q.2.1 q.2.2 =
    ∫ yhat, labelLossDiff yhat.1 yhat.2 ∂((predVecKernel pred (projX q)).map fun u ↦ (projY q, u))
  rw [integral_map (by fun_prop) Integrable.of_finite.aestronglyMeasurable,
    empiricalRisk_sub_eq_integral_predVecKernel]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [labelLossDiff, labelLossCoord, projY])

/-- In-expectation generalization bound for any fixed Type-I symmetric Markov conditional prior `Q`
with `expectedLabelKL μ alg pred Q ≠ ⊤`. -/
theorem genError_expectation_le_of_isTypeISymmetric (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (hfin : expectedLabelKL μ alg pred Q ≠ ⊤) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * (expectedLabelKL μ alg pred Q).toReal / (n : ℝ)) := by
  set G := ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg)
  set R := (expectedLabelKL μ alg pred Q).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_nonneg : 0 ≤ R := ENNReal.toReal_nonneg
  have hlam_bound : ∀ lam : ℝ, 0 < lam → lam * G - lam ^ 2 / (2 * (n : ℝ)) ≤ R := fun lam _ ↦ by
    let P₁ := labelVecMeasure μ (2 * n) ⊗ₘ condPredKernel μ alg pred
    let P₂ := labelVecMeasure μ (2 * n) ⊗ₘ Q
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := P₁) (ν := P₂)
      (f := fun yyhat ↦ lam * labelLossDiff yyhat.1 yyhat.2) Integrable.of_finite
      Integrable.of_finite
    have hkl : klDiv P₁ P₂ = expectedLabelKL μ alg pred Q := TauCeti.klDiv_compProd_right
    rw [hkl] at hdv
    have hdvr := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hdv
    have hint1 : (∫ yyhat, lam * labelLossDiff yyhat.1 yyhat.2 ∂P₁) = lam * G := by
      rw [integral_const_mul, ← integral_genError_eq_integral_labelLossDiff μ alg pred hn]
    have hmgf : ∫ yyhat, Real.exp (lam * labelLossDiff yyhat.1 yyhat.2) ∂P₂ ≤
        Real.exp (lam ^ 2 / (2 * (n : ℝ))) := by
      dsimp only [P₂]
      rw [labelVecMeasure_def]
      exact integral_exp_labelLossDiff_compProd_le (labelMarginal μ) id measurable_id Q hQ hn lam
    have hlog : Real.log (∫ yyhat, Real.exp (lam * labelLossDiff yyhat.1 yyhat.2) ∂P₂) ≤
        lam ^ 2 / (2 * (n : ℝ)) :=
      (Real.log_le_iff_le_exp (integral_exp_pos Integrable.of_finite)).mpr hmgf
    linarith
  rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
  · rw [← hR0, mul_zero, zero_div, Real.sqrt_zero]
    by_contra hG_pos
    push Not at hG_pos
    have h := hlam_bound ((n : ℝ) * G) (mul_pos hn_pos hG_pos)
    rw [← hR0] at h
    have hsq : ((n : ℝ) * G) * G - ((n : ℝ) * G) ^ 2 / (2 * (n : ℝ)) =
        (n : ℝ) * G ^ 2 / 2 := by field_simp; ring
    linarith [hsq, mul_pos hn_pos (sq_pos_of_pos hG_pos)]
  · let lam := √(2 * (n : ℝ) * R)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have h := hlam_bound lam hlam_pos
    have hlam_sq : lam ^ 2 = 2 * (n : ℝ) * R := Real.sq_sqrt (by positivity)
    have h1 : lam * G ≤ 2 * R := by
      have : lam ^ 2 / (2 * (n : ℝ)) = R := by rw [hlam_sq]; field_simp
      linarith
    have h2 : 2 * R = lam * √(2 * R / (n : ℝ)) := by
      dsimp [lam]
      rw [← Real.sqrt_mul (by positivity),
        show (2 * (n : ℝ) * R) * (2 * R / (n : ℝ)) = (2 * R) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    exact le_of_mul_le_mul_left (h1.trans_eq h2) hlam_pos

private lemma ennreal_rpow_half_eq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x) ^ (1 / 2 : ℝ) = ENNReal.ofReal (√x) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]

/-- Extended-real form of `genError_expectation_le_of_isTypeISymmetric`, valid unconditionally even
when `expectedLabelKL μ alg pred Q = ⊤`. -/
theorem ereal_genError_expectation_le_of_isTypeISymmetric (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) :
    ((∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) : ℝ) : EReal) ≤
      (((ENNReal.ofReal (2 / (n : ℝ)) * expectedLabelKL μ alg pred Q) ^ (1 / 2 : ℝ) : ℝ≥0∞) :
        EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases htop : expectedLabelKL μ alg pred Q = ⊤
  · have hc0 : ENNReal.ofReal (2 / (n : ℝ)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    rw [htop, ENNReal.mul_top hc0, ENNReal.top_rpow_of_pos (by norm_num), EReal.coe_ennreal_top]
    exact le_top
  · have hreal := genError_expectation_le_of_isTypeISymmetric μ alg pred hn Q hQ htop
    have hrew : ((ENNReal.ofReal (2 / (n : ℝ)) * expectedLabelKL μ alg pred Q) ^ (1 / 2 : ℝ) :
        ℝ≥0∞) = ENNReal.ofReal (√(2 * (expectedLabelKL μ alg pred Q).toReal / (n : ℝ))) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      rw [← ENNReal.ofReal_mul (by positivity), ennreal_rpow_half_eq_ofReal_sqrt (by positivity)]
      congr 2; ring
    rw [hrew, EReal.coe_ennreal_ofReal, max_eq_left (Real.sqrt_nonneg _), EReal.coe_le_coe_iff]
    exact hreal

/-- Lossless in-expectation generalization bound via `condMutualInfoJ`:
$\mathbb{E}_{S, W}[\mathrm{gen}(S, W)] \le \sqrt{2 I(\mathbf{J}; \hat{Y}^{2n} \mid Y^{2n}) / n}$. -/
theorem label_gen_bound_typeI (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * (condMutualInfoJ μ alg pred).toReal / (n : ℝ)) := by
  have hfin : expectedLabelKL μ alg pred (symmetrizeTypeI (condPredKernel μ alg pred)) ≠ ⊤ := by
    rw [expectedLabelKL_symmetrizeTypeI_eq_condMutualInfoJ]
    exact condMutualInfoJ_ne_top μ alg pred
  simpa [expectedLabelKL_symmetrizeTypeI_eq_condMutualInfoJ] using
    genError_expectation_le_of_isTypeISymmetric μ alg pred hn
      (symmetrizeTypeI (condPredKernel μ alg pred)) (isTypeISymmetric_symmetrizeTypeI _) hfin

/-- Infimum form of `label_gen_bound_typeI` over `typeIPriorSet n (Fin K) (Fin K)`. -/
theorem label_gen_bound_typeI_iInf (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * (⨅ Q ∈ typeIPriorSet n (Fin K) (Fin K),
        expectedLabelKL μ alg pred Q).toReal / (n : ℝ)) := by
  rw [iInf_typeIPriorSet_expectedLabelKL_eq_condMutualInfoJ]
  exact label_gen_bound_typeI μ alg pred hn

/-- Quadratic Rademacher moment generating function on `2n` predicted labels under a
data-dependent prior `Q`. -/
def quadRademacherMGF (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K))
    (s' s : Fin n → X × Fin K) : ℝ :=
  ∫ yhat2n, Real.exp (((2 * (n : ℝ) - 1) / 4) *
      (labelLossDiff (fun k ↦ ((concatVec s s') k).2) yhat2n) ^ 2) ∂(Q (concatVec s s'))

private lemma measurable_quadRademacherMGF_z
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q] :
    Measurable fun z2n : Fin (2 * n) → X × Fin K ↦
      ∫ yhat2n, Real.exp (((2 * (n : ℝ) - 1) / 4) *
        (labelLossDiff (fun k ↦ (z2n k).2) yhat2n) ^ 2) ∂(Q z2n) := by
  have heq : (fun z2n : Fin (2 * n) → X × Fin K ↦
      ∫ yhat2n, Real.exp (((2 * (n : ℝ) - 1) / 4) *
        (labelLossDiff (fun k ↦ (z2n k).2) yhat2n) ^ 2) ∂(Q z2n)) =
      fun z2n ↦ ∑ yhat2n : Fin (2 * n) → Fin K, (Q z2n).real {yhat2n} *
        Real.exp (((2 * (n : ℝ) - 1) / 4) * (labelLossDiff (fun k ↦ (z2n k).2) yhat2n) ^ 2) := by
    ext z2n; rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
  rw [heq]
  refine Finset.measurable_sum _ fun yhat2n _ ↦
    (ENNReal.measurable_toReal.comp (Q.measurable_coe (measurableSet_singleton yhat2n))).mul ?_
  exact Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_labelLossDiff.comp
    ((by fun_prop : Measurable fun z2n : Fin (2 * n) → X × Fin K ↦ fun k ↦ (z2n k).2).prodMk
      measurable_const)).pow_const 2))

lemma measurable_quadRademacherMGF
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q] :
    Measurable fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
      quadRademacherMGF Q ss'.1 ss'.2 :=
  (measurable_quadRademacherMGF_z Q).comp (measurable_concatVec.comp measurable_swap)

lemma one_le_quadRademacherMGF
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q] (hn : 0 < n)
    (s' s : Fin n → X × Fin K) : 1 ≤ quadRademacherMGF Q s' s := by
  have ha0 : 0 ≤ (2 * (n : ℝ) - 1) / 4 := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    linarith
  calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂(Q (concatVec s s')) := by simp
    _ ≤ quadRademacherMGF Q s' s :=
      integral_mono (integrable_const 1) Integrable.of_finite fun _ ↦
        Real.one_le_exp (mul_nonneg ha0 (sq_nonneg _))

private lemma integral_quadRademacherMGF_le (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (hn : 0 < n) :
    ∫ ss', quadRademacherMGF Q ss'.1 ss'.2 ∂((sampleMeasure μ n).prod (sampleMeasure μ n)) ≤
      √(2 * (n : ℝ)) := by
  let a : ℝ := (2 * (n : ℝ) - 1) / 4
  have ha0 : 0 ≤ a := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    dsimp [a]; linarith
  have h2n : ((sampleMeasure μ n).prod (sampleMeasure μ n)).map (fun ss' ↦ concatVec ss'.2 ss'.1) =
      Measure.pi fun _ : Fin (2 * n) ↦ μ := by
    change ((sampleMeasure μ n).prod (sampleMeasure μ n)).map
      ((fun p ↦ concatVec p.1 p.2) ∘ Prod.swap) = _
    rw [← Measure.map_map measurable_concatVec measurable_swap, Measure.prod_swap,
      sampleMeasure_def, map_concatVec_prod_pi]
  have hrew : (∫ ss', quadRademacherMGF Q ss'.1 ss'.2
      ∂((sampleMeasure μ n).prod (sampleMeasure μ n))) =
      ∫ z2n, (∫ yhat2n, Real.exp (a * (labelLossDiff (fun k ↦ (z2n k).2) yhat2n) ^ 2) ∂(Q z2n))
        ∂(Measure.pi fun _ : Fin (2 * n) ↦ μ) := by
    conv_rhs => rw [← h2n]
    exact (integral_map (measurable_concatVec.comp measurable_swap).aemeasurable
      (measurable_quadRademacherMGF_z Q).aestronglyMeasurable).symm
  rw [hrew]
  have hh_int : Integrable (fun zy : (Fin (2 * n) → X × Fin K) × (Fin (2 * n) → Fin K) ↦
      Real.exp (a * (labelLossDiff (fun k ↦ (zy.1 k).2) zy.2) ^ 2))
      ((Measure.pi fun _ : Fin (2 * n) ↦ μ) ⊗ₘ Q) :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_labelLossDiff.comp ((by fun_prop :
        Measurable fun zy : (Fin (2 * n) → X × Fin K) × (Fin (2 * n) → Fin K) ↦
          fun k ↦ (zy.1 k).2).prodMk measurable_snd)).pow_const 2))).aestronglyMeasurable
      (Real.exp a) (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ha0
          ((sq_le_one_iff_abs_le_one _).mpr (abs_labelLossDiff_le_one _ _))))
  rw [(Measure.integral_compProd hh_int).symm]
  exact integral_exp_sq_labelLossDiff_compProd_le μ Prod.snd measurable_snd Q hQ hn

lemma measure_quadRademacherMGF_ge_le (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
        {ss' | √(2 * (n : ℝ)) / t ≤ quadRademacherMGF Q ss'.1 ss'.2} ≤ t := by
  let P := (sampleMeasure μ n).prod (sampleMeasure μ n)
  let a : ℝ := (2 * (n : ℝ) - 1) / 4
  have ha0 : 0 ≤ a := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    dsimp [a]; linarith
  have hM_int : Integrable (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
      quadRademacherMGF Q ss'.1 ss'.2) P :=
    Integrable.of_bound (measurable_quadRademacherMGF Q).aestronglyMeasurable (Real.exp a)
      (Filter.Eventually.of_forall fun ss' ↦ by
        rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_quadRademacherMGF Q hn ss'.1 ss'.2))]
        exact (integral_mono Integrable.of_finite (integrable_const _) fun _ ↦
          Real.exp_le_exp.mpr (mul_le_of_le_one_right ha0
            ((sq_le_one_iff_abs_le_one _).mpr (abs_labelLossDiff_le_one _ _)))).trans_eq (by simp))
  have hc_pos : 0 < √(2 * (n : ℝ)) / t := div_pos (Real.sqrt_pos.mpr (by positivity)) ht
  have hnn : ∀ᵐ (ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K)) ∂P,
      0 ≤ quadRademacherMGF Q ss'.1 ss'.2 :=
    Filter.Eventually.of_forall fun ss' ↦
      zero_le_one.trans (one_le_quadRademacherMGF Q hn ss'.1 ss'.2)
  have hle : (√(2 * (n : ℝ)) / t) *
      P.real {ss' | √(2 * (n : ℝ)) / t ≤ quadRademacherMGF Q ss'.1 ss'.2} ≤
      (√(2 * (n : ℝ)) / t) * t :=
    ((mul_meas_ge_le_integral_of_nonneg hnn hM_int (√(2 * (n : ℝ)) / t)).trans
      (integral_quadRademacherMGF_le μ Q hQ hn)).trans_eq (div_mul_cancel₀ _ ht.ne').symm
  exact le_of_mul_le_mul_left hle hc_pos

lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f)
    (hbdd : ∀ a, |f a| ≤ 1) : (∫ a, f a ∂ν) ^ 2 ≤ ∫ a, (f a) ^ 2 ∂ν := by
  set m := ∫ a, f a ∂ν
  have hf_int : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hbdd a)
  have hf2_int : Integrable (fun a ↦ (f a) ^ 2) ν :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (sq_le_one_iff_abs_le_one _).mpr (hbdd a))
  have hvar : 0 ≤ ∫ a, ((f a) ^ 2 - 2 * m * f a) + m ^ 2 ∂ν :=
    (integral_nonneg (μ := ν) fun a ↦ sq_nonneg (f a - m)).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring))
  have h1 : ∫ a, ((f a) ^ 2 - 2 * m * f a) + m ^ 2 ∂ν =
      (∫ a, (f a) ^ 2 - 2 * m * f a ∂ν) + ∫ _ : α, m ^ 2 ∂ν :=
    integral_add (hf2_int.sub (hf_int.const_mul _)) (integrable_const (m ^ 2))
  have h2 : ∫ a, (f a) ^ 2 - 2 * m * f a ∂ν =
      (∫ a, (f a) ^ 2 ∂ν) - ∫ a, 2 * m * f a ∂ν :=
    integral_sub hf2_int (hf_int.const_mul _)
  rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hvar
  nlinarith

lemma empiricalRisk_sub_sq_le_klDiv_add_log
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hn : 0 < n) (s' s : Fin n → X × Fin K) (w : W)
    (hfin : klDiv (predVecKernel pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), w))
        (Q (concatVec s s')) ≠ ⊤) :
    ((2 * (n : ℝ) - 1) / 4) * (empiricalRisk pred s' w - empiricalRisk pred s w) ^ 2 ≤
      (klDiv (predVecKernel pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), w))
          (Q (concatVec s s'))).toReal +
        Real.log (quadRademacherMGF Q s' s) := by
  let μ₁ := predVecKernel pred (concatVec (fun i ↦ (s i).1) (fun i ↦ (s' i).1), w)
  let μ₂ := Q (concatVec s s')
  let g : (Fin (2 * n) → Fin K) → ℝ := labelLossDiff (fun k ↦ ((concatVec s s') k).2)
  let lam : ℝ := (2 * (n : ℝ) - 1) / 4
  have hlam_pos : 0 < lam := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    dsimp [lam]; linarith
  have hdiff : empiricalRisk pred s' w - empiricalRisk pred s w = ∫ yhat2n, g yhat2n ∂μ₁ := by
    rw [empiricalRisk_sub_eq_integral_predVecKernel]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [g, labelLossDiff, labelLossCoord])
  have hjensen : (empiricalRisk pred s' w - empiricalRisk pred s w) ^ 2 ≤
      ∫ yhat2n, (g yhat2n) ^ 2 ∂μ₁ := by
    rw [hdiff]
    exact sq_integral_le_integral_sq μ₁ (measurable_of_finite _) fun _ ↦
      abs_labelLossDiff_le_one _ _
  have hdvr := (ENNReal.ofReal_le_iff_le_toReal hfin).mp <|
    TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ₁) (ν := μ₂)
      (f := fun yhat2n ↦ lam * (g yhat2n) ^ 2) Integrable.of_finite Integrable.of_finite
  rw [integral_const_mul] at hdvr
  have hmul := mul_le_mul_of_nonneg_left hjensen hlam_pos.le
  change lam * (empiricalRisk pred s' w - empiricalRisk pred s w) ^ 2 ≤
    (klDiv μ₁ μ₂).toReal + Real.log (∫ yhat2n, Real.exp (lam * (g yhat2n) ^ 2) ∂μ₂)
  linarith

/-- High-probability generalization bound on the ghost-training empirical-risk gap under any
data-dependent Type-I symmetric Markov prior `Q`, stated in `EReal` so infinite KL values evaluate
to `⊤`. -/
theorem label_tail_bound_typeI (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | ((empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2 : ℝ) : EReal) ≤
        (((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
          (klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
              (Q (concatVec p.2.1 p.1)) +
            ENNReal.ofReal (Real.log (√(2 * (n : ℝ)) / δ)))) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal)} := by
  let P := ghostTrainModelMeasure μ alg
  rcases le_or_gt 1 δ with hδ1 | hδ_lt1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have hden_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    have hc_pos : 0 < 4 / (2 * (n : ℝ) - 1) := div_pos (by norm_num) hden_pos
    have hsqrt_gt1 : 1 < √(2 * (n : ℝ)) := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hlog_pos : 0 < Real.log (√(2 * (n : ℝ)) / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (hδ_lt1.trans hsqrt_gt1))
    let projSS : (Fin n → X × Fin K) × ((Fin n → X × Fin K) × W) →
        (Fin n → X × Fin K) × (Fin n → X × Fin K) := fun p ↦ (p.1, p.2.1)
    have hproj_meas : Measurable projSS := measurable_fst.prodMk measurable_snd.fst
    have hmap_P : P.map projSS = (sampleMeasure μ n).prod (sampleMeasure μ n) := by
      rw [show P = (sampleMeasure μ n).prod (trainModelMeasure μ alg) from
        ghostTrainModelMeasure_def μ alg, trainModelMeasure_def,
        show projSS = Prod.map id Prod.fst from rfl,
        ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
        ← Measure.fst, Measure.fst_compProd]
    let badSS : Set ((Fin n → X × Fin K) × (Fin n → X × Fin K)) :=
      {ss' | √(2 * (n : ℝ)) / δ ≤ quadRademacherMGF Q ss'.1 ss'.2}
    have hbadSS_meas : MeasurableSet badSS :=
      measurableSet_le measurable_const (measurable_quadRademacherMGF Q)
    have hbad_le : P.real (projSS ⁻¹' badSS) ≤ δ := by
      rw [Measure.real, ← Measure.map_apply hproj_meas hbadSS_meas, hmap_P]
      exact measure_quadRademacherMGF_ge_le μ Q hQ hn hδ
    have hgood_ge : 1 - δ ≤ P.real (projSS ⁻¹' badSS)ᶜ := by
      rw [probReal_compl_eq_one_sub (hbadSS_meas.preimage hproj_meas)]; linarith
    refine hgood_ge.trans (measureReal_mono fun p hp ↦ ?_)
    have hM_lt : quadRademacherMGF Q p.1 p.2.1 < √(2 * (n : ℝ)) / δ := lt_of_not_ge hp
    set D := klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
      (Q (concatVec p.2.1 p.1))
    change ((empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2 : ℝ) : EReal) ≤
      (((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
        (D + ENNReal.ofReal (Real.log (√(2 * (n : ℝ)) / δ)))) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal)
    by_cases hD : D = ⊤
    · rw [hD, top_add, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc_pos),
        ENNReal.top_rpow_of_pos (by norm_num), EReal.coe_ennreal_top]
      exact le_top
    · have hlog_le : Real.log (quadRademacherMGF Q p.1 p.2.1) ≤ Real.log (√(2 * (n : ℝ)) / δ) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_quadRademacherMGF Q hn p.1 p.2.1)) hM_lt.le
      have hsq := empiricalRisk_sub_sq_le_klDiv_add_log pred Q hn p.1 p.2.1 p.2.2 hD
      have hsq' : (empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2) ^ 2 ≤
          (4 / (2 * (n : ℝ) - 1)) * (D.toReal + Real.log (√(2 * (n : ℝ)) / δ)) := by
        have hmul := mul_le_mul_of_nonneg_left
          (show ((2 * (n : ℝ) - 1) / 4) *
              (empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2) ^ 2 ≤
              D.toReal + Real.log (√(2 * (n : ℝ)) / δ) by linarith) hc_pos.le
        have hcancel : (4 / (2 * (n : ℝ) - 1)) * (((2 * (n : ℝ) - 1) / 4) *
            (empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2) ^ 2) =
            (empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2) ^ 2 := by field_simp
        linarith
      have hrew : ((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
          (D + ENNReal.ofReal (Real.log (√(2 * (n : ℝ)) / δ)))) ^ (1 / 2 : ℝ) : ℝ≥0∞) =
          ENNReal.ofReal (√((4 / (2 * (n : ℝ) - 1)) *
            (D.toReal + Real.log (√(2 * (n : ℝ)) / δ)))) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hD]
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_pos.le,
          ← ENNReal.ofReal_mul hc_pos.le, ennreal_rpow_half_eq_ofReal_sqrt (by positivity)]
      rw [hrew, EReal.coe_ennreal_ofReal, max_eq_left (Real.sqrt_nonneg _), EReal.coe_le_coe_iff]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq')

/-- Pure `ℝ` specialization of `label_tail_bound_typeI` when `δ ≤ √(2 * n)` and the conditional KL
divergence is almost surely finite under `ghostTrainModelMeasure μ alg`. -/
theorem label_tail_bound_typeI_real (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ √(2 * (n : ℝ)))
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q)
    (hfin : ∀ᵐ p ∂(ghostTrainModelMeasure μ alg),
      klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) ≠ ⊤) :
    1 - δ ≤ (ghostTrainModelMeasure μ alg).real
      {p | empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2 ≤
        √((4 / (2 * (n : ℝ) - 1)) *
          ((klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
              (Q (concatVec p.2.1 p.1))).toReal +
            Real.log (√(2 * (n : ℝ)) / δ)))} := by
  let P := ghostTrainModelMeasure μ alg
  have hlog_nonneg : 0 ≤ Real.log (√(2 * (n : ℝ)) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr hδ_le)
  have hden_pos : 0 < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    linarith
  have hc_pos : 0 < 4 / (2 * (n : ℝ) - 1) := div_pos (by norm_num) hden_pos
  let E_ereal : Set ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) :=
    {p | ((empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2 : ℝ) : EReal) ≤
      (((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
        (klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
            (Q (concatVec p.2.1 p.1)) +
          ENNReal.ofReal (Real.log (√(2 * (n : ℝ)) / δ)))) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal)}
  let F_fin : Set ((Fin n → X × Fin K) × ((Fin n → X × Fin K) × W)) :=
    {p | klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
        (Q (concatVec p.2.1 p.1)) ≠ ⊤}
  have hnull : P F_finᶜ = 0 := ae_iff.mp hfin
  have hinter_eq : P (E_ereal ∩ F_fin) = P E_ereal :=
    le_antisymm (measure_mono Set.inter_subset_left) <|
      (measure_mono (fun p hp ↦ by
        by_cases hpF : p ∈ F_fin
        · exact Or.inl ⟨hp, hpF⟩
        · exact Or.inr hpF : E_ereal ⊆ (E_ereal ∩ F_fin) ∪ F_finᶜ)).trans
        ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have hbase := label_tail_bound_typeI μ alg pred hn hδ Q hQ
  rw [show P.real E_ereal = P.real (E_ereal ∩ F_fin) by simp [Measure.real, hinter_eq]] at hbase
  refine hbase.trans (measureReal_mono fun p ⟨hpE, hpF⟩ ↦ ?_)
  set D := klDiv (predVecKernel pred (concatVec (fun i ↦ (p.2.1 i).1) (fun i ↦ (p.1 i).1), p.2.2))
    (Q (concatVec p.2.1 p.1))
  have hD_fin : D ≠ ⊤ := hpF
  have hrew : ((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
      (D + ENNReal.ofReal (Real.log (√(2 * (n : ℝ)) / δ)))) ^ (1 / 2 : ℝ) : ℝ≥0∞) =
      ENNReal.ofReal (√((4 / (2 * (n : ℝ) - 1)) *
        (D.toReal + Real.log (√(2 * (n : ℝ)) / δ)))) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hD_fin]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nonneg,
      ← ENNReal.ofReal_mul hc_pos.le, ennreal_rpow_half_eq_ofReal_sqrt (by positivity)]
  change ((empiricalRisk pred p.1 p.2.2 - empiricalRisk pred p.2.1 p.2.2 : ℝ) : EReal) ≤
    (((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
      (D + ENNReal.ofReal (Real.log (√(2 * (n : ℝ)) / δ)))) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) at hpE
  rw [hrew, EReal.coe_ennreal_ofReal, max_eq_left (Real.sqrt_nonneg _),
    EReal.coe_le_coe_iff] at hpE
  exact hpE

end LosslessTypeIBounds

end Papers.arxiv_2402_03254
