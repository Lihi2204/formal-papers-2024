module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v1), https://arxiv.org/abs/2406.13936v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13936.Assumptions

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Adaptive Batch Size Strategies and Main Algorithms (`arXiv:2406.13936v1`)

This module formalizes Section 4 and Appendix A of Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
Han Liu, and Mladen Kolar, *Communication-Efficient Adaptive Batch Size Strategies for
Distributed Local Gradient Methods* (`arXiv:2406.13936v1`): single-worker adaptive sampling and
the approximate norm test (Section 4.1), multi-worker local norm tests (Section 4.2), the
inter-worker batch-gradient variance estimator and its $L^2$ expectation identities (Section 4.3),
and Algorithms 1 and 2 with batch monotonicity, `localSGDRoundIterate` equivalence, and finite
sample-budget termination bounds (Appendix A).

## Main declarations

* `Papers.arxiv_2406_13936.IsNormDescentCondition`,
  `Papers.arxiv_2406_13936.inner_neg_batchGrad_le`,
  `Papers.arxiv_2406_13936.inner_neg_batchGrad_lt_zero`,
  `Papers.arxiv_2406_13936.batchSampleVariance`,
  `Papers.arxiv_2406_13936.batchSampleVariance_powersetCard_avg_eq`,
  `Papers.arxiv_2406_13936.finitePopBatchErrorSq`,
  `Papers.arxiv_2406_13936.finitePopBatchErrorSq_asymptotic_factor`,
  `Papers.arxiv_2406_13936.IsApproxNormTest`,
  `Papers.arxiv_2406_13936.nextBatchSizeCeil`,
  `Papers.arxiv_2406_13936.lt_nextBatchSizeCeil_of_not_approxNormTest`.
* `Papers.arxiv_2406_13936.IsApproxLocalNormTest`,
  `Papers.arxiv_2406_13936.nextLocalBatchSizeCeil`,
  `Papers.arxiv_2406_13936.nextHomogeneousBatchSizeMax`,
  `Papers.arxiv_2406_13936.nextBatchSizeCeil_le_nextHomogeneousBatchSizeMax`.
* `Papers.arxiv_2406_13936.interWorkerSampleVariance`,
  `Papers.arxiv_2406_13936.interWorkerBatchVarProxy`,
  `Papers.arxiv_2406_13936.integral_interWorkerSampleVariance_eq`,
  `Papers.arxiv_2406_13936.integral_interWorkerBatchVarProxy_eq`,
  `Papers.arxiv_2406_13936.IsPracticalLocalNormTest`,
  `Papers.arxiv_2406_13936.nextPracticalLocalBatchSizeCeil`,
  `Papers.arxiv_2406_13936.lt_nextPracticalLocalBatchSizeCeil_of_not_test`.
* `Papers.arxiv_2406_13936.algFullInnerStep`, `Papers.arxiv_2406_13936.algFullRound`,
  `Papers.arxiv_2406_13936.algFullRun`, `Papers.arxiv_2406_13936.algFullProcessedSamples`,
  `Papers.arxiv_2406_13936.algFullStopRound`, `Papers.arxiv_2406_13936.algImplementedRound`,
  `Papers.arxiv_2406_13936.algImplementedRun`,
  `Papers.arxiv_2406_13936.algImplementedProcessedSamples`,
  `Papers.arxiv_2406_13936.algImplementedStopRound`.

## Source correspondence

* Section 4.1 (`main_batch_local.tex:808-835`), `\label{eqn:norm_test}`: `IsNormDescentCondition`,
  `inner_neg_batchGrad_le`, `inner_neg_batchGrad_lt_zero`, `batchSampleVariance`,
  `batchSampleVariance_powersetCard_avg_eq`, `finitePopBatchErrorSq`,
  `finitePopBatchErrorSq_asymptotic_factor`, `IsApproxNormTest`, `nextBatchSizeCeil`,
  `lt_nextBatchSizeCeil_of_not_approxNormTest`.
* Section 4.2 (`main_batch_local.tex:838-858`),
  `\label{eqn:test_stat}` (see `Assumptions.lean` for `\label{eqn:exact_norm_local}`):
  `IsApproxLocalNormTest`, `nextLocalBatchSizeCeil`, `nextHomogeneousBatchSizeMax`,
  `nextBatchSizeCeil_le_nextHomogeneousBatchSizeMax`.
* Section 4.3 (`main_batch_local.tex:865-900`),
  `\label{eqn:test_stat_actual}` (see `Assumptions.lean` for `\label{eqn:exact_norm_actual}`):
  `interWorkerSampleVariance`, `interWorkerBatchVarProxy`,
  `integral_interWorkerSampleVariance_eq`, `integral_interWorkerBatchVarProxy_eq`,
  `IsPracticalLocalNormTest`, `nextPracticalLocalBatchSizeCeil`,
  `lt_nextPracticalLocalBatchSizeCeil_of_not_test`.
* Appendix A (`main_batch_local.tex:1181-1236`), `\label{alg:implemented}`:
  `algFullInnerStep`, `algFullRound`, `algFullRun`, `algFullProcessedSamples`, `algFullStopRound`,
  `algFullRun_fst_eq_localSGDRoundIterate`, `algImplementedRound`, `algImplementedRun`,
  `algImplementedInnerIterate`, `algImplementedProcessedSamples`, `algImplementedStopRound`,
  `algImplementedInnerIterate_eq_localSGDRoundIterate`.

## Formalization Notes

None in this module.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2406_13936

/-! ### Section 4.1: Single-worker adaptive sampling and approximate norm test -/

section AdaptiveSampling

variable {d n : ℕ} {Z : Type*}

/-- Norm descent condition `‖g - ∇F(x)‖ ≤ η ‖∇F(x)‖` (`\label{eqn:condition}`,
`main_batch_local.tex:810-812`). -/
def IsNormDescentCondition (η : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖g - gradient F x‖ ≤ η * ‖gradient F x‖

/-- Definitional expansion of `IsNormDescentCondition`. -/
theorem isNormDescentCondition_def (η : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : EuclideanSpace ℝ (Fin d)) :
    IsNormDescentCondition η F x g = (‖g - gradient F x‖ ≤ η * ‖gradient F x‖) := by rfl

/-- Characterization of `IsNormDescentCondition`. -/
@[simp]
theorem isNormDescentCondition_iff {η : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} :
    IsNormDescentCondition η F x g ↔ ‖g - gradient F x‖ ≤ η * ‖gradient F x‖ := by rfl

/-- Quantitative inner-product descent bound `⟪∇F(x), -g⟫ ≤ -(1 - η) ‖∇F(x)‖²` under
`IsNormDescentCondition` (`main_batch_local.tex:809-812`). -/
theorem inner_neg_batchGrad_le {η : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} (h : IsNormDescentCondition η F x g) :
    ⟪gradient F x, -g⟫ ≤ -(1 - η) * ‖gradient F x‖ ^ 2 := by
  have hsplit : -g = -gradient F x + -(g - gradient F x) := by abel
  have hcs : ⟪gradient F x, -(g - gradient F x)⟫ ≤ η * ‖gradient F x‖ ^ 2 := by
    calc ⟪gradient F x, -(g - gradient F x)⟫
        ≤ ‖gradient F x‖ * ‖-(g - gradient F x)‖ := real_inner_le_norm _ _
      _ = ‖gradient F x‖ * ‖g - gradient F x‖ := by rw [norm_neg]
      _ ≤ ‖gradient F x‖ * (η * ‖gradient F x‖) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = η * ‖gradient F x‖ ^ 2 := by ring
  rw [hsplit, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  linarith

/-- Strict descent-direction guarantee `⟪∇F(x), -g⟫ < 0` when `IsNormDescentCondition η F x g`,
`η < 1`, and `∇F(x) ≠ 0` (`main_batch_local.tex:809-812`). -/
theorem inner_neg_batchGrad_lt_zero {η : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} (h : IsNormDescentCondition η F x g)
    (hη : η < 1) (hgrad : gradient F x ≠ 0) :
    ⟪gradient F x, -g⟫ < 0 := by
  have hpos : 0 < (1 - η) * ‖gradient F x‖ ^ 2 :=
    mul_pos (sub_pos.mpr hη) (sq_pos_of_pos (norm_pos_iff.mpr hgrad))
  linarith [inner_neg_batchGrad_le h]

/-- Sample variance over a minibatch `B ⊆ Fin n` (`\label{eqn:def_var}`,
`main_batch_local.tex:814-818`). -/
noncomputable def batchSampleVariance
    (h : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Z) (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((#B : ℝ) - 1)⁻¹ * ∑ i ∈ B, ‖h x (ξ i) - miniBatchAvg (fun j ↦ h x (ξ j)) B‖ ^ 2

/-- Definitional expansion of `batchSampleVariance`. -/
theorem batchSampleVariance_def
    (h : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Z) (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    batchSampleVariance h ξ B x =
      ((#B : ℝ) - 1)⁻¹ * ∑ i ∈ B, ‖h x (ξ i) - miniBatchAvg (fun j ↦ h x (ξ j)) B‖ ^ 2 := by rfl

/-- Nonnegativity of `batchSampleVariance` for all `B : Finset (Fin n)`. -/
theorem batchSampleVariance_nonneg
    (h : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Z) (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ batchSampleVariance h ξ B x := by
  rcases lt_or_ge #B 2 with hlt | hge
  · interval_cases hcard : #B
    · obtain rfl := Finset.card_eq_zero.mp hcard; simp [batchSampleVariance]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard; simp [batchSampleVariance]
  · refine mul_nonneg (inv_nonneg.mpr ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hge
    linarith

/-- Finite-population squared batch-error estimator
`δ̂_B(x)² = |B|⁻¹ Var_{i ∈ B}(∇f(x; ξ_i)) · (n - |B|) / (n - 1)` (`main_batch_local.tex:813`). -/
noncomputable def finitePopBatchErrorSq
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z) (B : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (#B : ℝ)⁻¹ * batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x *
    (((n : ℝ) - (#B : ℝ)) / ((n : ℝ) - 1))

/-- Definitional expansion of `finitePopBatchErrorSq`. -/
theorem finitePopBatchErrorSq_def
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z) (B : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) :
    finitePopBatchErrorSq f ξ B x =
      (#B : ℝ)⁻¹ * batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x *
        (((n : ℝ) - (#B : ℝ)) / ((n : ℝ) - 1)) := by rfl

/-- Uniform without-replacement unbiasedness of `batchSampleVariance` for `2 ≤ b ≤ n`. -/
theorem batchSampleVariance_powersetCard_avg_eq
    (h : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Z) {b : ℕ} (hb2 : 2 ≤ b) (hbn : b ≤ n) (x : EuclideanSpace ℝ (Fin d)) :
    (Nat.choose n b : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b, batchSampleVariance h ξ B x =
      ((n : ℝ) - 1)⁻¹ *
        ∑ i : Fin n, ‖h x (ξ i) - miniBatchAvg (fun j ↦ h x (ξ j)) Finset.univ‖ ^ 2 := by
  let S : Finset (Fin n) := Finset.univ
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ h x (ξ j)
  let u : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ v j - miniBatchAvg v S
  have hS_card : #S = n := by simp [S]
  have hb1 : 1 ≤ b := by omega
  have hbS : b ≤ #S := by omega
  have hS2 : 2 ≤ #S := by omega
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1_ne : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hb2.trans hbn)
    linarith
  have hterm : ∀ B ∈ S.powersetCard b, batchSampleVariance h ξ B x =
      ((b : ℝ) - 1)⁻¹ *
        ((∑ i ∈ B, ‖u i‖ ^ 2) - (b : ℝ) * ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2) := by
    intro B hB
    have hcard : #B = b := (Finset.mem_powersetCard.mp hB).2
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hu_avg : miniBatchAvg u B = miniBatchAvg v B - miniBatchAvg v S := by
      simp only [u, miniBatchAvg_sub, miniBatchAvg_const hBne]
    have hshift : ∀ i ∈ B, v i - miniBatchAvg v B = u i - miniBatchAvg u B := fun i _ ↦ by
      rw [hu_avg]; simp only [u]; abel
    rw [batchSampleVariance_def, hcard]
    congr 1
    calc ∑ i ∈ B, ‖v i - miniBatchAvg v B‖ ^ 2
        = ∑ i ∈ B, ‖u i - miniBatchAvg u B‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hshift i hi]
      _ = (∑ i ∈ B, ‖u i‖ ^ 2) - (#B : ℝ) * ‖miniBatchAvg u B‖ ^ 2 :=
          sum_norm_sub_miniBatchAvg_sq_eq B u
      _ = (∑ i ∈ B, ‖u i‖ ^ 2) - (b : ℝ) * ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 := by
          rw [hcard, hu_avg]
  have hsum1 : (Nat.choose n b : ℝ)⁻¹ * ∑ B ∈ S.powersetCard b, ∑ i ∈ B, ‖u i‖ ^ 2 =
      ((b : ℝ) / (n : ℝ)) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
    have havg := miniBatchAvg_powersetCard_eq (S := S) hb1 hbS (fun i ↦ ‖u i‖ ^ 2)
    simp only [hS_card, smul_eq_mul] at havg
    have hB_rw : ∀ B ∈ S.powersetCard b,
        ∑ i ∈ B, ‖u i‖ ^ 2 = (b : ℝ) * miniBatchAvg (fun i ↦ ‖u i‖ ^ 2) B := fun B hB ↦ by
      rw [miniBatchAvg_def, (Finset.mem_powersetCard.mp hB).2, smul_eq_mul,
        mul_inv_cancel_left₀ hb_ne]
    rw [Finset.sum_congr rfl hB_rw, ← Finset.mul_sum, mul_left_comm, havg,
      miniBatchAvg_def, hS_card, smul_eq_mul]
    ring
  have hsum2 : (Nat.choose n b : ℝ)⁻¹ *
      ∑ B ∈ S.powersetCard b, (b : ℝ) * ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 =
      (((n : ℝ) - (b : ℝ)) / (((n : ℝ) - 1) * (n : ℝ))) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
    have hfpc := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
      (S := S) hb1 hbS hS2 v
    simp only [hS_card] at hfpc
    change _ = (((n : ℝ) - (b : ℝ)) / (((n : ℝ) - 1) * (n : ℝ))) *
      ∑ i ∈ S, ‖v i - miniBatchAvg v S‖ ^ 2
    rw [← Finset.mul_sum, mul_left_comm, hfpc]
    field_simp [hb_ne, hn_ne, hn1_ne]
  change (Nat.choose n b : ℝ)⁻¹ * ∑ B ∈ S.powersetCard b, batchSampleVariance h ξ B x =
    ((n : ℝ) - 1)⁻¹ * ∑ i ∈ S, ‖u i‖ ^ 2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  calc (Nat.choose n b : ℝ)⁻¹ * (((b : ℝ) - 1)⁻¹ *
        ((∑ B ∈ S.powersetCard b, ∑ i ∈ B, ‖u i‖ ^ 2) -
          ∑ B ∈ S.powersetCard b, (b : ℝ) * ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2))
      = ((b : ℝ) - 1)⁻¹ *
          (((Nat.choose n b : ℝ)⁻¹ * ∑ B ∈ S.powersetCard b, ∑ i ∈ B, ‖u i‖ ^ 2) -
            (Nat.choose n b : ℝ)⁻¹ *
              ∑ B ∈ S.powersetCard b, (b : ℝ) * ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2) := by
          ring
    _ = ((b : ℝ) - 1)⁻¹ * (((b : ℝ) / (n : ℝ)) * (∑ i ∈ S, ‖u i‖ ^ 2) -
          (((n : ℝ) - (b : ℝ)) / (((n : ℝ) - 1) * (n : ℝ))) * ∑ i ∈ S, ‖u i‖ ^ 2) := by
        rw [hsum1, hsum2]
    _ = ((n : ℝ) - 1)⁻¹ * ∑ i ∈ S, ‖u i‖ ^ 2 := by
        field_simp [hb1_ne, hn_ne, hn1_ne]; ring

/-- Asymptotic limit `(n - b) / (n - 1) → 1` as `n → ∞`, justifying `\label{eqn:approx_norm}`
(`main_batch_local.tex:818-821`). -/
theorem finitePopBatchErrorSq_asymptotic_factor (b : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlin : Tendsto (fun n : ℕ ↦ 1 + (1 - (b : ℝ)) * ((n : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul (1 - (b : ℝ))).const_add 1
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn1]; ring

/-- Approximate single-worker norm test (`\label{eqn:approx_norm}`,
`main_batch_local.tex:819-821`). -/
def IsApproxNormTest (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (#B : ℝ)⁻¹ * batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x ≤
    η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2

/-- Definitional expansion of `IsApproxNormTest`. -/
theorem isApproxNormTest_def (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ξ : Fin n → Z)
    (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    IsApproxNormTest η f ξ B x =
      ((#B : ℝ)⁻¹ * batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x ≤
        η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2) := by rfl

/-- Characterization of `IsApproxNormTest`. -/
@[simp]
theorem isApproxNormTest_iff {η : ℝ} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {ξ : Fin n → Z}
    {B : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin d)} :
    IsApproxNormTest η f ξ B x ↔
      (#B : ℝ)⁻¹ * batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x ≤
        η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2 := by rfl

/-- Ceiling next-batch-size rule (`\label{eqn:norm_test}`, `main_batch_local.tex:829-831`). -/
noncomputable def nextBatchSizeCeil (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (ξ : Fin n → Z) (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  Nat.ceil (batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x /
    (η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2))

/-- Definitional expansion of `nextBatchSizeCeil`. -/
theorem nextBatchSizeCeil_def (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (ξ : Fin n → Z) (B : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    nextBatchSizeCeil η f ξ B x =
      Nat.ceil (batchSampleVariance (fun y z ↦ gradient (fun w ↦ f w z) y) ξ B x /
        (η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2)) := by rfl

/-- When `IsApproxNormTest η f ξ B x` holds, `nextBatchSizeCeil η f ξ B x ≤ #B`. -/
theorem nextBatchSizeCeil_le_card_of_approxNormTest {η : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {ξ : Fin n → Z} {B : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (htest : IsApproxNormTest η f ξ B x) :
    nextBatchSizeCeil η f ξ B x ≤ #B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [nextBatchSizeCeil, batchSampleVariance]
  · rw [nextBatchSizeCeil_def, Nat.ceil_le]
    by_cases hden : η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2 = 0
    · rw [hden, div_zero]; exact Nat.cast_nonneg #B
    · have hden_pos : 0 < η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hden)
      have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left (isApproxNormTest_iff.mp htest) hB_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at hmul
      linarith

/-- Strict batch-size growth `#B < nextBatchSizeCeil η f ξ B x` when `IsApproxNormTest` is
violated on a nonempty batch with `0 < η` and `localBatchGrad f ξ B x ≠ 0`. -/
theorem lt_nextBatchSizeCeil_of_not_approxNormTest {η : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {ξ : Fin n → Z} {B : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (hB : B.Nonempty) (hη : 0 < η)
    (hg : localBatchGrad f ξ B x ≠ 0) (hnot : ¬ IsApproxNormTest η f ξ B x) :
    #B < nextBatchSizeCeil η f ξ B x := by
  rw [isApproxNormTest_iff, not_le] at hnot
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hden_pos : 0 < η ^ 2 * ‖localBatchGrad f ξ B x‖ ^ 2 :=
    mul_pos (pow_pos hη 2) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  rw [nextBatchSizeCeil_def, Nat.lt_ceil, lt_div_iff₀ hden_pos]
  have hmul := mul_lt_mul_of_pos_left hnot hB_pos
  rw [← mul_assoc (#B : ℝ) (#B : ℝ)⁻¹, mul_inv_cancel₀ hB_pos.ne', one_mul] at hmul
  linarith

end AdaptiveSampling

/-! ### Section 4.2: Multi-worker approximate local norm tests -/

section LocalNormTest

variable {d M : ℕ}

/-- Per-worker approximate local norm test across all `m : Fin M`
(`\label{eqn:approx_norm_local}`, `main_batch_local.tex:846-848`). -/
def IsApproxLocalNormTest {n : Fin M → ℕ} {Z : Fin M → Type*} (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (B : ∀ m, Finset (Fin (n m))) (x : Fin M → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ m : Fin M, IsApproxNormTest (η m) (f m) (ξ m) (B m) (x m)

/-- Definitional expansion of `IsApproxLocalNormTest`. -/
theorem isApproxLocalNormTest_def {n : Fin M → ℕ} {Z : Fin M → Type*} (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (B : ∀ m, Finset (Fin (n m))) (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsApproxLocalNormTest η f ξ B x =
      (∀ m : Fin M, IsApproxNormTest (η m) (f m) (ξ m) (B m) (x m)) := by rfl

/-- Characterization of `IsApproxLocalNormTest`. -/
@[simp]
theorem isApproxLocalNormTest_iff {n : Fin M → ℕ} {Z : Fin M → Type*} {η : Fin M → ℝ}
    {f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ} {ξ : ∀ m, Fin (n m) → Z m}
    {B : ∀ m, Finset (Fin (n m))} {x : Fin M → EuclideanSpace ℝ (Fin d)} :
    IsApproxLocalNormTest η f ξ B x ↔
      ∀ m : Fin M, IsApproxNormTest (η m) (f m) (ξ m) (B m) (x m) := by rfl

/-- Per-worker ceiling local batch-size schedule (`\label{eqn:test_stat}`,
`main_batch_local.tex:850-852`). -/
noncomputable def nextLocalBatchSizeCeil {n : Fin M → ℕ} {Z : Fin M → Type*} (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (B : ∀ m, Finset (Fin (n m))) (x : Fin M → EuclideanSpace ℝ (Fin d)) (m : Fin M) : ℕ :=
  nextBatchSizeCeil (η m) (f m) (ξ m) (B m) (x m)

/-- Evaluation of `nextLocalBatchSizeCeil` at worker `m`. -/
@[simp]
theorem nextLocalBatchSizeCeil_apply {n : Fin M → ℕ} {Z : Fin M → Type*} (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (B : ∀ m, Finset (Fin (n m))) (x : Fin M → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    nextLocalBatchSizeCeil η f ξ B x m =
      nextBatchSizeCeil (η m) (f m) (ξ m) (B m) (x m) := by rfl

/-- Homogeneous straggler-free maximum batch-size update across all workers `m : Fin M`
(`main_batch_local.tex:855-857`). -/
noncomputable def nextHomogeneousBatchSizeMax {n : Fin M → ℕ} {Z : Fin M → Type*} (η : ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (B : ∀ m, Finset (Fin (n m))) (x : Fin M → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (Finset.univ : Finset (Fin M)).sup
    (fun m ↦ nextBatchSizeCeil η (f m) (ξ m) (B m) (x m))

/-- Every worker's ceiling batch size is bounded above by `nextHomogeneousBatchSizeMax`. -/
theorem nextBatchSizeCeil_le_nextHomogeneousBatchSizeMax {n : Fin M → ℕ} {Z : Fin M → Type*}
    (η : ℝ) (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (B : ∀ m, Finset (Fin (n m))) (x : Fin M → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    nextBatchSizeCeil η (f m) (ξ m) (B m) (x m) ≤ nextHomogeneousBatchSizeMax η f ξ B x :=
  Finset.le_sup (f := fun m' ↦ nextBatchSizeCeil η (f m') (ξ m') (B m') (x m'))
    (Finset.mem_univ m)

end LocalNormTest

/-! ### Section 4.3: Inter-worker variance proxy and practical local norm test -/

section PracticalNormTest

variable {d M : ℕ}

/-- Sample variance of local batch gradients across the `M` workers
(`main_batch_local.tex:869, 883`). -/
noncomputable def interWorkerSampleVariance
    (g : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((M : ℝ) - 1)⁻¹ * ∑ m : Fin M, ‖g m - miniBatchAvg g Finset.univ‖ ^ 2

/-- Definitional expansion of `interWorkerSampleVariance`. -/
theorem interWorkerSampleVariance_def (g : Fin M → EuclideanSpace ℝ (Fin d)) :
    interWorkerSampleVariance g =
      ((M : ℝ) - 1)⁻¹ * ∑ m : Fin M, ‖g m - miniBatchAvg g Finset.univ‖ ^ 2 := by rfl

/-- Scaled inter-worker per-sample variance proxy `bLoc · Var_{m ∈ ⟦M⟧}(g_m)`
(`main_batch_local.tex:878, 883, 1227`). -/
noncomputable def interWorkerBatchVarProxy
    (bLoc : ℕ) (g : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (bLoc : ℝ) * interWorkerSampleVariance g

/-- Definitional expansion of `interWorkerBatchVarProxy`. -/
theorem interWorkerBatchVarProxy_def
    (bLoc : ℕ) (g : Fin M → EuclideanSpace ℝ (Fin d)) :
    interWorkerBatchVarProxy bLoc g = (bLoc : ℝ) * interWorkerSampleVariance g := by rfl

private lemma integrable_and_integral_norm_sum_sq_of_pairwise_orthog {ι : Type*} [Fintype ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Y : ι → Ω → EuclideanSpace ℝ (Fin d)} {σSq : ℝ}
    (hY_L2 : ∀ idx, MemLp (Y idx) 2 μ)
    (hvar : ∀ idx, ∫ ω, ‖Y idx ω‖ ^ 2 ∂μ = σSq)
    (horth : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → ∫ ω, ⟪Y idx₁ ω, Y idx₂ ω⟫ ∂μ = 0) :
    Integrable (fun ω ↦ ‖∑ idx : ι, Y idx ω‖ ^ 2) μ ∧
      ∫ ω, ‖∑ idx : ι, Y idx ω‖ ^ 2 ∂μ = (Fintype.card ι : ℝ) * σSq := by
  classical
  have hpt : (fun ω ↦ ‖∑ idx : ι, Y idx ω‖ ^ 2) =
      fun ω ↦ ∑ idx₁ : ι, ∑ idx₂ : ι, ⟪Y idx₁ ω, Y idx₂ ω⟫ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  have hint_pair : ∀ idx₁ idx₂ : ι, Integrable (fun ω ↦ ⟪Y idx₁ ω, Y idx₂ ω⟫) μ :=
    fun idx₁ idx₂ ↦
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hY_L2 idx₁) (hY_L2 idx₂))
  have hint : Integrable (fun ω ↦ ‖∑ idx : ι, Y idx ω‖ ^ 2) μ := by
    rw [hpt]
    exact integrable_finsetSum _ fun idx₁ _ ↦
      integrable_finsetSum _ fun idx₂ _ ↦ hint_pair idx₁ idx₂
  refine ⟨hint, ?_⟩
  rw [hpt, integral_finsetSum _ fun idx₁ _ ↦
    integrable_finsetSum _ fun idx₂ _ ↦ hint_pair idx₁ idx₂]
  have houter : ∀ idx₁ ∈ (Finset.univ : Finset ι),
      (∫ ω, ∑ idx₂ : ι, ⟪Y idx₁ ω, Y idx₂ ω⟫ ∂μ) = σSq := by
    intro idx₁ _
    rw [integral_finsetSum _ fun idx₂ _ ↦ hint_pair idx₁ idx₂,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx₁)]
    have hdiag : ∫ ω, ⟪Y idx₁ ω, Y idx₁ ω⟫ ∂μ = σSq := by
      simpa [real_inner_self_eq_norm_sq] using hvar idx₁
    have hoff : ∑ idx₂ ∈ Finset.univ.erase idx₁, (∫ ω, ⟪Y idx₁ ω, Y idx₂ ω⟫ ∂μ) = 0 :=
      Finset.sum_eq_zero fun idx₂ hmem ↦ horth idx₁ idx₂ (Finset.ne_of_mem_erase hmem).symm
    rw [hdiag, hoff, add_zero]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact expectation `∫ interWorkerSampleVariance(G) = σSq / bLoc` (`main_batch_local.tex:872-875`)
for `L²(μ)` random vectors `X m i` with common centered second moment `σSq` and pairwise zero
covariance. -/
theorem integral_interWorkerSampleVariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {bLoc : ℕ} (hM : 2 ≤ M) (hb : 1 ≤ bLoc)
    {X : Fin M → Fin bLoc → Ω → EuclideanSpace ℝ (Fin d)}
    {μX : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hX_L2 : ∀ m i, MemLp (X m i) 2 μ)
    (hvar : ∀ m i, ∫ ω, ‖X m i ω - μX‖ ^ 2 ∂μ = σSq)
    (hcov : ∀ m₁ i₁ m₂ i₂, (m₁, i₁) ≠ (m₂, i₂) →
      ∫ ω, ⟪X m₁ i₁ ω - μX, X m₂ i₂ ω - μX⟫ ∂μ = 0) :
    ∫ ω, interWorkerSampleVariance
        (fun m ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) ∂μ = σSq / (bLoc : ℝ) := by
  let Y : Fin M → Fin bLoc → Ω → EuclideanSpace ℝ (Fin d) := fun m i ω ↦ X m i ω - μX
  let Ybar : Fin M → Ω → EuclideanSpace ℝ (Fin d) :=
    fun m ω ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, Y m i ω
  have hb_ne : (bLoc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1_ne : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hneM : (Finset.univ : Finset (Fin M)).Nonempty := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
    exact Finset.univ_nonempty
  have hY_L2 : ∀ m i, MemLp (Y m i) 2 μ := fun m i ↦ (hX_L2 m i).sub (memLp_const μX)
  have hpt : (fun ω ↦ interWorkerSampleVariance
        (fun m ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω)) =
      fun ω ↦ ((M : ℝ) - 1)⁻¹ *
        ((∑ m : Fin M, ‖Ybar m ω‖ ^ 2) -
          (M : ℝ) * ‖miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ‖ ^ 2) := by
    ext ω
    have hYbar_eq : ∀ m : Fin M, Ybar m ω = ((bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) - μX := by
      intro m
      simp only [Ybar, Y, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
    have havg_eq : miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ =
        miniBatchAvg (fun m ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) Finset.univ - μX := by
      simp only [hYbar_eq, miniBatchAvg_sub, miniBatchAvg_const hneM]
    have hdiff : ∀ m : Fin M,
        ((bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) -
            miniBatchAvg (fun m' ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m' i ω) Finset.univ =
          Ybar m ω - miniBatchAvg (fun m' ↦ Ybar m' ω) Finset.univ := fun m ↦ by
      rw [hYbar_eq m, havg_eq]; abel
    rw [interWorkerSampleVariance_def,
      Finset.sum_congr rfl fun m _ ↦ by rw [hdiff m],
      sum_norm_sub_miniBatchAvg_sq_eq]
    simp
  have hYbar_norm : ∀ m : Fin M, (fun ω ↦ ‖Ybar m ω‖ ^ 2) =
      fun ω ↦ (bLoc : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin bLoc, Y m i ω‖ ^ 2 := fun m ↦ by
    ext ω
    simp only [Ybar, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg bLoc)),
      mul_pow]
  have havg_norm : (fun ω ↦ ‖miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ‖ ^ 2) =
      fun ω ↦ ((M : ℝ) * (bLoc : ℝ))⁻¹ ^ 2 * ‖∑ p : Fin M × Fin bLoc, Y p.1 p.2 ω‖ ^ 2 := by
    ext ω
    have hvec : miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ =
        ((M : ℝ) * (bLoc : ℝ))⁻¹ • ∑ p : Fin M × Fin bLoc, Y p.1 p.2 ω := by
      simp only [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, Ybar, ← smul_sum,
        smul_smul, Fintype.sum_prod_type, mul_inv_rev, mul_comm (bLoc : ℝ)⁻¹]
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hm_pair : ∀ m : Fin M, Integrable (fun ω ↦ ‖Ybar m ω‖ ^ 2) μ ∧
      ∫ ω, ‖Ybar m ω‖ ^ 2 ∂μ = σSq / (bLoc : ℝ) := by
    intro m
    obtain ⟨hint_m, hI_m⟩ := integrable_and_integral_norm_sum_sq_of_pairwise_orthog
      (hY_L2 m) (hvar m) (fun i₁ i₂ hne ↦ hcov m i₁ m i₂ fun h ↦ hne (Prod.mk.inj h).2)
    rw [hYbar_norm m]
    refine ⟨hint_m.const_mul _, ?_⟩
    rw [integral_const_mul, hI_m, Fintype.card_fin]
    field_simp [hb_ne]
  obtain ⟨hint_all, hI_all⟩ := integrable_and_integral_norm_sum_sq_of_pairwise_orthog
    (fun p : Fin M × Fin bLoc ↦ hY_L2 p.1 p.2) (fun p ↦ hvar p.1 p.2)
    (fun p₁ p₂ hne ↦ hcov p₁.1 p₁.2 p₂.1 p₂.2 hne)
  have hint1 : Integrable (fun ω ↦ ∑ m : Fin M, ‖Ybar m ω‖ ^ 2) μ :=
    integrable_finsetSum _ fun m _ ↦ (hm_pair m).1
  have hint2 :
      Integrable (fun ω ↦ (M : ℝ) * ‖miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ‖ ^ 2) μ := by
    have heq : (fun ω ↦ (M : ℝ) * ‖miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ‖ ^ 2) =
        fun ω ↦ (M : ℝ) *
          (((M : ℝ) * (bLoc : ℝ))⁻¹ ^ 2 * ‖∑ p : Fin M × Fin bLoc, Y p.1 p.2 ω‖ ^ 2) := by
      ext ω; rw [congr_fun havg_norm ω]
    rw [heq]
    exact (hint_all.const_mul _).const_mul _
  have hI2 : ∫ ω, ‖miniBatchAvg (fun m ↦ Ybar m ω) Finset.univ‖ ^ 2 ∂μ =
      σSq / ((M : ℝ) * (bLoc : ℝ)) := by
    rw [havg_norm, integral_const_mul, hI_all, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_mul]
    field_simp [hM_ne, hb_ne]
  rw [hpt, integral_const_mul, integral_sub hint1 hint2,
    integral_finsetSum _ fun m _ ↦ (hm_pair m).1, integral_const_mul,
    Finset.sum_congr rfl fun m _ ↦ (hm_pair m).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hI2]
  field_simp [hM_ne, hM1_ne, hb_ne]

/-- Exact expectation identities for Section 4.3 (`main_batch_local.tex:872-884`): under common
mean `μX`, common variance `σSq`, and pairwise zero covariance across all `(m, i)`, each worker
batch gradient `G m` is unbiased for `μX`, `∫ interWorkerSampleVariance(G) = σSq / bLoc`, and
`∫ interWorkerBatchVarProxy bLoc G = σSq`. -/
theorem integral_interWorkerBatchVarProxy_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {bLoc : ℕ} (hM : 2 ≤ M) (hb : 1 ≤ bLoc)
    {X : Fin M → Fin bLoc → Ω → EuclideanSpace ℝ (Fin d)}
    {μX : EuclideanSpace ℝ (Fin d)} {σSq : ℝ} (hX_L2 : ∀ m i, MemLp (X m i) 2 μ)
    (hmean : ∀ m i, ∫ ω, X m i ω ∂μ = μX)
    (hvar : ∀ m i, ∫ ω, ‖X m i ω - μX‖ ^ 2 ∂μ = σSq)
    (hcov : ∀ m₁ i₁ m₂ i₂, (m₁, i₁) ≠ (m₂, i₂) →
      ∫ ω, ⟪X m₁ i₁ ω - μX, X m₂ i₂ ω - μX⟫ ∂μ = 0) :
    (∀ m : Fin M, ∫ ω, ((bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) ∂μ = μX) ∧
    (∫ ω, interWorkerSampleVariance
        (fun m ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) ∂μ = σSq / (bLoc : ℝ)) ∧
    (∫ ω, interWorkerBatchVarProxy bLoc
        (fun m ↦ (bLoc : ℝ)⁻¹ • ∑ i : Fin bLoc, X m i ω) ∂μ = σSq) := by
  have hb_ne : (bLoc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsample := integral_interWorkerSampleVariance_eq hM hb hX_L2 hvar hcov
  refine ⟨fun m ↦ ?_, hsample, ?_⟩
  · rw [integral_smul, integral_finsetSum _ fun i _ ↦ (hX_L2 m i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ hmean m i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
  · simp only [interWorkerBatchVarProxy_def]
    rw [integral_const_mul, hsample, mul_div_cancel₀ _ hb_ne]

/-- Practical approximate local norm test (`\label{eqn:approx_norm_local_actual}`,
`main_batch_local.tex:892-894`) with `b_k = M · bLoc`. -/
def IsPracticalLocalNormTest (η : ℝ) (bLoc : ℕ)
    (g : Fin M → EuclideanSpace ℝ (Fin d)) : Prop :=
  ((M : ℝ) * (bLoc : ℝ))⁻¹ * interWorkerBatchVarProxy bLoc g ≤
    η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2

/-- Definitional expansion of `IsPracticalLocalNormTest`. -/
theorem isPracticalLocalNormTest_def (η : ℝ) (bLoc : ℕ)
    (g : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsPracticalLocalNormTest η bLoc g =
      (((M : ℝ) * (bLoc : ℝ))⁻¹ * interWorkerBatchVarProxy bLoc g ≤
        η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2) := by rfl

/-- Characterization of `IsPracticalLocalNormTest`. -/
@[simp]
theorem isPracticalLocalNormTest_iff {η : ℝ} {bLoc : ℕ}
    {g : Fin M → EuclideanSpace ℝ (Fin d)} :
    IsPracticalLocalNormTest η bLoc g ↔
      ((M : ℝ) * (bLoc : ℝ))⁻¹ * interWorkerBatchVarProxy bLoc g ≤
        η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2 := by rfl

/-- Practical ceiling local batch-size update (`\label{eqn:test_stat_actual}`,
`main_batch_local.tex:896-898, 1228`). -/
noncomputable def nextPracticalLocalBatchSizeCeil (η : ℝ) (bLoc : ℕ)
    (g : Fin M → EuclideanSpace ℝ (Fin d)) : ℕ :=
  Nat.ceil (interWorkerBatchVarProxy bLoc g /
    ((M : ℝ) * η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2))

/-- Definitional expansion of `nextPracticalLocalBatchSizeCeil`. -/
theorem nextPracticalLocalBatchSizeCeil_def (η : ℝ) (bLoc : ℕ)
    (g : Fin M → EuclideanSpace ℝ (Fin d)) :
    nextPracticalLocalBatchSizeCeil η bLoc g =
      Nat.ceil (interWorkerBatchVarProxy bLoc g /
        ((M : ℝ) * η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2)) := by rfl

/-- When `IsPracticalLocalNormTest η bLoc g` holds, `nextPracticalLocalBatchSizeCeil ≤ bLoc`. -/
theorem nextPracticalLocalBatchSizeCeil_le_of_test {η : ℝ} {bLoc : ℕ}
    {g : Fin M → EuclideanSpace ℝ (Fin d)} (htest : IsPracticalLocalNormTest η bLoc g) :
    nextPracticalLocalBatchSizeCeil η bLoc g ≤ bLoc := by
  rcases eq_or_ne bLoc 0 with rfl | hb0
  · simp [nextPracticalLocalBatchSizeCeil, interWorkerBatchVarProxy]
  · rw [nextPracticalLocalBatchSizeCeil_def, Nat.ceil_le]
    by_cases hden : (M : ℝ) * η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2 = 0
    · rw [hden, div_zero]; exact Nat.cast_nonneg bLoc
    · have hden_pos : 0 < (M : ℝ) * η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hden)
      have hM_ne : (M : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hden
      have hMb_pos : 0 < (M : ℝ) * (bLoc : ℝ) :=
        mul_pos (lt_of_le_of_ne (Nat.cast_nonneg M) hM_ne.symm)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0))
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left (isPracticalLocalNormTest_iff.mp htest) hMb_pos.le
      rw [← mul_assoc ((M : ℝ) * (bLoc : ℝ)) ((M : ℝ) * (bLoc : ℝ))⁻¹,
        mul_inv_cancel₀ hMb_pos.ne', one_mul] at hmul
      linarith

/-- Strict growth `bLoc < nextPracticalLocalBatchSizeCeil η bLoc g` when
`IsPracticalLocalNormTest` is violated (`main_batch_local.tex:895-898`). -/
theorem lt_nextPracticalLocalBatchSizeCeil_of_not_test {η : ℝ} {bLoc : ℕ}
    {g : Fin M → EuclideanSpace ℝ (Fin d)} (hM : 0 < M) (hb : 0 < bLoc) (hη : 0 < η)
    (hg : miniBatchAvg g Finset.univ ≠ 0) (hnot : ¬ IsPracticalLocalNormTest η bLoc g) :
    bLoc < nextPracticalLocalBatchSizeCeil η bLoc g := by
  rw [isPracticalLocalNormTest_iff, not_le] at hnot
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hb_pos : (0 : ℝ) < (bLoc : ℝ) := Nat.cast_pos.mpr hb
  have hMb_pos : (0 : ℝ) < (M : ℝ) * (bLoc : ℝ) := mul_pos hM_pos hb_pos
  have hden_pos : 0 < (M : ℝ) * η ^ 2 * ‖miniBatchAvg g Finset.univ‖ ^ 2 :=
    mul_pos (mul_pos hM_pos (pow_pos hη 2)) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  rw [nextPracticalLocalBatchSizeCeil_def, Nat.lt_ceil, lt_div_iff₀ hden_pos]
  have hmul := mul_lt_mul_of_pos_left hnot hMb_pos
  rw [← mul_assoc ((M : ℝ) * (bLoc : ℝ)) ((M : ℝ) * (bLoc : ℝ))⁻¹,
    mul_inv_cancel₀ hMb_pos.ne', one_mul] at hmul
  linarith

end PracticalNormTest

/-! ### Appendix A: Algorithm 1 and Algorithm 2 -/

section Algorithms

variable {d M : ℕ}

/-- One local step `(h → h + 1)` in round `k` of Algorithm 1 (`\label{alg:full}`,
`main_batch_local.tex:1191-1199`). -/
noncomputable def algFullInnerStep {n : Fin M → ℕ} {Z : Fin M → Type*} (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k h : ℕ) (xb : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)) :
    (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ) :=
  (fun m ↦
      let B := batchSampler k h m (xb.2 m)
      xb.1 m - αRound k h • localBatchGrad (f m) (ξ m) B (xb.1 m),
    fun m ↦
      let B := batchSampler k h m (xb.2 m)
      max (nextBatchSizeCeil (η m) (f m) (ξ m) B (xb.1 m)) (xb.2 m))

/-- One outer communication round `k` of Algorithm 1 (`\label{alg:full}`,
`main_batch_local.tex:1190-1202`). -/
noncomputable def algFullRound {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k : ℕ) (xb : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)) :
    (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ) :=
  let afterInner := Nat.rec
    (motive := fun _ ↦ (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)) xb
    (fun s prev ↦ algFullInnerStep η f ξ αRound batchSampler k s prev) H
  (fun _ ↦ (M : ℝ)⁻¹ • ∑ m' : Fin M, afterInner.1 m', afterInner.2)

/-- Full two-index run `(x_{k,h}, b_{k,h})` of Algorithm 1. -/
noncomputable def algFullRun {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m))) :
    ℕ → ℕ → (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)
  | 0, h => Nat.rec
      (motive := fun _ ↦ (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)) (fun _ ↦ x₀, b₀)
      (fun s prev ↦ algFullInnerStep η f ξ αRound batchSampler 0 s prev) h
  | k + 1, h =>
      let startRound := algFullRound H η f ξ αRound batchSampler k
        (algFullRun H x₀ b₀ η f ξ αRound batchSampler k 0)
      Nat.rec (motive := fun _ ↦ (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)) startRound
        (fun s prev ↦ algFullInnerStep η f ξ αRound batchSampler (k + 1) s prev) h

/-- Cumulative processed-sample counter `∑_{k=0}^{K-1} ∑_{m=1}^M ∑_{h=0}^{H-1} b_{k,h}^m` of
Algorithm 1 (`main_batch_local.tex:1202, 1205`). -/
noncomputable def algFullProcessedSamples {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, ∑ m : Fin M, ∑ h ∈ Finset.range H,
    (algFullRun H x₀ b₀ η f ξ αRound batchSampler k h).2 m

/-- Smallest communication round `K` at which Algorithm 1 processes at least `N` samples
(`main_batch_local.tex:1205`). -/
noncomputable def algFullStopRound {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (N : ℕ) : ℕ :=
  sInf {K : ℕ | N ≤ algFullProcessedSamples H x₀ b₀ η f ξ αRound batchSampler K}

/-- Stepwise batch-size monotonicity `b_{k,h}^m ≤ b_{k,h+1}^m` in Algorithm 1. -/
theorem algFullRun_batchSize_le_succ_step {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k h : ℕ) (m : Fin M) :
    (algFullRun H x₀ b₀ η f ξ αRound batchSampler k h).2 m ≤
      (algFullRun H x₀ b₀ η f ξ αRound batchSampler k (h + 1)).2 m := by
  cases k <;> exact le_max_right _ _

/-- Lower bound `b₀ m ≤ b_{k,h}^m` across all rounds `k` and local steps `h` in Algorithm 1. -/
theorem algFullRun_init_le_batchSize {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k h : ℕ) (m : Fin M) :
    b₀ m ≤ (algFullRun H x₀ b₀ η f ξ αRound batchSampler k h).2 m := by
  have hmono : ∀ r s : ℕ,
      (algFullRun H x₀ b₀ η f ξ αRound batchSampler r 0).2 m ≤
        (algFullRun H x₀ b₀ η f ξ αRound batchSampler r s).2 m := by
    intro r s
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
        exact ih.trans (algFullRun_batchSize_le_succ_step H x₀ b₀ η f ξ αRound batchSampler r s m)
  refine (?_ : b₀ m ≤ (algFullRun H x₀ b₀ η f ξ αRound batchSampler k 0).2 m).trans (hmono k h)
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have hround : (algFullRun H x₀ b₀ η f ξ αRound batchSampler (k + 1) 0).2 m =
          (algFullRun H x₀ b₀ η f ξ αRound batchSampler k H).2 m := by cases k <;> rfl
      rw [hround]
      exact ih.trans (hmono k H)

/-- Exact trajectory equivalence between Algorithm 1's iterates and `localSGDRoundIterate`. -/
theorem algFullRun_fst_eq_localSGDRoundIterate {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k h : ℕ) (m : Fin M) :
    (algFullRun H x₀ b₀ η f ξ αRound batchSampler k h).1 m =
      localSGDRoundIterate H x₀ αRound
        (fun r s m' y ↦
          let B := batchSampler r s m' ((algFullRun H x₀ b₀ η f ξ αRound batchSampler r s).2 m')
          localBatchGrad (f m') (ξ m') B y) k h m := by
  let GRound : ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun r s m' y ↦
      let B := batchSampler r s m' ((algFullRun H x₀ b₀ η f ξ αRound batchSampler r s).2 m')
      localBatchGrad (f m') (ξ m') B y
  have hstep : ∀ r s : ℕ,
      (∀ m' : Fin M, (algFullRun H x₀ b₀ η f ξ αRound batchSampler r 0).1 m' =
        localSGDRoundIterate H x₀ αRound GRound r 0 m') →
      ∀ m' : Fin M, (algFullRun H x₀ b₀ η f ξ αRound batchSampler r s).1 m' =
        localSGDRoundIterate H x₀ αRound GRound r s m' := by
    intro r s h0
    induction s with
    | zero => exact h0
    | succ s ih =>
        intro m'
        have hsucc : (algFullRun H x₀ b₀ η f ξ αRound batchSampler r (s + 1)).1 m' =
            (algFullRun H x₀ b₀ η f ξ αRound batchSampler r s).1 m' -
              αRound r s • GRound r s m'
                ((algFullRun H x₀ b₀ η f ξ αRound batchSampler r s).1 m') := by cases r <;> rfl
        rw [hsucc, localSGDRoundIterate_succ_step, ih m']
  revert h m
  induction k with
  | zero =>
      intro h m
      exact hstep 0 h (fun m' ↦ (localSGDRoundIterate_zero_zero H x₀ αRound GRound m').symm) m
  | succ k ih =>
      have hsync : ∀ m' : Fin M,
          (algFullRun H x₀ b₀ η f ξ αRound batchSampler (k + 1) 0).1 m' =
            localSGDRoundIterate H x₀ αRound GRound (k + 1) 0 m' := by
        intro m'
        have hafter : (algFullRun H x₀ b₀ η f ξ αRound batchSampler (k + 1) 0).1 m' =
            (M : ℝ)⁻¹ • ∑ j : Fin M,
              (algFullRun H x₀ b₀ η f ξ αRound batchSampler k H).1 j := by cases k <;> rfl
        rw [hafter, localSGDRoundIterate_succ_zero]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ ih H j
      intro h m
      exact hstep (k + 1) h hsync m

/-- Finite-budget stopping guarantee and minimality for Algorithm 1 when `1 ≤ M`, `1 ≤ H`, and
`∀ m, 1 ≤ b₀ m`. -/
theorem algFullStopRound_spec {n : Fin M → ℕ} {Z : Fin M → Type*} {H : ℕ} (hM : 1 ≤ M)
    (hH : 1 ≤ H) (x₀ : EuclideanSpace ℝ (Fin d)) {b₀ : Fin M → ℕ} (hb₀ : ∀ m, 1 ≤ b₀ m)
    (η : Fin M → ℝ) (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (N : ℕ) :
    N ≤ algFullProcessedSamples H x₀ b₀ η f ξ αRound batchSampler N ∧
      N ≤ algFullProcessedSamples H x₀ b₀ η f ξ αRound batchSampler
        (algFullStopRound H x₀ b₀ η f ξ αRound batchSampler N) ∧
      algFullStopRound H x₀ b₀ η f ξ αRound batchSampler N ≤ N ∧
      ∀ K : ℕ, N ≤ algFullProcessedSamples H x₀ b₀ η f ξ αRound batchSampler K →
        algFullStopRound H x₀ b₀ η f ξ αRound batchSampler N ≤ K := by
  let S : Set ℕ := {K : ℕ | N ≤ algFullProcessedSamples H x₀ b₀ η f ξ αRound batchSampler K}
  have hN : N ∈ S := by
    have h1 : ∀ k ∈ Finset.range N,
        1 ≤ ∑ m : Fin M, ∑ h ∈ Finset.range H,
          (algFullRun H x₀ b₀ η f ξ αRound batchSampler k h).2 m := fun k _ ↦ by
      calc 1 ≤ M * H := Nat.mul_pos hM hH
        _ = ∑ _m : Fin M, ∑ _h ∈ Finset.range H, 1 := by simp
        _ ≤ ∑ m : Fin M, ∑ h ∈ Finset.range H,
              (algFullRun H x₀ b₀ η f ξ αRound batchSampler k h).2 m :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun h _ ↦
              (hb₀ m).trans (algFullRun_init_le_batchSize H x₀ b₀ η f ξ αRound batchSampler k h m)
    calc N = ∑ _k ∈ Finset.range N, 1 := by simp
      _ ≤ algFullProcessedSamples H x₀ b₀ η f ξ αRound batchSampler N := Finset.sum_le_sum h1
  exact ⟨hN, Nat.sInf_mem (s := S) ⟨N, hN⟩, csInf_le (OrderBot.bddBelow S) hN,
    fun _ hK ↦ csInf_le (OrderBot.bddBelow S) hK⟩

private noncomputable def algImplementedInnerStepSeq {n : Fin M → ℕ} {Z : Fin M → Type*}
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k : ℕ) (xStart : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℕ) (h : ℕ) :
    Fin M → EuclideanSpace ℝ (Fin d) :=
  Nat.rec (motive := fun _ ↦ Fin M → EuclideanSpace ℝ (Fin d)) xStart
    (fun s prev m ↦
      let B := batchSampler k s m (b m)
      prev m - αRound k s • localBatchGrad (f m) (ξ m) B (prev m)) h

/-- One outer communication round `k` of Algorithm 2 (`\label{alg:implemented}`,
`main_batch_local.tex:1217-1230`). -/
noncomputable def algImplementedRound {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (η : Fin M → ℝ) (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k : ℕ) (xb : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)) :
    (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ) :=
  let xEnd := algImplementedInnerStepSeq f ξ αRound batchSampler k xb.1 xb.2 H
  let gEnd : Fin M → EuclideanSpace ℝ (Fin d) := fun m ↦
    localBatchGrad (f m) (ξ m) (batchSampler k H m (xb.2 m)) (xEnd m)
  (fun _ ↦ (M : ℝ)⁻¹ • ∑ m' : Fin M, xEnd m',
    fun m ↦ max (nextPracticalLocalBatchSizeCeil (η m) (xb.2 m) gEnd) (xb.2 m))

/-- Round-by-round sequence `(x_{k,0}, b_k)` of Algorithm 2. -/
noncomputable def algImplementedRun {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m))) :
    ℕ → (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin M → ℕ)
  | 0 => (fun _ ↦ x₀, b₀)
  | k + 1 =>
      algImplementedRound H η f ξ αRound batchSampler k
        (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k)

/-- Full two-index model iterate trajectory `x_{k,h}^m` of Algorithm 2. -/
noncomputable def algImplementedInnerIterate {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k h : ℕ) : Fin M → EuclideanSpace ℝ (Fin d) :=
  let xb := algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k
  algImplementedInnerStepSeq f ξ αRound batchSampler k xb.1 xb.2 h

/-- Cumulative processed-sample counter `∑_{k=0}^{K-1} H ∑_{m=1}^M b_k^m` of Algorithm 2
(`main_batch_local.tex:1230, 1233`). -/
noncomputable def algImplementedProcessedSamples {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, H * ∑ m : Fin M,
    (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k).2 m

/-- Smallest communication round `K` at which Algorithm 2 processes at least `N` samples
(`main_batch_local.tex:1233`). -/
noncomputable def algImplementedStopRound {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (N : ℕ) : ℕ :=
  sInf {K : ℕ | N ≤ algImplementedProcessedSamples H x₀ b₀ η f ξ αRound batchSampler K}

/-- Roundwise batch-size monotonicity `b_k^m ≤ b_{k+1}^m` in Algorithm 2. -/
theorem algImplementedRun_batchSize_le_succ {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k : ℕ) (m : Fin M) :
    (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k).2 m ≤
      (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler (k + 1)).2 m :=
  le_max_right _ _

/-- Lower bound `b₀ m ≤ b_k^m` across all communication rounds `k` in Algorithm 2. -/
theorem algImplementedRun_init_le_batchSize {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k : ℕ) (m : Fin M) :
    b₀ m ≤ (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k).2 m := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      exact ih.trans (algImplementedRun_batchSize_le_succ H x₀ b₀ η f ξ αRound batchSampler k m)

/-- Under homogeneous `b₀ = fun _ ↦ bInit` and `η = fun _ ↦ η₀`, `algImplementedProcessedSamples`
equals `H * M * ∑_{k=0}^{K-1} b_k^{m₀}` (`main_batch_local.tex:1230, 1233`). -/
theorem algImplementedProcessedSamples_homogeneous {n : Fin M → ℕ} {Z : Fin M → Type*} (H : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (bInit : ℕ) (η₀ : ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (K : ℕ) (m₀ : Fin M) :
    algImplementedProcessedSamples H x₀ (fun _ ↦ bInit) (fun _ ↦ η₀) f ξ αRound batchSampler K =
      H * M * ∑ k ∈ Finset.range K,
        (algImplementedRun H x₀ (fun _ ↦ bInit) (fun _ ↦ η₀) f ξ αRound batchSampler k).2 m₀ := by
  have hconst : ∀ k : ℕ, ∀ m : Fin M,
      (algImplementedRun H x₀ (fun _ ↦ bInit) (fun _ ↦ η₀) f ξ αRound batchSampler k).2 m =
        (algImplementedRun H x₀ (fun _ ↦ bInit) (fun _ ↦ η₀) f ξ αRound batchSampler k).2 m₀ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro m; simp only [algImplementedRun, algImplementedRound, ih m]
  rw [algImplementedProcessedSamples, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun m _ ↦ hconst k m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Exact trajectory equivalence between `algImplementedInnerIterate` and `localSGDRoundIterate`. -/
theorem algImplementedInnerIterate_eq_localSGDRoundIterate {n : Fin M → ℕ} {Z : Fin M → Type*}
    (H : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ : Fin M → ℕ) (η : Fin M → ℝ)
    (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (k h : ℕ) (m : Fin M) :
    algImplementedInnerIterate H x₀ b₀ η f ξ αRound batchSampler k h m =
      localSGDRoundIterate H x₀ αRound
        (fun r s m' y ↦
          let B := batchSampler r s m'
            ((algImplementedRun H x₀ b₀ η f ξ αRound batchSampler r).2 m')
          localBatchGrad (f m') (ξ m') B y) k h m := by
  let GRound : ℕ → ℕ → Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun r s m' y ↦
      let B := batchSampler r s m'
        ((algImplementedRun H x₀ b₀ η f ξ αRound batchSampler r).2 m')
      localBatchGrad (f m') (ξ m') B y
  have hstep : ∀ r s : ℕ,
      (∀ m' : Fin M, (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler r).1 m' =
        localSGDRoundIterate H x₀ αRound GRound r 0 m') →
      ∀ m' : Fin M, algImplementedInnerIterate H x₀ b₀ η f ξ αRound batchSampler r s m' =
        localSGDRoundIterate H x₀ αRound GRound r s m' := by
    intro r s h0
    induction s with
    | zero => exact h0
    | succ s ih =>
        intro m'
        change algImplementedInnerIterate H x₀ b₀ η f ξ αRound batchSampler r s m' -
            αRound r s • GRound r s m'
              (algImplementedInnerIterate H x₀ b₀ η f ξ αRound batchSampler r s m') = _
        rw [localSGDRoundIterate_succ_step, ih m']
  revert h m
  induction k with
  | zero =>
      intro h m
      exact hstep 0 h (fun m' ↦ (localSGDRoundIterate_zero_zero H x₀ αRound GRound m').symm) m
  | succ k ih =>
      have hsync : ∀ m' : Fin M,
          (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler (k + 1)).1 m' =
            localSGDRoundIterate H x₀ αRound GRound (k + 1) 0 m' := by
        intro m'
        change (M : ℝ)⁻¹ • ∑ j : Fin M,
            algImplementedInnerIterate H x₀ b₀ η f ξ αRound batchSampler k H j = _
        rw [localSGDRoundIterate_succ_zero]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ ih H j
      intro h m
      exact hstep (k + 1) h hsync m

/-- Finite-budget stopping guarantee and minimality for Algorithm 2 when `1 ≤ M`, `1 ≤ H`, and
`∀ m, 1 ≤ b₀ m`. -/
theorem algImplementedStopRound_spec {n : Fin M → ℕ} {Z : Fin M → Type*} {H : ℕ} (hM : 1 ≤ M)
    (hH : 1 ≤ H) (x₀ : EuclideanSpace ℝ (Fin d)) {b₀ : Fin M → ℕ} (hb₀ : ∀ m, 1 ≤ b₀ m)
    (η : Fin M → ℝ) (f : ∀ m, EuclideanSpace ℝ (Fin d) → Z m → ℝ) (ξ : ∀ m, Fin (n m) → Z m)
    (αRound : ℕ → ℕ → ℝ) (batchSampler : ∀ (_k _h : ℕ) (m : Fin M), ℕ → Finset (Fin (n m)))
    (N : ℕ) :
    N ≤ algImplementedProcessedSamples H x₀ b₀ η f ξ αRound batchSampler N ∧
      N ≤ algImplementedProcessedSamples H x₀ b₀ η f ξ αRound batchSampler
        (algImplementedStopRound H x₀ b₀ η f ξ αRound batchSampler N) ∧
      algImplementedStopRound H x₀ b₀ η f ξ αRound batchSampler N ≤ N ∧
      ∀ K : ℕ, N ≤ algImplementedProcessedSamples H x₀ b₀ η f ξ αRound batchSampler K →
        algImplementedStopRound H x₀ b₀ η f ξ αRound batchSampler N ≤ K := by
  let S : Set ℕ :=
    {K : ℕ | N ≤ algImplementedProcessedSamples H x₀ b₀ η f ξ αRound batchSampler K}
  have hN : N ∈ S := by
    have h1 : ∀ k ∈ Finset.range N,
        1 ≤ H * ∑ m : Fin M, (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k).2 m :=
      fun k _ ↦ by
        calc 1 ≤ H * M := Nat.mul_pos hH hM
          _ = H * ∑ _m : Fin M, 1 := by simp
          _ ≤ H * ∑ m : Fin M, (algImplementedRun H x₀ b₀ η f ξ αRound batchSampler k).2 m :=
              Nat.mul_le_mul_left H (Finset.sum_le_sum fun m _ ↦ (hb₀ m).trans
                (algImplementedRun_init_le_batchSize H x₀ b₀ η f ξ αRound batchSampler k m))
    calc N = ∑ _k ∈ Finset.range N, 1 := by simp
      _ ≤ algImplementedProcessedSamples H x₀ b₀ η f ξ αRound batchSampler N := Finset.sum_le_sum h1
  exact ⟨hN, Nat.sInf_mem (s := S) ⟨N, hN⟩, csInf_le (OrderBot.bddBelow S) hN,
    fun _ hK ↦ csInf_le (OrderBot.bddBelow S) hK⟩

end Algorithms

end Papers.arxiv_2406_13936
