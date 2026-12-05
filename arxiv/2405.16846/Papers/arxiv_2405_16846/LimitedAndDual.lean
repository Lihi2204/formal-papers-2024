/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Philip, Deepika Baweja, "A
   generalised mid summability in Banach spaces", arXiv:2405.16846,
   https://arxiv.org/abs/2405.16846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.OperatorIdeal.Carrier
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import Papers.arxiv_2405_16846.MidSeqSpace
public import Papers.arxiv_2405_16846.NormIteration

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Absolutely $\lambda$-Summing Operators, $\lambda$-Limited Operators, and Duality

Formalization of Definition 2.3, Proposition 2.4, Definition 3.9, Proposition 3.10, and
Proposition 3.11 of Aleena Philip and Deepika Baweja, *"A generalised mid summability in Banach
spaces"* (`arXiv:2405.16846v1`).

## Main declarations

* **Absolutely $\lambda$-summing operators $\Pi_\lambda(X, Y)$**:
  `Papers.arxiv_2405_16846.absSummingGauge`, `Papers.arxiv_2405_16846.absSummingOperators`,
  `Papers.arxiv_2405_16846.AbsSumming`, `Papers.arxiv_2405_16846.absSummingGauge_lt_top_iff`,
  `Papers.arxiv_2405_16846.mem_absSummingOperators_iff`,
  `Papers.arxiv_2405_16846.norm_absSumming_def`,
  `Papers.arxiv_2405_16846.norm_absSumming_eq_sSup`,
  `Papers.arxiv_2405_16846.norm_strongSeq_le_of_absSumming`,
  `Papers.arxiv_2405_16846.absSummingGauge_le_of_forall`,
  `Papers.arxiv_2405_16846.lowerSemicontinuous_absSummingGauge`,
  `Papers.arxiv_2405_16846.instCompleteSpaceAbsSumming`,
  `Papers.arxiv_2405_16846.comp_left_mem_absSummingOperators`,
  `Papers.arxiv_2405_16846.comp_right_mem_absSummingOperators`,
  `Papers.arxiv_2405_16846.smulRight_mem_absSummingOperators`,
  `Papers.arxiv_2405_16846.norm_smulRight_le`,
  `Papers.arxiv_2405_16846.mem_absSummingOperators_iff_fin`,
  `Papers.arxiv_2405_16846.absSumming_maximal`.
* **$\lambda$-limited sets and operators**:
  `Papers.arxiv_2405_16846.IsLambdaLimitedSet`,
  `Papers.arxiv_2405_16846.isLambdaLimitedSet_def`,
  `Papers.arxiv_2405_16846.IsLambdaLimitedOp`,
  `Papers.arxiv_2405_16846.isLambdaLimitedOp_def`.
* **Characterization of $\lambda^{\mathrm{mid}}(X)$ via $\lambda$-limited operators**:
  `Papers.arxiv_2405_16846.koetheSeriesOp`, `Papers.arxiv_2405_16846.koetheSeriesOp_apply`,
  `Papers.arxiv_2405_16846.mem_midSeq_iff_isLambdaLimitedOp_koetheSeriesOp`,
  `Papers.arxiv_2405_16846.summable_koethe_smul_of_isAKSpace_koetheDual`,
  `Papers.arxiv_2405_16846.MidSeqSpace.toKoetheCLM`.
* **Characterization of $\lambda^{\mathrm{mid}}(X)$ via $\Pi_\lambda(X^*, \lambda)$**:
  `Papers.arxiv_2405_16846.mem_midSeq_iff_evalCLM_absSumming`.

## Source correspondence

* Section 2, Definition 2.3 & Proposition 2.4: `absSummingGauge`, `absSummingOperators`,
  `AbsSumming`, `absSummingGauge_lt_top_iff`, `mem_absSummingOperators_iff`,
  `norm_absSumming_def`, `norm_absSumming_eq_sSup`, `lowerSemicontinuous_absSummingGauge`,
  `instCompleteSpaceAbsSumming`, `comp_left_mem_absSummingOperators`,
  `comp_right_mem_absSummingOperators`, `smulRight_mem_absSummingOperators`,
  `norm_smulRight_le`, `mem_absSummingOperators_iff_fin`, `absSumming_maximal`.
* Section 3, Definition 3.9: `IsLambdaLimitedSet`, `isLambdaLimitedSet_def`,
  `IsLambdaLimitedOp`, `isLambdaLimitedOp_def`.
* Section 3, Proposition 3.10: `koetheSeriesOp`, `koetheSeriesOp_apply`,
  `mem_midSeq_iff_isLambdaLimitedOp_koetheSeriesOp`,
  `summable_koethe_smul_of_isAKSpace_koetheDual`, `MidSeqSpace.toKoetheCLM`.
* Section 3, Proposition 3.11: `mem_midSeq_iff_evalCLM_absSumming`.

## Formalization Notes

* In Section 3 (`Proposition 3.10` and `Proposition 3.11`), the paper invokes `Theorem 3.7` to
  deduce the norm iteration property from perfectness of `λ`. Because `Theorem 3.7` fails in
  general for perfect BK-spaces (see `Papers.arxiv-2405.16846.NormIteration`), both propositions
  explicitly assume `HasNormIterationProp ι`.
-/

public section

open Filter Function SequenceSpace TauCeti Topology
open scoped ENNReal

namespace Papers.arxiv_2405_16846

/-! ### Section 1: Absolutely $\lambda$-Summing Operators $\Pi_\lambda(X, Y)$ -/

section AbsSummingOperators

private noncomputable def strongSeqOfOp {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (T : X →L[𝕜] Y)
    (hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι)
    (x : WeakSeqSpace ι X) : StrongSeqSpace ι Y :=
  ⟨fun n ↦ T (x.toSeq n), hT x⟩

private theorem norm_ofFin_strongSeq {𝕜 E Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)] {n : ℕ} (v : Fin n → Y) :
    ‖StrongSeqSpace.ofFin ι v‖ =
      ‖∑ j : Fin n, (‖v j‖ : 𝕜) • (Fact.out : HasFinSpanSeq ι).unitVec j.1‖ := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  rw [StrongSeqSpace.norm_def]; congr 1
  refine (Fact.out : IsBKSpace ι).injective (funext fun k ↦ ?_)
  simp only [StrongSeqSpace.ι_normElem, StrongSeqSpace.ofFin_toSeq, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjk; rw [unitSeq_ne (fun h : k = j.1 ↦ hjk (Fin.ext h.symm)), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right hk, Finset.sum_eq_zero]
    · simp
    · intro j _; have hj := j.2; have hjk : j.1 ≠ k := by omega
      simp [unitSeq_ne hjk.symm]

private lemma strongSeq_coord_norm_le' {𝕜 E Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    (w : StrongSeqSpace ι Y) (n : ℕ) :
    ‖w.toSeq n‖ * ‖(Fact.out : HasFinSpanSeq ι).unitVec n‖ ≤ ‖w‖ := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hc := (Fact.out : IsMonotoneSeqNorm ι).coord_mul_norm_unit_le
    (hSpan.apply_unitVec n) w.normElem
  rwa [StrongSeqSpace.ι_normElem, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    ← StrongSeqSpace.norm_def] at hc

private noncomputable def absSummingOpCLM {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι) :
    WeakSeqSpace ι X →L[𝕜] StrongSeqSpace ι Y :=
  let L : WeakSeqSpace ι X →ₗ[𝕜] StrongSeqSpace ι Y :=
    { toFun := strongSeqOfOp T hT
      map_add' _ _ := StrongSeqSpace.ext (funext fun _ ↦ map_add T _ _)
      map_smul' _ _ := StrongSeqSpace.ext (funext fun _ ↦ map_smul T _ _) }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) fun s x y hsx hsy ↦
    StrongSeqSpace.ext (funext fun k ↦ by
      have hSpan : HasFinSpanSeq ι := Fact.out
      have hpos : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
      have h1 : Tendsto (fun n ↦ (L (s n)).toSeq k) atTop (𝓝 (y.toSeq k)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa only [zero_div] using
            (tendsto_iff_norm_sub_tendsto_zero.1 hsy).div_const ‖hSpan.unitVec k‖)
        rw [le_div_iff₀ hpos]
        simpa only [StrongSeqSpace.toSeq_sub, Pi.sub_apply, Function.comp_apply] using
          strongSeq_coord_norm_le' ι (L (s n) - y) k
      have h2 : Tendsto (fun n ↦ (L (s n)).toSeq k) atTop (𝓝 ((L x).toSeq k)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa only [zero_mul, zero_div] using
            (((tendsto_iff_norm_sub_tendsto_zero.1 hsx).mul_const ‖T‖).div_const
              ‖hSpan.unitVec k‖))
        rw [le_div_iff₀ hpos]
        change ‖T ((s n).toSeq k) - T (x.toSeq k)‖ * ‖hSpan.unitVec k‖ ≤ _
        rw [← map_sub]
        have hcoord : ‖(s n).toSeq k - x.toSeq k‖ * ‖hSpan.unitVec k‖ ≤ ‖s n - x‖ := by
          rcases eq_or_ne ((s n).toSeq k - x.toSeq k) 0 with h0 | hne
          · rw [h0, norm_zero, zero_mul]; exact norm_nonneg _
          · obtain ⟨f, hf1, hfx⟩ := exists_dual_vector 𝕜 _ (norm_ne_zero_iff.2 hne)
            have hc := (Fact.out : IsMonotoneSeqNorm ι).coord_mul_norm_unit_le
              (hSpan.apply_unitVec k) ((s n - x).evalCLM f)
            rw [WeakSeqSpace.ι_evalCLM, WeakSeqSpace.toSeq_sub, Pi.sub_apply, hfx,
              RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hc
            exact hc.trans (((s n - x).norm_eval_le f).trans
              ((mul_le_mul_of_nonneg_left hf1.le (norm_nonneg _)).trans_eq (mul_one _)))
        calc ‖T ((s n).toSeq k - x.toSeq k)‖ * ‖hSpan.unitVec k‖
            ≤ (‖T‖ * ‖(s n).toSeq k - x.toSeq k‖) * ‖hSpan.unitVec k‖ :=
              mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
          _ = ‖T‖ * (‖(s n).toSeq k - x.toSeq k‖ * ‖hSpan.unitVec k‖) := by ring
          _ ≤ ‖T‖ * ‖s n - x‖ := mul_le_mul_of_nonneg_left hcoord (norm_nonneg T)
          _ = dist (s n) x * ‖T‖ := by rw [dist_eq_norm, mul_comm]
      have heq := tendsto_nhds_unique h2 h1
      exact heq.symm)

private noncomputable def absSummingGaugeVal {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] (T : X →L[𝕜] Y) : ℝ≥0∞ := by
  classical
  exact if h : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι then
    ⨆ x : Metric.closedBall (0 : WeakSeqSpace ι X) 1, ‖strongSeqOfOp T h x.1‖ₑ
  else ∞

private theorem absSummingGaugeVal_of_mem {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] {T : X →L[𝕜] Y}
    (hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι) :
    absSummingGaugeVal ι T =
      ⨆ x : Metric.closedBall (0 : WeakSeqSpace ι X) 1, ‖strongSeqOfOp T hT x.1‖ₑ := by
  classical exact dite_eq_left hT

private theorem absSummingGaugeVal_of_not_mem {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] {T : X →L[𝕜] Y}
    (hT : ¬ ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι) :
    absSummingGaugeVal ι T = ∞ := by
  classical exact dite_eq_right hT

private theorem absSummingGaugeVal_lt_top_of_mem {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : X →L[𝕜] Y} (hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι) :
    absSummingGaugeVal ι T < ∞ := by
  rw [absSummingGaugeVal_of_mem hT]
  let Φ := absSummingOpCLM ι T hT
  have htop : ENNReal.ofReal ‖Φ‖ < ∞ := ENNReal.ofReal_lt_top
  refine (iSup_le fun x ↦ ?_).trans_lt htop
  have hx1 : ‖x.1‖ ≤ 1 := by
    have h := Metric.mem_closedBall.1 x.2; rwa [dist_zero_right] at h
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((Φ.le_opNorm x.1).trans ((mul_le_mul_of_nonneg_left hx1 (norm_nonneg Φ)).trans_eq (mul_one _)))

private theorem absSummingGaugeVal_add_le {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (A B : X →L[𝕜] Y) :
    absSummingGaugeVal ι (A + B) ≤ absSummingGaugeVal ι A + absSummingGaugeVal ι B := by
  by_cases hA : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖A (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
  · by_cases hB : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖B (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
    · have hAB : ∀ x : WeakSeqSpace ι X,
          (fun n ↦ (‖(A + B) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := fun x ↦ by
        refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
          (strongSeqOfOp A hA x + strongSeqOfOp B hB x).mem_strongSeq fun n ↦ by
          simp [StrongSeqSpace.toSeq_add, strongSeqOfOp]
      rw [absSummingGaugeVal_of_mem hAB, absSummingGaugeVal_of_mem hA, absSummingGaugeVal_of_mem hB]
      refine iSup_le fun x ↦ ?_
      have hnorm : ‖strongSeqOfOp (A + B) hAB x.1‖ ≤
          ‖strongSeqOfOp A hA x.1‖ + ‖strongSeqOfOp B hB x.1‖ := by
        refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le fun n ↦ ?_).trans
          (norm_add_le (strongSeqOfOp A hA x.1) (strongSeqOfOp B hB x.1))
        simp [StrongSeqSpace.ι_normElem, StrongSeqSpace.toSeq_add, strongSeqOfOp]
      calc ‖strongSeqOfOp (A + B) hAB x.1‖ₑ
          ≤ ENNReal.ofReal (‖strongSeqOfOp A hA x.1‖ + ‖strongSeqOfOp B hB x.1‖) := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
        _ = ‖strongSeqOfOp A hA x.1‖ₑ + ‖strongSeqOfOp B hB x.1‖ₑ := by
              rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
        _ ≤ _ := add_le_add
              (le_iSup (fun y : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
                ‖strongSeqOfOp A hA y.1‖ₑ) x)
              (le_iSup (fun y : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
                ‖strongSeqOfOp B hB y.1‖ₑ) x)
    · rw [absSummingGaugeVal_of_not_mem hB, add_top]; exact le_top
  · rw [absSummingGaugeVal_of_not_mem hA, top_add]; exact le_top

private theorem absSummingGaugeVal_smul {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (c : 𝕜) (A : X →L[𝕜] Y) :
    absSummingGaugeVal ι (c • A) = ‖c‖ₑ * absSummingGaugeVal ι A := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : ∀ x : WeakSeqSpace ι X,
        (fun n ↦ (‖(0 : X →L[𝕜] Y) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι :=
      fun _ ↦ ⟨0, funext fun _ ↦ by simp⟩
    rw [zero_smul, absSummingGaugeVal_of_mem h0, eNorm_zero, zero_mul]
    refine le_antisymm (iSup_le fun x ↦ ?_) bot_le
    have hz : strongSeqOfOp (0 : X →L[𝕜] Y) h0 x.1 = 0 := StrongSeqSpace.ext (funext fun _ ↦ rfl)
    rw [hz, eNorm_zero]
  · by_cases hA : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖A (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
    · have hcA : ∀ x : WeakSeqSpace ι X,
          (fun n ↦ (‖(c • A) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := fun x ↦ by
        obtain ⟨e, he⟩ := hA x
        refine ⟨(‖c‖ : 𝕜) • e, funext fun n ↦ ?_⟩
        simp only [smul_apply, norm_smul, RCLike.ofReal_mul, map_smul, Pi.smul_apply,
          smul_eq_mul, he]
      rw [absSummingGaugeVal_of_mem hcA, absSummingGaugeVal_of_mem hA, ENNReal.mul_iSup]
      refine iSup_congr fun x ↦ ?_
      have heq : strongSeqOfOp (c • A) hcA x.1 = c • strongSeqOfOp A hA x.1 :=
        StrongSeqSpace.ext (funext fun _ ↦ rfl)
      rw [heq, eNorm_smul]
    · have hncA : ¬ ∀ x : WeakSeqSpace ι X,
          (fun n ↦ (‖(c • A) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := fun hcA ↦ hA fun x ↦ by
        obtain ⟨e, he⟩ := hcA x
        refine ⟨((‖c‖⁻¹ : ℝ) : 𝕜) • e, funext fun n ↦ ?_⟩
        have hn := congrFun he n
        simp only [smul_apply, norm_smul, RCLike.ofReal_mul, map_smul, Pi.smul_apply,
          smul_eq_mul] at hn ⊢
        rw [hn, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc),
          RCLike.ofReal_one, one_mul]
      rw [absSummingGaugeVal_of_not_mem hncA, absSummingGaugeVal_of_not_mem hA,
        ENNReal.mul_top (eNorm_ne_zero.2 hc)]

private theorem norm_le_toReal_mul_of_closedBall {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : WeakSeqSpace ι X → StrongSeqSpace ι Y)
    (hF_scale : ∀ (c : 𝕜) (x : WeakSeqSpace ι X), F (c • x) = c • F x)
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hball : ∀ y : Metric.closedBall (0 : WeakSeqSpace ι X) 1, ‖F y.1‖ₑ ≤ M)
    (x : WeakSeqSpace ι X) : ‖F x‖ ≤ M.toReal * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : F 0 = 0 := by simpa using hF_scale 0 0
    rw [hz, norm_zero, norm_zero, mul_zero]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    let y : WeakSeqSpace ι X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hy : y ∈ Metric.closedBall (0 : WeakSeqSpace ι X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hsy : ‖F y‖ ≤ M.toReal := by
      rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
      exact ENNReal.toReal_mono hM (hball ⟨y, hy⟩)
    rwa [hF_scale, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le),
      inv_mul_le_iff₀ hxpos, mul_comm] at hsy

private theorem enorm_le_absSummingGaugeVal {𝕜 E X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →L[𝕜] Y) : ‖A‖ₑ ≤ absSummingGaugeVal ι A := by
  by_cases hA : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖A (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
  · have hlt := absSummingGaugeVal_lt_top_of_mem ι hA
    rw [absSummingGaugeVal_of_mem hA] at hlt ⊢
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    have hBK : IsBKSpace ι := Fact.out; have hSpan : HasFinSpanSeq ι := Fact.out
    set e₀ := hSpan.unitVec 0; have he₀ : 0 < ‖e₀‖ := hSpan.norm_unitVec_pos 0
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v ↦ ?_
    let x : WeakSeqSpace ι X :=
      { toSeq n := if n = 0 then ((‖e₀‖⁻¹ : ℝ) : 𝕜) • v else 0
        mem_weakSeq f := ⟨(((‖e₀‖⁻¹ : ℝ) : 𝕜) * f v) • e₀, funext fun n ↦ by
          simp only [map_smul, Pi.smul_apply, e₀, hSpan.apply_unitVec, smul_eq_mul]
          by_cases hn : n = 0
          · subst hn; simp
          · simp [hn]⟩ }
    have hx_le : ‖x‖ ≤ ‖v‖ := by
      rw [WeakSeqSpace.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun f ↦ ?_
      have heval : x.evalCLM f = (((‖e₀‖⁻¹ : ℝ) : 𝕜) * f v) • e₀ :=
        hBK.injective (funext fun n ↦ by
          simp only [WeakSeqSpace.ι_evalCLM, x, map_smul, Pi.smul_apply, e₀, hSpan.apply_unitVec,
            smul_eq_mul]
          by_cases hn : n = 0
          · subst hn; simp
          · simp [hn])
      rw [heval, norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 he₀.le),
        mul_assoc, mul_left_comm, inv_mul_cancel₀ he₀.ne', mul_one, mul_comm]
      exact f.le_opNorm v
    have hnorm_sx : ‖strongSeqOfOp A hA x‖ = ‖A v‖ := by
      have hElem : (strongSeqOfOp A hA x).normElem = (((‖e₀‖⁻¹ : ℝ) : 𝕜) * (‖A v‖ : 𝕜)) • e₀ :=
        hBK.injective (funext fun n ↦ by
          simp only [StrongSeqSpace.ι_normElem, strongSeqOfOp, x, map_smul, Pi.smul_apply, e₀,
            hSpan.apply_unitVec, smul_eq_mul]
          by_cases hn : n = 0
          · subst hn; simp [norm_smul, RCLike.ofReal_mul]
          · simp [hn])
      rw [StrongSeqSpace.norm_def, hElem, norm_smul, norm_mul, RCLike.norm_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 he₀.le), abs_of_nonneg (norm_nonneg _),
        mul_assoc, mul_left_comm, inv_mul_cancel₀ he₀.ne', mul_one]
    rw [← hnorm_sx]
    exact (norm_le_toReal_mul_of_closedBall (strongSeqOfOp A hA)
      (fun c z ↦ StrongSeqSpace.ext (funext fun _ ↦ map_smul A c _)) hlt.ne
      (fun y ↦ le_iSup (fun z : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
        ‖strongSeqOfOp A hA z.1‖ₑ) y) x).trans
      (mul_le_mul_of_nonneg_left hx_le ENNReal.toReal_nonneg)
  · rw [absSummingGaugeVal_of_not_mem hA]; exact le_top

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- The absolutely $\lambda$-summing operator gauge `π_λ` on `X →L[𝕜] Y`. -/
noncomputable def absSummingGauge : TauCeti.OperatorGauge 𝕜 X Y where
  toFun := absSummingGaugeVal ι
  map_add_le' := absSummingGaugeVal_add_le ι
  map_smul' := absSummingGaugeVal_smul ι
  enorm_le' := enorm_le_absSummingGaugeVal ι

private theorem absSummingGauge_apply (T : X →L[𝕜] Y) :
    absSummingGauge ι X Y T = absSummingGaugeVal ι T := rfl

/-- The submodule `Π_λ(X, Y)` of absolutely $\lambda$-summing operators in `X →L[𝕜] Y`. -/
noncomputable def absSummingOperators : Submodule 𝕜 (X →L[𝕜] Y) :=
  (absSummingGauge ι X Y).finiteSubmodule

/-- The Banach space `Π_λ(X, Y)` of absolutely $\lambda$-summing operators equipped with `π_λ`. -/
noncomputable abbrev AbsSumming := (absSummingGauge ι X Y).Carrier

private theorem mem_absSummingOperators_iff_gauge_lt_top {T : X →L[𝕜] Y} :
    T ∈ absSummingOperators ι X Y ↔ absSummingGauge ι X Y T < ∞ :=
  TauCeti.OperatorGauge.mem_finiteSubmodule

/-- Finiteness characterization of `absSummingGauge`: `absSummingGauge ι X Y T < ∞` iff
`(‖T (x n)‖)` lies in `Set.range ι` for every `x : WeakSeqSpace ι X`. -/
theorem absSummingGauge_lt_top_iff (T : X →L[𝕜] Y) :
    absSummingGauge ι X Y T < ∞ ↔
      ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := by
  rw [absSummingGauge_apply]
  refine ⟨fun hlt ↦ ?_, absSummingGaugeVal_lt_top_of_mem ι⟩
  by_contra hnot; rw [absSummingGaugeVal_of_not_mem hnot] at hlt; exact lt_irrefl ∞ hlt

/-- Membership characterization for `absSummingOperators ι X Y`. -/
theorem mem_absSummingOperators_iff {T : X →L[𝕜] Y} :
    T ∈ absSummingOperators ι X Y ↔
      ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι :=
  (mem_absSummingOperators_iff_gauge_lt_top ι X Y).trans (absSummingGauge_lt_top_iff ι X Y T)

/-- Definitional unfolding of the norm on `AbsSumming ι X Y`. -/
theorem norm_absSumming_def (T : AbsSumming ι X Y) :
    ‖T‖ = (absSummingGauge ι X Y T.toContinuousLinearMap).toReal :=
  OperatorGauge.Carrier.norm_def T

/-- Supremum formula for the `π_λ`-norm over the closed unit ball of `WeakSeqSpace ι X`. -/
theorem norm_absSumming_eq_sSup (T : AbsSumming ι X Y) :
    ‖T‖ = sSup {‖(⟨fun n ↦ T.toContinuousLinearMap (x.toSeq n),
      (absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top x⟩ :
        StrongSeqSpace ι Y)‖ | x ∈ Metric.closedBall (0 : WeakSeqSpace ι X) 1} := by
  have hT := (absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top
  let S : Set ℝ := {‖strongSeqOfOp T.toContinuousLinearMap hT x‖ |
    x ∈ Metric.closedBall (0 : WeakSeqSpace ι X) 1}
  have hS_ne : S.Nonempty := ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by
    have hz : strongSeqOfOp T.toContinuousLinearMap hT 0 = 0 :=
      StrongSeqSpace.ext (funext fun _ ↦ by simp [strongSeqOfOp])
    rw [hz, norm_zero]⟩
  have hgauge : absSummingGauge ι X Y T.toContinuousLinearMap =
      ⨆ x : Metric.closedBall (0 : WeakSeqSpace ι X) 1,
        ‖strongSeqOfOp T.toContinuousLinearMap hT x.1‖ₑ := by
    rw [absSummingGauge_apply, absSummingGaugeVal_of_mem hT]
  have hS_ub : ∀ r ∈ S, r ≤ ‖T‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hle : ‖strongSeqOfOp T.toContinuousLinearMap hT x‖ₑ ≤
        absSummingGauge ι X Y T.toContinuousLinearMap := by
      rw [hgauge]; exact le_iSup (fun y : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
        ‖strongSeqOfOp T.toContinuousLinearMap hT y.1‖ₑ) ⟨x, hx⟩
    rw [norm_absSumming_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono T.gauge_lt_top.ne hle
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  have hle_top : absSummingGauge ι X Y T.toContinuousLinearMap ≤ ENNReal.ofReal (sSup S) := by
    rw [hgauge]; refine iSup_le fun x ↦ ?_; rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_csSup ⟨‖T‖, hS_ub⟩ ⟨x.1, x.2, rfl⟩)
  rw [norm_absSumming_def, ← ENNReal.toReal_ofReal (Real.sSup_nonneg <| by
    rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_top

private theorem norm_strongSeqOfOp_le (T : AbsSumming ι X Y) (x : WeakSeqSpace ι X) :
    ‖strongSeqOfOp T.toContinuousLinearMap
      ((absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top) x‖ ≤
      ‖T‖ * ‖x‖ := by
  have hT := (absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top
  rw [norm_absSumming_def]
  exact norm_le_toReal_mul_of_closedBall (strongSeqOfOp T.toContinuousLinearMap hT)
    (fun c z ↦ StrongSeqSpace.ext (funext fun _ ↦ map_smul _ c _)) T.gauge_lt_top.ne
    (fun y ↦ by
      rw [absSummingGauge_apply, absSummingGaugeVal_of_mem hT]
      exact le_iSup (fun z : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
        ‖strongSeqOfOp T.toContinuousLinearMap hT z.1‖ₑ) y) x

/-- For `T : AbsSumming ι X Y` and `x : WeakSeqSpace ι X`, the image sequence
`(T (x.toSeq n))` in `StrongSeqSpace ι Y` has norm at most `‖T‖ * ‖x‖`. -/
theorem norm_strongSeq_le_of_absSumming (T : AbsSumming ι X Y) (x : WeakSeqSpace ι X) :
    ‖(⟨fun n ↦ T.toContinuousLinearMap (x.toSeq n),
      (absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top x⟩ :
        StrongSeqSpace ι Y)‖ ≤ ‖T‖ * ‖x‖ :=
  norm_strongSeqOfOp_le ι X Y T x

/-- Upper bound on `absSummingGauge ι X Y T` from a uniform bound on the closed unit ball of
`WeakSeqSpace ι X`. -/
theorem absSummingGauge_le_of_forall {T : X →L[𝕜] Y}
    (hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι)
    {C : ℝ} (hC : ∀ x ∈ Metric.closedBall (0 : WeakSeqSpace ι X) 1,
      ‖(⟨fun n ↦ T (x.toSeq n), hT x⟩ : StrongSeqSpace ι Y)‖ ≤ C) :
    absSummingGauge ι X Y T ≤ ENNReal.ofReal C := by
  rw [absSummingGauge_apply, absSummingGaugeVal_of_mem hT]
  refine iSup_le fun x ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC x.1 x.2)

private noncomputable def finPrefixEvalCLM (N : ℕ) (x : WeakSeqSpace ι X) :
    (X →L[𝕜] Y) →L[𝕜] StrongSeqSpace ι Y :=
  let hSpan : HasFinSpanSeq ι := Fact.out
  let L : (X →L[𝕜] Y) →ₗ[𝕜] StrongSeqSpace ι Y :=
    { toFun T := StrongSeqSpace.ofFin ι (fun j : Fin N ↦ T (x.toSeq j.1))
      map_add' _ _ := StrongSeqSpace.ext (funext fun k ↦ by
        simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_add, Pi.add_apply,
          add_apply]; split_ifs <;> simp)
      map_smul' _ _ := StrongSeqSpace.ext (funext fun k ↦ by
        simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul, Pi.smul_apply,
          smul_apply, RingHom.id_apply]; split_ifs <;> simp) }
  L.mkContinuous (∑ j : Fin N, ‖x.toSeq j.1‖ * ‖hSpan.unitVec j.1‖) fun T ↦ by
    change ‖StrongSeqSpace.ofFin ι (fun j : Fin N ↦ T (x.toSeq j.1))‖ ≤ _
    rw [norm_ofFin_strongSeq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    calc ‖T (x.toSeq j.1)‖ * ‖hSpan.unitVec j.1‖
        ≤ (‖T‖ * ‖x.toSeq j.1‖) * ‖hSpan.unitVec j.1‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = ‖x.toSeq j.1‖ * ‖hSpan.unitVec j.1‖ * ‖T‖ := by ring

omit [CompleteSpace E] [CompleteSpace X] [CompleteSpace Y] in
private theorem finPrefixEvalCLM_apply (N : ℕ) (x : WeakSeqSpace ι X) (T : X →L[𝕜] Y) :
    finPrefixEvalCLM ι X Y N x T = StrongSeqSpace.ofFin ι (fun j : Fin N ↦ T (x.toSeq j.1)) :=
  rfl

/-- When `(E, ι)` is an AK-space with the Fatou sequence property, `absSummingGauge ι X Y` is
lower semicontinuous in the operator-norm topology. -/
theorem lowerSemicontinuous_absSummingGauge (hAK : IsAKSpace ι)
    (hFatou : HasFatouSeqProperty ι) :
    LowerSemicontinuous (absSummingGauge ι X Y) := by
  have heq : ⇑(absSummingGauge ι X Y) =
      fun T : X →L[𝕜] Y ↦ ⨆ p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1,
        ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ := by
    ext T; refine le_antisymm ?_ ?_
    · by_cases hM : (⨆ p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1,
          ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ) = ∞
      · rw [hM]; exact le_top
      · have hM_lt : (⨆ p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1,
            ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ) < ∞ := lt_top_iff_ne_top.2 hM
        have hSpan : HasFinSpanSeq ι := Fact.out
        have hT : ∀ x : WeakSeqSpace ι X,
            (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := fun x ↦ by
          refine hFatou.mem_range_of_bddAbove hSpan
            ⟨(⨆ p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1,
              ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ).toReal * ‖x‖, ?_⟩
          rintro _ ⟨N, rfl⟩
          have hElem : (∑ k ∈ Finset.range N, (‖T (x.toSeq k)‖ : 𝕜) • hSpan.unitVec k) =
              (finPrefixEvalCLM ι X Y N x T).normElem :=
            hAK.isBKSpace.injective (funext fun k ↦ by
              simp only [finPrefixEvalCLM_apply, StrongSeqSpace.ι_normElem,
                StrongSeqSpace.ofFin_toSeq, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
                hSpan.apply_unitVec, smul_eq_mul]
              by_cases hk : k < N
              · rw [dite_eq_left hk, Finset.sum_eq_single k]
                · simp
                · intro j _ hjk; simp [unitSeq_ne hjk.symm]
                · intro hm; exact (hm (Finset.mem_range.2 hk)).elim
              · rw [dite_eq_right hk, Finset.sum_eq_zero]
                · simp
                · intro j hj; rw [Finset.mem_range] at hj; have hjk : j ≠ k := by omega
                  rw [unitSeq_ne hjk.symm, mul_zero])
          have hnorm_elem :
              ‖∑ k ∈ Finset.range N, (‖T (x.toSeq k)‖ : 𝕜) • hSpan.unitVec k‖ =
              ‖finPrefixEvalCLM ι X Y N x T‖ := by
            rw [hElem, ← StrongSeqSpace.norm_def]
          dsimp only; rw [hnorm_elem]
          exact norm_le_toReal_mul_of_closedBall (fun z ↦ finPrefixEvalCLM ι X Y N z T)
            (fun c z ↦ StrongSeqSpace.ext (funext fun k ↦ by
              simp only [finPrefixEvalCLM_apply, StrongSeqSpace.ofFin_toSeq,
                StrongSeqSpace.toSeq_smul, Pi.smul_apply, WeakSeqSpace.toSeq_smul, map_smul]
              split_ifs <;> simp)) hM_lt.ne
            (fun y ↦ le_iSup (fun p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
              ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ) (N, y)) x
        rw [absSummingGauge_apply, absSummingGaugeVal_of_mem hT]
        refine iSup_le fun x ↦ ?_
        have hprefix (N : ℕ) : (strongSeqOfOp T hT x.1).prefixSeq N =
            finPrefixEvalCLM ι X Y N x.1 T :=
          StrongSeqSpace.ext (funext fun k ↦ by
            simp only [StrongSeqSpace.prefixSeq_toSeq, strongSeqOfOp, finPrefixEvalCLM_apply,
              StrongSeqSpace.ofFin_toSeq]; split_ifs <;> simp)
        have hle_real : ‖strongSeqOfOp T hT x.1‖ ≤
            (⨆ p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1,
              ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ).toReal := by
          refine le_of_tendsto (StrongSeqSpace.tendsto_prefix_norm hAK (strongSeqOfOp T hT x.1))
            (Eventually.of_forall fun N ↦ ?_)
          rw [hprefix N, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
          exact ENNReal.toReal_mono hM_lt.ne (le_iSup
            (fun p : ℕ × Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
              ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ₑ) (N, x))
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq (ENNReal.ofReal_toReal hM_lt.ne)
    · refine iSup_le fun p ↦ ?_
      by_cases hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
      · rw [absSummingGauge_apply, absSummingGaugeVal_of_mem hT]
        have hprefix : finPrefixEvalCLM ι X Y p.1 p.2.1 T =
            (strongSeqOfOp T hT p.2.1).prefixSeq p.1 :=
          StrongSeqSpace.ext (funext fun k ↦ by
            simp only [StrongSeqSpace.prefixSeq_toSeq, strongSeqOfOp, finPrefixEvalCLM_apply,
              StrongSeqSpace.ofFin_toSeq]; split_ifs <;> simp)
        have hle_r : ‖finPrefixEvalCLM ι X Y p.1 p.2.1 T‖ ≤ ‖strongSeqOfOp T hT p.2.1‖ := by
          rw [hprefix]; exact (strongSeqOfOp T hT p.2.1).prefix_norm_le p.1
        rw [← ofReal_norm (finPrefixEvalCLM ι X Y p.1 p.2.1 T)]
        exact (ENNReal.ofReal_le_ofReal hle_r).trans
          ((ofReal_norm (strongSeqOfOp T hT p.2.1)).symm ▸
            le_iSup (fun z : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
              ‖strongSeqOfOp T hT z.1‖ₑ) p.2)
      · rw [absSummingGauge_apply, absSummingGaugeVal_of_not_mem hT]; exact le_top
  rw [heq]
  exact lowerSemicontinuous_iSup fun p ↦
    (continuous_eNorm.comp (finPrefixEvalCLM ι X Y p.1 p.2.1).continuous).lowerSemicontinuous

@[simp] private theorem absSummingOpCLM_toSeq {T : X →L[𝕜] Y}
    (hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι)
    (x : WeakSeqSpace ι X) (n : ℕ) :
    (absSummingOpCLM ι T hT x).toSeq n = T (x.toSeq n) := by
  simp [absSummingOpCLM, strongSeqOfOp]

private theorem norm_absSumming_eq_opNorm (T : AbsSumming ι X Y) :
    ‖T‖ = ‖absSummingOpCLM ι T.toContinuousLinearMap
      ((absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top)‖ := by
  have hT := (absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top
  let L := absSummingOpCLM ι T.toContinuousLinearMap hT
  refine le_antisymm ?_ ?_
  · rw [norm_absSumming_eq_sSup]
    refine csSup_le ?_ ?_
    · refine ⟨0, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      have hz : (⟨fun n ↦ T.toContinuousLinearMap ((0 : WeakSeqSpace ι X).toSeq n), hT 0⟩ :
          StrongSeqSpace ι Y) = 0 := StrongSeqSpace.ext (funext fun _ ↦ by simp)
      rw [hz, norm_zero]
    · rintro _ ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have heq : (⟨fun n ↦ T.toContinuousLinearMap (x.toSeq n), hT x⟩ :
          StrongSeqSpace ι Y) = L x :=
        StrongSeqSpace.ext (funext fun n ↦ (absSummingOpCLM_toSeq ι X Y hT x n).symm)
      rw [heq]
      exact (L.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx1 (norm_nonneg L)).trans_eq
        (mul_one _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    have heq : L x = strongSeqOfOp T.toContinuousLinearMap hT x :=
      StrongSeqSpace.ext (funext fun n ↦ absSummingOpCLM_toSeq ι X Y hT x n)
    rw [heq]; exact norm_strongSeqOfOp_le ι X Y T x

/-- `AbsSumming ι X Y` (`Π_λ(X, Y)`) is a Banach space under the `π_λ`-norm. -/
noncomputable instance instCompleteSpaceAbsSumming :
    CompleteSpace (AbsSumming ι X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete
    ((OperatorGauge.Carrier.toContinuousLinearMapL
      (absSummingGauge ι X Y)).uniformContinuous.comp_cauchySeq hu)
  let memOp (T : AbsSumming ι X Y) :=
    (absSummingGauge_lt_top_iff ι X Y T.toContinuousLinearMap).1 T.gauge_lt_top
  have hL_cauchy (x : WeakSeqSpace ι X) :
      CauchySeq fun k ↦ absSummingOpCLM ι (u k).toContinuousLinearMap (memOp (u k)) x := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine ⟨0, fun m _ n _ ↦ ?_⟩; simpa using hε
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / ‖x‖) (div_pos hε hxpos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hdiff : absSummingOpCLM ι (u m).toContinuousLinearMap (memOp (u m)) x -
          absSummingOpCLM ι (u n).toContinuousLinearMap (memOp (u n)) x =
          strongSeqOfOp (u m - u n).toContinuousLinearMap (memOp (u m - u n)) x :=
        StrongSeqSpace.ext (funext fun _ ↦ rfl)
      rw [hdiff]
      exact (norm_strongSeqOfOp_le ι X Y (u m - u n) x).trans_lt
        ((mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hN m hm n hn) hxpos).trans_eq
          (div_mul_cancel₀ ε hxpos.ne'))
  choose y hy_lim using fun x ↦ cauchySeq_tendsto_of_complete (hL_cauchy x)
  have hy_eq (x : WeakSeqSpace ι X) (k : ℕ) : (y x).toSeq k = A (x.toSeq k) := by
    have hSpan : HasFinSpanSeq ι := Fact.out
    have hposk : 0 < ‖hSpan.unitVec k‖ := hSpan.norm_unitVec_pos k
    have h1 : Tendsto (fun m ↦ (absSummingOpCLM ι (u m).toContinuousLinearMap
        (memOp (u m)) x).toSeq k) atTop (𝓝 ((y x).toSeq k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa only [zero_div] using
          (tendsto_iff_norm_sub_tendsto_zero.1 (hy_lim x)).div_const ‖hSpan.unitVec k‖)
      rw [le_div_iff₀ hposk]
      simpa only [StrongSeqSpace.toSeq_sub, Pi.sub_apply] using strongSeq_coord_norm_le' ι (Y := Y)
        (absSummingOpCLM ι (u m).toContinuousLinearMap (memOp (u m)) x - y x) k
    have hA' : Tendsto (fun m ↦ (u m).toContinuousLinearMap) atTop (𝓝 A) := by
      simpa only [Function.comp_def, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using hA
    have h2 : Tendsto (fun m ↦ (u m).toContinuousLinearMap (x.toSeq k))
        atTop (𝓝 (A (x.toSeq k))) :=
      ((ContinuousLinearMap.apply 𝕜 Y (x.toSeq k)).continuous.tendsto A).comp hA'
    have heq1 : (fun m ↦ (absSummingOpCLM ι (u m).toContinuousLinearMap
        (memOp (u m)) x).toSeq k) = fun m ↦ (u m).toContinuousLinearMap (x.toSeq k) :=
      funext fun m ↦ absSummingOpCLM_toSeq ι X Y (memOp (u m)) x k
    rw [heq1] at h1; exact tendsto_nhds_unique h1 h2
  have hAmem : A ∈ absSummingOperators ι X Y :=
    (mem_absSummingOperators_iff ι X Y).2 fun x ↦ by
      simpa only [← hy_eq x] using (y x).mem_strongSeq
  let T : AbsSumming ι X Y :=
    ⟨A, OperatorGauge.mem_finiteSubmodule.2
      ((mem_absSummingOperators_iff_gauge_lt_top ι X Y).1 hAmem)⟩
  refine ⟨T, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_absSumming_eq_opNorm]
  have hle_half : ‖absSummingOpCLM ι (u m - T).toContinuousLinearMap (memOp (u m - T))‖ ≤
      ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
    have hlim_norm : Tendsto (fun n ↦ ‖strongSeqOfOp (u m - u n).toContinuousLinearMap
        (memOp (u m - u n)) x‖) atTop
        (𝓝 ‖absSummingOpCLM ι (u m - T).toContinuousLinearMap (memOp (u m - T)) x‖) := by
      have heq_seq (n : ℕ) : strongSeqOfOp (u m - u n).toContinuousLinearMap (memOp (u m - u n)) x =
          absSummingOpCLM ι (u m).toContinuousLinearMap (memOp (u m)) x -
            absSummingOpCLM ι (u n).toContinuousLinearMap (memOp (u n)) x :=
        StrongSeqSpace.ext (funext fun _ ↦ rfl)
      have heq_lim : absSummingOpCLM ι (u m).toContinuousLinearMap (memOp (u m)) x - y x =
          absSummingOpCLM ι (u m - T).toContinuousLinearMap (memOp (u m - T)) x :=
        StrongSeqSpace.ext (funext fun k ↦ by
          simp only [StrongSeqSpace.toSeq_sub, Pi.sub_apply, absSummingOpCLM_toSeq, hy_eq x k]; rfl)
      exact heq_lim ▸ (tendsto_const_nhds.sub (hy_lim x)).norm.congr fun n ↦
        congrArg norm (heq_seq n).symm
    refine le_of_tendsto hlim_norm (eventually_ge_atTop N |>.mono fun n hn ↦ ?_)
    exact (norm_strongSeqOfOp_le ι X Y (u m - u n) x).trans
      (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hN m hm n hn).le) (norm_nonneg x))
  exact hle_half.trans_lt (half_lt_self hε)

/-- Left composition with a bounded operator preserves `absSummingGauge` up to operator norm. -/
theorem absSummingGauge_comp_left_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace Z] (S : Y →L[𝕜] Z) (T : X →L[𝕜] Y) :
    absSummingGauge ι X Z (S.comp T) ≤ ‖S‖ₑ * absSummingGauge ι X Y T := by
  rcases eq_or_ne S 0 with rfl | hS0
  · simp [absSummingGauge_apply]
  · by_cases hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
    · have hST : ∀ x : WeakSeqSpace ι X,
          (fun n ↦ (‖(S.comp T) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := fun x ↦ by
        obtain ⟨e, he⟩ := hT x
        refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le ⟨(‖S‖ : 𝕜) • e, rfl⟩ fun n ↦ ?_
        rw [ContinuousLinearMap.comp_apply, map_smul, Pi.smul_apply, smul_eq_mul, he, norm_mul,
          RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _)]
        exact S.le_opNorm (T (x.toSeq n))
      rw [absSummingGauge_apply, absSummingGauge_apply,
        absSummingGaugeVal_of_mem hST, absSummingGaugeVal_of_mem hT, ENNReal.mul_iSup]
      refine iSup_le fun x ↦ ?_
      have hnorm : ‖strongSeqOfOp (S.comp T) hST x.1‖ ≤ ‖S‖ * ‖strongSeqOfOp T hT x.1‖ := by
        have hle : ∀ n, ‖ι (strongSeqOfOp (S.comp T) hST x.1).normElem n‖ ≤
            ‖ι ((‖S‖ : 𝕜) • (strongSeqOfOp T hT x.1).normElem) n‖ := fun n ↦ by
          rw [StrongSeqSpace.ι_normElem, map_smul, Pi.smul_apply, smul_eq_mul,
            StrongSeqSpace.ι_normElem]; dsimp only [strongSeqOfOp]
          rw [ContinuousLinearMap.comp_apply, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (norm_nonneg _)]
          exact S.le_opNorm _
        refine ((Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle).trans_eq ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg S), StrongSeqSpace.norm_def]
      calc ‖strongSeqOfOp (S.comp T) hST x.1‖ₑ
          ≤ ENNReal.ofReal (‖S‖ * ‖strongSeqOfOp T hT x.1‖) := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
        _ = ‖S‖ₑ * ‖strongSeqOfOp T hT x.1‖ₑ := by
              rw [ENNReal.ofReal_mul (norm_nonneg S), ofReal_norm, ofReal_norm]
        _ ≤ ‖S‖ₑ * ⨆ y : Metric.closedBall (0 : WeakSeqSpace ι X) 1,
              ‖strongSeqOfOp T hT y.1‖ₑ :=
              mul_le_mul_right (le_iSup (fun y : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
                ‖strongSeqOfOp T hT y.1‖ₑ) x) _
        _ = ⨆ y : Metric.closedBall (0 : WeakSeqSpace ι X) 1,
              ‖S‖ₑ * ‖strongSeqOfOp T hT y.1‖ₑ := by rw [ENNReal.mul_iSup]
    · rw [absSummingGauge_apply, absSummingGauge_apply, absSummingGaugeVal_of_not_mem hT,
        ENNReal.mul_top (eNorm_ne_zero.2 hS0)]; exact le_top

/-- Left ideal property: `S.comp T ∈ absSummingOperators ι X Z` when
`T ∈ absSummingOperators ι X Y`. -/
theorem comp_left_mem_absSummingOperators {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace Z] (S : Y →L[𝕜] Z) {T : X →L[𝕜] Y} (hT : T ∈ absSummingOperators ι X Y) :
    S.comp T ∈ absSummingOperators ι X Z :=
  (mem_absSummingOperators_iff_gauge_lt_top ι X Z).2
    ((absSummingGauge_comp_left_le ι X Y S T).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top ((mem_absSummingOperators_iff_gauge_lt_top ι X Y).1 hT)))

private noncomputable def weakSeqCompLeft {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    (U : X₀ →L[𝕜] X) (x : WeakSeqSpace ι X₀) : WeakSeqSpace ι X where
  toSeq n := U (x.toSeq n)
  mem_weakSeq f := by simpa only [ContinuousLinearMap.comp_apply] using x.mem_weakSeq (f.comp U)

omit [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  [CompleteSpace X] in
private theorem norm_weakSeqCompLeft_le {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    (U : X₀ →L[𝕜] X) (x : WeakSeqSpace ι X₀) :
    ‖weakSeqCompLeft ι (U := U) (x := x)‖ ≤ ‖x‖ * ‖U‖ := by
  rw [WeakSeqSpace.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg U))
    fun f ↦ ?_
  have heq : (weakSeqCompLeft ι (U := U) (x := x)).evalCLM f = x.evalCLM (f.comp U) :=
    (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by simp [weakSeqCompLeft])
  rw [heq]
  exact (x.norm_eval_le (f.comp U)).trans
    ((mul_le_mul_of_nonneg_left (f.opNorm_comp_le U) (norm_nonneg x)).trans_eq (by ring))

/-- Right composition with a bounded operator preserves `absSummingGauge` up to operator norm. -/
theorem absSummingGauge_comp_right_le {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [CompleteSpace X₀] (T : X →L[𝕜] Y) (U : X₀ →L[𝕜] X) :
    absSummingGauge ι X₀ Y (T.comp U) ≤ absSummingGauge ι X Y T * ‖U‖ₑ := by
  rcases eq_or_ne U 0 with rfl | hU0
  · simp [absSummingGauge_apply]
  · by_cases hT : ∀ x : WeakSeqSpace ι X, (fun n ↦ (‖T (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι
    · have hTU : ∀ x : WeakSeqSpace ι X₀,
          (fun n ↦ (‖(T.comp U) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι :=
        fun x ↦ hT (weakSeqCompLeft ι (U := U) (x := x))
      have hUpos : 0 < ‖U‖ := norm_pos_iff.2 hU0
      rw [absSummingGauge_apply, absSummingGauge_apply,
        absSummingGaugeVal_of_mem hTU, absSummingGaugeVal_of_mem hT, ENNReal.iSup_mul]
      refine iSup_le fun x ↦ ?_
      have hx1 : ‖x.1‖ ≤ 1 := by
        have h := Metric.mem_closedBall.1 x.2; rwa [dist_zero_right] at h
      let y : WeakSeqSpace ι X := ((‖U‖⁻¹ : ℝ) : 𝕜) • weakSeqCompLeft ι (U := U) (x := x.1)
      have hy : y ∈ Metric.closedBall (0 : WeakSeqSpace ι X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 hUpos.le)]
        exact (mul_le_mul_of_nonneg_left ((norm_weakSeqCompLeft_le ι (U := U) (x := x.1)).trans
          ((mul_le_mul_of_nonneg_right hx1 (norm_nonneg U)).trans_eq (one_mul _)))
          (inv_nonneg.2 hUpos.le)).trans_eq (inv_mul_cancel₀ hUpos.ne')
      have hscale : strongSeqOfOp (T.comp U) hTU x.1 = (‖U‖ : 𝕜) • strongSeqOfOp T hT y :=
        StrongSeqSpace.ext (funext fun n ↦ by
          simp only [strongSeqOfOp, ContinuousLinearMap.comp_apply, StrongSeqSpace.toSeq_smul,
            Pi.smul_apply, y, WeakSeqSpace.toSeq_smul, weakSeqCompLeft, map_smul, smul_smul,
            ← RCLike.ofReal_mul, mul_inv_cancel₀ hUpos.ne', RCLike.ofReal_one, one_smul])
      rw [hscale, eNorm_smul, ← ofReal_norm ((‖U‖ : 𝕜)), RCLike.norm_ofReal,
        abs_of_nonneg hUpos.le, ofReal_norm, mul_comm]
      exact le_iSup (fun z : Metric.closedBall (0 : WeakSeqSpace ι X) 1 ↦
        ‖strongSeqOfOp T hT z.1‖ₑ * ‖U‖ₑ) ⟨y, hy⟩
    · rw [absSummingGauge_apply, absSummingGauge_apply, absSummingGaugeVal_of_not_mem hT,
        ENNReal.top_mul (eNorm_ne_zero.2 hU0)]; exact le_top

/-- Right ideal property: `T.comp U ∈ absSummingOperators ι X₀ Y` when
`T ∈ absSummingOperators ι X Y`. -/
theorem comp_right_mem_absSummingOperators {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [CompleteSpace X₀] {T : X →L[𝕜] Y} (hT : T ∈ absSummingOperators ι X Y) (U : X₀ →L[𝕜] X) :
    T.comp U ∈ absSummingOperators ι X₀ Y :=
  (mem_absSummingOperators_iff_gauge_lt_top ι X₀ Y).2
    ((absSummingGauge_comp_right_le ι X Y T U).trans_lt
      (ENNReal.mul_lt_top ((mem_absSummingOperators_iff_gauge_lt_top ι X Y).1 hT) eNorm_lt_top))

/-- Every rank-one operator `f.smulRight y` has `absSummingGauge` at most `‖f‖ₑ * ‖y‖ₑ`. -/
theorem absSummingGauge_smulRight_le (f : StrongDual 𝕜 X) (y : Y) :
    absSummingGauge ι X Y (f.smulRight y) ≤ ‖f‖ₑ * ‖y‖ₑ := by
  have hmem : ∀ x : WeakSeqSpace ι X,
      (fun n ↦ (‖(f.smulRight y) (x.toSeq n)‖ : 𝕜)) ∈ Set.range ι := fun x ↦ by
    refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
      ⟨(‖y‖ : 𝕜) • x.evalCLM f, rfl⟩ fun n ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, map_smul, Pi.smul_apply, smul_eq_mul,
      WeakSeqSpace.ι_evalCLM, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (norm_nonneg y), mul_comm]
  rw [absSummingGauge_apply, absSummingGaugeVal_of_mem hmem]
  refine iSup_le fun x ↦ ?_
  have hx1 : ‖x.1‖ ≤ 1 := by
    have h := Metric.mem_closedBall.1 x.2; rwa [dist_zero_right] at h
  have hnorm : ‖strongSeqOfOp (f.smulRight y) hmem x.1‖ ≤ ‖f‖ * ‖y‖ := by
    have hle : ∀ n, ‖ι (strongSeqOfOp (f.smulRight y) hmem x.1).normElem n‖ ≤
        ‖ι ((‖y‖ : 𝕜) • x.1.evalCLM f) n‖ := fun n ↦ by
      rw [StrongSeqSpace.ι_normElem, map_smul, Pi.smul_apply, smul_eq_mul,
        WeakSeqSpace.ι_evalCLM]; dsimp only [strongSeqOfOp]
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_mul, RCLike.norm_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        abs_of_nonneg (norm_nonneg y), mul_comm]
    calc ‖strongSeqOfOp (f.smulRight y) hmem x.1‖
        ≤ ‖(‖y‖ : 𝕜) • x.1.evalCLM f‖ :=
          (Fact.out : IsMonotoneSeqNorm ι).norm_le_of_forall_le hle
      _ = ‖y‖ * ‖x.1.evalCLM f‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y)]
      _ ≤ ‖y‖ * (‖x.1‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (x.1.norm_eval_le f) (norm_nonneg y)
      _ ≤ ‖y‖ * (1 * ‖f‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 (norm_nonneg f)) (norm_nonneg y)
      _ = ‖f‖ * ‖y‖ := by ring
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg f)]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Every rank-one operator `f.smulRight y` belongs to `absSummingOperators ι X Y`. -/
theorem smulRight_mem_absSummingOperators (f : StrongDual 𝕜 X) (y : Y) :
    f.smulRight y ∈ absSummingOperators ι X Y :=
  (mem_absSummingOperators_iff_gauge_lt_top ι X Y).2
    ((absSummingGauge_smulRight_le ι X Y f y).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top))

/-- The `π_λ`-norm of a rank-one operator `f.smulRight y` is at most `‖f‖ * ‖y‖`. -/
theorem norm_smulRight_le (f : StrongDual 𝕜 X) (y : Y) :
    ‖(⟨f.smulRight y,
      OperatorGauge.mem_finiteSubmodule.2
        ((absSummingGauge_smulRight_le ι X Y f y).trans_lt
          (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top))⟩ : AbsSumming ι X Y)‖ ≤ ‖f‖ * ‖y‖ := by
  rw [norm_absSumming_def, ← ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg f) (norm_nonneg y))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((absSummingGauge_smulRight_le ι X Y f y).trans_eq
      (by rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg f)]))

/-- Finite-tuple characterization of `absSummingOperators ι X Y` when `(E, ι)` has the Fatou
sequence property. -/
theorem mem_absSummingOperators_iff_fin (hFatou : HasFatouSeqProperty ι) (T : X →L[𝕜] Y) :
    T ∈ absSummingOperators ι X Y ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (v : Fin n → X),
        ‖StrongSeqSpace.ofFin ι (fun j ↦ T (v j))‖ ≤ C * ‖WeakSeqSpace.ofFin ι v‖ := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · let TAbs : AbsSumming ι X Y :=
      ⟨T, OperatorGauge.mem_finiteSubmodule.2
        ((mem_absSummingOperators_iff_gauge_lt_top ι X Y).1 hT)⟩
    refine ⟨‖TAbs‖, norm_nonneg TAbs, fun n v ↦ ?_⟩
    have heq : StrongSeqSpace.ofFin ι (fun j ↦ T (v j)) =
        strongSeqOfOp T ((mem_absSummingOperators_iff ι X Y).1 hT) (WeakSeqSpace.ofFin ι v) :=
      StrongSeqSpace.ext (funext fun k ↦ by
        simp only [StrongSeqSpace.ofFin_toSeq, strongSeqOfOp, WeakSeqSpace.ofFin_toSeq]
        split_ifs <;> simp)
    rw [heq]; exact norm_strongSeqOfOp_le ι X Y TAbs (WeakSeqSpace.ofFin ι v)
  · rintro ⟨C, hC0, hfin⟩
    rw [mem_absSummingOperators_iff]
    intro x
    have hSpan : HasFinSpanSeq ι := Fact.out
    refine hFatou.mem_range_of_bddAbove hSpan ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨N, rfl⟩
    let v : Fin N → X := fun j ↦ x.toSeq j.1
    have hElem : (∑ k ∈ Finset.range N, (‖T (x.toSeq k)‖ : 𝕜) • hSpan.unitVec k) =
        (StrongSeqSpace.ofFin ι (fun j ↦ T (v j))).normElem :=
      (Fact.out : IsBKSpace ι).injective (funext fun k ↦ by
        simp only [StrongSeqSpace.ι_normElem, StrongSeqSpace.ofFin_toSeq, map_sum, map_smul,
          Finset.sum_apply, Pi.smul_apply, hSpan.apply_unitVec, smul_eq_mul, v]
        by_cases hk : k < N
        · rw [dite_eq_left hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [unitSeq_ne hjk.symm]
          · intro hm; exact (hm (Finset.mem_range.2 hk)).elim
        · rw [dite_eq_right hk, Finset.sum_eq_zero]
          · simp
          · intro j hj; rw [Finset.mem_range] at hj; have hjk : j ≠ k := by omega
            rw [unitSeq_ne hjk.symm, mul_zero])
    have hpref : WeakSeqSpace.ofFin ι v = x.prefixSeq N :=
      WeakSeqSpace.ext (funext fun k ↦ by
        simp only [WeakSeqSpace.ofFin_toSeq, WeakSeqSpace.prefixSeq_toSeq, v]; split_ifs <;> rfl)
    dsimp only; rw [hElem, ← StrongSeqSpace.norm_def]
    exact (hfin N v).trans (mul_le_mul_of_nonneg_left (hpref ▸ x.prefix_norm_le N) hC0)

end AbsSummingOperators

universe uK uE uX uY

/-- Maximality of the operator ideal `(Π_λ, π_λ)` (`Proposition 2.4` / `max of E-summing`): if all
finite-rank contractions `B : X₀ →L[𝕜] X` and `A : Y →L[𝕜] Y₀` satisfy `π_λ(A ∘ T ∘ B) ≤ C`, then
`T ∈ Π_λ(X, Y)`. -/
theorem absSumming_maximal {𝕜 : Type uK} {E : Type uE} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    (X : Type uX) (Y : Type uY) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hAK : IsAKSpace ι) (hPerf : IsKoethePerfect ι) (T : X →L[𝕜] Y)
    (hmax : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X₀ Y₀ : Type uK) [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
        [CompleteSpace X₀] [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
        (B : X₀ →L[𝕜] X) (A : Y →L[𝕜] Y₀),
        FiniteDimensional 𝕜 (LinearMap.range B.toLinearMap) →
        FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) →
        ‖B‖ ≤ 1 → ‖A‖ ≤ 1 →
        absSummingGauge ι X₀ Y₀ (A.comp (T.comp B)) ≤ ENNReal.ofReal C) :
    T ∈ absSummingOperators ι X Y := by
  have hFatou : HasFatouSeqProperty ι :=
    hasFatouSeqProperty_of_bddAbove hAK.hasFinSpanSeq fun _ ⟨M, hM⟩ ↦
      hPerf.mem_range_of_bddAbove_partialSum hAK.isBKSpace hAK.hasFinSpanSeq
        fun N ↦ hM ⟨N, rfl⟩
  obtain ⟨C, hC0, hfin_op⟩ := hmax
  obtain ⟨c, hc_pos, hc_bidual⟩ :=
    exists_pos_mul_norm_le_koetheDualNorm_bidual (ι := ι) hPerf
  rw [mem_absSummingOperators_iff_fin ι X Y hFatou]
  refine ⟨C * c⁻¹, by positivity, fun n v ↦ ?_⟩
  let w : WeakSeqSpace ι X := WeakSeqSpace.ofFin ι v
  rcases eq_or_ne w 0 with hw0 | hwne
  · have hv0 : ∀ j : Fin n, v j = 0 := fun j ↦ by
      simpa [w] using congrFun (congrArg WeakSeqSpace.toSeq hw0) j.1
    have hz : StrongSeqSpace.ofFin ι (fun j ↦ T (v j)) = 0 := StrongSeqSpace.ext (funext fun k ↦ by
      simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_zero, Pi.zero_apply]
      split_ifs with hk
      · rw [hv0 ⟨k, hk⟩, map_zero]
      · rfl)
    dsimp only [w] at hw0; rw [hz, hw0, norm_zero, norm_zero, mul_zero]
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hwne
    let v' : Fin n → X := fun j ↦ ((‖w‖⁻¹ : ℝ) : 𝕜) • v j
    let hSpanDual := hasFinSpanSeq_koetheDualSpace ι
    let BL : KoetheDualSpace ι →ₗ[𝕜] X :=
      { toFun b := ∑ j : Fin n, b.toSeq j.1 • v' j
        map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
        map_smul' _ _ := by simp [smul_smul, Finset.smul_sum] }
    have hBL_bound (b : KoetheDualSpace ι) : ‖BL b‖ ≤ 1 * ‖b‖ := by
      rw [one_mul]; refine NormedSpace.norm_le_dual_bound 𝕜 _ (norm_nonneg b) fun f ↦ ?_
      have hf_eq : f (BL b) = ((‖w‖⁻¹ : ℝ) : 𝕜) * ∑ j : Fin n, b.toSeq j.1 * f (v j) := by
        simp only [BL, LinearMap.coe_mk, AddHom.coe_mk, v', map_sum, map_smul, smul_eq_mul,
          Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hf_eq, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hwpos.le)]
      have hsum_le : ‖∑ j : Fin n, b.toSeq j.1 * f (v j)‖ ≤ ‖w‖ * ‖b‖ * ‖f‖ := by
        have htsum_eq : (∑' k, ‖ι (w.evalCLM f) k‖ * ‖b.toSeq k‖) =
            ∑ j : Fin n, ‖f (v j)‖ * ‖b.toSeq j.1‖ := by
          rw [tsum_eq_sum (s := Finset.range n)]
          · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [WeakSeqSpace.ι_evalCLM, WeakSeqSpace.ofFin_toSeq, dite_eq_left j.2]
          · intro k hk; rw [Finset.mem_range] at hk
            rw [WeakSeqSpace.ι_evalCLM, WeakSeqSpace.ofFin_toSeq, dite_eq_right hk,
              map_zero, norm_zero, zero_mul]
        calc ‖∑ j : Fin n, b.toSeq j.1 * f (v j)‖
            ≤ ∑ j : Fin n, ‖b.toSeq j.1 * f (v j)‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, ‖f (v j)‖ * ‖b.toSeq j.1‖ :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, mul_comm]
          _ = ∑' k, ‖ι (w.evalCLM f) k‖ * ‖b.toSeq k‖ := htsum_eq.symm
          _ ≤ ‖w.evalCLM f‖ * ‖b‖ :=
              sum_norm_mul_le_norm_mul_koetheDualNorm Fact.out b.mem_koetheDual _
          _ ≤ (‖w‖ * ‖f‖) * ‖b‖ := mul_le_mul_of_nonneg_right (w.norm_eval_le f) (norm_nonneg b)
          _ = ‖w‖ * ‖b‖ * ‖f‖ := by ring
      calc ‖w‖⁻¹ * ‖∑ j : Fin n, b.toSeq j.1 * f (v j)‖
          ≤ ‖w‖⁻¹ * (‖w‖ * ‖b‖ * ‖f‖) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hwpos.le)
        _ = ‖b‖ * ‖f‖ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul]
    let B : KoetheDualSpace ι →L[𝕜] X := BL.mkContinuous 1 hBL_bound
    have hB_fin : FiniteDimensional 𝕜 (LinearMap.range B.toLinearMap) := by
      have hle : LinearMap.range B.toLinearMap ≤ Submodule.span 𝕜 (Set.range v') := by
        rintro _ ⟨b, rfl⟩
        change ∑ j : Fin n, b.toSeq j.1 • v' j ∈ Submodule.span 𝕜 (Set.range v')
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ (b.toSeq j.1) (Submodule.subset_span (Set.mem_range_self j))
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range v')) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v')
      exact Submodule.finiteDimensional_of_le hle
    have hg_ex : ∀ j : Fin n,
        ∃ g : StrongDual 𝕜 Y, ‖g‖ ≤ 1 ∧ ‖g (T (v' j))‖ = ‖T (v' j)‖ := fun j ↦ by
      rcases eq_or_ne (T (v' j)) 0 with h0 | hne
      · exact ⟨0, by simp, by simp [h0]⟩
      · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector 𝕜 (T (v' j)) (norm_ne_zero_iff.2 hne)
        exact ⟨g, hg1.le, by rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]⟩
    choose g hg1 hgx using hg_ex
    let AL : Y →ₗ[𝕜] (Fin n → 𝕜) :=
      { toFun y j := g j y
        map_add' _ _ := funext fun _ ↦ map_add _ _ _
        map_smul' _ _ := funext fun _ ↦ map_smul _ _ _ }
    let A : Y →L[𝕜] (Fin n → 𝕜) := AL.mkContinuous 1 fun y ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro j; exact ((g j).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) (hg1 j))
    have hB_norm : ‖B‖ ≤ 1 := LinearMap.mkContinuous_norm_le BL zero_le_one hBL_bound
    have hA_norm : ‖A‖ ≤ 1 := LinearMap.mkContinuous_norm_le AL zero_le_one _
    have hgauge_le := hfin_op _ _ B A hB_fin inferInstance hB_norm hA_norm
    let u : WeakSeqSpace ι (KoetheDualSpace ι) :=
      WeakSeqSpace.ofFin ι (fun j : Fin n ↦ hSpanDual.unitVec j.1)
    have hu_norm : ‖u‖ ≤ c⁻¹ := by
      rw [WeakSeqSpace.norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc_pos.le) fun Φ ↦ ?_
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
      refine (hc_bidual (u.evalCLM Φ)).1.trans (koetheDualNorm_le_of_forall fun b hb ↦ ?_)
      have hb1 : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
      let coeff (k : ℕ) : 𝕜 :=
        (if Φ (hSpanDual.unitVec k) = 0 then 0
          else (‖Φ (hSpanDual.unitVec k)‖ : 𝕜) / Φ (hSpanDual.unitVec k)) *
        (‖b.toSeq k‖ : 𝕜)
      have hcoeff_norm (k : ℕ) : ‖coeff k‖ ≤ ‖b.toSeq k‖ := by
        dsimp only [coeff]; rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        split_ifs with h0
        · simp
        · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.2 h0)]
      let b_fin : KoetheDualSpace ι := ∑ k ∈ Finset.range n, coeff k • hSpanDual.unitVec k
      have hb_fin_seq (k : ℕ) : b_fin.toSeq k = if k < n then coeff k else 0 := by
        simpa only [koetheDualToSeqLM_apply] using hSpanDual.apply_sum_unitVec coeff n k
      have hb_fin_le : ‖b_fin‖ ≤ ‖b‖ :=
        (isMonotoneSeqNorm_koetheDualSpace Fact.out).norm_le_of_forall_le fun k ↦ by
          rw [koetheDualToSeqLM_apply, koetheDualToSeqLM_apply, hb_fin_seq k]
          split_ifs with hk
          · exact hcoeff_norm k
          · simp
      have htsum_eq : (∑' k, ‖koetheDualToSeqLM ι b k‖ * ‖ι (u.evalCLM Φ) k‖) = ‖Φ b_fin‖ := by
        have hsum_fin : (∑' k, ‖koetheDualToSeqLM ι b k‖ * ‖ι (u.evalCLM Φ) k‖) =
            ∑ k ∈ Finset.range n, ‖b.toSeq k‖ * ‖Φ (hSpanDual.unitVec k)‖ := by
          rw [tsum_eq_sum (s := Finset.range n)]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [koetheDualToSeqLM_apply, WeakSeqSpace.ι_evalCLM, WeakSeqSpace.ofFin_toSeq,
              dite_eq_left (Finset.mem_range.1 hk)]
          · intro k hk; rw [WeakSeqSpace.ι_evalCLM, WeakSeqSpace.ofFin_toSeq,
              dite_eq_right (Finset.mem_range.not.1 hk), map_zero, norm_zero, mul_zero]
        have hΦ_val : Φ b_fin =
            ((∑ k ∈ Finset.range n, ‖b.toSeq k‖ * ‖Φ (hSpanDual.unitVec k)‖ : ℝ) : 𝕜) := by
          simp only [b_fin, coeff, map_sum, map_smul, smul_eq_mul, RCLike.ofReal_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h0 : Φ (hSpanDual.unitVec k) = 0
          · simp [h0]
          · rw [ite_eq_right h0, mul_right_comm, div_mul_cancel₀ _ h0, mul_comm]
        rw [hsum_fin, hΦ_val, RCLike.norm_ofReal,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      rw [htsum_eq]
      exact (Φ.le_opNorm b_fin).trans
        ((mul_le_mul_of_nonneg_left (hb_fin_le.trans hb1) (norm_nonneg Φ)).trans_eq (mul_one _))
    have hmem_ATB : A.comp (T.comp B) ∈ absSummingOperators ι (KoetheDualSpace ι) (Fin n → 𝕜) :=
      (mem_absSummingOperators_iff_gauge_lt_top ι (KoetheDualSpace ι) (Fin n → 𝕜)).2
        (hgauge_le.trans_lt ENNReal.ofReal_lt_top)
    let ATBAbs : AbsSumming ι (KoetheDualSpace ι) (Fin n → 𝕜) :=
      ⟨A.comp (T.comp B),
        OperatorGauge.mem_finiteSubmodule.2 (hgauge_le.trans_lt ENNReal.ofReal_lt_top)⟩
    have hnorm_ATB : ‖ATBAbs‖ ≤ C := by
      rw [norm_absSumming_def, ← ENNReal.toReal_ofReal hC0]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hgauge_le
    have hBu (j : Fin n) : B (hSpanDual.unitVec j.1) = v' j := by
      simp only [B, LinearMap.mkContinuous_apply, BL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · have h1 : (hSpanDual.unitVec j.1).toSeq j.1 = 1 := by
          rw [← koetheDualToSeqLM_apply, hSpanDual.apply_unitVec, unitSeq_self]
        rw [h1, one_smul]
      · intro i _ hij
        have h0 : (hSpanDual.unitVec j.1).toSeq i.1 = 0 := by
          rw [← koetheDualToSeqLM_apply, hSpanDual.apply_unitVec,
            unitSeq_ne (fun h : i.1 = j.1 ↦ hij (Fin.ext h))]
        rw [h0, zero_smul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hATBu_norm (j : Fin n) : ‖(A.comp (T.comp B)) (hSpanDual.unitVec j.1)‖ = ‖T (v' j)‖ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hBu j]
      refine le_antisymm ((A.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))) ?_
      rw [← hgx j]; exact norm_le_pi_norm (A (T (v' j))) j
    have hseq_eq : ‖StrongSeqSpace.ofFin ι (fun j ↦ T (v' j))‖ =
        ‖strongSeqOfOp (A.comp (T.comp B))
          ((mem_absSummingOperators_iff ι (KoetheDualSpace ι) (Fin n → 𝕜)).1 hmem_ATB) u‖ := by
      rw [StrongSeqSpace.norm_def, StrongSeqSpace.norm_def]; congr 1
      refine hAK.isBKSpace.injective (funext fun k ↦ ?_)
      simp only [StrongSeqSpace.ι_normElem, StrongSeqSpace.ofFin_toSeq, strongSeqOfOp,
        WeakSeqSpace.ofFin_toSeq, u]
      by_cases hk : k < n
      · rw [dite_eq_left hk, dite_eq_left hk, hATBu_norm ⟨k, hk⟩]
      · rw [dite_eq_right hk, dite_eq_right hk, map_zero, norm_zero]; simp
    have hscale_fin : StrongSeqSpace.ofFin ι (fun j ↦ T (v' j)) =
        ((‖w‖⁻¹ : ℝ) : 𝕜) • StrongSeqSpace.ofFin ι (fun j ↦ T (v j)) :=
      StrongSeqSpace.ext (funext fun k ↦ by
        simp only [StrongSeqSpace.ofFin_toSeq, StrongSeqSpace.toSeq_smul, Pi.smul_apply, v',
          map_smul]; split_ifs <;> simp)
    have hle_prod :=
      (hseq_eq ▸ norm_strongSeqOfOp_le ι (KoetheDualSpace ι) (Fin n → 𝕜) ATBAbs u).trans
        (mul_le_mul hnorm_ATB hu_norm (norm_nonneg u) hC0)
    rw [hscale_fin, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hwpos.le),
      inv_mul_le_iff₀ hwpos] at hle_prod
    calc ‖StrongSeqSpace.ofFin ι fun j ↦ T (v j)‖
        ≤ ‖w‖ * (C * c⁻¹) := hle_prod
      _ = C * c⁻¹ * ‖WeakSeqSpace.ofFin ι v‖ := by dsimp [w]; ring

/-! ### Section 2: $\lambda$-Limited Sets and Operators -/

section LambdaLimited

/-- A subset `A` of `X` is **$\lambda$-limited** (`Definition 3.9`) if for every
`F : WeakStarSeqSpace ι X`, there exists `e : E` such that `‖F.toSeq n x‖ ≤ ‖ι e n‖` for all
`n : ℕ` and `x ∈ A`. -/
def IsLambdaLimitedSet {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (A : Set X) : Prop :=
  ∀ F : WeakStarSeqSpace ι X, ∃ e : E, ∀ (n : ℕ), ∀ x ∈ A, ‖F.toSeq n x‖ ≤ ‖ι e n‖

theorem isLambdaLimitedSet_def {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (A : Set X) :
    IsLambdaLimitedSet ι A ↔
      ∀ F : WeakStarSeqSpace ι X, ∃ e : E, ∀ (n : ℕ), ∀ x ∈ A, ‖F.toSeq n x‖ ≤ ‖ι e n‖ :=
  Iff.rfl

/-- A continuous linear operator `T : X →L[𝕜] Y` is **$\lambda$-limited** (`Definition 3.9`) if
the image `T '' Metric.closedBall 0 1` of the closed unit ball is $\lambda$-limited in `Y`. -/
def IsLambdaLimitedOp {𝕜 E X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (T : X →L[𝕜] Y) : Prop :=
  IsLambdaLimitedSet ι (T '' Metric.closedBall (0 : X) 1)

theorem isLambdaLimitedOp_def {𝕜 E X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (T : X →L[𝕜] Y) :
    IsLambdaLimitedOp ι T ↔ IsLambdaLimitedSet ι (T '' Metric.closedBall (0 : X) 1) :=
  Iff.rfl

theorem isLambdaLimitedOp_iff {𝕜 E X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (T : X →L[𝕜] Y) :
    IsLambdaLimitedOp ι T ↔
      ∀ F : WeakStarSeqSpace ι Y, ∃ e : E,
        ∀ (n : ℕ), ∀ x ∈ Metric.closedBall (0 : X) 1, ‖F.toSeq n (T x)‖ ≤ ‖ι e n‖ :=
  ⟨fun h F ↦ let ⟨e, he⟩ := h F; ⟨e, fun n x hx ↦ he n (T x) ⟨x, hx, rfl⟩⟩,
   fun h F ↦ let ⟨e, he⟩ := h F; ⟨e, by rintro n _ ⟨x, hx, rfl⟩; exact he n x hx⟩⟩

end LambdaLimited

/-! ### Section 3: Characterization of $\lambda^{\mathrm{mid}}(X)$ via $\lambda$-Limited
Operators -/

section KoetheSeriesCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- The series operator `E_{\bar{x}} : KoetheDualSpace ι →L[𝕜] X` sending `b ↦ ∑' n, b n • x n`,
constructed via the Banach–Steinhaus uniform boundedness principle. -/
noncomputable def koetheSeriesOp (x : ℕ → X)
    (hx : ∀ b : KoetheDualSpace ι, Summable fun n ↦ b.toSeq n • x n) :
    KoetheDualSpace ι →L[𝕜] X :=
  let S : ℕ → KoetheDualSpace ι →L[𝕜] X := fun N ↦
    ∑ n ∈ Finset.range N, ((isBKSpace_koetheDualSpace (ι := ι)).coordCLM n).smulRight (x n)
  have hS_tendsto (b : KoetheDualSpace ι) :
      Tendsto (fun N ↦ S N b) atTop (𝓝 (∑' n, b.toSeq n • x n)) := by
    have heq : (fun N ↦ S N b) = fun N ↦ ∑ n ∈ Finset.range N, b.toSeq n • x n :=
      funext fun N ↦ by simp [S]
    rw [heq]; exact (hx b).hasSum.tendsto_sum_nat
  have hbdd : ∀ b : KoetheDualSpace ι, ∃ C : ℝ, ∀ N, ‖S N b‖ ≤ C := fun b ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hS_tendsto b))
    exact ⟨M, fun N ↦ hM (S N b) ⟨N, rfl⟩⟩
  let hC := banach_steinhaus hbdd
  let L : KoetheDualSpace ι →ₗ[𝕜] X :=
    { toFun b := ∑' n, b.toSeq n • x n
      map_add' b₁ b₂ := by
        simp_rw [KoetheDualSpace.toSeq_add, Pi.add_apply, add_smul]
        exact (hx b₁).tsum_add (hx b₂)
      map_smul' c b := by
        have heq : (fun n ↦ (c • b).toSeq n • x n) = fun n ↦ c • (b.toSeq n • x n) :=
          funext fun n ↦ by rw [KoetheDualSpace.toSeq_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [heq]; exact ((hx b).hasSum.const_smul c).tsum_eq }
  L.mkContinuous (max hC.choose 0) fun b ↦
    le_of_tendsto (hS_tendsto b).norm (Eventually.of_forall fun N ↦
      ((S N).le_opNorm b).trans
        (mul_le_mul_of_nonneg_right ((hC.choose_spec N).trans (le_max_left _ 0)) (norm_nonneg b)))

omit [CompleteSpace X] in
@[simp] theorem koetheSeriesOp_apply (x : ℕ → X)
    (hx : ∀ b : KoetheDualSpace ι, Summable fun n ↦ b.toSeq n • x n)
    (b : KoetheDualSpace ι) :
    koetheSeriesOp ι x hx b = ∑' n, b.toSeq n • x n := by
  dsimp only [koetheSeriesOp]; rw [LinearMap.mkContinuous_apply]; rfl

/-- Characterization of $\lambda^{\mathrm{mid}}(X)$ via $\lambda$-limited series operators
(`Proposition 3.10`): under `IsKoethePerfect ι` and `HasNormIterationProp ι`, `(x_n)` belongs
to $\lambda^{\mathrm{mid}}(X)$ iff `koetheSeriesOp ι x hx` is $\lambda$-limited. -/
theorem mem_midSeq_iff_isLambdaLimitedOp_koetheSeriesOp
    [Fact (IsNormalSeqSpace ι)]
    (hPerf : IsKoethePerfect ι) (hNIP : HasNormIterationProp ι)
    (x : ℕ → X) (hx : ∀ b : KoetheDualSpace ι, Summable fun n ↦ b.toSeq n • x n) :
    (∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (x n)‖ : 𝕜)) ∈ Set.range ι) ↔
      IsLambdaLimitedOp ι (koetheSeriesOp ι x hx) := by
  rw [isLambdaLimitedOp_iff]
  refine ⟨fun hmid F ↦ ?_, fun hlim F ↦ ?_⟩
  · let α : StrongSeqSpace ι E := ⟨fun n ↦ F.evalCLM (x n), hmid F⟩
    obtain ⟨_, αT, hαT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP α
    refine ⟨αT.normElem, fun j b hb ↦ ?_⟩
    have hb1 : koetheDualNorm ι b.toSeq ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, KoetheDualSpace.norm_def] using hb
    have hfb : F.toSeq j (koetheSeriesOp ι x hx b) = ∑' n, b.toSeq n * F.toSeq j (x n) := by
      rw [koetheSeriesOp_apply, (F.toSeq j).map_tsum (hx b)]
      exact tsum_congr fun n ↦ by rw [map_smul, smul_eq_mul]
    have hsum_F : Summable fun n ↦ ‖ι (αT.toSeq j) n‖ * ‖b.toSeq n‖ := by
      simpa only [mul_comm] using
        mem_koetheDual_iff.1 b.mem_koetheDual (ι (αT.toSeq j)) ⟨αT.toSeq j, rfl⟩
    rw [hfb, StrongSeqSpace.ι_normElem]; dsimp only
    rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    calc ‖∑' n, b.toSeq n * F.toSeq j (x n)‖
        ≤ ∑' n, ‖b.toSeq n * F.toSeq j (x n)‖ :=
          norm_tsum_le_tsum_norm (hsum_F.congr fun n ↦ by
            rw [hαT_eq j n, WeakStarSeqSpace.ι_evalCLM, norm_mul, mul_comm])
      _ = ∑' n, ‖ι (αT.toSeq j) n‖ * ‖b.toSeq n‖ :=
          tsum_congr fun n ↦ by rw [hαT_eq j n, WeakStarSeqSpace.ι_evalCLM, norm_mul, mul_comm]
      _ ≤ ‖αT.toSeq j‖ * koetheDualNorm ι b.toSeq :=
          sum_norm_mul_le_norm_mul_koetheDualNorm Fact.out b.mem_koetheDual (αT.toSeq j)
      _ ≤ ‖αT.toSeq j‖ * 1 := mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)
      _ = ‖αT.toSeq j‖ := mul_one _
  · obtain ⟨e₀, he₀⟩ := hlim F
    obtain ⟨c, hc_pos, hc_bidual⟩ := exists_pos_mul_norm_le_koetheDualNorm_bidual (ι := ι) hPerf
    have hpart_bdd (j : ℕ) (b : KoetheDualSpace ι)
        (hb : b ∈ Metric.closedBall (0 : KoetheDualSpace ι) 1) (N : ℕ) :
        ∑ n ∈ Finset.range N, ‖koetheDualToSeqLM ι b n‖ * ‖F.toSeq j (x n)‖ ≤ ‖ι e₀ j‖ := by
      let βN : ℕ → 𝕜 := fun n ↦ if n < N then
        (if F.toSeq j (x n) = 0 then 0
          else (‖F.toSeq j (x n)‖ : 𝕜) / F.toSeq j (x n) * (‖b.toSeq n‖ : 𝕜)) else 0
      have hβN_mem : βN ∈ koetheDual (Set.range ι) :=
        mem_koetheDual_iff.2 fun _ _ ↦ summable_of_ne_finset_zero (s := Finset.range N)
          fun n hn ↦ by rw [Finset.mem_range] at hn; simp [βN, hn]
      let bN : KoetheDualSpace ι := ⟨βN, hβN_mem⟩
      have hbN_le : ‖bN‖ ≤ ‖b‖ :=
        (isMonotoneSeqNorm_koetheDualSpace Fact.out).norm_le_of_forall_le fun n ↦ by
          simp only [koetheDualToSeqLM_apply, bN, βN]; split_ifs with hn h0
          · simp
          · rw [norm_mul, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.2 h0), one_mul, RCLike.norm_ofReal,
              abs_of_nonneg (norm_nonneg _)]
          · simp
      have hbN_mem : bN ∈ Metric.closedBall (0 : KoetheDualSpace ι) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢; exact hbN_le.trans hb
      have hfb (b' : KoetheDualSpace ι) :
          F.toSeq j (koetheSeriesOp ι x hx b') = ∑' n, b'.toSeq n * F.toSeq j (x n) := by
        rw [koetheSeriesOp_apply, (F.toSeq j).map_tsum (hx b')]
        exact tsum_congr fun n ↦ by rw [map_smul, smul_eq_mul]
      have hsum_bN : (∑' n, bN.toSeq n * F.toSeq j (x n)) =
          ((∑ n ∈ Finset.range N, ‖b.toSeq n‖ * ‖F.toSeq j (x n)‖ : ℝ) : 𝕜) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · simp only [RCLike.ofReal_sum, RCLike.ofReal_mul]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_range] at hn; simp only [bN, βN, ite_true, hn]
          by_cases h0 : F.toSeq j (x n) = 0
          · simp [h0]
          · rw [ite_eq_right h0, mul_right_comm, div_mul_cancel₀ _ h0, mul_comm]
        · intro n hn; rw [Finset.mem_range] at hn; simp [bN, βN, hn]
      have hnorm_bN : ‖F.toSeq j (koetheSeriesOp ι x hx bN)‖ =
          ∑ n ∈ Finset.range N, ‖koetheDualToSeqLM ι b n‖ * ‖F.toSeq j (x n)‖ := by
        rw [hfb bN, hsum_bN, RCLike.norm_ofReal,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [koetheDualToSeqLM_apply]
      rw [← hnorm_bN]; exact he₀ j bN hbN_mem
    have hcol_bdd (j : ℕ) :
        ∀ b ∈ Metric.closedBall (0 : KoetheDualSpace ι) 1,
          (∑' n, ‖koetheDualToSeqLM ι b n‖ * ‖F.toSeq j (x n)‖) ≤ ‖ι e₀ j‖ := fun b hb ↦
      (summable_of_sum_range_le (fun _ ↦ by positivity) (hpart_bdd j b hb)).tsum_le_of_sum_range_le
        (hpart_bdd j b hb)
    have hrow_mem (j : ℕ) : (fun n ↦ F.toSeq j (x n)) ∈ Set.range ι := by
      rw [isKoethePerfect_def] at hPerf
      rw [← hPerf, mem_koetheDual_iff]; intro β hβ
      obtain ⟨b, rfl⟩ := (range_koetheDualToSeqLM ι).symm.subset hβ
      rcases eq_or_ne b 0 with rfl | hbne
      · simp
      · have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hbne
        let u : KoetheDualSpace ι := ((‖b‖⁻¹ : ℝ) : 𝕜) • b
        have hu : u ∈ Metric.closedBall (0 : KoetheDualSpace ι) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (inv_nonneg.2 hbpos.le), inv_mul_cancel₀ hbpos.ne']
        have hsumm : Summable fun n ↦ ‖koetheDualToSeqLM ι u n‖ * ‖F.toSeq j (x n)‖ :=
          summable_of_sum_range_le (fun _ ↦ by positivity) (hpart_bdd j u hu)
        refine (hsumm.mul_left ‖b‖).congr fun n ↦ ?_
        simp only [u, koetheDualToSeqLM_apply, KoetheDualSpace.toSeq_smul, Pi.smul_apply,
          smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hbpos.le),
          ← mul_assoc, mul_inv_cancel₀ hbpos.ne', one_mul]
    let y : ℕ → E := fun j ↦ (hrow_mem j).choose
    have hy_eq (j : ℕ) : ι (y j) = fun n ↦ F.toSeq j (x n) := (hrow_mem j).choose_spec
    have hy_norm_mem : (fun j ↦ (‖y j‖ : 𝕜)) ∈ Set.range ι := by
      refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
        ⟨((c⁻¹ : ℝ) : 𝕜) • e₀, rfl⟩ fun j ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (inv_nonneg.2 hc_pos.le),
        inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
      refine (hc_bidual (y j)).1.trans ?_
      rw [hy_eq j]; exact koetheDualNorm_le_of_forall (hcol_bdd j)
    let ySeq : StrongSeqSpace ι E := ⟨y, hy_norm_mem⟩
    obtain ⟨_, yT, hyT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP ySeq
    have hyT_F (n : ℕ) : yT.toSeq n = F.evalCLM (x n) :=
      (Fact.out : IsBKSpace ι).injective (funext fun j ↦ by
        rw [hyT_eq n j, WeakStarSeqSpace.ι_evalCLM, congrFun (hy_eq j) n])
    have heq_norm : (fun n ↦ (‖F.evalCLM (x n)‖ : 𝕜)) = ι yT.normElem :=
      funext fun n ↦ by rw [StrongSeqSpace.ι_normElem]; dsimp only; rw [hyT_F n]
    rw [heq_norm]; exact ⟨yT.normElem, rfl⟩

/-- When `KoetheDualSpace ι` has the AK-property, `fun n ↦ b.toSeq n • x.toSeq n` is summable in
`X` for every `x : MidSeqSpace ι X` and `b : KoetheDualSpace ι`. -/
theorem summable_koethe_smul_of_isAKSpace_koetheDual
    [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hAK_dual : IsAKSpace (koetheDualToSeqLM ι))
    (x : MidSeqSpace ι X) (b : KoetheDualSpace ι) :
    Summable fun n ↦ b.toSeq n • x.toSeq n := by
  let xw : WeakSeqSpace ι X := midToWeak x
  let hSpan_dual := hasFinSpanSeq_koetheDualSpace ι
  let tail : ℕ → KoetheDualSpace ι :=
    fun M ↦ b - ∑ k ∈ Finset.range M, b.toSeq k • hSpan_dual.unitVec k
  have htail_seq (M n : ℕ) : (tail M).toSeq n = if n < M then 0 else b.toSeq n := by
    simp only [tail, KoetheDualSpace.toSeq_sub, Pi.sub_apply]
    have hsum : (∑ k ∈ Finset.range M, b.toSeq k • hSpan_dual.unitVec k).toSeq n =
        if n < M then b.toSeq n else 0 := by
      simpa only [koetheDualToSeqLM_apply] using hSpan_dual.apply_sum_unitVec b.toSeq M n
    rw [hsum]; split_ifs <;> simp
  have htail_lim : Tendsto (fun M ↦ ‖tail M‖) atTop (𝓝 0) := by
    have hsub : Tendsto tail atTop (𝓝 (b - b)) :=
      tendsto_const_nhds.sub (by
        simpa only [koetheDualToSeqLM_apply] using
          hAK_dual.tendsto_section b hSpan_dual.unitVec hSpan_dual.apply_unitVec)
    rw [sub_self] at hsub; simpa only [norm_zero] using hsub.norm
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  have hmul_lim : Tendsto (fun M ↦ ‖xw‖ * ‖tail M‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htail_lim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hmul_lim ε hε
  simp_rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (norm_nonneg xw) (norm_nonneg _))] at hM
  refine ⟨Finset.range M, fun s hs ↦ ?_⟩
  have hs_le : ‖∑ n ∈ s, b.toSeq n • xw.toSeq n‖ ≤ ‖xw‖ * ‖tail M‖ := by
    refine NormedSpace.norm_le_dual_bound 𝕜 _ (mul_nonneg (norm_nonneg xw) (norm_nonneg _))
      fun f ↦ ?_
    have heq : ∑ n ∈ s, b.toSeq n • xw.toSeq n = ∑ n ∈ s, (tail M).toSeq n • xw.toSeq n :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hMn : M ≤ n := not_lt.1 fun h ↦ Finset.disjoint_left.1 hs hn (Finset.mem_range.2 h)
        rw [htail_seq M n, ite_eq_right (not_lt.2 hMn)]
    rw [heq]
    calc ‖f (∑ n ∈ s, (tail M).toSeq n • xw.toSeq n)‖
        = ‖∑ n ∈ s, (tail M).toSeq n * f (xw.toSeq n)‖ := by simp [map_sum, map_smul]
      _ ≤ ∑ n ∈ s, ‖ι (xw.evalCLM f) n‖ * ‖(tail M).toSeq n‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
            rw [WeakSeqSpace.ι_evalCLM, norm_mul, mul_comm])
      _ ≤ ∑' n, ‖ι (xw.evalCLM f) n‖ * ‖(tail M).toSeq n‖ :=
          ((mem_koetheDual_iff.1 (tail M).mem_koetheDual (ι (xw.evalCLM f)) ⟨_, rfl⟩).sum_le_tsum
            s fun _ _ ↦ by positivity)
      _ ≤ ‖xw.evalCLM f‖ * ‖tail M‖ :=
          sum_norm_mul_le_norm_mul_koetheDualNorm Fact.out (tail M).mem_koetheDual _
      _ ≤ (‖xw‖ * ‖tail M‖) * ‖f‖ := by
          rw [KoetheDualSpace.norm_def]
          exact (mul_le_mul_of_nonneg_right (xw.norm_eval_le f)
            (koetheDualNorm_nonneg ι (tail M).toSeq)).trans_eq (by ring)
  simpa only [xw, midToWeak_toSeq] using hs_le.trans_lt (hM M le_rfl)

/-- Continuous linear series operator `KoetheDualSpace ι →L[𝕜] X` associated to
`x : MidSeqSpace ι X` when `KoetheDualSpace ι` has the AK-property. -/
noncomputable def MidSeqSpace.toKoetheCLM
    [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hAK_dual : IsAKSpace (koetheDualToSeqLM ι)) (x : MidSeqSpace ι X) :
    KoetheDualSpace ι →L[𝕜] X :=
  koetheSeriesOp ι x.toSeq (summable_koethe_smul_of_isAKSpace_koetheDual ι hAK_dual x)

@[simp] theorem MidSeqSpace.toKoetheCLM_apply
    [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hAK_dual : IsAKSpace (koetheDualToSeqLM ι)) (x : MidSeqSpace ι X) (b : KoetheDualSpace ι) :
    x.toKoetheCLM ι hAK_dual b = ∑' n, b.toSeq n • x.toSeq n :=
  koetheSeriesOp_apply ι x.toSeq _ b

end KoetheSeriesCharacterization

/-! ### Section 4: Characterization of $\lambda^{\mathrm{mid}}(X)$ via
$\Pi_\lambda(X^*, \lambda)$ -/

section AbsSummingCharacterization

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
  [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Characterization of $\lambda^{\mathrm{mid}}(X)$ via absolutely $\lambda$-summing operators
(`Proposition 3.11`): for a reflexive AK-BK space `(E, ι)` with the norm iteration property,
`(x_n)` lies in $\lambda^{\mathrm{mid}}(X)$ iff `Φ_{\bar{x}} : X^* →L[𝕜] E` belongs to
$\Pi_\lambda(X^*, E)$. -/
theorem mem_midSeq_iff_evalCLM_absSumming
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (hAK : IsAKSpace ι) (hNIP : HasNormIterationProp ι) (x : ℕ → X) :
    (∀ F : WeakStarSeqSpace ι X, (fun n ↦ (‖F.evalCLM (x n)‖ : 𝕜)) ∈ Set.range ι) ↔
      ∃ (hxw : ∀ f : StrongDual 𝕜 X, (fun n ↦ f (x n)) ∈ Set.range ι),
        (⟨x, hxw⟩ : WeakSeqSpace ι X).evalCLM ∈ absSummingOperators ι (StrongDual 𝕜 X) E := by
  have : Fact (IsAKSpace ι) := ⟨hAK⟩
  refine ⟨fun hmid ↦ ?_, ?_⟩
  · let xm : MidSeqSpace ι X := ⟨x, hmid⟩
    refine ⟨mem_weakSeq_of_midSeq xm, ?_⟩
    rw [mem_absSummingOperators_iff]
    intro G
    let F := weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl G
    let α : StrongSeqSpace ι E := ⟨fun n ↦ F.evalCLM (x n), hmid F⟩
    obtain ⟨_, αT, hαT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP α
    let xw : WeakSeqSpace ι X := ⟨x, mem_weakSeq_of_midSeq xm⟩
    have hαT_eval (j : ℕ) : αT.toSeq j = xw.evalCLM (G.toSeq j) :=
      (Fact.out : IsBKSpace ι).injective (funext fun n ↦ by
        rw [hαT_eq j n, WeakStarSeqSpace.ι_evalCLM, WeakSeqSpace.ι_evalCLM]
        exact congrFun (congrArg (fun f : StrongDual 𝕜 X ↦ (f : X → 𝕜))
          (weakSeqSpaceStrongDualEquivWeakStarSeqSpace_apply ι X hRefl G j)) (x n))
    have heq : (fun j ↦ (‖xw.evalCLM (G.toSeq j)‖ : 𝕜)) = ι αT.normElem :=
      funext fun j ↦ by rw [StrongSeqSpace.ι_normElem]; dsimp only; rw [hαT_eval j]
    rw [heq]; exact ⟨αT.normElem, rfl⟩
  · rintro ⟨hxw, habs⟩ F
    let xw : WeakSeqSpace ι X := ⟨x, hxw⟩
    let G := (weakSeqSpaceStrongDualEquivWeakStarSeqSpace ι X hRefl).symm F
    let β : StrongSeqSpace ι E :=
      ⟨fun j ↦ xw.evalCLM (G.toSeq j), (mem_absSummingOperators_iff ι (StrongDual 𝕜 X) E).1 habs G⟩
    obtain ⟨_, βT, hβT_eq, _⟩ := (hasNormIterationProp_def ι).1 hNIP β
    have hβT_eval (n : ℕ) : βT.toSeq n = F.evalCLM (x n) :=
      (Fact.out : IsBKSpace ι).injective (funext fun j ↦ by
        rw [hβT_eq n j, WeakStarSeqSpace.ι_evalCLM, WeakSeqSpace.ι_evalCLM]
        exact congrFun (congrArg (fun f : StrongDual 𝕜 X ↦ (f : X → 𝕜))
          (weakSeqSpaceStrongDualEquivWeakStarSeqSpace_symm_apply ι X hRefl F j)) (x n))
    have heq : (fun n ↦ (‖F.evalCLM (x n)‖ : 𝕜)) = ι βT.normElem :=
      funext fun n ↦ by rw [StrongSeqSpace.ι_normElem]; dsimp only; rw [hβT_eval n]
    rw [heq]; exact ⟨βT.normElem, rfl⟩

end AbsSummingCharacterization

end Papers.arxiv_2405_16846
