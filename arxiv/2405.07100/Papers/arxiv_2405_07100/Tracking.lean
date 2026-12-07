module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v2), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07100.Contraction

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient-Tracking Contraction and Cumulative Error Bounds (`Lemmas 4, 7–8`)

Formalizes Lemma 4 (`lem:bndnss_y`), Lemma 7 (`lem:HSGD`), the corrected initial
gradient-tracking bound (`eq:lem:ref6`: `2 \bar{σ}^2 / b₀ + 2 ‖ν(x^1)‖^2`), and Lemma 8
(`lem:sumy`) for *Analysis of Decentralized Stochastic Successive Convex Approximation for
composite non-convex problems* (`arXiv:2405.07100v2`).

## Main declarations

* `epsilonSeq_step_le`: Lemma 4 (`lem:bndnss_y`) gradient-tracking contraction inequality.
* `phiSeq_init_le`, `upsilonSeq_init_le`, `sum_phiSeq_le`, `sum_upsilonSeq_le`: Lemma 7
  (`lem:HSGD`) initial bounds and cumulative global/network gradient variance bounds.
* `epsilonSeq_init_le`: sharp initial gradient-tracking bound (corrected `eq:lem:ref6`).
* `sum_epsilonSeq_le`: Lemma 8 (`lem:sumy`) cumulative gradient-tracking error bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_07100

section TrackingLemmas

private def trackingDisagreementCLM {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    NetworkSpace n d →L[ℝ] NetworkSpace n d :=
  Matrix.kronIdCLM (W - Matrix.completeConsensus (Fin n))

private lemma trackingDisagreementCLM_apply {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (x : NetworkSpace n d) :
    trackingDisagreementCLM W x = Matrix.kronIdMap W x - consensusLift (networkAvg x) := by
  rw [trackingDisagreementCLM, Matrix.kronIdCLM_apply, Matrix.kronIdMap_sub, LinearMap.sub_apply,
    kronIdMap_completeConsensus]

private lemma norm_trackingDisagreementCLM_le {n d : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (hSym : W.IsSymm)
    (x : NetworkSpace n d) :
    ‖trackingDisagreementCLM W x‖ ≤ rhoW W * ‖x‖ := by
  rw [trackingDisagreementCLM_apply]
  refine (norm_kronIdMap_sub_consensusLift_le hW hSym x).trans ?_
  have hsq := norm_sq_eq_consensus_add_disagreement x
  have hnn : 0 ≤ (n : ℝ) * ‖networkAvg x‖ ^ 2 := by positivity
  have hle : ‖x - consensusLift (networkAvg x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq hle (norm_nonneg _)) (rhoW_nonneg W)

private lemma x_step_diff_norm_sq_consensus_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {G : SimpleGraph (Fin n)} {L μ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (k : ℕ) :
    ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P ≤
      9 * ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
        9 * cfg.α ^ 2 * ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0 hα1
  have hTh : ∀ m, Integrable (fun ω ↦ thetaSeq cfg m ω ^ 2) P := fun m ↦
    ((hLp m).1.sub (memLp_consensusLift (memLp_networkAvg (hLp m).1))).norm.integrable_sq
  have hDl : Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P :=
    ((hLp k).2.2.2.1.sub (hLp k).1).norm.integrable_sq
  have hNDl : Integrable (fun ω ↦ (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2)
      P := ((memLp_networkAvg ((hLp k).2.2.2.1.sub (hLp k).1)).norm.integrable_sq).const_mul _
  have hdiff := u_step_diff_norm_sq_le hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0 hα1 k
  have hlam_sq : rhoW cfg.W ^ 2 ≤ 1 := by
    have h0 := rhoW_nonneg cfg.W; have h1 := rhoW_lt_one hNet; nlinarith
  have hpt : ∀ ω, thetaSeq cfg (k + 1) ω ^ 2 +
      (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ≤
      3 * thetaSeq cfg k ω ^ 2 + 3 * cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := fun ω ↦ by
    have hc := consensus_error_bound cfg hNet zero_lt_one k ω
    rw [inv_one, show (1 + 1 : ℝ) = 2 by norm_num] at hc
    have hc' : thetaSeq cfg (k + 1) ω ^ 2 ≤
        2 * thetaSeq cfg k ω ^ 2 + 2 * cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := by
      have hth_nn : 0 ≤ thetaSeq cfg k ω ^ 2 := sq_nonneg _
      have hdl_nn : 0 ≤ cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := by positivity
      calc thetaSeq cfg (k + 1) ω ^ 2
          ≤ 2 * rhoW cfg.W ^ 2 * thetaSeq cfg k ω ^ 2 +
              2 * cfg.α ^ 2 * rhoW cfg.W ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := hc.trans_eq (by ring)
        _ ≤ 2 * 1 * thetaSeq cfg k ω ^ 2 + 2 * cfg.α ^ 2 * 1 * ‖deltaVec cfg k ω‖ ^ 2 := by
            gcongr
        _ = 2 * thetaSeq cfg k ω ^ 2 + 2 * cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := by ring
    have hb4 : (n : ℝ) * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 ≤ ‖deltaVec cfg k ω‖ ^ 2 := by
      have h1 := basic_decentralized_result_4 (xHatIter cfg k ω) (xIter cfg k ω)
      have hdv : deltaVec cfg k ω = xHatIter cfg k ω - xIter cfg k ω := rfl
      rw [hdv, networkAvg_sub]
      calc (n : ℝ) * ‖networkAvg (xHatIter cfg k ω) - networkAvg (xIter cfg k ω)‖ ^ 2
          ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ‖xHatIter cfg k ω - xIter cfg k ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hn.le
        _ = ‖xHatIter cfg k ω - xIter cfg k ω‖ ^ 2 := by
            rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    have hb4' : (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 ≤
        cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := by
      calc (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2
          = cfg.α ^ 2 * ((n : ℝ) * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2) := by ring
        _ ≤ cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := mul_le_mul_of_nonneg_left hb4 (sq_nonneg _)
    linarith
  have hm := integral_mono (((hTh (k + 1)).add hNDl).add (hTh k))
    (((hTh k).const_mul 3).add (hDl.const_mul (3 * cfg.α ^ 2))) hpt
  have ha := integral_add ((hTh k).const_mul 3) (hDl.const_mul (3 * cfg.α ^ 2))
  simp only [Pi.add_apply] at hm ha
  rw [ha, integral_const_mul, integral_const_mul] at hm
  linarith

/-- Lemma 4 (`lem:bndnss_y`): gradient-tracking error contraction for `β ∈ (0, 1)` and all
`t ≥ 2` (`k ≥ 0`). -/
theorem epsilonSeq_step_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {G : SimpleGraph (Fin n)} {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ}
    {L μ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (k : ℕ) :
    epsilonSeq cfg P (k + 1) ≤
      (1 + rhoW cfg.W ^ 2) / 2 * epsilonSeq cfg P k +
      4 * cfg.β ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) * upsilonSeq cfg gradU P k +
      3 * rhoW cfg.W ^ 2 * cfg.β ^ 2 * sigmaBarSq σ +
      36 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) * ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
      36 * cfg.α ^ 2 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) *
        ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
  have := hOra.isProbabilityMeasure_marginal
  have hW := hNet.doublyStochastic
  have hlam0 : 0 ≤ rhoW cfg.W := rhoW_nonneg cfg.W
  have hlam1 : rhoW cfg.W < 1 := rhoW_lt_one hNet
  have h1mlam : 0 < 1 - rhoW cfg.W ^ 2 := sub_pos.mpr (by nlinarith)
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  let A : Ω → NetworkSpace n d := fun ω ↦ trackingDisagreementCLM cfg.W (yIter cfg k ω)
  let B : Ω → NetworkSpace n d := fun ω ↦
    trackingDisagreementCLM cfg.W (zIter cfg (k + 1) ω - zIter cfg k ω)
  have hsplit : ∀ ω, yIter cfg (k + 1) ω - consensusLift (networkAvg (yIter cfg (k + 1) ω)) =
      A ω + B ω := fun ω ↦ by
    dsimp only [A, B]
    rw [← map_add (trackingDisagreementCLM cfg.W), trackingDisagreementCLM_apply, yIter_succ,
      networkAvg_kronIdMap_of_doublyStochastic hW, add_sub_assoc]
  have hA_Lp : MemLp A 2 P := (trackingDisagreementCLM cfg.W).comp_memLp' (hLp k).2.2.1
  have hB_Lp : MemLp B 2 P :=
    (trackingDisagreementCLM cfg.W).comp_memLp' ((hLp (k + 1)).2.1.sub (hLp k).2.1)
  have hA_bd : ∀ ω,
      ‖A ω‖ ≤ rhoW cfg.W * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ :=
    fun ω ↦ by
      dsimp only [A]; rw [trackingDisagreementCLM_apply]
      exact norm_kronIdMap_sub_consensusLift_le hW hNet.isSymm (yIter cfg k ω)
  have hB_bd : ∀ ω, ‖B ω‖ ≤ rhoW cfg.W * ‖zIter cfg (k + 1) ω - zIter cfg k ω‖ :=
    fun ω ↦ norm_trackingDisagreementCLM_le hW hNet.isSymm (zIter cfg (k + 1) ω - zIter cfg k ω)
  rcases eq_or_lt_of_le hlam0 with hlam_eq0 | hlam_pos
  · have heps0 : epsilonSeq cfg P (k + 1) = 0 := by
      have hzero : ∀ ω, ‖yIter cfg (k + 1) ω -
          consensusLift (networkAvg (yIter cfg (k + 1) ω))‖ ^ 2 = 0 := fun ω ↦ by
        rw [hsplit ω]
        have ha : ‖A ω‖ = 0 := le_antisymm ((hA_bd ω).trans (by rw [← hlam_eq0, zero_mul]))
          (norm_nonneg _)
        have hb : ‖B ω‖ = 0 := le_antisymm ((hB_bd ω).trans (by rw [← hlam_eq0, zero_mul]))
          (norm_nonneg _)
        have hab : ‖A ω + B ω‖ ≤ 0 := (norm_add_le _ _).trans (by linarith)
        rw [le_antisymm hab (norm_nonneg _), zero_pow (by norm_num)]
      change ∫ ω, ‖yIter cfg (k + 1) ω -
          consensusLift (networkAvg (yIter cfg (k + 1) ω))‖ ^ 2 ∂P = 0
      rw [show (fun ω ↦ ‖yIter cfg (k + 1) ω -
          consensusLift (networkAvg (yIter cfg (k + 1) ω))‖ ^ 2) = fun _ ↦ 0 from funext hzero]
      exact integral_zero _ _
    rw [heps0, ← hlam_eq0]
    have hek : 0 ≤ epsilonSeq cfg P k := integral_nonneg fun _ ↦ sq_nonneg _
    have hth : 0 ≤ ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hdl : 0 ≤ ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hu : 0 ≤ upsilonSeq cfg gradU P k := integral_nonneg fun _ ↦ sq_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
      zero_mul, sub_zero, div_one]
    positivity
  · have hA_sq_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := hA_Lp.norm.integrable_sq
    have hB_sq_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := hB_Lp.norm.integrable_sq
    have hAB_int : Integrable (fun ω ↦ ⟪A ω, B ω⟫_ℝ) P := integrable_inner_of_memLp hA_Lp hB_Lp
    have heps_k1 : epsilonSeq cfg P (k + 1) =
        ∫ ω, ‖A ω‖ ^ 2 ∂P + ∫ ω, ‖B ω‖ ^ 2 ∂P + 2 * ∫ ω, ⟪A ω, B ω⟫_ℝ ∂P := by
      change ∫ ω, ‖yIter cfg (k + 1) ω -
          consensusLift (networkAvg (yIter cfg (k + 1) ω))‖ ^ 2 ∂P = _
      have hpt : (fun ω ↦ ‖yIter cfg (k + 1) ω -
            consensusLift (networkAvg (yIter cfg (k + 1) ω))‖ ^ 2) =
          fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ + ‖B ω‖ ^ 2 := funext fun ω ↦ by
        rw [hsplit ω, norm_add_sq_real]
      have ha1 := integral_add (hA_sq_int.add (hAB_int.const_mul 2)) hB_sq_int
      have ha2 := integral_add hA_sq_int (hAB_int.const_mul 2)
      simp only [Pi.add_apply] at ha1 ha2
      rw [hpt, ha1, ha2, integral_const_mul]; ring
    have hA_int_le : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤ rhoW cfg.W ^ 2 * epsilonSeq cfg P k := by
      have hY_Lp : MemLp (fun ω ↦ yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))) 2 P :=
        (hLp k).2.2.1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).2.2.1))
      have hpt : ∀ ω, ‖A ω‖ ^ 2 ≤ rhoW cfg.W ^ 2 *
          ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 := fun ω ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hA_bd ω) 2).trans_eq (by ring)
      have hm := integral_mono hA_sq_int (hY_Lp.norm.integrable_sq.const_mul (rhoW cfg.W ^ 2)) hpt
      rw [integral_const_mul] at hm; exact hm
    have hmem := fun i ↦ memLp_stepGradDiff_coord hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC
      hg hh hxInit hW hα0 hα1 k i
    have hstk1 := fun i ↦ memLp_piLp_iff.mp (memLp_stackedGrad hGradMeas hUnb hMSS hOra
      ((hmeas (k + 1)).1.mono ((histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init
        hOra.measurable_step).le (k + 1)) le_rfl) (hLp (k + 1)).1) i
    let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
    have hxm : ∀ i, Measurable[ℋ k] (fun ω ↦ xIter cfg k ω i) := fun i ↦
      @measurable_eval_piLp_local Ω (ℋ k) n d _ (hmeas k).1 i
    have hxm1 : ∀ i, Measurable[ℋ k] (fun ω ↦ xIter cfg (k + 1) ω i) := fun i ↦
      @measurable_eval_piLp_local Ω (ℋ k) n d _ (measurable_xIter_succ hOra.measurable_init
        hOra.measurable_step hGradMeas hSurrMeas hDiff hSC hg hh hxInit k) i
    have hg1_Lp : ∀ i, MemLp (fun ω ↦
        cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω)) 2 P := fun i ↦
      memLp_two_gradF_comp_of_indep hOra hGradMeas hMSS (k := k) (i := i) (hxm1 i)
        (memLp_piLp_iff.mp (hLp (k + 1)).1 i)
    have hz_diff_coord_sq : ∀ i : Fin n,
        ∫ ω, ‖zIter cfg (k + 1) ω i - zIter cfg k ω i‖ ^ 2 ∂P ≤
          3 * L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P +
          3 * cfg.β ^ 2 * ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P +
          3 * cfg.β ^ 2 * (σ i) ^ 2 := fun i ↦ by
      let E₁ : Ω → StateSpace d := fun ω ↦
        cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
          cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)
      let E₂ : Ω → StateSpace d := fun ω ↦
        (-cfg.β) • (zIter cfg k ω i - gradU i (xIter cfg k ω i))
      let E₃ : Ω → StateSpace d := fun ω ↦
        cfg.β • (cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω) - gradU i (xIter cfg k ω i))
      have hE1_Lp : MemLp E₁ 2 P := (hmem i).1
      have hE2_Lp : MemLp E₂ 2 P := (hmem i).2.2.2.const_smul (-cfg.β)
      have hE3_Lp : MemLp E₃ 2 P := (hmem i).2.1.const_smul cfg.β
      have hpt : ∀ ω, ‖zIter cfg (k + 1) ω i - zIter cfg k ω i‖ ^ 2 ≤
          3 * (‖E₁ ω‖ ^ 2 + ‖E₂ ω‖ ^ 2 + ‖E₃ ω‖ ^ 2) := fun ω ↦ by
        have heq : zIter cfg (k + 1) ω i - zIter cfg k ω i = E₁ ω + E₂ ω + E₃ ω := by
          rw [zIter_succ]; dsimp only [E₁, E₂, E₃]; module
        rw [heq]; exact norm_sq_add3_le _ _ _
      have hIz : Integrable (fun ω ↦ ‖zIter cfg (k + 1) ω i - zIter cfg k ω i‖ ^ 2) P :=
        ((memLp_piLp_iff.mp (hLp (k + 1)).2.1 i).sub
          (memLp_piLp_iff.mp (hLp k).2.1 i)).norm.integrable_sq
      have hI1 : Integrable (fun ω ↦ ‖E₁ ω‖ ^ 2) P := hE1_Lp.norm.integrable_sq
      have hI2 : Integrable (fun ω ↦ ‖E₂ ω‖ ^ 2) P := hE2_Lp.norm.integrable_sq
      have hI3 : Integrable (fun ω ↦ ‖E₃ ω‖ ^ 2) P := hE3_Lp.norm.integrable_sq
      have hm := integral_mono hIz (((hI1.add hI2).add hI3).const_mul 3) hpt
      have ha1 := integral_add (hI1.add hI2) hI3
      have ha2 := integral_add hI1 hI2
      simp only [Pi.add_apply] at hm ha1 ha2
      rw [integral_const_mul, ha1, ha2] at hm
      have h1 : ∫ ω, ‖E₁ ω‖ ^ 2 ∂P ≤
          L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P :=
        integral_norm_sq_gradF_sub_le hOra hGradMeas hMSS (k := k) (i := i) (hxm1 i) (hxm i)
          (memLp_piLp_iff.mp (hLp (k + 1)).1 i) (memLp_piLp_iff.mp (hLp k).1 i)
      have h2 : ∫ ω, ‖E₂ ω‖ ^ 2 ∂P = cfg.β ^ 2 *
          ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P := by
        have hpt2 : (fun ω ↦ ‖E₂ ω‖ ^ 2) = fun ω ↦
            cfg.β ^ 2 * ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 := funext fun ω ↦ by
          dsimp only [E₂]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
        rw [hpt2, integral_const_mul]
      have h3 : ∫ ω, ‖E₃ ω‖ ^ 2 ∂P ≤ cfg.β ^ 2 * (σ i) ^ 2 := by
        have hpt3 : (fun ω ↦ ‖E₃ ω‖ ^ 2) = fun ω ↦
            cfg.β ^ 2 * ‖cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω) -
              gradU i (xIter cfg k ω i)‖ ^ 2 := funext fun ω ↦ by
          dsimp only [E₃]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hpt3, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_norm_sq_gradF_sub_gradU_le hOra hGradMeas hUnb
          hVar (k := k) (i := i) (hxm i)) (sq_nonneg _)
      linarith
    have hB_int_le : ∫ ω, ‖B ω‖ ^ 2 ∂P ≤
        rhoW cfg.W ^ 2 * (3 * L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P +
          3 * cfg.β ^ 2 * upsilonSeq cfg gradU P k + 3 * cfg.β ^ 2 * sigmaBarSq σ) := by
      have hz_sum_le : ∫ ω, ‖zIter cfg (k + 1) ω - zIter cfg k ω‖ ^ 2 ∂P ≤
          3 * L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P +
          3 * cfg.β ^ 2 * upsilonSeq cfg gradU P k + 3 * cfg.β ^ 2 * sigmaBarSq σ := by
        have hIz_c : ∀ i ∈ Finset.univ, Integrable
            (fun ω ↦ ‖zIter cfg (k + 1) ω i - zIter cfg k ω i‖ ^ 2) P := fun i _ ↦
          ((memLp_piLp_iff.mp (hLp (k + 1)).2.1 i).sub
            (memLp_piLp_iff.mp (hLp k).2.1 i)).norm.integrable_sq
        have hIx_c : ∀ i ∈ Finset.univ, Integrable
            (fun ω ↦ ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2) P := fun i _ ↦
          ((memLp_piLp_iff.mp (hLp (k + 1)).1 i).sub
            (memLp_piLp_iff.mp (hLp k).1 i)).norm.integrable_sq
        have hIe_c : ∀ i ∈ Finset.univ, Integrable
            (fun ω ↦ ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2) P := fun i _ ↦
          (hmem i).2.2.2.norm.integrable_sq
        have hz_eq : ∫ ω, ‖zIter cfg (k + 1) ω - zIter cfg k ω‖ ^ 2 ∂P =
            ∑ i : Fin n, ∫ ω, ‖zIter cfg (k + 1) ω i - zIter cfg k ω i‖ ^ 2 ∂P := by
          rw [← integral_finset_sum_local _ _ hIz_c]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
            (zIter cfg (k + 1) ω - zIter cfg k ω)
        have hx_eq : ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P =
            ∑ i : Fin n, ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P := by
          rw [← integral_finset_sum_local _ _ hIx_c]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
            (xIter cfg (k + 1) ω - xIter cfg k ω)
        have he_eq : upsilonSeq cfg gradU P k =
            ∑ i : Fin n, ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P := by
          change ∫ ω, ‖zIter cfg k ω - stackedGrad gradU (xIter cfg k ω)‖ ^ 2 ∂P = _
          rw [← integral_finset_sum_local _ _ hIe_c]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
            (zIter cfg k ω - stackedGrad gradU (xIter cfg k ω))
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hz_diff_coord_sq i
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hsig : sigmaBarSq σ = ∑ i : Fin n, (σ i) ^ 2 := rfl
        rw [hz_eq, hx_eq, he_eq, hsig]
        exact hsum
      have hptB : ∀ ω, ‖B ω‖ ^ 2 ≤ rhoW cfg.W ^ 2 * ‖zIter cfg (k + 1) ω - zIter cfg k ω‖ ^ 2 :=
        fun ω ↦ (pow_le_pow_left₀ (norm_nonneg _) (hB_bd ω) 2).trans_eq (by ring)
      have hmB := integral_mono hB_sq_int
        (((hLp (k + 1)).2.1.sub (hLp k).2.1).norm.integrable_sq.const_mul (rhoW cfg.W ^ 2)) hptB
      rw [integral_const_mul] at hmB
      exact hmB.trans (mul_le_mul_of_nonneg_left hz_sum_le (sq_nonneg _))
    -- Cross term `2 ∫ ⟪A, B⟫`
    let Dtilde : Ω → NetworkSpace n d := fun ω ↦ WithLp.toLp 2 fun i ↦
      (cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
        gradU i (xIter cfg (k + 1) ω i)) -
      (1 - cfg.β) • (cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω) -
        gradU i (xIter cfg k ω i))
    let Ddet : Ω → NetworkSpace n d := fun ω ↦
      (stackedGrad gradU (xIter cfg (k + 1) ω) - stackedGrad gradU (xIter cfg k ω)) -
      cfg.β • (zIter cfg k ω - stackedGrad gradU (xIter cfg k ω))
    have hZ_split : ∀ ω, zIter cfg (k + 1) ω - zIter cfg k ω = Dtilde ω + Ddet ω := fun ω ↦ by
      refine PiLp.ext fun i ↦ ?_
      change zIter cfg (k + 1) ω i - zIter cfg k ω i = Dtilde ω i + Ddet ω i
      simp only [Dtilde, Ddet, PiLp.sub_apply, PiLp.smul_apply, stackedGrad_apply]
      rw [zIter_succ]
      module
    have hDdet_Lp : MemLp Ddet 2 P :=
      ((memLp_stackedGrad hGradMeas hUnb hMSS hOra ((hmeas (k + 1)).1.mono (ℋ.le (k + 1)) le_rfl)
        (hLp (k + 1)).1).sub (memLp_stackedGrad hGradMeas hUnb hMSS hOra
        ((hmeas k).1.mono (ℋ.le k) le_rfl) (hLp k).1)).sub
        (((hLp k).2.1.sub (memLp_stackedGrad hGradMeas hUnb hMSS hOra
          ((hmeas k).1.mono (ℋ.le k) le_rfl) (hLp k).1)).const_smul cfg.β)
    have hDtilde_Lp : MemLp Dtilde 2 P := by
      rw [memLp_piLp_iff]; intro i
      exact ((hg1_Lp i).sub (hstk1 i)).sub ((hmem i).2.1.const_smul (1 - cfg.β))
    have hA_meas : Measurable[ℋ k] A :=
      (trackingDisagreementCLM cfg.W).continuous.measurable.comp (hmeas k).2.2.1
    have horth : ∫ ω, ⟪A ω, trackingDisagreementCLM cfg.W (Dtilde ω)⟫_ℝ ∂P = 0 := by
      let M : NetworkSpace n d →L[ℝ] NetworkSpace n d := trackingDisagreementCLM cfg.W
      have hM_symm : ∀ u v : NetworkSpace n d, ⟪u, M v⟫_ℝ = ⟪M u, v⟫_ℝ := fun u v ↦ by
        simp only [M, trackingDisagreementCLM_apply, inner_sub_right, inner_sub_left]
        have hWsym : ⟪u, Matrix.kronIdMap cfg.W v⟫_ℝ = ⟪Matrix.kronIdMap cfg.W u, v⟫_ℝ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          simp_rw [Matrix.kronIdMap_apply, inner_sum, sum_inner, real_inner_smul_right,
            real_inner_smul_left]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hNet.isSymm.apply i j]
        have hJsym : ⟪u, consensusLift (networkAvg v)⟫_ℝ =
            ⟪consensusLift (networkAvg u), v⟫_ℝ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          simp_rw [consensusLift_apply, networkAvg_def, real_inner_smul_right,
            real_inner_smul_left, inner_sum, sum_inner, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hWsym, hJsym]
      have hMA_Lp : MemLp (fun ω ↦ M (A ω)) 2 P := M.comp_memLp' hA_Lp
      have hMA_m : Measurable[ℋ k] (fun ω ↦ M (A ω)) := M.continuous.measurable.comp hA_meas
      have hcoord0 : ∀ i : Fin n, ∫ ω, ⟪M (A ω) i, Dtilde ω i⟫_ℝ ∂P = 0 := fun i ↦ by
        have hMAi_Lp := memLp_piLp_iff.mp hMA_Lp i
        have hMAi_m : Measurable[ℋ k] (fun ω ↦ M (A ω) i) :=
          @measurable_eval_piLp_local Ω (ℋ k) n d _ hMA_m i
        have hd1 := integral_inner_past_sub_gradU_eq_zero hOra hGradMeas hUnb hMSS (k := k) (i := i)
          hMAi_m (hxm1 i) hMAi_Lp (memLp_piLp_iff.mp (hLp (k + 1)).1 i)
        have hd0 := integral_inner_past_sub_gradU_eq_zero hOra hGradMeas hUnb hMSS (k := k) (i := i)
          hMAi_m (hxm i) hMAi_Lp (memLp_piLp_iff.mp (hLp k).1 i)
        have hI1 : Integrable (fun ω ↦ ⟪M (A ω) i,
            cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
              gradU i (xIter cfg (k + 1) ω i)⟫_ℝ) P :=
          integrable_inner_of_memLp hMAi_Lp ((hg1_Lp i).sub (hstk1 i))
        have hI0 := integrable_inner_of_memLp hMAi_Lp (hmem i).2.1
        have hpt : (fun ω ↦ ⟪M (A ω) i, Dtilde ω i⟫_ℝ) = fun ω ↦
            ⟪M (A ω) i, cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
              gradU i (xIter cfg (k + 1) ω i)⟫_ℝ -
            (1 - cfg.β) * ⟪M (A ω) i, cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω) -
              gradU i (xIter cfg k ω i)⟫_ℝ := funext fun ω ↦ by
          dsimp only [Dtilde]
          rw [inner_sub_right, real_inner_smul_right]
        rw [hpt, integral_sub hI1 (hI0.const_mul _), integral_const_mul, hd1, hd0]; ring
      have hpt_sum : (fun ω ↦ ⟪A ω, M (Dtilde ω)⟫_ℝ) = fun ω ↦
          ∑ i : Fin n, ⟪M (A ω) i, Dtilde ω i⟫_ℝ := funext fun ω ↦ by
        rw [hM_symm (A ω) (Dtilde ω), PiLp.inner_apply]
      have hIc : ∀ i ∈ Finset.univ, Integrable (fun ω ↦ ⟪M (A ω) i, Dtilde ω i⟫_ℝ) P := fun i _ ↦
        integrable_inner_of_memLp (memLp_piLp_iff.mp hMA_Lp i) (memLp_piLp_iff.mp hDtilde_Lp i)
      rw [hpt_sum, integral_finset_sum_local _ _ hIc]
      exact Finset.sum_eq_zero fun i _ ↦ hcoord0 i
    let γ₁ : ℝ := (1 - rhoW cfg.W ^ 2) / (2 * rhoW cfg.W ^ 2)
    have hγ₁ : 0 < γ₁ := by positivity
    have hAB_le : 2 * ∫ ω, ⟪A ω, B ω⟫_ℝ ∂P ≤
        rhoW cfg.W ^ 2 * γ₁ * epsilonSeq cfg P k +
        rhoW cfg.W ^ 2 / γ₁ * (2 * L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P +
          2 * cfg.β ^ 2 * upsilonSeq cfg gradU P k) := by
      have hsplitB : (fun ω ↦ ⟪A ω, B ω⟫_ℝ) = fun ω ↦
          ⟪A ω, trackingDisagreementCLM cfg.W (Dtilde ω)⟫_ℝ +
          ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ := funext fun ω ↦ by
        dsimp only [B]; rw [hZ_split ω, map_add, inner_add_right]
      have hI1 : Integrable (fun ω ↦ ⟪A ω, trackingDisagreementCLM cfg.W (Dtilde ω)⟫_ℝ) P :=
        integrable_inner_of_memLp hA_Lp ((trackingDisagreementCLM cfg.W).comp_memLp' hDtilde_Lp)
      have hI2 : Integrable (fun ω ↦ ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ) P :=
        integrable_inner_of_memLp hA_Lp ((trackingDisagreementCLM cfg.W).comp_memLp' hDdet_Lp)
      have hEq :
          ∫ ω, ⟪A ω, B ω⟫_ℝ ∂P = ∫ ω, ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ ∂P := by
        rw [hsplitB, integral_add hI1 hI2, horth, zero_add]
      have hpt : ∀ ω, 2 * ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ ≤
          rhoW cfg.W ^ 2 * γ₁ * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 +
          rhoW cfg.W ^ 2 / γ₁ * ‖Ddet ω‖ ^ 2 := fun ω ↦ by
        have hcs : ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ ≤
            ‖A ω‖ * ‖trackingDisagreementCLM cfg.W (Ddet ω)‖ := real_inner_le_norm _ _
        have hMdet := norm_trackingDisagreementCLM_le hW hNet.isSymm (Ddet ω)
        have hAY := hA_bd ω
        have hyng : 2 * (rhoW cfg.W *
            ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖) *
            (rhoW cfg.W * ‖Ddet ω‖) ≤
            γ₁ * (rhoW cfg.W * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖) ^ 2 +
            γ₁⁻¹ * (rhoW cfg.W * ‖Ddet ω‖) ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt γ₁ * (rhoW cfg.W *
              ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖) -
              (Real.sqrt γ₁)⁻¹ * (rhoW cfg.W * ‖Ddet ω‖)) ^ 2 := sq_nonneg _
          have hs : Real.sqrt γ₁ * (Real.sqrt γ₁)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hγ₁)
          have hr : Real.sqrt γ₁ * (rhoW cfg.W * ‖yIter cfg k ω -
              consensusLift (networkAvg (yIter cfg k ω))‖) *
              ((Real.sqrt γ₁)⁻¹ * (rhoW cfg.W * ‖Ddet ω‖)) =
              (rhoW cfg.W * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖) *
                (rhoW cfg.W * ‖Ddet ω‖) := by
            calc _ = (Real.sqrt γ₁ * (Real.sqrt γ₁)⁻¹) *
                    ((rhoW cfg.W * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖) *
                      (rhoW cfg.W * ‖Ddet ω‖)) := by ring
              _ = _ := by rw [hs, one_mul]
          nlinarith [Real.sq_sqrt hγ₁.le,
            show ((Real.sqrt γ₁)⁻¹) ^ 2 = γ₁⁻¹ by rw [inv_pow, Real.sq_sqrt hγ₁.le]]
        have hmul : ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ ≤
            (rhoW cfg.W * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖) *
              (rhoW cfg.W * ‖Ddet ω‖) :=
          hcs.trans (mul_le_mul hAY hMdet (norm_nonneg _) (by positivity))
        linarith [show γ₁ * (rhoW cfg.W * ‖yIter cfg k ω -
              consensusLift (networkAvg (yIter cfg k ω))‖) ^ 2 +
            γ₁⁻¹ * (rhoW cfg.W * ‖Ddet ω‖) ^ 2 =
            rhoW cfg.W ^ 2 * γ₁ * ‖yIter cfg k ω -
              consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 +
            rhoW cfg.W ^ 2 / γ₁ * ‖Ddet ω‖ ^ 2 by ring]
      have hY_Lp : MemLp (fun ω ↦ yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))) 2 P :=
        (hLp k).2.2.1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).2.2.1))
      have hm := integral_mono (hI2.const_mul 2)
        ((hY_Lp.norm.integrable_sq.const_mul (rhoW cfg.W ^ 2 * γ₁)).add
          (hDdet_Lp.norm.integrable_sq.const_mul (rhoW cfg.W ^ 2 / γ₁))) hpt
      have ha := integral_add (hY_Lp.norm.integrable_sq.const_mul (rhoW cfg.W ^ 2 * γ₁))
        (hDdet_Lp.norm.integrable_sq.const_mul (rhoW cfg.W ^ 2 / γ₁))
      simp only [Pi.add_apply] at hm ha
      rw [integral_const_mul] at hm
      rw [ha, integral_const_mul, integral_const_mul] at hm
      have hDdet_le : ∫ ω, ‖Ddet ω‖ ^ 2 ∂P ≤
          2 * L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P +
          2 * cfg.β ^ 2 * upsilonSeq cfg gradU P k := by
        have hptD : ∀ ω, ‖Ddet ω‖ ^ 2 ≤
            2 * L ^ 2 * ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 +
            2 * cfg.β ^ 2 * ‖zIter cfg k ω - stackedGrad gradU (xIter cfg k ω)‖ ^ 2 :=
          fun ω ↦ by
            have hny := norm_sq_add2_le
              (stackedGrad gradU (xIter cfg (k + 1) ω) - stackedGrad gradU (xIter cfg k ω))
              ((-cfg.β) • (zIter cfg k ω - stackedGrad gradU (xIter cfg k ω))) zero_lt_one
            rw [inv_one, show (1 + 1 : ℝ) = 2 by norm_num] at hny
            have hDeq : Ddet ω =
                (stackedGrad gradU (xIter cfg (k + 1) ω) - stackedGrad gradU (xIter cfg k ω)) +
                (-cfg.β) • (zIter cfg k ω - stackedGrad gradU (xIter cfg k ω)) := by
              dsimp only [Ddet]; module
            have hgrad_sq : ‖stackedGrad gradU (xIter cfg (k + 1) ω) -
                stackedGrad gradU (xIter cfg k ω)‖ ^ 2 ≤
                L ^ 2 * ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := hMSS.norm_gradU_sub_le hUnb i (xIter cfg (k + 1) ω i) (xIter cfg k ω i)
              have hi2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
              simpa [stackedGrad_apply, mul_pow] using hi2
            have hsm : ‖(-cfg.β) • (zIter cfg k ω - stackedGrad gradU (xIter cfg k ω))‖ ^ 2 =
                cfg.β ^ 2 * ‖zIter cfg k ω - stackedGrad gradU (xIter cfg k ω)‖ ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
            rw [hDeq]
            nlinarith
        have hIx : Integrable (fun ω ↦ ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2) P :=
          ((hLp (k + 1)).1.sub (hLp k).1).norm.integrable_sq
        have hIu : Integrable (fun ω ↦
            ‖zIter cfg k ω - stackedGrad gradU (xIter cfg k ω)‖ ^ 2) P :=
          ((hLp k).2.1.sub (memLp_stackedGrad hGradMeas hUnb hMSS hOra
            ((hmeas k).1.mono (ℋ.le k) le_rfl) (hLp k).1)).norm.integrable_sq
        have hmD := integral_mono hDdet_Lp.norm.integrable_sq
          ((hIx.const_mul (2 * L ^ 2)).add (hIu.const_mul (2 * cfg.β ^ 2))) hptD
        have haD := integral_add (hIx.const_mul (2 * L ^ 2)) (hIu.const_mul (2 * cfg.β ^ 2))
        simp only [Pi.add_apply] at hmD haD
        rw [haD, integral_const_mul, integral_const_mul] at hmD
        exact hmD
      have heps_def : epsilonSeq cfg P k =
          ∫ ω, ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 ∂P := rfl
      have hcoeff_nn : 0 ≤ rhoW cfg.W ^ 2 / γ₁ := by positivity
      rw [hEq]
      calc 2 * ∫ ω, ⟪A ω, trackingDisagreementCLM cfg.W (Ddet ω)⟫_ℝ ∂P
          ≤ rhoW cfg.W ^ 2 * γ₁ * epsilonSeq cfg P k +
              rhoW cfg.W ^ 2 / γ₁ * ∫ ω, ‖Ddet ω‖ ^ 2 ∂P := by
              rw [heps_def]; exact hm
        _ ≤ rhoW cfg.W ^ 2 * γ₁ * epsilonSeq cfg P k +
              rhoW cfg.W ^ 2 / γ₁ * (2 * L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P +
                2 * cfg.β ^ 2 * upsilonSeq cfg gradU P k) := by gcongr
    have hcoeff_eps : rhoW cfg.W ^ 2 + rhoW cfg.W ^ 2 * γ₁ = (1 + rhoW cfg.W ^ 2) / 2 := by
      dsimp only [γ₁]; field_simp [hlam_pos.ne']; ring
    have h3_add : rhoW cfg.W ^ 2 * 3 + rhoW cfg.W ^ 2 / γ₁ * 2 =
        rhoW cfg.W ^ 2 * (3 + rhoW cfg.W ^ 2) / (1 - rhoW cfg.W ^ 2) := by
      dsimp only [γ₁]; field_simp [hlam_pos.ne', h1mlam.ne']; ring
    have h3_le : rhoW cfg.W ^ 2 * (3 + rhoW cfg.W ^ 2) / (1 - rhoW cfg.W ^ 2) ≤
        4 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) := by
      have h3lam : 3 + rhoW cfg.W ^ 2 ≤ 4 := by nlinarith
      have hnum : rhoW cfg.W ^ 2 * (3 + rhoW cfg.W ^ 2) ≤ 4 * rhoW cfg.W ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right hnum h1mlam.le
    have hx_diff := x_step_diff_norm_sq_consensus_le hNet hOra hGradMeas hMSS hSurrMeas hDiff hTan
      hSC hg hh hxInit hα0 hα1 k
    have hups_nn : 0 ≤ upsilonSeq cfg gradU P k := integral_nonneg fun _ ↦ sq_nonneg _
    have hC1 : (rhoW cfg.W ^ 2 * 3 + rhoW cfg.W ^ 2 / γ₁ * 2) * cfg.β ^ 2 *
          upsilonSeq cfg gradU P k ≤
        4 * cfg.β ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) * upsilonSeq cfg gradU P k :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h3_add ▸ h3_le) (sq_nonneg _))
        hups_nn).trans_eq (by ring)
    have hC2 : (rhoW cfg.W ^ 2 * 3 + rhoW cfg.W ^ 2 / γ₁ * 2) * L ^ 2 *
          ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P ≤
        36 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) * ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
        36 * cfg.α ^ 2 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) *
          ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
      have hB1 := mul_le_mul_of_nonneg_right (h3_add ▸ h3_le) (sq_nonneg L)
      have hB2 := mul_le_mul_of_nonneg_right hB1
        (integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖xIter cfg (k + 1) ω - xIter cfg k ω‖)
      have hB2' : (rhoW cfg.W ^ 2 * 3 + rhoW cfg.W ^ 2 / γ₁ * 2) * L ^ 2 *
            ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P ≤
          4 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) *
            ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P :=
        hB2.trans_eq (by ring)
      have hB3 := mul_le_mul_of_nonneg_left hx_diff (show 0 ≤ 4 * rhoW cfg.W ^ 2 * L ^ 2 /
        (1 - rhoW cfg.W ^ 2) by positivity)
      exact hB2'.trans (hB3.trans_eq (by ring))
    have hstep1 : epsilonSeq cfg P (k + 1) ≤
        (1 + rhoW cfg.W ^ 2) / 2 * epsilonSeq cfg P k +
        (rhoW cfg.W ^ 2 * 3 + rhoW cfg.W ^ 2 / γ₁ * 2) * cfg.β ^ 2 * upsilonSeq cfg gradU P k +
        3 * rhoW cfg.W ^ 2 * cfg.β ^ 2 * sigmaBarSq σ +
        (rhoW cfg.W ^ 2 * 3 + rhoW cfg.W ^ 2 / γ₁ * 2) * L ^ 2 *
          ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P := by
      rw [heps_k1, ← hcoeff_eps]; linarith
    linarith

/-! ### Lemma 7 (`lem:HSGD`) — Initial `φ^1`, `υ^1` and Cumulative Gradient Variance Bounds -/

private lemma init_grad_diff_memLp_and_sq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (_hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hVar : IsBoundedVariance cfg.gradF gradU ν σ) (i : Fin n) (r : Fin b₀) :
    MemLp (fun ω ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit) 2 P ∧
      ∫ ω, ‖cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit‖ ^ 2 ∂P ≤ (σ i) ^ 2 := by
  have := hOra.isProbabilityMeasure_marginal
  have hmp : MeasurePreserving (cfg.ξInit i r) P (ν i) :=
    ⟨hOra.measurable_init i r, hOra.map_init i r⟩
  have hLp : MemLp (fun ω ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit) 2 P :=
    (((hVar.2.1 i cfg.xInit).sub (memLp_const _)).comp_measurePreserving hmp)
  refine ⟨hLp, ?_⟩
  have hga : AEStronglyMeasurable
      (fun ξ ↦ ‖cfg.gradF i cfg.xInit ξ - gradU i cfg.xInit‖ ^ 2) (P.map (cfg.ξInit i r)) := by
    rw [hmp.map_eq]
    exact (((hVar.2.1 i cfg.xInit).sub (memLp_const _)).aestronglyMeasurable.norm).pow 2
  calc ∫ ω, ‖cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit‖ ^ 2 ∂P
      = ∫ ξ, ‖cfg.gradF i cfg.xInit ξ - gradU i cfg.xInit‖ ^ 2 ∂(P.map (cfg.ξInit i r)) :=
        (integral_map hmp.measurable.aemeasurable hga).symm
    _ = ∫ ξ, ‖cfg.gradF i cfg.xInit ξ - gradU i cfg.xInit‖ ^ 2 ∂(ν i) := by rw [hmp.map_eq]
    _ ≤ (σ i) ^ 2 := hVar.2.2 i cfg.xInit

/-- Initial global gradient variance bound `φ^1 ≤ \bar{σ}^2 / (n^2 b₀)`. -/
theorem phiSeq_init_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν) :
    phiSeq cfg gradU P 0 ≤ sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  let D : Fin n → Fin b₀ → Ω → StateSpace d := fun i r ω ↦
    cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit
  have hD := fun i r ↦ init_grad_diff_memLp_and_sq cfg hOra hGradMeas hVar i r
  let s : Finset (Fin n × Fin b₀) := Finset.univ
  have havg_eq : ∀ ω, networkAvg (zIter cfg 0 ω) -
      networkAvg (stackedGrad gradU (xIter cfg 0 ω)) =
      ((n : ℝ) * b₀)⁻¹ • ∑ p ∈ s, D p.1 p.2 ω := fun ω ↦ by
    have hsub : networkAvg (zIter cfg 0 ω) - networkAvg (stackedGrad gradU (xIter cfg 0 ω)) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, ((b₀ : ℝ)⁻¹ • ∑ r : Fin b₀,
          cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit) := by
      simp only [networkAvg_def, zIter_zero, stackedGrad_apply, xIter_zero, consensusLift_apply,
        ← smul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin n, ((b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, cfg.gradF i cfg.xInit (cfg.ξInit i r ω) -
        gradU i cfg.xInit) = (b₀ : ℝ)⁻¹ • ∑ i : Fin n, ∑ r : Fin b₀, D i r ω := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hg : gradU i cfg.xInit = (b₀ : ℝ)⁻¹ • ∑ _ : Fin b₀, gradU i cfg.xInit := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
      conv_lhs => rw [hg]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, hsum, smul_smul, mul_inv_rev, mul_comm (b₀ : ℝ)⁻¹, ← Fintype.sum_prod_type']
  have hpt : (fun ω ↦ ‖networkAvg (zIter cfg 0 ω) -
      networkAvg (stackedGrad gradU (xIter cfg 0 ω))‖ ^ 2) = fun ω ↦
      ((n : ℝ) * b₀)⁻¹ ^ 2 * ((∑ p ∈ s, ‖D p.1 p.2 ω‖ ^ 2) +
        ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2), ⟪D q.1.1 q.1.2 ω, D q.2.1 q.2.2 ω⟫_ℝ) :=
    funext fun ω ↦ by
      rw [havg_eq ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      congr 1; exact norm_sq_sum_eq_add_cross s (fun p ↦ D p.1 p.2 ω)
  have hIs : ∀ p ∈ s, Integrable (fun ω ↦ ‖D p.1 p.2 ω‖ ^ 2) P := fun p _ ↦
    (hD p.1 p.2).1.norm.integrable_sq
  have hIc : ∀ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2),
      Integrable (fun ω ↦ ⟪D q.1.1 q.1.2 ω, D q.2.1 q.2.2 ω⟫_ℝ) P := fun q _ ↦
    integrable_inner_of_memLp (hD q.1.1 q.1.2).1 (hD q.2.1 q.2.2).1
  have hcr0 : ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2),
      ∫ ω, ⟪D q.1.1 q.1.2 ω, D q.2.1 q.2.2 ω⟫_ℝ ∂P = 0 :=
    Finset.sum_eq_zero fun q hq ↦ integral_inner_init_cross_eq_zero hOra hGradMeas hUnb hMSS
      (Finset.mem_filter.mp hq).2 cfg.xInit
  have ha := integral_add (integrable_finset_sum_local _ _ hIs)
    (integrable_finset_sum_local _ _ hIc)
  rw [integral_finset_sum_local _ _ hIs, integral_finset_sum_local _ _ hIc, hcr0, add_zero] at ha
  have hphi_eq : phiSeq cfg gradU P 0 = ((n : ℝ) * b₀)⁻¹ ^ 2 *
      ∑ p ∈ s, ∫ ω, ‖D p.1 p.2 ω‖ ^ 2 ∂P := by
    change ∫ ω, ‖networkAvg (zIter cfg 0 ω) -
        networkAvg (stackedGrad gradU (xIter cfg 0 ω))‖ ^ 2 ∂P = _
    rw [hpt, integral_const_mul, ha]
  have hsum_le : ∑ p ∈ s, ∫ ω, ‖D p.1 p.2 ω‖ ^ 2 ∂P ≤ (b₀ : ℝ) * sigmaBarSq σ := by
    have h1 : ∑ p ∈ s, ∫ ω, ‖D p.1 p.2 ω‖ ^ 2 ∂P ≤ ∑ p ∈ s, (σ p.1) ^ 2 :=
      Finset.sum_le_sum fun p _ ↦ (hD p.1 p.2).2
    have hsig : sigmaBarSq σ = ∑ i : Fin n, (σ i) ^ 2 := rfl
    have h2 : ∑ p ∈ s, (σ p.1) ^ 2 = (b₀ : ℝ) * sigmaBarSq σ := by
      change ∑ p : Fin n × Fin b₀, (σ p.1) ^ 2 = _
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_const, nsmul_eq_mul, hsig, ← Finset.mul_sum]
    exact h1.trans_eq h2
  calc phiSeq cfg gradU P 0
      = ((n : ℝ) * b₀)⁻¹ ^ 2 * ∑ p ∈ s, ∫ ω, ‖D p.1 p.2 ω‖ ^ 2 ∂P := hphi_eq
    _ ≤ ((n : ℝ) * b₀)⁻¹ ^ 2 * ((b₀ : ℝ) * sigmaBarSq σ) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀) := by field_simp [hn.ne', hb0.ne']

/-- Initial network gradient variance bound `υ^1 ≤ \bar{σ}^2 / b₀`. -/
theorem upsilonSeq_init_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν) :
    upsilonSeq cfg gradU P 0 ≤ sigmaBarSq σ / b₀ := by
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  let D : Fin n → Fin b₀ → Ω → StateSpace d := fun i r ω ↦
    cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit
  have hD := fun i r ↦ init_grad_diff_memLp_and_sq cfg hOra hGradMeas hVar i r
  have havg_eq : ∀ (i : Fin n) ω, zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i) =
      (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, D i r ω := fun i ω ↦ by
    simp only [zIter_zero, xIter_zero, consensusLift_apply]
    have hg : gradU i cfg.xInit = (b₀ : ℝ)⁻¹ • ∑ _ : Fin b₀, gradU i cfg.xInit := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
    conv_lhs => rw [hg]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hi_le : ∀ i : Fin n, ∫ ω, ‖zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i)‖ ^ 2 ∂P ≤
      (σ i) ^ 2 / b₀ := fun i ↦ by
    let s : Finset (Fin b₀) := Finset.univ
    have hpt : (fun ω ↦ ‖zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i)‖ ^ 2) = fun ω ↦
        (b₀ : ℝ)⁻¹ ^ 2 * ((∑ r ∈ s, ‖D i r ω‖ ^ 2) +
          ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2), ⟪D i q.1 ω, D i q.2 ω⟫_ℝ) :=
      funext fun ω ↦ by
        rw [havg_eq i ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        congr 1; exact norm_sq_sum_eq_add_cross s (fun r ↦ D i r ω)
    have hIs : ∀ r ∈ s, Integrable (fun ω ↦ ‖D i r ω‖ ^ 2) P := fun r _ ↦
      (hD i r).1.norm.integrable_sq
    have hIc : ∀ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2),
        Integrable (fun ω ↦ ⟪D i q.1 ω, D i q.2 ω⟫_ℝ) P := fun q _ ↦
      integrable_inner_of_memLp (hD i q.1).1 (hD i q.2).1
    have hcr0 : ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2),
        ∫ ω, ⟪D i q.1 ω, D i q.2 ω⟫_ℝ ∂P = 0 :=
      Finset.sum_eq_zero fun q hq ↦ integral_inner_init_cross_eq_zero hOra hGradMeas hUnb hMSS
        (fun h ↦ (Finset.mem_filter.mp hq).2 (Prod.ext_iff.mp h).2) cfg.xInit
    have ha := integral_add (integrable_finset_sum_local _ _ hIs)
      (integrable_finset_sum_local _ _ hIc)
    rw [integral_finset_sum_local _ _ hIs, integral_finset_sum_local _ _ hIc, hcr0, add_zero] at ha
    calc ∫ ω, ‖zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i)‖ ^ 2 ∂P
        = (b₀ : ℝ)⁻¹ ^ 2 * ∑ r ∈ s, ∫ ω, ‖D i r ω‖ ^ 2 ∂P := by rw [hpt, integral_const_mul, ha]
      _ ≤ (b₀ : ℝ)⁻¹ ^ 2 * ∑ _ ∈ s, (σ i) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ (hD i r).2) (sq_nonneg _)
      _ = (σ i) ^ 2 / b₀ := by simp [s, Finset.sum_const, nsmul_eq_mul]; field_simp [hb0.ne']
  have hI_coord : ∀ i ∈ Finset.univ, Integrable (fun ω ↦
      ‖zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i)‖ ^ 2) P := fun i _ ↦ by
    have hL := (memLp_finset_sum_local Finset.univ (fun r ω ↦ D i r ω) fun r _ ↦
      (hD i r).1).const_smul (b₀ : ℝ)⁻¹
    exact hL.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
      simp only [Pi.smul_apply, ← havg_eq i ω])
  have hu_eq : upsilonSeq cfg gradU P 0 =
      ∑ i : Fin n, ∫ ω, ‖zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i)‖ ^ 2 ∂P := by
    change ∫ ω, ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 ∂P = _
    rw [← integral_finset_sum_local _ _ hI_coord]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
      (zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω))
  have hsig : sigmaBarSq σ = ∑ i : Fin n, (σ i) ^ 2 := rfl
  calc upsilonSeq cfg gradU P 0
      = ∑ i : Fin n, ∫ ω, ‖zIter cfg 0 ω i - gradU i (xIter cfg 0 ω i)‖ ^ 2 ∂P := hu_eq
    _ ≤ ∑ i : Fin n, (σ i) ^ 2 / b₀ := Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = sigmaBarSq σ / b₀ := by rw [← Finset.sum_div, hsig]

private lemma sum_step_quad_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (T : ℕ) :
    ∑ k ∈ Finset.range (T - 1), ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ∂P ≤
      cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
        2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit hW hα0 hα1
  have hTh : ∀ k, Integrable (fun ω ↦ thetaSeq cfg k ω ^ 2) P := fun k ↦
    ((hLp k).1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).1))).norm.integrable_sq
  have hDl : ∀ k, Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P := fun k ↦
    ((hLp k).2.2.2.1.sub (hLp k).1).norm.integrable_sq
  have hNDl : ∀ k, Integrable (fun ω ↦ (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2)
      P := fun k ↦ ((memLp_networkAvg ((hLp k).2.2.2.1.sub (hLp k).1)).norm.integrable_sq).const_mul
    _
  have hterm : ∀ k ∈ Finset.range (T - 1),
      ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ∂P ≤
      (∫ ω, thetaSeq cfg (k + 1) ω ^ 2 ∂P) + cfg.α ^ 2 * (∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) +
        ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := fun k _ ↦ by
    have ha1 := integral_add ((hTh (k + 1)).add (hNDl k)) (hTh k)
    have ha2 := integral_add (hTh (k + 1)) (hNDl k)
    simp only [Pi.add_apply] at ha1 ha2
    have hND_le : ∫ ω, (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 ∂P ≤
        cfg.α ^ 2 * ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
      have hpt : ∀ ω, (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 ≤
          cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := fun ω ↦ by
        have hb4 := basic_decentralized_result_4 (xHatIter cfg k ω) (xIter cfg k ω)
        have hdv : deltaVec cfg k ω = xHatIter cfg k ω - xIter cfg k ω := rfl
        have hb4' : (n : ℝ) * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 ≤ ‖deltaVec cfg k ω‖ ^ 2 := by
          rw [hdv, networkAvg_sub]
          calc (n : ℝ) * ‖networkAvg (xHatIter cfg k ω) - networkAvg (xIter cfg k ω)‖ ^ 2
              ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ‖xHatIter cfg k ω - xIter cfg k ω‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hb4 hn.le
            _ = ‖xHatIter cfg k ω - xIter cfg k ω‖ ^ 2 := by
                rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
        calc (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2
            = cfg.α ^ 2 * ((n : ℝ) * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2) := by ring
          _ ≤ cfg.α ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := mul_le_mul_of_nonneg_left hb4' (sq_nonneg _)
      exact (integral_mono (hNDl k) ((hDl k).const_mul _) hpt).trans_eq (integral_const_mul _ _)
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : ∑ k ∈ Finset.range (T - 1), ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
    have hshift : ∑ k ∈ Finset.range (T - 1), ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 ∂P =
        ∑ m ∈ Finset.Ico 1 T, ∫ ω, thetaSeq cfg m ω ^ 2 ∂P := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
    rw [hshift]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
      rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr hm.2) fun _ _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _
  have hs2 : ∑ k ∈ Finset.range (T - 1), ∫ ω, thetaSeq cfg k ω ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Lemma 7 (`lem:HSGD`, part 1): cumulative bound on `∑_{t=1}^T φ^t`. -/
theorem sum_phiSeq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (hβ0 : 0 < cfg.β) (hβ1 : cfg.β < 1) (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, phiSeq cfg gradU P k ≤
      sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀ * cfg.β) +
      2 * cfg.β * sigmaBarSq σ * (T : ℝ) / (n : ℝ) ^ 2 +
      6 * L ^ 2 * cfg.α ^ 2 / ((n : ℝ) ^ 2 * cfg.β) *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      12 * L ^ 2 / (cfg.β * (n : ℝ) ^ 2) *
        ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hq0 : 0 ≤ (1 - cfg.β) ^ 2 := sq_nonneg _
  have hq1 : (1 - cfg.β) ^ 2 < 1 := by nlinarith
  have h1mq : cfg.β ≤ 1 - (1 - cfg.β) ^ 2 := by nlinarith
  have h1mq_pos : 0 < 1 - (1 - cfg.β) ^ 2 := sub_pos.mpr hq1
  have hrec : ∀ k, phiSeq cfg gradU P (k + 1) ≤ (1 - cfg.β) ^ 2 * phiSeq cfg gradU P k +
      (6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 * ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P) +
      2 * cfg.β ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 := fun k ↦ by
    have hstep := phiSeq_step_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh
      hxInit hW hα0 hα1 zero_lt_one k
    rw [inv_one, show (1 + 1 : ℝ) = 2 by norm_num] at hstep
    exact hstep.trans_eq (by ring)
  have hQnn : ∀ k, 0 ≤ 6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
      ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ∂P :=
    fun k ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hsb := seq_bnd_range (V := fun k ↦ phiSeq cfg gradU P k)
    (Q := fun k ↦ 6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
      ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ∂P)
    (C := 2 * cfg.β ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2) (q := (1 - cfg.β) ^ 2)
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sigmaBarSq_nonneg σ))
      (sq_nonneg _)) hq0 hq1 (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hQnn hrec T hT
  have hQsum : ∑ k ∈ Finset.range (T - 1),
      6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
        ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P ≤
      6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
        (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
          2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_step_quad_le hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC
      hg hh hxInit hW hα0 hα1 T) (by positivity)
  have h1mq_inv : (1 - (1 - cfg.β) ^ 2)⁻¹ ≤ cfg.β⁻¹ := inv_anti₀ hβ0 h1mq
  have hphi0 := phiSeq_init_le cfg hOra hGradMeas hUnb hVar hMSS
  have hT1 : phiSeq cfg gradU P 0 / (1 - (1 - cfg.β) ^ 2) ≤
      sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀ * cfg.β) := by
    calc phiSeq cfg gradU P 0 / (1 - (1 - cfg.β) ^ 2)
        ≤ (sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀)) / (1 - (1 - cfg.β) ^ 2) :=
          div_le_div_of_nonneg_right hphi0 h1mq_pos.le
      _ ≤ (sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀)) / cfg.β := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left h1mq_inv
            (div_nonneg (sigmaBarSq_nonneg σ) (by positivity))
      _ = sigmaBarSq σ / ((n : ℝ) ^ 2 * b₀ * cfg.β) := by ring
  have hT2 : (2 * cfg.β ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2) * (T : ℝ) / (1 - (1 - cfg.β) ^ 2) ≤
      2 * cfg.β * sigmaBarSq σ * (T : ℝ) / (n : ℝ) ^ 2 := by
    calc (2 * cfg.β ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2) * (T : ℝ) / (1 - (1 - cfg.β) ^ 2)
        ≤ (2 * cfg.β ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2) * (T : ℝ) / cfg.β := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left h1mq_inv
            (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (sigmaBarSq_nonneg σ)) (sq_nonneg _)) (Nat.cast_nonneg T))
      _ = 2 * cfg.β * sigmaBarSq σ * (T : ℝ) / (n : ℝ) ^ 2 := by field_simp [hβ0.ne']
  have hT3 : (∑ k ∈ Finset.range (T - 1),
        6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
          ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
            (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
            thetaSeq cfg k ω ^ 2 ∂P) / (1 - (1 - cfg.β) ^ 2) ≤
      6 * L ^ 2 * cfg.α ^ 2 / ((n : ℝ) ^ 2 * cfg.β) *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      12 * L ^ 2 / (cfg.β * (n : ℝ) ^ 2) *
        ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
    have hsum_nn : 0 ≤ cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
        2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P :=
      add_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    have hnum_nn : 0 ≤ 6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
        (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
          2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) :=
      mul_nonneg (by positivity) hsum_nn
    have h1mb2 : (1 - cfg.β) ^ 2 ≤ 1 := by nlinarith
    have ha := div_le_div_of_nonneg_right hQsum h1mq_pos.le
    have hinv : (6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) /
          (1 - (1 - cfg.β) ^ 2) ≤
        (6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) / cfg.β :=
      div_le_div_of_nonneg_left hnum_nn hβ0 h1mq
    have hb : (6 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) / cfg.β ≤
        (6 * L ^ 2 * 1 / (n : ℝ) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) / cfg.β := by
      gcongr
    exact ha.trans (hinv.trans (hb.trans_eq (by ring)))
  linarith

/-- Lemma 7 (`lem:HSGD`, part 2): cumulative bound on `∑_{t=1}^T υ^t`. -/
theorem sum_upsilonSeq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (hβ0 : 0 < cfg.β) (hβ1 : cfg.β < 1) (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, upsilonSeq cfg gradU P k ≤
      sigmaBarSq σ / (b₀ * cfg.β) + 2 * cfg.β * sigmaBarSq σ * (T : ℝ) +
      6 * L ^ 2 * cfg.α ^ 2 / cfg.β *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      12 * L ^ 2 / cfg.β * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hq0 : 0 ≤ (1 - cfg.β) ^ 2 := sq_nonneg _
  have hq1 : (1 - cfg.β) ^ 2 < 1 := by nlinarith
  have h1mq : cfg.β ≤ 1 - (1 - cfg.β) ^ 2 := by nlinarith
  have h1mq_pos : 0 < 1 - (1 - cfg.β) ^ 2 := sub_pos.mpr hq1
  have hrec : ∀ k, upsilonSeq cfg gradU P (k + 1) ≤ (1 - cfg.β) ^ 2 * upsilonSeq cfg gradU P k +
      (6 * L ^ 2 * (1 - cfg.β) ^ 2 * ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P) +
      2 * cfg.β ^ 2 * sigmaBarSq σ := fun k ↦ by
    have hstep := upsilonSeq_step_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh
      hxInit hW hα0 hα1 zero_lt_one k
    rw [inv_one, show (1 + 1 : ℝ) = 2 by norm_num] at hstep
    exact hstep.trans_eq (by ring)
  have hQnn : ∀ k, 0 ≤ 6 * L ^ 2 * (1 - cfg.β) ^ 2 *
      ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ∂P :=
    fun k ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hsb := seq_bnd_range (V := fun k ↦ upsilonSeq cfg gradU P k)
    (Q := fun k ↦ 6 * L ^ 2 * (1 - cfg.β) ^ 2 *
      ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 + thetaSeq cfg k ω ^ 2 ∂P)
    (C := 2 * cfg.β ^ 2 * sigmaBarSq σ) (q := (1 - cfg.β) ^ 2)
    (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sigmaBarSq_nonneg σ))
    hq0 hq1 (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hQnn hrec T hT
  have hQsum : ∑ k ∈ Finset.range (T - 1),
      6 * L ^ 2 * (1 - cfg.β) ^ 2 *
        ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P ≤
      6 * L ^ 2 * (1 - cfg.β) ^ 2 *
        (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
          2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_step_quad_le hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC
      hg hh hxInit hW hα0 hα1 T) (by positivity)
  have h1mq_inv : (1 - (1 - cfg.β) ^ 2)⁻¹ ≤ cfg.β⁻¹ := inv_anti₀ hβ0 h1mq
  have hu0 := upsilonSeq_init_le cfg hOra hGradMeas hUnb hVar hMSS
  have hT1 : upsilonSeq cfg gradU P 0 / (1 - (1 - cfg.β) ^ 2) ≤ sigmaBarSq σ / (b₀ * cfg.β) := by
    calc upsilonSeq cfg gradU P 0 / (1 - (1 - cfg.β) ^ 2)
        ≤ (sigmaBarSq σ / b₀) / (1 - (1 - cfg.β) ^ 2) :=
          div_le_div_of_nonneg_right hu0 h1mq_pos.le
      _ ≤ (sigmaBarSq σ / b₀) / cfg.β := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left h1mq_inv (div_nonneg (sigmaBarSq_nonneg σ) hb0.le)
      _ = sigmaBarSq σ / (b₀ * cfg.β) := by ring
  have hT2 : (2 * cfg.β ^ 2 * sigmaBarSq σ) * (T : ℝ) / (1 - (1 - cfg.β) ^ 2) ≤
      2 * cfg.β * sigmaBarSq σ * (T : ℝ) := by
    calc (2 * cfg.β ^ 2 * sigmaBarSq σ) * (T : ℝ) / (1 - (1 - cfg.β) ^ 2)
        ≤ (2 * cfg.β ^ 2 * sigmaBarSq σ) * (T : ℝ) / cfg.β := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left h1mq_inv
            (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
              (sigmaBarSq_nonneg σ)) (Nat.cast_nonneg T))
      _ = 2 * cfg.β * sigmaBarSq σ * (T : ℝ) := by field_simp [hβ0.ne']
  have hT3 : (∑ k ∈ Finset.range (T - 1),
        6 * L ^ 2 * (1 - cfg.β) ^ 2 *
          ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
            (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
            thetaSeq cfg k ω ^ 2 ∂P) / (1 - (1 - cfg.β) ^ 2) ≤
      6 * L ^ 2 * cfg.α ^ 2 / cfg.β *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      12 * L ^ 2 / cfg.β * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
    have hsum_nn : 0 ≤ cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
        2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P :=
      add_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    have hnum_nn : 0 ≤ 6 * L ^ 2 * (1 - cfg.β) ^ 2 *
        (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
          2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) :=
      mul_nonneg (by positivity) hsum_nn
    have h1mb2 : (1 - cfg.β) ^ 2 ≤ 1 := by nlinarith
    have ha := div_le_div_of_nonneg_right hQsum h1mq_pos.le
    have hinv : (6 * L ^ 2 * (1 - cfg.β) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) /
          (1 - (1 - cfg.β) ^ 2) ≤
        (6 * L ^ 2 * (1 - cfg.β) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) / cfg.β :=
      div_le_div_of_nonneg_left hnum_nn hβ0 h1mq
    have hb : (6 * L ^ 2 * (1 - cfg.β) ^ 2 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) / cfg.β ≤
        (6 * L ^ 2 * 1 *
          (cfg.α ^ 2 * ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            2 * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P)) / cfg.β := by
      gcongr
    exact ha.trans (hinv.trans (hb.trans_eq (by ring)))
  linarith

/-! ### Initial Gradient-Tracking Bound and Lemma 8 (`lem:sumy`) -/

/-- Corrected initial gradient-tracking bound (`eq:lem:ref6`):
`ε^1 ≤ 2 \bar{σ}^2 / b₀ + 2 ∑ i ‖∇u_i(x_1^1)‖^2`.
Unlike `arXiv:2405.07100v2` (494), the variance term scales as `1 / b₀` (not `1 / b₀^2`) and the
initial gradient term sums local gradients `‖ν(x^1)‖^2` rather than `‖∇u(x^1)‖^2`. -/
theorem epsilonSeq_init_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν) :
    epsilonSeq cfg P 0 ≤ 2 * sigmaBarSq σ / b₀ + 2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 := by
  have := hOra.isProbabilityMeasure_marginal
  have hu0 := upsilonSeq_init_le cfg hOra hGradMeas hUnb hVar hMSS
  have hD_Lp : ∀ i r, MemLp (fun ω ↦
      cfg.gradF i cfg.xInit (cfg.ξInit i r ω) - gradU i cfg.xInit) 2 P := fun i r ↦
    (init_grad_diff_memLp_and_sq cfg hOra hGradMeas hVar i r).1
  have hz_Lp : MemLp (zIter cfg 0) 2 P := by
    rw [memLp_piLp_iff]; intro i
    have hfg : ∀ r : Fin b₀, MemLp (fun ω ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω)) 2 P :=
      fun r ↦ ((hD_Lp i r).add (memLp_const (gradU i cfg.xInit))).ae_eq
        (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
    have hsum : MemLp (fun ω ↦ (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀,
        cfg.gradF i cfg.xInit (cfg.ξInit i r ω)) 2 P :=
      (memLp_finset_sum_local Finset.univ (fun r ω ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω))
        fun r _ ↦ hfg r).const_smul (b₀ : ℝ)⁻¹
    exact hsum.ae_eq (Eventually.of_forall fun ω ↦ by simp [zIter_zero])
  have hstk_Lp : MemLp (fun ω ↦ stackedGrad gradU (xIter cfg 0 ω)) 2 P := by
    simp_rw [xIter_zero]; exact memLp_const _
  have heps_def : epsilonSeq cfg P 0 =
      ∫ ω, ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2 ∂P := rfl
  have hups_def : upsilonSeq cfg gradU P 0 =
      ∫ ω, ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 ∂P := rfl
  have hpt : ∀ ω, ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2 ≤
      2 * ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 +
        2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 := fun ω ↦ by
    have hdis : ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2 ≤
        ‖zIter cfg 0 ω‖ ^ 2 := by
      have hsq := norm_sq_eq_consensus_add_disagreement (yIter cfg 0 ω)
      have hnn : 0 ≤ (n : ℝ) * ‖networkAvg (yIter cfg 0 ω)‖ ^ 2 := by positivity
      rw [← yIter_zero cfg ω]; linarith
    have hny := norm_sq_add2_le (zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω))
      (stackedGrad gradU (xIter cfg 0 ω)) zero_lt_one
    rw [inv_one, show (1 + 1 : ℝ) = 2 by norm_num, sub_add_cancel] at hny
    have hstk : ‖stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 = ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d) (stackedGrad gradU (xIter cfg 0 ω))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stackedGrad_apply, xIter_zero, consensusLift_apply]
    linarith
  have hI1 : Integrable (fun ω ↦
      ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2) P := by
    have hy0 : MemLp (yIter cfg 0) 2 P :=
      hz_Lp.ae_eq (Eventually.of_forall fun ω ↦ (yIter_zero cfg ω).symm)
    exact (hy0.sub (memLp_consensusLift (memLp_networkAvg hy0))).norm.integrable_sq
  have hI2a : Integrable (fun ω ↦ 2 * ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2) P :=
    ((hz_Lp.sub hstk_Lp).norm.integrable_sq).const_mul 2
  have hI2 : Integrable (fun ω ↦
      2 * ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 +
        2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) P :=
    hI2a.add (integrable_const _)
  have hm := integral_mono hI1 hI2 hpt
  have ha := integral_add hI2a (integrable_const (2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2))
  rw [integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at ha
  calc epsilonSeq cfg P 0
      = ∫ ω, ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2 ∂P := heps_def
    _ ≤ ∫ ω, 2 * ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 +
          2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 ∂P := hm
    _ = 2 * ∫ ω, ‖zIter cfg 0 ω - stackedGrad gradU (xIter cfg 0 ω)‖ ^ 2 ∂P +
          2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 := ha
    _ = 2 * upsilonSeq cfg gradU P 0 + 2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 := by
        rw [← hups_def]
    _ ≤ 2 * sigmaBarSq σ / b₀ + 2 * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 := by
        linarith [hu0, show 2 * (sigmaBarSq σ / b₀) = 2 * sigmaBarSq σ / b₀ by ring]

/-- Lemma 8 (`lem:sumy`): cumulative bound on `∑_{t=1}^T ε^t`. -/
theorem sum_epsilonSeq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {G : SimpleGraph (Fin n)} {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ}
    {L μ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (hβ0 : 0 < cfg.β) (hβ1 : cfg.β < 1)
    (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, epsilonSeq cfg P k ≤
      2 / (1 - rhoW cfg.W ^ 2) * epsilonSeq cfg P 0 +
      2 * rhoW cfg.W ^ 2 * cfg.β ^ 2 * sigmaBarSq σ / (1 - rhoW cfg.W ^ 2) *
        (4 / ((1 - rhoW cfg.W ^ 2) * b₀ * cfg.β) + 8 * cfg.β * (T : ℝ) / (1 - rhoW cfg.W ^ 2) +
          3 * (T : ℝ)) +
      24 * cfg.α ^ 2 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 * (3 + 2 * cfg.β) *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      24 * rhoW cfg.W ^ 2 * L ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 * (3 + 4 * cfg.β) *
        ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
  set lam := rhoW cfg.W
  have hlam0 : 0 ≤ lam := rhoW_nonneg cfg.W
  have hlam1 : lam < 1 := rhoW_lt_one hNet
  have h1mlam : 0 < 1 - lam ^ 2 := sub_pos.mpr (by nlinarith)
  have hq0 : 0 ≤ (1 + lam ^ 2) / 2 := by positivity
  have hq1 : (1 + lam ^ 2) / 2 < 1 := by linarith [show lam ^ 2 < 1 by nlinarith]
  have h1mq : 1 - (1 + lam ^ 2) / 2 = (1 - lam ^ 2) / 2 := by ring
  let Q : ℕ → ℝ := fun k ↦
    4 * cfg.β ^ 2 * lam ^ 2 / (1 - lam ^ 2) * upsilonSeq cfg gradU P k +
    36 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) * ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
    36 * cfg.α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) * ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P
  have hQnn : ∀ k, 0 ≤ Q k := fun k ↦ by
    have h1 : 0 ≤ upsilonSeq cfg gradU P k := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [Q]; positivity
  have hrec : ∀ k, epsilonSeq cfg P (k + 1) ≤ (1 + lam ^ 2) / 2 * epsilonSeq cfg P k +
      Q k + 3 * lam ^ 2 * cfg.β ^ 2 * sigmaBarSq σ := fun k ↦ by
    have hstep := epsilonSeq_step_le hNet hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC
      hg hh hxInit hα0 hα1 k
    exact hstep.trans_eq (by dsimp only [Q, lam]; ring)
  have hsb := seq_bnd_range (V := fun k ↦ epsilonSeq cfg P k) (Q := Q)
    (C := 3 * lam ^ 2 * cfg.β ^ 2 * sigmaBarSq σ) (q := (1 + lam ^ 2) / 2)
    (mul_nonneg (by positivity) (sigmaBarSq_nonneg σ)) hq0 hq1
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hQnn hrec T hT
  have hups_sub : ∑ k ∈ Finset.range (T - 1), upsilonSeq cfg gradU P k ≤
      ∑ k ∈ Finset.range T, upsilonSeq cfg gradU P k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hth_sub : ∑ k ∈ Finset.range (T - 1), ∫ ω, thetaSeq cfg k ω ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hups := sum_upsilonSeq_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh
    hxInit hNet.doublyStochastic hα0 hα1 hβ0 hβ1 T hT
  have hQsum : ∑ k ∈ Finset.range (T - 1), Q k ≤
      4 * cfg.β ^ 2 * lam ^ 2 / (1 - lam ^ 2) * ∑ k ∈ Finset.range T, upsilonSeq cfg gradU P k +
      36 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
      36 * cfg.α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
    dsimp only [Q]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    gcongr
  have hQdiv : (∑ k ∈ Finset.range (T - 1), Q k) / ((1 - lam ^ 2) / 2) ≤
      8 * cfg.β ^ 2 * lam ^ 2 / (1 - lam ^ 2) ^ 2 *
        ∑ k ∈ Finset.range T, upsilonSeq cfg gradU P k +
      72 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 *
        ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
      72 * cfg.α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
    have h1 := div_le_div_of_nonneg_right hQsum (by positivity : 0 ≤ (1 - lam ^ 2) / 2)
    refine h1.trans_eq ?_; field_simp [h1mlam.ne']; ring
  have hups_mul : 8 * cfg.β ^ 2 * lam ^ 2 / (1 - lam ^ 2) ^ 2 *
        ∑ k ∈ Finset.range T, upsilonSeq cfg gradU P k ≤
      8 * cfg.β ^ 2 * lam ^ 2 / (1 - lam ^ 2) ^ 2 *
        (sigmaBarSq σ / (b₀ * cfg.β) + 2 * cfg.β * sigmaBarSq σ * (T : ℝ) +
          6 * L ^ 2 * cfg.α ^ 2 / cfg.β *
            ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
          12 * L ^ 2 / cfg.β * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) :=
    mul_le_mul_of_nonneg_left hups (by positivity)
  rw [h1mq] at hsb
  have hfinal : epsilonSeq cfg P 0 / ((1 - lam ^ 2) / 2) +
      (∑ k ∈ Finset.range (T - 1), Q k) / ((1 - lam ^ 2) / 2) +
      3 * lam ^ 2 * cfg.β ^ 2 * sigmaBarSq σ * (T : ℝ) / ((1 - lam ^ 2) / 2) ≤
      2 / (1 - lam ^ 2) * epsilonSeq cfg P 0 +
      2 * lam ^ 2 * cfg.β ^ 2 * sigmaBarSq σ / (1 - lam ^ 2) *
        (4 / ((1 - lam ^ 2) * b₀ * cfg.β) + 8 * cfg.β * (T : ℝ) / (1 - lam ^ 2) + 3 * (T : ℝ)) +
      24 * cfg.α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 2 * cfg.β) *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      24 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 4 * cfg.β) *
        ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
    have hb0_ne : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b₀)
    have heq_alg : epsilonSeq cfg P 0 / ((1 - lam ^ 2) / 2) +
        (8 * cfg.β ^ 2 * lam ^ 2 / (1 - lam ^ 2) ^ 2 *
          (sigmaBarSq σ / (b₀ * cfg.β) + 2 * cfg.β * sigmaBarSq σ * (T : ℝ) +
            6 * L ^ 2 * cfg.α ^ 2 / cfg.β *
              ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
            12 * L ^ 2 / cfg.β * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) +
          72 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 *
            ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
          72 * cfg.α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 *
            ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) +
        3 * lam ^ 2 * cfg.β ^ 2 * sigmaBarSq σ * (T : ℝ) / ((1 - lam ^ 2) / 2) =
        2 / (1 - lam ^ 2) * epsilonSeq cfg P 0 +
        2 * lam ^ 2 * cfg.β ^ 2 * sigmaBarSq σ / (1 - lam ^ 2) *
          (4 / ((1 - lam ^ 2) * b₀ * cfg.β) + 8 * cfg.β * (T : ℝ) / (1 - lam ^ 2) +
            3 * (T : ℝ)) +
        24 * cfg.α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 2 * cfg.β) *
          ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
        24 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 4 * cfg.β) *
          ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P := by
      field_simp [h1mlam.ne', hβ0.ne', hb0_ne]; ring
    linarith
  exact hsb.trans hfinal

end TrackingLemmas

end Papers.arxiv_2405_07100
