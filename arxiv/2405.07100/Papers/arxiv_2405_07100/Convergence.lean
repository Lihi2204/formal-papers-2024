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

public import Papers.arxiv_2405_07100.Descent

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stationary Gap Convergence, SFO Complexity, and Joint Non-Vacuity (`the1`, `col1`)

Formalizes the mean-squared stationary gap bound (`the1`), the transient/steady-state
decomposition and asymptotic `limsup` bound, the `O(T^{-2/3})` rate and `O(ε^{-3/2})`
stochastic first-order oracle (SFO) complexity (`col1`), and an intended-domain joint
non-vacuity witness for *Analysis of Decentralized Stochastic Successive Convex Approximation
for composite non-convex problems* (`arXiv:2405.07100v2`).

## Main declarations

* `theorem1Constant`, `theorem1Constant_def`, `theorem1Constant_eq_paper`: multiplier constant
  in the stationary gap bound and its specialization when `LHat = L`.
* `meanSquaredStationaryGap_integrable`, `meanSquaredStationaryGap_le`,
  `meanSquaredStationaryGap_le_of_le_116`, `uniformOutput_stationaryGap_le`: mean-squared
  stationary gap integrability and finite-horizon convergence bounds (`the1`).
* `steadyStateGapError`, `steadyStateGapError_def`,
  `meanSquaredStationaryGap_transient_steadyState`, `limsup_meanSquaredStationaryGap_le`:
  transient/steady-state decomposition and asymptotic `limsup` bound.
* `meanSquaredStationaryGap_rpow_le`, `dmssca_sfo_complexity`: polynomial `O(T^{-2/3})` rate and
  `O(ε^{-3/2})` per-node SFO complexity guarantee (`col1`).
* `nonvacuity_theorem1_witness`: intended-domain 3-node path network non-convex composite witness
  simultaneously satisfying `A1`–`A7`, the stepsize and strong-convexity thresholds, and the
  stationary gap bound for every `T ≥ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_07100

section Theorem1

/-- Multiplier constant appearing in the mean-squared stationary gap upper bound. -/
def theorem1Constant (n : ℕ) (L LHat μ lam : ℝ) : ℝ :=
  2 * (L ^ 2 + LHat ^ 2) / μ ^ 2 + 4 * L ^ 2 / μ ^ 2 + 36 * L ^ 2 / (n * μ ^ 2) +
    288 * L ^ 2 * lam ^ 2 / (n * μ ^ 2 * (1 - lam ^ 2) ^ 2) + 1

/-- Explicit formula for `theorem1Constant`. -/
theorem theorem1Constant_def (n : ℕ) (L LHat μ lam : ℝ) :
    theorem1Constant n L LHat μ lam =
      2 * (L ^ 2 + LHat ^ 2) / μ ^ 2 + 4 * L ^ 2 / μ ^ 2 + 36 * L ^ 2 / (n * μ ^ 2) +
        288 * L ^ 2 * lam ^ 2 / (n * μ ^ 2 * (1 - lam ^ 2) ^ 2) + 1 := by rfl

/-- Specialization of `theorem1Constant` when the surrogate smoothness constant equals `L`. -/
theorem theorem1Constant_eq_paper (n : ℕ) (L μ lam : ℝ) :
    theorem1Constant n L L μ lam = 8 * L ^ 2 / μ ^ 2 + 36 * L ^ 2 / (n * μ ^ 2) +
      288 * L ^ 2 * lam ^ 2 / (n * μ ^ 2 * (1 - lam ^ 2) ^ 2) + 1 := by
  rw [theorem1Constant_def]; ring

private lemma norm_sq_add4_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ (‖a‖ + ‖b‖) + (‖c‖ + ‖d‖) :=
    ((by congr 1; abel : ‖a + b + c + d‖ = ‖(a + b) + (c + d)‖).trans_le (norm_add_le _ _)).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖a‖ - ‖b‖),
    sq_nonneg (‖c‖ - ‖d‖), sq_nonneg ((‖a‖ + ‖b‖) - (‖c‖ + ‖d‖))]

private lemma memLp_globalSmoothGrad {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} [NeZero n]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {u : Fin n → StateSpace d → ℝ}
    {gradU : Fin n → StateSpace d → StateSpace d}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i))
    {X : Ω → StateSpace d} (hX_meas : Measurable X) (hX_Lp : MemLp X 2 P) :
    MemLp (fun ω ↦ globalSmoothGrad gradU (X ω)) 2 P := by
  have hg := hasLipschitzGrad_globalSmooth hLip
  refine ((hX_Lp.norm.const_mul L).add (memLp_const ‖globalSmoothGrad gradU 0‖)).mono'
    (hg.continuous_grad.measurable.comp hX_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  calc ‖globalSmoothGrad gradU (X ω)‖
      = ‖(globalSmoothGrad gradU (X ω) - globalSmoothGrad gradU 0) +
          globalSmoothGrad gradU 0‖ := by abel_nf
    _ ≤ ‖globalSmoothGrad gradU (X ω) - globalSmoothGrad gradU 0‖ +
          ‖globalSmoothGrad gradU 0‖ := norm_add_le _ _
    _ ≤ L * ‖X ω‖ + ‖globalSmoothGrad gradU 0‖ :=
          add_le_add (by simpa [sub_zero] using hg.lipschitz (X ω) 0) le_rfl

/-- Integrability of the per-node squared stationary gap `‖∇u(\hat{x}_i^t) + \hat{w}_i^t‖^2`. -/
theorem meanSquaredStationaryGap_integrable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {u : Fin n → StateSpace d → ℝ}
    {gradU : Fin n → StateSpace d → StateSpace d} {L LHat μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hW : cfg.W ∈ doublyStochastic ℝ (Fin n))
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) (k : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2)
      P := by
  have := hOra.isProbabilityMeasure_marginal
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step hGradMeas
    hSurrMeas hDiff hSC hg hh hxInit k
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit hW
    hα0 hα1 k
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  exact ((memLp_globalSmoothGrad (hMSS.hasLipschitzGrad_gradU hUnb huDeriv)
    (measurable_eval_piLp_local (hmeas.2.2.2.mono (ℋ.le k) le_rfl) i)
    (memLp_piLp_iff.mp hLp.2.2.2.1 i)).add
    (memLp_two_wHatIter hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hSm hg hh hxInit hW
      hα0 hα1 k i)).norm.integrable_sq

private lemma step_stationaryGap_sum_pointwise_le {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d} {L LHat : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i))
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (k : ℕ) (ω : Ω) :
    ∑ i : Fin n, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ≤
      4 * (L ^ 2 + LHat ^ 2) * ‖deltaVec cfg k ω‖ ^ 2 + 16 * L ^ 2 * thetaSeq cfg k ω ^ 2 +
      12 * (n : ℝ) *
        ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 +
      12 * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 := by
  have hgLip := hasLipschitzGrad_globalSmooth hLip
  have hpt : ∀ i : Fin n,
      ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ≤
      4 * ((L ^ 2 + LHat ^ 2) * ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2 +
        L ^ 2 * ‖xIter cfg k ω i - networkAvg (xIter cfg k ω)‖ ^ 2 +
        ‖globalSmoothGrad gradU (networkAvg (xIter cfg k ω)) - yIter cfg k ω i‖ ^ 2) := fun i ↦ by
    let a := globalSmoothGrad gradU (xHatIter cfg k ω i) - globalSmoothGrad gradU (xIter cfg k ω i)
    let b := globalSmoothGrad gradU (xIter cfg k ω i) -
      globalSmoothGrad gradU (networkAvg (xIter cfg k ω))
    let c := globalSmoothGrad gradU (networkAvg (xIter cfg k ω)) - yIter cfg k ω i
    let dw := wHatIter cfg k ω i + yIter cfg k ω i
    have hsplit : globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i =
        a + b + c + dw := by dsimp only [a, b, c, dw]; abel
    rw [hsplit]
    linarith [norm_sq_add4_le a b c dw,
      (pow_le_pow_left₀ (norm_nonneg _) (hgLip.lipschitz _ _) 2).trans_eq (by ring :
        (L * ‖xHatIter cfg k ω i - xIter cfg k ω i‖) ^ 2 =
          L ^ 2 * ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2),
      (pow_le_pow_left₀ (norm_nonneg _) (hgLip.lipschitz _ _) 2).trans_eq (by ring :
        (L * ‖xIter cfg k ω i - networkAvg (xIter cfg k ω)‖) ^ 2 =
          L ^ 2 * ‖xIter cfg k ω i - networkAvg (xIter cfg k ω)‖ ^ 2),
      (pow_le_pow_left₀ (norm_nonneg _) (norm_wHatIter_add_yIter_le hTan hSm k ω i) 2).trans_eq
        (by ring : (LHat * ‖xHatIter cfg k ω i - xIter cfg k ω i‖) ^ 2 =
          LHat ^ 2 * ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [← Finset.mul_sum] at hsum; simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hdl : ∑ i : Fin n, ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2 =
      ‖deltaVec cfg k ω‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
  have hth : ∑ i : Fin n, ‖xIter cfg k ω i - networkAvg (xIter cfg k ω)‖ ^ 2 =
      thetaSeq cfg k ω ^ 2 :=
    (PiLp.norm_sq_eq_of_L2 _ (xIter cfg k ω - consensusLift (networkAvg (xIter cfg k ω)))).symm
  have hcy : ∑ i : Fin n,
      ‖globalSmoothGrad gradU (networkAvg (xIter cfg k ω)) - yIter cfg k ω i‖ ^ 2 =
      ‖consensusLift (n := n) (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))) -
        yIter cfg k ω‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [hdl, hth, hcy] at hsum
  let t1 := consensusLift (n := n) (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))) -
    consensusLift (n := n) (networkAvg (stackedGrad gradU (xIter cfg k ω)))
  let t2 := consensusLift (n := n) (networkAvg (stackedGrad gradU (xIter cfg k ω))) -
    consensusLift (n := n) (networkAvg (yIter cfg k ω))
  let t3 := consensusLift (n := n) (networkAvg (yIter cfg k ω)) - yIter cfg k ω
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have ht1 : ‖t1‖ ^ 2 ≤ L ^ 2 * thetaSeq cfg k ω ^ 2 := by
    dsimp only [t1]; rw [← consensusLift_sub, norm_sq_consensusLift]
    exact (mul_le_mul_of_nonneg_left (basic_decentralized_result_2 hLip (xIter cfg k ω))
      (Nat.cast_nonneg n)).trans_eq (by
        change (n : ℝ) * (L ^ 2 / n * thetaSeq cfg k ω ^ 2) = _; field_simp [hn])
  have ht2 : ‖t2‖ ^ 2 = (n : ℝ) *
      ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 := by
    dsimp only [t2]; rw [← consensusLift_sub, norm_sq_consensusLift,
      basic_decentralized_result_3 cfg hNet.doublyStochastic k ω, norm_sub_rev]
  have ht3 : ‖t3‖ ^ 2 = ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 := by
    dsimp only [t3]; rw [norm_sub_rev]
  have heq : consensusLift (n := n) (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))) -
      yIter cfg k ω = t1 + t2 + t3 := by dsimp only [t1, t2, t3]; abel
  change _ ≤ _ at hsum; rw [heq] at hsum; linarith [norm_sq_add3_le t1 t2 t3]

private lemma stationaryGap_mult_le {n α L LHat r T : ℝ}
    (hn : 0 < n) (hT : 0 < T) (hα0 : 0 < α) (hα_const : α ≤ 1 / 114)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hra : 432 * r * α ≤ (1 - r) ^ 2) :
    ((4 * (L ^ 2 + LHat ^ 2) / (n * T) + 12 / T * (6 * L ^ 2 * α ^ 2 / (n ^ 2 * α ^ 2)) +
      12 / (n * T) * (24 * α ^ 2 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 2 * α ^ 2))) +
      (16 * L ^ 2 / (n * T) + 12 / T * (12 * L ^ 2 / (α ^ 2 * n ^ 2)) +
        12 / (n * T) * (24 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 4 * α ^ 2))) *
        (4 * α ^ 2 * r / (1 - r) ^ 2)) * T ≤
    (4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 * (1 + 9 / n + 72 * r / (n * (1 - r) ^ 2))) / n := by
  have h1m : 0 < 1 - r := sub_pos.mpr hr1
  have h1m2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1m
  have hα2 : α ^ 2 ≤ (1 / 114 : ℝ) ^ 2 := by nlinarith
  have hr_div_le : r * α ^ 2 / (1 - r) ^ 2 ≤ α / 432 := by
    rw [div_le_div_iff₀ h1m2 (by norm_num)]
    exact (by ring : r * α ^ 2 * 432 = α * (432 * r * α)).trans_le
      (mul_le_mul_of_nonneg_left hra hα0.le)
  have hexpand : ((4 * (L ^ 2 + LHat ^ 2) / (n * T) +
      12 / T * (6 * L ^ 2 * α ^ 2 / (n ^ 2 * α ^ 2)) +
      12 / (n * T) * (24 * α ^ 2 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 2 * α ^ 2))) +
      (16 * L ^ 2 / (n * T) + 12 / T * (12 * L ^ 2 / (α ^ 2 * n ^ 2)) +
        12 / (n * T) * (24 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 4 * α ^ 2))) *
        (4 * α ^ 2 * r / (1 - r) ^ 2)) * T =
      4 * (L ^ 2 + LHat ^ 2) / n + 72 * L ^ 2 / n ^ 2 + 576 * L ^ 2 * r / (n ^ 2 * (1 - r) ^ 2) +
      8 * L ^ 2 / n * (r * α ^ 2 / (1 - r) ^ 2 *
        (116 + 72 * α ^ 2 + 144 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2))) := by
    field_simp [hn.ne', hT.ne', hα0.ne', h1m.ne']; ring
  have hKs : (4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 * (1 + 9 / n + 72 * r / (n * (1 - r) ^ 2))) / n =
      4 * (L ^ 2 + LHat ^ 2) / n + 72 * L ^ 2 / n ^ 2 + 576 * L ^ 2 * r / (n ^ 2 * (1 - r) ^ 2) +
      8 * L ^ 2 / n := by field_simp [hn.ne', h1m.ne']; ring
  rw [hexpand, hKs]
  have hsub1 : 144 * r * α / (1 - r) ^ 2 ≤ 1 / 3 := by rw [div_le_iff₀ h1m2]; linarith
  have hsub2 : 144 * r * α / (1 - r) ^ 2 * (3 + 4 * α ^ 2) ≤ 2 :=
    (mul_le_mul_of_nonneg_right hsub1 (by positivity)).trans (by linarith)
  have hα3 : α * (116 + 72 * α ^ 2) ≤ 216 :=
    (mul_le_mul_of_nonneg_left (by linarith : 116 + 72 * α ^ 2 ≤ 117) hα0.le).trans (by linarith)
  have hp1 : (r * α ^ 2 / (1 - r) ^ 2) * (116 + 72 * α ^ 2) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hr_div_le (by positivity)).trans (by linarith)
  have hra1 : r * α / (1 - r) ^ 2 ≤ 1 / 432 := by rw [div_le_iff₀ h1m2]; linarith
  have hp2 : (r * α / (1 - r) ^ 2) * (144 * r * α / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) ≤ 1 / 2 :=
    (mul_le_mul hra1 hsub2 (by positivity) (by positivity)).trans (by norm_num)
  have hsub3 : r * α ^ 2 / (1 - r) ^ 2 *
      (116 + 72 * α ^ 2 + 144 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) ≤ 1 := by
    linarith [show r * α ^ 2 / (1 - r) ^ 2 *
        (116 + 72 * α ^ 2 + 144 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) =
      (r * α ^ 2 / (1 - r) ^ 2) * (116 + 72 * α ^ 2) +
      (r * α / (1 - r) ^ 2) * (144 * r * α / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) by ring]
  linarith [(mul_le_mul_of_nonneg_left hsub3 (by positivity : 0 ≤ 8 * L ^ 2 / n)).trans_eq
    (mul_one _)]

private lemma stationaryGap_noise_ident {n b0 α μ r sig gradInit T Ps : ℝ}
    (hn : n ≠ 0) (hb0 : b0 ≠ 0) (hT : T ≠ 0) (hα : α ≠ 0) (hμ : μ ≠ 0) (h1m : 1 - r ≠ 0) :
    2 * μ ^ 2 / n * (Ps - 1) * (24 / (T * μ ^ 2 * (1 - r)) * gradInit +
      6 * sig / (T * μ ^ 2) * (1 / (b0 * α ^ 2 * n) + 2 * α ^ 2 * T / n +
        4 / (b0 * (1 - r)) + 2 * r * α ^ 4 / (1 - r) *
          (4 / ((1 - r) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - r) + 3 * T))) +
      (12 / T * (sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2) +
        12 / (n * T) * (2 / (1 - r) * (2 * sig / b0 + 2 * gradInit) +
          2 * r * (α ^ 2) ^ 2 * sig / (1 - r) *
            (4 / ((1 - r) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - r) + 3 * T))) =
      48 * gradInit / (n * T * (1 - r)) * Ps + 48 * sig / (n * T * b0 * (1 - r)) * Ps +
      12 * sig / (T * n ^ 2 * b0 * α ^ 2) * Ps +
      24 * α ^ 2 * sig / n * Ps * (4 * r / (T * b0 * (1 - r) ^ 2) + 1 / n) +
      72 * α ^ 4 * r * sig / (n * (1 - r)) * Ps +
      192 * α ^ 6 * r * sig / (n * (1 - r) ^ 2) * Ps := by
  field_simp [hn, hb0, hT, hα, hμ, h1m]; ring

private lemma combine_stationaryGap_real
    {n b0 α L LHat μ lam sig gradInit objDiff T gap SDl STh SPh SEp ep0 Δ Ps : ℝ}
    (hn : 0 < n) (hb0 : 0 < b0) (hT : 0 < T) (hα0 : 0 < α) (hα_const : α ≤ 1 / 114)
    (hμ : 0 < μ) (_hL : 0 ≤ L) (_hLHat : 0 ≤ LHat) (_hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (_hsig : 0 ≤ sig) (_hgrad : 0 ≤ gradInit) (hα_net : 432 * lam ^ 2 * α ≤ (1 - lam ^ 2) ^ 2)
    (hSDl_eq : SDl = T * Δ) (hΔ_nn : 0 ≤ Δ)
    (hPs : Ps = 2 * (L ^ 2 + LHat ^ 2) / μ ^ 2 + 4 * L ^ 2 / μ ^ 2 + 36 * L ^ 2 / (n * μ ^ 2) +
      288 * L ^ 2 * lam ^ 2 / (n * μ ^ 2 * (1 - lam ^ 2) ^ 2) + 1)
    (hgap : gap ≤ 4 * (L ^ 2 + LHat ^ 2) / (n * T) * SDl + 16 * L ^ 2 / (n * T) * STh +
      12 / T * SPh + 12 / (n * T) * SEp)
    (hphi : SPh ≤ sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2 +
      6 * L ^ 2 * α ^ 2 / (n ^ 2 * α ^ 2) * SDl + 12 * L ^ 2 / (α ^ 2 * n ^ 2) * STh)
    (heps : SEp ≤ 2 / (1 - lam ^ 2) * ep0 + 2 * lam ^ 2 * (α ^ 2) ^ 2 * sig / (1 - lam ^ 2) *
      (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T) +
      24 * α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 2 * α ^ 2) * SDl +
      24 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 4 * α ^ 2) * STh)
    (heps0 : ep0 ≤ 2 * sig / b0 + 2 * gradInit)
    (hth : STh ≤ 4 * α ^ 2 * lam ^ 2 / (1 - lam ^ 2) ^ 2 * SDl)
    (hΔ : Δ ≤ 4 * n / (α * T * μ) * objDiff + 24 / (T * μ ^ 2 * (1 - lam ^ 2)) * gradInit +
      6 * sig / (T * μ ^ 2) * (1 / (b0 * α ^ 2 * n) + 2 * α ^ 2 * T / n +
        4 / (b0 * (1 - lam ^ 2)) + 2 * lam ^ 2 * α ^ 4 / (1 - lam ^ 2) *
          (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T))) :
    gap ≤ ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
      (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / T) * (4 / (α * μ)) * objDiff +
      48 * gradInit / (n * T * (1 - lam ^ 2)) * Ps + 48 * sig / (n * T * b0 * (1 - lam ^ 2)) * Ps +
      12 * sig / (T * n ^ 2 * b0 * α ^ 2) * Ps +
      24 * α ^ 2 * sig / n * Ps * (4 * lam ^ 2 / (T * b0 * (1 - lam ^ 2) ^ 2) + 1 / n) +
      72 * α ^ 4 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps +
      192 * α ^ 6 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps := by
  have h1m : 0 < 1 - lam ^ 2 := sub_pos.mpr (by linarith [sq_lt_one_iff₀ _hlam0 |>.mpr hlam1])
  have hp := mul_le_mul_of_nonneg_left hphi (by positivity : 0 ≤ 12 / T)
  have he0 := mul_le_mul_of_nonneg_left heps0 (by positivity : 0 ≤ 2 / (1 - lam ^ 2))
  have he := mul_le_mul_of_nonneg_left
    (show SEp ≤ 2 / (1 - lam ^ 2) * (2 * sig / b0 + 2 * gradInit) +
      2 * lam ^ 2 * (α ^ 2) ^ 2 * sig / (1 - lam ^ 2) *
        (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T) +
      24 * α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 2 * α ^ 2) * SDl +
      24 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 4 * α ^ 2) * STh by linarith)
    (by positivity : 0 ≤ 12 / (n * T))
  have hth_m := mul_le_mul_of_nonneg_left hth
    (by positivity : 0 ≤ 16 * L ^ 2 / (n * T) + 12 / T * (12 * L ^ 2 / (α ^ 2 * n ^ 2)) +
      12 / (n * T) * (24 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 4 * α ^ 2)))
  have hK := mul_le_mul_of_nonneg_right
    (stationaryGap_mult_le hn hT hα0 hα_const (L := L) (LHat := LHat) (sq_nonneg lam)
      (by linarith) hα_net) hΔ_nn
  have hgap2 : gap ≤ (4 * (L ^ 2 + LHat ^ 2) +
      8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n * Δ +
      (12 / T * (sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2) +
        12 / (n * T) * (2 / (1 - lam ^ 2) * (2 * sig / b0 + 2 * gradInit) +
          2 * lam ^ 2 * (α ^ 2) ^ 2 * sig / (1 - lam ^ 2) *
            (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T))) := by
    have hlin : gap ≤ 4 * (L ^ 2 + LHat ^ 2) / (n * T) * SDl +
        12 / T * (6 * L ^ 2 * α ^ 2 / (n ^ 2 * α ^ 2)) * SDl +
        12 / (n * T) * (24 * α ^ 2 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 2 * α ^ 2)) * SDl +
        (16 * L ^ 2 / (n * T) + 12 / T * (12 * L ^ 2 / (α ^ 2 * n ^ 2)) +
          12 / (n * T) * (24 * lam ^ 2 * L ^ 2 / (1 - lam ^ 2) ^ 2 * (3 + 4 * α ^ 2))) *
          (4 * α ^ 2 * lam ^ 2 / (1 - lam ^ 2) ^ 2 * SDl) +
        (12 / T * (sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2) +
          12 / (n * T) * (2 / (1 - lam ^ 2) * (2 * sig / b0 + 2 * gradInit) +
            2 * lam ^ 2 * (α ^ 2) ^ 2 * sig / (1 - lam ^ 2) *
              (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T))) := by
      linarith
    exact (hlin.trans_eq (by rw [hSDl_eq]; ring)).trans (add_le_add hK le_rfl)
  have hKs_eq : (4 * (L ^ 2 + LHat ^ 2) +
      8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n =
      2 * μ ^ 2 / n * (Ps - 1) := by rw [hPs]; field_simp [hn.ne', hμ.ne', h1m.ne']; ring
  have hΔ_m := mul_le_mul_of_nonneg_left hΔ
    (by positivity : 0 ≤ (4 * (L ^ 2 + LHat ^ 2) +
      8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n)
  refine (hgap2.trans (add_le_add hΔ_m le_rfl)).trans_eq ?_
  have hpart1 : (4 * (L ^ 2 + LHat ^ 2) +
      8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n *
      (4 * n / (α * T * μ) * objDiff) =
      ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
        (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / T) * (4 / (α * μ)) * objDiff := by
    field_simp [hn.ne', hT.ne', hα0.ne', hμ.ne', h1m.ne']
  have hpart2 := stationaryGap_noise_ident hn.ne' hb0.ne' hT.ne' hα0.ne' hμ.ne' h1m.ne'
    (sig := sig) (gradInit := gradInit) (Ps := Ps)
  have hsplit : (4 * (L ^ 2 + LHat ^ 2) +
      8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n *
      (4 * n / (α * T * μ) * objDiff + 24 / (T * μ ^ 2 * (1 - lam ^ 2)) * gradInit +
        6 * sig / (T * μ ^ 2) * (1 / (b0 * α ^ 2 * n) + 2 * α ^ 2 * T / n +
          4 / (b0 * (1 - lam ^ 2)) + 2 * lam ^ 2 * α ^ 4 / (1 - lam ^ 2) *
            (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T))) +
      (12 / T * (sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2) +
        12 / (n * T) * (2 / (1 - lam ^ 2) * (2 * sig / b0 + 2 * gradInit) +
          2 * lam ^ 2 * (α ^ 2) ^ 2 * sig / (1 - lam ^ 2) *
            (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T))) =
      (4 * (L ^ 2 + LHat ^ 2) +
        8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n *
        (4 * n / (α * T * μ) * objDiff) +
      ((4 * (L ^ 2 + LHat ^ 2) +
        8 * L ^ 2 * (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / n *
        (24 / (T * μ ^ 2 * (1 - lam ^ 2)) * gradInit +
          6 * sig / (T * μ ^ 2) * (1 / (b0 * α ^ 2 * n) + 2 * α ^ 2 * T / n +
            4 / (b0 * (1 - lam ^ 2)) + 2 * lam ^ 2 * α ^ 4 / (1 - lam ^ 2) *
              (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T))) +
        (12 / T * (sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2) +
          12 / (n * T) * (2 / (1 - lam ^ 2) * (2 * sig / b0 + 2 * gradInit) +
            2 * lam ^ 2 * (α ^ 2) ^ 2 * sig / (1 - lam ^ 2) *
              (4 / ((1 - lam ^ 2) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - lam ^ 2) + 3 * T)))) := by
    ring
  rw [hsplit, hpart1, hKs_eq, hpart2]; ring

/-- Mean-squared stationary gap upper bound for every horizon `T ≥ 1`. -/
theorem meanSquaredStationaryGap_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L LHat μ : ℝ} (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    let Ps := theorem1Constant n L LHat μ (rhoW cfg.W)
    meanSquaredStationaryGap cfg gradU P T ≤
      ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
          (1 + 9 / (n : ℝ) + 72 * rhoW cfg.W ^ 2 / (n * (1 - rhoW cfg.W ^ 2) ^ 2))) / T) *
          (4 / (cfg.α * μ)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      48 * (∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) / (n * T * (1 - rhoW cfg.W ^ 2)) * Ps +
      48 * sigmaBarSq σ / (n * T * b₀ * (1 - rhoW cfg.W ^ 2)) * Ps +
      12 * sigmaBarSq σ / (T * n ^ 2 * b₀ * cfg.α ^ 2) * Ps +
      24 * cfg.α ^ 2 * sigmaBarSq σ / n * Ps *
        (4 * rhoW cfg.W ^ 2 / (T * b₀ * (1 - rhoW cfg.W ^ 2) ^ 2) + 1 / n) +
      72 * cfg.α ^ 4 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      192 * cfg.α ^ 6 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps := by
  have := hOra.isProbabilityMeasure_marginal
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hα1 : cfg.α ≤ 1 := hα_const.trans (by norm_num)
  have hβ0 : 0 < cfg.β := hβ ▸ sq_pos_of_pos hα0
  have hβ1 : cfg.β < 1 := hβ ▸ (by nlinarith)
  have hLip := hMSS.hasLipschitzGrad_gradU hUnb huDeriv
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step hGradMeas
    hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0.le hα1
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  have hGapInt : ∀ k i, Integrable (fun ω ↦
      ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2) P := fun k i ↦
    meanSquaredStationaryGap_integrable hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC hSm
      hg hh hxInit hNet.doublyStochastic hα0.le hα1 huDeriv k i
  have hDlInt : ∀ k, Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P := fun k ↦
    ((hLp k).2.2.2.1.sub (hLp k).1).norm.integrable_sq
  have hThInt : ∀ k, Integrable (fun ω ↦ thetaSeq cfg k ω ^ 2) P := fun k ↦
    ((hLp k).1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).1))).norm.integrable_sq
  have hPhInt : ∀ k, Integrable (fun ω ↦
      ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2) P :=
    fun k ↦ ((memLp_networkAvg (hLp k).2.1).sub (memLp_networkAvg
      (memLp_stackedGrad hGradMeas hUnb hMSS hOra ((hmeas k).1.mono (ℋ.le k) le_rfl)
        (hLp k).1))).norm.integrable_sq
  have hEpInt : ∀ k, Integrable (fun ω ↦
      ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2) P := fun k ↦
    ((hLp k).2.2.1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).2.2.1))).norm.integrable_sq
  have hstep_int : ∀ k, ∑ i : Fin n,
      ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P ≤
      4 * (L ^ 2 + LHat ^ 2) * (∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) +
      16 * L ^ 2 * (∫ ω, thetaSeq cfg k ω ^ 2 ∂P) +
      12 * (n : ℝ) * phiSeq cfg gradU P k + 12 * epsilonSeq cfg P k := fun k ↦ by
    have hL_sum := integral_finset_sum_local Finset.univ
      (fun i ω ↦ ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2)
      fun i _ ↦ hGapInt k i
    have hm := integral_mono (integrable_finset_sum_local Finset.univ _ fun i _ ↦ hGapInt k i)
      ((((hDlInt k).const_mul (4 * (L ^ 2 + LHat ^ 2))).add
        ((hThInt k).const_mul (16 * L ^ 2))).add
        ((hPhInt k).const_mul (12 * (n : ℝ))) |>.add ((hEpInt k).const_mul 12))
      (step_stationaryGap_sum_pointwise_le hNet hLip hTan hSm k)
    have ha1 := integral_add ((((hDlInt k).const_mul (4 * (L ^ 2 + LHat ^ 2))).add
      ((hThInt k).const_mul (16 * L ^ 2))).add ((hPhInt k).const_mul (12 * (n : ℝ))))
      ((hEpInt k).const_mul 12)
    have ha2 := integral_add (((hDlInt k).const_mul (4 * (L ^ 2 + LHat ^ 2))).add
      ((hThInt k).const_mul (16 * L ^ 2))) ((hPhInt k).const_mul (12 * (n : ℝ)))
    have ha3 := integral_add ((hDlInt k).const_mul (4 * (L ^ 2 + LHat ^ 2)))
      ((hThInt k).const_mul (16 * L ^ 2))
    simp only [Pi.add_apply] at hm ha1 ha2 ha3
    rw [hL_sum, ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hm
    exact hm
  have hgap_le : meanSquaredStationaryGap cfg gradU P T ≤
      4 * (L ^ 2 + LHat ^ 2) / ((n : ℝ) * T) *
        (∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) +
      16 * L ^ 2 / ((n : ℝ) * T) * (∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P) +
      12 / (T : ℝ) * (∑ k ∈ Finset.range T, phiSeq cfg gradU P k) +
      12 / ((n : ℝ) * T) * (∑ k ∈ Finset.range T, epsilonSeq cfg P k) := by
    have hswap : meanSquaredStationaryGap cfg gradU P T = ((n : ℝ) * T)⁻¹ *
        ∑ k ∈ Finset.range T, ∑ i : Fin n,
          ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P := by
      change (n : ℝ)⁻¹ * ∑ i : Fin n, (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P = _
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, Finset.sum_comm]
    rw [hswap]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ hstep_int k)
      (by positivity : 0 ≤ ((n : ℝ) * T)⁻¹)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hn.ne', hT_pos.ne']
  have hdl_sub : ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hphi := (sum_phiSeq_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0.le hα1 hβ0 hβ1 T hT).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdl_sub (by positivity))) le_rfl)
  have heps := (sum_epsilonSeq_le hNet hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC
    hg hh hxInit hα0.le hα1 hβ0 hβ1 T hT).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdl_sub (by positivity))) le_rfl)
  have hth := (sum_thetaSeq_sq_le cfg hNet hThInt hDlInt T hT).trans
    (mul_le_mul_of_nonneg_left hdl_sub (by positivity))
  rw [hβ] at hphi heps
  have hSDl_eq : (∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) =
      (T : ℝ) * avgIterateProgress cfg P T := by
    change _ = (T : ℝ) * ((T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P)
    rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]
  intro Ps
  exact combine_stationaryGap_real hn hb0 hT_pos hα0 hα_const hSC.1 hMSS.1 hSm.1
    (rhoW_nonneg cfg.W) (rhoW_lt_one hNet) (sigmaBarSq_nonneg σ)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hα_net hSDl_eq
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    (theorem1Constant_def n L LHat μ (rhoW cfg.W)) hgap_le hphi heps
    (epsilonSeq_init_le cfg hOra hGradMeas hUnb hVar hMSS) hth
    (avgIterateProgress_le hA1 hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh
      hxInit hNet huDeriv hβ hα0 hα_const hα_net hα_lip hα_netLip hμ_thresh T hT)

/-- Stationary gap upper bound under the stricter stepsize constant `cfg.α ≤ 1 / 116`. -/
theorem meanSquaredStationaryGap_le_of_le_116 {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L LHat μ : ℝ} (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 116)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    let Ps := theorem1Constant n L LHat μ (rhoW cfg.W)
    meanSquaredStationaryGap cfg gradU P T ≤
      ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
          (1 + 9 / (n : ℝ) + 72 * rhoW cfg.W ^ 2 / (n * (1 - rhoW cfg.W ^ 2) ^ 2))) / T) *
          (4 / (cfg.α * μ)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      48 * (∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) / (n * T * (1 - rhoW cfg.W ^ 2)) * Ps +
      48 * sigmaBarSq σ / (n * T * b₀ * (1 - rhoW cfg.W ^ 2)) *
        theorem1Constant n L LHat μ (rhoW cfg.W) +
      12 * sigmaBarSq σ / (T * n ^ 2 * b₀ * cfg.α ^ 2) * Ps +
      24 * cfg.α ^ 2 * sigmaBarSq σ / n * Ps *
        (4 * rhoW cfg.W ^ 2 / (T * b₀ * (1 - rhoW cfg.W ^ 2) ^ 2) + 1 / n) +
      72 * cfg.α ^ 4 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      192 * cfg.α ^ 6 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps :=
  meanSquaredStationaryGap_le hA1 hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hSm
    hg hh hxInit hNet huDeriv hβ hα0 (hα_const.trans (by norm_num)) hα_net hα_lip hα_netLip
    hμ_thresh T hT

/-- Expected squared stationary gap of the uniformly sampled output iterate and subgradient. -/
theorem uniformOutput_stationaryGap_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L LHat μ : ℝ} (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    let Ps := theorem1Constant n L LHat μ (rhoW cfg.W)
    ∫ p : Ω × (Fin n × Fin T),
      ‖globalSmoothGrad gradU (uniformOutput cfg T p.1 p.2) +
        uniformOutputSubgrad cfg T p.1 p.2‖ ^ 2 ∂(P.prod (uniformIndexMeasure n T)) ≤
      ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
        (1 + 9 / (n : ℝ) + 72 * rhoW cfg.W ^ 2 / (n * (1 - rhoW cfg.W ^ 2) ^ 2))) / T) *
        (4 / (cfg.α * μ)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      48 * (∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) / (n * T * (1 - rhoW cfg.W ^ 2)) * Ps +
      48 * sigmaBarSq σ / (n * T * b₀ * (1 - rhoW cfg.W ^ 2)) * Ps +
      12 * sigmaBarSq σ / (T * n ^ 2 * b₀ * cfg.α ^ 2) * Ps +
      24 * cfg.α ^ 2 * sigmaBarSq σ / n * Ps *
        (4 * rhoW cfg.W ^ 2 / (T * b₀ * (1 - rhoW cfg.W ^ 2) ^ 2) + 1 / n) +
      72 * cfg.α ^ 4 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      192 * cfg.α ^ 6 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps := by
  have : NeZero T := ⟨by omega⟩
  have hInt : ∀ (i : Fin n) (k : Fin T), Integrable (fun ω ↦
      ‖globalSmoothGrad gradU (xHatIter cfg k.1 ω i) + wHatIter cfg k.1 ω i‖ ^ 2) P := fun i k ↦
    meanSquaredStationaryGap_integrable hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC hSm
      hg hh hxInit hNet.doublyStochastic hα0.le (hα_const.trans (by norm_num)) huDeriv k.1 i
  intro Ps; rw [integral_uniformOutput_stationaryGap_eq hInt]
  exact meanSquaredStationaryGap_le hA1 hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC
    hSm hg hh hxInit hNet huDeriv hβ hα0 hα_const hα_net hα_lip hα_netLip hμ_thresh T hT

end Theorem1

section SteadyStateRemark

/-- Asymptotic steady-state stationary gap error for fixed stepsize `α > 0`. -/
def steadyStateGapError (n : ℕ) (σ : Fin n → ℝ) (α lam Ps : ℝ) : ℝ :=
  (24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 +
    72 * α ^ 4 * lam ^ 2 * sigmaBarSq σ / (n * (1 - lam ^ 2)) +
    192 * α ^ 6 * lam ^ 2 * sigmaBarSq σ / (n * (1 - lam ^ 2) ^ 2)) * Ps

/-- Explicit formula for `steadyStateGapError`. -/
theorem steadyStateGapError_def (n : ℕ) (σ : Fin n → ℝ) (α lam Ps : ℝ) :
    steadyStateGapError n σ α lam Ps =
      (24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 +
        72 * α ^ 4 * lam ^ 2 * sigmaBarSq σ / (n * (1 - lam ^ 2)) +
        192 * α ^ 6 * lam ^ 2 * sigmaBarSq σ / (n * (1 - lam ^ 2) ^ 2)) * Ps := by rfl

/-- Decomposition of the finite-horizon stationary gap bound into a `O(1 / T)` transient term and
`steadyStateGapError`. -/
theorem meanSquaredStationaryGap_transient_steadyState {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {G : SimpleGraph (Fin n)} {u : Fin n → StateSpace d → ℝ}
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L LHat μ : ℝ}
    (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    let Ps := theorem1Constant n L LHat μ (rhoW cfg.W)
    let C_trans := (4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
        (1 + 9 / (n : ℝ) + 72 * rhoW cfg.W ^ 2 / (n * (1 - rhoW cfg.W ^ 2) ^ 2))) *
        (4 / (cfg.α * μ)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      48 * (∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      48 * sigmaBarSq σ / (n * b₀ * (1 - rhoW cfg.W ^ 2)) * Ps +
      12 * sigmaBarSq σ / (n ^ 2 * b₀ * cfg.α ^ 2) * Ps +
      96 * cfg.α ^ 2 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * b₀ * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps
    meanSquaredStationaryGap cfg gradU P T ≤
      C_trans / T + steadyStateGapError n σ cfg.α (rhoW cfg.W) Ps := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1m : 0 < 1 - rhoW cfg.W ^ 2 :=
    sub_pos.mpr (by linarith [sq_lt_one_iff₀ (rhoW_nonneg cfg.W) |>.mpr (rhoW_lt_one hNet)])
  intro Ps C_trans
  refine (meanSquaredStationaryGap_le hA1 hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC
    hSm hg hh hxInit hNet huDeriv hβ hα0 hα_const hα_net hα_lip hα_netLip hμ_thresh T hT).trans_eq
    ?_
  rw [steadyStateGapError_def]; dsimp only [C_trans]
  field_simp [hn.ne', hb0.ne', hT_pos.ne', hα0.ne', hSC.1.ne', h1m.ne']; ring

/-- Asymptotic `limsup` bound on the mean-squared stationary gap as `T → ∞`. -/
theorem limsup_meanSquaredStationaryGap_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L LHat μ : ℝ} (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2) :
    let Ps := theorem1Constant n L LHat μ (rhoW cfg.W)
    Filter.limsup (fun T : ℕ ↦ meanSquaredStationaryGap cfg gradU P T) Filter.atTop ≤
      steadyStateGapError n σ cfg.α (rhoW cfg.W) Ps := by
  intro Ps
  let C_trans := (4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
      (1 + 9 / (n : ℝ) + 72 * rhoW cfg.W ^ 2 / (n * (1 - rhoW cfg.W ^ 2) ^ 2))) *
      (4 / (cfg.α * μ)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
    48 * (∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
    48 * sigmaBarSq σ / (n * b₀ * (1 - rhoW cfg.W ^ 2)) * Ps +
    12 * sigmaBarSq σ / (n ^ 2 * b₀ * cfg.α ^ 2) * Ps +
    96 * cfg.α ^ 2 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * b₀ * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps
  let S := steadyStateGapError n σ cfg.α (rhoW cfg.W) Ps
  have hlim : Tendsto (fun T : ℕ ↦ C_trans / (T : ℝ) + S) atTop (𝓝 S) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := C_trans)).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := S))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ meanSquaredStationaryGap cfg gradU P T) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun T ↦ by
      change 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _)))
  have hev : ∀ᶠ T : ℕ in atTop, meanSquaredStationaryGap cfg gradU P T ≤ C_trans / (T : ℝ) + S :=
    Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ meanSquaredStationaryGap_transient_steadyState hA1
      hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hSm hg hh hxInit hNet huDeriv hβ
      hα0 hα_const hα_net hα_lip hα_netLip hμ_thresh T hT⟩
  exact (Filter.limsup_le_limsup hev hcob hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

end SteadyStateRemark

section Corollary1

private lemma rpow_stationaryGap_real
    {n b0 T α L LHat μ lam sig gradInit objDiff Ps gap : ℝ}
    (hn : 0 < n) (hb0 : 1 ≤ b0) (hT : 1 ≤ T) (hμ : 0 < μ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hsig : 0 ≤ sig) (hgrad : 0 ≤ gradInit)
    (hPs : 0 < Ps) (hα_eq : α = T ^ (-(1 : ℝ) / 3)) (hb0_ge : T ^ ((1 : ℝ) / 3) ≤ b0)
    (hα_le1 : α ≤ 1)
    (hmain : gap ≤ ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
      (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / T) * (4 / (α * μ)) * objDiff +
      48 * gradInit / (n * T * (1 - lam ^ 2)) * Ps + 48 * sig / (n * T * b0 * (1 - lam ^ 2)) * Ps +
      12 * sig / (T * n ^ 2 * b0 * α ^ 2) * Ps +
      24 * α ^ 2 * sig / n * Ps * (4 * lam ^ 2 / (T * b0 * (1 - lam ^ 2) ^ 2) + 1 / n) +
      72 * α ^ 4 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps +
      192 * α ^ 6 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps) :
    gap ≤ ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
      (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) * (4 / μ) * objDiff +
      48 * gradInit / (n * (1 - lam ^ 2)) * Ps + 48 * sig / (n * (1 - lam ^ 2)) * Ps +
      36 * sig / n ^ 2 * Ps + 96 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps +
      72 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps +
      192 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps) * T ^ (-(2 : ℝ) / 3) := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hb0_pos : 0 < b0 := lt_of_lt_of_le zero_lt_one hb0
  have h1m : 0 < 1 - lam ^ 2 := sub_pos.mpr (by linarith [sq_lt_one_iff₀ hlam0 |>.mpr hlam1])
  have hα0 : 0 < α := hα_eq ▸ Real.rpow_pos_of_pos hT_pos _
  set r2 := T ^ (-(2 : ℝ) / 3)
  have hr2_pos : 0 < r2 := Real.rpow_pos_of_pos hT_pos _
  have hα_sq : α ^ 2 = r2 := by
    rw [hα_eq, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
  have hT_inv_le : T⁻¹ ≤ r2 := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTα_inv : 1 / (T * α) = r2 := by
    rw [hα_eq, ← Real.rpow_one_add' hT_pos.le (by norm_num), one_div, ← Real.rpow_neg hT_pos.le]
    congr 1; norm_num
  have hb0_α2_ge : T ^ (-(1 : ℝ) / 3) ≤ b0 * α ^ 2 := by
    rw [hα_sq]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hb0_ge hr2_pos.le)
    rw [← Real.rpow_add hT_pos]; congr 1; norm_num
  have hTb0α2_ge : T ^ ((2 : ℝ) / 3) ≤ T * b0 * α ^ 2 := by
    refine (le_of_eq ?_).trans
      ((mul_le_mul_of_nonneg_left hb0_α2_ge hT_pos.le).trans_eq (by ring))
    rw [← Real.rpow_one_add' hT_pos.le (by norm_num)]; congr 1; norm_num
  have hTb0α2_inv_le : (T * b0 * α ^ 2)⁻¹ ≤ r2 := by
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hT_pos _) hTb0α2_ge
    rwa [← Real.rpow_neg hT_pos.le, show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring] at hinv
  have hTb0_inv_le : (T * b0)⁻¹ ≤ r2 :=
    (inv_anti₀ hT_pos (le_mul_of_one_le_right hT_pos.le hb0)).trans hT_inv_le
  have hr2_le1 : r2 ≤ 1 := by rw [← hα_sq]; nlinarith
  have hα4_le : α ^ 4 ≤ r2 := by rw [show α ^ 4 = α ^ 2 * α ^ 2 by ring, hα_sq]; nlinarith
  have hα6_le : α ^ 6 ≤ r2 := by
    rw [show α ^ 6 = α ^ 2 * α ^ 2 * α ^ 2 by ring, hα_sq]
    nlinarith [mul_nonneg hr2_pos.le hr2_pos.le]
  have ht1 : ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
      (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) / T) * (4 / (α * μ)) * objDiff =
      ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
        (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) * (4 / μ) * objDiff) * r2 := by
    rw [← hTα_inv]; field_simp [hT_pos.ne', hα0.ne', hμ.ne']
  have ht2 : 48 * gradInit / (n * T * (1 - lam ^ 2)) * Ps ≤
      (48 * gradInit / (n * (1 - lam ^ 2)) * Ps) * r2 :=
    (by field_simp [hn.ne', hT_pos.ne', h1m.ne'] :
      48 * gradInit / (n * T * (1 - lam ^ 2)) * Ps =
      (48 * gradInit / (n * (1 - lam ^ 2)) * Ps) * T⁻¹).trans_le
      (mul_le_mul_of_nonneg_left hT_inv_le (by positivity))
  have ht3 : 48 * sig / (n * T * b0 * (1 - lam ^ 2)) * Ps ≤
      (48 * sig / (n * (1 - lam ^ 2)) * Ps) * r2 :=
    (by field_simp [hn.ne', hT_pos.ne', hb0_pos.ne', h1m.ne'] :
      48 * sig / (n * T * b0 * (1 - lam ^ 2)) * Ps =
      (48 * sig / (n * (1 - lam ^ 2)) * Ps) * (T * b0)⁻¹).trans_le
      (mul_le_mul_of_nonneg_left hTb0_inv_le (by positivity))
  have ht4 : 12 * sig / (T * n ^ 2 * b0 * α ^ 2) * Ps ≤ (12 * sig / n ^ 2 * Ps) * r2 :=
    (by field_simp [hn.ne', hT_pos.ne', hb0_pos.ne', hα0.ne'] :
      12 * sig / (T * n ^ 2 * b0 * α ^ 2) * Ps =
      (12 * sig / n ^ 2 * Ps) * (T * b0 * α ^ 2)⁻¹).trans_le
      (mul_le_mul_of_nonneg_left hTb0α2_inv_le (by positivity))
  have ht5 : 24 * α ^ 2 * sig / n * Ps * (4 * lam ^ 2 / (T * b0 * (1 - lam ^ 2) ^ 2) + 1 / n) ≤
      (96 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps + 24 * sig / n ^ 2 * Ps) * r2 := by
    have h4div : 4 * lam ^ 2 / (T * b0 * (1 - lam ^ 2) ^ 2) ≤ 4 * lam ^ 2 / (1 - lam ^ 2) ^ 2 := by
      rw [show T * b0 * (1 - lam ^ 2) ^ 2 = (T * b0) * (1 - lam ^ 2) ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1m)
        (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hT hb0))
    exact (mul_le_mul_of_nonneg_left (add_le_add h4div (le_refl (1 / n)))
      (by positivity : 0 ≤ 24 * α ^ 2 * sig / n * Ps)).trans_eq
      (by rw [hα_sq]; field_simp [hn.ne', h1m.ne']; ring)
  have ht6 : 72 * α ^ 4 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps ≤
      (72 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps) * r2 :=
    (by ring : 72 * α ^ 4 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps =
      (72 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps) * α ^ 4).trans_le
      (mul_le_mul_of_nonneg_left hα4_le (by positivity))
  have ht7 : 192 * α ^ 6 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps ≤
      (192 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps) * r2 :=
    (by ring : 192 * α ^ 6 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps =
      (192 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps) * α ^ 6).trans_le
      (mul_le_mul_of_nonneg_left hα6_le (by positivity))
  linarith [show ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
          (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) * (4 / μ) * objDiff) * r2 +
      (48 * gradInit / (n * (1 - lam ^ 2)) * Ps) * r2 +
      (48 * sig / (n * (1 - lam ^ 2)) * Ps) * r2 + (12 * sig / n ^ 2 * Ps) * r2 +
      (96 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps + 24 * sig / n ^ 2 * Ps) * r2 +
      (72 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps) * r2 +
      (192 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps) * r2 =
      ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
          (1 + 9 / n + 72 * lam ^ 2 / (n * (1 - lam ^ 2) ^ 2))) * (4 / μ) * objDiff +
      48 * gradInit / (n * (1 - lam ^ 2)) * Ps + 48 * sig / (n * (1 - lam ^ 2)) * Ps +
      36 * sig / n ^ 2 * Ps + 96 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps +
      72 * lam ^ 2 * sig / (n * (1 - lam ^ 2)) * Ps +
      192 * lam ^ 2 * sig / (n * (1 - lam ^ 2) ^ 2) * Ps) * r2 by ring]

/-- Polynomial `O(T^{-2/3})` convergence rate of the mean-squared stationary gap under
horizon-tuned parameters `α = T^{-1/3}`, `β = α^2`, and `b₀ ≥ T^{1/3}`. -/
theorem meanSquaredStationaryGap_rpow_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L LHat μ : ℝ} (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) (hα_eq : cfg.α = (T : ℝ) ^ (-(1 : ℝ) / 3)) (hβ : cfg.β = cfg.α ^ 2)
    (hb0_ge : (T : ℝ) ^ ((1 : ℝ) / 3) ≤ b₀) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2) (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2) :
    let Ps := theorem1Constant n L LHat μ (rhoW cfg.W)
    let C_col := (4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
        (1 + 9 / (n : ℝ) + 72 * rhoW cfg.W ^ 2 / (n * (1 - rhoW cfg.W ^ 2) ^ 2))) *
        (4 / μ) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      48 * (∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2) / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      48 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      36 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps +
      96 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps +
      72 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2)) * Ps +
      192 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps
    meanSquaredStationaryGap cfg gradU P T ≤ C_col * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hb0_ge1 : (1 : ℝ) ≤ b₀ := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne b₀))
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hα0 : 0 < cfg.α := hα_eq ▸ Real.rpow_pos_of_pos hT_pos _
  have hPs_pos : 0 < theorem1Constant n L LHat μ (rhoW cfg.W) := by
    have h1m : 0 < 1 - rhoW cfg.W ^ 2 :=
      sub_pos.mpr (by linarith [sq_lt_one_iff₀ (rhoW_nonneg cfg.W) |>.mpr (rhoW_lt_one hNet)])
    rw [theorem1Constant_def]; positivity
  intro Ps C_col
  exact rpow_stationaryGap_real hn hb0_ge1 hT_ge1 hSC.1 (rhoW_nonneg cfg.W) (rhoW_lt_one hNet)
    (sigmaBarSq_nonneg σ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hPs_pos hα_eq hb0_ge
    (hα_const.trans (by norm_num))
    (meanSquaredStationaryGap_le hA1 hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hSm
      hg hh hxInit hNet huDeriv hβ hα0 hα_const hα_net hα_lip hα_netLip hμ_thresh T hT)

private lemma isIndependentSampleOracle_restrict {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n : ℕ} {P : Measure Ω} {ν : Fin n → Measure Ξ}
    {ξInitStream : Fin n → ℕ → Ω → Ξ} {ξStep : ℕ → Fin n → Ω → Ξ}
    (hIndep : iIndepFun (Sum.elim (fun p : Fin n × ℕ ↦ ξInitStream p.1 p.2)
      (fun p : ℕ × Fin n ↦ ξStep p.1 p.2)) P)
    (hInitM : ∀ i r, Measurable (ξInitStream i r)) (hStepM : ∀ k i, Measurable (ξStep k i))
    (hInitMap : ∀ i r, P.map (ξInitStream i r) = ν i) (hStepMap : ∀ k i, P.map (ξStep k i) = ν i)
    (b₀ : ℕ) :
    IsIndependentSampleOracle P ν (fun i (r : Fin b₀) ω ↦ ξInitStream i r.1 ω) ξStep := by
  let emb : SampleIndex b₀ n → Sum (Fin n × ℕ) (ℕ × Fin n) :=
    Sum.map (Prod.map id Fin.val) id
  have hemb : Function.Injective emb := by
    rintro (⟨i₁, r₁⟩ | ⟨k₁, i₁⟩) (⟨i₂, r₂⟩ | ⟨k₂, i₂⟩) h
    · obtain ⟨rfl, hr⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact congrArg (fun r ↦ Sum.inl (i₁, r)) (Fin.ext hr)
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hpre := hIndep.precomp hemb
  have hfun : (fun idx : SampleIndex b₀ n ↦ Sum.elim (fun p : Fin n × ℕ ↦ ξInitStream p.1 p.2)
      (fun p : ℕ × Fin n ↦ ξStep p.1 p.2) (emb idx)) =
      sampleProcess (fun i (r : Fin b₀) ω ↦ ξInitStream i r.1 ω) ξStep := by
    ext (⟨i, r⟩ | ⟨k, i⟩) ω <;> rfl
  exact ⟨hfun ▸ hpre, fun i r ↦ hInitM i r.1, hStepM, fun i r ↦ hInitMap i r.1, hStepMap⟩

private lemma sfo_rpow_bounds {A C1 ε : ℝ} (hA : 1 ≤ A) (hC1 : 1 ≤ C1) (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ A ≤ (T : ℝ) ∧ C1 * (T : ℝ) ^ (-(2 : ℝ) / 3) ≤ ε ∧
      (Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) + 2 * ((T - 1 : ℕ) : ℝ) ≤
        (3 * A + 3 * C1 ^ ((3 : ℝ) / 2)) * (1 + ε ^ (-(3 : ℝ) / 2)) ∧
      (ε ≤ 1 → (Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) + 2 * ((T - 1 : ℕ) : ℝ) ≤
        2 * (3 * A + 3 * C1 ^ ((3 : ℝ) / 2)) * ε ^ (-(3 : ℝ) / 2)) := by
  let M := max A ((C1 / ε) ^ ((3 : ℝ) / 2))
  have hM_ge_A : A ≤ M := le_max_left _ _
  have hM_ge_C : (C1 / ε) ^ ((3 : ℝ) / 2) ≤ M := le_max_right _ _
  have hM_ge1 : 1 ≤ M := hA.trans hM_ge_A
  let T := Nat.ceil M
  have hM_le_T : M ≤ T := Nat.le_ceil M
  have hT_ge1 : 1 ≤ T := Nat.one_le_cast.mp (hM_ge1.trans hM_le_T)
  have hT_lt : (T : ℝ) < M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hC1_div_pos : 0 < C1 / ε := div_pos (lt_of_lt_of_le zero_lt_one hC1) hε
  have hrate : C1 * (T : ℝ) ^ (-(2 : ℝ) / 3) ≤ ε := by
    have h2 : ((T : ℝ) ^ (-(2 : ℝ) / 3)) ≤ (((C1 / ε) ^ ((3 : ℝ) / 2)) ^ (-(2 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hC1_div_pos _)
        (hM_ge_C.trans hM_le_T) (by norm_num)
    have h3 : ((C1 / ε) ^ ((3 : ℝ) / 2)) ^ (-(2 : ℝ) / 3) = ε / C1 := by
      rw [← Real.rpow_mul hC1_div_pos.le, show (3 : ℝ) / 2 * (-(2 : ℝ) / 3) = -1 by norm_num,
        Real.rpow_neg_one, inv_div]
    exact (mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hb0_le : (Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤ T + 1 := by
    have hr_le : (T : ℝ) ^ ((1 : ℝ) / 3) ≤ T := by
      conv_rhs => rw [← Real.rpow_one (T : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (hM_ge1.trans hM_le_T) (by norm_num)
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add hr_le le_rfl)
  have hTm1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hT_ge1
  have hsfo_M :
      (Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) + 2 * ((T - 1 : ℕ) : ℝ) ≤ 3 * M + 2 := by linarith
  have hpow_split : (C1 / ε) ^ ((3 : ℝ) / 2) = C1 ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring]
  have hM_le_sum : M ≤ A + C1 ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
    rw [← hpow_split]; exact max_le_iff.mpr ⟨le_add_of_nonneg_right (by positivity),
      le_add_of_nonneg_left (by positivity)⟩
  have h3M2 : 3 * M + 2 ≤ (3 * A + 3 * C1 ^ ((3 : ℝ) / 2)) * (1 + ε ^ (-(3 : ℝ) / 2)) := by
    nlinarith [Real.rpow_nonneg hε.le (-(3 : ℝ) / 2),
      Real.one_le_rpow hC1 (by norm_num : (0 : ℝ) ≤ 3 / 2),
      mul_nonneg (by positivity : 0 ≤ 3 * A) (Real.rpow_nonneg hε.le (-(3 : ℝ) / 2))]
  refine ⟨T, hT_ge1, hM_ge_A.trans hM_le_T, hrate, hsfo_M.trans h3M2, fun hε1 ↦ ?_⟩
  have he1 : 1 ≤ ε ^ (-(3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hε.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hε _) |>.mpr (Real.rpow_le_one hε.le hε1 (by norm_num))
  exact (hsfo_M.trans h3M2).trans (by
    nlinarith [show 0 ≤ 3 * A + 3 * C1 ^ ((3 : ℝ) / 2) by positivity])

/-- Per-node `O(ε^{-3/2})` stochastic first-order oracle (SFO) complexity to achieve an `ε`-accurate
mean-squared stationary point. -/
theorem dmssca_sfo_complexity {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ}
    {ξInitStream : Fin n → ℕ → Ω → Ξ} {ξStep : ℕ → Fin n → Ω → Ξ}
    {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {xInit : StateSpace d}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {gradF : Fin n → StateSpace d → Ξ → StateSpace d}
    {fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ}
    {gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d}
    {h g : StateSpace d → ℝ} {σ : Fin n → ℝ} {L LHat μ : ℝ}
    (hA1 : IsObjectiveBoundedBelow u h)
    (hIndep : iIndepFun (Sum.elim (fun p : Fin n × ℕ ↦ ξInitStream p.1 p.2)
      (fun p : ℕ × Fin n ↦ ξStep p.1 p.2)) P)
    (hInitM : ∀ i r, Measurable (ξInitStream i r)) (hStepM : ∀ k i, Measurable (ξStep k i))
    (hInitMap : ∀ i r, P.map (ξInitStream i r) = ν i) (hStepMap : ∀ k i, P.map (ξStep k i) = ν i)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (gradF i)))
    (hUnb : IsUnbiasedGrad gradF gradU ν) (hVar : IsBoundedVariance gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L gradF ν) (hSurrMeas : IsSurrogateMeasurable fHat gradFHat)
    (hDiff : IsSurrogateDiff fHat gradFHat) (hTan : IsTangentMatching gradF gradFHat)
    (hSC : IsStronglyConvexSurrogate μ fHat) (hSm : IsSmoothSurrogate LHat gradFHat)
    (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h) (hxInit : xInit ∈ feasibleSet g)
    (hNet : IsCommunicationNetwork G W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW W ^ 2 / (1 - rhoW W ^ 2) ^ 2) ≤ μ ^ 2) :
    ∃ C_sfo : ℝ, 0 < C_sfo ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, 1 ≤ T ∧ ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∃ α β : ℝ,
      let cfg : DMsscaMethod Ω Ξ n d b₀ :=
        { W := W, α := α, β := β, xInit := xInit, gradF := gradF, fHat := fHat,
          gradFHat := gradFHat, h := h, g := g,
          ξInit := fun i r ω ↦ ξInitStream i r.1 ω, ξStep := ξStep }
      α = (T : ℝ) ^ (-(1 : ℝ) / 3) ∧ β = α ^ 2 ∧ b₀ = Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3)) ∧
      meanSquaredStationaryGap cfg gradU P T ≤ ε ∧
      ∫ p : Ω × (Fin n × Fin T),
        ‖globalSmoothGrad gradU (uniformOutput cfg T p.1 p.2) +
          uniformOutputSubgrad cfg T p.1 p.2‖ ^ 2 ∂(P.prod (uniformIndexMeasure n T)) ≤ ε ∧
      (∀ ω ik, uniformOutput cfg T ω ik ∈ feasibleSet g ∧
        uniformOutputSubgrad cfg T ω ik ∈ TauCeti.subdifferential (innerₗ (StateSpace d))
          (regIndicator h (feasibleSet g)) (uniformOutput cfg T ω ik)) ∧
      (b₀ : ℝ) + 2 * ((T - 1 : ℕ) : ℝ) ≤ C_sfo * (1 + ε ^ (-(3 : ℝ) / 2)) ∧
      (ε ≤ 1 → (b₀ : ℝ) + 2 * ((T - 1 : ℕ) : ℝ) ≤ 2 * C_sfo * ε ^ (-(3 : ℝ) / 2)) := by
  have h1m : 0 < 1 - rhoW W ^ 2 :=
    sub_pos.mpr (by linarith [sq_lt_one_iff₀ (rhoW_nonneg W) |>.mpr (rhoW_lt_one hNet)])
  let Ps := theorem1Constant n L LHat μ (rhoW W)
  let C_col := (4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 *
      (1 + 9 / (n : ℝ) + 72 * rhoW W ^ 2 / (n * (1 - rhoW W ^ 2) ^ 2))) *
      (4 / μ) * (globalObjective u h xInit - optimalValue u h g) +
    48 * (∑ i : Fin n, ‖gradU i xInit‖ ^ 2) / (n * (1 - rhoW W ^ 2)) * Ps +
    48 * sigmaBarSq σ / (n * (1 - rhoW W ^ 2)) * Ps + 36 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps +
    96 * rhoW W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW W ^ 2) ^ 2) * Ps +
    72 * rhoW W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW W ^ 2)) * Ps +
    192 * rhoW W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW W ^ 2) ^ 2) * Ps
  let B0 := max (114 : ℝ) (max (432 * rhoW W ^ 2 / (1 - rhoW W ^ 2) ^ 2)
    (max (6 * L / μ) (48 * L ^ 2 * rhoW W ^ 2 / (μ ^ 2 * (1 - rhoW W ^ 2) ^ 2))))
  have hB0 : 1 ≤ B0 := (by norm_num : (1 : ℝ) ≤ 114).trans (le_max_left _ _)
  let A := B0 ^ 3
  have hA : 1 ≤ A := one_le_pow₀ hB0
  let C1 := max 1 C_col
  have hC1 : 1 ≤ C1 := le_max_left _ _
  refine ⟨3 * A + 3 * C1 ^ ((3 : ℝ) / 2), by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT1, hTA, hTrate, hsfo1, hsfo2⟩ := sfo_rpow_bounds hA hC1 hε
  have hT_ge1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT1
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT_ge1
  let b₀ := Nat.ceil ((T : ℝ) ^ ((1 : ℝ) / 3))
  have hb0_ge_rpow : (T : ℝ) ^ ((1 : ℝ) / 3) ≤ b₀ := Nat.le_ceil _
  have hb0_1 : 1 ≤ b₀ :=
    Nat.one_le_cast.mp ((Real.one_le_rpow hT_ge1 (by norm_num)).trans hb0_ge_rpow)
  let α := (T : ℝ) ^ (-(1 : ℝ) / 3)
  let β := α ^ 2
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hT_pos _
  have hB0_pos : 0 < B0 := lt_of_lt_of_le zero_lt_one hB0
  have hαB0 : α ≤ B0⁻¹ := by
    have h1 : B0 ≤ (T : ℝ) ^ ((1 : ℝ) / 3) := by
      have hpow : (B0 ^ 3) ^ ((1 : ℝ) / 3) ≤ (T : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hTA (by norm_num)
      rwa [← Real.rpow_natCast B0 3, ← Real.rpow_mul hB0_pos.le,
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hpow
    have hinv := inv_anti₀ hB0_pos h1
    rwa [← Real.rpow_neg hT_pos.le, show -((1 : ℝ) / 3) = -(1 : ℝ) / 3 by ring] at hinv
  have hαB0_mul : α * B0 ≤ 1 := (mul_le_mul_of_nonneg_right hαB0 hB0_pos.le).trans_eq
    (inv_mul_cancel₀ hB0_pos.ne')
  have hα_const : α ≤ 1 / 114 := by
    have : (114 : ℝ) ≤ B0 := le_max_left _ _
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hα_net : 432 * rhoW W ^ 2 * α ≤ (1 - rhoW W ^ 2) ^ 2 := by
    have hle : 432 * rhoW W ^ 2 / (1 - rhoW W ^ 2) ^ 2 ≤ B0 :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm := (mul_le_mul_of_nonneg_left hle hα_pos.le).trans hαB0_mul
    have hid : α * (432 * rhoW W ^ 2 / (1 - rhoW W ^ 2) ^ 2) =
        432 * rhoW W ^ 2 * α / (1 - rhoW W ^ 2) ^ 2 := by ring
    exact (div_le_one (sq_pos_of_pos h1m)).mp (by linarith)
  have hα_lip : 6 * L * α ≤ μ := by
    have hle : 6 * L / μ ≤ B0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hm := (mul_le_mul_of_nonneg_left hle hα_pos.le).trans hαB0_mul
    have hid : α * (6 * L / μ) = 6 * L * α / μ := by ring
    exact (div_le_one hSC.1).mp (by linarith)
  have hα_netLip : 48 * L ^ 2 * rhoW W ^ 2 * α ≤ μ ^ 2 * (1 - rhoW W ^ 2) ^ 2 := by
    have hle : 48 * L ^ 2 * rhoW W ^ 2 / (μ ^ 2 * (1 - rhoW W ^ 2) ^ 2) ≤ B0 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hm := (mul_le_mul_of_nonneg_left hle hα_pos.le).trans hαB0_mul
    have hid : α * (48 * L ^ 2 * rhoW W ^ 2 / (μ ^ 2 * (1 - rhoW W ^ 2) ^ 2)) =
        48 * L ^ 2 * rhoW W ^ 2 * α / (μ ^ 2 * (1 - rhoW W ^ 2) ^ 2) := by ring
    exact (div_le_one (mul_pos (sq_pos_of_pos hSC.1) (sq_pos_of_pos h1m))).mp (by linarith)
  refine ⟨T, hT1, b₀, hb0_1, α, β, ?_⟩
  have : NeZero b₀ := ⟨by omega⟩
  have : NeZero T := ⟨by omega⟩
  let cfg : DMsscaMethod Ω Ξ n d b₀ :=
    { W := W, α := α, β := β, xInit := xInit, gradF := gradF, fHat := fHat,
      gradFHat := gradFHat, h := h, g := g,
      ξInit := fun i r ω ↦ ξInitStream i r.1 ω, ξStep := ξStep }
  have hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep :=
    isIndependentSampleOracle_restrict hIndep hInitM hStepM hInitMap hStepMap b₀
  have hgap_rpow := meanSquaredStationaryGap_rpow_le (cfg := cfg) hA1 hOra hGradMeas hUnb hVar
    hMSS hSurrMeas hDiff hTan hSC hSm hg hh hxInit hNet huDeriv hμ_thresh T hT1 rfl rfl
    hb0_ge_rpow hα_const hα_net hα_lip hα_netLip
  have hgap_eps : meanSquaredStationaryGap cfg gradU P T ≤ ε :=
    (hgap_rpow.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_col)
      (Real.rpow_nonneg hT_pos.le _))).trans hTrate
  have hInt : ∀ (i : Fin n) (k : Fin T), Integrable (fun ω ↦
      ‖globalSmoothGrad gradU (xHatIter cfg k.1 ω i) + wHatIter cfg k.1 ω i‖ ^ 2) P := fun i k ↦
    meanSquaredStationaryGap_integrable hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC hSm
      hg hh hxInit hNet.doublyStochastic hα_pos.le (hα_const.trans (by norm_num)) huDeriv k.1 i
  refine ⟨rfl, rfl, rfl, hgap_eps, (integral_uniformOutput_stationaryGap_eq hInt).trans_le hgap_eps,
    fun ω ik ↦ ⟨xHatIter_mem_feasibleSet (cfg := cfg) hDiff hSC hg hh hxInit ik.2.1 ω ik.1,
      wHatIter_mem_subdifferential (cfg := cfg) hDiff hSC hg hh hxInit ik.2.1 ω ik.1⟩, hsfo1, hsfo2⟩

end Corollary1

section NonvacuityWitness

private def path3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private def path3W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
  match i.1, j.1 with
  | 0, 0 => 2 / 3 | 0, 1 => 1 / 3 | 0, _ => 0
  | 1, 0 => 1 / 3 | 1, 1 => 1 / 3 | 1, 2 => 1 / 3 | 1, _ => 0
  | 2, 1 => 1 / 3 | 2, 2 => 2 / 3 | _, _ => 0

private lemma isCommunicationNetwork_path3W : IsCommunicationNetwork path3Graph path3W := by
  have h01 : path3Graph.Adj 0 1 :=
    (SimpleGraph.fromRel_adj _ 0 1).mpr ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have h12 : path3Graph.Adj 1 2 :=
    (SimpleGraph.fromRel_adj _ 1 2).mpr ⟨by decide, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hconn : path3Graph.Connected := ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact ⟨.nil⟩
    · exact ⟨.cons h01 .nil⟩
    · exact ⟨.cons h01 (.cons h12 .nil)⟩
    · exact ⟨.cons h01.symm .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨.cons h12 .nil⟩
    · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
    · exact ⟨.cons h12.symm .nil⟩
    · exact ⟨.nil⟩⟩
  have hds : path3W ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [path3W]
    · fin_cases i <;> simp [Fin.sum_univ_three, path3W] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_three, path3W] <;> norm_num
  have hsym : path3W.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [path3W]
  refine ⟨hconn, hds, hsym, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> norm_num [path3W]
  · change 0 < path3W i j ↔ (SimpleGraph.fromRel _).Adj i j
    rw [SimpleGraph.fromRel_adj]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [path3W]

private lemma rhoW_path3W : rhoW path3W = 2 / 3 := by
  have hle : rhoW path3W ≤ 2 / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [Matrix.kronIdCLM_apply]
    have hx : ‖Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) x‖ ^ 2 =
        2 / 9 * (x 0 - x 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have h0 : Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) x 0 =
          1 / 3 * (x 0 - x 2) := by
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, path3W]; ring
      have h1 : Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) x 1 = 0 := by
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, path3W]
      have h2 : Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) x 2 =
          -(1 / 3 * (x 0 - x 2)) := by
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, path3W]; ring
      rw [h0, h1, h2]; simp only [Real.norm_eq_abs, sq_abs, abs_neg]; ring
    have hsq : ‖Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) x‖ ^ 2 ≤
        (2 / 3 * ‖x‖) ^ 2 := by
      rw [hx, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1)]
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))
  have hge : 2 / 3 ≤ rhoW path3W := by
    let v : PiLp 2 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 2 ![1, 0, -1]
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]; norm_num [v]
    have hmap : ‖Matrix.kronIdCLM (E := ℝ) (path3W - Matrix.completeConsensus (Fin 3)) v‖ =
        2 / 3 * Real.sqrt 2 := by
      rw [Matrix.kronIdCLM_apply]
      have h0 : Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) v 0 = 2 / 3 := by
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, path3W, v]
      have h1 : Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) v 1 = 0 := by
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, path3W, v]
      have h2 : Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) v 2 = -(2 / 3) := by
        simp [Matrix.kronIdMap_apply, Fin.sum_univ_three, path3W, v]
        norm_num
      have hsq : ‖Matrix.kronIdMap (path3W - Matrix.completeConsensus (Fin 3)) v‖ ^ 2 =
          (2 / 3 * Real.sqrt 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, h0, h1, h2, mul_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hop :=
      (Matrix.kronIdCLM (E := ℝ) (path3W - Matrix.completeConsensus (Fin 3))).le_opNorm v
    rw [hmap, hv_norm] at hop
    exact le_of_mul_le_mul_right hop (Real.sqrt_pos.mpr (by norm_num))
  exact le_antisymm hle hge

private lemma witness_rad_oracle :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξInit : Fin 3 → Fin 1 → Ω → ℝ) (ξStep : ℕ → Fin 3 → Ω → ℝ),
      IsIndependentSampleOracle P (fun _ ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) ξInit ξStep := by
  let ν₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)
  have hν₀ : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, ENNReal.inv_two_add_inv_two]⟩
  let Ω := SampleIndex 1 3 → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ ↦ ν₀)
  refine ⟨Ω, inferInstance, P, inferInstance, fun i r ω ↦ ω (Sum.inl (i, r)),
    fun k i ω ↦ ω (Sum.inr (k, i)), ?_⟩
  have hfun : sampleProcess (fun (i : Fin 3) (r : Fin 1) (ω : Ω) ↦ ω (Sum.inl (i, r)))
      (fun k i ω ↦ ω (Sum.inr (k, i))) = fun idx ω ↦ ω idx := by
    ext (⟨i, r⟩ | ⟨k, i⟩) ω <;> rfl
  refine ⟨hfun ▸ iIndepFun_infinitePi (P := fun _ : SampleIndex 1 3 ↦ ν₀) (fun _ ↦ measurable_id),
    fun _ _ ↦ measurable_pi_apply _, fun _ _ ↦ measurable_pi_apply _,
    fun _ _ ↦ Measure.infinitePi_map_eval _ _, fun _ _ ↦ Measure.infinitePi_map_eval _ _⟩

/-- Intended-domain joint non-vacuity witness on a 3-node path network with non-convex smooth
cosine cost, Rademacher gradient oracle, `ℓ₂` regularizer, closed unit-ball constraint, and
prox-linear surrogate satisfying `A1`–`A7`, the stepsize and strong-convexity thresholds, and a
concrete numerical stationary gap bound for every `T ≥ 1`. -/
theorem nonvacuity_theorem1_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Fin 3 → Measure ℝ) (cfg : DMsscaMethod Ω ℝ 3 1 1) (G : SimpleGraph (Fin 3))
      (u : Fin 3 → StateSpace 1 → ℝ) (gradU : Fin 3 → StateSpace 1 → StateSpace 1)
      (σ : Fin 3 → ℝ) (L LHat μ : ℝ),
      ¬ ConvexOn ℝ Set.univ (u 0) ∧
      IsObjectiveBoundedBelow u cfg.h ∧ IsCommunicationNetwork G cfg.W ∧ rhoW cfg.W = 2 / 3 ∧
      IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep ∧
      IsStochasticOracleMeasurable (fun _ x ξ ↦ Real.cos (x 0) + ξ * x 0) cfg.gradF ∧
      IsUnbiasedGrad cfg.gradF gradU ν ∧ IsBoundedVariance cfg.gradF gradU ν σ ∧
      IsMeanSquaredSmooth L cfg.gradF ν ∧
      IsSurrogateMeasurable cfg.fHat cfg.gradFHat ∧ IsSurrogateDiff cfg.fHat cfg.gradFHat ∧
      IsTangentMatching cfg.gradF cfg.gradFHat ∧ IsStronglyConvexSurrogate μ cfg.fHat ∧
      IsSmoothSurrogate LHat cfg.gradFHat ∧
      ConvexOn ℝ Set.univ cfg.g ∧ ConvexOn ℝ Set.univ cfg.h ∧ cfg.xInit ∈ feasibleSet cfg.g ∧
      (∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) ∧
      cfg.β = cfg.α ^ 2 ∧ 0 < cfg.α ∧ cfg.α ≤ 1 / 114 ∧
      432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2 ∧ 6 * L * cfg.α ≤ μ ∧
      48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2 ∧
      108 * L ^ 2 / 3 * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2 ∧
      ∀ T ≥ 1,
        let Ps := theorem1Constant 3 L LHat μ (rhoW cfg.W)
        meanSquaredStationaryGap cfg gradU P T ≤
          ((4 * (L ^ 2 + LHat ^ 2) + 8 * L ^ 2 * (1 + 9 / ((3 : ℕ) : ℝ) +
              72 * rhoW cfg.W ^ 2 / ((3 : ℕ) * (1 - rhoW cfg.W ^ 2) ^ 2))) / T) *
              (4 / (cfg.α * μ)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
          48 * (∑ i : Fin 3, ‖gradU i cfg.xInit‖ ^ 2) / ((3 : ℕ) * T * (1 - rhoW cfg.W ^ 2)) * Ps +
          48 * sigmaBarSq σ / ((3 : ℕ) * T * (1 : ℕ) * (1 - rhoW cfg.W ^ 2)) * Ps +
          12 * sigmaBarSq σ / (T * ((3 : ℕ) : ℝ) ^ 2 * (1 : ℕ) * cfg.α ^ 2) * Ps +
          24 * cfg.α ^ 2 * sigmaBarSq σ / (3 : ℕ) * Ps *
            (4 * rhoW cfg.W ^ 2 / (T * (1 : ℕ) * (1 - rhoW cfg.W ^ 2) ^ 2) + 1 / (3 : ℕ)) +
          72 * cfg.α ^ 4 * rhoW cfg.W ^ 2 * sigmaBarSq σ / ((3 : ℕ) * (1 - rhoW cfg.W ^ 2)) * Ps +
          192 * cfg.α ^ 6 * rhoW cfg.W ^ 2 * sigmaBarSq σ /
            ((3 : ℕ) * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps ∧
        meanSquaredStationaryGap cfg gradU P T ≤ 10 ^ 9 / (T : ℝ) + 1 := by
  obtain ⟨Ω, mΩ, P, hP, ξInit, ξStep, hOra⟩ := witness_rad_oracle
  let ν₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)
  have hν₀ : IsProbabilityMeasure ν₀ := ⟨by simp [ν₀, ENNReal.inv_two_add_inv_two]⟩
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he0_apply : e0 0 = 1 := by simp [e0]
  let f : Fin 3 → StateSpace 1 → ℝ → ℝ := fun _ x ξ ↦ Real.cos (x 0) + ξ * x 0
  let gradF : Fin 3 → StateSpace 1 → ℝ → StateSpace 1 := fun _ x ξ ↦ (-Real.sin (x 0) + ξ) • e0
  let u : Fin 3 → StateSpace 1 → ℝ := fun _ x ↦ Real.cos (x 0)
  let gradU : Fin 3 → StateSpace 1 → StateSpace 1 := fun _ x ↦ (-Real.sin (x 0)) • e0
  let cfg : DMsscaMethod Ω ℝ 3 1 1 :=
    { W := path3W, α := 1 / 1000, β := (1 / 1000 : ℝ) ^ 2, xInit := e0, gradF := gradF,
      fHat := proxLinearSurrogate f gradF 25, gradFHat := proxLinearSurrogateGrad gradF 25,
      h := fun x ↦ ‖x‖, g := fun x ↦ ‖x‖ ^ 2 - 1, ξInit := ξInit, ξStep := ξStep }
  have hnonconv : ¬ ConvexOn ℝ Set.univ (u 0) := fun hc ↦ by
    have hm := hc.2 (Set.mem_univ (-Real.pi • e0)) (Set.mem_univ (Real.pi • e0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_apply, mul_one,
      Real.cos_neg, Real.cos_pi] at hm
    norm_num [Real.cos_zero] at hm
  have hA1 : IsObjectiveBoundedBelow u cfg.h := ⟨-1, by
    rintro _ ⟨x, rfl⟩
    have hgs : -1 ≤ globalSmooth u x := by
      rw [globalSmooth_def, Fin.sum_univ_three]
      have h3 : -3 ≤ u 0 x + u 1 x + u 2 x := by linarith [Real.neg_one_le_cos (x 0)]
      change -1 ≤ (3 : ℝ)⁻¹ * (u 0 x + u 1 x + u 2 x); linarith
    exact le_add_of_le_of_nonneg hgs (norm_nonneg x)⟩
  let hp0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hx0_cont : Continuous (fun x : StateSpace 1 ↦ x 0) := hp0.continuous
  have hf_meas : IsStochasticOracleMeasurable f gradF :=
    isStochasticOracleMeasurable_of_caratheodory
      (fun _ ξ ↦ (Real.continuous_cos.comp hx0_cont).add ((continuous_const (y := ξ)).mul hx0_cont))
      (fun _ ξ ↦ ((Real.continuous_sin.comp hx0_cont).neg.add (continuous_const (y := ξ))).smul
        (continuous_const (y := e0)))
      (fun _ _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).measurable)
      (fun _ _ ↦ ((continuous_const.add continuous_id).smul continuous_const).measurable)
  have hgradF_Lp : ∀ i x, MemLp (fun ξ ↦ gradF i x ξ) 2 ν₀ := fun _ x ↦
    ((memLp_dirac (by simp : ‖gradF 0 x 1‖ₑ < ∞)).smul_measure (by norm_num)).add_measure
      ((memLp_dirac (by simp : ‖gradF 0 x (-1)‖ₑ < ∞)).smul_measure (by norm_num))
  have hUnb : IsUnbiasedGrad gradF gradU (fun _ ↦ ν₀) := ⟨hgradF_Lp, fun _ x ↦ by
    have hi1 : Integrable (fun ξ ↦ gradF 0 x ξ) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_smul_measure (by norm_num) (by norm_num)).mpr (integrable_dirac (by simp))
    have hi2 : Integrable (fun ξ ↦ gradF 0 x ξ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
      (integrable_smul_measure (by norm_num) (by norm_num)).mpr (integrable_dirac (by simp))
    change ∫ ξ, gradF 0 x ξ ∂ν₀ = gradU 0 x
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    ext j; fin_cases j; simp [gradF, gradU]; ring⟩
  have hVar : IsBoundedVariance gradF gradU (fun _ ↦ ν₀) (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_le_one, hgradF_Lp, fun _ x ↦ by
      have heq : ∀ ξ, ‖gradF 0 x ξ - gradU 0 x‖ ^ 2 = ξ ^ 2 := fun ξ ↦ by
        have hsub : gradF 0 x ξ - gradU 0 x = ξ • e0 := by dsimp [gradF, gradU]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
      change ∫ ξ, ‖gradF 0 x ξ - gradU 0 x‖ ^ 2 ∂ν₀ ≤ 1 ^ 2
      simp_rw [heq]
      have hi1 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
        (integrable_smul_measure (by norm_num) (by norm_num)).mpr (integrable_dirac (by simp))
      have hi2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1)) :=
        (integrable_smul_measure (by norm_num) (by norm_num)).mpr (integrable_dirac (by simp))
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      norm_num [ENNReal.toReal_div]⟩
  have huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x := fun _ x ↦ by
    refine ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hp0.hasFDerivAt).congr_fderiv ?_
    ext v; simp [gradU, hp0, PiLp.inner_apply, he0_apply]
  have hSmSample : IsSamplewiseSmooth 1 f gradF := ⟨zero_le_one, fun i ξ ↦ ⟨zero_le_one,
    fun x ↦ (((huDeriv i x).add ((hp0.hasFDerivAt (x := x)).const_mul ξ)).congr_fderiv (by
      ext v; simp [gradF, gradU, hp0, PiLp.inner_apply, he0_apply]; ring)),
    fun x y ↦ by
      have hsub : gradF i x ξ - gradF i y ξ = (Real.sin (y 0) - Real.sin (x 0)) • e0 := by
        dsimp [gradF]; module
      have hnorm_xy : |y 0 - x 0| ≤ ‖x - y‖ := by
        rw [abs_sub_comm, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs]
        rfl
      rw [hsub, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, one_mul]
      exact (Real.abs_sin_sub_sin_le (y 0) (x 0)).trans hnorm_xy⟩⟩
  have hMSS : IsMeanSquaredSmooth 1 gradF (fun _ ↦ ν₀) :=
    hSmSample.isMeanSquaredSmooth hgradF_Lp
  have hg_conv : ConvexOn ℝ Set.univ cfg.g := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
            = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    change ‖a • x + b • y‖ ^ 2 - 1 ≤ a * (‖x‖ ^ 2 - 1) + b * (‖y‖ ^ 2 - 1)
    linarith⟩
  have hxInit : cfg.xInit ∈ feasibleSet cfg.g := by simp [cfg, mem_feasibleSet_iff, he0_norm]
  have hNet := isCommunicationNetwork_path3W
  have hSC := isStronglyConvexSurrogate_proxLinearSurrogate f gradF (by norm_num : (0 : ℝ) < 25)
  have hSm := isSmoothSurrogate_proxLinearSurrogate gradF (by norm_num : (0 : ℝ) ≤ 25)
  have hDiff := isSurrogateDiff_proxLinearSurrogate f gradF 25
  have hTan := isTangentMatching_proxLinearSurrogate gradF 25
  have hSurrM := isSurrogateMeasurable_proxLinearSurrogate (μ := 25) hf_meas
  have hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2 := by
    change 432 * rhoW path3W ^ 2 * (1 / 1000) ≤ (1 - rhoW path3W ^ 2) ^ 2
    rw [rhoW_path3W]; norm_num
  have hα_lip : 6 * (1 : ℝ) * cfg.α ≤ 25 := by change 6 * 1 * (1 / 1000 : ℝ) ≤ 25; norm_num
  have hα_netLip : 48 * (1 : ℝ) ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤
      (25 : ℝ) ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2 := by
    change 48 * 1 ^ 2 * rhoW path3W ^ 2 * (1 / 1000) ≤ 25 ^ 2 * (1 - rhoW path3W ^ 2) ^ 2
    rw [rhoW_path3W]; norm_num
  have hμ_thresh : 108 * (1 : ℝ) ^ 2 / 3 * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤
      (25 : ℝ) ^ 2 := by
    change 108 * 1 ^ 2 / 3 * (1 + 8 * rhoW path3W ^ 2 / (1 - rhoW path3W ^ 2) ^ 2) ≤ 25 ^ 2
    rw [rhoW_path3W]; norm_num
  refine ⟨Ω, mΩ, P, hP, fun _ ↦ ν₀, cfg, path3Graph, u, gradU, fun _ ↦ 1, 1, 25, 25,
    hnonconv, hA1, hNet, rhoW_path3W, hOra, hf_meas, hUnb, hVar, hMSS, hSurrM, hDiff, hTan,
    hSC, hSm, hg_conv, convexOn_univ_norm, hxInit, huDeriv, rfl, by norm_num, by norm_num,
    hα_net, hα_lip, hα_netLip, hμ_thresh, fun T hT ↦ ?_⟩
  have hth1 : meanSquaredStationaryGap cfg gradU P T ≤ _ :=
    meanSquaredStationaryGap_le (cfg := cfg) hA1 hOra hf_meas.2 hUnb hVar hMSS hSurrM hDiff hTan
      hSC hSm hg_conv convexOn_univ_norm hxInit hNet huDeriv rfl (by norm_num) (by norm_num)
      hα_net hα_lip hα_netLip (by simpa using hμ_thresh) T hT
  refine ⟨hth1, hth1.trans ?_⟩
  have hobj_le : globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g ≤ 3 := by
    have hopt : -1 ≤ optimalValue u cfg.h cfg.g :=
      le_csInf ⟨globalObjective u cfg.h cfg.xInit, cfg.xInit, hxInit, rfl⟩
        fun _ ⟨y, _, hy⟩ ↦ hy ▸ (by
          have hgs : -1 ≤ globalSmooth u y := by
            rw [globalSmooth_def, Fin.sum_univ_three]
            have h3 : -3 ≤ u 0 y + u 1 y + u 2 y := by linarith [Real.neg_one_le_cos (y 0)]
            change -1 ≤ (3 : ℝ)⁻¹ * (u 0 y + u 1 y + u 2 y); linarith
          exact le_add_of_le_of_nonneg hgs (norm_nonneg y))
    have hinit : globalObjective u cfg.h cfg.xInit ≤ 2 := by
      rw [globalObjective_def, globalSmooth_def, Fin.sum_univ_three]
      have h3 : u 0 e0 + u 1 e0 + u 2 e0 ≤ 3 := by linarith [Real.cos_le_one (e0 0)]
      change (3 : ℝ)⁻¹ * (u 0 e0 + u 1 e0 + u 2 e0) + ‖e0‖ ≤ 2
      rw [he0_norm]; linarith
    linarith
  have hgrad_le : ∑ i : Fin 3, ‖gradU i cfg.xInit‖ ^ 2 ≤ 3 := by
    rw [Fin.sum_univ_three]
    have h1 : ∀ i, ‖gradU i cfg.xInit‖ ^ 2 ≤ 1 := fun i ↦ by
      dsimp [gradU, cfg]; rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one, abs_neg, sq_abs]
      nlinarith [Real.sin_sq_le_one (e0 0)]
    linarith [h1 0, h1 1, h1 2]
  have hsig : sigmaBarSq (fun _ : Fin 3 ↦ (1 : ℝ)) = 3 := by
    change ∑ _ : Fin 3, (1 : ℝ) ^ 2 = 3; norm_num
  have hPs_val : theorem1Constant 3 1 25 25 (rhoW cfg.W) ≤ 4 := by
    change theorem1Constant 3 1 25 25 (rhoW path3W) ≤ 4
    rw [theorem1Constant_def, rhoW_path3W]; norm_num
  have hPs_nn : 0 ≤ theorem1Constant 3 1 25 25 (rhoW cfg.W) := by
    change 0 ≤ theorem1Constant 3 1 25 25 (rhoW path3W)
    rw [theorem1Constant_def, rhoW_path3W]; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrw : rhoW cfg.W = 2 / 3 := rhoW_path3W
  have hαw : cfg.α = 1 / 1000 := rfl
  set Psv := theorem1Constant 3 1 25 25 (rhoW cfg.W)
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rw [hrw, hαw, hsig]
  have ht1 : ((4 * ((1 : ℝ) ^ 2 + 25 ^ 2) + 8 * 1 ^ 2 *
      (1 + 9 / (3 : ℝ) + 72 * (2 / 3) ^ 2 / (3 * (1 - (2 / 3) ^ 2) ^ 2))) / T) *
      (4 / (1 / 1000 * 25)) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) ≤
      2000000 / (T : ℝ) := by
    have hc : 0 ≤ ((4 * ((1 : ℝ) ^ 2 + 25 ^ 2) + 8 * 1 ^ 2 *
        (1 + 9 / (3 : ℝ) + 72 * (2 / 3) ^ 2 / (3 * (1 - (2 / 3) ^ 2) ^ 2))) / T) *
        (4 / (1 / 1000 * 25)) := by positivity
    refine (mul_le_mul_of_nonneg_left hobj_le hc).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT_pos]; norm_num
  have ht2 : 48 * (∑ i : Fin 3, ‖gradU i cfg.xInit‖ ^ 2) / (3 * T * (1 - (2 / 3 : ℝ) ^ 2)) * Psv ≤
      1000 / (T : ℝ) := by
    have h1 := mul_le_mul hgrad_le hPs_val hPs_nn (by norm_num)
    have hsum_nn : 0 ≤ ∑ i : Fin 3, ‖gradU i cfg.xInit‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [show 48 * (∑ i : Fin 3, ‖gradU i cfg.xInit‖ ^ 2) / (3 * (T : ℝ) * (1 - (2 / 3) ^ 2)) * Psv =
      (48 / (3 * (1 - (2 / 3 : ℝ) ^ 2)) * ((∑ i : Fin 3, ‖gradU i cfg.xInit‖ ^ 2) * Psv)) / T by
      field_simp [hT_pos.ne']]
    rw [div_le_div_iff_of_pos_right hT_pos]; linarith
  have ht3 : 48 * (3 : ℝ) / (3 * T * 1 * (1 - (2 / 3) ^ 2)) * Psv +
      12 * 3 / (T * 3 ^ 2 * 1 * (1 / 1000) ^ 2) * Psv +
      24 * (1 / 1000) ^ 2 * 3 / 3 * Psv *
        (4 * (2 / 3) ^ 2 / (T * 1 * (1 - (2 / 3) ^ 2) ^ 2) + 1 / 3) +
      72 * (1 / 1000) ^ 4 * (2 / 3) ^ 2 * 3 / (3 * (1 - (2 / 3) ^ 2)) * Psv +
      192 * (1 / 1000) ^ 6 * (2 / 3) ^ 2 * 3 / (3 * (1 - (2 / 3) ^ 2) ^ 2) * Psv ≤
      20000000 / (T : ℝ) + 1 := by
    have hsplit : 48 * (3 : ℝ) / (3 * T * 1 * (1 - (2 / 3) ^ 2)) * Psv +
        12 * 3 / (T * 3 ^ 2 * 1 * (1 / 1000) ^ 2) * Psv +
        24 * (1 / 1000) ^ 2 * 3 / 3 * Psv *
          (4 * (2 / 3) ^ 2 / (T * 1 * (1 - (2 / 3) ^ 2) ^ 2) + 1 / 3) +
        72 * (1 / 1000) ^ 4 * (2 / 3) ^ 2 * 3 / (3 * (1 - (2 / 3) ^ 2)) * Psv +
        192 * (1 / 1000) ^ 6 * (2 / 3) ^ 2 * 3 / (3 * (1 - (2 / 3) ^ 2) ^ 2) * Psv =
        ((48 * 3 / (3 * (1 - (2 / 3 : ℝ) ^ 2)) + 12 * 3 / (3 ^ 2 * (1 / 1000) ^ 2) +
          24 * (1 / 1000) ^ 2 * 4 * (2 / 3) ^ 2 / (1 - (2 / 3) ^ 2) ^ 2) * Psv) / T +
        (24 * (1 / 1000 : ℝ) ^ 2 / 3 +
          72 * (1 / 1000) ^ 4 * (2 / 3) ^ 2 / (1 - (2 / 3) ^ 2) +
          192 * (1 / 1000) ^ 6 * (2 / 3) ^ 2 / (1 - (2 / 3) ^ 2) ^ 2) * Psv := by
      field_simp [hT_pos.ne']; ring
    rw [hsplit]
    have ha : ((48 * 3 / (3 * (1 - (2 / 3 : ℝ) ^ 2)) + 12 * 3 / (3 ^ 2 * (1 / 1000) ^ 2) +
        24 * (1 / 1000) ^ 2 * 4 * (2 / 3) ^ 2 / (1 - (2 / 3) ^ 2) ^ 2) * Psv) / T ≤
        20000000 / (T : ℝ) := by
      rw [div_le_div_iff_of_pos_right hT_pos]; linarith
    have hb : (24 * (1 / 1000 : ℝ) ^ 2 / 3 +
        72 * (1 / 1000) ^ 4 * (2 / 3) ^ 2 / (1 - (2 / 3) ^ 2) +
        192 * (1 / 1000) ^ 6 * (2 / 3) ^ 2 / (1 - (2 / 3) ^ 2) ^ 2) * Psv ≤ 1 := by linarith
    linarith
  have hsum_T : 2000000 / (T : ℝ) + 1000 / (T : ℝ) + 20000000 / (T : ℝ) ≤ 10 ^ 9 / (T : ℝ) := by
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hT_pos]; norm_num
  linarith

end NonvacuityWitness

end Papers.arxiv_2405_07100
