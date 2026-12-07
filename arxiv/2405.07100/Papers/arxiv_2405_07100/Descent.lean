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

public import Papers.arxiv_2405_07100.Tracking

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Descent Inequality and Average Iterate Progress (`Lemmas 9–10`)

Formalizes trajectory integrability of the composite objective `U(\bar{x}^{k+1})`,
Lemma 9 (`lemU`, global descent inequality, both pointwise and in expectation),
Lemma 10 (`lem:cmu`, average iterate progress bound `Δ^T`), and the consensus error remark
for *Analysis of Decentralized Stochastic Successive Convex Approximation for composite non-convex
problems* (`arXiv:2405.07100v2`).

## Main declarations

* `integrable_globalObjective_networkAvg`: integrability of `U(\bar{x}^{k+1})` along the
  trajectory.
* `global_descent_step_pointwise`, `global_descent_le`: Lemma 9 (`lemU`) one-step pointwise and
  telescoped expectation descent inequalities.
* `mu_sq_thresh_of_linear_bound`, `avgIterateProgress_le`: Lemma 10 (`lem:cmu`) upper bound on
  the average iterate progress `Δ^T`.
* `avg_consensusError_sq_le`, `avg_consensusError_sq_bound`: averaged consensus error bounds
  combining `sum_thetaSeq_sq_le` and `avgIterateProgress_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_07100

section TrajectoryIntegrability

private lemma measurable_networkAvg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {X : Ω → NetworkSpace n d} (hX : Measurable X) : Measurable fun ω ↦ networkAvg (X ω) :=
  (Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_eval_piLp_local hX i).const_smul
    (n : ℝ)⁻¹

private lemma integrable_of_hasLipschitzGrad {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hLip : TauCeti.HasLipschitzGrad L f g) {X : Ω → E} (hX_meas : Measurable X)
    (hX_Lp : MemLp X 2 P) :
    Integrable (fun ω ↦ f (X ω)) P := by
  have hint_bd : Integrable (fun ω ↦ |f 0| + ‖g 0‖ * ‖X ω‖ + 3 * L / 2 * ‖X ω‖ ^ 2) P :=
    ((integrable_const |f 0|).add ((hX_Lp.norm.integrable one_le_two).const_mul ‖g 0‖)).add
      (hX_Lp.norm.integrable_sq.const_mul (3 * L / 2))
  refine hint_bd.mono' (hLip.continuous.measurable.comp hX_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hup := hLip.apply_le_add_inner_add_div_norm_sq 0 (X ω)
  have hlo := hLip.apply_le_add_inner_add_div_norm_sq (X ω) 0
  rw [sub_zero] at hup; rw [zero_sub, norm_neg, inner_neg_right] at hlo
  have hcs0 : ⟪g 0, X ω⟫_ℝ ≤ ‖g 0‖ * ‖X ω‖ := real_inner_le_norm _ _
  have hcsX : -⟪g (X ω), X ω⟫_ℝ ≤ ‖g (X ω)‖ * ‖X ω‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hgy : ‖g (X ω)‖ ≤ L * ‖X ω‖ + ‖g 0‖ :=
    (norm_add_le (g (X ω) - g 0) (g 0)).trans' (by abel_nf; rfl) |>.trans
      (add_le_add (by simpa [sub_zero] using hLip.lipschitz (X ω) 0) le_rfl)
  have hprod : ‖g (X ω)‖ * ‖X ω‖ ≤ L * ‖X ω‖ ^ 2 + ‖g 0‖ * ‖X ω‖ := by
    nlinarith [norm_nonneg (X ω)]
  have hLsq : 0 ≤ L * ‖X ω‖ ^ 2 := mul_nonneg hLip.nonneg (sq_nonneg _)
  have habs : |f (X ω) - f 0| ≤ ‖g 0‖ * ‖X ω‖ + 3 * L / 2 * ‖X ω‖ ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [Real.norm_eq_abs]
  calc |f (X ω)| = |(f (X ω) - f 0) + f 0| := by ring_nf
    _ ≤ |f (X ω) - f 0| + |f 0| := abs_add_le _ _
    _ ≤ |f 0| + ‖g 0‖ * ‖X ω‖ + 3 * L / 2 * ‖X ω‖ ^ 2 := by linarith

private lemma h_networkAvg_le_avg_h {n d : ℕ} [NeZero n] {h : StateSpace d → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (x : NetworkSpace n d) :
    h (networkAvg x) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [networkAvg_def, Finset.smul_sum]
  simpa only [smul_eq_mul, Finset.mul_sum] using hh.map_sum_le (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hn]) (p := fun i ↦ x i) (fun _ _ ↦ Set.mem_univ _)

private lemma integrable_globalSmooth_networkAvg {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hW : cfg.W ∈ doublyStochastic ℝ (Fin n))
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) (k : ℕ) :
    Integrable (fun ω ↦ globalSmooth u (networkAvg (xIter cfg k ω))) P := by
  have := hOra.isProbabilityMeasure_marginal
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  exact integrable_of_hasLipschitzGrad
    (hasLipschitzGrad_globalSmooth (hMSS.hasLipschitzGrad_gradU hUnb huDeriv))
    (measurable_networkAvg ((hmeas k).1.mono (ℋ.le k) le_rfl)) (memLp_networkAvg (hLp k).1)

/-- Integrability of the composite global objective `U(\bar{x}^{k+1})` at every iteration `k`. -/
theorem integrable_globalObjective_networkAvg {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hW : cfg.W ∈ doublyStochastic ℝ (Fin n))
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) (k : ℕ) :
    Integrable (fun ω ↦ globalObjective u cfg.h (networkAvg (xIter cfg k ω))) P := by
  have hs := integrable_globalSmooth_networkAvg hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC
    hg hh hxInit hW hα0 hα1 huDeriv k
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  have hxb_m : Measurable fun ω ↦ networkAvg (xIter cfg k ω) :=
    measurable_networkAvg ((hmeas k).1.mono (ℋ.le k) le_rfl)
  obtain ⟨C, _, hlin⟩ := continuous_linear_minorant_of_convexOn hh cfg.xInit
  let lo : Ω → ℝ := fun ω ↦ cfg.h cfg.xInit - C * (1 + ‖networkAvg (xIter cfg k ω) - cfg.xInit‖)
  have hlo_int : Integrable lo P := (integrable_const _).sub (((integrable_const 1).add
    (((memLp_networkAvg (hLp k).1).sub (memLp_const cfg.xInit)).norm.integrable
      one_le_two)).const_mul C)
  have hhi_int : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg k ω i)) P :=
    (integrable_finset_sum_local Finset.univ (fun i ω ↦ cfg.h (xIter cfg k ω i))
      fun i _ ↦ (hLp k).2.2.2.2.1 i).const_mul (n : ℝ)⁻¹
  have hdiff_int : Integrable (fun ω ↦ cfg.h (networkAvg (xIter cfg k ω)) - lo ω) P := by
    refine (hhi_int.sub hlo_int).mono'
      (((continuous_of_convexOn_univ hh).measurable.comp hxb_m).sub (measurable_const.sub
        ((measurable_const.add (hxb_m.sub measurable_const).norm).const_mul
          C))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 : lo ω ≤ cfg.h (networkAvg (xIter cfg k ω)) := by
      have := hlin (networkAvg (xIter cfg k ω)); dsimp only [lo]; linarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    exact sub_le_sub_right (h_networkAvg_le_avg_h hh (xIter cfg k ω)) _
  have hh_int : Integrable (fun ω ↦ cfg.h (networkAvg (xIter cfg k ω))) P :=
    (show (fun ω ↦ (cfg.h (networkAvg (xIter cfg k ω)) - lo ω) + lo ω) =
      fun ω ↦ cfg.h (networkAvg (xIter cfg k ω)) from funext fun _ ↦ sub_add_cancel _ _) ▸
      hdiff_int.add hlo_int
  exact hs.add hh_int

end TrajectoryIntegrability

section GlobalDescent

private lemma inner_grad_add_subgrad_le_of_strongConvexOn {d : ℕ} {ψ : StateSpace d → ℝ}
    {μ : ℝ} {x y g₀ w : StateSpace d} (hSC : StrongConvexOn Set.univ μ ψ)
    (hg0 : HasFDerivAt ψ (innerSL ℝ g₀) x) (hw : HasFDerivAt ψ (innerSL ℝ (-w)) y) :
    ⟪g₀ + w, y - x⟫_ℝ ≤ -μ * ‖y - x‖ ^ 2 := by
  have h1 : ψ x + ⟪g₀, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ ψ y :=
    hSC.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y) hg0.hasFDerivWithinAt
  have h2 : ψ y + ⟪-w, x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ ψ x :=
    hSC.add_add_le_of_hasFDerivWithinAt (mem_univ y) (mem_univ x) hw.hasFDerivWithinAt
  rw [show ⟪-w, x - y⟫_ℝ = ⟪w, y - x⟫_ℝ by
      rw [show x - y = -(y - x) by abel, inner_neg_left, inner_neg_right, neg_neg],
    norm_sub_rev] at h2
  rw [inner_add_left]; linarith

private lemma variational_monotonicity {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (k : ℕ) (ω : Ω) (i : Fin n) :
    ⟪yIter cfg k ω i + wHatIter cfg k ω i, xHatIter cfg k ω i - xIter cfg k ω i⟫_ℝ ≤
      -μ * ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2 := by
  cases k with
  | zero =>
    let ψ : StateSpace d → ℝ := fun z ↦
      initBatchSurrogate cfg.fHat i z cfg.xInit (fun r ↦ cfg.ξInit i r ω)
    have hg0 : HasFDerivAt ψ (innerSL ℝ (yIter cfg 0 ω i)) (xIter cfg 0 ω i) := by
      have hd := hasFDerivAt_initBatchSurrogate hDiff i cfg.xInit (fun r ↦ cfg.ξInit i r ω)
        cfg.xInit
      have heq : initBatchSurrogateGrad cfg.gradFHat i cfg.xInit cfg.xInit
          (fun r ↦ cfg.ξInit i r ω) = yIter cfg 0 ω i := by
        rw [initBatchSurrogateGrad_self hTan]; simp
      simpa [ψ, xIter_zero, consensusLift_apply, heq] using hd
    have hw : HasFDerivAt ψ (innerSL ℝ (-wHatIter cfg 0 ω i)) (xHatIter cfg 0 ω i) := by
      have hd := hasFDerivAt_initBatchSurrogate hDiff i cfg.xInit (fun r ↦ cfg.ξInit i r ω)
        (xHatIter cfg 0 ω i)
      have hEq := wHatIter_add_yIter_eq hTan 0 ω i
      have hy0 : initBatchSurrogateGrad cfg.gradFHat i cfg.xInit cfg.xInit
          (fun r ↦ cfg.ξInit i r ω) = yIter cfg 0 ω i := by
        rw [initBatchSurrogateGrad_self hTan]; simp
      dsimp only at hEq; rw [hy0] at hEq
      have heq : initBatchSurrogateGrad cfg.gradFHat i (xHatIter cfg 0 ω i) cfg.xInit
          (fun r ↦ cfg.ξInit i r ω) = -wHatIter cfg 0 ω i := by
        calc initBatchSurrogateGrad cfg.gradFHat i (xHatIter cfg 0 ω i) cfg.xInit
              (fun r ↦ cfg.ξInit i r ω)
            = yIter cfg 0 ω i - -(initBatchSurrogateGrad cfg.gradFHat i (xHatIter cfg 0 ω i)
                cfg.xInit (fun r ↦ cfg.ξInit i r ω) - yIter cfg 0 ω i) := by abel
          _ = yIter cfg 0 ω i - (wHatIter cfg 0 ω i + yIter cfg 0 ω i) := by rw [← hEq]
          _ = -wHatIter cfg 0 ω i := by abel
      rwa [heq] at hd
    exact inner_grad_add_subgrad_le_of_strongConvexOn
      (strongConvexOn_initBatchSurrogate hSC i cfg.xInit (fun r ↦ cfg.ξInit i r ω)) hg0 hw
  | succ m =>
    let xP := xIter cfg m ω i; let xC := xIter cfg (m + 1) ω i
    let zP := zIter cfg m ω i; let zC := zIter cfg (m + 1) ω i
    let yC := yIter cfg (m + 1) ω i; let ξ := cfg.ξStep m i ω
    let ψ : StateSpace d → ℝ := fun z ↦
      surrogateTilde cfg.gradF cfg.fHat cfg.β i z xC xP zP ξ + ⟪yC - zC, z - xC⟫_ℝ
    have hlin_conv : ConvexOn ℝ Set.univ fun z : StateSpace d ↦ ⟪yC - zC, z - xC⟫_ℝ := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
      have hsub : (a • z₁ + b • z₂) - xC = a • (z₁ - xC) + b • (z₂ - xC) := by
        calc (a • z₁ + b • z₂) - xC = (a • z₁ + b • z₂) - (a + b) • xC := by rw [hab]; module
          _ = a • (z₁ - xC) + b • (z₂ - xC) := by module
      dsimp only; rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]; rfl
    have hlin_deriv : ∀ z, HasFDerivAt (fun w : StateSpace d ↦ ⟪yC - zC, w - xC⟫_ℝ)
        (innerSL ℝ (yC - zC)) z := fun z ↦ by
      have h1 : HasFDerivAt (fun w : StateSpace d ↦ ⟪yC - zC, w⟫_ℝ - ⟪yC - zC, xC⟫_ℝ)
          (innerSL ℝ (yC - zC)) z := ((innerSL ℝ (yC - zC)).hasFDerivAt).sub_const _
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [inner_sub_right])
    have hg0 : HasFDerivAt ψ (innerSL ℝ yC) xC :=
      ((hasFDerivAt_surrogateTilde (gradF := cfg.gradF) hDiff cfg.β i xC xP zP ξ xC).add
        (hlin_deriv xC)).congr_fderiv (by
          ext v; simp [surrogateTildeGrad_self hTan, zC, xC, xP, zP, ξ])
    have hw : HasFDerivAt ψ (innerSL ℝ (-wHatIter cfg (m + 1) ω i))
        (xHatIter cfg (m + 1) ω i) := by
      refine ((hasFDerivAt_surrogateTilde (gradF := cfg.gradF) hDiff cfg.β i xC xP zP ξ
        (xHatIter cfg (m + 1) ω i)).add (hlin_deriv (xHatIter cfg (m + 1) ω i))).congr_fderiv ?_
      ext v
      simp only [add_apply, innerSL_apply_apply]
      rw [← inner_add_left,
        show surrogateTildeGrad cfg.gradF cfg.gradFHat cfg.β i (xHatIter cfg (m + 1) ω i)
          xC xP zP ξ + (yC - zC) = -wHatIter cfg (m + 1) ω i from (neg_neg _).symm]
    exact inner_grad_add_subgrad_le_of_strongConvexOn (strongConvexOn_add_convexOn
      (strongConvexOn_surrogateTilde cfg.gradF hSC cfg.β i xC xP zP ξ) hlin_conv) hg0 hw

private lemma avg_h_step_descent_le {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n] [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)} {μ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (k : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg k ω i) ≤
      -(cfg.α * μ / n) * ‖deltaVec cfg k ω‖ ^ 2 -
        cfg.α / n * ⟪yIter cfg k ω, deltaVec cfg k ω⟫_ℝ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hW := hNet.doublyStochastic
  have hh_next_sum : ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) ≤
      ∑ j : Fin n, ((1 - cfg.α) * cfg.h (xIter cfg k ω j) +
        cfg.α * cfg.h (xHatIter cfg k ω j)) := by
    have hpt : ∀ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) ≤ ∑ j : Fin n, cfg.W i j *
        ((1 - cfg.α) * cfg.h (xIter cfg k ω j) + cfg.α * cfg.h (xHatIter cfg k ω j)) := fun i ↦ by
      rw [xIter_succ, Matrix.kronIdMap_apply]
      refine (hh.map_sum_le (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
        (sum_row_of_mem_doublyStochastic hW i)
        (p := fun j ↦ (xIter cfg k ω + cfg.α • (xHatIter cfg k ω - xIter cfg k ω)) j)
        fun _ _ ↦ mem_univ _).trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
          (nonneg_of_mem_doublyStochastic hW))
      rw [show (xIter cfg k ω + cfg.α • (xHatIter cfg k ω - xIter cfg k ω)) j =
        (1 - cfg.α) • xIter cfg k ω j + cfg.α • xHatIter cfg k ω j by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module]
      exact hh.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 cfg.α)
    calc ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i)
        ≤ ∑ i : Fin n, ∑ j : Fin n, cfg.W i j * ((1 - cfg.α) * cfg.h (xIter cfg k ω j) +
            cfg.α * cfg.h (xHatIter cfg k ω j)) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = ∑ j : Fin n, ((1 - cfg.α) * cfg.h (xIter cfg k ω j) +
            cfg.α * cfg.h (xHatIter cfg k ω j)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]
  have hsubg : ∀ i : Fin n, cfg.h (xHatIter cfg k ω i) - cfg.h (xIter cfg k ω i) ≤
      ⟪wHatIter cfg k ω i, xHatIter cfg k ω i - xIter cfg k ω i⟫_ℝ := fun i ↦ by
    have hmem := (mem_subdifferential_regIndicator_iff
      (xHatIter_mem_feasibleSet hDiff hSC hg hh hxInit k ω i)).mp
      (wHatIter_mem_subdifferential hDiff hSC hg hh hxInit k ω i)
      (xIter cfg k ω i) (xIter_mem_feasibleSet hDiff hSC hg hh hxInit hW hα0 hα1 k ω i)
    rw [show xIter cfg k ω i - xHatIter cfg k ω i = -(xHatIter cfg k ω i - xIter cfg k ω i) by
      abel, inner_neg_right] at hmem; linarith
  have hsum_comb : cfg.α * ∑ i : Fin n, (cfg.h (xHatIter cfg k ω i) - cfg.h (xIter cfg k ω i)) +
      cfg.α * ⟪yIter cfg k ω, deltaVec cfg k ω⟫_ℝ ≤ -(cfg.α * μ) * ‖deltaVec cfg k ω‖ ^ 2 := by
    have h1 : ∀ i : Fin n, cfg.α * (cfg.h (xHatIter cfg k ω i) - cfg.h (xIter cfg k ω i)) +
        cfg.α * ⟪yIter cfg k ω i, xHatIter cfg k ω i - xIter cfg k ω i⟫_ℝ ≤
        -(cfg.α * μ) * ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2 := fun i ↦ by
      have hm := variational_monotonicity hDiff hTan hSC k ω i
      rw [inner_add_left] at hm; nlinarith [hsubg i]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [show ∑ i : Fin n, ⟪yIter cfg k ω i, xHatIter cfg k ω i - xIter cfg k ω i⟫_ℝ =
        ⟪yIter cfg k ω, deltaVec cfg k ω⟫_ℝ from by rw [PiLp.inner_apply]; rfl,
      show ∑ i : Fin n, ‖xHatIter cfg k ω i - xIter cfg k ω i‖ ^ 2 =
        ‖deltaVec cfg k ω‖ ^ 2 from by rw [PiLp.norm_sq_eq_of_L2]; rfl] at hsum
    exact hsum
  have hid_h : ∑ j : Fin n, ((1 - cfg.α) * cfg.h (xIter cfg k ω j) +
        cfg.h (xHatIter cfg k ω j) * cfg.α) - ∑ i : Fin n, cfg.h (xIter cfg k ω i) =
      cfg.α * ∑ i : Fin n, (cfg.h (xHatIter cfg k ω i) - cfg.h (xIter cfg k ω i)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  have hstep_sum : ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) -
      ∑ i : Fin n, cfg.h (xIter cfg k ω i) ≤
      -(cfg.α * μ) * ‖deltaVec cfg k ω‖ ^ 2 - cfg.α * ⟪yIter cfg k ω, deltaVec cfg k ω⟫_ℝ := by
    have hh' : ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) ≤
        ∑ j : Fin n, ((1 - cfg.α) * cfg.h (xIter cfg k ω j) +
          cfg.h (xHatIter cfg k ω j) * cfg.α) := by
      simpa only [mul_comm cfg.α] using hh_next_sum
    linarith
  exact ((mul_le_mul_of_nonneg_left hstep_sum (inv_nonneg.mpr hn.le)).trans_eq'
    (by ring)).trans_eq (by ring)

private lemma inner_peter_paul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {γ : ℝ} (hγ : 0 < γ) :
    ⟪a, b⟫_ℝ ≤ γ / 2 * ‖a‖ ^ 2 + 1 / (2 * γ) * ‖b‖ ^ 2 := by
  have hcs : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (Real.sqrt γ * ‖a‖ - (Real.sqrt γ)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
  have hr : Real.sqrt γ * ‖a‖ * ((Real.sqrt γ)⁻¹ * ‖b‖) = ‖a‖ * ‖b‖ := by
    calc Real.sqrt γ * ‖a‖ * ((Real.sqrt γ)⁻¹ * ‖b‖)
        = (Real.sqrt γ * (Real.sqrt γ)⁻¹) * (‖a‖ * ‖b‖) := by ring
      _ = ‖a‖ * ‖b‖ := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hγ), one_mul]
  have hinv : ((Real.sqrt γ)⁻¹) ^ 2 = γ⁻¹ := by rw [inv_pow, Real.sq_sqrt hγ.le]
  nlinarith [Real.sq_sqrt hγ.le, show γ⁻¹ / 2 = 1 / (2 * γ) by ring]

private lemma norm_consensusLift_grad_sub_y_sq_le {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)} {L : ℝ}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i)) (k : ℕ) (ω : Ω) :
    ‖consensusLift (n := n) (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))) -
        yIter cfg k ω‖ ^ 2 ≤
      3 * L ^ 2 * thetaSeq cfg k ω ^ 2 +
      3 * n * ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 +
      3 * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 := by
  let xk := xIter cfg k ω; let yk := yIter cfg k ω
  let t1 := consensusLift (n := n) (globalSmoothGrad gradU (networkAvg xk)) -
    consensusLift (n := n) (networkAvg (stackedGrad gradU xk))
  let t2 := consensusLift (n := n) (networkAvg (stackedGrad gradU xk)) -
    consensusLift (n := n) (networkAvg yk)
  let t3 := consensusLift (n := n) (networkAvg yk) - yk
  have hn3 := norm_sq_add3_le t1 t2 t3
  have ht1 : ‖t1‖ ^ 2 ≤ L ^ 2 * thetaSeq cfg k ω ^ 2 := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    dsimp only [t1]; rw [← consensusLift_sub, norm_sq_consensusLift]
    exact (mul_le_mul_of_nonneg_left (basic_decentralized_result_2 hLip xk)
      (Nat.cast_nonneg n)).trans_eq (by
        change (n : ℝ) * (L ^ 2 / n * thetaSeq cfg k ω ^ 2) = L ^ 2 * thetaSeq cfg k ω ^ 2
        field_simp [hn])
  have ht2 : ‖t2‖ ^ 2 = (n : ℝ) * ‖networkAvg (zIter cfg k ω) -
      networkAvg (stackedGrad gradU xk)‖ ^ 2 := by
    dsimp only [t2]; rw [← consensusLift_sub, norm_sq_consensusLift,
      basic_decentralized_result_3 cfg hNet.doublyStochastic k ω, norm_sub_rev]
  have ht3 : ‖t3‖ ^ 2 = ‖yk - consensusLift (networkAvg yk)‖ ^ 2 := by
    dsimp only [t3]; rw [norm_sub_rev]
  rw [show consensusLift (n := n) (globalSmoothGrad gradU (networkAvg xk)) - yk = t1 + t2 + t3 by
    dsimp only [t1, t2, t3]; abel]
  linarith

/-- Pointwise one-step descent inequality (`lemU`) on `u(\bar{x}^t) + (1/n) ∑ h(x_i^t)`. -/
theorem global_descent_step_pointwise {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n] [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d} {L μ γ₁ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i))
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hg : ConvexOn ℝ Set.univ cfg.g)
    (hh : ConvexOn ℝ Set.univ cfg.h) (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1) (hγ : 0 < γ₁) (k : ℕ) (ω : Ω) :
    globalSmooth u (networkAvg (xIter cfg (k + 1) ω)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) -
      (globalSmooth u (networkAvg (xIter cfg k ω)) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg k ω i)) ≤
      3 * L ^ 2 * cfg.α * γ₁ / (2 * n) * thetaSeq cfg k ω ^ 2 +
      3 * cfg.α * γ₁ / 2 *
        ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 +
      cfg.α / n * (-μ + 1 / (2 * γ₁) + cfg.α * L / 2) * ‖deltaVec cfg k ω‖ ^ 2 +
      3 * cfg.α * γ₁ / (2 * n) *
        ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 ≤ L := (hLip 0).nonneg
  have havg_step : networkAvg (xIter cfg (k + 1) ω) - networkAvg (xIter cfg k ω) =
      cfg.α • networkAvg (deltaVec cfg k ω) := by
    rw [xIter_succ, networkAvg_kronIdMap_of_doublyStochastic hNet.doublyStochastic,
      networkAvg_add, networkAvg_smul, add_sub_cancel_left]; rfl
  have hdesc := (hasLipschitzGrad_globalSmooth hLip).apply_le_add_inner_add_div_norm_sq
    (networkAvg (xIter cfg k ω)) (networkAvg (xIter cfg (k + 1) ω))
  have hinner_lift : ⟪globalSmoothGrad gradU (networkAvg (xIter cfg k ω)),
      networkAvg (xIter cfg (k + 1) ω) - networkAvg (xIter cfg k ω)⟫_ℝ =
      cfg.α / n * ⟪consensusLift (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))),
        deltaVec cfg k ω⟫_ℝ := by
    have hsum : ∑ i : Fin n,
        ⟪globalSmoothGrad gradU (networkAvg (xIter cfg k ω)), deltaVec cfg k ω i⟫_ℝ =
        ⟪consensusLift (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))),
          deltaVec cfg k ω⟫_ℝ := by rw [PiLp.inner_apply]; rfl
    rw [havg_step, real_inner_smul_right, networkAvg_def (deltaVec cfg k ω),
      real_inner_smul_right, inner_sum, hsum]; ring
  have hnorm_avg_sq : L / 2 * ‖networkAvg (xIter cfg (k + 1) ω) -
      networkAvg (xIter cfg k ω)‖ ^ 2 ≤ cfg.α / n * (cfg.α * L / 2) * ‖deltaVec cfg k ω‖ ^ 2 := by
    rw [havg_step, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
    calc L / 2 * (cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2)
        = L / 2 * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 := by ring
      _ ≤ L / 2 * cfg.α ^ 2 * ((n : ℝ)⁻¹ * ‖deltaVec cfg k ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sq_networkAvg_le (deltaVec cfg k ω)) (by positivity)
      _ = cfg.α / n * (cfg.α * L / 2) * ‖deltaVec cfg k ω‖ ^ 2 := by ring
  have hh_step := avg_h_step_descent_le hNet hDiff hTan hSC hg hh hxInit hα0.le hα1 k ω
  let dGrad := consensusLift (n := n) (globalSmoothGrad gradU (networkAvg (xIter cfg k ω))) -
    yIter cfg k ω
  have hpp_mul : cfg.α / n * ⟪dGrad, deltaVec cfg k ω⟫_ℝ ≤
      cfg.α / n * (γ₁ / 2) * ‖dGrad‖ ^ 2 + cfg.α / n * (1 / (2 * γ₁)) * ‖deltaVec cfg k ω‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (inner_peter_paul_le dGrad (deltaVec cfg k ω) hγ)
      (by positivity : 0 ≤ cfg.α / n)).trans_eq (by ring)
  have h3_mul := mul_le_mul_of_nonneg_left (norm_consensusLift_grad_sub_y_sq_le hNet hLip k ω)
    (by positivity : 0 ≤ cfg.α / n * (γ₁ / 2))
  have hcomb : globalSmooth u (networkAvg (xIter cfg (k + 1) ω)) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg (k + 1) ω i) -
      (globalSmooth u (networkAvg (xIter cfg k ω)) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg k ω i)) ≤
      cfg.α / n * (γ₁ / 2) * ‖dGrad‖ ^ 2 +
      cfg.α / n * (-μ + 1 / (2 * γ₁) + cfg.α * L / 2) * ‖deltaVec cfg k ω‖ ^ 2 := by
    rw [hinner_lift] at hdesc
    have h1 : cfg.α / n * ⟪consensusLift (n := n) (globalSmoothGrad gradU
        (networkAvg (xIter cfg k ω))), deltaVec cfg k ω⟫_ℝ -
        cfg.α / n * ⟪yIter cfg k ω, deltaVec cfg k ω⟫_ℝ =
        cfg.α / n * ⟪dGrad, deltaVec cfg k ω⟫_ℝ := by
      dsimp only [dGrad]; rw [← mul_sub, inner_sub_left]
    linarith [show cfg.α / n * (-μ + 1 / (2 * γ₁) + cfg.α * L / 2) * ‖deltaVec cfg k ω‖ ^ 2 =
      -(cfg.α * μ / n) * ‖deltaVec cfg k ω‖ ^ 2 +
      cfg.α / n * (1 / (2 * γ₁)) * ‖deltaVec cfg k ω‖ ^ 2 +
      cfg.α / n * (cfg.α * L / 2) * ‖deltaVec cfg k ω‖ ^ 2 by ring]
  have hnorm_eq : cfg.α / n * (γ₁ / 2) *
      (3 * L ^ 2 * thetaSeq cfg k ω ^ 2 +
        3 * n *
          ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 +
        3 * ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2) =
      3 * L ^ 2 * cfg.α * γ₁ / (2 * n) * thetaSeq cfg k ω ^ 2 +
      3 * cfg.α * γ₁ / 2 *
        ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 +
      3 * cfg.α * γ₁ / (2 * n) *
        ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 := by
    field_simp [hn.ne']
  change _ ≤ _ at h3_mul
  linarith

/-- Global descent inequality (`lemU`) in expectation after telescoping over `T` steps. -/
theorem global_descent_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d} {L μ γ₁ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hα0 : 0 < cfg.α) (hα1 : cfg.α ≤ 1) (hγ : 0 < γ₁) (T : ℕ) :
    (∫ ω, globalObjective u cfg.h (networkAvg (xIter cfg T ω)) ∂P) -
        globalObjective u cfg.h cfg.xInit ≤
      3 * L ^ 2 * cfg.α * γ₁ / (2 * n) * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
      3 * cfg.α * γ₁ / 2 * ∑ k ∈ Finset.range T, phiSeq cfg gradU P k +
      cfg.α / n * (-μ + 1 / (2 * γ₁) + cfg.α * L / 2) *
        ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      3 * cfg.α * γ₁ / (2 * n) * ∑ k ∈ Finset.range T, epsilonSeq cfg P k := by
  have := hOra.isProbabilityMeasure_marginal
  have hLip := hMSS.hasLipschitzGrad_gradU hUnb huDeriv
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0.le hα1
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  let V : ℕ → Ω → ℝ := fun k ω ↦
    globalSmooth u (networkAvg (xIter cfg k ω)) + (n : ℝ)⁻¹ * ∑ i : Fin n, cfg.h (xIter cfg k ω i)
  have hV_int : ∀ k, Integrable (V k) P := fun k ↦
    (integrable_globalSmooth_networkAvg hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC hg hh
      hxInit hNet.doublyStochastic hα0.le hα1 huDeriv k).add
      ((integrable_finset_sum_local Finset.univ (fun i ω ↦ cfg.h (xIter cfg k ω i))
        fun i _ ↦ (hLp k).2.2.2.2.1 i).const_mul (n : ℝ)⁻¹)
  have hTh_int : ∀ k, Integrable (fun ω ↦ thetaSeq cfg k ω ^ 2) P := fun k ↦
    ((hLp k).1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).1))).norm.integrable_sq
  have hPh_int : ∀ k, Integrable (fun ω ↦
      ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2) P :=
    fun k ↦ ((memLp_networkAvg (hLp k).2.1).sub (memLp_networkAvg
      (memLp_stackedGrad hGradMeas hUnb hMSS hOra ((hmeas k).1.mono (ℋ.le k) le_rfl)
        (hLp k).1))).norm.integrable_sq
  have hDl_int : ∀ k, Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P := fun k ↦
    ((hLp k).2.2.2.1.sub (hLp k).1).norm.integrable_sq
  have hEp_int : ∀ k, Integrable (fun ω ↦
      ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2) P := fun k ↦
    ((hLp k).2.2.1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).2.2.1))).norm.integrable_sq
  let cTh := 3 * L ^ 2 * cfg.α * γ₁ / (2 * n)
  let cPh := 3 * cfg.α * γ₁ / 2
  let cDl := cfg.α / n * (-μ + 1 / (2 * γ₁) + cfg.α * L / 2)
  let cEp := 3 * cfg.α * γ₁ / (2 * n)
  have hstep_int : ∀ k, (∫ ω, V (k + 1) ω ∂P) - (∫ ω, V k ω ∂P) ≤
      cTh * (∫ ω, thetaSeq cfg k ω ^ 2 ∂P) + cPh * phiSeq cfg gradU P k +
      cDl * (∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) + cEp * epsilonSeq cfg P k := fun k ↦ by
    have hm := integral_mono ((hV_int (k + 1)).sub (hV_int k))
      ((((hTh_int k).const_mul cTh).add ((hPh_int k).const_mul cPh)).add
        ((hDl_int k).const_mul cDl) |>.add ((hEp_int k).const_mul cEp))
      (global_descent_step_pointwise hNet hLip hDiff hTan hSC hg hh hxInit hα0 hα1 hγ k)
    have ha1 := integral_add (((hTh_int k).const_mul cTh).add ((hPh_int k).const_mul cPh) |>.add
      ((hDl_int k).const_mul cDl)) ((hEp_int k).const_mul cEp)
    have ha2 := integral_add (((hTh_int k).const_mul cTh).add ((hPh_int k).const_mul cPh))
      ((hDl_int k).const_mul cDl)
    have ha3 := integral_add ((hTh_int k).const_mul cTh) ((hPh_int k).const_mul cPh)
    simp only [Pi.sub_apply, Pi.add_apply] at hm ha1 ha2 ha3
    rw [integral_sub (hV_int (k + 1)) (hV_int k), ha1, ha2, ha3, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
    exact hm
  have hsum_le : (∫ ω, V T ω ∂P) - (∫ ω, V 0 ω ∂P) ≤
      cTh * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P +
      cPh * ∑ k ∈ Finset.range T, phiSeq cfg gradU P k +
      cDl * ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P +
      cEp * ∑ k ∈ Finset.range T, epsilonSeq cfg P k := by
    rw [← Finset.sum_range_sub (fun k ↦ ∫ ω, V k ω ∂P) T]
    refine (Finset.sum_le_sum fun k _ ↦ hstep_int k).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hV0 : ∫ ω, V 0 ω ∂P = globalObjective u cfg.h cfg.xInit := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hpt : (fun ω ↦ V 0 ω) = fun _ ↦ globalObjective u cfg.h cfg.xInit := funext fun ω ↦ by
      dsimp only [V]; rw [xIter_zero, networkAvg_consensusLift]
      simp [globalObjective_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn]
    rw [hpt, integral_const]; simp
  have hUT : ∫ ω, globalObjective u cfg.h (networkAvg (xIter cfg T ω)) ∂P ≤ ∫ ω, V T ω ∂P :=
    integral_mono (integrable_globalObjective_networkAvg hOra hGradMeas hUnb hMSS hSurrMeas hDiff
      hTan hSC hg hh hxInit hNet.doublyStochastic hα0.le hα1 huDeriv T) (hV_int T) fun ω ↦
      add_le_add le_rfl (h_networkAvg_le_avg_h hh (xIter cfg T ω))
  dsimp only [cTh, cPh, cDl, cEp] at hsum_le
  linarith

end GlobalDescent

section Lemma10AndConsensus

/-- Quadratic threshold adapter (`lem:cmu`): the linear spectral threshold on `μ` implies
`108 * L ^ 2 / n * (1 + 8 * r / (1 - r) ^ 2) ≤ μ ^ 2` and `0 ≤ μ`. -/
theorem mu_sq_thresh_of_linear_bound {n : ℕ} {L r μ : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlin : (6 * Real.sqrt 3 * L / Real.sqrt n) * (1 + 8 * r / (1 - r)) ≤ μ) :
    108 * L ^ 2 / n * (1 + 8 * r / (1 - r) ^ 2) ≤ μ ^ 2 ∧ 0 ≤ μ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hA_nn : 0 ≤ (6 * Real.sqrt 3 * L / Real.sqrt n) * (1 + 8 * r / (1 - r)) := by positivity
  refine ⟨?_, hA_nn.trans hlin⟩
  have hsq : ((6 * Real.sqrt 3 * L / Real.sqrt n) * (1 + 8 * r / (1 - r))) ^ 2 ≤ μ ^ 2 :=
    pow_le_pow_left₀ hA_nn hlin 2
  have hquad : 1 + 8 * r / (1 - r) ^ 2 ≤ (1 + 8 * r / (1 - r)) ^ 2 := by
    have hnum : 8 * r ≤ 16 * r * (1 - r) + 64 * r ^ 2 := by nlinarith
    have h8 := (div_le_div_of_nonneg_right hnum (sq_nonneg (1 - r))).trans_eq
      (show (16 * r * (1 - r) + 64 * r ^ 2) / (1 - r) ^ 2 =
        16 * r / (1 - r) + 64 * r ^ 2 / (1 - r) ^ 2 by field_simp [h1r.ne'])
    have hsq_exp : (1 + 8 * r / (1 - r)) ^ 2 =
        1 + 16 * r / (1 - r) + 64 * r ^ 2 / (1 - r) ^ 2 := by field_simp [h1r.ne']; ring
    linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [sq_nonneg μ]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hcoef : (6 * Real.sqrt 3 * L / Real.sqrt n) ^ 2 = 108 * L ^ 2 / n := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le]; ring
    have hmul : 108 * L ^ 2 / n * (1 + 8 * r / (1 - r) ^ 2) ≤
        ((6 * Real.sqrt 3 * L / Real.sqrt n) * (1 + 8 * r / (1 - r))) ^ 2 := by
      rw [mul_pow, hcoef]; exact mul_le_mul_of_nonneg_left hquad (by positivity)
    exact hmul.trans hsq

private lemma cmu_lower_bound {n L μ α r : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hα0 : 0 < α) (hα_const : α ≤ 1 / 114) (hα_net : 432 * r * α ≤ (1 - r) ^ 2)
    (hα_lip : 6 * L * α ≤ μ) (hα_netLip : 48 * L ^ 2 * r * α ≤ μ ^ 2 * (1 - r) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * r / (1 - r) ^ 2) ≤ μ ^ 2) :
    6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 *
        (19 + 12 * α ^ 2 + 12 / (α ^ 2 * n) + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) +
      9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2) + 1 / (2 * (1 / μ)) + α * L / 2 ≤ 3 * μ / 4 := by
  have h1r2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have hT_half : 1 / (2 * (1 / μ)) = μ / 2 := by field_simp [hμ.ne']
  have hT_lip : α * L / 2 ≤ μ / 12 := by linarith
  have hT_thresh : 9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2) +
      6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 * (12 / (α ^ 2 * n)) ≤ μ / 12 := by
    rw [show 9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2) +
          6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 * (12 / (α ^ 2 * n)) =
        (108 * L ^ 2 / n * (1 + 8 * r / (1 - r) ^ 2)) / (12 * μ) by
          field_simp [hμ.ne', hn.ne', hα0.ne', h1r2.ne']; ring, div_le_iff₀ (by positivity)]
    exact hμ_thresh.trans_eq (by ring)
  have hα2_le : α ^ 2 ≤ (1 / 114 : ℝ) ^ 2 := by nlinarith
  have hpiece1 : 6 * α * (19 + 12 * α ^ 2) ≤ 2 := by nlinarith
  have hra : 144 * r * α / (1 - r) ^ 2 ≤ 1 / 3 := by rw [div_le_iff₀ h1r2]; linarith
  have hpiece2 : 144 * r * α / (1 - r) ^ 2 * (3 + 4 * α ^ 2) ≤ 2 :=
    (mul_le_mul_of_nonneg_right hra (by positivity)).trans (by linarith)
  have hbase : L ^ 2 * r * α / (μ * (1 - r) ^ 2) ≤ μ / 48 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show μ / 48 * (μ * (1 - r) ^ 2) = μ ^ 2 * (1 - r) ^ 2 / 48 by ring]
  have hT_net : 6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 *
      (19 + 12 * α ^ 2 + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) ≤ μ / 12 := by
    rw [show 6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 *
          (19 + 12 * α ^ 2 + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) =
        (L ^ 2 * r * α / (μ * (1 - r) ^ 2)) *
          (6 * α * (19 + 12 * α ^ 2) + 144 * r * α / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) by
        field_simp [hμ.ne', h1r2.ne']; ring]
    have h4 : 6 * α * (19 + 12 * α ^ 2) + 144 * r * α / (1 - r) ^ 2 * (3 + 4 * α ^ 2) ≤ 4 := by
      linarith
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (by linarith)
  linarith [show 6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 *
        (19 + 12 * α ^ 2 + 12 / (α ^ 2 * n) + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) +
      9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2) + 1 / (2 * (1 / μ)) + α * L / 2 =
      6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 *
        (19 + 12 * α ^ 2 + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) +
      (9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2) +
        6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 * (12 / (α ^ 2 * n))) +
      1 / (2 * (1 / μ)) + α * L / 2 by ring]

private lemma combine_descent_real
    {n b0 α β L μ r sig gradInit T Vdiff STh SDl SDl1 SPh SEp ep0 : ℝ}
    (hn : 0 < n) (hb0 : 0 < b0) (hα0 : 0 < α) (hα_const : α ≤ 1 / 114) (hβ : β = α ^ 2)
    (hμ : 0 < μ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hα_net : 432 * r * α ≤ (1 - r) ^ 2)
    (hα_lip : 6 * L * α ≤ μ) (hα_netLip : 48 * L ^ 2 * r * α ≤ μ ^ 2 * (1 - r) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * r / (1 - r) ^ 2) ≤ μ ^ 2)
    (hSDl_nn : 0 ≤ SDl) (hdl_sub : SDl1 ≤ SDl)
    (hdesc : Vdiff ≤ 3 * L ^ 2 * α * (1 / μ) / (2 * n) * STh + 3 * α * (1 / μ) / 2 * SPh +
      α / n * (-μ + 1 / (2 * (1 / μ)) + α * L / 2) * SDl + 3 * α * (1 / μ) / (2 * n) * SEp)
    (hphi : SPh ≤ sig / (n ^ 2 * b0 * β) + 2 * β * sig * T / n ^ 2 +
      6 * L ^ 2 * α ^ 2 / (n ^ 2 * β) * SDl1 + 12 * L ^ 2 / (β * n ^ 2) * STh)
    (heps : SEp ≤ 2 / (1 - r) * ep0 + 2 * r * β ^ 2 * sig / (1 - r) *
      (4 / ((1 - r) * b0 * β) + 8 * β * T / (1 - r) + 3 * T) +
      24 * α ^ 2 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 2 * β) * SDl1 +
      24 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 4 * β) * STh)
    (heps0 : ep0 ≤ 2 * sig / b0 + 2 * gradInit)
    (hth : STh ≤ 4 * α ^ 2 * r / (1 - r) ^ 2 * SDl1) :
    Vdiff ≤ -(α * μ / (4 * n)) * SDl + 6 * α / (n * μ * (1 - r)) * gradInit +
      3 * α * sig / (2 * n * μ) *
        (1 / (b0 * α ^ 2 * n) + 2 * α ^ 2 * T / n + 4 / (b0 * (1 - r)) +
          2 * r * α ^ 4 / (1 - r) *
            (4 / ((1 - r) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - r) + 3 * T)) := by
  subst hβ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hphi_m := mul_le_mul_of_nonneg_left hphi (by positivity : 0 ≤ 3 * α * (1 / μ) / 2)
  have heps0_m := mul_le_mul_of_nonneg_left heps0 (by positivity : 0 ≤ 2 / (1 - r))
  have heps_m := mul_le_mul_of_nonneg_left
    (show SEp ≤ 2 / (1 - r) * (2 * sig / b0 + 2 * gradInit) +
        2 * r * (α ^ 2) ^ 2 * sig / (1 - r) *
          (4 / ((1 - r) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - r) + 3 * T) +
        24 * α ^ 2 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 2 * α ^ 2) * SDl1 +
        24 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 4 * α ^ 2) * STh by linarith)
    (by positivity : 0 ≤ 3 * α * (1 / μ) / (2 * n))
  let cTh1 := 3 * L ^ 2 * α * (1 / μ) / (2 * n) *
    (1 + 12 / (α ^ 2 * n) + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2))
  let cDl1 := α / n * (36 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 * (3 + 2 * α ^ 2) +
    9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2))
  let errGrad := 6 * α / (n * μ * (1 - r)) * gradInit
  let errSig := 3 * α * sig / (2 * n * μ) *
    (1 / (b0 * α ^ 2 * n) + 2 * α ^ 2 * T / n + 4 / (b0 * (1 - r)) +
      2 * r * α ^ 4 / (1 - r) *
        (4 / ((1 - r) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - r) + 3 * T))
  have hV1 : Vdiff ≤ cTh1 * STh + cDl1 * SDl1 +
      α / n * (-μ + 1 / (2 * (1 / μ)) + α * L / 2) * SDl + errGrad + errSig := by
    have hlin : Vdiff ≤ 3 * L ^ 2 * α * (1 / μ) / (2 * n) * STh +
        3 * α * (1 / μ) / 2 * (sig / (n ^ 2 * b0 * α ^ 2) + 2 * α ^ 2 * sig * T / n ^ 2 +
          6 * L ^ 2 * α ^ 2 / (n ^ 2 * α ^ 2) * SDl1 + 12 * L ^ 2 / (α ^ 2 * n ^ 2) * STh) +
        α / n * (-μ + 1 / (2 * (1 / μ)) + α * L / 2) * SDl +
        3 * α * (1 / μ) / (2 * n) * (2 / (1 - r) * (2 * sig / b0 + 2 * gradInit) +
          2 * r * (α ^ 2) ^ 2 * sig / (1 - r) *
            (4 / ((1 - r) * b0 * α ^ 2) + 8 * α ^ 2 * T / (1 - r) + 3 * T) +
          24 * α ^ 2 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 2 * α ^ 2) * SDl1 +
          24 * r * L ^ 2 / (1 - r) ^ 2 * (3 + 4 * α ^ 2) * STh) := by linarith
    refine hlin.trans_eq ?_
    dsimp only [cTh1, cDl1, errGrad, errSig]
    field_simp [hn.ne', hb0.ne', hα0.ne', hμ.ne', h1mr.ne']; ring
  have hSTh_le : STh ≤ 4 * α ^ 2 * r / (1 - r) ^ 2 * SDl :=
    hth.trans (mul_le_mul_of_nonneg_left hdl_sub (by positivity))
  have hcTh1_nn : 0 ≤ cTh1 := by dsimp only [cTh1]; positivity
  have hcDl1_nn : 0 ≤ cDl1 := by dsimp only [cDl1]; positivity
  have h2 := add_le_add (mul_le_mul_of_nonneg_left hSTh_le hcTh1_nn)
    (mul_le_mul_of_nonneg_left hdl_sub hcDl1_nn)
  let cRest := 6 * α ^ 2 * r * (1 / μ) * L ^ 2 / (1 - r) ^ 2 *
    (19 + 12 * α ^ 2 + 12 / (α ^ 2 * n) + 24 * r / (1 - r) ^ 2 * (3 + 4 * α ^ 2)) +
    9 * L ^ 2 * α ^ 2 * (1 / μ) / (n * α ^ 2) + 1 / (2 * (1 / μ)) + α * L / 2
  have hcomb_eq : cTh1 * (4 * α ^ 2 * r / (1 - r) ^ 2 * SDl) + cDl1 * SDl +
      α / n * (-μ + 1 / (2 * (1 / μ)) + α * L / 2) * SDl = α / n * (-μ + cRest) * SDl := by
    dsimp only [cTh1, cDl1, cRest]; field_simp [hn.ne', hα0.ne', hμ.ne', h1mr.ne']; ring
  have hcmu := cmu_lower_bound hn hμ hr0 hr1 hα0 hα_const hα_net hα_lip hα_netLip hμ_thresh
  have hdl_le : α / n * (-μ + cRest) * SDl ≤ -(α * μ / (4 * n)) * SDl :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show -μ + cRest ≤ -(μ / 4) by dsimp only [cRest]; linarith)
      (by positivity)) hSDl_nn).trans_eq (by ring)
  dsimp only [errGrad, errSig] at hV1
  linarith

private lemma networkAvg_xIter_mem_feasibleSet {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n] [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)} {μ : ℝ}
    (hNet : IsCommunicationNetwork G cfg.W) (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat) (hg : ConvexOn ℝ Set.univ cfg.g)
    (hh : ConvexOn ℝ Set.univ cfg.h) (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (k : ℕ) (ω : Ω) :
    networkAvg (xIter cfg k ω) ∈ feasibleSet cfg.g := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [networkAvg_def, Finset.smul_sum]
  exact (convex_feasibleSet hg).sum_mem (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hn])
    fun i _ ↦ xIter_mem_feasibleSet hDiff hSC hg hh hxInit hNet.doublyStochastic hα0 hα1 k ω i

/-- Average iterate progress bound (`lem:cmu`) for `Δ^T` when `T ≥ 1`. -/
theorem avgIterateProgress_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L μ : ℝ}
    (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    avgIterateProgress cfg P T ≤
      4 * n / (cfg.α * T * μ) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      24 / (T * μ ^ 2 * (1 - rhoW cfg.W ^ 2)) * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 +
      6 * sigmaBarSq σ / (T * μ ^ 2) *
        (1 / (b₀ * cfg.α ^ 2 * n) + 2 * cfg.α ^ 2 * T / n + 4 / (b₀ * (1 - rhoW cfg.W ^ 2)) +
          2 * rhoW cfg.W ^ 2 * cfg.α ^ 4 / (1 - rhoW cfg.W ^ 2) *
            (4 / ((1 - rhoW cfg.W ^ 2) * b₀ * cfg.α ^ 2) +
              8 * cfg.α ^ 2 * T / (1 - rhoW cfg.W ^ 2) + 3 * T)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hb0 : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hμ : 0 < μ := hSC.1
  have hα1 : cfg.α ≤ 1 := hα_const.trans (by norm_num)
  have hα_lt1 : cfg.α < 1 := lt_of_le_of_lt hα_const (by norm_num)
  have hβ0 : 0 < cfg.β := hβ ▸ sq_pos_of_pos hα0
  have hβ1 : cfg.β < 1 := hβ ▸ (by nlinarith)
  have hlam0 : 0 ≤ rhoW cfg.W := rhoW_nonneg cfg.W
  have hlam1 : rhoW cfg.W < 1 := rhoW_lt_one hNet
  have h1mr : 0 < 1 - rhoW cfg.W ^ 2 := sub_pos.mpr (by nlinarith)
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0.le hα1
  have hTh_int : ∀ k, Integrable (fun ω ↦ thetaSeq cfg k ω ^ 2) P := fun k ↦
    ((hLp k).1.sub (memLp_consensusLift (memLp_networkAvg (hLp k).1))).norm.integrable_sq
  have hDl_int : ∀ k, Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P := fun k ↦
    ((hLp k).2.2.2.1.sub (hLp k).1).norm.integrable_sq
  have hdl_sub : ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hSDl_nn : 0 ≤ ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb := combine_descent_real hn hb0 hα0 hα_const hβ hμ (sq_nonneg _) (by nlinarith)
    hα_net hα_lip hα_netLip hμ_thresh hSDl_nn hdl_sub
    (global_descent_le hNet hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
      huDeriv hα0 hα1 (one_div_pos.mpr hμ) T)
    (sum_phiSeq_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
      hNet.doublyStochastic hα0.le hα1 hβ0 hβ1 T hT)
    (sum_epsilonSeq_le hNet hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
      hα0.le hα1 hβ0 hβ1 T hT)
    (epsilonSeq_init_le cfg hOra hGradMeas hUnb hVar hMSS)
    (sum_thetaSeq_sq_le cfg hNet hTh_int hDl_int T hT)
  have hopt_le : optimalValue u cfg.h cfg.g ≤
      ∫ ω, globalObjective u cfg.h (networkAvg (xIter cfg T ω)) ∂P := by
    simpa using integral_mono (integrable_const (optimalValue u cfg.h cfg.g))
      (integrable_globalObjective_networkAvg hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC
        hg hh hxInit hNet.doublyStochastic hα0.le hα1 huDeriv T) fun ω ↦ optimalValueOn_le hA1
      (networkAvg_xIter_mem_feasibleSet hNet hDiff hSC hg hh hxInit hα0.le hα1 T ω)
  set errGrad := 6 * cfg.α / (n * μ * (1 - rhoW cfg.W ^ 2)) * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2
  set errSig := 3 * cfg.α * sigmaBarSq σ / (2 * n * μ) *
    (1 / (b₀ * cfg.α ^ 2 * n) + 2 * cfg.α ^ 2 * T / n + 4 / (b₀ * (1 - rhoW cfg.W ^ 2)) +
      2 * rhoW cfg.W ^ 2 * cfg.α ^ 4 / (1 - rhoW cfg.W ^ 2) *
        (4 / ((1 - rhoW cfg.W ^ 2) * b₀ * cfg.α ^ 2) +
          8 * cfg.α ^ 2 * T / (1 - rhoW cfg.W ^ 2) + 3 * T))
  have hmul := mul_le_mul_of_nonneg_left
    (show cfg.α * μ / (4 * n) * ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P ≤
      (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) + errGrad + errSig by
      linarith) (by positivity : 0 ≤ 4 * n / (cfg.α * T * μ))
  have hL : 4 * n / (cfg.α * T * μ) * (cfg.α * μ / (4 * n) *
      ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P) = avgIterateProgress cfg P T := by
    change _ = (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P
    field_simp [hn.ne', hα0.ne', hT_pos.ne', hμ.ne']
  have hR : 4 * n / (cfg.α * T * μ) *
      ((globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) + errGrad + errSig) =
      4 * n / (cfg.α * T * μ) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
      24 / (T * μ ^ 2 * (1 - rhoW cfg.W ^ 2)) * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 +
      6 * sigmaBarSq σ / (T * μ ^ 2) *
        (1 / (b₀ * cfg.α ^ 2 * n) + 2 * cfg.α ^ 2 * T / n + 4 / (b₀ * (1 - rhoW cfg.W ^ 2)) +
          2 * rhoW cfg.W ^ 2 * cfg.α ^ 4 / (1 - rhoW cfg.W ^ 2) *
            (4 / ((1 - rhoW cfg.W ^ 2) * b₀ * cfg.α ^ 2) +
              8 * cfg.α ^ 2 * T / (1 - rhoW cfg.W ^ 2) + 3 * T)) := by
    dsimp only [errGrad, errSig]
    field_simp [hn.ne', hb0.ne', hα0.ne', hT_pos.ne', hμ.ne', h1mr.ne']; ring
  linarith

/-- Averaged consensus error bound in terms of average iterate progress `Δ^T`. -/
theorem avg_consensusError_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ} [NeZero n]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph (Fin n)}
    (cfg : DMsscaMethod Ω Ξ n d b₀) (hNet : IsCommunicationNetwork G cfg.W)
    (hThInt : ∀ k, Integrable (fun ω ↦ thetaSeq cfg k ω ^ 2) P)
    (hDlInt : ∀ k, Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P) (T : ℕ) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P ≤
      4 * cfg.α ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 *
        avgIterateProgress cfg P T := by
  have hdl_sub : ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left ((sum_thetaSeq_sq_le cfg hNet hThInt hDlInt T hT).trans
    (mul_le_mul_of_nonneg_left hdl_sub (by positivity))) (inv_nonneg.mpr (Nat.cast_nonneg T))
  refine hmul.trans_eq ?_
  change _ = 4 * cfg.α ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 *
    ((T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P)
  ring

/-- Explicit averaged consensus error bound combining `avg_consensusError_sq_le` and
`avgIterateProgress_le`. -/
theorem avg_consensusError_sq_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {G : SimpleGraph (Fin n)}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    {σ : Fin n → ℝ} {L μ : ℝ}
    (hA1 : IsObjectiveBoundedBelow u cfg.h)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hNet : IsCommunicationNetwork G cfg.W)
    (huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x)
    (hβ : cfg.β = cfg.α ^ 2) (hα0 : 0 < cfg.α) (hα_const : cfg.α ≤ 1 / 114)
    (hα_net : 432 * rhoW cfg.W ^ 2 * cfg.α ≤ (1 - rhoW cfg.W ^ 2) ^ 2)
    (hα_lip : 6 * L * cfg.α ≤ μ)
    (hα_netLip : 48 * L ^ 2 * rhoW cfg.W ^ 2 * cfg.α ≤ μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2)
    (hμ_thresh : 108 * L ^ 2 / n * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2) ≤ μ ^ 2)
    (T : ℕ) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P ≤
      4 * cfg.α ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 *
        (4 * n / (cfg.α * T * μ) *
          (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
        24 / (T * μ ^ 2 * (1 - rhoW cfg.W ^ 2)) * ∑ i : Fin n, ‖gradU i cfg.xInit‖ ^ 2 +
        6 * sigmaBarSq σ / (T * μ ^ 2) *
          (1 / (b₀ * cfg.α ^ 2 * n) + 2 * cfg.α ^ 2 * T / n + 4 / (b₀ * (1 - rhoW cfg.W ^ 2)) +
            2 * rhoW cfg.W ^ 2 * cfg.α ^ 4 / (1 - rhoW cfg.W ^ 2) *
              (4 / ((1 - rhoW cfg.W ^ 2) * b₀ * cfg.α ^ 2) +
                8 * cfg.α ^ 2 * T / (1 - rhoW cfg.W ^ 2) + 3 * T))) := by
  have := hOra.isProbabilityMeasure_marginal
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hNet.doublyStochastic hα0.le (hα_const.trans (by norm_num))
  exact (avg_consensusError_sq_le cfg hNet
    (fun k ↦ ((hLp k).1.sub
      (memLp_consensusLift (memLp_networkAvg (hLp k).1))).norm.integrable_sq)
    (fun k ↦ ((hLp k).2.2.2.1.sub (hLp k).1).norm.integrable_sq) T hT).trans
    (mul_le_mul_of_nonneg_left (avgIterateProgress_le hA1 hOra hGradMeas hUnb hVar hMSS hSurrMeas
      hDiff hTan hSC hg hh hxInit hNet huDeriv hβ hα0 hα_const hα_net hα_lip hα_netLip
      hμ_thresh T hT) (by positivity))

end Lemma10AndConsensus

end Papers.arxiv_2405_07100
