/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v2),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19976.InnerGap
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Non-Degenerate Joint Witnesses and Source Discrepancy Counterexamples

Two-dimensional Euclidean witnesses verifying joint non-vacuity of `OrthogonalBlockPartition`,
softmax data reweighting, `ScaleBiOAssumptions`, `BilevelBoundedBelow`, and stochastic
`ScaleBiOIterate` trajectories, plus three genuine-carrier errata counterexamples for
`arXiv:2406.19976v2` (`acl_latex.tex:272-292, 343-349, 374-390, 825-828, 1012, 1020-1025`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open MeasureTheory PaperLib.Optimization Optimization ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section BasisAndQuadraticHelpers

private lemma abs_coord_le_norm_fin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 <| by
  rw [PiLp.norm_sq_eq_of_L2]
  simpa [Real.norm_eq_abs] using Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖)
    (Finset.mem_univ i)

private lemma strongConvexOn_half_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn Set.univ 1 (fun w : E ↦ (1 / 2 : ℝ) * ‖w - c‖ ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hb0 := (TauCeti.strongConvexOn_half_mul_norm_sq (E := E) 1).2
      (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
    have hl : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp only [smul_eq_mul] at hb0 ⊢
    rw [show (x - c) - (y - c) = x - y by abel] at hb0; rwa [hl]⟩

private lemma coupledQuad_regularity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (s : ℝ) :
    TauCeti.HasLipschitzGrad (1 + s ^ 2)
      (prodEval fun l w : E ↦ (1 / 2 : ℝ) * ‖w - s • l‖ ^ 2)
      (fun z ↦ WithLp.toLp 2 (-(s • (z.snd - s • z.fst)), z.snd - s • z.fst)) ∧
    TauCeti.HasLipschitzHessian 0 (prodEval fun l w : E ↦ (1 / 2 : ℝ) * ‖w - s • l‖ ^ 2) := by
  let pE := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap
  let D := (ContinuousLinearMap.snd ℝ E E).comp pE - s • (ContinuousLinearMap.fst ℝ E E).comp pE
  let G := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
    ((-(s • D)).prod D)
  have hG : ∀ v, ‖G v‖ ≤ (1 + s ^ 2) * ‖v‖ := fun v ↦ (sq_le_sq₀ (norm_nonneg _)
      (by positivity)).1 <| by
    change ‖WithLp.toLp 2 (-(s • (v.snd - s • v.fst)), v.snd - s • v.fst)‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 v]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have h1 : ‖v.snd - s • v.fst‖ ^ 2 ≤ (‖v.snd‖ + |s| * ‖v.fst‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ((norm_sub_le _ _).trans
        (by rw [norm_smul, Real.norm_eq_abs]))
    have hcs : (‖v.snd‖ + |s| * ‖v.fst‖) ^ 2 = (1 + s ^ 2) * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) -
        (|s| * ‖v.snd‖ - ‖v.fst‖) ^ 2 := by rw [sub_sq, add_sq, mul_pow, mul_pow, sq_abs]; ring
    nlinarith [h1, hcs, sq_nonneg s, sq_nonneg (|s| * ‖v.snd‖ - ‖v.fst‖)]
  have hsm : TauCeti.HasLipschitzGrad (1 + s ^ 2)
      (prodEval fun l w : E ↦ (1 / 2 : ℝ) * ‖w - s • l‖ ^ 2) ⇑G := by
    refine ⟨by positivity, fun z ↦ (((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt
      (D z)).comp z D.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [prodEval_def, D, pE]; ring)).congr_fderiv ?_,
      fun z₁ z₂ ↦ by simpa [← map_sub] using hG (z₁ - z₂)⟩
    ext v; change ⟪z.snd - s • z.fst, v.snd - s • v.fst⟫ =
      ⟪-(s • (z.snd - s • z.fst)), v.fst⟫ + ⟪z.snd - s • z.fst, v.snd⟫
    rw [inner_sub_right, real_inner_smul_right, inner_neg_left, real_inner_smul_left]; ring
  have hg := funext hsm.gradient_eq
  exact ⟨hsm, TauCeti.hasLipschitzHessian_iff_fderiv.2 ⟨le_rfl, hsm.differentiable,
    hg ▸ G.differentiable, fun _ _ ↦ by rw [hg, G.fderiv, G.fderiv, sub_self, norm_zero, zero_mul]⟩⟩

/-- Concrete 2-block coordinate partition of `EuclideanSpace ℝ (Fin 2)` into its two coordinates. -/
def witnessBlockPartition :
    OrthogonalBlockPartition (EuclideanSpace ℝ (Fin 2)) 2
      (fun j ↦ EuclideanSpace ℝ {i : Fin 2 // id i = j}) :=
  blockPartitionOfMap (id : Fin 2 → Fin 2)

/-- Defining formula for `witnessBlockPartition`. -/
theorem witnessBlockPartition_def :
    witnessBlockPartition = blockPartitionOfMap (id : Fin 2 → Fin 2) := by rfl

/-- Per-sample strongly convex quadratic training loss `(1 / 2) * ‖w - e_i‖^2` on `Fin 2`. -/
def witnessReweightSampleLoss (i : Fin 2) (_ : Fin 1) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖w - EuclideanSpace.single i 1‖ ^ 2

/-- Defining formula for `witnessReweightSampleLoss`. -/
theorem witnessReweightSampleLoss_def (i : Fin 2) (j : Fin 1) (w : EuclideanSpace ℝ (Fin 2)) :
    witnessReweightSampleLoss i j w = (1 / 2 : ℝ) * ‖w - EuclideanSpace.single i 1‖ ^ 2 := by rfl

/-- Non-vacuity witness for Section 3.1 softmax data reweighting on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_softmax_dataReweighting_fin2 (lam : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 2, InformationTheory.softmax lam.ofLp i = 1) ∧
      StrongConvexOn Set.univ 1
        (dataReweightInnerObj (fun _ : Fin 2 ↦ 1) witnessReweightSampleLoss lam) ∧
      TauCeti.HasLipschitzGrad 1
        (dataReweightInnerObj (fun _ : Fin 2 ↦ 1) witnessReweightSampleLoss lam)
        (gradient (dataReweightInnerObj (fun _ : Fin 2 ↦ 1) witnessReweightSampleLoss lam)) := by
  refine ⟨InformationTheory.sum_softmax lam.ofLp,
    strongConvexOn_dataReweightInnerObj (by decide) (fun _ ↦ by decide)
      (fun i _ ↦ strongConvexOn_half_norm_sub_sq (EuclideanSpace.single i 1)) lam,
    hasLipschitzGrad_dataReweightInnerObj (by decide) (fun _ ↦ by decide) zero_le_one
      (fun i _ ↦ ?_) lam⟩
  have hsm : TauCeti.HasLipschitzGrad 1 (witnessReweightSampleLoss i 0)
      (fun w ↦ w - (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) :=
    ⟨zero_le_one, fun w ↦ (((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt _).comp w
      ((hasFDerivAt_id w).sub_const _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
        by simp [witnessReweightSampleLoss_def]; ring)).congr_fderiv (by ext v; simp),
      fun _ _ ↦ by rw [sub_sub_sub_cancel_right, one_mul]⟩
  exact (funext hsm.gradient_eq).symm ▸ hsm

end BasisAndQuadraticHelpers

section JointBilevelAndStochasticWitness

/-- Outer validation objective `(1 / 2) * ‖λ‖^2 + sin(w_0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessL₁ (lam w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖lam‖ ^ 2 + Real.sin (w.ofLp 0)

/-- Defining formula for `witnessL₁`. -/
private lemma witnessL₁_def (lam w : EuclideanSpace ℝ (Fin 2)) :
    witnessL₁ lam w = (1 / 2 : ℝ) * ‖lam‖ ^ 2 + Real.sin (w.ofLp 0) := by rfl

/-- Inner coupled training objective `(1 / 2) * ‖w - λ‖^2` on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessL₂ (lam w : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖w - lam‖ ^ 2

/-- Defining formula for `witnessL₂`. -/
private lemma witnessL₂_def (lam w : EuclideanSpace ℝ (Fin 2)) :
    witnessL₂ lam w = (1 / 2 : ℝ) * ‖w - lam‖ ^ 2 := by rfl

private lemma witnessL₁_explicit :
    ContDiff ℝ 2 (prodEval witnessL₁) ∧ TauCeti.HasLipschitzGrad 1 (prodEval witnessL₁)
      (fun z ↦ WithLp.toLp 2 (z.fst, Real.cos (z.snd.ofLp 0) • EuclideanSpace.single 0 1)) := by
  let p2 := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  let π₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).comp p2
  let φ₀ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp p2)
  have hpe : prodEval witnessL₁ = fun z ↦ (1 / 2 : ℝ) * ‖π₁ z‖ ^ 2 + Real.sin (φ₀ z) := by
    ext z; simp [prodEval_def, witnessL₁_def, π₁, φ₀, p2]
  refine ⟨hpe ▸ (contDiff_const.mul ((contDiff_norm_sq ℝ).comp π₁.contDiff)).add
      (Real.contDiff_sin.comp φ₀.contDiff), zero_le_one, fun z ↦ (((
        TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (π₁ z)).comp z π₁.hasFDerivAt).add
      ((Real.hasDerivAt_sin (φ₀ z)).hasFDerivAt.comp z φ₀.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [prodEval_def, witnessL₁_def, π₁, φ₀, p2]; ring)
      |>.congr_fderiv (by ext v; simp [WithLp.prod_inner_apply, real_inner_smul_left,
        EuclideanSpace.inner_single_left, π₁, φ₀, p2, mul_comm]),
    fun z₁ z₂ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      rw [WithLp.prod_norm_sq_eq_of_L2, one_mul, WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)]
      simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, ← sub_smul,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
      have hcos := (Real.abs_cos_sub_cos_le (z₁.snd.ofLp 0) (z₂.snd.ofLp 0)).trans
        (abs_coord_le_norm_fin (z₁.snd - z₂.snd) 0)
      linarith [(sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hcos,
        sq_abs (Real.cos (z₁.snd.ofLp 0) - Real.cos (z₂.snd.ofLp 0))]⟩

private lemma hasLipschitzGrad_witnessL₂_explicit :
    TauCeti.HasLipschitzGrad 2 (prodEval witnessL₂)
      (fun z ↦ WithLp.toLp 2 (z.fst - z.snd, z.snd - z.fst)) := by
  have hbase := (coupledQuad_regularity (E := EuclideanSpace ℝ (Fin 2)) 1).1
  have hf : (prodEval fun l w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w - (1 : ℝ) • l‖ ^ 2) =
      prodEval witnessL₂ := by ext z; simp [prodEval_def, witnessL₂_def]
  have hg : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
      WithLp.toLp 2 (-((1 : ℝ) • (z.snd - (1 : ℝ) • z.fst)), z.snd - (1 : ℝ) • z.fst)) =
      fun z ↦ WithLp.toLp 2 (z.fst - z.snd, z.snd - z.fst) := by
    ext z; apply (WithLp.equiv 2 _).injective; simp
  rwa [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, hf, hg] at hbase

/-- `witnessL₁` and `witnessL₂` satisfy `ScaleBiOAssumptions` on `EuclideanSpace ℝ (Fin 2)` with
positive nontrivial constants `ℓ₁₀ = 1, ℓ₁₁ = 1, ℓ₂₁ = 2, ℓ₂₂ = 0, μ₂ = 1`. -/
theorem witnessL₁_L₂_assumptions : ScaleBiOAssumptions witnessL₁ witnessL₂ 1 1 2 0 1 := by
  obtain ⟨hc1, h1⟩ := witnessL₁_explicit; have h2 := hasLipschitzGrad_witnessL₂_explicit
  refine ⟨zero_le_one, zero_le_one, zero_le_two, le_rfl, zero_lt_one, hc1, fun l w₁ w₂ ↦ ?_,
    (funext h1.gradient_eq).symm ▸ h1, (funext h2.gradient_eq).symm ▸ h2, ?_,
    fun l ↦ strongConvexOn_half_norm_sub_sq l⟩
  · rw [witnessL₁_def, witnessL₁_def, add_sub_add_left_eq_sub, one_mul]
    exact (Real.abs_sin_sub_sin_le _ _).trans (abs_coord_le_norm_fin (w₁ - w₂) 0)
  · exact (show (prodEval fun l w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖w - (1 : ℝ) • l‖ ^ 2)
        = prodEval witnessL₂ by ext z; simp [prodEval_def, witnessL₂_def]) ▸
      (coupledQuad_regularity (E := EuclideanSpace ℝ (Fin 2)) 1).2

private lemma grad_witness_formulas (l w : EuclideanSpace ℝ (Fin 2)) :
    gradFst witnessL₁ l w = l ∧
      gradSnd witnessL₁ l w = Real.cos (w.ofLp 0) • EuclideanSpace.single 0 1 ∧
      gradFst witnessL₂ l w = l - w ∧ gradSnd witnessL₂ l w = w - l := by
  have h1 := witnessL₁_explicit.2; have h2 := hasLipschitzGrad_witnessL₂_explicit
  have d1 := h1.differentiable (WithLp.toLp 2 (l, w))
  have d2 := h2.differentiable (WithLp.toLp 2 (l, w))
  exact ⟨by simpa [h1.gradient_eq] using (gradient_prodEval_fst d1).symm,
    by simpa [h1.gradient_eq] using (gradient_prodEval_snd d1).symm,
    by simpa [h2.gradient_eq] using (gradient_prodEval_fst d2).symm,
    by simpa [h2.gradient_eq] using (gradient_prodEval_snd d2).symm⟩

/-- Non-constant optimal lower-level response `w_*(λ) = λ` for `witnessL₂`. -/
theorem lowerOpt_witnessL₂ (l : EuclideanSpace ℝ (Fin 2)) : lowerOpt witnessL₂ l = l := by
  rw [lowerOpt_eq_iff_gradSnd_eq_zero witnessL₁_L₂_assumptions l l,
    (grad_witness_formulas l l).2.2.2, sub_self]

/-- Pointwise lower bound `-1 ≤ ℒ(λ)` for `(witnessL₁, witnessL₂)`. -/
theorem witnessL₁_L₂_bilevelObj_ge_neg_one (l : EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ bilevelObj witnessL₁ witnessL₂ l := by
  rw [bilevelObj_def, lowerOpt_witnessL₂, witnessL₁_def]
  linarith [sq_nonneg ‖l‖, Real.neg_one_le_sin (l.ofLp 0)]

/-- `(witnessL₁, witnessL₂)` satisfies `BilevelBoundedBelow`. -/
theorem witnessL₁_L₂_boundedBelow : BilevelBoundedBelow witnessL₁ witnessL₂ :=
  (bilevelBoundedBelow_iff _ _).2 ⟨-1, witnessL₁_L₂_bilevelObj_ge_neg_one⟩

/-- Rademacher sign `±1` on `Fin 2`. -/
def radSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- Defining formula for `radSign`. -/
theorem radSign_def (b : Fin 2) : radSign b = if b = 0 then 1 else -1 := by rfl

private lemma radSign_sq (b : Fin 2) : radSign b ^ 2 = 1 := by
  fin_cases b <;> norm_num [radSign_def]

/-- Uniform coin probability measure on `Fin 2`. -/
def witnessCoinMeasure : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ

/-- Defining formula for `witnessCoinMeasure`. -/
theorem witnessCoinMeasure_def : witnessCoinMeasure = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- `witnessCoinMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureWitnessCoinMeasure : IsProbabilityMeasure witnessCoinMeasure :=
  witnessCoinMeasure_def ▸
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private lemma witnessCoinMeasure_apply_singleton (b : Fin 2) :
    witnessCoinMeasure {b} = (1 : ℝ≥0∞) / 2 := by
  rw [witnessCoinMeasure_def, ← Finset.coe_univ, ← Finset.coe_singleton,
    ProbabilityTheory.uniformOn_apply_finset]; simp

private lemma integral_radSign_witnessCoinMeasure : ∫ b, radSign b ∂witnessCoinMeasure = 0 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [Measure.real, witnessCoinMeasure_apply_singleton, radSign_def]

/-- Sample space `(ℕ × Fin 4) → Fin 2` of independent fair coins for Algorithm 1. -/
abbrev WitnessOmega : Type := (ℕ × Fin 4) → Fin 2

/-- Infinite product probability measure on `WitnessOmega`. -/
def witnessMeasure : Measure WitnessOmega := Measure.infinitePi (fun _ ↦ witnessCoinMeasure)

/-- Defining formula for `witnessMeasure`. -/
theorem witnessMeasure_def : witnessMeasure = Measure.infinitePi (fun _ ↦ witnessCoinMeasure) := by
  rfl

/-- `witnessMeasure` is a probability measure on `WitnessOmega`. -/
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure :=
  witnessMeasure_def ▸ inferInstance

private def witnessCoord (p : ℕ × Fin 4) (ω : WitnessOmega) : Fin 2 := ω p

private lemma witnessCoord_iIndepFun : iIndepFun witnessCoord witnessMeasure :=
  witnessMeasure_def ▸ ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma witnessCoord_measurable (p : ℕ × Fin 4) : Measurable (witnessCoord p) :=
  measurable_pi_apply p

/-- Canonical natural filtration `ℱ_k = σ({ω (n, i) : n < k})` on `WitnessOmega`. -/
def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace WitnessOmega) where
  seq k := TauCeti.Probability.blockSigma witnessCoord {p : ℕ × Fin 4 | p.1 < k}
  mono' _ _ hmn := TauCeti.Probability.blockSigma_mono fun _ hp ↦ lt_of_lt_of_le hp hmn
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ witnessCoord_measurable p

private lemma stronglyMeasurable_comp_fintype {Ω α E : Type*} {m : MeasurableSpace Ω}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {π : Ω → α} (hπ : Measurable[m] π) (F : α → E) :
    StronglyMeasurable[m] (fun ω ↦ F (π ω)) := by
  classical
  cases nonempty_fintype α
  exact ((show F = ∑ a : α, fun x ↦ if x = a then F a else (0 : E) by ext x; simp) ▸
    Finset.stronglyMeasurable_sum Finset.univ fun a _ ↦ StronglyMeasurable.ite
      (measurableSet_singleton a) stronglyMeasurable_const stronglyMeasurable_const).comp_measurable
        hπ

private lemma memLp_comp_fintype {Ω α E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] {π : Ω → α} (hπ : Measurable π) (F : α → E) :
    MemLp (fun ω ↦ F (π ω)) 2 μ := by
  cases nonempty_fintype α
  exact MemLp.of_bound (stronglyMeasurable_comp_fintype hπ F).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun a ↦ ‖F a‖)
    (Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun a ↦ ‖F a‖) (Finset.mem_univ (π ω)))

private lemma condExp_comp_pairCoins {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (G : Fin 2 × Fin 2 → E) (hsum : ∑ a : Fin 2, ∑ b : Fin 2, G (a, b) = 0) :
    witnessMeasure[fun ω ↦ G (ω (k, 0), ω (k, 1)) | witnessFiltration k] =ᵐ[witnessMeasure] 0 := by
  let S : Set (ℕ × Fin 4) := {(k, 0), (k, 1)}
  have hdisj : Disjoint S {p : ℕ × Fin 4 | p.1 < k} := by
    rw [Set.disjoint_iff]; rintro p ⟨rfl | rfl, h⟩ <;> exact lt_irrefl k h
  have hpair_m : Measurable[TauCeti.Probability.blockSigma witnessCoord S]
      (fun ω : WitnessOmega ↦ (ω (k, 0), ω (k, 1))) :=
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := witnessCoord) (S := S) (i := (k, 0))
      (Or.inl rfl)).prodMk (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := witnessCoord) (S := S) (i := (k, 1)) (Or.inr rfl))
  have := isFiniteMeasure_trim (μ := witnessMeasure) (witnessFiltration.le k)
  have hce := condExp_indep_eq (TauCeti.Probability.blockSigma_le _ fun p _ ↦
      witnessCoord_measurable p) (witnessFiltration.le k)
    (stronglyMeasurable_comp_fintype hpair_m G)
    (TauCeti.Probability.indep_blockSigma_of_disjoint
      witnessCoord_iIndepFun witnessCoord_measurable hdisj)
  have hmap_eq : witnessMeasure.map (fun ω : WitnessOmega ↦ (ω (k, 0), ω (k, 1))) =
      witnessCoinMeasure.prod witnessCoinMeasure :=
    witnessMeasure_def ▸ Measure.infinitePi_map_eval_prod (by intro h; cases h)
  have hint : ∫ ω, G (ω (k, 0), ω (k, 1)) ∂witnessMeasure = 0 := by
    have him := integral_map (μ := witnessMeasure)
      ((witnessCoord_measurable (k, 0)).prodMk (witnessCoord_measurable (k, 1))).aemeasurable
      (show AEStronglyMeasurable G (witnessMeasure.map (fun ω : WitnessOmega ↦
        (ω (k, 0), ω (k, 1)))) from hmap_eq ▸ Integrable.of_finite.aestronglyMeasurable)
    change ∫ y, G y ∂(witnessMeasure.map (fun ω : WitnessOmega ↦ (ω (k, 0), ω (k, 1)))) =
      ∫ ω, G (ω (k, 0), ω (k, 1)) ∂witnessMeasure at him
    rw [hmap_eq, integral_fintype Integrable.of_finite, Fintype.sum_prod_type] at him
    have hreal : ∀ a b : Fin 2,
        (witnessCoinMeasure.prod witnessCoinMeasure).real {(a, b)} = 1 / 4 := fun a b ↦ by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
        witnessCoinMeasure_apply_singleton, witnessCoinMeasure_apply_singleton]; norm_num
    rw [← him]; simp_rw [hreal, ← Finset.smul_sum]; rw [hsum, smul_zero]
  filter_upwards [hce] with ω hω; rw [hω, hint]; rfl

private def witnessNoiseVec (k : ℕ) (c : Fin 4) (ω : WitnessOmega) : EuclideanSpace ℝ (Fin 2) :=
  radSign (ω (k, c)) • EuclideanSpace.single 0 1

private def prefixCoins (k : ℕ) (ω : WitnessOmega) : Fin k × Fin 4 → Fin 2 := fun q ↦ ω (q.1.1, q.2)

private lemma prefixCoins_meas (k : ℕ) : Measurable[witnessFiltration k] (prefixCoins k) :=
  @Measurable.of_eval WitnessOmega (Fin k × Fin 4) (fun _ ↦ Fin 2) (witnessFiltration k) _
    (prefixCoins k) fun q : Fin k × Fin 4 ↦ TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := witnessCoord) (S := {p : ℕ × Fin 4 | p.1 < k}) (i := (q.1.1, q.2)) q.1.2

private def witnessTrajFinite (ηu ηw ηLam α : ℝ) :
    ∀ k : ℕ, (Fin k × Fin 4 → Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (EuclideanSpace.single 0 1, 0, -EuclideanSpace.single 0 1)
  | k + 1, x =>
    let s := witnessTrajFinite ηu ηw ηLam α k (fun q ↦ x (q.1.castSucc, q.2))
    let n₀ := radSign (x (Fin.last k, 0)) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
    let n₁ := radSign (x (Fin.last k, 1)) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
    (s.1 - ηLam • ((s.1 + n₀) + α • (((s.1 - s.2.1) + n₁) - ((s.1 - s.2.2) + n₁))),
     s.2.1 - ηw • witnessBlockPartition.embed (x (Fin.last k, 3))
       (witnessBlockPartition.proj (x (Fin.last k, 3))
         ((Real.cos (s.2.1.ofLp 0) • EuclideanSpace.single 0 1 + n₀) + α • ((s.2.1 - s.1) + n₁))),
     s.2.2 - (α * ηu) • witnessBlockPartition.embed (x (Fin.last k, 2))
       (witnessBlockPartition.proj (x (Fin.last k, 2)) ((s.2.2 - s.1) + n₁)))

private lemma witness_traj_grad_props (k : ℕ) (c : Fin 4) (hc : c = 0 ∨ c = 1)
    (F₀ : (Fin k × Fin 4 → Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G g : WitnessOmega → EuclideanSpace ℝ (Fin 2))
    (hG : ∀ ω, G ω = F₀ (prefixCoins k ω)) (hg : ∀ ω, g ω = G ω + witnessNoiseVec k c ω) :
    StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord
      ({p : ℕ × Fin 4 | p.1 < k} ∪ {(k, 0), (k, 1)})] g ∧ MemLp g 2 witnessMeasure ∧
      witnessMeasure[g | witnessFiltration k] =ᵐ[witnessMeasure] G ∧
      witnessMeasure[fun ω ↦ ‖g ω - G ω‖ ^ 2 | witnessFiltration k] ≤ᵐ[witnessMeasure]
        fun _ ↦ (1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) := by
  have hG_eq : G = fun ω ↦ F₀ (prefixCoins k ω) := funext hG
  have hg_eq : g = fun ω ↦ G ω + witnessNoiseVec k c ω := funext hg
  have hm_f := stronglyMeasurable_comp_fintype (prefixCoins_meas k) F₀
  have hlp_f : MemLp G 2 witnessMeasure := hG_eq ▸ memLp_comp_fintype
    ((prefixCoins_meas k).mono (witnessFiltration.le k) le_rfl) F₀
  have hm_n : StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord
      ({p : ℕ × Fin 4 | p.1 < k} ∪ {(k, 0), (k, 1)})] (witnessNoiseVec k c) :=
    stronglyMeasurable_comp_fintype (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := witnessCoord) (i := (k, c)) (Or.inr (hc.elim (· ▸ Or.inl rfl) (· ▸ Or.inr rfl))))
      (fun b ↦ radSign b • EuclideanSpace.single 0 1)
  have hlp_n : MemLp (witnessNoiseVec k c) 2 witnessMeasure := memLp_comp_fintype
    (witnessCoord_measurable (k, c)) (fun b ↦ radSign b • EuclideanSpace.single 0 1)
  have hn_ce : witnessMeasure[witnessNoiseVec k c | witnessFiltration k] =ᵐ[witnessMeasure] 0 := by
    rcases hc with rfl | rfl
    · exact condExp_comp_pairCoins k (fun q ↦ radSign q.1 • EuclideanSpace.single 0 1)
        (by simp [Fin.sum_univ_two, radSign_def])
    · exact condExp_comp_pairCoins k (fun q ↦ radSign q.2 • EuclideanSpace.single 0 1)
        (by simp [Fin.sum_univ_two, radSign_def])
  have hg_int := memLp_one_iff_integrable.1 (hlp_f.mono_exponent one_le_two)
  have hadd := condExp_add hg_int (memLp_one_iff_integrable.1 (hlp_n.mono_exponent one_le_two))
    (witnessFiltration k)
  have hg_ce := condExp_of_stronglyMeasurable (witnessFiltration.le k) (hG_eq ▸ hm_f) hg_int
  have hce : witnessMeasure[g | witnessFiltration k] =ᵐ[witnessMeasure] G := by
    filter_upwards [hadd, hn_ce] with ω hω₁ hω₂
    rw [hg_eq]; change witnessMeasure[G + witnessNoiseVec k c | witnessFiltration k] ω = G ω
    rw [hω₁, Pi.add_apply, hg_ce, hω₂, Pi.zero_apply, add_zero]
  have h1 : (fun ω ↦ ‖g ω - G ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
    rw [hg ω, add_sub_cancel_left, witnessNoiseVec, norm_smul, PiLp.norm_single, norm_one,
      mul_one, Real.norm_eq_abs, sq_abs, radSign_sq]
  refine ⟨hg_eq ▸ (hG_eq ▸ (hm_f.mono (TauCeti.Probability.blockSigma_mono
      Set.subset_union_left))).add hm_n, hg_eq ▸ hlp_f.add hlp_n, hce, ?_⟩
  rw [h1, condExp_const (witnessFiltration.le k) (1 : ℝ)]
  exact Filter.Eventually.of_forall fun _ ↦ by norm_num

/-- Concrete stochastic `ScaleBiOIterate` trajectory on `EuclideanSpace ℝ (Fin 2)` over
`(WitnessOmega, witnessMeasure, witnessFiltration)` with `J = 2` blocks, minibatch `B = 1`, and
positive noise variances `σ₁ = 1, σ₂ = 1` for arbitrary nonnegative step parameters. -/
def witnessScaleBiOIterate (ηu ηw ηLam α : ℝ)
    (hηu : 0 ≤ ηu) (hηw : 0 ≤ ηw) (hηLam : 0 ≤ ηLam) (hα : 0 ≤ α) :
    ScaleBiOIterate witnessMeasure witnessFiltration witnessL₁ witnessL₂ 2 1
      (fun j ↦ EuclideanSpace ℝ {i : Fin 2 // id i = j})
      (fun j ↦ EuclideanSpace ℝ {i : Fin 2 // id i = j}) :=
  let F := witnessTrajFinite ηu ηw ηLam α; let S := fun k ω ↦ F k (prefixCoins k ω)
  let t0 := fun k ω ↦ (S k ω).1 + witnessNoiseVec k 0 ω
  let t1 := fun k ω ↦
    Real.cos ((S k ω).2.1.ofLp 0) • EuclideanSpace.single 0 1 + witnessNoiseVec k 0 ω
  let t2 := fun k ω ↦ ((S k ω).1 - (S k ω).2.1) + witnessNoiseVec k 1 ω
  let t3 := fun k ω ↦ ((S k ω).2.1 - (S k ω).1) + witnessNoiseVec k 1 ω
  let t4 := fun k ω ↦ ((S k ω).1 - (S k ω).2.2) + witnessNoiseVec k 1 ω
  let t5 := fun k ω ↦ ((S k ω).2.2 - (S k ω).1) + witnessNoiseVec k 1 ω
  have hunif : ∀ k (d : Fin 4) (c : Fin 2),
      witnessMeasure.real {ω | ω (k, d) = c} = 1 / ((2 : ℕ) : ℝ) := fun k d c ↦ by
    have hm := Measure.map_apply (μ := witnessMeasure) (witnessCoord_measurable (k, d))
      (measurableSet_singleton c)
    change (witnessMeasure.map (fun ω : WitnessOmega ↦ ω (k, d))) {c} =
      witnessMeasure {ω | ω (k, d) = c} at hm
    rw [witnessMeasure_def, Measure.infinitePi_map_eval] at hm
    rw [Measure.real, witnessMeasure_def, ← hm, witnessCoinMeasure_apply_singleton]; norm_num
  have hind : ∀ k (d : Fin 4), d ≠ 0 → d ≠ 1 →
      Indep (MeasurableSpace.comap (fun ω : WitnessOmega ↦ ω (k, d)) ⊤)
        (TauCeti.Probability.blockSigma witnessCoord
          ({p : ℕ × Fin 4 | p.1 < k} ∪ {(k, 0), (k, 1)})) witnessMeasure := fun k d hd0 hd1 ↦
    (show MeasurableSpace.comap (fun ω : WitnessOmega ↦ ω (k, d)) ⊤ =
        TauCeti.Probability.blockSigma witnessCoord {(k, d)} by
      rw [TauCeti.Probability.blockSigma_def, iSup_singleton]; rfl) ▸
      TauCeti.Probability.indep_blockSigma_of_disjoint witnessCoord_iIndepFun
        witnessCoord_measurable (by rw [Set.disjoint_singleton_left]; simp [hd0, hd1])
  have huncorr : ∀ k, witnessMeasure[fun ω ↦ ⟪witnessNoiseVec k 0 ω, witnessNoiseVec k 1 ω⟫ |
      witnessFiltration k] =ᵐ[witnessMeasure] 0 := fun k ↦ condExp_comp_pairCoins k
    (fun q ↦ ⟪radSign q.1 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
      radSign q.2 • EuclideanSpace.single 0 1⟫) (by simp [Fin.sum_univ_two, radSign_def])
  have hgf1 : ∀ l w, gradFst witnessL₁ l w = l := fun l w ↦ (grad_witness_formulas l w).1
  have hgs1 : ∀ l w, gradSnd witnessL₁ l w = Real.cos (w.ofLp 0) • EuclideanSpace.single 0 1 :=
    fun l w ↦ (grad_witness_formulas l w).2.1
  have hgf2 : ∀ l w, gradFst witnessL₂ l w = l - w := fun l w ↦ (grad_witness_formulas l w).2.2.1
  have hgs2 : ∀ l w, gradSnd witnessL₂ l w = w - l := fun l w ↦ (grad_witness_formulas l w).2.2.2
  have h0 := fun k ↦ witness_traj_grad_props k 0 (Or.inl rfl) (fun x ↦ (F k x).1) _
    (t0 k) (fun _ ↦ by simp [hgf1, S]) (fun _ ↦ by simp [t0, hgf1])
  have h1 := fun k ↦ witness_traj_grad_props k 0 (Or.inl rfl)
    (fun x ↦ Real.cos ((F k x).2.1.ofLp 0) • EuclideanSpace.single 0 1) _ (t1 k)
    (fun _ ↦ by simp [hgs1, S]) (fun _ ↦ by simp [t1, hgs1])
  have h2 := fun k ↦ witness_traj_grad_props k 1 (Or.inr rfl) (fun x ↦ (F k x).1 - (F k x).2.1)
    _ (t2 k) (fun _ ↦ by simp [hgf2, S]) (fun _ ↦ by simp [t2, hgf2])
  have h3 := fun k ↦ witness_traj_grad_props k 1 (Or.inr rfl) (fun x ↦ (F k x).2.1 - (F k x).1)
    _ (t3 k) (fun _ ↦ by simp [hgs2, S]) (fun _ ↦ by simp [t3, hgs2])
  have h4 := fun k ↦ witness_traj_grad_props k 1 (Or.inr rfl) (fun x ↦ (F k x).1 - (F k x).2.2)
    _ (t4 k) (fun _ ↦ by simp [hgf2, S]) (fun _ ↦ by simp [t4, hgf2])
  have h5 := fun k ↦ witness_traj_grad_props k 1 (Or.inr rfl) (fun x ↦ (F k x).2.2 - (F k x).1)
    _ (t5 k) (fun _ ↦ by simp [hgs2, S]) (fun _ ↦ by simp [t5, hgs2])
  let pm k := (prefixCoins_meas k).mono (witnessFiltration.le k) le_rfl
  { hJ := by decide, hB := by decide, partU := witnessBlockPartition
    partW := witnessBlockPartition, ηu, ηw, ηLam, α, hηu, hηw, hηLam, hα, σ₁ := 1, σ₂ := 1
    hσ₁ := zero_le_one, hσ₂ := zero_le_one, lam := fun k ω ↦ (S k ω).1
    w := fun k ω ↦ (S k ω).2.1, u := fun k ω ↦ (S k ω).2.2
    jIdx := fun k ω ↦ ω (k, 2), rIdx := fun k ω ↦ ω (k, 3)
    𝒢_data := fun k ↦
      TauCeti.Probability.blockSigma witnessCoord ({p : ℕ × Fin 4 | p.1 < k} ∪ {(k, 0), (k, 1)})
    gData_ge := fun _ ↦ TauCeti.Probability.blockSigma_mono Set.subset_union_left
    gData_le := fun _ ↦ TauCeti.Probability.blockSigma_le _ fun p _ ↦ witnessCoord_measurable p
    g₁Fst := t0, g₁Snd := t1, g₂FstW := t2, g₂SndW := t3, g₂FstU := t4, g₂SndU := t5
    u_step := fun _ _ ↦ rfl, w_step := fun _ _ ↦ rfl, lam_step := fun _ _ ↦ rfl
    lam_adapted := fun k ↦ stronglyMeasurable_comp_fintype (prefixCoins_meas k) fun x ↦ (F k x).1
    w_adapted := fun k ↦ stronglyMeasurable_comp_fintype (prefixCoins_meas k) fun x ↦ (F k x).2.1
    u_adapted := fun k ↦ stronglyMeasurable_comp_fintype (prefixCoins_meas k) fun x ↦ (F k x).2.2
    lam_memLp := fun k ↦ memLp_comp_fintype (pm k) fun x ↦ (F k x).1
    w_memLp := fun k ↦ memLp_comp_fintype (pm k) fun x ↦ (F k x).2.1
    u_memLp := fun k ↦ memLp_comp_fintype (pm k) fun x ↦ (F k x).2.2
    g₁Fst_meas := (h0 · |>.1), g₁Snd_meas := (h1 · |>.1), g₂FstW_meas := (h2 · |>.1)
    g₂SndW_meas := (h3 · |>.1), g₂FstU_meas := (h4 · |>.1), g₂SndU_meas := (h5 · |>.1)
    g₁Fst_memLp := (h0 · |>.2.1), g₁Snd_memLp := (h1 · |>.2.1), g₂FstW_memLp := (h2 · |>.2.1)
    g₂SndW_memLp := (h3 · |>.2.1), g₂FstU_memLp := (h4 · |>.2.1), g₂SndU_memLp := (h5 · |>.2.1)
    jIdx_meas := fun k ↦ witnessCoord_measurable (k, 2)
    rIdx_meas := fun k ↦ witnessCoord_measurable (k, 3)
    jIdx_unif := fun k c ↦ hunif k 2 c, rIdx_unif := fun k c ↦ hunif k 3 c
    jIdx_indep := fun k ↦ hind k 2 (by decide) (by decide)
    rIdx_indep := fun k ↦ hind k 3 (by decide) (by decide)
    g₁Fst_unbiased := (h0 · |>.2.2.1), g₁Snd_unbiased := (h1 · |>.2.2.1)
    g₂FstW_unbiased := (h2 · |>.2.2.1), g₂SndW_unbiased := (h3 · |>.2.2.1)
    g₂FstU_unbiased := (h4 · |>.2.2.1), g₂SndU_unbiased := (h5 · |>.2.2.1)
    g₁Fst_var := (h0 · |>.2.2.2), g₁Snd_var := (h1 · |>.2.2.2), g₂FstW_var := (h2 · |>.2.2.2)
    g₂SndW_var := (h3 · |>.2.2.2), g₂FstU_var := (h4 · |>.2.2.2), g₂SndU_var := (h5 · |>.2.2.2)
    g₁Fst_g₂FstW_uncorr := fun k ↦ by simpa [t0, t2, hgf1, hgf2] using huncorr k
    g₁Fst_g₂FstU_uncorr := fun k ↦ by simpa [t0, t4, hgf1, hgf2] using huncorr k
    g₁Snd_g₂SndW_uncorr := fun k ↦ by simpa [t1, t3, hgs1, hgs2] using huncorr k }

/-- Combined joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying
`ScaleBiOAssumptions`, `BilevelBoundedBelow`, non-constant `lowerOpt`, and existence of a
`ScaleBiOIterate` with `σ₁ = σ₂ = 1` and `J = 2` blocks for any `ηu, ηw, ηLam, α ≥ 0`. -/
theorem witness_joint_nonvacuity {ηu ηw ηLam α : ℝ}
    (hηu : 0 ≤ ηu) (hηw : 0 ≤ ηw) (hηLam : 0 ≤ ηLam) (hα : 0 ≤ α) :
    ScaleBiOAssumptions witnessL₁ witnessL₂ 1 1 2 0 1 ∧
      BilevelBoundedBelow witnessL₁ witnessL₂ ∧
      lowerOpt witnessL₂ (EuclideanSpace.single 0 1) ≠ lowerOpt witnessL₂ 0 ∧
      Nonempty (ScaleBiOIterate witnessMeasure witnessFiltration witnessL₁ witnessL₂ 2 1
        (fun j ↦ EuclideanSpace ℝ {i : Fin 2 // id i = j})
        (fun j ↦ EuclideanSpace ℝ {i : Fin 2 // id i = j})) := by
  refine ⟨witnessL₁_L₂_assumptions, witnessL₁_L₂_boundedBelow, ?_,
    ⟨witnessScaleBiOIterate ηu ηw ηLam α hηu hηw hηLam hα⟩⟩
  rw [lowerOpt_witnessL₂, lowerOpt_witnessL₂]; intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp at h0

end JointBilevelAndStochasticWitness

section ErrataCounterexamples

/-- Linear outer validation objective `L₁(λ, w) = -λ_0` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratumUnboundedL₁ (lam _w : EuclideanSpace ℝ (Fin 1)) : ℝ := -(lam.ofLp 0)

/-- Defining formula for `erratumUnboundedL₁`. -/
private lemma erratumUnboundedL₁_def (lam w : EuclideanSpace ℝ (Fin 1)) :
    erratumUnboundedL₁ lam w = -(lam.ofLp 0) := by rfl

/-- Strongly convex quadratic inner objective `L₂(λ, w) = (1 / 2) * ‖w‖^2` on `Fin 1`. -/
def erratumUnboundedL₂ (_lam w : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- Defining formula for `erratumUnboundedL₂`. -/
private lemma erratumUnboundedL₂_def (lam w : EuclideanSpace ℝ (Fin 1)) :
    erratumUnboundedL₂ lam w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by rfl

private lemma erratumUnboundedL₂_regularity :
    TauCeti.HasLipschitzGrad 1 (prodEval erratumUnboundedL₂) (fun z ↦ WithLp.toLp 2 (0, z.snd)) ∧
      TauCeti.HasLipschitzHessian 0 (prodEval erratumUnboundedL₂) ∧
      ∀ l : EuclideanSpace ℝ (Fin 1), StrongConvexOn Set.univ 1 (erratumUnboundedL₂ l) := by
  obtain ⟨hsm, hh⟩ := coupledQuad_regularity (E := EuclideanSpace ℝ (Fin 1)) 0
  have hf : (prodEval fun l w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w - (0 : ℝ) • l‖ ^ 2) =
      prodEval erratumUnboundedL₂ := by ext z; simp [prodEval_def, erratumUnboundedL₂_def]
  have hg : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      WithLp.toLp 2 (-((0 : ℝ) • (z.snd - (0 : ℝ) • z.fst)), z.snd - (0 : ℝ) • z.fst)) =
      fun z ↦ WithLp.toLp 2 (0, z.snd) := by ext z; apply (WithLp.equiv 2 _).injective; simp
  rw [show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, hf, hg] at hsm; rw [hf] at hh
  exact ⟨hsm, hh, fun _ ↦ (show (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w - 0‖ ^ 2) =
      erratumUnboundedL₂ _ by ext w; simp [erratumUnboundedL₂_def]) ▸
    strongConvexOn_half_norm_sub_sq 0⟩

/-- **Erratum 1 counterexample (`acl_latex.tex:380-390`)**: without `BilevelBoundedBelow`,
`erratumUnboundedL₁` and `erratumUnboundedL₂` satisfy `ScaleBiOAssumptions` yet `‖∇ℒ(λ)‖^2 = 1`
identically, so the expected ergodic squared hypergradient norm equals `1` for all `K ≥ 1`. -/
theorem erratum_unbounded_bilevelObj_counterexample :
    ScaleBiOAssumptions erratumUnboundedL₁ erratumUnboundedL₂ 0 0 1 0 1 ∧
      ¬ BilevelBoundedBelow erratumUnboundedL₁ erratumUnboundedL₂ ∧
      (∀ l : EuclideanSpace ℝ (Fin 1),
        ‖gradient (bilevelObj erratumUnboundedL₁ erratumUnboundedL₂) l‖ ^ 2 = 1) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (lam : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) {K : ℕ}, 1 ≤ K →
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          ∫ ω, ‖gradient (bilevelObj erratumUnboundedL₁ erratumUnboundedL₂) (lam k ω)‖ ^ 2 ∂μ =
            1 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let φ := -(p₀.comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))).comp (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap))
  have h2 := erratumUnboundedL₂_regularity
  have h1 : TauCeti.HasLipschitzGrad 0 (prodEval erratumUnboundedL₁)
      (fun _ ↦ WithLp.toLp 2 (-EuclideanSpace.single 0 1, 0)) :=
    ⟨le_rfl, fun _ ↦ (φ.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [prodEval_def, erratumUnboundedL₁_def, φ, p₀])).congr_fderiv
      (by ext v; simp [φ, p₀, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]),
      fun _ _ ↦ by simp⟩
  have hass : ScaleBiOAssumptions erratumUnboundedL₁ erratumUnboundedL₂ 0 0 1 0 1 :=
    ⟨le_rfl, le_rfl, zero_le_one, le_rfl, zero_lt_one, (show prodEval erratumUnboundedL₁ = ⇑φ by
        ext z; simp [prodEval_def, erratumUnboundedL₁_def, φ, p₀]) ▸ φ.contDiff,
      fun _ _ _ ↦ by simp [erratumUnboundedL₁_def], (funext h1.gradient_eq).symm ▸ h1,
      (funext h2.1.gradient_eq).symm ▸ h2.1, h2.2.1, h2.2.2⟩
  have hlow0 : ∀ l : EuclideanSpace ℝ (Fin 1), lowerOpt erratumUnboundedL₂ l = 0 := fun l ↦ by
    rw [lowerOpt_eq_iff_gradSnd_eq_zero hass l 0]
    simpa [h2.1.gradient_eq] using
      (gradient_prodEval_snd (h2.1.differentiable (WithLp.toLp 2 (l, 0)))).symm
  have hbil : bilevelObj erratumUnboundedL₁ erratumUnboundedL₂ = fun l ↦ -(l.ofLp 0) := by
    ext l; simp [bilevelObj_def, hlow0, erratumUnboundedL₁_def]
  have hgn : ∀ l : EuclideanSpace ℝ (Fin 1),
      ‖gradient (bilevelObj erratumUnboundedL₁ erratumUnboundedL₂) l‖ ^ 2 = 1 := fun l ↦ by
    have hfd : HasFDerivAt (bilevelObj erratumUnboundedL₁ erratumUnboundedL₂)
        (innerSL ℝ (-EuclideanSpace.single 0 (1 : ℝ))) l :=
      hbil ▸ ((-p₀).hasFDerivAt (x := l)).congr_fderiv
        (by ext v; simp [p₀, EuclideanSpace.inner_single_left])
    rw [(Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd).gradient, norm_neg,
      PiLp.norm_single, norm_one, one_pow]
  refine ⟨hass, ?_, hgn, fun {Ω} _ μ _ lam {K} hK ↦ by
    simp [hgn, (Nat.cast_ne_zero (R := ℝ)).2 (Nat.one_le_iff_ne_zero.1 hK)]⟩
  rw [bilevelBoundedBelow_iff]; rintro ⟨M, hM⟩
  have hval := hM ((1 - M) • EuclideanSpace.single 0 1); rw [hbil] at hval; simp at hval; linarith

/-- Outer validation objective `L₁(λ, w) = (1 / 2) * ‖λ‖^2` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratumSharedPopL₁ (lam _w : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖lam‖ ^ 2

/-- Defining formula for `erratumSharedPopL₁`. -/
private lemma erratumSharedPopL₁_def (lam w : EuclideanSpace ℝ (Fin 1)) :
    erratumSharedPopL₁ lam w = (1 / 2 : ℝ) * ‖lam‖ ^ 2 := by rfl

/-- Sample training loss `(1 / 2) * ‖w‖^2 + radSign ξ * λ_0 * sin(w_0)` on `Fin 1`. -/
def erratumSharedSampleL₂ (ξ : Fin 2) (lam w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + radSign ξ * lam.ofLp 0 * Real.sin (w.ofLp 0)

/-- Defining formula for `erratumSharedSampleL₂`. -/
theorem erratumSharedSampleL₂_def (ξ : Fin 2) (lam w : EuclideanSpace ℝ (Fin 1)) :
    erratumSharedSampleL₂ ξ lam w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + radSign ξ * lam.ofLp 0 * Real.sin (w.ofLp 0) := by rfl

/-- **Erratum 2 counterexample (`acl_latex.tex:825-828`)**: under a shared training minibatch
(`B = 1`), all standing regularity, unbiasedness, individual variance (`σ₁ = 0, σ₂ = 1`), and
validation-training uncorrelatedness assumptions hold at `w₀ = (π/2)` and `u₀ = (-π/2)`, yet the
outer gradient noise second moment is `4 * α^2 > (σ₁^2 + 2 * α^2 * σ₂^2) / B = 2 * α^2`. -/
theorem erratum_sharedBatch_variance_counterexample {α : ℝ} (hα : 0 < α) :
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 2)
    let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-(Real.pi / 2))
    let e₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let e₂w : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ξ ↦
      gradient (fun l ↦ erratumSharedSampleL₂ ξ l w₀) 0 - gradFst erratumUnboundedL₂ 0 w₀
    let e₂u : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ξ ↦
      gradient (fun l ↦ erratumSharedSampleL₂ ξ l u₀) 0 - gradFst erratumUnboundedL₂ 0 u₀
    ScaleBiOAssumptions erratumSharedPopL₁ erratumUnboundedL₂ 0 1 1 0 1 ∧
      (∀ lam w, ∫ ξ, erratumSharedSampleL₂ ξ lam w ∂witnessCoinMeasure =
        erratumUnboundedL₂ lam w) ∧
      witnessCoinMeasure[e₁ | (⊥ : MeasurableSpace (Fin 2))] =ᵐ[witnessCoinMeasure] 0 ∧
      witnessCoinMeasure[e₂w | (⊥ : MeasurableSpace (Fin 2))] =ᵐ[witnessCoinMeasure] 0 ∧
      witnessCoinMeasure[e₂u | (⊥ : MeasurableSpace (Fin 2))] =ᵐ[witnessCoinMeasure] 0 ∧
      (witnessCoinMeasure[fun ξ ↦ ‖e₁ ξ‖ ^ 2 | (⊥ : MeasurableSpace (Fin 2))] ≤ᵐ[witnessCoinMeasure]
        fun _ ↦ (0 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) ∧
      (witnessCoinMeasure[fun ξ ↦ ‖e₂w ξ‖ ^ 2 |
        (⊥ : MeasurableSpace (Fin 2))] ≤ᵐ[witnessCoinMeasure]
        fun _ ↦ (1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) ∧
      (witnessCoinMeasure[fun ξ ↦ ‖e₂u ξ‖ ^ 2 |
        (⊥ : MeasurableSpace (Fin 2))] ≤ᵐ[witnessCoinMeasure]
        fun _ ↦ (1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) ∧
      witnessCoinMeasure[fun ξ ↦ ⟪e₁ ξ, e₂w ξ⟫ |
        (⊥ : MeasurableSpace (Fin 2))] =ᵐ[witnessCoinMeasure] 0 ∧
      witnessCoinMeasure[fun ξ ↦ ⟪e₁ ξ, e₂u ξ⟫ |
        (⊥ : MeasurableSpace (Fin 2))] =ᵐ[witnessCoinMeasure] 0 ∧
      ∫ ξ, ‖e₁ ξ + α • (e₂w ξ - e₂u ξ)‖ ^ 2 ∂witnessCoinMeasure = 4 * α ^ 2 ∧
      ((0 : ℝ) ^ 2 + 2 * α ^ 2 * (1 : ℝ) ^ 2) / ((1 : ℕ) : ℝ) <
        ∫ ξ, ‖e₁ ξ + α • (e₂w ξ - e₂u ξ)‖ ^ 2 ∂witnessCoinMeasure := by
  intro w₀ u₀ e₁ e₂w e₂u
  let π₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap
  have h1 : TauCeti.HasLipschitzGrad 1 (prodEval erratumSharedPopL₁)
      (fun z ↦ WithLp.toLp 2 (z.fst, 0)) :=
    (show (prodEval fun l (_ : EuclideanSpace ℝ (Fin 1)) ↦ ‖l‖ ^ 2 / 2) =
      prodEval erratumSharedPopL₁ by ext z; simp [prodEval_def, erratumSharedPopL₁_def]; ring) ▸
      hasLipschitzGrad_prodEval_fst_only (H₂ := EuclideanSpace ℝ (Fin 1))
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1)))
  have h2 := erratumUnboundedL₂_regularity
  have hgf2 : ∀ y : EuclideanSpace ℝ (Fin 1), gradFst erratumUnboundedL₂ 0 y = 0 := fun y ↦ by
    simpa [h2.1.gradient_eq] using
      (gradient_prodEval_fst (h2.1.differentiable (WithLp.toLp 2 (0, y)))).symm
  have hgs : ∀ (ξ : Fin 2) (y : EuclideanSpace ℝ (Fin 1)),
      gradient (fun l ↦ erratumSharedSampleL₂ ξ l y) 0 =
        (radSign ξ * Real.sin (y.ofLp 0)) • EuclideanSpace.single 0 1 := fun ξ y ↦ by
    let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let L := (radSign ξ * Real.sin (y.ofLp 0)) • p₀
    have hfd : HasFDerivAt (fun l ↦ erratumSharedSampleL₂ ξ l y)
        (innerSL ℝ ((radSign ξ * Real.sin (y.ofLp 0)) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) 0 :=
      ((L.hasFDerivAt (x := 0)).const_add ((1 / 2 : ℝ) * ‖y‖ ^ 2) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [erratumSharedSampleL₂_def, L, p₀]; ring)
        ).congr_fderiv (by ext v; simp [L, p₀, EuclideanSpace.inner_single_left, mul_assoc])
    exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd).gradient
  have he₂w_eq : ∀ ξ, e₂w ξ = radSign ξ • EuclideanSpace.single 0 1 := fun ξ ↦ by
    simp [e₂w, w₀, hgs, hgf2]
  have he₂u_eq : ∀ ξ, e₂u ξ = (-radSign ξ) • EuclideanSpace.single 0 1 := fun ξ ↦ by
    simp [e₂u, u₀, hgs, hgf2]
  have hrad : ∀ (c : ℝ) (_ : c ^ 2 = 1) (g : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ ξ, g ξ = (c * radSign ξ) • EuclideanSpace.single 0 1) →
      witnessCoinMeasure[g | (⊥ : MeasurableSpace (Fin 2))] =ᵐ[witnessCoinMeasure] 0 ∧
      witnessCoinMeasure[fun ξ ↦ ‖g ξ‖ ^ 2 | (⊥ : MeasurableSpace (Fin 2))] ≤ᵐ[witnessCoinMeasure]
        fun _ ↦ (1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) := fun c hc g hg ↦ by
    have hgf : g = fun ξ ↦ (c * radSign ξ) • EuclideanSpace.single 0 1 := funext hg
    refine ⟨by rw [condExp_bot, hgf]; exact Filter.EventuallyEq.of_eq (funext fun _ ↦ by
                simp_rw [mul_comm c, ← smul_eq_mul, smul_assoc]
                rw [integral_smul_const, integral_radSign_witnessCoinMeasure, zero_smul]; rfl),
      by rw [condExp_bot]; exact Filter.Eventually.of_forall fun _ ↦ by
           simp_rw [hgf, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
             mul_pow, hc, radSign_sq]; norm_num⟩
  have htot : ∫ ξ, ‖e₁ ξ + α • (e₂w ξ - e₂u ξ)‖ ^ 2 ∂witnessCoinMeasure = 4 * α ^ 2 := by
    have hpt : ∀ ξ, ‖e₁ ξ + α • (e₂w ξ - e₂u ξ)‖ ^ 2 = 4 * α ^ 2 := fun ξ ↦ by
      rw [show e₁ ξ + α • (e₂w ξ - e₂u ξ) = (2 * α * radSign ξ) • EuclideanSpace.single 0 1 by
          rw [show e₁ ξ = 0 from rfl, zero_add, he₂w_eq, he₂u_eq, neg_smul, sub_neg_eq_add,
            ← two_smul ℝ, smul_smul, smul_smul]; ring_nf,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
        show (2 * α * radSign ξ) ^ 2 = 4 * α ^ 2 * radSign ξ ^ 2 by ring, radSign_sq, mul_one]
    simp_rw [hpt]; simp
  refine ⟨⟨le_rfl, zero_le_one, zero_le_one, le_rfl, zero_lt_one,
      (show prodEval erratumSharedPopL₁ = fun z ↦ (1 / 2 : ℝ) * ‖π₁ z‖ ^ 2 by
        ext z; simp [prodEval_def, erratumSharedPopL₁_def, π₁]) ▸
        contDiff_const.mul ((contDiff_norm_sq ℝ).comp π₁.contDiff),
      fun _ _ _ ↦ by simp [erratumSharedPopL₁_def], (funext h1.gradient_eq).symm ▸ h1,
      (funext h2.1.gradient_eq).symm ▸ h2.1, h2.2.1, h2.2.2⟩,
    fun lam w ↦ by rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [Measure.real,
      witnessCoinMeasure_apply_singleton, erratumSharedSampleL₂_def, erratumUnboundedL₂_def,
      radSign_def]; ring,
    by rw [condExp_bot]; simp [e₁]; rfl,
    (hrad 1 (by norm_num) e₂w fun ξ ↦ by simpa using he₂w_eq ξ).1,
    (hrad (-1) (by norm_num) e₂u fun ξ ↦ by simpa using he₂u_eq ξ).1,
    by rw [condExp_bot]; exact Filter.Eventually.of_forall fun _ ↦ by simp [e₁],
    (hrad 1 (by norm_num) e₂w fun ξ ↦ by simpa using he₂w_eq ξ).2,
    (hrad (-1) (by norm_num) e₂u fun ξ ↦ by simpa using he₂u_eq ξ).2,
    by rw [condExp_bot]; simp [e₁]; rfl, by rw [condExp_bot]; simp [e₁]; rfl, htot,
    by rw [htot]; linarith [sq_pos_of_pos hα]⟩

/-- Inner-variance term from the fourth line of the final display in Appendix D
(`acl_latex.tex:1020`):
`(8 * K^b) * (80 * ℓ^2 * η₀ * K^(2*c) * K^(-2*a) * σ₂^2 / (7 * μ₂ * B * K^(b - a - c)))`. -/
def appendixDInnerVarTerm (ℓ η₀ μ₂ σ₂ : ℝ) (B K : ℕ) (a b c : ℝ) : ℝ :=
  (8 * (K : ℝ) ^ b) *
    (80 * ℓ ^ 2 * η₀ * (K : ℝ) ^ (2 * c) * (K : ℝ) ^ (-(2 * a)) * σ₂ ^ 2 /
      (7 * μ₂ * (B : ℝ) * (K : ℝ) ^ (b - a - c)))

/-- Defining formula for `appendixDInnerVarTerm`. -/
theorem appendixDInnerVarTerm_def (ℓ η₀ μ₂ σ₂ : ℝ) (B K : ℕ) (a b c : ℝ) :
    appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ B K a b c =
      (8 * (K : ℝ) ^ b) *
        (80 * ℓ ^ 2 * η₀ * (K : ℝ) ^ (2 * c) * (K : ℝ) ^ (-(2 * a)) * σ₂ ^ 2 /
          (7 * μ₂ * (B : ℝ) * (K : ℝ) ^ (b - a - c))) := by rfl

private lemma appendixDInnerVarTerm_eq_rpow (ℓ η₀ μ₂ σ₂ : ℝ) {B K : ℕ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hμ₂ : 0 < μ₂) (a b c : ℝ) :
    appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ B K a b c =
      (640 * ℓ ^ 2 * η₀ * σ₂ ^ 2 / (7 * μ₂ * (B : ℝ))) * (K : ℝ) ^ (3 * c - a) := by
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hK)
  have hBne : (B : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.succ_le_iff.1 hB)).ne'
  rw [appendixDInnerVarTerm_def]
  have hnum : (K : ℝ) ^ b * (K : ℝ) ^ (2 * c) * (K : ℝ) ^ (-(2 * a)) / (K : ℝ) ^ (b - a - c) =
      (K : ℝ) ^ (3 * c - a) := by
    rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos, ← Real.rpow_sub hKpos]; congr 1; ring
  rw [← hnum]; field_simp [hBne, hμ₂.ne', (Real.rpow_pos_of_pos hKpos _).ne']; ring

/-- **Erratum 3 evaluation (`acl_latex.tex:1012, 1020-1025`)**: at the printed exponents
`(a, b, c) = (4 / 7, 5 / 7, 1 / 7)`, `appendixDInnerVarTerm` scales as `K ^ (-1 / 7)` rather than
`K ^ (-2 / 7)` and exceeds `M / K ^ (2 / 7)` for arbitrarily large `M` when `ℓ, η₀, μ₂, σ₂ > 0`
and `B = 1`, whereas `(a, b, c) = (5 / 7, 5 / 7, 1 / 7)` achieves exact `K ^ (-2 / 7)` scaling. -/
theorem erratum_appendixD_exponent_evaluation :
    (∀ (ℓ η₀ μ₂ σ₂ : ℝ) {B K : ℕ}, 1 ≤ B → 1 ≤ K → 0 < μ₂ →
      appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ B K (4 / 7) (5 / 7) (1 / 7) =
        (640 * ℓ ^ 2 * η₀ * σ₂ ^ 2 / (7 * μ₂ * (B : ℝ))) / (K : ℝ) ^ (1 / 7 : ℝ) ∧
      appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ B K (5 / 7) (5 / 7) (1 / 7) =
        (640 * ℓ ^ 2 * η₀ * σ₂ ^ 2 / (7 * μ₂ * (B : ℝ))) / (K : ℝ) ^ (2 / 7 : ℝ)) ∧
    ∀ {ℓ η₀ μ₂ σ₂ : ℝ}, 0 < ℓ → 0 < η₀ → 0 < μ₂ → 0 < σ₂ →
      ∀ M : ℝ, ∃ K : ℕ, 1 ≤ K ∧
        M / (K : ℝ) ^ (2 / 7 : ℝ) <
          appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ 1 K (4 / 7) (5 / 7) (1 / 7) := by
  refine ⟨fun ℓ η₀ μ₂ σ₂ {B K} hB hK hμ₂ ↦ ?_, fun {ℓ η₀ μ₂ σ₂} hℓ hη₀ hμ₂ hσ₂ M ↦ ?_⟩
  · have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    exact ⟨by rw [appendixDInnerVarTerm_eq_rpow ℓ η₀ μ₂ σ₂ hB hK hμ₂,
        show (3 : ℝ) * (1 / 7) - 4 / 7 = -(1 / 7 : ℝ) by norm_num, Real.rpow_neg hKnn]; ring,
      by rw [appendixDInnerVarTerm_eq_rpow ℓ η₀ μ₂ σ₂ hB hK hμ₂,
        show (3 : ℝ) * (1 / 7) - 5 / 7 = -(2 / 7 : ℝ) by norm_num, Real.rpow_neg hKnn]; ring⟩
  · set C : ℝ := 640 * ℓ ^ 2 * η₀ * σ₂ ^ 2 / (7 * μ₂ * ((1 : ℕ) : ℝ))
    have hCpos : 0 < C := by positivity
    let R : ℝ := max 1 (M / C + 1); have hR1 : 1 ≤ R := le_max_left _ _
    obtain ⟨K, hKR⟩ := exists_nat_ge (R ^ (7 : ℕ))
    have hK1 : 1 ≤ K := by exact_mod_cast ((one_le_pow₀ hR1).trans hKR : (1 : ℝ) ≤ (K : ℝ))
    have hKpos : 0 < (K : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hK1)
    have hK17 : R ≤ (K : ℝ) ^ (1 / 7 : ℝ) := by
      have hle := Real.rpow_le_rpow (by positivity) hKR (by norm_num : (0 : ℝ) ≤ 1 / 7)
      rw [← Real.rpow_natCast R 7, ← Real.rpow_mul (zero_le_one.trans hR1)] at hle
      norm_num at hle; exact hle
    refine ⟨K, hK1, ?_⟩
    rw [appendixDInnerVarTerm_eq_rpow ℓ η₀ μ₂ σ₂ le_rfl hK1 hμ₂,
      show (3 : ℝ) * (1 / 7) - 4 / 7 = -(1 / 7 : ℝ) by norm_num,
      div_lt_iff₀ (Real.rpow_pos_of_pos hKpos _)]
    calc M < C * (K : ℝ) ^ (1 / 7 : ℝ) := ((div_lt_iff₀' hCpos).1 (lt_of_lt_of_le
        (lt_add_one (M / C)) (le_max_right _ _))).trans_le (mul_le_mul_of_nonneg_left hK17
          hCpos.le)
      _ = C * (K : ℝ) ^ (-(1 / 7 : ℝ)) * (K : ℝ) ^ (2 / 7 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hKpos]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2406_19976
