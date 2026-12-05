/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.KNR
public import Papers.arxiv_2402_10810.LowRankMDP
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Intended-Domain Joint Non-Vacuity Witnesses (`T = 2`)

Constructs non-degenerate `T = 2` continuous-state Gaussian KNR and 2-state/2-action Low-Rank MDP
witnesses showing that all hypotheses of `knr_main_regret_and_violation_prob` and
`lowRank_main_regret_and_violation_prob` are jointly satisfiable:

* `Papers.arxiv_2402_10810.exists_nontrivial_knr_main_thm_instance`: `T = 2` continuous-state
  Gaussian KNR witness (`d_S = d = d_ψ = H = 1`, `σ = 1`, `δ = 1 / 2`, `Γ = 1`).
* `Papers.arxiv_2402_10810.exists_empty_knrConfidenceSet_at_one`: witnesses that on the same
  Gaussian rollout, `knrConfidenceSet ... 1 ((200 : ℝ) • e₀, 0) = ∅`, showing why the confidence
  membership guard on `hWAlg_mem` and `hopt` is required for `T ≥ 2`.
* `Papers.arxiv_2402_10810.exists_nontrivial_lowRank_main_thm_instance`: `T = 2` Low-Rank MDP
  witness (`S = A = Bool`, `ν = Measure.count`, `d = H = 2`, `δ = 1 / 2`, `Γ = 1 / 2`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory BigOperators InnerProductSpace
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10810

section ConditionalProbabilityHelpers

private lemma condExpKernel_bot_eq {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ω : Ω) :
    condExpKernel μ (⊥ : MeasurableSpace Ω) ω = μ := by
  ext B hB
  have hconst : ∀ y : Ω, condExpKernel μ ⊥ y B = condExpKernel μ ⊥ ω B := fun y ↦ by
    rcases MeasurableSpace.measurableSet_bot_iff.1 ((condExpKernel μ ⊥).measurable_coe hB
      (measurableSet_singleton _)) with h0 | h1
    · exfalso; exact (h0 ▸ rfl : ω ∈ (∅ : Set Ω))
    · have hy : y ∈ (Set.univ : Set Ω) := Set.mem_univ y; rw [← h1] at hy; exact hy
  have h1 := congrArg (fun m : Measure Ω ↦ m B) (condExpKernel_comp_trim (μ := μ) bot_le).symm
  rw [Measure.bind_apply hB (condExpKernel μ ⊥).measurable.aemeasurable] at h1
  simp_rw [hconst] at h1
  have hprob : @IsProbabilityMeasure Ω ⊥ (μ.trim bot_le) :=
    ⟨by rw [trim_measurableSet_eq bot_le MeasurableSet.univ, measure_univ]⟩
  rw [@MeasureTheory.lintegral_const Ω ⊥ (μ.trim bot_le) _,
    @measure_univ Ω ⊥ (μ.trim bot_le) hprob, mul_one] at h1; exact h1.symm

private lemma hasCondSubgaussianMGF_bot_gaussian_fst {w : EuclideanSpace ℝ (Fin 1)}
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    let Ω₀ := EuclideanSpace ℝ (Fin 1)
    let μ₀ : Measure Ω₀ := multivariateGaussian 0 1
    HasCondSubgaussianMGF (mΩ := inferInstance) ⊥ bot_le (fun ω : Ω₀ × Ω₀ ↦ ⟪w, ω.1⟫_ℝ)
      (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) (μ₀.prod μ₀) := by
  intro Ω₀ μ₀
  have hw0 : w 0 ^ 2 = 1 := by simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
    (show ‖w‖ ^ 2 = 1 from by rw [mem_sphere_zero_iff_norm.1 hw, one_pow])
  have hmp0 : MeasurePreserving (fun y : Ω₀ ↦ y 0) μ₀ (gaussianReal 0 1) := by
    dsimp only [μ₀]
    simpa [Matrix.one_apply_eq, Real.toNNReal_one] using
      measurePreserving_eval_multivariateGaussian
        (μ := (0 : Ω₀)) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        Matrix.PosDef.one.posSemidef (i := (0 : Fin 1))
  have hmp : MeasurePreserving (fun ω : Ω₀ × Ω₀ ↦ ω.1 0) (μ₀.prod μ₀) (gaussianReal 0 1) :=
    hmp0.comp measurePreserving_fst
  have hinn (t : ℝ) (ω : Ω₀ × Ω₀) :
      Real.exp (t * ⟪w, ω.1⟫_ℝ) = Real.exp ((t * w 0) * ω.1 0) := by
    simp [PiLp.inner_apply]; ring_nf
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [condExpKernel_comp_trim bot_le, show (fun ω : Ω₀ × Ω₀ ↦ Real.exp (t * ⟪w, ω.1⟫_ℝ)) =
      (fun y : ℝ ↦ Real.exp ((t * w 0) * y)) ∘ (fun ω : Ω₀ × Ω₀ ↦ ω.1 0) from funext (hinn t)]
    exact hmp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (t * w 0))
  · refine ae_of_all _ fun ω' t ↦ ?_
    rw [condExpKernel_bot_eq (μ := μ₀.prod μ₀) ω']
    have hmgf : mgf (fun ω : Ω₀ × Ω₀ ↦ ⟪w, ω.1⟫_ℝ) (μ₀.prod μ₀) t =
        mgf (fun y : ℝ ↦ y) (gaussianReal 0 1) (t * w 0) := by
      simp only [mgf]
      have hcoord : Measurable (fun ω : Ω₀ × Ω₀ ↦ ω.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst
      rw [← hmp.map_eq, integral_map hcoord.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((t * w 0) * x)).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ (hinn t))
    rw [hmgf, congr_fun mgf_fun_id_gaussianReal (t * w 0)]
    dsimp only
    rw [show 0 * (t * w 0) + ((1 : ℝ≥0) : ℝ) * (t * w 0) ^ 2 / 2 =
      ((⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 by simp [mul_pow, hw0]]
    exact le_rfl

private lemma hasCondSubgaussianMGF_prod_snd_gaussian {w : EuclideanSpace ℝ (Fin 1)}
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    let Ω₀ := EuclideanSpace ℝ (Fin 1)
    let μ₀ : Measure Ω₀ := multivariateGaussian 0 1
    HasCondSubgaussianMGF (mΩ := inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω₀ × Ω₀ → Ω₀) inferInstance)
      measurable_fst.comap_le (fun ω : Ω₀ × Ω₀ ↦ ⟪w, ω.2⟫_ℝ)
      (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) (μ₀.prod μ₀) := by
  intro Ω₀ μ₀
  have hw0 : w 0 ^ 2 = 1 := by simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
    (show ‖w‖ ^ 2 = 1 from by rw [mem_sphere_zero_iff_norm.1 hw, one_pow])
  have hmp0 : MeasurePreserving (fun y : Ω₀ ↦ y 0) μ₀ (gaussianReal 0 1) := by
    dsimp only [μ₀]
    simpa [Matrix.one_apply_eq, Real.toNNReal_one] using
      measurePreserving_eval_multivariateGaussian
        (μ := (0 : Ω₀)) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        Matrix.PosDef.one.posSemidef (i := (0 : Fin 1))
  have hmp : MeasurePreserving (fun ω : Ω₀ × Ω₀ ↦ ω.2 0) (μ₀.prod μ₀) (gaussianReal 0 1) :=
    hmp0.comp measurePreserving_snd
  have hinn (t : ℝ) (ω : Ω₀ × Ω₀) :
      Real.exp (t * ⟪w, ω.2⟫_ℝ) = Real.exp ((t * w 0) * ω.2 0) := by
    simp [PiLp.inner_apply]; ring_nf
  have hint (t : ℝ) : Integrable (fun ω : Ω₀ × Ω₀ ↦ Real.exp (t * ⟪w, ω.2⟫_ℝ)) (μ₀.prod μ₀) := by
    rw [show (fun ω : Ω₀ × Ω₀ ↦ Real.exp (t * ⟪w, ω.2⟫_ℝ)) =
      (fun y : ℝ ↦ Real.exp ((t * w 0) * y)) ∘ (fun ω : Ω₀ × Ω₀ ↦ ω.2 0) from funext (hinn t)]
    exact hmp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (t * w 0))
  refine Kernel.HasSubgaussianMGF.of_rat
    (by rw [condExpKernel_comp_trim measurable_fst.comap_le]; exact hint) fun q ↦ ?_
  let f : Ω₀ × Ω₀ → ℝ := fun ω ↦ Real.exp ((q : ℝ) * ⟪w, ω.2⟫_ℝ)
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap (Prod.snd : Ω₀ × Ω₀ → Ω₀) inferInstance]
      f := by
    have hcont : Continuous fun y : Ω₀ ↦ Real.exp ((q : ℝ) * ⟪w, y⟫_ℝ) := by fun_prop
    exact hcont.stronglyMeasurable.comp_measurable (comap_measurable Prod.snd)
  have hind : Indep (MeasurableSpace.comap (Prod.snd : Ω₀ × Ω₀ → Ω₀) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω₀ × Ω₀ → Ω₀) inferInstance) (μ₀.prod μ₀) :=
    (indepFun_prod (measurable_id : Measurable (id : Ω₀ → Ω₀)) measurable_id).symm
  have hce := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le hf_sm hind
  have htrim := StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable measurable_fst.comap_le
    stronglyMeasurable_condExp stronglyMeasurable_const hce
  filter_upwards [condExp_ae_eq_trim_integral_condExpKernel measurable_fst.comap_le (hint q),
    htrim] with ω' h1 h2
  have hmgf_eq : mgf (fun ω : Ω₀ × Ω₀ ↦ ⟪w, ω.2⟫_ℝ)
      (condExpKernel (μ₀.prod μ₀)
        (MeasurableSpace.comap (Prod.fst : Ω₀ × Ω₀ → Ω₀) inferInstance) ω') q =
      ∫ ω, f ω ∂(μ₀.prod μ₀) := h1.symm.trans h2
  have hcoord : Measurable (fun ω : Ω₀ × Ω₀ ↦ ω.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_snd
  have hint_eq : ∫ ω, f ω ∂(μ₀.prod μ₀) =
      mgf (fun y : ℝ ↦ y) (gaussianReal 0 1) ((q : ℝ) * w 0) := by
    simp only [mgf]
    rw [← hmp.map_eq, integral_map hcoord.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (((q : ℝ) * w 0) * x)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ (hinn q))
  rw [hmgf_eq, hint_eq, congr_fun mgf_fun_id_gaussianReal ((q : ℝ) * w 0)]
  dsimp only
  rw [show 0 * ((q : ℝ) * w 0) + ((1 : ℝ≥0) : ℝ) * ((q : ℝ) * w 0) ^ 2 / 2 =
    ((⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) : ℝ) * (q : ℝ) ^ 2 / 2 by simp [mul_pow, hw0]]
  exact le_rfl

private lemma condExpKernel_prod_fst_map_fintype {α β : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂((μ.prod ν).trim measurable_fst.comap_le),
      (condExpKernel (μ.prod ν)
        (MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance) ω).map Prod.snd = ν := by
  have hind : Indep (MeasurableSpace.comap (Prod.snd : α × β → β) inferInstance)
      (MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance) (μ.prod ν) :=
    (indepFun_prod (measurable_id : Measurable (id : α → α)) measurable_id).symm
  have hpt : ∀ x : β, ∀ᵐ ω ∂((μ.prod ν).trim measurable_fst.comap_le),
      ((condExpKernel (μ.prod ν)
        (MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance) ω).map Prod.snd).real {x} =
        ν.real {x} := fun x ↦ by
    have hs_snd : @MeasurableSet (α × β)
        (MeasurableSpace.comap (Prod.snd : α × β → β) inferInstance) (Prod.snd ⁻¹' {x}) :=
      ⟨{x}, measurableSet_singleton x, rfl⟩
    have hs_m : MeasurableSet (Prod.snd ⁻¹' {x} : Set (α × β)) :=
      measurable_snd (measurableSet_singleton x)
    have h1 := condExpKernel_ae_eq_trim_condExp (μ := μ.prod ν) measurable_fst.comap_le hs_m
    have hsm : StronglyMeasurable[MeasurableSpace.comap (Prod.snd : α × β → β) inferInstance]
        ((Prod.snd ⁻¹' {x} : Set (α × β)).indicator fun _ ↦ (1 : ℝ)) :=
      (stronglyMeasurable_const (b := (1 : ℝ))).indicator hs_snd
    have hce := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le hsm hind
    have hval : (∫ p, (Prod.snd ⁻¹' {x} : Set (α × β)).indicator (fun _ ↦ (1 : ℝ)) p
        ∂(μ.prod ν)) = ν.real {x} := by
      rw [integral_indicator hs_m, setIntegral_const, smul_eq_mul, mul_one]
      simp only [Measure.real]
      congr 1
      exact (measurePreserving_snd (μ := μ) (ν := ν)).measure_preimage
        (measurableSet_singleton x).nullMeasurableSet
    rw [hval] at hce
    have htrim := StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable measurable_fst.comap_le
      stronglyMeasurable_condExp stronglyMeasurable_const hce
    filter_upwards [h1, htrim] with ω hω₁ hω₂
    rw [Measure.real, Measure.map_apply measurable_snd (measurableSet_singleton x)]
    exact hω₁.trans hω₂
  filter_upwards [ae_all_iff.2 hpt] with ω hω
  refine Measure.ext_of_singleton fun x ↦ ?_
  have h1 : ((condExpKernel (μ.prod ν)
      (MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance) ω).map Prod.snd) {x} ≠ ⊤ :=
    measure_ne_top _ _
  have h2 : ν {x} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2]
  exact congrArg ENNReal.ofReal (hω x)

private def twoStepFiltration (Ω₀ : Type*) [MeasurableSpace Ω₀] :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω₀ × Ω₀)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap (Prod.fst : Ω₀ × Ω₀ → Ω₀) inferInstance
    | _ + 2 => inferInstance
  mono' i j hij := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · omega
    · exact le_rfl
    · exact measurable_fst.comap_le
    · omega
    · omega
    · exact le_rfl
  le' n := by rcases n with _ | _ | n <;> simp [measurable_fst.comap_le]

end ConditionalProbabilityHelpers

section KNRNonVacuity

/-- **Intended-Domain Joint Non-Vacuity Theorem (`T = 2`)**: continuous-state Gaussian KNR witness
satisfying every hypothesis of `knr_main_regret_and_violation_prob` at `T = 2`. -/
theorem exists_nontrivial_knr_main_thm_instance :
    let Ω₀ := EuclideanSpace ℝ (Fin 1)
    let Ω := Ω₀ × Ω₀
    ∃ (μ : ProbabilityMeasure Ω)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
      (WStar : Matrix (Fin 1) (Fin 1) ℝ)
      (ϕ : Ω₀ × Bool → Ω₀) (hϕ : Measurable ϕ)
      (ψ : Fin 1 → Ω₀ × Bool → Ω₀)
      (f g : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ)
      (mSlater mStar : MixedPolicy Ω₀ Bool 1)
      (saHist : ℕ → Fin 1 → Ω → Ω₀ × Bool)
      (sNext ε : ℕ → Fin 1 → Ω → Ω₀)
      (WAlg : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ)
      (πAlg : ℕ → Ω → MarkovPolicy Ω₀ Bool 1)
      (q u : Ω → ℕ → WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 1 × Fin 1) × ℝ))),
      let PStar := knrEpisodicKernel 1 WStar hϕ 1; let ΨS := mixedKernelEmbedding PStar ψ mSlater 0
      let ΨStar := mixedKernelEmbedding PStar ψ mStar 0
      WStar ≠ 0 ∧ ‖WStar‖ ≤ 1 ∧ (∀ p, ‖ϕ p‖ ≤ 1) ∧ (∀ h, StronglyMeasurable (ψ h)) ∧
      (∀ h p, ‖ψ h p‖ ≤ 1) ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 f ∧ ConvexOn ℝ Set.univ g ∧
      LipschitzWith 1 g ∧ g ΨS < 0 ∧ g ΨStar = 0 ∧ f ΨStar < f ΨS ∧
      IsMinOn f {x ∈ visitationSet PStar ψ 0 | g x ≤ 0} ΨStar ∧
      slaterMultiplierBound f g ΨS ΨStar ≤ 1 ∧
      (∀ τ (h : Fin 1), Measurable[ℱ (τ * 1 + h.1)] (saHist τ h)) ∧
      (∀ τ (h : Fin 1), Measurable[ℱ (τ * 1 + h.1 + 1)] (ε τ h)) ∧
      (∀ τ (h : Fin 1), ∀ w ∈ Metric.sphere (0 : Ω₀) 1,
        HasCondSubgaussianMGF (ℱ (τ * 1 + h.1)) (ℱ.le _) (fun ω ↦ ⟪w, ε τ h ω⟫_ℝ)
          (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) (μ : Measure Ω)) ∧
      (∀ τ (h : Fin 1) ω, sNext τ h ω = WStar.toEuclideanLin (ϕ (saHist τ h ω)) + ε τ h ω) ∧
      (∀ t < 2, ∀ ω,
        WStar ∈ knrConfidenceSet (max (1 ^ 2) 1) ϕ saHist sNext
          (knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)) t ω →
        WAlg t ω ∈ knrConfidenceSet (max (1 ^ 2) 1) ϕ saHist sNext
          (knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)) t ω) ∧
      (∀ t < 2, ∀ h : Fin 1, ∀ᵐ ω ∂(μ : Measure _).trim (ℱ.le (t * 1)),
        (condExpKernel (μ : Measure _) (ℱ (t * 1)) ω).map (saHist t h) =
          stageVisitation PStar (πAlg t ω) 0 h) ∧
      (∀ ω, IsOPDODualTraj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) (1 * √1)) f g
        1 2 (fun _ ↦ opdoDualRadius 1 / (opdoDualGradBound (1 * √1) (|g 0| + 1 * √1) * √2))
        (fun t ↦ kernelEmbedding (knrEpisodicKernel 1 (WAlg t ω) hϕ 1) ψ (πAlg t ω) 0)
        (q ω) (u ω)) ∧
      (∀ t < 2, ∀ ω,
        knrEpisodicKernel 1 WStar hϕ 1 ∈ knrKernelConfidenceSet 1 (max (1 ^ 2) 1) hϕ 1 saHist
          sNext (knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)) t ω →
        ∀ (π : MarkovPolicy Ω₀ Bool 1) (P : EpisodicKernel Ω₀ Bool 1),
          P ∈ knrKernelConfidenceSet 1 (max (1 ^ 2) 1) hϕ 1 saHist sNext
            (knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)) t ω →
        valueFun (knrEpisodicKernel 1 (WAlg t ω) hϕ 1) (πAlg t ω)
            (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ) 0 0 ≤
          valueFun P π (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ)
            0 0) := by
  classical
  let Ω₀ := EuclideanSpace ℝ (Fin 1); let Ω := Ω₀ × Ω₀; let E := EuclideanSpace ℝ (Fin 1 × Fin 1)
  let e0 : Ω₀ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let WStar : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let μ₀ : Measure Ω₀ := multivariateGaussian 0 1
  let μ : ProbabilityMeasure Ω := ⟨μ₀.prod μ₀, inferInstance⟩
  let ℱ := twoStepFiltration Ω₀
  let ϕ : Ω₀ × Bool → Ω₀ := fun sa ↦ (if sa.2 then (1 : ℝ) else -1) • e0
  have hϕ : Measurable ϕ := ((measurable_of_countable
    fun b : Bool ↦ if b then (1 : ℝ) else -1).comp measurable_snd).smul_const e0
  let ψ : Fin 1 → Ω₀ × Bool → Ω₀ := fun _ ↦ ϕ; let PStar := knrEpisodicKernel 1 WStar hϕ 1
  let πDet (b : Bool) : MarkovPolicy Ω₀ Bool 1 :=
    ⟨fun _ ↦ Kernel.const Ω₀ (Measure.dirac b), fun _ ↦ inferInstance⟩
  let f : E → ℝ := fun x ↦ x (0, 0); let g : E → ℝ := fun x ↦ -x (0, 0) - 1 / 2
  let mSlater := (πDet true).toMixed
  let mStar := (πDet false).toMixed.mix (3 / 4) (by norm_num) (by norm_num) mSlater
  let q₀ := dualTriple (WithLp.toLp 2 fun _ : Fin 1 × Fin 1 ↦ (-1 : ℝ)) 0 0
  let D : Set E := Metric.closedBall 0 (1 * √1)
  let η := opdoDualRadius 1 / (opdoDualGradBound (1 * √1) (|g 0| + 1 * √1) * √2)
  let q_const := opdoDualRun D f g 1 (fun _ ↦ η) (fun _ ↦ kernelEmbedding PStar ψ (πDet true) 0) q₀
  let b₁ : Bool := decide (((q_const 1).fst + (q_const 1).snd.fst) (0, 0) ≤ 0)
  let πAlg : ℕ → Ω → MarkovPolicy Ω₀ Bool 1 := fun t _ ↦ if t = 0 then πDet true else πDet b₁
  let saHist : ℕ → Fin 1 → Ω → Ω₀ × Bool := fun τ _ _ ↦ (0, if τ = 0 then true else b₁)
  let ε : ℕ → Fin 1 → Ω → Ω₀ := fun τ _ ω ↦ if τ = 0 then ω.1 else if τ = 1 then ω.2 else 0
  let sNext : ℕ → Fin 1 → Ω → Ω₀ :=
    fun τ h ω ↦ WStar.toEuclideanLin (ϕ (saHist τ h ω)) + ε τ h ω
  let Rmax := knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)
  let WAlg : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ω ↦ if WStar ∈ knrConfidenceSet (max (1 ^ 2) 1) ϕ saHist sNext Rmax t ω then WStar else 0
  let q ω := opdoDualRun D f g 1 (fun _ ↦ η)
    (fun t ↦ kernelEmbedding (knrEpisodicKernel 1 (WAlg t ω) hϕ 1) ψ (πAlg t ω) 0) q₀
  have hϕ_bd p : ‖ϕ p‖ ≤ 1 := by
    have he0 : ‖e0‖ = 1 := by rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; simp [e0]
    dsimp only [ϕ]; rw [norm_smul, he0, mul_one]; cases p.2 <;> norm_num
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, show g x - g y = -(x - y) (0, 0) by
      dsimp only [g]; rw [WithLp.ofLp_sub, Pi.sub_apply]; ring, abs_neg]
    exact PiLp.norm_apply_le (x - y) (0, 0)
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; dsimp only [f]
    rw [← Pi.sub_apply, ← WithLp.ofLp_sub]; exact PiLp.norm_apply_le (x - y) (0, 0)
  have hvis_det (P' : EpisodicKernel Ω₀ Bool 1) (b : Bool) :
      stageVisitation P' (πDet b) 0 0 = Measure.dirac ((0 : Ω₀), b) := by
    rw [stageVisitation_def, Fin.val_zero, stageStateMeasure_zero]
    change Measure.dirac (0 : Ω₀) ⊗ₘ Kernel.const Ω₀ (Measure.dirac b) = Measure.dirac (0, b)
    rw [Measure.compProd_const, Measure.dirac_prod_dirac]
  have hdet_emb (P' : EpisodicKernel Ω₀ Bool 1) (b : Bool) :
      (kernelEmbedding P' ψ (πDet b) 0) (0, 0) = if b then 1 else -1 := by
    simp only [kernelEmbedding_def, blockVec_apply, hvis_det]
    rw [integral_dirac' _ (0, b) hϕ.stronglyMeasurable]
    cases b <;> [change ((-1 : ℝ) • e0) 0 = -1; change ((1 : ℝ) • e0) 0 = 1] <;> simp [e0]; rfl
  have hemb_indep (P' : EpisodicKernel Ω₀ Bool 1) (b : Bool) :
      kernelEmbedding P' ψ (πDet b) 0 = kernelEmbedding PStar ψ (πDet b) 0 := by
    ext ⟨h, j⟩; fin_cases h; fin_cases j; simp [hdet_emb]
  have hf_slater : f (mixedKernelEmbedding PStar ψ mSlater 0) = 1 := by simp [f, mSlater, hdet_emb]
  have hg_slater : g (mixedKernelEmbedding PStar ψ mSlater 0) = -3 / 2 := by
    simp [g, mSlater, hdet_emb]; norm_num
  have hf_star : f (mixedKernelEmbedding PStar ψ mStar 0) = -1 / 2 := by
    simp [f, mStar, mSlater, hdet_emb]; norm_num
  have hD_bd x (hx : x ∈ D) : ‖x‖ ≤ 1 * √1 := mem_closedBall_zero_iff.1 hx
  have hg_bd x (hx : x ∈ D) : |g x| ≤ |g 0| + 1 * √1 := by
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0), hD_bd x hx,
      show |g x - g 0| ≤ ‖x‖ by simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul x 0]
  choose u hu using fun ω ↦ exists_isOPDODualTraj_opdoDualRun ⟨0, by simp [D]⟩ f g hD_bd hg_bd
    (bddAbove_restrictedConjugate_of_lipschitz f hf_lip hD_bd)
    (bddAbove_perspConj_of_lipschitz g hg_lip hD_bd) (Γ := 1) 2 (fun _ ↦ η)
    (fun t ↦ kernelEmbedding (knrEpisodicKernel 1 (WAlg t ω) hϕ 1) ψ (πAlg t ω) 0) (q₀ := q₀)
    (mem_doubleDualSet_iff.2 (by
      dsimp only [q₀]; rw [dualTriple_fst, dualTriple_snd_fst, dualTriple_snd_snd]
      exact ⟨le_of_eq_of_le (by rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; simp) le_rfl,
        by simp, le_rfl, by norm_num⟩))
  have hq0 ω : q ω 0 = q₀ := by simp [q]
  have hq1 ω : q ω 1 = q_const 1 := by
    dsimp only [q, q_const]
    rw [opdoDualRun_succ, opdoDualRun_succ, opdoDualRun_zero, opdoDualRun_zero]
    have h0 : kernelEmbedding (knrEpisodicKernel 1 (WAlg 0 ω) hϕ 1) ψ (πAlg 0 ω) 0 =
        kernelEmbedding PStar ψ (πDet true) 0 := by
      simpa [πAlg] using hemb_indep (knrEpisodicKernel 1 (WAlg 0 ω) hϕ 1) true
    rw [h0]
  refine ⟨μ, ℱ, WStar, ϕ, hϕ, ψ, f, g, mSlater, mStar, saHist, sNext, ε, WAlg, πAlg, q, u,
    fun h0 ↦ by simpa [WStar] using congr_fun (congr_fun h0 0) 0, by
      have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff zero_le_one]; intro x
        rw [one_mul]; exact le_of_eq (congrArg norm (by ext _; simp [Matrix.toEuclideanLin]))
      rw [show WStar = (1 / 2 : ℝ) • 1 from rfl, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith, hϕ_bd, fun _ ↦ hϕ.stronglyMeasurable, fun _ ↦ hϕ_bd,
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩, hf_lip,
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [g]; linarith⟩, hg_lip,
    by change g (mixedKernelEmbedding PStar ψ mSlater 0) < 0; linarith [hg_slater],
    by change g (mixedKernelEmbedding PStar ψ mStar 0) = 0
       simp [g, mStar, mSlater, hdet_emb]; norm_num,
    by linarith, fun x ⟨_, hx⟩ ↦ by change f (mixedKernelEmbedding PStar ψ mStar 0) ≤ f x
                                    rw [hf_star]; simp only [g] at hx; simp only [f]; linarith,
    by change slaterMultiplierBound f g (mixedKernelEmbedding PStar ψ mSlater 0)
         (mixedKernelEmbedding PStar ψ mStar 0) ≤ 1
       rw [slaterMultiplierBound_def, hf_slater, hf_star, hg_slater]; norm_num,
    fun _ _ ↦ measurable_const, fun τ h ↦ ?_, fun τ h w hw ↦ ?_, fun _ _ _ ↦ rfl,
    fun t _ ω hmem ↦ by dsimp only [WAlg]; rw [ite_eq_left hmem]; exact hmem,
    fun t _ h ↦ ?_, hu, fun t ht ω _ π _ _ ↦ ?_⟩
  · obtain rfl := Fin.eq_zero h
    rcases τ with _ | _ | τ
    · rw [show (0 : ℕ) * 1 + (0 : Fin 1).1 + 1 = 1 by simp,
        show ε 0 0 = Prod.fst by ext ω; simp [ε]]
      exact comap_measurable (Prod.fst : Ω → Ω₀)
    · rw [show (1 : ℕ) * 1 + (0 : Fin 1).1 + 1 = 2 by simp,
        show ε 1 0 = Prod.snd by ext ω; simp [ε]]
      exact measurable_snd
    · rw [show ε (τ + 2) 0 = fun _ ↦ (0 : Ω₀) by ext ω; simp [ε, show τ + 2 ≠ 1 by omega]]
      exact measurable_const
  · obtain rfl := Fin.eq_zero h
    rcases τ with _ | _ | τ
    · rw [show (0 : ℕ) * 1 + (0 : Fin 1).1 = 0 by simp,
        show (fun ω ↦ ⟪w, ε 0 0 ω⟫_ℝ) = fun ω ↦ ⟪w, ω.1⟫_ℝ by ext ω; simp [ε]]
      exact hasCondSubgaussianMGF_bot_gaussian_fst hw
    · rw [show (1 : ℕ) * 1 + (0 : Fin 1).1 = 1 by simp,
        show (fun ω ↦ ⟪w, ε 1 0 ω⟫_ℝ) = fun ω ↦ ⟪w, ω.2⟫_ℝ by ext ω; simp [ε]]
      exact hasCondSubgaussianMGF_prod_snd_gaussian hw
    · rw [show (fun ω ↦ ⟪w, ε (τ + 2) 0 ω⟫_ℝ) = fun _ ↦ 0 from funext fun ω ↦ by
        simp [ε, show τ + 2 ≠ 1 by omega]]
      have h0 := HasCondSubgaussianMGF.fun_zero (m := ℱ ((τ + 2) * 1 + 0)) (hm := ℱ.le _) (μ := μ)
      exact ⟨fun t ↦ Kernel.HasSubgaussianMGF.integrable_exp_mul h0 t, h0.mgf_le.mono fun _ hω t ↦
        (hω t).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (NNReal.coe_nonneg _) (sq_nonneg t)) zero_le_two))⟩
  · obtain rfl := Fin.eq_zero h
    refine ae_of_all _ fun ω ↦ ?_
    have hconst : saHist t 0 = fun _ ↦ ((0 : Ω₀), if t = 0 then true else b₁) := rfl
    rw [hconst, Measure.map_const, measure_univ, one_smul]
    dsimp only [πAlg]
    split_ifs <;> simp [hvis_det]
  · let θ := (q ω t).fst + (q ω t).snd.fst
    let c : Fin 1 → Ω₀ × Bool → ℝ := fun h p ↦ ⟪blockSlice θ h, ψ h p⟫_ℝ
    have hval (P' : EpisodicKernel Ω₀ Bool 1) (π' : MarkovPolicy Ω₀ Bool 1) :
        valueFun P' π' c 0 0 = ∫ a : Bool, c 0 (0, a) ∂π'.policy 0 0 := by
      rw [valueFun_step P' π' c zero_lt_one]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by simp [qFun_def, kernelEval_def])
    have hc_true : c 0 (0, true) = θ (0, 0) := by
      simp [c, ψ, ϕ, e0, PiLp.inner_apply, blockSlice_apply]
    have hc_false : c 0 (0, false) = -θ (0, 0) := by
      have hfl : (ϕ (0, false)) 0 = -1 := by
        simp only [ϕ]; change ((-1 : ℝ) • e0) 0 = -1; simp [e0]; rfl
      simp [c, ψ, PiLp.inner_apply, blockSlice_apply, hfl]
    have hopt_b : ∀ (b : Bool), (b = decide (θ (0, 0) ≤ 0)) →
        ∀ a : Bool, c 0 (0, b) ≤ c 0 (0, a) := fun b hb a ↦ by
      subst hb
      by_cases hθ : θ (0, 0) ≤ 0 <;> cases a <;> simp [hθ, hc_true, hc_false]; linarith
    have hb_cur : (if t = 0 then true else b₁) = decide (θ (0, 0) ≤ 0) := by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · have hq00 : θ (0, 0) = -1 := by simp [θ, hq0, q₀]
        simp [hq00]
      · simp [θ, hq1, b₁]
    rw [hval, hval]
    have halg : ∫ a : Bool, c 0 (0, a) ∂(πAlg t ω).policy 0 0 =
        c 0 (0, if t = 0 then true else b₁) := by
      have hpol : (πAlg t ω).policy 0 0 = Measure.dirac (if t = 0 then true else b₁) := by
        dsimp only [πAlg]; split_ifs <;> rfl
      rw [hpol, integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
    rw [halg, show c 0 (0, if t = 0 then true else b₁) =
        ∫ _ : Bool, c 0 (0, if t = 0 then true else b₁) ∂π.policy 0 0 by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]]
    exact integral_mono (integrable_const _) Integrable.of_finite fun a ↦ hopt_b _ hb_cur a

/-- Witnesses that on the `T = 2` Gaussian rollout above, the confidence set `knrConfidenceSet` at
`t = 1` is empty at an outlier realization `((200 : ℝ) • e₀, 0)`, showing why the membership guard
`WStar ∈ knrConfidenceSet ...` on `hWAlg_mem` and `hopt` is required for `T ≥ 2`. -/
theorem exists_empty_knrConfidenceSet_at_one :
    let Ω₀ := EuclideanSpace ℝ (Fin 1)
    let e0 : Ω₀ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let WStar : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let ϕ : Ω₀ × Bool → Ω₀ := fun sa ↦ (if sa.2 then (1 : ℝ) else -1) • e0
    let saHist : ℕ → Fin 1 → Ω₀ × Ω₀ → Ω₀ × Bool := fun _ _ _ ↦ (0, true)
    let ε : ℕ → Fin 1 → Ω₀ × Ω₀ → Ω₀ := fun τ _ ω ↦ if τ = 0 then ω.1 else ω.2
    let sNext : ℕ → Fin 1 → Ω₀ × Ω₀ → Ω₀ :=
      fun τ h ω ↦ WStar.toEuclideanLin (ϕ (saHist τ h ω)) + ε τ h ω
    knrConfidenceSet (max (1 ^ 2) 1) ϕ saHist sNext
      (knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)) 1 ((200 : ℝ) • e0, 0) = ∅ := by
  intro Ω₀ e0 WStar ϕ saHist ε sNext
  rw [Set.eq_empty_iff_forall_notMem]
  intro W hW
  obtain ⟨hR, hW1⟩ := mem_knrConfidenceSet_iff.1 hW
  let ω₀ : Ω₀ × Ω₀ := ((200 : ℝ) • e0, 0)
  let Λ := knrGram (max (1 ^ 2) 1) ϕ saHist 1 ω₀
  let W0 := knrRidgeEst (max (1 ^ 2) 1) ϕ saHist sNext 1 ω₀
  have he0 : ‖e0‖ = 1 := by rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; simp [e0]
  have hΛ : Λ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [Λ]
    rw [knrGram_eq_add_sum, Finset.range_one, Finset.sum_singleton, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    ext i j; fin_cases i; fin_cases j
    norm_num [saHist, ϕ, e0, Matrix.vecMulVec_apply]
  have hΛ_inv : Λ⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hΛ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hW0 : W0 = (401 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hsNext00 : sNext 0 0 ω₀ = (401 / 2 : ℝ) • e0 := by
      have hW : WStar.toEuclideanLin (ϕ (saHist 0 0 ω₀)) = (1 / 2 : ℝ) • e0 := by
        ext i; fin_cases i
        change (WStar.toEuclideanLin (ϕ (saHist 0 0 ω₀))) 0 = ((1 / 2 : ℝ) • e0) 0
        rw [PiLp.smul_apply]; simp [WStar, ϕ, saHist, Matrix.toEuclideanLin, e0]
      dsimp only [sNext, ε, ω₀]
      simp only [ite_true]
      rw [hW, ← add_smul]
      norm_num
    dsimp only [W0]
    rw [knrRidgeEst_def, Finset.range_one, Finset.sum_singleton, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, show knrGram (max (1 ^ 2) 1) ϕ saHist 1 ω₀ = Λ
        from rfl, hΛ_inv]
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have h1 : ((401 / 2 : ℝ) • e0).ofLp 0 = 401 / 2 := by
      rw [show ((401 / 2 : ℝ) • e0).ofLp 0 = ((401 / 2 : ℝ) • e0) 0 from rfl, PiLp.smul_apply]
      simp [e0]
    have h2 : (ϕ (saHist 0 0 ω₀)).ofLp 0 = 1 := by simp [ϕ, saHist, e0]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.vecMulVec_apply, hsNext00, h1, h2, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    norm_num
  have hmax : knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2) < 98 := by
    rw [knrMaxRadius_def]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hlog5 : Real.log 5 < 3 := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ zero_le_two h2e 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) (by linarith : (5 : ℝ) < Real.exp 3)
    have hlog3 : Real.log 3 < 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ zero_le_two h2e 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) (by linarith : (3 : ℝ) < Real.exp 2)
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ zero_le_two h2e 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4
    norm_num
    linarith
  have hsqrt_sq : ‖(CFC.sqrt Λ).toEuclideanLin e0‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) (CFC.sqrt Λ) 1 e0
    have hsym : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ := by
      rw [← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg Λ).star_eq]
    have hposΛ : Λ.PosSemidef := by rw [hΛ]; exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
    rw [Matrix.mul_one, hsym] at hq
    conv_lhs at hq =>
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ((CFC.sqrt Λ).toEuclideanLin e0) =
        (CFC.sqrt Λ).toEuclideanLin e0 by ext i; simp [Matrix.toEuclideanLin]]
    conv_rhs at hq => rw [CFC.sqrt_mul_sqrt_self Λ hposΛ.nonneg, hΛ]
    rw [hq, show ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin e0 = (2 : ℝ) • e0 by
      ext i; fin_cases i; simp [Matrix.toEuclideanLin]; rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he0]
    norm_num
  have hop : ‖((W - W0) * Λ).toEuclideanLin e0‖ ≤
      ‖(W - W0) * CFC.sqrt Λ‖ * ‖(CFC.sqrt Λ).toEuclideanLin e0‖ := by
    have hposΛ : Λ.PosSemidef := by rw [hΛ]; exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
    have hfac : ((W - W0) * Λ).toEuclideanLin e0 =
        ((W - W0) * CFC.sqrt Λ).toEuclideanLin ((CFC.sqrt Λ).toEuclideanLin e0) := by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Λ hposΛ.nonneg, ← Matrix.mul_assoc]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2)]
    rw [hfac, Matrix.l2_opNorm_def]
    exact (LinearMap.toContinuousLinearMap ((W - W0) * CFC.sqrt Λ).toEuclideanLin).le_opNorm _
  have hlin_low : (397 / 2 : ℝ) ≤ ‖((W - W0) * Λ).toEuclideanLin e0‖ := by
    have heq : ((W - W0) * Λ).toEuclideanLin e0 =
        (2 : ℝ) • W.toEuclideanLin e0 - (401 / 2 : ℝ) • e0 := by
      have hmat : (W - W0) * Λ = (2 : ℝ) • W - (401 / 2 : ℝ) • 1 := by
        rw [hW0, hΛ]; ext i j; fin_cases i; fin_cases j; simp; ring
      rw [hmat, sub_eq_add_neg, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
        show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e0 = e0 by
          ext i; fin_cases i; simp [Matrix.toEuclideanLin], sub_eq_add_neg]
    have hW_bd : ‖(2 : ℝ) • W.toEuclideanLin e0‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hopW : ‖W.toEuclideanLin e0‖ ≤ ‖W‖ * ‖e0‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (LinearMap.toContinuousLinearMap W.toEuclideanLin).le_opNorm e0
      nlinarith
    have hconst : ‖(401 / 2 : ℝ) • e0‖ = 401 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0, mul_one]
    have htri := norm_sub_le ((2 : ℝ) • W.toEuclideanLin e0) (((W - W0) * Λ).toEuclideanLin e0)
    rw [show (2 : ℝ) • W.toEuclideanLin e0 - ((W - W0) * Λ).toEuclideanLin e0 =
        (401 / 2 : ℝ) • e0 by rw [heq]; abel] at htri
    linarith
  have hsq_le : (397 / 2 : ℝ) ^ 2 ≤
      ‖(W - W0) * CFC.sqrt Λ‖ ^ 2 * ‖(CFC.sqrt Λ).toEuclideanLin e0‖ ^ 2 := by
    calc (397 / 2 : ℝ) ^ 2 ≤ ‖((W - W0) * Λ).toEuclideanLin e0‖ ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hlin_low 2
      _ ≤ (‖(W - W0) * CFC.sqrt Λ‖ * ‖(CFC.sqrt Λ).toEuclideanLin e0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = ‖(W - W0) * CFC.sqrt Λ‖ ^ 2 * ‖(CFC.sqrt Λ).toEuclideanLin e0‖ ^ 2 := mul_pow _ _ 2
  rw [hsqrt_sq] at hsq_le
  nlinarith [show ‖(W - W0) * CFC.sqrt Λ‖ ^ 2 ≤ knrMaxRadius 1 1 1 2 (max (1 ^ 2) 1) 1 (1 / 2)
    from hR]

end KNRNonVacuity

section LowRankNonVacuity

private def witnessParam (pF pT : ℝ) (hp0 : 0 ≤ pF) (hp1 : pF ≤ 1) (hq0 : 0 ≤ pT)
    (hq1 : pT ≤ 1) : LowRankStageParam Bool Bool Measure.count 2 where
  μ s' := if s' then WithLp.toLp 2 ![0, 1] else WithLp.toLp 2 ![1, 0]
  ϕ sa := if sa.2 then WithLp.toLp 2 ![1 - pT, pT] else WithLp.toLp 2 ![1 - pF, pF]
  measurable_μ := Measurable.of_discrete; measurable_ϕ := Measurable.of_discrete
  density_nonneg sa s' := by
    cases sa.2 <;> cases s' <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> linarith
  lintegral_density_eq_one sa := by
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    have hs : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ENNReal.ofReal b + ENNReal.ofReal a = 1 :=
      fun a b ha hb hab ↦ by rw [← ENNReal.ofReal_add hb ha, add_comm b a, hab, ENNReal.ofReal_one]
    cases sa.2 <;> simpa [PiLp.inner_apply, Fin.sum_univ_two] using
      hs _ _ (by linarith) (by assumption) (by ring)
  norm_ϕ_le sa := by
    have hsq : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ‖WithLp.toLp 2 ![1 - p, p]‖ ≤ 1 := fun p _ _ ↦ by
      rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; nlinarith
    cases sa.2 <;> [exact hsq pF hp0 hp1; exact hsq pT hq0 hq1]
  integrable_μ _ _ _ := have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by simp⟩
    Integrable.of_finite
  norm_integral_μ_le g _ hg := by
    rw [show ∫ s, g s • (if s then WithLp.toLp 2 ![(0 : ℝ), 1] else WithLp.toLp 2 ![1, 0])
        ∂Measure.count = WithLp.toLp 2 ![g false, g true] by
      rw [integral_count _]; ext i; fin_cases i <;> simp]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have h0 := (sq_le_sq' (by linarith [(hg false).1]) (hg false).2).trans_eq (one_pow 2)
    have h1 := (sq_le_sq' (by linarith [(hg true).1]) (hg true).2).trans_eq (one_pow 2)
    norm_cast; linarith

private lemma real_true_lowRankStageKernel {pF pT : ℝ} (hp0 : 0 ≤ pF) (hp1 : pF ≤ 1)
    (hq0 : 0 ≤ pT) (hq1 : pT ≤ 1) (s a : Bool) :
    (lowRankStageKernel (witnessParam pF pT hp0 hp1 hq0 hq1) (s, a)).real {true} =
      if a then pT else pF := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by simp⟩
  rw [← integral_indicator_one (measurableSet_singleton true), integral_lowRankStageKernel,
    integral_count _, Fintype.sum_bool]
  cases a <;> simp [witnessParam, PiLp.inner_apply, Fin.sum_univ_two]

/-- **Intended-Domain Joint Non-Vacuity Theorem (`T = 2`)**: concrete non-degenerate Low-Rank MDP
(`S = A = Bool`, `ν = Measure.count`, `d = H = 2`, `T = 2`, `δ = 1 / 2`, `m₀ ≠ m₁`)
satisfying all hypotheses of `lowRank_main_regret_and_violation_prob`. -/
theorem exists_nontrivial_lowRank_main_thm_instance :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (hStd : @StandardBorelSpace Ω m0) (μ : @Measure Ω m0)
      (hProb : @IsProbabilityMeasure Ω m0 μ) (ℱ : Filtration ℕ m0)
      (M : Finset (LowRankStageParam Bool Bool Measure.count 2))
      (mStar : Fin 2 → LowRankStageParam Bool Bool Measure.count 2)
      (PAlg : ℕ → Ω → EpisodicKernel Bool Bool 2) (πAlg : ℕ → Ω → MarkovPolicy Bool Bool 2)
      (Z : ℕ → Fin 2 → Ω → Bool × Bool) (Y : ℕ → Fin 2 → Ω → Bool)
      (mHat : ℕ → Fin 2 → Ω → LowRankStageParam Bool Bool Measure.count 2)
      (ψ : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1))
      (f g : EuclideanSpace ℝ (Fin 2 × Fin 1) → ℝ) (psi' psiStar : EuclideanSpace ℝ (Fin 2 × Fin 1))
      (Γ G_g δ : ℝ) (q u : Ω → ℕ → WithLp 2 (EuclideanSpace ℝ (Fin 2 × Fin 1) ×
        WithLp 2 (EuclideanSpace ℝ (Fin 2 × Fin 1) × ℝ))), M.card = 2 ∧ 0 < Γ ∧ 0 < δ ∧
      (∀ h, mStar h ∈ M) ∧ (∀ i < 2, ∀ h : Fin 2, @Measurable Ω (Measure (Bool × Bool)) (ℱ i) _
        (fun ω ↦ lowRankExploreMeasure (lowRankEpisodicKernel mStar) (πAlg i ω) false h)) ∧
      (∀ i < 2, ∀ h, @Measurable Ω (Bool × Bool) (ℱ (i + 1)) _ (Z i h)) ∧
      (∀ i < 2, ∀ h, @Measurable Ω Bool (ℱ (i + 1)) _ (Y i h)) ∧
      (∀ i < 2, ∀ h : Fin 2, ∀ᵐ ω ∂μ.trim (ℱ.le i),
        (@condExpKernel Ω m0 hStd μ ⟨hProb.measure_univ.trans_lt ENNReal.one_lt_top⟩
          (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) = lowRankExploreMeasure
          (lowRankEpisodicKernel mStar) (πAlg i ω) false h ⊗ₘ lowRankStageKernel (mStar h)) ∧
      (∀ t < 2, ∀ h, IsLowRankStageMLE M (fun i ↦ Z i h) (fun i ↦ Y i h) t (mHat t h)) ∧
      (∀ h, StronglyMeasurable (ψ h)) ∧ (∀ h sa, ‖ψ h sa‖ ≤ 1) ∧ ConvexOn ℝ Set.univ f ∧
      LipschitzWith 1 f ∧ ConvexOn ℝ Set.univ g ∧ LipschitzWith 1 g ∧
      psi' ∈ visitationSet (lowRankEpisodicKernel mStar) ψ false ∧ g psi' < 0 ∧
      psiStar ∈ visitationSet (lowRankEpisodicKernel mStar) ψ false ∧ g psiStar ≤ 0 ∧
      IsMinOn f {x ∈ visitationSet (lowRankEpisodicKernel mStar) ψ false | g x ≤ 0} psiStar ∧
      slaterMultiplierBound f g psi' psiStar ≤ Γ ∧
      (∀ x ∈ Metric.closedBall 0 (1 * Real.sqrt 2), |g x| ≤ G_g) ∧
      (∀ t < 2, ∀ ω, lowRankEpisodicKernel mStar ∈ lowRankConfidenceSet M Z mHat
          (lowRankRadiusSum 2 2 M.card δ) t ω → PAlg t ω ∈ lowRankConfidenceSet M Z mHat
          (lowRankRadiusSum 2 2 M.card δ) t ω) ∧
      (∀ ω, (∀ t < 2, lowRankEpisodicKernel mStar ∈ lowRankConfidenceSet M Z mHat
          (lowRankRadiusSum 2 2 M.card δ) t ω) → IsOPDODualTraj
          (Metric.closedBall 0 (1 * Real.sqrt 2)) f g Γ 2 (fun _ ↦ opdoDualRadius Γ /
            (opdoDualGradBound (1 * Real.sqrt 2) G_g * Real.sqrt 2))
          (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) false) (q ω) (u ω)) ∧
      (∀ t < 2, ∀ ω, lowRankEpisodicKernel mStar ∈ lowRankConfidenceSet M Z mHat
          (lowRankRadiusSum 2 2 M.card δ) t ω → ∀ (π : MarkovPolicy Bool Bool 2)
          (P : EpisodicKernel Bool Bool 2), P ∈ lowRankConfidenceSet M Z mHat
          (lowRankRadiusSum 2 2 M.card δ) t ω → valueFun (PAlg t ω) (πAlg t ω)
          (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ) 0 false ≤
          valueFun P π (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ)
          0 false) := by
  classical
  let m₀ := witnessParam (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let m₁ := witnessParam (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm_ne : m₀ ≠ m₁ := fun h ↦ by
    have := congrArg (fun m ↦ m.ϕ (false, false) 1) h; simp [m₀, m₁, witnessParam] at this
  let M : Finset (LowRankStageParam Bool Bool Measure.count 2) := {m₀, m₁}
  let mStar : Fin 2 → LowRankStageParam Bool Bool Measure.count 2 := fun _ ↦ m₀
  let PStar := lowRankEpisodicKernel mStar
  let π₀ : MarkovPolicy Bool Bool 2 := ⟨fun _ ↦ Kernel.const Bool (Measure.dirac true), fun _ ↦
    inferInstance⟩
  let π' : MarkovPolicy Bool Bool 2 := ⟨fun _ ↦ Kernel.const Bool (Measure.dirac false), fun _ ↦
    inferInstance⟩
  let mChoice (b : Bool) : Fin 2 → LowRankStageParam Bool Bool Measure.count 2 :=
    fun h ↦ if b then m₀ else if h = 0 then m₁ else m₀
  let PChoice (b : Bool) : EpisodicKernel Bool Bool 2 := lowRankEpisodicKernel (mChoice b)
  let πChoice (b : Bool) : MarkovPolicy Bool Bool 2 := if b then π₀ else π'
  let ψ : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) := fun h sa ↦
    WithLp.toLp 2 ![if (if h = 0 then sa.2 else sa.1) then (1 : ℝ) else 0]
  have hψ_bd : ∀ h sa, ‖ψ h sa‖ ≤ 1 := fun h sa ↦ by
    dsimp only [ψ]; rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
    fin_cases h <;> cases sa.1 <;> cases sa.2 <;> norm_num
  have hψ_sm : ∀ h, StronglyMeasurable (ψ h) := fun _ ↦ Measurable.of_discrete.stronglyMeasurable
  let e10 : EuclideanSpace ℝ (Fin 2 × Fin 1) := EuclideanSpace.single (1, 0) 1
  have he10_n : ‖e10‖ = 1 := by rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; simp [e10]
  let f : EuclideanSpace ℝ (Fin 2 × Fin 1) → ℝ := fun x ↦ -x (1, 0)
  let g : EuclideanSpace ℝ (Fin 2 × Fin 1) → ℝ := fun x ↦ x (0, 0) - 1 / 2
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]; dsimp only [f]; rw [neg_sub_neg]
    exact (PiLp.norm_apply_le (y - x) (1, 0)).trans_eq (norm_sub_rev _ _)
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [g, Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
      PiLp.norm_apply_le (x - y) (0, 0)
  have pKern : ∀ (P : EpisodicKernel Bool Bool 2) (π : MarkovPolicy Bool Bool 2),
      kernelEmbedding P ψ π false (0, 0) = (π.policy 0 false).real {true} ∧ kernelEmbedding P ψ π
        false (1, 0) = ∫ a, (P.kernel 0 (false, a)).real {true} ∂π.policy 0 false := fun P π ↦ by
    let pr := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1); constructor
    · have h0 : kernelEmbedding P ψ π false (0, 0) =
          pr (∫ p, ψ 0 p ∂(stageStateMeasure P π false 0 ⊗ₘ π.policy 0)) := by
        rw [kernelEmbedding_def, blockVec_apply, stageVisitation_def]; rfl
      rw [h0, stageStateMeasure_zero, ← pr.integral_comp_comm Integrable.of_finite,
        Measure.integral_compProd Integrable.of_finite, integral_dirac' _ false
        Measurable.of_discrete.stronglyMeasurable, ← integral_indicator_one (measurableSet_singleton
        true)]
      exact integral_congr_ae (ae_of_all _ fun a ↦ by cases a <;> simp [pr, ψ])
    · have h1 : kernelEmbedding P ψ π false (1, 0) =
          pr (∫ p, ψ 1 p ∂(stageStateMeasure P π false 1 ⊗ₘ π.policy 1)) := by
        rw [kernelEmbedding_def, blockVec_apply, stageVisitation_def]; rfl
      have := isProbabilityMeasure_stageStateMeasure P π false (by decide : 1 ≤ 2)
      rw [h1, ← pr.integral_comp_comm Integrable.of_finite, show (fun p ↦ pr (ψ 1 p)) =
        fun p ↦ if p.1 then 1 else 0 from funext fun p ↦ by simp [pr, ψ],
        Measure.integral_compProd Integrable.of_finite]
      rw [show ∫ s', ∫ a, (fun p : Bool × Bool ↦ if p.1 then (1 : ℝ) else 0) (s', a)
          ∂π.policy 1 s' ∂stageStateMeasure P π false 1 =
          ∫ s', (if s' then (1 : ℝ) else 0) ∂stageStateMeasure P π false 1 from
        integral_congr_ae (ae_of_all _ fun s' ↦ by
          dsimp only
          rw [integral_const (if s' then (1 : ℝ) else 0), smul_eq_mul, probReal_univ, one_mul])]
      rw [stageStateMeasure_succ_of_lt P π false (by decide : 0 < 2), stageStateMeasure_zero,
        Measure.integral_bind (P.kernel ⟨0, by decide⟩).measurable.aemeasurable
          Integrable.of_finite, Measure.integral_compProd Integrable.of_finite,
        integral_dirac' _ false Measurable.of_discrete.stronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      change ∫ s', (if s' then (1 : ℝ) else 0) ∂P.kernel 0 (false, a) = _; dsimp only
      rw [← integral_indicator_one (measurableSet_singleton true)]
      exact integral_congr_ae (ae_of_all _ fun s' ↦ by cases s' <;> simp)
  have pStar_eq : ∀ π : MarkovPolicy Bool Bool 2, kernelEmbedding PStar ψ π false (1, 0) =
      1 / 4 + kernelEmbedding PStar ψ π false (0, 0) / 2 := fun π ↦ by
    rw [(pKern PStar π).2, (pKern PStar π).1]
    simp_rw [show ∀ a : Bool, (PStar.kernel 0 (false, a)).real {true} = 1 / 4 + (1 / 2 : ℝ) *
      ({true} : Set Bool).indicator 1 a from fun a ↦ by
      dsimp only [PStar]; rw [lowRankEpisodicKernel_kernel]; dsimp only [mStar, m₀]
      rw [real_true_lowRankStageKernel]; cases a <;> norm_num,
      integral_add (integrable_const _) Integrable.of_finite, integral_const_mul,
      integral_indicator_one (measurableSet_singleton true), integral_const, probReal_univ,
      smul_eq_mul, one_mul]; ring
  let psi' := kernelEmbedding PStar ψ π' false
  let mStarPol := π'.toMixed.mix (1 / 2) (by norm_num) (by norm_num) π₀.toMixed
  let psiStar := mixedKernelEmbedding PStar ψ mStarPol false
  have hpsi'_vals : psi' (0, 0) = 0 ∧ psi' (1, 0) = 1 / 4 :=
    have h0 : psi' (0, 0) = 0 := by rw [(pKern PStar π').1]; simp [π']
    ⟨h0, by rw [pStar_eq π', h0]; ring⟩
  have hpsiStar_vals : psiStar (0, 0) = 1 / 2 ∧ psiStar (1, 0) = 1 / 2 := by
    have h0 : kernelEmbedding PStar ψ π₀ false (0, 0) = 1 := by rw [(pKern PStar π₀).1]; simp [π₀]
    have h1 : kernelEmbedding PStar ψ π₀ false (1, 0) = 3 / 4 := by rw [pStar_eq π₀, h0]; norm_num
    rw [show psiStar = (1 / 2 : ℝ) • psi' + (1 - 1 / 2 : ℝ) • kernelEmbedding PStar ψ π₀ false by
      simp [psiStar, mStarPol, psi']]
    constructor <;> simp [hpsi'_vals.1, hpsi'_vals.2, h0, h1] <;> norm_num
  have hmin : IsMinOn f {x ∈ visitationSet PStar ψ false | g x ≤ 0} psiStar := by
    rintro x ⟨hx_vis, hgx⟩; obtain ⟨mx, rfl⟩ := (mem_visitationSet_iff _ _ _ _).1 hx_vis
    change f psiStar ≤ f (mixedKernelEmbedding PStar ψ mx false)
    simp only [f, hpsiStar_vals.2, neg_le_neg_iff]
    have hx0 : (mixedKernelEmbedding PStar ψ mx false) (0, 0) ≤ 1 / 2 := by
      dsimp only [g] at hgx; linarith
    have hcoord : ∀ c, (mixedKernelEmbedding PStar ψ mx false) c = ∑ i, mx.weights i *
        (kernelEmbedding PStar ψ (mx.policies i) false) c := fun c ↦ by
      change (EuclideanSpace.proj (𝕜 := ℝ) c) (mixedKernelEmbedding PStar ψ mx false) = _
      rw [mixedKernelEmbedding_def, map_sum]; simp_rw [map_smul, smul_eq_mul]; rfl
    have hx1 : (mixedKernelEmbedding PStar ψ mx false) (1, 0) = 1 / 4 +
        (mixedKernelEmbedding PStar ψ mx false) (0, 0) / 2 := by
      rw [hcoord (1, 0), hcoord (0, 0)]; simp_rw [pStar_eq, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div, mx.sum_weights, one_mul]
    linarith
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) (1 * Real.sqrt 2)
  let Γ : ℝ := 1 / 2; let G_g : ℝ := 2; let δ : ℝ := 1 / 2
  let η : ℕ → ℝ := fun _ ↦
    opdoDualRadius Γ / (opdoDualGradBound (1 * Real.sqrt 2) G_g * Real.sqrt 2)
  let q₀ := dualTriple (-e10) (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) 0
  let q_const := opdoDualRun D f g Γ η (fun _ ↦ kernelEmbedding PStar ψ π₀ false) q₀
  let θ₁ := (q_const 1).fst + (q_const 1).snd.fst
  obtain ⟨p1, _, hp1_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Bool × Bool))
    (fun p : Bool × Bool ↦ ⟪θ₁, kernelEmbedding (PChoice p.1) ψ (πChoice p.2) false⟫_ℝ)
    ⟨(true, true), Finset.mem_univ _⟩
  let Ω₀ := Fin 2 → (Bool × Bool) × Bool
  let Ω := Ω₀ × Ω₀
  let μ₀ : Measure Ω₀ := Measure.pi fun h : Fin 2 ↦
    lowRankExploreMeasure PStar π₀ false h ⊗ₘ lowRankStageKernel (mStar h)
  let μ₁ : Measure Ω₀ := Measure.pi fun h : Fin 2 ↦
    lowRankExploreMeasure PStar (πChoice p1.2) false h ⊗ₘ lowRankStageKernel (mStar h)
  let μ : Measure Ω := μ₀.prod μ₁
  let ℱ := twoStepFiltration Ω₀
  let PAlg : ℕ → Ω → EpisodicKernel Bool Bool 2 :=
    fun t _ ↦ if t = 0 then PStar else PChoice p1.1
  let πAlg : ℕ → Ω → MarkovPolicy Bool Bool 2 :=
    fun t _ ↦ if t = 0 then π₀ else πChoice p1.2
  let Z : ℕ → Fin 2 → Ω → Bool × Bool :=
    fun i h ω ↦ if i = 0 then (ω.1 h).1 else (ω.2 h).1
  let Y : ℕ → Fin 2 → Ω → Bool :=
    fun i h ω ↦ if i = 0 then (ω.1 h).2 else (ω.2 h).2
  let hmHat_ex : ∀ t (h : Fin 2) (ω : Ω), ∃ m ∈ M, ∀ m' ∈ M,
      ∏ i ∈ Finset.range t, ⟪m'.ϕ (Z i h ω), m'.μ (Y i h ω)⟫_ℝ ≤
        ∏ i ∈ Finset.range t, ⟪m.ϕ (Z i h ω), m.μ (Y i h ω)⟫_ℝ :=
    fun t h ω ↦ Finset.exists_max_image M _ ⟨m₀, Finset.mem_insert_self m₀ _⟩
  let mHat : ℕ → Fin 2 → Ω → _ := fun t h ω ↦ (hmHat_ex t h ω).choose
  let q : Ω → ℕ → _ := fun ω ↦
    opdoDualRun D f g Γ η (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) false) q₀
  have hD_bd : ∀ x ∈ D, ‖x‖ ≤ 1 * Real.sqrt 2 := fun _ hx ↦ mem_closedBall_zero_iff.1 hx
  have hg_bd : ∀ x ∈ D, |g x| ≤ G_g := fun x hx ↦ by
    have hn := (PiLp.norm_apply_le x (0, 0)).trans (hD_bd x hx)
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    dsimp only [g, G_g]; rw [abs_sub_le_iff]; constructor <;> linarith [(abs_le.1 hn).1,
      (abs_le.1 hn).2]
  have hex_u : ∀ ω, ∃ u : ℕ → _, IsOPDODualTraj D f g Γ 2 η
      (fun t ↦ kernelEmbedding (PAlg t ω) ψ (πAlg t ω) false) (q ω) u := fun ω ↦
    exists_isOPDODualTraj_opdoDualRun ⟨0, mem_closedBall_zero_iff.2 (by rw [norm_zero]; positivity)⟩
      f g hD_bd hg_bd (bddAbove_restrictedConjugate_of_lipschitz f hf_lip hD_bd)
      (bddAbove_perspConj_of_lipschitz g hg_lip hD_bd) 2 η _ (mem_doubleDualSet_iff.2 (by
        simp [q₀, he10_n, Γ]))
  let u := fun ω ↦ (hex_u ω).choose
  have hZ_m : ∀ i < 2, ∀ h, @Measurable Ω (Bool × Bool) (ℱ (i + 1)) _ (Z i h) := fun i hi h ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show (0 : ℕ) + 1 = 1 by rfl,
        show Z 0 h = (Prod.fst ∘ Function.eval h) ∘ Prod.fst by ext ω <;> rfl]
      exact (measurable_fst.comp (measurable_pi_apply h)).comp (comap_measurable Prod.fst)
    · change Measurable (Z 1 h); exact Measurable.of_discrete
  have hY_m : ∀ i < 2, ∀ h, @Measurable Ω Bool (ℱ (i + 1)) _ (Y i h) := fun i hi h ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show (0 : ℕ) + 1 = 1 by rfl,
        show Y 0 h = (Prod.snd ∘ Function.eval h) ∘ Prod.fst by rfl]
      exact (measurable_snd.comp (measurable_pi_apply h)).comp (comap_measurable Prod.fst)
    · change Measurable (Y 1 h); exact Measurable.of_discrete
  have hcond_ex : ∀ i < 2, ∀ h : Fin 2, ∀ᵐ ω ∂μ.trim (ℱ.le i),
      (@condExpKernel Ω _ _ μ _ (ℱ i) ω).map (fun y ↦ (Z i h y, Y i h y)) =
        lowRankExploreMeasure PStar (πAlg i ω) false h ⊗ₘ lowRankStageKernel (mStar h) := by
    intro i hi h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ae_of_all _ fun ω ↦ ?_
      change (condExpKernel μ ⊥ ω).map (fun y : Ω ↦ ((y.1 h).1, (y.1 h).2)) = _
      have hfn : (fun y : Ω ↦ ((y.1 h).1, (y.1 h).2)) = Function.eval h ∘ Prod.fst := rfl
      rw [hfn, ← Measure.map_map (measurable_pi_apply h) measurable_fst, condExpKernel_bot_eq ω,
        show (μ : Measure Ω).map Prod.fst = μ₀ from by
          rw [Measure.map_fst_prod, measure_univ, one_smul],
        (measurePreserving_eval (fun h' ↦
          lowRankExploreMeasure PStar π₀ false h' ⊗ₘ lowRankStageKernel (mStar h')) h).map_eq]
      simp [πAlg]
    · filter_upwards [condExpKernel_prod_fst_map_fintype (μ := μ₀) (ν := μ₁)] with ω hω
      have hfn : (fun y : Ω ↦ (Z 1 h y, Y 1 h y)) = Function.eval h ∘ Prod.snd := by
        ext y <;> rfl
      change (condExpKernel (μ₀.prod μ₁)
        (MeasurableSpace.comap (Prod.fst : Ω₀ × Ω₀ → Ω₀) inferInstance) ω).map
          (fun y : Ω ↦ (Z 1 h y, Y 1 h y)) = _
      rw [hfn, ← Measure.map_map (measurable_pi_apply h) measurable_snd, hω,
        (measurePreserving_eval (fun h' ↦ lowRankExploreMeasure PStar (πChoice p1.2) false h' ⊗ₘ
          lowRankStageKernel (mStar h')) h).map_eq]
      simp [πAlg]
  have hrad_gt : (4 : ℝ) ≤ lowRankRadiusSum 2 2 M.card δ := by
    rw [lowRankRadiusSum_def, Finset.card_pair hm_ne]
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, neg_div, Real.exp_neg] at h1
      calc Real.exp (1 / 2) = ((Real.exp (1 / 2))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 2 := by norm_num
    have hexp : Real.exp 1 < 64 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog : 1 < Real.log 64 := (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
    norm_num [δ]; linarith
  have hPAlg_mem : ∀ t < 2, ∀ ω, PStar ∈ lowRankConfidenceSet M Z mHat
        (lowRankRadiusSum 2 2 M.card δ) t ω →
      PAlg t ω ∈ lowRankConfidenceSet M Z mHat (lowRankRadiusSum 2 2 M.card δ) t ω := by
    intro t ht ω _
    refine mem_lowRankConfidenceSet_iff.2 ⟨if t = 0 then mStar else mChoice p1.1,
      mem_lowRankParamConfidenceSet_iff.2 ⟨fun h ↦ by
        split_ifs with ht0
        · exact Finset.mem_insert_self m₀ _
        · cases hp1 : p1.1 <;> by_cases h0 : h = 0 <;> simp [mChoice, h0, M],
        fun h ↦ ?_⟩,
      by dsimp only [PAlg]; split_ifs <;> rfl⟩
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp; linarith
    · rw [Finset.range_one, Finset.sum_singleton]
      exact (pow_le_pow_left₀ tvDist_nonneg
        (tvDist_lowRankStageKernel_le_two _ _ (Z 0 h ω)) 2).trans (by linarith)
  have hq0 ω : q ω 0 = q₀ := by simp [q]
  have hq1 ω : q ω 1 = q_const 1 := by
    dsimp only [q, q_const]
    rw [opdoDualRun_succ, opdoDualRun_succ, opdoDualRun_zero, opdoDualRun_zero]
    simp [PAlg, πAlg]
  have hopt_ex : ∀ t < 2, ∀ ω, PStar ∈ lowRankConfidenceSet M Z mHat
        (lowRankRadiusSum 2 2 M.card δ) t ω → ∀ (π : MarkovPolicy Bool Bool 2)
        (P : EpisodicKernel Bool Bool 2), P ∈ lowRankConfidenceSet M Z mHat
        (lowRankRadiusSum 2 2 M.card δ) t ω → valueFun (PAlg t ω) (πAlg t ω)
        (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ) 0 false ≤
        valueFun P π (fun h p ↦ ⟪blockSlice ((q ω t).fst + (q ω t).snd.fst) h, ψ h p⟫_ℝ)
        0 false := by
    intro t ht ω _ π P hP
    obtain ⟨m, hm_conf, rfl⟩ := mem_lowRankConfidenceSet_iff.1 hP
    have hm0 : m 0 ∈ M := (mem_lowRankParamConfidenceSet_iff.1 hm_conf).1 0
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [show PAlg 0 ω = PStar from rfl, show πAlg 0 ω = π₀ from rfl,
        show (q ω 0).fst + (q ω 0).snd.fst = -e10 by simp [hq0, q₀],
        ← inner_kernelEmbedding_eq_valueFun PStar hψ_sm hψ_bd (-e10) π₀ false,
        ← inner_kernelEmbedding_eq_valueFun (lowRankEpisodicKernel m) hψ_sm hψ_bd (-e10) π false]
      simp_rw [inner_neg_left, neg_le_neg_iff]
      have hin (v : EuclideanSpace ℝ (Fin 2 × Fin 1)) : ⟪e10, v⟫_ℝ = v (1, 0) := by
        simp [e10, PiLp.inner_apply]
      rw [hin, hin, pStar_eq π₀, show kernelEmbedding PStar ψ π₀ false (0, 0) = 1 by
        rw [(pKern PStar π₀).1]; simp [π₀], (pKern (lowRankEpisodicKernel m) π).2]
      have hint := integral_mono (Integrable.of_finite : Integrable (fun a ↦
          ((lowRankEpisodicKernel m).kernel 0 (false, a)).real {true}) (π.policy 0 false))
        (integrable_const (3 / 4 : ℝ)) fun a ↦ by
          rw [lowRankEpisodicKernel_kernel]
          rcases Finset.mem_insert.1 hm0 with h0 | h1
          · rw [h0]; dsimp only [m₀]; rw [real_true_lowRankStageKernel]; split_ifs <;> norm_num
          · rw [Finset.mem_singleton.1 h1]; dsimp only [m₁]
            rw [real_true_lowRankStageKernel]; split_ifs <;> norm_num
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
      exact hint.trans_eq (by norm_num)
    · rw [hq1 ω, show PAlg 1 ω = PChoice p1.1 from rfl, show πAlg 1 ω = πChoice p1.2 from rfl]
      change valueFun (PChoice p1.1) (πChoice p1.2)
          (fun h p ↦ ⟪blockSlice θ₁ h, ψ h p⟫_ℝ) 0 false ≤
        valueFun (lowRankEpisodicKernel m) π (fun h p ↦ ⟪blockSlice θ₁ h, ψ h p⟫_ℝ) 0 false
      rw [← inner_kernelEmbedding_eq_valueFun (PChoice p1.1) hψ_sm hψ_bd θ₁ (πChoice p1.2) false,
        ← inner_kernelEmbedding_eq_valueFun (lowRankEpisodicKernel m) hψ_sm hψ_bd θ₁ π false]
      have hbP : ∃ bP : Bool, (lowRankEpisodicKernel m).kernel 0 = (PChoice bP).kernel 0 := by
        rcases Finset.mem_insert.1 hm0 with h0 | h1
        · exact ⟨true, by simp [PChoice, mChoice, h0]⟩
        · exact ⟨false, by simp [PChoice, mChoice, Finset.mem_singleton.1 h1]⟩
      obtain ⟨bP, hbP⟩ := hbP
      let p_pol : ℝ := (π.policy 0 false).real {true}
      have hp0 : 0 ≤ p_pol := measureReal_nonneg
      have hp1 : p_pol ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hfalse : (π.policy 0 false).real {false} = 1 - p_pol := by
        rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp]
        exact probReal_compl_eq_one_sub (measurableSet_singleton true)
      have hemb_split : kernelEmbedding (lowRankEpisodicKernel m) ψ π false =
          p_pol • kernelEmbedding (PChoice bP) ψ π₀ false +
            (1 - p_pol) • kernelEmbedding (PChoice bP) ψ π' false := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · change (kernelEmbedding (lowRankEpisodicKernel m) ψ π false) (0, 0) =
            p_pol * (kernelEmbedding (PChoice bP) ψ π₀ false) (0, 0) +
              (1 - p_pol) * (kernelEmbedding (PChoice bP) ψ π' false) (0, 0)
          rw [(pKern _ _).1, (pKern _ _).1, (pKern _ _).1]
          have h0 : (π₀.policy 0 false).real {true} = 1 := by
            change (Measure.dirac true).real {true} = 1; simp [Measure.real]
          have h1 : (π'.policy 0 false).real {true} = 0 := by
            change (Measure.dirac false).real {true} = 0; simp [Measure.real]
          rw [h0, h1]; dsimp only [p_pol]; ring
        · change (kernelEmbedding (lowRankEpisodicKernel m) ψ π false) (1, 0) =
            p_pol * (kernelEmbedding (PChoice bP) ψ π₀ false) (1, 0) +
              (1 - p_pol) * (kernelEmbedding (PChoice bP) ψ π' false) (1, 0)
          rw [(pKern _ _).2, (pKern _ _).2, (pKern _ _).2]
          have hf_eq : (fun a : Bool ↦ ((lowRankEpisodicKernel m).kernel 0 (false, a)).real {true})
              = Set.indicator {true} (fun _ ↦ ((PChoice bP).kernel 0 (false, true)).real {true}) +
                Set.indicator {false} (fun _ ↦ ((PChoice bP).kernel 0 (false, false)).real {true})
              := by
            ext a; rw [hbP]; cases a <;> simp
          rw [hf_eq, Pi.add_def, integral_add Integrable.of_finite Integrable.of_finite,
            integral_indicator_const _ (measurableSet_singleton true),
            integral_indicator_const _ (measurableSet_singleton false),
            smul_eq_mul, smul_eq_mul, hfalse]
          have h0 : ∫ a, ((PChoice bP).kernel 0 (false, a)).real {true} ∂π₀.policy 0 false =
              ((PChoice bP).kernel 0 (false, true)).real {true} := by
            change ∫ a, _ ∂Measure.dirac true = _
            rw [integral_dirac' _ true Measurable.of_discrete.stronglyMeasurable]
          have h1 : ∫ a, ((PChoice bP).kernel 0 (false, a)).real {true} ∂π'.policy 0 false =
              ((PChoice bP).kernel 0 (false, false)).real {true} := by
            change ∫ a, _ ∂Measure.dirac false = _
            rw [integral_dirac' _ false Measurable.of_discrete.stronglyMeasurable]
          rw [h0, h1]
      have hineq : ⟪θ₁, kernelEmbedding (PChoice p1.1) ψ (πChoice p1.2) false⟫_ℝ ≤
          ⟪θ₁, kernelEmbedding (lowRankEpisodicKernel m) ψ π false⟫_ℝ := by
        rw [hemb_split, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hT : ⟪θ₁, kernelEmbedding (PChoice p1.1) ψ (πChoice p1.2) false⟫_ℝ ≤
            ⟪θ₁, kernelEmbedding (PChoice bP) ψ π₀ false⟫_ℝ :=
          hp1_min (bP, true) (Finset.mem_univ _)
        have hF : ⟪θ₁, kernelEmbedding (PChoice p1.1) ψ (πChoice p1.2) false⟫_ℝ ≤
            ⟪θ₁, kernelEmbedding (PChoice bP) ψ π' false⟫_ℝ :=
          hp1_min (bP, false) (Finset.mem_univ _)
        nlinarith
      simpa [PAlg, πAlg] using hineq
  exact ⟨Ω, inferInstance, inferInstance, μ, inferInstance, ℱ, M, mStar, PAlg, πAlg, Z, Y, mHat,
    ψ, f, g, psi', psiStar, Γ, G_g, δ, q, u, Finset.card_pair hm_ne, by norm_num, by norm_num,
    fun h ↦ by simp [mStar, M], fun _ _ _ ↦ by dsimp only [PAlg, πAlg]; exact measurable_const,
    hZ_m, hY_m, hcond_ex,
    fun t _ h ↦ (isLowRankStageMLE_iff).2 fun ω ↦ (hmHat_ex t h ω).choose_spec,
    hψ_sm, hψ_bd, ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩, hf_lip,
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 / 2 : ℝ) * hab⟩,
    hg_lip, mem_visitationSet_of_markov PStar ψ π' false, by simp [g, hpsi'_vals.1],
    (mem_visitationSet_iff _ _ _ _).2 ⟨mStarPol, rfl⟩, by simp [g, hpsiStar_vals.1], hmin,
    by rw [slaterMultiplierBound_def]; simp [f, g, hpsi'_vals.1, hpsi'_vals.2, hpsiStar_vals.2, Γ]
       norm_num, hg_bd, hPAlg_mem, fun ω _ ↦ (hex_u ω).choose_spec, hopt_ex⟩

end LowRankNonVacuity

end Papers.arxiv_2402_10810
