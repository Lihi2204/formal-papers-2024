/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2410_24154.FirstStageDifferentiability
public import Papers.arxiv_2410_24154.FirstStageRegularity
public import Papers.arxiv_2410_24154.ZerothOrderEstimator

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Inexact Second-Stage Oracles and the `iZoSGA` Stochastic Trajectory Model

Formalizes the inexact second-stage oracle model and the
inexact zeroth-order projected stochastic gradient ascent algorithm
of Pougkakiotis, Hashmi, and Kalogerias (`arXiv:2410.24154v1`) under standard Lean axioms:

1. **Inexact second-stage oracles**: `InexactOracle`, nonnegativity `InexactOracle.err_nonneg`,
   existence of an exact zero-error measurable oracle `exists_exactOracle`, and existence of a
   jointly measurable distance-attaining exact maximizer `exists_measurable_oracle_selector`.
2. **Algorithm (`iZoSGA`) and trajectory probability space**: one-step projected update
   `izosgaStep`, recursive trajectory `izosgaIterate`, product trajectory measure `pathMeasure`,
   joint return-index measure `jointMeasure`, feasibility `izosgaIterate_mem`, prefix causality
   `izosgaIterate_congr_lt`, measurability `aemeasurable_izosgaIterate`, step-gradient
   integrability `integrable_sampleCompGrad_prod`, and `integral_jointMeasure_izosgaIterate`.

## Main declarations

- `InexactOracle`, `InexactOracle.err_nonneg`, `exists_exactOracle`,
  `exists_measurable_oracle_selector`
- `izosgaStep`, `SamplePath`, `pathMeasure`, `jointMeasure`, `izosgaIterate`
- `izosgaIterate_mem`, `izosgaIterate_congr_lt`, `aemeasurable_izosgaIterate`,
  `integrable_sampleCompGrad_prod`, `integral_jointMeasure_izosgaIterate`

## Source correspondence

- `iZoSGA_TWC.tex:268-275` (`\label{definition: oracle assumption}`,
  `\eqref{eqn: solution distance error}`, Definition 1): `InexactOracle`,
  `InexactOracle.err_nonneg`, `exists_exactOracle`, `exists_measurable_oracle_selector`.
- `iZoSGA_TWC.tex:287-309`: `izosgaStep`, `SamplePath`,
  `pathMeasure`, `jointMeasure`, `izosgaIterate`, `izosgaIterate_mem`,
  `integral_jointMeasure_izosgaIterate`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2410_24154

/-! ### 1. Carathéodory Channel Regularization and Inexact Second-Stage Oracles -/

section InexactOracleModel

private noncomputable def denseApproxIdx (S k : ℕ) (θ : ParamSpace S) : ℕ :=
  @Nat.find _ (Classical.decPred _) (Metric.denseRange_iff.1
    (TopologicalSpace.denseRange_denseSeq (ParamSpace S)) θ (1 / ((k : ℝ) + 1)) (by positivity))

private lemma dist_denseSeq_denseApproxIdx_lt (S k : ℕ) (θ : ParamSpace S) :
    dist θ (TopologicalSpace.denseSeq (ParamSpace S) (denseApproxIdx S k θ)) <
      1 / ((k : ℝ) + 1) := by
  rw [denseApproxIdx]; exact @Nat.find_spec _ (Classical.decPred _) (Metric.denseRange_iff.1
    (TopologicalSpace.denseRange_denseSeq (ParamSpace S)) θ (1 / ((k : ℝ) + 1)) (by positivity))

private lemma measurable_denseApproxIdx (S k : ℕ) : Measurable (denseApproxIdx S k) := by
  refine measurable_to_countable' fun n ↦ ?_
  let B : ℕ → Set (ParamSpace S) := fun m ↦
    {θ | dist θ (TopologicalSpace.denseSeq (ParamSpace S) m) < 1 / ((k : ℝ) + 1)}
  have hB_open : ∀ m, IsOpen (B m) := fun m ↦
    isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hiff : ∀ θ, denseApproxIdx S k θ = n ↔ θ ∈ B n ∧ ∀ m < n, θ ∉ B m := fun θ ↦
    ⟨fun h ↦ ⟨h ▸ dist_denseSeq_denseApproxIdx_lt S k θ,
      fun m hm ↦ @Nat.find_min _ (Classical.decPred _) _ _ (h ▸ hm)⟩,
     fun ⟨hn, hlt⟩ ↦ le_antisymm (@Nat.find_min' _ (Classical.decPred _) _ _ hn)
      (not_lt.1 fun h ↦ hlt _ h (dist_denseSeq_denseApproxIdx_lt S k θ))⟩
  have hpre : denseApproxIdx S k ⁻¹' {n} = B n ∩ ⋂ m ∈ Finset.range n, (B m)ᶜ := by
    ext θ; simp [hiff]
  rw [hpre]; exact (hB_open n).measurableSet.inter
    ((Finset.range n).measurableSet_biInter fun m _ ↦ (hB_open m).measurableSet.compl)

private lemma measurable_indexed_eval {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {idx : X → ℕ} (hidx : Measurable idx) {g : ℕ → Y → Z}
    (hg : ∀ n, Measurable (g n)) : Measurable (fun p : X × Y ↦ g (idx p.1) p.2) := fun A hA ↦ by
  rw [show (fun p : X × Y ↦ g (idx p.1) p.2) ⁻¹' A = ⋃ n : ℕ, (idx ⁻¹' {n}) ×ˢ (g n ⁻¹' A)
    by ext ⟨x, y⟩; simp]
  exact MeasurableSet.iUnion fun n ↦ (hidx (measurableSet_singleton n)).prod (hg n hA)

private lemma exists_measurable_channel_reg {S M_U : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {L_H0 : ℝ} (hH_meas : ∀ θ, Measurable (H θ))
    (hH_lip0 : ∀ᵐ ξ ∂P, LipschitzWith (Real.toNNReal L_H0) (fun θ ↦ H θ (ω ξ))) :
    ∃ H_reg : ParamSpace S → Ω → SignalSpace M_U, Measurable (Function.uncurry H_reg) ∧
      (∀ᵐ ξ ∂P, ∀ θ : ParamSpace S, H_reg θ (ω ξ) = H θ (ω ξ)) := by
  classical
  let D : ℕ → ParamSpace S := TopologicalSpace.denseSeq (ParamSpace S)
  let K : ℝ≥0 := Real.toNNReal L_H0
  let G : Set Ω := ⋂ m : ℕ, ⋂ n : ℕ,
    {ω' : Ω | dist (H (D m) ω') (H (D n) ω') ≤ (K : ℝ) * dist (D m) (D n)}
  have hG_meas : MeasurableSet G := MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
    isClosed_Iic.measurableSet.preimage
      (continuous_dist.measurable.comp ((hH_meas (D m)).prodMk (hH_meas (D n))))
  let seq : ℕ → ParamSpace S × Ω → SignalSpace M_U := fun k p ↦
    if p.2 ∈ G then H (D (denseApproxIdx S k p.1)) p.2 else 0
  have hseq_meas : ∀ k, Measurable (seq k) := fun k ↦
    Measurable.ite (hG_meas.preimage measurable_snd)
      (measurable_indexed_eval (measurable_denseApproxIdx S k) fun n ↦ hH_meas (D n))
      measurable_const
  have hseq_cauchy : ∀ p : ParamSpace S × Ω, CauchySeq (fun k ↦ seq k p) := fun p ↦ by
    by_cases hp : p.2 ∈ G
    · rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ((K : ℝ) + 1)) / ε)
      refine ⟨N, fun k hk l hl ↦ ?_⟩; simp only [seq, hp, ↓reduceIte]
      have hG_kl : dist (H (D (denseApproxIdx S k p.1)) p.2)
          (H (D (denseApproxIdx S l p.1)) p.2) ≤
          (K : ℝ) * dist (D (denseApproxIdx S k p.1)) (D (denseApproxIdx S l p.1)) :=
        mem_iInter.1 (mem_iInter.1 hp (denseApproxIdx S k p.1)) (denseApproxIdx S l p.1)
      have hd_kl : dist (D (denseApproxIdx S k p.1)) (D (denseApproxIdx S l p.1)) <
          1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1) :=
        (dist_triangle _ p.1 _).trans_lt <| by
          rw [dist_comm _ p.1]; exact add_lt_add
            (dist_denseSeq_denseApproxIdx_lt S k p.1) (dist_denseSeq_denseApproxIdx_lt S l p.1)
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have hl_le : 1 / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      refine (hG_kl.trans (mul_le_mul_of_nonneg_left hd_kl.le (NNReal.coe_nonneg K))).trans_lt ?_
      refine (mul_le_mul (show (K : ℝ) ≤ (K : ℝ) + 1 by linarith) ((add_le_add hk_le hl_le).trans_eq
        (show 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) by ring))
        (by positivity) (by positivity)).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      linarith [(div_lt_iff₀ hε).1 hN]
    · simp only [seq, hp, ↓reduceIte]; exact cauchySeq_const 0
  let H_reg : ParamSpace S → Ω → SignalSpace M_U := fun θ ω' ↦
    limUnder atTop (fun k ↦ seq k (θ, ω'))
  have hlim : ∀ p : ParamSpace S × Ω,
      Tendsto (fun k ↦ seq k p) atTop (𝓝 (Function.uncurry H_reg p)) := fun p ↦ by
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hseq_cauchy p)
    change Tendsto (fun k ↦ seq k p) atTop (𝓝 (limUnder atTop (fun k ↦ seq k p)))
    rwa [hz.limUnder_eq]
  refine ⟨H_reg, measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.2 hlim), ?_⟩
  filter_upwards [hH_lip0] with ξ hlip θ
  have hωG : ω ξ ∈ G := by
    simp only [G, mem_iInter, mem_ofPred_eq]; exact fun m n ↦ hlip.dist_le_mul (D m) (D n)
  have htend_D : Tendsto (fun k ↦ D (denseApproxIdx S k θ)) atTop (𝓝 θ) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_comm]
    refine (dist_denseSeq_denseApproxIdx_lt S k θ).trans ((?h1 : _ ≤ 1 / ((N : ℝ) + 1)).trans_lt ?_)
    case h1 => gcongr
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).1 hN]
  have htend_H : Tendsto (fun k ↦ seq k (θ, ω ξ)) atTop (𝓝 (H θ (ω ξ))) := by
    simp only [seq, hωG, ↓reduceIte]; exact hlip.continuous.continuousAt.tendsto.comp htend_D
  exact tendsto_nhds_unique (hlim (θ, ω ξ)) htend_H

/-- Inexact second-stage oracle returning for each parameter `θ ∈ Θ` and state `ω(ξ)` a feasible
approximate maximizer `oracle θ (ω ξ) ∈ W_set` whose distance to `secondStageArgMax` is bounded
almost surely by a jointly measurable random error function `err`. -/
structure InexactOracle {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (W_set : Set (SignalSpace M_U))
    (Θ : Set (ParamSpace S)) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U)
    (err : ParamSpace S → Ω → ℝ) : Prop where
  /-- Joint Borel measurability of `(θ, ω') ↦ oracle θ ω'`. -/
  horacle_meas : Measurable (Function.uncurry oracle)
  /-- Joint Borel measurability of `(θ, ω') ↦ err θ ω'`. -/
  herr_meas : Measurable (Function.uncurry err)
  /-- Almost-sure feasibility `oracle θ (ω ξ) ∈ W_set` uniformly for `θ ∈ Θ`. -/
  horacle_mem : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, oracle θ (ω ξ) ∈ W_set
  /-- Almost-sure distance bound to the second-stage optimal solution set uniformly for `θ ∈ Θ`. -/
  h_dist : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ,
    Metric.infDist (oracle θ (ω ξ)) (secondStageArgMax F W_set H θ (ω ξ)) ≤ err θ (ω ξ)

section OracleTheorems

variable {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
  {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
  {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}

/-- Any `InexactOracle` error function is almost surely nonnegative on `Θ`. -/
theorem InexactOracle.err_nonneg {oracle : ParamSpace S → Ω → SignalSpace M_U}
    {err : ParamSpace S → Ω → ℝ} (horacle : InexactOracle F W_set Θ H P ω oracle err) :
    ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, 0 ≤ err θ (ω ξ) := by
  filter_upwards [horacle.h_dist] with ξ hξ θ hθ; exact Metric.infDist_nonneg.trans (hξ θ hθ)

omit [MeasurableSpace Ω] in
private lemma infDist_argMax_le_max (hF_cont : Continuous (Function.uncurry F))
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set) {W₀ : SignalSpace M_U} {R : ℝ}
    (hR : W_set ⊆ Metric.closedBall W₀ R) (H' : ParamSpace S → Ω → SignalSpace M_U)
    (p : ParamSpace S × Ω) :
    Metric.infDist W₀
      {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (Function.uncurry H' p)) W_set W} ≤ max R 0 := by
  obtain ⟨W₁, hW₁⟩ := secondStageArgMax_nonempty hW_ne hW_cpct (θ := p.1) (ω' := p.2) (H := H')
    (hF_cont.comp (continuous_id.prodMk continuous_const))
  rw [secondStageArgMax_def] at hW₁
  exact (Metric.infDist_le_dist_of_mem hW₁).trans
    ((by simpa [Metric.mem_closedBall, dist_comm] using hR hW₁.1 : dist W₀ W₁ ≤ R).trans
      (le_max_left R 0))

/-- Under `TwoStageAssumptions`, an exact jointly measurable second-stage oracle with zero error
always exists, establishing non-vacuity of `InexactOracle`. -/
theorem exists_exactOracle (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ oracle : ParamSpace S → Ω → SignalSpace M_U,
      InexactOracle F W_set Θ H P ω oracle (fun _ _ ↦ 0) ∧
      (∀ᵐ ξ ∂P, ∀ θ : ParamSpace S, oracle θ (ω ξ) ∈ secondStageArgMax F W_set H θ (ω ξ)) := by
  obtain ⟨H_reg, hH_reg_meas, hH_reg_ae⟩ := exists_measurable_channel_reg hA.hH_meas hA.hH_lip0
  obtain ⟨W₀, _⟩ := hA.hW_nonempty
  obtain ⟨R, hR⟩ := hA.hW_compact.isBounded.subset_closedBall W₀
  obtain ⟨Wstar_u, hWstar_meas, hWstar_mem, -⟩ :=
    exists_measurable_secondStageArgMax_near hA.hF_contDiff.continuous hA.hW_nonempty
      hA.hW_compact hH_reg_meas (Wtilde := fun _ ↦ W₀) measurable_const
      (ε := fun _ ↦ max R 0) measurable_const
      (infDist_argMax_le_max hA.hF_contDiff.continuous hA.hW_nonempty hA.hW_compact hR H_reg)
  refine ⟨Function.curry Wstar_u, ⟨hWstar_meas, measurable_const, ?_, ?_⟩, ?_⟩
  · filter_upwards [hH_reg_ae] with ξ _ θ _; exact (hWstar_mem (θ, ω ξ)).1
  · filter_upwards [hH_reg_ae] with ξ hξ θ _
    refine (Metric.infDist_zero_of_mem ?_).le
    rw [secondStageArgMax_def, ← hξ θ]; exact hWstar_mem (θ, ω ξ)
  · filter_upwards [hH_reg_ae] with ξ hξ θ
    rw [secondStageArgMax_def, ← hξ θ]; exact hWstar_mem (θ, ω ξ)

/-- Given any `InexactOracle`, there exists a jointly measurable exact second-stage maximizer
`Wstar` attaining `‖oracle θ (ω ξ) - Wstar θ (ω ξ)‖ ≤ err θ (ω ξ)` almost surely and uniformly
over `θ ∈ Θ`. -/
theorem exists_measurable_oracle_selector
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) :
    ∃ Wstar : ParamSpace S → Ω → SignalSpace M_U, Measurable (Function.uncurry Wstar) ∧
      (∀ᵐ ξ ∂P, ∀ θ : ParamSpace S, Wstar θ (ω ξ) ∈ secondStageArgMax F W_set H θ (ω ξ)) ∧
      (∀ᵐ ξ ∂P, ∀ θ ∈ Θ, ‖oracle θ (ω ξ) - Wstar θ (ω ξ)‖ ≤ err θ (ω ξ)) := by
  classical
  obtain ⟨H_reg, hH_reg_meas, hH_reg_ae⟩ := exists_measurable_channel_reg hA.hH_meas hA.hH_lip0
  obtain ⟨W₀, _⟩ := hA.hW_nonempty
  obtain ⟨R, hR⟩ := hA.hW_compact.isBounded.subset_closedBall W₀
  have hF_cont : Continuous (Function.uncurry F) := hA.hF_contDiff.continuous
  have : CompactSpace ↥W_set := isCompact_iff_compactSpace.1 hA.hW_compact
  let B : Set ((SignalSpace M_U × SignalSpace M_U × ℝ) × ↥W_set) :=
    {q | (∀ W' ∈ W_set, F W' q.1.1 ≤ F (q.2 : SignalSpace M_U) q.1.1) ∧
      ‖q.1.2.1 - (q.2 : SignalSpace M_U)‖ ≤ q.1.2.2}
  have hB_closed : IsClosed B := by
    have h1 : IsClosed {q : (SignalSpace M_U × SignalSpace M_U × ℝ) × ↥W_set |
        ∀ W' ∈ W_set, F W' q.1.1 ≤ F (q.2 : SignalSpace M_U) q.1.1} := by
      rw [show {q : (SignalSpace M_U × SignalSpace M_U × ℝ) × ↥W_set |
          ∀ W' ∈ W_set, F W' q.1.1 ≤ F (q.2 : SignalSpace M_U) q.1.1} =
          ⋂ W' ∈ W_set, {q | F W' q.1.1 ≤ F (q.2 : SignalSpace M_U) q.1.1} by ext q; simp]
      exact isClosed_biInter fun W' _ ↦
        isClosed_le (hF_cont.comp (continuous_const.prodMk continuous_fst.fst))
          (hF_cont.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.fst))
    exact h1.inter (isClosed_le
      (continuous_fst.snd.fst.sub (continuous_subtype_val.comp continuous_snd)).norm
      continuous_fst.snd.snd)
  let E_ok : Set (ParamSpace S × Ω) := (fun p : ParamSpace S × Ω ↦
    (Function.uncurry H_reg p, Function.uncurry oracle p, Function.uncurry err p)) ⁻¹'
      (Prod.fst '' B)
  have hE_ok_meas : MeasurableSet E_ok :=
    (isClosedMap_fst_of_compactSpace _ hB_closed).measurableSet.preimage
      (hH_reg_meas.prodMk (horacle.horacle_meas.prodMk horacle.herr_meas))
  let Wtilde_safe : ParamSpace S × Ω → SignalSpace M_U := fun p ↦
    if p ∈ E_ok then Function.uncurry oracle p else W₀
  let ε_safe : ParamSpace S × Ω → ℝ := fun p ↦
    if p ∈ E_ok then Function.uncurry err p else max R 0
  have hdist_safe : ∀ p : ParamSpace S × Ω,
      Metric.infDist (Wtilde_safe p)
        {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (Function.uncurry H_reg p)) W_set W} ≤ ε_safe p := by
    intro p; by_cases hp : p ∈ E_ok
    · simp only [Wtilde_safe, ε_safe, hp, ↓reduceIte]
      rcases hp with ⟨⟨_, ⟨W, hW_mem⟩⟩, ⟨hW_max, hW_norm⟩, hfst⟩
      rcases Prod.mk.inj hfst with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      have hmem_S : W ∈ {W' ∈ W_set | IsMaxOn (fun W'' ↦ F W'' (Function.uncurry H_reg p))
          W_set W'} := ⟨hW_mem, isMaxOn_iff.2 fun W' hW' ↦ h1 ▸ hW_max W' hW'⟩
      exact (Metric.infDist_le_dist_of_mem hmem_S).trans
        (by rw [dist_eq_norm, ← h2, ← h3]; exact hW_norm)
    · simp only [Wtilde_safe, ε_safe, hp, ↓reduceIte]
      exact infDist_argMax_le_max hF_cont hA.hW_nonempty hA.hW_compact hR H_reg p
  obtain ⟨Wstar_u, hWstar_meas, hWstar_mem, hWstar_dist⟩ :=
    exists_measurable_secondStageArgMax_near hF_cont hA.hW_nonempty hA.hW_compact hH_reg_meas
      (Wtilde := Wtilde_safe) (Measurable.ite hE_ok_meas horacle.horacle_meas measurable_const)
      (ε := ε_safe) (Measurable.ite hE_ok_meas horacle.herr_meas measurable_const) hdist_safe
  refine ⟨Function.curry Wstar_u, hWstar_meas, ?_, ?_⟩
  · filter_upwards [hH_reg_ae] with ξ hξ θ
    rw [secondStageArgMax_def, ← hξ θ]; exact hWstar_mem (θ, ω ξ)
  · filter_upwards [hH_reg_ae, horacle.h_dist] with ξ hξ hdist θ hθ
    have hFc : Continuous (fun W ↦ F W (H θ (ω ξ))) :=
      hF_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨W_opt, hW_opt_mem, hW_opt_eq⟩ :=
      (isCompact_secondStageArgMax hA.hW_compact (θ := θ) (ω' := ω ξ) (H := H)
        hFc).exists_infDist_eq_dist (secondStageArgMax_nonempty hA.hW_nonempty hA.hW_compact
        (θ := θ) (ω' := ω ξ) (H := H) hFc) (oracle θ (ω ξ))
    obtain ⟨hW_opt_set, hW_opt_max⟩ := mem_secondStageArgMax_iff.1 hW_opt_mem
    have hp_ok : (θ, ω ξ) ∈ E_ok :=
      ⟨((H_reg θ (ω ξ), oracle θ (ω ξ), err θ (ω ξ)), ⟨W_opt, hW_opt_set⟩),
        ⟨fun W' hW' ↦ by dsimp only; rw [hξ θ]; exact hW_opt_max hW',
          by dsimp only; rw [← dist_eq_norm, ← hW_opt_eq]; exact hdist θ hθ⟩, rfl⟩
    have h := hWstar_dist (θ, ω ξ)
    rwa [show Wtilde_safe (θ, ω ξ) = oracle θ (ω ξ) from ite_eq_left_iff.mpr (absurd hp_ok),
      show ε_safe (θ, ω ξ) = err θ (ω ξ) from ite_eq_left_iff.mpr (absurd hp_ok)] at h

end OracleTheorems
end InexactOracleModel

/-! ### 2. Algorithm (`iZoSGA`), Trajectory Measure, and Integrability -/

section AlgorithmAndMeasure

/-- Single iteration of zeroth-order projected stochastic gradient ascent (`iZoSGA`) with
smoothing parameter `μ`, stepsize `η`, constraint set `Θ`, and second-stage oracle `oracle`. -/
noncomputable def izosgaStep {S M_U : ℕ} {Ω Ξ : Type*} (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ξ : Ξ) (U_vec : ParamSpace S) : ParamSpace S :=
  Optimization.metricProj Θ (θ + η • sampleCompGrad μ F H (oracle θ (ω ξ)) θ (ω ξ) U_vec)

/-- Unapplied unfolding identity for `izosgaStep`. -/
theorem izosgaStep_def {S M_U : ℕ} {Ω Ξ : Type*} (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U) :
    izosgaStep μ η Θ F H ω oracle = fun θ ξ U_vec ↦
      Optimization.metricProj Θ (θ + η • sampleCompGrad μ F H (oracle θ (ω ξ)) θ (ω ξ) U_vec) := by
  ext θ ξ U_vec; rw [izosgaStep]

@[simp, grind =]
theorem izosgaStep_apply {S M_U : ℕ} {Ω Ξ : Type*} (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ξ : Ξ) (U_vec : ParamSpace S) :
    izosgaStep μ η Θ F H ω oracle θ ξ U_vec =
      Optimization.metricProj Θ (θ + η • sampleCompGrad μ F H (oracle θ (ω ξ)) θ (ω ξ) U_vec) := by
  rw [izosgaStep]

/-- Sample trajectory space `(ξ_t, U_t)_{t = 0}^T` over `T + 1` iterations. -/
abbrev SamplePath (T : ℕ) (Ξ : Type*) (S : ℕ) : Type _ := Fin (T + 1) → (Ξ × ParamSpace S)

/-- Product probability measure on `SamplePath T Ξ S` generated by i.i.d. draws from
`P.prod (stdGaussian (ParamSpace S))`. -/
noncomputable def pathMeasure {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (T S : ℕ) :
    Measure (SamplePath T Ξ S) :=
  Measure.pi fun _ : Fin (T + 1) ↦ P.prod (stdGaussian (ParamSpace S))

/-- Unfolding identity for `pathMeasure`. -/
theorem pathMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (T S : ℕ) :
    pathMeasure P T S = Measure.pi fun _ : Fin (T + 1) ↦ P.prod (stdGaussian (ParamSpace S)) := by
  rw [pathMeasure]

/-- Joint probability measure on `SamplePath T Ξ S × Fin (T + 1)` coupling the `iZoSGA` sample
path with an independent uniformly sampled return index `t* ∈ {0, ..., T}`. -/
noncomputable def jointMeasure {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (T S : ℕ) :
    Measure (SamplePath T Ξ S × Fin (T + 1)) :=
  (pathMeasure P T S).prod (Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1))))

/-- Unfolding identity for `jointMeasure`. -/
theorem jointMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (T S : ℕ) :
    jointMeasure P T S = (pathMeasure P T S).prod
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))) := by rw [jointMeasure]

/-- `pathMeasure P T S` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] (T S : ℕ) :
    IsProbabilityMeasure (pathMeasure P T S) := by rw [pathMeasure_def]; infer_instance

/-- `jointMeasure P T S` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasureJointMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) [IsProbabilityMeasure P] (T S : ℕ) :
    IsProbabilityMeasure (jointMeasure P T S) := by rw [jointMeasure_def]; infer_instance

/-- Recursive iterate sequence `θ_0, θ_1, ..., θ_{T+1}` generated by `iZoSGA` along `path`
starting at `θ₀`. For `k > T + 1`, the sequence remains stationary at `θ_{T+1}`. -/
noncomputable def izosgaIterate {S M_U T : ℕ} {Ω Ξ : Type*} (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U)
    (θ₀ : ParamSpace S) (path : SamplePath T Ξ S) : ℕ → ParamSpace S
  | 0 => θ₀
  | k + 1 => if hk : k < T + 1 then
      izosgaStep μ η Θ F H ω oracle (izosgaIterate μ η Θ F H ω oracle θ₀ path k)
        (path ⟨k, hk⟩).1 (path ⟨k, hk⟩).2
    else izosgaIterate μ η Θ F H ω oracle θ₀ path k

section IterateBasic

variable {S M_U T : ℕ} {Ω Ξ : Type*}

@[simp, grind =]
theorem izosgaIterate_zero (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U) (θ₀ : ParamSpace S)
    (path : SamplePath T Ξ S) : izosgaIterate μ η Θ F H ω oracle θ₀ path 0 = θ₀ := by
  rw [izosgaIterate]

@[simp, grind =]
theorem izosgaIterate_succ_of_lt (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U) (θ₀ : ParamSpace S)
    (path : SamplePath T Ξ S) {k : ℕ} (hk : k < T + 1) :
    izosgaIterate μ η Θ F H ω oracle θ₀ path (k + 1) =
      izosgaStep μ η Θ F H ω oracle (izosgaIterate μ η Θ F H ω oracle θ₀ path k)
        (path ⟨k, hk⟩).1 (path ⟨k, hk⟩).2 := by simp [izosgaIterate, hk]

@[simp]
theorem izosgaIterate_fin_succ (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U) (θ₀ : ParamSpace S)
    (path : SamplePath T Ξ S) (t : Fin (T + 1)) :
    izosgaIterate μ η Θ F H ω oracle θ₀ path ((t : ℕ) + 1) =
      izosgaStep μ η Θ F H ω oracle (izosgaIterate μ η Θ F H ω oracle θ₀ path t)
        (path t).1 (path t).2 := by simp [izosgaIterate, t.isLt]

/-- Every `iZoSGA` iterate lies in the nonempty closed convex constraint set `Θ` whenever
`θ₀ ∈ Θ`. -/
theorem izosgaIterate_mem (μ η : ℝ) {Θ : Set (ParamSpace S)} (hΘ_ne : Θ.Nonempty)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (ω : Ξ → Ω)
    (oracle : ParamSpace S → Ω → SignalSpace M_U) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ)
    (path : SamplePath T Ξ S) (k : ℕ) : izosgaIterate μ η Θ F H ω oracle θ₀ path k ∈ Θ := by
  induction k with
  | zero => exact hθ₀
  | succ k ih =>
    by_cases hk : k < T + 1
    · rw [izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk, izosgaStep_apply]
      exact Optimization.metricProj_mem hΘ_ne hΘ_closed hΘ_conv _
    · simp [izosgaIterate, hk, ih]

/-- When the stepsize `η` is zero and `θ₀ ∈ Θ`, all `iZoSGA` iterates equal `θ₀`. -/
theorem izosgaIterate_eta_zero (μ : ℝ) {Θ : Set (ParamSpace S)}
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ)
    (path : SamplePath T Ξ S) (k : ℕ) : izosgaIterate μ 0 Θ F H ω oracle θ₀ path k = θ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < T + 1
    · rw [izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk, ih, izosgaStep_apply, zero_smul,
        add_zero, Optimization.metricProj_eq_self hθ₀]
    · simp [izosgaIterate, hk, ih]

/-- Prefix causality: `izosgaIterate ... path k` depends only on coordinates `j < k`. -/
theorem izosgaIterate_congr_lt (μ η : ℝ) (Θ : Set (ParamSpace S))
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U) (θ₀ : ParamSpace S)
    {path₁ path₂ : SamplePath T Ξ S} {k : ℕ}
    (hpre : ∀ j : Fin (T + 1), (j : ℕ) < k → path₁ j = path₂ j) :
    izosgaIterate μ η Θ F H ω oracle θ₀ path₁ k =
      izosgaIterate μ η Θ F H ω oracle θ₀ path₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih_eq := ih fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj)
    by_cases hk : k < T + 1
    · rw [izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk,
        izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk, ih_eq, hpre ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp [izosgaIterate, hk, ih_eq]

end IterateBasic

private lemma continuous_wirtingerCograd_local {M_U : ℕ}
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (Function.uncurry (wirtingerCograd F)) := by
  have hf_cont : Continuous (fderiv ℝ (Function.uncurry F)) := hF.continuous_fderiv (by decide)
  have hf_diff : ∀ W z, DifferentiableAt ℝ (Function.uncurry F) (W, z) := fun W z ↦
    hF.differentiable (by decide) (W, z)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin M_U ↦ ℂ)).comp (continuous_pi fun k ↦ ?_)
  have heq : (fun p : SignalSpace M_U × SignalSpace M_U ↦ wirtingerCograd F p.1 p.2 k) =
      fun p ↦ (2 : ℂ)⁻¹ *
        (((fderiv ℝ (Function.uncurry F) p (0, EuclideanSpace.single k (1 : ℂ)) : ℝ) : ℂ) -
          I * ((fderiv ℝ (Function.uncurry F) p
            (0, EuclideanSpace.single k (I : ℂ)) : ℝ) : ℂ)) := funext fun p ↦ by
    rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply]
    have hpair : ∀ v : SignalSpace M_U, fderiv ℝ (fun w ↦ (F p.1 w : ℂ)) p.2 v =
        ((fderiv ℝ (Function.uncurry F) p (0, v) : ℝ) : ℂ) := fun v ↦ by
      have hcomp : HasFDerivAt (fun w : SignalSpace M_U ↦ (F p.1 w : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ (Function.uncurry F) p).comp
            (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)))) p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp p.2 ((hf_diff p.1 p.2).hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)))
      rw [hcomp.fderiv]; rfl
    rw [hpair, show (I : ℂ) • EuclideanSpace.single k (1 : ℂ) =
      EuclideanSpace.single k (I : ℂ) by ext j; simp [PiLp.single_apply], hpair]
    simp [smul_eq_mul]
  rw [heq]; exact continuous_const.mul ((Complex.continuous_ofReal.comp
    ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single k (1 : ℂ))).continuous.comp
      hf_cont)).sub (continuous_const.mul (Complex.continuous_ofReal.comp
    ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single k (I : ℂ))).continuous.comp
      hf_cont))))

private lemma measurable_sampleCompGrad_of_measurable {S M_U : ℕ} {Ω Ξ α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace α]
    (μ : ℝ) {F : SignalSpace M_U → SignalSpace M_U → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    {H : ParamSpace S → Ω → SignalSpace M_U} (hH : Measurable (Function.uncurry H))
    {ω : Ξ → Ω} (hω : Measurable ω)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} (horacle : Measurable (Function.uncurry oracle))
    {θ_fn : α → ParamSpace S} (hθ : Measurable θ_fn) {ξ_fn : α → Ξ} (hξ : Measurable ξ_fn)
    {U_fn : α → ParamSpace S} (hU : Measurable U_fn) :
    Measurable (fun a ↦ sampleCompGrad μ F H (oracle (θ_fn a) (ω (ξ_fn a)))
      (θ_fn a) (ω (ξ_fn a)) (U_fn a)) := by
  have hωa : Measurable (fun a ↦ ω (ξ_fn a)) := hω.comp hξ
  have hΔ : Measurable (fun a ↦ H (θ_fn a + μ • U_fn a) (ω (ξ_fn a)) -
      H (θ_fn a - μ • U_fn a) (ω (ξ_fn a))) :=
    (hH.comp ((hθ.add (hU.const_smul μ)).prodMk hωa)).sub
      (hH.comp ((hθ.sub (hU.const_smul μ)).prodMk hωa))
  have hc : Measurable (fun a ↦ wirtingerCograd F (oracle (θ_fn a) (ω (ξ_fn a)))
      (H (θ_fn a) (ω (ξ_fn a)))) :=
    (continuous_wirtingerCograd_local hF).measurable.comp
      ((horacle.comp (hθ.prodMk hωa)).prodMk (hH.comp (hθ.prodMk hωa)))
  have hcont : Continuous (fun q : SignalSpace M_U × SignalSpace M_U × ParamSpace S ↦
      ((1 / μ) * (∑ k : Fin M_U, (q.1 k).re * (q.2.1 k).re +
        ∑ k : Fin M_U, (q.1 k).im * (I * q.2.1 k).re)) • q.2.2) := by fun_prop
  rw [show (fun a ↦ sampleCompGrad μ F H (oracle (θ_fn a) (ω (ξ_fn a)))
      (θ_fn a) (ω (ξ_fn a)) (U_fn a)) =
      (fun q : SignalSpace M_U × SignalSpace M_U × ParamSpace S ↦
        ((1 / μ) * (∑ k : Fin M_U, (q.1 k).re * (q.2.1 k).re +
          ∑ k : Fin M_U, (q.1 k).im * (I * q.2.1 k).re)) • q.2.2) ∘
        fun a ↦ (H (θ_fn a + μ • U_fn a) (ω (ξ_fn a)) - H (θ_fn a - μ • U_fn a) (ω (ξ_fn a)),
          wirtingerCograd F (oracle (θ_fn a) (ω (ξ_fn a))) (H (θ_fn a) (ω (ξ_fn a))), U_fn a)
    by ext a i; simp [sampleCompGrad_eq_smul]]
  exact hcont.measurable.comp (hΔ.prodMk (hc.prodMk hU))

private lemma measurable_pi_fst {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (i : ι) : Measurable (fun f : ι → α × β ↦ (f i).1) :=
  measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_pi_snd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (i : ι) : Measurable (fun f : ι → α × β ↦ (f i).2) :=
  measurable_snd.comp (measurable_pi_apply i)

/-- Exact Borel measurability of `izosgaIterate` when `Function.uncurry H` is jointly measurable. -/
theorem measurable_izosgaIterate_of_measurable {S M_U T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ η : ℝ) (Θ : Set (ParamSpace S))
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F))
    {H : ParamSpace S → Ω → SignalSpace M_U} (hH : Measurable (Function.uncurry H))
    {ω : Ξ → Ω} (hω : Measurable ω)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} (horacle : Measurable (Function.uncurry oracle))
    (θ₀ : ParamSpace S) (k : ℕ) :
    Measurable (fun path : SamplePath T Ξ S ↦ izosgaIterate μ η Θ F H ω oracle θ₀ path k) := by
  induction k with
  | zero => simp_rw [izosgaIterate_zero]; exact measurable_const
  | succ k ih =>
    by_cases hk : k < T + 1
    · simp_rw [izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk, izosgaStep_apply]
      exact (Optimization.continuous_metricProj Θ).measurable.comp
        (ih.add ((measurable_sampleCompGrad_of_measurable μ hF hH hω horacle ih
          (measurable_pi_fst (⟨k, hk⟩ : Fin (T + 1)))
          (measurable_pi_snd (⟨k, hk⟩ : Fin (T + 1)))).const_smul η))
    · simp_rw [izosgaIterate, dite_eq_right hk]; exact ih

private lemma ae_pi_eval_local {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {Q : β → Prop} (hQ : ∀ᵐ b ∂ν, Q b) (i : ι) :
    ∀ᵐ path ∂(Measure.pi fun _ : ι ↦ ν), Q (path i) :=
  (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hQ

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α]
    {μ_m : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ_m) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ_m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_measurable_reg_izosgaIterate {S M_U T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ H_reg : ParamSpace S → Ω → SignalSpace M_U, Measurable (Function.uncurry H_reg) ∧
      (∀ᵐ ξ ∂P, ∀ θ : ParamSpace S, H_reg θ (ω ξ) = H θ (ω ξ)) ∧
      ∀ (μ η : ℝ) (oracle : ParamSpace S → Ω → SignalSpace M_U) (θ₀ : ParamSpace S),
        ∀ᵐ path ∂(pathMeasure P T S), ∀ k : ℕ,
          izosgaIterate μ η Θ F H ω oracle θ₀ path k =
            izosgaIterate μ η Θ F H_reg ω oracle θ₀ path k := by
  obtain ⟨H_reg, hH_reg_meas, hH_reg_ae⟩ := exists_measurable_channel_reg hA.hH_meas hA.hH_lip0
  refine ⟨H_reg, hH_reg_meas, hH_reg_ae, fun μ η oracle θ₀ ↦ ?_⟩
  have hfst_ae :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := stdGaussian (ParamSpace S))).ae hH_reg_ae
  have hall_ae : ∀ᵐ path ∂(pathMeasure P T S), ∀ t : Fin (T + 1),
      ∀ θ : ParamSpace S, H_reg θ (ω (path t).1) = H θ (ω (path t).1) :=
    eventually_all.2 fun t ↦ by
      rw [pathMeasure_def]; exact ae_pi_eval_local (P.prod (stdGaussian (ParamSpace S))) hfst_ae t
  filter_upwards [hall_ae] with path hpath k
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < T + 1
    · rw [izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk,
        izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk, ih]
      set θ_k := izosgaIterate μ η Θ F H_reg ω oracle θ₀ path k; set t : Fin (T + 1) := ⟨k, hk⟩
      have hD_eq : sampleCompGrad μ F H (oracle θ_k (ω (path t).1)) θ_k (ω (path t).1) (path t).2 =
          sampleCompGrad μ F H_reg (oracle θ_k (ω (path t).1)) θ_k (ω (path t).1) (path t).2 := by
        ext i; simp only [sampleCompGrad_apply, hpath t θ_k, hpath t (θ_k + μ • (path t).2),
          hpath t (θ_k - μ • (path t).2)]
      simp [izosgaStep_apply, hD_eq]
    · simp [izosgaIterate, hk, ih]

/-- Almost-everywhere measurability of `izosgaIterate` with respect to `pathMeasure P T S`. -/
theorem aemeasurable_izosgaIterate {S M_U T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) (μ η : ℝ) (θ₀ : ParamSpace S) (k : ℕ) :
    AEMeasurable (fun path : SamplePath T Ξ S ↦ izosgaIterate μ η Θ F H ω oracle θ₀ path k)
      (pathMeasure P T S) := by
  obtain ⟨H_reg, hH_reg_meas, -, hpath_ae⟩ := exists_measurable_reg_izosgaIterate (T := T) hA
  refine (measurable_izosgaIterate_of_measurable μ η Θ hA.hF_contDiff hH_reg_meas
    hA.hω_meas horacle.horacle_meas θ₀ k).aemeasurable.congr ?_
  filter_upwards [hpath_ae μ η oracle θ₀] with path hpath; exact (hpath k).symm

/-- Strong a.e. measurability of `izosgaIterate` with respect to `pathMeasure P T S`. -/
theorem aestronglyMeasurable_izosgaIterate {S M_U T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) (μ η : ℝ) (θ₀ : ParamSpace S) (k : ℕ) :
    AEStronglyMeasurable
      (fun path : SamplePath T Ξ S ↦ izosgaIterate μ η Θ F H ω oracle θ₀ path k)
      (pathMeasure P T S) :=
  (aemeasurable_izosgaIterate hA horacle μ η θ₀ k).aestronglyMeasurable

/-- Integrability and second-moment integrability of the two-point zeroth-order compositional
gradient estimator at a fixed parameter `θ ∈ Θ` under `P.prod (stdGaussian (ParamSpace S))`. -/
theorem integrable_sampleCompGrad_prod {S M_U : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err)
    {θ : ParamSpace S} (hθ : θ ∈ Θ) (μ : ℝ) :
    Integrable
        (fun p : Ξ × ParamSpace S ↦ sampleCompGrad μ F H (oracle θ (ω p.1)) θ (ω p.1) p.2)
        (P.prod (stdGaussian (ParamSpace S))) ∧
      Integrable
        (fun p : Ξ × ParamSpace S ↦ ‖sampleCompGrad μ F H (oracle θ (ω p.1)) θ (ω p.1) p.2‖ ^ 2)
        (P.prod (stdGaussian (ParamSpace S))) := by
  obtain ⟨B_F, _, hB_F⟩ := exists_bound_wirtingerCograd hA
  obtain ⟨H_reg, hH_reg_meas, hH_reg_ae⟩ := exists_measurable_channel_reg hA.hH_meas hA.hH_lip0
  let ν := P.prod (stdGaussian (ParamSpace S))
  let D : Ξ × ParamSpace S → ParamSpace S := fun p ↦
    sampleCompGrad μ F H (oracle θ (ω p.1)) θ (ω p.1) p.2
  have hD_aesm : AEStronglyMeasurable D ν := by
    refine (measurable_sampleCompGrad_of_measurable (α := Ξ × ParamSpace S) μ hA.hF_contDiff
      hH_reg_meas hA.hω_meas horacle.horacle_meas (θ_fn := fun _ ↦ θ) measurable_const
      measurable_fst measurable_snd).aestronglyMeasurable.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := stdGaussian (ParamSpace S))).ae hH_reg_ae] with p hp
    ext i; simp [D, sampleCompGrad_apply, hp θ, hp (θ + μ • p.2), hp (θ - μ • p.2)]
  have hdom4 : Integrable (fun p : Ξ × ParamSpace S ↦ (4 * B_F ^ 2 * L_H0 ^ 2) * ‖p.2‖ ^ 4) ν :=
    (measurePreserving_snd (μ := P)
      (ν := stdGaussian (ParamSpace S))).integrable_comp_of_integrable
      ((integrable_norm_pow_stdGaussian S 4).const_mul (4 * B_F ^ 2 * L_H0 ^ 2))
  have hae_sq : ∀ᵐ p ∂ν, ‖D p‖ ^ 2 ≤ (4 * B_F ^ 2 * L_H0 ^ 2) * ‖p.2‖ ^ 4 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := stdGaussian (ParamSpace S))).ae (hA.hH_lip0.and (horacle.horacle_mem.and hB_F))]
      with p ⟨hlip, hWm, hBp⟩
    exact norm_sq_sampleCompGrad_le hlip hA.hL_H0_nonneg
      (hBp θ (hA.hΘ_subset hθ) (oracle θ (ω p.1)) (hWm θ hθ))
  have hD_sq_int : Integrable (fun p ↦ ‖D p‖ ^ 2) ν := hdom4.mono' (hD_aesm.norm.pow 2)
    (hae_sq.mono fun p hp ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(hD_sq_int.add (integrable_const (1 : ℝ))).mono' hD_aesm
    (Filter.Eventually.of_forall fun p ↦ ?_), hD_sq_int⟩
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖D p‖ - 1)]

/-- Integrability on `jointMeasure P T S` from slicewise integrability on `pathMeasure P T S`. -/
theorem integrable_jointMeasure_of_forall {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {T S : ℕ} {Φ : SamplePath T Ξ S × Fin (T + 1) → ℝ}
    (hint : ∀ t : Fin (T + 1), Integrable (fun path ↦ Φ (path, t)) (pathMeasure P T S)) :
    Integrable Φ (jointMeasure P T S) := by
  rw [jointMeasure_def, show Φ = fun q ↦ ∑ t : Fin (T + 1),
      (Prod.snd ⁻¹' ({t} : Set (Fin (T + 1)))).indicator (fun q' ↦ Φ (q'.1, t)) q by
    ext ⟨a, t₀⟩; symm
    exact (Finset.sum_eq_single t₀ (fun t _ ht ↦ Set.indicator_of_notMem (by simp [ht.symm]) _)
      (fun h ↦ absurd (Finset.mem_univ t₀) h)).trans
      (Set.indicator_of_mem (mem_preimage.2 (mem_singleton t₀)) _)]
  refine integrable_finset_sum_local Finset.univ fun t _ ↦ ?_
  let uFin := Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1)))
  exact ((measurePreserving_fst (μ := pathMeasure P T S)
    (ν := uFin)).integrable_comp_of_integrable (hint t)).indicator
    ((measurableSet_singleton t).preimage measurable_snd)

/-- Expectation over `jointMeasure P T S` of any scalar observable `g` evaluated at the returned
iterate `θ_{t*}` equals the uniform average over `t ∈ Fin (T + 1)` under `pathMeasure P T S`. -/
theorem integral_jointMeasure_izosgaIterate {S M_U T : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P] (μ η : ℝ)
    (Θ : Set (ParamSpace S)) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (ω : Ξ → Ω)
    (oracle : ParamSpace S → Ω → SignalSpace M_U) (θ₀ : ParamSpace S) (g : ParamSpace S → ℝ)
    (hint : ∀ t : Fin (T + 1),
      Integrable (fun path : SamplePath T Ξ S ↦ g (izosgaIterate μ η Θ F H ω oracle θ₀ path t))
        (pathMeasure P T S)) :
    ∫ q, g (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2) ∂(jointMeasure P T S) =
      (1 / ((T : ℝ) + 1)) * ∑ t : Fin (T + 1),
        ∫ path, g (izosgaIterate μ η Θ F H ω oracle θ₀ path t) ∂(pathMeasure P T S) := by
  let Φ : SamplePath T Ξ S × Fin (T + 1) → ℝ := fun q ↦
    g (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)
  have hΦ : Integrable Φ ((pathMeasure P T S).prod
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (T + 1))))) := by
    rw [← jointMeasure_def]; exact integrable_jointMeasure_of_forall hint
  rw [jointMeasure_def, integral_prod_symm Φ hΦ,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset]
  simp [Φ, one_div, smul_eq_mul]

end AlgorithmAndMeasure
end Papers.arxiv_2410_24154
