/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18153.Feller

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Weak Continuity of the Stationary Distribution Mapping $\pi_{j,k}$

Formalizes the weak-continuity theorem for the stationary distribution map
`Papers.arxiv_2403_18153.nearestStationary` ($\pi_{j,k}$) at tie-free probability measures on a
compact metric Borel space. All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18153.tendsto_bind_nearestKernel_of_le`: one-step weak-convergence
  preservation under `nearestKernel (θs n) j k` when `θs →_w θ`, `μs →_w μ`,
  `HasAEDistTiesFree θ`, and `μ ≤ k • θ`.
* `Papers.arxiv_2403_18153.tendsto_nearestStationary_of_hasAEDistTiesFree`: on a compact metric
  Borel space, if `HasAEDistTiesFree θ` and `θs →_w θ`, then
  `nearestStationary (θs n) j k →_w nearestStationary θ j k`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 2.1
  (`\label{sec:Feller}`, lines 342–408): Proposition `\ref{P:Feller}`
  (`tendsto_bind_nearestKernel_of_le`, `tendsto_nearestStationary_of_hasAEDistTiesFree`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

section ContinuityOfPi

private lemma tendsto_pi_of_tendsto {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {θs : ℕ → ProbabilityMeasure S} {θ : ProbabilityMeasure S}
    (hθ : Tendsto θs atTop (𝓝 θ)) (k : ℕ) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin k ↦ (θs n : Measure S)).toProbabilityMeasure)
      atTop (𝓝 (Measure.pi fun _ : Fin k ↦ (θ : Measure S)).toProbabilityMeasure) := by
  induction k with
  | zero =>
    have hconst :
        (fun n ↦ (Measure.pi fun _ : Fin 0 ↦ (θs n : Measure S)).toProbabilityMeasure) =
          fun _ ↦ (Measure.pi fun _ : Fin 0 ↦ (θ : Measure S)).toProbabilityMeasure := by
      ext n A _hA
      simp only [Measure.coe_toProbabilityMeasure]
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [hconst]
    exact tendsto_const_nhds
  | succ k ih =>
    let consCont : S × (Fin k → S) → (Fin (k + 1) → S) := fun p ↦ Fin.cons p.1 p.2
    have hcons_cont : Continuous consCont := by
      refine continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦ ?_) i
      exact (continuous_apply j).comp continuous_snd
    have hprod : Tendsto (fun n ↦ (θs n).prod
        (Measure.pi fun _ : Fin k ↦ (θs n : Measure S)).toProbabilityMeasure)
        atTop (𝓝 (θ.prod (Measure.pi fun _ : Fin k ↦ (θ : Measure S)).toProbabilityMeasure)) :=
      (ProbabilityMeasure.continuous_prod.tendsto _).comp (hθ.prodMk_nhds ih)
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hcons_cont
    have hmap_eq : ∀ ν : ProbabilityMeasure S,
        (ν.prod (Measure.pi fun _ : Fin k ↦ (ν : Measure S)).toProbabilityMeasure).map consCont =
          (Measure.pi fun _ : Fin (k + 1) ↦ (ν : Measure S)).toProbabilityMeasure := by
      intro ν
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
      have hmp :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (ν : Measure S)) 0).symm
      have he_eq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ S) 0).symm =
          consCont := by
        ext p i
        simp [consCont, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simpa only [he_eq] using hmp.map_eq
    simpa only [hmap_eq] using hmap

private lemma integral_bind_nearestKernel_eq_prod {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (ν η : ProbabilityMeasure S)
    (f : BoundedContinuousFunction S ℝ) :
    ∫ x, f x ∂(nearestKernel η j k ∘ₘ (ν : Measure S)) =
      ∫ p : S × (Fin k → S),
        ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)
        ∂((ν.prod (Measure.pi fun _ : Fin k ↦ (η : Measure S)).toProbabilityMeasure :
          ProbabilityMeasure (S × (Fin k → S))) : Measure (S × (Fin k → S))) := by
  let G : S × (Fin k → S) → ℝ := fun p ↦
    ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)
  have hG_int :
      Integrable G ((ν : Measure S).prod (Measure.pi fun _ : Fin k ↦ (η : Measure S))) :=
    Integrable.of_bound
      (measurable_tieGroup_avg j k f).stronglyMeasurable.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun p ↦ norm_tieGroup_avg_le hj1 hjk f p.1 p.2)
  have hbind : ∫ x, f x ∂(nearestKernel η j k ∘ₘ (ν : Measure S)) =
      ∫ s, ∫ x, f x ∂nearestKernel η j k s ∂(ν : Measure S) := by
    rw [Measure.comp_eq_comp_const_apply]
    have hcomp_prob : IsProbabilityMeasure
        ((nearestKernel η j k ∘ₖ Kernel.const Unit (ν : Measure S)) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      infer_instance
    exact Kernel.integral_comp (f.integrable _)
  rw [ProbabilityMeasure.toMeasure_prod, Measure.coe_toProbabilityMeasure, hbind,
    MeasureTheory.integral_prod G hG_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact integral_nearestKernel hj1 hjk s f

/-- **One-step weak convergence preservation under `nearestKernel`**: on a compact metric Borel
space `S`, if `θs →_w θ`, `μs →_w μ`, `HasAEDistTiesFree θ`, and `μ ≤ k • θ`, then
`nearestKernel (θs n) j k ∘ₘ μs n →_w nearestKernel θ j k ∘ₘ μ`. -/
theorem tendsto_bind_nearestKernel_of_le {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {θs μs : ℕ → ProbabilityMeasure S} {θ μ : ProbabilityMeasure S}
    (hθ : Tendsto θs atTop (𝓝 θ)) (hμ : Tendsto μs atTop (𝓝 μ))
    (hfree : HasAEDistTiesFree θ) (hle : (μ : Measure S) ≤ (k : ℝ≥0∞) • (θ : Measure S)) :
    Tendsto
      (fun n ↦ (nearestKernel (θs n) j k ∘ₘ (μs n : Measure S)).toProbabilityMeasure)
      atTop
      (𝓝 (nearestKernel θ j k ∘ₘ (μ : Measure S)).toProbabilityMeasure) := by
  let θk (η : ProbabilityMeasure S) : ProbabilityMeasure (Fin k → S) :=
    (Measure.pi fun _ : Fin k ↦ (η : Measure S)).toProbabilityMeasure
  let P_n (n : ℕ) : ProbabilityMeasure (S × (Fin k → S)) := (μs n).prod (θk (θs n))
  let P : ProbabilityMeasure (S × (Fin k → S)) := μ.prod (θk θ)
  have hP_tend : Tendsto P_n atTop (𝓝 P) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hμ.prodMk_nhds (tendsto_pi_of_tendsto hθ k))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hLHS : ∀ n, ∫ x, f x ∂(nearestKernel (θs n) j k ∘ₘ (μs n : Measure S)) =
      ∫ p, ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)
        ∂(P_n n : Measure (S × (Fin k → S))) :=
    fun n ↦ integral_bind_nearestKernel_eq_prod hj1 hjk (μs n) (θs n) f
  have hRHS : ∫ x, f x ∂(nearestKernel θ j k ∘ₘ (μ : Measure S)) =
      ∫ p, ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)
        ∂(P : Measure (S × (Fin k → S))) :=
    integral_bind_nearestKernel_eq_prod hj1 hjk μ θ f
  simp_rw [Measure.coe_toProbabilityMeasure, hLHS, hRHS]
  let G : S × (Fin k → S) → ℝ := fun p ↦
    ((tieGroup p.1 p.2 j).card : ℝ)⁻¹ * ∑ i ∈ tieGroup p.1 p.2 j, f (p.2 i)
  let D : Set (S × (Fin k → S)) :=
    {p | ∃ a b : Fin k, a ≠ b ∧ dist p.1 (p.2 a) = dist p.1 (p.2 b)}
  have hD_closed : IsClosed D := by
    have hD_eq : D = ⋃ q ∈ (Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≠ q.2),
        {p : S × (Fin k → S) | dist p.1 (p.2 q.1) = dist p.1 (p.2 q.2)} := by
      ext p
      simp [D]
    rw [hD_eq]
    refine isClosed_biUnion_finset fun q _ ↦ ?_
    exact isClosed_eq (continuous_fst.dist ((continuous_apply q.1).comp continuous_snd))
      (continuous_fst.dist ((continuous_apply q.2).comp continuous_snd))
  by_cases hD : D.Nonempty
  · have hP_D : (P : Measure (S × (Fin k → S))) D = 0 := by
      have hD_eq : D = ⋃ (a : Fin k) (b : Fin k) (_ : a ≠ b),
          {p : S × (Fin k → S) | dist p.1 (p.2 a) = dist p.1 (p.2 b)} := by
        ext p; simp [D]
      rw [hD_eq]
      refine measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp only [ne_eq, hab, not_false_eq_true, iUnion_true]
        let E : Set (S × (Fin k → S)) := {p | dist p.1 (p.2 a) = dist p.1 (p.2 b)}
        have hE_meas : MeasurableSet E :=
          (isClosed_eq (continuous_fst.dist ((continuous_apply a).comp continuous_snd))
            (continuous_fst.dist ((continuous_apply b).comp continuous_snd))).measurableSet
        change (P : Measure (S × (Fin k → S))) E = 0
        rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_apply hE_meas]
        have hslice : ∀ s : S,
            (θk θ : Measure (Fin k → S)) (Prod.mk s ⁻¹' E) =
              ((θ : Measure S).prod (θ : Measure S)) {q : S × S | dist s q.1 = dist s q.2} := by
          intro s
          have hmeas : Measurable fun y : Fin k → S ↦ (y a, y b) :=
            (measurable_pi_apply a).prodMk (measurable_pi_apply b)
          have hdist_s : Measurable (dist s) := (continuous_const.dist continuous_id).measurable
          have hset : MeasurableSet {q : S × S | dist s q.1 = dist s q.2} :=
            ((hdist_s.comp measurable_fst).prodMk (hdist_s.comp measurable_snd))
              measurableSet_diagonal
          have hpre : Prod.mk s ⁻¹' E =
              (fun y : Fin k → S ↦ (y a, y b)) ⁻¹'
                {q : S × S | dist s q.1 = dist s q.2} := rfl
          rw [hpre, ← Measure.map_apply hmeas hset]
          exact congrArg (fun m : Measure (S × S) ↦ m {q : S × S | dist s q.1 = dist s q.2})
            (measure_pi_prod_eq (θ : Measure S) hab)
        simp_rw [hslice]
        refine le_bot_iff.mp ?_
        calc
          ∫⁻ s : S, ((θ : Measure S).prod (θ : Measure S))
              {q : S × S | dist s q.1 = dist s q.2} ∂(μ : Measure S)
            ≤ ∫⁻ s : S, ((θ : Measure S).prod (θ : Measure S))
                {q : S × S | dist s q.1 = dist s q.2} ∂((k : ℝ≥0∞) • (θ : Measure S)) :=
              lintegral_mono' hle le_rfl
          _ = (k : ℝ≥0∞) * ∫⁻ s : S,
                ((θ : Measure S).prod (θ : Measure S)) {q : S × S | dist s q.1 = dist s q.2}
                ∂(θ : Measure S) := lintegral_smul_measure _ _
          _ = 0 := by
              have hae_zero :
                  (fun s : S ↦ ((θ : Measure S).prod (θ : Measure S))
                    {q : S × S | dist s q.1 = dist s q.2}) =ᵐ[(θ : Measure S)] 0 := by
                filter_upwards [hasAEDistTiesFree_iff.mp hfree] with s hs
                exact hasNoDistTiesAt_iff.mp ((hasNonatomicDist_iff_hasNoDistTiesAt θ s).mp hs)
              rw [lintegral_congr_ae hae_zero]
              simp
    let χ : ℕ → S × (Fin k → S) → ℝ := fun m p ↦
      min 1 (max 0 (2 * ((m : ℝ) + 1) * Metric.infDist p D - 1))
    have hχ_cont : ∀ m : ℕ, Continuous (χ m) := fun m ↦
      continuous_const.min (continuous_const.max
        ((continuous_const.mul (Metric.continuous_infDist_pt D)).sub continuous_const))
    have hχ_Icc : ∀ m p, 0 ≤ χ m p ∧ χ m p ≤ 1 := fun m p ↦
      ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
    have hχG_cont : ∀ m : ℕ, Continuous (fun p ↦ χ m p * G p) := by
      intro m
      rw [continuous_iff_continuousAt]
      intro p₀
      by_cases hnear : Metric.infDist p₀ D < 1 / (2 * ((m : ℝ) + 1))
      · have hopen :
            IsOpen {p : S × (Fin k → S) | Metric.infDist p D < 1 / (2 * ((m : ℝ) + 1))} :=
          isOpen_lt (Metric.continuous_infDist_pt D) continuous_const
        have hzero : ∀ᶠ p in 𝓝 p₀, χ m p * G p = 0 := by
          filter_upwards [hopen.mem_nhds hnear] with p hp
          have hle0 : 2 * ((m : ℝ) + 1) * Metric.infDist p D - 1 ≤ 0 := by
            have h1 : 2 * ((m : ℝ) + 1) * Metric.infDist p D < 1 := by
              have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
              exact (lt_div_iff₀' hpos).mp hp
            linarith
          have hχ0 : χ m p = 0 := by
            simp [χ, max_eq_left hle0]
          simp [hχ0]
        exact continuousAt_const.congr_of_eventuallyEq hzero
      · have hp₀_not : p₀ ∉ D := fun hpD ↦ by
          have hz : Metric.infDist p₀ D = 0 := Metric.infDist_zero_of_mem hpD
          have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
          linarith
        exact (hχ_cont m).continuousAt.mul
          (continuousAt_tieGroup_avg_of_notMem hj1 hjk f hp₀_not)
    have hχ_one_lim : Tendsto
        (fun m : ℕ ↦ ∫ p, (1 - χ m p) ∂(P : Measure (S × (Fin k → S)))) atTop (𝓝 0) := by
      have hae_not : ∀ᵐ p ∂(P : Measure (S × (Fin k → S))), p ∉ D := by
        simpa [ae_iff] using hP_D
      have hae_lim : ∀ᵐ p ∂(P : Measure (S × (Fin k → S))),
          Tendsto (fun m : ℕ ↦ 1 - χ m p) atTop (𝓝 0) := by
        filter_upwards [hae_not] with p hp
        have hpos : 0 < Metric.infDist p D := (hD_closed.notMem_iff_infDist_pos hD).mp hp
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist p D)
        refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
        have h1 : 1 < ((m : ℝ) + 1) * Metric.infDist p D := by
          have hMm : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
          have hlt : 1 / Metric.infDist p D < (m : ℝ) + 1 := by linarith
          exact (div_lt_iff₀ hpos).mp hlt
        have hge1 : 1 ≤ 2 * ((m : ℝ) + 1) * Metric.infDist p D - 1 := by linarith
        have hχ1 : χ m p = 1 := by
          simp [χ, max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
        linarith
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦
          (continuous_const.sub (hχ_cont m)).measurable.stronglyMeasurable.aestronglyMeasurable)
        (integrable_const _)
        (fun m ↦ Filter.Eventually.of_forall fun p ↦ by
          change ‖1 - χ m p‖ ≤ 1
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχ_Icc m p).2)]
          linarith [(hχ_Icc m p).1])
        hae_lim
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := ‖f‖ + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := ε / (6 * M)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hχ_one_lim δ hδ_pos).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p ↦
      sub_nonneg.mpr (hχ_Icc m p).2)] at hm
    let ψ : BoundedContinuousFunction (S × (Fin k → S)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ 1 - χ m p)
        (continuous_const.sub (hχ_cont m)) 1 fun p ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχ_Icc m p).2)]
        linarith [(hχ_Icc m p).1]
    let H : BoundedContinuousFunction (S × (Fin k → S)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ χ m p * G p) (hχG_cont m) M
        fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_Icc m p).1]
        have hG_le : |G p| ≤ M :=
          (norm_tieGroup_avg_le hj1 hjk f p.1 p.2).trans (by dsimp [M]; linarith)
        calc χ m p * |G p| ≤ 1 * M :=
              mul_le_mul (hχ_Icc m p).2 hG_le (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    have hψ_tend := Metric.tendsto_nhds.mp
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tend) ψ) δ hδ_pos
    have hH_tend := Metric.tendsto_nhds.mp
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tend) H)
      (ε / 3) (by positivity)
    have herr (Q : ProbabilityMeasure (S × (Fin k → S))) :
        |∫ p, G p ∂(Q : Measure (S × (Fin k → S))) -
            ∫ p, H p ∂(Q : Measure (S × (Fin k → S)))| ≤
          M * ∫ p, ψ p ∂(Q : Measure (S × (Fin k → S))) := by
      have hG_int : Integrable G (Q : Measure (S × (Fin k → S))) :=
        Integrable.of_bound
          (measurable_tieGroup_avg j k f).stronglyMeasurable.aestronglyMeasurable ‖f‖
          (Filter.Eventually.of_forall fun p ↦ norm_tieGroup_avg_le hj1 hjk f p.1 p.2)
      have hH_int : Integrable H (Q : Measure (S × (Fin k → S))) := H.integrable _
      have hψ_int : Integrable ψ (Q : Measure (S × (Fin k → S))) := ψ.integrable _
      rw [← integral_sub hG_int hH_int]
      calc
        |∫ p, (G p - H p) ∂(Q : Measure (S × (Fin k → S)))|
          ≤ ∫ p, |G p - H p| ∂(Q : Measure (S × (Fin k → S))) := abs_integral_le_integral_abs
        _ ≤ ∫ p, M * ψ p ∂(Q : Measure (S × (Fin k → S))) := by
            refine integral_mono (hG_int.sub hH_int).abs (hψ_int.const_mul M) fun p ↦ ?_
            have hsub : G p - H p = (1 - χ m p) * G p := by
              change G p - χ m p * G p = (1 - χ m p) * G p
              ring
            rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_Icc m p).2)]
            have hG_le : |G p| ≤ M :=
              (norm_tieGroup_avg_le hj1 hjk f p.1 p.2).trans (by dsimp [M]; linarith)
            exact (mul_le_mul_of_nonneg_left hG_le (sub_nonneg.mpr (hχ_Icc m p).2)).trans_eq
              (mul_comm _ _)
        _ = M * ∫ p, ψ p ∂(Q : Measure (S × (Fin k → S))) := integral_const_mul _ _
    filter_upwards [hψ_tend, hH_tend] with n hnψ hnH
    rw [Real.dist_eq] at hnψ hnH ⊢
    have hψ_n : ∫ p, ψ p ∂(P_n n : Measure (S × (Fin k → S))) < 2 * δ := by
      have h1 : |∫ p, ψ p ∂(P_n n : Measure (S × (Fin k → S))) -
          ∫ p, ψ p ∂(P : Measure (S × (Fin k → S)))| < δ := hnψ
      have h2 : ∫ p, ψ p ∂(P : Measure (S × (Fin k → S))) < δ := hm
      linarith [(abs_lt.mp h1).2]
    have hb1 : |∫ p, G p ∂(P_n n : Measure (S × (Fin k → S))) -
        ∫ p, H p ∂(P_n n : Measure (S × (Fin k → S)))| ≤ M * (2 * δ) :=
      (herr (P_n n)).trans (by nlinarith)
    have hb2 : |∫ p, H p ∂(P_n n : Measure (S × (Fin k → S))) -
        ∫ p, H p ∂(P : Measure (S × (Fin k → S)))| < ε / 3 := hnH
    have hm' : ∫ p, ψ p ∂(P : Measure (S × (Fin k → S))) < δ := hm
    have hb3 : |∫ p, H p ∂(P : Measure (S × (Fin k → S))) -
        ∫ p, G p ∂(P : Measure (S × (Fin k → S)))| ≤ M * δ := by
      rw [abs_sub_comm]
      exact (herr P).trans (by nlinarith)
    have hMδ : M * δ = ε / 6 := by dsimp [δ]; field_simp
    linarith [abs_sub_le (∫ p, G p ∂(P_n n : Measure (S × (Fin k → S))))
      (∫ p, H p ∂(P_n n : Measure (S × (Fin k → S))))
      (∫ p, G p ∂(P : Measure (S × (Fin k → S)))),
      abs_sub_le (∫ p, H p ∂(P_n n : Measure (S × (Fin k → S))))
      (∫ p, H p ∂(P : Measure (S × (Fin k → S))))
      (∫ p, G p ∂(P : Measure (S × (Fin k → S))))]
  · have hG_cont : Continuous G := by
      rw [continuous_iff_continuousAt]
      intro p₀
      exact continuousAt_tieGroup_avg_of_notMem hj1 hjk f (fun hp ↦ hD ⟨p₀, hp⟩)
    let G_bcf : BoundedContinuousFunction (S × (Fin k → S)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup G hG_cont ‖f‖ fun p ↦
        norm_tieGroup_avg_le hj1 hjk f p.1 p.2
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tend) G_bcf

private lemma kernel_pow_succ_left {S : Type*} [MeasurableSpace S] (κ : Kernel S S) (t : ℕ) :
    κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by
  simpa only [Nat.add_comm t 1, pow_one] using Kernel.pow_add κ 1 t

private lemma abs_integral_sub_le_norm_mul_tvDist {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] (α β : Measure S)
    [IsFiniteMeasure α] [IsFiniteMeasure β] (f : BoundedContinuousFunction S ℝ) :
    |∫ x, f x ∂α - ∫ x, f x ∂β| ≤ ‖f‖ * tvDist α β := by
  let τ : Measure S := α ⊓ β
  have hτ_fin : IsFiniteMeasure τ := isFiniteMeasure_of_le α inf_le_left
  have hα_decomp : (α - τ) + τ = α := Measure.sub_add_cancel_of_le inf_le_left
  have hβ_decomp : (β - τ) + τ = β := Measure.sub_add_cancel_of_le inf_le_right
  have hα_sub_fin : IsFiniteMeasure (α - τ) := isFiniteMeasure_of_le α Measure.sub_le
  have hβ_sub_fin : IsFiniteMeasure (β - τ) := isFiniteMeasure_of_le β Measure.sub_le
  have hα_int : ∫ x, f x ∂α = ∫ x, f x ∂(α - τ) + ∫ x, f x ∂τ := by
    conv_lhs => rw [← hα_decomp]
    exact integral_add_measure (f.integrable _) (f.integrable _)
  have hβ_int : ∫ x, f x ∂β = ∫ x, f x ∂(β - τ) + ∫ x, f x ∂τ := by
    conv_lhs => rw [← hβ_decomp]
    exact integral_add_measure (f.integrable _) (f.integrable _)
  have hbound : ∀ (ν : Measure S), [IsFiniteMeasure ν] →
      |∫ x, f x ∂ν| ≤ ‖f‖ * ν.real Set.univ := by
    intro ν _
    calc
      |∫ x, f x ∂ν| ≤ ∫ x, |f x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ‖f‖ ∂ν := integral_mono (f.integrable _).abs (integrable_const _)
          fun x ↦ f.norm_coe_le_norm x
      _ = ‖f‖ * ν.real Set.univ := by simp [mul_comm]
  rw [hα_int, hβ_int, add_sub_add_right_eq_sub]
  calc
    |∫ x, f x ∂(α - τ) - ∫ x, f x ∂(β - τ)|
      ≤ |∫ x, f x ∂(α - τ)| + |∫ x, f x ∂(β - τ)| := abs_sub _ _
    _ ≤ ‖f‖ * (α - τ).real Set.univ + ‖f‖ * (β - τ).real Set.univ :=
        add_le_add (hbound (α - τ)) (hbound (β - τ))
    _ = ‖f‖ * ((α - τ).real Set.univ + (β - τ).real Set.univ) := by ring
    _ = ‖f‖ * tvDist α β := by rw [tvDist_eq_sub_inf_real_univ_add]

/-- **Continuity of the stationary distribution map $\pi_{j,k}$ at tie-free measures**: on a
compact metric Borel space `S`, if `HasAEDistTiesFree θ` and `θs →_w θ`, then
`nearestStationary (θs n) j k →_w nearestStationary θ j k`. -/
theorem tendsto_nearestStationary_of_hasAEDistTiesFree
    {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : 2 ≤ k)
    {θs : ℕ → ProbabilityMeasure S} {θ : ProbabilityMeasure S}
    (hfree : HasAEDistTiesFree θ) (hθ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n ↦ nearestStationary (θs n) j k) atTop (𝓝 (nearestStationary θ j k)) := by
  let stepDist (η : ProbabilityMeasure S) (t : ℕ) : ProbabilityMeasure S :=
    ((nearestKernel η j k ^ t : Kernel S S) ∘ₘ (η : Measure S)).toProbabilityMeasure
  have hstep_tend : ∀ t : ℕ, Tendsto (fun n ↦ stepDist (θs n) t) atTop (𝓝 (stepDist θ t)) := by
    intro t
    induction t with
    | zero =>
      have h0 : ∀ η : ProbabilityMeasure S, stepDist η 0 = η := fun η ↦ by
        apply ProbabilityMeasure.toMeasure_injective
        simp [stepDist, Kernel.one_def, Measure.id_comp]
      simpa only [h0] using hθ
    | succ t ih =>
      have hsucc : ∀ η : ProbabilityMeasure S,
          stepDist η (t + 1) =
            (nearestKernel η j k ∘ₘ (stepDist η t : Measure S)).toProbabilityMeasure :=
        fun η ↦ by
          apply ProbabilityMeasure.toMeasure_injective
          simp only [stepDist, Measure.coe_toProbabilityMeasure, kernel_pow_succ_left,
            ← Measure.comp_assoc]
      have hle : (stepDist θ t : Measure S) ≤ (k : ℝ≥0∞) • (θ : Measure S) := by
        cases t with
        | zero =>
          have h0 : (stepDist θ 0 : Measure S) = (θ : Measure S) := by
            simp [stepDist, Kernel.one_def, Measure.id_comp]
          rw [h0]
          intro A
          rw [smul_apply, smul_eq_mul]
          have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          calc
            (θ : Measure S) A = 1 * (θ : Measure S) A := (one_mul _).symm
            _ ≤ (k : ℝ≥0∞) * (θ : Measure S) A := by gcongr
        | succ t =>
          intro A
          let B : Set S := toMeasurable (θ : Measure S) A
          have hB : MeasurableSet B := measurableSet_toMeasurable (θ : Measure S) A
          have hAB : A ⊆ B := subset_toMeasurable (θ : Measure S) A
          have hθB : (θ : Measure S) B = (θ : Measure S) A := measure_toMeasurable A
          have hcomp : (stepDist θ (t + 1) : Measure S) =
              nearestKernel θ j k ∘ₘ (stepDist θ t : Measure S) := by
            simp [stepDist, kernel_pow_succ_left, ← Measure.comp_assoc]
          rw [hcomp]
          calc
            (nearestKernel θ j k ∘ₘ (stepDist θ t : Measure S)) A
              ≤ (nearestKernel θ j k ∘ₘ (stepDist θ t : Measure S)) B := measure_mono hAB
            _ = ∫⁻ s, nearestKernel θ j k s B ∂(stepDist θ t : Measure S) :=
                Measure.bind_apply hB (Kernel.aemeasurable _)
            _ ≤ ∫⁻ _s, (k : ℝ≥0∞) * (θ : Measure S) B ∂(stepDist θ t : Measure S) :=
                lintegral_mono fun s ↦ nearestKernel_le_mul hj1 hjk s hB
            _ = (k : ℝ≥0∞) * (θ : Measure S) B := by simp
            _ = ((k : ℝ≥0∞) • (θ : Measure S)) A := by simp [hθB, smul_eq_mul]
      simpa only [hsucc] using tendsto_bind_nearestKernel_of_le hj1 hjk hθ ih hfree hle
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := 1 - 1 / (2 : ℝ) ^ (k - 1)
  have hr0 : 0 ≤ r := by
    have hdiv : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    linarith
  have hr1 : r < 1 := by
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) := by positivity
    linarith
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  have htv_tend : Tendsto (fun t : ℕ ↦ 2 * M * r ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 * M)
  obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.mp htv_tend (ε / 3) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
  have hstep_f := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hstep_tend t)) f)
    (ε / 3) (by positivity)
  filter_upwards [hstep_f] with n hn
  rw [Real.dist_eq] at hn ⊢
  have htv_n :
      tvDist (stepDist (θs n) t : Measure S) (nearestStationary (θs n) j k : Measure S) ≤
        2 * r ^ t := by
    have h := tvDist_div_two_pow_comp_nearestStationary_le (θs n) hj1 hjk hk (θs n) t
    change tvDist (stepDist (θs n) t : Measure S)
      (nearestStationary (θs n) j k : Measure S) / 2 ≤ r ^ t at h
    linarith
  have htv_lim : tvDist (stepDist θ t : Measure S) (nearestStationary θ j k : Measure S) ≤
      2 * r ^ t := by
    have h := tvDist_div_two_pow_comp_nearestStationary_le θ hj1 hjk hk θ t
    change tvDist (stepDist θ t : Measure S)
      (nearestStationary θ j k : Measure S) / 2 ≤ r ^ t at h
    linarith
  have hb1 : |∫ x, f x ∂(nearestStationary (θs n) j k : Measure S) -
      ∫ x, f x ∂(stepDist (θs n) t : Measure S)| < ε / 3 := by
    calc
      |∫ x, f x ∂(nearestStationary (θs n) j k : Measure S) -
          ∫ x, f x ∂(stepDist (θs n) t : Measure S)|
        ≤ ‖f‖ * tvDist (nearestStationary (θs n) j k : Measure S)
            (stepDist (θs n) t : Measure S) :=
          abs_integral_sub_le_norm_mul_tvDist _ _ f
      _ = ‖f‖ * tvDist (stepDist (θs n) t : Measure S)
            (nearestStationary (θs n) j k : Measure S) := by rw [tvDist_comm]
      _ ≤ M * (2 * r ^ t) :=
          mul_le_mul (by dsimp [M]; linarith) htv_n tvDist_nonneg hM_pos.le
      _ = 2 * M * r ^ t := by ring
      _ < ε / 3 := ht
  have hb2 : |∫ x, f x ∂(stepDist (θs n) t : Measure S) -
      ∫ x, f x ∂(stepDist θ t : Measure S)| < ε / 3 := hn
  have hb3 : |∫ x, f x ∂(stepDist θ t : Measure S) -
      ∫ x, f x ∂(nearestStationary θ j k : Measure S)| < ε / 3 := by
    calc
      |∫ x, f x ∂(stepDist θ t : Measure S) -
          ∫ x, f x ∂(nearestStationary θ j k : Measure S)|
        ≤ ‖f‖ * tvDist (stepDist θ t : Measure S) (nearestStationary θ j k : Measure S) :=
          abs_integral_sub_le_norm_mul_tvDist _ _ f
      _ ≤ M * (2 * r ^ t) :=
          mul_le_mul (by dsimp [M]; linarith) htv_lim tvDist_nonneg hM_pos.le
      _ = 2 * M * r ^ t := by ring
      _ < ε / 3 := ht
  linarith [abs_sub_le (∫ x, f x ∂(nearestStationary (θs n) j k : Measure S))
    (∫ x, f x ∂(stepDist (θs n) t : Measure S))
    (∫ x, f x ∂(nearestStationary θ j k : Measure S)),
    abs_sub_le (∫ x, f x ∂(stepDist (θs n) t : Measure S))
    (∫ x, f x ∂(stepDist θ t : Measure S))
    (∫ x, f x ∂(nearestStationary θ j k : Measure S))]

end ContinuityOfPi

end Papers.arxiv_2403_18153
