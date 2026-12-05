module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2411_19383.PerturbedSolution

/-!
# Contraction Mapping, Theorem 1.3, and Stationary Solutions in ℝ³

This module completes the existence and uniqueness theory for the double-scale anomalous diffusion
integro-differential equation `-[(-Δ)^{s₁} + (-Δ)^{s₂}] u + ε (K ⋆ g(u)) + f = 0` in `ℝ³`
(`1/4 < s₁ < 3/4`, `s₁ < s₂ < 1`):

1. **Ball self-map and strict contraction `t_g : B_ρ → B_ρ`**:
   `auxContractionMap` restricts `auxSolutionMap` to the closed ball `B_ρ ⊆ H²(ℝ³)` for
   `0 < ρ ≤ 1` and `0 < ε ≤ ρ / H`, proving ball invariance (`norm_auxContractionMap_le`),
   Lipschitz continuity with constant `ε σ < 1` (`dist_auxContractionMap_le`,
   `mul_contractionSigma_lt_one`), and `ContractingWith` (`contractingWith_auxContractionMap`).
2. **Theorem 1.3 (`theorem_1_3`)**:
   Banach's fixed-point theorem yields a unique solution `u_p ∈ B_ρ` of the perturbative equation
   `(\ref{pert})` satisfying `‖u_p‖_{H²(ℝ³)} ≤ ε H` (`perturbedSolution`,
   `norm_perturbedSolution_le`, `perturbedSolution_unique`), with `u_p → 0` in `H²(ℝ³)` as
   `ε → 0⁺` (`tendsto_perturbedSolution_zero`).
3. **Stationary solution reconstruction and nontriviality**:
   `stationaryDoubleScaleSolution_of_perturbed`, `stationaryDoubleScaleSolution_ne_zero`, and
   `exists_stationaryDoubleScaleSolution` show that `u = u₀ + u_p ∈ H²(ℝ³)` is a nontrivial
   stationary solution of `(\ref{p})`.

## Main declarations

* `Papers.arxiv_2411_19383.auxContractionMap`,
  `Papers.arxiv_2411_19383.norm_auxContractionMap_le`,
  `Papers.arxiv_2411_19383.dist_auxContractionMap_le`,
  `Papers.arxiv_2411_19383.mul_contractionSigma_lt_one`,
  `Papers.arxiv_2411_19383.contractingWith_auxContractionMap`.
* `Papers.arxiv_2411_19383.theorem_1_3`,
  `Papers.arxiv_2411_19383.perturbedSolution`,
  `Papers.arxiv_2411_19383.perturbedSolution_mem_closedBall`,
  `Papers.arxiv_2411_19383.perturbedSolution_spec`,
  `Papers.arxiv_2411_19383.norm_perturbedSolution_le`,
  `Papers.arxiv_2411_19383.perturbedSolution_unique`,
  `Papers.arxiv_2411_19383.norm_le_mul_thresholdH_of_isPerturbedDoubleScaleSolution`,
  `Papers.arxiv_2411_19383.tendsto_perturbedSolution_zero`.
* `Papers.arxiv_2411_19383.stationaryDoubleScaleSolution_of_perturbed`,
  `Papers.arxiv_2411_19383.stationaryDoubleScaleSolution_ne_zero`,
  `Papers.arxiv_2411_19383.exists_stationaryDoubleScaleSolution`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * Theorem 1.3 (`lines 481–497`), nontriviality remark (`lines 502–505`), and
    Section 2 fixed-point conclusion (`lines 885–896`, eqs. `(\ref{uh3e})`, `(\ref{r})`,
    `(\ref{pert})`, `(\ref{p})`): `auxContractionMap`, `contractingWith_auxContractionMap`,
    `theorem_1_3`, `perturbedSolution`, `tendsto_perturbedSolution_zero`,
    `stationaryDoubleScaleSolution_of_perturbed`, `stationaryDoubleScaleSolution_ne_zero`,
    `exists_stationaryDoubleScaleSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

private lemma mem_closedBall_zero_norm_le_one
    {ρ : ℝ} (hρ_le : ρ ≤ 1)
    {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hv : v ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ) :
    ‖v‖ ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact hv.trans hρ_le

private lemma convolution_congr_right_ae_stat
    (K : EuclideanSpace ℝ (Fin 3) → ℝ) {G₁ G₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : G₁ =ᵐ[volume] G₂) (x : EuclideanSpace ℝ (Fin 3)) :
    (K ⋆[lsmul ℝ ℝ, volume] G₁) x = (K ⋆[lsmul ℝ ℝ, volume] G₂) x := by
  rw [convolution_lsmul, convolution_lsmul]
  refine integral_congr_ae ?_
  have hmp := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hG
  filter_upwards [hmp] with y hy
  simp only [Function.comp_apply, smul_eq_mul] at hy ⊢
  rw [hy]

/-- Self-map `t_g : B_ρ → B_ρ` induced by the auxiliary linear problem `(\ref{aux})` when
`0 < ρ ≤ 1` and `0 < ε ≤ ρ / H` (`main.tex:475–488`, `728`, `741–743`). -/
def auxContractionMap
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
    (v : Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ) :
    Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ :=
  ⟨auxSolutionMap h hg ε (mem_closedBall_zero_norm_le_one hρ_le v.2), by
    have hH_pos := thresholdH_pos (K₁ := ∫ x : EuclideanSpace ℝ (Fin 3), |K x|)
      h.hs₁_low h.hs₁_high hg.pos_bound
      (norm_nonneg (unperturbedSolution h)) (kernelFracNorm_pos h)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖auxSolutionMap h hg ε (mem_closedBall_zero_norm_le_one hρ_le v.2)‖
        ≤ ε * thresholdH s₁ M ‖unperturbedSolution h‖
            (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ :=
          norm_auxSolutionMap_le h hg hε_pos.le (mem_closedBall_zero_norm_le_one hρ_le v.2)
      _ ≤ (ρ / thresholdH s₁ M ‖unperturbedSolution h‖
            (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) *
            thresholdH s₁ M ‖unperturbedSolution h‖
              (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ :=
          mul_le_mul_of_nonneg_right hε_le hH_pos.le
      _ = ρ := div_mul_cancel₀ ρ hH_pos.ne'⟩

/-- Pointwise norm bound `‖(t_g v : H²(ℝ³))‖ ≤ ε H` for `v ∈ B_ρ`. -/
theorem norm_auxContractionMap_le
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
    (v : Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ) :
    ‖(auxContractionMap h hg hρ_le hε_pos hε_le v :
        RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)‖ ≤
      ε * thresholdH s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ :=
  norm_auxSolutionMap_le h hg hε_pos.le (mem_closedBall_zero_norm_le_one hρ_le v.2)

/-- Distance contraction inequality `dist (t_g v₁) (t_g v₂) ≤ (ε σ) dist v₁ v₂` on `B_ρ`. -/
theorem dist_auxContractionMap_le
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
    (v₁ v₂ : Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ) :
    dist (auxContractionMap h hg hρ_le hε_pos hε_le v₁)
        (auxContractionMap h hg hρ_le hε_pos hε_le v₂) ≤
      (ε * contractionSigma s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) * dist v₁ v₂ := by
  change dist (auxSolutionMap h hg ε (mem_closedBall_zero_norm_le_one hρ_le v₁.2))
      (auxSolutionMap h hg ε (mem_closedBall_zero_norm_le_one hρ_le v₂.2)) ≤
    (ε * contractionSigma s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) *
      dist (v₁ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
        (v₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2)
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_auxSolutionMap_sub_le h hg hε_pos.le
    (mem_closedBall_zero_norm_le_one hρ_le v₁.2)
    (mem_closedBall_zero_norm_le_one hρ_le v₂.2)

/-- Strict contraction factor `ε * σ < 1` under `0 < ρ ≤ 1` and `0 < ε ≤ ρ / H`. -/
theorem mul_contractionSigma_lt_one
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    ε * contractionSigma s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ < 1 := by
  have hH_pos := thresholdH_pos (K₁ := ∫ x : EuclideanSpace ℝ (Fin 3), |K x|)
    h.hs₁_low h.hs₁_high hg.pos_bound
    (norm_nonneg (unperturbedSolution h)) (kernelFracNorm_pos h)
  have hσ_lt := contractionSigma_lt_thresholdH (K₁ := ∫ x : EuclideanSpace ℝ (Fin 3), |K x|)
    h.hs₁_low h.hs₁_high hg.pos_bound
    (norm_pos_iff.mpr (unperturbedSolution_ne_zero h))
    (integral_nonneg fun _ ↦ abs_nonneg _) (kernelFracNorm_pos h)
  calc ε * contractionSigma s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖
      < ε * thresholdH s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ :=
        mul_lt_mul_of_pos_left hσ_lt hε_pos
    _ ≤ (ρ / thresholdH s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) *
          thresholdH s₁ M ‖unperturbedSolution h‖
            (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ :=
        mul_le_mul_of_nonneg_right hε_le hH_pos.le
    _ = ρ := div_mul_cancel₀ ρ hH_pos.ne'
    _ ≤ 1 := hρ_le

/-- `auxContractionMap` is a strict contraction (`ContractingWith`) on `B_ρ`
(`main.tex:885–889`). -/
theorem contractingWith_auxContractionMap
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    ContractingWith
      ⟨ε * contractionSigma s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖,
        mul_nonneg hε_pos.le
          (contractionSigma_nonneg hg.pos_bound.le (norm_nonneg (unperturbedSolution h)))⟩
      (auxContractionMap h hg hρ_le hε_pos hε_le) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul (dist_auxContractionMap_le h hg hρ_le hε_pos hε_le)⟩
  exact_mod_cast mul_contractionSigma_lt_one h hg hρ_le hε_pos hε_le

/-- **Theorem 1.3**: under Assumptions 1.1 and 1.2, for every `ρ ∈ (0, 1]` and
`0 < ε ≤ ρ / H`, the perturbative equation `(\ref{pert})` admits a unique solution
`u_p ∈ B_ρ ⊆ H²(ℝ³)`, characterized as the unique fixed point of `t_g : B_ρ → B_ρ` and
satisfying `‖u_p‖_{H²(ℝ³)} ≤ ε H` (`(\ref{uh3e})`, `main.tex:481–497`). -/
theorem theorem_1_3
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    ∃! u_p : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2,
      u_p ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ ∧
      IsPerturbedDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) u_p ∧
      ‖u_p‖ ≤ ε * thresholdH s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ := by
  let _ : Nonempty (Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ) :=
    ⟨⟨0, Metric.mem_closedBall_self hρ_pos.le⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ) :=
    Metric.isClosed_closedBall.completeSpace_coe
  let hc := contractingWith_auxContractionMap h hg hρ_le hε_pos hε_le
  let u_fp := hc.fixedPoint (auxContractionMap h hg hρ_le hε_pos hε_le)
  have hfp : auxContractionMap h hg hρ_le hε_pos hε_le u_fp = u_fp := hc.fixedPoint_isFixedPt
  have hval : auxSolutionMap h hg ε (mem_closedBall_zero_norm_le_one hρ_le u_fp.2) =
      (u_fp : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :=
    congrArg Subtype.val hfp
  refine ⟨u_fp, ⟨u_fp.2, ?_, ?_⟩, fun u' ⟨hu'_mem, hu'_sol, _⟩ ↦ ?_⟩
  · rw [isPerturbedDoubleScaleSolution_def]
    have hspec := auxSolutionMap_spec h hg ε (mem_closedBall_zero_norm_le_one hρ_le u_fp.2)
    rwa [hval] at hspec
  · rw [← hval]
    exact norm_auxSolutionMap_le h hg hε_pos.le (mem_closedBall_zero_norm_le_one hρ_le u_fp.2)
  · rw [isPerturbedDoubleScaleSolution_def] at hu'_sol
    have hu'_eq : u' = auxSolutionMap h hg ε (mem_closedBall_zero_norm_le_one hρ_le hu'_mem) :=
      auxSolutionMap_unique h hg ε (mem_closedBall_zero_norm_le_one hρ_le hu'_mem) hu'_sol
    have hu'_fp :
        Function.IsFixedPt (auxContractionMap h hg hρ_le hε_pos hε_le) ⟨u', hu'_mem⟩ :=
      Subtype.ext hu'_eq.symm
    exact congrArg Subtype.val (hc.fixedPoint_unique hu'_fp)

/-- The unique perturbative solution `u_p ∈ B_ρ` of `(\ref{pert})` guaranteed by Theorem 1.3. -/
def perturbedSolution
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2 :=
  Classical.choose (theorem_1_3 h hg hρ_pos hρ_le hε_pos hε_le).exists

/-- `perturbedSolution` lies in `Metric.closedBall 0 ρ`. -/
theorem perturbedSolution_mem_closedBall
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    perturbedSolution h hg hρ_pos hρ_le hε_pos hε_le ∈
      Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ :=
  (Classical.choose_spec (theorem_1_3 h hg hρ_pos hρ_le hε_pos hε_le).exists).1

/-- `perturbedSolution` solves the perturbative equation `(\ref{pert})`. -/
theorem perturbedSolution_spec
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    IsPerturbedDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h)
      (perturbedSolution h hg hρ_pos hρ_le hε_pos hε_le) :=
  (Classical.choose_spec (theorem_1_3 h hg hρ_pos hρ_le hε_pos hε_le).exists).2.1

/-- Equation `(\ref{uh3e})`: `‖perturbedSolution ...‖ ≤ ε * thresholdH ...`. -/
theorem norm_perturbedSolution_le
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    ‖perturbedSolution h hg hρ_pos hρ_le hε_pos hε_le‖ ≤
      ε * thresholdH s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ :=
  (Classical.choose_spec (theorem_1_3 h hg hρ_pos hρ_le hε_pos hε_le).exists).2.2

/-- Uniqueness in `B_ρ` of `perturbedSolution`. -/
theorem perturbedSolution_unique
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
    {u' : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu'_mem : u' ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ)
    (hu'_sol : IsPerturbedDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) u') :
    u' = perturbedSolution h hg hρ_pos hρ_le hε_pos hε_le := by
  have hbound : ‖u'‖ ≤ ε * thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ := by
    have hu'_aux := (isPerturbedDoubleScaleSolution_def _ _ _ _ _ _ _).mp hu'_sol
    have heq := auxSolutionMap_unique h hg ε (mem_closedBall_zero_norm_le_one hρ_le hu'_mem) hu'_aux
    rw [heq]
    exact norm_auxSolutionMap_le h hg hε_pos.le (mem_closedBall_zero_norm_le_one hρ_le hu'_mem)
  exact (theorem_1_3 h hg hρ_pos hρ_le hε_pos hε_le).unique
    ⟨hu'_mem, hu'_sol, hbound⟩
    ⟨perturbedSolution_mem_closedBall h hg hρ_pos hρ_le hε_pos hε_le,
      perturbedSolution_spec h hg hρ_pos hρ_le hε_pos hε_le,
      norm_perturbedSolution_le h hg hρ_pos hρ_le hε_pos hε_le⟩

/-- Any solution `u_p ∈ B_ρ` (`0 < ρ ≤ 1`) of `(\ref{pert})` for `0 ≤ ε` satisfies
`‖u_p‖ ≤ ε H`. -/
theorem norm_le_mul_thresholdH_of_isPerturbedDoubleScaleSolution
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1) (hε : 0 ≤ ε)
    {u_p : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu_mem : u_p ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ)
    (hu_sol : IsPerturbedDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) u_p) :
    ‖u_p‖ ≤ ε * thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ := by
  rw [isPerturbedDoubleScaleSolution_def] at hu_sol
  have heq := auxSolutionMap_unique h hg ε (mem_closedBall_zero_norm_le_one hρ_le hu_mem) hu_sol
  rw [heq]
  exact norm_auxSolutionMap_le h hg hε (mem_closedBall_zero_norm_le_one hρ_le hu_mem)

/-- Small-`ε` asymptotic convergence (`main.tex:891`): as `ε → 0⁺`, any family `ε ↦ u_p ε` of
solutions in `B_ρ` (`0 < ρ ≤ 1`) to `(\ref{pert})` converges to `0` in `H²(ℝ³)`. -/
theorem tendsto_perturbedSolution_zero
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ : ℝ} (hρ_le : ρ ≤ 1)
    {u_p : ℝ → RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu_p : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      u_p ε ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ ∧
        IsPerturbedDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) (u_p ε)) :
    Tendsto u_p (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ ↦
      ε * thresholdH s₁ M ‖unperturbedSolution h‖
        (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hcont : Tendsto (fun ε : ℝ ↦
        ε * thresholdH s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
        (𝓝 0) (𝓝 (0 * thresholdH s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hu_p, self_mem_nhdsWithin] with ε ⟨hmem, hsol⟩ hε_pos
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_le_mul_thresholdH_of_isPerturbedDoubleScaleSolution h hg hρ_le
    (le_of_lt hε_pos) hmem hsol

/-- Reconstruction `(\ref{r})`: if `u_p` with `‖u_p‖ ≤ 1` solves the perturbative equation
`(\ref{pert})`, then `u = u₀ + u_p` solves the stationary nonlinear equation `(\ref{p})`
(`main.tex:375–384`, `893–895`). -/
theorem stationaryDoubleScaleSolution_of_perturbed
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ε : ℝ} {u_p : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu_p_norm : ‖u_p‖ ≤ 1)
    (hu_p_sol : IsPerturbedDoubleScaleSolution s₁ s₂ ε K g (unperturbedSolution h) u_p) :
    IsStationaryDoubleScaleSolution s₁ s₂ ε f K g (unperturbedSolution h + u_p) := by
  let u₀ := unperturbedSolution h
  have h0 := (isLinearDoubleScaleSolution_iff
    h.hs₁_pos.le h.hs₁₂.le h.hf_memLp_two).mp (unperturbedSolution_spec h)
  have hp_mem : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + u_p y)) x)
      2 volume :=
    (memLp_two_convolution_r3 h.hK_l1
      (memLp_two_comp_add u₀ u_p hu_p_norm hg.contDiffOn hg.hg_zero)).const_mul ε
  have hp := (isLinearDoubleScaleSolution_iff
    h.hs₁_pos.le h.hs₁₂.le hp_mem).mp
    ((isPerturbedDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp hu_p_sol)
  have hmono_add : mono h.two_mul_s₂_le_two (u₀ + u_p) =
      mono h.two_mul_s₂_le_two u₀ + mono h.two_mul_s₂_le_two u_p :=
    toLp_injective (by simp)
  have hsum_sol : IsLinearDoubleScaleSolution s₁ s₂
      ((fun x : EuclideanSpace ℝ (Fin 3) ↦
          ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u₀ y + u_p y)) x) + f)
      (mono h.two_mul_s₂_le_two (u₀ + u_p)) := by
    refine (isLinearDoubleScaleSolution_iff
      h.hs₁_pos.le h.hs₁₂.le (hp_mem.add h.hf_memLp_two)).mpr ?_
    rw [hmono_add, map_add, add_comm (doubleScaleLaplacianLp _ _ _ _ (mono _ u₀)),
      hp, h0, MemLp.toLp_add hp_mem h.hf_memLp_two]
  refine (isStationaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mpr ?_
  refine hsum_sol.congr_ae (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  congr 2
  refine convolution_congr_right_ae_stat K ?_ x
  filter_upwards [Lp.coeFn_add u₀.toLp u_p.toLp] with y hy
  have hval : (u₀ + u_p) y = u₀ y + u_p y := by
    change (u₀.toLp + u_p.toLp) y = u₀.toLp y + u_p.toLp y
    rw [hy, Pi.add_apply]
  rw [hval]

/-- Nontriviality of any stationary solution `u` to `(\ref{p})` (`main.tex:502–505`): since `f` is
nontrivial and `g 0 = 0`, `u = 0` is impossible. -/
theorem stationaryDoubleScaleSolution_ne_zero
    {s₁ s₂ ε : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg0 : g 0 = 0)
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu : IsStationaryDoubleScaleSolution s₁ s₂ ε f K g u) :
    u ≠ 0 := by
  intro hu0
  have hsol := (isStationaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp hu
  have hconv_zero : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ε * (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u y)) x + f x) =
      f := by
    ext x
    have hgu : (fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u y)) =ᵐ[volume] 0 := by
      have hu_ae : (u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with y hy
        change u.toLp y = 0
        rw [hu0, toLp_zero, hy, Pi.zero_apply]
      filter_upwards [hu_ae] with y hy
      simp [hy, hg0]
    have hc0 : (K ⋆[lsmul ℝ ℝ, volume] fun y : EuclideanSpace ℝ (Fin 3) ↦ g (u y)) x = 0 := by
      rw [convolution_congr_right_ae_stat K hgu x, convolution_lsmul]
      simp
    rw [hc0, mul_zero, zero_add]
  rw [hconv_zero, hu0] at hsol
  exact unperturbedSolution_ne_zero h (unperturbedSolution_unique h hsol).symm

/-- Existence of a nontrivial stationary solution `u = u₀ + u_p ∈ H²(ℝ³)` to `(\ref{p})`
under Assumptions 1.1 and 1.2 (`main.tex:481–505`, `893–895`). -/
theorem exists_stationaryDoubleScaleSolution
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg : IsAdmissibleNonlinearity (unperturbedSolution h) M g)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    ∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2,
      IsStationaryDoubleScaleSolution s₁ s₂ ε f K g u ∧
      u ≠ 0 ∧
      ‖u - unperturbedSolution h‖ ≤
        ε * thresholdH s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖ := by
  let u_p := perturbedSolution h hg hρ_pos hρ_le hε_pos hε_le
  have hu_mem := perturbedSolution_mem_closedBall h hg hρ_pos hρ_le hε_pos hε_le
  have hu_sol := perturbedSolution_spec h hg hρ_pos hρ_le hε_pos hε_le
  have hu_norm := norm_perturbedSolution_le h hg hρ_pos hρ_le hε_pos hε_le
  have hstat := stationaryDoubleScaleSolution_of_perturbed h hg
    (mem_closedBall_zero_norm_le_one hρ_le hu_mem) hu_sol
  refine ⟨unperturbedSolution h + u_p, hstat,
    stationaryDoubleScaleSolution_ne_zero h hg.hg_zero hstat, ?_⟩
  simpa only [add_sub_cancel_left] using hu_norm

end Papers.arxiv_2411_19383
