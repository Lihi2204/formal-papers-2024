/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v1), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15016.ConvexRates
public import Papers.arxiv_2402_15016.StrongConvexConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Formal Disproofs of Compiled-Source Statement Discrepancies

This module commits compiling Lean counterexamples on genuine Euclidean carriers satisfying all
standing paper assumptions (`Revision3_Sept24.tex`) for the three statement discrepancies documented
in `README.md#formalization-notes`:

1. **Infeasible starting point at `k = 0`** (`\label{lemma_feasSMBA}`, `\eqref{eq:lem_feasSMBA}`):
   Algorithm 1 selects `x₀ ∈ ℝ^n`, whereas `lemma_feasSMBA` applies `x_k = Π_{\mathcal{Y}}(x_k)`
   at `k = 0`; when `x₀ ∉ \mathcal{Y}`, `(1 / 2) dist^2(x₀, X) - α₀^2 B_f^2 ≤ dist^2(v₀, X)`
   fails at `k = 0` under all standing assumptions (`erratum_lemma_feasSMBA_zero`).
2. **Feasibility bound for weighted convex averages** (`\label{Th:convex_case2SMBA}`):
   dropping `2 𝔼[f(\hat{x}_k) - f^*]` when `\hat{x}_k ∉ X` invalidates the literal feasibility
   upper bound with prefactor `α₀ c \mathcal{B}_h^2 / (β (1 - β))` and constant
   `C_{β, c, \mathcal{B}_h} B_f^2` (`erratum_th_convex_case2SMBA_feas`).
3. **Squared-sum bound for Schedule 1** (`Section 4.1`, stepsize choice (1)):
   for `α_t = α₀ / (√(t + 2) ln(t + 2))` and every `α₀ > 0`, the partial sum
   `∑_{t=1}^{k+1} α_t^2` exceeds `α₀^2 / ln 3` for sufficiently large `k`
   (`erratum_schedule1_sq_sum`).

## Main declarations

- `erratum_lemma_feasSMBA_zero`: genuine 1D counterexample at `k = 0` when `x₀ ∉ Y`.
- `erratum_th_convex_case2SMBA_feas`: genuine 1D fixed-point counterexample at `k = 15`
  satisfying every standing and local hypothesis of `\label{Th:convex_case2SMBA}` while strictly
  violating its literal feasibility bound.
- `erratum_schedule1_sq_sum`: unconditional asymptotic disproof of the Schedule 1 bound
  `∑_{t=1}^{k+1} α_t^2 ≤ α₀^2 / ln 3` for all `α₀ > 0`.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Sections 3 and 4:

- Algorithm 1 & `\label{lemma_feasSMBA}` (`\eqref{eq:lem_feasSMBA}`):
  `erratum_lemma_feasSMBA_zero`.
- Theorem `\label{Th:convex_case2SMBA}`: `erratum_th_convex_case2SMBA_feas`.
- Section 4.1, Schedule 1 (`α_t = α₀ / (√(t + 2) ln(t + 2))`): `erratum_schedule1_sq_sum`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-- Concrete 1D closed interval domain `Y = [0, 1]` used in compiled-source disproofs. -/
def errY : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1}

/-- Basic topological and convexity properties (`Nonempty`, `IsClosed`, `Convex`) of `errY`. -/
theorem errY_props : errY.Nonempty ∧ IsClosed errY ∧ Convex ℝ errY := by
  refine ⟨⟨0, by simp [errY]⟩, ?_, ?_⟩
  · exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
  · intro x hx y hy a b ha hb _
    simp only [errY, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩

private lemma hilbertProj_errY_of_one_le {z : EuclideanSpace ℝ (Fin 1)} (hz : 1 ≤ z 0) :
    hilbertProj errY errY_props.1 errY_props.2.1 errY_props.2.2 z = WithLp.toLp 2 ![1] := by
  symm
  rw [eq_hilbertProj_iff errY_props.1 errY_props.2.1 errY_props.2.2]
  refine ⟨by simp [errY], fun y hy ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply, Matrix.cons_val_zero]
  have hy1 : y 0 ≤ 1 := (Set.mem_Icc.mp hy).2
  nlinarith

/-! ### Erratum 1: Unconstrained `x₀ ∉ Y` at `k = 0` (`\label{lemma_feasSMBA}`) -/

section ErratumInit

/-- Genuine 1D counterexample showing that under all standing assumptions on the problem and
stepsize with `x₀ ∈ ℝ^1 \ Y` (`Y = [0, 1]`, `X = Y`, `f = 0`, `h = -1`, `α_k = 1`, `β = 1/2`),
the feasibility inequality fails at `k = 0`:
`dist^2(v₀, X) = 0 < 1/2 = (1/2) dist^2(x₀, X) - α₀^2 B_f^2`. -/
theorem erratum_lemma_feasSMBA_zero :
    let h : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun _ _ ↦ -1
    let gh : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let L : Unit → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let gf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let P : Measure Unit := Measure.dirac ()
    let μ : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let α : ℕ → ℝ := fun _ ↦ 1
    let β : ℝ := 1 / 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let X := feasibleSet errY h
    IsStrongSubgradOn errY 0 f gf ∧
      IsSmoothConstraint errY h gh L ∧
      (∀ η : Unit, ConvexOn ℝ errY (fun z ↦ h z η)) ∧
      IsLinearRegular errY X P h 1 ∧
      IsIIDSample ξ P μ ∧
      (optSet X f).Nonempty ∧
      (∀ s : Unit, IsBoundedPath errY X
        (errY_props.1.mono fun z hz ↦ mem_feasibleSet_iff.mpr ⟨hz, fun _ ↦ by norm_num [h]⟩)
        (isClosed_feasibleSet errY_props.2.1 fun _ x _ ↦ continuousAt_const.continuousWithinAt)
        (convex_feasibleSet errY_props.2.2 fun _ ↦ convexOn_const (-1) errY_props.2.2)
        errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀ (fun k ↦ ξ k s)
        0 0 1 1) ∧
      0 < smbaBhSq 1 1 1 ∧
      x₀ ∉ errY ∧
      Metric.infDist
          (smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
            (fun k ↦ ξ k ()) 0) X ^ 2 <
        (1 / 2 : ℝ) * Metric.infDist
          (smbaSeqX errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
            (fun k ↦ ξ k ()) 0) X ^ 2 - α 0 ^ 2 * 0 ^ 2 := by
  intro h gh L f gf P μ ξ α β x₀ X
  have hXeq : X = errY := by
    ext x
    simp [X, mem_feasibleSet_iff, h]
  have hneX : X.Nonempty := by rw [hXeq]; exact errY_props.1
  have hclX : IsClosed X := by rw [hXeq]; exact errY_props.2.1
  have hconvX : Convex ℝ X := by rw [hXeq]; exact errY_props.2.2
  have hSmooth : IsSmoothConstraint errY h gh L := by
    refine ⟨fun _ ↦ zero_lt_one, fun _ x _ ↦ ?_, fun _ _ _ _ _ ↦ by simp [gh, L]⟩
    have h0 : innerSL ℝ (0 : EuclideanSpace ℝ (Fin 1)) = 0 := map_zero (innerSL ℝ)
    simpa only [gh, h0] using hasFDerivAt_const (-1 : ℝ) x
  have hConv : ∀ η : Unit, ConvexOn ℝ errY (fun z ↦ h z η) :=
    fun _ ↦ convexOn_const (-1) errY_props.2.2
  have hLin : IsLinearRegular errY X P h 1 := by
    refine ⟨zero_lt_one, fun _ _ ↦ integrable_dirac eNorm_lt_top, fun y hy ↦ ?_⟩
    have hyX : y ∈ X := hXeq ▸ hy
    simp [Metric.infDist_zero_of_mem hyX, h]
  have hIID : IsIIDSample ξ P μ :=
    isIIDSample_dirac_const () ()
  have hneOpt : (optSet X f).Nonempty := by
    obtain ⟨w, hw⟩ := hneX
    exact ⟨w, hw, fun _ _ ↦ le_rfl⟩
  have hbnd : ∀ s : Unit, IsBoundedPath errY X
      (errY_props.1.mono fun z hz ↦ mem_feasibleSet_iff.mpr ⟨hz, fun _ ↦ by norm_num [h]⟩)
      (isClosed_feasibleSet errY_props.2.1 fun _ x _ ↦ continuousAt_const.continuousWithinAt)
      (convex_feasibleSet errY_props.2.2 fun _ ↦ convexOn_const (-1) errY_props.2.2)
      errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀ (fun k ↦ ξ k s) 0 0 1 1 :=
    fun _ _ ↦ ⟨by simp [gf], by simp [gf], fun _ ↦ by simp [gh], fun _ ↦ by norm_num [h]⟩
  have hv0_eq :
      smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
        (fun k ↦ ξ k ()) 0 = WithLp.toLp 2 ![1] := by
    rw [smbaSeqV_def, smbaSeqX_zero, smbaV_def]
    simp only [gf, smul_zero, sub_zero]
    exact hilbertProj_errY_of_one_le (by simp [x₀])
  have hv0_mem : WithLp.toLp 2 ![1] ∈ X := by
    rw [hXeq]
    simp [errY]
  have hx0_proj :
      hilbertProj X hneX hclX hconvX x₀ = WithLp.toLp 2 ![1] := by
    symm
    rw [eq_hilbertProj_iff hneX hclX hconvX]
    refine ⟨hv0_mem, fun y hy ↦ ?_⟩
    rw [hXeq] at hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
      Matrix.cons_val_zero, x₀]
    have hy1 : y 0 ≤ 1 := (Set.mem_Icc.mp hy).2
    nlinarith
  have hx0_dist : Metric.infDist x₀ X ^ 2 = 1 := by
    rw [infDist_sq_eq_norm_sub_hilbertProj_sq X hneX hclX hconvX x₀, hx0_proj,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [x₀]
    norm_num
  have hv0_dist :
      Metric.infDist
          (smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
            (fun k ↦ ξ k ()) 0) X ^ 2 = 0 := by
    rw [hv0_eq, Metric.infDist_zero_of_mem hv0_mem, zero_pow two_ne_zero]
  refine ⟨⟨le_rfl, fun _ _ _ _ ↦ by simp [f, gf]⟩, hSmooth, hConv, hLin, hIID, hneOpt, hbnd,
    smbaBhSq_pos_of_ne_zero one_ne_zero 1 1, fun hx0 ↦ ?_, ?_⟩
  · simp [errY, x₀] at hx0
  · rw [hv0_dist, smbaSeqX_zero, hx0_dist]
    norm_num [α]

end ErratumInit

/-! ### Erratum 2: Literal feasibility bound in `\label{Th:convex_case2SMBA}` -/

section ErratumFeasBound

/-- Genuine 1D fixed-point counterexample satisfying every standing and local hypothesis for convex
ergodic convergence, in which the unscaled feasibility bound with prefactor
`α₀ c \mathcal{B}_h^2 / (β (1 - β))` and constant `C_{β, c, \mathcal{B}_h} B_f^2` fails strictly
at `k = 15`: `0.81 = LHS > RHS = 329 / 450 ≈ 0.7311`. -/
theorem erratum_th_convex_case2SMBA_feas :
    let h : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun x _ ↦ 1 - x 0
    let gh : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 ![-1]
    let L : Unit → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let gf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let P : Measure Unit := Measure.dirac ()
    let μ : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let α : ℕ → ℝ := fun _ ↦ 1 / 10
    let β : ℝ := 1 / 10
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
    let X := feasibleSet errY h
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    X = {xStar} ∧
      IsStrongSubgradOn errY 0 f gf ∧
      IsSmoothConstraint errY h gh L ∧
      (∀ η : Unit, ConvexOn ℝ errY (fun z ↦ h z η)) ∧
      IsLinearRegular errY X P h 1 ∧
      IsIIDSample ξ P μ ∧
      x₀ ∈ errY ∧
      0 < β ∧ β < 1 ∧ (∀ t : ℕ, 0 < α t) ∧ Antitone α ∧
      xStar ∈ optSet X f ∧
      (∀ s : Unit, IsBoundedPath errY X
        ⟨xStar, mem_feasibleSet_iff.mpr ⟨by simp [errY, xStar], fun _ ↦ by simp [h, xStar]⟩⟩
        (isClosed_feasibleSet errY_props.2.1 fun _ x _ ↦
          (continuous_const.sub (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).continuousAt
            |>.continuousWithinAt)
        (convex_feasibleSet errY_props.2.2 fun _ ↦ ⟨errY_props.2.2, fun x _ y _ a b _ _ hab ↦ by
          simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith⟩)
        errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀ (fun k ↦ ξ k s) 1 1 1 1) ∧
      0 < smbaBhSq 1 1 1 ∧
      (α 0 * 1 * smbaBhSq 1 1 1 / (β * (1 - β))) *
          (‖x₀ - xStar‖ ^ 2 / smbaWeightSum α 15 +
            smbaConvConst 1 1 1 1 β * 1 ^ 2 * (smbaWeightSqSum α 15 / smbaWeightSum α 15)) <
        ∫ s, Metric.infDist
          (smbaWeightedAvgX errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β α x₀
            (fun t ↦ ξ t s) 15) X ^ 2 ∂μ := by
  intro h gh L f gf P μ ξ α β x₀ X xStar
  have hXeq : X = {xStar} := by
    ext x
    rw [mem_feasibleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxY, hh⟩
      have hx_le : x 0 ≤ 1 := (Set.mem_Icc.mp hxY).2
      have h1_le : 1 ≤ x 0 := by
        have h0 := hh ()
        dsimp only [h] at h0
        linarith
      apply PiLp.ext
      intro i
      fin_cases i
      simp [xStar]
      linarith
    · rintro rfl
      exact ⟨by simp [errY, xStar], fun _ ↦ by simp [h, xStar]⟩
  have hx0Y : x₀ ∈ errY := by
    simp only [errY, mem_ofPred_eq, mem_Icc, x₀, Matrix.cons_val_zero]
    norm_num
  have hStrongF : IsStrongSubgradOn errY 0 f gf := by
    refine ⟨le_rfl, fun x _ y _ ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [f, gf, star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
      Matrix.cons_val_zero, zero_div, zero_mul, add_zero]
    linarith
  have hSmooth : IsSmoothConstraint errY h gh L := by
    refine ⟨fun _ ↦ zero_lt_one, fun _ x _ ↦ ?_, fun _ _ _ _ _ ↦ by simp [gh, L]⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c _
    refine Eventually.of_forall fun z ↦ ?_
    have hlin : (innerSL ℝ (gh x ())) z = -(z 0) := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [gh, star_trivial, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      ring
    have hdiff : h (x + z) () - h x () - (innerSL ℝ (gh x ())) z = 0 := by
      rw [hlin]
      simp only [h, PiLp.add_apply]
      ring
    rw [hdiff, norm_zero]
    positivity
  have hConv : ∀ η : Unit, ConvexOn ℝ errY (fun z ↦ h z η) := fun _ ↦
    ⟨errY_props.2.2, fun x _ y _ a b _ _ hab ↦ by
      simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith⟩
  have hLin : IsLinearRegular errY X P h 1 := by
    refine ⟨zero_lt_one, fun _ _ ↦ integrable_dirac eNorm_lt_top, fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := Set.mem_Icc.mp hy
    rw [hXeq, Metric.infDist_singleton, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, integral_dirac]
    simp only [PiLp.sub_apply, xStar, Matrix.cons_val_zero, h]
    rw [max_eq_left (by linarith)]
    nlinarith
  have hIID : IsIIDSample ξ P μ :=
    isIIDSample_dirac_const () ()
  have hxStarOpt : xStar ∈ optSet X f := by
    rw [hXeq, mem_optSet_iff]
    exact ⟨mem_singleton xStar, fun y hy ↦ (mem_singleton_iff.mp hy ▸ le_rfl)⟩
  have hStepFixed : smbaStep errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L
      (1 / 10) (1 / 10) () x₀ = x₀ := by
    have hu : x₀ - (1 / 10 : ℝ) • gf x₀ = (0 : EuclideanSpace ℝ (Fin 1)) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [x₀, gf]
    have h0Y : (0 : EuclideanSpace ℝ (Fin 1)) ∈ errY := by simp [errY]
    have hv0 : smbaV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf (1 / 10) x₀ = 0 := by
      rw [smbaV_def, hu]
      exact hilbertProj_eq_self errY_props.1 errY_props.2.1 errY_props.2.2 h0Y
    have hpos : 0 < h (0 : EuclideanSpace ℝ (Fin 1)) () := by simp [h]
    have hR : quadBallRadius (fun z ↦ h z ()) (fun z ↦ gh z ()) (L ()) 0 ≤ 0 := by
      rw [quadBallRadius_def]
      have hgn : ‖gh (0 : EuclideanSpace ℝ (Fin 1)) ()‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp [gh]
      rw [hgn]
      simp [h, L]
    have hz : smbaZ h gh L (1 / 10) 0 () = x₀ := by
      rw [smbaZ_eq_gradStep_of_radius_nonpos (1 / 10) hpos hR]
      apply PiLp.ext
      intro i
      fin_cases i
      simp [gh, L, x₀]
    rw [smbaStep_def, smbaX_def, hv0, hz]
    exact hilbertProj_eq_self errY_props.1 errY_props.2.1 errY_props.2.2 hx0Y
  have hSeqX : ∀ k : ℕ, smbaSeqX errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
      (fun _ ↦ ()) k = x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => rw [smbaSeqX_succ, ih]; exact hStepFixed
  have hSeqV : ∀ k : ℕ, smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
      (fun _ ↦ ()) k = 0 := fun k ↦ by
    rw [smbaSeqV_def, hSeqX k, smbaV_def]
    have hu : x₀ - α k • gf x₀ = (0 : EuclideanSpace ℝ (Fin 1)) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [α, x₀, gf]
    rw [hu]
    exact hilbertProj_eq_self errY_props.1 errY_props.2.1 errY_props.2.2 (by simp [errY])
  have hbnd : ∀ s : Unit, IsBoundedPath errY X
      ⟨xStar, mem_feasibleSet_iff.mpr ⟨by simp [errY, xStar], fun _ ↦ by simp [h, xStar]⟩⟩
      (isClosed_feasibleSet errY_props.2.1 fun _ x _ ↦
        (continuous_const.sub (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).continuousAt
          |>.continuousWithinAt)
      (convex_feasibleSet errY_props.2.2 fun _ ↦ ⟨errY_props.2.2, fun x _ y _ a b _ _ hab ↦ by
        simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith⟩)
      errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀ (fun k ↦ ξ k s) 1 1 1 1 := by
    intro s k
    have hgf1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖gf z‖ ≤ 1 := fun z ↦ by
      have hsq : ‖gf z‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp [gf]
      nlinarith [norm_nonneg (gf z)]
    have hgh1 : ‖gh (smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
        (fun t ↦ ξ t s) k) ()‖ ≤ 1 := by
      have hsq : ‖gh (smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
          (fun t ↦ ξ t s) k) ()‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp [gh]
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (hsq.le.trans_eq (one_pow 2).symm)
    refine ⟨hgf1 0, hgf1 0, fun _ ↦ hgh1, fun _ ↦ ?_⟩
    have hvz : smbaSeqV errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β x₀
        (fun t ↦ ξ t s) k = 0 := hSeqV k
    rw [hvz]
    simp [h]
  have hAvg : smbaWeightedAvgX errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β α x₀
      (fun _ ↦ ()) 15 = x₀ := by
    rw [smbaWeightedAvgX_def]
    simp_rw [hSeqX]
    rw [← Finset.sum_smul, ← smbaWeightSum_def]
    have hS : smbaWeightSum α 15 = 3 / 2 := by
      rw [smbaWeightSum_def]
      simp [α]
      norm_num
    rw [smul_smul, inv_mul_cancel₀ (by rw [hS]; norm_num), one_smul]
  refine ⟨hXeq, hStrongF, hSmooth, hConv, hLin, hIID, hx0Y, by norm_num, by norm_num,
    fun _ ↦ by norm_num [α], fun _ _ _ ↦ le_rfl, hxStarOpt, hbnd,
    smbaBhSq_pos_of_ne_zero one_ne_zero 1 1, ?_⟩
  have hRHS :
      (α 0 * 1 * smbaBhSq 1 1 1 / (β * (1 - β))) *
          (‖x₀ - xStar‖ ^ 2 / smbaWeightSum α 15 +
            smbaConvConst 1 1 1 1 β * 1 ^ 2 * (smbaWeightSqSum α 15 / smbaWeightSum α 15)) =
        329 / 450 := by
    have hnorm : ‖x₀ - xStar‖ ^ 2 = 81 / 100 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [x₀, xStar]
      norm_num
    have hS : smbaWeightSum α 15 = 3 / 2 := by
      rw [smbaWeightSum_def]
      simp [α]
      norm_num
    have hS2 : smbaWeightSqSum α 15 = 3 / 20 := by
      rw [smbaWeightSqSum_def]
      simp [α]
      norm_num
    rw [hnorm, hS, hS2, smbaBhSq_def, smbaConvConst_def, smbaBhSq_def]
    norm_num [α, β]
  have hLHS :
      ∫ s, Metric.infDist
          (smbaWeightedAvgX errY errY_props.1 errY_props.2.1 errY_props.2.2 gf h gh L α β α x₀
            (fun t ↦ ξ t s) 15) X ^ 2 ∂μ = 81 / 100 := by
    rw [integral_dirac]
    simp only [ξ]
    rw [hAvg, hXeq, Metric.infDist_singleton, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one]
    simp [x₀, xStar]
    norm_num
  rw [hRHS, hLHS]
  norm_num

end ErratumFeasBound

/-! ### Erratum 3: Schedule 1 squared-sum bound (`Section 4.1`) -/

section ErratumSchedule1

/-- For every `α₀ > 0`, the Schedule 1 stepsize sequence `α_t = α₀ / (√(t + 2) ln(t + 2))`
strictly exceeds `α₀^2 / ln 3` for sufficiently large `k`. -/
theorem erratum_schedule1_sq_sum {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ k : ℕ, α₀ ^ 2 / Real.log 3 < ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepSqrtLog α₀ t ^ 2 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hgap : 0 < 1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 4 - 1 / Real.log 3 := by
    have hsub : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      linarith
    have hlogdiv : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have hmul : 3 * (Real.log 4 - Real.log 3) * Real.log 3 < Real.log 4 := by
      have h1 : 3 * (Real.log 4 - Real.log 3) ≤ 1 := by linarith [hsub, hlogdiv]
      calc
        3 * (Real.log 4 - Real.log 3) * Real.log 3 ≤ 1 * Real.log 3 :=
          mul_le_mul_of_nonneg_right h1 hlog3.le
        _ = Real.log 3 := one_mul _
        _ < Real.log 4 := hlog34
    have hfrac :
        (Real.log 4 - Real.log 3) / (Real.log 3 * Real.log 4) < 1 / (3 * Real.log 3 ^ 2) := by
      rw [div_lt_div_iff₀ (mul_pos hlog3 hlog4) (by positivity)]
      nlinarith
    have heq : 1 / Real.log 3 - 1 / Real.log 4 =
        (Real.log 4 - Real.log 3) / (Real.log 3 * Real.log 4) := by
      field_simp [hlog3.ne', hlog4.ne']
    linarith
  set δ : ℝ := 1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 4 - 1 / Real.log 3
  have htend : Tendsto (fun k : ℕ ↦ (Real.log ((k : ℝ) + 4))⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hgap)).exists_forall_of_atTop
  refine ⟨max N 1, ?_⟩
  set k : ℕ := max N 1
  have hkN : N ≤ k := le_max_left N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hlog_small : 1 / Real.log ((k : ℝ) + 4) < δ := by
    simpa only [one_div] using hN k hkN
  have hsplit : ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepSqrtLog α₀ t ^ 2 =
      smbaStepSqrtLog α₀ 1 ^ 2 + ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1 + 1),
      show (1 : ℕ) + 1 = 2 by rfl, Finset.Ico_add_one_right_eq_Icc]
  have h1sq : smbaStepSqrtLog α₀ 1 ^ 2 = α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2)) := by
    rw [smbaStepSqrtLog_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    ring
  have htail_eq : ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 =
      α₀ ^ 2 * ∑ n ∈ Finset.Ico 4 (k + 4), 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by
    have hrw : ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 =
        α₀ ^ 2 * ∑ t ∈ Finset.Icc 2 (k + 1),
          1 / (((t : ℝ) + 2) * Real.log ((t : ℝ) + 2) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smbaStepSqrtLog_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hrw]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, show (4 : ℕ) = 2 + 2 by rfl,
      show k + 4 = k + 1 + 1 + 2 by omega,
      ← Finset.sum_Ico_add' (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2)) 2 (k + 1 + 1) 2]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    rfl
  have htel : 1 / Real.log 4 - 1 / Real.log ((k : ℝ) + 4) ≤
      ∑ n ∈ Finset.Ico 4 (k + 4), 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by
    have hle : ∑ n ∈ Finset.Ico 4 (k + 4),
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) ≤
        ∑ n ∈ Finset.Ico 4 (k + 4), 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) :=
      Finset.sum_le_sum fun n hn ↦
        inv_log_sub_inv_log_succ_le (by have := (Finset.mem_Ico.mp hn).1; omega)
    have hsum : ∀ m : ℕ, 4 ≤ m →
        ∑ n ∈ Finset.Ico 4 m, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) =
          1 / Real.log 4 - 1 / Real.log (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [Finset.sum_Ico_succ_top hj, ih]
        have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hj1]
        ring
    have heq : 1 / Real.log 4 - 1 / Real.log ((k + 4 : ℕ) : ℝ) =
        1 / Real.log 4 - 1 / Real.log ((k : ℝ) + 4) := by
      push_cast
      rfl
    exact (hsum (k + 4) (by omega) |>.trans heq).symm.trans_le hle
  have hstrict : 1 / Real.log 3 <
      1 / (3 * Real.log 3 ^ 2) + (1 / Real.log 4 - 1 / Real.log ((k : ℝ) + 4)) := by
    dsimp only [δ] at hlog_small
    linarith
  have hmul_strict :
      α₀ ^ 2 * (1 / Real.log 3) <
        α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + (1 / Real.log 4 - 1 / Real.log ((k : ℝ) + 4))) :=
    mul_lt_mul_of_pos_left hstrict (sq_pos_of_pos hα₀)
  have htail_le :
      α₀ ^ 2 * (1 / Real.log 4 - 1 / Real.log ((k : ℝ) + 4)) ≤
        α₀ ^ 2 * ∑ n ∈ Finset.Ico 4 (k + 4), 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left htel (sq_nonneg α₀)
  rw [hsplit, h1sq, htail_eq]
  rw [mul_one_div] at hmul_strict
  linarith [hmul_strict, htail_le]

end ErratumSchedule1

end Papers.arxiv_2402_15016

end
