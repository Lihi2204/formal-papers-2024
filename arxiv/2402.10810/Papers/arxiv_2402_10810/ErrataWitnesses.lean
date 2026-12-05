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

public import Papers.arxiv_2402_10810.Duality
public import Papers.arxiv_2402_10810.EllipticalAndFreedman
public import Papers.arxiv_2402_10810.GaussianDivergences
public import Papers.arxiv_2402_10810.KNR
public import Papers.arxiv_2402_10810.LowRankMDP
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Machine-Checked Counterexamples for Source Discrepancies

Concrete machine-checked counterexamples on the formalization's actual carriers (`EpisodicKernel`,
`dualFunc`, `dualLevelSet`, `posPartSupNorm`, `slaterMultiplierBound`, `matrixSeq`,
`multivariateGaussian`, `chiSqDiv`, `knrGram`, `LowRankStageParam`, `lowRankStageKernel`,
`IsLowRankStageMLE`, `lowRankEpisodicKernel`, `lowRankConfidenceSet`, `kernelEmbedding`, and
`tvDist`) witnessing mathematical discrepancies in `main.tex`
(`arXiv:2402.10810v1`) documented in `README.md#formalization-notes`:

1. `erratum_value_difference_wrong_measure` (`lem:value-difference`, `main.tex:1717-1720`): taking
   the first expectation under `P₁` instead of `P₂` gives `2` rather than the true difference `1`.
2. `erratum_bound_up_nonneg_eq_mult` (`thm:bound-up` / `coro:bound-slater`, `main.tex:1524-1556`):
   restricting equality multipliers to `γ ∈ ℝ^p_+` makes the dual superlevel set at `M = f_opt`
   empty, whereas unrestricted `γ ∈ ℝ^p` attains `f_opt`.
3. `erratum_vio_bound_factor_two` (`thm:vio-bound`, `main.tex:1480-1488`): with unique optimal dual
   multiplier `λ* = 1` and `ρ = 2`, the literal bound `δ / ρ = 1 / 2` fails while the repaired bound
   `2 * δ / ρ = 1` holds with equality.
4. `erratum_unrestricted_fenchel_conjugate_top` (`main.tex:638-640`): the unrestricted Fenchel
   conjugate over all of `ℝ^{dH}` is unbounded above (`+∞`) for `f = 0` at `α = e₀ ∈ ℬ_1`.
5. `erratum_opdo_gamma_cap_unbounded_violation` (`alg:OPDO` `main.tex:665-670`,
   `lem:spurious-bound` `main.tex:780-785`, `lem:error-bound` `main.tex:1021`): capping `γ` at `Γ`
   instead of `2 * Γ` permits arbitrarily large positive constraint violation `g x̃ = C` even with
   zero coupling residual across `γ ∈ [0, Γ]`.
6. `erratum_matrix_sum_small_lambda` (`lem:matrix-sum`, `main.tex:1780-1783`): without `1 ≤ λ₀`,
   the trace-determinant inequality fails (`2 log 101 < 100` at `λ₀ = 1 / 100`).
7. `erratum_log_sum_factor_two` (`lem:log-sum`, `main.tex:1786-1790`): the extraneous LHS factor `2`
   makes `2 log 2 ≤ log 2` false at `d = N = λ₀ = B = 1`.
8. `erratum_chi_sq_gaussian_missing_two` (`lem:chi-square-distance`, `main.tex:1852-1856`): the
   isotropic Gaussian `χ²`-divergence equals `exp 1 - 1` rather than `exp (1 / 2) - 1`.
9. `erratum_mle_guarantee_l1_vs_tv_factor_four` (`lem:mle-guarantee`, `main.tex:1768-1771`): on
   `LowRankStageParam` and `IsLowRankStageMLE`, `tvDist = ‖P* - P̂‖₁ ∈ [0, 2]` equals twice
   `[0, 1]`-normalized total variation, refuting the literal constant `2` at `t = 9`.
10. `erratum_knr_cauchy_schwarz_missing_sqrt_H` (`lem:estimate-error` proof, `main.tex:1181-1184`):
    applying Cauchy–Schwarz on `knrGram` across `T * H` terms without `√H` fails at `T = 1, H = 4`.
11. `erratum_lowrank_est_error_missing_B_and_H` (`lem:appendix-error-lowrank` `main.tex:940-946,
    1365-1379`, `thm:main-thm-lowrank` `main.tex:899-908`, Sec. 4.5 Cor. 2 `main.tex:969-982`):
    refutes any `B`-free estimation bound on actual `lowRankConfidenceSet`/`kernelEmbedding`
    carriers, verifies `v < ∑ h : Fin H, v` (`2 ≤ H`), and witnesses `1 / Γ` blowup at `Γ = 1/10`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open BigOperators InnerProductSpace Set
open scoped ENNReal NNReal Matrix MatrixOrder

namespace Papers.arxiv_2402_10810

section ValueDifferenceCounterexample

/-- **Counterexample to un-repaired `lem:value-difference` (`main.tex:1717-1720`)**: on a 2-stage
MDP over `S = Bool`, `A = Unit`, evaluating the immediate cost-difference sum under `P₁` while
evaluating the Bellman residual sum under `P₂` yields `1 + 1 = 2`, whereas the true value
difference `V_0^{π, P₁}(false) - V_0^{π, P₂}(false)` equals `1`. -/
theorem erratum_value_difference_wrong_measure :
    let P₁ : EpisodicKernel Bool Unit 2 :=
      ⟨fun _ ↦ Kernel.const (Bool × Unit) (Measure.dirac true), fun _ ↦ inferInstance⟩
    let P₂ : EpisodicKernel Bool Unit 2 :=
      ⟨fun _ ↦ Kernel.const (Bool × Unit) (Measure.dirac false), fun _ ↦ inferInstance⟩
    let c₁ : Fin 2 → Bool × Unit → ℝ :=
      fun h sa ↦ if h.1 = 0 then 0 else if sa.1 then 1 else 0
    let c₂ : Fin 2 → Bool × Unit → ℝ := fun _ _ ↦ 0
    let pol : MarkovPolicy Bool Unit 2 :=
      ⟨fun _ ↦ Kernel.const Bool (Measure.dirac ()), fun _ ↦ inferInstance⟩
    valueFun P₁ pol c₁ 0 false - valueFun P₂ pol c₂ 0 false = 1 ∧
      (∑ h : Fin 2, ∫ p, (c₁ h p - c₂ h p) ∂stageVisitation P₁ pol false h) +
        (∑ h : Fin 2, ∫ p,
          (kernelEval (P₁.kernel h) (valueFun P₁ pol c₁ (h.1 + 1)) p -
            kernelEval (P₂.kernel h) (valueFun P₁ pol c₁ (h.1 + 1)) p)
          ∂stageVisitation P₂ pol false h) = 2 ∧
      valueFun P₁ pol c₁ 0 false - valueFun P₂ pol c₂ 0 false ≠
        (∑ h : Fin 2, ∫ p, (c₁ h p - c₂ h p) ∂stageVisitation P₁ pol false h) +
          ∑ h : Fin 2, ∫ p,
            (kernelEval (P₁.kernel h) (valueFun P₁ pol c₁ (h.1 + 1)) p -
              kernelEval (P₂.kernel h) (valueFun P₁ pol c₁ (h.1 + 1)) p)
            ∂stageVisitation P₂ pol false h := by
  intro P₁ P₂ c₁ c₂ pol
  have hc₁_sm : ∀ h : Fin 2, StronglyMeasurable (c₁ h) := fun _ ↦
    Measurable.stronglyMeasurable Measurable.of_discrete
  have hc₁_bd : ∀ (h : Fin 2) (sa : Bool × Unit), |c₁ h sa| ≤ 1 := fun h sa ↦ by
    dsimp only [c₁]; split_ifs <;> norm_num
  have hV₁_2 : ∀ s : Bool, valueFun P₁ pol c₁ 2 s = 0 := fun s ↦
    valueFun_terminal P₁ pol c₁ le_rfl s
  have hV₁_1 : ∀ s : Bool, valueFun P₁ pol c₁ 1 s = if s then 1 else 0 := fun s ↦ by
    rw [valueFun_step P₁ pol c₁ (by decide : 1 < 2) s]
    have hpol : pol.policy ⟨1, by decide⟩ s = Measure.dirac () := Kernel.const_apply _ _
    rw [hpol, integral_dirac, qFun_def, kernelEval_def]
    simp only [hV₁_2, integral_zero, add_zero]
    simp [c₁]
  have hV₁_0 : valueFun P₁ pol c₁ 0 false = 1 := by
    rw [valueFun_step P₁ pol c₁ (by decide : 0 < 2) false]
    have hpol : pol.policy ⟨0, by decide⟩ false = Measure.dirac () := Kernel.const_apply _ _
    have hker : P₁.kernel ⟨0, by decide⟩ (false, ()) = Measure.dirac true := Kernel.const_apply _ _
    rw [hpol, integral_dirac, qFun_def, kernelEval_def, hker, integral_dirac, hV₁_1]
    simp [c₁]
  have hV₂_0 : valueFun P₂ pol c₂ 0 false = 0 := by
    rw [valueFun_zero_eq_sum_integral P₂ pol (fun _ ↦ stronglyMeasurable_const) (M := (0 : ℝ))
      (fun _ _ ↦ by simp) false]
    simp
  have hdiff : valueFun P₁ pol c₁ 0 false - valueFun P₂ pol c₂ 0 false = 1 := by
    rw [hV₁_0, hV₂_0, sub_zero]
  have hsum₁ : (∑ h : Fin 2, ∫ p, (c₁ h p - c₂ h p) ∂stageVisitation P₁ pol false h) = 1 := by
    have hsub : (∑ h : Fin 2, ∫ p, (c₁ h p - c₂ h p) ∂stageVisitation P₁ pol false h) =
        ∑ h : Fin 2, ∫ p, c₁ h p ∂stageVisitation P₁ pol false h := by simp [c₂]
    rw [hsub, ← valueFun_zero_eq_sum_integral P₁ pol hc₁_sm hc₁_bd false, hV₁_0]
  have hsum₂ : (∑ h : Fin 2, ∫ p,
      (kernelEval (P₁.kernel h) (valueFun P₁ pol c₁ (h.1 + 1)) p -
        kernelEval (P₂.kernel h) (valueFun P₁ pol c₁ (h.1 + 1)) p)
      ∂stageVisitation P₂ pol false h) = 1 := by
    rw [Fin.sum_univ_two]
    have ht0 : ∀ p : Bool × Unit,
        kernelEval (P₁.kernel 0) (valueFun P₁ pol c₁ 1) p -
          kernelEval (P₂.kernel 0) (valueFun P₁ pol c₁ 1) p = 1 := fun p ↦ by
      have hk1 : P₁.kernel 0 p = Measure.dirac true := Kernel.const_apply _ _
      have hk2 : P₂.kernel 0 p = Measure.dirac false := Kernel.const_apply _ _
      rw [kernelEval_def, kernelEval_def, hk1, hk2, integral_dirac, integral_dirac, hV₁_1, hV₁_1]
      norm_num
    have ht1 : ∀ p : Bool × Unit,
        kernelEval (P₁.kernel 1) (valueFun P₁ pol c₁ 2) p -
          kernelEval (P₂.kernel 1) (valueFun P₁ pol c₁ 2) p = 0 := fun p ↦ by
      simp only [kernelEval_def, hV₁_2, integral_zero, sub_self]
    simp [ht0, ht1, probReal_univ]
  refine ⟨hdiff, by linarith, ?_⟩
  rw [hdiff, hsum₁, hsum₂]
  norm_num

end ValueDifferenceCounterexample

section OptimizationAndDualityCounterexamples

/-- **Counterexample to `γ ∈ ℝ^p_+` in `thm:bound-up` and `coro:bound-slater`
(`main.tex:1524-1556`)**: on a scalar linear program with strict Slater feasibility
(`g xBar = -1 < 0`, `A xBar + b = 0`, `f_opt = 1`), every dual pair `(λ, γ)` with `λ 0 + γ 0 ≠ -1`
has `dualFunc = ⊥`, so no `(λ, γ)` with `λ ≥ 0` and `γ ≥ 0` lies in the dual superlevel set at
`M = f_opt = 1`, whereas unrestricted `γ = -1` (`λ = 0`) attains `dualFunc = 1 = f_opt`. -/
theorem erratum_bound_up_nonneg_eq_mult :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0 - 2
    let A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] (Fin 1 → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap
    let b : Fin 1 → ℝ := fun _ ↦ -1
    let xBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    xBar ∈ X ∧ (∀ j, g j xBar < 0) ∧ A xBar + b = 0 ∧
      perturbationValueFun X f g A b 0 = (1 : EReal) ∧
      (∀ (lam : Fin 1 → ℝ) (γ : Fin 1 → ℝ),
        lam 0 + γ 0 ≠ -1 → dualFunc X f g A b lam γ = ⊥) ∧
      (∀ (lam : Fin 1 → ℝ) (γ : Fin 1 → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ k, 0 ≤ γ k) → (lam, γ) ∉ dualLevelSet X f g A b 1) ∧
      dualFunc X f g A b (fun _ ↦ 0) (fun _ ↦ -1) = (1 : EReal) ∧
      ((fun _ : Fin 1 ↦ (0 : ℝ)), (fun _ : Fin 1 ↦ (-1 : ℝ))) ∈ dualLevelSet X f g A b 1 := by
  intro X f g A b xBar
  have hxBar_g : ∀ j : Fin 1, g j xBar < 0 := fun j ↦ by
    fin_cases j; simp [g, xBar]
  have hxBar_A : A xBar + b = 0 := by
    ext k; fin_cases k; simp [A, b, xBar]
  have hv0 : perturbationValueFun X f g A b 0 = (1 : EReal) := by
    apply le_antisymm
    · simpa [f, xBar] using
        perturbationValueFun_le (X := X) f (ut := 0) (mem_univ xBar) (fun j ↦ (hxBar_g j).le)
          hxBar_A
    · rw [perturbationValueFun_def]
      refine le_iInf fun x ↦ EReal.coe_le_coe_iff.2 ?_
      have h0 : x.1 0 + (-1 : ℝ) = 0 := by
        simpa [A, b] using congr_fun x.2.2.2 0
      dsimp only [f]
      linarith
  have hbot : ∀ (lam : Fin 1 → ℝ) (γ : Fin 1 → ℝ),
      lam 0 + γ 0 ≠ -1 → dualFunc X f g A b lam γ = ⊥ := fun lam γ hne ↦ by
    have hcoeff : 1 + lam 0 + γ 0 ≠ 0 := fun h0 ↦ hne (by linarith)
    rw [EReal.eq_bot_iff_forall_lt]
    intro M
    let t : ℝ := (M - 1 + 2 * lam 0 + γ 0) / (1 + lam 0 + γ 0)
    let xt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
    refine lt_of_le_of_lt (dualFunc_le f g A b lam γ (mem_univ xt)) (EReal.coe_lt_coe_iff.2 ?_)
    have hval : f xt + (∑ j : Fin 1, lam j * g j xt) + ∑ k : Fin 1, γ k * (A xt k + b k) =
        (1 + lam 0 + γ 0) * t - (2 * lam 0 + γ 0) := by
      simp [f, g, A, b, xt]
      ring
    rw [hval, mul_div_cancel₀ _ hcoeff]
    linarith
  have hnotmem : ∀ (lam : Fin 1 → ℝ) (γ : Fin 1 → ℝ),
      (∀ j, 0 ≤ lam j) → (∀ k, 0 ≤ γ k) → (lam, γ) ∉ dualLevelSet X f g A b 1 := by
    intro lam γ hlam hγ hmem
    have h1 := (mem_dualLevelSet_iff.1 hmem).2
    rw [hbot lam γ (by linarith [hlam 0, hγ 0])] at h1
    exact not_le_of_gt (EReal.bot_lt_coe 1) h1
  have hopt_neg1 : dualFunc X f g A b (fun _ ↦ 0) (fun _ ↦ -1) = (1 : EReal) := by
    apply le_antisymm
    · simpa [f, g, A, b, xBar] using
        dualFunc_le f g A b (fun _ ↦ 0) (fun _ ↦ -1) (mem_univ xBar)
    · exact le_dualFunc_iff (M := (1 : ℝ)).2 fun x _ ↦ by simp [f, g, A, b]
  exact ⟨mem_univ xBar, hxBar_g, hxBar_A, hv0, hbot, hnotmem, hopt_neg1,
    mem_dualLevelSet_iff.2 ⟨fun _ ↦ le_rfl, hopt_neg1.ge⟩⟩

/-- **Counterexample to factor-of-2 omission in `thm:vio-bound` (`main.tex:1480-1488`)**: on
`X = [-1, 1]` with `f x = -x 0` and `g x = x 0`, `f_opt = 0` has strong duality and **unique**
optimal dual multiplier `λ* = 1`. Taking `ρ = 2 = 2 * ‖λ*‖₁`, `x̃ = 1 ∈ X`, and `δ = 1` satisfies
`f x̃ - f_opt + ρ * ‖[g x̃]_+‖_∞ = 1 ≤ δ`, yet `‖[g x̃]_+‖_∞ = 1 > 1 / 2 = δ / ρ` (while attaining
the repaired bound `2 * δ / ρ = 1`). -/
theorem erratum_vio_bound_factor_two :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -x 0
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] (Fin 0 → ℝ) := 0
    let b : Fin 0 → ℝ := 0
    let lamStar : Fin 1 → ℝ := fun _ ↦ 1
    let xTil : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ρ : ℝ := 2
    let δ : ℝ := 1
    perturbationValueFun X f g A b 0 = (0 : EReal) ∧
      (⨆ q : {lam : Fin 1 → ℝ // ∀ j, 0 ≤ lam j} × (Fin 0 → ℝ),
        dualFunc X f g A b q.1.1 q.2) = (0 : EReal) ∧
      (∀ (lam : Fin 1 → ℝ) (γ : Fin 0 → ℝ), (∀ j, 0 ≤ lam j) →
        ((∀ (lam' : Fin 1 → ℝ) (γ' : Fin 0 → ℝ), (∀ j, 0 ≤ lam' j) →
          dualFunc X f g A b lam' γ' ≤ dualFunc X f g A b lam γ) ↔ lam = lamStar)) ∧
      2 * ∑ j, lamStar j ≤ ρ ∧ xTil ∈ X ∧ A xTil + b = 0 ∧
      f xTil - 0 + ρ * posPartSupNorm (fun j ↦ g j xTil) ≤ δ ∧
      δ / ρ < posPartSupNorm (fun j ↦ g j xTil) ∧
      posPartSupNorm (fun j ↦ g j xTil) = 2 * δ / ρ := by
  intro X f g A b lamStar xTil ρ δ
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have hxTil_mem : xTil ∈ X := by simp [X, xTil]
  have hxNeg_mem : (EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have hv0 : perturbationValueFun X f g A b 0 = (0 : EReal) := by
    apply le_antisymm
    · simpa [f] using perturbationValueFun_le (X := X) f (ut := 0) h0_mem (fun _ ↦ by simp [g])
        (by ext k; exact Fin.elim0 k)
    · rw [perturbationValueFun_def]
      refine le_iInf fun x ↦ EReal.coe_le_coe_iff.2 ?_
      have hx0 : x.1 0 ≤ 0 := by simpa [g] using x.2.2.1 0
      dsimp only [f]
      linarith
  have hdual_le_zero : ∀ (lam : Fin 1 → ℝ) (γ : Fin 0 → ℝ),
      dualFunc X f g A b lam γ ≤ (0 : EReal) := fun lam γ ↦ by
    simpa [f, g] using dualFunc_le f g A b lam γ h0_mem
  have hdual_lamStar : ∀ γ : Fin 0 → ℝ, dualFunc X f g A b lamStar γ = (0 : EReal) := fun γ ↦ by
    refine le_antisymm (hdual_le_zero lamStar γ) (le_dualFunc_iff (M := (0 : ℝ)).2 fun x _ ↦ ?_)
    simp [f, g, lamStar]
  have hdual_lt_zero : ∀ (lam : Fin 1 → ℝ) (γ : Fin 0 → ℝ),
      lam 0 ≠ 1 → dualFunc X f g A b lam γ < (0 : EReal) := fun lam γ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine lt_of_le_of_lt (dualFunc_le f g A b lam γ hxTil_mem) (EReal.coe_lt_coe_iff.2 ?_)
      simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, f, g, xTil]
      simp at hlt ⊢
      linarith
    · refine lt_of_le_of_lt (dualFunc_le f g A b lam γ hxNeg_mem) (EReal.coe_lt_coe_iff.2 ?_)
      simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, f, g]
      simp at hgt ⊢
      linarith
  have hstrong : (⨆ q : {lam : Fin 1 → ℝ // ∀ j, 0 ≤ lam j} × (Fin 0 → ℝ),
      dualFunc X f g A b q.1.1 q.2) = (0 : EReal) := by
    refine le_antisymm (iSup_le fun q ↦ hdual_le_zero q.1.1 q.2) ?_
    exact (hdual_lamStar 0).ge.trans
      (le_iSup (fun q : {lam : Fin 1 → ℝ // ∀ j, 0 ≤ lam j} × (Fin 0 → ℝ) ↦
        dualFunc X f g A b q.1.1 q.2) ⟨⟨lamStar, fun _ ↦ zero_le_one⟩, 0⟩)
  have huniq : ∀ (lam : Fin 1 → ℝ) (γ : Fin 0 → ℝ), (∀ j, 0 ≤ lam j) →
      ((∀ (lam' : Fin 1 → ℝ) (γ' : Fin 0 → ℝ), (∀ j, 0 ≤ lam' j) →
        dualFunc X f g A b lam' γ' ≤ dualFunc X f g A b lam γ) ↔ lam = lamStar) := by
    intro lam γ _
    constructor
    · intro hmax
      ext j; fin_cases j
      by_contra hne
      have hlt := hdual_lt_zero lam γ hne
      have hge := (hdual_lamStar 0).symm.trans_le (hmax lamStar 0 fun _ ↦ zero_le_one)
      exact not_lt_of_ge hge hlt
    · rintro rfl lam' γ' _
      rw [hdual_lamStar γ]
      exact hdual_le_zero lam' γ'
  have hposNorm : posPartSupNorm (fun j ↦ g j xTil) = 1 := by
    rw [posPartSupNorm_def]
    simp [g, xTil]
  refine ⟨hv0, hstrong, huniq, by norm_num [lamStar, ρ], hxTil_mem,
    by ext k; exact Fin.elim0 k, ?_, ?_, ?_⟩
  · rw [hposNorm]; norm_num [f, xTil, ρ, δ]
  · rw [hposNorm]; norm_num [ρ, δ]
  · rw [hposNorm]; norm_num [ρ, δ]

/-- **Counterexample to unrestricted Fenchel conjugacy (`main.tex:638-640`)**: the constant zero
function `f = 0` on `EuclideanSpace ℝ (Fin 1)` is convex and `1`-Lipschitz, yet at
`α = e₀ ∈ ℬ_1(0)` the unrestricted range `{⟪α, x⟫ - f x | x ∈ ℝ^1}` is not bounded above. -/
theorem erratum_unrestricted_fenchel_conjugate_top :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let α : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 f ∧
      α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      ¬ BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪α, x⟫_ℝ - f x) := by
  intro f α
  have hα_ball : α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; simp [α]
  refine ⟨convexOn_const 0 convex_univ, LipschitzWith.of_dist_le_mul (fun _ _ ↦ by simp [f]),
    hα_ball, ?_⟩
  rintro ⟨M, hM⟩
  let xM : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (M + 1)
  have hle : ⟪α, xM⟫_ℝ - f xM ≤ M := hM ⟨xM, rfl⟩
  have heval : ⟪α, xM⟫_ℝ - f xM = M + 1 := by
    simp [α, xM, f, PiLp.inner_apply]
  linarith

/-- **Counterexample to capping `γ` at `Γ` in `alg:OPDO`, `lem:spurious-bound`, and
`lem:error-bound` (`main.tex:665-670, 780-785, 1021`)**: for any `C > 1`, on `X = [-1, C]` with
`f x = -x 0` and `g x = x 0`, Slater point `x' = -1` gives `Γ = slaterMultiplierBound = 1 = γ*`,
and `x̃ = C ∈ X` satisfies `f x̃ - f x* + γ * g x̃ ≤ 0` for **all** `γ ∈ [0, Γ]` while suffering
arbitrarily large constraint violation `g x̃ = C`. -/
theorem erratum_opdo_gamma_cap_unbounded_violation {C : ℝ} (hC : 1 < C) :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0 ∧ x 0 ≤ C}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -x 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    let xTil : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 C
    let Γ : ℝ := slaterMultiplierBound f g x' xStar
    Convex ℝ X ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 f ∧
      ConvexOn ℝ Set.univ g ∧ LipschitzWith 1 g ∧
      x' ∈ X ∧ g x' < 0 ∧
      TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ 1) ∧
      Γ = 1 ∧ xTil ∈ X ∧
      (∀ γ ∈ Set.Icc 0 Γ, f xTil - f xStar + γ * g xTil ≤ 0) ∧
      g xTil = C := by
  intro X f g xStar x' xTil Γ
  have hX_conv : Convex ℝ X := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    exact ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith,
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩
  let proj0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toLinearMap
  have hg_conv : ConvexOn ℝ Set.univ g := proj0.convexOn convex_univ
  have hf_conv : ConvexOn ℝ Set.univ f := (-proj0).convexOn convex_univ
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin 1), |z 0| ≤ ‖z‖ := fun z ↦ by
    have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 := by
      simpa [Fin.sum_univ_one, Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq z
    nlinarith [norm_nonneg z, abs_nonneg (z 0), sq_nonneg (‖z‖ - |z 0|)]
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [g, Real.dist_eq, dist_eq_norm, PiLp.sub_apply] using hcoord (x - y)
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [f, g, Real.dist_eq, abs_sub_comm] using hg_lip.dist_le_mul x y
  have hx' : x' ∈ X := by simp [X, x']; linarith
  have hgx' : g x' < 0 := by simp [g, x']
  have hxStar : xStar ∈ X := by simp [X, xStar]; linarith
  have hsad : TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ 1) :=
    (lagrangianSaddle_of_compl_and_min hxStar (by simp [g, xStar]) zero_le_one
      (by simp [g, xStar]) (fun x _ ↦ by simp [f, g, xStar])).1
  have hΓ : Γ = 1 := by
    dsimp only [Γ]
    rw [slaterMultiplierBound_def]
    simp [f, g, x', xStar]
  have hxTil : xTil ∈ X := by simp [X, xTil]; linarith
  refine ⟨hX_conv, hf_conv, hf_lip, hg_conv, hg_lip, hx', hgx', hsad, hΓ, hxTil, ?_, ?_⟩
  · intro γ hγ
    rw [hΓ] at hγ
    have hval : f xTil - f xStar + γ * g xTil = (γ - 1) * C := by
      simp [f, g, xTil, xStar]
      ring
    rw [hval]
    nlinarith [hγ.2]
  · simp [g, xTil]

end OptimizationAndDualityCounterexamples

section MatrixAndGaussianCounterexamples

/-- **Counterexample to un-repaired `lem:matrix-sum` (`main.tex:1780-1783`)**: for `d = 1`, `T = 1`,
`λ₀ = 1 / 100 > 0`, and `G_t = I` (`0 ≤ G_t ≤ I`), `2 log det M_1 - 2 log det (λ₀ I) = 2 log 101`
is strictly less than `tr(G_0 M_0⁻¹) = 100`, refuting `lem:matrix-sum` without `1 ≤ λ₀`. -/
theorem erratum_matrix_sum_small_lambda :
    let lam0 : ℝ := 1 / 100
    let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    0 < lam0 ∧ (∀ t, (G t).PosSemidef) ∧ (∀ t, G t ≤ 1) ∧
      2 * Real.log (matrixSeq lam0 G 1).det -
          2 * Real.log (lam0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det <
        ∑ t ∈ Finset.range 1, (G t * (matrixSeq lam0 G t)⁻¹).trace := by
  intro lam0 G
  have hdet0 : (lam0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 / 100 := by
    simp [lam0]
  have hdet1 : (matrixSeq lam0 G 1).det = 101 / 100 := by
    rw [matrixSeq_succ, matrixSeq_zero, Matrix.det_fin_one]
    norm_num [lam0, G]
  have hinv0 : (matrixSeq lam0 G 0)⁻¹ = (100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [matrixSeq_zero]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    norm_num [lam0]
  have hrhs : (∑ t ∈ Finset.range 1, (G t * (matrixSeq lam0 G t)⁻¹).trace) = 100 := by
    rw [Finset.sum_range_one, hinv0]
    simp [G]
  have hexp7 : (101 : ℝ) < Real.exp 7 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h128 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 7
    rw [← Real.exp_nat_mul] at h128
    norm_num at h128
    linarith
  have hlog101 : Real.log 101 < 7 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp7
  refine ⟨by norm_num [lam0], fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ le_rfl, ?_⟩
  rw [hdet1, hdet0, hrhs, ← mul_sub, ← Real.log_div (by norm_num) (by norm_num)]
  have hdiv : (101 / 100 : ℝ) / (1 / 100) = 101 := by norm_num
  rw [hdiv]
  linarith

/-- **Counterexample to extraneous factor `2` in `lem:log-sum` (`main.tex:1786-1790`)**: for
`d = 1`, `N = 1`, `λ₀ = 1`, `B = 1`, and `G_t = I` (`tr(G_t) = 1 ≤ B²`), the printed RHS
`d log(1 + N B² / (d λ₀)) = log 2` is strictly smaller than the printed LHS
`2 log det M_1 - 2 log det (λ₀ I) = 2 log 2`. -/
theorem erratum_log_sum_factor_two :
    let lam0 : ℝ := 1
    let B : ℝ := 1
    let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    0 < lam0 ∧ (∀ t, (G t).PosSemidef) ∧ (∀ t < 1, (G t).trace ≤ B ^ 2) ∧
      (1 : ℝ) * Real.log (1 + (1 : ℝ) * B ^ 2 / ((1 : ℝ) * lam0)) <
        2 * Real.log (matrixSeq lam0 G 1).det -
          2 * Real.log (lam0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
  intro lam0 B G
  have hdet1 : (matrixSeq lam0 G 1).det = 2 := by
    rw [matrixSeq_succ, matrixSeq_zero, Matrix.det_fin_one]
    norm_num [lam0, G]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨zero_lt_one, fun _ ↦ Matrix.PosSemidef.one, fun _ _ ↦ by simp [G, B], ?_⟩
  rw [hdet1]
  simp only [lam0, B, one_smul, Matrix.det_one, Real.log_one, mul_zero, sub_zero, one_pow,
    mul_one, div_one]
  norm_num
  linarith

/-- **Counterexample to missing factor `2` in `lem:chi-square-distance` (`main.tex:1852-1856`)**:
for `ι = Fin 1`, `σ = 1`, `μ₁ = 0`, and `μ₂ = e₀`, the Pearson `χ²`-divergence between
`𝒩(μ₁, σ² I)` and `𝒩(μ₂, σ² I)` equals `exp 1 - 1` rather than `exp(‖μ₁ - μ₂‖² / (2 σ²)) - 1 =
exp(1 / 2) - 1`. -/
theorem erratum_chi_sq_gaussian_missing_two :
    let μ₁ : EuclideanSpace ℝ (Fin 1) := 0
    let μ₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let σ : ℝ := 1
    (chiSqDiv (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).toReal =
      Real.exp 1 - 1 ∧
    (chiSqDiv (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).toReal ≠
      Real.exp (‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2)) - 1 := by
  intro μ₁ μ₂ σ
  have hnorm21 : ‖μ₂ - μ₁‖ = 1 := by simp [μ₁, μ₂]
  have hnorm12 : ‖μ₁ - μ₂‖ = 1 := by rw [norm_sub_rev, hnorm21]
  have hval : (chiSqDiv (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))).toReal =
      Real.exp 1 - 1 := by
    rw [toReal_chiSqDiv_multivariateGaussian_iso (show 0 < σ by norm_num [σ]) μ₂ μ₁, hnorm21]
    norm_num [σ]
  refine ⟨hval, ?_⟩
  rw [hval, hnorm12]
  have hlt : Real.exp (1 ^ 2 / (2 * σ ^ 2)) < Real.exp 1 :=
    Real.exp_lt_exp.2 (by norm_num [σ])
  linarith

/-- **Counterexample to Cauchy–Schwarz step in `lem:estimate-error` (`main.tex:1181-1184`)**:
for `d_S = d = 1`, `H = 4`, `T = 1`, `σ = 1`, `λ = max(σ², 1) = 1`, and unit feature
`ϕ ≡ e₀` on `knrGram lam ϕ sa 0 ()`, `√T * √(∑_t ∑_h ‖ϕ(s_h^t, a_h^t)‖²_{(Λ^t)⁻¹}) = 2 < 4`,
refuting the `√T` bound without `√H`. -/
theorem erratum_knr_cauchy_schwarz_missing_sqrt_H :
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let ϕ : EuclideanSpace ℝ (Fin 1) × Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e0
    let sa : ℕ → Fin 4 → Unit → EuclideanSpace ℝ (Fin 1) × Unit := fun _ _ _ ↦ (0, ())
    let σ : ℝ := 1
    let lam : ℝ := max (σ ^ 2) 1
    (∀ p, ‖ϕ p‖ ≤ 1) ∧
      Real.sqrt (1 : ℝ) * Real.sqrt (∑ t ∈ Finset.range 1, ∑ h : Fin 4,
        ‖((CFC.sqrt (knrGram lam ϕ sa t ()))⁻¹).toEuclideanLin (ϕ (sa t h ()))‖ ^ 2) <
      ∑ t ∈ Finset.range 1, ∑ h : Fin 4,
        ‖((CFC.sqrt (knrGram lam ϕ sa t ()))⁻¹).toEuclideanLin (ϕ (sa t h ()))‖ := by
  intro e0 ϕ sa σ lam
  have he0 : ‖e0‖ = 1 := by rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; simp [e0]
  have hlam : lam = 1 := by norm_num [lam, σ]
  have hgram : knrGram lam ϕ sa 0 () = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [knrGram_zero, hlam, one_smul]
  have hterm : ∀ h : Fin 4,
      ‖((CFC.sqrt (knrGram lam ϕ sa 0 ()))⁻¹).toEuclideanLin (ϕ (sa 0 h ()))‖ = 1 := fun h ↦ by
    have hsq : ‖((CFC.sqrt (knrGram lam ϕ sa 0 ()))⁻¹).toEuclideanLin (ϕ (sa 0 h ()))‖ ^ 2 = 1 := by
      rw [norm_inv_cfcSqrt_toEuclideanLin_sq (posDef_knrGram (by norm_num [hlam]) ϕ sa 0 ()),
        hgram, inv_one, show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (ϕ (sa 0 h ())) =
          ϕ (sa 0 h ()) by ext i; simp [Matrix.toEuclideanLin]]
      simp [ϕ, he0]
    have hnn : 0 ≤ ‖((CFC.sqrt (knrGram lam ϕ sa 0 ()))⁻¹).toEuclideanLin (ϕ (sa 0 h ()))‖ :=
      norm_nonneg _
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith)
  refine ⟨fun _ ↦ by rw [he0], ?_⟩
  have h1 : (∑ t ∈ Finset.range 1, ∑ h : Fin 4,
      ‖((CFC.sqrt (knrGram lam ϕ sa t ()))⁻¹).toEuclideanLin (ϕ (sa t h ()))‖ ^ 2) =
      (2 : ℝ) ^ 2 := by
    rw [Finset.sum_range_one]
    simp_rw [hterm]
    norm_num
  have h2 : (∑ t ∈ Finset.range 1, ∑ h : Fin 4,
      ‖((CFC.sqrt (knrGram lam ϕ sa t ()))⁻¹).toEuclideanLin (ϕ (sa t h ()))‖) = 4 := by
    rw [Finset.sum_range_one]
    simp_rw [hterm]
    norm_num
  rw [h1, h2, Real.sqrt_one, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end MatrixAndGaussianCounterexamples

section LowRankAndMLECounterexamples

/-- Concrete 2-state Bernoulli `LowRankStageParam` (`S = Bool`, `A = Unit`, `ν = Measure.count`,
`d = 2`) with next-state `true` probability `p`. -/
def bernoulliLowRankParam (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    LowRankStageParam Bool Unit Measure.count 2 where
  μ s' := if s' then WithLp.toLp 2 ![0, 1] else WithLp.toLp 2 ![1, 0]
  ϕ _ := WithLp.toLp 2 ![1 - p, p]
  measurable_μ := Measurable.of_discrete
  measurable_ϕ := measurable_const
  density_nonneg _ s' := by
    cases s' <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> linarith
  lintegral_density_eq_one _ := by
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    have hs : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using hs
  norm_ϕ_le _ := by
    rw [← Real.sqrt_one, PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; nlinarith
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

private lemma real_true_bernoulliLowRank {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Bool) :
    (lowRankStageKernel (bernoulliLowRankParam p hp0 hp1) (s, ())).real {true} = p := by
  have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by simp⟩
  rw [← integral_indicator_one (measurableSet_singleton true), integral_lowRankStageKernel,
    integral_count _, Fintype.sum_bool]
  simp [bernoulliLowRankParam, PiLp.inner_apply, Fin.sum_univ_two]

private lemma prod_bool_ite_eq_pow (ω : Fin 9 → Bool) (a b : ℝ) :
    (∏ i : Fin 9, if ω i then a else b) =
      a ^ (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card *
        b ^ (9 - (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 9))) (fun i : Fin 9 ↦ ω i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hsub : (Finset.univ.filter (fun i : Fin 9 ↦ ¬ ω i = true)).card =
      9 - (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card := by omega
  rw [hsub]

/-- **Counterexample to factor-of-4 (`L₁²` vs `[0, 1]`-TV²) in `lem:mle-guarantee`
(`main.tex:1768-1771`)**: on the concrete low-rank model class `M = {mStar, mAlt}` (`S = Bool`,
`A = Unit`, `ν = Measure.count`, `d = 2`, `|M| = 2`, `p* = 3 / 4`, `p_alt = 1 / 4`) at sample
size `t = 9` with `mHat` satisfying `IsLowRankStageMLE M Z Y 9 mHat`:
1. `tvDist (lowRankStageKernel mStar sa) (lowRankStageKernel mAlt sa) = 1`,
2. on `E_flip = {ω : Fin 9 → Bool | #{i | ω i = true} ≤ 4}`, `mHat ω = mAlt`, so
   `tvDist (lowRankStageKernel mStar sa) (lowRankStageKernel (mHat ω) sa) ^ 2 = 1`,
3. `(Measure.pi (fun _ ↦ lowRankStageKernel mStar sa)).real E_flip = 12826 / 262144 > δ := 25/512`,
   yet `2 * log(|M| / δ) / 9 < 1`, refuting the literal constant `2` in `main.tex:1770`. -/
theorem erratum_mle_guarantee_l1_vs_tv_factor_four :
    let mStar := bernoulliLowRankParam (3 / 4) (by norm_num) (by norm_num)
    let mAlt := bernoulliLowRankParam (1 / 4) (by norm_num) (by norm_num)
    let M : Finset (LowRankStageParam Bool Unit Measure.count 2) :=
      Finset.cons mStar {mAlt} (Finset.notMem_singleton.2 fun h ↦ by
        have h1 := congrArg (fun m ↦ m.ϕ (false, ()) 1) h
        simp [mStar, mAlt, bernoulliLowRankParam] at h1; norm_num at h1)
    let Z : ℕ → (Fin 9 → Bool) → Bool × Unit := fun _ _ ↦ (false, ())
    let Y : ℕ → (Fin 9 → Bool) → Bool := fun i ω ↦ ω (Fin.ofNat 9 i)
    let E_flip : Set (Fin 9 → Bool) :=
      {ω | (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card ≤ 4}
    let mHat : (Fin 9 → Bool) → LowRankStageParam Bool Unit Measure.count 2 :=
      fun ω ↦ if (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card ≤ 4 then mAlt else mStar
    let δ : ℝ := 25 / 512
    let μ : Measure (Fin 9 → Bool) :=
      Measure.pi fun _ : Fin 9 ↦ lowRankStageKernel mStar (false, ())
    M.card = 2 ∧ IsLowRankStageMLE M Z Y 9 mHat ∧
      tvDist (lowRankStageKernel mStar (false, ())) (lowRankStageKernel mAlt (false, ())) = 1 ∧
      (∀ ω ∈ E_flip, tvDist (lowRankStageKernel mStar (false, ()))
        (lowRankStageKernel (mHat ω) (false, ())) ^ 2 = 1) ∧
      μ.real E_flip = 12826 / 262144 ∧ 0 < δ ∧ δ < μ.real E_flip ∧
      ∀ ω ∈ E_flip, 2 * Real.log ((M.card : ℝ) / δ) / 9 <
        tvDist (lowRankStageKernel mStar (false, ()))
          (lowRankStageKernel (mHat ω) (false, ())) ^ 2 := by
  intro mStar mAlt M Z Y E_flip mHat δ μ
  have hne : mStar ≠ mAlt := fun h ↦ by
    have := congrArg (fun m ↦ m.ϕ (false, ()) 1) h
    simp [mStar, mAlt, bernoulliLowRankParam] at this; norm_num at this
  have hcard : M.card = 2 := by rw [Finset.card_cons, Finset.card_singleton]
  have hd_star : ∀ s', ⟪mStar.ϕ (false, ()), mStar.μ s'⟫_ℝ = if s' then (3 / 4 : ℝ) else 1 / 4 :=
    fun s' ↦ by
      cases s' <;> simp [mStar, bernoulliLowRankParam, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hd_alt : ∀ s', ⟪mAlt.ϕ (false, ()), mAlt.μ s'⟫_ℝ = if s' then (1 / 4 : ℝ) else 3 / 4 :=
    fun s' ↦ by
      cases s' <;> simp [mAlt, bernoulliLowRankParam, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have htv : tvDist (lowRankStageKernel mStar (false, ()))
      (lowRankStageKernel mAlt (false, ())) = 1 := by
    have : IsFiniteMeasure (Measure.count : Measure Bool) := ⟨by simp⟩
    rw [tvDist_lowRankStageKernel_eq_integral, integral_count _, Fintype.sum_bool]
    simp [hd_star, hd_alt]; norm_num
  have hofNat (i : Fin 9) : Fin.ofNat 9 i.1 = i := by ext; simp
  have hlik : ∀ ω ∈ E_flip,
      (∏ i ∈ Finset.range 9, ⟪mStar.ϕ (Z i ω), mStar.μ (Y i ω)⟫_ℝ) <
        ∏ i ∈ Finset.range 9, ⟪mAlt.ϕ (Z i ω), mAlt.μ (Y i ω)⟫_ℝ := by
    intro ω hω
    set k := (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card
    have hk : k ≤ 4 := hω
    simp_rw [← Fin.prod_univ_eq_prod_range (fun i ↦ ⟪mStar.ϕ (Z i ω), mStar.μ (Y i ω)⟫_ℝ) 9,
      ← Fin.prod_univ_eq_prod_range (fun i ↦ ⟪mAlt.ϕ (Z i ω), mAlt.μ (Y i ω)⟫_ℝ) 9,
      Z, Y, hofNat, hd_star, hd_alt, prod_bool_ite_eq_pow ω (3 / 4) (1 / 4),
      prod_bool_ite_eq_pow ω (1 / 4) (3 / 4)]
    have hk9 : k + (9 - k) = 9 := by omega
    have hL : (3 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (9 - k) = (3 : ℝ) ^ k / (4 : ℝ) ^ 9 := by
      rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, hk9]
    have hR : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (9 - k) = (3 : ℝ) ^ (9 - k) / (4 : ℝ) ^ 9 := by
      rw [div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add, hk9]
    rw [hL, hR]
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hmle : IsLowRankStageMLE M Z Y 9 mHat := (isLowRankStageMLE_iff).2 fun ω ↦ by
    refine ⟨?_, fun m hm ↦ ?_⟩
    · dsimp only [mHat]; split_ifs
      · exact Finset.mem_cons_of_mem (Finset.mem_singleton_self mAlt)
      · exact Finset.mem_cons_self mStar _
    · rcases Finset.mem_cons.1 hm with rfl | hm'
      · dsimp only [mHat]; split_ifs with hω
        · exact (hlik ω hω).le
        · exact le_rfl
      · rw [Finset.mem_singleton.1 hm']
        dsimp only [mHat]; split_ifs with hω
        · exact le_rfl
        · have hnot : 4 < (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card :=
            Nat.lt_of_not_ge hω
          set k := (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card
          have hk_le : k ≤ 9 := (Finset.card_filter_le _ _).trans_eq (by simp)
          simp_rw [← Fin.prod_univ_eq_prod_range (fun i ↦ ⟪mAlt.ϕ (Z i ω), mAlt.μ (Y i ω)⟫_ℝ) 9,
            ← Fin.prod_univ_eq_prod_range (fun i ↦ ⟪mStar.ϕ (Z i ω), mStar.μ (Y i ω)⟫_ℝ) 9,
            Z, Y, hofNat, hd_alt, hd_star, prod_bool_ite_eq_pow ω (1 / 4) (3 / 4),
            prod_bool_ite_eq_pow ω (3 / 4) (1 / 4)]
          have hk9 : k + (9 - k) = 9 := by omega
          rw [show (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ (9 - k) = (3 : ℝ) ^ (9 - k) / (4 : ℝ) ^ 9 by
              rw [div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add, hk9],
            show (3 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (9 - k) = (3 : ℝ) ^ k / (4 : ℝ) ^ 9 by
              rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, hk9]]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hprob_flip : μ.real E_flip = 12826 / 262144 := by
    let S_flip : Finset (Fin 9 → Bool) :=
      Finset.univ.filter (fun ω ↦ (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card ≤ 4)
    have hS_eq : (S_flip : Set (Fin 9 → Bool)) = E_flip := by ext ω; simp [S_flip, E_flip]
    have htrue : (lowRankStageKernel mStar (false, ())).real {true} = 3 / 4 := by
      rw [show mStar = bernoulliLowRankParam (3 / 4) (by norm_num) (by norm_num) from rfl]
      exact real_true_bernoulliLowRank (by norm_num) (by norm_num) false
    have hfalse : (lowRankStageKernel mStar (false, ())).real {false} = 1 / 4 := by
      have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [hc, probReal_compl_eq_one_sub (measurableSet_singleton true), htrue]; norm_num
    rw [← hS_eq, ← sum_measureReal_singleton (μ := μ) S_flip]
    have hpt : ∀ ω : Fin 9 → Bool, μ.real {ω} =
        (3 / 4 : ℝ) ^ (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card *
          (1 / 4 : ℝ) ^ (9 - (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card) := fun ω ↦ by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod,
        ← prod_bool_ite_eq_pow ω (3 / 4) (1 / 4)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases hωi : ω i
      · exact hfalse
      · exact htrue
    simp_rw [hpt]
    rw [Finset.sum_filter]
    let e : (Fin 9 → Bool) ≃ Finset (Fin 9) :=
      { toFun := fun ω ↦ Finset.univ.filter (fun i ↦ ω i = true)
        invFun := fun T i ↦ decide (i ∈ T)
        left_inv := fun ω ↦ by ext i; simp
        right_inv := fun T ↦ by ext i; simp }
    have heqv := Fintype.sum_equiv e
      (fun ω : Fin 9 → Bool ↦
        if (Finset.univ.filter (fun i ↦ ω i = true)).card ≤ 4 then
          (3 / 4 : ℝ) ^ (Finset.univ.filter (fun i ↦ ω i = true)).card *
            (1 / 4 : ℝ) ^ (9 - (Finset.univ.filter (fun i ↦ ω i = true)).card)
        else 0)
      (fun T : Finset (Fin 9) ↦
        if T.card ≤ 4 then (3 / 4 : ℝ) ^ T.card * (1 / 4 : ℝ) ^ (9 - T.card) else 0)
      (fun _ ↦ rfl)
    rw [heqv]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin 9)))) (t := Finset.range 10)
      (g := Finset.card)
      (fun T _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
        (T.card_le_univ.trans_eq (Fintype.card_fin 9))))
      (fun T ↦ if T.card ≤ 4 then (3 / 4 : ℝ) ^ T.card * (1 / 4 : ℝ) ^ (9 - T.card) else 0)
    rw [← hfib]
    have hcard_k : ∀ k ∈ Finset.range 10,
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin 9))).filter (fun T ↦ T.card = k),
          if T.card ≤ 4 then (3 / 4 : ℝ) ^ T.card * (1 / 4 : ℝ) ^ (9 - T.card) else 0) =
        (Nat.choose 9 k : ℝ) *
          (if k ≤ 4 then (3 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (9 - k) else 0) := by
      intro k _
      have hset : (Finset.univ : Finset (Finset (Fin 9))).filter (fun T ↦ T.card = k) =
          (Finset.univ : Finset (Fin 9)).powersetCard k := by
        ext T; simp [Finset.mem_powersetCard]
      have hcongr : ∑ T ∈ (Finset.univ : Finset (Finset (Fin 9))).filter (fun T ↦ T.card = k),
          (if T.card ≤ 4 then (3 / 4 : ℝ) ^ T.card * (1 / 4 : ℝ) ^ (9 - T.card) else 0) =
          ∑ _T ∈ (Finset.univ : Finset (Fin 9)).powersetCard k,
            (if k ≤ 4 then (3 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ (9 - k) else 0) :=
        Finset.sum_congr hset fun T hT ↦ by rw [(Finset.mem_powersetCard.1 hT).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl hcard_k]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hlog_lt : 2 * Real.log ((M.card : ℝ) / δ) / 9 < 1 := by
    rw [hcard]
    have hpow : (1024 / 25 : ℝ) < (41 / 32 : ℝ) ^ 16 := by norm_num
    have hexp_base : (41 / 32 : ℝ) ≤ Real.exp (9 / 32) := by
      linarith [Real.add_one_le_exp (9 / 32)]
    have hexp16 : (41 / 32 : ℝ) ^ 16 ≤ Real.exp (9 / 2) := by
      have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 41 / 32) hexp_base 16
      rw [← Real.exp_nat_mul] at h16
      have heq : (16 : ℕ) * (9 / 32 : ℝ) = 9 / 2 := by norm_num
      rwa [heq] at h16
    have hlt_exp : ((2 : ℝ) / δ) < Real.exp (9 / 2) := by
      rw [show (2 : ℝ) / δ = 1024 / 25 by norm_num [δ]]; linarith
    have hlog_le : Real.log ((2 : ℝ) / δ) < 9 / 2 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num [δ]) hlt_exp
    linarith
  have hflip_tv : ∀ ω ∈ E_flip, tvDist (lowRankStageKernel mStar (false, ()))
      (lowRankStageKernel (mHat ω) (false, ())) ^ 2 = 1 := fun ω hω ↦ by
    dsimp only [mHat]
    have hω' : (Finset.univ.filter (fun i : Fin 9 ↦ ω i = true)).card ≤ 4 := hω
    rw [ite_eq_left hω', htv, one_pow]
  refine ⟨hcard, hmle, htv, hflip_tv, hprob_flip, by norm_num [δ], ?_, fun ω hω ↦ ?_⟩
  · rw [hprob_flip]; norm_num [δ]
  · rw [hflip_tv ω hω]; exact hlog_lt

/-- **Counterexample to omitted `B`, `H`, and `Γ⁻¹` factors in Low-Rank MDP bounds
(`lem:appendix-error-lowrank` `main.tex:940-946, 1365-1379`; `thm:main-thm-lowrank`
`main.tex:899-908`; Sec 4.5 Cor. 2 `main.tex:969-982`; plus `Violation(T)` at `813, 964`)**:
1. On the concrete 2-state low-rank MDP `{mStar, mAlt}` (`H = 2, T = 1, |A| = 1, d = 2, δ = 1 / 2`),
   both `PStar` and `PAlg` lie in `lowRankConfidenceSet ... 0 ()`, yet for **every** `c : ℝ` there
   exist `B > 0` and bounded `ψ` (`‖ψ h sa‖ ≤ B`) with
   `c √(T H |A| d²) log(T H |M| / δ) < T ‖Ψ^{π} - Ψ^{PAlg}‖`, refuting any `B`-free bound.
2. Dropping `∑_{h=1}^H` between `main.tex:1366` and `1377` drops a factor `H` (`v < ∑ h : Fin H, v`
   for `2 ≤ H`, `0 < v`), yielding `H^{3/2}` rather than `H^{1/2}` overall.
3. At `Γ = 1 / 10`, `((1 + 2 * Γ) * 1 + 1) / Γ > 1`, refuting `Γ`-free violation bounds. -/
theorem erratum_lowrank_est_error_missing_B_and_H :
    let mStar := bernoulliLowRankParam (3 / 4) (by norm_num) (by norm_num)
    let mAlt := bernoulliLowRankParam (1 / 4) (by norm_num) (by norm_num)
    let M : Finset (LowRankStageParam Bool Unit Measure.count 2) :=
      Finset.cons mStar {mAlt} (Finset.notMem_singleton.2 fun h ↦ by
        have h1 := congrArg (fun m ↦ m.ϕ (false, ()) 1) h
        simp [mStar, mAlt, bernoulliLowRankParam] at h1; norm_num at h1)
    let PStar : EpisodicKernel Bool Unit 2 := lowRankEpisodicKernel (fun _ ↦ mStar)
    let PAlg : EpisodicKernel Bool Unit 2 := lowRankEpisodicKernel (fun _ ↦ mAlt)
    let π : MarkovPolicy Bool Unit 2 := ⟨fun _ ↦ Kernel.const Bool (Measure.dirac ()),
      fun _ ↦ inferInstance⟩
    let Z : ℕ → Fin 2 → Unit → Bool × Unit := fun _ _ _ ↦ (false, ())
    let mHat : ℕ → Fin 2 → Unit → LowRankStageParam Bool Unit Measure.count 2 :=
      fun _ _ _ ↦ mStar
    let R_sum : ℝ := lowRankRadiusSum 1 2 M.card (1 / 2)
    (∀ c : ℝ, ∃ B : ℝ, 0 < B ∧
      ∃ ψ : Fin 2 → Bool × Unit → EuclideanSpace ℝ (Fin 1),
        (∀ h, StronglyMeasurable (ψ h)) ∧ (∀ h sa, ‖ψ h sa‖ ≤ B) ∧
        PStar ∈ lowRankConfidenceSet M Z mHat R_sum 0 () ∧
        PAlg ∈ lowRankConfidenceSet M Z mHat R_sum 0 () ∧
        c * Real.sqrt ((1 * 2 * 1 * 2 ^ 2 : ℕ) : ℝ) *
            Real.log ((1 * 2 * 1 * 2 : ℕ) / (1 / 2 : ℝ)) <
          (1 : ℝ) * ‖kernelEmbedding PStar ψ π false - kernelEmbedding PAlg ψ π false‖) ∧
    (∀ (H : ℕ) (v : ℝ), 2 ≤ H → 0 < v → v < ∑ _h : Fin H, v) ∧
    (let Γ : ℝ := 1 / 10; (1 : ℝ) < ((1 + 2 * Γ) * 1 + 1) / Γ) := by
  intro mStar mAlt M PStar PAlg π Z mHat R_sum
  have hne : mStar ≠ mAlt := fun h ↦ by
    have := congrArg (fun m ↦ m.ϕ (false, ()) 1) h
    simp [mStar, mAlt, bernoulliLowRankParam] at this; norm_num at this
  have hR : 0 ≤ R_sum := by
    dsimp only [R_sum]; rw [lowRankRadiusSum_def, Finset.card_cons, Finset.card_singleton]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hmemStar : PStar ∈ lowRankConfidenceSet M Z mHat R_sum 0 () :=
    mem_lowRankConfidenceSet_iff.2 ⟨fun _ ↦ mStar, mem_lowRankParamConfidenceSet_iff.2
      ⟨fun _ ↦ Finset.mem_cons_self mStar _, fun _ ↦ by simpa using hR⟩, rfl⟩
  have hmemAlt : PAlg ∈ lowRankConfidenceSet M Z mHat R_sum 0 () :=
    mem_lowRankConfidenceSet_iff.2 ⟨fun _ ↦ mAlt, mem_lowRankParamConfidenceSet_iff.2
      ⟨fun _ ↦ Finset.mem_cons_of_mem (Finset.mem_singleton_self mAlt),
        fun _ ↦ by simpa using hR⟩, rfl⟩
  refine ⟨fun c ↦ ?_, fun H v hH hv ↦ ?_, by norm_num⟩
  · let rhs := c * Real.sqrt ((1 * 2 * 1 * 2 ^ 2 : ℕ) : ℝ) *
      Real.log ((1 * 2 * 1 * 2 : ℕ) / (1 / 2 : ℝ))
    let B : ℝ := max (2 * (rhs + 1)) 1
    have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hrhs_lt : rhs < B / 2 := by
      have : 2 * (rhs + 1) ≤ B := le_max_left _ _; linarith
    let ψ : Fin 2 → Bool × Unit → EuclideanSpace ℝ (Fin 1) :=
      fun h sa ↦ if h = 1 then (if sa.1 then WithLp.toLp 2 ![B] else 0) else 0
    have hψ_bd : ∀ h sa, ‖ψ h sa‖ ≤ B := fun h sa ↦ by
      dsimp only [ψ]; split_ifs
      · rw [← Real.sqrt_sq hB0.le, PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      · simp [hB0.le]
      · simp [hB0.le]
    have heval : ∀ (m : LowRankStageParam Bool Unit Measure.count 2),
        (kernelEmbedding (lowRankEpisodicKernel fun _ ↦ m) ψ π false) (1, 0) =
          (lowRankStageKernel m (false, ())).real {true} * B := fun m ↦ by
      let P : EpisodicKernel Bool Unit 2 := lowRankEpisodicKernel fun _ ↦ m
      let pr := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have h1 : (kernelEmbedding P ψ π false) (1, 0) =
          pr (∫ p, ψ 1 p ∂stageVisitation P π false 1) := by
        rw [kernelEmbedding_def, blockVec_apply]; rfl
      have hst : stageStateMeasure P π false 1 = lowRankStageKernel m (false, ()) := by
        rw [stageStateMeasure_succ_of_lt P π false (by decide : 0 < 2), stageStateMeasure_zero]
        change (P.kernel 0) ∘ₘ (Measure.dirac false ⊗ₘ Kernel.const Bool (Measure.dirac ())) = _
        rw [Measure.compProd_const, Measure.dirac_prod_dirac,
          Measure.dirac_bind (P.kernel 0).measurable]
        simp [P]
      rw [h1, ← pr.integral_comp_comm Integrable.of_finite, stageVisitation_def, Fin.val_one, hst,
        Measure.integral_compProd Integrable.of_finite]
      have hpt : ∀ s' : Bool, (∫ a : Unit, pr (ψ 1 (s', a)) ∂π.policy 1 s') =
          ({true} : Set Bool).indicator (fun _ ↦ B) s' := fun s' ↦ by
        have hpol : π.policy 1 s' = Measure.dirac () := Kernel.const_apply _ _
        rw [hpol, integral_dirac]; cases s' <;> simp [pr, ψ]
      simp_rw [hpt]
      rw [integral_indicator_const B (measurableSet_singleton true), smul_eq_mul]
    have hdiff_ge : B / 2 ≤ ‖kernelEmbedding PStar ψ π false -
        kernelEmbedding PAlg ψ π false‖ := by
      have hcomp := PiLp.norm_apply_le
        (kernelEmbedding PStar ψ π false - kernelEmbedding PAlg ψ π false) (1, 0)
      rw [PiLp.sub_apply, Real.norm_eq_abs, heval mStar, heval mAlt,
        show mStar = bernoulliLowRankParam (3 / 4) (by norm_num) (by norm_num) from rfl,
        show mAlt = bernoulliLowRankParam (1 / 4) (by norm_num) (by norm_num) from rfl,
        real_true_bernoulliLowRank (by norm_num) (by norm_num) false,
        real_true_bernoulliLowRank (by norm_num) (by norm_num) false] at hcomp
      have habs : |(3 / 4 : ℝ) * B - (1 / 4 : ℝ) * B| = B / 2 := by
        rw [show (3 / 4 : ℝ) * B - (1 / 4 : ℝ) * B = B / 2 by ring, abs_of_pos (by linarith)]
      linarith
    refine ⟨B, hB0, ψ, fun _ ↦ Measurable.of_discrete.stronglyMeasurable, hψ_bd,
      hmemStar, hmemAlt, ?_⟩
    dsimp only [rhs] at hrhs_lt
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith

end LowRankAndMLECounterexamples

end Papers.arxiv_2402_10810
