module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18577.OneStepError
public import Papers.arxiv_2405_18577.SmagL2
public import Papers.arxiv_2405_18577.DMaxCore

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence of Single-Loop SMAG for WCSC Min-Max Optimization (Algorithm 3 and Corollary 2)

Formalization of Algorithm 3 and Corollary 2 (`\label{cor:2_full}`,
`cor2_full_paperLF`) from Hu--Qi--Lu--Yang (`arXiv:2405.18577v3`,
`SLDC_arxiv_v3.tex`).

## Main declarations

- `wcscEval`, `wcscEval_zero`, `wcscEval_succ`, `wcscIter_eq_wcscEval`, `wcscEval_y_mem`,
  `wcscIter_y_mem`, `measurable_wcscEval`, `integrable_wcscEval_sq`, `integrable_wcscIter_sq`,
  `integrable_moreauEnvelope_wcscIter`, `lem2_wcsc_proximal_error_succ`
- `wcscAlpha`, `wcscTau`, `wcscLFRepaired`, `wcscLFPaperSing`, `wcscEta1`, `wcscP0`, `wcscT`,
  `wcscAlpha_pos`, `wcscTau_pos`, `wcscLFRepaired_pos`, `wcscLFPaperSing_pos_and_eq`,
  `smagLFPaper_zero_pos_and_le`, `wcscEta1_eq_of_le_two_repaired`, `wcscT_eq_of_le_two_repaired`
- `wcsc_telescoping_core`, `cor2_full`, `cor2_full_paperLF`, `cor2`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v3`):
Algorithm 3 (`\label{algo:3}`, L488--500): `wcscEval`, `smagWCSCIter`, `unifFinMeasure`;
Detailed Corollary 2 (`\label{cor:2_full}`, L1275--1318): `wcsc_telescoping_core`, `cor2_full`,
`cor2_full_paperLF`; Asymptotic Corollary 2 (`\label{cor:2}`, L649--651): `cor2`.
Errata: none (`‖∇ F_γ(x_t) - G_{t+1}‖² = γ⁻² ‖x_ϕ^{t+1} - prox_{γ F}(x_t)‖²` yields `384`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### WCSC Evaluator, Measurability, and `L^2` Integrability -/

section WCSCEvalAndL2

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith only [norm_sub_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b)]

private lemma norm_sub_smul_add_smul_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) (η k : ℝ) (hk : 0 ≤ k) : ‖a - η • (b + k • c)‖ ^ 2 ≤
      2 * ‖a‖ ^ 2 + 4 * η ^ 2 * ‖b‖ ^ 2 + 4 * η ^ 2 * k ^ 2 * ‖c‖ ^ 2 := by
  have h1 := norm_sub_sq_le_two a (η • (b + k • c)); have h2 := norm_sub_sq_le_two b (-(k • c))
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hk, mul_pow] at h2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1; nlinarith only [h1, h2, sq_nonneg η]

private lemma wcsc_regularity {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ]
    [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ] [NormedAddCommGroup Hᵧ]
    [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ] [MeasurableSpace Hₓ]
    [BorelSpace Hₓ] [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ L_ϕyx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {P : Measure Ω} {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (y₀ : Hᵧ) :
    NonsmoothOptimization.IsWeaklyConvex δ_ϕ (dmaxPhi ϕ Y) ∧ Continuous (dmaxPhi ϕ Y) ∧
      TauCeti.HasLipschitzGrad ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹
        (TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ) (fun x ↦ (γ : ℝ)⁻¹ •
          (x - TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x)) ∧
      Continuous (TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ) ∧
      Continuous (fun x ↦ uniqueArgmax Y (ϕ x) y₀) := by
  have hΦ_wc := isWeaklyConvex_dmaxPhi hAss.hY_ne hAss.hY_comp hAss.hϕ_wc fun u y hy ↦
    (hAss.hϕ_derivY u y hy).continuousAt.continuousWithinAt
  have hΦ_cont := continuous_of_isWeaklyConvex hΦ_wc
  exact ⟨hΦ_wc, hΦ_cont, hasLipschitzGrad_moreauEnvelope_of_isWeaklyConvex hΦ_wc hΦ_cont
    hAss.hδ_ϕ_nn hγ hγϕ, continuous_proximalMap_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ,
    continuous_uniqueArgmax hAss.hY_ne hAss.hY_comp.isClosed hAss.hμ_ϕ_pos hAss.hϕ_sc
      hAss.hϕ_derivY hAss.hϕ_lipY y₀⟩

private lemma integrable_wcsc_init_x {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) ν P) (E : (t : ℕ) → (Fin t → Ξ) → WCSCIterate Hₓ Hᵧ) (t : ℕ)
    (hm : Measurable (fun u : Fin t → Ξ ↦ (E t u).x))
    (hint : Integrable (fun u ↦ ‖(E t u).x‖ ^ 2) (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω))) :
    Integrable (fun u : Fin (t + 1) → Ξ ↦ ‖(E t (Fin.init u)).x‖ ^ 2)
      (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hξ_law 0)
  have hm' : Measurable (fun u : Fin (t + 1) → Ξ ↦ ‖(E t (Fin.init u)).x‖ ^ 2) :=
    (hm.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j))).norm.pow_const 2
  rw [map_smagHistory_succ_eq hξ_indep hξ_law t, integrable_map_measure hm'.aestronglyMeasurable
    (finSnocEquiv t Ξ).measurable.aemeasurable]
  simpa only [Function.comp_def, finSnocEquiv_apply, Fin.init_snoc] using hint.comp_fst ν

section WCSCEvalDefs

variable {Hₓ Hᵧ Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
  [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]

/-- Deterministic trajectory evaluator for Algorithm 3 (`smagWCSCIter`). -/
@[expose] def wcscEval (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) :
    (t : ℕ) → (Fin t → Ξ) → WCSCIterate Hₓ Hᵧ
  | 0, _ => ⟨x₀, xPhi₀, y₀, 0⟩
  | t + 1, η => smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY
      (wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t (Fin.init η)) (η (Fin.last t))

/-- Base value of `wcscEval` at `t = 0`. -/
@[simp] theorem wcscEval_zero (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (η : Fin 0 → Ξ) :
    wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY 0 η = ⟨x₀, xPhi₀, y₀, 0⟩ := rfl

/-- Step recurrence for `wcscEval` at `t + 1`. -/
@[simp] theorem wcscEval_succ (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (t : ℕ) (η : Fin (t + 1) → Ξ) :
    wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY (t + 1) η = smagWCSCStep Y γ η₀ η₁ gPhiX gPhiY
      (wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t (Fin.init η)) (η (Fin.last t)) := rfl

/-- `smagWCSCIter` factors through the finite noise prefix `fun k : Fin t ↦ ξ k.1 ω`. -/
theorem wcscIter_eq_wcscEval {Ω : Type*} (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ)
    (y₀ : Hᵧ) (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (ξ : ℕ → Ω → Ξ) (t : ℕ)
    (ω : Ω) : smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t ω =
      wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t (fun k : Fin t ↦ ξ k.1 ω) := by
  induction t with | zero => rfl | succ t ih => rw [smagWCSCIter_succ, wcscEval_succ, ih]; rfl

/-- Domain invariance `(wcscEval ... t η).y ∈ Y`. -/
theorem wcscEval_y_mem {Y : Set Hᵧ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (t : ℕ) (η : Fin t → Ξ) :
    (wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t η).y ∈ Y := by
  cases t with | zero => exact hy₀ | succ t =>
  rw [wcscEval_succ, smagWCSCStep_y]; exact Optimization.metricProj_mem hY_ne hY_closed hY_conv _

/-- Domain invariance `(smagWCSCIter ... ξ t ω).y ∈ Y`. -/
theorem wcscIter_y_mem {Ω : Type*} {Y : Set Hᵧ} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_conv : Convex ℝ Y) (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    (smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t ω).y ∈ Y := by
  rw [wcscIter_eq_wcscEval]
  exact wcscEval_y_mem hY_ne hY_closed hY_conv γ η₀ η₁ x₀ xPhi₀ hy₀ gPhiX gPhiY t _

/-- Componentwise Borel measurability of `wcscEval` at every iteration `t`. -/
theorem measurable_wcscEval [FiniteDimensional ℝ Hₓ] [FiniteDimensional ℝ Hᵧ] [MeasurableSpace Hₓ]
    [BorelSpace Hₓ] [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ξ] (Y : Set Hᵧ)
    (γ : ℝ≥0) (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ) {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ}
    {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    (hgPhiX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiX p.1.1 p.1.2 p.2))
    (hgPhiY : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gPhiY p.1.1 p.1.2 p.2)) (t : ℕ) :
    let E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t
    Measurable (fun η ↦ (E η).x) ∧ Measurable (fun η ↦ (E η).xPhi) ∧
      Measurable (fun η ↦ (E η).y) ∧ Measurable (fun η ↦ (E η).grad) := by
  induction t with
  | zero => exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  | succ t ih =>
    rcases ih with ⟨hx, hxPhi, hy, _⟩
    have hi : Measurable (Fin.init : (Fin (t + 1) → Ξ) → Fin t → Ξ) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j)
    have hx' := hx.comp hi; have hxPhi' := hxPhi.comp hi; have hy' := hy.comp hi
    set Eₛ := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY (t + 1)
    have hxPhiN : Measurable (fun η ↦ (Eₛ η).xPhi) := hxPhi'.sub (measurable_const.smul
      ((hgPhiX.comp ((hxPhi'.prodMk hy').prodMk (measurable_pi_apply (Fin.last t)))).add
        (measurable_const.smul (hxPhi'.sub hx'))))
    have hyN : Measurable (fun η ↦ (Eₛ η).y) := (Optimization.continuous_metricProj
      Y).measurable.comp (hy'.add (measurable_const.smul (hgPhiY.comp
        ((hxPhi'.prodMk hy').prodMk (measurable_pi_apply (Fin.last t))))))
    have hgradN : Measurable (fun η ↦ (Eₛ η).grad) := measurable_const.smul (hx'.sub hxPhiN)
    exact ⟨hx'.sub (measurable_const.smul hgradN), hxPhiN, hyN, hgradN⟩

end WCSCEvalDefs

private lemma integrable_wcscXPhi_succ {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ]
    [InnerProductSpace ℝ Hₓ] [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P) {Y : Set Hᵧ} {M : ℝ} (γ : ℝ≥0)
    (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ) (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ)
    (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (h_int : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gPhiX x y η‖ ^ 2) ν)
    (h_bd : ∀ x, ∀ y ∈ Y, ∫ η, ‖gPhiX x y η‖ ^ 2 ∂ν ≤ M ^ 2)
    (hy_mem : ∀ k u, (wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY k u).y ∈ Y) (t : ℕ)
    (hm_succ : Measurable (fun η ↦ (wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY (t + 1) η).xPhi))
    (ih_x : Integrable (fun u ↦ ‖(wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t u).x‖ ^ 2)
      (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)))
    (ih_xPhi : Integrable (fun u ↦ ‖(wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t u).xPhi‖ ^ 2)
      (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω))) :
    Integrable (fun u ↦ ‖(wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY (t + 1) u).xPhi‖ ^ 2)
      (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := by
  set E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY
  have : IsProbabilityMeasure (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_prefix (fun i ↦ (hξ_law i).aemeasurable) t)).2 ‹_›
  rw [map_smagHistory_succ_eq hξ_indep hξ_law t, integrable_map_measure
    (hm_succ.norm.pow_const 2).aestronglyMeasurable (finSnocEquiv t Ξ).measurable.aemeasurable]
  let f : (Fin t → Ξ) × Ξ → ℝ := fun p ↦ ‖(E (t + 1) (finSnocEquiv t Ξ p)).xPhi‖ ^ 2
  have hf_meas : StronglyMeasurable f :=
    ((hm_succ.comp (finSnocEquiv t Ξ).measurable).norm.pow_const 2).stronglyMeasurable
  dsimp only [Function.comp_def]; rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
  let a₂ := 8 * (η₁ * (γ : ℝ)⁻¹) ^ 2; let a₁ := 2 + a₂; let a₃ := 4 * η₁ ^ 2
  have hpt : ∀ u η, f (u, η) ≤ (a₁ * ‖(E t u).xPhi‖ ^ 2 + a₂ * ‖(E t u).x‖ ^ 2) +
      a₃ * ‖gPhiX (E t u).xPhi (E t u).y η‖ ^ 2 := fun u η ↦ by
    dsimp only [f, E, a₁, a₂, a₃]
    rw [wcscEval_succ, finSnocEquiv_apply, Fin.init_snoc, Fin.snoc_last, smagWCSCStep_xPhi]
    nlinarith only [norm_sub_smul_add_smul_sq_le (E t u).xPhi (gPhiX (E t u).xPhi (E t u).y η)
      ((E t u).xPhi - (E t u).x) η₁ (γ : ℝ)⁻¹ (inv_nonneg.2 (NNReal.coe_nonneg γ)),
      norm_sub_sq_le_two (E t u).xPhi (E t u).x, sq_nonneg η₁, sq_nonneg (γ : ℝ)⁻¹]
  have hrhs : ∀ u, Integrable (fun η ↦ (a₁ * ‖(E t u).xPhi‖ ^ 2 + a₂ * ‖(E t u).x‖ ^ 2) +
      a₃ * ‖gPhiX (E t u).xPhi (E t u).y η‖ ^ 2) ν := fun u ↦
    (integrable_const _).add ((h_int (E t u).xPhi (E t u).y (hy_mem t u)).const_mul a₃)
  have hslice : ∀ u, Integrable (fun η ↦ f (u, η)) ν := fun u ↦ (hrhs u).mono'
    (hf_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt u η))
  refine ⟨Eventually.of_forall hslice, (((ih_xPhi.const_mul a₁).add (ih_x.const_mul a₂)).add
      (integrable_const (a₃ * M ^ 2))).mono'
    (hf_meas.norm.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)⟩
  have hmono := integral_mono (hslice u).norm (hrhs u) fun η ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt u η)
  rw [integral_add (integrable_const _) ((h_int _ _ (hy_mem t u)).const_mul _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hmono
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  dsimp only [Pi.add_apply, a₁, a₂, a₃] at hmono ⊢
  nlinarith only [hmono, h_bd (E t u).xPhi (E t u).y (hy_mem t u), sq_nonneg η₁]

section WCSCAssumptionsAndLemma2

variable {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
  [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ] [NormedAddCommGroup Hᵧ]
  [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ] [MeasurableSpace Hₓ]
  [BorelSpace Hₓ] [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ L_ϕyx F_star M : ℝ}
  {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}

/-- Second-moment integrability of `wcscEval` under the prefix pushforward measure. -/
theorem integrable_wcscEval_sq
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (t : ℕ) :
    let μ := P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)
    let E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t
    Integrable (fun u ↦ ‖(E u).x‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖(E u).xPhi‖ ^ 2) μ ∧ Integrable (fun u ↦ ‖(E u).grad‖ ^ 2) μ := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  induction t with
  | zero =>
    have : IsProbabilityMeasure (P.map (fun ω (k : Fin 0) ↦ ξ k.1 ω)) :=
      (Measure.isProbabilityMeasure_map_iff (aemeasurable_prefix
        (fun i ↦ (hAss.hξ_law i).aemeasurable) 0)).2 ‹_›
    simp only [wcscEval_zero]; exact ⟨integrable_const _, integrable_const _, integrable_const _⟩
  | succ t ih =>
    rcases ih with ⟨ihx, ihxPhi, _⟩
    have hm := measurable_wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ hAss.h_meas_gPhiX hAss.h_meas_gPhiY
    set Eₜ := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY t
    set Eₛ := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY (t + 1)
    have hxPhi_s := integrable_wcscXPhi_succ hAss.hξ_indep hAss.hξ_law γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX
      gPhiY hAss.h_int_gPhiX hAss.h_bd_gPhiX (fun k u ↦ wcscEval_y_mem hAss.hY_ne
        hAss.hY_comp.isClosed hAss.hY_conv γ η₀ η₁ x₀ xPhi₀ hy₀ gPhiX gPhiY k u) t
      (hm (t + 1)).2.1 ihx ihxPhi
    have hx_i := integrable_wcsc_init_x hAss.hξ_indep hAss.hξ_law
      (wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY) t (hm t).1 ihx
    have hgrad_s : Integrable (fun u ↦ ‖(Eₛ u).grad‖ ^ 2)
        (P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)) := ((hx_i.const_mul (2 * (γ : ℝ)⁻¹ ^ 2)).add
      (hxPhi_s.const_mul (2 * (γ : ℝ)⁻¹ ^ 2))).mono' ((hm (t + 1)).2.2.2.norm.pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), show (Eₛ u).grad = (γ : ℝ)⁻¹ •
        ((Eₜ (Fin.init u)).x - (Eₛ u).xPhi) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg γ)), mul_pow]
      have h2 := norm_sub_sq_le_two (Eₜ (Fin.init u)).x (Eₛ u).xPhi
      dsimp only [Pi.add_apply, Eₜ, Eₛ] at h2 ⊢; nlinarith only [h2, sq_nonneg (γ : ℝ)⁻¹])
    refine ⟨((hx_i.const_mul 2).add (hgrad_s.const_mul (2 * η₀ ^ 2))).mono'
      ((hm (t + 1)).1.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
        have h2 := norm_sub_sq_le_two (Eₜ (Fin.init u)).x (η₀ • (Eₛ u).grad)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          ← mul_assoc] at h2; exact h2), hxPhi_s, hgrad_s⟩

/-- All iterates of `smagWCSCIter` have finite second moments and are a.e. measurable. -/
theorem integrable_wcscIter_sq
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (t : ℕ) :
    let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t
    Integrable (fun ω ↦ ‖(s ω).x‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖(s ω).xPhi‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s ω).grad‖ ^ 2) P ∧ AEMeasurable (fun ω ↦ (s ω).x) P ∧
      AEMeasurable (fun ω ↦ (s ω).xPhi) P ∧ AEMeasurable (fun ω ↦ (s ω).y) P ∧
      AEMeasurable (fun ω ↦ (s ω).grad) P := by
  have hm := measurable_wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ hAss.h_meas_gPhiX hAss.h_meas_gPhiY t
  have hp := aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) t
  have hi := integrable_wcscEval_sq hAss η₀ η₁ x₀ xPhi₀ hy₀ t
  have toSq : ∀ {f : (Fin t → Ξ) → Hₓ}, Measurable f →
      Integrable (fun u ↦ ‖f u‖ ^ 2) (P.map (fun ω (k : Fin t) ↦ ξ k.1 ω)) →
      Integrable (fun ω ↦ ‖f (fun k : Fin t ↦ ξ k.1 ω)‖ ^ 2) P := fun mf hf ↦
    (integrable_map_measure (mf.norm.pow_const 2).aestronglyMeasurable hp).1 hf
  dsimp only; simp_rw [wcscIter_eq_wcscEval]
  exact ⟨toSq hm.1 hi.1, toSq hm.2.1 hi.2.1, toSq hm.2.2.2 hi.2.2, hm.1.comp_aemeasurable hp,
    hm.2.1.comp_aemeasurable hp, hm.2.2.1.comp_aemeasurable hp, hm.2.2.2.comp_aemeasurable hp⟩

/-- Integrability of `F_γ(x_t) = Φ_γ(x_t)` along the WCSC trajectory. -/
theorem integrable_moreauEnvelope_wcscIter
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (t : ℕ) :
    let Φ := dmaxPhi ϕ Y; let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t
    Integrable (fun ω ↦ TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ (s ω).x) P := by
  dsimp only; obtain ⟨-, -, hF, -, -⟩ := wcsc_regularity hAss hγ hγϕ y₀
  set L_F := ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹
  set Fγ := TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
  set g0 := (γ : ℝ)⁻¹ • (0 - TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ 0)
  set s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ t
  have hint_sq := integrable_wcscIter_sq hAss η₀ η₁ x₀ xPhi₀ hy₀ t
  refine ((integrable_const (|Fγ 0| + ‖g0‖ ^ 2 / 2)).add (hint_sq.1.const_mul
    ((1 + L_F) / 2))).mono' (hF.continuous.measurable.comp_aemeasurable
      hint_sq.2.2.2.1).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have habs := hF.abs_sub_sub_inner_le 0 (s ω).x; rw [sub_zero] at habs
  change |Fγ (s ω).x - Fγ 0 - ⟪g0, (s ω).x⟫| ≤ L_F / 2 * ‖(s ω).x‖ ^ 2 at habs
  have h := abs_sub_abs_le_abs_sub (Fγ (s ω).x) (Fγ 0 + ⟪g0, (s ω).x⟫)
  rw [sub_add_eq_sub_sub, Real.norm_eq_abs] at *; dsimp only [Pi.add_apply, L_F] at *
  nlinarith only [h, habs, abs_add_le (Fγ 0) ⟪g0, (s ω).x⟫, abs_real_inner_le_norm g0 (s ω).x,
    sq_nonneg (‖g0‖ - ‖(s ω).x‖)]

/-! ### Single-Branch Proximal Error Recursion for Algorithm 3 -/

private lemma integrable_wcscEval_branch_err
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (k : ℕ) :
    let E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY
    let pF := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
    let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
    let μ := P.map (fun ω (j : Fin (k + 1)) ↦ ξ j.1 ω)
    Integrable (fun u ↦ ‖(E (k + 1) u).xPhi - pF (E k (Fin.init u)).x‖ ^ 2) μ ∧
      Integrable (fun u ↦ ‖(E (k + 1) u).y - yStar (pF (E k (Fin.init u)).x)‖ ^ 2) μ := by
  dsimp only; set E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY
  set pF := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
  set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  have : IsProbabilityMeasure (P.map (fun ω (j : Fin (k + 1)) ↦ ξ j.1 ω)) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_prefix
      (fun i ↦ (hAss.hξ_law i).aemeasurable) (k + 1))).2 ‹_›
  obtain ⟨hΦ_wc, hΦ_cont, -, hpF_cont, hyStar_cont⟩ := wcsc_regularity hAss hγ hγϕ y₀
  have hm := measurable_wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ hAss.h_meas_gPhiX hAss.h_meas_gPhiY
  have hint := integrable_wcscEval_sq hAss η₀ η₁ x₀ xPhi₀ hy₀
  have hm_init : Measurable (fun u : Fin (k + 1) → Ξ ↦ (E k (Fin.init u)).x) :=
    (hm k).1.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j))
  have hpF_meas : Measurable (fun u : Fin (k + 1) → Ξ ↦ pF (E k (Fin.init u)).x) :=
    hpF_cont.measurable.comp hm_init
  have hyStar_meas : Measurable (fun u : Fin (k + 1) → Ξ ↦ yStar (pF (E k (Fin.init u)).x)) :=
    hyStar_cont.measurable.comp hpF_meas
  exact ⟨integrable_sub_sq_of_integrable_sq (hm (k + 1)).2.1.aemeasurable hpF_meas.aemeasurable
    (hint (k + 1)).2.1 (integrable_sq_comp_of_lipschitz (norm_proximalMap_sub_le_of_isWeaklyConvex
      hΦ_wc hΦ_cont hγ hγϕ) hpF_cont hm_init.aemeasurable (integrable_wcsc_init_x hAss.hξ_indep
        hAss.hξ_law E k (hm k).1 (hint k).1)), integrable_sub_sq_of_integrable_sq
    (hm (k + 1)).2.2.1.aemeasurable hyStar_meas.aemeasurable (integrable_sq_of_mem_isCompact
      hAss.hY_comp (fun u ↦ wcscEval_y_mem hAss.hY_ne hAss.hY_comp.isClosed hAss.hY_conv γ η₀ η₁
        x₀ xPhi₀ hy₀ gPhiX gPhiY (k + 1) u) (hm (k + 1)).2.2.1.aemeasurable)
    (integrable_sq_of_mem_isCompact hAss.hY_comp (fun u ↦ uniqueArgmax_mem
      (existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hAss.hY_ne hAss.hY_comp.isClosed
        hAss.hμ_ϕ_pos hAss.hϕ_sc hAss.hϕ_derivY (pF (E k (Fin.init u)).x)))
      hyStar_meas.aemeasurable)⟩

private lemma integrable_wcsc_step_terms
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    (η₀ η₁ : ℝ) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (t : ℕ) :
    let pF := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
    let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
    Integrable (fun ω ↦ ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2) P := by
  dsimp only; obtain ⟨-, -, hF_lip, hpF_cont, -⟩ := wcsc_regularity hAss hγ hγϕ y₀
  set E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY
  set pF := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
  have hm := measurable_wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ hAss.h_meas_gPhiX hAss.h_meas_gPhiY
  have hm1 : Measurable (fun u : Fin (t + 1) → Ξ ↦
      ‖(E (t + 1) u).xPhi - pF (E t (Fin.init u)).x‖ ^ 2) := ((hm (t + 1)).2.1.sub
    (hpF_cont.measurable.comp ((hm t).1.comp (measurable_pi_iff.2 fun j ↦
      measurable_pi_apply (Fin.castSucc j))))).norm.pow_const 2
  have hp := aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) (t + 1)
  have hs_t := integrable_wcscIter_sq hAss η₀ η₁ x₀ xPhi₀ hy₀ t
  have hi : ∀ ω, Fin.init (fun k : Fin (t + 1) ↦ ξ k.1 ω) = fun k : Fin t ↦ ξ k.1 ω :=
    fun _ ↦ rfl
  exact ⟨by
      simpa only [Function.comp_def, wcscIter_eq_wcscEval, hi] using
        (integrable_map_measure hm1.aestronglyMeasurable hp).1
          (integrable_wcscEval_branch_err hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀ t).1,
    integrable_sq_comp_of_lipschitz hF_lip.lipschitz
      (continuous_const.smul (continuous_id.sub hpF_cont)) hs_t.2.2.2.1 hs_t.1⟩

/-- **Single-branch Lemma 2 (`t + 1` successor indexing)** for Algorithm 3. -/
theorem lem2_wcsc_proximal_error_succ
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    {η₀ η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) (t : ℕ) :
    let Φ := dmaxPhi ϕ Y; let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
    let pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
    (∫ ω, ‖(s (t + 2) ω).xPhi - pF (s (t + 1) ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 2) ω).y - yStar (pF (s (t + 1) ω).x)‖ ^ 2 ∂P) ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) * (∫ ω, ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2 ∂P) +
        (1 - η₁ * μ_ϕ) * (∫ ω, ‖(s (t + 1) ω).y - yStar (pF (s t ω).x)‖ ^ 2 ∂P) +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 3) +
          L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 2)) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) + 12 * M ^ 2 * η₁ ^ 2 := by
  dsimp only; have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  set Φ := dmaxPhi ϕ Y; set pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  set E := wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY
  set s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
  set μₛ := P.map (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω)
  obtain ⟨-, -, -, hpF_cont, hyStar_cont⟩ := wcsc_regularity hAss hγ hγϕ y₀
  have hm := measurable_wcscEval Y γ η₀ η₁ x₀ xPhi₀ y₀ hAss.h_meas_gPhiX hAss.h_meas_gPhiY
  have hint_s := integrable_wcscEval_sq hAss η₀ η₁ x₀ xPhi₀ hy₀ (t + 1)
  have hm_init : Measurable (fun u : Fin (t + 2) → Ξ ↦ (E (t + 1) (Fin.init u)).x) :=
    (hm (t + 1)).1.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j))
  obtain ⟨h_r1, h_r2⟩ := integrable_wcscEval_branch_err hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀ t
  obtain ⟨hq_x, hq_y⟩ := integrable_wcscEval_branch_err hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀ (t + 1)
  let gX := fun q : Fin (t + 2) → Ξ ↦ ‖(E (t + 2) q).xPhi - pF (E (t + 1) (Fin.init q)).x‖ ^ 2
  let gY : (Fin (t + 2) → Ξ) → ℝ :=
    fun q ↦ ‖(E (t + 2) q).y - yStar (pF (E (t + 1) (Fin.init q)).x)‖ ^ 2
  let fX := gX ∘ finSnocEquiv (t + 1) Ξ; let fY := gY ∘ finSnocEquiv (t + 1) Ξ
  have hm_fX : Measurable gX :=
    ((hm (t + 2)).2.1.sub (hpF_cont.measurable.comp hm_init)).norm.pow_const 2
  have hm_fY : Measurable gY := ((hm (t + 2)).2.2.1.sub
    (hyStar_cont.measurable.comp (hpF_cont.measurable.comp hm_init))).norm.pow_const 2
  have mkInt : ∀ {g : (Fin (t + 2) → Ξ) → ℝ}, Measurable g →
      Integrable g (P.map (fun ω (j : Fin (t + 2)) ↦ ξ j.1 ω)) →
      Integrable (g ∘ finSnocEquiv (t + 1) Ξ) (μₛ.prod ν) := fun hmg hgi ↦ by
    dsimp only [μₛ]; rw [← integrable_map_measure hmg.aestronglyMeasurable
      (finSnocEquiv (t + 1) Ξ).measurable.aemeasurable,
      ← map_smagHistory_succ_eq hAss.hξ_indep hAss.hξ_law (t + 1)]; exact hgi
  have hfX_int := mkInt hm_fX hq_x; have hfY_int := mkInt hm_fY hq_y
  let c₁ := 1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) / 2; let c₂ := 1 - η₁ * μ_ϕ; let c₄ := 12 * M ^ 2 * η₁ ^ 2
  let c₃ := 2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 3) +
    L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 2)
  have hint12 : Integrable (fun u ↦ c₁ * ‖(E (t + 1) u).xPhi - pF (E t (Fin.init u)).x‖ ^ 2 +
      c₂ * ‖(E (t + 1) u).y - yStar (pF (E t (Fin.init u)).x)‖ ^ 2) μₛ :=
    (h_r1.const_mul c₁).add (h_r2.const_mul c₂)
  have hint123 : Integrable (fun u ↦ (c₁ * ‖(E (t + 1) u).xPhi - pF (E t (Fin.init u)).x‖ ^ 2 +
        c₂ * ‖(E (t + 1) u).y - yStar (pF (E t (Fin.init u)).x)‖ ^ 2) +
      c₃ * ‖(E (t + 1) u).grad‖ ^ 2) μₛ := hint12.add (hint_s.2.2.const_mul c₃)
  have hmono := integral_mono (hfX_int.integral_prod_left.add hfY_int.integral_prod_left)
      (hint123.add (integrable_const c₄)) fun u ↦ by
    dsimp only [fX, fY, gX, gY, Function.comp_def, E, yStar]; simp only [wcscEval_succ,
      finSnocEquiv_apply, Fin.init_snoc, Fin.snoc_last, smagWCSCStep_xPhi, smagWCSCStep_y]
    exact (oneStep_branch_error_bound hAss.hY_ne hAss.hY_comp hAss.hY_conv hAss.hδ_ϕ_nn hγ hγϕ
      hAss.hμ_ϕ_pos hAss.hM_nn hη₁_pos hη₁_bd hAss.hϕ_wc hAss.hϕ_sc hAss.hϕ_derivY hAss.hϕ_lipY
      hAss.h_meas_gPhiX hAss.h_meas_gPhiY hAss.h_unbiased_gPhiX hAss.h_unbiased_gPhiY
      hAss.h_int_gPhiX hAss.h_int_gPhiY hAss.h_bd_gPhiX hAss.h_bd_gPhiY y₀ (xPrev := (E t
      (Fin.init u)).x) (xCurr := (E (t + 1) u).x) (GCurr := (E (t + 1) u).grad) (xPhiCurr := (E (t
      + 1) u).xPhi) rfl (wcscEval_y_mem hAss.hY_ne hAss.hY_comp.isClosed hAss.hY_conv γ η₀ η₁ x₀
        xPhi₀ hy₀ gPhiX gPhiY (t + 1) u)).2.2
  have hpref := aemeasurable_prefix (fun i ↦ (hAss.hξ_law i).aemeasurable) (t + 1)
  have hp := hpref.prodMk (hAss.hξ_law (t + 1)).aemeasurable
  have hmfX : Measurable fX := hm_fX.comp (finSnocEquiv (t + 1) Ξ).measurable
  have hmfY : Measurable fY := hm_fY.comp (finSnocEquiv (t + 1) Ξ).measurable
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hfX_int.integral_prod_left hfY_int.integral_prod_left, ← integral_prod fX
    hfX_int, ← integral_prod fY hfY_int, ← map_smagHistory_prod_eq hAss.hξ_indep hAss.hξ_law
    (t + 1), integral_map hp hmfX.aestronglyMeasurable, integral_map hp hmfY.aestronglyMeasurable,
    integral_add hint123 (integrable_const c₄), integral_add hint12 (hint_s.2.2.const_mul c₃),
    integral_add (h_r1.const_mul c₁) (h_r2.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, show μₛ = P.map
      (fun ω (k : Fin (t + 1)) ↦ ξ k.1 ω) from rfl, integral_map hpref h_r1.aestronglyMeasurable,
    integral_map hpref h_r2.aestronglyMeasurable,
    integral_map hpref hint_s.2.2.aestronglyMeasurable] at hmono
  have hsnoc : ∀ ω, finSnocEquiv (t + 1) Ξ (fun k ↦ ξ k.1 ω, ξ (t + 1) ω) =
      fun k : Fin (t + 2) ↦ ξ k.1 ω := fun _ ↦ funext (Fin.lastCases
    (by simp [finSnocEquiv_apply]) fun _ ↦ by simp [finSnocEquiv_apply])
  have hi : ∀ {n : ℕ} ω, Fin.init (fun k : Fin (n + 1) ↦ ξ k.1 ω) = fun k : Fin n ↦ ξ k.1 ω :=
    fun _ ↦ rfl
  have heqL : ∫ ω, fX (fun k ↦ ξ k.1 ω, ξ (t + 1) ω) ∂P +
      ∫ ω, fY (fun k ↦ ξ k.1 ω, ξ (t + 1) ω) ∂P =
      ∫ ω, ‖(s (t + 2) ω).xPhi - pF (s (t + 1) ω).x‖ ^ 2 ∂P +
        ∫ ω, ‖(s (t + 2) ω).y - yStar (pF (s (t + 1) ω).x)‖ ^ 2 ∂P := by
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_) <;>
      simp only [fX, fY, gX, gY, Function.comp_def, s, E, hsnoc, hi, wcscIter_eq_wcscEval]
  dsimp only [yStar, s, c₁, c₂, c₃, c₄] at hmono heqL ⊢
  simp_rw [hi, ← wcscIter_eq_wcscEval] at hmono; exact heqL.symm.trans_le hmono

end WCSCAssumptionsAndLemma2

end WCSCEvalAndL2

/-! ### WCSC Parameter Schedules and Smoothness Invariance -/

section WCSCParameters

/-- Auxiliary parameter `α` in Corollary 2 (`SLDC_arxiv_v3.tex` L1279). -/
@[expose] def wcscAlpha (γ : ℝ≥0) (δ_ϕ μ_ϕ : ℝ) : ℝ := min (((γ : ℝ)⁻¹ - δ_ϕ) / 2) μ_ϕ
/-- Definitional unfolding of `wcscAlpha`. -/
theorem wcscAlpha_def (γ : ℝ≥0) (δ_ϕ μ_ϕ : ℝ) :
    wcscAlpha γ δ_ϕ μ_ϕ = min (((γ : ℝ)⁻¹ - δ_ϕ) / 2) μ_ϕ := rfl

/-- Auxiliary step-size ratio `τ = η₀ / η₁` in Corollary 2, guarded at `L_ϕyx = 0`. -/
@[expose] def wcscTau (γ : ℝ≥0) (α μ_ϕ L_ϕyx : ℝ) : ℝ :=
  min ((γ : ℝ) ^ 2 * α ^ 2 / 4) (if L_ϕyx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
    else μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx))
/-- Definitional unfolding of `wcscTau`. -/
theorem wcscTau_def (γ : ℝ≥0) (α μ_ϕ L_ϕyx : ℝ) : wcscTau γ α μ_ϕ L_ϕyx =
    min ((γ : ℝ) ^ 2 * α ^ 2 / 4) (if L_ϕyx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
      else μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx)) := rfl

/-- Sharp smoothness constant `(γ - γ^2 δ_ϕ)⁻¹` of `F_γ = Φ_γ`. -/
@[expose] def wcscLFRepaired (γ : ℝ≥0) (δ_ϕ : ℝ) : ℝ := ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹
/-- Definitional unfolding of `wcscLFRepaired`. -/
theorem wcscLFRepaired_def (γ : ℝ≥0) (δ_ϕ : ℝ) :
    wcscLFRepaired γ δ_ϕ = ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ := rfl

/-- Single-component doubled smoothness formula `2 / (γ - γ^2 δ_ϕ) = 2 * wcscLFRepaired γ δ_ϕ`. -/
@[expose] def wcscLFPaperSing (γ : ℝ≥0) (δ_ϕ : ℝ) : ℝ := 2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)
/-- Definitional unfolding of `wcscLFPaperSing`. -/
theorem wcscLFPaperSing_def (γ : ℝ≥0) (δ_ϕ : ℝ) :
    wcscLFPaperSing γ δ_ϕ = 2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ) := rfl

/-- Inner step size `η₁` in Corollary 2 with exact noise constant `384`, guarded at `M = 0`. -/
@[expose] def wcscEta1 (γ : ℝ≥0) (δ_ϕ α τ ν L_F M ε : ℝ) : ℝ :=
  let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
    else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (384 * τ * M ^ 2) * ε ^ 2
  min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) (min (1 / (2 * L_F * τ)) etaNoise)
/-- Definitional unfolding of `wcscEta1`. -/
theorem wcscEta1_def (γ : ℝ≥0) (δ_ϕ α τ ν L_F M ε : ℝ) : wcscEta1 γ δ_ϕ α τ ν L_F M ε =
    let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
      else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (384 * τ * M ^ 2) * ε ^ 2
    min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) (min (1 / (2 * L_F * τ)) etaNoise) := rfl

/-- Initial potential `P₀` in Corollary 2 (`SLDC_arxiv_v3.tex` L1293). -/
@[expose] def wcscP0 {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [MeasurableSpace Ω]
    (ϕ : Hₓ → Hᵧ → ℝ) (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ α : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ) : ℝ :=
  let pF := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
  let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
  (2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)) * ((∫ ω, ‖(s 1 ω).xPhi - pF (s 0 ω).x‖ ^ 2 ∂P) +
    (∫ ω, ‖(s 1 ω).y - uniqueArgmax Y (ϕ (pF (s 0 ω).x)) y₀‖ ^ 2 ∂P))
/-- Definitional unfolding of `wcscP0`. -/
theorem wcscP0_def {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [MeasurableSpace Ω]
    (ϕ : Hₓ → Hᵧ → ℝ) (Y : Set Hᵧ) (γ : ℝ≥0) (η₀ η₁ α : ℝ) (x₀ xPhi₀ : Hₓ) (y₀ : Hᵧ)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ) (P : Measure Ω) (ξ : ℕ → Ω → Ξ) :
    wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ =
      let pF := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
      let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
      (2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)) * ((∫ ω, ‖(s 1 ω).xPhi - pF (s 0 ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s 1 ω).y - uniqueArgmax Y (ϕ (pF (s 0 ω).x)) y₀‖ ^ 2 ∂P)) := rfl

/-- Iteration-complexity threshold `T` in Corollary 2 with exact noise constant `384`. -/
@[expose] def wcscT (γ : ℝ≥0) (δ_ϕ α τ ν L_F F₀ F_star P₀ M ε : ℝ) : ℝ :=
  let etaNoiseInv := if M = 0 then 0
    else 384 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
  (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * ν * ε ^ 2)) *
    max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))) (max (2 * L_F * τ) etaNoiseInv)
/-- Definitional unfolding of `wcscT`. -/
theorem wcscT_def (γ : ℝ≥0) (δ_ϕ α τ ν L_F F₀ F_star P₀ M ε : ℝ) :
    wcscT γ δ_ϕ α τ ν L_F F₀ F_star P₀ M ε = let etaNoiseInv := if M = 0 then 0
      else 384 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
      (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * ν * ε ^ 2)) *
        max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))) (max (2 * L_F * τ) etaNoiseInv) := rfl

private lemma wcsc_inv_gamma_sub_pos {γ : ℝ≥0} {δ : ℝ} (hγ : 0 < γ)
    (hγδ : 0 < 1 - δ * (γ : ℝ)) : 0 < (γ : ℝ)⁻¹ - δ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  rw [show (γ : ℝ)⁻¹ - δ = (1 - δ * γ) / γ by field_simp [hγ'.ne']]; exact div_pos hγδ hγ'

/-- Positivity of `wcscAlpha`. -/
theorem wcscAlpha_pos {γ : ℝ≥0} {δ_ϕ μ_ϕ : ℝ} (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    (hμ_ϕ : 0 < μ_ϕ) : 0 < wcscAlpha γ δ_ϕ μ_ϕ := by
  have hc := wcsc_inv_gamma_sub_pos hγ hγϕ; rw [wcscAlpha_def]; exact lt_min (by positivity) hμ_ϕ

private lemma wcscAlpha_bounds {γ : ℝ≥0} {δ_ϕ} (μ_ϕ : ℝ) (hγ : 0 < γ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) :
    2 * wcscAlpha γ δ_ϕ μ_ϕ ≤ (γ : ℝ)⁻¹ - δ_ϕ ∧ wcscAlpha γ δ_ϕ μ_ϕ ≤ μ_ϕ := by
  have hc := wcsc_inv_gamma_sub_pos hγ hγϕ; rw [wcscAlpha_def]
  exact ⟨by linarith only [min_le_left (((γ : ℝ)⁻¹ - δ_ϕ) / 2) μ_ϕ, hc], min_le_right _ _⟩

/-- Positivity of `wcscTau`. -/
theorem wcscTau_pos {γ : ℝ≥0} {α μ_ϕ L_ϕyx : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hμ_ϕ : 0 < μ_ϕ) :
    0 < wcscTau γ α μ_ϕ L_ϕyx := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; rw [wcscTau_def]
  refine lt_min (by positivity) ?_; split_ifs with hL
  exacts [by positivity, by have hL' : 0 < L_ϕyx := lt_of_not_ge hL; positivity]

private lemma wcscTau_bounds {γ : ℝ≥0} {α μ_ϕ L_ϕyx : ℝ} :
    wcscTau γ α μ_ϕ L_ϕyx ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4 ∧ (0 < L_ϕyx → wcscTau γ α μ_ϕ L_ϕyx ≤
      μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx)) := by
  refine ⟨wcscTau_def .. ▸ min_le_left _ _, fun hL ↦ ?_⟩; rw [wcscTau_def]
  refine (min_le_right _ _).trans ?_; split_ifs with hle
  exacts [by linarith only [hL, hle], le_rfl]

/-- Positivity of `wcscLFRepaired`. -/
theorem wcscLFRepaired_pos {γ : ℝ≥0} {δ_ϕ : ℝ} (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) :
    0 < wcscLFRepaired γ δ_ϕ :=
  wcscLFRepaired_def .. ▸ inv_pos.2 (by nlinarith only [NNReal.coe_pos.2 hγ, hγϕ])

/-- Positivity of `wcscLFPaperSing` and exact equality `2 * wcscLFRepaired γ δ_ϕ`. -/
theorem wcscLFPaperSing_pos_and_eq {γ : ℝ≥0} {δ_ϕ : ℝ} (hγ : 0 < γ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) :
    0 < wcscLFPaperSing γ δ_ϕ ∧ wcscLFPaperSing γ δ_ϕ = 2 * wcscLFRepaired γ δ_ϕ := by
  rw [wcscLFPaperSing_def, wcscLFRepaired_def, div_eq_mul_inv]; refine ⟨mul_pos two_pos ?_, rfl⟩
  simpa only [wcscLFRepaired_def] using wcscLFRepaired_pos hγ hγϕ

/-- Positivity of `smagLFPaper γ δ_ϕ 0` and bound `≤ 2 * wcscLFRepaired γ δ_ϕ`. -/
theorem smagLFPaper_zero_pos_and_le {γ : ℝ≥0} {δ_ϕ : ℝ} (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) :
    0 < smagLFPaper γ δ_ϕ 0 ∧ smagLFPaper γ δ_ϕ 0 ≤ 2 * wcscLFRepaired γ δ_ϕ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hd : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ := by nlinarith only [hγ', hγϕ]
  rw [smagLFPaper_def, wcscLFRepaired_def, min_eq_left hδ_ϕ, mul_zero, sub_zero, div_eq_mul_inv]
  exact ⟨mul_pos two_pos (inv_pos.2 hγ'), mul_le_mul_of_nonneg_left
    (inv_anti₀ hd (by nlinarith only [hδ_ϕ, sq_nonneg (γ : ℝ)])) two_pos.le⟩

private lemma wcsc_two_repaired_LF_tau_le {γ : ℝ≥0} {δ_ϕ α τ L_F : ℝ} (hγ : 0 < γ)
    (hδ_ϕ : 0 ≤ δ_ϕ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (_hα_nn : 0 ≤ α)
    (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hτ_nn : 0 ≤ τ)
    (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4) (hLF_le : L_F ≤ 2 * wcscLFRepaired γ δ_ϕ) :
    2 * L_F * τ ≤ 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; have hc := wcsc_inv_gamma_sub_pos hγ hγϕ
  set c : ℝ := (γ : ℝ)⁻¹ - δ_ϕ
  have hγc : (γ : ℝ) * c ≤ 1 := (show (γ : ℝ) * c = 1 - δ_ϕ * γ by
    dsimp only [c]; field_simp [hγ'.ne']).symm ▸ by nlinarith only [hγ'.le, hδ_ϕ]
  have hτ_c : τ ≤ (γ : ℝ) ^ 2 * c ^ 2 / 16 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hα_phi 2, hτ_bd, sq_nonneg (γ : ℝ)]
  rw [wcscLFRepaired_def, show (γ : ℝ) - γ ^ 2 * δ_ϕ = γ ^ 2 * c by
    dsimp only [c]; field_simp [hγ'.ne']] at hLF_le
  have h2 : 2 * (2 * ((γ : ℝ) ^ 2 * c)⁻¹) * τ ≤ (1 / 8 : ℝ) * (2 / ((γ : ℝ) ^ 2 * c)) :=
    (mul_le_mul_of_nonneg_left hτ_c (by positivity)).trans <| (show 2 * (2 * ((γ : ℝ) ^ 2 *
      c)⁻¹) * ((γ : ℝ) ^ 2 * c ^ 2 / 16) = ((γ : ℝ) * c) ^ 2 / 8 * (2 / ((γ : ℝ) ^ 2 * c)) by
      field_simp [hγ'.ne', hc.ne']; ring).symm ▸ mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg hγ'.le hc.le, hγc]) (by positivity)
  nlinarith only [hτ_nn, hLF_le, h2, show (0 : ℝ) ≤ 2 / ((γ : ℝ) ^ 2 * c) by positivity]

/-- Invariance of `wcscEta1` for any `0 < L_F ≤ 2 * wcscLFRepaired γ δ_ϕ`. -/
theorem wcscEta1_eq_of_le_two_repaired {γ : ℝ≥0} {δ_ϕ α τ ν L_F M ε : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hα_nn : 0 ≤ α)
    (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hLF_pos : 0 < L_F) (hLF_le : L_F ≤ 2 * wcscLFRepaired γ δ_ϕ) :
    wcscEta1 γ δ_ϕ α τ ν L_F M ε =
      let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
        else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (384 * τ * M ^ 2) * ε ^ 2
      min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) etaNoise := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; have hc := wcsc_inv_gamma_sub_pos hγ hγϕ
  have h_inv : (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 ≤ 1 / (2 * L_F * τ) := by
    rw [one_div]; exact le_of_eq_of_le (by field_simp [hγ'.ne', hc.ne'])
      (inv_anti₀ (by positivity)
        (wcsc_two_repaired_LF_tau_le hγ hδ_ϕ hγϕ hα_nn hα_phi hτ_pos.le hτ_bd hLF_le))
  rw [wcscEta1_def]; dsimp only; rw [← min_assoc, min_eq_left h_inv]

/-- Invariance of `wcscT` for any `0 < L_F ≤ 2 * wcscLFRepaired γ δ_ϕ`. -/
theorem wcscT_eq_of_le_two_repaired {γ : ℝ≥0} {δ_ϕ α τ ν L_F F₀ F_star P₀ M ε : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hα_nn : 0 ≤ α)
    (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (_hLF_pos : 0 < L_F) (hLF_le : L_F ≤ 2 * wcscLFRepaired γ δ_ϕ) :
    wcscT γ δ_ϕ α τ ν L_F F₀ F_star P₀ M ε = let etaNoiseInv := if M = 0 then 0
      else 384 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
      (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * ν * ε ^ 2)) *
        max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))) etaNoiseInv := by
  have hLF_tau := wcsc_two_repaired_LF_tau_le hγ hδ_ϕ hγϕ hα_nn hα_phi hτ_pos.le hτ_bd hLF_le
  rw [wcscT_def]; dsimp only; rw [← max_assoc, max_eq_left hLF_tau]

end WCSCParameters

/-! ### Single-Branch Telescoping Core and Corollary 2 (`cor:2_full` and `cor:2`) -/

section WCSCTelescopingAndCorollary2

private lemma wcsc_beta_eq_mul_min {η₁ α τ : ℝ} (hη₁ : 0 ≤ η₁) :
    min (η₁ * α / 2) (τ * η₁ / 2) = η₁ * min α τ / 2 := by
  rcases le_total α τ with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith only [hη₁, h])]
  · rw [min_eq_right h, min_eq_right (by nlinarith only [hη₁, h])]; ring

private lemma wcsc_g_coeff_le {γ : ℝ≥0} {α c μ L τ : ℝ} (hγ' : 0 < (γ : ℝ)) (hα : 0 < α)
    (hc : 0 < c) (hμ : 0 < μ) (hL_nn : 0 ≤ L) (hα_c : 2 * α ≤ c) (hτ_pos : 0 < τ)
    (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hτ_L : 0 < L → τ ≤ μ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L)) :
    4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c ^ 3) +
      2 * L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α * c ^ 2) ≤ 1 / 8 := by
  have h4c : 4 / c ^ 3 ≤ 1 / (2 * α ^ 3) := (div_le_div_iff₀ (pow_pos hc 3) (by positivity)).2
    (by nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * α) hα_c 3])
  have h2c : 2 / c ^ 2 ≤ 1 / (2 * α ^ 2) := (div_le_div_iff₀ (pow_pos hc 2) (by positivity)).2
    (by nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * α) hα_c 2])
  have hp1 : 4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c ^ 3) ≤ 1 / 32 := by
    have hsq := pow_le_pow_left₀ hτ_pos.le hτ_bd 2
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul] at hsq
    calc 4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c ^ 3)
        = (4 / c ^ 3) * (τ ^ 2 / ((γ : ℝ) ^ 4 * α)) := by ring
      _ ≤ (1 / (2 * α ^ 3)) * (((γ : ℝ) ^ 4 * α ^ 4 / 16) / ((γ : ℝ) ^ 4 * α)) := mul_le_mul h4c
          (div_le_div_of_nonneg_right (hsq.trans_eq (by norm_num)) (by positivity))
          (by positivity) (by positivity)
      _ = 1 / 32 := by field_simp [hγ'.ne', hα.ne']; ring
  have hp2 : 2 * L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α * c ^ 2) ≤ 1 / 32 := by
    by_cases hL0 : L = 0; · subst hL0; norm_num
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    have hpow : ∀ {x : ℝ}, 0 ≤ x → (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := fun hx ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    have hsq := pow_le_pow_left₀ hτ_pos.le (hτ_L hL_pos) 2
    rw [div_pow, mul_pow, mul_pow, mul_pow, hpow hμ.le, hpow hα.le] at hsq
    calc 2 * L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α * c ^ 2)
        = (2 / c ^ 2) * (L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α)) := by ring
      _ ≤ (1 / (2 * α ^ 2)) * (L ^ 2 * (μ ^ 3 * (γ : ℝ) ^ 4 * α ^ 3 / (16 * L ^ 2)) /
          (μ ^ 3 * (γ : ℝ) ^ 4 * α)) := mul_le_mul h2c (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsq.trans_eq (by ring)) (sq_nonneg L)) (by positivity))
          (by positivity) (by positivity)
      _ = 1 / 32 := by field_simp [hL_pos.ne', hμ.ne', hγ'.ne', hα.ne']; ring
  linarith only [hp1, hp2]

private lemma wcsc_noise_bound {γ : ℝ≥0} {α τ νbar η₀ η₁ M ε : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hτ : 0 < τ) (hν : 0 < νbar) (hη₁ : 0 < η₁) (hη₀ : η₀ = τ * η₁) (hη₁_noise : M ≠ 0 →
      η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (384 * τ * M ^ 2) * ε ^ 2) :
    24 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; by_cases hM0 : M = 0
  · subst hM0; norm_num; positivity
  · have hdiv : min 1 ((γ : ℝ) ^ 2) / (γ : ℝ) ^ 2 = min 1 ((γ : ℝ)⁻¹ ^ 2) := by
      rcases le_total 1 ((γ : ℝ) ^ 2) with h1 | h1
      · rw [min_eq_left h1, min_eq_right ((inv_pow (γ : ℝ) 2).symm ▸ inv_le_one_of_one_le₀ h1),
          div_eq_mul_inv, inv_pow, one_mul]
      · rw [min_eq_right h1, min_eq_left ((inv_pow (γ : ℝ) 2).symm ▸ (one_le_inv₀
          (sq_pos_of_pos hγ')).2 h1), div_self (sq_pos_of_pos hγ').ne']
    rw [show 24 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) =
        (48 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α)) * η₁ by
      rw [hη₀, wcsc_beta_eq_mul_min hη₁.le]
      field_simp [hη₁.ne', hν.ne', (lt_min hα hτ).ne', hγ'.ne', hα.ne']; ring]
    refine (mul_le_mul_of_nonneg_left (hη₁_noise hM0) (by positivity)).trans_eq ?_
    rw [← hdiv]; field_simp [hν.ne', (lt_min hα hτ).ne', hγ'.ne', hα.ne', hτ.ne', hM0]; ring

private lemma wcsc_init_div_le {γ : ℝ≥0} {α τ νbar η₀ η₁ F₀ F_star P₀ P_bd ε : ℝ} {T : ℕ}
    (hγ : 0 < γ) (hα_pos : 0 < α) (hτ_pos : 0 < τ) (hν_pos : 0 < νbar) (hη₁_pos : 0 < η₁)
    (hη₀_eq : η₀ = τ * η₁) (hε : 0 < ε) (hT_pos : 1 ≤ T) (hP_le : P₀ ≤ P_bd)
    (hT_le : (16 * (F₀ - F_star + P_bd) /
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) * η₁⁻¹ ≤ (T : ℝ)) :
    (F₀ - F_star + P₀) / (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have h_beta : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 :=
    hη₀_eq ▸ wcsc_beta_eq_mul_min hη₁_pos.le
  rw [div_le_iff₀ (mul_pos (mul_pos hν_pos (by rw [h_beta]; positivity)) (Nat.cast_pos.2 hT_pos))]
  have hmul := mul_le_mul_of_nonneg_left hT_le
    (by positivity : 0 ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16)
  have hid : min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 * ((16 * (F₀ - F_star +
      P_bd) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) * η₁⁻¹) = F₀ - F_star + P_bd := by
    field_simp [(lt_min zero_lt_one (sq_pos_of_pos (inv_pos.2 hγ'))).ne',
      (lt_min hα_pos hτ_pos).ne', hν_pos.ne', hε.ne', hη₁_pos.ne']
  linarith only [hP_le, hmul, hid, show min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar *
    min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) = (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 *
    η₁ / 16) * (T : ℝ) by rw [h_beta]; ring]

private lemma wcsc_p0_x_bound {Hₓ Hᵧ Ξ Ω : Type*} [NormedAddCommGroup Hₓ]
    [InnerProductSpace ℝ Hₓ] [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Ξ} {ξ : ℕ → Ω → Ξ} (hξ_law : HasLaw (ξ 0) ν P)
    {Y : Set Hᵧ} {M : ℝ} (gX : Hₓ → Hᵧ → Ξ → Hₓ)
    (h_meas : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gX p.1.1 p.1.2 p.2))
    (h_int : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gX x y η‖ ^ 2) ν)
    (h_bd : ∀ x, ∀ y ∈ Y, ∫ η, ‖gX x y η‖ ^ 2 ∂ν ≤ M ^ 2) {γ : ℝ≥0} (hγ : 0 < γ)
    {η₁ ηCap : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ ηCap) (x₀ xPhi₀ xStar : Hₓ) {y₀ : Hᵧ}
    (hy₀ : y₀ ∈ Y) :
    (∫ ω, ‖(xPhi₀ - η₁ • (gX xPhi₀ y₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (xPhi₀ - x₀))) - xStar‖ ^ 2 ∂P) ≤
      2 * ‖xPhi₀ - xStar‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw hξ_law
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; let gfn : Ξ → ℝ := fun η ↦
    ‖(xPhi₀ - η₁ • (gX xPhi₀ y₀ η + (γ : ℝ)⁻¹ • (xPhi₀ - x₀))) - xStar‖ ^ 2
  have hgfn_meas : Measurable gfn := (((continuous_const.sub (continuous_const.smul
    (continuous_id.add continuous_const))).sub continuous_const).norm.pow 2).measurable.comp
      (h_meas.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id))
  let c₁ := 2 * ‖xPhi₀ - xStar‖ ^ 2; let c₃ := 4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2
  have hpt : ∀ η, gfn η ≤ (c₁ + 4 * η₁ ^ 2 * ‖gX xPhi₀ y₀ η‖ ^ 2) + c₃ := fun η ↦ by
    dsimp only [gfn, c₁, c₃]; rw [sub_right_comm xPhi₀ _ xStar]; nlinarith only
      [norm_sub_smul_add_smul_sq_le (xPhi₀ - xStar) (gX xPhi₀ y₀ η) (xPhi₀ - x₀) η₁ (γ : ℝ)⁻¹
        (inv_nonneg.2 hγ'.le)]
  have h1 : Integrable (fun _ : Ξ ↦ c₁) ν := integrable_const _
  have h2 : Integrable (fun η ↦ 4 * η₁ ^ 2 * ‖gX xPhi₀ y₀ η‖ ^ 2) ν :=
    (h_int xPhi₀ y₀ hy₀).const_mul _
  have h3 : Integrable (fun _ : Ξ ↦ c₃) ν := integrable_const _
  have h12 : Integrable (fun η ↦ c₁ + 4 * η₁ ^ 2 * ‖gX xPhi₀ y₀ η‖ ^ 2) ν := h1.add h2
  have h123 : Integrable (fun η ↦ (c₁ + 4 * η₁ ^ 2 * ‖gX xPhi₀ y₀ η‖ ^ 2) + c₃) ν := h12.add h3
  have hmono := integral_mono (h123.mono' hgfn_meas.aestronglyMeasurable (Eventually.of_forall
    fun η ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt η)) h123 hpt
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hmono
  rw [show (∫ ω, ‖(xPhi₀ - η₁ • (gX xPhi₀ y₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (xPhi₀ - x₀))) - xStar‖ ^ 2
        ∂P) = ∫ η, gfn η ∂ν from hξ_law.map_eq ▸
    (integral_map hξ_law.aemeasurable hgfn_meas.aestronglyMeasurable).symm]
  dsimp only [c₁, c₃] at hmono; nlinarith only [hmono, h_bd xPhi₀ y₀ hy₀, pow_le_pow_left₀
    hη₁_pos.le hη₁_le 2, (by positivity : 0 ≤ M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2)]

private lemma wcsc_schedule_props {γ : ℝ≥0} {δ_ϕ μ_ϕ L_ϕyx : ℝ} (hγ : 0 < γ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hμ_ϕ : 0 < μ_ϕ) :
    let α := wcscAlpha γ δ_ϕ μ_ϕ; let τ := wcscTau γ α μ_ϕ L_ϕyx; let νbar := smagNu γ α τ
    0 < α ∧ 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ ∧ α ≤ μ_ϕ ∧ 0 < τ ∧ τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4 ∧
      (0 < L_ϕyx → τ ≤ μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx)) ∧
      0 < νbar := by
  have hα := wcscAlpha_pos hγ hγϕ hμ_ϕ; obtain ⟨h1, h2⟩ := wcscAlpha_bounds μ_ϕ hγ hγϕ
  have hτ := wcscTau_pos (L_ϕyx := L_ϕyx) hγ hα hμ_ϕ
  obtain ⟨h3, h4⟩ := @wcscTau_bounds γ (wcscAlpha γ δ_ϕ μ_ϕ) μ_ϕ L_ϕyx
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  exact ⟨hα, h1, h2, hτ, h3, h4, by rw [smagNu_def]; exact lt_min zero_lt_one (by positivity)⟩

section WCSCConvergenceMain

variable {Hₓ Hᵧ Ω Ξ : Type*} [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
  [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ] [NormedAddCommGroup Hᵧ]
  [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ] [MeasurableSpace Hₓ]
  [BorelSpace Hₓ] [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ϕ : Hₓ → Hᵧ → ℝ} {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ L_ϕyx F_star M : ℝ}
  {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}

/-- Single-branch Lyapunov telescoping core for Algorithm 3. -/
theorem wcsc_telescoping_core
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    {α τ η₀ η₁ ε : ℝ} (hα_pos : 0 < α) (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_muPhi : α ≤ μ_ϕ)
    (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hτ_phi : 0 < L_ϕyx → τ ≤ μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx))
    (hη₁_pos : 0 < η₁) (hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (hη₀_eq : η₀ = τ * η₁) (hε : 0 < ε) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y)
    {T : ℕ} (hT : 1 ≤ T) (h_noise : 24 * η₀ * η₁ * M ^ 2 /
        (smagNu γ α τ * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8))
    (h_init : (TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x₀ - F_star +
          wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ) /
        (smagNu γ α τ * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8)) :
    let Φ := dmaxPhi ϕ Y; let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
              (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(γ : ℝ)⁻¹ • ((s t ω).x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
              (s t ω).x)‖ ^ 2 ∂P))) ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T, (‖(s (p.2.1 + 1) p.1).xPhi - TauCeti.proximalMap
              (fun z ↦ (Φ z : EReal)) γ (s p.2.1 p.1).x‖ ^ 2 +
            ‖(γ : ℝ)⁻¹ • ((s p.2.1 p.1).x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
              (s p.2.1 p.1).x)‖ ^ 2) ∂(P.prod (unifFinMeasure T))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsStationary (P.prod (unifFinMeasure T)) Φ ε (fun p ↦ (s p.2.1 p.1).x) := by
  dsimp only; set Φ := dmaxPhi ϕ Y; set pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  have : IsProbabilityMeasure (unifFinMeasure T) := isProbabilityMeasure_unifFinMeasure hT
  set Fγ := TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ; set c_ϕ := (γ : ℝ)⁻¹ - δ_ϕ
  set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀; set νbar := smagNu γ α τ
  set s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ; set β := min (η₁ * α / 2) (η₀ / 2)
  set wP := 2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α); have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hη₀_pos : 0 < η₀ := hη₀_eq ▸ mul_pos hτ_pos hη₁_pos; have hβ_pos : 0 < β := by positivity
  have hν_def : νbar = min 1 (2 * τ / ((γ : ℝ) ^ 2 * α)) := by dsimp only [νbar]; rw [smagNu_def]
  have hν_pos : 0 < νbar := hν_def ▸ lt_min zero_lt_one (by positivity)
  have hν_le_wP : νbar ≤ wP := (hν_def.trans_le (min_le_right _ _)).trans_eq (by
    dsimp only [wP]; rw [hη₀_eq]; field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne'])
  have hwP_pos : 0 < wP := hν_pos.trans_le hν_le_wP
  have hc_ϕ : 0 < c_ϕ := by linarith only [hα_pos, hα_phi]
  obtain ⟨hΦ_wc, hΦ_cont, hF_lip, hpF_cont, -⟩ := wcsc_regularity hAss hγ hγϕ y₀
  change TauCeti.HasLipschitzGrad ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ Fγ
    (fun x ↦ (γ : ℝ)⁻¹ • (x - pF x)) at hF_lip
  have hη₀_smooth : 2 * ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ * η₀ ≤ 1 := by
    rw [← wcscLFRepaired_def, hη₀_eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (wcsc_two_repaired_LF_tau_le hγ hAss.hδ_ϕ_nn hγϕ hα_pos.le
      hα_phi hτ_pos.le hτ_bd (by linarith only [wcscLFRepaired_pos hγ hγϕ]))
      hη₁_pos.le).trans ((mul_le_mul_of_nonneg_left hη₁_phi (by positivity)).trans_eq (by
      rw [div_mul_div_comm, div_eq_one_iff_eq (by positivity)]; ring))
  let ex : ℕ → ℝ := fun t ↦ ∫ ω, ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2 ∂P
  let ey : ℕ → ℝ := fun t ↦ ∫ ω, ‖(s (t + 1) ω).y - yStar (pF (s t ω).x)‖ ^ 2 ∂P
  let eg : ℕ → ℝ := fun t ↦ ∫ ω, ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2 ∂P
  let egrad : ℕ → ℝ := fun t ↦ ∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P
  let A := fun t ↦ ex t + ey t; let Ppot := fun t ↦ wP * A t
  let V := fun t ↦ (∫ ω, Fγ (s t ω).x ∂P) + Ppot t
  let cG := 2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ϕ ^ 3) +
    L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c_ϕ ^ 2)
  have hPpot_nn : ∀ t, 0 ≤ Ppot t := fun t ↦ mul_nonneg hwP_pos.le (add_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hG_coeff : wP * cG ≤ η₀ / 4 := by
    rw [show wP * cG = η₀ * (4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c_ϕ ^ 3) + 2 * L_ϕyx ^ 2 * τ ^ 2 /
        (μ_ϕ ^ 3 * (γ : ℝ) ^ 4 * α * c_ϕ ^ 2)) by
      dsimp only [wP, cG]; rw [hη₀_eq]
      field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne', hc_ϕ.ne', hAss.hμ_ϕ_pos.ne']; ring]
    exact (mul_le_mul_of_nonneg_left (wcsc_g_coeff_le hγ' hα_pos hc_ϕ hAss.hμ_ϕ_pos
      hAss.hL_ϕyx_nn hα_phi hτ_pos hτ_bd hτ_phi) hη₀_pos.le).trans (by linarith only [hη₀_pos])
  have h_step : ∀ t : ℕ, β * (Ppot t + eg t) ≤
      (V t - V (t + 1)) + 24 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α) := fun t ↦ by
    have ht := integrable_wcsc_step_terms hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀ t
    have hs1 := integrable_wcscIter_sq hAss η₀ η₁ x₀ xPhi₀ hy₀ (t + 1)
    have hFt := integrable_moreauEnvelope_wcscIter hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀ t
    have hFs := integrable_moreauEnvelope_wcscIter hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀ (t + 1)
    have h1 : Integrable (fun ω ↦ Fγ (s t ω).x + (η₀ / (γ : ℝ) ^ 2) *
        ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2) P := hFt.add (ht.1.const_mul _)
    have h2 : Integrable (fun ω ↦ (Fγ (s t ω).x + (η₀ / (γ : ℝ) ^ 2) * ‖(s (t + 1) ω).xPhi -
        pF (s t ω).x‖ ^ 2) - (η₀ / 2) * ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2) P :=
      h1.sub (ht.2.const_mul _)
    have h3 : Integrable (fun ω ↦ ((Fγ (s t ω).x + (η₀ / (γ : ℝ) ^ 2) * ‖(s (t + 1) ω).xPhi -
        pF (s t ω).x‖ ^ 2) - (η₀ / 2) * ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2) -
        (η₀ / 4) * ‖(s (t + 1) ω).grad‖ ^ 2) P := h2.sub (hs1.2.2.1.const_mul _)
    have hE := integral_mono hFs h3 fun ω ↦ by
      have hlem4 := inexact_descent_half_smooth_le hF_lip hη₀_pos.le hη₀_smooth (s t ω).x
        (s (t + 1) ω).grad
      rw [show (s t ω).x - η₀ • (s (t + 1) ω).grad = (s (t + 1) ω).x from rfl,
        show (γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x) - (s (t + 1) ω).grad = (γ : ℝ)⁻¹ •
          ((s (t + 1) ω).xPhi - pF (s t ω).x) by
          rw [show (s (t + 1) ω).grad = (γ : ℝ)⁻¹ • ((s t ω).x - (s (t + 1) ω).xPhi) from rfl,
            ← smul_sub, sub_sub_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le), mul_pow, ← mul_assoc] at hlem4
      have hh : η₀ / 2 * (γ : ℝ)⁻¹ ^ 2 ≤ η₀ / (γ : ℝ) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (half_le_self hη₀_pos.le) (sq_nonneg _)
      linarith only [hlem4, mul_le_mul_of_nonneg_right hh
        (sq_nonneg ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖)]
    rw [integral_sub h2 (hs1.2.2.1.const_mul _), integral_sub h1 (ht.2.const_mul _),
      integral_add hFt (ht.1.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul] at hE
    have hy_nn : 0 ≤ ey t := integral_nonneg fun _ ↦ sq_nonneg _
    have hA_le : A (t + 1) ≤ (1 - α * η₁) * A t + cG * egrad t + 12 * M ^ 2 * η₁ ^ 2 := by
      dsimp only [A, ex, ey, egrad, cG, Φ, pF, yStar, s] at *
      linarith only [lem2_wcsc_proximal_error_succ hAss hγ hγϕ (η₀ := η₀) hη₁_pos hη₁_phi
        x₀ xPhi₀ hy₀ t, mul_le_mul_of_nonneg_right
        (show 1 - η₁ * c_ϕ / 2 ≤ 1 - α * η₁ by nlinarith only [hα_phi, hη₁_pos.le])
        (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ex t), mul_le_mul_of_nonneg_right
        (show 1 - η₁ * μ_ϕ ≤ 1 - α * η₁ by nlinarith only [hα_muPhi, hη₁_pos.le]) hy_nn]
    have hP_succ := mul_le_mul_of_nonneg_left hA_le hwP_pos.le
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc] at hP_succ
    have h_err_A : (η₀ / (γ : ℝ) ^ 2) * ex t ≤ wP * (η₁ * α / 2) * A t :=
      (show wP * (η₁ * α / 2) = η₀ / (γ : ℝ) ^ 2 by
        dsimp only [wP]; field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']).symm ▸
      mul_le_mul_of_nonneg_left (by dsimp only [A]; linarith only [hy_nn]) (by positivity)
    dsimp only [V, Ppot, Fγ, Φ, pF, s, ex, eg, egrad] at *
    linarith only [hE, hP_succ, h_err_A, mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right
      (η₁ * α / 2) (η₀ / 2))) (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ eg t),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hG_coeff) (integral_nonneg fun _ ↦
        sq_nonneg _ : 0 ≤ egrad t), mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left
        (η₁ * α / 2) (η₀ / 2))) (hPpot_nn t), show wP * (1 - α * η₁) * A t + wP * (η₁ * α / 2) *
        A t = (1 - η₁ * α / 2) * (wP * A t) by ring, show wP * (12 * M ^ 2 * η₁ ^ 2) =
        24 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α) by
        dsimp only [wP]; field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']; ring]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have h_avg_P : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (Ppot t + eg t) ≤
      (Fγ x₀ - F_star + wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ) / (β * (T : ℝ)) +
        24 * η₀ * η₁ * M ^ 2 / (β * (γ : ℝ) ^ 2 * α) := by
    have h_sum := (Finset.sum_le_sum fun t _ ↦ h_step t).trans_eq (by rw [Finset.sum_add_distrib,
      Finset.sum_range_sub' V T, Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hV0 : V 0 = Fγ x₀ + wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ := by
      dsimp only [V]; rw [show ∫ ω, Fγ (s 0 ω).x ∂P = Fγ x₀ by simp only [s, smagWCSCIter_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul], wcscP0_def]
    have hVT : F_star ≤ V T := le_add_of_le_of_nonneg (by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using integral_mono
        (integrable_const F_star) (integrable_moreauEnvelope_wcscIter hAss hγ hγϕ η₀ η₁ x₀
          xPhi₀ hy₀ T) fun ω ↦ hAss.hF_lb (s T ω).x) (hPpot_nn T)
    refine le_of_mul_le_mul_left ?_ (mul_pos hβ_pos hT_pos)
    rw [← mul_assoc, mul_assoc β, mul_inv_cancel₀ hT_pos.ne', mul_one, Finset.mul_sum,
      show β * (T : ℝ) * ((Fγ x₀ - F_star + wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ) /
          (β * (T : ℝ)) + 24 * η₀ * η₁ * M ^ 2 / (β * (γ : ℝ) ^ 2 * α)) = (Fγ x₀ - F_star +
          wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ) + (T : ℝ) * (24 * η₀ * η₁ * M ^ 2 /
          ((γ : ℝ) ^ 2 * α)) by field_simp [hT_pos.ne', hβ_pos.ne', hγ'.ne', hα_pos.ne']]
    linarith only [hV0, hVT, h_sum]
  have h_avg_bound : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (ex t + eg t) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) := by
    have hns : νbar * ∑ t ∈ Finset.range T, (ex t + eg t) ≤
        ∑ t ∈ Finset.range T, (Ppot t + eg t) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (hν_def ▸ min_le_left _ _)
        (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ eg t)
      rw [one_mul] at h1; dsimp only [Ppot, A]; rw [mul_add, mul_add]; linarith only [h1,
        mul_le_mul_of_nonneg_right hν_le_wP (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ex t),
        mul_nonneg hwP_pos.le (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ ey t)]
    have hdiv := div_le_div_of_nonneg_right ((mul_left_comm (T : ℝ)⁻¹ νbar _ ▸
      mul_le_mul_of_nonneg_left hns (inv_nonneg.2 hT_pos.le)).trans h_avg_P) hν_pos.le
    rw [mul_comm νbar _, mul_div_cancel_right₀ _ hν_pos.ne', add_div, div_div, div_div,
      show β * (T : ℝ) * νbar = νbar * β * (T : ℝ) by ring, show β * (γ : ℝ) ^ 2 * α * νbar =
        νbar * β * (γ : ℝ) ^ 2 * α by ring] at hdiv
    dsimp only [Fγ, Φ, νbar, β] at hdiv; linarith only [hdiv, h_init, h_noise]
  let fPhi : ℕ → Ω → ℝ := fun t ω ↦ ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2
  let fGrad : ℕ → Ω → ℝ := fun t ω ↦ ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2
  let hs := integrable_wcscIter_sq hAss η₀ η₁ x₀ xPhi₀ hy₀
  let ht := integrable_wcsc_step_terms hAss hγ hγϕ η₀ η₁ x₀ xPhi₀ hy₀
  have hfPhi_m : ∀ k : Fin T, AEMeasurable (fPhi k.1) P := fun k ↦ (continuous_norm.pow
    2).measurable.comp_aemeasurable ((hs (k.1 + 1)).2.2.2.2.1.sub
    (hpF_cont.measurable.comp_aemeasurable (hs k.1).2.2.2.1))
  have hfGrad_m : ∀ k : Fin T, AEMeasurable (fGrad k.1) P := fun k ↦ ((continuous_norm.pow 2).comp
    (continuous_const.smul (continuous_id.sub hpF_cont))).measurable.comp_aemeasurable
    (hs k.1).2.2.2.1
  have hpPhi := integrable_prod_unifFinMeasure hfPhi_m fun k ↦ (ht k.1).1
  have hpGrad := integrable_prod_unifFinMeasure hfGrad_m fun k ↦ (ht k.1).2
  have hprod_bound : (∫ p : Ω × Fin T, (fPhi p.2.1 p.1 + fGrad p.2.1 p.1)
        ∂(P.prod (unifFinMeasure T))) ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) := by
    rw [integral_add hpPhi hpGrad, integral_prod_unifFinMeasure hfPhi_m fun k ↦ (ht k.1).1,
      integral_prod_unifFinMeasure hfGrad_m fun k ↦ (ht k.1).2, smul_eq_mul, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, fPhi t ω ∂P) T, Fin.sum_univ_eq_sum_range
      (fun t ↦ ∫ ω, fGrad t ω ∂P) T, ← mul_add, ← Finset.sum_add_distrib]; exact h_avg_bound
  have hgrad_bd : (∫ p : Ω × Fin T, fGrad p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) := by
    linarith only [(integral_add hpPhi hpGrad).symm.trans_le hprod_bound, (integral_nonneg
      fun _ ↦ sq_nonneg _ : 0 ≤ ∫ p : Ω × Fin T, fPhi p.2.1 p.1 ∂(P.prod (unifFinMeasure T)))]
  exact ⟨h_avg_bound, hprod_bound, isNearlyEpsStationary_of_moreau_bound (P.prod
    (unifFinMeasure T)) hΦ_wc hΦ_cont hγ hγϕ hε (aemeasurable_prod_fin (f := fun (k : Fin T) ω ↦
      (s k.1 ω).x) fun k ↦ (hs k.1).2.2.2.1) hpGrad hgrad_bd⟩

/-- **Corollary 2 (detailed quantitative version)** (`\label{cor:2_full}`, `SLDC_arxiv_v3.tex`
L1275--1295) with sharp smoothness constant `wcscLFRepaired γ δ_ϕ`. -/
theorem cor2_full
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) {T : ℕ} (hT_pos : 1 ≤ T)
    (hT : let α := wcscAlpha γ δ_ϕ μ_ϕ; let τ := wcscTau γ α μ_ϕ L_ϕyx
      let νbar := smagNu γ α τ; let L_F := wcscLFRepaired γ δ_ϕ
      let η₁ := wcscEta1 γ δ_ϕ α τ νbar L_F M ε; let η₀ := τ * η₁
      let P₀ := wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ
      let F₀ := TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x₀
      wcscT γ δ_ϕ α τ νbar L_F F₀ F_star P₀ M ε ≤ (T : ℝ)) :
    let α := wcscAlpha γ δ_ϕ μ_ϕ; let τ := wcscTau γ α μ_ϕ L_ϕyx
    let νbar := smagNu γ α τ; let L_F := wcscLFRepaired γ δ_ϕ
    let η₁ := wcscEta1 γ δ_ϕ α τ νbar L_F M ε; let η₀ := τ * η₁
    let Φ := dmaxPhi ϕ Y; let pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
    let μbar := P.prod (unifFinMeasure T); ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T, (‖(s (p.2.1 + 1) p.1).xPhi - pF (s p.2.1 p.1).x‖ ^ 2 +
          ‖(γ : ℝ)⁻¹ • ((s p.2.1 p.1).x - pF (s p.2.1 p.1).x)‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsStationary μbar Φ ε (fun p ↦ (s p.2.1 p.1).x) := by
  dsimp only at hT ⊢; set α := wcscAlpha γ δ_ϕ μ_ϕ; set τ := wcscTau γ α μ_ϕ L_ϕyx
  set νbar := smagNu γ α τ; set L_F := wcscLFRepaired γ δ_ϕ
  set η₁ := wcscEta1 γ δ_ϕ α τ νbar L_F M ε; set η₀ := τ * η₁
  set P₀ := wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ
  set F₀ := TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x₀
  obtain ⟨hα_pos, hα_phi, hα_muPhi, hτ_pos, hτ_bd, hτ_phi, hν_pos⟩ :=
    wcsc_schedule_props (L_ϕyx := L_ϕyx) hγ hγϕ hAss.hμ_ϕ_pos
  have hLF_pos := wcscLFRepaired_pos hγ hγϕ
  have hη₁_eq := wcscEta1_eq_of_le_two_repaired (M := M) (ε := ε) (ν := νbar) hγ hAss.hδ_ϕ_nn
    hγϕ hα_pos.le hα_phi hτ_pos hτ_bd hLF_pos (by linarith only [hLF_pos])
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; have hc := wcsc_inv_gamma_sub_pos hγ hγϕ
  have hη₁_pos : 0 < η₁ := by
    change 0 < wcscEta1 γ δ_ϕ α τ νbar L_F M ε; rw [hη₁_eq]; dsimp only
    refine lt_min (by positivity) ?_; split_ifs with hM0
    exacts [by positivity, by have := sq_pos_iff.2 hM0; positivity]
  have hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 :=
    show wcscEta1 γ δ_ϕ α τ νbar L_F M ε ≤ _ from hη₁_eq ▸ min_le_left _ _
  have hT_rw : (16 * (F₀ - F_star + P₀) /
      (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) * η₁⁻¹ ≤ (T : ℝ) := by
    have ha_inv : ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)⁻¹ =
        2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)) := by field_simp [hγ'.ne', hc.ne']
    have h_inv : η₁⁻¹ = max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))) (if M = 0 then 0
        else 384 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α * ε ^ 2)) := by
      change (wcscEta1 γ δ_ϕ α τ νbar L_F M ε)⁻¹ = _; rw [hη₁_eq]; dsimp only
      by_cases hM0 : M = 0
      · simp only [hM0, ↓reduceIte, min_self, ha_inv]; exact (max_eq_left (by positivity)).symm
      · have hM2 := sq_pos_iff.2 hM0; simp only [hM0, ↓reduceIte]
        rw [AntitoneOn.map_min (fun _ hx _ _ hxy ↦ inv_anti₀ hx hxy) (Set.mem_Ioi.2
          (by positivity)) (Set.mem_Ioi.2 (by positivity)), ha_inv]; congr 1
        dsimp only [α, τ, νbar]; field_simp [hγ'.ne', (lt_min hα_pos hτ_pos).ne', hν_pos.ne',
          hα_pos.ne', hτ_pos.ne', hM0, hε.ne']
    rw [h_inv]; exact (wcscT_eq_of_le_two_repaired hγ hAss.hδ_ϕ_nn hγϕ hα_pos.le hα_phi hτ_pos
      hτ_bd hLF_pos (by linarith only [hLF_pos])).symm.trans_le hT
  exact wcsc_telescoping_core hAss hγ hγϕ hα_pos hα_phi hα_muPhi hτ_pos hτ_bd hτ_phi hη₁_pos
    hη₁_phi rfl hε x₀ xPhi₀ hy₀ hT_pos (wcsc_noise_bound hγ hα_pos hτ_pos hν_pos hη₁_pos rfl
      fun hM0 ↦ show wcscEta1 γ δ_ϕ α τ νbar L_F M ε ≤ _ from by
        rw [hη₁_eq]; dsimp only; simp only [hM0, ↓reduceIte]; exact min_le_right _ _)
    (wcsc_init_div_le hγ hα_pos hτ_pos hν_pos hη₁_pos rfl hε hT_pos le_rfl hT_rw)

/-- Literal-`L_F` invariance for detailed Corollary 2 with `smagLFPaper γ δ_ϕ 0 = 2 / γ`. -/
theorem cor2_full_paperLF
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) {T : ℕ} (hT_pos : 1 ≤ T)
    (hT : let α := wcscAlpha γ δ_ϕ μ_ϕ; let τ := wcscTau γ α μ_ϕ L_ϕyx
      let νbar := smagNu γ α τ; let L_F := smagLFPaper γ δ_ϕ 0
      let η₁ := wcscEta1 γ δ_ϕ α τ νbar L_F M ε; let η₀ := τ * η₁
      let P₀ := wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ
      let F₀ := TauCeti.moreauEnvelope (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x₀
      wcscT γ δ_ϕ α τ νbar L_F F₀ F_star P₀ M ε ≤ (T : ℝ)) :
    let α := wcscAlpha γ δ_ϕ μ_ϕ; let τ := wcscTau γ α μ_ϕ L_ϕyx
    let νbar := smagNu γ α τ; let L_F := smagLFPaper γ δ_ϕ 0
    let η₁ := wcscEta1 γ δ_ϕ α τ νbar L_F M ε; let η₀ := τ * η₁
    let Φ := dmaxPhi ϕ Y; let pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
    let μbar := P.prod (unifFinMeasure T); ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pF (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(γ : ℝ)⁻¹ • ((s t ω).x - pF (s t ω).x)‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T, (‖(s (p.2.1 + 1) p.1).xPhi - pF (s p.2.1 p.1).x‖ ^ 2 +
          ‖(γ : ℝ)⁻¹ • ((s p.2.1 p.1).x - pF (s p.2.1 p.1).x)‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsStationary μbar Φ ε (fun p ↦ (s p.2.1 p.1).x) := by
  dsimp only at hT ⊢; set α := wcscAlpha γ δ_ϕ μ_ϕ; set τ := wcscTau γ α μ_ϕ L_ϕyx
  obtain ⟨hα_pos, hα_phi, -, hτ_pos, hτ_bd, -, -⟩ :=
    wcsc_schedule_props (L_ϕyx := L_ϕyx) hγ hγϕ hAss.hμ_ϕ_pos
  have hLF_rep := wcscLFRepaired_pos hγ hγϕ
  obtain ⟨hLF_pap, hLF_le⟩ := smagLFPaper_zero_pos_and_le hγ hAss.hδ_ϕ_nn hγϕ
  rw [wcscEta1_eq_of_le_two_repaired hγ hAss.hδ_ϕ_nn hγϕ hα_pos.le hα_phi hτ_pos hτ_bd hLF_pap
    hLF_le, ← wcscEta1_eq_of_le_two_repaired hγ hAss.hδ_ϕ_nn hγϕ hα_pos.le hα_phi hτ_pos hτ_bd
    hLF_rep (by linarith only [hLF_rep])] at hT ⊢
  rw [wcscT_eq_of_le_two_repaired hγ hAss.hδ_ϕ_nn hγϕ hα_pos.le hα_phi hτ_pos hτ_bd hLF_pap
    hLF_le, ← wcscT_eq_of_le_two_repaired hγ hAss.hδ_ϕ_nn hγϕ hα_pos.le hα_phi hτ_pos hτ_bd
    hLF_rep (by linarith only [hLF_rep])] at hT
  exact cor2_full hAss hγ hγϕ hε x₀ xPhi₀ hy₀ hT_pos hT

/-- **Corollary 2 (asymptotic `O(ε⁻⁴)` complexity)** (`\label{cor:2}`, `SLDC_arxiv_v3.tex`
L649--651): with `η₁ = C_η ε²` and `η₀ = τ η₁` (`0 < ε ≤ 1`), after `T ≥ C_T ε⁻⁴` iterations,
the averaged iterate `x_{\bar t}` of Algorithm 3 is a nearly `ε`-stationary point of
`min_x max_{y ∈ Y} ϕ(x, y)`. -/
theorem cor2
    (hAss : WCSCAssumptions ϕ Y γ δ_ϕ μ_ϕ L_ϕyx F_star M gradPhiY gPhiX gPhiY P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (x₀ xPhi₀ : Hₓ) {y₀ : Hᵧ} (hy₀ : y₀ ∈ Y) :
    ∃ τ C_η C_T : ℝ, 0 < τ ∧ 0 < C_η ∧ 1 ≤ C_T ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let η₁ := C_η * ε ^ 2; let η₀ := τ * η₁; ∀ T : ℕ, C_T * ε ^ (-4 : ℤ) ≤ (T : ℝ) →
        let s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
        let Φ := dmaxPhi ϕ Y; let pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
        let μbar := P.prod (unifFinMeasure T); 1 ≤ T ∧
          (∫ p : Ω × Fin T, (‖(s (p.2.1 + 1) p.1).xPhi - pF (s p.2.1 p.1).x‖ ^ 2 +
              ‖(γ : ℝ)⁻¹ • ((s p.2.1 p.1).x - pF (s p.2.1 p.1).x)‖ ^ 2) ∂μbar) ≤
            min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
          IsNearlyEpsStationary μbar Φ ε (fun p ↦ (s p.2.1 p.1).x) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; have hc_ϕ := wcsc_inv_gamma_sub_pos hγ hγϕ
  set α := wcscAlpha γ δ_ϕ μ_ϕ; set τ := wcscTau γ α μ_ϕ L_ϕyx; set νbar := smagNu γ α τ
  obtain ⟨hα_pos, hα_phi, hα_muPhi, hτ_pos, hτ_bd, hτ_phi, hν_pos⟩ :=
    wcsc_schedule_props (L_ϕyx := L_ϕyx) hγ hγϕ hAss.hμ_ϕ_pos
  set ηCap := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2; have hηCap_pos : 0 < ηCap := by positivity
  set C_η := if M = 0 then ηCap
    else min ηCap (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (384 * τ * M ^ 2))
  have hC_η_pos : 0 < C_η := by
    dsimp only [C_η]; split_ifs with hM0
    exacts [hηCap_pos, lt_min hηCap_pos (by have := sq_pos_iff.2 hM0; positivity)]
  have hC_η_le : C_η ≤ ηCap := by dsimp only [C_η]; split_ifs; exacts [le_rfl, min_le_left _ _]
  set Φ := dmaxPhi ϕ Y; set pF := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  obtain ⟨R_Y, hR_Y⟩ := hAss.hY_comp.isBounded.subset_closedBall (0 : Hᵧ)
  set diamY2 := 4 * (max R_Y 0) ^ 2; set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  set F₀ := TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x₀
  set P0_max := (2 * τ / ((γ : ℝ) ^ 2 * α)) * ((2 * ‖xPhi₀ - pF x₀‖ ^ 2 +
    4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2)) + diamY2)
  set C_T := max 1 (16 * (F₀ - F_star + P0_max) /
    (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η))
  refine ⟨τ, C_η, C_T, hτ_pos, hC_η_pos, le_max_left _ _, fun ε hε hε1 T hT_bd ↦ ?_⟩
  have hε_neg4 : 1 ≤ ε ^ (-4 : ℤ) := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hε 4)).2 (pow_le_one₀ hε.le hε1)
  have hT_pos : 1 ≤ T := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hε_neg4).trans hT_bd
  set η₁ := C_η * ε ^ 2; set η₀ := τ * η₁
  have hη₁_pos : 0 < η₁ := mul_pos hC_η_pos (sq_pos_of_pos hε)
  have hη₁_le_cap : η₁ ≤ ηCap := (mul_le_mul_of_nonneg_right hC_η_le (sq_nonneg ε)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) hηCap_pos.le).trans_eq (mul_one _))
  have h_noise := wcsc_noise_bound (M := M) hγ hα_pos hτ_pos hν_pos hη₁_pos rfl fun hM0 ↦
    mul_le_mul_of_nonneg_right (by
      dsimp only [C_η]; simp only [hM0, ↓reduceIte]; exact min_le_right _ _) (sq_nonneg ε)
  set s := smagWCSCIter Y γ η₀ η₁ x₀ xPhi₀ y₀ gPhiX gPhiY ξ
  have hP0_le_max : wcscP0 ϕ Y γ η₀ η₁ α x₀ xPhi₀ y₀ gPhiX gPhiY P ξ ≤ P0_max := by
    have hs1 := integrable_wcscIter_sq hAss η₀ η₁ x₀ xPhi₀ hy₀ 1
    have hpt : ∀ ω, ‖(s 1 ω).y - yStar (pF (s 0 ω).x)‖ ^ 2 ≤ diamY2 := fun ω ↦ by
      have h1 : ‖(s 1 ω).y‖ ≤ max R_Y 0 := (dist_zero_right (_ : Hᵧ) ▸ Metric.mem_closedBall.1
        (hR_Y (wcscIter_y_mem hAss.hY_ne hAss.hY_comp.isClosed hAss.hY_conv γ η₀ η₁ x₀ xPhi₀ hy₀
          gPhiX gPhiY ξ 1 ω))).trans (le_max_left R_Y 0)
      have h2 : ‖yStar (pF (s 0 ω).x)‖ ≤ max R_Y 0 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using (hR_Y (uniqueArgmax_mem
          (existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hAss.hY_ne hAss.hY_comp.isClosed
            hAss.hμ_ϕ_pos hAss.hϕ_sc hAss.hϕ_derivY (pF (s 0 ω).x)))).trans (le_max_left R_Y 0)
      have hnorm : ‖(s 1 ω).y - yStar (pF (s 0 ω).x)‖ ≤ 2 * max R_Y 0 :=
        (norm_sub_le _ _).trans (by linarith only [h1, h2])
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by dsimp only [diamY2]; ring)
    have hy1_bd : (∫ ω, ‖(s 1 ω).y - yStar (pF (s 0 ω).x)‖ ^ 2 ∂P) ≤ diamY2 := by
      have hy_int : Integrable (fun ω ↦ ‖(s 1 ω).y - yStar (pF (s 0 ω).x)‖ ^ 2) P :=
        (integrable_const diamY2).mono' ((hs1.2.2.2.2.2.1.sub (aemeasurable_const (b := yStar
          (pF x₀)))).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono hy_int (integrable_const diamY2) hpt
    have hx1_bd : (∫ ω, ‖(s 1 ω).xPhi - pF (s 0 ω).x‖ ^ 2 ∂P) ≤ 2 * ‖xPhi₀ - pF x₀‖ ^ 2 +
        4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2) := by
      simpa only [s, smagWCSCIter_succ, smagWCSCIter_zero, smagWCSCStep_xPhi] using
        wcsc_p0_x_bound (hAss.hξ_law 0) gPhiX hAss.h_meas_gPhiX hAss.h_int_gPhiX hAss.h_bd_gPhiX
          hγ hη₁_pos hη₁_le_cap x₀ xPhi₀ (pF x₀) hy₀
    rw [wcscP0_def, show 2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α) = 2 * τ / ((γ : ℝ) ^ 2 * α) by
      dsimp only [η₀]; field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']]
    dsimp only [P0_max, Φ, pF, yStar, s] at hx1_bd hy1_bd ⊢
    exact mul_le_mul_of_nonneg_left (by linarith only [hx1_bd, hy1_bd]) (by positivity)
  have hT_rw : (16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) *
      η₁⁻¹ ≤ (T : ℝ) := by
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (by positivity : 0 ≤ ε ^ (-4 : ℤ))).trans hT_bd)
    dsimp only [η₁]; rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hc_nz : min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar ≠ 0 := by positivity
    field_simp [hC_η_pos.ne', hε.ne', hc_nz]
  exact ⟨hT_pos, (wcsc_telescoping_core hAss hγ hγϕ hα_pos hα_phi hα_muPhi hτ_pos hτ_bd hτ_phi
    hη₁_pos hη₁_le_cap rfl hε x₀ xPhi₀ hy₀ hT_pos h_noise (wcsc_init_div_le hγ hα_pos hτ_pos
    hν_pos hη₁_pos rfl hε hT_pos hP0_le_max hT_rw)).2⟩

end WCSCConvergenceMain
end WCSCTelescopingAndCorollary2
end Papers.arxiv_2405_18577
end
