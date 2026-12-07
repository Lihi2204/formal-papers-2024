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

public import Papers.arxiv_2405_18577.ProximalError

import Mathlib.MeasureTheory.Integral.Prod

/-!
# SMAG Telescoping Core, Parameter Bounds, and Product-Measure Expectations

Core convergence infrastructure for Algorithm 1 in Hu--Qi--Lu--Yang
(`arXiv:2405.18577v4`, `SLDC_arxiv_v3.tex`):

1. **Product-measure expectations and `L^2` helpers**:
   `isFiniteMeasure_unifFinMeasure`, `aemeasurable_prod_fin`, `integrable_prod_unifFinMeasure`,
   `integral_prod_unifFinMeasure`, `integrable_sq_comp_of_lipschitz`,
   `integrable_sq_of_mem_isCompact`, and `integrable_sub_sq_of_integrable_sq`.
2. **SMAG step-size schedules and smoothness invariance**:
   `smagAlpha`, `smagTau`, `smagNu`, `smagLFRepaired`, `smagLFPaper`, `smagEta1`, `smagP0`,
   `smagT`, together with their positivity, `L_F`-branch inactivity (`smagEta1_eq_of_le_repaired`,
   `smagT_eq_of_le_repaired`), and noise/initialization complexity lemmas.
3. **Gradient-error inequality and Lyapunov telescoping core**:
   `hasGradientAt_moreauApprox`, `ineq_grad_error`, and
   `dmax_telescoping_core`.

## Main declarations

- `isFiniteMeasure_unifFinMeasure`, `aemeasurable_prod_fin`, `integrable_prod_unifFinMeasure`,
  `integral_prod_unifFinMeasure`
- `integrable_sq_comp_of_lipschitz`, `integrable_sq_of_mem_isCompact`,
  `integrable_sub_sq_of_integrable_sq`
- `smagAlpha`, `smagTau`, `smagNu`, `smagLFRepaired`, `smagLFPaper`, `smagEta1`, `smagP0`, `smagT`
- `hasGradientAt_moreauApprox`, `ineq_grad_error`, `dmax_telescoping_core`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Inequality `\label{ineq:grad_error}` (L556--560, L1042--1047): `ineq_grad_error`.
- Theorem 1 step-size selection and telescoping analysis (`\label{thm:1_full}`, L997--1199):
  `dmax_telescoping_core` and parameter definitions.

## Formalization Notes

See `ErrataCounterexamples.lean` for the refutation of the literal `min δ_ψ δ_ϕ` formula in
`\label{prop:1}`; `smagEta1_eq_of_le_repaired` and `smagT_eq_of_le_repaired` establish why both
`smagLFPaper` and `smagLFRepaired` leave the step size `η₁` and threshold `T` invariant.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Product Measure Over `unifFinMeasure T` and `L^2` Integrability Helpers -/

section ProdUnifHelpers

/-- Every `unifFinMeasure T` is a finite measure. -/
theorem isFiniteMeasure_unifFinMeasure (T : ℕ) : IsFiniteMeasure (unifFinMeasure T) := by
  by_cases hT : T = 0
  · subst hT
    constructor
    rw [unifFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  · have : IsProbabilityMeasure (unifFinMeasure T) :=
      isProbabilityMeasure_unifFinMeasure (Nat.pos_of_ne_zero hT)
    infer_instance

/-- A.e. measurability of a finite-indexed family `(p : Ω × β) ↦ f p.2 p.1` on `P.prod μ`. -/
theorem aemeasurable_prod_fin {Ω β α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure β} {f : β → Ω → α}
    (hf : ∀ k : β, AEMeasurable (f k) P) :
    AEMeasurable (fun p : Ω × β ↦ f p.2 p.1) (P.prod μ) := by
  let g : β → Ω → α := fun k ↦ (hf k).mk (f k)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (hf k).measurable_mk
  have hg_ae : ∀ k, f k =ᵐ[P] g k := fun k ↦ (hf k).ae_eq_mk
  have hmeas : Measurable (fun p : Ω × β ↦ g p.2 p.1) := by
    refine measurable_iff_comap_le.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have heq : (fun p : Ω × β ↦ g p.2 p.1) ⁻¹' t =
        ⋃ k : β, (Prod.fst ⁻¹' (g k ⁻¹' t)) ∩ (Prod.snd ⁻¹' ({k} : Set β)) := by
      ext ⟨ω, k⟩
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (measurable_fst ((hg_meas k) ht)).inter (measurable_snd (measurableSet_singleton k))
  refine ⟨fun p ↦ g p.2 p.1, hmeas, ?_⟩
  rw [EventuallyEq, ae_iff]
  have hnull_ω : P (⋃ k : β, {ω | f k ω ≠ g k ω}) = 0 :=
    measure_iUnion_null fun k ↦ ae_iff.1 (hg_ae k)
  have hsub : {p : Ω × β | ¬ f p.2 p.1 = g p.2 p.1} ⊆
      (⋃ k : β, {ω | f k ω ≠ g k ω}) ×ˢ Set.univ := fun p hp ↦
    ⟨mem_iUnion.2 ⟨p.2, hp⟩, mem_univ _⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod, hnull_ω, zero_mul]

/-- Integrability on `P.prod (unifFinMeasure T)` from slicewise `AEMeasurable` and `Integrable`.
-/
theorem integrable_prod_unifFinMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℕ} {f : Fin T → Ω → E}
    (hf_meas : ∀ k : Fin T, AEMeasurable (f k) P)
    (hf_int : ∀ k : Fin T, Integrable (f k) P) :
    Integrable (fun p : Ω × Fin T ↦ f p.2 p.1) (P.prod (unifFinMeasure T)) := by
  have : IsFiniteMeasure (unifFinMeasure T) := isFiniteMeasure_unifFinMeasure T
  have h_ae : AEStronglyMeasurable (fun p : Ω × Fin T ↦ f p.2 p.1) (P.prod (unifFinMeasure T)) :=
    (aemeasurable_prod_fin hf_meas).aestronglyMeasurable
  rw [integrable_prod_iff h_ae]
  refine ⟨Eventually.of_forall fun ω ↦ .of_finite, ?_⟩
  have h_eq : (fun ω ↦ ∫ k, ‖f k ω‖ ∂(unifFinMeasure T)) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ k : Fin T, ‖f k ω‖ := by
    ext ω
    rw [integral_unifFinMeasure, smul_eq_mul]
  rw [h_eq]
  exact (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hf_int k).norm).const_mul _

/-- Product-measure expectation over `P.prod (unifFinMeasure T)` equals the empirical average. -/
theorem integral_prod_unifFinMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {T : ℕ} {f : Fin T → Ω → E}
    (hf_meas : ∀ k : Fin T, AEMeasurable (f k) P)
    (hf_int : ∀ k : Fin T, Integrable (f k) P) :
    ∫ p : Ω × Fin T, f p.2 p.1 ∂(P.prod (unifFinMeasure T)) =
      (T : ℝ)⁻¹ • ∑ k : Fin T, ∫ ω, f k ω ∂P := by
  have : IsFiniteMeasure (unifFinMeasure T) := isFiniteMeasure_unifFinMeasure T
  have hint := integrable_prod_unifFinMeasure hf_meas hf_int
  rw [integral_prod _ hint]
  have h_eq : (fun ω ↦ ∫ k, f k ω ∂(unifFinMeasure T)) =
      fun ω ↦ (T : ℝ)⁻¹ • ∑ k : Fin T, f k ω := funext fun ω ↦ integral_unifFinMeasure T _
  rw [h_eq, integral_smul, MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hf_int k]

/-- `L^2(P)` integrability is preserved under composition with any Lipschitz map. -/
theorem integrable_sq_comp_of_lipschitz {Ω H₁ H₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    [MeasurableSpace H₁] [BorelSpace H₁]
    {f : H₁ → H₂} {C : ℝ} (hf_lip : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ C * ‖x₁ - x₂‖)
    (hf_cont : Continuous f) {x : Ω → H₁}
    (hx_meas : AEMeasurable x P) (hx_sq : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖f (x ω)‖ ^ 2) P := by
  have hpt : ∀ ω, ‖f (x ω)‖ ^ 2 ≤ 2 * ‖f 0‖ ^ 2 + 2 * C ^ 2 * ‖x ω‖ ^ 2 := fun ω ↦ by
    have htri : ‖f (x ω)‖ ≤ ‖f (x ω) - f 0‖ + ‖f 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f (x ω) - f 0) (f 0)
    have hbd : ‖f (x ω) - f 0‖ ≤ C * ‖x ω‖ := by simpa only [sub_zero] using hf_lip (x ω) 0
    have h1 : ‖f (x ω)‖ ≤ C * ‖x ω‖ + ‖f 0‖ := htri.trans (add_le_add_left hbd _)
    have hsq : ‖f (x ω)‖ ^ 2 ≤ (C * ‖x ω‖ + ‖f 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith only [hsq, sq_nonneg (C * ‖x ω‖ - ‖f 0‖)]
  have hm : AEStronglyMeasurable (fun ω ↦ ‖f (x ω)‖ ^ 2) P :=
    ((continuous_norm.pow 2).comp hf_cont).measurable.comp_aemeasurable
      hx_meas |>.aestronglyMeasurable
  have hrhs : Integrable (fun ω ↦ 2 * ‖f 0‖ ^ 2 + 2 * C ^ 2 * ‖x ω‖ ^ 2) P :=
    (integrable_const _).add (hx_sq.const_mul _)
  exact hrhs.mono' hm (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω)

/-- `L^2(P)` integrability for any a.e. measurable process taking values in a compact set. -/
theorem integrable_sq_of_mem_isCompact {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsCompact K) {x : Ω → E}
    (hx_mem : ∀ ω, x ω ∈ K) (hx_meas : AEMeasurable x P) :
    Integrable (fun ω ↦ ‖x ω‖ ^ 2) P := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hpt : ∀ ω, ‖x ω‖ ^ 2 ≤ (max R 0) ^ 2 := fun ω ↦ by
    have hnorm : ‖x ω‖ ≤ max R 0 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (hR (hx_mem ω)).trans (le_max_left R 0)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hm : AEStronglyMeasurable (fun ω ↦ ‖x ω‖ ^ 2) P :=
    (continuous_norm.pow 2).measurable.comp_aemeasurable hx_meas |>.aestronglyMeasurable
  exact (integrable_const _).mono' hm (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω)

/-- `L^2(P)` integrability of differences `‖a ω - b ω‖ ^ 2`. -/
theorem integrable_sub_sq_of_integrable_sq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {a b : Ω → E}
    (ha_meas : AEMeasurable a P) (hb_meas : AEMeasurable b P)
    (ha_sq : Integrable (fun ω ↦ ‖a ω‖ ^ 2) P)
    (hb_sq : Integrable (fun ω ↦ ‖b ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖a ω - b ω‖ ^ 2) P := by
  have hpt : ∀ ω, ‖a ω - b ω‖ ^ 2 ≤ 2 * ‖a ω‖ ^ 2 + 2 * ‖b ω‖ ^ 2 := fun ω ↦ by
    have htri := norm_sub_le (a ω) (b ω)
    nlinarith only [htri, sq_nonneg (‖a ω‖ - ‖b ω‖), norm_nonneg (a ω - b ω)]
  have hm : AEStronglyMeasurable (fun ω ↦ ‖a ω - b ω‖ ^ 2) P :=
    ((continuous_norm.pow 2).measurable.comp_aemeasurable
      (ha_meas.sub hb_meas)).aestronglyMeasurable
  exact ((ha_sq.const_mul 2).add (hb_sq.const_mul 2)).mono' hm (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω)

private lemma integrable_dmax_step_terms {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (η₀ η₁ : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z}
    (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) (t : ℕ) :
    let Φ := dmaxPhi ϕ Y
    let Ψ := dmaxPhi ψ Z
    let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
    let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
    let zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    Integrable (fun ω ↦ ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2) P := by
  dsimp only
  set Φ := dmaxPhi ϕ Y
  set Ψ := dmaxPhi ψ Z
  set pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  set pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
  set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  set zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
  set s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
  have hΦ_wc := isWeaklyConvex_dmaxPhi hAss.hY_ne hAss.hY_comp hAss.hϕ_wc
    (fun u y hy ↦ (hAss.hϕ_derivY u y hy).continuousAt.continuousWithinAt)
  have hΨ_wc := isWeaklyConvex_dmaxPhi hAss.hZ_ne hAss.hZ_comp hAss.hψ_wc
    (fun u z hz ↦ (hAss.hψ_derivZ u z hz).continuousAt.continuousWithinAt)
  have hΦ_cont := continuous_of_isWeaklyConvex hΦ_wc
  have hΨ_cont := continuous_of_isWeaklyConvex hΨ_wc
  have hpΦ_cont := continuous_proximalMap_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ
  have hpΨ_cont := continuous_proximalMap_of_isWeaklyConvex hΨ_wc hΨ_cont hγ hγψ
  have hyStar_cont := continuous_uniqueArgmax hAss.hY_ne hAss.hY_comp.isClosed hAss.hμ_ϕ_pos
    hAss.hϕ_sc hAss.hϕ_derivY hAss.hϕ_lipY y₀
  have hzStar_cont := continuous_uniqueArgmax hAss.hZ_ne hAss.hZ_comp.isClosed hAss.hμ_ψ_pos
    hAss.hψ_sc hAss.hψ_derivZ hAss.hψ_lipZ z₀
  have hF_lip := hasLipschitzGrad_moreauApprox_repaired hΦ_wc hΨ_wc hΦ_cont hΨ_cont
    hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγ hγϕ hγψ
  have hgrad_cont : Continuous (moreauApproxGrad γ Φ Ψ) := by
    rw [show moreauApproxGrad γ Φ Ψ = fun x ↦ (γ : ℝ)⁻¹ • (pΨ x - pΦ x) from
      funext fun x ↦ moreauApproxGrad_def γ Φ Ψ x]
    exact continuous_const.smul (hpΨ_cont.sub hpΦ_cont)
  have hs_t := integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ t
  have hs_succ := integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ (t + 1)
  have hpΦ_sq : Integrable (fun ω ↦ ‖pΦ (s t ω).x‖ ^ 2) P :=
    integrable_sq_comp_of_lipschitz
      (norm_proximalMap_sub_le_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ) hpΦ_cont
      hs_t.2.2.2.2.1 hs_t.1
  have hpΨ_sq : Integrable (fun ω ↦ ‖pΨ (s t ω).x‖ ^ 2) P :=
    integrable_sq_comp_of_lipschitz
      (norm_proximalMap_sub_le_of_isWeaklyConvex hΨ_wc hΨ_cont hγ hγψ) hpΨ_cont
      hs_t.2.2.2.2.1 hs_t.1
  have hpΦ_meas : AEMeasurable (fun ω ↦ pΦ (s t ω).x) P :=
    hpΦ_cont.measurable.comp_aemeasurable hs_t.2.2.2.2.1
  have hpΨ_meas : AEMeasurable (fun ω ↦ pΨ (s t ω).x) P :=
    hpΨ_cont.measurable.comp_aemeasurable hs_t.2.2.2.2.1
  have hy_mem : ∀ ω, (s (t + 1) ω).y ∈ Y := fun ω ↦
    smagIter_y_mem hAss.hY_ne hAss.hY_comp.isClosed hAss.hY_conv Z γ η₀ η₁ x₀ xPhi₀ xPsi₀
      hy₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 1) ω
  have hz_mem : ∀ ω, (s (t + 1) ω).z ∈ Z := fun ω ↦
    smagIter_z_mem Y hAss.hZ_ne hAss.hZ_comp.isClosed hAss.hZ_conv γ η₀ η₁ x₀ xPhi₀ xPsi₀
      y₀ hz₀ gPhiX gPhiY gPsiX gPsiZ ξ (t + 1) ω
  have hyStar_mem : ∀ ω, yStar (pΦ (s t ω).x) ∈ Y := fun ω ↦
    uniqueArgmax_mem (existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hAss.hY_ne
      hAss.hY_comp.isClosed hAss.hμ_ϕ_pos hAss.hϕ_sc hAss.hϕ_derivY (pΦ (s t ω).x))
  have hzStar_mem : ∀ ω, zStar (pΨ (s t ω).x) ∈ Z := fun ω ↦
    uniqueArgmax_mem (existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hAss.hZ_ne
      hAss.hZ_comp.isClosed hAss.hμ_ψ_pos hAss.hψ_sc hAss.hψ_derivZ (pΨ (s t ω).x))
  have hyStar_meas : AEMeasurable (fun ω ↦ yStar (pΦ (s t ω).x)) P :=
    hyStar_cont.measurable.comp_aemeasurable hpΦ_meas
  have hzStar_meas : AEMeasurable (fun ω ↦ zStar (pΨ (s t ω).x)) P :=
    hzStar_cont.measurable.comp_aemeasurable hpΨ_meas
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact integrable_sub_sq_of_integrable_sq hs_succ.2.2.2.2.2.1 hpΦ_meas hs_succ.2.1 hpΦ_sq
  · exact integrable_sub_sq_of_integrable_sq hs_succ.2.2.2.2.2.2.2.1 hyStar_meas
      (integrable_sq_of_mem_isCompact hAss.hY_comp hy_mem hs_succ.2.2.2.2.2.2.2.1)
      (integrable_sq_of_mem_isCompact hAss.hY_comp hyStar_mem hyStar_meas)
  · exact integrable_sub_sq_of_integrable_sq hs_succ.2.2.2.2.2.2.1 hpΨ_meas hs_succ.2.2.1 hpΨ_sq
  · exact integrable_sub_sq_of_integrable_sq hs_succ.2.2.2.2.2.2.2.2.1 hzStar_meas
      (integrable_sq_of_mem_isCompact hAss.hZ_comp hz_mem hs_succ.2.2.2.2.2.2.2.2.1)
      (integrable_sq_of_mem_isCompact hAss.hZ_comp hzStar_mem hzStar_meas)
  · exact integrable_sq_comp_of_lipschitz hF_lip.lipschitz hgrad_cont hs_t.2.2.2.2.1 hs_t.1

end ProdUnifHelpers

/-! ### Step-Size Definitions, Parameter Bounds, and Smoothness Invariance -/

section Parameters

/-- Auxiliary parameter `α` in Theorem 1 (`\label{thm:1_full}`, `SLDC_arxiv_v3.tex` L997). -/
@[expose] def smagAlpha (γ : ℝ≥0) (δ_ϕ δ_ψ μ_ϕ μ_ψ : ℝ) : ℝ :=
  min (((γ : ℝ)⁻¹ - δ_ϕ) / 4) (min (((γ : ℝ)⁻¹ - δ_ψ) / 4) (min μ_ϕ μ_ψ))

/-- Definitional unfolding of `smagAlpha`. -/
theorem smagAlpha_def (γ : ℝ≥0) (δ_ϕ δ_ψ μ_ϕ μ_ψ : ℝ) :
    smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ =
      min (((γ : ℝ)⁻¹ - δ_ϕ) / 4) (min (((γ : ℝ)⁻¹ - δ_ψ) / 4) (min μ_ϕ μ_ψ)) := rfl

/-- Auxiliary step-size ratio `τ = η₀ / η₁` in Theorem 1 (`SLDC_arxiv_v3.tex` L998),
totalization-guarded when `L_ϕyx = 0` or `L_ψzx = 0`. -/
@[expose] def smagTau (γ : ℝ≥0) (α μ_ϕ μ_ψ L_ϕyx L_ψzx : ℝ) : ℝ :=
  min ((γ : ℝ) ^ 2 * α ^ 2 / 4)
    (min
      (if L_ϕyx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
       else μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx))
      (if L_ψzx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
       else μ_ψ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ψzx)))

/-- Definitional unfolding of `smagTau`. -/
theorem smagTau_def (γ : ℝ≥0) (α μ_ϕ μ_ψ L_ϕyx L_ψzx : ℝ) :
    smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx =
      min ((γ : ℝ) ^ 2 * α ^ 2 / 4)
        (min
          (if L_ϕyx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
           else μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx))
          (if L_ψzx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
           else μ_ψ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ψzx))) := rfl

/-- Auxiliary parameter `ν = min {1, 2 τ / (γ^2 α)}` (`SLDC_arxiv_v3.tex` L998). -/
@[expose] def smagNu (γ : ℝ≥0) (α τ : ℝ) : ℝ :=
  min 1 (2 * τ / ((γ : ℝ) ^ 2 * α))

/-- Definitional unfolding of `smagNu`. -/
theorem smagNu_def (γ : ℝ≥0) (α τ : ℝ) :
    smagNu γ α τ = min 1 (2 * τ / ((γ : ℝ) ^ 2 * α)) := rfl

/-- Repaired smoothness constant `((γ - γ^2 δ_ϕ)⁻¹ + (γ - γ^2 δ_ψ)⁻¹)` for `moreauApprox`. -/
@[expose] def smagLFRepaired (γ : ℝ≥0) (δ_ϕ δ_ψ : ℝ) : ℝ :=
  ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ + ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹

/-- Definitional unfolding of `smagLFRepaired`. -/
theorem smagLFRepaired_def (γ : ℝ≥0) (δ_ϕ δ_ψ : ℝ) :
    smagLFRepaired γ δ_ϕ δ_ψ =
      ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ + ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹ := rfl

/-- Literal paper formula `2 / (γ - γ^2 min δ_ψ δ_ϕ)` from `SLDC_arxiv_v3.tex` L998. -/
@[expose] def smagLFPaper (γ : ℝ≥0) (δ_ϕ δ_ψ : ℝ) : ℝ :=
  2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ)

/-- Definitional unfolding of `smagLFPaper`. -/
theorem smagLFPaper_def (γ : ℝ≥0) (δ_ϕ δ_ψ : ℝ) :
    smagLFPaper γ δ_ϕ δ_ψ = 2 / ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ) := rfl

/-- Inner step size `η₁` in Theorem 1 (`SLDC_arxiv_v3.tex` L999), guarded at `M = 0`. -/
@[expose] def smagEta1 (γ : ℝ≥0) (δ_ϕ δ_ψ α τ ν L_F M ε : ℝ) : ℝ :=
  let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
    else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (768 * τ * M ^ 2) * ε ^ 2
  min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2) (min (1 / (2 * L_F * τ)) etaNoise))

/-- Definitional unfolding of `smagEta1`. -/
theorem smagEta1_def (γ : ℝ≥0) (δ_ϕ δ_ψ α τ ν L_F M ε : ℝ) :
    smagEta1 γ δ_ϕ δ_ψ α τ ν L_F M ε =
      let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
        else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (768 * τ * M ^ 2) * ε ^ 2
      min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
        (min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2) (min (1 / (2 * L_F * τ)) etaNoise)) := rfl

/-- Initial potential `P₀` in Theorem 1 (`SLDC_arxiv_v3.tex` L1014). -/
@[expose] def smagP0 {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    [MeasurableSpace Ω]
    (ϕ : Hₓ → Hᵧ → ℝ) (ψ : Hₓ → H_z → ℝ) (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0)
    (η₀ η₁ α : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (P : Measure Ω) (ξ : ℕ → Ω → Ξ) : ℝ :=
  let Φ := dmaxPhi ϕ Y
  let Ψ := dmaxPhi ψ Z
  let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
  let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  let zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
  let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
  (2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)) *
    ((∫ ω, ‖(s 1 ω).xPhi - pΦ (s 0 ω).x‖ ^ 2 ∂P) +
      (∫ ω, ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2 ∂P) +
      (∫ ω, ‖(s 1 ω).xPsi - pΨ (s 0 ω).x‖ ^ 2 ∂P) +
      (∫ ω, ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2 ∂P))

/-- Definitional unfolding of `smagP0`. -/
theorem smagP0_def {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z]
    [MeasurableSpace Ω]
    (ϕ : Hₓ → Hᵧ → ℝ) (ψ : Hₓ → H_z → ℝ) (Y : Set Hᵧ) (Z : Set H_z) (γ : ℝ≥0)
    (η₀ η₁ α : ℝ) (x₀ xPhi₀ xPsi₀ : Hₓ) (y₀ : Hᵧ) (z₀ : H_z)
    (gPhiX : Hₓ → Hᵧ → Ξ → Hₓ) (gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ)
    (gPsiX : Hₓ → H_z → Ξ → Hₓ) (gPsiZ : Hₓ → H_z → Ξ → H_z)
    (P : Measure Ω) (ξ : ℕ → Ω → Ξ) :
    smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ =
      let Φ := dmaxPhi ϕ Y
      let Ψ := dmaxPhi ψ Z
      let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
      let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
      let yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
      let zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
      let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
      (2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)) *
        ((∫ ω, ‖(s 1 ω).xPhi - pΦ (s 0 ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2 ∂P) +
          (∫ ω, ‖(s 1 ω).xPsi - pΨ (s 0 ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2 ∂P)) := rfl

/-- Iteration-complexity threshold `T` in Theorem 1 (`SLDC_arxiv_v3.tex` L1009), guarded at
`M = 0`. -/
@[expose] def smagT (γ : ℝ≥0) (δ_ϕ δ_ψ α τ ν L_F F₀ F_star P₀ M ε : ℝ) : ℝ :=
  let etaNoiseInv := if M = 0 then 0
    else 768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
  (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * ν * ε ^ 2)) *
    max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
      (max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) (max (2 * L_F * τ) etaNoiseInv))

/-- Definitional unfolding of `smagT`. -/
theorem smagT_def (γ : ℝ≥0) (δ_ϕ δ_ψ α τ ν L_F F₀ F_star P₀ M ε : ℝ) :
    smagT γ δ_ϕ δ_ψ α τ ν L_F F₀ F_star P₀ M ε =
      let etaNoiseInv := if M = 0 then 0
        else 768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
      (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * ν * ε ^ 2)) *
        max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
          (max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) (max (2 * L_F * τ) etaNoiseInv)) := rfl

private lemma inv_gamma_sub_pos {γ : ℝ≥0} {δ : ℝ} (hγ : 0 < γ)
    (hγδ : 0 < 1 - δ * (γ : ℝ)) : 0 < (γ : ℝ)⁻¹ - δ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  rw [show (γ : ℝ)⁻¹ - δ = (1 - δ * (γ : ℝ)) / (γ : ℝ) by field_simp [hγ'.ne']]
  exact div_pos hγδ hγ'

/-- Positivity of `smagAlpha`. -/
theorem smagAlpha_pos {γ : ℝ≥0} {δ_ϕ δ_ψ μ_ϕ μ_ψ : ℝ}
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hμ_ϕ : 0 < μ_ϕ) (hμ_ψ : 0 < μ_ψ) :
    0 < smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ := by
  have hc_ϕ := inv_gamma_sub_pos hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos hγ hγψ
  rw [smagAlpha_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min hμ_ϕ hμ_ψ))

/-- Positivity of `smagTau`. -/
theorem smagTau_pos {γ : ℝ≥0} {α μ_ϕ μ_ψ L_ϕyx L_ψzx : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hμ_ϕ : 0 < μ_ϕ) (hμ_ψ : 0 < μ_ψ) :
    0 < smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  rw [smagTau_def]
  refine lt_min (by positivity) (lt_min ?_ ?_)
  · split_ifs with hL
    · positivity
    · have hL' : 0 < L_ϕyx := lt_of_not_ge hL
      positivity
  · split_ifs with hL
    · positivity
    · have hL' : 0 < L_ψzx := lt_of_not_ge hL
      positivity

/-- Positivity of `smagLFRepaired`. -/
theorem smagLFRepaired_pos {γ : ℝ≥0} {δ_ϕ δ_ψ : ℝ}
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    0 < smagLFRepaired γ δ_ϕ δ_ψ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hd1 : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ := by nlinarith only [hγ', hγϕ]
  have hd2 : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ := by nlinarith only [hγ', hγψ]
  rw [smagLFRepaired_def]
  exact add_pos (inv_pos.2 hd1) (inv_pos.2 hd2)

/-- Positivity of `smagLFPaper` and upper bound `smagLFPaper ≤ smagLFRepaired`. -/
theorem smagLFPaper_pos_and_le_repaired {γ : ℝ≥0} {δ_ϕ δ_ψ : ℝ}
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    0 < smagLFPaper γ δ_ϕ δ_ψ ∧ smagLFPaper γ δ_ϕ δ_ψ ≤ smagLFRepaired γ δ_ϕ δ_ψ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hd1 : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ := by nlinarith only [hγ', hγϕ]
  have hd2 : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ := by nlinarith only [hγ', hγψ]
  have hd_min : 0 < (γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ := by
    rcases le_total δ_ψ δ_ϕ with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
      linarith only [hd1, hd2]
  have hle1 : ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ)⁻¹ ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ϕ)⁻¹ :=
    inv_anti₀ hd1 (by nlinarith only [min_le_right δ_ψ δ_ϕ, sq_nonneg (γ : ℝ)])
  have hle2 : ((γ : ℝ) - (γ : ℝ) ^ 2 * min δ_ψ δ_ϕ)⁻¹ ≤ ((γ : ℝ) - (γ : ℝ) ^ 2 * δ_ψ)⁻¹ :=
    inv_anti₀ hd2 (by nlinarith only [min_le_left δ_ψ δ_ϕ, sq_nonneg (γ : ℝ)])
  rw [smagLFPaper_def, smagLFRepaired_def]
  refine ⟨div_pos two_pos hd_min, ?_⟩
  rw [div_eq_mul_inv, two_mul]
  exact add_le_add hle1 hle2

/-- Single-branch smoothness bound `2 * (γ - γ^2 * δ)⁻¹ * τ ≤ (1 / 16) * (2 / (γ^2 * (γ⁻¹ - δ)))`.
-/
private lemma branch_tau_bound {γ : ℝ≥0} {δ α τ : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hγδ : 0 < 1 - δ * (γ : ℝ))
    (hα_nn : 0 ≤ α) (hα_c : 2 * α ≤ (γ : ℝ)⁻¹ - δ)
    (_hτ_nn : 0 ≤ τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4) :
    2 * ((γ : ℝ) - (γ : ℝ) ^ 2 * δ)⁻¹ * τ ≤
      (1 / 16 : ℝ) * (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ))) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set c : ℝ := (γ : ℝ)⁻¹ - δ
  have hc : 0 < c := by
    rw [show c = (1 - δ * (γ : ℝ)) / (γ : ℝ) by dsimp only [c]; field_simp [hγ'.ne']]
    exact div_pos hγδ hγ'
  have hγc : (γ : ℝ) * c ≤ 1 := by
    rw [show (γ : ℝ) * c = 1 - δ * (γ : ℝ) by dsimp only [c]; field_simp [hγ'.ne']]
    nlinarith only [hγ'.le, hδ]
  have h4 : 4 * α ^ 2 ≤ c ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * α) hα_c 2
    linarith only [hsq, show (2 * α) ^ 2 = 4 * α ^ 2 by ring]
  have hτ_c : τ ≤ (γ : ℝ) ^ 2 * c ^ 2 / 16 := by nlinarith only [h4, hτ_bd, sq_nonneg (γ : ℝ)]
  have hden : (γ : ℝ) - (γ : ℝ) ^ 2 * δ = (γ : ℝ) ^ 2 * c := by
    dsimp only [c]
    field_simp [hγ'.ne']
  rw [hden]
  have hmul : 2 * ((γ : ℝ) ^ 2 * c)⁻¹ * τ ≤
      2 * ((γ : ℝ) ^ 2 * c)⁻¹ * ((γ : ℝ) ^ 2 * c ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left hτ_c (by positivity)
  have hid : 2 * ((γ : ℝ) ^ 2 * c)⁻¹ * ((γ : ℝ) ^ 2 * c ^ 2 / 16) =
      ((γ : ℝ) * c) ^ 2 / 16 * (2 / ((γ : ℝ) ^ 2 * c)) := by
    field_simp [hγ'.ne', hc.ne']
  have hsq : ((γ : ℝ) * c) ^ 2 / 16 ≤ 1 / 16 := by
    nlinarith only [mul_nonneg hγ'.le hc.le, hγc]
  exact hmul.trans (by rw [hid]; exact mul_le_mul_of_nonneg_right hsq (by positivity))

/-- Repaired smoothness bound `2 * smagLFRepaired * τ ≤ (1/8) * max ...`. -/
theorem two_mul_smagLFRepaired_mul_tau_le {γ : ℝ≥0} {δ_ϕ δ_ψ α τ : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hα_nn : 0 ≤ α) (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_psi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ)
    (hτ_nn : 0 ≤ τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4) :
    2 * smagLFRepaired γ δ_ϕ δ_ψ * τ ≤
      (1 / 8 : ℝ) * max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
        (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) := by
  have hb1 := branch_tau_bound hγ hδ_ϕ hγϕ hα_nn hα_phi hτ_nn hτ_bd
  have hb2 := branch_tau_bound hγ hδ_ψ hγψ hα_nn hα_psi hτ_nn hτ_bd
  have hm1 : (1 / 16 : ℝ) * (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))) ≤
      (1 / 16 : ℝ) * max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
        (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hm2 : (1 / 16 : ℝ) * (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) ≤
      (1 / 16 : ℝ) * max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
        (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  rw [smagLFRepaired_def, mul_add, add_mul]
  linarith only [hb1, hb2, hm1, hm2]

private lemma two_mul_LF_tau_le_max {γ : ℝ≥0} {δ_ϕ δ_ψ α τ L_F : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hα_nn : 0 ≤ α) (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_psi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ)
    (hτ_nn : 0 ≤ τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hLF_le : L_F ≤ smagLFRepaired γ δ_ϕ δ_ψ) :
    2 * L_F * τ ≤ max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
      (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) := by
  have hc_ϕ := inv_gamma_sub_pos hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos hγ hγψ
  have htau := two_mul_smagLFRepaired_mul_tau_le hγ hδ_ϕ hδ_ψ hγϕ hγψ hα_nn hα_phi hα_psi
    hτ_nn hτ_bd
  have h1 : 2 * L_F * τ ≤ 2 * smagLFRepaired γ δ_ϕ δ_ψ * τ := by
    nlinarith only [hτ_nn, hLF_le]
  have h2 : (0 : ℝ) ≤ max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
      (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) := by positivity
  linarith only [h1, htau, h2]

/-- Smoothness step-size condition `2 * smagLFRepaired * η₀ ≤ 1`. -/
theorem two_mul_smagLFRepaired_mul_eta0_le_one {γ : ℝ≥0} {δ_ϕ δ_ψ α τ η₀ η₁ : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hα_nn : 0 ≤ α) (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_psi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ)
    (hτ_nn : 0 ≤ τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4) (hη₁_nn : 0 ≤ η₁)
    (hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
    (hη₀_eq : η₀ = τ * η₁) :
    2 * smagLFRepaired γ δ_ϕ δ_ψ * η₀ ≤ 1 := by
  have hc_ϕ := inv_gamma_sub_pos hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos hγ hγψ
  have htau := two_mul_smagLFRepaired_mul_tau_le hγ hδ_ϕ hδ_ψ hγϕ hγψ hα_nn hα_phi hα_psi hτ_nn
    hτ_bd
  have h1 : (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))) * η₁ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hη₁_phi
      (by positivity : 0 ≤ 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
    have hid : 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)) *
        ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
      ring
    exact hm.trans hid.le
  have h2 : (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) * η₁ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hη₁_psi
      (by positivity : 0 ≤ 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)))
    have hid : 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)) *
        ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
      ring
    exact hm.trans hid.le
  have hprod_max : max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
      (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) * η₁ ≤ 1 := by
    rcases le_total (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
        (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
  rw [hη₀_eq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right htau hη₁_nn).trans (by nlinarith only [hprod_max])

/-- Invariance of `smagEta1` for any `0 < L_F ≤ smagLFRepaired γ δ_ϕ δ_ψ`. -/
theorem smagEta1_eq_of_le_repaired {γ : ℝ≥0} {δ_ϕ δ_ψ α τ ν L_F M ε : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hα_nn : 0 ≤ α) (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_psi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ)
    (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hLF_pos : 0 < L_F) (hLF_le : L_F ≤ smagLFRepaired γ δ_ϕ δ_ψ) :
    smagEta1 γ δ_ϕ δ_ψ α τ ν L_F M ε =
      let etaNoise := if M = 0 then (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
        else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (768 * τ * M ^ 2) * ε ^ 2
      min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
        (min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2) etaNoise) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hc_ϕ := inv_gamma_sub_pos hγ hγϕ
  have hc_ψ := inv_gamma_sub_pos hγ hγψ
  have hLF_tau := two_mul_LF_tau_le_max hγ hδ_ϕ hδ_ψ hγϕ hγψ hα_nn hα_phi hα_psi hτ_pos.le
    hτ_bd hLF_le
  have h_inv_le : min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
      ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2) ≤ 1 / (2 * L_F * τ) := by
    rcases le_max_iff.1 hLF_tau with h | h
    · have hinv := inv_anti₀ (by positivity : 0 < 2 * L_F * τ) h
      have hid : (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))⁻¹ =
          (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := by
        field_simp [hγ'.ne', hc_ϕ.ne']
      rw [one_div]
      exact (min_le_left _ _).trans (le_of_eq_of_le hid.symm hinv)
    · have hinv := inv_anti₀ (by positivity : 0 < 2 * L_F * τ) h
      have hid : (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)))⁻¹ =
          (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2 := by
        field_simp [hγ'.ne', hc_ψ.ne']
      rw [one_div]
      exact (min_le_right _ _).trans (le_of_eq_of_le hid.symm hinv)
  rw [smagEta1_def]
  dsimp only
  set a := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
  set b := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2
  set c := 1 / (2 * L_F * τ)
  set d := if M = 0 then a else min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α / (768 * τ * M ^ 2) * ε ^ 2
  refine le_antisymm ?_ ?_
  · exact le_min (min_le_left _ _)
      (le_min ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  · refine le_min (min_le_left _ _)
      (le_min ((min_le_right _ _).trans (min_le_left _ _))
        (le_min ?_ ((min_le_right _ _).trans (min_le_right _ _))))
    exact (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))).trans h_inv_le

/-- Invariance of `smagT` for any `0 < L_F ≤ smagLFRepaired γ δ_ϕ δ_ψ`. -/
theorem smagT_eq_of_le_repaired {γ : ℝ≥0} {δ_ϕ δ_ψ α τ ν L_F F₀ F_star P₀ M ε : ℝ}
    (hγ : 0 < γ) (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (hα_nn : 0 ≤ α) (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_psi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ)
    (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (_hLF_pos : 0 < L_F) (hLF_le : L_F ≤ smagLFRepaired γ δ_ϕ δ_ψ) :
    smagT γ δ_ϕ δ_ψ α τ ν L_F F₀ F_star P₀ M ε =
      let etaNoiseInv := if M = 0 then 0
        else 768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
      (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * ν * ε ^ 2)) *
        max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
          (max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))) etaNoiseInv) := by
  have hLF_tau := two_mul_LF_tau_le_max hγ hδ_ϕ hδ_ψ hγϕ hγψ hα_nn hα_phi hα_psi hτ_pos.le
    hτ_bd hLF_le
  rw [smagT_def]
  dsimp only
  congr 1
  set A := 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ))
  set B := 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ))
  set C := 2 * L_F * τ
  set D := if M = 0 then 0
    else 768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * ν * α * ε ^ 2)
  refine le_antisymm ?_ ?_
  · refine max_le (le_max_left A (max B D)) (max_le ((le_max_left B D).trans (le_max_right A _))
      (max_le ?_ ((le_max_right B D).trans (le_max_right A _))))
    exact hLF_tau.trans (max_le (le_max_left A (max B D))
      ((le_max_left B D).trans (le_max_right A _)))
  · exact max_le (le_max_left A _) (max_le ((le_max_left B _).trans (le_max_right A _))
      ((le_max_right C D).trans ((le_max_right B _).trans (le_max_right A _))))

end Parameters

/-! ### Gradient Estimation Error and Lyapunov Telescoping Core -/

section TelescopingCore

/-- Exact Fréchet gradient of `moreauApprox γ Φ Ψ` equals `moreauApproxGrad γ Φ Ψ`. -/
theorem hasGradientAt_moreauApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {δ_ϕ δ_ψ : ℝ} {Φ Ψ : E → ℝ} {γ : ℝ≥0}
    (hΦ : NonsmoothOptimization.IsWeaklyConvex δ_ϕ Φ)
    (hΨ : NonsmoothOptimization.IsWeaklyConvex δ_ψ Ψ)
    (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hδ_ϕ : 0 ≤ δ_ϕ) (hδ_ψ : 0 ≤ δ_ψ)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) (x : E) :
    HasGradientAt (moreauApprox γ Φ Ψ) (moreauApproxGrad γ Φ Ψ x) x :=
  Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2
    ((hasLipschitzGrad_moreauApprox_repaired hΦ hΨ hΦ_cont hΨ_cont hδ_ϕ hδ_ψ hγ hγϕ hγψ).hasFDerivAt
      x)

/-- **Gradient estimation error bound** (`\label{ineq:grad_error}` in `SLDC_arxiv_v3.tex`,
L556--560 and L1042--1047). -/
theorem ineq_grad_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ≥0) (Φ Ψ : E → ℝ) (x xPhiNext xPsiNext : E) :
    ‖moreauApproxGrad γ Φ Ψ x - (γ : ℝ)⁻¹ • (xPsiNext - xPhiNext)‖ ^ 2 ≤
      2 * (γ : ℝ)⁻¹ ^ 2 *
        (‖xPhiNext - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x‖ ^ 2 +
          ‖xPsiNext - TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x‖ ^ 2) := by
  set pΦx := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x
  set pΨx := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ x
  have hdiff : moreauApproxGrad γ Φ Ψ x - (γ : ℝ)⁻¹ • (xPsiNext - xPhiNext) =
      (γ : ℝ)⁻¹ • ((xPhiNext - pΦx) - (xPsiNext - pΨx)) := by
    rw [moreauApproxGrad_def, ← smul_sub]
    congr 1
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg γ)), mul_pow]
  have htri : ‖(xPhiNext - pΦx) - (xPsiNext - pΨx)‖ ^ 2 ≤
      2 * ‖xPhiNext - pΦx‖ ^ 2 + 2 * ‖xPsiNext - pΨx‖ ^ 2 := by
    have h := norm_sub_le (xPhiNext - pΦx) (xPsiNext - pΨx)
    nlinarith only [h, sq_nonneg (‖xPhiNext - pΦx‖ - ‖xPsiNext - pΨx‖),
      norm_nonneg ((xPhiNext - pΦx) - (xPsiNext - pΨx))]
  nlinarith only [htri, sq_nonneg ((γ : ℝ)⁻¹)]

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma branch_g_coeff_le {γ : ℝ≥0} {α c μ L τ : ℝ}
    (hγ' : 0 < (γ : ℝ)) (hα : 0 < α) (hc : 0 < c) (hμ : 0 < μ) (hL_nn : 0 ≤ L)
    (hα_c : 2 * α ≤ c) (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hτ_L : 0 < L → τ ≤ μ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L)) :
    4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c ^ 3) +
      2 * L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α * c ^ 2) ≤ 1 / 8 := by
  have h4c : 4 / c ^ 3 ≤ 1 / (2 * α ^ 3) := by
    have hpow : (2 * α) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hα_c 3
    rw [div_le_div_iff₀ (pow_pos hc 3) (by positivity : 0 < 2 * α ^ 3)]
    linarith only [hpow, show 4 * (2 * α ^ 3) = (2 * α) ^ 3 by ring]
  have h2c : 2 / c ^ 2 ≤ 1 / (2 * α ^ 2) := by
    have hpow : (2 * α) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hα_c 2
    rw [div_le_div_iff₀ (pow_pos hc 2) (by positivity : 0 < 2 * α ^ 2)]
    linarith only [hpow, show 2 * (2 * α ^ 2) = (2 * α) ^ 2 by ring]
  have hp1 : 4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c ^ 3) ≤ 1 / 32 := by
    have hsq : τ ^ 2 ≤ (γ : ℝ) ^ 4 * α ^ 4 / 16 := by
      have h := pow_le_pow_left₀ hτ_pos.le hτ_bd 2
      linarith only [h, show ((γ : ℝ) ^ 2 * α ^ 2 / 4) ^ 2 = (γ : ℝ) ^ 4 * α ^ 4 / 16 by ring]
    have hmul : (4 / c ^ 3) * (τ ^ 2 / ((γ : ℝ) ^ 4 * α)) ≤
        (1 / (2 * α ^ 3)) * (((γ : ℝ) ^ 4 * α ^ 4 / 16) / ((γ : ℝ) ^ 4 * α)) :=
      mul_le_mul h4c (div_le_div_of_nonneg_right hsq (by positivity))
        (by positivity) (by positivity)
    have hid1 : 4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c ^ 3) =
        (4 / c ^ 3) * (τ ^ 2 / ((γ : ℝ) ^ 4 * α)) := by ring
    have hid2 : (1 / (2 * α ^ 3)) * (((γ : ℝ) ^ 4 * α ^ 4 / 16) / ((γ : ℝ) ^ 4 * α)) = 1 / 32 := by
      field_simp [hγ'.ne', hα.ne']
      ring
    linarith only [hmul, hid1, hid2]
  have hp2 : 2 * L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α * c ^ 2) ≤ 1 / 32 := by
    by_cases hL0 : L = 0
    · simp [hL0]
    · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      have hsq : τ ^ 2 ≤ μ ^ 3 * (γ : ℝ) ^ 4 * α ^ 3 / (16 * L ^ 2) := by
        have h := pow_le_pow_left₀ hτ_pos.le (hτ_L hL_pos) 2
        rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_three_halves_sq hμ.le,
          rpow_three_halves_sq hα.le] at h
        exact h.trans_eq (by ring)
      have hmul : (2 / c ^ 2) * (L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α)) ≤
          (1 / (2 * α ^ 2)) *
            (L ^ 2 * (μ ^ 3 * (γ : ℝ) ^ 4 * α ^ 3 / (16 * L ^ 2)) /
              (μ ^ 3 * (γ : ℝ) ^ 4 * α)) :=
        mul_le_mul h2c
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg L))
            (by positivity))
          (by positivity) (by positivity)
      have hid1 : 2 * L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α * c ^ 2) =
          (2 / c ^ 2) * (L ^ 2 * τ ^ 2 / (μ ^ 3 * (γ : ℝ) ^ 4 * α)) := by ring
      have hid2 : (1 / (2 * α ^ 2)) *
          (L ^ 2 * (μ ^ 3 * (γ : ℝ) ^ 4 * α ^ 3 / (16 * L ^ 2)) /
            (μ ^ 3 * (γ : ℝ) ^ 4 * α)) = 1 / 32 := by
        field_simp [hL_pos.ne', hμ.ne', hγ'.ne', hα.ne']
        ring
      linarith only [hmul, hid1, hid2]
  linarith only [hp1, hp2]

/-- Unified telescoping convergence core for Algorithm 1, covering both
Theorem 1 (`2 α ≤ min (γ⁻¹ - δ_ϕ) (γ⁻¹ - δ_ψ)` via `/4`) and Corollary 1 (via `/2`). -/
theorem dmax_telescoping_core {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {α τ η₀ η₁ ε : ℝ}
    (hα_pos : 0 < α)
    (hα_phi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ) (hα_psi : 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ)
    (hα_muPhi : α ≤ μ_ϕ) (hα_muPsi : α ≤ μ_ψ)
    (hτ_pos : 0 < τ) (hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4)
    (hτ_phi : 0 < L_ϕyx → τ ≤ μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx))
    (hτ_psi : 0 < L_ψzx → τ ≤ μ_ψ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ψzx))
    (hη₁_pos : 0 < η₁)
    (hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
    (hη₀_eq : η₀ = τ * η₁) (hε : 0 < ε)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z)
    {T : ℕ} (hT : 1 ≤ T)
    (h_noise :
      48 * η₀ * η₁ * M ^ 2 / (smagNu γ α τ * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8))
    (h_init :
      (moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x₀ - F_star +
          smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) /
        (smagNu γ α τ * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8)) :
    let Φ := dmaxPhi ϕ Y
    let Ψ := dmaxPhi ψ Z
    let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let μbar := P.prod (unifFinMeasure T)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T,
          (‖(s (p.2.1 + 1) p.1).xPhi - pΦ (s p.2.1 p.1).x‖ ^ 2 +
            ‖(s (p.2.1 + 1) p.1).xPsi - pΨ (s p.2.1 p.1).x‖ ^ 2 +
            ‖moreauApproxGrad γ Φ Ψ (s p.2.1 p.1).x‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsCritical μbar Φ Ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
      IsNearlyEpsCritical μbar Φ Ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  dsimp only
  have : IsProbabilityMeasure (unifFinMeasure T) := isProbabilityMeasure_unifFinMeasure hT
  set Φ := dmaxPhi ϕ Y
  set Ψ := dmaxPhi ψ Z
  set pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  set pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
  set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  set zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
  set s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
  set c_ϕ : ℝ := (γ : ℝ)⁻¹ - δ_ϕ
  set c_ψ : ℝ := (γ : ℝ)⁻¹ - δ_ψ
  set νbar : ℝ := smagNu γ α τ
  set β : ℝ := min (η₁ * α / 2) (η₀ / 2)
  set wP : ℝ := 2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α)
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hη₀_pos : 0 < η₀ := by rw [hη₀_eq]; exact mul_pos hτ_pos hη₁_pos
  have hβ_pos : 0 < β := lt_min (by positivity) (by positivity)
  have hν_pos : 0 < νbar := lt_min zero_lt_one (by positivity)
  have hwP_eq : wP = 2 * τ / ((γ : ℝ) ^ 2 * α) := by
    dsimp only [wP]
    rw [hη₀_eq]
    field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']
  have hν_le1 : νbar ≤ 1 := min_le_left _ _
  have hν_le_wP : νbar ≤ wP := by rw [hwP_eq]; exact min_le_right _ _
  have hwP_pos : 0 < wP := lt_of_lt_of_le hν_pos hν_le_wP
  have hc_ϕ : 0 < c_ϕ := by linarith only [hα_pos, hα_phi]
  have hc_ψ : 0 < c_ψ := by linarith only [hα_pos, hα_psi]
  have hΦ_wc := isWeaklyConvex_dmaxPhi hAss.hY_ne hAss.hY_comp hAss.hϕ_wc
    (fun u y hy ↦ (hAss.hϕ_derivY u y hy).continuousAt.continuousWithinAt)
  have hΨ_wc := isWeaklyConvex_dmaxPhi hAss.hZ_ne hAss.hZ_comp hAss.hψ_wc
    (fun u z hz ↦ (hAss.hψ_derivZ u z hz).continuousAt.continuousWithinAt)
  have hΦ_cont := continuous_of_isWeaklyConvex hΦ_wc
  have hΨ_cont := continuous_of_isWeaklyConvex hΨ_wc
  have hF_lip := hasLipschitzGrad_moreauApprox_repaired hΦ_wc hΨ_wc hΦ_cont hΨ_cont
    hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγ hγϕ hγψ
  have hη₀_smooth : 2 * smagLFRepaired γ δ_ϕ δ_ψ * η₀ ≤ 1 :=
    two_mul_smagLFRepaired_mul_eta0_le_one hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le
      hα_phi hα_psi hτ_pos.le hτ_bd hη₁_pos.le hη₁_phi hη₁_psi hη₀_eq
  let A : ℕ → ℝ := fun t ↦
    (∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
      (∫ ω, ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2 ∂P)
  let B : ℕ → ℝ := fun t ↦
    (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
      (∫ ω, ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2 ∂P)
  let Ppot : ℕ → ℝ := fun t ↦ wP * (A t + B t)
  have hPpot_nn : ∀ t, 0 ≤ Ppot t := fun t ↦ mul_nonneg hwP_pos.le (add_nonneg
    (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hG_coeff :
      wP * (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ϕ ^ 3) +
          L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c_ϕ ^ 2) +
          (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ψ ^ 3) +
            L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * c_ψ ^ 2))) ≤ η₀ / 4 := by
    have hb_ϕ := branch_g_coeff_le hγ' hα_pos hc_ϕ hAss.hμ_ϕ_pos hAss.hL_ϕyx_nn hα_phi
      hτ_pos hτ_bd hτ_phi
    have hb_ψ := branch_g_coeff_le hγ' hα_pos hc_ψ hAss.hμ_ψ_pos hAss.hL_ψzx_nn hα_psi
      hτ_pos hτ_bd hτ_psi
    have h_expand :
        wP * (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ϕ ^ 3) +
            L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c_ϕ ^ 2) +
            (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ψ ^ 3) +
              L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * c_ψ ^ 2))) =
          η₀ * ((4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c_ϕ ^ 3) +
              2 * L_ϕyx ^ 2 * τ ^ 2 / (μ_ϕ ^ 3 * (γ : ℝ) ^ 4 * α * c_ϕ ^ 2)) +
            (4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c_ψ ^ 3) +
              2 * L_ψzx ^ 2 * τ ^ 2 / (μ_ψ ^ 3 * (γ : ℝ) ^ 4 * α * c_ψ ^ 2))) := by
      dsimp only [wP]
      rw [hη₀_eq]
      field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne', hc_ϕ.ne', hc_ψ.ne', hAss.hμ_ϕ_pos.ne',
        hAss.hμ_ψ_pos.ne']
      ring
    rw [h_expand]
    have hsum_le :
        (4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c_ϕ ^ 3) +
            2 * L_ϕyx ^ 2 * τ ^ 2 / (μ_ϕ ^ 3 * (γ : ℝ) ^ 4 * α * c_ϕ ^ 2)) +
          (4 * τ ^ 2 / ((γ : ℝ) ^ 4 * α * c_ψ ^ 3) +
            2 * L_ψzx ^ 2 * τ ^ 2 / (μ_ψ ^ 3 * (γ : ℝ) ^ 4 * α * c_ψ ^ 2)) ≤ 1 / 4 := by
      linarith only [hb_ϕ, hb_ψ]
    exact (mul_le_mul_of_nonneg_left hsum_le hη₀_pos.le).trans (by ring_nf; exact le_rfl)
  have h_step : ∀ t : ℕ,
      β * (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) ≤
        ((∫ ω, moreauApprox γ Φ Ψ (s t ω).x ∂P) + Ppot t) -
          ((∫ ω, moreauApprox γ Φ Ψ (s (t + 1) ω).x ∂P) + Ppot (t + 1)) +
          48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α) := by
    intro t
    have hterms := integrable_dmax_step_terms hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ t
    have hs_succ := integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ (t + 1)
    have hFt_int := integrable_moreauApprox_smagIter hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀
      hy₀ hz₀ t
    have hFsucc_int := integrable_moreauApprox_smagIter hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀
      hy₀ hz₀ (t + 1)
    have hpt_desc : ∀ ω, moreauApprox γ Φ Ψ (s (t + 1) ω).x ≤
        moreauApprox γ Φ Ψ (s t ω).x +
          (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2) -
          (η₀ / 2) * ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 -
          (η₀ / 4) * ‖(s (t + 1) ω).grad‖ ^ 2 := fun ω ↦ by
      have hlem4 := inexact_descent_half_smooth_le hF_lip hη₀_pos.le hη₀_smooth
        (s t ω).x (s (t + 1) ω).grad
      have hx_eq : (s (t + 1) ω).x = (s t ω).x - η₀ • (s (t + 1) ω).grad := rfl
      have hg_eq : (s (t + 1) ω).grad =
          (γ : ℝ)⁻¹ • ((s (t + 1) ω).xPsi - (s (t + 1) ω).xPhi) := by
        simp only [s, smagIter_succ]
        exact smagStep_grad_eq Y Z γ η₀ η₁ gPhiX gPhiY gPsiX gPsiZ _ _
      have hge := ineq_grad_error γ Φ Ψ (s t ω).x (s (t + 1) ω).xPhi (s (t + 1) ω).xPsi
      rw [← hg_eq] at hge
      rw [← hx_eq] at hlem4
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ η₀ / 2)
      have hid : (η₀ / 2) * (2 * (γ : ℝ)⁻¹ ^ 2 *
          (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2)) =
          (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2) := by
        field_simp [hγ'.ne']
      linarith only [hlem4, hmul, hid]
    have h_err_int : Integrable (fun ω ↦
        (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
          ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2)) P :=
      (hterms.1.add hterms.2.2.1).const_mul _
    have h1_int : Integrable (fun ω ↦
        moreauApprox γ Φ Ψ (s t ω).x +
          (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2)) P := hFt_int.add h_err_int
    have h2_int : Integrable (fun ω ↦
        (moreauApprox γ Φ Ψ (s t ω).x +
          (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2)) -
          (η₀ / 2) * ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2) P :=
      h1_int.sub (hterms.2.2.2.2.const_mul _)
    have hrhs_int : Integrable (fun ω ↦
        moreauApprox γ Φ Ψ (s t ω).x +
          (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2) -
          (η₀ / 2) * ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 -
          (η₀ / 4) * ‖(s (t + 1) ω).grad‖ ^ 2) P :=
      h2_int.sub (hs_succ.2.2.2.1.const_mul _)
    have hE_desc := integral_mono hFsucc_int hrhs_int hpt_desc
    have hrhs_split : ∫ ω, (moreauApprox γ Φ Ψ (s t ω).x +
          (η₀ / (γ : ℝ) ^ 2) * (‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 +
            ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2) -
          (η₀ / 2) * ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 -
          (η₀ / 4) * ‖(s (t + 1) ω).grad‖ ^ 2) ∂P =
        (∫ ω, moreauApprox γ Φ Ψ (s t ω).x ∂P) +
          (η₀ / (γ : ℝ) ^ 2) * ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
            (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P)) -
          (η₀ / 2) * (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) -
          (η₀ / 4) * (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) := by
      rw [integral_sub h2_int (hs_succ.2.2.2.1.const_mul _),
        integral_sub h1_int (hterms.2.2.2.2.const_mul _),
        integral_add hFt_int h_err_int,
        integral_const_mul, integral_add hterms.1 hterms.2.2.1,
        integral_const_mul, integral_const_mul]
    rw [hrhs_split] at hE_desc
    have hlem2 := lem2_proximal_error_phi_succ hAss hγ hγϕ (η₀ := η₀) hη₁_pos hη₁_phi
      x₀ xPhi₀ xPsi₀ hy₀ hz₀ t
    have hlem5 := lem5_proximal_error_psi_succ hAss hγ hγψ (η₀ := η₀) hη₁_pos hη₁_psi
      x₀ xPhi₀ xPsi₀ hy₀ hz₀ t
    have hA_le : A (t + 1) ≤ (1 - α * η₁) * A t +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ϕ ^ 3) +
          L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c_ϕ ^ 2)) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) + 12 * M ^ 2 * η₁ ^ 2 := by
      have h1_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h2_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hα_phi hη₁_pos.le] :
          1 - η₁ * c_ϕ / 2 ≤ 1 - α * η₁)
        h1_nn
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hα_muPhi hη₁_pos.le] :
          1 - η₁ * μ_ϕ ≤ 1 - α * η₁)
        h2_nn
      dsimp only [A] at *
      linarith only [hlem2, h1, h2]
    have hB_le : B (t + 1) ≤ (1 - α * η₁) * B t +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ψ ^ 3) +
          L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * c_ψ ^ 2)) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) + 12 * M ^ 2 * η₁ ^ 2 := by
      have h1_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h2_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hα_psi hη₁_pos.le] :
          1 - η₁ * c_ψ / 2 ≤ 1 - α * η₁)
        h1_nn
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hα_muPsi hη₁_pos.le] :
          1 - η₁ * μ_ψ ≤ 1 - α * η₁)
        h2_nn
      dsimp only [B] at *
      linarith only [hlem5, h1, h2]
    have hP_succ : Ppot (t + 1) ≤ wP * (1 - α * η₁) * (A t + B t) +
        wP * (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ϕ ^ 3) +
            L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c_ϕ ^ 2) +
            (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ψ ^ 3) +
              L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * c_ψ ^ 2))) *
          (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) + wP * (24 * M ^ 2 * η₁ ^ 2) := by
      have hsum := mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) hwP_pos.le
      dsimp only [Ppot]
      linarith only [hsum]
    have h_err_AB : (η₀ / (γ : ℝ) ^ 2) * ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P)) ≤
        wP * (η₁ * α / 2) * (A t + B t) := by
      have hy_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hz_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hAB : (∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) ≤ A t + B t := by
        dsimp only [A, B]
        linarith only [hy_nn, hz_nn]
      have hcoeff : wP * (η₁ * α / 2) = η₀ / (γ : ℝ) ^ 2 := by
        dsimp only [wP]
        field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left hAB (by positivity)
    have h_pot_decay : wP * (1 - α * η₁) * (A t + B t) + wP * (η₁ * α / 2) * (A t + B t) =
        (1 - η₁ * α / 2) * Ppot t := by
      dsimp only [Ppot]
      ring
    have h_beta_P : (1 - η₁ * α / 2) * Ppot t ≤ (1 - β) * Ppot t :=
      mul_le_mul_of_nonneg_right (by linarith only [min_le_left (η₁ * α / 2) (η₀ / 2)])
        (hPpot_nn t)
    have h_beta_grad : -(η₀ / 2) * (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) ≤
        -β * (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) := by
      have h1 : β ≤ η₀ / 2 := min_le_right _ _
      have hnn : 0 ≤ ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith only [h1, hnn]
    have h_G_cancel : (wP * (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ϕ ^ 3) +
          L_ϕyx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c_ϕ ^ 2) +
          (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c_ψ ^ 3) +
            L_ψzx ^ 2 * η₀ ^ 2 / (η₁ * μ_ψ ^ 3 * (γ : ℝ) ^ 2 * c_ψ ^ 2))) - η₀ / 4) *
        (∫ ω, ‖(s (t + 1) ω).grad‖ ^ 2 ∂P) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hG_coeff)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have h_noise_eq : wP * (24 * M ^ 2 * η₁ ^ 2) = 48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α) := by
      dsimp only [wP]
      field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']
      ring
    linarith only [hE_desc, hP_succ, h_err_AB, h_pot_decay, h_beta_P, h_beta_grad, h_G_cancel,
      h_noise_eq]
  let V : ℕ → ℝ := fun t ↦ (∫ ω, moreauApprox γ Φ Ψ (s t ω).x ∂P) + Ppot t
  have h_sum_step : β * ∑ t ∈ Finset.range T,
      (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) ≤
      (V 0 - V T) + (T : ℝ) * (48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α)) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ h_step t
    have htel : ∑ t ∈ Finset.range T, (V t - V (t + 1)) = V 0 - V T :=
      Finset.sum_range_sub' V T
    have hL : β * ∑ t ∈ Finset.range T, (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) =
        ∑ t ∈ Finset.range T, β * (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) :=
      Finset.mul_sum _ _ _
    have hR : ∑ t ∈ Finset.range T, (V t - V (t + 1) + 48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α)) =
        (V 0 - V T) + (T : ℝ) * (48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α)) := by
      rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hL.symm ▸ hR.symm ▸ hsum
  have hV0_eq : V 0 = moreauApprox γ Φ Ψ x₀ +
      smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ := by
    have hF0 : ∫ ω, moreauApprox γ Φ Ψ (s 0 ω).x ∂P = moreauApprox γ Φ Ψ x₀ := by
      have hcon : (fun ω ↦ moreauApprox γ Φ Ψ (s 0 ω).x) = fun _ ↦ moreauApprox γ Φ Ψ x₀ :=
        funext fun ω ↦ by simp only [s, smagIter_zero]
      rw [hcon, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hP0_eq : Ppot 0 =
        smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ := by
      rw [smagP0_def]
      dsimp only [Ppot, wP, A, B]
      ring
    dsimp only [V]
    rw [hF0, hP0_eq]
  have hVT_ge : F_star ≤ V T := by
    have hFT_int := integrable_moreauApprox_smagIter hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀
      hy₀ hz₀ T
    have hlb : F_star ≤ ∫ ω, moreauApprox γ Φ Ψ (s T ω).x ∂P := by
      have hm := integral_mono (integrable_const F_star) hFT_int fun ω ↦ hAss.hF_lb (s T ω).x
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    dsimp only [V]
    linarith only [hlb, hPpot_nn T]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have h_avg_P : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) ≤
      (moreauApprox γ Φ Ψ x₀ - F_star +
          smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) /
        (β * (T : ℝ)) +
      48 * η₀ * η₁ * M ^ 2 / (β * (γ : ℝ) ^ 2 * α) := by
    have h1 : β * (T : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P)) =
        β * ∑ t ∈ Finset.range T,
          (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P) := by
      field_simp [hT_pos.ne']
    have h2 : V 0 - V T ≤ moreauApprox γ Φ Ψ x₀ - F_star +
        smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ := by
      linarith only [hV0_eq, hVT_ge]
    have h3 : β * (T : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P)) ≤
        (moreauApprox γ Φ Ψ x₀ - F_star +
            smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) +
          (T : ℝ) * (48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α)) := by
      linarith only [h1, h2, h_sum_step]
    have h4 := div_le_div_of_nonneg_right h3 (mul_pos hβ_pos hT_pos).le
    rw [mul_div_cancel_left₀ _ (mul_pos hβ_pos hT_pos).ne', add_div] at h4
    have h_noise_simp : (T : ℝ) * (48 * η₀ * η₁ * M ^ 2 / ((γ : ℝ) ^ 2 * α)) / (β * (T : ℝ)) =
        48 * η₀ * η₁ * M ^ 2 / (β * (γ : ℝ) ^ 2 * α) := by
      field_simp [hT_pos.ne', hβ_pos.ne', hγ'.ne', hα_pos.ne']
    rwa [h_noise_simp] at h4
  have h_pt_nu : ∀ t : ℕ, νbar *
      ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
        (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P)) ≤
      Ppot t + ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P := fun t ↦ by
    have hx_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hx2_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hg_nn : 0 ≤ ∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hy_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).y - yStar (pΦ (s t ω).x)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hz_nn : 0 ≤ ∫ ω, ‖(s (t + 1) ω).z - zStar (pΨ (s t ω).x)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hν_le_wP hx_nn
    have h2 := mul_le_mul_of_nonneg_right hν_le_wP hx2_nn
    have h3 := mul_le_mul_of_nonneg_right hν_le1 hg_nn
    rw [one_mul] at h3
    dsimp only [Ppot, A, B]
    nlinarith only [h1, h2, h3, mul_nonneg hwP_pos.le hy_nn, mul_nonneg hwP_pos.le hz_nn]
  have h_avg_bound :
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ h_pt_nu t
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hT_pos.le)
    rw [← mul_assoc, mul_comm (T : ℝ)⁻¹ νbar, mul_assoc] at hmul
    have hdiv := div_le_div_of_nonneg_right (hmul.trans h_avg_P) hν_pos.le
    rw [mul_comm νbar _, mul_div_cancel_right₀ _ hν_pos.ne', add_div] at hdiv
    have hd1 : (moreauApprox γ Φ Ψ x₀ - F_star +
          smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) /
          (β * (T : ℝ)) / νbar =
        (moreauApprox γ Φ Ψ x₀ - F_star +
          smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) /
          (νbar * β * (T : ℝ)) := by ring
    have hd2 : 48 * η₀ * η₁ * M ^ 2 / (β * (γ : ℝ) ^ 2 * α) / νbar =
        48 * η₀ * η₁ * M ^ 2 / (νbar * β * (γ : ℝ) ^ 2 * α) := by ring
    rw [hd1, hd2] at hdiv
    linarith only [hdiv, h_init, h_noise]
  let fPhi : ℕ → Ω → ℝ := fun t ω ↦ ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2
  let fPsi : ℕ → Ω → ℝ := fun t ω ↦ ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2
  let fGrad : ℕ → Ω → ℝ := fun t ω ↦ ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2
  have hpΦ_cont := continuous_proximalMap_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ
  have hpΨ_cont := continuous_proximalMap_of_isWeaklyConvex hΨ_wc hΨ_cont hγ hγψ
  have hgrad_cont : Continuous (moreauApproxGrad γ Φ Ψ) := by
    rw [show moreauApproxGrad γ Φ Ψ = fun x ↦ (γ : ℝ)⁻¹ • (pΨ x - pΦ x) from
      funext fun x ↦ moreauApproxGrad_def γ Φ Ψ x]
    exact continuous_const.smul (hpΨ_cont.sub hpΦ_cont)
  have hfPhi_meas : ∀ k : Fin T, AEMeasurable (fPhi k.1) P := fun k ↦
    ((continuous_norm.pow 2).measurable.comp_aemeasurable
      ((integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ (k.1 + 1)).2.2.2.2.2.1.sub
        (hpΦ_cont.measurable.comp_aemeasurable
          (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).2.2.2.2.1)))
  have hfPsi_meas : ∀ k : Fin T, AEMeasurable (fPsi k.1) P := fun k ↦
    ((continuous_norm.pow 2).measurable.comp_aemeasurable
      ((integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀
          (k.1 + 1)).2.2.2.2.2.2.1.sub
        (hpΨ_cont.measurable.comp_aemeasurable
          (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).2.2.2.2.1)))
  have hfGrad_meas : ∀ k : Fin T, AEMeasurable (fGrad k.1) P := fun k ↦
    ((continuous_norm.pow 2).comp hgrad_cont).measurable.comp_aemeasurable
      (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).2.2.2.2.1
  have hfPhi_int : ∀ k : Fin T, Integrable (fPhi k.1) P := fun k ↦
    (integrable_dmax_step_terms hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).1
  have hfPsi_int : ∀ k : Fin T, Integrable (fPsi k.1) P := fun k ↦
    (integrable_dmax_step_terms hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).2.2.1
  have hfGrad_int : ∀ k : Fin T, Integrable (fGrad k.1) P := fun k ↦
    (integrable_dmax_step_terms hAss hγ hγϕ hγψ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).2.2.2.2
  have hprod_Phi_int := integrable_prod_unifFinMeasure hfPhi_meas hfPhi_int
  have hprod_Psi_int := integrable_prod_unifFinMeasure hfPsi_meas hfPsi_int
  have hprod_Grad_int := integrable_prod_unifFinMeasure hfGrad_meas hfGrad_int
  have hprod_PhiPsi_int :
      Integrable (fun p : Ω × Fin T ↦ fPhi p.2.1 p.1 + fPsi p.2.1 p.1)
        (P.prod (unifFinMeasure T)) :=
    hprod_Phi_int.add hprod_Psi_int
  have hprod_sum_eq :
      (∫ p : Ω × Fin T, (fPhi p.2.1 p.1 + fPsi p.2.1 p.1 + fGrad p.2.1 p.1)
        ∂(P.prod (unifFinMeasure T))) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, fPhi t ω ∂P) + (∫ ω, fPsi t ω ∂P) + (∫ ω, fGrad t ω ∂P)) := by
    rw [integral_add hprod_PhiPsi_int hprod_Grad_int,
      integral_add hprod_Phi_int hprod_Psi_int,
      integral_prod_unifFinMeasure hfPhi_meas hfPhi_int,
      integral_prod_unifFinMeasure hfPsi_meas hfPsi_int,
      integral_prod_unifFinMeasure hfGrad_meas hfGrad_int,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, fPhi t ω ∂P) T,
      Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, fPsi t ω ∂P) T,
      Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, fGrad t ω ∂P) T,
      ← mul_add, ← mul_add, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hprod_bound :
      (∫ p : Ω × Fin T, (fPhi p.2.1 p.1 + fPsi p.2.1 p.1 + fGrad p.2.1 p.1)
        ∂(P.prod (unifFinMeasure T))) ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) :=
    hprod_sum_eq.symm ▸ h_avg_bound
  have hPhi_nn : 0 ≤ ∫ p : Ω × Fin T, fPhi p.2.1 p.1 ∂(P.prod (unifFinMeasure T)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hPsi_nn : 0 ≤ ∫ p : Ω × Fin T, fPsi p.2.1 p.1 ∂(P.prod (unifFinMeasure T)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hGrad_nn : 0 ≤ ∫ p : Ω × Fin T, fGrad p.2.1 p.1 ∂(P.prod (unifFinMeasure T)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_split_val :
      (∫ p : Ω × Fin T, (fPhi p.2.1 p.1 + fPsi p.2.1 p.1 + fGrad p.2.1 p.1)
          ∂(P.prod (unifFinMeasure T))) =
        (∫ p : Ω × Fin T, fPhi p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) +
          (∫ p : Ω × Fin T, fPsi p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) +
          (∫ p : Ω × Fin T, fGrad p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) := by
    rw [integral_add hprod_PhiPsi_int hprod_Grad_int,
      integral_add hprod_Phi_int hprod_Psi_int]
  have hbd_Grad :
      (∫ p : Ω × Fin T, fGrad p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) := by
    linarith only [hprod_bound, h_split_val, hPhi_nn, hPsi_nn]
  have hmin1 : min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ≤ ε ^ 2 / 4 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 ((γ : ℝ)⁻¹ ^ 2))
      (by positivity : 0 ≤ ε ^ 2 / 4)
  have hbd_Phi :
      (∫ p : Ω × Fin T, fPhi p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) ≤ ε ^ 2 / 4 := by
    linarith only [hprod_bound, h_split_val, hPsi_nn, hGrad_nn, hmin1]
  have hbd_Psi :
      (∫ p : Ω × Fin T, fPsi p.2.1 p.1 ∂(P.prod (unifFinMeasure T))) ≤ ε ^ 2 / 4 := by
    linarith only [hprod_bound, h_split_val, hPhi_nn, hGrad_nn, hmin1]
  have hx_prod_meas : AEMeasurable (fun p : Ω × Fin T ↦ (s p.2.1 p.1).x)
      (P.prod (unifFinMeasure T)) :=
    aemeasurable_prod_fin (f := fun (k : Fin T) ω ↦ (s k.1 ω).x) fun k ↦
      (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ k.1).2.2.2.2.1
  have hxPhi_prod_meas : AEMeasurable (fun p : Ω × Fin T ↦ (s (p.2.1 + 1) p.1).xPhi)
      (P.prod (unifFinMeasure T)) :=
    aemeasurable_prod_fin (f := fun (k : Fin T) ω ↦ (s (k.1 + 1) ω).xPhi) fun k ↦
      (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ (k.1 + 1)).2.2.2.2.2.1
  have hxPsi_prod_meas : AEMeasurable (fun p : Ω × Fin T ↦ (s (p.2.1 + 1) p.1).xPsi)
      (P.prod (unifFinMeasure T)) :=
    aemeasurable_prod_fin (f := fun (k : Fin T) ω ↦ (s (k.1 + 1) ω).xPsi) fun k ↦
      (integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ (k.1 + 1)).2.2.2.2.2.2.1
  have hcrit_Phi := isNearlyEpsCritical_of_moreau_bound (P.prod (unifFinMeasure T))
    hΦ_wc hΨ_wc hΦ_cont hΨ_cont hγ hγϕ hγψ hε hx_prod_meas hxPhi_prod_meas
    hprod_Grad_int hbd_Grad (Or.inl ⟨hprod_Phi_int, hbd_Phi⟩)
  have hcrit_Psi := isNearlyEpsCritical_of_moreau_bound (P.prod (unifFinMeasure T))
    hΦ_wc hΨ_wc hΦ_cont hΨ_cont hγ hγϕ hγψ hε hx_prod_meas hxPsi_prod_meas
    hprod_Grad_int hbd_Grad (Or.inr ⟨hprod_Psi_int, hbd_Psi⟩)
  exact ⟨h_avg_bound, hprod_bound, hcrit_Phi, hcrit_Psi⟩

end TelescopingCore

end Papers.arxiv_2405_18577

end
