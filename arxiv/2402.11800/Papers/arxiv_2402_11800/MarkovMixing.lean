module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v1), https://arxiv.org/abs/2402.11800v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Markov Conditional-Expectation Mixing Lift and $L^2$ Closure

Measurability, square-integrability propagation, and the conditional-expectation mixing inequality
used in delayed stochastic approximation under Markovian sampling (`arXiv:2402.11800v1`,
Appendix A `eq:mixingEq` and Appendix B):

1. **Measurability and $L^2$ propagation**:
   `stronglyMeasurable_comp_op`, `integrable_op_norm_sq`, `stronglyMeasurable_comp_meanOp`,
   `integrable_norm_of_sq`, `integrable_add_smul_norm_sq`.
2. **Conditional-expectation mixing lift**:
   `markov_inner_mixing_le` lifts `TauCeti.Probability.IsMarkovChain.condExp_add` and
   `IsMixingTime` from deterministic vectors to random `ℱ s`-measurable $L^2$ vectors via
   simple-function approximation, bounded truncation, and dominated convergence.

## Main declarations

* `stronglyMeasurable_comp_op`, `integrable_op_norm_sq`, `stronglyMeasurable_comp_meanOp`,
  `integrable_norm_of_sq`, `integrable_add_smul_norm_sq`, `markov_inner_mixing_le`.

## Source correspondence

* `main.tex` (`arXiv:2402.11800v1`):
  * Appendix A: `markov_inner_mixing_le`.
  * Appendices B.1–B.3: adaptedness, Bochner integrability, and `L²` closure lemmas supporting
    Theorems 1–3.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

section NormedMeas

variable {E Ω O : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Composition `ω ↦ g (Θ ω) (o t ω)` is strongly measurable with respect to `ℱ (max s t)`
whenever `Θ` is strongly `ℱ s`-measurable, `g θ` is strongly measurable for each `θ`, and
`g(·, y)` is Lipschitz uniformly in `y`. -/
theorem stronglyMeasurable_comp_op {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {s t : ℕ} {Θ : Ω → E}
    (hΘ : StronglyMeasurable[ℱ s] Θ) :
    StronglyMeasurable[ℱ (max s t)] (fun ω => g (Θ ω) (o t ω)) := by
  let k := max s t
  have hk_s : ℱ s ≤ ℱ k := ℱ.mono (le_max_left s t)
  have hk_t : ℱ t ≤ ℱ k := ℱ.mono (le_max_right s t)
  let seq : ℕ → Ω → E := fun n ω => g (hΘ.approx n ω) (o t ω)
  have hseq : ∀ n, StronglyMeasurable[ℱ k] (seq n) := by
    intro n
    let sf : @SimpleFunc Ω (ℱ s) E := hΘ.approx n
    let sfFn : Ω → E := sf
    have hsf_eq : seq n =
        ∑ θ ∈ @SimpleFunc.range Ω E (ℱ s) sf,
          (sfFn ⁻¹' {θ}).indicator (fun ω => g θ (o t ω)) := by
      ext ω
      dsimp only [seq]
      rw [Finset.sum_apply, Finset.sum_eq_single (sfFn ω)]
      · simp [sfFn, sf]
      · intro θ _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (@SimpleFunc.mem_range_self Ω E (ℱ s) sf ω))
    rw [hsf_eq]
    refine Finset.stronglyMeasurable_sum _ fun θ _ => ?_
    have hset : MeasurableSet[ℱ k] (sfFn ⁻¹' {θ}) :=
      hk_s _ (@SimpleFunc.measurableSet_preimage _ E (ℱ s) sf {θ})
    have hot : Measurable[ℱ k, inferInstance] (o t) := (ho t).mono hk_t le_rfl
    exact ((hg_meas θ).comp_measurable hot).indicator hset
  refine stronglyMeasurable_of_tendsto atTop hseq (tendsto_pi_nhds.mpr fun ω => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => hg.2.2.1 (hΘ.approx n ω) (Θ ω) (o t ω)) ?_
  simpa only [mul_zero] using
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hΘ.tendsto_approx ω)).const_mul L)

/-- If `Θ` is strongly measurable and `‖Θ‖²` is integrable, then `‖g(Θ ω, o t ω)‖²` is
integrable. -/
theorem integrable_op_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {s t : ℕ} {Θ : Ω → E} (hΘ : StronglyMeasurable[ℱ s] Θ)
    (hΘ_sq : Integrable (fun ω => ‖Θ ω‖ ^ 2) P) :
    Integrable (fun ω => ‖g (Θ ω) (o t ω)‖ ^ 2) P := by
  have hm : StronglyMeasurable (fun ω => g (Θ ω) (o t ω)) :=
    (stronglyMeasurable_comp_op ho hg hg_meas hΘ).mono (ℱ.le _)
  refine Integrable.mono'
    ((hΘ_sq.const_mul (2 * L ^ 2)).add (integrable_const (2 * L ^ 2 * σ ^ 2)))
    (hm.norm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖g (Θ ω) (o t ω)‖ ^ 2 ≤ 2 * L ^ 2 * (‖Θ ω‖ ^ 2 + σ ^ 2) :=
          norm_op_sq_le hg (Θ ω) (o t ω)
      _ = 2 * L ^ 2 * ‖Θ ω‖ ^ 2 + 2 * L ^ 2 * σ ^ 2 := by ring

/-- `meanOp g π (Θ ω)` is strongly `ℱ s`-measurable whenever `Θ` is strongly `ℱ s`-measurable. -/
theorem stronglyMeasurable_comp_meanOp [NormedSpace ℝ E] {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {s : ℕ} {ℱ : Filtration ℕ mΩ} {Θ : Ω → E}
    (hΘ : StronglyMeasurable[ℱ s] Θ) :
    StronglyMeasurable[ℱ s] (fun ω => meanOp g π (Θ ω)) := by
  have hcont : Continuous (meanOp g π) := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / L, div_pos hε hg.1, fun {θ'} hdist => ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖meanOp g π θ' - meanOp g π θ‖ ≤ L * ‖θ' - θ‖ :=
          norm_meanOp_sub_le hg hg_meas θ' θ
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hg.1
      _ = ε := mul_div_cancel₀ ε hg.1.ne'
  exact hcont.comp_stronglyMeasurable hΘ

/-- If `‖X‖²` is integrable on a finite measure space, then `‖X‖` is integrable. -/
theorem integrable_norm_of_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hX_m : AEStronglyMeasurable X P) (hX_sq : Integrable (fun ω => ‖X ω‖ ^ 2) P) :
    Integrable (fun ω => ‖X ω‖) P := by
  refine Integrable.mono' (hX_sq.add (integrable_const (1 : ℝ))) hX_m.norm ?_
  exact Eventually.of_forall fun ω => by
    simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖X ω‖ - 1)]

/-- `‖X + α • Y‖²` is integrable whenever `X` and `Y` are strongly measurable with square-integrable
norms. -/
theorem integrable_add_smul_norm_sq [NormedSpace ℝ E] {P : Measure Ω} {α : ℝ} {X Y : Ω → E}
    (hXm : StronglyMeasurable X) (hYm : StronglyMeasurable Y)
    (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P) (hY : Integrable (fun ω => ‖Y ω‖ ^ 2) P) :
    Integrable (fun ω => ‖X ω + α • Y ω‖ ^ 2) P := by
  have hm : StronglyMeasurable (fun ω => ‖X ω + α • Y ω‖ ^ 2) :=
    (hXm.add (hYm.const_smul α)).norm.pow 2
  refine Integrable.mono' ((hX.const_mul 2).add (hY.const_mul (2 * α ^ 2)))
    hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖X ω + α • Y ω‖ ≤ ‖X ω‖ + |α| * ‖Y ω‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (X ω) (α • Y ω)
    have hsq : ‖X ω + α • Y ω‖ ^ 2 ≤ (‖X ω‖ + |α| * ‖Y ω‖) ^ 2 := by
      nlinarith [norm_nonneg (X ω + α • Y ω), norm_nonneg (X ω), norm_nonneg (Y ω), abs_nonneg α]
    have h2 : (‖X ω‖ + |α| * ‖Y ω‖) ^ 2 ≤ 2 * ‖X ω‖ ^ 2 + 2 * α ^ 2 * ‖Y ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖X ω‖ - |α| * ‖Y ω‖), sq_abs α]
    exact hsq.trans h2

end NormedMeas

section MarkovLift

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Constant-value step for `markov_inner_mixing_le`: for deterministic vectors `v, θ : E` and
an `ℱ s`-measurable event `A`, conditioning `o (s + k)` on `ℱ s` yields the mixing bound. -/
private lemma markov_setIntegral_const_mixing_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix s k : ℕ} (hMix : IsMixingTime g κ π α τMix) (hk : τMix ≤ k)
    (v θ : E) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, ⟪v, g θ (o (s + k) ω) - meanOp g π θ⟫_ℝ ∂P ≤
      α * ∫ _ in A, ‖v‖ * (‖θ‖ + 1) ∂P := by
  let f : O → ℝ := fun y => ⟪v, g θ y - meanOp g π θ⟫_ℝ
  have hf_sm : StronglyMeasurable f :=
    (innerSL ℝ v).continuous.comp_stronglyMeasurable ((hg_meas θ).sub stronglyMeasurable_const)
  have hf_meas : Measurable f := hf_sm.measurable
  have hbg : ∀ y : O, ‖g θ y - meanOp g π θ‖ ≤ 2 * L * (‖θ‖ + σ) := fun y => by
    calc ‖g θ y - meanOp g π θ‖ ≤ ‖g θ y‖ + ‖meanOp g π θ‖ := norm_sub_le _ _
      _ ≤ L * (‖θ‖ + σ) + L * (‖θ‖ + σ) := add_le_add (hg.2.2.2 θ y) (norm_meanOp_le hg θ)
      _ = 2 * L * (‖θ‖ + σ) := by ring
  have hf_bdd : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C :=
    ⟨‖v‖ * (2 * L * (‖θ‖ + σ)), fun y =>
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hbg y) (norm_nonneg v))⟩
  have hce := hMC.condExp_add s k hf_meas hf_bdd
  have hf_int : Integrable (fun ω => f (o (s + k) ω)) P :=
    ⟨(hf_sm.comp_measurable ((hMC.adapted (s + k)).mono (ℱ.le _) le_rfl)).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω => hf_bdd.choose_spec (o (s + k) ω))⟩
  have hset_eq : ∫ ω in A, f (o (s + k) ω) ∂P =
      ∫ ω in A, ∫ y, f y ∂(κ ^ k) (o s ω) ∂P := by
    calc ∫ ω in A, f (o (s + k) ω) ∂P
        = ∫ ω in A, (P[fun ω => f (o (s + k) ω) | ℱ s]) ω ∂P :=
          (setIntegral_condExp (ℱ.le s) hf_int hA).symm
      _ = ∫ ω in A, ∫ y, f y ∂(κ ^ k) (o s ω) ∂P :=
          setIntegral_congr_ae (ℱ.le s A hA) (hce.mono fun ω hω _ => hω)
  have hpt : ∀ ω : Ω, ∫ y, f y ∂(κ ^ k) (o s ω) ≤ α * (‖v‖ * (‖θ‖ + 1)) := by
    intro ω
    have hi : Integrable (fun y => g θ y - meanOp g π θ) ((κ ^ k) (o s ω)) :=
      (integrable_op hg hg_meas _ θ).sub (integrable_const _)
    have hcomm : ∫ y, f y ∂(κ ^ k) (o s ω) =
        ⟪v, condExpKernelOp g κ k θ (o s ω) - meanOp g π θ⟫_ℝ := by
      change ∫ y, (innerSL ℝ v) (g θ y - meanOp g π θ) ∂(κ ^ k) (o s ω) = _
      rw [(innerSL ℝ v).integral_comp_comm hi,
        integral_sub (integrable_op hg hg_meas _ θ) (integrable_const _)]
      simp only [condExpKernelOp_def, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      rfl
    rw [hcomm]
    calc ⟪v, condExpKernelOp g κ k θ (o s ω) - meanOp g π θ⟫_ℝ
        ≤ ‖v‖ * ‖condExpKernelOp g κ k θ (o s ω) - meanOp g π θ‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖v‖ * (α * (‖θ‖ + 1)) :=
          mul_le_mul_of_nonneg_left (hMix θ (o s ω) k hk) (norm_nonneg v)
      _ = α * (‖v‖ * (‖θ‖ + 1)) := by ring
  have hintL : IntegrableOn (fun ω => ∫ y, f y ∂(κ ^ k) (o s ω)) A P := by
    refine Integrable.integrableOn
      ⟨?_, .of_bounded (C := hf_bdd.choose) (Eventually.of_forall fun ω => ?_)⟩
    · exact (hf_sm.integral_kernel.comp_measurable
        ((hMC.adapted s).mono (ℱ.le _) le_rfl)).aestronglyMeasurable
    · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y =>
        hf_bdd.choose_spec y)).trans_eq (by simp)
  have hintR : IntegrableOn (fun _ : Ω => α * (‖v‖ * (‖θ‖ + 1))) A P :=
    (integrable_const _).integrableOn
  calc ∫ ω in A, f (o (s + k) ω) ∂P
      = ∫ ω in A, ∫ y, f y ∂(κ ^ k) (o s ω) ∂P := hset_eq
    _ ≤ ∫ _ in A, α * (‖v‖ * (‖θ‖ + 1)) ∂P :=
        setIntegral_mono_on hintL hintR (ℱ.le s A hA) fun ω _ => hpt ω
    _ = α * ∫ _ in A, ‖v‖ * (‖θ‖ + 1) ∂P := by rw [← integral_const_mul]

/-- Simple-function step for `markov_inner_mixing_le`. -/
private lemma markov_simple_mixing_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix s k : ℕ} (hMix : IsMixingTime g κ π α τMix) (hk : τMix ≤ k)
    (Vsf Θsf : @SimpleFunc Ω (ℱ s) E) :
    ∫ ω, ⟪Vsf ω, g (Θsf ω) (o (s + k) ω) - meanOp g π (Θsf ω)⟫_ℝ ∂P ≤
      α * ∫ ω, ‖Vsf ω‖ * (‖Θsf ω‖ + 1) ∂P := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [integral_of_isEmpty]
  · obtain ⟨ω₀⟩ := hΩ
    let rV : Finset E := @SimpleFunc.range Ω E (ℱ s) Vsf
    let rΘ : Finset E := @SimpleFunc.range Ω E (ℱ s) Θsf
    let S : Finset (E × E) := rV ×ˢ rΘ
    let A : E × E → Set Ω := fun p => Vsf ⁻¹' {p.1} ∩ Θsf ⁻¹' {p.2}
    have hAm : ∀ p, MeasurableSet[ℱ s] (A p) := fun p =>
      (@SimpleFunc.measurableSet_preimage _ E (ℱ s) Vsf {p.1}).inter
        (@SimpleFunc.measurableSet_preimage _ E (ℱ s) Θsf {p.2})
    have hdisj : (S : Set (E × E)).PairwiseDisjoint A := by
      intro p _ q _ hpq
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      intro ω ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
      apply hpq
      ext
      · exact hp1.symm.trans hq1
      · exact hp2.symm.trans hq2
    have huniv : (⋃ p ∈ S, A p) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      refine ⟨(Vsf ω, Θsf ω), Finset.mem_product.mpr
        ⟨@SimpleFunc.mem_range_self _ _ (ℱ s) Vsf ω,
          @SimpleFunc.mem_range_self _ _ (ℱ s) Θsf ω⟩, rfl, rfl⟩
    let F : Ω → ℝ := fun ω => ⟪Vsf ω, g (Θsf ω) (o (s + k) ω) - meanOp g π (Θsf ω)⟫_ℝ
    let G : Ω → ℝ := fun ω => ‖Vsf ω‖ * (‖Θsf ω‖ + 1)
    have hV_sm : StronglyMeasurable[ℱ s] (fun ω => Vsf ω) :=
      @SimpleFunc.stronglyMeasurable _ _ (ℱ s) _ Vsf
    have hΘ_sm : StronglyMeasurable[ℱ s] (fun ω => Θsf ω) :=
      @SimpleFunc.stronglyMeasurable _ _ (ℱ s) _ Θsf
    have hFm : StronglyMeasurable F := by
      have hg1 :=
        (stronglyMeasurable_comp_op (t := s + k) hMC.adapted hg hg_meas hΘ_sm).mono (ℱ.le _)
      have hg2 := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π) hΘ_sm).mono (ℱ.le _)
      exact StronglyMeasurable.inner (hV_sm.mono (ℱ.le _)) (hg1.sub hg2)
    have hGm : StronglyMeasurable G :=
      (hV_sm.mono (ℱ.le _)).norm.mul ((hΘ_sm.mono (ℱ.le _)).norm.add stronglyMeasurable_const)
    let Mv : ℝ := rV.sup' ⟨Vsf ω₀, @SimpleFunc.mem_range_self _ _ (ℱ s) Vsf ω₀⟩ fun v => ‖v‖
    let Mθ : ℝ := rΘ.sup' ⟨Θsf ω₀, @SimpleFunc.mem_range_self _ _ (ℱ s) Θsf ω₀⟩ fun θ => ‖θ‖
    have hVb : ∀ ω, ‖Vsf ω‖ ≤ Mv := fun ω =>
      Finset.le_sup' (fun v => ‖v‖) (@SimpleFunc.mem_range_self _ _ (ℱ s) Vsf ω)
    have hΘb : ∀ ω, ‖Θsf ω‖ ≤ Mθ := fun ω =>
      Finset.le_sup' (fun θ => ‖θ‖) (@SimpleFunc.mem_range_self _ _ (ℱ s) Θsf ω)
    have hF_int : Integrable F P := by
      refine ⟨hFm.aestronglyMeasurable,
        .of_bounded (C := Mv * (2 * L * (Mθ + σ))) (Eventually.of_forall fun ω => ?_)⟩
      have h1 : ‖g (Θsf ω) (o (s + k) ω) - meanOp g π (Θsf ω)‖ ≤ 2 * L * (Mθ + σ) := by
        calc ‖g (Θsf ω) (o (s + k) ω) - meanOp g π (Θsf ω)‖
            ≤ ‖g (Θsf ω) (o (s + k) ω)‖ + ‖meanOp g π (Θsf ω)‖ := norm_sub_le _ _
          _ ≤ L * (‖Θsf ω‖ + σ) + L * (‖Θsf ω‖ + σ) :=
              add_le_add (hg.2.2.2 _ _) (norm_meanOp_le hg _)
          _ ≤ 2 * L * (Mθ + σ) := by nlinarith [hΘb ω, hg.1]
      calc ‖F ω‖ ≤ ‖Vsf ω‖ * ‖g (Θsf ω) (o (s + k) ω) - meanOp g π (Θsf ω)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ Mv * (2 * L * (Mθ + σ)) :=
            mul_le_mul (hVb ω) h1 (norm_nonneg _) (le_trans (norm_nonneg _) (hVb ω))
    have hG_int : Integrable G P := by
      refine ⟨hGm.aestronglyMeasurable, .of_bounded (C := Mv * (Mθ + 1))
        (Eventually.of_forall fun ω => ?_)⟩
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      exact mul_le_mul (hVb ω) (by gcongr; exact hΘb ω) (by positivity)
        (le_trans (norm_nonneg _) (hVb ω))
    have hF_eq : ∫ ω, F ω ∂P = ∑ p ∈ S, ∫ ω in A p, F ω ∂P := by
      rw [← setIntegral_univ (f := F) (μ := P), ← huniv]
      exact integral_biUnion_finset S (fun p _ => ℱ.le s _ (hAm p)) hdisj
        (fun _ _ => hF_int.integrableOn)
    have hG_eq : ∫ ω, G ω ∂P = ∑ p ∈ S, ∫ ω in A p, G ω ∂P := by
      rw [← setIntegral_univ (f := G) (μ := P), ← huniv]
      exact integral_biUnion_finset S (fun p _ => ℱ.le s _ (hAm p)) hdisj
        (fun _ _ => hG_int.integrableOn)
    rw [hF_eq, hG_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hFL : ∫ ω in A p, F ω ∂P =
        ∫ ω in A p, ⟪p.1, g p.2 (o (s + k) ω) - meanOp g π p.2⟫_ℝ ∂P := by
      refine setIntegral_congr_fun (ℱ.le s _ (hAm p)) fun ω hω => ?_
      simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [F, hω.1, hω.2]
    have hGL : ∫ ω in A p, G ω ∂P = ∫ _ in A p, ‖p.1‖ * (‖p.2‖ + 1) ∂P := by
      refine setIntegral_congr_fun (ℱ.le s _ (hAm p)) fun ω hω => ?_
      simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp [G, hω.1, hω.2]
    rw [hFL, hGL]
    exact markov_setIntegral_const_mixing_le hMC hg hg_meas hMix hk p.1 p.2 (hAm p)

/-- Bounded step for `markov_inner_mixing_le`. -/
private lemma markov_bounded_mixing_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix s k : ℕ} (hMix : IsMixingTime g κ π α τMix) (hk : τMix ≤ k)
    {V Θ : Ω → E} (hV : StronglyMeasurable[ℱ s] V) (hΘ : StronglyMeasurable[ℱ s] Θ)
    {C : ℝ} (hC : 0 ≤ C) (hVC : ∀ ω, ‖V ω‖ ≤ C) (hΘC : ∀ ω, ‖Θ ω‖ ≤ C) :
    ∫ ω, ⟪V ω, g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)⟫_ℝ ∂P ≤
      α * ∫ ω, ‖V ω‖ * (‖Θ ω‖ + 1) ∂P := by
  let Vn : ℕ → @SimpleFunc Ω (ℱ s) E := fun n => hV.approxBounded C n
  let Θn : ℕ → @SimpleFunc Ω (ℱ s) E := fun n => hΘ.approxBounded C n
  let Fn : ℕ → Ω → ℝ := fun n ω =>
    ⟪Vn n ω, g (Θn n ω) (o (s + k) ω) - meanOp g π (Θn n ω)⟫_ℝ
  let Gn : ℕ → Ω → ℝ := fun n ω => ‖Vn n ω‖ * (‖Θn n ω‖ + 1)
  let F : Ω → ℝ := fun ω => ⟪V ω, g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)⟫_ℝ
  let G : Ω → ℝ := fun ω => ‖V ω‖ * (‖Θ ω‖ + 1)
  have hFn_sm : ∀ n, AEStronglyMeasurable (Fn n) P := by
    intro n
    have hVsm : StronglyMeasurable[ℱ s] (fun ω => Vn n ω) :=
      @SimpleFunc.stronglyMeasurable _ _ (ℱ s) _ (Vn n)
    have hΘsm : StronglyMeasurable[ℱ s] (fun ω => Θn n ω) :=
      @SimpleFunc.stronglyMeasurable _ _ (ℱ s) _ (Θn n)
    have hg1 :=
      (stronglyMeasurable_comp_op (t := s + k) hMC.adapted hg hg_meas hΘsm).mono (ℱ.le _)
    have hg2 := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π) hΘsm).mono (ℱ.le _)
    exact (StronglyMeasurable.inner (hVsm.mono (ℱ.le _)) (hg1.sub hg2)).aestronglyMeasurable
  have hGn_sm : ∀ n, AEStronglyMeasurable (Gn n) P := by
    intro n
    have hVsm := (@SimpleFunc.stronglyMeasurable _ _ (ℱ s) _ (Vn n)).mono (ℱ.le s)
    have hΘsm := (@SimpleFunc.stronglyMeasurable _ _ (ℱ s) _ (Θn n)).mono (ℱ.le s)
    exact (hVsm.norm.mul (hΘsm.norm.add stronglyMeasurable_const)).aestronglyMeasurable
  have hFn_lim : ∀ᵐ ω ∂P, Tendsto (fun n => Fn n ω) atTop (𝓝 (F ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hVt := hV.tendsto_approxBounded_of_norm_le (hVC ω)
    have hΘt := hΘ.tendsto_approxBounded_of_norm_le (hΘC ω)
    refine Tendsto.inner hVt (Tendsto.sub ?_ ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => hg.2.2.1 (Θn n ω) (Θ ω) (o (s + k) ω)) ?_
      simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hΘt).const_mul L)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => norm_meanOp_sub_le hg hg_meas (Θn n ω) (Θ ω)) ?_
      simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hΘt).const_mul L)
  have hGn_lim : ∀ᵐ ω ∂P, Tendsto (fun n => Gn n ω) atTop (𝓝 (G ω)) := by
    refine Eventually.of_forall fun ω => ?_
    exact (hV.tendsto_approxBounded_of_norm_le (hVC ω)).norm.mul
      ((hΘ.tendsto_approxBounded_of_norm_le (hΘC ω)).norm.add tendsto_const_nhds)
  have hFn_bdd : ∀ n, ∀ᵐ ω ∂P, ‖Fn n ω‖ ≤ C * (2 * L * (C + σ)) := by
    intro n
    refine Eventually.of_forall fun ω => ?_
    have hVbn : ‖Vn n ω‖ ≤ C := hV.norm_approxBounded_le hC n ω
    have hΘbn : ‖Θn n ω‖ ≤ C := hΘ.norm_approxBounded_le hC n ω
    have hgb : ‖g (Θn n ω) (o (s + k) ω) - meanOp g π (Θn n ω)‖ ≤ 2 * L * (C + σ) := by
      calc ‖g (Θn n ω) (o (s + k) ω) - meanOp g π (Θn n ω)‖
          ≤ ‖g (Θn n ω) (o (s + k) ω)‖ + ‖meanOp g π (Θn n ω)‖ := norm_sub_le _ _
        _ ≤ L * (‖Θn n ω‖ + σ) + L * (‖Θn n ω‖ + σ) :=
            add_le_add (hg.2.2.2 _ _) (norm_meanOp_le hg _)
        _ ≤ 2 * L * (C + σ) := by nlinarith [hΘbn, hg.1]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hVbn hgb (norm_nonneg _) hC)
  have hGn_bdd : ∀ n, ∀ᵐ ω ∂P, ‖Gn n ω‖ ≤ C * (C + 1) := by
    intro n
    refine Eventually.of_forall fun ω => ?_
    have hVbn : ‖Vn n ω‖ ≤ C := hV.norm_approxBounded_le hC n ω
    have hΘbn : ‖Θn n ω‖ ≤ C := hΘ.norm_approxBounded_le hC n ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    exact mul_le_mul hVbn (by gcongr) (by positivity) hC
  have hF_ten : Tendsto (fun n => ∫ ω, Fn n ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C * (2 * L * (C + σ)))
      hFn_sm (integrable_const _) hFn_bdd hFn_lim
  have hG_ten : Tendsto (fun n => ∫ ω, Gn n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C * (C + 1))
      hGn_sm (integrable_const _) hGn_bdd hGn_lim
  refine le_of_tendsto_of_tendsto hF_ten (hG_ten.const_mul α) (Eventually.of_forall fun n => ?_)
  exact markov_simple_mixing_le hMC hg hg_meas hMix hk (Vn n) (Θn n)

/-- Markov conditional-expectation mixing lift: for any `τMix ≤ k` and any strongly
`ℱ s`-measurable `L²` vectors `V, Θ : Ω → E`, the expected inner product against the Markov
mixing error is integrable and bounded by `α * ∫ ω, ‖V ω‖ * (‖Θ ω‖ + 1) ∂P` (`eq:mixingEq`). -/
theorem markov_inner_mixing_le {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix s k : ℕ} (hMix : IsMixingTime g κ π α τMix) (hk : τMix ≤ k)
    {V Θ : Ω → E} (hV : StronglyMeasurable[ℱ s] V) (hΘ : StronglyMeasurable[ℱ s] Θ)
    (hV_sq : Integrable (fun ω => ‖V ω‖ ^ 2) P)
    (hΘ_sq : Integrable (fun ω => ‖Θ ω‖ ^ 2) P) :
    Integrable (fun ω => ⟪V ω, g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)⟫_ℝ) P ∧
      ∫ ω, ⟪V ω, g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)⟫_ℝ ∂P ≤
        α * ∫ ω, ‖V ω‖ * (‖Θ ω‖ + 1) ∂P := by
  let B : ℕ → Set Ω := fun n => {ω | ‖V ω‖ ≤ (n : ℝ) ∧ ‖Θ ω‖ ≤ (n : ℝ)}
  have hBm : ∀ n, MeasurableSet[ℱ s] (B n) := fun n =>
    (hV.norm.measurable measurableSet_Iic).inter (hΘ.norm.measurable measurableSet_Iic)
  let Vn : ℕ → Ω → E := fun n => (B n).indicator V
  let Θn : ℕ → Ω → E := fun n => (B n).indicator Θ
  have hVn_sm : ∀ n, StronglyMeasurable[ℱ s] (Vn n) := fun n => hV.indicator (hBm n)
  have hΘn_sm : ∀ n, StronglyMeasurable[ℱ s] (Θn n) := fun n => hΘ.indicator (hBm n)
  have hVn_bdd : ∀ n ω, ‖Vn n ω‖ ≤ (n : ℝ) := fun n ω => by
    by_cases h : ω ∈ B n
    · simp [Vn, h, h.1]
    · simp [Vn, h]
  have hΘn_bdd : ∀ n ω, ‖Θn n ω‖ ≤ (n : ℝ) := fun n ω => by
    by_cases h : ω ∈ B n
    · simp [Θn, h, h.2]
    · simp [Θn, h]
  have hVn_le : ∀ n ω, ‖Vn n ω‖ ≤ ‖V ω‖ := fun n ω => by
    by_cases h : ω ∈ B n <;> simp [Vn, h]
  have hΘn_le : ∀ n ω, ‖Θn n ω‖ ≤ ‖Θ ω‖ := fun n ω => by
    by_cases h : ω ∈ B n <;> simp [Θn, h]
  let F : Ω → ℝ := fun ω => ⟪V ω, g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)⟫_ℝ
  let G : Ω → ℝ := fun ω => ‖V ω‖ * (‖Θ ω‖ + 1)
  let Fn : ℕ → Ω → ℝ := fun n ω =>
    ⟪Vn n ω, g (Θn n ω) (o (s + k) ω) - meanOp g π (Θn n ω)⟫_ℝ
  let Gn : ℕ → Ω → ℝ := fun n ω => ‖Vn n ω‖ * (‖Θn n ω‖ + 1)
  have hF_sm : AEStronglyMeasurable F P := by
    have h1 := (stronglyMeasurable_comp_op (t := s + k) hMC.adapted hg hg_meas hΘ).mono (ℱ.le _)
    have h2 := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π) hΘ).mono (ℱ.le _)
    exact (StronglyMeasurable.inner (hV.mono (ℱ.le _)) (h1.sub h2)).aestronglyMeasurable
  have hFn_sm : ∀ n, AEStronglyMeasurable (Fn n) P := fun n => by
    have h1 :=
      (stronglyMeasurable_comp_op (t := s + k) hMC.adapted hg hg_meas (hΘn_sm n)).mono (ℱ.le _)
    have h2 := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π) (hΘn_sm n)).mono (ℱ.le _)
    exact (StronglyMeasurable.inner ((hVn_sm n).mono (ℱ.le _)) (h1.sub h2)).aestronglyMeasurable
  have hGn_sm : ∀ n, AEStronglyMeasurable (Gn n) P := fun n =>
    (((hVn_sm n).mono (ℱ.le _)).norm.mul
      (((hΘn_sm n).mono (ℱ.le _)).norm.add stronglyMeasurable_const)).aestronglyMeasurable
  let boundF : Ω → ℝ := fun ω =>
    L * ‖V ω‖ ^ 2 + 2 * L * ‖Θ ω‖ ^ 2 + 2 * L * σ ^ 2
  have hboundF_int : Integrable boundF P :=
    ((hV_sq.const_mul L).add (hΘ_sq.const_mul (2 * L))).add (integrable_const _)
  let boundG : Ω → ℝ := fun ω => ‖V ω‖ ^ 2 + ‖Θ ω‖ ^ 2 + 1
  have hboundG_int : Integrable boundG P := (hV_sq.add hΘ_sq).add (integrable_const _)
  have hF_int : Integrable F P := by
    refine Integrable.mono' hboundF_int hF_sm (Eventually.of_forall fun ω => ?_)
    have h1 : ‖g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)‖ ≤ 2 * L * (‖Θ ω‖ + σ) := by
      calc ‖g (Θ ω) (o (s + k) ω) - meanOp g π (Θ ω)‖
          ≤ ‖g (Θ ω) (o (s + k) ω)‖ + ‖meanOp g π (Θ ω)‖ := norm_sub_le _ _
        _ ≤ L * (‖Θ ω‖ + σ) + L * (‖Θ ω‖ + σ) :=
            add_le_add (hg.2.2.2 _ _) (norm_meanOp_le hg _)
        _ = 2 * L * (‖Θ ω‖ + σ) := by ring
    have h2 : ‖F ω‖ ≤ ‖V ω‖ * (2 * L * (‖Θ ω‖ + σ)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    have h3 : ‖V ω‖ * (2 * L * (‖Θ ω‖ + σ)) ≤ boundF ω := by
      dsimp [boundF]
      nlinarith [hg.1, sq_nonneg (‖V ω‖ - (‖Θ ω‖ + σ)), sq_nonneg (‖Θ ω‖ - σ)]
    exact h2.trans h3
  have hFn_bdd : ∀ n, ∀ᵐ ω ∂P, ‖Fn n ω‖ ≤ boundF ω := fun n =>
    Eventually.of_forall fun ω => by
      have h1 : ‖g (Θn n ω) (o (s + k) ω) - meanOp g π (Θn n ω)‖ ≤ 2 * L * (‖Θ ω‖ + σ) := by
        calc ‖g (Θn n ω) (o (s + k) ω) - meanOp g π (Θn n ω)‖
            ≤ ‖g (Θn n ω) (o (s + k) ω)‖ + ‖meanOp g π (Θn n ω)‖ := norm_sub_le _ _
          _ ≤ L * (‖Θn n ω‖ + σ) + L * (‖Θn n ω‖ + σ) :=
              add_le_add (hg.2.2.2 _ _) (norm_meanOp_le hg _)
          _ ≤ 2 * L * (‖Θ ω‖ + σ) := by nlinarith [hΘn_le n ω, hg.1]
      have h2 : ‖Fn n ω‖ ≤ ‖Vn n ω‖ * (2 * L * (‖Θ ω‖ + σ)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      have h3 : ‖Vn n ω‖ * (2 * L * (‖Θ ω‖ + σ)) ≤ ‖V ω‖ * (2 * L * (‖Θ ω‖ + σ)) :=
        mul_le_mul_of_nonneg_right (hVn_le n ω) (mul_nonneg (mul_nonneg zero_le_two hg.1.le)
          (add_nonneg (norm_nonneg _) hg.2.1.le))
      have h4 : ‖V ω‖ * (2 * L * (‖Θ ω‖ + σ)) ≤ boundF ω := by
        dsimp [boundF]
        nlinarith [hg.1, sq_nonneg (‖V ω‖ - (‖Θ ω‖ + σ)), sq_nonneg (‖Θ ω‖ - σ)]
      exact h2.trans (h3.trans h4)
  have hGn_bdd : ∀ n, ∀ᵐ ω ∂P, ‖Gn n ω‖ ≤ boundG ω := fun n =>
    Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      have h1 : Gn n ω ≤ ‖V ω‖ * (‖Θ ω‖ + 1) :=
        mul_le_mul (hVn_le n ω) (by gcongr; exact hΘn_le n ω) (by positivity) (norm_nonneg _)
      dsimp [boundG] at *
      nlinarith [sq_nonneg (‖V ω‖ - (‖Θ ω‖ + 1)), sq_nonneg (‖Θ ω‖ - 1)]
  have hFn_lim : ∀ᵐ ω ∂P, Tendsto (fun n => Fn n ω) atTop (𝓝 (F ω)) := by
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖V ω‖ ‖Θ ω‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hmem : ω ∈ B n := by
      have hn' : max ‖V ω‖ ‖Θ ω‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      exact ⟨(le_max_left _ _).trans hn', (le_max_right _ _).trans hn'⟩
    simp [Fn, F, Vn, Θn, hmem]
  have hGn_lim : ∀ᵐ ω ∂P, Tendsto (fun n => Gn n ω) atTop (𝓝 (G ω)) := by
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖V ω‖ ‖Θ ω‖)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have hmem : ω ∈ B n := by
      have hn' : max ‖V ω‖ ‖Θ ω‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      exact ⟨(le_max_left _ _).trans hn', (le_max_right _ _).trans hn'⟩
    simp [Gn, G, Vn, Θn, hmem]
  have hF_ten : Tendsto (fun n => ∫ ω, Fn n ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) :=
    tendsto_integral_of_dominated_convergence boundF hFn_sm hboundF_int hFn_bdd hFn_lim
  have hG_ten : Tendsto (fun n => ∫ ω, Gn n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) :=
    tendsto_integral_of_dominated_convergence boundG hGn_sm hboundG_int hGn_bdd hGn_lim
  refine ⟨hF_int, le_of_tendsto_of_tendsto hF_ten (hG_ten.const_mul α)
    (Eventually.of_forall fun n => ?_)⟩
  exact markov_bounded_mixing_le hMC hg hg_meas hMix hk (hVn_sm n) (hΘn_sm n)
    (Nat.cast_nonneg n) (hVn_bdd n) (hΘn_bdd n)

end MarkovLift

end Papers.arxiv_2402_11800
