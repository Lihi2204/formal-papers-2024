module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Pareto
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Intended-Domain Witnesses Across All Theorem 1 Regimes

Constructs explicit, non-degenerate probability-space realizations satisfying all hypotheses of
Theorem 1 (`\label{them1}`) and `phaseDiagram_classification` across the Gaussian and Normal
Variance Mixture regimes (`arXiv:2409.09498`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `finiteMeanTheorem1Witness`: finite-mean `{1, 2}` renewal interarrivals ($d = 1/4$).
* `paretoDiscretizedRegimeWitness`: unified discretized Pareto($1, \alpha$) realization for any
  $0 < \alpha \le 1$, jointly covering the extreme heavy-tail Gaussian regime ($0 < \alpha < 1/2$),
  the open Normal Variance Mixture wedge ($1/2 < \alpha < 1$, converging to
  `nvmLimitLaw α (1/4) ≠ gaussianReal 0 1`), and the harmonic boundary ($\alpha = 1$).
* `criticalSummableWitness`: critical summable boundary ($\alpha = 1 - 2d = 1/2$) with
  $P(\tau_0 > k) = k^{-1/2} ((4 + \log k) / 4)^2$ ($k \ge 1$), $\sum b_h^{-1/2} < \infty$,
  $R_n(T) \xrightarrow{P} 1$, and $S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$.
* `criticalNonsummableParetoWitness`: critical non-summable boundary ($\alpha = 1 - 2d = 1/2$,
  $b_h = h^2$, $\sum b_h^{-1/2} = \infty$, $R_n(T) \xrightarrow{P} 1$, and
  $S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

section RegimeWitnesses

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] {P : Measure Ω} {P' : Measure Ω'}
    {f : ι → Ω' → β} {proj : Ω → Ω'} (hf : iIndepFun f P') (hf_meas : ∀ i, Measurable (f i))
    (hproj : MeasurePreserving proj P P') :
    iIndepFun (fun i ω ↦ f i (proj ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s E hE
  have hms := Finset.measurableSet_biInter s fun i hi ↦ (hE i hi).preimage (hf_meas i)
  rw [show (⋂ i ∈ s, (fun ω ↦ f i (proj ω)) ⁻¹' E i) = proj ⁻¹' (⋂ i ∈ s, f i ⁻¹' E i) by
      ext ω; simp, ← Measure.map_apply hproj.measurable hms, hproj.map_eq,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf) s hE]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [show (fun ω ↦ f i (proj ω)) ⁻¹' E i = proj ⁻¹' (f i ⁻¹' E i) from rfl,
      ← Measure.map_apply hproj.measurable ((hE i hi).preimage (hf_meas i)), hproj.map_eq]

private lemma rademacherRenewalProductSetup {β : Type} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (φ : β → ℕ) (hφ_meas : Measurable φ) (hφ_pos : ∀ x, 1 ≤ φ x) :
    let Ω := (ℕ → β) × (ℤ → ℝ)
    let P : Measure Ω :=
      (Measure.infinitePi (fun _ : ℕ ↦ ν)).prod
        (Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure))
    let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
    let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
    let τ : ℕ → Ω → ℕ := fun i ω ↦ φ (ω.1 i)
    IsProbabilityMeasure P ∧ IsLongMemoryFilter a (1 / 4) 1 ∧ (∀ i ω, 1 ≤ τ i ω) ∧
      iIndepFun τ P ∧ (∀ i, Measurable (τ i)) ∧ (∀ i, IdentDistrib (τ i) (τ 0) P P) ∧
      IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P ∧ iIndepFun ε P ∧
      (∀ j, IdentDistrib (ε j) (ε 0) P P) ∧ (∀ j, Measurable (ε j)) ∧
      MemLp (ε 0) 2 P ∧ (∫ ω, ε 0 ω ∂P = 0) ∧ Var[ε 0; P] = 1 ∧
      (∀ i, HasLaw (fun ω : Ω ↦ ω.1 i) ν P) := by
  intro Ω P a ε τ
  let P₁ : Measure (ℕ → β) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)
  have hP : IsProbabilityMeasure P := inferInstance
  have ha : IsLongMemoryFilter a (1 / 4) 1 := ⟨by norm_num, by norm_num, zero_lt_one,
    tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun i hi ↦ by
      dsimp only [a]; rw [one_mul, show (1 / 4 : ℝ) - 1 = -(3 : ℝ) / 4 by norm_num,
        div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _).ne'])⟩
  have hε_meas : ∀ j : ℤ, Measurable (ε j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hε_law : ∀ j : ℤ, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P := fun j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure) j).comp
      measurePreserving_snd).hasLaw
  have hε_indep : iIndepFun ε P := iIndepFun_comp_measurePreserving
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)) measurable_pi_apply measurePreserving_snd
  have hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P :=
    fun j ↦ (hε_law j).identDistrib (hε_law 0)
  have hε_mem : MemLp (ε 0) 2 P :=
    (memLp_two_iff_integrable_sq (hε_meas 0).aestronglyMeasurable).mpr
      ((hε_law 0).integrable_comp (f := fun x : ℝ ↦ x ^ 2)
        (TauCeti.Probability.integrable_pow_rademacherMeasure 2))
  have hε_mean : ∫ ω, ε 0 ω ∂P = 0 :=
    (hε_law 0).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hε_var : Var[ε 0; P] = 1 := by
    rw [variance_eq_integral (hε_meas 0).aemeasurable, hε_mean]
    change ∫ ω, ((fun x : ℝ ↦ (x - 0) ^ 2) ∘ ε 0) ω ∂P = 1
    rw [(hε_law 0).integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 2) (by fun_prop)]
    simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  have hτ_pos : ∀ i ω, 1 ≤ τ i ω := fun i ω ↦ hφ_pos (ω.1 i)
  have hτ_meas : ∀ i, Measurable (τ i) :=
    fun i ↦ hφ_meas.comp ((measurable_pi_apply i).comp measurable_fst)
  have hτ_indep : iIndepFun τ P := (iIndepFun_comp_measurePreserving
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν))
    measurable_pi_apply measurePreserving_fst).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hω1_law : ∀ i : ℕ, HasLaw (fun ω : Ω ↦ ω.1 i) ν P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).comp measurePreserving_fst).hasLaw
  have hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P :=
    fun i ↦ ((hω1_law i).identDistrib (hω1_law 0)).comp hφ_meas
  have hτε : IndepFun (fun ω (i : ℕ) ↦ τ i ω) (fun ω (j : ℤ) ↦ ε j ω) P :=
    (show IndepFun (Prod.fst : Ω → ℕ → β) (Prod.snd : Ω → ℤ → ℝ) P by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
      rw [show Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B by ext ⟨u, v⟩; simp,
        show P (A ×ˢ B) = P₁ A * P₂ B from Measure.prod_prod A B,
        ← Measure.map_apply measurable_fst hA, ← Measure.map_apply measurable_snd hB]
      simp [P, Measure.map_fst_prod, Measure.map_snd_prod]; rfl).comp
      (measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j)
  exact ⟨hP, ha, hτ_pos, hτ_indep, hτ_meas, hτ_ident, hτε, hε_indep, hε_ident, hε_meas, hε_mem,
    hε_mean, hε_var, hω1_law⟩

/-- **Finite-Mean Theorem 1 Witness**: long-memory filter $a_i = i^{-3/4}$ ($d = 1/4$),
i.i.d. Rademacher innovations, and independent `{1, 2}`-valued renewal interarrivals
satisfying `Integrable τ₀`, `phaseDiagramRegime = .gaussian`, and
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem finiteMeanTheorem1Witness :
    let Ω := (ℕ → ℝ) × (ℤ → ℝ)
    let P : Measure Ω :=
      (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).prod
        (Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure))
    let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
    let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
    let τ : ℕ → Ω → ℕ := fun i ω ↦ if ω.1 i = 1 then 1 else 2
    ∃ (_ : IsProbabilityMeasure P),
      IsLongMemoryFilter a (1 / 4) 1 ∧
      Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∧
      phaseDiagramRegime P (τ 0) 2 (1 / 4) = .gaussian ∧
      TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  intro Ω P a ε τ
  obtain ⟨hP, ha, hε_indep, hε_ident, hε_meas, hε_mem, hε_mean, hε_var, hτ_pos, hτ_indep,
    hτ_ident, hτ_meas, hτε, _⟩ := longMemoryRademacherRenewalWitness
  have hint : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P :=
    Integrable.of_bound ((Measurable.of_discrete).comp (hτ_meas 0)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        dsimp only [τ]; split_ifs <;> norm_num)
  exact ⟨hP, ha, hint, phaseDiagramRegime_pos (Or.inl hint),
    theorem1_part_i_finite_mean ha hε_indep hε_ident hε_meas hε_mem hε_mean zero_lt_one hε_var
      hτ_pos hτ_indep hτ_ident hτ_meas hτε hint (HasLaw.id (μ := gaussianReal 0 1))⟩

/-- **Unified Heavy-Tail Pareto Witness (`0 < α ≤ 1`, `d = 1/4`)**: explicit realization with
causal filter $a_i = i^{-3/4}$, i.i.d. Rademacher innovations, and independent discretized
Pareto($1, \alpha$) interarrivals $\tau_i = \max(1, \lceil \omega_1(i) \rceil_+)$ satisfying
$P(\tau_0 > k) = k^{-\alpha}$ ($k \ge 1$) and `¬ Integrable τ₀`. Specializes cleanly to
the extreme heavy-tail regime (`α < 1/2`), the NVM wedge (`1/2 < α < 1`), and the harmonic
boundary (`α = 1`). -/
theorem paretoDiscretizedRegimeWitness {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (ℓ : ℝ → ℝ),
      let d : ℝ := 1 / 4
      let μ : Measure ℝ := P.map (fun ω ↦ (τ 0 ω : ℝ))
      IsLongMemoryFilter a d 1 ∧
      iIndepFun ε P ∧ (∀ j, IdentDistrib (ε j) (ε 0) P P) ∧ (∀ j, Measurable (ε j)) ∧
      MemLp (ε 0) 2 P ∧ (∫ ω, ε 0 ω ∂P = 0) ∧ Var[ε 0; P] = 1 ∧
      iIndepFun τ P ∧ (∀ i, Measurable (τ i)) ∧
      (∀ i, IdentDistrib (τ i) (τ 0) P P) ∧ (∀ i ω, 1 ≤ τ i ω) ∧
      IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P ∧
      (∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α)) ∧
      HasHeavyTail μ α ℓ ∧ ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∧ ¬ Integrable id μ ∧
      (α < 1 - 2 * d →
        phaseDiagramRegime P (τ 0) α d = .gaussian ∧
        TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
          (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) ∧
      (1 - 2 * d < α → α < 1 →
        phaseDiagramRegime P (τ 0) α d = .normalVarianceMixture α d ∧
        TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
          (fun ω' : Measure (ℝ × ℝ) × ℝ ↦ √(canonicalRandomVarianceZ α d ω'.1) * ω'.2)
          (fun _ ↦ P) ((stableSubordinatorProb α).prod (gaussianReal 0 1)) ∧
        Tendsto
          (fun n : ℕ ↦ (P.map (sampledLinearSelfNormalizedSum a ε τ P n)).toProbabilityMeasure)
          atTop (𝓝 (nvmLimitLaw α d).toProbabilityMeasure) ∧
        nvmLimitLaw α d ≠ gaussianReal 0 1) ∧
      (α = 1 →
        phaseDiagramRegime P (τ 0) α d = .gaussian ∧
        TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
          (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) := by
  let ν : Measure ℝ := paretoMeasure 1 α
  have hν_prob : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  let φ : ℝ → ℕ := fun x ↦ max 1 ⌈x⌉₊
  have hφ_meas : Measurable φ := Monotone.measurable fun _ _ h ↦ max_le_max_left 1 (Nat.ceil_mono h)
  obtain ⟨hP, ha, hτ_pos, hτ_indep, hτ_meas, hτ_ident, hτε, hε_indep, hε_ident, hε_meas, hε_mem,
    hε_mean, hε_var, hω1_law⟩ :=
    rademacherRenewalProductSetup ν φ hφ_meas (fun _ ↦ le_max_left 1 _)
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)
  let Ω := (ℕ → ℝ) × (ℤ → ℝ); let P : Measure Ω := P₁.prod P₂
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
  let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
  let τ : ℕ → Ω → ℕ := fun i ω ↦ φ (ω.1 i)
  have htail : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) := fun k hk ↦ by
    have hset : {ω : Ω | (k : ℝ) < (τ 0 ω : ℝ)} = (fun ω : Ω ↦ ω.1 0) ⁻¹' Set.Ioi (k : ℝ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, τ, φ, Nat.cast_lt,
        lt_max_iff]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) Nat.lt_ceil.mp, fun h ↦ Or.inr (Nat.lt_ceil.mpr h)⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hf0 : Measurable (fun ω : Ω ↦ ω.1 0) := (measurable_pi_apply 0).comp measurable_fst
    rw [hset, ← map_measureReal_apply hf0 measurableSet_Ioi, (hω1_law 0).map_eq, ← Set.compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα0 (k : ℝ),
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hk1), sub_sub_cancel, one_div,
      Real.inv_rpow (zero_le_one.trans hk1), ← Real.rpow_neg (zero_le_one.trans hk1)]
  let τ₀_real : Ω → ℝ := fun ω ↦ (τ 0 ω : ℝ)
  have hτ₀_meas : Measurable τ₀_real := (Measurable.of_discrete).comp (hτ_meas 0)
  let μ : Measure ℝ := P.map τ₀_real; let ℓ : ℝ → ℝ := tailFactor μ α
  have hht : HasHeavyTail μ α ℓ :=
    (HasHeavyTail.of_discrete_Ioi_unconditional hτ₀_meas
      (ae_of_all _ fun ω ↦ ⟨τ 0 ω, hτ_pos 0 ω, rfl⟩) hα0 hα1
      (Asymptotics.isSlowlyVarying_const one_pos) fun k hk ↦ by
        change P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) * 1
        rw [htail k hk, mul_one]).1
  have hnot_int : ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P := fun hint ↦ by
    have hf0 : Measurable (fun ω : Ω ↦ ω.1 0) := (measurable_pi_apply 0).comp measurable_fst
    have hge1 : ∀ᵐ ω ∂P, (1 : ℝ) ≤ ω.1 0 :=
      ae_of_ae_map hf0.aemeasurable <| by
        rw [(hω1_law 0).map_eq]
        exact TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
    have hint_ω1 : Integrable (fun ω : Ω ↦ ω.1 0) P :=
      hint.mono' hf0.aestronglyMeasurable (hge1.mono fun ω h1 ↦ by
        rw [Real.norm_of_nonneg (zero_le_one.trans h1)]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈ω.1 0⌉₊))
    have hint_ν : Integrable id ν := by
      rw [← (hω1_law 0).map_eq]
      exact (integrable_map_measure aestronglyMeasurable_id hf0.aemeasurable).mpr hint_ω1
    exact TauCeti.Probability.not_integrable_id_paretoMeasure one_pos hα0 hα1 hint_ν
  have hnot_id : ¬ Integrable id μ := fun hid ↦
    hnot_int ((integrable_map_measure aestronglyMeasurable_id hτ₀_meas.aemeasurable).mp hid)
  have hτ_law : HasLaw τ₀_real μ P := ⟨hτ₀_meas.aemeasurable, rfl⟩
  refine ⟨Ω, inferInstance, P, hP, a, ε, τ, ℓ, ha, hε_indep, hε_ident, hε_meas, hε_mem,
    hε_mean, hε_var, hτ_indep, hτ_meas, hτ_ident, hτ_pos, hτε, htail, hht, hnot_int, hnot_id,
    fun hlt ↦ ⟨phaseDiagramRegime_pos (Or.inr (Or.inl hlt.le)),
      theorem1_part_i_lt_one_sub_two_d ha hε_indep hε_ident hε_meas hε_mem hε_mean zero_lt_one
        hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hlt
        (HasLaw.id (μ := gaussianReal 0 1))⟩,
    fun hrα hα_lt1 ↦
      ⟨phaseDiagramRegime_neg (not_or.mpr ⟨hnot_int, not_or.mpr ⟨hrα.not_ge, hα_lt1.ne⟩⟩),
      theorem1_part_ii_discrete ha hε_indep hε_ident hε_meas hε_mem hε_mean zero_lt_one hε_var
        hτ_pos hτ_indep hτ_ident hτ_meas hτε (isSlowlyVarying_const one_pos) hrα hα_lt1
        fun k hk ↦ by rw [htail k hk, mul_one]⟩,
    fun hα_eq1 ↦ ⟨phaseDiagramRegime_pos (Or.inr (Or.inr hα_eq1)), by
      subst hα_eq1
      exact theorem1_part_i_alpha_one ha hε_indep hε_ident hε_meas hε_mem hε_mean zero_lt_one
        hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hnot_id
        (HasLaw.id (μ := gaussianReal 0 1))⟩⟩

/-- **Non-Summable Critical Boundary Witness** (`\label{conditional2}`, `\label{clt1}` at
$\alpha = 1 - 2d = 1/2$): causal long-memory filter $a_i = i^{-3/4}$ ($d = 1/4$, $C_d = 1$), i.i.d.
Rademacher innovations ($\sigma^2 = 1$), and independent discrete Pareto($1, 1/2$) interarrivals
with $b_h = h^2$ ($h \ge 2$), $\sum b_h^{-1/2} = \infty$, $R_n(T) \xrightarrow{P} 1$, and
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem criticalNonsummableParetoWitness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (ℓ : ℝ → ℝ),
      let d : ℝ := 1 / 4; let α : ℝ := 1 - 2 * d
      let μ : Measure ℝ := P.map (fun ω ↦ (τ 0 ω : ℝ))
      IsLongMemoryFilter a d 1 ∧
      iIndepFun ε P ∧ (∀ j, IdentDistrib (ε j) (ε 0) P P) ∧ (∀ j, Measurable (ε j)) ∧
      MemLp (ε 0) 2 P ∧ (∫ ω, ε 0 ω ∂P = 0) ∧ Var[ε 0; P] = 1 ∧
      iIndepFun τ P ∧ (∀ i, Measurable (τ i)) ∧
      (∀ i, IdentDistrib (τ i) (τ 0) P P) ∧ (∀ i ω, 1 ≤ τ i ω) ∧
      IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P ∧
      HasHeavyTail μ α ℓ ∧ ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∧
      (∀ h : ℕ, 2 ≤ h → renewalQuantile μ h = (h : ℝ) ^ 2) ∧
      (¬ Summable fun h : ℕ ↦ (renewalQuantile μ h) ^ (-α)) ∧
      phaseDiagramRegime P (τ 0) α d = .gaussian ∧
      TendstoInMeasure P (fun n ω ↦
        (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
          Var[sampledLinearSum a ε τ n; P])
        atTop (fun _ ↦ 1) ∧
      TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  obtain ⟨Ω, _, P, hP, a, ε, τ, ℓ, ha, hε_indep, hε_ident, hε_meas, hε_mem, hε_mean, hε_var,
    hτ_indep, hτ_meas, hτ_ident, hτ_pos, hτε, htail, hht_half, hnot_int, _, _⟩ :=
    paretoDiscretizedRegimeWitness (α := 1 / 2) (by norm_num) (by norm_num)
  let τ₀_real : Ω → ℝ := fun ω ↦ (τ 0 ω : ℝ)
  have hτ₀_meas : Measurable τ₀_real := (Measurable.of_discrete).comp (hτ_meas 0)
  let μ : Measure ℝ := P.map τ₀_real
  have hht : HasHeavyTail μ (1 - 2 * (1 / 4 : ℝ)) ℓ := by
    rwa [show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]
  have hq_eq : ∀ h : ℕ, 2 ≤ h → renewalQuantile μ h = (h : ℝ) ^ 2 := fun h hh ↦ by
    have hh2_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hq_pos : 0 < 1 - (h : ℝ)⁻¹ := by
      have : (h : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hh); linarith
    have hq_lt1 : 1 - (h : ℝ)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hh2_pos)
    have hcdf_eq : ∀ x : ℝ, 1 ≤ x → cdf μ x = 1 - (⌊x⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) := fun x hx1 ↦ by
      have htau_eq : P.real {ω | ((⌊x⌋₊ : ℕ) : ℝ) < (τ 0 ω : ℝ)} = P.real {ω | x < (τ 0 ω : ℝ)} :=
        congrArg P.real (by
          ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_lt]
          exact ⟨fun h ↦ (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h),
            fun h ↦ Nat.floor_lt (by positivity) |>.mpr h⟩)
      dsimp only [μ]
      rw [cdf_eq_real, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
        map_measureReal_apply hτ₀_meas measurableSet_Ioi]
      change 1 - P.real {ω | x < (τ 0 ω : ℝ)} = _
      rw [← htau_eq, htail _ ((Nat.one_le_floor_iff x).mpr hx1)]
    have hh2_le_cdf : 1 - (h : ℝ)⁻¹ ≤ cdf μ ((h : ℝ) ^ 2) := by
      rw [hcdf_eq _ (by exact_mod_cast (by nlinarith : 1 ≤ h ^ 2)),
        show (⌊(h : ℝ) ^ 2⌋₊ : ℝ) = (h : ℝ) ^ 2 by
          rw [show (h : ℝ) ^ 2 = ((h ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast],
        ← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    have hlt_cdf : ∀ x : ℝ, x < (h : ℝ) ^ 2 → cdf μ x < 1 - (h : ℝ)⁻¹ := fun x hx ↦ by
      rcases lt_or_ge x 1 with hx1 | hx1
      · have h0 : cdf μ x = 0 := by
          dsimp only [μ]
          rw [cdf_eq_real, measureReal_def, Measure.map_apply hτ₀_meas measurableSet_Iic]
          have hemp : τ₀_real ⁻¹' Set.Iic x = ∅ := by
            ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
              not_le, τ₀_real]
            exact hx1.trans_le (by exact_mod_cast hτ_pos 0 ω)
          rw [hemp, measure_empty, ENNReal.toReal_zero]
        linarith
      · have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr ((Nat.one_le_floor_iff x).mpr hx1)
        have h_rpow_lt : ((h : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) < (⌊x⌋₊ : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hfl_pos.le,
            inv_lt_inv₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hfl_pos _)]
          exact Real.rpow_lt_rpow hfl_pos.le ((Nat.floor_le (by positivity)).trans_lt hx)
            (by norm_num)
        rw [← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one] at h_rpow_lt
        rw [hcdf_eq x hx1]; linarith
    exact le_antisymm ((isCdf_cdf μ).genInvCdf_le_of_le hq_pos hh2_le_cdf)
      (le_of_not_gt fun hlt ↦ (hlt_cdf _ hlt).not_ge ((isCdf_cdf μ).le_apply_genInvCdf hq_lt1))
  have hnot : ¬ Summable fun h : ℕ ↦ (renewalQuantile μ h) ^ (-(1 - 2 * (1 / 4 : ℝ))) := fun hs ↦ by
    apply Real.not_summable_natCast_inv
    refine (summable_nat_add_iff 2).mp
      ((hs.comp_injective (add_left_injective 2)).congr fun k ↦ ?_)
    dsimp only [Function.comp_def]
    rw [hq_eq (k + 2) (by omega), show -(1 - 2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
      ← Real.rpow_natCast ((k + 2 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  exact ⟨Ω, inferInstance, P, hP, a, ε, τ, ℓ, ha, hε_indep, hε_ident, hε_meas, hε_mem, hε_mean,
    hε_var, hτ_indep, hτ_meas, hτ_ident, hτ_pos, hτε, hht, hnot_int, hq_eq, hnot,
    phaseDiagramRegime_pos (Or.inr (Or.inl le_rfl)),
    tendstoInMeasure_condVarRatio_critical_nonsummable ha hε_indep hε_ident hε_meas hε_mem
      hε_mean zero_lt_one hε_var hτ_indep hτ_meas hτ_ident hτ_pos hτε hht hnot,
    theorem1_part_i_critical_nonsummable ha hε_indep hε_ident hε_meas hε_mem hε_mean zero_lt_one
      hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hht hnot (HasLaw.id (μ := gaussianReal 0 1))⟩

private def critLogSlow (x : ℝ) : ℝ := ((4 + Real.log x) / 4) ^ 2

private def critTailFun (x : ℝ) : ℝ := x ^ (-(1 / 2 : ℝ)) * critLogSlow x

private lemma isSlowlyVarying_critLogSlow : Asymptotics.IsSlowlyVarying critLogSlow := by
  have h1 := (Asymptotics.isSlowlyVarying_const (by norm_num : (0 : ℝ) < 4)).add
    Asymptotics.isSlowlyVarying_log
  exact ((h1.div (Asymptotics.isSlowlyVarying_const (by norm_num : (0 : ℝ) < 4))).rpow_const
    2).congr (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two, critLogSlow])

private lemma antitoneOn_critTailFun : AntitoneOn critTailFun (Set.Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (f' := fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1) * critLogSlow x +
      x ^ (-(1 / 2 : ℝ)) * (((2 : ℕ) : ℝ) * ((4 + Real.log x) / 4) ^ (2 - 1) * ((0 + x⁻¹) / 4)))
    ?_ ?_ ?_
  · have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ici 1) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (zero_lt_one.trans_le hx).ne'
    have hlog : ContinuousOn Real.log (Set.Ici 1) :=
      Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx).ne'
    exact hpow.mul (((continuousOn_const.add hlog).div_const 4).pow 2)
  · intro x hx; rw [interior_Ici] at hx; have hx0 : 0 < x := zero_lt_one.trans hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).mul
      ((((hasDerivAt_const x 4).add (Real.hasDerivAt_log hx0.ne')).div_const 4).pow
        2)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.le
    have heq : -(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1) * critLogSlow x +
        x ^ (-(1 / 2 : ℝ)) *
          (((2 : ℕ) : ℝ) * ((4 + Real.log x) / 4) ^ (2 - 1) * ((0 + x⁻¹) / 4)) =
        -(x ^ (-(1 / 2 : ℝ)) * x⁻¹ * (4 + Real.log x) * Real.log x / 32) := by
      rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) by norm_num,
        Real.rpow_add hx0, Real.rpow_neg_one]
      simp only [critLogSlow]; norm_num; ring
    rw [heq]; exact neg_nonpos.mpr (by positivity)

private def critH (k : ℕ) : ℝ := if k = 0 then 1 else critTailFun (k : ℝ)

private def critWeight (k : ℕ) : ℝ := if k = 0 then 0 else critH (k - 1) - critH k

private lemma critH_antitone : Antitone critH := by
  have h1 : critTailFun 1 = 1 := by simp [critTailFun, critLogSlow]
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · simp only [critH, ↓reduceIte, hn.ne']
      exact h1 ▸ antitoneOn_critTailFun (by simp : (1 : ℝ) ∈ Set.Ici 1)
        (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn) (by exact_mod_cast hn)
  · have hn : 0 < n := hm.trans_le hmn
    simp only [critH, hm.ne', hn.ne', ↓reduceIte]
    exact antitoneOn_critTailFun (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)
      (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn) (by exact_mod_cast hmn)

private lemma critWeight_nonneg (k : ℕ) : 0 ≤ critWeight k := by
  cases k with
  | zero => simp [critWeight]
  | succ m =>
    simp only [critWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact sub_nonneg.mpr (critH_antitone (Nat.le_succ m))

private lemma sum_critWeight_range_succ (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), critWeight m = 1 - critH k := by
  rw [Finset.sum_range_succ']
  simp only [critWeight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
  rw [Finset.sum_range_sub' critH k]; simp [critH]

private lemma hasSum_critWeight : HasSum critWeight 1 := by
  have hmeas : Measurable critLogSlow :=
    ((measurable_const.add Real.measurable_log).div_const 4).pow_const 2
  have hlim_H : Tendsto critH atTop (𝓝 0) :=
    ((isSlowlyVarying_critLogSlow.tendsto_rpow_neg_mul_nhds_zero hmeas
      (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr'
      (eventually_ge_atTop 1 |>.mono fun n (hn : 1 ≤ n) ↦ by
        have hne : n ≠ 0 := by omega
        simp [critH, critTailFun, hne])
  refine (hasSum_iff_tendsto_nat_of_nonneg critWeight_nonneg 1).mpr ?_
  have hlim_sub : Tendsto (fun n : ℕ ↦ 1 - critH (n - 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (hlim_H.comp (tendsto_sub_atTop_nat 1))
  rw [sub_zero] at hlim_sub
  refine hlim_sub.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, sum_critWeight_range_succ]

private lemma summable_inv_nat_mul_critLogSlow :
    Summable (fun n : ℕ ↦ ((n : ℝ) * critLogSlow (n : ℝ))⁻¹) := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) * critLogSlow (n : ℝ))⁻¹
  have hnn : 0 ≤ᶠ[atTop] f := Eventually.of_forall fun n ↦ by
    dsimp only [f, critLogSlow]; positivity
  have hanti : ∀ᶠ k in atTop, f (k + 1) ≤ f k := (eventually_ge_atTop 1).mono fun k hk ↦ by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hlog_le : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 hk_le
    have hcrit_pos : 0 < critLogSlow (k : ℝ) := by dsimp only [critLogSlow]; positivity
    have hcrit_le : critLogSlow (k : ℝ) ≤ critLogSlow ((k + 1 : ℕ) : ℝ) := by
      dsimp only [critLogSlow]; gcongr
    exact inv_anti₀ (mul_pos hk0 hcrit_pos) (mul_le_mul hk_le hcrit_le hcrit_pos.le (by positivity))
  refine (summable_condensed_iff_of_eventually_nonneg hnn hanti).mp ?_
  have h_p2 : Summable (fun k : ℕ ↦ (16 / (Real.log 2) ^ 2) * ((k : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  rw [← summable_nat_add_iff 1] at h_p2 ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [f, critLogSlow]; positivity)
    (fun k ↦ ?_) h_p2
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcrit_ge : ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2 / 16 ≤
      critLogSlow ((2 : ℝ) ^ (k + 1)) := by
    dsimp only [critLogSlow]; rw [Real.log_pow]
    have h4 : (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
        (4 + ((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by gcongr; linarith
    linarith [show (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 =
      ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2 by ring]
  dsimp only [f]
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_inv, mul_inv_cancel_left₀ h2_pos.ne']
  calc (critLogSlow ((2 : ℝ) ^ (k + 1)))⁻¹
      ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2 / 16)⁻¹ := inv_anti₀ (by positivity) hcrit_ge
    _ = 16 / (Real.log 2) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [inv_div]; ring

/-- **Summable Critical Boundary Witness** (`subsampling.tex:500`, `\label{conditional2}`,
`\label{clt1}` at $\alpha = 1 - 2d = 1/2$): causal long-memory filter $a_i = i^{-3/4}$
($d = 1/4$, $C_d = 1$), i.i.d. Rademacher innovations ($\sigma^2 = 1$), and independent discrete
interarrivals $\tau_i \ge 1$ with survival tail
$P(\tau_0 > k) = k^{-1/2} ((4 + \log k) / 4)^2$ ($k \ge 1$), satisfying
`HasHeavyTail μ (1 - 2 * d) ℓ`, $\neg \mathbb{E}[\tau_0] < \infty$,
$\sum_{h=0}^\infty b_h^{-1/2} < \infty$, $R_n(T) \xrightarrow{P} 1$, and
$S_n(X, T) \xrightarrow{\mathcal{D}} \mathcal{N}(0, 1)$. -/
theorem criticalSummableWitness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (ℓ : ℝ → ℝ),
      let d : ℝ := 1 / 4; let α : ℝ := 1 - 2 * d
      let μ : Measure ℝ := P.map (fun ω ↦ (τ 0 ω : ℝ))
      IsLongMemoryFilter a d 1 ∧ (∀ i ω, 1 ≤ τ i ω) ∧ iIndepFun τ P ∧
      (∀ i, IdentDistrib (τ i) (τ 0) P P) ∧ (∀ i, Measurable (τ i)) ∧
      iIndepFun ε P ∧ (∀ j, IdentDistrib (ε j) (ε 0) P P) ∧ (∀ j, Measurable (ε j)) ∧
      MemLp (ε 0) 2 P ∧ (∫ ω, ε 0 ω ∂P = 0) ∧ Var[ε 0; P] = 1 ∧
      IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P ∧ HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P ∧
      (∀ k : ℕ, 1 ≤ k →
        P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} = (k : ℝ) ^ (-α) * ((4 + Real.log k) / 4) ^ 2) ∧
      HasHeavyTail μ α ℓ ∧ ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P ∧ ¬ Integrable id μ ∧
      Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-α)) ∧
      phaseDiagramRegime P (τ 0) α d = .gaussian ∧
      TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ 1) ∧
      TendstoInDistribution (sampledLinearSelfNormalizedSum a ε τ P) atTop
        (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let ν : Measure ℕ := Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (critWeight k) • Measure.dirac k)
  have hν_prob : IsProbabilityMeasure ν :=
    hasSum_critWeight.isProbabilityMeasure_sum_dirac critWeight_nonneg
  let φ : ℕ → ℕ := fun k ↦ max 1 k
  have hφ_meas : Measurable φ := Measurable.of_discrete
  obtain ⟨hP, ha, hτ_pos, hτ_indep, hτ_meas, hτ_ident, hτε, hε_indep, hε_ident, hε_meas, hε_mem,
    hε_mean, hε_var, hω1_law⟩ :=
    rademacherRenewalProductSetup ν φ hφ_meas (fun _ ↦ le_max_left 1 _)
  let P₁ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)
  let Ω := (ℕ → ℕ) × (ℤ → ℝ); let P : Measure Ω := P₁.prod P₂
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
  let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
  let τ : ℕ → Ω → ℕ := fun i ω ↦ φ (ω.1 i)
  have htail : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} =
        (k : ℝ) ^ (-(1 / 2 : ℝ)) * critLogSlow (k : ℝ) := fun k hk ↦ by
    have hset : {ω : Ω | (k : ℝ) < (τ 0 ω : ℝ)} = (fun ω : Ω ↦ ω.1 0) ⁻¹' Set.Ioi k := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, τ, φ, Nat.cast_lt,
        lt_max_iff]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by omega) id, fun h ↦ Or.inr h⟩
    have hf0 : Measurable (fun ω : Ω ↦ ω.1 0) := (measurable_pi_apply 0).comp measurable_fst
    rw [hset, ← map_measureReal_apply hf0 measurableSet_Ioi, (hω1_law 0).map_eq,
      show (Set.Ioi k : Set ℕ) = (Finset.range (k + 1) : Set ℕ)ᶜ by ext m; simp,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ, measureReal_def,
      ← MeasureTheory.sum_measure_singleton]
    have hsing : ∀ m : ℕ, ν {m} = ENNReal.ofReal (critWeight m) :=
      fun m ↦ Measure.sum_smul_dirac_singleton
    simp_rw [hsing, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (critWeight_nonneg _), sum_critWeight_range_succ, sub_sub_cancel]
    have hne : k ≠ 0 := by omega
    simp [critH, critTailFun, hne]
  let τ₀_real : Ω → ℝ := fun ω ↦ (τ 0 ω : ℝ)
  have hτ₀_meas : Measurable τ₀_real := Measurable.of_discrete.comp (hτ_meas 0)
  let μ : Measure ℝ := P.map τ₀_real
  let ℓ : ℝ → ℝ := tailFactor μ (1 - 2 * (1 / 4 : ℝ))
  have hτ_law : HasLaw τ₀_real μ P := ⟨hτ₀_meas.aemeasurable, rfl⟩
  have hht : HasHeavyTail μ (1 - 2 * (1 / 4 : ℝ)) ℓ := by
    have hα : (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
    dsimp only [ℓ, μ]; rw [hα]
    exact (HasHeavyTail.of_discrete_Ioi_unconditional hτ₀_meas
      (ae_of_all _ fun ω ↦ ⟨τ 0 ω, hτ_pos 0 ω, rfl⟩)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      isSlowlyVarying_critLogSlow fun k hk ↦ htail k hk).1
  have hnot_id : ¬ Integrable id μ := hht.not_integrable_of_lt_one (by norm_num)
  have hnot_int : ¬ Integrable (fun ω ↦ (τ 0 ω : ℝ)) P := fun hint ↦
    hnot_id ((integrable_map_measure aestronglyMeasurable_id hτ₀_meas.aemeasurable).mpr hint)
  have hℓ_ge : ∀ x : ℝ, 1 ≤ x → critLogSlow x ≤ ℓ x := fun x hx1 ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hIci_ge : critTailFun x ≤ μ.real (Set.Ici x) := by
      rcases eq_or_lt_of_le hx1 with rfl | hx_gt
      · have h1 : μ.real (Set.Ici 1) = 1 := by
          rw [measureReal_def, Measure.map_apply hτ₀_meas measurableSet_Ici, show τ₀_real ⁻¹'
            Set.Ici 1 = Set.univ by ext ω; simpa [τ₀_real] using hτ_pos 0 ω, measure_univ,
            ENNReal.toReal_one]
        simp [critTailFun, critLogSlow, h1]
      · have hc2 : 2 ≤ ⌈x⌉₊ := by
          by_contra hlt
          have : (⌈x⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_not_lt (by omega : ¬ 1 < ⌈x⌉₊)
          linarith [Nat.le_ceil x]
        have hm1 : 1 ≤ ⌈x⌉₊ - 1 := by omega
        have hm_le_x : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [Nat.ceil_lt_add_one hx0.le]
        have hset : τ₀_real ⁻¹' Set.Ici x = {ω : Ω | (((⌈x⌉₊ - 1 : ℕ) : ℝ) < (τ 0 ω : ℝ))} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, τ₀_real]
          exact ⟨fun h ↦ by exact_mod_cast (by omega : ⌈x⌉₊ -
            1 < ⌈x⌉₊).trans_le (Nat.ceil_le.mpr h), fun h ↦ (Nat.le_ceil x).trans (by
              have : ⌈x⌉₊ - 1 < τ 0 ω := by exact_mod_cast h
              exact_mod_cast (by omega : ⌈x⌉₊ ≤ τ 0 ω))⟩
        rw [measureReal_def, Measure.map_apply hτ₀_meas measurableSet_Ici, hset, ← measureReal_def,
          htail (⌈x⌉₊ - 1) hm1]
        simpa [critTailFun] using
          antitoneOn_critTailFun (show (1 : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) by exact_mod_cast hm1)
            hx1 hm_le_x
    have hmul := mul_le_mul_of_nonneg_left hIci_ge (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))
    rw [hht.measureReal_Ici hx1] at hmul
    have hid : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    rw [critTailFun, ← mul_assoc, hid, one_mul] at hmul
    rw [show -(1 - 2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num, ← mul_assoc, hid, one_mul] at hmul
    exact hmul
  have hb_summ : Summable (fun h : ℕ ↦ (renewalQuantile μ h) ^ (-(1 - 2 * (1 / 4 : ℝ)))) := by
    obtain ⟨n₀, _, hbn₀⟩ := hht.exists_one_lt_renewalQuantile
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp (hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile.eventually
      (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    let N₀ : ℕ := max 4 (max n₀ N₁)
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (zero_lt_one.trans (hbn₀ (k + N₀)
        ((le_max_left n₀ N₁).trans ((le_max_right 4 _).trans (Nat.le_add_left _ _)))).1).le _)
      (fun k ↦ ?_) (((summable_nat_add_iff N₀).mpr summable_inv_nat_mul_critLogSlow).mul_left 2)
    let n : ℕ := k + N₀
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (le_max_left 4 _).trans (Nat.le_add_left N₀ k)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hbn1 : 1 < renewalQuantile μ n :=
      (hbn₀ n ((le_max_left n₀ N₁).trans ((le_max_right 4 _).trans (Nat.le_add_left _ _)))).1
    have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans hbn1
    have hℓ_bn_ge1 : 1 ≤ ℓ (renewalQuantile μ n) := by
      have hln : 0 ≤ Real.log (renewalQuantile μ n) := Real.log_nonneg hbn1.le
      exact (show 1 ≤ critLogSlow (renewalQuantile μ n) by
        dsimp only [critLogSlow]; nlinarith).trans (hℓ_ge _ hbn1.le)
    have h_up_half : (n : ℝ) * renewalQuantile μ n ^ (-(1 / 2 : ℝ)) *
        ℓ (renewalQuantile μ n) < 2 := by
      simpa only [show -(1 - 2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num] using
        hN₁ n ((le_max_right n₀ N₁).trans ((le_max_right 4 _).trans (Nat.le_add_left _ _)))
    have hn_le_bn : (n : ℝ) ≤ renewalQuantile μ n := by
      have h3 := mul_lt_mul_of_pos_right ((le_mul_of_one_le_right (mul_nonneg hn_pos.le
        (Real.rpow_nonneg hbn_pos.le _)) hℓ_bn_ge1).trans_lt h_up_half)
        (Real.rpow_pos_of_pos hbn_pos (1 / 2 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hbn_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h3
      have hsq := sq_le_sq' (by linarith) h3.le
      have h4b : (2 * renewalQuantile μ n ^ (1 / 2 : ℝ)) ^ 2 = 4 * renewalQuantile μ n := by
        rw [mul_pow, ← Real.rpow_natCast (renewalQuantile μ n ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hbn_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        norm_num
      nlinarith
    have hcrit_n_pos : 0 < critLogSlow (n : ℝ) := by dsimp only [critLogSlow]; positivity
    have hcrit_le : critLogSlow (n : ℝ) ≤ ℓ (renewalQuantile μ n) := by
      have hlog_le := Real.log_le_log hn_pos hn_le_bn
      exact (show critLogSlow (n : ℝ) ≤ critLogSlow (renewalQuantile μ n) by
        dsimp only [critLogSlow]; gcongr).trans (hℓ_ge _ hbn1.le)
    have hmul_le : (n : ℝ) * critLogSlow (n : ℝ) * renewalQuantile μ n ^ (-(1 / 2 : ℝ)) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcrit_le hn_pos.le)
        (Real.rpow_nonneg hbn_pos.le _)).trans (by linarith [h_up_half])
    rw [show -(1 - 2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num]
    exact (le_mul_inv_iff₀ (mul_pos hn_pos hcrit_n_pos)).mpr (by linarith [hmul_le])
  have htail_eq : ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < (τ 0 ω : ℝ)} =
      (k : ℝ) ^ (-(1 - 2 * (1 / 4 : ℝ))) * ((4 + Real.log k) / 4) ^ 2 := fun k hk ↦ by
    rw [htail k hk, show -(1 - 2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num]; rfl
  exact ⟨Ω, inferInstance, P, hP, a, ε, τ, ℓ, ha, hτ_pos, hτ_indep, hτ_ident, hτ_meas, hε_indep,
    hε_ident, hε_meas, hε_mem, hε_mean, hε_var, hτε, hτ_law, htail_eq,
    hht, hnot_int, hnot_id, hb_summ, phaseDiagramRegime_pos (Or.inr (Or.inl le_rfl)),
    tendstoInMeasure_sampledVarianceRatio_critical_summable ha hε_indep hε_ident hε_meas hε_mem
      hε_mean zero_lt_one hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hb_summ,
    theorem1_part_i_critical_summable ha hε_indep hε_ident hε_meas hε_mem hε_mean zero_lt_one
      hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_law hht hb_summ
      (HasLaw.id (μ := gaussianReal 0 1))⟩
end RegimeWitnesses
end Papers.arxiv_2409_09498
end
