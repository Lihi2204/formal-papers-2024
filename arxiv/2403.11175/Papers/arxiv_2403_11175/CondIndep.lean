module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2403_11175.PosteriorVariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.ConditionalExpectation

/-!
# Conditional Independence Calculus and Conditional Invariance

Formalization in Lean with standard axioms of the conditional independence calculus (weak union,
contraction, deterministic conditioning, adjoining independent $\sigma$-algebras, conditional
expectation invariance, conditional covariance matrix invariance, and regular conditional
distribution invariance under projections) supporting the posterior-sampling reinforcement learning
analysis in Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling
reinforcement learning with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.condExp_indicator_eq_of_condIndep`,
  `Papers.arxiv_2403_11175.condExp_eq_of_condIndep`,
  `Papers.arxiv_2403_11175.condIndep_of_condExp_indicator_eq`: characterization of conditional
  independence via conditional expectation invariance.
- `Papers.arxiv_2403_11175.condIndep_sup_left_right`,
  `Papers.arxiv_2403_11175.condIndep_weakUnion`,
  `Papers.arxiv_2403_11175.condIndep_det_cond`,
  `Papers.arxiv_2403_11175.condIndep_contraction`,
  `Papers.arxiv_2403_11175.condIndep_adjoin_indep`: semigraphoid and independence-adjoining
  calculus for `ProbabilityTheory.CondIndep`.
- `Papers.arxiv_2403_11175.condCovMatrix_ae_eq_of_condIndep`,
  `Papers.arxiv_2403_11175.condDistrib_ae_eq_of_condIndep_proj`,
  `Papers.arxiv_2403_11175.ae_map_condDistrib_eq_of_ae`: invariance of conditional covariance
  matrices and regular conditional distributions under conditional independence.

## Source correspondence

- `sections/analysis_perspective.tex`:
  - Conditional independence manipulations underlying ,
    , and : `condIndep_weakUnion`,
    `condIndep_contraction`, `condIndep_det_cond`, `condCovMatrix_ae_eq_of_condIndep`,
    `condDistrib_ae_eq_of_condIndep_proj`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

section CondIndepCalculus

private lemma isPiSystem_inter_measurable {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem { s : Set Ω | ∃ t₁, MeasurableSet[m₁] t₁ ∧ ∃ t₂, MeasurableSet[m₂] t₂ ∧
      s = t₁ ∩ t₂ } := by
  rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ _
  exact ⟨t₁ ∩ u₁, ht₁.inter hu₁, t₂ ∩ u₂, ht₂.inter hu₂,
    by ext x; simp [and_left_comm, and_assoc]⟩

private lemma sup_eq_generateFrom_inter {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      { s : Set Ω | ∃ t₁, MeasurableSet[m₁] t₁ ∧ ∃ t₂, MeasurableSet[m₂] t₂ ∧ s = t₁ ∩ t₂ } := by
  have _ := hm₁
  have _ := hm₂
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · intro t₁ ht₁
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨t₁, ht₁, Set.univ, MeasurableSet.univ, (Set.inter_univ t₁).symm⟩
  · intro t₂ ht₂
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, MeasurableSet.univ, t₂, ht₂, (Set.univ_inter t₂).symm⟩
  · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) t₁ ht₁).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) t₂ ht₂)

private lemma condExp_indicator_norm_le_one {Ω : Type*} {mW : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hmW : mW ≤ m₀)
    {s : Set Ω} (hs₀ : MeasurableSet[m₀] s) :
    ∀ᵐ x ∂μ, ‖(μ⟦s | mW⟧) x‖ ≤ 1 := by
  have hint_s : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs₀
  have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ⟦s | mW⟧ :=
    condExp_nonneg (Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have h1 : μ⟦s | mW⟧ ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine (condExp_mono (m := mW) hint_s (integrable_const (1 : ℝ))
      (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ s <;> simp [hy])).trans ?_
    rw [condExp_const (μ := μ) hmW (1 : ℝ)]
  filter_upwards [h0, h1] with x hx0 hx1
  rw [Real.norm_of_nonneg hx0]
  exact hx1

/-- Conditional independence `CondIndep mW mZ mY` implies `P(s | mW ⊔ mY) = P(s | mW)` a.s.
for every `mZ`-measurable set `s`. -/
lemma condExp_indicator_eq_of_condIndep {Ω : Type*} {mW mZ mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmY : mY ≤ m₀)
    (hind : CondIndep mW mZ mY hmW μ) {s : Set Ω} (hs : MeasurableSet[mZ] s) :
    μ⟦s | mW ⊔ mY⟧ =ᵐ[μ] μ⟦s | mW⟧ := by
  have hmWY : mW ⊔ mY ≤ m₀ := sup_le hmW hmY
  have hs₀ : MeasurableSet[m₀] s := hmZ s hs
  have hint_s : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs₀
  have hceW_int : Integrable (μ⟦s | mW⟧) μ := integrable_condExp
  have hceW_meas : StronglyMeasurable[mW ⊔ mY] (μ⟦s | mW⟧) :=
    (stronglyMeasurable_condExp (μ := μ) (m := mW)).mono le_sup_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmWY hint_s (fun E _ _ ↦ hceW_int.integrableOn)
    ?_ hceW_meas.aestronglyMeasurable).symm
  intro E hE _
  let P : Set (Set Ω) :=
    { u : Set Ω | ∃ t₁, MeasurableSet[mW] t₁ ∧ ∃ t₂, MeasurableSet[mY] t₂ ∧ u = t₁ ∩ t₂ }
  have hgen : mW ⊔ mY = MeasurableSpace.generateFrom P := sup_eq_generateFrom_inter hmW hmY
  refine MeasurableSpace.induction_on_inter hgen (isPiSystem_inter_measurable mW mY)
    (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    have ht₁₀ : MeasurableSet[m₀] t₁ := hmW t₁ ht₁
    have ht₂₀ : MeasurableSet[m₀] t₂ := hmY t₂ ht₂
    have hint_t₂ : Integrable (t₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator ht₂₀
    have hint_prod : Integrable (μ⟦s | mW⟧ * t₂.indicator (fun _ ↦ (1 : ℝ))) μ := by
      refine hceW_int.norm.mono'
        (((stronglyMeasurable_condExp (μ := μ) (m := mW)).mono hmW).aestronglyMeasurable.mul
          hint_t₂.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Pi.mul_apply, norm_mul]
      by_cases hx : x ∈ t₂ <;> simp [hx]
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp (μ := μ) (m := mW) (f := s.indicator (fun _ ↦ (1 : ℝ))))
      hint_prod hint_t₂
    have hci := (condIndep_iff mW mZ mY hmW hmZ hmY μ).mp hind s t₂ hs ht₂
    have h1 : ∫ x in t₁ ∩ t₂, (μ⟦s | mW⟧) x ∂μ =
        ∫ x in t₁, (μ⟦s | mW⟧ * t₂.indicator (fun _ ↦ (1 : ℝ))) x ∂μ := by
      rw [← integral_indicator (ht₁₀.inter ht₂₀), ← integral_indicator ht₁₀]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> simp [hx₁, hx₂, mul_comm]
    have h2 : ∫ x in t₁, (μ⟦s | mW⟧ * t₂.indicator (fun _ ↦ (1 : ℝ))) x ∂μ =
        ∫ x in t₁, (μ⟦s ∩ t₂ | mW⟧) x ∂μ := by
      rw [← setIntegral_condExp hmW hint_prod ht₁]
      refine setIntegral_congr_ae ht₁₀ ?_
      filter_upwards [hpull, hci] with x hpx hcix _
      exact hpx.trans hcix.symm
    have h3 : ∫ x in t₁, (μ⟦s ∩ t₂ | mW⟧) x ∂μ =
        ∫ x in t₁ ∩ t₂, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      rw [setIntegral_condExp hmW ((integrable_const (1 : ℝ)).indicator (hs₀.inter ht₂₀)) ht₁,
        ← integral_indicator ht₁₀, ← integral_indicator (ht₁₀.inter ht₂₀)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> by_cases hxs : x ∈ s <;>
        simp [hx₁, hx₂, hxs]
    exact h1.trans (h2.trans h3)
  · intro u hu ih
    have hu₀ : MeasurableSet[m₀] u := hmWY u hu
    have h_univ : ∫ x, (μ⟦s | mW⟧) x ∂μ =
        ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
      integral_condExp hmW
    rw [← integral_add_compl hu₀ hceW_int, ← integral_add_compl hu₀ hint_s] at h_univ
    linarith
  · intro f hdisj hf ih
    have hf₀ : ∀ i, MeasurableSet[m₀] (f i) := fun i ↦ hmWY (f i) (hf i)
    rw [integral_iUnion hf₀ hdisj hceW_int.integrableOn,
      integral_iUnion hf₀ hdisj hint_s.integrableOn]
    exact tsum_congr ih

/-- Conditional independence `CondIndep mW mZ mY` implies `E[f | mW ⊔ mY] = E[f | mW]` a.s.
for every `mZ`-strongly measurable integrable `f : Ω → ℝ`. -/
lemma condExp_eq_of_condIndep {Ω : Type*} {mW mZ mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmY : mY ≤ m₀)
    (hind : CondIndep mW mZ mY hmW μ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[mZ] f) (hf_int : Integrable f μ) :
    μ[f | mW ⊔ mY] =ᵐ[μ] μ[f | mW] := by
  have hmWY : mW ⊔ mY ≤ m₀ := sup_le hmW hmY
  have hceW_meas : StronglyMeasurable[mW ⊔ mY] (μ[f | mW]) :=
    (stronglyMeasurable_condExp (μ := μ) (m := mW)).mono le_sup_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmWY hf_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    hceW_meas.aestronglyMeasurable).symm
  rw [← memLp_one_iff_integrable] at hf_int
  refine MemLp.induction_stronglyMeasurable hmZ ENNReal.one_ne_top _ ?_ ?_ ?_ ?_ hf_int ?_
  · exact ⟨f, hf, EventuallyEq.rfl⟩
  · intro c t ht _
    have ht₀ : MeasurableSet[m₀] t := hmZ t ht
    have h_ind := condExp_indicator_eq_of_condIndep hmW hmZ hmY hind ht
    have h_const : μ[t.indicator (fun _ ↦ c) | mW] =ᵐ[μ]
        fun x ↦ c * (μ⟦t | mW⟧) x := by
      have heq : t.indicator (fun _ : Ω ↦ c) = c • t.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ t <;> simp [hx]
      rw [heq]
      filter_upwards [condExp_smul (μ := μ) c (t.indicator (fun _ ↦ (1 : ℝ))) mW] with x hx
      simpa [smul_eq_mul] using hx
    have h_const' : μ[t.indicator (fun _ ↦ c) | mW ⊔ mY] =ᵐ[μ]
        fun x ↦ c * (μ⟦t | mW ⊔ mY⟧) x := by
      have heq : t.indicator (fun _ : Ω ↦ c) = c • t.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ t <;> simp [hx]
      rw [heq]
      filter_upwards [condExp_smul (μ := μ) c (t.indicator (fun _ ↦ (1 : ℝ))) (mW ⊔ mY)] with x hx
      simpa [smul_eq_mul] using hx
    have h_eq : μ[t.indicator (fun _ ↦ c) | mW] =ᵐ[μ] μ[t.indicator (fun _ ↦ c) | mW ⊔ mY] := by
      filter_upwards [h_const, h_const', h_ind] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [setIntegral_congr_ae (hmWY s hs) (h_eq.mono fun x hx _ ↦ hx),
      setIntegral_condExp hmWY ((integrable_const c).indicator ht₀) hs]
  · intro u v _ huint hvint hu hv hu_eq hv_eq
    rw [memLp_one_iff_integrable] at huint hvint
    have haddW := condExp_add huint hvint mW
    have hadd_pt : (fun x ↦ (μ[u | mW] + μ[v | mW]) x) =
        (fun x ↦ (μ[u | mW]) x + (μ[v | mW]) x) := rfl
    have huv_pt : (fun x ↦ (u + v) x) = (fun x ↦ u x + v x) := rfl
    rw [setIntegral_congr_ae (hmWY s hs) (haddW.mono fun x hx _ ↦ hx), hadd_pt, huv_pt,
      integral_add integrable_condExp.integrableOn integrable_condExp.integrableOn,
      hu_eq, hv_eq, ← integral_add huint.integrableOn hvint.integrableOn]
  · have h_eq_set :
        { g : lpMeas ℝ ℝ mZ 1 μ | ∫ x in s, (μ[(g : Ω → ℝ) | mW]) x ∂μ =
          ∫ x in s, (g : Ω → ℝ) x ∂μ } =
        { g : lpMeas ℝ ℝ mZ 1 μ |
          ∫ x in s, (condExpL1CLM ℝ hmW μ ((lpMeas ℝ ℝ mZ 1 μ).subtypeL g)) x ∂μ =
          ∫ x in s, ((lpMeas ℝ ℝ mZ 1 μ).subtypeL g : Ω → ℝ) x ∂μ } := by
      ext g
      simp only [Set.mem_ofPred_eq]
      let g₁ : Ω →₁[μ] ℝ := (lpMeas ℝ ℝ mZ 1 μ).subtypeL g
      have h_ae : μ[(g : Ω → ℝ) | mW] =ᵐ[μ] condExpL1CLM ℝ hmW μ g₁ := by
        refine (condExp_ae_eq_condExpL1CLM hmW (L1.integrable_coeFn g₁)).trans ?_
        rw [Integrable.toL1_coeFn]
      have hint_eq : ∫ x in s, (μ[(g : Ω → ℝ) | mW]) x ∂μ =
          ∫ x in s, (condExpL1CLM ℝ hmW μ g₁) x ∂μ :=
        setIntegral_congr_ae (hmWY s hs) (h_ae.mono fun x hx _ ↦ hx)
      rw [hint_eq]
      rfl
    rw [h_eq_set]
    have h1 : Continuous fun g : lpMeas ℝ ℝ mZ 1 μ ↦ (lpMeas ℝ ℝ mZ 1 μ).subtypeL g :=
      (lpMeas ℝ ℝ mZ 1 μ).subtypeL.continuous
    exact isClosed_eq
      ((continuous_setIntegral s).comp ((condExpL1CLM ℝ hmW μ).continuous.comp h1))
      ((continuous_setIntegral s).comp h1)
  · intro u v huv _ hueq
    have hcongr := condExp_congr_ae (m := mW) huv
    rwa [← setIntegral_congr_ae (hmWY s hs) (hcongr.mono fun x hx _ ↦ hx),
      ← setIntegral_congr_ae (hmWY s hs) (huv.mono fun x hx _ ↦ hx)]

/-- Converse characterization: if `P(s | mW ⊔ mB) = P(s | mW)` a.s. for all `mZ`-measurable
sets `s`, then `CondIndep mW mZ mB`. -/
lemma condIndep_of_condExp_indicator_eq {Ω : Type*} {mW mZ mB : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmB : mB ≤ m₀)
    (hce : ∀ s, MeasurableSet[mZ] s → μ⟦s | mW ⊔ mB⟧ =ᵐ[μ] μ⟦s | mW⟧) :
    CondIndep mW mZ mB hmW μ := by
  have hmWB : mW ⊔ mB ≤ m₀ := sup_le hmW hmB
  rw [condIndep_iff mW mZ mB hmW hmZ hmB μ]
  intro s t hs ht
  have hs₀ : MeasurableSet[m₀] s := hmZ s hs
  have ht₀ : MeasurableSet[m₀] t := hmB t ht
  have hint_s : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs₀
  have hint_t : Integrable (t.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ht₀
  have hst_eq : (s ∩ t).indicator (fun _ ↦ (1 : ℝ)) =
      t.indicator (fun _ ↦ (1 : ℝ)) * s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  have hpull_WB := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmWB
    ((@stronglyMeasurable_const _ _ (mW ⊔ mB) _ (1 : ℝ)).indicator
      ((le_sup_right : mB ≤ mW ⊔ mB) t ht))
    hint_s 1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t <;> simp [hx])
  have hs_bdd := condExp_indicator_norm_le_one (μ := μ) hmW hs₀
  have hpull_W := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmW
    (stronglyMeasurable_condExp (μ := μ) (m := mW) (f := s.indicator (fun _ ↦ (1 : ℝ))))
    hint_t 1 hs_bdd
  have h_inner : μ[(s ∩ t).indicator (fun _ ↦ (1 : ℝ)) | mW ⊔ mB] =ᵐ[μ]
      μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [hst_eq]
    filter_upwards [hpull_WB, hce s hs] with x hpx hcx
    simp only [Pi.mul_apply] at hpx ⊢
    rw [hpx, hcx, mul_comm]
  have h_outer : μ[(s ∩ t).indicator (fun _ ↦ (1 : ℝ)) | mW] =ᵐ[μ]
      μ[μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ)) | mW] :=
    (condExp_condExp_of_le (le_sup_left : mW ≤ mW ⊔ mB) hmWB).symm.trans
      (condExp_congr_ae h_inner)
  exact h_outer.trans hpull_W

/-- Any sub-$\sigma$-algebra `mB ≤ mW` is conditionally independent of `mZ` given `mW`. -/
lemma condIndep_self_right {Ω : Type*} {mW mZ mB : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hBW : mB ≤ mW) :
    CondIndep mW mZ mB hmW μ := by
  refine condIndep_of_condExp_indicator_eq hmW hmZ (hBW.trans hmW) fun s _ ↦ ?_
  rw [sup_of_le_left hBW]

/-- Redundancy: `CondIndep mW mZ mB` implies `CondIndep mW mZ (mW ⊔ mB)`. -/
lemma condIndep_sup_left_right {Ω : Type*} {mW mZ mB : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmB : mB ≤ m₀)
    (hind : CondIndep mW mZ mB hmW μ) :
    CondIndep mW mZ (mW ⊔ mB) hmW μ := by
  refine CondIndepSets.condIndep hmZ (sup_le hmW hmB)
    (@MeasurableSpace.isPiSystem_measurableSet Ω mZ)
    (isPiSystem_inter_measurable mW mB) (@MeasurableSpace.generateFrom_measurableSet Ω mZ).symm
    (sup_eq_generateFrom_inter hmW hmB) ?_
  rw [condIndepSets_iff mW hmW _ _ (fun s hs ↦ hmZ s hs)
    (by rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩; exact (hmW t₁ ht₁).inter (hmB t₂ ht₂)) μ]
  rintro s _ hs ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  have hs₀ : MeasurableSet[m₀] s := hmZ s hs
  have ht₁₀ : MeasurableSet[m₀] t₁ := hmW t₁ ht₁
  have ht₂₀ : MeasurableSet[m₀] t₂ := hmB t₂ ht₂
  have hci := (condIndep_iff mW mZ mB hmW hmZ hmB μ).mp hind s t₂ hs ht₂
  have h1 : (s ∩ (t₁ ∩ t₂)).indicator (fun _ ↦ (1 : ℝ)) =
      t₁.indicator (fun _ ↦ (1 : ℝ)) * (s ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> by_cases hxs : x ∈ s <;>
      simp [hx₁, hx₂, hxs]
  have h2 : (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) =
      t₁.indicator (fun _ ↦ (1 : ℝ)) * t₂.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> simp [hx₁, hx₂]
  have hp1 := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmW
    ((@stronglyMeasurable_const _ _ mW _ (1 : ℝ)).indicator ht₁)
    ((integrable_const (1 : ℝ)).indicator (hs₀.inter ht₂₀)) 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t₁ <;> simp [hx])
  have hp2 := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmW
    ((@stronglyMeasurable_const _ _ mW _ (1 : ℝ)).indicator ht₁)
    ((integrable_const (1 : ℝ)).indicator ht₂₀) 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t₁ <;> simp [hx])
  rw [h1, h2]
  filter_upwards [hp1, hp2, hci] with x h1x h2x hcix
  simp only [Pi.mul_apply] at h1x h2x hcix ⊢
  rw [h1x, h2x, hcix]
  ring

/-- Weak union: `CondIndep mW mZ (mA ⊔ mY)` implies `CondIndep (mW ⊔ mY) mZ mA`. -/
lemma condIndep_weakUnion {Ω : Type*} {mW mZ mA mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmA : mA ≤ m₀) (hmY : mY ≤ m₀)
    (hind : CondIndep mW mZ (mA ⊔ mY) hmW μ) :
    CondIndep (mW ⊔ mY) mZ mA (sup_le hmW hmY) μ := by
  have hmWY : mW ⊔ mY ≤ m₀ := sup_le hmW hmY
  have hmAY : mA ⊔ mY ≤ m₀ := sup_le hmA hmY
  rw [condIndep_iff (mW ⊔ mY) mZ mA hmWY hmZ hmA μ]
  intro s t hs ht
  have hs₀ : MeasurableSet[m₀] s := hmZ s hs
  have ht₀ : MeasurableSet[m₀] t := hmA t ht
  have hind_Y : CondIndep mW mZ mY hmW μ :=
    condIndep_of_condIndep_of_le_right hind le_sup_right
  have hs_eq : μ⟦s | mW ⊔ mY⟧ =ᵐ[μ] μ⟦s | mW⟧ :=
    condExp_indicator_eq_of_condIndep hmW hmZ hmY hind_Y hs
  have hint_st : Integrable ((s ∩ t).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hs₀.inter ht₀)
  have hint_t : Integrable (t.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ht₀
  have hce_s_int : Integrable (μ⟦s | mW⟧) μ := integrable_condExp
  have hce_t_int : Integrable (μ⟦t | mW ⊔ mY⟧) μ := integrable_condExp
  have hs_bdd := condExp_indicator_norm_le_one (μ := μ) hmW hs₀
  have hint_prod : Integrable (μ⟦s | mW⟧ * μ⟦t | mW ⊔ mY⟧) μ := by
    refine hce_t_int.norm.mono'
      (((stronglyMeasurable_condExp (μ := μ) (m := mW)).mono hmW).aestronglyMeasurable.mul
        ((stronglyMeasurable_condExp (μ := μ) (m := mW ⊔ mY)).mono
          hmWY).aestronglyMeasurable) ?_
    filter_upwards [hs_bdd] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have h_main : μ⟦s ∩ t | mW ⊔ mY⟧ =ᵐ[μ] μ⟦s | mW⟧ * μ⟦t | mW ⊔ mY⟧ := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmWY hint_st
      (fun E _ _ ↦ hint_prod.integrableOn) (fun E hE _ ↦ ?_)
      (((stronglyMeasurable_condExp (μ := μ) (m := mW)
          (f := s.indicator (fun _ ↦ (1 : ℝ)))).mono
          (le_sup_left : mW ≤ mW ⊔ mY)).mul
        (stronglyMeasurable_condExp (μ := μ) (m := mW ⊔ mY)
          (f := t.indicator (fun _ ↦ (1 : ℝ))))).aestronglyMeasurable).symm
    let P : Set (Set Ω) :=
      { u : Set Ω | ∃ t₁, MeasurableSet[mW] t₁ ∧ ∃ t₂, MeasurableSet[mY] t₂ ∧ u = t₁ ∩ t₂ }
    have hgen : mW ⊔ mY = MeasurableSpace.generateFrom P := sup_eq_generateFrom_inter hmW hmY
    refine MeasurableSpace.induction_on_inter hgen (isPiSystem_inter_measurable mW mY)
      (by simp) ?_ ?_ ?_ E hE
    · rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      have ht₁₀ : MeasurableSet[m₀] t₁ := hmW t₁ ht₁
      have ht₂₀ : MeasurableSet[m₀] t₂ := hmY t₂ ht₂
      have ht₂_AY : MeasurableSet[mA ⊔ mY] (t ∩ t₂) :=
        ((le_sup_left : mA ≤ mA ⊔ mY) t ht).inter ((le_sup_right : mY ≤ mA ⊔ mY) t₂ ht₂)
      have hint_t₂t : Integrable ((t ∩ t₂).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator (ht₀.inter ht₂₀)
      have hint_prod_W : Integrable (μ⟦s | mW⟧ * (t ∩ t₂).indicator (fun _ ↦ (1 : ℝ))) μ := by
        refine hint_t₂t.norm.mono'
          (((stronglyMeasurable_condExp (μ := μ) (m := mW)).mono hmW).aestronglyMeasurable.mul
            hint_t₂t.aestronglyMeasurable) ?_
        filter_upwards [hs_bdd] with x hx
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hx
      have hpull_WY := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmWY
        ((stronglyMeasurable_condExp (μ := μ) (m := mW)
          (f := s.indicator (fun _ ↦ (1 : ℝ)))).mono le_sup_left)
        hint_t 1 hs_bdd
      have hpull_W := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmW
        (stronglyMeasurable_condExp (μ := μ) (m := mW) (f := s.indicator (fun _ ↦ (1 : ℝ))))
        hint_t₂t 1 hs_bdd
      have hci := (condIndep_iff mW mZ (mA ⊔ mY) hmW hmZ hmAY μ).mp hind s (t ∩ t₂) hs ht₂_AY
      have h1 : ∫ x in t₁ ∩ t₂, (μ⟦s | mW⟧ * μ⟦t | mW ⊔ mY⟧) x ∂μ =
          ∫ x in t₁ ∩ t₂, (μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ))) x ∂μ := by
        rw [← setIntegral_condExp hmWY
          (hint_t.norm.mono'
            (((stronglyMeasurable_condExp (μ := μ) (m := mW)).mono
              hmW).aestronglyMeasurable.mul hint_t.aestronglyMeasurable)
            (hs_bdd.mono fun x hx ↦ by
              rw [Pi.mul_apply, norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) hx))
          (((le_sup_left : mW ≤ mW ⊔ mY) t₁ ht₁).inter ((le_sup_right : mY ≤ mW ⊔ mY) t₂ ht₂))]
        refine setIntegral_congr_ae (ht₁₀.inter ht₂₀) ?_
        filter_upwards [hpull_WY] with x hx _
        exact hx.symm
      have h2 : ∫ x in t₁ ∩ t₂, (μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ))) x ∂μ =
          ∫ x in t₁, (μ⟦s | mW⟧ * (t ∩ t₂).indicator (fun _ ↦ (1 : ℝ))) x ∂μ := by
        rw [← integral_indicator (ht₁₀.inter ht₂₀), ← integral_indicator ht₁₀]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> by_cases hxt : x ∈ t <;>
          simp [hx₁, hx₂, hxt]
      have h3 : ∫ x in t₁, (μ⟦s | mW⟧ * (t ∩ t₂).indicator (fun _ ↦ (1 : ℝ))) x ∂μ =
          ∫ x in t₁, (μ⟦s ∩ (t ∩ t₂) | mW⟧) x ∂μ := by
        rw [← setIntegral_condExp hmW hint_prod_W ht₁]
        refine setIntegral_congr_ae ht₁₀ ?_
        filter_upwards [hpull_W, hci] with x hpx hcix _
        exact hpx.trans hcix.symm
      have h4 : ∫ x in t₁, (μ⟦s ∩ (t ∩ t₂) | mW⟧) x ∂μ =
          ∫ x in t₁ ∩ t₂, (s ∩ t).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        rw [setIntegral_condExp hmW
          ((integrable_const (1 : ℝ)).indicator (hs₀.inter (ht₀.inter ht₂₀))) ht₁,
          ← integral_indicator ht₁₀, ← integral_indicator (ht₁₀.inter ht₂₀)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> by_cases hxs : x ∈ s <;>
          by_cases hxt : x ∈ t <;> simp [hx₁, hx₂, hxs, hxt]
      exact h1.trans (h2.trans (h3.trans h4))
    · intro u hu ih
      have hu₀ : MeasurableSet[m₀] u := hmWY u hu
      have h_univ : ∫ x, (μ⟦s | mW⟧ * μ⟦t | mW ⊔ mY⟧) x ∂μ =
          ∫ x, (s ∩ t).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        have hpull_all := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmWY
          ((stronglyMeasurable_condExp (μ := μ) (m := mW)
            (f := s.indicator (fun _ ↦ (1 : ℝ)))).mono le_sup_left)
          hint_t 1 hs_bdd
        have h_int_eq : ∫ x, (μ⟦s | mW⟧ * μ⟦t | mW ⊔ mY⟧) x ∂μ =
            ∫ x, (μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ))) x ∂μ := by
          rw [← integral_condExp hmWY (f := μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ)))]
          exact integral_congr_ae hpull_all.symm
        rw [h_int_eq]
        have hpull_W0 := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmW
          (stronglyMeasurable_condExp (μ := μ) (m := mW) (f := s.indicator (fun _ ↦ (1 : ℝ))))
          hint_t 1 hs_bdd
        have hci0 := (condIndep_iff mW mZ (mA ⊔ mY) hmW hmZ hmAY μ).mp hind s t hs
          ((le_sup_left : mA ≤ mA ⊔ mY) t ht)
        rw [← integral_condExp hmW (f := μ⟦s | mW⟧ * t.indicator (fun _ ↦ (1 : ℝ))),
          ← integral_condExp hmW (f := (s ∩ t).indicator (fun _ ↦ (1 : ℝ)))]
        refine integral_congr_ae ?_
        filter_upwards [hpull_W0, hci0] with x hpx hcix
        exact hpx.trans hcix.symm
      rw [← integral_add_compl hu₀ hint_prod, ← integral_add_compl hu₀ hint_st] at h_univ
      linarith
    · intro f hdisj hf ih
      have hf₀ : ∀ i, MeasurableSet[m₀] (f i) := fun i ↦ hmWY (f i) (hf i)
      rw [integral_iUnion hf₀ hdisj hint_prod.integrableOn,
        integral_iUnion hf₀ hdisj hint_st.integrableOn]
      exact tsum_congr ih
  filter_upwards [h_main, hs_eq] with x hm hse
  simp only [Pi.mul_apply] at hm ⊢
  rw [hm, hse]

/-- Deterministic conditioning: if `CondIndep mW mZ mB` and `mY ≤ mW ⊔ mB`, then
`CondIndep (mW ⊔ mY) mZ mB`. -/
lemma condIndep_det_cond {Ω : Type*} {mW mZ mB mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmB : mB ≤ m₀) (hmY : mY ≤ m₀)
    (hind : CondIndep mW mZ mB hmW μ) (hsub : mY ≤ mW ⊔ mB) :
    CondIndep (mW ⊔ mY) mZ mB (sup_le hmW hmY) μ := by
  have h1 := condIndep_sup_left_right hmW hmZ hmB hind
  have h2 := condIndep_of_condIndep_of_le_right h1 (sup_le le_sup_right hsub)
  exact condIndep_weakUnion hmW hmZ hmB hmY h2

/-- Contraction: `CondIndep mW mZ mA` and `CondIndep (mW ⊔ mA) mZ mY` imply
`CondIndep mW mZ (mA ⊔ mY)`. -/
lemma condIndep_contraction {Ω : Type*} {mW mZ mA mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmA : mA ≤ m₀) (hmY : mY ≤ m₀)
    (hind₁ : CondIndep mW mZ mA hmW μ)
    (hind₂ : CondIndep (mW ⊔ mA) mZ mY (sup_le hmW hmA) μ) :
    CondIndep mW mZ (mA ⊔ mY) hmW μ := by
  have hmWA : mW ⊔ mA ≤ m₀ := sup_le hmW hmA
  refine CondIndepSets.condIndep hmZ (sup_le hmA hmY)
    (@MeasurableSpace.isPiSystem_measurableSet Ω mZ)
    (isPiSystem_inter_measurable mA mY) (@MeasurableSpace.generateFrom_measurableSet Ω mZ).symm
    (sup_eq_generateFrom_inter hmA hmY) ?_
  rw [condIndepSets_iff mW hmW _ _ (fun s hs ↦ hmZ s hs)
    (by rintro _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩; exact (hmA t₁ ht₁).inter (hmY t₂ ht₂)) μ]
  rintro s _ hs ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  have hs₀ : MeasurableSet[m₀] s := hmZ s hs
  have ht₁₀ : MeasurableSet[m₀] t₁ := hmA t₁ ht₁
  have ht₂₀ : MeasurableSet[m₀] t₂ := hmY t₂ ht₂
  have hs_eq : μ⟦s | mW ⊔ mA⟧ =ᵐ[μ] μ⟦s | mW⟧ :=
    condExp_indicator_eq_of_condIndep hmW hmZ hmA hind₁ hs
  have hci₂ := (condIndep_iff (mW ⊔ mA) mZ mY hmWA hmZ hmY μ).mp hind₂ s t₂ hs ht₂
  have hint_t₂ : Integrable (t₂.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ht₂₀
  have hs_bdd := condExp_indicator_norm_le_one (μ := μ) hmW hs₀
  have h_inner : μ[(s ∩ (t₁ ∩ t₂)).indicator (fun _ ↦ (1 : ℝ)) | mW ⊔ mA] =ᵐ[μ]
      μ⟦s | mW⟧ * (t₁.indicator (fun _ ↦ (1 : ℝ)) * μ⟦t₂ | mW ⊔ mA⟧) := by
    have heq : (s ∩ (t₁ ∩ t₂)).indicator (fun _ ↦ (1 : ℝ)) =
        t₁.indicator (fun _ ↦ (1 : ℝ)) * (s ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> by_cases hxs : x ∈ s <;>
        simp [hx₁, hx₂, hxs]
    rw [heq]
    have hpull := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmWA
      ((@stronglyMeasurable_const _ _ (mW ⊔ mA) _ (1 : ℝ)).indicator
        ((le_sup_right : mA ≤ mW ⊔ mA) t₁ ht₁))
      ((integrable_const (1 : ℝ)).indicator (hs₀.inter ht₂₀)) 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t₁ <;> simp [hx])
    filter_upwards [hpull, hci₂, hs_eq] with x hpx hc2 hse
    simp only [Pi.mul_apply] at hpx hc2 hse ⊢
    rw [hpx, hc2, hse]
    ring
  have h_outer1 : μ[(s ∩ (t₁ ∩ t₂)).indicator (fun _ ↦ (1 : ℝ)) | mW] =ᵐ[μ]
      μ[μ⟦s | mW⟧ * (t₁.indicator (fun _ ↦ (1 : ℝ)) * μ⟦t₂ | mW ⊔ mA⟧) | mW] :=
    (condExp_condExp_of_le (le_sup_left : mW ≤ mW ⊔ mA) hmWA).symm.trans
      (condExp_congr_ae h_inner)
  have h_pull_W := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmW
    (stronglyMeasurable_condExp (μ := μ) (m := mW) (f := s.indicator (fun _ ↦ (1 : ℝ))))
    ((integrable_condExp (μ := μ) (m := mW ⊔ mA)
      (f := t₂.indicator (fun _ ↦ (1 : ℝ)))).norm.mono'
      (((@stronglyMeasurable_const _ _ m₀ _ (1 : ℝ)).indicator ht₁₀).aestronglyMeasurable.mul
        ((stronglyMeasurable_condExp (μ := μ) (m := mW ⊔ mA)
          (f := t₂.indicator (fun _ ↦ (1 : ℝ)))).mono hmWA).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Pi.mul_apply, norm_mul]
        by_cases hx : x ∈ t₁ <;> simp [hx])) 1 hs_bdd
  have h_t₁₂ : μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | mW] =ᵐ[μ]
      μ[t₁.indicator (fun _ ↦ (1 : ℝ)) * μ⟦t₂ | mW ⊔ mA⟧ | mW] := by
    have heq : (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) =
        t₁.indicator (fun _ ↦ (1 : ℝ)) * t₂.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx₁ : x ∈ t₁ <;> by_cases hx₂ : x ∈ t₂ <;> simp [hx₁, hx₂]
    rw [heq]
    have hpull2 := condExp_stronglyMeasurable_mul_of_bound (μ := μ) hmWA
      ((@stronglyMeasurable_const _ _ (mW ⊔ mA) _ (1 : ℝ)).indicator
        ((le_sup_right : mA ≤ mW ⊔ mA) t₁ ht₁))
      hint_t₂ 1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ t₁ <;> simp [hx])
    exact (condExp_condExp_of_le (le_sup_left : mW ≤ mW ⊔ mA) hmWA).symm.trans
      (condExp_congr_ae hpull2)
  filter_upwards [h_outer1, h_pull_W, h_t₁₂] with x ho hp ht
  simp only [Pi.mul_apply] at ho hp ht ⊢
  rw [ho, hp, ← ht]

/-- Shifting a $\sigma$-algebra `mC` from the conditioned side into the conditioning
$\sigma$-algebra when `mC` is conditionally independent of `mB` given `mW ⊔ mA`. -/
lemma condIndep_shift_cond_of_condIndep_left {Ω : Type*} {mW mA mB mC : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmA : mA ≤ m₀) (hmB : mB ≤ m₀) (hmC : mC ≤ m₀)
    (hAB : CondIndep mW mA mB hmW μ)
    (hC : CondIndep (mW ⊔ mA) mC mB (sup_le hmW hmA) μ) :
    CondIndep (mW ⊔ mC) mA mB (sup_le hmW hmC) μ := by
  have h1 : CondIndep mW mB (mA ⊔ mC) hmW μ :=
    condIndep_contraction hmW hmB hmA hmC hAB.symm hC.symm
  exact (condIndep_weakUnion hmW hmB hmA hmC h1).symm

/-- Unconditional independence `Indep m₁ m₂` is conditional independence given `⊥`. -/
lemma condIndep_bot_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (hind : Indep m₁ m₂ μ) :
    CondIndep ⊥ m₁ m₂ bot_le μ := by
  rw [condIndep_iff ⊥ m₁ m₂ bot_le hm₁ hm₂ μ]
  intro s t hs ht
  have hs₀ : MeasurableSet[m₀] s := hm₁ s hs
  have ht₀ : MeasurableSet[m₀] t := hm₂ t ht
  have hst := condExp_indep_eq le_rfl bot_le
    ((@stronglyMeasurable_const _ _ m₀ _ (1 : ℝ)).indicator (hs₀.inter ht₀))
    (indep_bot_right m₀ (μ := μ))
  have hs' := condExp_indep_eq le_rfl bot_le
    ((@stronglyMeasurable_const _ _ m₀ _ (1 : ℝ)).indicator hs₀)
    (indep_bot_right m₀ (μ := μ))
  have ht' := condExp_indep_eq le_rfl bot_le
    ((@stronglyMeasurable_const _ _ m₀ _ (1 : ℝ)).indicator ht₀)
    (indep_bot_right m₀ (μ := μ))
  have hind_st : μ (s ∩ t) = μ s * μ t := (Indep_iff m₁ m₂ μ).mp hind s t hs ht
  filter_upwards [hst, hs', ht'] with x h1 h2 h3
  simp only [Pi.mul_apply]
  rw [h1, h2, h3]
  simp only [integral_indicator_const _ (hs₀.inter ht₀), integral_indicator_const _ hs₀,
    integral_indicator_const _ ht₀, smul_eq_mul, mul_one, measureReal_def, hind_st,
    ENNReal.toReal_mul]

/-- Joint independence `IndepFun U (Z, W)` implies `CondIndep (comap W) (comap U) (comap Z)`. -/
lemma condIndep_of_indepFun_left {Ω 𝒰 𝒵 𝒲 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → 𝒰} {Z : Ω → 𝒵} {W : Ω → 𝒲}
    (hU : Measurable U) (hZ : Measurable Z) (hW : Measurable W)
    (hind : IndepFun U (fun ω ↦ (Z ω, W ω)) μ) :
    CondIndep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap Z inferInstance) hW.comap_le μ := by
  have hU_ind : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Z ω, W ω)) inferInstance) μ := hind
  have h_le_ZW : MeasurableSpace.comap W inferInstance ⊔
      MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Z ω, W ω)) inferInstance := by
    refine sup_le ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Set.univ ×ˢ s, MeasurableSet.univ.prod hs, by ext ω; simp⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨s ×ˢ Set.univ, hs.prod MeasurableSet.univ, by ext ω; simp⟩
  have hind' : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap W inferInstance ⊔ MeasurableSpace.comap Z inferInstance) μ :=
    indep_of_indep_of_le_right hU_ind h_le_ZW
  have hcond := condIndep_bot_of_indep hU.comap_le
    (sup_le hW.comap_le hZ.comap_le) hind'
  have hw := condIndep_weakUnion bot_le hU.comap_le hZ.comap_le hW.comap_le
    (by simpa only [sup_comm] using hcond)
  simpa only [bot_sup_eq] using hw

/-- `Indep mZ (mW ⊔ mB)` implies `CondIndep mW mZ mB`. -/
lemma condIndep_of_indep_sup {Ω : Type*} {mW mZ mB : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmB : mB ≤ m₀)
    (hind : Indep mZ (mW ⊔ mB) μ) :
    CondIndep mW mZ mB hmW μ := by
  have hcond := condIndep_bot_of_indep hmZ (sup_le hmW hmB) hind
  have hw := condIndep_weakUnion bot_le hmZ hmB hmW (by simpa only [sup_comm] using hcond)
  simpa only [bot_sup_eq] using hw

/-- Adjoining an independent $\sigma$-algebra `mY` to the right-hand side of `CondIndep mW mZ mA`.
-/
lemma condIndep_sup_right_of_indep_sup {Ω : Type*} {mW mZ mA mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmA : mA ≤ m₀) (hmY : mY ≤ m₀)
    (hind : CondIndep mW mZ mA hmW μ) (hY : Indep mY (mW ⊔ mZ ⊔ mA) μ) :
    CondIndep mW mZ (mA ⊔ mY) hmW μ := by
  have hY' : Indep mY ((mW ⊔ mA) ⊔ mZ) μ := by
    refine indep_of_indep_of_le_right hY ?_
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (le_sup_right.trans le_sup_left)
  have hcondY : CondIndep (mW ⊔ mA) mZ mY (sup_le hmW hmA) μ :=
    (condIndep_of_indep_sup (sup_le hmW hmA) hmY hmZ hY').symm
  exact condIndep_contraction hmW hmZ hmA hmY hind hcondY

/-- Mutual independence of three $\sigma$-algebras implies `CondIndep m₃ m₁ m₂`. -/
lemma condIndep_of_indep_of_indep_sup {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (hm₃ : m₃ ≤ m₀)
    (h12 : Indep m₁ m₂ μ) (h3 : Indep m₃ (m₁ ⊔ m₂) μ) :
    CondIndep m₃ m₁ m₂ hm₃ μ := by
  rw [condIndep_iff m₃ m₁ m₂ hm₃ hm₁ hm₂ μ]
  intro s t hs ht
  have hs₀ : MeasurableSet[m₀] s := hm₁ s hs
  have ht₀ : MeasurableSet[m₀] t := hm₂ t ht
  have h12_st : μ (s ∩ t) = μ s * μ t := (Indep_iff m₁ m₂ μ).mp h12 s t hs ht
  have hind_st : Indep (m₁ ⊔ m₂) m₃ μ := h3.symm
  have hst := condExp_indep_eq (sup_le hm₁ hm₂) hm₃
    ((@stronglyMeasurable_const _ _ (m₁ ⊔ m₂) _ (1 : ℝ)).indicator
      (((le_sup_left : m₁ ≤ m₁ ⊔ m₂) s hs).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) t ht))) hind_st
  have hs' := condExp_indep_eq (sup_le hm₁ hm₂) hm₃
    ((@stronglyMeasurable_const _ _ (m₁ ⊔ m₂) _ (1 : ℝ)).indicator
      ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) s hs)) hind_st
  have ht' := condExp_indep_eq (sup_le hm₁ hm₂) hm₃
    ((@stronglyMeasurable_const _ _ (m₁ ⊔ m₂) _ (1 : ℝ)).indicator
      ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) t ht)) hind_st
  filter_upwards [hst, hs', ht'] with x h1 h2 h3'
  simp only [Pi.mul_apply]
  rw [h1, h2, h3']
  simp only [integral_indicator_const _ (hs₀.inter ht₀), integral_indicator_const _ hs₀,
    integral_indicator_const _ ht₀, smul_eq_mul, mul_one, measureReal_def, h12_st,
    ENNReal.toReal_mul]

/-- Adjoining an independent $\sigma$-algebra `mY` to the conditioning $\sigma$-algebra preserves
`CondIndep mW mZ mB`. -/
lemma condIndep_adjoin_indep {Ω : Type*} {mW mZ mB mY : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmW : mW ≤ m₀) (hmZ : mZ ≤ m₀) (hmB : mB ≤ m₀) (hmY : mY ≤ m₀)
    (hind : CondIndep mW mZ mB hmW μ) (hY : Indep mY (mW ⊔ mZ ⊔ mB) μ) :
    CondIndep (mW ⊔ mY) mZ mB (sup_le hmW hmY) μ := by
  have hY' : Indep mY ((mW ⊔ mB) ⊔ mZ) μ := by
    refine indep_of_indep_of_le_right hY ?_
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (le_sup_right.trans le_sup_left)
  have hcondY : CondIndep (mW ⊔ mB) mZ mY (sup_le hmW hmB) μ :=
    (condIndep_of_indep_sup (sup_le hmW hmB) hmY hmZ hY').symm
  have hcontr : CondIndep mW mZ (mB ⊔ mY) hmW μ :=
    condIndep_contraction hmW hmZ hmB hmY hind hcondY
  exact condIndep_weakUnion hmW hmZ hmB hmY hcontr

/-- Conditional covariance matrix invariance: if `m₁ ≤ m₂` and `CondIndep m₁ (comap θ) m₂`, then
`condCovMatrix μ m₂ θ θ =ᵐ[μ] condCovMatrix μ m₁ θ θ`. -/
lemma condCovMatrix_ae_eq_of_condIndep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {d : ℕ} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : Measurable θ) (hθ : MemLp θ 2 μ)
    (hind : CondIndep m₁ (MeasurableSpace.comap θ inferInstance) m₂ (hm₁₂.trans hm₂) μ) :
    condCovMatrix μ m₂ θ θ =ᵐ[μ] condCovMatrix μ m₁ θ θ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hmθ : MeasurableSpace.comap θ inferInstance ≤ m₀ := hθ_meas.comap_le
  have hsup : m₁ ⊔ m₂ = m₂ := sup_of_le_right hm₁₂
  have hentry (p : Fin d × Fin d) : ∀ᵐ ω ∂μ,
      condCovMatrix μ m₂ θ θ ω p.1 p.2 = condCovMatrix μ m₁ θ θ ω p.1 p.2 := by
    let f₁ : Ω → ℝ := fun ω ↦ (θ ω).ofLp p.1
    let f₂ : Ω → ℝ := fun ω ↦ (θ ω).ofLp p.2
    have hf₁_lp : MemLp f₁ 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) p.1).comp_memLp' hθ
    have hf₂_lp : MemLp f₂ 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) p.2).comp_memLp' hθ
    have hf₁_sm : StronglyMeasurable[MeasurableSpace.comap θ inferInstance] f₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.measurable.comp
        (comap_measurable θ)).stronglyMeasurable
    have hf₂_sm : StronglyMeasurable[MeasurableSpace.comap θ inferInstance] f₂ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable.comp
        (comap_measurable θ)).stronglyMeasurable
    have hf₁₂_sm : StronglyMeasurable[MeasurableSpace.comap θ inferInstance] (f₁ * f₂) :=
      hf₁_sm.mul hf₂_sm
    have he1 : μ[f₁ | m₂] =ᵐ[μ] μ[f₁ | m₁] := by
      simpa only [hsup] using
        condExp_eq_of_condIndep hm₁ hmθ hm₂ hind hf₁_sm (hf₁_lp.integrable one_le_two)
    have he2 : μ[f₂ | m₂] =ᵐ[μ] μ[f₂ | m₁] := by
      simpa only [hsup] using
        condExp_eq_of_condIndep hm₁ hmθ hm₂ hind hf₂_sm (hf₂_lp.integrable one_le_two)
    have he12 : μ[f₁ * f₂ | m₂] =ᵐ[μ] μ[f₁ * f₂ | m₁] := by
      simpa only [hsup] using
        condExp_eq_of_condIndep hm₁ hmθ hm₂ hind hf₁₂_sm (hf₁_lp.integrable_mul hf₂_lp)
    have hc₂ := condCov_ae_eq_condExp_mul_sub_mul_condExp (μ := μ) hm₂ hf₁_lp hf₂_lp
    have hc₁ := condCov_ae_eq_condExp_mul_sub_mul_condExp (μ := μ) hm₁ hf₁_lp hf₂_lp
    filter_upwards [hc₂, hc₁, he1, he2, he12] with ω h2 h1 e1 e2 e12
    rw [condCovMatrix_apply, condCovMatrix_apply]
    simp only [condCov_def, Pi.sub_apply, Pi.mul_apply] at h2 h1 ⊢
    change μ[(f₁ - μ[f₁ | m₂]) * (f₂ - μ[f₂ | m₂]) | m₂] ω =
      μ[(f₁ - μ[f₁ | m₁]) * (f₂ - μ[f₂ | m₁]) | m₁] ω
    rw [h2, e12, e1, e2, ← h1]
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  ext i j
  exact hω (i, j)

private lemma exists_countablePartition_piSystem (β : Type*) [MeasurableSpace β]
    [StandardBorelSpace β] :
    ∃ C : Set (Set β), C.Countable ∧ IsPiSystem C ∧
      MeasurableSpace.generateFrom C = ‹MeasurableSpace β› ∧
      ∀ s ∈ C, MeasurableSet s := by
  let C : Set (Set β) := ⋃ n, MeasurableSpace.countablePartition β n
  have hC_count : C.Countable :=
    Set.countable_iUnion fun n ↦ (MeasurableSpace.finite_countablePartition β n).countable
  have hC_gen : MeasurableSpace.generateFrom C = ‹MeasurableSpace β› :=
    MeasurableSpace.generateFrom_iUnion_countablePartition β
  have h_subset_part {n m : ℕ} {s t : Set β}
      (hsn : s ∈ MeasurableSpace.countablePartition β n)
      (htm : t ∈ MeasurableSpace.countablePartition β m)
      (hnm : n ≤ m) (hne : (s ∩ t).Nonempty) : s ∩ t ∈ C := by
    have hsm : MeasurableSet[
        MeasurableSpace.generateFrom (MeasurableSpace.countablePartition β m)] s :=
      (monotone_nat_of_le_succ (MeasurableSpace.generateFrom_countablePartition_le_succ β) hnm) _
        (MeasurableSpace.measurableSet_generateFrom hsn)
    obtain ⟨S, hS_sub, rfl⟩ :=
      (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff m s).mp hsm
    obtain ⟨x, hxS, hxt⟩ := hne
    obtain ⟨u, huS, hxu⟩ := Set.mem_sUnion.mp hxS
    have hut : u = t := by
      by_contra hne_ut
      exact Set.disjoint_left.mp
        (MeasurableSpace.disjoint_countablePartition (hS_sub huS) htm hne_ut) hxu hxt
    have hst : (⋃₀ (S : Set (Set β))) ∩ t = t := by
      ext y
      refine ⟨fun hy ↦ hy.2, fun hyt ↦ ⟨Set.mem_sUnion.mpr ⟨u, huS, hut ▸ hyt⟩, hyt⟩⟩
    rw [hst]
    exact Set.mem_iUnion.mpr ⟨m, htm⟩
  have hC_pi : IsPiSystem C := by
    intro s hs t ht hne
    rcases Set.mem_iUnion.mp hs with ⟨n, hsn⟩
    rcases Set.mem_iUnion.mp ht with ⟨m, htm⟩
    rcases le_total n m with hnm | hmn
    · exact h_subset_part hsn htm hnm hne
    · rw [Set.inter_comm]
      exact h_subset_part htm hsn hmn (by rwa [Set.inter_comm])
  have hC_meas : ∀ s ∈ C, MeasurableSet s := by
    intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨n, hsn⟩
    exact MeasurableSpace.measurableSet_countablePartition n hsn
  exact ⟨C, hC_count, hC_pi, hC_gen, hC_meas⟩

/-- Regular conditional distribution invariance under a measurable projection `proj : ℋ₁ → ℋ₀`
when `Z` is conditionally independent of `H₁` given `H₀`. -/
lemma condDistrib_ae_eq_of_condIndep_proj {Ω ℋ₀ ℋ₁ β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace ℋ₀] [MeasurableSpace ℋ₁]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H₀ : Ω → ℋ₀} {H₁ : Ω → ℋ₁} (hH₀ : Measurable H₀) (hH₁ : Measurable H₁)
    (proj : ℋ₁ → ℋ₀) (hproj : Measurable proj) (hcomp : ∀ ω, proj (H₁ ω) = H₀ ω)
    {Z : Ω → β} (hZ : Measurable Z)
    (hind : CondIndep (MeasurableSpace.comap H₀ inferInstance)
      (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap H₁ inferInstance) hH₀.comap_le μ) :
    ∀ᵐ ω ∂μ, condDistrib Z H₁ μ (H₁ ω) = condDistrib Z H₀ μ (H₀ ω) := by
  have hle : MeasurableSpace.comap H₀ inferInstance ≤ MeasurableSpace.comap H₁ inferInstance := by
    have heq : H₀ = proj ∘ H₁ := funext fun ω ↦ (hcomp ω).symm
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  have hsup : MeasurableSpace.comap H₀ inferInstance ⊔
      MeasurableSpace.comap H₁ inferInstance = MeasurableSpace.comap H₁ inferInstance :=
    sup_of_le_right hle
  have h_eq_set (s : Set β) (hs : MeasurableSet s) :
      ∀ᵐ ω ∂μ, condDistrib Z H₁ μ (H₁ ω) s = condDistrib Z H₀ μ (H₀ ω) s := by
    have hce : μ⟦Z ⁻¹' s | MeasurableSpace.comap H₁ inferInstance⟧ =ᵐ[μ]
        μ⟦Z ⁻¹' s | MeasurableSpace.comap H₀ inferInstance⟧ := by
      rw [← hsup]
      exact condExp_indicator_eq_of_condIndep hH₀.comap_le hZ.comap_le hH₁.comap_le hind
        ⟨s, hs, rfl⟩
    have h1 := condDistrib_ae_eq_condExp (μ := μ) hH₁ hZ hs
    have h0 := condDistrib_ae_eq_condExp (μ := μ) hH₀ hZ hs
    filter_upwards [h1, h0, hce] with ω hω1 hω0 hωce
    have hreal : (condDistrib Z H₁ μ (H₁ ω)).real s = (condDistrib Z H₀ μ (H₀ ω)).real s := by
      rw [hω1, hωce, ← hω0]
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  obtain ⟨C, hC_count, hC_pi, hC_gen, hC_meas⟩ := exists_countablePartition_piSystem β
  have hae : ∀ᵐ ω ∂μ, ∀ s ∈ C, condDistrib Z H₁ μ (H₁ ω) s = condDistrib Z H₀ μ (H₀ ω) s := by
    rw [ae_ball_iff hC_count]
    intro s hs
    exact h_eq_set s (hC_meas s hs)
  filter_upwards [hae] with ω hω
  exact ext_of_generate_finite C hC_gen.symm hC_pi hω (by simp)

/-- Lifting pointwise a.s. equality of regular conditional distributions along a measurable
projection `proj : ℋ₁ → ℋ₀` to `μ.map H₁`-a.e. kernel equality. -/
lemma ae_map_condDistrib_eq_of_ae {Ω ℋ₀ ℋ₁ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℋ₀] [MeasurableSpace ℋ₁]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H₀ : Ω → ℋ₀} {H₁ : Ω → ℋ₁} (hH₁ : Measurable H₁)
    (proj : ℋ₁ → ℋ₀) (hproj : Measurable proj) (hcomp : ∀ ω, proj (H₁ ω) = H₀ ω)
    {Z : Ω → β}
    (hae : ∀ᵐ ω ∂μ, condDistrib Z H₁ μ (H₁ ω) = condDistrib Z H₀ μ (H₀ ω)) :
    condDistrib Z H₁ μ =ᵐ[μ.map H₁] fun h₁ ↦ condDistrib Z H₀ μ (proj h₁) := by
  obtain ⟨C, hC_count, hC_pi, hC_gen, hC_meas⟩ := exists_countablePartition_piSystem β
  have hset_meas : MeasurableSet
      { h₁ : ℋ₁ | ∀ s ∈ C, condDistrib Z H₁ μ h₁ s = condDistrib Z H₀ μ (proj h₁) s } := by
    have heq : { h₁ : ℋ₁ | ∀ s ∈ C, condDistrib Z H₁ μ h₁ s = condDistrib Z H₀ μ (proj h₁) s } =
        ⋂ s ∈ C, { h₁ : ℋ₁ | condDistrib Z H₁ μ h₁ s = condDistrib Z H₀ μ (proj h₁) s } := by
      ext h₁; simp
    rw [heq]
    refine MeasurableSet.biInter hC_count fun s hs ↦ ?_
    have hs_meas := hC_meas s hs
    exact measurableSet_eq_fun ((condDistrib Z H₁ μ).measurable_coe hs_meas)
      (((condDistrib Z H₀ μ).measurable_coe hs_meas).comp hproj)
  have hae_set : ∀ᵐ h₁ ∂μ.map H₁,
      ∀ s ∈ C, condDistrib Z H₁ μ h₁ s = condDistrib Z H₀ μ (proj h₁) s := by
    rw [ae_map_iff hH₁.aemeasurable hset_meas]
    filter_upwards [hae] with ω hω s _
    rw [hcomp ω, hω]
  filter_upwards [hae_set] with h₁ hh₁
  exact ext_of_generate_finite C hC_gen.symm hC_pi hh₁ (by simp)

end CondIndepCalculus

end Papers.arxiv_2403_11175

end
end
