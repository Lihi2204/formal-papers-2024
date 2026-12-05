module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01000.EstimationDefs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Covariance

/-!
# Inclusion of Variables and Asymptotic Variance Reduction (Lemma 4.1)

Formalization under standard Lean axioms of Lemma 4.1 from `arXiv:2410.01000v2` (Section 4 and
Appendix): augmenting a sufficient time-dependent adjustment set `B` with conditionally
independent predictors `G` (`A_k \perp G_k \mid B_k`) preserves propensity factors and
Definition 2 IPW/$g$-formula sufficiency, decomposes `paperEIF` into `paperEIF` on `(G, B)` plus
orthogonal martingale-type inclusion residuals (`inclusionResid`), and never increases the
asymptotic variance of `paperEIF` or its causal contrasts (`lemma4_1_paperEIF_variance`,
`lemma4_1_paperEIF_contrast_variance`) or of `trueEIF` when both `B` and `(G, B)` are nested.

## Main declarations

- `Papers.«arxiv-2410.01000».propensityFactor_ae_eq_of_inclusion`
- `Papers.«arxiv-2410.01000».lambdaProd_ae_eq_of_inclusion`
- `Papers.«arxiv-2410.01000».positivity_of_inclusion`
- `Papers.«arxiv-2410.01000».ipwEstimand_eq_of_inclusion`
- `Papers.«arxiv-2410.01000».isSufficientDfn2IPW_of_inclusion`
- `Papers.«arxiv-2410.01000».isSufficientDfn2GFormula_of_inclusion`
- `Papers.«arxiv-2410.01000».isSufficientDfn2GFormula_of_inclusion_of_nestedB`
- `Papers.«arxiv-2410.01000».inclusionResid`, `Papers.«arxiv-2410.01000».paperEIFTerm`
- `Papers.«arxiv-2410.01000».paperEIF_ae_eq_add_sum_inclusionResid`
- `Papers.«arxiv-2410.01000».condExp_inclusionResid_ae_eq_zero`
- `Papers.«arxiv-2410.01000».lemma4_1_paperEIF_variance_eq`,
  `Papers.«arxiv-2410.01000».lemma4_1_paperEIF_variance`,
  `Papers.«arxiv-2410.01000».lemma4_1_paperEIF_contrast_variance_eq`,
  `Papers.«arxiv-2410.01000».lemma4_1_paperEIF_contrast_variance`,
  `Papers.«arxiv-2410.01000».lemma4_1_trueEIF_variance_of_nested_eq`,
  `Papers.«arxiv-2410.01000».lemma4_1_trueEIF_variance_of_nested`,
  `Papers.«arxiv-2410.01000».lemma4_1_trueEIF_contrast_variance_of_nested`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Section 4 (`\label{lemma:1}`,
`\label{eq1.lemma1}`) and Appendix "Proof of Lemma 4.1" (`\label{eq:proof4.1.1}`–
`\label{eq:proof4.1.3}`); the non-nested `(G, B)` extension for `trueEIF` when `B` is nested is
formalized in `InclusionExtension.lean`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### Private Probability, Positivity, and Orthogonality Helpers -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*}

private lemma indicator_one_nonneg (E : Set Ω) (ω : Ω) :
    0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private lemma condExp_indicator_ne_zero_of_subset_of_le_aux {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[mΩ] E₁)
    (hE₂ : MeasurableSet[mΩ] E₂) (hsub : E₁ ⊆ E₂)
    (hpos : ∀ᵐ ω ∂P, P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₂] ω ≠ 0) :
    ∀ᵐ ω ∂P, P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω ≠ 0 := by
  classical
  let v₁ := P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₂]
  let v₂ := P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₁]
  have hv₁ : 0 ≤ᵐ[P] v₁ := condExp_nonneg (Filter.Eventually.of_forall (indicator_one_nonneg _))
  have hv₂ : 0 ≤ᵐ[P] v₂ := condExp_nonneg (Filter.Eventually.of_forall (indicator_one_nonneg _))
  let N := v₂ ⁻¹' Set.Iic (0 : ℝ)
  have hN₁ : MeasurableSet[m₁] N := stronglyMeasurable_condExp.measurable measurableSet_Iic
  have hv₂0 : v₂ =ᵐ[P.restrict N] 0 := by
    filter_upwards [ae_restrict_of_ae hv₂, ae_restrict_mem (hm₂ _ (hm₁ _ hN₁))] with _ h1 h2
    exact le_antisymm h2 h1
  have hv₁0 : v₁ =ᵐ[P.restrict N] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hv₁)
      integrable_condExp.integrableOn).mp ?_
    rw [setIntegral_condExp hm₂ ((integrable_const 1).indicator hE₁) (hm₁ _ hN₁)]
    refine le_antisymm ((integral_mono ((integrable_const 1).indicator hE₁).integrableOn
      ((integrable_const 1).indicator hE₂).integrableOn fun ω ↦ if h : ω ∈ E₁ then
        by simp [h, hsub h] else by simp [h, indicator_one_nonneg]).trans_eq ?_)
      (integral_nonneg (indicator_one_nonneg E₁))
    rw [← setIntegral_condExp (hm₁.trans hm₂) ((integrable_const 1).indicator hE₂) hN₁,
      integral_congr_ae hv₂0]; simp
  have hnotN : ∀ᵐ ω ∂P, ω ∉ N := (ae_restrict_iff' ((hm₁.trans hm₂) _ hN₁)).mp
    (by filter_upwards [ae_restrict_of_ae hpos, hv₁0] with ω hne h0 using hne h0)
  filter_upwards [hv₂, hnotN] with _ _ hnot using (lt_of_not_ge hnot).ne'

private lemma propensityFactor_pos_le_one [∀ k, MeasurableSpace (α k)]
    [∀ k, DiscreteMeasurableSpace (α k)] {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    (hpos : ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0) :
    ∀ᵐ ω ∂P, 0 < propensityFactor P A mC S a k ω ∧ propensityFactor P A mC S a k ω ≤ 1 := by
  classical
  have hu := condExp_nonneg (μ := P) (m := mC k)
    (Filter.Eventually.of_forall (indicator_one_nonneg (activeStepEvent A S a k)))
  have huv := condExp_mono (μ := P) (m := mC k)
    ((integrable_const (1 : ℝ)).indicator (measurableSet_activeStepEvent hA S a k))
    ((integrable_const (1 : ℝ)).indicator (measurableSet_activePastEvent hA S a k))
    (Filter.Eventually.of_forall fun ω ↦ if h : ω ∈ activeStepEvent A S a k then
      by simp [h, activeStepEvent_subset_activePastEvent A S a k h]
      else by simp [h, indicator_one_nonneg])
  filter_upwards [hu, huv, hpos, condExp_activePast_ne_zero_of_activeStep hA mC S a k hpos]
    with ω hu0 hle hs hp
  have hv0 := lt_of_le_of_ne (hu0.trans hle) hp.symm; rw [propensityFactor_apply]
  exact ⟨div_pos (lt_of_le_of_ne hu0 hs.symm) hv0, (div_le_one hv0).mpr hle⟩

private lemma lambdaProd_pos_le_one [∀ k, MeasurableSpace (α k)]
    [∀ k, DiscreteMeasurableSpace (α k)] {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (hpos : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0)
    (k : ℕ) : ∀ᵐ ω ∂P, 0 < lambdaProd P A mC S a k ω ∧ lambdaProd P A mC S a k ω ≤ 1 := by
  filter_upwards [ae_all_iff.mpr fun j ↦
    propensityFactor_pos_le_one hA mC S a j (hpos j)] with ω hω
  rw [lambdaProd_def]
  refine ⟨Finset.prod_pos fun j _ ↦ ?_, Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_⟩ <;>
    by_cases hj : j.1 < k <;> simp only [hj, ↓reduceIte]
  exacts [(hω j).1, zero_lt_one, (hω j).1.le, zero_le_one, (hω j).2, le_rfl]

omit [IsFiniteMeasure P] in
private lemma integrable_indicator_of_weighted_diff {m_cond : MeasurableSpace Ω} {E : Set Ω}
    {w f d : Ω → ℝ} (hw_ae : w =ᵐ[P] fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω / d ω)
    (hd_aem : AEStronglyMeasurable[mΩ] d P) (hd_bounds : ∀ᵐ ω ∂P, 0 < d ω ∧ d ω ≤ 1)
    (hwdiff_int : Integrable (fun ω ↦ w ω * (f ω - condExpOnEvent P m_cond E f ω)) P) :
    Integrable (E.indicator f) P := by
  set g := condExpOnEvent P m_cond E f
  have hdiff_ae : E.indicator (fun ω ↦ f ω - g ω) =ᵐ[P] fun ω ↦ d ω * (w ω * (f ω - g ω)) := by
    filter_upwards [hw_ae, hd_bounds] with ω hwω ⟨hd0, _⟩
    by_cases hω : ω ∈ E <;> simp [hω, show w ω = _ from by simpa [hω] using hwω]
    field_simp [hd0.ne']
  have hdiff_int : Integrable (E.indicator (fun ω ↦ f ω - g ω)) P := by
    refine Integrable.mono' hwdiff_int.norm
      ((hd_aem.mul hwdiff_int.aestronglyMeasurable).congr hdiff_ae.symm) ?_
    filter_upwards [hw_ae, hd_bounds] with ω hwω ⟨hd0, hd1⟩
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hwω,
        Set.indicator_of_mem hω, abs_of_pos (div_pos zero_lt_one hd0)]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_one_div hd0 hd1)
    · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
  by_contra hnot
  have hg0 : g = 0 := by ext ω; simp [g, condExpOnEvent_apply, condExp_of_not_integrable hnot]
  exact hnot ((show E.indicator (fun ω ↦ f ω - g ω) = E.indicator f by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω, hg0]) ▸ hdiff_int)

private lemma condExp_indicator_drop_of_subsigmaCondIndep
    {m_step m_f m_hist : MeasurableSpace Ω} (hm_step : m_step ≤ mΩ) (hm_f : m_f ≤ mΩ)
    (hm_hist : m_hist ≤ mΩ) {E : Set Ω} (hE_step : MeasurableSet[m_step] E) {f : Ω → ℝ}
    (hf_sm : StronglyMeasurable[m_f] f) (hf_int : Integrable (E.indicator f) P)
    (hCI : SubsigmaCondIndep m_step m_f m_hist P) :
    P[E.indicator f | m_step ⊔ m_hist] =ᵐ[P] P[E.indicator f | m_step] := by
  have hCI' := (subsigmaCondIndep_of_le_left hm_step le_rfl hm_hist).sup_left hm_step hm_step
    hm_f hm_hist (by simpa only [sup_idem] using hCI)
  rw [sup_comm m_step m_hist]
  exact condExp_ae_eq_of_subsigmaCondIndep hm_step (sup_le hm_step hm_f) hm_hist hCI'
    ((hf_sm.mono le_sup_right).indicator ((le_sup_left : m_step ≤ m_step ⊔ m_f) E hE_step)) hf_int

private lemma condExp_weighted_sub_condExpOnEvent_ae_eq_zero
    {m_base mE m_hist : MeasurableSpace Ω} (hm_base : m_base ≤ mΩ) (hmE : mE ≤ mΩ)
    (hm_hist : m_hist ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[mE] E)
    (hE_atom : ∀ ⦃t : Set Ω⦄, MeasurableSet[mE] t → E ∩ t = E ∨ E ∩ t = ∅)
    {w f : Ω → ℝ} (hw_sm : StronglyMeasurable[(m_base ⊔ mE) ⊔ m_hist] w)
    (hw_ind : ∀ᵐ ω ∂P, w ω = E.indicator w ω) (hf_int : Integrable (E.indicator f) P)
    (hdrop : P[E.indicator f | (m_base ⊔ mE) ⊔ m_hist] =ᵐ[P] P[E.indicator f | m_base ⊔ mE])
    (hwdiff_int : Integrable (fun ω ↦ w ω * (f ω - condExpOnEvent P m_base E f ω)) P) :
    P[fun ω ↦ w ω * (f ω - condExpOnEvent P m_base E f ω) | (m_base ⊔ mE) ⊔ m_hist] =ᵐ[P] 0 := by
  classical
  let m_step := m_base ⊔ mE; let m := m_step ⊔ m_hist; set g := condExpOnEvent P m_base E f
  have hm : m ≤ mΩ := sup_le (sup_le hm_base hmE) hm_hist
  have hE_step : MeasurableSet[m_step] E := (le_sup_right : mE ≤ m_step) E hE
  have hg_int := integrable_indicator_condExpOnEvent hm_base (hmE E hE) hf_int
  have h1 : P[E.indicator f | m_step] =ᵐ[P] E.indicator P[E.indicator f | m_step] := by
    simpa only [Set.indicator_indicator, Set.inter_self] using
      condExp_indicator (m := m_step) hf_int hE_step
  have h2 : E.indicator (condExpOnEvent P m_base E (E.indicator f)) = E.indicator g := by
    ext ω; by_cases hω : ω ∈ E <;>
      simp [g, hω, condExpOnEvent_apply, Set.indicator_indicator]
  have hce_f := hdrop.trans <| h1.trans <|
    h2 ▸ (indicator_condExpOnEvent_ae_eq_indicator_condExp hm_base hmE hE hE_atom hf_int).symm
  have hce_g : P[E.indicator g | m] =ᵐ[P] E.indicator g := EventuallyEq.of_eq <|
    condExp_of_stronglyMeasurable hm (((stronglyMeasurable_condExpOnEvent P m_base E f).mono
      (le_sup_left.trans le_sup_left)).indicator ((le_sup_left : m_step ≤ m) E hE_step)) hg_int
  let C : ℕ → Set Ω := fun N ↦ (fun ω ↦ ‖w ω‖) ⁻¹' Set.Iic (N : ℝ)
  have hN0 : ∀ N : ℕ, (C N).indicator (P[fun ω ↦ w ω * (f ω - g ω) | m]) =ᵐ[P] 0 := fun N ↦ by
    have hCm : MeasurableSet[m] (C N) := hw_sm.norm.measurable measurableSet_Iic
    let wN := (C N).indicator w; have hwN_m := hw_sm.indicator hCm
    have hsplit : (C N).indicator (fun ω ↦ w ω * (f ω - g ω)) =ᵐ[P]
        wN * E.indicator f - wN * E.indicator g := by
      filter_upwards [hw_ind] with ω hω
      by_cases hCN : ω ∈ C N <;> by_cases hEω : ω ∈ E <;> simp [wN, hCN, hEω, mul_sub,
        show ω ∉ E → w ω = 0 from fun h ↦ by simpa [Set.indicator_of_notMem h] using hω]
    have hint : ∀ {φ}, Integrable φ P → Integrable (wN * φ) P := fun {φ} hφ ↦
      Integrable.mono' (hφ.norm.const_mul (N : ℝ))
        ((hwN_m.mono hm).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Pi.mul_apply, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hω : ω ∈ C N
          · simp only [wN, Set.indicator_of_mem hω]; exact hω
          · simp [wN, hω])
    filter_upwards [condExp_indicator (m := m) hwdiff_int hCm, condExp_congr_ae (m := m) hsplit,
      condExp_sub (hint hf_int) (hint hg_int) m, condExp_mul_of_stronglyMeasurable_left hwN_m
      (hint hf_int) hf_int, condExp_mul_of_stronglyMeasurable_left hwN_m (hint hg_int) hg_int,
      hce_f, hce_g] with ω hl hc hr hp1 hp2 hfω hgω
    rw [← hl, hc, hr, Pi.sub_apply, hp1, hp2, Pi.mul_apply, Pi.mul_apply, hfω, hgω, sub_self]; rfl
  filter_upwards [ae_all_iff.mpr hN0] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge ‖w ω‖
  exact (Set.indicator_of_mem (hN : ω ∈ C N) _).symm.trans (hω N)

private lemma condExp_inclusionResid_ae_eq_zero_core {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Set Ω} {X πB J : Ω → ℝ} (hX_sm : StronglyMeasurable[m] X)
    (hπB_sm : StronglyMeasurable[m] πB) (hX_ind : ∀ ω, X ω = E.indicator X ω)
    (hπB_ne : ∀ᵐ ω ∂P, πB ω ≠ 0) (hJ_int : Integrable J P)
    (hJ_cond : E.indicator P[J | m] =ᵐ[P] E.indicator πB)
    (hR_int : Integrable (fun ω ↦ X ω * (J ω / πB ω - 1)) P) :
    P[fun ω ↦ X ω * (J ω / πB ω - 1) | m] =ᵐ[P] 0 := by
  let B : ℕ → Set Ω := fun N ↦ {ω | ‖X ω‖ ≤ (N : ℝ) ∧ (1 : ℝ) / ((N : ℝ) + 1) ≤ |πB ω|}
  have hN0 : ∀ N : ℕ, (B N).indicator (P[fun ω ↦ X ω * (J ω / πB ω - 1) | m]) =ᵐ[P] 0 :=
    fun N ↦ by
    have hBm : MeasurableSet[m] (B N) :=
      (hX_sm.norm.measurable measurableSet_Iic).inter (hπB_sm.norm.measurable measurableSet_Ici)
    let W₁ : Ω → ℝ := (B N).indicator (X / πB); let W₂ := (B N).indicator X
    have hW₁_m := (hX_sm.measurable.div hπB_sm.measurable).stronglyMeasurable.indicator hBm
    have hW₂_m := hX_sm.indicator hBm
    have hW₁_bdd : ∀ ω, ‖W₁ ω‖ ≤ (N : ℝ) * ((N : ℝ) + 1) := fun ω ↦ by
      by_cases hω : ω ∈ B N
      · simp only [W₁, Set.indicator_of_mem hω, Pi.div_apply, norm_div]
        have hle := div_le_div_of_nonneg_left (norm_nonneg (X ω)) (by positivity) hω.2
        rw [div_div_eq_mul_div, div_one] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hω.1 (by positivity))
      · simp only [W₁, Set.indicator_of_notMem hω, norm_zero]; positivity
    have hW₂_int : Integrable W₂ P := Integrable.mono' (integrable_const (N : ℝ))
      (hW₂_m.mono hm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦
        if hω : ω ∈ B N then by simpa [W₂, hω] using hω.1 else by simp [W₂, hω])
    have hW₁J_int : Integrable (W₁ * J) P := Integrable.mono' (hJ_int.norm.const_mul _)
      ((hW₁_m.mono hm).aestronglyMeasurable.mul hJ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (hW₁_bdd ω) (norm_nonneg _))
    have hsplit : (B N).indicator (fun ω ↦ X ω * (J ω / πB ω - 1)) = W₁ * J - W₂ := by
      ext ω; by_cases hω : ω ∈ B N <;> simp [W₁, W₂, hω]; ring
    filter_upwards [condExp_indicator (m := m) hR_int hBm, condExp_sub hW₁J_int hW₂_int m,
      condExp_mul_of_stronglyMeasurable_left hW₁_m hW₁J_int hJ_int, hJ_cond] with ω hl hr hp hJc
    rw [← hl, hsplit, hr, Pi.sub_apply, hp, Pi.mul_apply,
      condExp_of_stronglyMeasurable hm hW₂_m hW₂_int]
    have hmul_eq : W₁ ω * P[J | m] ω = W₂ ω := by
      by_cases hEω : ω ∈ E
      · rw [show P[J | m] ω = πB ω by simpa only [Set.indicator_of_mem hEω] using hJc]
        by_cases hω : ω ∈ B N
        · simp only [W₁, W₂, Set.indicator_of_mem hω, Pi.div_apply]
          exact div_mul_cancel₀ _ (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hω.2))
        · simp [W₁, W₂, hω]
      · have hX0 : X ω = 0 := by simpa [Set.indicator_of_notMem hEω] using hX_ind ω
        by_cases hBω : ω ∈ B N <;> simp [W₁, W₂, hBω, hX0]
    rw [hmul_eq, sub_self]; rfl
  filter_upwards [ae_all_iff.mpr hN0, hπB_ne] with ω hω hπne
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖X ω‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hπne)
  exact (Set.indicator_of_mem (⟨hN₁.trans (Nat.cast_le.mpr (le_max_left _ _)),
    le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_max_right N₁ N₂))) hN₂.le⟩ :
      ω ∈ B (max N₁ N₂)) _).symm.trans (hω _)

private lemma covariance_eq_zero_of_condExp_ae_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Z : Ω → ℝ} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P)
    (hZm : AEStronglyMeasurable[m] Z P) (hce : P[X | m] =ᵐ[P] 0) : cov[Z, X; P] = 0 := by
  have hEX : P[X] = 0 := by rw [← integral_condExp hm, integral_congr_ae hce]; simp
  let Z' := Z - fun _ ↦ P[Z]
  have hpull := condExp_mul_of_aestronglyMeasurable_left (hZm.sub aestronglyMeasurable_const)
    ((hZ.sub (memLp_const P[Z])).integrable_mul hX) (hX.integrable one_le_two) (m := m)
  rw [covariance, show (fun ω ↦ (Z ω - ∫ x, Z x ∂P) * (X ω - ∫ x, X x ∂P)) = fun ω ↦ (Z' * X) ω
    from funext fun ω ↦ by simp [Z', hEX], ← integral_condExp hm, integral_congr_ae
    (hpull.trans (show (Z' * P[X | m]) =ᵐ[P] 0 by
      filter_upwards [hce] with ω hω; simp [hω]))]; simp

private lemma variance_eq_add_sum_of_orthogonal {ι : Type*} [Fintype ι] {ψB ψGB : Ω → ℝ}
    {T : ι → Ω → ℝ} (hdecomp : ψB =ᵐ[P] fun ω ↦ ψGB ω + ∑ k : ι, T k ω)
    (hψGB : MemLp ψGB 2 P) (hT : ∀ k, MemLp (T k) 2 P) (hcov_cross : ∀ k, cov[ψGB, T k; P] = 0)
    (hcov_pair : ∀ i k, i ≠ k → cov[T i, T k; P] = 0) :
    asymptoticVariance P ψB = asymptoticVariance P ψGB + ∑ k : ι, asymptoticVariance P (T k) := by
  classical
  have hcov_sum : cov[ψGB, fun ω ↦ ∑ k : ι, T k ω; P] = 0 := by
    rw [covariance_fun_sum_right hT hψGB]; exact Finset.sum_eq_zero fun k _ ↦ hcov_cross k
  have hvar_sum : Var[fun ω ↦ ∑ k : ι, T k ω; P] = ∑ k : ι, Var[T k; P] := by
    rw [variance_fun_sum hT]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun k _ hki ↦ hcov_pair i k hki.symm)
      fun hi ↦ (hi (Finset.mem_univ i)).elim, covariance_self (hT i).aemeasurable]
  rw [asymptoticVariance_def, variance_congr hdecomp,
    variance_fun_add hψGB (memLp_finsetSum Finset.univ fun k _ ↦ hT k), hcov_sum, mul_zero,
    add_zero, hvar_sum]; simp [asymptoticVariance_def]

omit [IsFiniteMeasure P] in
private lemma asymptoticVariance_le_of_eq_add_sum {ι : Type*} [Fintype ι] {ψ₁ ψ₂ : Ω → ℝ}
    {R : ι → Ω → ℝ} (h : asymptoticVariance P ψ₁ =
      asymptoticVariance P ψ₂ + ∑ k : ι, asymptoticVariance P (R k)) :
    asymptoticVariance P ψ₂ ≤ asymptoticVariance P ψ₁ :=
  h ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
    rw [asymptoticVariance_def]; exact variance_nonneg _ P)

omit [IsFiniteMeasure P] in
private lemma contrastEIF_congr_ae {ι : Type*} [Fintype ι] (c : ι → ℝ) {f g : ι → Ω → ℝ}
    (hfg : ∀ i, f i =ᵐ[P] g i) : contrastEIF c f =ᵐ[P] contrastEIF c g := by
  filter_upwards [ae_all_iff.mpr hfg] with ω hω
  simp only [contrastEIF_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]

end PrivateHelpers

/-! ### 1. Propensity Invariance and Sufficiency under Inclusion -/

section InclusionPropensity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

/-- Step propensity invariance under inclusion (`Main.tex:482-489`, equation
`\label{eq:proof4.1.1}`): if `A k` is conditionally independent of `adjSigma A mG SG k` given
`adjSigma A mB SB k` and the joint step indicator is a.e. nonzero, `propensityFactor` agrees
`P`-a.e. between `(mG ⊔ mB, SG ∪ SB)` and `(mB, SB)`. -/
theorem propensityFactor_ae_eq_of_inclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) (k : Fin (p + 1)) :
    propensityFactor P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k =ᵐ[P]
      propensityFactor P A mB SB a k := by
  rw [propensityFactor_eq_condExpOnEvent, propensityFactor_eq_condExpOnEvent]
  have hunion : activePastEvent A (fun j ↦ SG j ∪ SB j) a k =
      activePastEvent A SB a k ∩ activePastEvent A SG a k := by
    rw [activePastEvent_union, Set.inter_comm]
  have hpast_pos := condExp_activePast_ne_zero_of_activeStep hA
    (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k (hpos_GB k)
  rw [sup_comm (mG k) (mB k), hunion]
  refine condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep (hmB k) (hmG k)
    (pastTrtSigma_le hA (SB k) k) (pastTrtSigma_le hA (SG k) k) (hA k).comap_le
    (measurableSet_pastTrtSigma_activePastEvent A SB a k)
    (fun _ ht ↦ activePastEvent_atom A SB a k ht)
    ((le_sup_right : pastTrtSigma A (SG k) k ≤ mG k ⊔ pastTrtSigma A (SG k) k) _
      (measurableSet_pastTrtSigma_activePastEvent A SG a k))
    (stronglyMeasurable_const.indicator ⟨{a k}, measurableSet_singleton _, rfl⟩)
    ((integrable_const 1).indicator ((hA k) (measurableSet_singleton _)))
    (by simpa only [adjSigma_def] using hCI_A k)
    (by simpa only [← hunion, sup_comm (mB k) (mG k)] using hpast_pos)

/-- Cumulative propensity product invariance under inclusion: `lambdaProd` on `(mG ⊔ mB, SG ∪ SB)`
agrees `P`-a.e. with `lambdaProd` on `(mB, SB)` for every `k : ℕ`. -/
theorem lambdaProd_ae_eq_of_inclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) (k : ℕ) :
    lambdaProd P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k =ᵐ[P]
      lambdaProd P A mB SB a k := by
  filter_upwards [ae_all_iff.mpr fun j ↦
    propensityFactor_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB j] with ω hω
  simp only [lambdaProd_def]
  exact Finset.prod_congr rfl fun j _ ↦ by
    by_cases hj : j.1 < k <;> simp only [hj, ↓reduceIte, hω j]

/-- Positivity transfer from `(G, B)` to `B`: if the step propensity indicator for
`(mG ⊔ mB, SG ∪ SB)` is a.e. nonzero, then the step propensity indicator for `(mB, SB)` is also
a.e. nonzero. -/
theorem positivity_of_inclusion {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    (hpos_GB : ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator
      (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) :
    ∀ᵐ ω ∂P, P[(activeStepEvent A SB a k).indicator (fun _ ↦ (1 : ℝ)) | mB k] ω ≠ 0 :=
  condExp_indicator_ne_zero_of_subset_of_le_aux (le_sup_right : mB k ≤ mG k ⊔ mB k)
    (sup_le (hmG k) (hmB k))
    (measurableSet_activeStepEvent (mΩ := mΩ) hA (fun j ↦ SG j ∪ SB j) a k)
    (measurableSet_activeStepEvent (mΩ := mΩ) hA SB a k)
    (by rw [activeStepEvent_def, activePastEvent_union, Set.inter_left_comm,
          ← activeStepEvent_def]; exact Set.inter_subset_right) hpos_GB

/-- Equality of IPW estimands under inclusion (`Main.tex:491-498`). -/
theorem ipwEstimand_eq_of_inclusion {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    (Y : Ω → ℝ) {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) :
    ipwEstimand P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a =
      ipwEstimand P A Y mB SB a := by
  rw [ipwEstimand_def, ipwEstimand_def]
  exact integral_congr_ae (by
    filter_upwards [lambdaProd_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB (p + 1)] with ω hω
    rw [hω])

/-- Definition 2 IPW sufficiency transfer under inclusion (`Main.tex:490-499`): no nestedness is
required. -/
theorem isSufficientDfn2IPW_of_inclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ) (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hSuff_B : IsSufficientDfn2IPW P A Y Ycf mB SB)
    (hpos_GB : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) :
    IsSufficientDfn2IPW P A Y Ycf (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) := by
  rw [isSufficientDfn2IPW_def] at hSuff_B ⊢
  intro a; rw [ipwEstimand_eq_of_inclusion hA Y hmB hmG hCI_A a (hpos_GB a)]; exact hSuff_B a

/-- Definition 2 $g$-formula sufficiency transfer from IPW sufficiency on `B` when `(G, B)` is
nested. -/
theorem isSufficientDfn2GFormula_of_inclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ) (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hSuff_B : IsSufficientDfn2IPW P A Y Ycf mB SB)
    (hb_int : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), Integrable ((activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (bSeq P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a (k.1 + 1))) P)
    (hwb_int : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : ℕ, k ≤ p + 1 → Integrable (fun ω ↦
      ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k ω) * bSeq P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a k ω) P)
    (hpos_GB : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) :
    IsSufficientDfn2GFormula P A Y Ycf (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) := by
  have hIPW := isSufficientDfn2IPW_of_inclusion hA Y Ycf hmB hmG hCI_A hSuff_B hpos_GB
  rw [isSufficientDfn2IPW_def] at hIPW; rw [isSufficientDfn2GFormula_def]; intro a
  rw [← hnest_GB.ipwEstimand_eq_gFormulaMean hA (fun k ↦ sup_le (hmG k) (hmB k)) a
    (hb_int a) (hwb_int a) (hpos_GB a)]; exact hIPW a

/-- Definition 2 $g$-formula sufficiency transfer from $g$-formula sufficiency on nested `B` when
`(G, B)` is also nested. -/
theorem isSufficientDfn2GFormula_of_inclusion_of_nestedB {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ) (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (hSuff_B : IsSufficientDfn2GFormula P A Y Ycf mB SB)
    (hb_int_B : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1),
      Integrable ((activeStepEvent A SB a k).indicator (bSeq P A Y mB SB a (k.1 + 1))) P)
    (hwb_int_B : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : ℕ, k ≤ p + 1 → Integrable (fun ω ↦
      ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k ω) *
      bSeq P A Y mB SB a k ω) P)
    (hb_int_GB : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), Integrable ((activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (bSeq P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a (k.1 + 1))) P)
    (hwb_int_GB : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : ℕ, k ≤ p + 1 → Integrable (fun ω ↦
      ((fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A
      (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k ω) * bSeq P A Y (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) a k ω) P)
    (hpos_GB : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) :
    IsSufficientDfn2GFormula P A Y Ycf (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) := by
  rw [isSufficientDfn2GFormula_def] at hSuff_B
  have hIPW_B : IsSufficientDfn2IPW P A Y Ycf mB SB :=
    (isSufficientDfn2IPW_def P A Y Ycf mB SB).mpr fun a ↦ by
      rw [hnest_B.ipwEstimand_eq_gFormulaMean hA hmB a (hb_int_B a) (hwb_int_B a)
        fun k ↦ positivity_of_inclusion hA hmB hmG a k (hpos_GB a k)]; exact hSuff_B a
  exact isSufficientDfn2GFormula_of_inclusion hA Y Ycf hmB hmG hnest_GB hCI_A hIPW_B
    hb_int_GB hwb_int_GB hpos_GB

end InclusionPropensity

/-! ### 2. Lemma 4.1 Decomposition and Variance Reduction for `paperEIF` -/

section PaperEIFVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*}

/-- Step-$k$ residual
$r_k(\bar{\mathbf{A}}_k, \mathbf{G}_k, \bar{\mathbf{B}}_k; s_{\mathbf{a},k}, P)$
in the Appendix proof of Lemma 4.1 (`Main.tex:532`). -/
noncomputable def inclusionResid (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mB mG : Fin (p + 1) → MeasurableSpace Ω) (SB SG : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) (ω : Ω) : ℝ :=
  ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
      lambdaProd P A mB SB a k.1 ω) *
    (({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω / propensityFactor P A mB SB a k ω) -
      1) * (bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k.1 ω -
      bSeq P A Y mB SB a k.1 ω)

lemma inclusionResid_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mB mG : Fin (p + 1) → MeasurableSpace Ω) (SB SG : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    inclusionResid P A Y mB mG SB SG a k = fun ω ↦
      ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mB SB a k.1 ω) *
        (({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
            propensityFactor P A mB SB a k ω) - 1) *
        (bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k.1 ω -
          bSeq P A Y mB SB a k.1 ω) := by rfl

@[simp, grind =]
lemma inclusionResid_apply (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mB mG : Fin (p + 1) → MeasurableSpace Ω) (SB SG : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) (ω : Ω) :
    inclusionResid P A Y mB mG SB SG a k ω =
      ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mB SB a k.1 ω) *
        (({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
            propensityFactor P A mB SB a k ω) - 1) *
        (bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k.1 ω -
          bSeq P A Y mB SB a k.1 ω) := by rfl

/-- Term-$k$ summand of `paperEIF` indexed by `k : Fin (p + 2)` (`k < p + 1` for the regression
increments and `k = p + 1` for the outcome residual). -/
noncomputable def paperEIFTerm (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (k : Fin (p + 2)) (ω : Ω) : ℝ :=
  ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mC S a k.1 ω) *
    ((if k.1 < p + 1 then bSeq P A Y mC S a k.1 ω else Y ω) -
      if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω)

lemma paperEIFTerm_def (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (k : Fin (p + 2)) :
    paperEIFTerm P A Y mC S a chi k = fun ω ↦
      ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mC S a k.1 ω) *
        ((if k.1 < p + 1 then bSeq P A Y mC S a k.1 ω else Y ω) -
          if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω) := by rfl

@[simp, grind =]
lemma paperEIFTerm_apply (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (k : Fin (p + 2)) (ω : Ω) :
    paperEIFTerm P A Y mC S a chi k ω =
      ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mC S a k.1 ω) *
        ((if k.1 < p + 1 then bSeq P A Y mC S a k.1 ω else Y ω) -
          if k.1 = 0 then chi else bSeq P A Y mC S a (k.1 - 1) ω) := by rfl

lemma paperEIF_eq_sum_paperEIFTerm (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k) (Y : Ω → ℝ)
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) :
    paperEIF P A Y mC S a chi ω = ∑ k : Fin (p + 2), paperEIFTerm P A Y mC S a chi k ω := by
  rw [Fin.sum_univ_castSucc, add_comm, paperEIF_def]
  simp only [paperEIFTerm_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte,
    Nat.add_sub_cancel, show p + 1 ≠ 0 from Nat.succ_ne_zero p]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp only [Fin.val_castSucc, k.2, ↓reduceIte]

private lemma paperEIF_rewrite_pointwise (P : Measure Ω) (A : ∀ k : Fin (p + 1), Ω → α k)
    (Y : Ω → ℝ) (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) (ω : Ω) :
    paperEIF P A Y mC S a chi ω =
      ((fullTrtPrefixEvent A a (p + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
          lambdaProd P A mC S a (p + 1) ω) * Y ω -
        (∑ k : Fin (p + 1), ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
              lambdaProd P A mC S a k.1 ω) * (({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
                propensityFactor P A mC S a k ω) - 1) * bSeq P A Y mC S a k.1 ω) - chi := by
  let w : ℕ → ℝ := fun k ↦
    (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mC S a k ω
  let b : Fin (p + 1) → ℝ := fun k ↦ bSeq P A Y mC S a k.1 ω
  have hw_succ : ∀ k : Fin (p + 1), w (k.1 + 1) - w k.1 = w k.1 * (({ω' | A k ω' = a k}.indicator
      (fun _ ↦ (1 : ℝ)) ω / propensityFactor P A mC S a k ω) - 1) := fun k ↦ by
    have hind : (fullTrtPrefixEvent A a (k.1 + 1)).indicator (fun _ ↦ (1 : ℝ)) ω =
        (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω *
          ({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      rw [fullTrtPrefixEvent_succ A a k.2]
      by_cases h1 : ω ∈ fullTrtPrefixEvent A a k.1 <;> by_cases h2 : A k ω = a k <;> simp [h1, h2]
    have hlam := lambdaProd_succ P A mC S a k.2 ω; simp only [Fin.eta] at hlam
    dsimp only [w]; rw [hind, hlam, ← div_mul_div_comm]; ring
  let g : Fin (p + 2) → ℝ := fun k ↦ if k.1 = 0 then chi else w k.1 * b ⟨k.1 - 1, by omega⟩
  have htel : (∑ k : Fin (p + 1), w (k.1 + 1) * b k) - (∑ k : Fin (p + 1),
      w k.1 * if k.1 = 0 then chi else b ⟨k.1 - 1, by omega⟩) =
      w (p + 1) * b ⟨p, Nat.lt_succ_self p⟩ - chi := by
    rw [show (∑ k : Fin (p + 1), w (k.1 + 1) * b k) = ∑ k, g k.succ from Finset.sum_congr rfl
        fun k _ ↦ by simp [g, Fin.val_succ], show (∑ k : Fin (p + 1), w k.1 * if k.1 = 0 then
          chi else b ⟨k.1 - 1, by omega⟩) = ∑ k, g k.castSucc from Finset.sum_congr rfl fun k _ ↦
        by by_cases hk : k = 0 <;> simp [g, w, hk, Fin.val_eq_zero_iff]]
    linarith [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g, show g 0 = chi by simp [g],
      show g (Fin.last (p + 1)) = w (p + 1) * b ⟨p, Nat.lt_succ_self p⟩ by simp [g]]
  rw [paperEIF_def]; dsimp only
  have hsum_r : (∑ k : Fin (p + 1), ((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
      lambdaProd P A mC S a k.1 ω) * (({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
        propensityFactor P A mC S a k ω) - 1) * b k) =
      ∑ k : Fin (p + 1), (w (k.1 + 1) - w k.1) * b k :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; rw [← hw_succ k]
  rw [hsum_r]; simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  dsimp only [w, b]; linarith [htel]

omit [IsFiniteMeasure P] in
private lemma stronglyMeasurable_lambdaProd_of_le {A : ∀ k : Fin (p + 1), Ω → α k}
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    {m : MeasurableSpace Ω} (k : ℕ) (hmC : ∀ j : Fin (p + 1), j.1 < k → mC j ≤ m)
    (a : ∀ k : Fin (p + 1), α k) : StronglyMeasurable[m] (lambdaProd P A mC S a k) := by
  classical rw [lambdaProd_def]
  exact (Finset.measurable_fun_prod Finset.univ fun j _ ↦ if hj : j.1 < k then by
    simp only [hj, ↓reduceIte]
    exact ((stronglyMeasurable_propensityFactor P A mC S a j).mono (hmC j hj)).measurable
    else by simp only [hj, ↓reduceIte]; exact measurable_const).stronglyMeasurable

omit [IsFiniteMeasure P] in
private lemma stronglyMeasurable_paperEIFTerm_of_le {A : ∀ k : Fin (p + 1), Ω → α k} (Y : Ω → ℝ)
    {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    {m : MeasurableSpace Ω} (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) {j : Fin (p + 2)}
    (hj_lt : j.1 < p + 1) (hE_m : MeasurableSet[m] (fullTrtPrefixEvent A a j.1))
    (hm_lt : ∀ r : Fin (p + 1), r.1 < j.1 → mC r ≤ m) (hm_cur : mC ⟨j.1, hj_lt⟩ ≤ m)
    (hm_prev : ∀ _ : 0 < j.1, mC ⟨j.1 - 1, by omega⟩ ≤ m) :
    StronglyMeasurable[m] (paperEIFTerm P A Y mC S a chi j) := by
  have hb_prev : StronglyMeasurable[m]
      (if j.1 = 0 then fun _ ↦ chi else bSeq P A Y mC S a (j.1 - 1)) := by
    by_cases hj0 : j.1 = 0 <;> simp only [hj0, ↓reduceIte]
    · exact stronglyMeasurable_const
    · exact (stronglyMeasurable_bSeq P A Y mC S a (by omega : j.1 - 1 < p + 1)).mono
        (hm_prev (Nat.pos_of_ne_zero hj0))
  rw [show paperEIFTerm P A Y mC S a chi j = fun ω ↦ ((fullTrtPrefixEvent A a j.1).indicator
    (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mC S a j.1 ω) * (bSeq P A Y mC S a j.1 ω -
      (if j.1 = 0 then fun _ ↦ chi else bSeq P A Y mC S a (j.1 - 1)) ω) from
    funext fun ω ↦ by by_cases hj0 : j.1 = 0 <;> simp [paperEIFTerm_apply, hj_lt, hj0]]
  exact (((stronglyMeasurable_const.indicator hE_m).measurable.div
    (stronglyMeasurable_lambdaProd_of_le j.1 hm_lt a).measurable).mul
    (((stronglyMeasurable_bSeq P A Y mC S a hj_lt).mono hm_cur).measurable.sub
      hb_prev.measurable)).stronglyMeasurable

section SigmaHelpers
variable [∀ k, MeasurableSpace (α k)] {A : ∀ k : Fin (p + 1), Ω → α k}
  (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
  (k : Fin (p + 1))
omit [IsFiniteMeasure P] in
private lemma mC_le_adjSigma : mC k ≤ adjSigma A mC S k := adjSigma_def A mC S k ▸ le_sup_left
omit [IsFiniteMeasure P] in
private lemma pastTrtSigma_le_adjSigma : pastTrtSigma A (S k) k ≤ adjSigma A mC S k :=
  adjSigma_def A mC S k ▸ le_sup_right
omit [IsFiniteMeasure P] in
private lemma adjSigma_le_stepSigma : adjSigma A mC S k ≤ stepSigma A mC S k :=
  stepSigma_def A mC S k ▸ le_sup_left
end SigmaHelpers

section DiscretePaperEIF

variable [∀ k, MeasurableSpace (α k)] [∀ k, DiscreteMeasurableSpace (α k)]

/-- Algebraic + propensity-invariance decomposition for `paperEIF` (`Main.tex:502-540`, equation
`\label{eq:proof4.1.3}`): no nestedness is required. -/
theorem paperEIF_ae_eq_add_sum_inclusionResid {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0) :
    paperEIF P A Y mB SB a chi =ᵐ[P] fun ω ↦
      paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi ω +
        ∑ k : Fin (p + 1), inclusionResid P A Y mB mG SB SG a k ω := by
  filter_upwards [ae_all_iff.mpr (propensityFactor_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB),
    ae_all_iff.mpr (lambdaProd_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB)] with ω hpiω hlamω
  rw [paperEIF_rewrite_pointwise, paperEIF_rewrite_pointwise, hlamω (p + 1)]
  simp_rw [hlamω, hpiω]; simp only [inclusionResid_apply, mul_sub, Finset.sum_sub_distrib]; ring

section PrivatePaperEIFHelpers
variable {A : ∀ k : Fin (p + 1), Ω → α k} {Y : Ω → ℝ} {mB mG : Fin (p + 1) → MeasurableSpace Ω}
  {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}

private lemma propensityFactor_B_ne_zero (hA : ∀ k, Measurable (A k)) (hmB : ∀ k, mB k ≤ mΩ)
    (hmG : ∀ k, mG k ≤ mΩ) (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (k : Fin (p + 1)) : ∀ᵐ ω ∂P, propensityFactor P A mB SB a k ω ≠ 0 := by
  filter_upwards [propensityFactor_pos_le_one hA (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k
      (hpos_GB k),
    propensityFactor_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB k] with _ ⟨h0, _⟩ h1
  exact h1 ▸ h0.ne'

omit [IsFiniteMeasure P] in
private lemma stronglyMeasurable_inclusionResid_of_le (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) (hE_step : MeasurableSet[stepSigma A (fun j ↦ mG j ⊔ mB j)
      (fun j ↦ SG j ∪ SB j) k] (fullTrtPrefixEvent A a k.1))
    (hmB_lt : ∀ j : Fin (p + 1), j.1 < k.1 → mB j ≤ mG k ⊔ mB k) :
    StronglyMeasurable[stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k]
      (inclusionResid P A Y mB mG SB SG a k) := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  have hmGB : mGB k ≤ stepSigma A mGB SGB k :=
    (mC_le_adjSigma mGB SGB k).trans (adjSigma_le_stepSigma mGB SGB k)
  have hmB_le : mB k ≤ stepSigma A mGB SGB k := le_sup_right.trans hmGB
  rw [show inclusionResid P A Y mB mG SB SG a k = _ from funext fun ω ↦ inclusionResid_apply ..]
  exact (((((stronglyMeasurable_const.indicator hE_step).measurable.div
    (stronglyMeasurable_lambdaProd_of_le k.1 (fun j hj ↦ (hmB_lt j hj).trans hmGB) a).measurable
    ).mul (((stronglyMeasurable_const.indicator ((stepSigma_def A mGB SGB k ▸ le_sup_right :
      MeasurableSpace.comap (A k) inferInstance ≤ stepSigma A mGB SGB k) _
      ⟨{a k}, measurableSet_singleton _, rfl⟩)).measurable.div
      ((stronglyMeasurable_propensityFactor P A mB SB a k).mono hmB_le).measurable).sub
      measurable_const)).mul
    (((stronglyMeasurable_bSeq P A Y mGB SGB a k.2).mono hmGB).measurable.sub
      ((stronglyMeasurable_bSeq P A Y mB SB a k.2).mono hmB_le).measurable))).stronglyMeasurable

omit [IsFiniteMeasure P] in
private lemma stronglyMeasurable_inclusionResid_of_nestedGB
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1)) :
    StronglyMeasurable[stepSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k]
      (inclusionResid P A Y mB mG SB SG a k) :=
  stronglyMeasurable_inclusionResid_of_le a k
    (hnest_GB.activePastEvent_eq A a k ▸ ((pastTrtSigma_le_adjSigma _ _ k).trans
      (adjSigma_le_stepSigma _ _ k)) _ (measurableSet_pastTrtSigma_activePastEvent A _ a k))
    fun _ hj ↦ le_sup_right.trans (hnest_GB.mC_mono (Fin.le_def.mpr (Nat.le_of_lt hj)))

private lemma condExp_inclusionResid_ae_eq_zero_of_cond (hA : ∀ k, Measurable (A k))
    (hmGB : ∀ k, mG k ⊔ mB k ≤ mΩ) (a : ∀ k : Fin (p + 1), α k) (k : Fin (p + 1))
    {m_hist : MeasurableSpace Ω} (hm_hist : m_hist ≤ mΩ)
    (hπB_ne : ∀ᵐ ω ∂P, propensityFactor P A mB SB a k ω ≠ 0)
    (hE_m : MeasurableSet[adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k ⊔ m_hist]
      (fullTrtPrefixEvent A a k.1))
    (hmB_lt : ∀ j : Fin (p + 1), j.1 < k.1 →
      mB j ≤ adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k ⊔ m_hist)
    (hJ_cond : (fullTrtPrefixEvent A a k.1).indicator P[{ω' | A k ω' = a k}.indicator
        (fun _ ↦ (1 : ℝ)) | adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k ⊔ m_hist]
      =ᵐ[P] (fullTrtPrefixEvent A a k.1).indicator (propensityFactor P A mB SB a k))
    (hR_int : Integrable (inclusionResid P A Y mB mG SB SG a k) P) :
    P[inclusionResid P A Y mB mG SB SG a k |
        adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k ⊔ m_hist] =ᵐ[P] 0 := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  let m := adjSigma A mGB SGB k ⊔ m_hist; let E := fullTrtPrefixEvent A a k.1
  let X : Ω → ℝ := fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) *
    (bSeq P A Y mGB SGB a k.1 ω - bSeq P A Y mB SB a k.1 ω)
  have hmGB_le : mGB k ≤ m := (mC_le_adjSigma mGB SGB k).trans le_sup_left
  have hX_sm : StronglyMeasurable[m] X :=
    (((stronglyMeasurable_const.indicator hE_m).measurable.div
      (stronglyMeasurable_lambdaProd_of_le k.1 hmB_lt a).measurable).mul
    (((stronglyMeasurable_bSeq P A Y mGB SGB a k.2).mono hmGB_le).measurable.sub
      ((stronglyMeasurable_bSeq P A Y mB SB a k.2).mono
        (le_sup_right.trans hmGB_le)).measurable)).stronglyMeasurable
  have hR_eq : inclusionResid P A Y mB mG SB SG a k = fun ω ↦ X ω *
      ({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
        propensityFactor P A mB SB a k ω - 1) :=
    funext fun ω ↦ by rw [inclusionResid_apply]; dsimp only [X]; ring
  rw [hR_eq]
  exact condExp_inclusionResid_ae_eq_zero_core (sup_le (adjSigma_le hA hmGB SGB k) hm_hist)
    hX_sm ((stronglyMeasurable_propensityFactor P A mB SB a k).mono (le_sup_right.trans hmGB_le))
    (fun ω ↦ by by_cases hω : ω ∈ E <;> simp [X, E, hω]) hπB_ne
    ((integrable_const 1).indicator ((hA k) (measurableSet_singleton (a k)))) hJ_cond
    (hR_eq ▸ hR_int)

end PrivatePaperEIFHelpers

/-- Conditional expectation of `inclusionResid k` given `adjSigma A mGB SGB k` vanishes a.e.
under nested `(G, B)` (`Main.tex:553-570`). -/
theorem condExp_inclusionResid_ae_eq_zero {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (k : Fin (p + 1)) (hR_int : Integrable (inclusionResid P A Y mB mG SB SG a k) P) :
    P[inclusionResid P A Y mB mG SB SG a k |
        adjSigma A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) k] =ᵐ[P] 0 := by
  let mGB := fun j ↦ mG j ⊔ mB j; let SGB := fun j ↦ SG j ∪ SB j
  let E := fullTrtPrefixEvent A a k.1; let J : Ω → ℝ := {ω' | A k ω' = a k}.indicator fun _ ↦ 1
  have hE_eq : E = activePastEvent A SGB a k := (hnest_GB.activePastEvent_eq A a k).symm
  have hE_past := hE_eq ▸ measurableSet_pastTrtSigma_activePastEvent A SGB a k
  have hJ_cond : E.indicator P[J | adjSigma A mGB SGB k ⊔ ⊥] =ᵐ[P]
      E.indicator (propensityFactor P A mB SB a k) := by
    have hatom := indicator_condExpOnEvent_ae_eq_indicator_condExp (P := P) (f := J)
      (sup_le (hmG k) (hmB k)) (pastTrtSigma_le hA (SGB k) k) hE_past
      (fun _ ht ↦ hE_eq ▸ activePastEvent_atom A SGB a k ht)
      ((integrable_const (1 : ℝ)).indicator ((hA k) (measurableSet_singleton (a k))))
    rw [← adjSigma_def A mGB SGB k, show condExpOnEvent P (mGB k) E J =
      propensityFactor P A mGB SGB a k by rw [hE_eq, ← propensityFactor_eq_condExpOnEvent]]
      at hatom
    rw [sup_bot_eq]; exact hatom.symm.trans
      (propensityFactor_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB k).indicator
  simpa only [sup_bot_eq] using condExp_inclusionResid_ae_eq_zero_of_cond hA
    (fun j ↦ sup_le (hmG j) (hmB j)) a k bot_le
    (propensityFactor_B_ne_zero hA hmB hmG hCI_A a hpos_GB k)
    (by rw [sup_bot_eq]; exact (pastTrtSigma_le_adjSigma mGB SGB k) _ hE_past)
    (fun _ hj ↦ by rw [sup_bot_eq]; exact (le_sup_right.trans
      (hnest_GB.mC_mono (Fin.le_def.mpr (Nat.le_of_lt hj)))).trans (mC_le_adjSigma mGB SGB k))
    hJ_cond hR_int

omit [IsFiniteMeasure P] in
private lemma stronglyMeasurable_paperEIFTerm_of_nested_le {A : ∀ k : Fin (p + 1), Ω → α k}
    (Y : Ω → ℝ) {mC : Fin (p + 1) → MeasurableSpace Ω} {S : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest : IsNestedAdjSet mC S) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    {j : Fin (p + 2)} {k : Fin (p + 1)} (hjk : j.1 ≤ k.1) :
    StronglyMeasurable[adjSigma A mC S k] (paperEIFTerm P A Y mC S a chi j) := by
  let jf : Fin (p + 1) := ⟨j.1, Nat.lt_of_le_of_lt hjk k.2⟩
  have hle : adjSigma A mC S jf ≤ adjSigma A mC S k := (eq_or_lt_of_le (Fin.le_def.mpr hjk)).elim
    (fun h ↦ by rw [h]) fun hlt ↦ (adjSigma_le_stepSigma mC S jf).trans
      (hnest.stepSigma_le_adjSigma A hlt)
  have hm_j : mC jf ≤ adjSigma A mC S k := (mC_le_adjSigma mC S jf).trans hle
  exact stronglyMeasurable_paperEIFTerm_of_le Y a chi jf.2
    (hnest.activePastEvent_eq A a jf ▸ ((pastTrtSigma_le_adjSigma mC S jf).trans hle) _
      (measurableSet_pastTrtSigma_activePastEvent A S a jf))
    (fun _ hr ↦ (hnest.mC_mono (Fin.le_def.mpr (Nat.le_of_lt hr))).trans hm_j) hm_j
    (fun _ ↦ (hnest.mC_mono (Fin.le_def.mpr (Nat.sub_le _ _))).trans hm_j)

private lemma condExp_paperEIFTerm_ae_eq_zero_of_stepSigma {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ) {mGB : Fin (p + 1) → MeasurableSpace Ω}
    (hmGB : ∀ k, mGB k ≤ mΩ) {SGB : Fin (p + 1) → Finset (Fin (p + 1))}
    {m_hist : Fin (p + 1) → MeasurableSpace Ω} (hm_hist : ∀ k, m_hist k ≤ mΩ)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) {j : Fin (p + 2)} (hj1 : 1 ≤ j.1)
    (hact_eq : activeStepEvent A SGB a ⟨j.1 - 1, by omega⟩ = fullTrtPrefixEvent A a j.1)
    (hlam_sm : StronglyMeasurable[stepSigma A mGB SGB ⟨j.1 - 1, by omega⟩ ⊔
        m_hist ⟨j.1 - 1, by omega⟩] (lambdaProd P A mGB SGB a j.1))
    (hpos_GB : ∀ r : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A SGB a r).indicator (fun _ ↦ (1 : ℝ)) | mGB r] ω ≠ 0)
    (hdrop : Integrable ((activeStepEvent A SGB a ⟨j.1 - 1, by omega⟩).indicator
          (if j.1 < p + 1 then bSeq P A Y mGB SGB a j.1 else Y)) P →
      P[(activeStepEvent A SGB a ⟨j.1 - 1, by omega⟩).indicator
          (if j.1 < p + 1 then bSeq P A Y mGB SGB a j.1 else Y) |
        stepSigma A mGB SGB ⟨j.1 - 1, by omega⟩ ⊔ m_hist ⟨j.1 - 1, by omega⟩] =ᵐ[P]
      P[(activeStepEvent A SGB a ⟨j.1 - 1, by omega⟩).indicator
          (if j.1 < p + 1 then bSeq P A Y mGB SGB a j.1 else Y) |
        stepSigma A mGB SGB ⟨j.1 - 1, by omega⟩])
    (hTerm_int : Integrable (paperEIFTerm P A Y mGB SGB a chi j) P) :
    P[paperEIFTerm P A Y mGB SGB a chi j |
        stepSigma A mGB SGB ⟨j.1 - 1, by omega⟩ ⊔ m_hist ⟨j.1 - 1, by omega⟩] =ᵐ[P] 0 := by
  let jm1 : Fin (p + 1) := ⟨j.1 - 1, by omega⟩; let m_base := mGB jm1
  let mE := pastTrtSigma A (SGB jm1) jm1 ⊔ MeasurableSpace.comap (A jm1) inferInstance
  let E := activeStepEvent A SGB a jm1
  let f := if j.1 < p + 1 then bSeq P A Y mGB SGB a j.1 else Y
  let w := fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mGB SGB a j.1 ω
  have hm_eq : m_base ⊔ mE = stepSigma A mGB SGB jm1 := by
    rw [stepSigma_def, adjSigma_def, sup_assoc]
  have hb_eq : ∀ ω, (if j.1 = 0 then chi else bSeq P A Y mGB SGB a (j.1 - 1) ω) =
      condExpOnEvent P m_base E f ω := fun ω ↦ by
    simp only [Nat.ne_of_gt hj1, ↓reduceIte]
    by_cases hj : j.1 < p + 1
    · have hbf := bSeq_fin_eq P A Y mGB SGB a jm1
      simp only [show jm1.1 + 1 = j.1 by simp [jm1]; omega] at hbf
      simp only [f, hj, ↓reduceIte, m_base, E]; rw [hbf]
    · have hjm1p : jm1 = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp [jm1]; omega)
      simp only [f, hj, ↓reduceIte, m_base, E, hjm1p, show j.1 - 1 = p by omega]; rw [bSeq_p_eq]
  have hTerm_eq : paperEIFTerm P A Y mGB SGB a chi j =
      fun ω ↦ w ω * (f ω - condExpOnEvent P m_base E f ω) := by
    ext ω; rw [paperEIFTerm_apply, ← hact_eq, ← hb_eq]; dsimp only [w, f, E, jm1]
    by_cases hj : j.1 < p + 1 <;> simp only [hj, ↓reduceIte]
  have hf_int := integrable_indicator_of_weighted_diff EventuallyEq.rfl
    (hlam_sm.mono (sup_le (stepSigma_le hA hmGB SGB jm1) (hm_hist jm1))).aestronglyMeasurable
    (lambdaProd_pos_le_one hA mGB SGB a hpos_GB j.1) (hTerm_eq ▸ hTerm_int)
  have hE_m : MeasurableSet[(m_base ⊔ mE) ⊔ m_hist jm1] E := (le_sup_left : m_base ⊔ mE ≤ _) _
    ((le_sup_right : mE ≤ _) E (measurableSet_stepTrt_activeStepEvent A SGB a jm1))
  have hw_sm : StronglyMeasurable[(m_base ⊔ mE) ⊔ m_hist jm1] w :=
    ((stronglyMeasurable_const.indicator hE_m).measurable.div (by rwa [hm_eq] :
      StronglyMeasurable[(m_base ⊔ mE) ⊔ m_hist jm1] (lambdaProd P A mGB SGB a j.1)).measurable
    ).stronglyMeasurable
  have hce := condExp_weighted_sub_condExpOnEvent_ae_eq_zero (hmGB jm1)
    (sup_le (pastTrtSigma_le hA (SGB jm1) jm1) (hA jm1).comap_le) (hm_hist jm1)
    (measurableSet_stepTrt_activeStepEvent A SGB a jm1)
    (fun _ ht ↦ activeStepEvent_atom A SGB a jm1 ht) hw_sm
    (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [w, E, hω]) hf_int
    (by rw [hm_eq]; exact hdrop hf_int) (hTerm_eq ▸ hTerm_int)
  rwa [hTerm_eq, ← hm_eq]

section PrivateNestedGB
variable {A : ∀ k : Fin (p + 1), Ω → α k} {Y : Ω → ℝ} {mB mG : Fin (p + 1) → MeasurableSpace Ω}
  {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hA : ∀ k, Measurable (A k))
  (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
  (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
  (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
    (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
include hA hmB hmG hnest_GB hCI_A

private lemma cov_paperEIFTerm_inclusionResid_eq_zero_of_nestedGB
    (a₁ a₂ : ∀ k : Fin (p + 1), α k) (chi₁ : ℝ) (j : Fin (p + 2)) (k : Fin (p + 1))
    (hpos_GB₁ : ∀ r : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a₁
      r).indicator (fun _ ↦ (1 : ℝ)) | mG r ⊔ mB r] ω ≠ 0)
    (hpos_GB₂ : ∀ r : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a₂
      r).indicator (fun _ ↦ (1 : ℝ)) | mG r ⊔ mB r] ω ≠ 0)
    (hTerm_Lp : MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a₁ chi₁ j)
      2 P) (hR_Lp : MemLp (inclusionResid P A Y mB mG SB SG a₂ k) 2 P) :
    cov[paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r) (fun r ↦ SG r ∪ SB r) a₁ chi₁ j,
      inclusionResid P A Y mB mG SB SG a₂ k; P] = 0 := by
  let mGB := fun r ↦ mG r ⊔ mB r; let SGB := fun r ↦ SG r ∪ SB r
  have hmGB : ∀ r, mGB r ≤ mΩ := fun r ↦ sup_le (hmG r) (hmB r)
  by_cases hjk : j.1 ≤ k.1
  · exact covariance_eq_zero_of_condExp_ae_zero (adjSigma_le hA hmGB SGB k) hR_Lp hTerm_Lp
      (stronglyMeasurable_paperEIFTerm_of_nested_le Y hnest_GB a₁ chi₁ hjk).aestronglyMeasurable
      (condExp_inclusionResid_ae_eq_zero hA Y hmB hmG hnest_GB hCI_A a₂ hpos_GB₂ k
        (hR_Lp.integrable one_le_two))
  · have hj1 : 1 ≤ j.1 := by omega
    let jm1 : Fin (p + 1) := ⟨j.1 - 1, by omega⟩
    have hlam_sm : StronglyMeasurable[stepSigma A mGB SGB jm1 ⊔ ⊥]
        (lambdaProd P A mGB SGB a₁ j.1) := by
      rw [sup_bot_eq]; exact ((stronglyMeasurable_lambdaProd_of_nested P A hnest_GB a₁ j.1 jm1
        fun _ _ ↦ Fin.le_def.mpr (by simp [jm1]; omega)).mono
        ((mC_le_adjSigma mGB SGB jm1).trans (adjSigma_le_stepSigma mGB SGB jm1)))
    have hce := condExp_paperEIFTerm_ae_eq_zero_of_stepSigma hA Y hmGB (m_hist := fun _ ↦ ⊥)
      (fun _ ↦ bot_le) a₁ chi₁ hj1 (by rw [hnest_GB.activeStepEvent_eq,
        show jm1.1 + 1 = j.1 by simp [jm1]; omega]) hlam_sm hpos_GB₁
      (fun _ ↦ by rw [sup_bot_eq]) (hTerm_Lp.integrable one_le_two)
    rw [sup_bot_eq] at hce; rw [covariance_comm]
    exact covariance_eq_zero_of_condExp_ae_zero (stepSigma_le hA hmGB SGB jm1) hTerm_Lp hR_Lp
      ((stronglyMeasurable_inclusionResid_of_nestedGB hnest_GB a₂ k).mono
        ((eq_or_lt_of_le (Fin.le_def.mpr (by simp [jm1]; omega) : k ≤ jm1)).elim
          (fun h ↦ by rw [h]) fun hlt ↦ (hnest_GB.stepSigma_le_adjSigma A hlt).trans
            (adjSigma_le_stepSigma mGB SGB jm1))).aestronglyMeasurable hce

private lemma cov_inclusionResid_eq_zero_of_nestedGB (a₁ a₂ : ∀ k : Fin (p + 1), α k)
    {r k : Fin (p + 1)} (hrk : r ≠ k)
    (hpos_GB₁ : ∀ s : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a₁
      s).indicator (fun _ ↦ (1 : ℝ)) | mG s ⊔ mB s] ω ≠ 0)
    (hpos_GB₂ : ∀ s : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a₂
      s).indicator (fun _ ↦ (1 : ℝ)) | mG s ⊔ mB s] ω ≠ 0)
    (hR₁_Lp : MemLp (inclusionResid P A Y mB mG SB SG a₁ r) 2 P)
    (hR₂_Lp : MemLp (inclusionResid P A Y mB mG SB SG a₂ k) 2 P) :
    cov[inclusionResid P A Y mB mG SB SG a₁ r, inclusionResid P A Y mB mG SB SG a₂ k; P] = 0 := by
  have hlt : ∀ {b₁ b₂ u v}, u < v → (∀ s, ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j)
      b₂ s).indicator (fun _ ↦ (1 : ℝ)) | mG s ⊔ mB s] ω ≠ 0) →
      MemLp (inclusionResid P A Y mB mG SB SG b₁ u) 2 P →
      MemLp (inclusionResid P A Y mB mG SB SG b₂ v) 2 P → cov[inclusionResid P A Y mB mG SB SG b₁
        u, inclusionResid P A Y mB mG SB SG b₂ v; P] = 0 := fun huv h2 hu hv ↦
    covariance_eq_zero_of_condExp_ae_zero (adjSigma_le hA (fun s ↦ sup_le (hmG s) (hmB s)) _ _)
      hv hu ((stronglyMeasurable_inclusionResid_of_nestedGB hnest_GB _ _).mono
        (hnest_GB.stepSigma_le_adjSigma A huv)).aestronglyMeasurable
      (condExp_inclusionResid_ae_eq_zero hA Y hmB hmG hnest_GB hCI_A _ h2 _
        (hv.integrable one_le_two))
  rcases lt_or_gt_of_ne hrk with h | h
  · exact hlt h hpos_GB₂ hR₁_Lp hR₂_Lp
  · rw [covariance_comm]; exact hlt h hpos_GB₁ hR₂_Lp hR₁_Lp

end PrivateNestedGB

private lemma variance_contrast_eq_of_orthogonal {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {ψB ψGB : ι → Ω → ℝ} {termGB : ι → Fin (p + 2) → Ω → ℝ} {R : ι → Fin (p + 1) → Ω → ℝ}
    (hdecomp : ∀ i, ψB i =ᵐ[P] fun ω ↦ ψGB i ω + ∑ k : Fin (p + 1), R i k ω)
    (hGB_sum : ∀ i, ψGB i =ᵐ[P] fun ω ↦ ∑ j : Fin (p + 2), termGB i j ω)
    (hTerm_Lp : ∀ i j, MemLp (termGB i j) 2 P) (hR_Lp : ∀ i k, MemLp (R i k) 2 P)
    (hcov_TR : ∀ i₁ i₂ j k, cov[termGB i₁ j, R i₂ k; P] = 0)
    (hcov_RR : ∀ i₁ i₂ r k, r ≠ k → cov[R i₁ r, R i₂ k; P] = 0) :
    asymptoticVariance P (contrastEIF c ψB) = asymptoticVariance P (contrastEIF c ψGB) +
      ∑ k : Fin (p + 1), asymptoticVariance P (contrastEIF c fun i ↦ R i k) := by
  let T : Fin (p + 1) → Ω → ℝ := fun k ↦ contrastEIF c fun i ↦ R i k
  have hψGB_Lp : MemLp (contrastEIF c ψGB) 2 P := contrastEIF_def c ψGB ▸
    memLp_finsetSum Finset.univ fun i _ ↦ ((memLp_finsetSum Finset.univ fun j _ ↦
      hTerm_Lp i j).ae_eq (hGB_sum i).symm).const_mul (c i)
  have hT_Lp : ∀ k, MemLp (T k) 2 P := fun k ↦ by
    dsimp only [T]; rw [contrastEIF_def]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hR_Lp i k).const_mul (c i)
  have hdecomp_c : contrastEIF c ψB =ᵐ[P] fun ω ↦ contrastEIF c ψGB ω + ∑ k, T k ω := by
    filter_upwards [ae_all_iff.mpr hdecomp] with ω hω
    simp only [contrastEIF_apply, T, hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcov_r : ∀ {X : Ω → ℝ} {F : ι → Ω → ℝ}, MemLp X 2 P → (∀ i, MemLp (F i) 2 P) →
      (∀ i, cov[X, F i; P] = 0) → cov[X, fun ω ↦ ∑ i : ι, c i * F i ω; P] = 0 :=
    fun hX hF h0 ↦ by
      rw [covariance_fun_sum_right (fun i ↦ (hF i).const_mul (c i)) hX]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [covariance_const_mul_right, h0 i, mul_zero]
  have hcov_cross : ∀ k : Fin (p + 1), cov[contrastEIF c ψGB, T k; P] = 0 := fun k ↦ by
    have hleft : contrastEIF c ψGB =ᵐ[P] fun ω ↦ ∑ i : ι, ∑ j, c i * termGB i j ω := by
      filter_upwards [ae_all_iff.mpr hGB_sum] with ω hω
      simp only [contrastEIF_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i, Finset.mul_sum]
    rw [TauCeti.covariance_congr_ae hleft EventuallyEq.rfl, covariance_fun_sum_left
      (fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦ (hTerm_Lp i j).const_mul (c i)) (hT_Lp k)]
    refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
    rw [covariance_fun_sum_left (fun j ↦ (hTerm_Lp i₁ j).const_mul (c i₁)) (hT_Lp k)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [T]; rw [covariance_const_mul_left, contrastEIF_def,
        hcov_r (hTerm_Lp i₁ j) (fun i₂ ↦ hR_Lp i₂ k) (fun i₂ ↦ hcov_TR i₁ i₂ j k), mul_zero]
  have hcov_pair : ∀ r k : Fin (p + 1), r ≠ k → cov[T r, T k; P] = 0 := fun r k hrk ↦ by
    dsimp only [T]; rw [contrastEIF_def,
      covariance_fun_sum_left (fun i₁ ↦ (hR_Lp i₁ r).const_mul (c i₁)) (hT_Lp k)]
    exact Finset.sum_eq_zero fun i₁ _ ↦ by
      dsimp only [T]; rw [covariance_const_mul_left, contrastEIF_def,
        hcov_r (hR_Lp i₁ r) (fun i₂ ↦ hR_Lp i₂ k) (fun i₂ ↦ hcov_RR i₁ i₂ r k hrk), mul_zero]
  exact variance_eq_add_sum_of_orthogonal hdecomp_c hψGB_Lp hT_Lp hcov_cross hcov_pair

/-- Exact Pythagorean variance decomposition for causal contrasts of `paperEIF` under Lemma 4.1
(`Main.tex:273-284`, `540-585`). -/
theorem lemma4_1_paperEIF_contrast_variance_eq {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j)
      (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) (a i) (chi i) j) 2 P) (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1),
      MemLp (inclusionResid P A Y mB mG SB SG (a i) k) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦ paperEIF P A Y mB SB (a i) (chi i)) =
      asymptoticVariance P (contrastEIF c fun i ↦
          paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) (a i) (chi i)) +
        ∑ k : Fin (p + 1),
          asymptoticVariance P (contrastEIF c fun i ↦ inclusionResid P A Y mB mG SB SG (a i) k) :=
  variance_contrast_eq_of_orthogonal c
    (fun i ↦ paperEIF_ae_eq_add_sum_inclusionResid hA Y hmB hmG hCI_A (a i) (chi i) (hpos_GB i))
    (fun _ ↦ EventuallyEq.of_eq (funext fun ω ↦ paperEIF_eq_sum_paperEIFTerm P A Y _ _ _ _ ω))
    hTerm_Lp hR_Lp
    (fun i₁ i₂ j k ↦ cov_paperEIFTerm_inclusionResid_eq_zero_of_nestedGB hA hmB hmG hnest_GB
      hCI_A (a i₁) (a i₂) (chi i₁) j k (hpos_GB i₁) (hpos_GB i₂) (hTerm_Lp i₁ j) (hR_Lp i₂ k))
    (fun i₁ i₂ r k hrk ↦ cov_inclusionResid_eq_zero_of_nestedGB hA hmB hmG hnest_GB hCI_A
      (a i₁) (a i₂) hrk (hpos_GB i₁) (hpos_GB i₂) (hR_Lp i₁ r) (hR_Lp i₂ k))

/-- Lemma 4.1 causal-contrast variance reduction for `paperEIF` (`Main.tex:273-284`). -/
theorem lemma4_1_paperEIF_contrast_variance {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j)
      (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) (a i) (chi i) j) 2 P) (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1),
      MemLp (inclusionResid P A Y mB mG SB SG (a i) k) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦
        paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ paperEIF P A Y mB SB (a i) (chi i)) :=
  asymptoticVariance_le_of_eq_add_sum
    (lemma4_1_paperEIF_contrast_variance_eq c hA Y hmB hmG hnest_GB hCI_A a chi hpos_GB hTerm_Lp
      hR_Lp)

/-- Exact Pythagorean variance decomposition for single-regime `paperEIF` under Lemma 4.1
(`Main.tex:273-284`, `578-585`). -/
theorem lemma4_1_paperEIF_variance_eq {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hTerm_Lp : ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) a chi j) 2 P)
    (hR_Lp : ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P) :
    asymptoticVariance P (paperEIF P A Y mB SB a chi) =
      asymptoticVariance P (paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) +
        ∑ k : Fin (p + 1), asymptoticVariance P (inclusionResid P A Y mB mG SB SG a k) := by
  simpa only [contrastEIF_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, one_mul] using
    lemma4_1_paperEIF_contrast_variance_eq (ι := Unit) (fun _ ↦ 1) hA Y hmB hmG hnest_GB hCI_A
      (fun _ ↦ a) (fun _ ↦ chi) (fun _ ↦ hpos_GB) (fun _ ↦ hTerm_Lp) (fun _ ↦ hR_Lp)

/-- Lemma 4.1 single-regime asymptotic variance reduction for `paperEIF` (`Main.tex:273-284`). -/
theorem lemma4_1_paperEIF_variance {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hTerm_Lp : ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) a chi j) 2 P)
    (hR_Lp : ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P) :
    asymptoticVariance P (paperEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) ≤
      asymptoticVariance P (paperEIF P A Y mB SB a chi) :=
  asymptoticVariance_le_of_eq_add_sum
    (lemma4_1_paperEIF_variance_eq hA Y hmB hmG hnest_GB hCI_A a chi hpos_GB hTerm_Lp hR_Lp)

private lemma integrable_inv_lambdaProd_GB_of_B {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ) {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    {a : ∀ k : Fin (p + 1), α k} (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator
      (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) P) (k : Fin (p + 1)) :
    Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
      lambdaProd P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k.1 ω) P :=
  (hint_lamB k).congr <| by
    filter_upwards [lambdaProd_ae_eq_of_inclusion hA hmB hmG hCI_A a hpos_GB k.1] with ω hω
    rw [hω]

/-- Exact Pythagorean variance decomposition for `trueEIF` when both `B` and `(G, B)` are
nested. -/
theorem lemma4_1_trueEIF_variance_of_nested_eq {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator
      (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) P)
    (hTerm_Lp : ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) a chi j) 2 P)
    (hR_Lp : ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P) :
    asymptoticVariance P (trueEIF P A Y mB SB a chi) =
      asymptoticVariance P (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) +
        ∑ k : Fin (p + 1), asymptoticVariance P (inclusionResid P A Y mB mG SB SG a k) := by
  have hB := hnest_B.trueEIF_ae_eq_paperEIF hA Y a chi
    (fun k ↦ positivity_of_inclusion hA hmB hmG a k (hpos_GB k)) hint_lamB
  have hGB := hnest_GB.trueEIF_ae_eq_paperEIF hA Y a chi hpos_GB
    (integrable_inv_lambdaProd_GB_of_B hA hmB hmG hCI_A hpos_GB hint_lamB)
  rw [asymptoticVariance_def, asymptoticVariance_def, variance_congr hB, variance_congr hGB,
    ← asymptoticVariance_def, ← asymptoticVariance_def]
  exact lemma4_1_paperEIF_variance_eq hA Y hmB hmG hnest_GB hCI_A a chi hpos_GB hTerm_Lp hR_Lp

/-- Single-regime asymptotic variance reduction for `trueEIF` when both `B` and `(G, B)` are
nested. -/
theorem lemma4_1_trueEIF_variance_of_nested {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a
      k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hint_lamB : ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A a k.1).indicator
      (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB a k.1 ω) P)
    (hTerm_Lp : ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) a chi j) 2 P)
    (hR_Lp : ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P) :
    asymptoticVariance P (trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a chi) ≤
      asymptoticVariance P (trueEIF P A Y mB SB a chi) :=
  asymptoticVariance_le_of_eq_add_sum
    (lemma4_1_trueEIF_variance_of_nested_eq hA Y hmB hmG hnest_B hnest_GB hCI_A a chi hpos_GB
      hint_lamB hTerm_Lp hR_Lp)

/-- Causal-contrast asymptotic variance reduction for `trueEIF` when both `B` and `(G, B)` are
nested. -/
theorem lemma4_1_trueEIF_contrast_variance_of_nested {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) (Y : Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (hnest_B : IsNestedAdjSet mB SB)
    (hnest_GB : IsNestedAdjSet (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hCI_A : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mB SB k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mG SG k) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hpos_GB : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j)
      (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mG k ⊔ mB k] ω ≠ 0)
    (hint_lamB : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A (a i)
      k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mB SB (a i) k.1 ω) P)
    (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mG r ⊔ mB r)
      (fun r ↦ SG r ∪ SB r) (a i) (chi i) j) 2 P) (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1),
      MemLp (inclusionResid P A Y mB mG SB SG (a i) k) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦
        trueEIF P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mB SB (a i) (chi i)) := by
  have hB := contrastEIF_congr_ae c fun i ↦ hnest_B.trueEIF_ae_eq_paperEIF hA Y (a i) (chi i)
    (fun k ↦ positivity_of_inclusion hA hmB hmG (a i) k (hpos_GB i k)) (hint_lamB i)
  have hGB := contrastEIF_congr_ae c fun i ↦ hnest_GB.trueEIF_ae_eq_paperEIF hA Y (a i) (chi i)
    (hpos_GB i) (integrable_inv_lambdaProd_GB_of_B hA hmB hmG hCI_A (hpos_GB i) (hint_lamB i))
  rw [asymptoticVariance_def, asymptoticVariance_def, variance_congr hB, variance_congr hGB,
    ← asymptoticVariance_def, ← asymptoticVariance_def]
  exact lemma4_1_paperEIF_contrast_variance c hA Y hmB hmG hnest_GB hCI_A a chi hpos_GB hTerm_Lp
    hR_Lp

end DiscretePaperEIF

end PaperEIFVariance

end Papers.arxiv_2410_01000
