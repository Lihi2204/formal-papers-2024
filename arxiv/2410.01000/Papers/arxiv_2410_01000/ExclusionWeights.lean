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
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Exclusion Positivity, Regression Invariance, and Riesz Weight Projection

First half of Lemma 4.2 from `arXiv:2410.01000v2` (Section 4 and Appendix) formalized under
standard Lean axioms: positivity and strict-overlap transfer when excluding `B` from `(G, B)`,
reverse-induction invariance of iterated $g$-formula regressions `bSeq` and Definition 2
sufficiency, and non-negativity, integrability, measurability, and conditional-expectation
projection of the general nonparametric Riesz weight `trueWeight` onto `stepSigma`.

## Main declarations

- `Papers.«arxiv-2410.01000».stepSigma_sup_union_eq`,
  `Papers.«arxiv-2410.01000».subsigmaCondIndep_sup_left_self`,
  `Papers.«arxiv-2410.01000».subsigmaCondIndep_sup_right_self`
- `Papers.«arxiv-2410.01000».condExp_indicator_ne_zero_of_subset_of_le`,
  `Papers.«arxiv-2410.01000».positivity_of_exclusion`,
  `Papers.«arxiv-2410.01000».strictOverlap_of_le_of_subset`,
  `Papers.«arxiv-2410.01000».strictOverlap_of_exclusion`
- `Papers.«arxiv-2410.01000».bSeq_ae_eq_of_exclusion`,
  `Papers.«arxiv-2410.01000».gFormulaMean_eq_of_exclusion`,
  `Papers.«arxiv-2410.01000».isSufficientDfn2GFormula_of_exclusion`
- `Papers.«arxiv-2410.01000».stronglyMeasurable_trueWeight`,
  `Papers.«arxiv-2410.01000».trueWeight_nonneg_and_integrable`,
  `Papers.«arxiv-2410.01000».trueWeight_nonneg`,
  `Papers.«arxiv-2410.01000».trueWeight_integrable`,
  `Papers.«arxiv-2410.01000».condExp_trueWeight_ae_eq_of_exclusion`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`):
- Section 4 (`\label{lemma:2}`, `\label{eq:lemma2.1}`, `\label{eq:lemma2.2}`) and Appendix
  "Proof of Lemma 4.2" (`\label{eq:lemma2.3}`).

## Formalization notes

None in this module; variance comparisons and non-nested discrepancies for Lemma 4.2 are
formalized in `ExclusionVariance.lean`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Reverse Induction for `bSeq` and Definition 2 Sufficiency -/

section ExclusionBSeq

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]

/-- Decomposition of the joint step-`k` $\sigma$-algebra `stepSigma` of `(G, B)` as the join of
`stepSigma` for `G` and `adjSigma` for `B`. -/
lemma stepSigma_sup_union_eq (A : ∀ k : Fin (p + 1), Ω → α k)
    (m₁ m₂ : Fin (p + 1) → MeasurableSpace Ω) (S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1)))
    (k : Fin (p + 1)) :
    stepSigma A (fun j ↦ m₁ j ⊔ m₂ j) (fun j ↦ S₁ j ∪ S₂ j) k =
      stepSigma A m₁ S₁ k ⊔ adjSigma A m₂ S₂ k := by
  simp only [stepSigma_def, adjSigma_sup_union]
  ac_rfl

private lemma stepTrtSigma_le {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (k : Fin (p + 1)) :
    pastTrtSigma A (S k) k ⊔ MeasurableSpace.comap (A k) inferInstance ≤ mΩ :=
  sup_le (pastTrtSigma_le hA (S k) k) (hA k).comap_le

omit [IsProbabilityMeasure P] [∀ k, MeasurableSpace (α k)] in
/-- Positivity transfer under coarsening the conditioning $\sigma$-algebra and enlarging the
conditioning event: if `m₁ ≤ m₂` and `E₁ ⊆ E₂`, then `P[1_{E₁} | m₂] ≠ 0` a.e. implies
`P[1_{E₂} | m₁] ≠ 0` a.e. -/
theorem condExp_indicator_ne_zero_of_subset_of_le {m₁ m₂ : MeasurableSpace Ω}
    [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) {E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet[mΩ] E₁) (hE₂ : MeasurableSet[mΩ] E₂) (hsub : E₁ ⊆ E₂)
    (hpos : ∀ᵐ ω ∂P, P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₂] ω ≠ 0) :
    ∀ᵐ ω ∂P, P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω ≠ 0 := by
  set v₁ : Ω → ℝ := P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₂]
  set v₂ : Ω → ℝ := P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₁]
  have hv₁_nn : 0 ≤ᵐ[P] v₁ :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hv₂_nn : 0 ≤ᵐ[P] v₂ :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  let N : Set Ω := v₂ ⁻¹' Set.Iic (0 : ℝ)
  have hN_m₁ : MeasurableSet[m₁] N := stronglyMeasurable_condExp.measurable measurableSet_Iic
  have hN_m₂ : MeasurableSet[m₂] N := hm₁ _ hN_m₁
  have hN_Ω : MeasurableSet[mΩ] N := hm₂ _ hN_m₂
  have hv₂_zero_N : v₂ =ᵐ[P.restrict N] 0 := by
    filter_upwards [ae_restrict_of_ae hv₂_nn, ae_restrict_mem hN_Ω] with ω h1 h2
    exact le_antisymm h2 h1
  have hint_E₂_N : ∫ ω in N, E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 0 := by
    rw [← setIntegral_condExp (hm₁.trans hm₂) ((integrable_const 1).indicator hE₂) hN_m₁,
      integral_congr_ae hv₂_zero_N]
    simp
  have hint_E₁_nonneg : 0 ≤ ∫ ω in N, E₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hint_E₁_le :
      ∫ ω in N, E₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
        ∫ ω in N, E₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    integral_mono ((integrable_const (1 : ℝ)).indicator hE₁).integrableOn
      ((integrable_const (1 : ℝ)).indicator hE₂).integrableOn fun ω ↦ by
        by_cases h1 : ω ∈ E₁
        · simp [h1, hsub h1]
        · simp only [Set.indicator_of_notMem h1]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hint_v₁_N : ∫ ω in N, v₁ ω ∂P = 0 := by
    rw [setIntegral_condExp hm₂ ((integrable_const 1).indicator hE₁) hN_m₂]
    exact le_antisymm (hint_E₁_le.trans_eq hint_E₂_N) hint_E₁_nonneg
  have hv₁_zero_N : v₁ =ᵐ[P.restrict N] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hv₁_nn)
      integrable_condExp.integrableOn).mp hint_v₁_N
  have hnull_N : P N = 0 := by
    have hfalse : ∀ᵐ ω ∂(P.restrict N), False := by
      filter_upwards [ae_restrict_of_ae hpos, hv₁_zero_N] with ω hne h0
      exact hne h0
    have huniv : P.restrict N Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
    simpa [Measure.restrict_apply_univ] using huniv
  have hnotN : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by
    rw [show {ω | ¬ ω ∉ N} = N from by ext ω; simp]
    exact hnull_N)
  filter_upwards [hv₂_nn, hnotN] with ω hnn hnot
  have hpos₂ : 0 < v₂ ω := lt_of_not_ge hnot
  exact hpos₂.ne'

section DiscreteExclusion

variable [∀ k, DiscreteMeasurableSpace (α k)]

omit [IsProbabilityMeasure P] in
/-- Positivity transfer from `(G, B)` to `G`: if the step propensity indicator for `(mG ⊔ mB, SG ∪
SB)` is a.e. nonzero, then the step propensity indicator for `(mG, SG)` is a.e. nonzero. -/
theorem positivity_of_exclusion [IsFiniteMeasure P] {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mB mG : Fin (p + 1) → MeasurableSpace Ω}
    (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1))
    (hpos_GB : ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) :
    ∀ᵐ ω ∂P, P[(activeStepEvent A SG a k).indicator (fun _ ↦ (1 : ℝ)) | mG k] ω ≠ 0 := by
  refine condExp_indicator_ne_zero_of_subset_of_le (le_sup_left : mG k ≤ mG k ⊔ mB k)
    (sup_le (hmG k) (hmB k))
    (measurableSet_activeStepEvent (mΩ := mΩ) hA (fun j ↦ SG j ∪ SB j) a k)
    (measurableSet_activeStepEvent (mΩ := mΩ) hA SG a k) ?_ hpos_GB
  rw [activeStepEvent_union]
  exact Set.inter_subset_left

/-- Strict overlap transfer under coarsening the conditioning $\sigma$-algebra and enlarging the
event: if `m₁ ≤ m₂`, `E₁ ⊆ E₂`, and `δ ≤ P[1_{E₁} | m₂]` a.e., then `δ ≤ P[1_{E₂} | m₁]` a.e. -/
theorem strictOverlap_of_le_of_subset {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[mΩ] E₁) (hE₂ : MeasurableSet[mΩ] E₂) (hsub : E₁ ⊆ E₂)
    {δ : ℝ} (hover : ∀ᵐ ω ∂P, δ ≤ P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₂] ω) :
    ∀ᵐ ω ∂P, δ ≤ P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω := by
  have hle_m₂ :
      P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₂] ≤ᵐ[P] P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₂] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator hE₁)
      ((integrable_const (1 : ℝ)).indicator hE₂)
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h1 : ω ∈ E₁
        · simp [h1, hsub h1]
        · simp only [Set.indicator_of_notMem h1]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hδ_m₂ : (fun _ ↦ δ) ≤ᵐ[P] P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₂] := by
    filter_upwards [hover, hle_m₂] with ω h1 h2
    exact h1.trans h2
  have hmono_m₁ := condExp_mono (m := m₁) (integrable_const δ) integrable_condExp hδ_m₂
  have hc : P[fun _ : Ω ↦ δ | m₁] = fun _ ↦ δ := condExp_const (hm₁.trans hm₂) δ
  have htower : P[P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₂] | m₁] =ᵐ[P]
      P[E₂.indicator (fun _ ↦ (1 : ℝ)) | m₁] := condExp_condExp_of_le hm₁ hm₂
  filter_upwards [hmono_m₁, htower] with ω h1 h2
  rw [← h2]
  simpa [hc] using h1

/-- Strict overlap transfer from `(G, B)` to `G`. -/
theorem strictOverlap_of_exclusion {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (a : ∀ k : Fin (p + 1), α k)
    {δ : ℝ}
    (hover_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω) :
    ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, δ ≤ P[(activeStepEvent A SG a k).indicator (fun _ ↦ (1 : ℝ)) | mG k] ω := by
  intro k
  refine strictOverlap_of_le_of_subset (le_sup_left : mG k ≤ mG k ⊔ mB k)
    (sup_le (hmG k) (hmB k))
    (measurableSet_activeStepEvent (mΩ := mΩ) hA (fun j ↦ SG j ∪ SB j) a k)
    (measurableSet_activeStepEvent (mΩ := mΩ) hA SG a k) ?_ (hover_GB k)
  rw [activeStepEvent_union]
  exact Set.inter_subset_left

/-- Reverse induction (`Main.tex:703-720`, equation `\label{eq:lemma2.3}`): under the exclusion
conditional independences `\label{eq:lemma2.1}` and `\label{eq:lemma2.2}`, the iterated
$g$-formula regression `bSeq` on `(mG ⊔ mB, SG ∪ SB)` agrees `P`-a.e. with `bSeq` on `(mG, SG)`
at every horizon `k ≤ p + 1`. -/
theorem bSeq_ae_eq_of_exclusion {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) :
    ∀ k : ℕ, k ≤ p + 1 →
      bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a k =ᵐ[P]
        bSeq P A Y mG SG a k := by
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkp : k = p + 1 := by omega
    rw [hkp, bSeq_last, bSeq_last]
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : k < p + 1)) with hkp | hkp
    · let kp : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
      rw [hkp, bSeq_p_eq, bSeq_p_eq]
      have hunion : activeStepEvent A (fun j ↦ SG j ∪ SB j) a kp =
          activeStepEvent A SG a kp ∩ activePastEvent A SB a kp :=
        activeStepEvent_union A SG SB a kp
      have hCI' : SubsigmaCondIndep
          (mG kp ⊔ (pastTrtSigma A (SG kp) kp ⊔ MeasurableSpace.comap (A kp) inferInstance))
          (MeasurableSpace.comap Y inferInstance)
          (mB kp ⊔ pastTrtSigma A (SB kp) kp) P := by
        convert hCI_Y using 1
        · rw [stepSigma_def, adjSigma_def]; ac_rfl
        · rw [adjSigma_def]
      rw [hunion]
      refine condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep (hmG kp) (hmB kp)
        (stepTrtSigma_le hA SG kp) (pastTrtSigma_le hA (SB kp) kp) hY_meas.comap_le
        (measurableSet_stepTrt_activeStepEvent A SG a kp)
        (fun _ ht ↦ activeStepEvent_atom A SG a kp ht)
        ((le_sup_right : pastTrtSigma A (SB kp) kp ≤ mB kp ⊔ pastTrtSigma A (SB kp) kp) _
          (measurableSet_pastTrtSigma_activePastEvent A SB a kp))
        (Measurable.of_comap_le le_rfl).stronglyMeasurable hY_int hCI' ?_
      simpa only [← hunion] using hpos_GB kp
    · have hk1 : k + 1 < p + 1 := by omega
      have hk0 : k < p + 1 := Nat.lt_of_succ_lt hk1
      let kf : Fin (p + 1) := ⟨k, hk0⟩
      let kf' : Fin (p + 1) := ⟨k + 1, hk1⟩
      have ih_next :
          bSeq P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a (k + 1) =ᵐ[P]
            bSeq P A Y mG SG a (k + 1) :=
        ih (k + 1) (by omega) (by omega)
      rw [bSeq_eq_condExpOnEvent _ _ _ _ _ _ hk0, bSeq_eq_condExpOnEvent _ _ _ _ _ _ hk0]
      refine (condExpOnEvent_congr_ae _ _ ih_next).trans ?_
      have hunion : activeStepEvent A (fun j ↦ SG j ∪ SB j) a kf =
          activeStepEvent A SG a kf ∩ activePastEvent A SB a kf :=
        activeStepEvent_union A SG SB a kf
      have hCI' : SubsigmaCondIndep
          (mG kf ⊔ (pastTrtSigma A (SG kf) kf ⊔ MeasurableSpace.comap (A kf) inferInstance))
          (adjSigma A mG SG kf')
          (mB kf ⊔ pastTrtSigma A (SB kf) kf) P := by
        convert hCI_step kf hk1 using 1
        · rw [stepSigma_def, adjSigma_def]; ac_rfl
        · rw [adjSigma_def]
      rw [hunion]
      refine condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep (hmG kf) (hmB kf)
        (stepTrtSigma_le hA SG kf) (pastTrtSigma_le hA (SB kf) kf) (adjSigma_le hA hmG SG kf')
        (measurableSet_stepTrt_activeStepEvent A SG a kf)
        (fun _ ht ↦ activeStepEvent_atom A SG a kf ht)
        ((le_sup_right : pastTrtSigma A (SB kf) kf ≤ mB kf ⊔ pastTrtSigma A (SB kf) kf) _
          (measurableSet_pastTrtSigma_activePastEvent A SB a kf))
        ((stronglyMeasurable_bSeq P A Y mG SG a hk1).mono (by rw [adjSigma_def]; exact le_sup_left))
        (hb_int kf') hCI' ?_
      simpa only [← hunion] using hpos_GB kf

/-- Equality of iterated $g$-formula means under exclusion of `B`. -/
theorem gFormulaMean_eq_of_exclusion {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hb_int : ∀ k : Fin (p + 1), Integrable (bSeq P A Y mG SG a k.1) P)
    (hpos_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) :
    gFormulaMean P A Y (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a =
      gFormulaMean P A Y mG SG a := by
  simp only [gFormulaMean_def]
  exact integral_congr_ae
    (bSeq_ae_eq_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step a hb_int hpos_GB 0
      (Nat.zero_le _))

/-- Sufficiency transfer under Definition 2 (`Main.tex:721`): if `(G, B)` is sufficient for the
iterated $g$-formula and satisfies the exclusion conditional independences `\label{eq:lemma2.1}`
and `\label{eq:lemma2.2}`, then `G` is also sufficient for the iterated $g$-formula. -/
theorem isSufficientDfn2GFormula_of_exclusion {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_Y : SubsigmaCondIndep (stepSigma A mG SG ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mB SB ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (hSuff_GB : IsSufficientDfn2GFormula P A Y Ycf (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j))
    (hb_int : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1),
      Integrable (bSeq P A Y mG SG a k.1) P)
    (hpos_GB : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) :
    IsSufficientDfn2GFormula P A Y Ycf mG SG := by
  rw [isSufficientDfn2GFormula_def] at hSuff_GB ⊢
  intro a
  rw [← gFormulaMean_eq_of_exclusion hA hY_meas hY_int hmB hmG hCI_Y hCI_step a (hb_int a)
    (hpos_GB a)]
  exact hSuff_GB a

end DiscreteExclusion

end ExclusionBSeq

/-! ### 2. Non-Negativity, Integrability, Measurability, and Projection of `trueWeight` -/

section ExclusionWeights

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]

/-- Lifting conditional independence to include the conditioning $\sigma$-algebra on the left:
`SubsigmaCondIndep m' m₁ m₂ P` implies `SubsigmaCondIndep m' (m' ⊔ m₁) m₂ P`. -/
lemma subsigmaCondIndep_sup_left_self {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hCI : SubsigmaCondIndep m' m₁ m₂ P) :
    SubsigmaCondIndep m' (m' ⊔ m₁) m₂ P :=
  (subsigmaCondIndep_of_le_left hm' le_rfl hm₂).sup_left hm' hm' hm₁ hm₂
    (by simpa only [sup_idem] using hCI)

/-- Lifting conditional independence to include the conditioning $\sigma$-algebra on the right:
`SubsigmaCondIndep m' m₁ m₂ P` implies `SubsigmaCondIndep m' m₁ (m' ⊔ m₂) P`. -/
lemma subsigmaCondIndep_sup_right_self {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hCI : SubsigmaCondIndep m' m₁ m₂ P) :
    SubsigmaCondIndep m' m₁ (m' ⊔ m₂) P :=
  (subsigmaCondIndep_sup_left_self hm' hm₂ hm₁ hCI.symm).symm

omit [IsFiniteMeasure P] [∀ k, MeasurableSpace (α k)] in
/-- For `k < p + 1`, `trueWeight ... (k + 1)` vanishes identically outside `activeStepEvent` at
step `⟨k, hk⟩`. -/
lemma trueWeight_eq_zero_of_notMem_activeStep {A : ∀ k : Fin (p + 1), Ω → α k}
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {k : ℕ} (hk : k < p + 1) {ω : Ω}
    (hω : ω ∉ activeStepEvent A S a ⟨k, hk⟩) :
    trueWeight P A mC S a (k + 1) ω = 0 := by
  rw [trueWeight_succ P A mC S a hk]
  dsimp only
  rw [Set.indicator_of_notMem hω, mul_zero, zero_div]

omit [IsFiniteMeasure P] in
/-- For `k < p + 1`, `trueWeight ... (k + 1)` is strongly measurable with respect to
`stepSigma A mC S ⟨k, hk⟩`. -/
theorem stronglyMeasurable_trueWeight [∀ k, DiscreteMeasurableSpace (α k)]
    (A : ∀ k : Fin (p + 1), Ω → α k) (mC : Fin (p + 1) → MeasurableSpace Ω)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    {k : ℕ} (hk : k < p + 1) :
    StronglyMeasurable[stepSigma A mC S ⟨k, hk⟩] (trueWeight P A mC S a (k + 1)) := by
  rw [trueWeight_succ P A mC S a hk]
  let kf : Fin (p + 1) := ⟨k, hk⟩
  have hm_le : mC kf ≤ stepSigma A mC S kf := by
    rw [stepSigma_def, adjSigma_def]
    exact le_sup_left.trans le_sup_left
  have hact_le : pastTrtSigma A (S kf) kf ⊔ MeasurableSpace.comap (A kf) inferInstance ≤
      stepSigma A mC S kf := by
    rw [stepSigma_def, adjSigma_def, sup_assoc]
    exact le_sup_right
  have h1 : Measurable[stepSigma A mC S kf] (P[trueWeight P A mC S a k | mC kf]) :=
    stronglyMeasurable_condExp.measurable.mono hm_le le_rfl
  have h2 : Measurable[stepSigma A mC S kf]
      ((activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hact_le _ (measurableSet_stepTrt_activeStepEvent A S a kf))
  have h3 : Measurable[stepSigma A mC S kf]
      (P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf]) :=
    stronglyMeasurable_condExp.measurable.mono hm_le le_rfl
  exact ((h1.mul h2).div h3).stronglyMeasurable

private lemma trunc_ratio_step_integral {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[mΩ] E) {w : Ω → ℝ} (hw_int : Integrable w P)
    (n : ℕ) {U : Set Ω} (hU : MeasurableSet[m] U) :
    let u := P[w | m]
    let v := P[E.indicator (fun _ ↦ (1 : ℝ)) | m]
    let w' := fun ω ↦ u ω * E.indicator (fun _ ↦ (1 : ℝ)) ω / v ω
    let D := {ω | 0 ≤ u ω ∧ (1 : ℝ) / ((n : ℝ) + 1) ≤ v ω}
    Integrable ((U ∩ D).indicator w') P ∧
      ∫ ω, (U ∩ D).indicator w' ω ∂P = ∫ ω in U ∩ D, w ω ∂P := by
  intro u v w' D
  let _ : MeasurableSpace Ω := mΩ
  have hu_m : Measurable[m] u := stronglyMeasurable_condExp.measurable
  have hv_m : Measurable[m] v := stronglyMeasurable_condExp.measurable
  have hD_m : MeasurableSet[m] D := by
    simpa only [D, Set.ofPred_and] using
      (measurableSet_le measurable_const hu_m).inter (measurableSet_le measurable_const hv_m)
  have hS_m : MeasurableSet[m] (U ∩ D) := hU.inter hD_m
  have hS_Ω : MeasurableSet[mΩ] (U ∩ D) := hm _ hS_m
  have hq_sm : StronglyMeasurable[m] ((U ∩ D).indicator fun ω ↦ u ω / v ω) :=
    (hu_m.div hv_m).stronglyMeasurable.indicator hS_m
  have hw'_meas : Measurable[mΩ] w' :=
    ((hu_m.mono hm le_rfl).mul (measurable_const.indicator hE)).div (hv_m.mono hm le_rfl)
  have hw'_aem : AEStronglyMeasurable ((U ∩ D).indicator w') P :=
    (hw'_meas.indicator hS_Ω).stronglyMeasurable.aestronglyMeasurable
  have hu_int : Integrable u P := integrable_condExp
  have hint : Integrable ((U ∩ D).indicator w') P := by
    refine Integrable.mono' (hu_int.norm.const_mul ((n : ℝ) + 1)) hw'_aem
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : ω ∈ U ∩ D
    · simp only [Set.indicator_of_mem hmem, Real.norm_eq_abs, w']
      have hv_pos : 0 < v ω := lt_of_lt_of_le (by positivity) hmem.2.2
      have hv_le : (v ω)⁻¹ ≤ (n : ℝ) + 1 := by
        simpa [one_div] using one_div_le_one_div_of_le (by positivity) hmem.2.2
      have hind_le : |E.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
        by_cases hEω : ω ∈ E <;> simp [hEω]
      calc |u ω * E.indicator (fun _ ↦ (1 : ℝ)) ω / v ω|
          = |u ω| * |E.indicator (fun _ ↦ (1 : ℝ)) ω| * (v ω)⁻¹ := by
              rw [abs_div, abs_mul, abs_of_pos hv_pos, div_eq_mul_inv]
        _ ≤ |u ω| * 1 * ((n : ℝ) + 1) := by gcongr
        _ = ((n : ℝ) + 1) * |u ω| := by ring
    · simp only [Set.indicator_of_notMem hmem, norm_zero]
      positivity
  have hprod : (U ∩ D).indicator w' =
      ((U ∩ D).indicator fun ω ↦ u ω / v ω) * E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hmem : ω ∈ U ∩ D <;> by_cases hEω : ω ∈ E <;> simp [w', hmem, hEω]
  have hpull := condExp_mul_of_stronglyMeasurable_left hq_sm (hprod ▸ hint)
    ((integrable_const 1).indicator hE)
  have hmul_u : ((U ∩ D).indicator fun ω ↦ u ω / v ω) * v = (U ∩ D).indicator u := by
    ext ω
    by_cases hmem : ω ∈ U ∩ D
    · have hv_ne : v ω ≠ 0 := (lt_of_lt_of_le (by positivity) hmem.2.2).ne'
      simp [hmem, div_mul_cancel₀ _ hv_ne]
    · simp [hmem]
  refine ⟨hint, ?_⟩
  rw [← integral_condExp hm, hprod]
  calc ∫ ω, P[((U ∩ D).indicator fun ω ↦ u ω / v ω) *
          E.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂P
      = ∫ ω, ((U ∩ D).indicator u) ω ∂P := integral_congr_ae (hmul_u ▸ hpull)
    _ = ∫ ω in U ∩ D, u ω ∂P := integral_indicator hS_Ω
    _ = ∫ ω in U ∩ D, w ω ∂P := setIntegral_condExp hm hw_int hS_m

private lemma setIntegral_trunc_ratio_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[mΩ] E) {w : Ω → ℝ} (hw_int : Integrable w P)
    (hw_nn : 0 ≤ᵐ[P] w) (hpos : ∀ᵐ ω ∂P, P[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≠ 0) :
    let u := P[w | m]
    let v := P[E.indicator (fun _ ↦ (1 : ℝ)) | m]
    let w' := fun ω ↦ u ω * E.indicator (fun _ ↦ (1 : ℝ)) ω / v ω
    (0 ≤ᵐ[P] w' ∧ Integrable w' P) ∧
      ∀ U : Set Ω, MeasurableSet[m] U → ∫ ω in U, w' ω ∂P = ∫ ω in U, w ω ∂P := by
  intro u v w'
  let _ : MeasurableSpace Ω := mΩ
  have hu_nn : 0 ≤ᵐ[P] u := condExp_nonneg hw_nn
  have hv_nn : 0 ≤ᵐ[P] v := condExp_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hw'_nn : 0 ≤ᵐ[P] w' := by
    filter_upwards [hu_nn, hv_nn] with ω hu hv
    exact div_nonneg (mul_nonneg hu (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)) hv
  let D : ℕ → Set Ω := fun n ↦ {ω | 0 ≤ u ω ∧ (1 : ℝ) / ((n : ℝ) + 1) ≤ v ω}
  have hu_m : Measurable[m] u := stronglyMeasurable_condExp.measurable
  have hv_m : Measurable[m] v := stronglyMeasurable_condExp.measurable
  have hD_m : ∀ n, MeasurableSet[m] (D n) := fun n ↦ by
    simpa only [D, Set.ofPred_and] using
      (measurableSet_le measurable_const hu_m).inter (measurableSet_le measurable_const hv_m)
  have hD_ev : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ω ∈ D n := by
    filter_upwards [hu_nn, hv_nn, hpos] with ω hu hv hv_ne
    have hv_pos : 0 < v ω := lt_of_le_of_ne hv hv_ne.symm
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hv_pos
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨hu, le_trans ?_ hN.le⟩⟩
    gcongr
  have hD_ex : ∀ᵐ ω ∂P, ∃ n, ω ∈ D n := by
    filter_upwards [hD_ev] with ω hω
    exact hω.exists
  have hw'_meas : Measurable[mΩ] w' :=
    ((hu_m.mono hm le_rfl).mul (measurable_const.indicator hE)).div (hv_m.mono hm le_rfl)
  have hw'_int : Integrable w' P := by
    let φ : ℕ → Ω → ℝ := fun n ↦ (D n).indicator w'
    have hφ_nn : ∀ n ω, 0 ≤ φ n ω := fun n ω ↦ by
      by_cases hmem : ω ∈ D n
      · simp only [φ, Set.indicator_of_mem hmem, w']
        have hv_pos : 0 < v ω := lt_of_lt_of_le (by positivity) hmem.2
        exact div_nonneg (mul_nonneg hmem.1
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)) hv_pos.le
      · simp [φ, hmem]
    have hφ_mono : Monotone (fun n ω ↦ ENNReal.ofReal (φ n ω)) := fun m₁ m₂ hm₁₂ ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h1 : ω ∈ D m₁
      · have h2 : ω ∈ D m₂ := ⟨h1.1, le_trans (by gcongr) h1.2⟩
        simp [φ, h1, h2]
      · simp only [φ, Set.indicator_of_notMem h1]
        exact hφ_nn m₂ ω
    have hsup : (fun ω ↦ ⨆ n, ENNReal.ofReal (φ n ω)) =ᵐ[P] fun ω ↦ ‖w' ω‖ₑ := by
      filter_upwards [hD_ex, hw'_nn] with ω ⟨N, hN⟩ hw'_nonneg
      apply le_antisymm
      · refine iSup_le fun n ↦ ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hmem : ω ∈ D n
        · simp [φ, hmem, le_abs_self]
        · simp [φ, hmem]
      · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hw'_nonneg]
        exact le_iSup_of_le N (le_of_eq (by simp [φ, hN]))
    refine ⟨hw'_meas.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_eNorm).mpr ?_⟩
    rw [lintegral_congr_ae hsup.symm]
    have hmeas_φ : ∀ n, Measurable[mΩ] (fun ω ↦ ENNReal.ofReal (φ n ω)) := fun n ↦
      (hw'_meas.indicator (hm _ (hD_m n))).ennreal_ofReal
    rw [lintegral_iSup hmeas_φ hφ_mono]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ ω, ‖w ω‖ ∂P)) (iSup_le fun n ↦ ?_)
      ENNReal.ofReal_lt_top
    have hstep := trunc_ratio_step_integral hm hE hw_int n (MeasurableSet.univ :
      MeasurableSet[m] Set.univ)
    dsimp only at hstep
    rw [Set.univ_inter] at hstep
    rw [← ofReal_integral_eq_lintegral_ofReal hstep.1 (Filter.Eventually.of_forall (hφ_nn n)),
      hstep.2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_indicator (hm _ (hD_m n))]
    refine integral_mono (hw_int.indicator (hm _ (hD_m n))) hw_int.norm fun ω ↦ ?_
    by_cases hmem : ω ∈ D n <;> simp [hmem, le_abs_self]
  refine ⟨⟨hw'_nn, hw'_int⟩, fun U hU ↦ ?_⟩
  have hF_lim : Filter.Tendsto (fun n ↦ ∫ ω, (U ∩ D n).indicator w' ω ∂P) Filter.atTop
      (𝓝 (∫ ω, U.indicator w' ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖w' ω‖)
      (fun n ↦ (trunc_ratio_step_integral hm hE hw_int n hU).1.aestronglyMeasurable)
      hw'_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases hmem : ω ∈ U ∩ D n <;> simp [hmem]) ?_
    filter_upwards [hD_ev] with ω hω
    exact tendsto_const_nhds.congr' <| by
      filter_upwards [hω] with n hn
      by_cases hUω : ω ∈ U <;> simp [hUω, hn]
  have hG_lim : Filter.Tendsto (fun n ↦ ∫ ω, (U ∩ D n).indicator w ω ∂P) Filter.atTop
      (𝓝 (∫ ω, U.indicator w ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖w ω‖)
      (fun n ↦ (hw_int.indicator (hm _ (hU.inter (hD_m n)))).aestronglyMeasurable) hw_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases hmem : ω ∈ U ∩ D n <;> simp [hmem]) ?_
    filter_upwards [hD_ev] with ω hω
    exact tendsto_const_nhds.congr' <| by
      filter_upwards [hω] with n hn
      by_cases hUω : ω ∈ U <;> simp [hUω, hn]
  have heq : ∀ n, ∫ ω, (U ∩ D n).indicator w' ω ∂P = ∫ ω, (U ∩ D n).indicator w ω ∂P :=
    fun n ↦ by
      rw [(trunc_ratio_step_integral hm hE hw_int n hU).2,
        integral_indicator (hm _ (hU.inter (hD_m n)))]
  rw [← integral_indicator (hm _ hU), ← integral_indicator (hm _ hU)]
  exact tendsto_nhds_unique hF_lim (by simpa only [heq] using hG_lim)

/-- On any finite measure space under step positivity, `trueWeight P A mC S a k` is a.e.
non-negative and `P`-integrable for every `k ≤ p + 1`, with no extra weight integrability
assumption. -/
theorem trueWeight_nonneg_and_integrable [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (hpos : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0) :
    ∀ k : ℕ, k ≤ p + 1 →
      0 ≤ᵐ[P] trueWeight P A mC S a k ∧ Integrable (trueWeight P A mC S a k) P := by
  intro k hk
  induction k with
  | zero =>
    rw [trueWeight_zero]
    exact ⟨Filter.Eventually.of_forall fun _ ↦ zero_le_one, integrable_const (1 : ℝ)⟩
  | succ k ih =>
    have hk_lt : k < p + 1 := Nat.lt_of_succ_le hk
    obtain ⟨hw_nn, hw_int⟩ := ih (Nat.le_of_lt hk_lt)
    let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    rw [trueWeight_succ P A mC S a hk_lt]
    exact (setIntegral_trunc_ratio_eq (hmC kf) (measurableSet_activeStepEvent hA S a kf)
      hw_int hw_nn (hpos kf)).1

/-- `trueWeight P A mC S a k` is `P`-a.e. non-negative for all `k ≤ p + 1`. -/
lemma trueWeight_nonneg [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (hpos : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0)
    (k : ℕ) (hk : k ≤ p + 1) :
    0 ≤ᵐ[P] trueWeight P A mC S a k :=
  (trueWeight_nonneg_and_integrable hA hmC S a hpos k hk).1

/-- `trueWeight P A mC S a k` is `P`-integrable for all `k ≤ p + 1`. -/
lemma trueWeight_integrable [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (hpos : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0)
    (k : ℕ) (hk : k ≤ p + 1) :
    Integrable (trueWeight P A mC S a k) P :=
  (trueWeight_nonneg_and_integrable hA hmC S a hpos k hk).2

private lemma setIntegral_trueWeight_succ_eq [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC m₀ : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S S₀ : Fin (p + 1) → Finset (Fin (p + 1))) (hm_le : ∀ k, m₀ k ≤ mC k)
    (hS_sub : ∀ k, S₀ k ⊆ S k) (a : ∀ k : Fin (p + 1), α k)
    (hpos : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0)
    {k : ℕ} (hk : k < p + 1) {s U : Set Ω}
    (hs : MeasurableSet[stepSigma A m₀ S₀ ⟨k, hk⟩] s) (hU : MeasurableSet[m₀ ⟨k, hk⟩] U)
    (hEU : activeStepEvent A S₀ a ⟨k, hk⟩ ∩ s = activeStepEvent A S₀ a ⟨k, hk⟩ ∩ U) :
    ∫ ω in s, trueWeight P A mC S a (k + 1) ω ∂P =
      ∫ ω in U, trueWeight P A mC S a k ω ∂P := by
  let kf : Fin (p + 1) := ⟨k, hk⟩
  have hind_eq : s.indicator (trueWeight P A mC S a (k + 1)) =
      U.indicator (trueWeight P A mC S a (k + 1)) := by
    ext ω
    by_cases hEω : ω ∈ activeStepEvent A S₀ a kf
    · have hiff := Set.ext_iff.mp hEU ω
      change ω ∈ activeStepEvent A S₀ a kf ∩ s ↔ ω ∈ activeStepEvent A S₀ a kf ∩ U at hiff
      simp only [Set.mem_inter_iff, hEω, true_and] at hiff
      by_cases hsω : ω ∈ s
      · simp [hsω, hiff.mp hsω]
      · simp [hsω, mt hiff.mpr hsω]
    · have hnot : ω ∉ activeStepEvent A S a kf := by
        intro hmem
        rw [mem_activeStepEvent_iff] at hEω hmem
        exact hEω ⟨hmem.1, fun j hj hjk ↦ hmem.2 j (hS_sub kf hj) hjk⟩
      by_cases hsω : ω ∈ s <;> by_cases hUω : ω ∈ U <;>
        simp [hsω, hUω, trueWeight_eq_zero_of_notMem_activeStep mC S a hk hnot]
  have hs_Ω : MeasurableSet[mΩ] s :=
    stepSigma_le hA (fun r ↦ (hm_le r).trans (hmC r)) S₀ kf _ hs
  have hU_mC : MeasurableSet[mC kf] U := hm_le kf _ hU
  have hU_Ω : MeasurableSet[mΩ] U := hmC kf _ hU_mC
  rw [← integral_indicator hs_Ω, hind_eq, integral_indicator hU_Ω, trueWeight_succ P A mC S a hk]
  exact (setIntegral_trunc_ratio_eq (hmC kf) (measurableSet_activeStepEvent hA S a kf)
    (trueWeight_integrable hA hmC S a hpos k (Nat.le_of_lt hk))
    (trueWeight_nonneg hA hmC S a hpos k (Nat.le_of_lt hk)) (hpos kf)).2 U hU_mC

/-- Under the exclusion conditional independence `\label{eq:lemma2.2}`, conditioning the joint
Riesz weight `trueWeight (G, B) (k + 1)` on `stepSigma A mG SG k` recovers `trueWeight G (k + 1)`
almost everywhere, without requiring nestedness of `G` or `(G, B)`. -/
theorem condExp_trueWeight_ae_eq_of_exclusion [∀ k, DiscreteMeasurableSpace (α k)]
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))}
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mG SG k) (adjSigma A mG SG ⟨k.1 + 1, hk⟩)
        (adjSigma A mB SB k) P)
    (a : ∀ k : Fin (p + 1), α k)
    (hpos_GB : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω ≠ 0) :
    ∀ k : Fin (p + 1),
      P[trueWeight P A (fun j ↦ mG j ⊔ mB j) (fun j ↦ SG j ∪ SB j) a (k.1 + 1) |
        stepSigma A mG SG k] =ᵐ[P] trueWeight P A mG SG a (k.1 + 1) := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hmGB : ∀ j, mGB j ≤ mΩ := fun j ↦ sup_le (hmG j) (hmB j)
  have hpos_G : ∀ k : Fin (p + 1),
      ∀ᵐ ω ∂P, P[(activeStepEvent A SG a k).indicator (fun _ ↦ (1 : ℝ)) | mG k] ω ≠ 0 :=
    fun k ↦ positivity_of_exclusion hA hmB hmG a k (hpos_GB k)
  suffices hnat : ∀ k : ℕ, (hk : k < p + 1) →
      P[trueWeight P A mGB SGB a (k + 1) | stepSigma A mG SG ⟨k, hk⟩] =ᵐ[P]
        trueWeight P A mG SG a (k + 1) from fun k ↦ hnat k.1 k.2
  intro k
  induction k with
  | zero =>
    intro hk
    let k0 : Fin (p + 1) := ⟨0, hk⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (stepSigma_le hA hmG SG k0)
      (trueWeight_integrable hA hmGB SGB a hpos_GB 1 (Nat.succ_le_of_lt hk))
      (fun _ _ _ ↦ (trueWeight_integrable hA hmG SG a hpos_G 1
        (Nat.succ_le_of_lt hk)).integrableOn)
      (fun s hs _ ↦ ?_)
      (stronglyMeasurable_trueWeight A mG SG a hk).aestronglyMeasurable).symm
    have hs' : MeasurableSet[mG k0 ⊔
        (pastTrtSigma A (SG k0) k0 ⊔ MeasurableSpace.comap (A k0) inferInstance)] s := by
      rw [stepSigma_def, adjSigma_def, sup_assoc] at hs
      exact hs
    obtain ⟨U, hU, hEU⟩ := exists_measurableSet_inter_eq_of_atom (m := mG k0)
      (mE := pastTrtSigma A (SG k0) k0 ⊔ MeasurableSpace.comap (A k0) inferInstance)
      (fun _ ht ↦ activeStepEvent_atom A SG a k0 ht) hs'
    rw [setIntegral_trueWeight_succ_eq hA hmG SG SG (fun _ ↦ le_rfl)
        (fun _ ↦ Finset.Subset.rfl) a hpos_G hk hs hU hEU,
      setIntegral_trueWeight_succ_eq hA hmGB SGB SG (fun _ ↦ le_sup_left)
        (fun _ ↦ Finset.subset_union_left) a hpos_GB hk hs hU hEU,
      trueWeight_zero, trueWeight_zero]
  | succ m ih =>
    intro hk
    have hm_lt : m < p + 1 := Nat.lt_of_succ_lt hk
    let kf : Fin (p + 1) := ⟨m + 1, hk⟩
    let km : Fin (p + 1) := ⟨m, hm_lt⟩
    have ih_m := ih hm_lt
    refine (ae_eq_condExp_of_forall_setIntegral_eq (stepSigma_le hA hmG SG kf)
      (trueWeight_integrable hA hmGB SGB a hpos_GB (m + 2) (Nat.succ_le_of_lt hk))
      (fun _ _ _ ↦ (trueWeight_integrable hA hmG SG a hpos_G (m + 2)
        (Nat.succ_le_of_lt hk)).integrableOn)
      (fun s hs _ ↦ ?_)
      (stronglyMeasurable_trueWeight A mG SG a hk).aestronglyMeasurable).symm
    have hs' : MeasurableSet[mG kf ⊔
        (pastTrtSigma A (SG kf) kf ⊔ MeasurableSpace.comap (A kf) inferInstance)] s := by
      rw [stepSigma_def, adjSigma_def, sup_assoc] at hs
      exact hs
    obtain ⟨U, hU, hEU⟩ := exists_measurableSet_inter_eq_of_atom (m := mG kf)
      (mE := pastTrtSigma A (SG kf) kf ⊔ MeasurableSpace.comap (A kf) inferInstance)
      (fun _ ht ↦ activeStepEvent_atom A SG a kf ht) hs'
    rw [setIntegral_trueWeight_succ_eq hA hmG SG SG (fun _ ↦ le_rfl)
        (fun _ ↦ Finset.Subset.rfl) a hpos_G hk hs hU hEU,
      setIntegral_trueWeight_succ_eq hA hmGB SGB SG (fun _ ↦ le_sup_left)
        (fun _ ↦ Finset.subset_union_left) a hpos_GB hk hs hU hEU]
    have hCI_drop : SubsigmaCondIndep (stepSigma A mG SG km)
        (stepSigma A mG SG km ⊔ adjSigma A mB SB km) (adjSigma A mG SG kf) P :=
      subsigmaCondIndep_sup_left_self (stepSigma_le hA hmG SG km) (adjSigma_le hA hmB SB km)
        (adjSigma_le hA hmG SG kf) (hCI_step km hk).symm
    have hw_sm : StronglyMeasurable[stepSigma A mG SG km ⊔ adjSigma A mB SB km]
        (trueWeight P A mGB SGB a (m + 1)) := by
      rw [← stepSigma_sup_union_eq]
      exact stronglyMeasurable_trueWeight A mGB SGB a hm_lt
    have hw_int : Integrable (trueWeight P A mGB SGB a (m + 1)) P :=
      trueWeight_integrable hA hmGB SGB a hpos_GB (m + 1) (Nat.le_of_lt hk)
    have hdrop :
        P[trueWeight P A mGB SGB a (m + 1) |
            adjSigma A mG SG kf ⊔ stepSigma A mG SG km] =ᵐ[P]
          trueWeight P A mG SG a (m + 1) :=
      (condExp_ae_eq_of_subsigmaCondIndep (stepSigma_le hA hmG SG km)
        (sup_le (stepSigma_le hA hmG SG km) (adjSigma_le hA hmB SB km))
        (adjSigma_le hA hmG SG kf) hCI_drop hw_sm hw_int).trans ih_m
    have hU_sup : MeasurableSet[adjSigma A mG SG kf ⊔ stepSigma A mG SG km] U := by
      have hmG_le : mG kf ≤ adjSigma A mG SG kf ⊔ stepSigma A mG SG km := by
        rw [adjSigma_def]
        exact le_sup_left.trans le_sup_left
      exact hmG_le _ hU
    rw [← setIntegral_condExp (sup_le (adjSigma_le hA hmG SG kf) (stepSigma_le hA hmG SG km))
      hw_int hU_sup]
    exact setIntegral_congr_ae
      (sup_le (adjSigma_le hA hmG SG kf) (stepSigma_le hA hmG SG km) _ hU_sup)
      (by filter_upwards [hdrop] with ω hω _; exact hω.symm)

end ExclusionWeights

end Papers.arxiv_2410_01000
