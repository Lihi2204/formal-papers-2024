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

public import Papers.arxiv_2410_01000.InclusionExtension
public import Papers.arxiv_2410_01000.ExclusionProjection

/-!
# Strict-Overlap Positivity and $L^2$ Regularity Package

Positivity, boundedness, and $L^2(P)$ (`MemLp ... 2 P`) regularity consequences of strict uniform
conditional treatment overlap $\delta \le P(A_k = a_k \mid \mathbf{Z}_k, \bar{A}_{S_k} =
\bar{a}_{S_k})$ (`δ > 0`) for general (possibly non-nested) longitudinal adjustment families,
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.01000».positivity_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».le_one_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».propensityFactor_ge_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».lambdaProd_ge_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».integrable_inv_lambdaProd_of_strictOverlap`
- `Papers.«arxiv-2410.01000».bSeq_memLp_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».bSeq_integrable_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».trueWeight_ae_nonneg_le_of_strictOverlap`
- `Papers.«arxiv-2410.01000».trueEIFTerm_memLp_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».paperEIFTerm_memLp_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».inclusionResid_memLp_of_strictOverlap`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–4: positivity and
square-integrability hypotheses underlying Definitions 1–2, Lemmas 4.1–4.2, and Theorem 4.3.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

section StrictOverlapL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

omit [IsProbabilityMeasure P] [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)] in
/-- Strict overlap implies a.e. nonzero conditional step indicator (positivity). -/
lemma positivity_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (mC : Fin (p + 1) → MeasurableSpace Ω) (S : Fin (p + 1) → Finset (Fin (p + 1)))
    (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) :
    ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω ≠ 0 := by
  intro k
  filter_upwards [hover k] with ω hω
  exact (lt_of_lt_of_le hδ hω).ne'

/-- On a probability space, strict overlap at any step forces `δ ≤ 1`. -/
lemma le_one_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k))
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ}
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) :
    δ ≤ 1 := by
  have hle1 : P[(activeStepEvent A S a 0).indicator (fun _ ↦ (1 : ℝ)) | mC 0] ≤ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
    have hm := condExp_mono (μ := P) (m := mC 0) ((integrable_const (1 : ℝ)).indicator
      (measurableSet_activeStepEvent hA S a 0)) (integrable_const (1 : ℝ))
      (.of_forall fun ω ↦ by by_cases h : ω ∈ activeStepEvent A S a 0 <;> simp [h])
    simpa [condExp_const (hmC 0) (1 : ℝ)] using hm
  obtain ⟨ω, h1, h2⟩ := ((hover 0).and hle1).exists
  exact h1.trans h2

/-- Under strict overlap `δ > 0`, every `propensityFactor` lies a.e. in `[δ, 1]`. -/
theorem propensityFactor_ge_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω)
    (k : Fin (p + 1)) :
    ∀ᵐ ω ∂P, δ ≤ propensityFactor P A mC S a k ω ∧ propensityFactor P A mC S a k ω ≤ 1 := by
  have hpast_le1 : P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ≤ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
    have hm := condExp_mono (μ := P) (m := mC k) ((integrable_const (1 : ℝ)).indicator
      (measurableSet_activePastEvent hA S a k)) (integrable_const (1 : ℝ))
      (.of_forall fun ω ↦ by by_cases h : ω ∈ activePastEvent A S a k <;> simp [h])
    simpa [condExp_const (hmC k) (1 : ℝ)] using hm
  have hstep_le_past : P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ≤ᵐ[P]
      P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_activeStepEvent hA S a k))
      ((integrable_const (1 : ℝ)).indicator (measurableSet_activePastEvent hA S a k))
      (.of_forall <| Set.indicator_le_indicator_of_subset
        (activeStepEvent_subset_activePastEvent A S a k) fun _ ↦ zero_le_one)
  filter_upwards [hover k, hpast_le1, hstep_le_past] with ω hδs hp1 hsp
  have hp_pos : 0 < P[(activePastEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω :=
    lt_of_lt_of_le hδ (hδs.trans hsp)
  rw [propensityFactor_apply]
  refine ⟨(le_div_iff₀ hp_pos).mpr ?_, (div_le_one hp_pos).mpr hsp⟩
  exact (mul_le_of_le_one_right hδ.le hp1).trans hδs

/-- Under strict overlap `δ > 0`, every cumulative `lambdaProd` lies a.e. in `[δ ^ (p + 1), 1]`. -/
theorem lambdaProd_ge_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) (k : ℕ) :
    ∀ᵐ ω ∂P, δ ^ (p + 1) ≤ lambdaProd P A mC S a k ω ∧ lambdaProd P A mC S a k ω ≤ 1 := by
  have hδ1 := le_one_of_strictOverlap hA hmC S a hover
  filter_upwards [ae_all_iff.mpr fun j ↦
      propensityFactor_ge_of_strictOverlap hA hmC S a hδ hover j] with ω hω
  rw [lambdaProd_def]
  have hprod_ge : (∏ _j : Fin (p + 1), δ) ≤
      ∏ j : Fin (p + 1), if (j : ℕ) < k then propensityFactor P A mC S a j ω else 1 := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < k
    · simp only [hj, ↓reduceIte]; exact (hω j).1
    · simp only [hj, ↓reduceIte]; exact hδ1
  have hprod_le : ∏ j : Fin (p + 1),
      (if (j : ℕ) < k then propensityFactor P A mC S a j ω else 1) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
    · by_cases hj : (j : ℕ) < k
      · simp only [hj, ↓reduceIte]; exact hδ.le.trans (hω j).1
      · simp only [hj, ↓reduceIte]; exact zero_le_one
    · by_cases hj : (j : ℕ) < k
      · simp only [hj, ↓reduceIte]; exact (hω j).2
      · simp only [hj, ↓reduceIte]; exact le_rfl
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_ge
  exact ⟨hprod_ge, hprod_le⟩

omit [IsProbabilityMeasure P] [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)] in
private lemma measurable_lambdaProd {A : ∀ k : Fin (p + 1), Ω → α k}
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (k : ℕ) :
    Measurable (lambdaProd P A mC S a k) := by
  classical
  rw [lambdaProd_def]
  refine Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < k <;> simp only [hj, ↓reduceIte]
  exacts [((stronglyMeasurable_propensityFactor P A mC S a j).mono (hmC j)).measurable,
    measurable_const]

/-- Under strict overlap `δ > 0`, `1_{fullTrtPrefixEvent k} / lambdaProd k` is integrable (and
bounded a.e. by `(δ ^ (p + 1))⁻¹`). -/
theorem integrable_inv_lambdaProd_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) (k : ℕ) :
    Integrable (fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
      lambdaProd P A mC S a k ω) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ (fullTrtPrefixEvent A a k).indicator (fun _ ↦ (1 : ℝ))
      ω / lambdaProd P A mC S a k ω) P :=
    ((measurable_const.indicator (measurableSet_fullTrtPrefixEvent hA a k)).div
      (measurable_lambdaProd hmC S a k)).stronglyMeasurable.aestronglyMeasurable
  refine Integrable.mono' (integrable_const ((δ ^ (p + 1))⁻¹)) haesm ?_
  filter_upwards [lambdaProd_ge_of_strictOverlap hA hmC S a hδ hover k] with ω ⟨hlo, _⟩
  have hpow : 0 < δ ^ (p + 1) := pow_pos hδ _
  have hlam : 0 < lambdaProd P A mC S a k ω := lt_of_lt_of_le hpow hlo
  by_cases hω : ω ∈ fullTrtPrefixEvent A a k
  · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, one_div]
    rw [abs_inv, abs_of_pos hlam]
    exact inv_anti₀ hpow hlo
  · simp only [Set.indicator_of_notMem hω, zero_div, norm_zero]
    positivity

omit [IsProbabilityMeasure P] in
/-- Under strict overlap `δ > 0` and `MemLp Y 2 P`, every iterated regression `bSeq ... k`
belongs to `L^2(P)` (`MemLp ... 2 P`), without requiring nestedness. -/
theorem bSeq_memLp_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_Lp : MemLp Y 2 P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) :
    ∀ k : ℕ, k ≤ p + 1 → MemLp (bSeq P A Y mC S a k) 2 P := by
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkp : k = p + 1 := by omega
    simpa only [hkp, bSeq_last] using hY_Lp
  | succ d ih =>
    have hk_lt : k < p + 1 := by omega
    let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    have ih_k1 : MemLp (bSeq P A Y mC S a (k + 1)) 2 P := ih (k + 1) (by omega) (by omega)
    let E := activeStepEvent A S a kf
    have hE_ind : MemLp (E.indicator (bSeq P A Y mC S a (k + 1))) 2 P := by
      refine ih_k1.mono (ih_k1.aestronglyMeasurable.indicator (measurableSet_activeStepEvent hA S a
        kf)) (.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ E <;> simp [hω]
    have hce_Lp : MemLp (P[E.indicator (bSeq P A Y mC S a (k + 1)) | mC kf]) 2 P :=
      hE_ind.condExp (by norm_num)
    have h_aem : AEStronglyMeasurable (bSeq P A Y mC S a k) P :=
      ((stronglyMeasurable_bSeq P A Y mC S a hk_lt).mono (hmC kf)).aestronglyMeasurable
    refine (hce_Lp.const_mul δ⁻¹).mono h_aem ?_
    filter_upwards [hover kf] with ω hω
    rw [bSeq_eq_condExpOnEvent P A Y mC S a hk_lt, condExpOnEvent_apply]
    dsimp only [E, kf]
    have hv_pos : 0 < P[(activeStepEvent A S a ⟨k, hk_lt⟩).indicator (fun _ ↦ (1 : ℝ)) |
        mC ⟨k, hk_lt⟩] ω := lt_of_lt_of_le hδ hω
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hv_pos, div_eq_inv_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hω) (abs_nonneg _)

/-- Under strict overlap `δ > 0` and `MemLp Y 2 P`, every `bSeq ... k` is integrable. -/
theorem bSeq_integrable_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_Lp : MemLp Y 2 P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω)
    (k : Fin (p + 1)) :
    Integrable (bSeq P A Y mC S a k.1) P :=
  (bSeq_memLp_of_strictOverlap hA hY_Lp hmC S a hδ hover k.1 (Nat.le_of_lt k.2)).integrable
    one_le_two

omit [IsProbabilityMeasure P] in
private lemma aestronglyMeasurable_trueWeight {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {k : ℕ}
    (hk : k ≤ p + 1) :
    AEStronglyMeasurable (trueWeight P A mC S a k) P := by
  rcases k with _ | k'
  · simp only [trueWeight_zero]; exact aestronglyMeasurable_const
  · exact ((stronglyMeasurable_trueWeight (P := P) A mC S a (Nat.lt_of_succ_le hk)).mono
      (stepSigma_le hA hmC S ⟨k', Nat.lt_of_succ_le hk⟩)).aestronglyMeasurable

/-- Under strict overlap `δ > 0`, `trueWeight ... k` is a.e. non-negative and bounded above by
`(δ ^ k)⁻¹` for every `k ≤ p + 1`, without requiring nestedness. -/
theorem trueWeight_ae_nonneg_le_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) :
    ∀ k : ℕ, k ≤ p + 1 →
      ∀ᵐ ω ∂P, 0 ≤ trueWeight P A mC S a k ω ∧ trueWeight P A mC S a k ω ≤ (δ ^ k)⁻¹ := by
  intro k hk
  induction k with
  | zero =>
    filter_upwards with ω
    simp [trueWeight_zero]
  | succ k ih =>
    have hk_lt : k < p + 1 := Nat.lt_of_succ_le hk
    let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    obtain ih_k := ih (Nat.le_of_lt hk_lt)
    have h_aem : AEStronglyMeasurable (trueWeight P A mC S a k) P :=
      aestronglyMeasurable_trueWeight hA hmC S a (Nat.le_of_lt hk_lt)
    have h_int : Integrable (trueWeight P A mC S a k) P := by
      refine Integrable.mono' (integrable_const ((δ ^ k)⁻¹)) h_aem ?_
      filter_upwards [ih_k] with ω ⟨h0, hle⟩
      rwa [Real.norm_of_nonneg h0]
    have hce_nn : 0 ≤ᵐ[P] P[trueWeight P A mC S a k | mC kf] :=
      condExp_nonneg (by filter_upwards [ih_k] with ω h; exact h.1)
    have hce_le : P[trueWeight P A mC S a k | mC kf] ≤ᵐ[P] fun _ ↦ (δ ^ k)⁻¹ := by
      have hm := condExp_mono (μ := P) (m := mC kf) h_int (integrable_const ((δ ^ k)⁻¹))
        (by filter_upwards [ih_k] with ω h; exact h.2)
      simpa [condExp_const (hmC kf) ((δ ^ k)⁻¹)] using hm
    filter_upwards [hce_nn, hce_le, hover kf] with ω h0 hle hδs
    rw [trueWeight_succ P A mC S a hk_lt]
    dsimp only
    have hv_pos : 0 < P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω :=
      lt_of_lt_of_le hδ hδs
    have hind_le : (activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
      by_cases hω : ω ∈ activeStepEvent A S a kf <;> simp [hω]
    have hind_nn : 0 ≤ (activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    refine ⟨div_nonneg (mul_nonneg h0 hind_nn) hv_pos.le, ?_⟩
    calc P[trueWeight P A mC S a k | mC kf] ω *
          (activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) ω /
          P[(activeStepEvent A S a kf).indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω
        ≤ ((δ ^ k)⁻¹ * 1) / δ := by
          refine div_le_div₀ (by positivity) (mul_le_mul hle hind_le hind_nn (by positivity))
            hδ hδs
      _ = (δ ^ (k + 1))⁻¹ := by
          rw [pow_succ, mul_one, div_eq_mul_inv, mul_inv]

/-- Under strict overlap `δ > 0` and `MemLp Y 2 P`, every `trueEIFTerm` belongs to
`MemLp ... 2 P`. -/
theorem trueEIFTerm_memLp_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω)
    (t : Fin (p + 2)) :
    MemLp (trueEIFTerm P A Y mC S a chi t) 2 P := by
  have hb := bSeq_memLp_of_strictOverlap hA hY_Lp hmC S a hδ hover
  have hw := trueWeight_ae_nonneg_le_of_strictOverlap hA hmC S a hδ hover
  by_cases ht : t.1 < p + 1
  · have hdiff : MemLp (fun ω ↦ bSeq P A Y mC S a t.1 ω -
        if t.1 = 0 then chi else bSeq P A Y mC S a (t.1 - 1) ω) 2 P := by
      by_cases ht0 : t.1 = 0
      · simp only [ht0, ↓reduceIte]
        exact (hb 0 (Nat.zero_le _)).sub (memLp_const chi)
      · simp only [ht0, ↓reduceIte]
        exact (hb t.1 ht.le).sub (hb (t.1 - 1) (by omega))
    refine (hdiff.const_mul (δ ^ t.1)⁻¹).mono
      (((aestronglyMeasurable_trueWeight hA hmC S a ht.le).mul
        hdiff.aestronglyMeasurable).congr (.of_forall fun ω ↦ by
          simp [trueEIFTerm_def, ht])) ?_
    filter_upwards [hw t.1 ht.le] with ω ⟨h0, hle⟩
    rw [trueEIFTerm_def]; simp only [ht, ↓reduceIte, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg h0, abs_of_pos (inv_pos.mpr (pow_pos hδ _))]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · have htp : t.1 = p + 1 := by have := t.2; omega
    have hdiff : MemLp (fun ω ↦ Y ω - bSeq P A Y mC S a p ω) 2 P :=
      hY_Lp.sub (hb p (Nat.le_succ p))
    have haesm_diff : AEStronglyMeasurable (fun ω ↦ Y ω - bSeq P A Y mC S a p ω) P :=
      hY_meas.aestronglyMeasurable.sub
        ((stronglyMeasurable_bSeq P A Y mC S a (Nat.lt_succ_self p)).mono
          (hmC ⟨p, Nat.lt_succ_self p⟩)).aestronglyMeasurable
    refine (hdiff.const_mul (δ ^ (p + 1))⁻¹).mono
      (((aestronglyMeasurable_trueWeight hA hmC S a le_rfl).mul haesm_diff).congr
        (.of_forall fun ω ↦ by simp [trueEIFTerm_def, ht])) ?_
    filter_upwards [hw (p + 1) le_rfl] with ω ⟨h0, hle⟩
    rw [trueEIFTerm_def]; simp only [ht, ↓reduceIte, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg h0, abs_of_pos (inv_pos.mpr (pow_pos hδ _))]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Under strict overlap `δ > 0` and `MemLp Y 2 P`, every `paperEIFTerm` belongs to
`MemLp ... 2 P`. -/
theorem paperEIFTerm_memLp_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω)
    (j : Fin (p + 2)) :
    MemLp (paperEIFTerm P A Y mC S a chi j) 2 P := by
  have hb := bSeq_memLp_of_strictOverlap hA hY_Lp hmC S a hδ hover
  have haesm_w : AEStronglyMeasurable (fun ω ↦ (fullTrtPrefixEvent A a j.1).indicator
      (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mC S a j.1 ω) P :=
    ((measurable_const.indicator (measurableSet_fullTrtPrefixEvent hA a j.1)).div
      (measurable_lambdaProd hmC S a j.1)).stronglyMeasurable.aestronglyMeasurable
  have hdiff : MemLp (fun ω ↦ (if j.1 < p + 1 then bSeq P A Y mC S a j.1 ω else Y ω) -
      if j.1 = 0 then chi else bSeq P A Y mC S a (j.1 - 1) ω) 2 P := by
    have h1 : MemLp (fun ω ↦ if j.1 < p + 1 then bSeq P A Y mC S a j.1 ω else Y ω) 2 P := by
      by_cases hj : j.1 < p + 1 <;> simp only [hj, ↓reduceIte]
      exacts [hb j.1 hj.le, hY_Lp]
    have h2 : MemLp (fun ω ↦ if j.1 = 0 then chi else bSeq P A Y mC S a (j.1 - 1) ω) 2 P := by
      by_cases hj0 : j.1 = 0 <;> simp only [hj0, ↓reduceIte]
      exacts [memLp_const chi, hb (j.1 - 1) (by omega)]
    exact h1.sub h2
  have haesm_1 : AEStronglyMeasurable
      (fun ω ↦ if j.1 < p + 1 then bSeq P A Y mC S a j.1 ω else Y ω) P := by
    by_cases hj : j.1 < p + 1 <;> simp only [hj, ↓reduceIte]
    · exact ((stronglyMeasurable_bSeq P A Y mC S a hj).mono (hmC ⟨j.1, hj⟩)).aestronglyMeasurable
    · exact hY_meas.aestronglyMeasurable
  have haesm_2 : AEStronglyMeasurable
      (fun ω ↦ if j.1 = 0 then chi else bSeq P A Y mC S a (j.1 - 1) ω) P := by
    by_cases hj0 : j.1 = 0 <;> simp only [hj0, ↓reduceIte]
    · exact aestronglyMeasurable_const
    · have hj1 : j.1 - 1 < p + 1 := by have := j.2; omega
      exact ((stronglyMeasurable_bSeq P A Y mC S a hj1).mono
        (hmC ⟨j.1 - 1, hj1⟩)).aestronglyMeasurable
  refine (hdiff.const_mul (δ ^ (p + 1))⁻¹).mono
    ((haesm_w.mul (haesm_1.sub haesm_2)).congr (.of_forall fun ω ↦ by
      simp [paperEIFTerm_apply])) ?_
  filter_upwards [lambdaProd_ge_of_strictOverlap hA hmC S a hδ hover j.1] with ω ⟨hlo, _⟩
  have hpow : 0 < δ ^ (p + 1) := pow_pos hδ _
  have hlam : 0 < lambdaProd P A mC S a j.1 ω := lt_of_lt_of_le hpow hlo
  rw [paperEIFTerm_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_pos (inv_pos.mpr hpow)]
  by_cases hω : ω ∈ fullTrtPrefixEvent A a j.1
  · simp only [Set.indicator_of_mem hω, one_div]
    rw [abs_inv, abs_of_pos hlam]
    exact inv_anti₀ hpow hlo
  · simp only [Set.indicator_of_notMem hω, zero_div, abs_zero]
    positivity

omit [IsProbabilityMeasure P] [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)] in
/-- Past-treatment union monotonicity for `activeStepEvent`: any sample satisfying step `k`
under `S₁ ∪ S₂` also satisfies step `k` under `S₂`. -/
lemma activeStepEvent_union_subset_right (A : ∀ k : Fin (p + 1), Ω → α k)
    (S₁ S₂ : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    (k : Fin (p + 1)) :
    activeStepEvent A (fun j ↦ S₁ j ∪ S₂ j) a k ⊆ activeStepEvent A S₂ a k := by
  intro ω hω
  rw [mem_activeStepEvent_iff] at hω ⊢
  exact ⟨hω.1, fun j hj hjk ↦ hω.2 j (Finset.mem_union_right _ hj) hjk⟩

/-- Under strict overlap `δ > 0` for `(G, B)` and `MemLp Y 2 P`, every `inclusionResid` belongs
to `MemLp ... 2 P`. -/
theorem inclusionResid_memLp_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_Lp : MemLp Y 2 P)
    {mB mG : Fin (p + 1) → MeasurableSpace Ω} (hmB : ∀ k, mB k ≤ mΩ) (hmG : ∀ k, mG k ≤ mΩ)
    {SB SG : Fin (p + 1) → Finset (Fin (p + 1))} (a : ∀ k : Fin (p + 1), α k)
    {δ : ℝ} (hδ : 0 < δ)
    (hover_GB : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SG j ∪ SB j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mG k ⊔ mB k] ω)
    (k : Fin (p + 1)) :
    MemLp (inclusionResid P A Y mB mG SB SG a k) 2 P := by
  let mGB := fun j ↦ mG j ⊔ mB j
  let SGB := fun j ↦ SG j ∪ SB j
  have hmGB : ∀ j, mGB j ≤ mΩ := fun j ↦ sup_le (hmG j) (hmB j)
  have hover_B : ∀ r : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A SB a r).indicator (fun _ ↦ (1 : ℝ)) | mB r] ω := fun r ↦
    strictOverlap_of_le_of_subset (le_sup_right : mB r ≤ mG r ⊔ mB r) (hmGB r)
      (measurableSet_activeStepEvent hA SGB a r) (measurableSet_activeStepEvent hA SB a r)
      (activeStepEvent_union_subset_right A SG SB a r) (hover_GB r)
  have hdiff : MemLp (fun ω ↦ bSeq P A Y mGB SGB a k.1 ω - bSeq P A Y mB SB a k.1 ω) 2 P :=
    (bSeq_memLp_of_strictOverlap hA hY_Lp hmGB SGB a hδ hover_GB k.1 k.2.le).sub
      (bSeq_memLp_of_strictOverlap hA hY_Lp hmB SB a hδ hover_B k.1 k.2.le)
  have haesm_R : AEStronglyMeasurable (inclusionResid P A Y mB mG SB SG a k) P := by
    rw [inclusionResid_def]
    refine (((((measurable_const.indicator (measurableSet_fullTrtPrefixEvent hA a k.1)).div
      (measurable_lambdaProd hmB SB a k.1)).mul (((measurable_const.indicator
      ((hA k) (measurableSet_singleton (a k)))).div
      ((stronglyMeasurable_propensityFactor P A mB SB a k).mono (hmB k)).measurable).sub
      measurable_const)).mul (((stronglyMeasurable_bSeq P A Y mGB SGB a k.2).mono
      (hmGB k)).measurable.sub ((stronglyMeasurable_bSeq P A Y mB SB a k.2).mono
      (hmB k)).measurable))).stronglyMeasurable.aestronglyMeasurable
  have hbound : 0 ≤ (δ ^ (p + 1))⁻¹ * (δ⁻¹ + 1) := by positivity
  refine (hdiff.const_mul ((δ ^ (p + 1))⁻¹ * (δ⁻¹ + 1))).mono haesm_R ?_
  filter_upwards [lambdaProd_ge_of_strictOverlap hA hmB SB a hδ hover_B k.1,
    propensityFactor_ge_of_strictOverlap hA hmB SB a hδ hover_B k] with ω ⟨hlam_lo, _⟩ ⟨hpi_lo, _⟩
  have hpow : 0 < δ ^ (p + 1) := pow_pos hδ _
  have hlam : 0 < lambdaProd P A mB SB a k.1 ω := lt_of_lt_of_le hpow hlam_lo
  have hpi : 0 < propensityFactor P A mB SB a k ω := lt_of_lt_of_le hδ hpi_lo
  have h1 : |((fullTrtPrefixEvent A a k.1).indicator (fun _ ↦ (1 : ℝ)) ω /
      lambdaProd P A mB SB a k.1 ω)| ≤ (δ ^ (p + 1))⁻¹ := by
    by_cases hω : ω ∈ fullTrtPrefixEvent A a k.1
    · simp only [Set.indicator_of_mem hω, one_div]
      rw [abs_inv, abs_of_pos hlam]
      exact inv_anti₀ hpow hlam_lo
    · simp only [Set.indicator_of_notMem hω, zero_div, abs_zero]; positivity
  have h2 : |(({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
      propensityFactor P A mB SB a k ω) - 1)| ≤ δ⁻¹ + 1 := by
    calc |({ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
            propensityFactor P A mB SB a k ω) - 1|
        ≤ |{ω' | A k ω' = a k}.indicator (fun _ ↦ (1 : ℝ)) ω /
            propensityFactor P A mB SB a k ω| + |1| := abs_sub _ _
      _ ≤ δ⁻¹ + 1 := by
          rw [abs_one, add_le_add_iff_right]
          by_cases hω : ω ∈ ({ω' | A k ω' = a k} : Set Ω)
          · simp only [Set.indicator_of_mem hω, one_div]
            rw [abs_inv, abs_of_pos hpi]
            exact inv_anti₀ hδ hpi_lo
          · simp only [Set.indicator_of_notMem hω, zero_div, abs_zero]; positivity
  rw [inclusionResid_apply, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hbound]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
    (abs_nonneg _)

end StrictOverlapL2

end Papers.arxiv_2410_01000
