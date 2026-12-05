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

public import Papers.arxiv_2410_01000.StrictOverlap
public import Papers.arxiv_2410_01000.ExclusionVariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance

/-!
# Adjustment-Set Efficiency Comparison Theorem (Theorem 4.3)

Formalization under standard Lean axioms of the main longitudinal adjustment-set comparison theorem
(`\label{theorem:1}`, Theorem 4.3 of `arXiv:2410.01000v2`) and the universal Riesz-weight
$g$-formula sufficiency transfer (`integral_trueWeight_mul_Y_eq_gFormulaMean`,
`isSufficientDfn2GFormula_of_theorem43`).

## Main declarations

- `Papers.«arxiv-2410.01000».integral_trueWeight_mul_Y_eq_gFormulaMean`
- `Papers.«arxiv-2410.01000».isSufficientDfn2GFormula_of_theorem43`
- `Papers.«arxiv-2410.01000».theorem4_3_trueEIF_contrast_variance_of_nested`,
  `Papers.«arxiv-2410.01000».theorem4_3_trueEIF_contrast_variance_of_nested_of_strictOverlap`
- `Papers.«arxiv-2410.01000».theorem4_3_trueEIF_contrast_variance_of_nestedB_historyIndep`,
  `Papers.«arxiv-2410.01000».theorem4_3_trueEIF_contrast_variance_of_nestedB_histIndep_overlap`
- `Papers.«arxiv-2410.01000».theorem4_3_paperEIF_contrast_variance_of_nested`,
  `Papers.«arxiv-2410.01000».theorem4_3_paperEIF_variance_of_nested`
- `Papers.«arxiv-2410.01000».theorem4_3_trueEIF_variance_of_nested_of_strictOverlap`,
  `Papers.«arxiv-2410.01000».theorem4_3_trueEIF_variance_of_nestedB_histIndep_overlap`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Section 4:
- Theorem 4.3 (`\label{theorem:1}`): `isSufficientDfn2GFormula_of_theorem43` and `theorem4_3_*`.
  In `Main.tex`, Theorem 4.3 applies the naive nested `paperEIF` formula even to non-nested target
  sets `G` (such as Example 1 Set 14 and Example 2 Set 24) and omits history-independence
  hypotheses when `(G, B)` is non-nested (such as Example 2 Set 1 vs Set 24). Here we prove the
  repaired comparison theorems universally for `trueEIF`, together with the nested `paperEIF`
  specialization (`theorem4_3_paperEIF_contrast_variance_of_nested`,
  `theorem4_3_paperEIF_variance_of_nested`).
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory

section ComparisonTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℕ} {α : Fin (p + 1) → Type*} [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)]

omit [IsProbabilityMeasure P] [∀ k, MeasurableSpace (α k)]
  [∀ k, DiscreteMeasurableSpace (α k)] in
private lemma contrastEIF_congr_ae {ι : Type*} [Fintype ι] (c : ι → ℝ) {f g : ι → Ω → ℝ}
    (h : ∀ i, f i =ᵐ[P] g i) : contrastEIF c f =ᵐ[P] contrastEIF c g := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  simp only [contrastEIF_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]

private lemma strictOverlap_pair_of_union {ι : Type*} {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω}
    (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ) {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))}
    (a : ι → (∀ k : Fin (p + 1), α k)) {δ : ℝ}
    (hover₁₂ : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    (∀ i k, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A SZ₁ (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mZ₁ k] ω) ∧
      (∀ i k, ∀ᵐ ω ∂P,
        δ ≤ P[(activeStepEvent A SZ₂ (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mZ₂ k] ω) :=
  ⟨fun i k ↦ strictOverlap_of_le_of_subset (le_sup_right : mZ₁ k ≤ mZ₂ k ⊔ mZ₁ k)
      (sup_le (hm₂ k) (hm₁ k))
      (measurableSet_activeStepEvent hA (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k)
      (measurableSet_activeStepEvent hA SZ₁ (a i) k)
      (activeStepEvent_union_subset_right A SZ₂ SZ₁ (a i) k) (hover₁₂ i k),
    fun i k ↦ strictOverlap_of_exclusion hA hm₁ hm₂ (a i) (hover₁₂ i) k⟩

/-- **Universal Riesz-weight identification of `gFormulaMean`**: for an arbitrary (possibly
non-nested) adjustment family `(mC, S)` under strict overlap `δ > 0` and `MemLp Y 2 P`,
`∫ trueWeight (p + 1) * Y dP = gFormulaMean P A Y mC S a`. -/
theorem integral_trueWeight_mul_Y_eq_gFormulaMean {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_Lp : MemLp Y 2 P)
    {mC : Fin (p + 1) → MeasurableSpace Ω} (hmC : ∀ k, mC k ≤ mΩ)
    (S : Fin (p + 1) → Finset (Fin (p + 1))) (a : ∀ k : Fin (p + 1), α k)
    {δ : ℝ} (hδ : 0 < δ)
    (hover : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A S a k).indicator (fun _ ↦ (1 : ℝ)) | mC k] ω) :
    ∫ ω, trueWeight P A mC S a (p + 1) ω * Y ω ∂P = gFormulaMean P A Y mC S a := by
  have hb := bSeq_memLp_of_strictOverlap hA hY_Lp hmC S a hδ hover
  have hw := trueWeight_ae_nonneg_le_of_strictOverlap hA hmC S a hδ hover
  have haesm_w : ∀ k : ℕ, k ≤ p + 1 → AEStronglyMeasurable (trueWeight P A mC S a k) P := by
    intro k hk
    rcases k with _ | k'
    · simp only [trueWeight_zero]; exact aestronglyMeasurable_const
    · exact ((stronglyMeasurable_trueWeight (P := P) A mC S a (Nat.lt_of_succ_le hk)).mono
        (stepSigma_le hA hmC S ⟨k', Nat.lt_of_succ_le hk⟩)).aestronglyMeasurable
  have hw_int : ∀ k : ℕ, k ≤ p + 1 → Integrable (trueWeight P A mC S a k) P := fun k hk ↦
    Integrable.mono' (integrable_const ((δ ^ k)⁻¹)) (haesm_w k hk) (by
      filter_upwards [hw k hk] with ω ⟨h0, hle⟩; rwa [Real.norm_of_nonneg h0])
  have hwb_int : ∀ k : ℕ, k ≤ p + 1 →
      Integrable (fun ω ↦ trueWeight P A mC S a k ω * bSeq P A Y mC S a k ω) P := fun k hk ↦
    Integrable.mono' (((hb k hk).integrable one_le_two).norm.const_mul (δ ^ k)⁻¹)
      ((haesm_w k hk).mul (hb k hk).aestronglyMeasurable) (by
        filter_upwards [hw k hk] with ω ⟨h0, hle⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  suffices hstep : ∀ k : ℕ, k ≤ p + 1 →
      ∫ ω, trueWeight P A mC S a k ω * bSeq P A Y mC S a k ω ∂P = gFormulaMean P A Y mC S a by
    simpa [bSeq_last] using hstep (p + 1) le_rfl
  intro k hk
  induction k with
  | zero =>
    simp [trueWeight_zero, gFormulaMean_def]
  | succ k ih =>
    have hk_lt : k < p + 1 := Nat.lt_of_succ_le hk
    let kf : Fin (p + 1) := ⟨k, hk_lt⟩
    let E := activeStepEvent A S a kf
    let w_k := trueWeight P A mC S a k
    let b_k := bSeq P A Y mC S a k
    let b_k1 := bSeq P A Y mC S a (k + 1)
    let q : Ω → ℝ := fun ω ↦
      P[w_k | mC kf] ω / P[E.indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω
    have hq_sm : StronglyMeasurable[mC kf] q :=
      (stronglyMeasurable_condExp.measurable.div
        stronglyMeasurable_condExp.measurable).stronglyMeasurable
    have hE_ind_int : Integrable (E.indicator b_k1) P :=
      ((hb (k + 1) hk).integrable one_le_two).indicator (measurableSet_activeStepEvent hA S a kf)
    have hprod_eq : (fun ω ↦ trueWeight P A mC S a (k + 1) ω * b_k1 ω) =
        q * E.indicator b_k1 := by
      ext ω
      rw [trueWeight_succ P A mC S a hk_lt, Pi.mul_apply]
      dsimp only [q, E, kf, w_k, b_k1]
      by_cases hω : ω ∈ activeStepEvent A S a ⟨k, hk_lt⟩
      · simp only [Set.indicator_of_mem hω]; ring
      · simp [Set.indicator_of_notMem hω]
    have hpull_q : P[q * E.indicator b_k1 | mC kf] =ᵐ[P] q * P[E.indicator b_k1 | mC kf] :=
      condExp_mul_of_stronglyMeasurable_left hq_sm (hprod_eq ▸ hwb_int (k + 1) hk) hE_ind_int
    have hpull_b : P[w_k * b_k | mC kf] =ᵐ[P] P[w_k | mC kf] * b_k :=
      condExp_mul_of_stronglyMeasurable_right (stronglyMeasurable_bSeq P A Y mC S a hk_lt)
        (hwb_int k (Nat.le_of_lt hk_lt)) (hw_int k (Nat.le_of_lt hk_lt))
    have hce_eq : P[q * E.indicator b_k1 | mC kf] =ᵐ[P] P[w_k * b_k | mC kf] := by
      filter_upwards [hpull_q, hpull_b, hover kf] with ω hl hr hδs
      have hv_ne : P[E.indicator (fun _ ↦ (1 : ℝ)) | mC kf] ω ≠ 0 :=
        (lt_of_lt_of_le hδ hδs).ne'
      rw [hl, hr, Pi.mul_apply, Pi.mul_apply]
      dsimp only [q, E, b_k, b_k1]
      rw [bSeq_eq_condExpOnEvent P A Y mC S a hk_lt, condExpOnEvent_apply]
      dsimp only [kf]
      field_simp [hv_ne]
    calc ∫ ω, trueWeight P A mC S a (k + 1) ω * b_k1 ω ∂P
        = ∫ ω, (q * E.indicator b_k1) ω ∂P := by rw [hprod_eq]
      _ = ∫ ω, P[q * E.indicator b_k1 | mC kf] ω ∂P := (integral_condExp (hmC kf)).symm
      _ = ∫ ω, P[w_k * b_k | mC kf] ω ∂P := integral_congr_ae hce_eq
      _ = ∫ ω, (w_k * b_k) ω ∂P := integral_condExp (hmC kf)
      _ = gFormulaMean P A Y mC S a := ih (Nat.le_of_lt hk_lt)

/-- **Definition 2 $g$-formula sufficiency transfer in Theorem 4.3** (requiring only `Z₁` nested,
so `(Z₁, Z₂)` and `Z₂` may be non-nested): if `Z₁` is sufficient and satisfies the Theorem 4.3
inclusion and exclusion conditional independences under strict overlap on `(Z₁, Z₂)`, then `Z₂`
is also Definition 2 $g$-formula sufficient. -/
theorem isSufficientDfn2GFormula_of_theorem43 {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    (Ycf : (∀ k : Fin (p + 1), α k) → Ω → ℝ)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k) P)
    (hSuff₁ : IsSufficientDfn2GFormula P A Y Ycf mZ₁ SZ₁)
    {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ a : ∀ k : Fin (p + 1), α k, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    IsSufficientDfn2GFormula P A Y Ycf mZ₂ SZ₂ := by
  let m₁₂ := fun j ↦ mZ₂ j ⊔ mZ₁ j
  let S₁₂ := fun j ↦ SZ₂ j ∪ SZ₁ j
  have hm₁₂ : ∀ j, m₁₂ j ≤ mΩ := fun j ↦ sup_le (hm₂ j) (hm₁ j)
  have hover₁ : ∀ a k, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A SZ₁ a k).indicator (fun _ ↦ (1 : ℝ)) | mZ₁ k] ω := fun a k ↦
    strictOverlap_of_le_of_subset (le_sup_right : mZ₁ k ≤ mZ₂ k ⊔ mZ₁ k) (hm₁₂ k)
      (measurableSet_activeStepEvent hA S₁₂ a k) (measurableSet_activeStepEvent hA SZ₁ a k)
      (activeStepEvent_union_subset_right A SZ₂ SZ₁ a k) (hover₁₂ a k)
  have hover₂ : ∀ a k, ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A SZ₂ a k).indicator (fun _ ↦ (1 : ℝ)) | mZ₂ k] ω := fun a k ↦
    strictOverlap_of_exclusion hA hm₁ hm₂ a (hover₁₂ a) k
  have hSuff₁₂ : IsSufficientDfn2GFormula P A Y Ycf m₁₂ S₁₂ := by
    rw [isSufficientDfn2GFormula_def] at hSuff₁ ⊢
    intro a
    have hw_ae := trueWeight_ae_eq_of_inclusion_of_nestedB hA hm₁ hm₂ hnest₁ hCI_incl a
      (fun k ↦ positivity_of_strictOverlap m₁₂ S₁₂ a hδ (hover₁₂ a) k)
      (fun k ↦ integrable_inv_lambdaProd_of_strictOverlap hA hm₁ SZ₁ a hδ (hover₁ a) k.1)
      (p + 1) le_rfl
    rw [← integral_trueWeight_mul_Y_eq_gFormulaMean hA hY_Lp hm₁₂ S₁₂ a hδ (hover₁₂ a),
      integral_congr_ae (by filter_upwards [hw_ae] with ω hω; exact congrArg (· * Y ω) hω),
      integral_trueWeight_mul_Y_eq_gFormulaMean hA hY_Lp hm₁ SZ₁ a hδ (hover₁ a)]
    exact hSuff₁ a
  exact isSufficientDfn2GFormula_of_exclusion hA hY_meas (hY_Lp.integrable one_le_two) Ycf hm₁ hm₂
    hCI_Y hCI_step hSuff₁₂ (fun a k ↦ bSeq_integrable_of_strictOverlap hA hY_Lp hm₂ SZ₂ a hδ
      (hover₂ a) k) (fun a k ↦ positivity_of_strictOverlap m₁₂ S₁₂ a hδ (hover₁₂ a) k)

/-- **Theorem 4.3 (`\label{theorem:1}`, contrast `trueEIF` variance comparison under nested `Z₁` and
`(Z₁, Z₂)`)**: if `Z₁` and `(Z₁, Z₂)` are nested and satisfy the inclusion and exclusion
conditional-independence conditions, then `Var(contrastEIF Z₂) ≤ Var(contrastEIF Z₁)` for any
possibly non-nested `Z₂`. -/
theorem theorem4_3_trueEIF_contrast_variance_of_nested {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hnest₁₂ : IsNestedAdjSet (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j))
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hb₂_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mZ₂ SZ₂ (a i) k.1) P)
    (hpos₁₂ : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mZ₂ k ⊔ mZ₁ k] ω ≠ 0)
    (hint_lam₁ : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A (a i)
      k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mZ₁ SZ₁ (a i) k.1 ω) P)
    (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mZ₂ r ⊔ mZ₁ r)
      (fun r ↦ SZ₂ r ∪ SZ₁ r) (a i) (chi i) j) 2 P)
    (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mZ₁ mZ₂ SZ₁ SZ₂ (a i) k) 2 P)
    (hmem₁₂ : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₂ SZ₂ (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₁ SZ₁ (a i) (chi i)) :=
  (lemma4_2_trueEIF_contrast_variance hA hY_meas hY_int hm₁ hm₂ hnest₁₂ hCI_Y hCI_step c a chi
      hb₂_int hpos₁₂ hmem₁₂).trans
    (lemma4_1_trueEIF_contrast_variance_of_nested c hA Y hm₁ hm₂ hnest₁ hnest₁₂ hCI_incl a chi
      hpos₁₂ hint_lam₁ hTerm_Lp hR_Lp)

/-- Strict-overlap packaging of `theorem4_3_trueEIF_contrast_variance_of_nested`. -/
theorem theorem4_3_trueEIF_contrast_variance_of_nested_of_strictOverlap {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hnest₁₂ : IsNestedAdjSet (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j))
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₂ SZ₂ (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₁ SZ₁ (a i) (chi i)) := by
  obtain ⟨hover₁, hover₂⟩ := strictOverlap_pair_of_union hA hm₁ hm₂ a hover₁₂
  exact theorem4_3_trueEIF_contrast_variance_of_nested c hA hY_meas (hY_Lp.integrable one_le_two)
    hm₁ hm₂ hnest₁ hnest₁₂ hCI_incl hCI_Y hCI_step a chi
    (fun i k ↦ bSeq_integrable_of_strictOverlap hA hY_Lp hm₂ SZ₂ (a i) hδ (hover₂ i) k)
    (fun i k ↦ positivity_of_strictOverlap (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j)
      (a i) hδ (hover₁₂ i) k)
    (fun i k ↦ integrable_inv_lambdaProd_of_strictOverlap hA hm₁ SZ₁ (a i) hδ (hover₁ i) k.1)
    (fun i j ↦ paperEIFTerm_memLp_of_strictOverlap hA hY_meas hY_Lp
      (fun j ↦ sup_le (hm₂ j) (hm₁ j)) (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) (chi i) hδ (hover₁₂ i) j)
    (fun i k ↦ inclusionResid_memLp_of_strictOverlap hA hY_Lp hm₁ hm₂ (a i) hδ (hover₁₂ i) k)
    (fun i t ↦ trueEIFTerm_memLp_of_strictOverlap hA hY_meas hY_Lp
      (fun j ↦ sup_le (hm₂ j) (hm₁ j)) (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) (chi i) hδ (hover₁₂ i) t)

/-- **Theorem 4.3 (`\label{theorem:1}`, general `trueEIF` contrast variance comparison with nested
`Z₁` and potentially non-nested `(Z₁, Z₂)` and `Z₂`)**: adds the exact history-independence
hypotheses required when `(Z₁, Z₂)` is non-nested. -/
theorem theorem4_3_trueEIF_contrast_variance_of_nestedB_historyIndep {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_int : Integrable Y P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y12_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance)
      (⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
        stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_b12_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1), SubsigmaCondIndep
      (stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) k)
      (mZ₂ ⟨k.1 + 1, hk⟩ ⊔ mZ₁ ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k),
        stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_Y2_hist : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩ ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_step2_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k ⊔ ⨆ (r : Fin (p + 1)) (_ : r < k),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hstep_incl : ∀ i : ι, ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k.1 =ᵐ[P] bSeq P A Y mZ₁ SZ₁ (a i) k.1) ∨
      SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k) (MeasurableSpace.comap (A k) inferInstance)
        (adjSigma A mZ₂ SZ₂ k ⊔ ⨆ (j : Fin (p + 1)) (_ : j < k),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) j) P)
    (hb₂_int : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (bSeq P A Y mZ₂ SZ₂ (a i) k.1) P)
    (hpos₁₂ : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P, P[(activeStepEvent A
      (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) | mZ₂ k ⊔ mZ₁ k] ω ≠ 0)
    (hint_lam₁ : ∀ i : ι, ∀ k : Fin (p + 1), Integrable (fun ω ↦ (fullTrtPrefixEvent A (a i)
      k.1).indicator (fun _ ↦ (1 : ℝ)) ω / lambdaProd P A mZ₁ SZ₁ (a i) k.1 ω) P)
    (hTerm_Lp : ∀ i : ι, ∀ j : Fin (p + 2), MemLp (paperEIFTerm P A Y (fun r ↦ mZ₂ r ⊔ mZ₁ r)
      (fun r ↦ SZ₂ r ∪ SZ₁ r) (a i) (chi i) j) 2 P)
    (hR_Lp : ∀ i : ι, ∀ k : Fin (p + 1), MemLp (inclusionResid P A Y mZ₁ mZ₂ SZ₁ SZ₂ (a i) k) 2 P)
    (hmem₁₂ : ∀ i : ι, ∀ t : Fin (p + 2), MemLp (trueEIFTerm P A Y (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) (chi i) t) 2 P) :
    asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₂ SZ₂ (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₁ SZ₁ (a i) (chi i)) :=
  (lemma4_2_trueEIF_contrast_variance_of_historyIndep hA hY_meas hY_int hm₁ hm₂ hCI_Y2_hist
      hCI_step2_hist c a chi hb₂_int hpos₁₂ hmem₁₂).trans
    (lemma4_1_trueEIF_contrast_variance_of_nestedB_historyIndep c hA hY_meas hm₁ hm₂ hnest₁
      hCI_incl hCI_Y12_hist hCI_b12_hist a chi hstep_incl hpos₁₂ hint_lam₁ hTerm_Lp hR_Lp)

/-- Strict-overlap packaging of `theorem4_3_trueEIF_contrast_variance_of_nestedB_historyIndep`. -/
theorem theorem4_3_trueEIF_contrast_variance_of_nestedB_histIndep_overlap
    {ι : Type*} [Fintype ι] (c : ι → ℝ) {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y12_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance)
      (⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
        stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_b12_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1), SubsigmaCondIndep
      (stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) k)
      (mZ₂ ⟨k.1 + 1, hk⟩ ⊔ mZ₁ ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k),
        stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_Y2_hist : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩ ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_step2_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k ⊔ ⨆ (r : Fin (p + 1)) (_ : r < k),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ)
    (hstep_incl : ∀ i : ι, ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k.1 =ᵐ[P] bSeq P A Y mZ₁ SZ₁ (a i) k.1) ∨
      SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k) (MeasurableSpace.comap (A k) inferInstance)
        (adjSigma A mZ₂ SZ₂ k ⊔ ⨆ (j : Fin (p + 1)) (_ : j < k),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) j) P)
    {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₂ SZ₂ (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ trueEIF P A Y mZ₁ SZ₁ (a i) (chi i)) := by
  obtain ⟨hover₁, hover₂⟩ := strictOverlap_pair_of_union hA hm₁ hm₂ a hover₁₂
  exact theorem4_3_trueEIF_contrast_variance_of_nestedB_historyIndep c hA hY_meas
    (hY_Lp.integrable one_le_two) hm₁ hm₂ hnest₁ hCI_incl hCI_Y12_hist hCI_b12_hist
    hCI_Y2_hist hCI_step2_hist a chi hstep_incl
    (fun i k ↦ bSeq_integrable_of_strictOverlap hA hY_Lp hm₂ SZ₂ (a i) hδ (hover₂ i) k)
    (fun i k ↦ positivity_of_strictOverlap (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j)
      (a i) hδ (hover₁₂ i) k)
    (fun i k ↦ integrable_inv_lambdaProd_of_strictOverlap hA hm₁ SZ₁ (a i) hδ (hover₁ i) k.1)
    (fun i j ↦ paperEIFTerm_memLp_of_strictOverlap hA hY_meas hY_Lp
      (fun j ↦ sup_le (hm₂ j) (hm₁ j)) (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) (chi i) hδ (hover₁₂ i) j)
    (fun i k ↦ inclusionResid_memLp_of_strictOverlap hA hY_Lp hm₁ hm₂ (a i) hδ (hover₁₂ i) k)
    (fun i t ↦ trueEIFTerm_memLp_of_strictOverlap hA hY_meas hY_Lp
      (fun j ↦ sup_le (hm₂ j) (hm₁ j)) (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) (chi i) hδ (hover₁₂ i) t)

/-- **Theorem 4.3 (`\label{theorem:1}`, nested `paperEIF` contrast specialization)**: when `Z₁`,
`Z₂`, and `(Z₁, Z₂)` are all nested, `Var(contrastEIF (paperEIF Z₂)) ≤
Var(contrastEIF (paperEIF Z₁))`. -/
theorem theorem4_3_paperEIF_contrast_variance_of_nested {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hnest₂ : IsNestedAdjSet mZ₂ SZ₂)
    (hnest₁₂ : IsNestedAdjSet (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j))
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k) P)
    (a : ι → (∀ k : Fin (p + 1), α k)) (chi : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ i : ι, ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) (a i) k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    asymptoticVariance P (contrastEIF c fun i ↦ paperEIF P A Y mZ₂ SZ₂ (a i) (chi i)) ≤
      asymptoticVariance P (contrastEIF c fun i ↦ paperEIF P A Y mZ₁ SZ₁ (a i) (chi i)) := by
  obtain ⟨hover₁, hover₂⟩ := strictOverlap_pair_of_union hA hm₁ hm₂ a hover₁₂
  have h₁ := contrastEIF_congr_ae c fun i ↦ hnest₁.trueEIF_ae_eq_paperEIF hA Y (a i) (chi i)
    (fun k ↦ positivity_of_strictOverlap mZ₁ SZ₁ (a i) hδ (hover₁ i) k)
    (fun k ↦ integrable_inv_lambdaProd_of_strictOverlap hA hm₁ SZ₁ (a i) hδ (hover₁ i) k.1)
  have h₂ := contrastEIF_congr_ae c fun i ↦ hnest₂.trueEIF_ae_eq_paperEIF hA Y (a i) (chi i)
    (fun k ↦ positivity_of_strictOverlap mZ₂ SZ₂ (a i) hδ (hover₂ i) k)
    (fun k ↦ integrable_inv_lambdaProd_of_strictOverlap hA hm₂ SZ₂ (a i) hδ (hover₂ i) k.1)
  rw [asymptoticVariance_def, asymptoticVariance_def, ← variance_congr h₁, ← variance_congr h₂,
    ← asymptoticVariance_def, ← asymptoticVariance_def]
  exact theorem4_3_trueEIF_contrast_variance_of_nested_of_strictOverlap c hA hY_meas hY_Lp hm₁ hm₂
    hnest₁ hnest₁₂ hCI_incl hCI_Y hCI_step a chi hδ hover₁₂

/-- **Theorem 4.3 (`\label{theorem:1}`, single-regime `paperEIF` specialization)** when `Z₁`,
`Z₂`, and `(Z₁, Z₂)` are all nested. -/
theorem theorem4_3_paperEIF_variance_of_nested {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hnest₂ : IsNestedAdjSet mZ₂ SZ₂)
    (hnest₁₂ : IsNestedAdjSet (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j))
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    asymptoticVariance P (paperEIF P A Y mZ₂ SZ₂ a chi) ≤
      asymptoticVariance P (paperEIF P A Y mZ₁ SZ₁ a chi) := by
  have h := theorem4_3_paperEIF_contrast_variance_of_nested (ι := Unit) (fun _ ↦ 1) hA hY_meas
    hY_Lp hm₁ hm₂ hnest₁ hnest₂ hnest₁₂ hCI_incl hCI_Y hCI_step (fun _ ↦ a) (fun _ ↦ chi) hδ
    (fun _ ↦ hover₁₂)
  have hunit : ∀ ψ : Ω → ℝ, contrastEIF (ι := Unit) (fun _ ↦ 1) (fun _ ↦ ψ) = ψ := fun ψ ↦ by
    ext ω; simp [contrastEIF_apply]
  simpa only [hunit] using h

/-- Single-regime `trueEIF` specialization of `theorem4_3_trueEIF_contrast_variance_of_nested`. -/
theorem theorem4_3_trueEIF_variance_of_nested_of_strictOverlap {A : ∀ k : Fin (p + 1), Ω → α k}
    (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hnest₁₂ : IsNestedAdjSet (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j))
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩) P)
    (hCI_step : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    asymptoticVariance P (trueEIF P A Y mZ₂ SZ₂ a chi) ≤
      asymptoticVariance P (trueEIF P A Y mZ₁ SZ₁ a chi) := by
  have h := theorem4_3_trueEIF_contrast_variance_of_nested_of_strictOverlap (ι := Unit) (fun _ ↦ 1)
    hA hY_meas hY_Lp hm₁ hm₂ hnest₁ hnest₁₂ hCI_incl hCI_Y hCI_step (fun _ ↦ a) (fun _ ↦ chi) hδ
    (fun _ ↦ hover₁₂)
  have hunit : ∀ ψ : Ω → ℝ, contrastEIF (ι := Unit) (fun _ ↦ 1) (fun _ ↦ ψ) = ψ := fun ψ ↦ by
    ext ω; simp [contrastEIF_apply]
  simpa only [hunit] using h

/-- Single-regime `trueEIF` specialization of
`theorem4_3_trueEIF_contrast_variance_of_nestedB_histIndep_overlap`. -/
theorem theorem4_3_trueEIF_variance_of_nestedB_histIndep_overlap
    {A : ∀ k : Fin (p + 1), Ω → α k} (hA : ∀ k, Measurable (A k)) {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_Lp : MemLp Y 2 P)
    {mZ₁ mZ₂ : Fin (p + 1) → MeasurableSpace Ω} (hm₁ : ∀ k, mZ₁ k ≤ mΩ) (hm₂ : ∀ k, mZ₂ k ≤ mΩ)
    {SZ₁ SZ₂ : Fin (p + 1) → Finset (Fin (p + 1))} (hnest₁ : IsNestedAdjSet mZ₁ SZ₁)
    (hCI_incl : ∀ k : Fin (p + 1), SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k)
      (MeasurableSpace.comap (A k) inferInstance) (adjSigma A mZ₂ SZ₂ k) P)
    (hCI_Y12_hist : SubsigmaCondIndep (stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) ⟨p, Nat.lt_succ_self p⟩) (MeasurableSpace.comap Y inferInstance)
      (⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
        stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_b12_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1), SubsigmaCondIndep
      (stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) k)
      (mZ₂ ⟨k.1 + 1, hk⟩ ⊔ mZ₁ ⟨k.1 + 1, hk⟩) (⨆ (r : Fin (p + 1)) (_ : r < k),
        stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_Y2_hist : SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ ⟨p, Nat.lt_succ_self p⟩)
      (MeasurableSpace.comap Y inferInstance) (adjSigma A mZ₁ SZ₁ ⟨p, Nat.lt_succ_self p⟩ ⊔
        ⨆ (r : Fin (p + 1)) (_ : r < ⟨p, Nat.lt_succ_self p⟩),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (hCI_step2_hist : ∀ (k : Fin (p + 1)) (hk : k.1 + 1 < p + 1),
      SubsigmaCondIndep (stepSigma A mZ₂ SZ₂ k) (adjSigma A mZ₂ SZ₂ ⟨k.1 + 1, hk⟩)
        (adjSigma A mZ₁ SZ₁ k ⊔ ⨆ (r : Fin (p + 1)) (_ : r < k),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) r) P)
    (a : ∀ k : Fin (p + 1), α k) (chi : ℝ)
    (hstep_incl : ∀ k : Fin (p + 1), (bSeq P A Y (fun j ↦ mZ₂ j ⊔ mZ₁ j)
      (fun j ↦ SZ₂ j ∪ SZ₁ j) a k.1 =ᵐ[P] bSeq P A Y mZ₁ SZ₁ a k.1) ∨
      SubsigmaCondIndep (adjSigma A mZ₁ SZ₁ k) (MeasurableSpace.comap (A k) inferInstance)
        (adjSigma A mZ₂ SZ₂ k ⊔ ⨆ (j : Fin (p + 1)) (_ : j < k),
          stepSigma A (fun j ↦ mZ₂ j ⊔ mZ₁ j) (fun j ↦ SZ₂ j ∪ SZ₁ j) j) P)
    {δ : ℝ} (hδ : 0 < δ)
    (hover₁₂ : ∀ k : Fin (p + 1), ∀ᵐ ω ∂P,
      δ ≤ P[(activeStepEvent A (fun j ↦ SZ₂ j ∪ SZ₁ j) a k).indicator (fun _ ↦ (1 : ℝ)) |
        mZ₂ k ⊔ mZ₁ k] ω) :
    asymptoticVariance P (trueEIF P A Y mZ₂ SZ₂ a chi) ≤
      asymptoticVariance P (trueEIF P A Y mZ₁ SZ₁ a chi) := by
  have h := theorem4_3_trueEIF_contrast_variance_of_nestedB_histIndep_overlap (ι := Unit)
    (fun _ ↦ 1) hA hY_meas hY_Lp hm₁ hm₂ hnest₁ hCI_incl hCI_Y12_hist hCI_b12_hist hCI_Y2_hist
    hCI_step2_hist (fun _ ↦ a) (fun _ ↦ chi) (fun _ ↦ hstep_incl) hδ (fun _ ↦ hover₁₂)
  have hunit : ∀ ψ : Ω → ℝ, contrastEIF (ι := Unit) (fun _ ↦ 1) (fun _ ↦ ψ) = ψ := fun ψ ↦ by
    ext ω; simp [contrastEIF_apply]
  simpa only [hunit] using h

end ComparisonTheorem

end Papers.arxiv_2410_01000
