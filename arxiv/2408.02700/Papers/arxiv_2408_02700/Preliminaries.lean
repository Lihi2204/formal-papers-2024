module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Irina Georgescu, "Inventory problems and the parametric measure m_λ", arXiv:2408.02700,
https://arxiv.org/abs/2408.02700. Original paper copyright (c) 2024 Irina Georgescu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_02700/README.md. -/

public import PaperLib.Probability.Possibility.Trapezoidal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Preliminaries and Parametric Expectations (`arXiv:2408.02700`, Sections 2–3)

This module formalizes Sections 2 and 3 of Irina Georgescu, *Inventory problems and the parametric
measure $m_\lambda$* (`arXiv:2408.02700`, `manuscript.tex`),
specializing the reusable possibility-theoretic and Choquet-expectation foundations of
`PaperLib.Probability.Possibility` to the paper's setting $X \subseteq \mathbb{R}$ and
recording compiling counterexamples on genuine possibility spaces for the statement discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2408_02700.isCompletePossibilityMeasure_ofDistribution_real`,
  `Papers.arxiv_2408_02700.necessity_ofDistribution_eq_one_sub_sSup_compl`,
  `Papers.arxiv_2408_02700.parametricMeasure_ofDistribution_eq_compl`,
  `Papers.arxiv_2408_02700.credibility_ofDistribution_eq_half`: Section 2 distribution-induced
  possibility, complement-dual necessity, Yang–Iwamura $m_\lambda$, and Liu credibility formulas on
  subsets of $\mathbb{R}$.
- `Papers.arxiv_2408_02700.not_necessity_ofDistribution_eq_sInf_self`,
  `Papers.arxiv_2408_02700.not_necessity_fuzzyVar_eq_sInf_self`: counterexamples showing
  that replacing
  $1 - \sup_{x \in A^c} \mu(x)$ with $\inf_{x \in A} \mu(x)$ in Eqs. (2.4)–(2.8) violates
  `Nec(X) = 1` on any compactly supported normalized trapezoidal distribution.
- `Papers.arxiv_2408_02700.parametricExpectation_add_smul_indep`: repaired Proposition 3.1
  combining
  possibilistically independent additivity (3.3) and nonnegative scalar homogeneity (3.4).
- `Papers.arxiv_2408_02700.exists_not_parametricExpectation_add_without_indep`,
  `Papers.arxiv_2408_02700.exists_not_parametricExpectation_smul_neg`: counterexamples showing
  that
  additivity (3.3) fails for dependent variables when $\lambda \ne 1/2$ and naive scalar
  homogeneity (3.4) fails for negative scalars $\alpha < 0$ when $\lambda \ne 1/2$.
- `Papers.arxiv_2408_02700.parametricExpectation_pos_of_pos_of_param_pos`,
  `Papers.arxiv_2408_02700.exists_pos_fuzzyVar_parametricExpectation_zero_eq_zero`: repaired
  Lemma 3.2
  for $\lambda \in (0, 1]$ (or positive lower-tail bounds across all $\lambda \in [0, 1]$) together
  with the counterexample $\xi(x) = 1 / (1 + x^2) > 0$ at $\lambda = 0$ where $E_0(\xi) = 0$.
- `Papers.arxiv_2408_02700.trapezoidalRightRamp_discrepancy`,
  `Papers.arxiv_2408_02700.trapezoidalCDF_numerator_discrepancy`: counterexamples for the
  right-ramp
  formula in Eq. (3.5) and the $[r_3, r_4]$ numerator typo $r_1$ vs. $r_3$ in Lemma 3.3 Eq. (3.6),
  paired with the repaired cumulative distribution and expectation formulas (3.6)–(3.8)
  (`parametricMeasure_Iic_trapezoidal_real`, `parametricExpectation_trapezoidal_real`,
  `parametricExpectation_triangular_real`).

## Source correspondence

All line references refer to `manuscript.tex` (`arXiv:2408.02700`):

- Section 2 (`ll. 117–171`), `(Pos1)`–`(Pos2)`, `(Nec1)`–`(Nec2)`, duality, and Eqs. (2.1)–(2.8):
  `isCompletePossibilityMeasure_ofDistribution_real`,
  `necessity_ofDistribution_eq_one_sub_sSup_compl`,
  `parametricMeasure_ofDistribution_eq_compl`,
  `credibility_ofDistribution_eq_half`,
  `necessity_fuzzyVar_eq_one_sub_sSup_compl`,
  `parametricMeasure_fuzzyVar_eq_compl`,
  `not_necessity_ofDistribution_eq_sInf_self`,
  `not_necessity_fuzzyVar_eq_sInf_self`.
- Section 3 (`ll. 173–186`), Eqs. (3.1)–(3.2): `credibilityExpectation_eq_half_real`.
- Section 3, Proposition 3.1 (`ll. 189–195`), Eqs. (3.3)–(3.4):
  `parametricExpectation_add_smul_indep`,
  `exists_not_parametricExpectation_add_without_indep`,
  `exists_not_parametricExpectation_smul_neg`.
- Section 3, Lemma 3.2 (`ll. 197–199`):
  `parametricExpectation_pos_of_pos_of_param_pos`,
  `parametricExpectation_pos_of_bounded_away_zero`,
  `exists_pos_fuzzyVar_parametricExpectation_zero_eq_zero`.
- Section 3, Eq. (3.5) (`ll. 201–212`), Lemma 3.3 Eq. (3.6) (`ll. 214–228`), Proposition 3.4
  Eq. (3.7) (`ll. 230–235`), and Corollary 3.5 Eq. (3.8) (`ll. 238–242`):
  `trapezoidalRightRamp_discrepancy`,
  `trapezoidalCDF_numerator_discrepancy`,
  `parametricMeasure_Iic_trapezoidal_real`,
  `parametricExpectation_trapezoidal_real`,
  `parametricExpectation_triangular_real`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–5) for detailed mathematical descriptions and links
to the counterexample theorems proved in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02700

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology Interval

section Section2Preliminaries

/-- On any nonempty subset `X : Set ℝ` equipped with a normalized unit-interval possibility
distribution `μ : X → ℝ`, `CompletePossibilityMeasure.ofDistribution` satisfies `(Pos1)`, `(Pos2)`,
  and
Eq. (2.3) `Pos(A) = sup_{x ∈ A} μ(x)`. -/
theorem isCompletePossibilityMeasure_ofDistribution_real {X : Set ℝ} (μ : X → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) (A : Set X) :
    CompletePossibilityMeasure.ofDistribution μ hunit hnorm ∅ = 0 ∧
      CompletePossibilityMeasure.ofDistribution μ hunit hnorm Set.univ = 1 ∧
      CompletePossibilityMeasure.ofDistribution μ hunit hnorm A = sSup (μ '' A) :=
  ⟨CompletePossibilityMeasure.apply_empty _, CompletePossibilityMeasure.apply_univ _, rfl⟩

/-- Repaired Eq. (2.4): for a distribution-induced possibility measure on `X subseteq ℝ`, the
conjugate necessity measure `Nec(A) = 1 - Pos(Aᶜ)` equals `1 - sup_{x ∈ Aᶜ} μ(x)` (equivalently
`inf_{x ∈ Aᶜ} (1 - μ(x))` whenever `A ≠ univ`). -/
theorem necessity_ofDistribution_eq_one_sub_sSup_compl {X : Set ℝ} (μ : X → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) (A : Set X) :
    (CompletePossibilityMeasure.ofDistribution μ hunit hnorm).necessity A = 1 - sSup (μ '' Aᶜ) :=
  CompletePossibilityMeasure.necessity_ofDistribution μ hunit hnorm A

/-- Repaired Eq. (2.5): for `λ ∈ ℝ` and a distribution-induced possibility measure on
`X subseteq ℝ`, `m_λ(A) = λ sup_{x ∈ A} μ(x) + (1 - λ) (1 - sup_{x ∈ Aᶜ} μ(x))`. -/
theorem parametricMeasure_ofDistribution_eq_compl {X : Set ℝ} (μ : X → ℝ)
    (hunit : FuzzySet.IsUnitIntervalValued μ Set.univ)
    (hnorm : FuzzySet.IsNormalizedMembership μ Set.univ) (lam : ℝ) (A : Set X) :
    (CompletePossibilityMeasure.ofDistribution μ hunit hnorm).parametricMeasure lam A =
      lam * sSup (μ '' A) + (1 - lam) * (1 - sSup (μ '' Aᶜ)) :=
  CompletePossibilityMeasure.parametricMeasure_ofDistribution μ hunit hnorm lam A

/-- Specialization of Eq. (2.1) at `λ = 1 / 2` to Liu's credibility measure Eq. (2.2):
`Cred(A) = (Pos(A) + Nec(A)) / 2`. -/
theorem credibility_ofDistribution_eq_half {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    (A : Set Ω) :
    Pos.parametricMeasure (1 / 2) A = (Pos A + Pos.necessity A) / 2 ∧
      Pos.credibility A = (Pos A + Pos.necessity A) / 2 :=
  ⟨by rw [← Pos.credibility_def, Pos.credibility_eq_half_add], Pos.credibility_eq_half_add A⟩

/-- Repaired Eq. (2.7): if `μ : ℝ → ℝ` is the possibility distribution of `ξ : Ω → ℝ` under `Pos`,
then `Nec(ξ ∈ A) = 1 - sup_{x ∈ Aᶜ} μ(x)`. -/
theorem necessity_fuzzyVar_eq_one_sub_sSup_compl {Ω : Type*} {Pos : CompletePossibilityMeasure Ω}
    {ξ : Ω → ℝ} {μ : ℝ → ℝ} (hdist : IsPossibilityDistribution Pos ξ μ) (A : Set ℝ) :
    Pos.necessity (ξ ⁻¹' A) = 1 - sSup (μ '' Aᶜ) :=
  hdist.necessity_apply A

/-- Repaired Eq. (2.8): if `μ : ℝ → ℝ` is the possibility distribution of `ξ : Ω → ℝ` under `Pos`,
then `m_λ(ξ ∈ A) = λ sup_{x ∈ A} μ(x) + (1 - λ) (1 - sup_{x ∈ Aᶜ} μ(x))`. -/
theorem parametricMeasure_fuzzyVar_eq_compl {Ω : Type*} {Pos : CompletePossibilityMeasure Ω}
    {ξ : Ω → ℝ} {μ : ℝ → ℝ} (hdist : IsPossibilityDistribution Pos ξ μ) (lam : ℝ) (A : Set ℝ) :
    Pos.parametricMeasure lam (ξ ⁻¹' A) =
      lam * sSup (μ '' A) + (1 - lam) * (1 - sSup (μ '' Aᶜ)) :=
  hdist.parametricMeasure_apply lam A

private noncomputable def unitTrapMeasure : CompletePossibilityMeasure ℝ :=
  CompletePossibilityMeasure.ofDistribution (FuzzySet.generalTrapezoidalMembership 1 2 3 4)
    (FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership 1 2 3 4 Set.univ)
    (FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
      (r₁ := 1) (r₂ := 2) (r₃ := 3) (r₄ := 4) (by norm_num))

private lemma isPossibilityDistribution_unitTrapMeasure :
    IsPossibilityDistribution unitTrapMeasure id (FuzzySet.generalTrapezoidalMembership 1 2 3 4) :=
  isPossibilityDistribution_ofDistribution_id _ _ _

/-- Disproof of the literal infimum formula in Eqs. (2.4)–(2.5) (`README.md#formalization-notes`,
Item 1): for the
normalized trapezoidal distribution `μ = FuzzySet.generalTrapezoidalMembership 1 2 3 4` on `X = ℝ`,
`(Pos_μ).necessity Set.univ = 1`, whereas `sInf (μ '' Set.univ) = 0 ≠ 1`, and for every `λ < 1` the
literal formula `λ sup_{x ∈ univ} μ(x) + (1 - λ) inf_{x ∈ univ} μ(x) = λ` differs from
`m_λ(univ) = 1`. -/
theorem not_necessity_ofDistribution_eq_sInf_self :
    let μ := FuzzySet.generalTrapezoidalMembership 1 2 3 4
    let hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership 1 2 3 4 Set.univ
    let hnorm := FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
      (r₁ := 1) (r₂ := 2) (r₃ := 3) (r₄ := 4) (by norm_num)
    let Pos := CompletePossibilityMeasure.ofDistribution μ hunit hnorm
    Pos.necessity Set.univ = 1 ∧ sInf (μ '' Set.univ) = 0 ∧
      Pos.necessity Set.univ ≠ sInf (μ '' Set.univ) ∧
      ∀ lam < (1 : ℝ),
        Pos.parametricMeasure lam Set.univ ≠
          lam * sSup (μ '' Set.univ) + (1 - lam) * sInf (μ '' Set.univ) := by
  dsimp only
  let μ := FuzzySet.generalTrapezoidalMembership 1 2 3 4
  have hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership 1 2 3 4 Set.univ
  have hnorm := FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
    (r₁ := 1) (r₂ := 2) (r₃ := 3) (r₄ := 4) (by norm_num)
  have hnec : unitTrapMeasure.necessity Set.univ = 1 := unitTrapMeasure.necessity.apply_univ
  have hinf : sInf (μ '' Set.univ) = 0 := by
    apply le_antisymm
    · have h0 : μ 0 = 0 :=
        FuzzySet.generalTrapezoidalMembership_of_lt_left (by norm_num) (by norm_num) (by norm_num)
      rw [← h0]
      exact csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hunit.nonneg (Set.mem_univ x)⟩
        ⟨0, Set.mem_univ 0, rfl⟩
    · refine le_csInf (Set.Nonempty.image μ Set.univ_nonempty) ?_
      rintro _ ⟨x, -, rfl⟩
      exact hunit.nonneg (Set.mem_univ x)
  refine ⟨hnec, hinf,
    show unitTrapMeasure.necessity Set.univ ≠ sInf (μ '' Set.univ) by rw [hnec, hinf]; norm_num,
    fun lam hlam ↦ ?_⟩
  change unitTrapMeasure.parametricMeasure lam Set.univ ≠ _
  rw [unitTrapMeasure.parametricMeasure_univ, hnorm.2.2, hinf]
  intro heq
  linarith

/-- Disproof of the literal infimum formula in Eqs. (2.7)–(2.8) (`README.md#formalization-notes`,
Item 1): for the
canonical trapezoidal fuzzy variable `ξ = id` on `(ℝ, Pos_μ)` with `μ = (1, 2, 3, 4)` and the event
`A = Set.Iic 4`, `Nec(ξ ∈ A) = 1` (since `μ = 0` on `(4, ∞)`), whereas `inf_{x ∈ A} μ(x) = 0`. -/
theorem not_necessity_fuzzyVar_eq_sInf_self :
    ∃ (Pos : CompletePossibilityMeasure ℝ) (ξ : ℝ → ℝ) (μ : ℝ → ℝ),
      FuzzySet.IsUnitIntervalValued μ Set.univ ∧
      FuzzySet.IsNormalizedMembership μ Set.univ ∧
      IsPossibilityDistribution Pos ξ μ ∧
      Pos.necessity (ξ ⁻¹' Set.Iic 4) ≠ sInf (μ '' Set.Iic 4) := by
  let μ := FuzzySet.generalTrapezoidalMembership 1 2 3 4
  have hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership 1 2 3 4 Set.univ
  refine ⟨unitTrapMeasure, id, μ, hunit,
    FuzzySet.isNormalizedMembership_generalTrapezoidalMembership (by norm_num),
    isPossibilityDistribution_unitTrapMeasure, ?_⟩
  have hnec : unitTrapMeasure.necessity (id ⁻¹' Set.Iic 4) = 1 := by
    rw [isPossibilityDistribution_unitTrapMeasure.necessity_apply, Set.compl_Iic,
      sSup_trapezoidal_eq_zero_of_forall fun y hy ↦
        FuzzySet.generalTrapezoidalMembership_of_gt_right (by norm_num) (by norm_num) hy]
    ring
  have hinf : sInf (μ '' Set.Iic 4) = 0 := by
    apply le_antisymm
    · have h0 : μ 0 = 0 :=
        FuzzySet.generalTrapezoidalMembership_of_lt_left (by norm_num) (by norm_num) (by norm_num)
      rw [← h0]
      exact csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hunit.nonneg (Set.mem_univ x)⟩
        ⟨0, by norm_num, rfl⟩
    · refine le_csInf (Set.Nonempty.image μ ⟨0, by norm_num⟩) ?_
      rintro _ ⟨x, -, rfl⟩
      exact hunit.nonneg (Set.mem_univ x)
  rw [hnec, hinf]
  norm_num

end Section2Preliminaries

section Section3Expectations

/-- Specialization of Eq. (3.1) at `λ = 1 / 2` to Liu's credibilistic expected value Eq. (3.2) for
fuzzy variables `ξ : X → ℝ` on `X subseteq ℝ`. -/
theorem credibilityExpectation_eq_half_real {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    (ξ : Ω → ℝ) :
    credibilityExpectation Pos ξ = parametricExpectation Pos (1 / 2) ξ :=
  credibilityExpectation_eq_parametricExpectation Pos ξ

/-- Repaired Proposition 3.1 (Eqs. (3.3)–(3.4)): for possibilistically independent,
$m_\lambda$-integrable fuzzy variables `ξ₁, ξ₂` and nonnegative scalars `α, β ≥ 0` with
`λ ∈ [0, 1]`, `E_λ(ξ₁ + ξ₂) = E_λ(ξ₁) + E_λ(ξ₂)`, `E_λ(α ξ₁) = α E_λ(ξ₁)`, and
`E_λ(α ξ₁ + β ξ₂) = α E_λ(ξ₁) + β E_λ(ξ₂)`. -/
theorem parametricExpectation_add_smul_indep {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos lam ξ₁) (hInt₂ : IsParametricIntegrable Pos lam ξ₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    parametricExpectation Pos lam (ξ₁ + ξ₂) =
        parametricExpectation Pos lam ξ₁ + parametricExpectation Pos lam ξ₂ ∧
      parametricExpectation Pos lam (fun ω ↦ α * ξ₁ ω) =
        α * parametricExpectation Pos lam ξ₁ ∧
      parametricExpectation Pos lam (fun ω ↦ α * ξ₁ ω + β * ξ₂ ω) =
        α * parametricExpectation Pos lam ξ₁ + β * parametricExpectation Pos lam ξ₂ := by
  have hadd := parametricExpectation_add Pos h0 h1 hind hInt₁ hInt₂
  have hsmul₁ := parametricExpectation_smul_nonneg Pos h0 h1 hα ξ₁
  have hsmul₂ := parametricExpectation_smul_nonneg Pos h0 h1 hβ ξ₂
  have hind_smul : IsPossibilisticIndep Pos (fun ω ↦ α * ξ₁ ω) (fun ω ↦ β * ξ₂ ω) :=
    isPossibilisticIndep_comp hind (fun t ↦ α * t) (fun t ↦ β * t)
  have hInt_α : IsParametricIntegrable Pos lam (fun ω ↦ α * ξ₁ ω) := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simpa using isParametricIntegrable_of_pos_bounded Pos h0 h1 (a := 0) (b := 0) (by simp)
        (by simp)
    · exact (isParametricIntegrable_smul_pos Pos hα_pos ξ₁).mpr hInt₁
  have hInt_β : IsParametricIntegrable Pos lam (fun ω ↦ β * ξ₂ ω) := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simpa using isParametricIntegrable_of_pos_bounded Pos h0 h1 (a := 0) (b := 0) (by simp)
        (by simp)
    · exact (isParametricIntegrable_smul_pos Pos hβ_pos ξ₂).mpr hInt₂
  refine ⟨hadd, hsmul₁, ?_⟩
  have hlin := parametricExpectation_add Pos h0 h1 hind_smul hInt_α hInt_β
  change parametricExpectation Pos lam ((fun ω ↦ α * ξ₁ ω) + fun ω ↦ β * ξ₂ ω) = _
  rw [hlin, hsmul₁, hsmul₂]

/-- Counterexample to Proposition 3.1 Eq. (3.3) without possibilistic independence
(`README.md#formalization-notes`,
Item 2): on `X = ℝ` equipped with `Pos` induced by `μ = (1, 2, 3, 4)`, the bounded fuzzy variables
`ξ₁(x) = x` and `ξ₂(x) = -x` satisfy `ξ₁ + ξ₂ = 0`, so `E_λ(ξ₁ + ξ₂) = 0`, whereas
`E_λ(ξ₁) + E_λ(ξ₂) = 2 * (2 * λ - 1)` is nonzero for every `λ ∈ [0, 1]` with `λ ≠ 1 / 2`. -/
theorem exists_not_parametricExpectation_add_without_indep :
    ∃ (Pos : CompletePossibilityMeasure ℝ) (ξ₁ ξ₂ : ℝ → ℝ),
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        IsParametricIntegrable Pos lam ξ₁ ∧ IsParametricIntegrable Pos lam ξ₂) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, lam ≠ 1 / 2 →
        parametricExpectation Pos lam (ξ₁ + ξ₂) ≠
          parametricExpectation Pos lam ξ₁ + parametricExpectation Pos lam ξ₂ := by
  have hdist := isPossibilityDistribution_unitTrapMeasure
  refine ⟨unitTrapMeasure, id, -id, fun lam hlam ↦ ?_, fun lam hlam hne ↦ ?_⟩
  · have hI₁ := isParametricIntegrable_trapezoidal unitTrapMeasure hlam.1 hlam.2
      (by norm_num) (by norm_num) (by norm_num) hdist
    have hI₂ := (isParametricIntegrable_neg_iff unitTrapMeasure hlam.1 hlam.2 id).mpr
      (isParametricIntegrable_trapezoidal unitTrapMeasure (by linarith [hlam.2])
        (by linarith [hlam.1]) (by norm_num) (by norm_num) (by norm_num) hdist)
    exact ⟨hI₁, hI₂⟩
  · have hsum_zero : (id + -id : ℝ → ℝ) = fun _ ↦ 0 := by ext x; simp
    have hE_zero : parametricExpectation unitTrapMeasure lam (id + -id) = 0 := by
      rw [hsum_zero, parametricExpectation_const unitTrapMeasure hlam.1 hlam.2 0]
    have hE₁ : parametricExpectation unitTrapMeasure lam id =
        (1 - lam) * (3 / 2) + lam * (7 / 2) := by
      rw [parametricExpectation_trapezoidal unitTrapMeasure hlam.1 hlam.2
        (by norm_num) (by norm_num) (by norm_num) hdist]
      norm_num
    have hE₂ : parametricExpectation unitTrapMeasure lam (-id) =
        -((1 - (1 - lam)) * (3 / 2) + (1 - lam) * (7 / 2)) := by
      rw [parametricExpectation_neg unitTrapMeasure hlam.1 hlam.2 id,
        parametricExpectation_trapezoidal unitTrapMeasure (by linarith [hlam.2])
          (by linarith [hlam.1]) (by norm_num) (by norm_num) (by norm_num) hdist]
      norm_num
    rw [hE_zero, hE₁, hE₂]
    intro heq
    apply hne
    linarith

/-- Note on negative scalar multiplication vs. Eq. (3.4): when `α < 0` and `λ ∈ [0, 1]` with
`λ ≠ 1 / 2`, `E_λ(α ξ)` equals `α E_{1 - λ}(ξ)` rather than `α E_λ(ξ)` on any non-symmetric
trapezoidal variable (confirming why `α ≥ 0` in Proposition 3.1 is essential and why subtracting
`(h_i x_i² / 2) (1 / D_i)` in Eq. (4.5) flips `λ` to `1 - λ`). -/
theorem exists_not_parametricExpectation_smul_neg :
    ∃ (Pos : CompletePossibilityMeasure ℝ) (ξ : ℝ → ℝ),
      IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership 1 2 3 4) ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, lam ≠ 1 / 2 →
        parametricExpectation Pos lam (fun x ↦ (-1 : ℝ) * ξ x) ≠
          (-1 : ℝ) * parametricExpectation Pos lam ξ := by
  have hdist := isPossibilityDistribution_unitTrapMeasure
  refine ⟨unitTrapMeasure, id, hdist, fun lam hlam hne ↦ ?_⟩
  rw [parametricExpectation_smul_nonpos unitTrapMeasure hlam.1 hlam.2 (by norm_num) id,
    parametricExpectation_trapezoidal unitTrapMeasure (by linarith [hlam.2]) (by linarith [hlam.1])
      (by norm_num) (by norm_num) (by norm_num) hdist,
    parametricExpectation_trapezoidal unitTrapMeasure hlam.1 hlam.2
      (by norm_num) (by norm_num) (by norm_num) hdist]
  intro heq
  apply hne
  linarith

/-- Repaired Lemma 3.2 (`manuscript.tex`, l. 197) for `0 < λ ≤ 1`: if `ξ > 0` everywhere on `Ω` and
`ξ` is $m_\lambda$-integrable, then `E_λ(ξ) = ∫_0^∞ m_λ(ξ ≥ r) dr` and `E_λ(ξ) > 0`. -/
theorem parametricExpectation_pos_of_pos_of_param_pos {Ω : Type*}
    (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ} (hpos : ∀ ω, 0 < ξ ω)
    (hInt : IsParametricIntegrable Pos lam ξ) :
    parametricExpectation Pos lam ξ =
        (∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω}) ∧
      0 < parametricExpectation Pos lam ξ := by
  have hnn : Pos {ω | ξ ω < 0} = 0 := by
    rw [show {ω : Ω | ξ ω < 0} = ∅ by ext ω; simp [(hpos ω).not_gt], Pos.apply_empty]
  exact ⟨parametricExpectation_of_nonneg Pos h1 hnn,
    parametricExpectation_pos_of_pos Pos h0 h1 hpos hInt⟩

/-- Repaired Lemma 3.2 across **all** `λ ∈ [0, 1]` (including `λ = 0`) when `ξ` is possibilistically
bounded away from zero (`Pos {ξ < c} < 1` for some `c > 0`, satisfied in particular whenever
`0 < c ≤ ξ ω` or `ξ = 1 / D` for a bounded-above positive demand `D`). -/
theorem parametricExpectation_pos_of_bounded_away_zero {Ω : Type*}
    (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ} (hpos : ∀ ω, 0 < ξ ω) {c : ℝ}
    (hc : 0 < c) (hlt : Pos {ω | ξ ω < c} < 1) (hInt : IsParametricIntegrable Pos lam ξ) :
    parametricExpectation Pos lam ξ =
        (∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω}) ∧
      0 < parametricExpectation Pos lam ξ := by
  have hnn : Pos {ω | ξ ω < 0} = 0 := by
    rw [show {ω : Ω | ξ ω < 0} = ∅ by ext ω; simp [(hpos ω).not_gt], Pos.apply_empty]
  exact ⟨parametricExpectation_of_nonneg Pos h1 hnn,
    parametricExpectation_pos_of_lt_one Pos h0 h1 hnn hc hlt hInt⟩

/-- Counterexample to Lemma 3.2 at `λ = 0` (`README.md#formalization-notes`, Item 3): on `X = ℝ`
equipped with the
vacuous possibility measure `Pos` induced by `μ ≡ 1`, the strictly positive bounded fuzzy variable
`ξ(x) = 1 / (1 + x^2) > 0` satisfies `IsParametricIntegrable Pos 0 ξ` and
`E_0(ξ) = ∫_0^∞ m_0(ξ ≥ r) dr`, yet `E_0(ξ) = 0` (violating `E_λ(ξ) > 0` at `λ = 0`). -/
theorem exists_pos_fuzzyVar_parametricExpectation_zero_eq_zero :
    ∃ (Pos : CompletePossibilityMeasure ℝ) (ξ : ℝ → ℝ),
      (∀ x : ℝ, 0 < ξ x) ∧
      IsParametricIntegrable Pos 0 ξ ∧
      parametricExpectation Pos 0 ξ =
        (∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure 0 {x | r ≤ ξ x}) ∧
      parametricExpectation Pos 0 ξ = 0 := by
  have hunit : FuzzySet.IsUnitIntervalValued (fun _ : ℝ ↦ (1 : ℝ)) Set.univ :=
    ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hnorm : FuzzySet.IsNormalizedMembership (fun _ : ℝ ↦ (1 : ℝ)) Set.univ := by
    refine ⟨Set.univ_nonempty, hunit.bddAbove_image, ?_⟩
    have himg : (fun _ : ℝ ↦ (1 : ℝ)) '' Set.univ = {1} := by
      ext y; simp
    rw [himg, csSup_singleton]
  let Pos := CompletePossibilityMeasure.ofDistribution (fun _ : ℝ ↦ (1 : ℝ)) hunit hnorm
  let ξ : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2)
  have hpos : ∀ x : ℝ, 0 < ξ x := fun x ↦ by dsimp [ξ]; positivity
  have hle1 : ∀ x : ℝ, ξ x ≤ 1 := fun x ↦ by
    dsimp [ξ]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have ha0 : Pos {x | ξ x < 0} = 0 := by
    rw [show {x : ℝ | ξ x < 0} = ∅ by ext x; simp [(hpos x).not_gt], Pos.apply_empty]
  have hb1 : Pos {x | 1 < ξ x} = 0 := by
    rw [show {x : ℝ | 1 < ξ x} = ∅ by ext x; simp [(hle1 x).not_gt], Pos.apply_empty]
  have hInt : IsParametricIntegrable Pos 0 ξ :=
    isParametricIntegrable_of_pos_bounded Pos le_rfl zero_le_one ha0 hb1
  have hm0_zero : ∀ {r : ℝ}, 0 < r → Pos.parametricMeasure 0 {x | r ≤ ξ x} = 0 := by
    intro r hr
    rw [Pos.parametricMeasure_zero, Pos.necessity_apply]
    suffices hcompl : Pos {x | r ≤ ξ x}ᶜ = 1 by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    let x₀ : ℝ := n + 1
    have hx₀_mem : x₀ ∈ ({x : ℝ | r ≤ ξ x})ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ξ]
      have hden : (n : ℝ) + 1 < 1 + x₀ ^ 2 := by
        dsimp [x₀]; nlinarith
      have hlt : 1 / (1 + x₀ ^ 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) hden
      exact hlt.trans hn
    apply le_antisymm (Pos.apply_le_one _)
    rw [CompletePossibilityMeasure.ofDistribution_apply]
    exact le_csSup (hunit.bddAbove_image.mono (Set.image_mono (Set.subset_univ _)))
      ⟨x₀, hx₀_mem, rfl⟩
  have hE0 : parametricExpectation Pos 0 ξ = 0 := by
    rw [parametricExpectation_of_nonneg Pos zero_le_one ha0, integral_Ici_eq_integral_Ioi]
    exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hm0_zero hr
  exact ⟨Pos, ξ, hpos, hInt, parametricExpectation_of_nonneg Pos zero_le_one ha0, hE0⟩

/-- Discrepancy in Eq. (3.5) (`manuscript.tex`, l. 207; `README.md#formalization-notes`, Item 4):
the printed right-ramp
expression `(x - r_3) / (r_4 - r_3)` increases from `0` at `r_3` (conflicting with the core value
`1` at `x = r_3`) to `1` at `r_4` (jumping to `0` immediately to the right of `r_4`), whereas the
standard decreasing ramp `(r_4 - x) / (r_4 - r_3)` (matching Remark 5.4, l. 459, and
`FuzzySet.generalTrapezoidalMembership`) equals `1` at `r_3`, `0` at `r_4`, and strictly differs
  at every
`x ∈ [r_3, r_4]` except the midpoint `(r_3 + r_4) / 2`. -/
theorem trapezoidalRightRamp_discrepancy {r₁ r₂ r₃ r₄ x : ℝ} (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄)
    (hx : x ∈ Set.Icc r₃ r₄) :
    FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ x = (r₄ - x) / (r₄ - r₃) ∧
      ((x - r₃) / (r₄ - r₃) = FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄ x ↔
        x = (r₃ + r₄) / 2) := by
  have hmem := FuzzySet.generalTrapezoidalMembership_of_mem_Icc_right (r₁ := r₁) hr₂₃ hr₃₄ hx
  refine ⟨hmem, ?_⟩
  rw [hmem]
  have hne : r₄ - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄.ne'
  constructor
  · intro heq
    have hmul := congrArg (· * (r₄ - r₃)) heq
    simp only [div_mul_cancel₀ _ hne] at hmul
    linarith
  · rintro rfl
    field_simp [hne]; ring

/-- Discrepancy in Lemma 3.3 Eq. (3.6) (`manuscript.tex`, l. 220; `README.md#formalization-notes`,
Item 5): for
`r₁ < r₂ ≤ r₃ < r₄`, any `λ ∈ ℝ`, and `x ∈ [r₃, r₄]`, the true cumulative measure `m_λ(ξ ≤ x)`
equals `(λ * (r₄ - x) + x - r₃) / (r₄ - r₃)`, whereas the printed numerator `λ * (r₄ - x) + x - r₁`
exceeds it by `(r₃ - r₁) / (r₄ - r₃) > 0` everywhere on `[r₃, r₄]` and evaluates to
`(r₄ - r₁) / (r₄ - r₃) > 1` at `x = r₄` (violating `m_λ(A) ≤ 1`). -/
theorem trapezoidalCDF_numerator_discrepancy (lam : ℝ) {r₁ r₂ r₃ r₄ x : ℝ} (hr₁₂ : r₁ < r₂)
    (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄) (hx : x ∈ Set.Icc r₃ r₄) :
    let μ := FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄
    let hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ Set.univ
    let hnorm := FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
      (r₁ := r₁) (r₄ := r₄) hr₂₃
    let Pos := CompletePossibilityMeasure.ofDistribution μ hunit hnorm
    Pos.parametricMeasure lam {ω | ω ≤ x} = (lam * (r₄ - x) + x - r₃) / (r₄ - r₃) ∧
      Pos.parametricMeasure lam {ω | ω ≤ x} ≠ (lam * (r₄ - x) + x - r₁) / (r₄ - r₃) ∧
      1 < (lam * (r₄ - r₄) + r₄ - r₁) / (r₄ - r₃) := by
  dsimp only
  let μ := FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄
  let hunit := FuzzySet.isUnitIntervalValued_generalTrapezoidalMembership r₁ r₂ r₃ r₄ Set.univ
  let hnorm := FuzzySet.isNormalizedMembership_generalTrapezoidalMembership
    (r₁ := r₁) (r₄ := r₄) hr₂₃
  let Pos := CompletePossibilityMeasure.ofDistribution μ hunit hnorm
  have hdist : IsPossibilityDistribution Pos id μ :=
    isPossibilityDistribution_ofDistribution_id μ hunit hnorm
  have hcdf : Pos.parametricMeasure lam {ω | ω ≤ x} = (lam * (r₄ - x) + x - r₃) / (r₄ - r₃) := by
    have h1 := parametricMeasure_Iic_trapezoidal (lam := lam) Pos hr₁₂ hr₂₃ hr₃₄ hdist x
    change Pos.parametricMeasure lam {ω | ω ≤ x} = _ at h1
    rw [trapezoidalCDF_def] at h1
    rcases eq_or_lt_of_le hx.2 with heq4 | hlt4
    · subst heq4
      simp only [le_rfl, ↓reduceIte] at h1
      rw [h1]
      have hne : x - r₃ ≠ 0 := sub_ne_zero.mpr hr₃₄.ne'
      field_simp [hne]; ring
    · simp only [hlt4.not_ge, hx.1, ↓reduceIte] at h1
      exact h1
  have h13 : r₁ < r₃ := hr₁₂.trans_le hr₂₃
  have hpos34 : 0 < r₄ - r₃ := sub_pos.mpr hr₃₄
  refine ⟨hcdf, ?_, ?_⟩
  · rw [hcdf]
    intro heq
    have hmul := congrArg (· * (r₄ - r₃)) heq
    simp only [div_mul_cancel₀ _ hpos34.ne'] at hmul
    linarith
  · rw [lt_div_iff₀ hpos34]
    linarith

/-- Repaired Lemma 3.3 Eq. (3.6): cumulative $m_\lambda$-distribution `m_λ(ξ ≤ x)` for any
non-degenerate trapezoidal fuzzy variable `ξ = (r₁, r₂, r₃, r₄)` (`r₁ < r₂ ≤ r₃ < r₄`). -/
theorem parametricMeasure_Iic_trapezoidal_real {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ < r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄))
    (x : ℝ) :
    Pos.parametricMeasure lam {ω | ξ ω ≤ x} = trapezoidalCDF lam r₁ r₂ r₃ r₄ x :=
  parametricMeasure_Iic_trapezoidal Pos hr₁₂ hr₂₃ hr₃₄ hdist x

/-- Proposition 3.4 Eq. (3.7): for any trapezoidal fuzzy variable `ξ = (r₁, r₂, r₃, r₄)` with
`r₁ ≤ r₂ ≤ r₃ ≤ r₄` and `λ ∈ [0, 1]`,
`E_λ(ξ) = (1 - λ) * ((r₁ + r₂) / 2) + λ * ((r₃ + r₄) / 2)`. -/
theorem parametricExpectation_trapezoidal_real {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃₄ : r₃ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₃ r₄)) :
    parametricExpectation Pos lam ξ =
      (1 - lam) * ((r₁ + r₂) / 2) + lam * ((r₃ + r₄) / 2) :=
  parametricExpectation_trapezoidal Pos h0 h1 hr₁₂ hr₂₃ hr₃₄ hdist

/-- Corollary 3.5 Eq. (3.8): for any triangular fuzzy variable `ξ = (r₁, r₂, r₄)` modeled via
`FuzzySet.generalTrapezoidalMembership r₁ r₂ r₂ r₄` (`r₁ ≤ r₂ ≤ r₄`) and `λ ∈ [0, 1]`,
`E_λ(ξ) = (1 - λ) * (r₁ / 2) + r₂ / 2 + λ * (r₄ / 2)`. -/
theorem parametricExpectation_triangular_real {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ} {r₁ r₂ r₄ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂₄ : r₂ ≤ r₄)
    (hdist : IsPossibilityDistribution Pos ξ (FuzzySet.generalTrapezoidalMembership r₁ r₂ r₂ r₄)) :
    parametricExpectation Pos lam ξ =
      (1 - lam) * (r₁ / 2) + r₂ / 2 + lam * (r₄ / 2) := by
  rw [parametricExpectation_trapezoidal Pos h0 h1 hr₁₂ le_rfl hr₂₄ hdist]
  ring

end Section3Expectations

end Papers.arxiv_2408_02700
