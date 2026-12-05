module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Cuzzolin, "Generalising realisability
   in statistical learning theory under epistemic uncertainty", arXiv:2402.14759 (v1),
   https://arxiv.org/abs/2402.14759. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Capacity
public import Papers.arxiv_2402_14759.RealisablePAC

/-!
# Credal Generalisation of Realisability and PAC Bounds under Epistemic Uncertainty

This module formalizes Section 5 of Fabio Cuzzolin, *Generalising
realisability in statistical learning theory under epistemic uncertainty* (`arXiv:2402.14759v1`),
developing the credal-set generalisation of realisability and PAC bounds (`Theorem 2`) on
canonical `MeasureTheory.Measure` and `ProbabilityTheory` capacity
carriers:

1. **Credal sets, credal risks, and credal risk spread**:
   convex sets of probability measures (`IsCredalSet`, `credalSegment`), worst- and best-case
   credal risks (`upperCredalRisk`, `lowerCredalRisk`) via `ProbabilityTheory.upperExpectation` and
   `lowerExpectationMeasure`, zero-one loss reductions to `upperProb`/`lowerProb`, and the
   canonical credal risk spread `credalRiskSpread`.
2. **Existential vs. uniform credal realisability and proof analysis of Theorem 2**:
   existential credal realisability `IsCredalRealisable` (Eq. (16)), uniform
   credal realisability `IsUniformlyCredalRealisable` (Eq. (18), line 372), worst-case bad
   hypotheses `credalBadHypotheses` (line 357), the event equivalence analogous to Eq. (14)
   (`\label{UB_prob}`, line 362), the lower-risk bound (line 366), and the Option 1 (line 370) and
   Option 2 (Eq. (18)) repairs restoring Eq. (15).
3. **Sharp repaired credal PAC bounds (Theorem 2, Eq. (17))**:
   the canonical $(\mathcal{H}, \mathcal{P}, n, \delta)$-only threshold `credalPACEpsilon`,
   repaired Theorem 2 under aligned training and uniform credal realisability with no auxiliary
   oscillation/dominance hypotheses, plus uniform training-distribution, additive-oscillation, and
   multiplicative-dominance bounds. Counterexamples and intended-domain witnesses live in
   `Papers.arxiv_2402_14759.CredalWitnesses`.

## Source correspondence

* `belief2018pac.tex` (`arXiv:2402.14759v1`), Section 5,
  Theorem 2 (`\label{theorem_2}`, lines 337–379):
  - Line 338: `IsCredalSet`, `credalSegment`.
  - Eq. (16) (`\label{eq_thrm_2}`, line 346): `IsCredalRealisable`.
  - Eq. (17) (lines 349–352): `upperCredalRisk`, `credalRiskSpread`, `credalPACEpsilon`,
    `measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le`,
    `measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge`,
    `measureReal_upperCredalRisk_erm_gt_le_of_oscillation`,
    `measureReal_upperCredalRisk_erm_le_oscillation_add_ge`,
    `measureReal_upperCredalRisk_erm_gt_le_of_dominance`.
  - Line 357: `credalBadHypotheses`; lines 360–362 (Eq. (14)):
    `measureReal_upperCredalRisk_gt_eq_mem_credalBadHypotheses`;
    lines 364–368 (failure of Eq. (15)):
    `lowerCredalRisk_eq_zero_of_expectedRisk_eq_zero`.
  - Line 370 (Option 1) & lines 371–378 (Option 2, Eq. (18)):
    `IsUniformlyCredalRealisable`,
    `measureReal_mem_credalBadHypotheses_le_of_aligned_training`,
    `measureReal_mem_credalBadHypotheses_le_of_isUniformlyCredalRealisable`,
    `measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le_of_aligned_training`,
    `measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge_of_aligned_training`,
    `measureReal_expectedRisk_erm_gt_le_of_isUniformlyCredalRealisable`.

## Formalization Notes

* In Section 5, Theorem 2 (`\label{theorem_2}`, lines 337–353), Eq. (17) states a worst-case PAC
  bound under existential credal realisability (Eq. (16)); lines 364–378 observe that Eq. (15)
  fails when $\hat{p} \ne p^*$ and propose $\hat{p} = p^*$ (line 370) or Eq. (18) (line 372).
  Moreover, even under strong uniform credal realisability, a non-vanishing `credalRiskSpread`
  term is necessary in Eq. (17). See `CredalWitnesses` and `README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14759

/-! ### 1. Credal Sets, Worst- and Best-Case Credal Risks, and Credal Risk Spread -/

section CredalSetDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A convex combination $a \cdot P + b \cdot Q$ of two probability measures with $a + b = 1$ in
$\mathbb{R}_{\ge 0}^\infty$ is a probability measure. -/
theorem isProbabilityMeasure_convex_combo {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsProbabilityMeasure (a • P + b • Q) := by
  constructor
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, hab]

/-- A set of measures $\mathcal{P}$ on $\Omega$ is a **credal set** (Section 5, line 338) if it is
nonempty, consists of probability measures, and is convex under finite mixtures. -/
def IsCredalSet (𝓟 : Set (Measure Ω)) : Prop :=
  𝓟.Nonempty ∧ (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧
    ∀ ⦃P Q : Measure Ω⦄, P ∈ 𝓟 → Q ∈ 𝓟 →
      ∀ ⦃a b : ℝ≥0∞⦄, a + b = 1 → a • P + b • Q ∈ 𝓟

/-- Characterization of `IsCredalSet`. -/
@[simp, grind =]
theorem isCredalSet_iff {𝓟 : Set (Measure Ω)} :
    IsCredalSet 𝓟 ↔
      𝓟.Nonempty ∧ (∀ P ∈ 𝓟, IsProbabilityMeasure P) ∧
        ∀ ⦃P Q : Measure Ω⦄, P ∈ 𝓟 → Q ∈ 𝓟 →
          ∀ ⦃a b : ℝ≥0∞⦄, a + b = 1 → a • P + b • Q ∈ 𝓟 := by
  rfl

/-- Every singleton `{P}` of a probability measure `P` is a credal set. -/
theorem isCredalSet_singleton (P : Measure Ω) [IsProbabilityMeasure P] :
    IsCredalSet ({P} : Set (Measure Ω)) := by
  refine ⟨singleton_nonempty P, ?_, ?_⟩
  · intro Q hQ; rwa [mem_singleton_iff.mp hQ]
  · intro P₁ P₂ hP₁ hP₂ a b hab
    rw [mem_singleton_iff.mp hP₁, mem_singleton_iff.mp hP₂, ← add_smul, hab, one_smul]
    exact mem_singleton P

/-- The convex credal segment $\{a \cdot P + b \cdot Q \mid a + b = 1\}$ spanned by two measures
`P` and `Q`. -/
def credalSegment (P Q : Measure Ω) : Set (Measure Ω) :=
  {R : Measure Ω | ∃ a b : ℝ≥0∞, a + b = 1 ∧ R = a • P + b • Q}

/-- Characterization of membership in `credalSegment P Q`. -/
@[simp, grind =]
theorem mem_credalSegment_iff {P Q R : Measure Ω} :
    R ∈ credalSegment P Q ↔ ∃ a b : ℝ≥0∞, a + b = 1 ∧ R = a • P + b • Q := by
  rfl

/-- Left endpoint membership `P ∈ credalSegment P Q`. -/
theorem left_mem_credalSegment (P Q : Measure Ω) : P ∈ credalSegment P Q :=
  ⟨1, 0, add_zero 1, by simp⟩

/-- Right endpoint membership `Q ∈ credalSegment P Q`. -/
theorem right_mem_credalSegment (P Q : Measure Ω) : Q ∈ credalSegment P Q :=
  ⟨0, 1, zero_add 1, by simp⟩

/-- The convex segment `credalSegment P Q` of two probability measures is a credal set. -/
theorem isCredalSet_credalSegment (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    IsCredalSet (credalSegment P Q) := by
  refine ⟨⟨P, left_mem_credalSegment P Q⟩, ?_, ?_⟩
  · rintro R ⟨a, b, hab, rfl⟩
    exact isProbabilityMeasure_convex_combo hab
  · rintro R₁ R₂ ⟨a₁, b₁, h₁, rfl⟩ ⟨a₂, b₂, h₂, rfl⟩ u v huv
    refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, ?_, ?_⟩
    · calc (u * a₁ + v * a₂) + (u * b₁ + v * b₂)
          = u * (a₁ + b₁) + v * (a₂ + b₂) := by ring
        _ = u * 1 + v * 1 := by rw [h₁, h₂]
        _ = 1 := by rw [mul_one, mul_one, huv]
    · ext s hs
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring

variable {X Y : Type*} [MeasurableSpace (X × Y)]

/-- The worst-case (upper) credal expected risk $\sup_{p \in \mathcal{P}} L_p(h)$ of a hypothesis
`h` across a credal family `𝓟`, defined via `ProbabilityTheory.upperExpectation`. -/
def upperCredalRisk (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ) (h : X → Y) : ℝ :=
  upperExpectation 𝓟 (ℓ h)

/-- Definitional expansion of `upperCredalRisk`. -/
lemma upperCredalRisk_def (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ) (h : X → Y) :
    upperCredalRisk 𝓟 ℓ h = sSup ((fun p : Measure (X × Y) ↦ expectedRisk p ℓ h) '' 𝓟) := by
  rw [upperCredalRisk, upperExpectation_apply]
  rfl

/-- The best-case (lower) credal expected risk $\inf_{p \in \mathcal{P}} L_p(h)$ of a hypothesis
`h` across a credal family `𝓟`, defined via `ProbabilityTheory.lowerExpectationMeasure`. -/
def lowerCredalRisk (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ) (h : X → Y) : ℝ :=
  lowerExpectationMeasure 𝓟 (ℓ h)

/-- Definitional expansion of `lowerCredalRisk`. -/
lemma lowerCredalRisk_def (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ) (h : X → Y) :
    lowerCredalRisk 𝓟 ℓ h = sInf ((fun p : Measure (X × Y) ↦ expectedRisk p ℓ h) '' 𝓟) := by
  rw [lowerCredalRisk, lowerExpectationMeasure_apply]
  rfl

/-- For the zero-one loss and measurable `errorEvent h`, `upperCredalRisk` coincides with the
credal upper probability `upperProb 𝓟 (errorEvent h)`. -/
theorem upperCredalRisk_zeroOneLoss_eq_upperProb (𝓟 : Set (Measure (X × Y)))
    {h : X → Y} (hm : MeasurableSet (errorEvent h)) :
    upperCredalRisk 𝓟 zeroOneLoss h = upperProb 𝓟 (errorEvent h) := by
  rw [upperCredalRisk_def, upperProb_apply]
  congr 1; ext v
  simp only [mem_image]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent p hm]

/-- For the zero-one loss and measurable `errorEvent h`, `lowerCredalRisk` coincides with the
credal lower probability `lowerProb 𝓟 (errorEvent h)`. -/
theorem lowerCredalRisk_zeroOneLoss_eq_lowerProb (𝓟 : Set (Measure (X × Y)))
    {h : X → Y} (hm : MeasurableSet (errorEvent h)) :
    lowerCredalRisk 𝓟 zeroOneLoss h = lowerProb 𝓟 (errorEvent h) := by
  rw [lowerCredalRisk_def, lowerProb_apply]
  congr 1; ext v
  simp only [mem_image]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  rw [expectedRisk_zeroOneLoss_eq_measureReal_errorEvent p hm]

/-- For any `p ∈ 𝓟` in a family of probability measures and any hypothesis `h`,
$L_p(h) \le \sup_{q \in \mathcal{P}} L_q(h)$ for the zero-one loss. -/
theorem expectedRisk_zeroOneLoss_le_upperCredalRisk {𝓟 : Set (Measure (X × Y))}
    (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p) {p : Measure (X × Y)} (hp : p ∈ 𝓟)
    (h : X → Y) :
    expectedRisk p zeroOneLoss h ≤ upperCredalRisk 𝓟 zeroOneLoss h := by
  rw [upperCredalRisk_def]
  refine le_csSup ⟨1, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  have := hprob q hq
  exact expectedRisk_zeroOneLoss_le_one q h

/-- For any `p ∈ 𝓟` and any hypothesis `h`,
$\inf_{q \in \mathcal{P}} L_q(h) \le L_p(h)$ for the zero-one loss. -/
theorem lowerCredalRisk_le_expectedRisk_zeroOneLoss {𝓟 : Set (Measure (X × Y))}
    {p : Measure (X × Y)} (hp : p ∈ 𝓟) (h : X → Y) :
    lowerCredalRisk 𝓟 zeroOneLoss h ≤ expectedRisk p zeroOneLoss h := by
  rw [lowerCredalRisk_def]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨q, _, rfl⟩
  exact expectedRisk_zeroOneLoss_nonneg q h

/-- For a family of probability measures and the zero-one loss, `upperCredalRisk` is at most `1`. -/
theorem upperCredalRisk_zeroOneLoss_le_one {𝓟 : Set (Measure (X × Y))}
    (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p) (h : X → Y) :
    upperCredalRisk 𝓟 zeroOneLoss h ≤ 1 := by
  rw [upperCredalRisk_def]
  rcases 𝓟.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have := hprob p hp
    exact expectedRisk_zeroOneLoss_le_one p h

/-- For the zero-one loss, `lowerCredalRisk` is non-negative. -/
theorem lowerCredalRisk_zeroOneLoss_nonneg (𝓟 : Set (Measure (X × Y))) (h : X → Y) :
    0 ≤ lowerCredalRisk 𝓟 zeroOneLoss h := by
  rw [lowerCredalRisk_def]
  rcases 𝓟.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨p, _, rfl⟩
    exact expectedRisk_zeroOneLoss_nonneg p h

/-- For a family of probability measures and the zero-one loss, `lowerCredalRisk` is at most
`upperCredalRisk`. -/
theorem lowerCredalRisk_zeroOneLoss_le_upperCredalRisk {𝓟 : Set (Measure (X × Y))}
    (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p) (h : X → Y) :
    lowerCredalRisk 𝓟 zeroOneLoss h ≤ upperCredalRisk 𝓟 zeroOneLoss h := by
  rcases 𝓟.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [upperCredalRisk_def, lowerCredalRisk_def]
  · exact (lowerCredalRisk_le_expectedRisk_zeroOneLoss hp h).trans
      (expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hp h)

/-- The canonical **credal risk spread**
$\Delta(\mathcal{H}, \mathcal{P}) = \sup_{h \in \mathcal{H}}
\left(\sup_{p \in \mathcal{P}} L_p(h) - \inf_{p \in \mathcal{P}} L_p(h)\right)$
measuring the worst-case oscillation of expected risk across a credal set `𝓟` over `ℋ`. -/
def credalRiskSpread (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) : ℝ :=
  sSup ((fun h ↦ upperCredalRisk 𝓟 ℓ h - lowerCredalRisk 𝓟 ℓ h) '' ℋ)

/-- Definitional expansion of `credalRiskSpread`. -/
lemma credalRiskSpread_def (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) :
    credalRiskSpread 𝓟 ℓ ℋ =
      sSup ((fun h ↦ upperCredalRisk 𝓟 ℓ h - lowerCredalRisk 𝓟 ℓ h) '' ℋ) := by
  rfl

/-- For a family of probability measures and the zero-one loss, `credalRiskSpread` is
non-negative. -/
theorem credalRiskSpread_nonneg {𝓟 : Set (Measure (X × Y))}
    (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p) (ℋ : Set (X → Y)) :
    0 ≤ credalRiskSpread 𝓟 zeroOneLoss ℋ := by
  rw [credalRiskSpread_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨h, _, rfl⟩
  exact sub_nonneg.mpr (lowerCredalRisk_zeroOneLoss_le_upperCredalRisk hprob h)

/-- On any singleton credal set `{P}`, the credal risk spread vanishes identically. -/
@[simp]
theorem credalRiskSpread_singleton (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) :
    credalRiskSpread {P} ℓ ℋ = 0 := by
  rw [credalRiskSpread_def]
  have hzero : ∀ h : X → Y, upperCredalRisk {P} ℓ h - lowerCredalRisk {P} ℓ h = 0 := fun h ↦ by
    simp [upperCredalRisk_def, lowerCredalRisk_def]
  rcases ℋ.eq_empty_or_nonempty with rfl | hne
  · simp
  · have himg :
        (fun h ↦ upperCredalRisk {P} ℓ h - lowerCredalRisk {P} ℓ h) '' ℋ = {0} := by
      ext x
      simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨h, _, rfl⟩; exact hzero h
      · rintro rfl; obtain ⟨h, hh⟩ := hne; exact ⟨h, hh, hzero h⟩
    rw [himg, csSup_singleton]

/-- For any `h ∈ ℋ` and any two distributions `p, pHat ∈ 𝓟` in a family of probability measures,
$L_p(h) - L_{\hat{p}}(h) \le \Delta(\mathcal{H}, \mathcal{P})$. -/
theorem expectedRisk_sub_le_credalRiskSpread {𝓟 : Set (Measure (X × Y))}
    (hprob : ∀ q ∈ 𝓟, IsProbabilityMeasure q) {ℋ : Set (X → Y)} {h : X → Y} (hh : h ∈ ℋ)
    {p pHat : Measure (X × Y)} (hp : p ∈ 𝓟) (hpHat : pHat ∈ 𝓟) :
    expectedRisk p zeroOneLoss h - expectedRisk pHat zeroOneLoss h ≤
      credalRiskSpread 𝓟 zeroOneLoss ℋ := by
  have hsub : expectedRisk p zeroOneLoss h - expectedRisk pHat zeroOneLoss h ≤
      upperCredalRisk 𝓟 zeroOneLoss h - lowerCredalRisk 𝓟 zeroOneLoss h :=
    sub_le_sub (expectedRisk_zeroOneLoss_le_upperCredalRisk hprob hp h)
      (lowerCredalRisk_le_expectedRisk_zeroOneLoss hpHat h)
  refine hsub.trans ?_
  rw [credalRiskSpread_def]
  refine le_csSup ⟨1, ?_⟩ ⟨h, hh, rfl⟩
  rintro _ ⟨h', _, rfl⟩
  linarith [upperCredalRisk_zeroOneLoss_le_one hprob h',
    lowerCredalRisk_zeroOneLoss_nonneg 𝓟 h']

end CredalSetDefinitions

/-! ### 2. Existential vs. Uniform Credal Realisability and Proof Analysis of Theorem 2 -/

section CredalRealisabilityAndProof

variable {X Y : Type*} [MeasurableSpace (X × Y)]

/-- **Existential credal realisability** (Section 5, Eq. (16), line 346):
there exist a hypothesis $h^* \in \mathcal{H}$ and a distribution $p^* \in \mathcal{P}$ such that
$L_{p^*}(h^*) = 0$. -/
def IsCredalRealisable (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) : Prop :=
  ∃ hStar ∈ ℋ, ∃ pStar ∈ 𝓟, expectedRisk pStar ℓ hStar = 0

/-- Characterization of `IsCredalRealisable`. -/
@[simp, grind =]
theorem isCredalRealisable_iff {𝓟 : Set (Measure (X × Y))} {ℓ : (X → Y) → X × Y → ℝ}
    {ℋ : Set (X → Y)} :
    IsCredalRealisable 𝓟 ℓ ℋ ↔
      ∃ hStar ∈ ℋ, ∃ pStar ∈ 𝓟, expectedRisk pStar ℓ hStar = 0 := by
  rfl

/-- **Uniform credal realisability** (Section 5, Eq. (18), line 372): for every distribution
$p \in \mathcal{P}$, there exists a hypothesis $h_p^* \in \mathcal{H}$ such that
$L_p(h_p^*) = 0$. -/
def IsUniformlyCredalRealisable (𝓟 : Set (Measure (X × Y))) (ℓ : (X → Y) → X × Y → ℝ)
    (ℋ : Set (X → Y)) : Prop :=
  ∀ p ∈ 𝓟, ∃ hStar ∈ ℋ, expectedRisk p ℓ hStar = 0

/-- Characterization of `IsUniformlyCredalRealisable`. -/
@[simp, grind =]
theorem isUniformlyCredalRealisable_iff {𝓟 : Set (Measure (X × Y))}
    {ℓ : (X → Y) → X × Y → ℝ} {ℋ : Set (X → Y)} :
    IsUniformlyCredalRealisable 𝓟 ℓ ℋ ↔
      ∀ p ∈ 𝓟, IsRealisable p ℓ ℋ := by
  rfl

/-- On any nonempty credal set $\mathcal{P}$, uniform credal realisability implies existential
credal realisability. -/
theorem IsUniformlyCredalRealisable.isCredalRealisable {𝓟 : Set (Measure (X × Y))}
    {ℓ : (X → Y) → X × Y → ℝ} {ℋ : Set (X → Y)}
    (hunif : IsUniformlyCredalRealisable 𝓟 ℓ ℋ) (hne : 𝓟.Nonempty) :
    IsCredalRealisable 𝓟 ℓ ℋ := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hStar, hh, hzero⟩ := hunif p hp
  exact ⟨hStar, hh, p, hp, hzero⟩

/-- The set of worst-case `ε`-bad hypotheses
$B_{\mathcal{P}}(\varepsilon) = \{h \in \mathcal{H} : \sup_{p \in \mathcal{P}} L_p(h) >
\varepsilon\}$ from the proof of Theorem 2 (Section 5, line 357). -/
def credalBadHypotheses (𝓟 : Set (Measure (X × Y))) (ℋ : Finset (X → Y)) (ε : ℝ) :
    Finset (X → Y) := by
  classical
  exact ℋ.filter (fun h ↦ ε < upperCredalRisk 𝓟 zeroOneLoss h)

/-- Membership characterization for `credalBadHypotheses`. -/
@[simp, grind =]
theorem mem_credalBadHypotheses_iff {𝓟 : Set (Measure (X × Y))} {ℋ : Finset (X → Y)}
    {ε : ℝ} {h : X → Y} :
    h ∈ credalBadHypotheses 𝓟 ℋ ε ↔ h ∈ ℋ ∧ ε < upperCredalRisk 𝓟 zeroOneLoss h := by
  classical
  simp [credalBadHypotheses]

/-- `credalBadHypotheses 𝓟 ℋ ε` is a subset of `ℋ`. -/
theorem credalBadHypotheses_subset (𝓟 : Set (Measure (X × Y))) (ℋ : Finset (X → Y)) (ε : ℝ) :
    credalBadHypotheses 𝓟 ℋ ε ⊆ ℋ :=
  fun _ hh ↦ (mem_credalBadHypotheses_iff.mp hh).1

/-- The cardinality of `credalBadHypotheses 𝓟 ℋ ε` is at most `ℋ.card`. -/
theorem card_credalBadHypotheses_le (𝓟 : Set (Measure (X × Y))) (ℋ : Finset (X → Y)) (ε : ℝ) :
    (credalBadHypotheses 𝓟 ℋ ε).card ≤ ℋ.card :=
  Finset.card_le_card (credalBadHypotheses_subset 𝓟 ℋ ε)

/-- **Credal bad-hypothesis event equivalence** (Section 5, proof of Theorem 2, analogous to
Eq. (14), lines 360–362):
$\mathbb{P}_{\hat{p}^{\otimes n}}(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) > \varepsilon) =
\mathbb{P}_{\hat{p}^{\otimes n}}(\hat{h}(T) \in B_{\mathcal{P}}(\varepsilon))$. -/
theorem measureReal_upperCredalRisk_gt_eq_mem_credalBadHypotheses {κ : Type*} [Fintype κ]
    (pHat : Measure (X × Y)) (𝓟 : Set (Measure (X × Y))) (ℋ : Finset (X → Y))
    {hHat : (κ → X × Y) → (X → Y)} (hmem : ∀ T, hHat T ∈ ℋ) (ε : ℝ) :
    (Measure.pi fun _ : κ ↦ pHat).real
        {T : κ → X × Y | ε < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} =
      (Measure.pi fun _ : κ ↦ pHat).real
        {T : κ → X × Y | hHat T ∈ credalBadHypotheses 𝓟 ℋ ε} := by
  congr 1; ext T
  simp [mem_credalBadHypotheses_iff, hmem T]

/-- **Credal lower-risk identity under existential credal realisability** (Section 5, proof of
Theorem 2, line 366, under Eq. (16)): if $p^* \in \mathcal{P}$ satisfies
$L_{p^*}(h^*) = 0$, then for every $\hat{p} \in \mathcal{P}$,
$L_{\hat{p}}(h^*) \ge \inf_{p \in \mathcal{P}} L_p(h^*) = 0$. -/
theorem lowerCredalRisk_eq_zero_of_expectedRisk_eq_zero {𝓟 : Set (Measure (X × Y))}
    {pStar pHat : Measure (X × Y)} (hpStar : pStar ∈ 𝓟) (hpHat : pHat ∈ 𝓟)
    {hStar : X → Y} (hzero : expectedRisk pStar zeroOneLoss hStar = 0) :
    lowerCredalRisk 𝓟 zeroOneLoss hStar = 0 ∧
      lowerCredalRisk 𝓟 zeroOneLoss hStar ≤ expectedRisk pHat zeroOneLoss hStar := by
  have hle_zero : lowerCredalRisk 𝓟 zeroOneLoss hStar ≤ 0 :=
    hzero ▸ lowerCredalRisk_le_expectedRisk_zeroOneLoss hpStar hStar
  have heq : lowerCredalRisk 𝓟 zeroOneLoss hStar = 0 :=
    le_antisymm hle_zero (lowerCredalRisk_zeroOneLoss_nonneg 𝓟 hStar)
  exact ⟨heq, lowerCredalRisk_le_expectedRisk_zeroOneLoss hpHat hStar⟩

/-- **Option 1 (aligned training distribution $\hat{p} = p^*$, Section 5, line 370)**:
under `IsRealisable pStar zeroOneLoss ℋ`, Eq. (15) remains valid:
$\mathbb{P}_{p^{*\otimes n}}(\hat{h}(T) \in B_{\mathcal{P}}(\varepsilon)) \le
\mathbb{P}_{p^{*\otimes n}}(\exists h \in B_{\mathcal{P}}(\varepsilon), \hat{L}_T(h) = 0)$. -/
theorem measureReal_mem_credalBadHypotheses_le_of_aligned_training
    {𝓟 : Set (Measure (X × Y))} (pStar : Measure (X × Y)) [IsProbabilityMeasure pStar]
    {n : ℕ} (hn : 0 < n) {ℋ : Finset (X → Y)}
    (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable pStar zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    (ε : ℝ) :
    (Measure.pi fun _ : Fin n ↦ pStar).real
        {T : Fin n → X × Y | hHat T ∈ credalBadHypotheses 𝓟 ℋ ε} ≤
      (Measure.pi fun _ : Fin n ↦ pStar).real
        {T : Fin n → X × Y | ∃ h ∈ credalBadHypotheses 𝓟 ℋ ε,
          empiricalRisk zeroOneLoss T h = 0} := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ pStar
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  rcases hreal with ⟨hStar, hStar_mem, hStar_zero⟩
  have hStar_mem' : hStar ∈ ℋ := Finset.mem_coe.mp hStar_mem
  have hsub : {T : Fin n → X × Y | hHat T ∈ credalBadHypotheses 𝓟 ℋ ε} ⊆
      {T : Fin n → X × Y | ∃ h ∈ credalBadHypotheses 𝓟 ℋ ε,
        empiricalRisk zeroOneLoss T h = 0} ∪
      {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0} := by
    intro T hT
    by_cases hzero : empiricalRisk zeroOneLoss T hStar = 0
    · exact Or.inl ⟨hHat T, hT,
        empiricalRisk_erm_eq_zero_of_empiricalRisk_eq_zero (herm T) hStar_mem hzero⟩
    · exact Or.inr hzero
  have hnull := measureReal_empiricalRisk_zeroOneLoss_ne_zero_of_expectedRisk_eq_zero
    pStar hn (hmeas hStar hStar_mem') hStar_zero
  calc Pn.real {T : Fin n → X × Y | hHat T ∈ credalBadHypotheses 𝓟 ℋ ε}
      ≤ Pn.real ({T : Fin n → X × Y |
          ∃ h ∈ credalBadHypotheses 𝓟 ℋ ε, empiricalRisk zeroOneLoss T h = 0} ∪
        {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0}) :=
        measureReal_mono hsub (measure_ne_top Pn _)
    _ ≤ Pn.real {T : Fin n → X × Y |
          ∃ h ∈ credalBadHypotheses 𝓟 ℋ ε, empiricalRisk zeroOneLoss T h = 0} +
        Pn.real {T : Fin n → X × Y | empiricalRisk zeroOneLoss T hStar ≠ 0} :=
        measureReal_union_le _ _
    _ = Pn.real {T : Fin n → X × Y |
          ∃ h ∈ credalBadHypotheses 𝓟 ℋ ε, empiricalRisk zeroOneLoss T h = 0} := by
        rw [hnull, add_zero]

/-- **Option 2 (uniform credal realisability, Section 5, Eq. (18), lines 371–378)**:
under `IsUniformlyCredalRealisable 𝓟 zeroOneLoss ℋ`, for every $\hat{p} \in \mathcal{P}$,
Eq. (15) holds:
$\mathbb{P}_{\hat{p}^{\otimes n}}(\hat{h}(T) \in B_{\mathcal{P}}(\varepsilon)) \le
\mathbb{P}_{\hat{p}^{\otimes n}}(\exists h \in B_{\mathcal{P}}(\varepsilon), \hat{L}_T(h) = 0)$. -/
theorem measureReal_mem_credalBadHypotheses_le_of_isUniformlyCredalRealisable
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hunif : IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    (ε : ℝ) :
    (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y | hHat T ∈ credalBadHypotheses 𝓟 ℋ ε} ≤
      (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y | ∃ h ∈ credalBadHypotheses 𝓟 ℋ ε,
          empiricalRisk zeroOneLoss T h = 0} := by
  have := hprob pHat hpHat
  exact measureReal_mem_credalBadHypotheses_le_of_aligned_training
    pHat hn hmeas (hunif pHat hpHat) herm ε

end CredalRealisabilityAndProof

/-! ### 3. Sharp Repaired Credal PAC Bounds (Theorem 2, Eq. (17)) -/

section CredalPACBounds

variable {X Y : Type*} [MeasurableSpace (X × Y)]

private lemma upperCredalRisk_le_add_of_oscillation {𝓟 : Set (Measure (X × Y))}
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {h : X → Y} {Δ : ℝ}
    (hΔ : ∀ p ∈ 𝓟, expectedRisk p zeroOneLoss h - expectedRisk pHat zeroOneLoss h ≤ Δ) :
    upperCredalRisk 𝓟 zeroOneLoss h ≤ expectedRisk pHat zeroOneLoss h + Δ := by
  rw [upperCredalRisk_def]
  refine csSup_le (Set.Nonempty.image _ ⟨pHat, hpHat⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  linarith [hΔ p hp]

/-- The canonical credal PAC error threshold
$\varepsilon(\mathcal{H}, \mathcal{P}, n, \delta) =
\Delta(\mathcal{H}, \mathcal{P}) + \frac{\log |\mathcal{H}| + \log(1/\delta)}{n}$
depending solely on $\mathcal{H}$, $\mathcal{P}$, $n$, and $\delta$ (Section 5, Theorem 2,
Eq. (17), lines 349–352). -/
def credalPACEpsilon (𝓟 : Set (Measure (X × Y))) (ℋ : Finset (X → Y)) (n : ℕ) (δ : ℝ) : ℝ :=
  credalRiskSpread 𝓟 zeroOneLoss (ℋ : Set (X → Y)) + realisablePACEpsilon ℋ.card n δ

/-- Definitional expansion of `credalPACEpsilon`. -/
lemma credalPACEpsilon_def (𝓟 : Set (Measure (X × Y))) (ℋ : Finset (X → Y)) (n : ℕ) (δ : ℝ) :
    credalPACEpsilon 𝓟 ℋ n δ =
      credalRiskSpread 𝓟 zeroOneLoss (ℋ : Set (X → Y)) + realisablePACEpsilon ℋ.card n δ := by
  rfl

/-- On any singleton credal set `{P}`, `credalPACEpsilon` reduces to `realisablePACEpsilon`. -/
@[simp]
theorem credalPACEpsilon_singleton (P : Measure (X × Y)) (ℋ : Finset (X → Y)) (n : ℕ) (δ : ℝ) :
    credalPACEpsilon {P} ℋ n δ = realisablePACEpsilon ℋ.card n δ := by
  rw [credalPACEpsilon_def, credalRiskSpread_singleton, zero_add]

/-- **Uniform training-distribution PAC bound across a credal set**: under uniform credal
realisability (Eq. (18)), for every $\hat{p} \in \mathcal{P}$, $n > 0$, and $\delta > 0$,
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(L_{\hat{p}}(\hat{h}(T)) >
  \frac{\log |\mathcal{H}| + \log(1/\delta)}{n}\right) \le \delta$. -/
theorem measureReal_expectedRisk_erm_gt_le_of_isUniformlyCredalRealisable
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hunif : IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y |
          realisablePACEpsilon ℋ.card n δ < expectedRisk pHat zeroOneLoss (hHat T)} ≤ δ := by
  have := hprob pHat hpHat
  exact measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le
    pHat hn hmeas (hunif pHat hpHat) herm hδ

/-- **Repaired Theorem 2 (Eq. (17)) under additive credal risk variation $\Delta$**: if
$\forall h \in \mathcal{H}, \forall p \in \mathcal{P}, L_p(h) - L_{\hat{p}}(h) \le \Delta$ and
$\mathcal{H}$ is realisable under $\hat{p} \in \mathcal{P}$, then for every $\varepsilon$,
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) >
  \varepsilon\right) \le |\mathcal{H}| \exp(-(\varepsilon - \Delta) n)$. -/
theorem measureReal_upperCredalRisk_erm_gt_le_of_oscillation
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable pHat zeroOneLoss (ℋ : Set (X → Y)))
    {Δ : ℝ} (hΔ : ∀ h ∈ ℋ, ∀ p ∈ 𝓟,
      expectedRisk p zeroOneLoss h - expectedRisk pHat zeroOneLoss h ≤ Δ)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    (ε : ℝ) :
    (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y | ε < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ≤
      (ℋ.card : ℝ) * Real.exp (-(ε - Δ) * (n : ℝ)) := by
  have := hprob pHat hpHat
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ pHat
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hsub : {T : Fin n → X × Y | ε < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ⊆
      {T : Fin n → X × Y | ε - Δ < expectedRisk pHat zeroOneLoss (hHat T)} := by
    intro T hT
    have hT' : ε < upperCredalRisk 𝓟 zeroOneLoss (hHat T) := by
      simpa only [mem_ofPred_eq] using hT
    have hsup := upperCredalRisk_le_add_of_oscillation hpHat
      (hΔ (hHat T) (Finset.mem_coe.mp (herm T).1))
    change ε - Δ < expectedRisk pHat zeroOneLoss (hHat T); linarith
  exact (measureReal_mono hsub (measure_ne_top Pn _)).trans
    (measureReal_expectedRisk_erm_gt_le_card_mul_exp pHat hn hmeas hreal herm (ε - Δ))

/-- **Confidence form ($1 - \delta$) of repaired Theorem 2 (Eq. (17)) under additive credal risk
variation $\Delta$**: with probability at least $1 - \delta$ under $\hat{p}^{\otimes n}$,
$\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) \le \Delta +
\frac{\log |\mathcal{H}| + \log(1/\delta)}{n}$. -/
theorem measureReal_upperCredalRisk_erm_le_oscillation_add_ge
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable pHat zeroOneLoss (ℋ : Set (X → Y)))
    {Δ : ℝ} (hΔ : ∀ h ∈ ℋ, ∀ p ∈ 𝓟,
      expectedRisk p zeroOneLoss h - expectedRisk pHat zeroOneLoss h ≤ Δ)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ pHat).real
      {T : Fin n → X × Y |
        upperCredalRisk 𝓟 zeroOneLoss (hHat T) ≤
          Δ + realisablePACEpsilon ℋ.card n δ} := by
  have := hprob pHat hpHat
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ pHat
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hbase := measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge
    pHat hn hmeas hreal herm hδ
  have hsub : {T : Fin n → X × Y |
      expectedRisk pHat zeroOneLoss (hHat T) ≤ realisablePACEpsilon ℋ.card n δ} ⊆
      {T : Fin n → X × Y |
        upperCredalRisk 𝓟 zeroOneLoss (hHat T) ≤ Δ + realisablePACEpsilon ℋ.card n δ} := by
    intro T hT
    have hT' : expectedRisk pHat zeroOneLoss (hHat T) ≤ realisablePACEpsilon ℋ.card n δ := by
      simpa only [mem_ofPred_eq] using hT
    have hsup := upperCredalRisk_le_add_of_oscillation hpHat
      (hΔ (hHat T) (Finset.mem_coe.mp (herm T).1))
    change upperCredalRisk 𝓟 zeroOneLoss (hHat T) ≤ Δ + realisablePACEpsilon ℋ.card n δ; linarith
  exact hbase.trans (measureReal_mono hsub (measure_ne_top Pn _))

/-- **Canonical repaired Theorem 2 (Eq. (17), tail form) under aligned training (Option 1,
line 370)**: using only `IsRealisable pHat zeroOneLoss ℋ` (zero auxiliary `hΔ`/`hdom` hypotheses),
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) >
  \varepsilon(\mathcal{H}, \mathcal{P}, n, \delta)\right) \le \delta$. -/
theorem measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le_of_aligned_training
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable pHat zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y |
          credalPACEpsilon 𝓟 ℋ n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ≤ δ := by
  have := hprob pHat hpHat
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ pHat
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hsub : {T : Fin n → X × Y |
      credalPACEpsilon 𝓟 ℋ n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ⊆
      {T : Fin n → X × Y |
        realisablePACEpsilon ℋ.card n δ < expectedRisk pHat zeroOneLoss (hHat T)} := by
    intro T hT
    have hT' : credalPACEpsilon 𝓟 ℋ n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T) := by
      simpa only [mem_ofPred_eq] using hT
    have hsup := upperCredalRisk_le_add_of_oscillation hpHat
      (fun _ hp ↦ expectedRisk_sub_le_credalRiskSpread hprob (herm T).1 hp hpHat)
    rw [credalPACEpsilon_def] at hT'
    change realisablePACEpsilon ℋ.card n δ < expectedRisk pHat zeroOneLoss (hHat T); linarith
  exact (measureReal_mono hsub (measure_ne_top Pn _)).trans
    (measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le pHat hn hmeas hreal herm hδ)

/-- **Canonical repaired Theorem 2 (Eq. (17), confidence form) under aligned training (Option 1,
line 370)**: using only `IsRealisable pHat zeroOneLoss ℋ`,
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) \le
  \varepsilon(\mathcal{H}, \mathcal{P}, n, \delta)\right) \ge 1 - \delta$. -/
theorem measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge_of_aligned_training
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable pHat zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ pHat).real
      {T : Fin n → X × Y |
        upperCredalRisk 𝓟 zeroOneLoss (hHat T) ≤ credalPACEpsilon 𝓟 ℋ n δ} := by
  simpa only [credalPACEpsilon_def] using
    measureReal_upperCredalRisk_erm_le_oscillation_add_ge hprob hpHat hn hmeas hreal
      (fun _ hh _ hp ↦ expectedRisk_sub_le_credalRiskSpread hprob (Finset.mem_coe.mpr hh) hp hpHat)
      herm hδ

/-- **Canonical repaired Theorem 2 (Eq. (17), tail form) under uniform credal realisability
(Option 2, Eq. (18), line 372)**: using only `IsUniformlyCredalRealisable 𝓟 zeroOneLoss ℋ` (zero
auxiliary `hΔ`/`hdom` hypotheses), for every $\hat{p} \in \mathcal{P}$,
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) >
  \varepsilon(\mathcal{H}, \mathcal{P}, n, \delta)\right) \le \delta$. -/
theorem measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hunif : IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y |
          credalPACEpsilon 𝓟 ℋ n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ≤ δ :=
  measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le_of_aligned_training
    hprob hpHat hn hmeas (hunif pHat hpHat) herm hδ

/-- **Canonical repaired Theorem 2 (Eq. (17), confidence form) under uniform credal realisability
(Option 2, Eq. (18), line 372)**: using only `IsUniformlyCredalRealisable 𝓟 zeroOneLoss ℋ`, for
every $\hat{p} \in \mathcal{P}$,
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) \le
  \varepsilon(\mathcal{H}, \mathcal{P}, n, \delta)\right) \ge 1 - \delta$. -/
theorem measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hunif : IsUniformlyCredalRealisable 𝓟 zeroOneLoss (ℋ : Set (X → Y)))
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ pHat).real
      {T : Fin n → X × Y |
        upperCredalRisk 𝓟 zeroOneLoss (hHat T) ≤ credalPACEpsilon 𝓟 ℋ n δ} :=
  measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge_of_aligned_training
    hprob hpHat hn hmeas (hunif pHat hpHat) herm hδ

/-- **Repaired Theorem 2 (Eq. (17)) under multiplicative credal risk dominance**: if every
$p \in \mathcal{P}$ satisfies $L_p(h) \le c \cdot L_{\hat{p}}(h)$ for all $h \in \mathcal{H}$ with
$c > 0$, and $\mathcal{H}$ is realisable under $\hat{p} \in \mathcal{P}$, then for every
$\delta > 0$,
$\mathbb{P}_{T \sim \hat{p}^{\otimes n}}\left(\sup_{p \in \mathcal{P}} L_p(\hat{h}(T)) >
  c \cdot \frac{\log |\mathcal{H}| + \log(1/\delta)}{n}\right) \le \delta$. -/
theorem measureReal_upperCredalRisk_erm_gt_le_of_dominance
    {𝓟 : Set (Measure (X × Y))} (hprob : ∀ p ∈ 𝓟, IsProbabilityMeasure p)
    {pHat : Measure (X × Y)} (hpHat : pHat ∈ 𝓟) {n : ℕ} (hn : 0 < n)
    {ℋ : Finset (X → Y)} (hmeas : ∀ h ∈ ℋ, MeasurableSet (errorEvent h))
    (hreal : IsRealisable pHat zeroOneLoss (ℋ : Set (X → Y)))
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ h ∈ ℋ, ∀ p ∈ 𝓟, expectedRisk p zeroOneLoss h ≤ c * expectedRisk pHat zeroOneLoss h)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer zeroOneLoss (ℋ : Set (X → Y)) T (hHat T))
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ pHat).real
        {T : Fin n → X × Y |
          c * realisablePACEpsilon ℋ.card n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ≤ δ := by
  have := hprob pHat hpHat
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ pHat
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  have hsub : {T : Fin n → X × Y |
      c * realisablePACEpsilon ℋ.card n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T)} ⊆
      {T : Fin n → X × Y |
        realisablePACEpsilon ℋ.card n δ < expectedRisk pHat zeroOneLoss (hHat T)} := by
    intro T hT
    have hT' : c * realisablePACEpsilon ℋ.card n δ < upperCredalRisk 𝓟 zeroOneLoss (hHat T) := by
      simpa only [mem_ofPred_eq] using hT
    have hHat_in : hHat T ∈ ℋ := Finset.mem_coe.mp (herm T).1
    have hsup_le : upperCredalRisk 𝓟 zeroOneLoss (hHat T) ≤
        c * expectedRisk pHat zeroOneLoss (hHat T) := by
      rw [upperCredalRisk_def]
      refine csSup_le (Set.Nonempty.image _ ⟨pHat, hpHat⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hdom (hHat T) hHat_in p hp
    exact lt_of_mul_lt_mul_left (hT'.trans_le hsup_le) hc.le
  exact (measureReal_mono hsub (measure_ne_top Pn _)).trans
    (measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le pHat hn hmeas hreal herm hδ)

end CredalPACBounds

end Papers.arxiv_2402_14759
