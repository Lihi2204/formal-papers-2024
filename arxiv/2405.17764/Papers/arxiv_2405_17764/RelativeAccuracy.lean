module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin,
   Chen Jiang, Dongyeop Kang, "BBScoreV2: Learning Time-Evolution and Latent Alignment from
   Stochastic Representation", arXiv:2405.17764 (v4), https://arxiv.org/abs/2405.17764. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17764.BBScore

/-!
# Relative Coherence Accuracy and Joint Witness (`arXiv:2405.17764v4`, Section 5.2)

This module formalizes the pairwise relative coherence accuracy metric from Zhang, Sheng, Lin,
Jiang, and Kang (`arXiv:2405.17764v4`, Section 5.2; `arXiv:2405.17764v1`, Section 4.3) together
with an intended-domain joint non-vacuity witness across the full generative, estimation, and
coherence-evaluation pipeline under standard Lean axioms:

1. **Pairwise directional coherence indicator (`relativeAccIndicator`)**: for two strict coherence
   relations `gtB` (model-based) and `gtC` (ground-truth), `f(a₁, a₂) ∈ {0, 1}` equals `1` when
   `((a₁ >_B a₂) ∧ (a₁ >_c a₂)) ∨ ((a₁ <_B a₂) ∧ (a₁ <_c a₂))` and `0` otherwise, satisfying
   `|f(a₁, a₂)| = f(a₁, a₂)`, `0 ≤ f(a₁, a₂) ≤ 1`, and symmetry `f(a₁, a₂) = f(a₂, a₁)`.
2. **Corpus-level relative accuracy (`relativeAccuracy`, `bbRelativeAccuracy`,
   `bbRelativeAccuracyVarLen`)**: defines
   `Accuracy(A₁, A₂) = (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, |f(a₁, a₂)|) / (|A₁| |A₂|)`, proves sharp `[0, 1]`
   bounds (`relativeAccuracy_nonneg`, `relativeAccuracy_le_one`), characterizes the boundary
   values `1` and `0` on nonempty finite corpora (`relativeAccuracy_eq_one_iff`,
   `relativeAccuracy_eq_zero_iff`, `relativeAccuracy_eq_one_of_forall_gtC`,
   `relativeAccuracy_eq_zero_of_forall_gtC`), and specializes to `bbScore` on both fixed-horizon
   and variable-length article corpora (`bbRelativeAccIndicator`, `bbRelativeAccuracy`,
   `bbRelativeAccuracyVarLen`).
3. **Intended-domain joint witness (`intended_domain_joint_witness`)**: instantiates the full
   model on two-dimensional canonical Wiener path space `piGluedWienerMeasure (Fin 2)` with
   `T = 3`, `d = 2`, non-diagonal spatial factor `Wmat = !![2, 1; 1, 2]`, two non-collinear
   perturbed trajectories `barS₀, barS₁`, and a coherent linear trajectory `barSCoh`, verifying
   simultaneously the matrix-normal law, chi-squared `bbScore` law, expectation `1`, variance
   `1 / 2`, positive-definite pooled scatter and covariance MLE `widehat{Σ}`, strict positivity
   `0 < bbScore widehat{Σ} barS₀`, and perfect relative accuracy
   `bbRelativeAccuracy widehat{Σ} ... {barSCoh} {barS₀} = 1`.

## Main declarations

* `Papers.«arxiv-2405.17764».relativeAccIndicator`,
  `Papers.«arxiv-2405.17764».relativeAccIndicator_def`,
  `Papers.«arxiv-2405.17764».relativeAccIndicator_of_agree`,
  `Papers.«arxiv-2405.17764».relativeAccIndicator_of_not_agree`,
  `Papers.«arxiv-2405.17764».abs_relativeAccIndicator`,
  `Papers.«arxiv-2405.17764».relativeAccIndicator_nonneg`,
  `Papers.«arxiv-2405.17764».relativeAccIndicator_le_one`,
  `Papers.«arxiv-2405.17764».relativeAccIndicator_comm`.
* `Papers.«arxiv-2405.17764».relativeAccuracy`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_def`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_eq_sum_indicator`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_nonneg`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_le_one`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_eq_one_iff`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_eq_zero_iff`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_eq_one_of_forall_gtC`,
  `Papers.«arxiv-2405.17764».relativeAccuracy_eq_zero_of_forall_gtC`.
* `Papers.«arxiv-2405.17764».bbRelativeAccIndicator`,
  `Papers.«arxiv-2405.17764».bbRelativeAccIndicator_def`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracy`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracy_def`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracy_nonneg`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracy_le_one`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracy_eq_one_iff`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracy_eq_zero_iff`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracyVarLen`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracyVarLen_def`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracyVarLen_nonneg`,
  `Papers.«arxiv-2405.17764».bbRelativeAccuracyVarLen_le_one`.
* `Papers.«arxiv-2405.17764».intended_domain_joint_witness`.

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 5.2; pairwise relative accuracy
  definition from `arXiv:2405.17764v1`, Section 4.3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix MatrixOrder NNReal

namespace Papers.arxiv_2405_17764

/-! ### Relative Coherence Accuracy -/

section RelativeAccuracy

/-- Pairwise directional agreement indicator `f(a₁, a₂) ∈ {0, 1}` for two strict coherence
relations `gtB` (model-based) and `gtC` (ground-truth), returning `1` when
`(gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁)` and `0` otherwise. -/
def relativeAccIndicator {α : Type*} (gtB gtC : α → α → Prop) (a₁ a₂ : α) : ℝ := by
  classical
  exact if (gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁) then 1 else 0

/-- Definitional unfolding of `relativeAccIndicator`. -/
theorem relativeAccIndicator_def {α : Type*} (gtB gtC : α → α → Prop) (a₁ a₂ : α) :
    relativeAccIndicator gtB gtC a₁ a₂ = by
      classical
      exact if (gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁) then 1 else 0 := by rfl

/-- Evaluation of `relativeAccIndicator` when the two orderings agree. -/
@[simp, grind =]
theorem relativeAccIndicator_of_agree {α : Type*} {gtB gtC : α → α → Prop} {a₁ a₂ : α}
    (h : (gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁)) :
    relativeAccIndicator gtB gtC a₁ a₂ = 1 := by
  classical
  simp [relativeAccIndicator_def, h]

/-- Evaluation of `relativeAccIndicator` when the two orderings do not strictly agree. -/
@[simp, grind =]
theorem relativeAccIndicator_of_not_agree {α : Type*} {gtB gtC : α → α → Prop} {a₁ a₂ : α}
    (h : ¬ ((gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁))) :
    relativeAccIndicator gtB gtC a₁ a₂ = 0 := by
  classical
  simp [relativeAccIndicator_def, h]

/-- `relativeAccIndicator` takes values in `{0, 1}` and therefore equals its absolute value. -/
@[simp]
theorem abs_relativeAccIndicator {α : Type*} (gtB gtC : α → α → Prop) (a₁ a₂ : α) :
    |relativeAccIndicator gtB gtC a₁ a₂| = relativeAccIndicator gtB gtC a₁ a₂ := by
  classical
  rw [relativeAccIndicator_def]
  split_ifs <;> simp

/-- `relativeAccIndicator` is nonnegative. -/
theorem relativeAccIndicator_nonneg {α : Type*} (gtB gtC : α → α → Prop) (a₁ a₂ : α) :
    0 ≤ relativeAccIndicator gtB gtC a₁ a₂ := by
  classical
  rw [relativeAccIndicator_def]
  split_ifs <;> norm_num

/-- `relativeAccIndicator` is at most `1`. -/
theorem relativeAccIndicator_le_one {α : Type*} (gtB gtC : α → α → Prop) (a₁ a₂ : α) :
    relativeAccIndicator gtB gtC a₁ a₂ ≤ 1 := by
  classical
  rw [relativeAccIndicator_def]
  split_ifs <;> norm_num

/-- `relativeAccIndicator` is symmetric in its two article arguments. -/
theorem relativeAccIndicator_comm {α : Type*} (gtB gtC : α → α → Prop) (a₁ a₂ : α) :
    relativeAccIndicator gtB gtC a₁ a₂ = relativeAccIndicator gtB gtC a₂ a₁ := by
  classical
  simp only [relativeAccIndicator_def, or_comm]

/-- **Relative accuracy** across finite corpora `A₁, A₂`:
`Accuracy(A₁, A₂) = (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, |f(a₁, a₂)|) / (|A₁| |A₂|)`. -/
def relativeAccuracy {α : Type*} (gtB gtC : α → α → Prop) (A₁ A₂ : Finset α) : ℝ :=
  (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, |relativeAccIndicator gtB gtC a₁ a₂|) /
    ((A₁.card : ℝ) * (A₂.card : ℝ))

/-- Definitional unfolding of `relativeAccuracy`. -/
theorem relativeAccuracy_def {α : Type*} (gtB gtC : α → α → Prop) (A₁ A₂ : Finset α) :
    relativeAccuracy gtB gtC A₁ A₂ =
      (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, |relativeAccIndicator gtB gtC a₁ a₂|) /
        ((A₁.card : ℝ) * (A₂.card : ℝ)) := by rfl

/-- `relativeAccuracy` without absolute-value bars, since `relativeAccIndicator` is nonnegative. -/
theorem relativeAccuracy_eq_sum_indicator {α : Type*} (gtB gtC : α → α → Prop)
    (A₁ A₂ : Finset α) :
    relativeAccuracy gtB gtC A₁ A₂ =
      (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, relativeAccIndicator gtB gtC a₁ a₂) /
        ((A₁.card : ℝ) * (A₂.card : ℝ)) := by
  simp only [relativeAccuracy_def, abs_relativeAccIndicator]

/-- `relativeAccuracy` is always nonnegative. -/
theorem relativeAccuracy_nonneg {α : Type*} (gtB gtC : α → α → Prop) (A₁ A₂ : Finset α) :
    0 ≤ relativeAccuracy gtB gtC A₁ A₂ := by
  rw [relativeAccuracy_eq_sum_indicator]
  refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦
    relativeAccIndicator_nonneg gtB gtC a₁ a₂

/-- `relativeAccuracy` is always at most `1`. -/
theorem relativeAccuracy_le_one {α : Type*} (gtB gtC : α → α → Prop) (A₁ A₂ : Finset α) :
    relativeAccuracy gtB gtC A₁ A₂ ≤ 1 := by
  rw [relativeAccuracy_eq_sum_indicator]
  have hden_nonneg : 0 ≤ (A₁.card : ℝ) * (A₂.card : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum_le :
      (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, relativeAccIndicator gtB gtC a₁ a₂) ≤
        (A₁.card : ℝ) * (A₂.card : ℝ) := by
    calc
      (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, relativeAccIndicator gtB gtC a₁ a₂)
          ≤ ∑ _a₁ ∈ A₁, ∑ _a₂ ∈ A₂, (1 : ℝ) :=
            Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦
              relativeAccIndicator_le_one gtB gtC a₁ a₂
      _ = (A₁.card : ℝ) * (A₂.card : ℝ) := by simp
  rcases hden_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hsum_le

/-- For nonempty finite corpora `A₁, A₂`, `relativeAccuracy gtB gtC A₁ A₂ = 1` holds if and only
if the orderings agree on every pair `(a₁, a₂) ∈ A₁ × A₂`. -/
theorem relativeAccuracy_eq_one_iff {α : Type*} (gtB gtC : α → α → Prop)
    {A₁ A₂ : Finset α} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    relativeAccuracy gtB gtC A₁ A₂ = 1 ↔
      ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, (gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁) := by
  have hden_pos : 0 < (A₁.card : ℝ) * (A₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr h₁.card_pos) (Nat.cast_pos.mpr h₂.card_pos)
  have hcard_sum : (∑ _a₁ ∈ A₁, ∑ _a₂ ∈ A₂, (1 : ℝ)) = (A₁.card : ℝ) * (A₂.card : ℝ) := by
    simp
  rw [relativeAccuracy_eq_sum_indicator, div_eq_one_iff_eq hden_pos.ne', ← hcard_sum,
    Finset.sum_eq_sum_iff_of_le (fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦
      relativeAccIndicator_le_one gtB gtC a₁ a₂)]
  refine ⟨fun hall a₁ ha₁ a₂ ha₂ ↦ ?_, fun hall a₁ ha₁ ↦ ?_⟩
  · have hrow := (Finset.sum_eq_sum_iff_of_le (fun a₂ _ ↦
      relativeAccIndicator_le_one gtB gtC a₁ a₂)).mp (hall a₁ ha₁) a₂ ha₂
    by_contra hnot
    rw [relativeAccIndicator_of_not_agree hnot] at hrow
    exact zero_ne_one hrow
  · refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    exact relativeAccIndicator_of_agree (hall a₁ ha₁ a₂ ha₂)

/-- For nonempty finite corpora `A₁, A₂`, `relativeAccuracy gtB gtC A₁ A₂ = 0` holds if and only
if the orderings fail to agree on every pair `(a₁, a₂) ∈ A₁ × A₂`. -/
theorem relativeAccuracy_eq_zero_iff {α : Type*} (gtB gtC : α → α → Prop)
    {A₁ A₂ : Finset α} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    relativeAccuracy gtB gtC A₁ A₂ = 0 ↔
      ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ¬ ((gtB a₁ a₂ ∧ gtC a₁ a₂) ∨ (gtB a₂ a₁ ∧ gtC a₂ a₁)) := by
  have hden_pos : 0 < (A₁.card : ℝ) * (A₂.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr h₁.card_pos) (Nat.cast_pos.mpr h₂.card_pos)
  rw [relativeAccuracy_eq_sum_indicator, div_eq_zero_iff, or_iff_left hden_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun a₁ _ ↦ Finset.sum_nonneg fun a₂ _ ↦
      relativeAccIndicator_nonneg gtB gtC a₁ a₂)]
  refine ⟨fun hall a₁ ha₁ a₂ ha₂ ↦ ?_, fun hall a₁ ha₁ ↦ ?_⟩
  · have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun a₂ _ ↦
      relativeAccIndicator_nonneg gtB gtC a₁ a₂)).mp (hall a₁ ha₁) a₂ ha₂
    intro hagree
    rw [relativeAccIndicator_of_agree hagree] at hrow
    exact one_ne_zero hrow
  · refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_
    exact relativeAccIndicator_of_not_agree (hall a₁ ha₁ a₂ ha₂)

/-- When `gtC` is asymmetric and holds for every pair `(a₁, a₂) ∈ A₁ × A₂` (as when `A₁` consists
of coherent reference articles and `A₂` of less-coherent perturbations), `relativeAccuracy` equals
`1` iff `gtB a₁ a₂` holds on every pair. -/
theorem relativeAccuracy_eq_one_of_forall_gtC {α : Type*} (gtB gtC : α → α → Prop)
    (hasym : ∀ x y, gtC x y → ¬ gtC y x) {A₁ A₂ : Finset α} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hC : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, gtC a₁ a₂) :
    relativeAccuracy gtB gtC A₁ A₂ = 1 ↔ ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, gtB a₁ a₂ := by
  rw [relativeAccuracy_eq_one_iff gtB gtC h₁ h₂]
  refine ⟨fun hall a₁ ha₁ a₂ ha₂ ↦ ?_, fun hall a₁ ha₁ a₂ ha₂ ↦ Or.inl ⟨hall a₁ ha₁ a₂ ha₂,
    hC a₁ ha₁ a₂ ha₂⟩⟩
  rcases hall a₁ ha₁ a₂ ha₂ with ⟨hB, _⟩ | ⟨_, hC_rev⟩
  · exact hB
  · exact absurd hC_rev (hasym a₁ a₂ (hC a₁ ha₁ a₂ ha₂))

/-- When `gtC` is asymmetric and holds for every pair `(a₁, a₂) ∈ A₁ × A₂`, `relativeAccuracy`
equals `0` iff `¬ gtB a₁ a₂` holds on every pair. -/
theorem relativeAccuracy_eq_zero_of_forall_gtC {α : Type*} (gtB gtC : α → α → Prop)
    (hasym : ∀ x y, gtC x y → ¬ gtC y x) {A₁ A₂ : Finset α} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (hC : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, gtC a₁ a₂) :
    relativeAccuracy gtB gtC A₁ A₂ = 0 ↔ ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ¬ gtB a₁ a₂ := by
  rw [relativeAccuracy_eq_zero_iff gtB gtC h₁ h₂]
  refine ⟨fun hall a₁ ha₁ a₂ ha₂ hB ↦ hall a₁ ha₁ a₂ ha₂ (Or.inl ⟨hB, hC a₁ ha₁ a₂ ha₂⟩),
    fun hall a₁ ha₁ a₂ ha₂ hagree ↦ ?_⟩
  rcases hagree with ⟨hB, _⟩ | ⟨_, hC_rev⟩
  · exact hall a₁ ha₁ a₂ ha₂ hB
  · exact hasym a₁ a₂ (hC a₁ ha₁ a₂ ha₂) hC_rev

/-- Pairwise directional agreement indicator specialized to `bbScore`, where smaller `bbScore`
indicates higher coherence (`a₁ >_B a₂ ↔ bbScore SigmaHat a₁ < bbScore SigmaHat a₂`). -/
def bbRelativeAccIndicator {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    (a₁ a₂ : Fin (T + 1) → Fin d → ℝ) : ℝ :=
  relativeAccIndicator (fun x y ↦ bbScore SigmaHat x < bbScore SigmaHat y) gtC a₁ a₂

/-- Definitional unfolding of `bbRelativeAccIndicator`. -/
theorem bbRelativeAccIndicator_def {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    (a₁ a₂ : Fin (T + 1) → Fin d → ℝ) :
    bbRelativeAccIndicator SigmaHat gtC a₁ a₂ =
      relativeAccIndicator (fun x y ↦ bbScore SigmaHat x < bbScore SigmaHat y) gtC a₁ a₂ := by rfl

/-- Relative accuracy of `bbScore` across finite corpora `A₁, A₂` of length-`(T + 1)`
sequences. -/
def bbRelativeAccuracy {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Fin (T + 1) → Fin d → ℝ)) : ℝ :=
  relativeAccuracy (fun x y ↦ bbScore SigmaHat x < bbScore SigmaHat y) gtC A₁ A₂

/-- Definitional unfolding of `bbRelativeAccuracy`. -/
theorem bbRelativeAccuracy_def {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Fin (T + 1) → Fin d → ℝ)) :
    bbRelativeAccuracy SigmaHat gtC A₁ A₂ =
      relativeAccuracy (fun x y ↦ bbScore SigmaHat x < bbScore SigmaHat y) gtC A₁ A₂ := by rfl

/-- `bbRelativeAccuracy` is nonnegative. -/
theorem bbRelativeAccuracy_nonneg {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Fin (T + 1) → Fin d → ℝ)) :
    0 ≤ bbRelativeAccuracy SigmaHat gtC A₁ A₂ := by
  exact relativeAccuracy_nonneg _ gtC A₁ A₂

/-- `bbRelativeAccuracy` is at most `1`. -/
theorem bbRelativeAccuracy_le_one {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Fin (T + 1) → Fin d → ℝ)) :
    bbRelativeAccuracy SigmaHat gtC A₁ A₂ ≤ 1 := by
  exact relativeAccuracy_le_one _ gtC A₁ A₂

/-- Characterization of `bbRelativeAccuracy = 1` on nonempty finite corpora. -/
theorem bbRelativeAccuracy_eq_one_iff {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    {A₁ A₂ : Finset (Fin (T + 1) → Fin d → ℝ)} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    bbRelativeAccuracy SigmaHat gtC A₁ A₂ = 1 ↔
      ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂,
        (bbScore SigmaHat a₁ < bbScore SigmaHat a₂ ∧ gtC a₁ a₂) ∨
          (bbScore SigmaHat a₂ < bbScore SigmaHat a₁ ∧ gtC a₂ a₁) := by
  exact relativeAccuracy_eq_one_iff _ gtC h₁ h₂

/-- Characterization of `bbRelativeAccuracy = 0` on nonempty finite corpora. -/
theorem bbRelativeAccuracy_eq_zero_iff {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Fin (T + 1) → Fin d → ℝ) → (Fin (T + 1) → Fin d → ℝ) → Prop)
    {A₁ A₂ : Finset (Fin (T + 1) → Fin d → ℝ)} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) :
    bbRelativeAccuracy SigmaHat gtC A₁ A₂ = 0 ↔
      ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂,
        ¬ ((bbScore SigmaHat a₁ < bbScore SigmaHat a₂ ∧ gtC a₁ a₂) ∨
          (bbScore SigmaHat a₂ < bbScore SigmaHat a₁ ∧ gtC a₂ a₁)) := by
  exact relativeAccuracy_eq_zero_iff _ gtC h₁ h₂

/-- Relative accuracy of `bbScore` across variable-length corpora
`Σ T : ℕ, Fin (T + 1) → Fin d → ℝ`, using scale invariance of `bbScore` across horizons `T`. -/
def bbRelativeAccuracyVarLen {d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ)) : ℝ :=
  relativeAccuracy (fun x y ↦ bbScore SigmaHat x.2 < bbScore SigmaHat y.2) gtC A₁ A₂

/-- Definitional unfolding of `bbRelativeAccuracyVarLen`. -/
theorem bbRelativeAccuracyVarLen_def {d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ)) :
    bbRelativeAccuracyVarLen SigmaHat gtC A₁ A₂ =
      relativeAccuracy (fun x y ↦ bbScore SigmaHat x.2 < bbScore SigmaHat y.2) gtC A₁ A₂ := by rfl

/-- `bbRelativeAccuracyVarLen` is nonnegative. -/
theorem bbRelativeAccuracyVarLen_nonneg {d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ)) :
    0 ≤ bbRelativeAccuracyVarLen SigmaHat gtC A₁ A₂ := by
  exact relativeAccuracy_nonneg _ gtC A₁ A₂

/-- `bbRelativeAccuracyVarLen` is at most `1`. -/
theorem bbRelativeAccuracyVarLen_le_one {d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (gtC : (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ) → Prop)
    (A₁ A₂ : Finset (Σ T : ℕ, Fin (T + 1) → Fin d → ℝ)) :
    bbRelativeAccuracyVarLen SigmaHat gtC A₁ A₂ ≤ 1 := by
  exact relativeAccuracy_le_one _ gtC A₁ A₂

end RelativeAccuracy

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section JointWitness

private lemma posDef_five_four : (!![(5 : ℝ), 4; 4, 5]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [star_trivial]
    have hquad :
        x ⬝ᵥ (!![(5 : ℝ), 4; 4, 5] *ᵥ x) =
          4 * (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h4 : 0 ≤ 4 * (x 0 + x 1) ^ 2 := by positivity
    fin_cases i
    · have h0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
      have h1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
      linarith
    · have h0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
      have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
      linarith

/-- **Intended-domain joint non-vacuity witness**: on the canonical two-dimensional Wiener path
space `piGluedWienerMeasure (Fin 2)` with `T = 3`, `d = 2`, non-diagonal spatial transformation
`Wmat = !![2, 1; 1, 2]` (`Wmat * Wmatᵀ = !![5, 4; 4, 5]`), two non-collinear deterministic
trajectories `barS₀, barS₁ : Fin 4 → Fin 2 → ℝ`, and the coherent linear trajectory `barSCoh`,
establishes simultaneously:
1. positive definiteness of `Wmat * Wmatᵀ` and `bridgeCovMatrix 3`,
2. the matrix-normal law of `seqInteriorMatrix (bridgeSeqProcess 3 2 s₀ sT Wmat W)`,
3. unit expectation (`1`), variance (`1 / 2`), and scaled chi-squared law (`4 * bbScore ~ χ²_4`)
   of `bbScore` under the generative process,
4. positive definiteness of the pooled scatter matrix and covariance MLE `widehat{Σ}` from
   `barS₀, barS₁` together with strict positivity `0 < bbScore widehat{Σ} barS₀`, and
5. exact relative coherence accuracy `1` comparing `{barSCoh}` against `{barS₀}` under
   `widehat{Σ}`. -/
theorem intended_domain_joint_witness :
    let Wmat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let s₀ : Fin 2 → ℝ := ![0, 0]
    let sT : Fin 2 → ℝ := ![3, 3]
    let barS₀ : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 0], ![0, 0]]
    let barS₁ : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![0, 1], ![0, 0], ![0, 0]]
    let barSCoh : Fin 4 → Fin 2 → ℝ := fun t ↦ seqMeanAt s₀ sT 3 (t.1 : ℝ)
    let X : Fin 2 → Matrix (Fin 2) (Fin (3 - 1)) ℝ :=
      ![seqInteriorMatrix barS₀, seqInteriorMatrix barS₁]
    let M : Fin 2 → Matrix (Fin 2) (Fin (3 - 1)) ℝ :=
      ![seqMeanMatrix barS₀, seqMeanMatrix barS₁]
    let V : Fin 2 → Matrix (Fin (3 - 1)) (Fin (3 - 1)) ℝ := fun _ ↦ bridgeCovMatrix 3
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      Wmat * Wmatᵀ = !![5, 4; 4, 5] ∧
      (Wmat * Wmatᵀ).PosDef ∧
      (bridgeCovMatrix 3).PosDef ∧
      (∀ c : ℝ, barS₀ ≠ c • barS₁) ∧
      HasLaw
        (fun ω ↦ seqInteriorMatrix
          (bridgeSeqProcess 3 2 s₀ sT Wmat (piGluedWienerProcess (Fin 2)) ω))
        (matrixNormalMeasure (seqMeanMatrixOf s₀ sT 3) (Wmat * Wmatᵀ) (bridgeCovMatrix 3))
        (piGluedWienerMeasure (Fin 2)) ∧
      ∫ ω, bbScore (Wmat * Wmatᵀ)
        (bridgeSeqProcess 3 2 s₀ sT Wmat (piGluedWienerProcess (Fin 2)) ω)
        ∂(piGluedWienerMeasure (Fin 2)) = 1 ∧
      Var[fun ω ↦ bbScore (Wmat * Wmatᵀ)
        (bridgeSeqProcess 3 2 s₀ sT Wmat (piGluedWienerProcess (Fin 2)) ω);
        piGluedWienerMeasure (Fin 2)] = 1 / 2 ∧
      HasLaw
        (fun ω ↦ (4 : ℝ) * bbScore (Wmat * Wmatᵀ)
          (bridgeSeqProcess 3 2 s₀ sT Wmat (piGluedWienerProcess (Fin 2)) ω))
        (chiSquaredMeasure 4) (piGluedWienerMeasure (Fin 2)) ∧
      (matrixNormalScatter X M V).PosDef ∧
      (matrixNormalCovMLE X M V).PosDef ∧
      0 < bbScore (matrixNormalCovMLE X M V) barS₀ ∧
      bbRelativeAccuracy (matrixNormalCovMLE X M V)
        (fun a b ↦ seqCenteredMatrix a = 0 ∧ seqCenteredMatrix b ≠ 0)
        {barSCoh} {barS₀} = 1 := by
  dsimp only
  let Wmat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let s₀ : Fin 2 → ℝ := ![0, 0]
  let sT : Fin 2 → ℝ := ![3, 3]
  let barS₀ : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 0], ![0, 0]]
  let barS₁ : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![0, 1], ![0, 0], ![0, 0]]
  let barSCoh : Fin 4 → Fin 2 → ℝ := fun t ↦ seqMeanAt s₀ sT 3 (t.1 : ℝ)
  let X : Fin 2 → Matrix (Fin 2) (Fin (3 - 1)) ℝ :=
    ![seqInteriorMatrix barS₀, seqInteriorMatrix barS₁]
  let M : Fin 2 → Matrix (Fin 2) (Fin (3 - 1)) ℝ :=
    ![seqMeanMatrix barS₀, seqMeanMatrix barS₁]
  let V : Fin 2 → Matrix (Fin (3 - 1)) (Fin (3 - 1)) ℝ := fun _ ↦ bridgeCovMatrix 3
  have hWWt : Wmat * Wmatᵀ = !![5, 4; 4, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Wmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hSigma : (Wmat * Wmatᵀ).PosDef := by
    rw [hWWt]
    exact posDef_five_four
  have hcov : (bridgeCovMatrix 3).PosDef := bridgeCovMatrix_posDef (by decide : 2 ≤ 3)
  have hnoncol : ∀ c : ℝ, barS₀ ≠ c • barS₁ := by
    intro c hc
    have h10 := congrFun (congrFun hc 1) 0
    norm_num [barS₀, barS₁] at h10
  have hW_bm : IsIndepPreBrownian (piGluedWienerProcess (Fin 2)) (piGluedWienerMeasure (Fin 2)) :=
    isIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hlaw_int :=
    hasLaw_seqInteriorMatrix_bridgeSeqProcess hW_bm (by decide : 2 ≤ 3) s₀ sT Wmat
  have hint :=
    integral_bbScore_eq_one hW_bm (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) s₀ sT hSigma
  have hvar :
      Var[fun ω ↦ bbScore (Wmat * Wmatᵀ)
        (bridgeSeqProcess 3 2 s₀ sT Wmat (piGluedWienerProcess (Fin 2)) ω);
        piGluedWienerMeasure (Fin 2)] = 1 / 2 := by
    rw [variance_bbScore_eq hW_bm (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) s₀ sT hSigma]
    norm_num
  have hchi :
      HasLaw
        (fun ω ↦ (4 : ℝ) * bbScore (Wmat * Wmatᵀ)
          (bridgeSeqProcess 3 2 s₀ sT Wmat (piGluedWienerProcess (Fin 2)) ω))
        (chiSquaredMeasure 4) (piGluedWienerMeasure (Fin 2)) := by
    simpa using hasLaw_mul_bbScore_chiSquared hW_bm (by decide : 2 ≤ 3) s₀ sT hSigma
  have hX0 : seqCenteredMatrix barS₀ = !![(1 : ℝ), 0; 0, 0] := by
    ext r j
    fin_cases r <;> fin_cases j <;>
      simp [barS₀, seqCenteredMatrix_apply, seqInteriorMatrix_apply, seqMeanMatrix_apply,
        seqMeanAt_apply]
  have hX1 : seqCenteredMatrix barS₁ = !![(0 : ℝ), 0; 1, 0] := by
    ext r j
    fin_cases r <;> fin_cases j <;>
      simp [barS₁, seqCenteredMatrix_apply, seqInteriorMatrix_apply, seqMeanMatrix_apply,
        seqMeanAt_apply]
  have hScat_eq : matrixNormalScatter X M V = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdiff0 : X 0 - M 0 = seqCenteredMatrix barS₀ := by
      simp [X, M, seqCenteredMatrix_def]
    have hdiff1 : X 1 - M 1 = seqCenteredMatrix barS₁ := by
      simp [X, M, seqCenteredMatrix_def]
    rw [matrixNormalScatter_def, Fin.sum_univ_two, hdiff0, hdiff1, hX0, hX1]
    change !![(1 : ℝ), 0; 0, 0] * (bridgeCovMatrix 3)⁻¹ * !![(1 : ℝ), 0; 0, 0]ᵀ +
      !![(0 : ℝ), 0; 1, 0] * (bridgeCovMatrix 3)⁻¹ * !![(0 : ℝ), 0; 1, 0]ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [bridgeCovMatrix_three_inv]
    have hsum2 (f : Fin (3 - 1) → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, hsum2, smul_eq_mul];
       norm_num)
  have hScat_pd : (matrixNormalScatter X M V).PosDef := by
    rw [hScat_eq]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hN_pos : 0 < matrixNormalSampleSize (fun _ : Fin 2 ↦ Fin (3 - 1)) := by
    simp [matrixNormalSampleSize_def]
  have hMLE_pd : (matrixNormalCovMLE X M V).PosDef :=
    posDef_matrixNormalCovMLE hScat_pd hN_pos
  have hX0_ne : seqCenteredMatrix barS₀ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (hX0.symm.trans h0) 0) 0
    norm_num at h00
  have hscore_pos : 0 < bbScore (matrixNormalCovMLE X M V) barS₀ :=
    (bbScore_pos_iff (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) hMLE_pd barS₀).mpr hX0_ne
  have hCoh_cent : seqCenteredMatrix barSCoh = 0 := by
    ext r j
    simp [seqCenteredMatrix_apply, seqInteriorMatrix_apply, seqMeanMatrix_apply, barSCoh]
  have hscore_coh : bbScore (matrixNormalCovMLE X M V) barSCoh = 0 :=
    (bbScore_eq_zero_iff (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) hMLE_pd barSCoh).mpr hCoh_cent
  have hrel :
      bbRelativeAccuracy (matrixNormalCovMLE X M V)
        (fun a b ↦ seqCenteredMatrix a = 0 ∧ seqCenteredMatrix b ≠ 0)
        {barSCoh} {barS₀} = 1 := by
    rw [bbRelativeAccuracy_eq_one_iff _ _ (Finset.singleton_nonempty _)
      (Finset.singleton_nonempty _)]
    intro a₁ ha₁ a₂ ha₂
    rw [Finset.mem_singleton] at ha₁ ha₂
    subst ha₁ ha₂
    refine Or.inl ⟨?_, hCoh_cent, hX0_ne⟩
    rw [hscore_coh]
    exact hscore_pos
  exact ⟨inferInstance, hWWt, hSigma, hcov, hnoncol, hlaw_int, hint, hvar, hchi,
    hScat_pd, hMLE_pd, hscore_pos, hrel⟩

end JointWitness

end Papers.arxiv_2405_17764

end
