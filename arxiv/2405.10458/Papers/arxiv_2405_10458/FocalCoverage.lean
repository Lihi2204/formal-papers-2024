module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10458.Nonconformity

/-!
# Focal Sets, Prediction-Set Coverage, and Generalized Fiducial Transducers

Formalization of the MFGF random focal sets (Eq. (2), `manuscript_mfgf_risk.tex:127-129`), discrete
uniform auxiliary measure (Eq. (3), `manuscript_mfgf_risk.tex:131-133`), prediction sets
`\Omega_n(k)` with finite-sample `(1 - \alpha)` frequentist coverage, and the generalized fiducial
transducer contour function (Definition 1, `manuscript_mfgf_risk.tex:146-148`) in Section 2 of
`manuscript_mfgf_risk.tex`.

## Main declarations

- `mfgfAugment`, `mfgfCandidateRank`: appending a candidate future value `y : 𝒴` at the last
  coordinate of `yObs : Fin n → 𝒴` and evaluating its candidate rank.
- `mfgfFocalSet`, `mfgfFocalSet_eq_setOf_isMinOn_abs_rank`, `pairwiseDisjoint_mfgfFocalSet`,
  `biUnion_mfgfFocalSet_Icc`, `measurableSet_mfgfFocalSet`,
  `measureReal_mfgfFocalSet_eq_of_isExchangeable`: random focal sets
  `A_n(v) := {y | mfgfCandidateRank Ψ yObs y = v}` (Eq. (2), `manuscript_mfgf_risk.tex:127-129`),
  argmin characterization, disjoint partition of `𝒴`, measurability, and `1 / (n + 1)`
  frequentist coverage probability.
- `mfgfPredictionSet`, `mfgfThreshold`, `measureReal_mem_mfgfPredictionSet_eq`,
  `measureReal_mem_mfgfPredictionSet_ge`: prediction sets `\Omega_n(k) := ⋃ v ∈ Icc 1 k, A_n(v)`
  and finite-sample `(1 - \alpha)` frequentist coverage at `k = ⌈(1 - α)(n + 1)⌉`.
- `mfgfAuxMeasure`, `gfTransducer`, `gfTransducer_eq_of_rank`, `gfTransducer_mem_Icc`,
  `mem_mfgfPredictionSet_iff_gfTransducer`: discrete uniform auxiliary GF distribution `\mu`
  (Eq. (3), `manuscript_mfgf_risk.tex:131-133`) and the GF transducer contour function
  `f_n(y) := \mu{v | y ∈ \Omega_n(v)}` (Definition 1, `manuscript_mfgf_risk.tex:146-148`), its
  closed-form rank formula, and its upper-level set characterization of `\Omega_n(k)`.

## Source correspondence

- `manuscript_mfgf_risk.tex` (arXiv:2405.10458v1):
  - Eq. (2) (`L127-129`), Eq. (3) (`L131-133`): `mfgfFocalSet`,
    `mfgfFocalSet_eq_setOf_isMinOn_abs_rank`, `mfgfAuxMeasure_real_singleton`.
  - Section 2 prediction coverage & Definition 1 (`L146-148`): `mfgfPredictionSet`,
    `measureReal_mem_mfgfPredictionSet_eq`, `measureReal_mem_mfgfPredictionSet_ge`, `gfTransducer`,
    `gfTransducer_eq_of_rank`, `mem_mfgfPredictionSet_iff_gfTransducer`.
-/

public section

namespace Papers.arxiv_2405_10458

open ProbabilityTheory MeasureTheory Set Finset
open scoped ENNReal

section FocalSetsAndCoverage

/-- Append a candidate future value `y : 𝒴` at the final coordinate `Fin.last n` of an
observed sample `yObs : Fin n → 𝒴`. -/
@[expose] def mfgfAugment {n : ℕ} {𝒴 : Type*} (yObs : Fin n → 𝒴) (y : 𝒴) : Fin (n + 1) → 𝒴 :=
  Fin.snoc yObs y

/-- Definitional unfolding of `mfgfAugment`. -/
lemma mfgfAugment_def {n : ℕ} {𝒴 : Type*} (yObs : Fin n → 𝒴) (y : 𝒴) :
    mfgfAugment yObs y = Fin.snoc yObs y := rfl

/-- Evaluation of `mfgfAugment` at `i.castSucc`. -/
@[simp, grind =]
lemma mfgfAugment_castSucc {n : ℕ} {𝒴 : Type*} (yObs : Fin n → 𝒴) (y : 𝒴) (i : Fin n) :
    mfgfAugment yObs y i.castSucc = yObs i := by
  simp [mfgfAugment_def]

/-- Evaluation of `mfgfAugment` at `Fin.last n`. -/
@[simp, grind =]
lemma mfgfAugment_last {n : ℕ} {𝒴 : Type*} (yObs : Fin n → 𝒴) (y : 𝒴) :
    mfgfAugment yObs y (Fin.last n) = y := by
  simp [mfgfAugment_def]

/-- Evaluating the `(n + 1)`-th leave-one-out score on `mfgfAugment yObs y` under `Ψ` equals
`Ψ yObs y`. -/
lemma leaveOneOutScore_mfgfAugment_last {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) :
    leaveOneOutScore Ψ (mfgfAugment yObs y) (Fin.last n) = Ψ yObs y := by
  rw [leaveOneOutScore_apply, mfgfAugment_last]
  congr 1
  ext j
  rw [Fin.removeNth_apply, Fin.succAbove_last, mfgfAugment_castSucc]

/-- Evaluating `Fin.init (mfgfAugment yObs y)` recovers `yObs`. -/
@[simp, grind =]
lemma init_mfgfAugment {n : ℕ} {𝒴 : Type*} (yObs : Fin n → 𝒴) (y : 𝒴) :
    Fin.init (mfgfAugment yObs y) = yObs := by
  ext i
  simp [Fin.init_def]

/-- Rank of a candidate `y : 𝒴` relative to observed data `yObs : Fin n → 𝒴` and nonconformity
measure `Ψ`, i.e. `rank[t_{n+1}(y)]`. -/
@[expose] noncomputable def mfgfCandidateRank {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) : ℕ :=
  mfgfRank (leaveOneOutScore Ψ (mfgfAugment yObs y)) (Fin.last n)

/-- Definitional unfolding of `mfgfCandidateRank`. -/
lemma mfgfCandidateRank_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) :
    mfgfCandidateRank Ψ yObs y =
      mfgfRank (leaveOneOutScore Ψ (mfgfAugment yObs y)) (Fin.last n) := rfl

/-- Every candidate rank lies in `{1, ..., n + 1}`. -/
lemma mfgfCandidateRank_mem_Icc {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) :
    mfgfCandidateRank Ψ yObs y ∈ Finset.Icc 1 (n + 1) :=
  mfgfRank_mem_Icc _ _

/-- Candidate rank evaluated at the last coordinate of a full `(n + 1)`-sample equals the last
coordinate's `mfgfRank`. -/
@[simp, grind =]
lemma mfgfCandidateRank_init_last {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒴) :
    mfgfCandidateRank Ψ (Fin.init z) (z (Fin.last n)) =
      mfgfRank (leaveOneOutScore Ψ z) (Fin.last n) := by
  rw [mfgfCandidateRank_def, mfgfAugment_def, Fin.snoc_init_self]

/-- **Random focal sets (Eq. (2), `manuscript_mfgf_risk.tex:127-129`).** For `v : ℕ`,
`A_n(v) := {y : 𝒴 | rank[t_{n+1}(y)] = v}`. -/
@[expose] def mfgfFocalSet {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (yObs : Fin n → 𝒴)
    (v : ℕ) : Set 𝒴 :=
  {y : 𝒴 | mfgfCandidateRank Ψ yObs y = v}

/-- Definitional unfolding of `mfgfFocalSet`. -/
lemma mfgfFocalSet_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (v : ℕ) :
    mfgfFocalSet Ψ yObs v = {y : 𝒴 | mfgfCandidateRank Ψ yObs y = v} := rfl

/-- Membership characterization for `mfgfFocalSet`. -/
@[simp, grind =]
lemma mem_mfgfFocalSet_iff {n : ℕ} {𝒴 : Type*} {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    {yObs : Fin n → 𝒴} {v : ℕ} {y : 𝒴} :
    y ∈ mfgfFocalSet Ψ yObs v ↔ mfgfCandidateRank Ψ yObs y = v := Iff.rfl

/-- Argmin characterization of `mfgfFocalSet` (Eq. (2), `manuscript_mfgf_risk.tex:127-129`):
whenever `v` is attained by some `y₀ ∈ 𝒴`, `A_n(v)` coincides with the set of minimizers of
`y ↦ |(mfgfCandidateRank Ψ yObs y : ℤ) - v|`. -/
theorem mfgfFocalSet_eq_setOf_isMinOn_abs_rank {n : ℕ} {𝒴 : Type*}
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (yObs : Fin n → 𝒴) {v : ℕ}
    (hnonempty : (mfgfFocalSet Ψ yObs v).Nonempty) :
    mfgfFocalSet Ψ yObs v =
      {y : 𝒴 | IsMinOn (fun z : 𝒴 ↦ |(mfgfCandidateRank Ψ yObs z : ℤ) - v|) Set.univ y} := by
  obtain ⟨y₀, hy₀⟩ := hnonempty
  ext y
  simp only [mem_mfgfFocalSet_iff, Set.mem_ofPred_eq, isMinOn_univ_iff]
  constructor
  · intro hy z
    rw [hy, sub_self, abs_zero]
    exact abs_nonneg _
  · intro hmin
    have hle : |(mfgfCandidateRank Ψ yObs y : ℤ) - v| ≤ |(mfgfCandidateRank Ψ yObs y₀ : ℤ) - v| :=
      hmin y₀
    rw [mem_mfgfFocalSet_iff.mp hy₀, sub_self, abs_zero] at hle
    have hzero : (mfgfCandidateRank Ψ yObs y : ℤ) - v = 0 :=
      abs_nonpos_iff.mp hle
    omega

/-- Focal sets for distinct ranks `v₁ ≠ v₂` are disjoint. -/
theorem pairwiseDisjoint_mfgfFocalSet {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) :
    (Set.univ : Set ℕ).PairwiseDisjoint (mfgfFocalSet Ψ yObs) := by
  intro v₁ _ v₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((mem_mfgfFocalSet_iff.mp hy₁).symm.trans (mem_mfgfFocalSet_iff.mp hy₂))

/-- The focal sets `A_n(k)` for `k ∈ {1, ..., n + 1}` partition `𝒴`. -/
theorem biUnion_mfgfFocalSet_Icc {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) :
    (⋃ k ∈ Finset.Icc 1 (n + 1), mfgfFocalSet Ψ yObs k) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_Icc, mem_mfgfFocalSet_iff, Set.mem_univ, iff_true]
  exact ⟨mfgfCandidateRank Ψ yObs y, Finset.mem_Icc.mp (mfgfCandidateRank_mem_Icc Ψ yObs y), rfl⟩

/-- Measurability of `mfgfCandidateRank Ψ yObs` when `Ψ` is jointly measurable. -/
theorem measurable_mfgfCandidateRank {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ : Measurable (Function.uncurry Ψ)) (yObs : Fin n → 𝒴) :
    Measurable (mfgfCandidateRank Ψ yObs) := by
  have hm_aug : Measurable (mfgfAugment yObs : 𝒴 → Fin (n + 1) → 𝒴) :=
    measurable_pi_iff.mpr fun j ↦
      Fin.lastCases (by simp only [mfgfAugment_last]; exact measurable_id)
        (fun i ↦ by simp [mfgfAugment_castSucc]) j
  exact (measurable_mfgfRank (Fin.last n)).comp ((measurable_leaveOneOutScore hΨ).comp hm_aug)

/-- Every focal set `A_n(v)` is measurable when `Ψ` is jointly measurable. -/
theorem measurableSet_mfgfFocalSet {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ : Measurable (Function.uncurry Ψ)) (yObs : Fin n → 𝒴)
    (v : ℕ) : MeasurableSet (mfgfFocalSet Ψ yObs v) :=
  (measurable_mfgfCandidateRank hΨ yObs) (MeasurableSet.singleton v)

/-- Frequentist probability of each focal set `A_n(k)` equals `1 / (n + 1)` under exchangeability of
the leave-one-out scores: `P{Y_{n+1} ∈ A_n(k)} = 1 / (n + 1)`. -/
theorem measureReal_mfgfFocalSet_eq_of_isExchangeable {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) [IsProbabilityMeasure P] {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    (hΨ_sym : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hinj : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ P), Function.Injective (leaveOneOutScore Ψ z))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) ↦ P).real
        {z : Fin (n + 1) → 𝒴 | z (Fin.last n) ∈ mfgfFocalSet Ψ (Fin.init z) k} =
      1 / ((n : ℝ) + 1) := by
  have hset :
      {z : Fin (n + 1) → 𝒴 | z (Fin.last n) ∈ mfgfFocalSet Ψ (Fin.init z) k} =
        {z : Fin (n + 1) → 𝒴 | mfgfRank (leaveOneOutScore Ψ z) (Fin.last n) = k} := by
    ext z
    simp [mem_mfgfFocalSet_iff]
  rw [hset]
  exact measureReal_mfgfRank_leaveOneOutScore_pi P hΨ_sym hΨ_meas hinj (Fin.last n) hk

/-- Prediction set `\Omega_n(k) := ⋃_{1 ≤ v ≤ k} A_n(v)` formed by taking the union of the
first `k` focal sets. -/
@[expose] def mfgfPredictionSet {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (k : ℕ) : Set 𝒴 :=
  ⋃ v ∈ Finset.Icc 1 k, mfgfFocalSet Ψ yObs v

/-- Definitional unfolding of `mfgfPredictionSet`. -/
lemma mfgfPredictionSet_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (k : ℕ) :
    mfgfPredictionSet Ψ yObs k = ⋃ v ∈ Finset.Icc 1 k, mfgfFocalSet Ψ yObs v := rfl

/-- Membership in `mfgfPredictionSet Ψ yObs k` holds iff `mfgfCandidateRank Ψ yObs y ≤ k`. -/
@[simp, grind =]
theorem mem_mfgfPredictionSet_iff {n : ℕ} {𝒴 : Type*} {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    {yObs : Fin n → 𝒴} {k : ℕ} {y : 𝒴} :
    y ∈ mfgfPredictionSet Ψ yObs k ↔ mfgfCandidateRank Ψ yObs y ≤ k := by
  simp only [mfgfPredictionSet_def, Set.mem_iUnion, Finset.mem_Icc, mem_mfgfFocalSet_iff]
  constructor
  · rintro ⟨v, ⟨_, hvk⟩, rfl⟩
    exact hvk
  · intro hle
    exact ⟨mfgfCandidateRank Ψ yObs y,
      ⟨(Finset.mem_Icc.mp (mfgfCandidateRank_mem_Icc Ψ yObs y)).1, hle⟩, rfl⟩

/-- `mfgfPredictionSet Ψ yObs (n + 1) = Set.univ`. -/
@[simp, grind =]
theorem mfgfPredictionSet_top {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) :
    mfgfPredictionSet Ψ yObs (n + 1) = Set.univ := by
  ext y
  simp [(Finset.mem_Icc.mp (mfgfCandidateRank_mem_Icc Ψ yObs y)).2]

/-- Monotonicity of `mfgfPredictionSet` in the rank cutoff `k`. -/
lemma mfgfPredictionSet_mono {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    mfgfPredictionSet Ψ yObs k₁ ⊆ mfgfPredictionSet Ψ yObs k₂ := fun _ hy ↦
  mem_mfgfPredictionSet_iff.mpr ((mem_mfgfPredictionSet_iff.mp hy).trans hk)

/-- Smallest integer `k` satisfying `k ≥ (1 - α)(n + 1)` for `α ≥ 0`. -/
@[expose] noncomputable def mfgfThreshold (n : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil ((1 - α) * ((n : ℝ) + 1))

/-- Definitional unfolding of `mfgfThreshold`. -/
lemma mfgfThreshold_def (n : ℕ) (α : ℝ) :
    mfgfThreshold n α = Nat.ceil ((1 - α) * ((n : ℝ) + 1)) := rfl

/-- `mfgfThreshold n α` satisfies `(1 - α) * (n + 1) ≤ mfgfThreshold n α`, and when `0 ≤ α`,
`mfgfThreshold n α ≤ n + 1`. -/
lemma mfgfThreshold_bounds {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) :
    1 - α ≤ (mfgfThreshold n α : ℝ) / ((n : ℝ) + 1) ∧ mfgfThreshold n α ≤ n + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hceil : (1 - α) * ((n : ℝ) + 1) ≤ (mfgfThreshold n α : ℝ) := by
    rw [mfgfThreshold_def]
    exact Nat.le_ceil _
  refine ⟨(le_div_iff₀ hn_pos).mpr hceil, ?_⟩
  rw [mfgfThreshold_def, Nat.ceil_le]
  have h1 : (1 - α) * ((n : ℝ) + 1) ≤ 1 * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
  push_cast
  linarith

/-- **Finite-sample frequentist prediction-set coverage (Section 2).**
For any `k ∈ {0, ..., n + 1}`, `P{Y_{n+1} ∈ \Omega_n(k)} = k / (n + 1)`. -/
theorem measureReal_mem_mfgfPredictionSet_eq {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) [IsProbabilityMeasure P] {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    (hΨ_sym : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hinj : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ P), Function.Injective (leaveOneOutScore Ψ z))
    {k : ℕ} (hk : k ≤ n + 1) :
    (Measure.pi fun _ : Fin (n + 1) ↦ P).real
        {z : Fin (n + 1) → 𝒴 | z (Fin.last n) ∈ mfgfPredictionSet Ψ (Fin.init z) k} =
      (k : ℝ) / ((n : ℝ) + 1) := by
  let ρ := Measure.pi fun _ : Fin (n + 1) ↦ P
  let E : ℕ → Set (Fin (n + 1) → 𝒴) := fun v ↦
    {z : Fin (n + 1) → 𝒴 | z (Fin.last n) ∈ mfgfFocalSet Ψ (Fin.init z) v}
  have hUnion :
      {z : Fin (n + 1) → 𝒴 | z (Fin.last n) ∈ mfgfPredictionSet Ψ (Fin.init z) k} =
        ⋃ v ∈ Finset.Icc 1 k, E v := by
    ext z
    simp [E, mfgfPredictionSet_def]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 k) : Set ℕ) E := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    exact (pairwiseDisjoint_mfgfFocalSet Ψ (Fin.init z) trivial trivial hne).le_bot ⟨hz₁, hz₂⟩
  have hmeas : ∀ v : ℕ, MeasurableSet (E v) := fun v ↦ by
    have hE : E v = {z : Fin (n + 1) → 𝒴 | mfgfRank (leaveOneOutScore Ψ z) (Fin.last n) = v} := by
      ext z
      simp [E, mem_mfgfFocalSet_iff]
    rw [hE]
    exact ((measurable_mfgfRank (Fin.last n)).comp (measurable_leaveOneOutScore hΨ_meas))
      (MeasurableSet.singleton v)
  rw [hUnion, measureReal_biUnion_finset (fun v₁ hv₁ v₂ hv₂ hne ↦ hdisj hv₁ hv₂ hne)
    (fun v _ ↦ hmeas v)]
  have hterm : ∀ v ∈ Finset.Icc 1 k, ρ.real (E v) = 1 / ((n : ℝ) + 1) := fun v hv ↦ by
    have hv' : v ∈ Finset.Icc 1 (n + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, (Finset.mem_Icc.mp hv).2.trans hk⟩
    exact measureReal_mfgfFocalSet_eq_of_isExchangeable P hΨ_sym hΨ_meas hinj hv'
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  ring

/-- Frequentist `(1 - α)` coverage at the threshold `k = mfgfThreshold n α` for `α ≥ 0`. -/
theorem measureReal_mem_mfgfPredictionSet_ge {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : Measure 𝒴) [IsProbabilityMeasure P] {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ}
    (hΨ_sym : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hinj : ∀ᵐ z ∂(Measure.pi fun _ : Fin (n + 1) ↦ P), Function.Injective (leaveOneOutScore Ψ z))
    {α : ℝ} (hα0 : 0 ≤ α) :
    1 - α ≤ (Measure.pi fun _ : Fin (n + 1) ↦ P).real
      {z : Fin (n + 1) → 𝒴 |
        z (Fin.last n) ∈ mfgfPredictionSet Ψ (Fin.init z) (mfgfThreshold n α)} := by
  have hbd := mfgfThreshold_bounds (n := n) hα0
  rw [measureReal_mem_mfgfPredictionSet_eq P hΨ_sym hΨ_meas hinj hbd.2]
  exact hbd.1

end FocalSetsAndCoverage

section GFDistributionAndTransducer

/-- Discrete uniform auxiliary measure on `Fin (n + 1)` (modeling `V^* ~ Uniform{1, ..., n + 1}`
by `Fin (n + 1)` shifted by `+ 1`, so `v.val + 1 ∈ {1, ..., n + 1}`). -/
@[expose] noncomputable def mfgfAuxMeasure (n : ℕ) : Measure (Fin (n + 1)) :=
  (((n : ℝ≥0∞) + 1)⁻¹) • Measure.count

/-- Definitional unfolding of `mfgfAuxMeasure`. -/
lemma mfgfAuxMeasure_def (n : ℕ) :
    mfgfAuxMeasure n = (((n : ℝ≥0∞) + 1)⁻¹) • Measure.count := rfl

instance instIsProbabilityMeasureMfgfAuxMeasure (n : ℕ) :
    IsProbabilityMeasure (mfgfAuxMeasure n) where
  measure_univ := by
    rw [mfgfAuxMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- Real mass of any singleton `{v}` under `mfgfAuxMeasure n` is `1 / (n + 1)`. -/
@[simp]
lemma mfgfAuxMeasure_real_singleton (n : ℕ) (v : Fin (n + 1)) :
    (mfgfAuxMeasure n).real {v} = 1 / ((n : ℝ) + 1) := by
  rw [measureReal_def, mfgfAuxMeasure_def, smul_apply, Measure.count_singleton v,
    smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n)
      ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one, one_div]

/-- Real measure of any finite set `S : Finset (Fin (n + 1))` under `mfgfAuxMeasure n`. -/
lemma mfgfAuxMeasure_real_eq_card_div (n : ℕ) (S : Finset (Fin (n + 1))) :
    (mfgfAuxMeasure n).real (S : Set (Fin (n + 1))) = (S.card : ℝ) / ((n : ℝ) + 1) := by
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin (n + 1)))
      (fun x ↦ ({x} : Set (Fin (n + 1)))) :=
    fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne
  have hmeas : ∀ x : Fin (n + 1), MeasurableSet ({x} : Set (Fin (n + 1))) :=
    fun x ↦ MeasurableSet.singleton x
  have hunion : (⋃ x ∈ S, ({x} : Set (Fin (n + 1)))) = (S : Set (Fin (n + 1))) := by
    ext x; simp
  rw [← hunion, measureReal_biUnion_finset (fun x hx y hy hne ↦ hdisj hx hy hne)
    (fun x _ ↦ hmeas x)]
  simp only [mfgfAuxMeasure_real_singleton, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **GF transducer contour function (Definition 1, `manuscript_mfgf_risk.tex:146-148`).**
`f_n(y) := \mu{\Omega_n(V^\star) \ni y}`, where `V^\star` ranges uniformly over `{1, ..., n + 1}`
(parameterized as `v.val + 1` for `v : Fin (n + 1)`). -/
@[expose] noncomputable def gfTransducer {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) : ℝ :=
  (mfgfAuxMeasure n).real {v : Fin (n + 1) | y ∈ mfgfPredictionSet Ψ yObs (v.val + 1)}

/-- Definitional unfolding of `gfTransducer`. -/
lemma gfTransducer_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) :
    gfTransducer Ψ yObs y =
      (mfgfAuxMeasure n).real {v : Fin (n + 1) | y ∈ mfgfPredictionSet Ψ yObs (v.val + 1)} := rfl

/-- Closed-form evaluation of the GF transducer: `f_n(y) = (n + 2 - rank[t_{n+1}(y)]) / (n + 1)`. -/
theorem gfTransducer_eq_of_rank {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) :
    gfTransducer Ψ yObs y =
      ((n + 2 - mfgfCandidateRank Ψ yObs y : ℕ) : ℝ) / ((n : ℝ) + 1) := by
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun v : Fin (n + 1) ↦ mfgfCandidateRank Ψ yObs y ≤ v.val + 1
  have hset :
      {v : Fin (n + 1) | y ∈ mfgfPredictionSet Ψ yObs (v.val + 1)} = (S : Set (Fin (n + 1))) := by
    ext v
    simp [S]
  rw [gfTransducer_def, hset, mfgfAuxMeasure_real_eq_card_div]
  congr 1
  have hr := Finset.mem_Icc.mp (mfgfCandidateRank_mem_Icc Ψ yObs y)
  have hcard : S.card = n + 2 - mfgfCandidateRank Ψ yObs y := by
    let e : S ≃ Finset.Icc (mfgfCandidateRank Ψ yObs y) (n + 1) :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨v.val + 1, Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hv).2, v.isLt⟩⟩
        invFun := fun ⟨m, hm⟩ ↦ by
          have hm' := Finset.mem_Icc.mp hm
          refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp only
          omega
        left_inv := fun ⟨v, _⟩ ↦ by ext; simp
        right_inv := fun ⟨m, hm⟩ ↦ by
          have hm' := Finset.mem_Icc.mp hm
          ext
          dsimp only
          omega }
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_coe, Nat.card_Icc] at h1
    omega
  rw [hcard]

/-- Range bounds for `gfTransducer`: `1 / (n + 1) ≤ f_n(y) ≤ 1` for every `y : 𝒴`. -/
lemma gfTransducer_mem_Icc {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (y : 𝒴) :
    1 / ((n : ℝ) + 1) ≤ gfTransducer Ψ yObs y ∧ gfTransducer Ψ yObs y ≤ 1 := by
  rw [gfTransducer_eq_of_rank]
  have hr := Finset.mem_Icc.mp (mfgfCandidateRank_mem_Icc Ψ yObs y)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) ≤ (n + 2 - mfgfCandidateRank Ψ yObs y : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ n + 2 - mfgfCandidateRank Ψ yObs y)
  have h2 : ((n + 2 - mfgfCandidateRank Ψ yObs y : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : n + 2 - mfgfCandidateRank Ψ yObs y ≤ n + 1 := by omega
    exact_mod_cast this
  exact ⟨div_le_div_of_nonneg_right h1 hn_pos.le, (div_le_one hn_pos).mpr h2⟩

/-- **Upper-level set correspondence (Section 2).** For any `k ∈ {0, ..., n + 1}`,
`y ∈ \Omega_n(k)` if and only if `(n + 1 - k) / (n + 1) < f_n(y)`. -/
theorem mem_mfgfPredictionSet_iff_gfTransducer {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) {k : ℕ} (hk : k ≤ n + 1) (y : 𝒴) :
    y ∈ mfgfPredictionSet Ψ yObs k ↔
      ((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1) < gfTransducer Ψ yObs y := by
  rw [mem_mfgfPredictionSet_iff, gfTransducer_eq_of_rank]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr := Finset.mem_Icc.mp (mfgfCandidateRank_mem_Icc Ψ yObs y)
  rw [div_lt_div_iff_of_pos_right hn_pos]
  norm_cast
  omega

end GFDistributionAndTransducer

end Papers.arxiv_2405_10458
