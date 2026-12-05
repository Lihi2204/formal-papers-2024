module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v1), https://arxiv.org/abs/2403.01192v1. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.BenchmarkSuite
public import Papers.arxiv_2403_01192.RecursiveGrouping

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grouping Accuracy Metrics (`arXiv:2403.01192v1`, Section IV.B)

Formalization of the separable (`SA`) and non-separable (`NA`) grouping accuracy metrics, Table III
and Table IV quantitative proportion formulas, and merged single-group discrepancy analysis from
Section IV.B of Tian, Chen, Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for
Large-Scale Global Optimization"* (`arXiv:2403.01192v1`):

1. **Separable accuracy metric `SA`** (Eq. (15)): `saMetric`, nonnegativity,
   unit upper bound, exact recovery equivalence `saMetric_eq_one_iff`, subset simplification, and
   Table III additive-only `SA` proportions (`bms_additive_only_sa_proportions`).
2. **Non-separable accuracy metric `NA`** (Eq. (16), `\label{equ NA}` and line 991): printed formula
   `naFormulaMetric`, once-only injective partial matching `IsOnceOnlyMatching` / `naMatchedMetric`,
   sequential greedy once-only matching `naGreedyMatching` / `naGreedyMetric`, monotonicity chain
   `naMetric_bounds`, exact recovery (`naMetric_exact_recovery`, `naGreedyMetric_exact_recovery`,
   `naGreedyMetric_exact_recovery_equiv`), merged single-group discrepancy
   `naMetric_merged_single_group`, and Table IV average formula `bms_table_four_na_average_formula`.

End-to-end CSG (`csgRun`) recovery theorems over these metrics live in `EndToEndAccuracy` and
`BmsEndToEndAccuracy`.

## Main declarations

- `Papers.arxiv_2403_01192.saMetric`, `saMetric_nonneg`, `saMetric_le_one`, `saMetric_self`,
  `saMetric_eq_one_iff`, `saMetric_of_subset`, `bms_additive_only_sa_proportions`.
- `Papers.arxiv_2403_01192.naFormulaNum`, `naDenom`, `naFormulaMetric`, `IsOnceOnlyMatching`,
  `matchingOverlapCard`, `naMatchedNum`, `naMatchedMetric`, `greedyMatchAux`,
  `naGreedyMatching`, `naGreedyMetric`, `isOnceOnlyMatching_naGreedyMatching`, `naMetric_bounds`,
  `naMetric_exact_recovery`, `naGreedyMetric_exact_recovery`, `naMetric_exact_recovery_perm`,
  `naGreedyMetric_exact_recovery_equiv`, `naMetric_merged_single_group`,
  `bms_table_four_na_average_formula`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v1`, Section IV.B,
lines 966–1140):
- Eq. (15) `\label{equ SA}` (lines 975–982): `saMetric`, `saMetric_nonneg`, `saMetric_le_one`,
  `saMetric_self`, `saMetric_eq_one_iff`, `saMetric_of_subset`.
- Eq. (16) `\label{equ NA}` and once-only matching (lines 983–994): `naFormulaNum`, `naDenom`,
  `naFormulaMetric`, `IsOnceOnlyMatching`, `matchingOverlapCard`, `naMatchedNum`,
  `naMatchedMetric`, `naGreedyMatching`, `naGreedyMetric`, `naMetric_bounds`,
  `naMetric_exact_recovery`, `naGreedyMetric_exact_recovery`,
  `naGreedyMetric_exact_recovery_equiv`.
- Tables III–IV (`\label{tab GroupResults}`, lines 996–1090):
  `bms_additive_only_sa_proportions`, `naMetric_merged_single_group`,
  `bms_table_four_na_average_formula`.

## Formalization Notes

1. **Eq. (16) printed `NA` formula vs. prose rule (`\label{equ NA}`, lines 984–992)**: the printed
   display takes an unconstrained maximum over formed groups (`naFormulaMetric`), allowing multiple
   ground-truth groups to reuse one merged formed group (`naFormulaMetric = 1`, whereas Tables III
   and IV report `20.0%` on `f₁₄`–`f₁₅` and `(2m + 1) / (3m)` averages). Enforcing *"The group `g_i`
   is only checked once"* (`naMatchedMetric` / `naGreedyMetric`) yields exact agreement
   (`naMetric_merged_single_group`, `bms_table_four_na_average_formula`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Separable and Non-Separable Grouping Accuracy Metrics (`SA` and `NA`) -/

section AccuracyMetrics

/-- Separable grouping accuracy metric (Eq. (15)):
`SA = |sep^* ∩ sep| / |sep^*|`. -/
noncomputable def saMetric {α : Type*} [DecidableEq α] (sepStar sep : Finset α) : ℝ :=
  ((sepStar ∩ sep).card : ℝ) / (sepStar.card : ℝ)

theorem saMetric_def {α : Type*} [DecidableEq α] (sepStar sep : Finset α) :
    saMetric sepStar sep = ((sepStar ∩ sep).card : ℝ) / (sepStar.card : ℝ) := by rfl

/-- Nonnegativity of `saMetric`. -/
theorem saMetric_nonneg {α : Type*} [DecidableEq α] (sepStar sep : Finset α) :
    0 ≤ saMetric sepStar sep := by dsimp only [saMetric]; positivity

/-- Unit upper bound `saMetric sepStar sep ≤ 1`. -/
theorem saMetric_le_one {α : Type*} [DecidableEq α] (sepStar sep : Finset α) :
    saMetric sepStar sep ≤ 1 := by
  dsimp only [saMetric]; by_cases h0 : sepStar.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (sepStar.card : ℝ) := by positivity
    rw [div_le_one hpos]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- Exact recovery `saMetric sepStar sepStar = 1` when `sepStar` is nonempty. -/
theorem saMetric_self {α : Type*} [DecidableEq α] {sepStar : Finset α} (h : sepStar.Nonempty) :
    saMetric sepStar sepStar = 1 := by
  dsimp only [saMetric]
  have hpos : (sepStar.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h).ne'
  simp [hpos]

/-- Characterization `saMetric sepStar sep = 1 ↔ sepStar ⊆ sep` for nonempty `sepStar`. -/
theorem saMetric_eq_one_iff {α : Type*} [DecidableEq α] {sepStar : Finset α}
    (h : sepStar.Nonempty) (sep : Finset α) : saMetric sepStar sep = 1 ↔ sepStar ⊆ sep := by
  dsimp only [saMetric]
  have hpos : (sepStar.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h).ne'
  rw [div_eq_one_iff_eq hpos, Nat.cast_inj]
  exact ⟨fun hc x hx ↦ (Finset.mem_inter.mp
    ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc.ge) ▸ hx)).2,
    fun hsub ↦ by rw [Finset.inter_eq_left.mpr hsub]⟩

/-- Simplification of `saMetric` when `sep ⊆ sepStar`. -/
theorem saMetric_of_subset {α : Type*} [DecidableEq α] {sepStar sep : Finset α}
    (h : sep ⊆ sepStar) : saMetric sepStar sep = (sep.card : ℝ) / (sepStar.card : ℝ) := by
  rw [saMetric, Finset.inter_eq_right.mpr h]

/-- Table III additive-only SA proportions on BMS (`f₁`–`f₁₅`) and `15`-problem mean `1 / 3`. -/
theorem bms_additive_only_sa_proportions {D : ℕ} (P : Equiv.Perm (Fin D)) (hD : 0 < D) :
    (2 ∣ D → saMetric Finset.univ (bmsSliceFinset P 0 (D / 2) (by omega)) = 1 / 2) ∧
    (saMetric (Finset.univ : Finset (Fin D)) ∅ = 0) ∧
    (10 ∣ D →
      saMetric Finset.univ (bmsSliceFinset P 0 (4 * (D / 10)) (by omega)) = 2 / 5) ∧
    (10 ∣ D →
      saMetric Finset.univ (bmsSliceFinset P 0 (3 * (D / 10)) (by omega)) = 3 / 10) ∧
    (4 ∣ D →
      let sepStar :=
        bmsSliceFinset P (D / 4) (D / 4) (by omega) ∪
          bmsSliceFinset P (2 * (D / 4)) (D / 4) (by omega) ∪
          bmsSliceFinset P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)
      saMetric sepStar (bmsSliceFinset P (D / 4) (D / 4) (by omega)) = 1 / 3) ∧
    ((4 * (1 / 2 : ℝ) + 2 * 0 + (2 / 5 : ℝ) + 2 * (3 / 10 : ℝ) + 6 * (1 / 3 : ℝ)) / 15 =
      1 / 3) := by
  refine ⟨fun h2 ↦ ?_, ?_, fun h10 ↦ ?_, fun h10 ↦ ?_, fun h4 ↦ ?_, by norm_num⟩
  · rw [saMetric_of_subset (Finset.subset_univ _), card_bmsSliceFinset, Finset.card_fin]
    rcases h2 with ⟨k, rfl⟩; have hk0 : 0 < k := by omega
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    rw [Nat.mul_div_right _ (by norm_num)]; push_cast; field_simp
  · simp [saMetric]
  · rw [saMetric_of_subset (Finset.subset_univ _), card_bmsSliceFinset, Finset.card_fin]
    rcases h10 with ⟨k, rfl⟩; have hk0 : 0 < k := by omega
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    rw [Nat.mul_div_right _ (by norm_num)]; push_cast; field_simp; ring
  · rw [saMetric_of_subset (Finset.subset_univ _), card_bmsSliceFinset, Finset.card_fin]
    rcases h10 with ⟨k, rfl⟩; have hk0 : 0 < k := by omega
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    rw [Nat.mul_div_right _ (by norm_num)]; push_cast; field_simp
  · intro sepStar
    have hd12 : Disjoint (bmsSliceFinset P (D / 4) (D / 4) (by omega))
        (bmsSliceFinset P (2 * (D / 4)) (D / 4) (by omega)) :=
      disjoint_bmsSliceFinset P _ _ (by omega)
    have hd13 : Disjoint (bmsSliceFinset P (D / 4) (D / 4) (by omega))
        (bmsSliceFinset P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) :=
      disjoint_bmsSliceFinset P _ _ (by omega)
    have hd23 : Disjoint (bmsSliceFinset P (2 * (D / 4)) (D / 4) (by omega))
        (bmsSliceFinset P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) :=
      disjoint_bmsSliceFinset P _ _ (by omega)
    have hcard : sepStar.card = 3 * (D / 4) := by
      dsimp only [sepStar]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12, card_bmsSliceFinset, card_bmsSliceFinset,
        card_bmsSliceFinset]; omega
    rw [saMetric_of_subset (Finset.subset_union_left.trans Finset.subset_union_left),
      card_bmsSliceFinset, hcard]
    rcases h4 with ⟨k, rfl⟩; have hk0 : 0 < k := by omega
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    rw [Nat.mul_div_right _ (by norm_num)]; push_cast; field_simp

/-- Printed Eq. (16) numerator `∑ i, max_j |gStar i ∩ gFormed j|`. -/
def naFormulaNum {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) : ℕ :=
  ∑ i : Fin m, Finset.univ.sup fun j : Fin k ↦ (gStar i ∩ gFormed j).card

theorem naFormulaNum_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naFormulaNum gStar gFormed =
      ∑ i : Fin m, Finset.univ.sup fun j : Fin k ↦ (gStar i ∩ gFormed j).card := by rfl

/-- Common NA denominator `∑ i, |gStar i|`. -/
def naDenom {α : Type*} {m : ℕ} (gStar : Fin m → Finset α) : ℕ := ∑ i : Fin m, (gStar i).card

theorem naDenom_def {α : Type*} {m : ℕ} (gStar : Fin m → Finset α) :
    naDenom gStar = ∑ i : Fin m, (gStar i).card := by rfl

/-- Printed Eq. (16) non-separable grouping accuracy metric (`\label{equ NA}`, line 987). -/
noncomputable def naFormulaMetric {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) : ℝ :=
  (naFormulaNum gStar gFormed : ℝ) / (naDenom gStar : ℝ)

theorem naFormulaMetric_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naFormulaMetric gStar gFormed =
      (naFormulaNum gStar gFormed : ℝ) / (naDenom gStar : ℝ) := by rfl

/-- Once-only matching predicate (line 991, *"The group `g_i` is only checked once"*). -/
def IsOnceOnlyMatching {m k : ℕ} (μ : Fin m → Option (Fin k)) : Prop :=
  ∀ ⦃i₁ i₂ : Fin m⦄ {j : Fin k}, μ i₁ = some j → μ i₂ = some j → i₁ = i₂

theorem isOnceOnlyMatching_def {m k : ℕ} (μ : Fin m → Option (Fin k)) :
    IsOnceOnlyMatching μ =
      (∀ ⦃i₁ i₂ : Fin m⦄ {j : Fin k}, μ i₁ = some j → μ i₂ = some j → i₁ = i₂) := by rfl

@[simp, grind =] theorem isOnceOnlyMatching_iff {m k : ℕ} (μ : Fin m → Option (Fin k)) :
    IsOnceOnlyMatching μ ↔
      ∀ ⦃i₁ i₂ : Fin m⦄ {j : Fin k}, μ i₁ = some j → μ i₂ = some j → i₁ = i₂ := Iff.rfl

instance decidableIsOnceOnlyMatching (m k : ℕ) (μ : Fin m → Option (Fin k)) :
    Decidable (IsOnceOnlyMatching μ) :=
  inferInstanceAs (Decidable (∀ i₁ i₂ : Fin m, ∀ j : Fin k,
    μ i₁ = some j → μ i₂ = some j → i₁ = i₂))

/-- Overlap cardinality achieved by a matching `μ : Fin m → Option (Fin k)`. -/
def matchingOverlapCard {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) (μ : Fin m → Option (Fin k)) : ℕ :=
  ∑ i : Fin m, match μ i with | none => 0 | some j => (gStar i ∩ gFormed j).card

theorem matchingOverlapCard_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) (μ : Fin m → Option (Fin k)) :
    matchingOverlapCard gStar gFormed μ =
      ∑ i : Fin m, match μ i with | none => 0 | some j => (gStar i ∩ gFormed j).card := by rfl

/-- Maximum once-only matching numerator over all injective partial assignments `μ`. -/
noncomputable def naMatchedNum {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) : ℕ :=
  sSup {n : ℕ | ∃ μ : Fin m → Option (Fin k),
    IsOnceOnlyMatching μ ∧ matchingOverlapCard gStar gFormed μ = n}

theorem naMatchedNum_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naMatchedNum gStar gFormed =
      sSup {n : ℕ | ∃ μ : Fin m → Option (Fin k),
        IsOnceOnlyMatching μ ∧ matchingOverlapCard gStar gFormed μ = n} := by rfl

/-- Once-only matched non-separable grouping accuracy metric implementing Eq. (16) + line 991. -/
noncomputable def naMatchedMetric {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) : ℝ :=
  (naMatchedNum gStar gFormed : ℝ) / (naDenom gStar : ℝ)

theorem naMatchedMetric_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naMatchedMetric gStar gFormed =
      (naMatchedNum gStar gFormed : ℝ) / (naDenom gStar : ℝ) := by rfl

private lemma naMatchedNum_bddAbove {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    BddAbove {n : ℕ | ∃ μ : Fin m → Option (Fin k),
      IsOnceOnlyMatching μ ∧ matchingOverlapCard gStar gFormed μ = n} := by
  refine ⟨naDenom gStar, fun n ⟨μ, _, hn⟩ ↦ hn ▸ Finset.sum_le_sum fun i _ ↦ ?_⟩
  cases μ i with
  | none => exact Nat.zero_le _
  | some j => exact Finset.card_le_card Finset.inter_subset_left

private lemma naMatchedNum_nonempty {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    ({n : ℕ | ∃ μ : Fin m → Option (Fin k),
      IsOnceOnlyMatching μ ∧ matchingOverlapCard gStar gFormed μ = n}).Nonempty :=
  ⟨0, fun _ ↦ none, ⟨fun _ _ _ h _ ↦ by simp at h, by simp [matchingOverlapCard]⟩⟩

/-- Any once-only matching lower-bounds `naMatchedNum`. -/
theorem le_naMatchedNum_of_matching {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) {μ : Fin m → Option (Fin k)}
    (hμ : IsOnceOnlyMatching μ) :
    matchingOverlapCard gStar gFormed μ ≤ naMatchedNum gStar gFormed :=
  le_csSup (naMatchedNum_bddAbove gStar gFormed) ⟨μ, hμ, rfl⟩

/-- Recursive helper implementing greedy without-replacement selection for `naGreedyMatching`. -/
noncomputable def greedyMatchAux {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    ℕ → Finset (Fin k) → (Fin m → Option (Fin k))
  | 0, _ => fun _ ↦ none
  | t + 1, used =>
    if ht : t < m then
      let avail : Finset (Fin k) := Finset.univ \ used
      if ha : avail.Nonempty then
        let i : Fin m := ⟨t, ht⟩
        let j : Fin k :=
          (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gFormed j).card) ha).choose
        let prev := greedyMatchAux gStar gFormed t (insert j used)
        fun r ↦ if r = i then some j else prev r
      else greedyMatchAux gStar gFormed t used
    else greedyMatchAux gStar gFormed t used

/-- Sequential greedy once-only matching implementing lines 990–992 directly. -/
noncomputable def naGreedyMatching {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) : Fin m → Option (Fin k) :=
  greedyMatchAux gStar gFormed m ∅

theorem naGreedyMatching_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naGreedyMatching gStar gFormed = greedyMatchAux gStar gFormed m ∅ := by rfl

/-- Greedy once-only non-separable grouping accuracy metric. -/
noncomputable def naGreedyMetric {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) : ℝ :=
  (matchingOverlapCard gStar gFormed (naGreedyMatching gStar gFormed) : ℝ) / (naDenom gStar : ℝ)

theorem naGreedyMetric_def {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naGreedyMetric gStar gFormed =
      (matchingOverlapCard gStar gFormed (naGreedyMatching gStar gFormed) : ℝ) /
        (naDenom gStar : ℝ) := by rfl

private lemma greedyMatchAux_spec {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    ∀ (t : ℕ) (used : Finset (Fin k)),
      (∀ r : Fin m, ∀ j : Fin k, greedyMatchAux gStar gFormed t used r = some j →
        r.1 < t ∧ j ∉ used) ∧
      IsOnceOnlyMatching (greedyMatchAux gStar gFormed t used)
  | 0, _ => ⟨fun _ _ h ↦ by simp [greedyMatchAux] at h,
      fun _ _ _ h _ ↦ by simp [greedyMatchAux] at h⟩
  | t + 1, used => by
    dsimp only [greedyMatchAux]; split_ifs with ht ha
    · set i : Fin m := ⟨t, ht⟩
      set avail : Finset (Fin k) := Finset.univ \ used
      set j : Fin k :=
        (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gFormed j).card) ha).choose
      have hj_not_used : j ∉ used := (Finset.mem_sdiff.mp
        (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gFormed j).card) ha).choose_spec.1).2
      have ih := greedyMatchAux_spec gStar gFormed t (insert j used)
      constructor
      · intro r j' hr; by_cases hri : r = i
        · have hsome : some j = some j' := by simpa [i, hri] using hr
          cases Option.some.inj hsome; exact ⟨by rw [hri]; exact Nat.lt_succ_self t, hj_not_used⟩
        · have hr' : greedyMatchAux gStar gFormed t (insert j used) r = some j' := by
            simpa [i, hri] using hr
          obtain ⟨hrt, hj_ni⟩ := ih.1 r j' hr'
          exact ⟨Nat.lt_succ_of_lt hrt, fun hmem ↦ hj_ni (Finset.mem_insert_of_mem hmem)⟩
      · intro r₁ r₂ j' hr₁ hr₂
        by_cases h1 : r₁ = i <;> by_cases h2 : r₂ = i
        · exact h1.trans h2.symm
        · have h1' : some j = some j' := by simpa [i, h1] using hr₁
          have h2' : greedyMatchAux gStar gFormed t (insert j used) r₂ = some j' := by
            simpa [i, h2] using hr₂
          cases Option.some.inj h1'; exact absurd (Finset.mem_insert_self _ _) (ih.1 r₂ j h2').2
        · have h2' : some j = some j' := by simpa [i, h2] using hr₂
          have h1' : greedyMatchAux gStar gFormed t (insert j used) r₁ = some j' := by
            simpa [i, h1] using hr₁
          cases Option.some.inj h2'; exact absurd (Finset.mem_insert_self _ _) (ih.1 r₁ j h1').2
        · have h1' : greedyMatchAux gStar gFormed t (insert j used) r₁ = some j' := by
            simpa [i, h1] using hr₁
          have h2' : greedyMatchAux gStar gFormed t (insert j used) r₂ = some j' := by
            simpa [i, h2] using hr₂
          exact ih.2 h1' h2'
    · have ih := greedyMatchAux_spec gStar gFormed t used
      exact ⟨fun r j hr ↦ ⟨Nat.lt_succ_of_lt (ih.1 r j hr).1, (ih.1 r j hr).2⟩, ih.2⟩
    · have ih := greedyMatchAux_spec gStar gFormed t used
      exact ⟨fun r j hr ↦ ⟨Nat.lt_succ_of_lt (ih.1 r j hr).1, (ih.1 r j hr).2⟩, ih.2⟩

/-- `naGreedyMatching` always satisfies `IsOnceOnlyMatching`. -/
theorem isOnceOnlyMatching_naGreedyMatching {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    IsOnceOnlyMatching (naGreedyMatching gStar gFormed) :=
  (greedyMatchAux_spec gStar gFormed m ∅).2

private lemma naFormulaNum_le_naDenom {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naFormulaNum gStar gFormed ≤ naDenom gStar :=
  Finset.sum_le_sum fun _ _ ↦ Finset.sup_le fun _ _ ↦ Finset.card_le_card Finset.inter_subset_left

private lemma naMatchedNum_le_naFormulaNum {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    naMatchedNum gStar gFormed ≤ naFormulaNum gStar gFormed := by
  refine csSup_le (naMatchedNum_nonempty gStar gFormed) fun n ⟨μ, _, hn⟩ ↦
    hn ▸ Finset.sum_le_sum fun i _ ↦ ?_
  cases μ i with
  | none => exact Nat.zero_le _
  | some j => exact Finset.le_sup (Finset.mem_univ j) (f := fun j ↦ (gStar i ∩ gFormed j).card)

/-- Monotonicity chain `0 ≤ naGreedyMetric ≤ naMatchedMetric ≤ naFormulaMetric ≤ 1`. -/
theorem naMetric_bounds {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) :
    0 ≤ naGreedyMetric gStar gFormed ∧
      naGreedyMetric gStar gFormed ≤ naMatchedMetric gStar gFormed ∧
      naMatchedMetric gStar gFormed ≤ naFormulaMetric gStar gFormed ∧
      naFormulaMetric gStar gFormed ≤ 1 := by
  have hden : (0 : ℝ) ≤ (naDenom gStar : ℝ) := Nat.cast_nonneg _
  have hg_le := le_naMatchedNum_of_matching gStar gFormed
    (isOnceOnlyMatching_naGreedyMatching gStar gFormed)
  refine ⟨by dsimp [naGreedyMetric]; positivity,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hg_le) hden,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (naMatchedNum_le_naFormulaNum gStar gFormed)) hden,
    ?_⟩
  dsimp only [naFormulaMetric]; by_cases h0 : naDenom gStar = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (naDenom gStar : ℝ) := by positivity
    rw [div_le_one hpos]; exact_mod_cast naFormulaNum_le_naDenom gStar gFormed

/-- Exact recovery `naMatchedMetric = 1` and `naFormulaMetric = 1` when `gFormed = gStar`. -/
theorem naMetric_exact_recovery {α : Type*} [DecidableEq α] {m : ℕ}
    (gStar : Fin m → Finset α) (hpos : 0 < naDenom gStar) :
    naMatchedMetric gStar gStar = 1 ∧ naFormulaMetric gStar gStar = 1 := by
  have hden : (naDenom gStar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hμ : IsOnceOnlyMatching (fun i : Fin m ↦ some i) := fun _ _ _ h1 h2 ↦ by
    simp only [Option.some.injEq] at h1 h2; exact h1.trans h2.symm
  have hcard : matchingOverlapCard gStar gStar (fun i : Fin m ↦ some i) = naDenom gStar := by
    simp [matchingOverlapCard, naDenom]
  have hmatch_eq : naMatchedNum gStar gStar = naDenom gStar :=
    le_antisymm (le_trans (naMatchedNum_le_naFormulaNum gStar gStar)
      (naFormulaNum_le_naDenom gStar gStar)) (hcard ▸ le_naMatchedNum_of_matching gStar gStar hμ)
  have hform_eq : naFormulaNum gStar gStar = naDenom gStar :=
    le_antisymm (naFormulaNum_le_naDenom gStar gStar) (hmatch_eq ▸ naMatchedNum_le_naFormulaNum _ _)
  exact ⟨by simp [naMatchedMetric, hmatch_eq, hden], by simp [naFormulaMetric, hform_eq, hden]⟩

private lemma greedyMatchAux_exact {α : Type*} [DecidableEq α] {m : ℕ}
    (gStar : Fin m → Finset α) (hne : ∀ i, (gStar i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (gStar i) (gStar j)) :
    ∀ t ≤ m, ∀ used : Finset (Fin m), (∀ r : Fin m, r.1 < t → r ∉ used) →
      ∀ r : Fin m, r.1 < t → greedyMatchAux gStar gStar t used r = some r
  | 0, _, _, _, r, hr => by omega
  | t + 1, ht_le, used, hnotused, r, hr => by
    have ht : t < m := by omega
    have hmem_avail : (⟨t, ht⟩ : Fin m) ∈ Finset.univ \ used :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotused ⟨t, ht⟩ (Nat.lt_succ_self t)⟩
    have ha : (Finset.univ \ used).Nonempty := ⟨⟨t, ht⟩, hmem_avail⟩
    dsimp only [greedyMatchAux]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ha)]
    set avail : Finset (Fin m) := Finset.univ \ used
    set i : Fin m := ⟨t, ht⟩
    set j : Fin m :=
      (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gStar j).card) ha).choose
    have hj_spec :=
      (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gStar j).card) ha).choose_spec
    have hji : j = i := by
      by_contra hne_ji
      have hdis : gStar i ∩ gStar j = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj (Ne.symm hne_ji))
      have hle_max := hj_spec.2 i hmem_avail
      rw [hdis, Finset.card_empty, Finset.inter_self, Nat.le_zero] at hle_max
      exact (hne i).ne_empty (Finset.card_eq_zero.mp hle_max)
    by_cases hri : r = i
    · simp only [i, hri, ↓reduceIte, hji]
    · simp only [i, hri, ↓reduceIte]
      have hrt : r.1 < t := by have : r.1 ≠ t := fun heq ↦ hri (Fin.ext heq); omega
      refine greedyMatchAux_exact gStar hne hdisj t (Nat.le_of_lt ht) (insert j used) ?_ r hrt
      intro s hs hmem; rcases Finset.mem_insert.mp hmem with rfl | hsu
      · exact absurd (by simp [i, hji] at hs) (Nat.lt_irrefl t)
      · exact hnotused s (Nat.lt_succ_of_lt hs) hsu

private lemma naDenom_cast_ne_zero {α : Type*} {m : ℕ} (gStar : Fin m → Finset α)
    (hm : 0 < m) (hne : ∀ i, (gStar i).Nonempty) : (naDenom gStar : ℝ) ≠ 0 := by
  have hden_pos : 0 < naDenom gStar :=
    lt_of_lt_of_le (Finset.card_pos.mpr (hne ⟨0, hm⟩))
      (Finset.single_le_sum (f := fun i ↦ (gStar i).card) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  exact Nat.cast_ne_zero.mpr hden_pos.ne'

/-- Exact greedy recovery `naGreedyMetric gStar gStar = 1` for nonempty pairwise-disjoint groups. -/
theorem naGreedyMetric_exact_recovery {α : Type*} [DecidableEq α] {m : ℕ}
    (gStar : Fin m → Finset α) (hm : 0 < m) (hne : ∀ i, (gStar i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (gStar i) (gStar j)) :
    naGreedyMetric gStar gStar = 1 := by
  have hmatch : ∀ r : Fin m, naGreedyMatching gStar gStar r = some r := fun r ↦
    greedyMatchAux_exact gStar hne hdisj m le_rfl ∅ (fun _ _ ↦ Finset.notMem_empty _) r r.isLt
  have hcard : matchingOverlapCard gStar gStar (naGreedyMatching gStar gStar) = naDenom gStar := by
    simp [matchingOverlapCard, naDenom, hmatch]
  have hden := naDenom_cast_ne_zero gStar hm hne
  simp [naGreedyMetric, hcard, hden]

/-- Exact recovery across any permutation `σ : Equiv.Perm (Fin m)` of formed groups. -/
theorem naMetric_exact_recovery_perm {α : Type*} [DecidableEq α] {m : ℕ}
    (gStar : Fin m → Finset α) (σ : Equiv.Perm (Fin m)) (hm : 0 < m)
    (hne : ∀ i, (gStar i).Nonempty) :
    naMatchedMetric gStar (gStar ∘ σ) = 1 ∧ naFormulaMetric gStar (gStar ∘ σ) = 1 := by
  have hden := naDenom_cast_ne_zero gStar hm hne
  have hμ : IsOnceOnlyMatching (fun i : Fin m ↦ some (σ.symm i)) := fun _ _ _ h1 h2 ↦ by
    simp only [Option.some.injEq] at h1 h2; exact σ.symm.injective (h1.trans h2.symm)
  have hcard : matchingOverlapCard gStar (gStar ∘ σ) (fun i : Fin m ↦ some (σ.symm i)) =
      naDenom gStar := by
    simp [matchingOverlapCard, naDenom]
  have hmatch_eq : naMatchedNum gStar (gStar ∘ σ) = naDenom gStar :=
    le_antisymm (le_trans (naMatchedNum_le_naFormulaNum _ _) (naFormulaNum_le_naDenom _ _))
      (hcard ▸ le_naMatchedNum_of_matching gStar (gStar ∘ σ) hμ)
  have hform_eq : naFormulaNum gStar (gStar ∘ σ) = naDenom gStar :=
    le_antisymm (naFormulaNum_le_naDenom _ _) (hmatch_eq ▸ naMatchedNum_le_naFormulaNum _ _)
  exact ⟨by simp [naMatchedMetric, hmatch_eq, hden], by simp [naFormulaMetric, hform_eq, hden]⟩

/-- Merged single-group theorem explaining Table III (`f₁₄`–`f₁₅`, `20.0%` for `m = 5`) vs.
printed Eq. (16) (`100%`) and Table IV (`73.3%`, `70.0%`, `68.9%`, `68.3%`, `68%`). -/
theorem naMetric_merged_single_group {α : Type*} [DecidableEq α] {m s : ℕ}
    (hm : 0 < m) (hs : 0 < s) (gStar : Fin m → Finset α) (hcard : ∀ i, (gStar i).card = s) :
    let gMerged : Fin 1 → Finset α := fun _ ↦ Finset.univ.biUnion gStar
    naFormulaMetric gStar gMerged = 1 ∧
      naMatchedMetric gStar gMerged = 1 / (m : ℝ) ∧
      naGreedyMetric gStar gMerged = 1 / (m : ℝ) := by
  intro gMerged
  have hden : naDenom gStar = m * s := by simp [naDenom, hcard]
  have hsub : ∀ i : Fin m, gStar i ⊆ gMerged 0 :=
    fun i x hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hinter : ∀ i : Fin m, (gStar i ∩ gMerged 0).card = s :=
    fun i ↦ by rw [Finset.inter_eq_left.mpr (hsub i), hcard i]
  have hform_num : naFormulaNum gStar gMerged = m * s := by simp [naFormulaNum, hinter]
  have hmatch_le : ∀ μ : Fin m → Option (Fin 1), IsOnceOnlyMatching μ →
      matchingOverlapCard gStar gMerged μ ≤ s := by
    intro μ hμ; by_cases hex : ∃ i₀ : Fin m, μ i₀ = some 0
    · rcases hex with ⟨i₀, hi₀⟩
      have hval : matchingOverlapCard gStar gMerged μ ≤ s := by
        rw [matchingOverlapCard_def]
        refine le_trans (Finset.sum_le_sum (g := fun i : Fin m ↦ if i = i₀ then s else 0)
          fun i _ ↦ ?_) (by simp)
        by_cases h : i = i₀
        · subst h; simp only [↓reduceIte, hi₀]; exact (hinter i).le
        · simp only [h, ↓reduceIte]; cases hμi : μ i with
          | none => exact Nat.zero_le _
          | some j => rw [Fin.eq_zero j] at hμi; exact absurd (hμ hμi hi₀) h
      exact hval
    · push Not at hex
      have hval : matchingOverlapCard gStar gMerged μ = 0 := by
        rw [matchingOverlapCard_def]
        apply Finset.sum_eq_zero
        intro i _; cases hμi : μ i with
        | none => rfl
        | some j => rw [Fin.eq_zero j] at hμi; exact absurd hμi (hex i)
      rw [hval]; exact Nat.zero_le s
  have hgreedy_eq : matchingOverlapCard gStar gMerged (naGreedyMatching gStar gMerged) = s := by
    have hle := hmatch_le _ (isOnceOnlyMatching_naGreedyMatching gStar gMerged)
    have hlast : naGreedyMatching gStar gMerged ⟨m - 1, by omega⟩ = some 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨t, ht⟩
      have ht_lt : t < m := by omega
      have hm1 : (⟨m - 1, by omega⟩ : Fin m) = ⟨t, ht_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hm1, naGreedyMatching_def]
      have hstep : greedyMatchAux gStar gMerged (t + 1) ∅ ⟨t, ht_lt⟩ = some 0 := by
        have ha : (Finset.univ \ (∅ : Finset (Fin 1))).Nonempty := ⟨0, by simp⟩
        dsimp only [greedyMatchAux]; simp only [ht_lt, ↓reduceDIte, ha, ↓reduceIte]
        exact congrArg some (Fin.eq_zero _)
      have haux : greedyMatchAux gStar gMerged m ∅ ⟨t, ht_lt⟩ =
          greedyMatchAux gStar gMerged (t + 1) ∅ ⟨t, ht_lt⟩ := by
        cases ht; rfl
      exact haux.trans hstep
    have hge : s ≤ matchingOverlapCard gStar gMerged (naGreedyMatching gStar gMerged) := by
      rw [matchingOverlapCard_def]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)))
      rw [hlast]; exact (hinter _).symm.le
    exact le_antisymm hle hge
  have hmatched_eq : naMatchedNum gStar gMerged = s :=
    le_antisymm (csSup_le (naMatchedNum_nonempty _ _) fun n ⟨μ, hμ, hn⟩ ↦ hn ▸ hmatch_le μ hμ)
      (hgreedy_eq ▸ le_naMatchedNum_of_matching gStar gMerged
        (isOnceOnlyMatching_naGreedyMatching gStar gMerged))
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsr : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  refine ⟨by simp [naFormulaMetric, hform_num, hden, hmr, hsr], ?_, ?_⟩
  · simp only [naMatchedMetric, hmatched_eq, hden, Nat.cast_mul]; field_simp
  · simp only [naGreedyMetric, hgreedy_eq, hden, Nat.cast_mul]; field_simp

/-- Closed-form Table III & Table IV average NA proportion `(2 * m + 1) / (3 * m)` across `6`
partially separable BMS problems `f₁₀`–`f₁₅`, matching `73.3%`, `70.0%`, `68.9%`, `68.3%`, `68%`. -/
theorem bms_table_four_na_average_formula {m : ℕ} (hm : 0 < m) :
    ((4 * (1 : ℝ) + 2 * (1 / (m : ℝ))) / 6 = (2 * (m : ℝ) + 1) / (3 * (m : ℝ))) ∧
      (m = 5 → (2 * (m : ℝ) + 1) / (3 * (m : ℝ)) = 11 / 15) ∧
      (m = 10 → (2 * (m : ℝ) + 1) / (3 * (m : ℝ)) = 7 / 10) ∧
      (m = 15 → (2 * (m : ℝ) + 1) / (3 * (m : ℝ)) = 31 / 45) ∧
      (m = 20 → (2 * (m : ℝ) + 1) / (3 * (m : ℝ)) = 41 / 60) ∧
      (m = 25 → (2 * (m : ℝ) + 1) / (3 * (m : ℝ)) = 17 / 25) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨by field_simp; ring, fun h ↦ by subst h; norm_num, fun h ↦ by subst h; norm_num,
    fun h ↦ by subst h; norm_num, fun h ↦ by subst h; norm_num, fun h ↦ by subst h; norm_num⟩

private lemma greedyMatchAux_equiv {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) (σ : Fin m ≃ Fin k)
    (hne : ∀ i, (gStar i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (gStar i) (gStar j))
    (hEq : ∀ i, gFormed (σ i) = gStar i) :
    ∀ t ≤ m, ∀ used : Finset (Fin k), (∀ r : Fin m, r.1 < t → σ r ∉ used) →
      ∀ r : Fin m, r.1 < t → greedyMatchAux gStar gFormed t used r = some (σ r)
  | 0, _, _, _, r, hr => by omega
  | t + 1, ht_le, used, hnotused, r, hr => by
    have ht : t < m := by omega
    let i : Fin m := ⟨t, ht⟩
    have hmem_avail : σ i ∈ Finset.univ \ used :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotused i (Nat.lt_succ_self t)⟩
    have ha : (Finset.univ \ used).Nonempty := ⟨σ i, hmem_avail⟩
    dsimp only [greedyMatchAux]
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ha)]
    set avail : Finset (Fin k) := Finset.univ \ used
    set j : Fin k :=
      (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gFormed j).card) ha).choose
    have hj_spec :=
      (Finset.exists_max_image avail (fun j ↦ (gStar i ∩ gFormed j).card) ha).choose_spec
    have hji : j = σ i := by
      by_contra hne_ji
      have hne_s : i ≠ σ.symm j := fun heq ↦ hne_ji (by simp [heq])
      have hdis : gStar i ∩ gFormed j = ∅ := by
        rw [← σ.apply_symm_apply j, hEq (σ.symm j)]
        exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj hne_s)
      have hle_max := hj_spec.2 (σ i) hmem_avail
      rw [hdis, Finset.card_empty, hEq i, Finset.inter_self, Nat.le_zero] at hle_max
      exact (hne i).ne_empty (Finset.card_eq_zero.mp hle_max)
    by_cases hri : r = i
    · simp only [i, hri, ↓reduceIte, hji]
    · simp only [i, hri, ↓reduceIte]
      have hrt : r.1 < t := by have : r.1 ≠ t := fun heq ↦ hri (Fin.ext heq); omega
      refine greedyMatchAux_equiv gStar gFormed σ hne hdisj hEq t (Nat.le_of_lt ht)
        (insert j used) ?_ r hrt
      intro s hs hmem; rcases Finset.mem_insert.mp hmem with hEqSj | hsu
      · have hsEq : s = i := σ.injective (hEqSj.trans hji)
        exact absurd (by simp [i, hsEq] at hs) (Nat.lt_irrefl t)
      · exact hnotused s (Nat.lt_succ_of_lt hs) hsu

/-- Exact recovery across any equivalence `σ : Fin m ≃ Fin k` matching `gFormed (σ i) = gStar i`
for nonempty pairwise-disjoint ground-truth groups (`naMatchedMetric = naFormulaMetric =
naGreedyMetric = 1`). -/
theorem naGreedyMetric_exact_recovery_equiv {α : Type*} [DecidableEq α] {m k : ℕ}
    (gStar : Fin m → Finset α) (gFormed : Fin k → Finset α) (σ : Fin m ≃ Fin k)
    (hm : 0 < m) (hne : ∀ i, (gStar i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (gStar i) (gStar j))
    (hEq : ∀ i, gFormed (σ i) = gStar i) :
    naMatchedMetric gStar gFormed = 1 ∧
      naFormulaMetric gStar gFormed = 1 ∧
      naGreedyMetric gStar gFormed = 1 := by
  have hden := naDenom_cast_ne_zero gStar hm hne
  have hμ : IsOnceOnlyMatching (fun i : Fin m ↦ some (σ i)) := fun _ _ _ h1 h2 ↦ by
    simp only [Option.some.injEq] at h1 h2; exact σ.injective (h1.trans h2.symm)
  have hcard : matchingOverlapCard gStar gFormed (fun i : Fin m ↦ some (σ i)) = naDenom gStar := by
    simp [matchingOverlapCard, naDenom, hEq]
  have hmatch_eq : naMatchedNum gStar gFormed = naDenom gStar :=
    le_antisymm (le_trans (naMatchedNum_le_naFormulaNum _ _) (naFormulaNum_le_naDenom _ _))
      (hcard ▸ le_naMatchedNum_of_matching gStar gFormed hμ)
  have hform_eq : naFormulaNum gStar gFormed = naDenom gStar :=
    le_antisymm (naFormulaNum_le_naDenom _ _) (hmatch_eq ▸ naMatchedNum_le_naFormulaNum _ _)
  have hmatchG : ∀ r : Fin m, naGreedyMatching gStar gFormed r = some (σ r) := fun r ↦
    greedyMatchAux_equiv gStar gFormed σ hne hdisj hEq m le_rfl ∅
      (fun _ _ ↦ Finset.notMem_empty _) r r.isLt
  have hcardG : matchingOverlapCard gStar gFormed (naGreedyMatching gStar gFormed) =
      naDenom gStar := by
    simp [matchingOverlapCard, naDenom, hmatchG, hEq]
  exact ⟨by simp [naMatchedMetric, hmatch_eq, hden],
    by simp [naFormulaMetric, hform_eq, hden],
    by simp [naGreedyMetric, hcardG, hden]⟩

end AccuracyMetrics

end Papers.arxiv_2403_01192
