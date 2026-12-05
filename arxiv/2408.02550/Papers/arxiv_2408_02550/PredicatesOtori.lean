module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesEdges

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


/-!
# Colored and Oriented Torus Predicates ($\mathrm{Ctori}'$ and $\mathrm{Otori}'$)

Formalization of label bit-vectors, group-adjacency helpers, the vertex-colored torus predicate
$\mathrm{Ctori}'$, and the group-oriented torus predicate $\mathrm{Otori}'$ together with Lemma
`\label{lemma:statements}` from Sections 4.3--4.5 of Michał Makowski's paper *On the Complexity of
the Conditional Independence Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Label bit-vectors & group helpers**: `labelBitVec`, `labelBitVec_def`,
  `isValidLabelBitVec_labelBitVec`, `exists_labelBitVec_of_isValidLabelBitVec`, `compl2`,
  `compl2_def`, `compl4`, `compl4_def`, `isVertGroupPair`, `isHorizGroupPair`,
  `cycle4_groups_all_distinct`.
- **$\mathrm{Ctori}'$ and $\mathrm{Otori}'$ (`Section 4.5`)**: `predCtori'`, `predCtori'_def`,
  `predCtori'_comp_map`, `predCtori'_comp_inj`, `predOtori'`, `predOtori'_def`,
  `predOtori'_comp_map`, `predOtori'_comp_inj`, `predOtori'_sound_with`, `predOtori'_sound`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.3--4.5 (`\label{section:edges}`,
  lines 730--735, 846--911): $T_{k+1}$, $\mathrm{Ctori}'$, $\mathrm{Otori}'$, $J_1, J_2$, and Lemma
  `\label{lemma:statements}`.

## Formalization Notes

None (all 0-based group indices `4t + g` lie in `Fin (4 * D.numTiles)`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Label Bit-Vectors, Complements, and Group Adjacency -/

section LabelGroupHelpers

/-- Canonical binary label vector in `Fin (k + 1) → Fin 2` for sign bit `sign : Fin 2`
(`0` = positive, `1` = negative) and label index `lbl : Fin k`: equals `1 - sign` at `lbl.castSucc`
and `sign` everywhere else (`Section 4.3`, lines 730–735). -/
def labelBitVec {k : ℕ} (sign : Fin 2) (lbl : Fin k) : Fin (k + 1) → Fin 2 :=
  fun i ↦ if i = lbl.castSucc then 1 - sign else sign

/-- Definitional unfolding of `labelBitVec`. -/
lemma labelBitVec_def {k : ℕ} (sign : Fin 2) (lbl : Fin k) (i : Fin (k + 1)) :
    labelBitVec sign lbl i = if i = lbl.castSucc then 1 - sign else sign := by
  unfold labelBitVec; rfl

@[simp] lemma labelBitVec_last {k : ℕ} (sign : Fin 2) (lbl : Fin k) :
    labelBitVec sign lbl (Fin.last k) = sign := by
  rw [labelBitVec_def, ite_eq_right]
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_castSucc] at hv
  omega

@[simp] lemma labelBitVec_self {k : ℕ} (sign : Fin 2) (lbl : Fin k) :
    labelBitVec sign lbl lbl.castSucc = 1 - sign := by
  rw [labelBitVec_def, ite_eq_left rfl]

lemma labelBitVec_injective {k : ℕ} :
    Function.Injective (fun p : Fin 2 × Fin k ↦ labelBitVec p.1 p.2) := by
  rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ heq
  have hs : s₁ = s₂ := by
    have := congrFun heq (Fin.last k)
    simpa using this
  subst hs
  have hj : j₁ = j₂ := by
    by_contra hne
    have h1 := congrFun heq j₁.castSucc
    simp only [labelBitVec_self] at h1
    rw [labelBitVec_def, ite_eq_right (fun (h : j₁.castSucc = j₂.castSucc) ↦
      hne (Fin.castSucc_inj.1 h))] at h1
    fin_cases s₁ <;> cases h1
  exact Prod.ext rfl hj

/-- Every `labelBitVec sign lbl` is a valid label bit-vector in $T_{k+1}$. -/
theorem isValidLabelBitVec_labelBitVec {k : ℕ} (sign : Fin 2) (lbl : Fin k) :
    IsValidLabelBitVec (labelBitVec sign lbl) := by
  rw [isValidLabelBitVec_def]
  refine ⟨lbl, ?_, fun j hj ↦ ?_⟩
  · simp only [labelBitVec_self, labelBitVec_last]
    fin_cases sign <;> decide
  · by_contra hne
    rw [labelBitVec_last, labelBitVec_def, ite_eq_right (fun (h : j.castSucc = lbl.castSucc) ↦
      hne (Fin.castSucc_inj.1 h))] at hj
    exact hj rfl

private lemma fin_two_cases_torus (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Any `w : Fin (k + 1) → Fin 2` satisfying `IsValidLabelBitVec` equals `labelBitVec sign lbl`
for a unique `(sign, lbl)`. -/
theorem exists_labelBitVec_of_isValidLabelBitVec {k : ℕ} {w : Fin (k + 1) → Fin 2}
    (hw : IsValidLabelBitVec w) :
    ∃! p : Fin 2 × Fin k, w = labelBitVec p.1 p.2 := by
  rw [isValidLabelBitVec_def] at hw
  obtain ⟨lbl, hlbl, huniq⟩ := hw
  refine ⟨(w (Fin.last k), lbl), funext fun i ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hi : i.1 < k
    · let j : Fin k := ⟨i.1, hi⟩
      have hij : i = j.castSucc := Fin.ext rfl
      rw [hij, labelBitVec_def]
      by_cases hj : j = lbl
      · subst hj; rw [ite_eq_left rfl]
        rcases fin_two_cases_torus (w j.castSucc) with h1 | h1 <;>
          rcases fin_two_cases_torus (w (Fin.last k)) with h2 | h2 <;>
          simp_all [ne_eq]
      · rw [ite_eq_right (fun (h : j.castSucc = lbl.castSucc) ↦ hj (Fin.castSucc_inj.1 h))]
        by_contra hne
        exact hj (huniq j hne)
    · have hil : i = Fin.last k :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp hi))
      subst hil; rw [labelBitVec_last]
  · exact labelBitVec_injective (by
      have h1 : labelBitVec (w (Fin.last k)) lbl = labelBitVec q.1 q.2 := by
        rw [← hq]
        funext i
        by_cases hi : i.1 < k
        · let j : Fin k := ⟨i.1, hi⟩
          have hij : i = j.castSucc := Fin.ext rfl
          rw [hij, labelBitVec_def]
          by_cases hj : j = lbl
          · subst hj; rw [ite_eq_left rfl]
            rcases fin_two_cases_torus (w j.castSucc) with h1 | h1 <;>
              rcases fin_two_cases_torus (w (Fin.last k)) with h2 | h2 <;>
              simp_all [ne_eq]
          · rw [ite_eq_right (fun (h : j.castSucc = lbl.castSucc) ↦ hj (Fin.castSucc_inj.1 h))]
            by_contra hne; exact hj (huniq j (fun h ↦ hne h.symm))
        · have hil : i = Fin.last k :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp hi))
          subst hil; rw [labelBitVec_last]
      exact h1.symm)

/-- Complement of `{j₁, j₂}` inside `Fin (k + 1)` (`Section 4.5`, lines 870–877). -/
def compl2 {k : ℕ} (j₁ j₂ : Fin k) : Finset (Fin (k + 1)) :=
  Finset.univ \ {j₁.castSucc, j₂.castSucc}

/-- Definitional unfolding of `compl2`. -/
lemma compl2_def {k : ℕ} (j₁ j₂ : Fin k) :
    compl2 j₁ j₂ = Finset.univ \ {j₁.castSucc, j₂.castSucc} := by
  unfold compl2; rfl

/-- Complement of `{j₀, j₁, j₂, j₃}` inside `Fin (k + 1)` (`Section 4.6`, lines 1064–1069). -/
def compl4 {k : ℕ} (j₀ j₁ j₂ j₃ : Fin k) : Finset (Fin (k + 1)) :=
  Finset.univ \ {j₀.castSucc, j₁.castSucc, j₂.castSucc, j₃.castSucc}

/-- Definitional unfolding of `compl4`. -/
lemma compl4_def {k : ℕ} (j₀ j₁ j₂ j₃ : Fin k) :
    compl4 j₀ j₁ j₂ j₃ = Finset.univ \ {j₀.castSucc, j₁.castSucc, j₂.castSucc, j₃.castSucc} := by
  unfold compl4; rfl

lemma satIndicator_last_eq_true_iff {k : ℕ} (sign : Fin 2) (lbl : Fin k) (target : Fin 2) :
    satIndicator (labelBitVec sign lbl) (if target = 1 then {Fin.last k} else ∅)
      (if target = 0 then {Fin.last k} else ∅) = true ↔ sign = target := by
  fin_cases target <;> simp [satIndicator_eq_true_iff]

lemma satIndicator_last_pos_iff {k : ℕ} (sign : Fin 2) (lbl : Fin k) :
    satIndicator (labelBitVec sign lbl) {Fin.last k} ∅ = true ↔ sign = 1 := by
  simp [satIndicator_eq_true_iff]

lemma satIndicator_last_neg_iff {k : ℕ} (sign : Fin 2) (lbl : Fin k) :
    satIndicator (labelBitVec sign lbl) ∅ {Fin.last k} = true ↔ sign = 0 := by
  simp [satIndicator_eq_true_iff]

lemma satIndicator_compl2_pos_iff {k : ℕ} (sign : Fin 2) (lbl j₁ j₂ : Fin k) :
    satIndicator (labelBitVec sign lbl) ∅ (compl2 j₁ j₂) = true ↔
      sign = 0 ∧ (lbl = j₁ ∨ lbl = j₂) := by
  rw [satIndicator_eq_true_iff, compl2_def]
  constructor
  · rintro ⟨_, h0⟩
    have hlast : Fin.last k ∈ Finset.univ \ {j₁.castSucc, j₂.castSucc} := by
      simp [Fin.ext_iff]; constructor <;> omega
    have hs0 : sign = 0 := by simpa using h0 (Fin.last k) hlast
    refine ⟨hs0, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : lbl.castSucc ∈ Finset.univ \ {j₁.castSucc, j₂.castSucc} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Fin.ext_iff, Fin.val_castSucc]
      exact ⟨fun h ↦ hnot.1 (Fin.ext h), fun h ↦ hnot.2 (Fin.ext h)⟩
    have h1 := h0 lbl.castSucc hmem
    rw [labelBitVec_self, hs0] at h1
    cases h1
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun i hi ↦ ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      rw [labelBitVec_def, ite_eq_right hi.1]
    · refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun i hi ↦ ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      rw [labelBitVec_def, ite_eq_right hi.2]

lemma satIndicator_compl2_neg_iff {k : ℕ} (sign : Fin 2) (lbl j₁ j₂ : Fin k) :
    satIndicator (labelBitVec sign lbl) (compl2 j₁ j₂) ∅ = true ↔
      sign = 1 ∧ (lbl = j₁ ∨ lbl = j₂) := by
  rw [satIndicator_eq_true_iff, compl2_def]
  constructor
  · rintro ⟨h1, _⟩
    have hlast : Fin.last k ∈ Finset.univ \ {j₁.castSucc, j₂.castSucc} := by
      simp [Fin.ext_iff]; constructor <;> omega
    have hs1 : sign = 1 := by simpa using h1 (Fin.last k) hlast
    refine ⟨hs1, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : lbl.castSucc ∈ Finset.univ \ {j₁.castSucc, j₂.castSucc} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Fin.ext_iff, Fin.val_castSucc]
      exact ⟨fun h ↦ hnot.1 (Fin.ext h), fun h ↦ hnot.2 (Fin.ext h)⟩
    have h0 := h1 lbl.castSucc hmem
    rw [labelBitVec_self, hs1] at h0
    cases h0
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨fun i hi ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      rw [labelBitVec_def, ite_eq_right hi.1]
    · refine ⟨fun i hi ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      rw [labelBitVec_def, ite_eq_right hi.2]

lemma satIndicator_compl4_pos_iff {k : ℕ} (sign : Fin 2) (lbl j₀ j₁ j₂ j₃ : Fin k) :
    satIndicator (labelBitVec sign lbl) ∅ (compl4 j₀ j₁ j₂ j₃) = true ↔
      sign = 0 ∧ (lbl = j₀ ∨ lbl = j₁ ∨ lbl = j₂ ∨ lbl = j₃) := by
  rw [satIndicator_eq_true_iff, compl4_def]
  constructor
  · rintro ⟨_, h0⟩
    have hlast : Fin.last k ∈ Finset.univ \
        {j₀.castSucc, j₁.castSucc, j₂.castSucc, j₃.castSucc} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have hs0 : sign = 0 := by simpa using h0 (Fin.last k) hlast
    refine ⟨hs0, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : lbl.castSucc ∈ Finset.univ \
        {j₀.castSucc, j₁.castSucc, j₂.castSucc, j₃.castSucc} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Fin.ext_iff, Fin.val_castSucc]
      exact ⟨fun h ↦ hnot.1 (Fin.ext h), fun h ↦ hnot.2.1 (Fin.ext h),
        fun h ↦ hnot.2.2.1 (Fin.ext h), fun h ↦ hnot.2.2.2 (Fin.ext h)⟩
    have h1 := h0 lbl.castSucc hmem
    rw [labelBitVec_self, hs0] at h1
    cases h1
  · rintro ⟨rfl, rfl | rfl | rfl | rfl⟩ <;>
    · refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun i hi ↦ ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      rw [labelBitVec_def, ite_eq_right]
      tauto

lemma satIndicator_compl4_neg_iff {k : ℕ} (sign : Fin 2) (lbl j₀ j₁ j₂ j₃ : Fin k) :
    satIndicator (labelBitVec sign lbl) (compl4 j₀ j₁ j₂ j₃) ∅ = true ↔
      sign = 1 ∧ (lbl = j₀ ∨ lbl = j₁ ∨ lbl = j₂ ∨ lbl = j₃) := by
  rw [satIndicator_eq_true_iff, compl4_def]
  constructor
  · rintro ⟨h1, _⟩
    have hlast : Fin.last k ∈ Finset.univ \
        {j₀.castSucc, j₁.castSucc, j₂.castSucc, j₃.castSucc} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have hs1 : sign = 1 := by simpa using h1 (Fin.last k) hlast
    refine ⟨hs1, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : lbl.castSucc ∈ Finset.univ \
        {j₀.castSucc, j₁.castSucc, j₂.castSucc, j₃.castSucc} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Fin.ext_iff, Fin.val_castSucc]
      exact ⟨fun h ↦ hnot.1 (Fin.ext h), fun h ↦ hnot.2.1 (Fin.ext h),
        fun h ↦ hnot.2.2.1 (Fin.ext h), fun h ↦ hnot.2.2.2 (Fin.ext h)⟩
    have h0 := h1 lbl.castSucc hmem
    rw [labelBitVec_self, hs1] at h0
    cases h0
  · rintro ⟨rfl, rfl | rfl | rfl | rfl⟩ <;>
    · refine ⟨fun i hi ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      rw [labelBitVec_def, ite_eq_right]
      tauto

/-- Allowed unordered group pairs on vertical edges (`Section 4.5`, line 883): `{0, 1}` or
`{2, 3}`. -/
def isVertGroupPair (g₁ g₂ : ℕ) : Bool :=
  decide ((g₁ = 0 ∧ g₂ = 1) ∨ (g₁ = 1 ∧ g₂ = 0) ∨ (g₁ = 2 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 2))

/-- Definitional unfolding of `isVertGroupPair`. -/
lemma isVertGroupPair_def (g₁ g₂ : ℕ) :
    isVertGroupPair g₁ g₂ =
      decide ((g₁ = 0 ∧ g₂ = 1) ∨ (g₁ = 1 ∧ g₂ = 0) ∨ (g₁ = 2 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 2)) := by
  unfold isVertGroupPair; rfl

/-- Allowed unordered group pairs on horizontal edges (`Section 4.5`, line 884): `{1, 2}` or
`{0, 3}`. -/
def isHorizGroupPair (g₁ g₂ : ℕ) : Bool :=
  decide ((g₁ = 1 ∧ g₂ = 2) ∨ (g₁ = 2 ∧ g₂ = 1) ∨ (g₁ = 0 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 0))

/-- Definitional unfolding of `isHorizGroupPair`. -/
lemma isHorizGroupPair_def (g₁ g₂ : ℕ) :
    isHorizGroupPair g₁ g₂ =
      decide ((g₁ = 1 ∧ g₂ = 2) ∨ (g₁ = 2 ∧ g₂ = 1) ∨ (g₁ = 0 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 0)) := by
  unfold isHorizGroupPair; rfl

lemma isVertGroupPair_self (g : ℕ) : isVertGroupPair g g = false := by
  rw [isVertGroupPair_def, decide_eq_false_iff_not]; omega

lemma isHorizGroupPair_self (g : ℕ) : isHorizGroupPair g g = false := by
  rw [isHorizGroupPair_def, decide_eq_false_iff_not]; omega

lemma vert_pair_lt_four {g₁ g₂ : ℕ} (h : isVertGroupPair g₁ g₂ = true) : g₁ < 4 ∧ g₂ < 4 := by
  rw [isVertGroupPair_def, decide_eq_true_eq] at h; omega

lemma horiz_pair_lt_four {g₁ g₂ : ℕ} (h : isHorizGroupPair g₁ g₂ = true) : g₁ < 4 ∧ g₂ < 4 := by
  rw [isHorizGroupPair_def, decide_eq_true_eq] at h; omega

lemma cycle4_groups_all_distinct {g₀₀ g₀₁ g₁₀ g₁₁ : ℕ}
    (hv1 : isVertGroupPair g₁₀ g₁₁ = true)
    (hh0 : isHorizGroupPair g₀₀ g₁₀ = true) (hh1 : isHorizGroupPair g₀₁ g₁₁ = true) :
    g₀₀ ≠ g₀₁ ∧ g₀₀ ≠ g₁₀ ∧ g₀₀ ≠ g₁₁ ∧ g₀₁ ≠ g₁₀ ∧ g₀₁ ≠ g₁₁ ∧ g₁₀ ≠ g₁₁ := by
  rw [isVertGroupPair_def, decide_eq_true_eq] at hv1
  rw [isHorizGroupPair_def, decide_eq_true_eq] at hh0 hh1
  omega

end LabelGroupHelpers

/-! ### Section 2: Colored and Oriented Torus Predicates (`Section 4.5`) -/

section CtoriAndOtori

/-- Colored doubled torus predicate $\mathrm{Ctori}'(X^2, Y^2, Z, W^{k+1}, V^{k+1}, \bar{V}^{k+1},
F)$ (`Section 4.5`, line 848). -/
def predCtori' {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW] [Fintype αV]
    [Fintype αVb] [Fintype αF] {k : ℕ} (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (k + 1) → αW) (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb)
    (F : Ω → αF) : Prop :=
  predTori' p B X₁ X₂ Y₁ Y₂ Z ∧
  predCold p B (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) W V Vb F

/-- Definitional unfolding of `predCtori'`. -/
lemma predCtori'_def {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW] [Fintype αV]
    [Fintype αVb] [Fintype αF] {k : ℕ} (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (k + 1) → αW) (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb)
    (F : Ω → αF) :
    predCtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F =
      (predTori' p B X₁ X₂ Y₁ Y₂ Z ∧
        predCold p B (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) W V Vb F) := by
  unfold predCtori'; rfl

/-- Measure-preserving pullback invariance of `predCtori'`. -/
theorem predCtori'_comp_map {Ω Ω' α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype Ω'] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (h : predCtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F) :
    predCtori' p' (B ∘ π) (X₁ ∘ π) (X₂ ∘ π) (Y₁ ∘ π) (Y₂ ∘ π) (Z ∘ π)
      (W ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) :=
  ⟨predTori'_comp_map hπ hle h.1, predCold_comp_map hπ hle h.2⟩

/-- Injective post-composition invariance of `predCtori'`. -/
theorem predCtori'_comp_inj {Ω α₁ α₁' α₂ α₂' γ₁ γ₁' γ₂ γ₂' αZ αZ' β β' αW αW' αV αV'
    αVb αVb' αF αF' : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₁'] [Fintype α₂]
    [Fintype α₂'] [Fintype γ₁] [Fintype γ₁'] [Fintype γ₂] [Fintype γ₂'] [Fintype αZ]
    [Fintype αZ'] [Fintype β] [Fintype β'] [Fintype αW] [Fintype αW'] [Fintype αV]
    [Fintype αV'] [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF'] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂}
    {Z : Ω → αZ} {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} (h : predCtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F)
    {fB : β → β'} {fX₁ : α₁ → α₁'} {fX₂ : α₂ → α₂'} {fY₁ : γ₁ → γ₁'}
    {fY₂ : γ₂ → γ₂'} {fZ : αZ → αZ'} {fW : αW → αW'} {fV : αV → αV'}
    {fVb : αVb → αVb'} {fF : αF → αF'} (hfB : Function.Injective fB)
    (hfX₁ : Function.Injective fX₁) (hfX₂ : Function.Injective fX₂)
    (hfY₁ : Function.Injective fY₁) (hfY₂ : Function.Injective fY₂)
    (hfZ : Function.Injective fZ) (hfW : Function.Injective fW)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predCtori' p (fB ∘ B) (fX₁ ∘ X₁) (fX₂ ∘ X₂) (fY₁ ∘ Y₁) (fY₂ ∘ Y₂) (fZ ∘ Z)
      (fun ω i ↦ fW (W ω i)) (fun ω i ↦ fV (V ω i)) (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) :=
  ⟨predTori'_comp_inj h.1 hfB hfX₁ hfX₂ hfY₁ hfY₂ hfZ,
   predCold_comp_inj h.2 hfB
     (hfX₁.prodMap (hfX₂.prodMap (hfY₁.prodMap (hfY₂.prodMap hfZ)))) hfW hfV hfVb hfF⟩

/-- Oriented doubled torus predicate $\mathrm{Otori}'(X^2, Y^2, Z, W^{k+1}, V^{k+1},
\bar{V}^{k+1}, F)$ (`Section 4.5`, lines 864–885): adds sign propagation within each torus,
opposite sign across `Z`, vertical edge pairing in `J₁`, and horizontal edge pairing in `J₂`. -/
def predOtori' {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW] [Fintype αV]
    [Fintype αVb] [Fintype αF] {k : ℕ} (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (k + 1) → αW) (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb)
    (F : Ω → αF) : Prop :=
  predCtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
  predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
  predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) V Vb F ∧
  predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
  predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
  (∀ j₁ j₂ : Fin k, !isVertGroupPair (j₁.1 % 4) (j₂.1 % 4) = true →
    predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
    predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) V Vb F ∧
    predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
    predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) V Vb F) ∧
  (∀ j₁ j₂ : Fin k, !isHorizGroupPair (j₁.1 % 4) (j₂.1 % 4) = true →
    predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
    predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
    predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
    predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F) ∧
  predSatLeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) V Vb F ∧
  predSatLeHalf p B ∅ {Fin.last k} (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) V Vb F

/-- Definitional unfolding of `predOtori'`. -/
lemma predOtori'_def {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW] [Fintype αV]
    [Fintype αVb] [Fintype αF] {k : ℕ} (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (k + 1) → αW) (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb)
    (F : Ω → αF) :
    predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F =
      (predCtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
      predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
      predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) V Vb F ∧
      predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
      predSatNeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
      (∀ j₁ j₂ : Fin k, !isVertGroupPair (j₁.1 % 4) (j₂.1 % 4) = true →
        predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
        predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) V Vb F ∧
        predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
        predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) V Vb F) ∧
      (∀ j₁ j₂ : Fin k, !isHorizGroupPair (j₁.1 % 4) (j₂.1 % 4) = true →
        predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
        predSatLeHalf p B ∅ (compl2 j₁ j₂) (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
        predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F ∧
        predSatLeHalf p B (compl2 j₁ j₂) ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) V Vb F) ∧
      predSatLeHalf p B {Fin.last k} ∅ (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) V Vb F ∧
      predSatLeHalf p B ∅ {Fin.last k} (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) V Vb F) := by
  unfold predOtori'; rfl

/-- Measure-preserving pullback invariance of `predOtori'`. -/
theorem predOtori'_comp_map {Ω Ω' α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype Ω'] [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ]
    [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β}
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (h : predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F) :
    predOtori' p' (B ∘ π) (X₁ ∘ π) (X₂ ∘ π) (Y₁ ∘ π) (Y₂ ∘ π) (Z ∘ π)
      (W ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) := by
  rw [predOtori'_def] at h ⊢
  rcases h with ⟨hC, h1, h2, h3, h4, hJ1, hJ2, hZ1, hZ0⟩
  exact ⟨predCtori'_comp_map hπ hle hC,
    predSatBase_comp_map hπ hle h1, predSatBase_comp_map hπ hle h2,
    predSatBase_comp_map hπ hle h3, predSatBase_comp_map hπ hle h4,
    fun j₁ j₂ hj ↦
      ⟨predSatBase_comp_map hπ hle (hJ1 j₁ j₂ hj).1,
       predSatBase_comp_map hπ hle (hJ1 j₁ j₂ hj).2.1,
       predSatBase_comp_map hπ hle (hJ1 j₁ j₂ hj).2.2.1,
       predSatBase_comp_map hπ hle (hJ1 j₁ j₂ hj).2.2.2⟩,
    fun j₁ j₂ hj ↦
      ⟨predSatBase_comp_map hπ hle (hJ2 j₁ j₂ hj).1,
       predSatBase_comp_map hπ hle (hJ2 j₁ j₂ hj).2.1,
       predSatBase_comp_map hπ hle (hJ2 j₁ j₂ hj).2.2.1,
       predSatBase_comp_map hπ hle (hJ2 j₁ j₂ hj).2.2.2⟩,
    predSatBase_comp_map hπ hle hZ1, predSatBase_comp_map hπ hle hZ0⟩

/-- Injective post-composition invariance of `predOtori'`. -/
theorem predOtori'_comp_inj {Ω α₁ α₁' α₂ α₂' γ₁ γ₁' γ₂ γ₂' αZ αZ' β β' αW αW' αV αV'
    αVb αVb' αF αF' : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₁'] [Fintype α₂]
    [Fintype α₂'] [Fintype γ₁] [Fintype γ₁'] [Fintype γ₂] [Fintype γ₂'] [Fintype αZ]
    [Fintype αZ'] [Fintype β] [Fintype β'] [Fintype αW] [Fintype αW'] [Fintype αV]
    [Fintype αV'] [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF'] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂}
    {Z : Ω → αZ} {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} (h : predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F)
    {fB : β → β'} {fX₁ : α₁ → α₁'} {fX₂ : α₂ → α₂'} {fY₁ : γ₁ → γ₁'}
    {fY₂ : γ₂ → γ₂'} {fZ : αZ → αZ'} {fW : αW → αW'} {fV : αV → αV'}
    {fVb : αVb → αVb'} {fF : αF → αF'} (hfB : Function.Injective fB)
    (hfX₁ : Function.Injective fX₁) (hfX₂ : Function.Injective fX₂)
    (hfY₁ : Function.Injective fY₁) (hfY₂ : Function.Injective fY₂)
    (hfZ : Function.Injective fZ) (hfW : Function.Injective fW)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predOtori' p (fB ∘ B) (fX₁ ∘ X₁) (fX₂ ∘ X₂) (fY₁ ∘ Y₁) (fY₂ ∘ Y₂) (fZ ∘ Z)
      (fun ω i ↦ fW (W ω i)) (fun ω i ↦ fV (V ω i)) (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) := by
  rw [predOtori'_def] at h ⊢
  rcases h with ⟨hC, h1, h2, h3, h4, hJ1, hJ2, hZ1, hZ0⟩
  have he1 := hfX₁.prodMap (hfX₂.prodMap (hfY₁.prodMap hfZ))
  have he2 := hfX₁.prodMap (hfX₂.prodMap (hfY₂.prodMap hfZ))
  have he3 := hfX₁.prodMap (hfY₁.prodMap (hfY₂.prodMap hfZ))
  have he4 := hfX₂.prodMap (hfY₁.prodMap (hfY₂.prodMap hfZ))
  have heZ := hfX₁.prodMap (hfX₂.prodMap (hfY₁.prodMap hfY₂))
  exact ⟨predCtori'_comp_inj hC hfB hfX₁ hfX₂ hfY₁ hfY₂ hfZ hfW hfV hfVb hfF,
    predSatBase_comp_inj h1 hfB he1 hfV hfVb hfF,
    predSatBase_comp_inj h2 hfB he2 hfV hfVb hfF,
    predSatBase_comp_inj h3 hfB he3 hfV hfVb hfF,
    predSatBase_comp_inj h4 hfB he4 hfV hfVb hfF,
    fun j₁ j₂ hj ↦
      ⟨predSatBase_comp_inj (hJ1 j₁ j₂ hj).1 hfB he1 hfV hfVb hfF,
       predSatBase_comp_inj (hJ1 j₁ j₂ hj).2.1 hfB he2 hfV hfVb hfF,
       predSatBase_comp_inj (hJ1 j₁ j₂ hj).2.2.1 hfB he1 hfV hfVb hfF,
       predSatBase_comp_inj (hJ1 j₁ j₂ hj).2.2.2 hfB he2 hfV hfVb hfF⟩,
    fun j₁ j₂ hj ↦
      ⟨predSatBase_comp_inj (hJ2 j₁ j₂ hj).1 hfB he3 hfV hfVb hfF,
       predSatBase_comp_inj (hJ2 j₁ j₂ hj).2.1 hfB he4 hfV hfVb hfF,
       predSatBase_comp_inj (hJ2 j₁ j₂ hj).2.2.1 hfB he3 hfV hfVb hfF,
       predSatBase_comp_inj (hJ2 j₁ j₂ hj).2.2.2 hfB he4 hfV hfVb hfF⟩,
    predSatBase_comp_inj hZ1 hfB heZ hfV hfVb hfF,
    predSatBase_comp_inj hZ0 hfB heZ hfV hfVb hfF⟩

private lemma satCount_pair_le_one {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    {p : PMF Ω} {T : Ω → γ} {E : Ω → αE} {wFun : γ → Fin k → Fin 2}
    {S Sbar : Finset (Fin k)} {e : αE} {t₁ t₂ : γ} (hne : t₁ ≠ t₂)
    (ht1 : p.map (fun ω ↦ (T ω, E ω)) (t₁, e) ≠ 0)
    (ht2 : p.map (fun ω ↦ (T ω, E ω)) (t₂, e) ≠ 0)
    (hs1 : satIndicator (wFun t₁) S Sbar = true)
    (hs2 : satIndicator (wFun t₂) S Sbar = true) :
    satCount p T E wFun S Sbar e ≤ 1 → False := by
  classical
  intro hle
  rw [satCount_eq_card_filter p T E wFun S Sbar e inferInstance] at hle
  let A := Finset.univ.filter fun x : γ ↦
    p.map (fun ω ↦ (T ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true
  have hsub : ({t₁, t₂} : Finset γ) ⊆ A := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1, hs1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht2, hs2⟩
  have h2 := (Finset.card_pair hne).symm.trans_le ((Finset.card_le_card hsub).trans hle)
  omega

private lemma satCount_pair_ne_one {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    {p : PMF Ω} {T : Ω → γ} {E : Ω → αE} {wFun : γ → Fin k → Fin 2}
    {S Sbar : Finset (Fin k)} {e : αE} {t₁ t₂ : γ} (hne : t₁ ≠ t₂)
    (hfib : ∀ x, p.map (fun ω ↦ (T ω, E ω)) (x, e) ≠ 0 ↔ x = t₁ ∨ x = t₂)
    (hs1 : satIndicator (wFun t₁) S Sbar = true)
    (hs2 : satIndicator (wFun t₂) S Sbar = false) :
    satCount p T E wFun S Sbar e ≠ 1 → False := by
  classical
  intro hne1
  apply hne1
  rw [satCount_eq_card_filter p T E wFun S Sbar e inferInstance, Finset.card_eq_one]
  refine ⟨t₁, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfib t₁).2 (Or.inl rfl), hs1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases (hfib x).1 hx.1 with rfl | rfl
    · rfl
    · rw [hs2] at hx; cases hx.2

private lemma pmf_map_pair_ne_zero_of_det {Ω α ε : Type*} {p : PMF Ω} {T : Ω → α}
    (E : Ω → ε) (f : α → ε) (hf : E = f ∘ T) (t : α) (ht : p.map T t ≠ 0) :
    p.map (fun ω ↦ (T ω, E ω)) (t, f t) ≠ 0 ∧ p.map E (f t) ≠ 0 := by
  obtain ⟨ω, hω, hωt⟩ := (PMF.mem_support_map_iff T p t).1 (((p.map T).mem_support_iff t).2 ht)
  have hEt : E ω = f t := by rw [hf, Function.comp_apply, hωt]
  refine ⟨((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2
      ⟨ω, hω, Prod.ext hωt hEt⟩),
    ((p.map E).mem_support_iff _).1 ((PMF.mem_support_map_iff E p _).2 ⟨ω, hω, hEt⟩)⟩

private lemma pmf_map_det_pair_gen {Ω α ε : Type*} {p : PMF Ω} {T : Ω → α}
    (E : Ω → ε) (f : α → ε) (hf : E = f ∘ T) [DecidableEq ε] (t : α) (e : ε) :
    p.map (fun ω ↦ (T ω, E ω)) (t, e) = if f t = e then p.map T t else 0 := by
  rw [PMF.map_apply, PMF.map_apply]
  by_cases hfe : f t = e
  · rw [ite_eq_left hfe]; refine tsum_congr fun ω ↦ ?_
    by_cases ht : t = T ω
    · have hE : e = E ω := by rw [← hfe, ht, hf]; rfl
      simp [ht, hE]
    · have hne : (t, e) ≠ (T ω, E ω) := fun h ↦ ht (Prod.mk.inj h).1
      simp [ht, hne]
  · rw [ite_eq_right hfe, tsum_eq_zero_iff]; intro ω
    have hne : (t, e) ≠ (T ω, E ω) := fun h ↦ by
      obtain ⟨ht, he⟩ := Prod.mk.inj h
      rw [hf, Function.comp_apply, ← ht] at he
      exact hfe he.symm
    simp [hne]

private lemma sign_eq_of_sat_ne_one {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    {p : PMF Ω} {T : Ω → γ} {wFun : γ → Fin (k + 1) → Fin 2}
    {signFun : γ → Fin 2} {lblFun : γ → Fin k}
    (hW_repr : ∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t))
    {E : Ω → αE} (f : γ → αE) (hf : E = f ∘ T)
    (hne_sat : ∀ e ∈ (p.map E).support, satCount p T E wFun {Fin.last k} ∅ e ≠ 1)
    {t₁ t₂ : γ} (ht1 : p.map T t₁ ≠ 0) (ht2 : p.map T t₂ ≠ 0)
    (htne : t₁ ≠ t₂) (heq : f t₁ = f t₂)
    (hfib : ∀ t, p.map T t ≠ 0 ∧ f t = f t₁ → t = t₁ ∨ t = t₂) :
    signFun t₁ = signFun t₂ := by
  classical
  obtain ⟨_, he_supp⟩ := pmf_map_pair_ne_zero_of_det E f hf t₁ ht1
  have hfib' : ∀ t, p.map (fun ω ↦ (T ω, E ω)) (t, f t₁) ≠ 0 ↔ t = t₁ ∨ t = t₂ := fun t ↦ by
    rw [pmf_map_det_pair_gen E f hf]
    constructor
    · intro hp
      split_ifs at hp with hft
      · exact hfib t ⟨hp, hft⟩
      · exact absurd rfl hp
    · rintro (rfl | rfl)
      · rw [ite_eq_left rfl]; exact ht1
      · rw [ite_eq_left heq.symm]; exact ht2
  have hs_char : ∀ t, p.map T t ≠ 0 →
      (satIndicator (wFun t) {Fin.last k} ∅ = true ↔ signFun t = 1) := fun t ht ↦ by
    rw [hW_repr t ((p.map T).mem_support_iff t |>.2 ht)]
    exact satIndicator_last_pos_iff (signFun t) (lblFun t)
  by_contra hs_ne
  rcases fin_two_cases_torus (signFun t₁) with h10 | h11 <;>
    rcases fin_two_cases_torus (signFun t₂) with h20 | h21
  · exact hs_ne (h10.trans h20.symm)
  · have ha : satIndicator (wFun t₁) {Fin.last k} ∅ = false :=
      Bool.eq_false_iff.2 fun h ↦ by rw [hs_char t₁ ht1] at h; rw [h10] at h; cases h
    have hb : satIndicator (wFun t₂) {Fin.last k} ∅ = true := (hs_char t₂ ht2).2 h21
    exact satCount_pair_ne_one htne.symm (fun t ↦ by rw [hfib' t]; tauto) hb ha
      (hne_sat (f t₁) ((p.map E).mem_support_iff _ |>.2 he_supp))
  · have ha : satIndicator (wFun t₁) {Fin.last k} ∅ = true := (hs_char t₁ ht1).2 h11
    have hb : satIndicator (wFun t₂) {Fin.last k} ∅ = false :=
      Bool.eq_false_iff.2 fun h ↦ by rw [hs_char t₂ ht2] at h; rw [h20] at h; cases h
    exact satCount_pair_ne_one htne hfib' ha hb
      (hne_sat (f t₁) ((p.map E).mem_support_iff _ |>.2 he_supp))
  · exact hs_ne (h11.trans h21.symm)

private lemma group_pair_of_sat_le_one {Ω γ αE : Type*} [Fintype γ] {k : ℕ}
    {p : PMF Ω} {T : Ω → γ} {wFun : γ → Fin (k + 1) → Fin 2}
    {signFun : γ → Fin 2} {lblFun : γ → Fin k}
    (hW_repr : ∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t))
    {E : Ω → αE} (f : γ → αE) (hf : E = f ∘ T) {isGood : ℕ → ℕ → Bool}
    (hSatPos : ∀ j₁ j₂ : Fin k, !isGood (j₁.1 % 4) (j₂.1 % 4) = true →
      ∀ e ∈ (p.map E).support, satCount p T E wFun ∅ (compl2 j₁ j₂) e ≤ 1)
    (hSatNeg : ∀ j₁ j₂ : Fin k, !isGood (j₁.1 % 4) (j₂.1 % 4) = true →
      ∀ e ∈ (p.map E).support, satCount p T E wFun (compl2 j₁ j₂) ∅ e ≤ 1)
    {t₁ t₂ : γ} (ht1 : p.map T t₁ ≠ 0) (ht2 : p.map T t₂ ≠ 0)
    (htne : t₁ ≠ t₂) (hfeq : f t₁ = f t₂) (hseq : signFun t₁ = signFun t₂) :
    isGood ((lblFun t₁).1 % 4) ((lblFun t₂).1 % 4) = true := by
  by_contra hbad
  have hnot : !isGood ((lblFun t₁).1 % 4) ((lblFun t₂).1 % 4) = true := by
    simp [Bool.eq_false_iff.2 hbad]
  obtain ⟨hp1, he1⟩ := pmf_map_pair_ne_zero_of_det E f hf t₁ ht1
  obtain ⟨hp2, _⟩ := pmf_map_pair_ne_zero_of_det E f hf t₂ ht2
  rw [← hfeq] at hp2
  rcases fin_two_cases_torus (signFun t₁) with hs0 | hs1'
  · have ha : satIndicator (wFun t₁) ∅ (compl2 (lblFun t₁) (lblFun t₂)) = true := by
      rw [hW_repr t₁ ((p.map T).mem_support_iff _ |>.2 ht1)]
      exact (satIndicator_compl2_pos_iff _ _ _ _).2 ⟨hs0, Or.inl rfl⟩
    have hb : satIndicator (wFun t₂) ∅ (compl2 (lblFun t₁) (lblFun t₂)) = true := by
      rw [hW_repr t₂ ((p.map T).mem_support_iff _ |>.2 ht2)]
      exact (satIndicator_compl2_pos_iff _ _ _ _).2 ⟨hseq.symm.trans hs0, Or.inr rfl⟩
    exact satCount_pair_le_one htne hp1 hp2 ha hb
      (hSatPos (lblFun t₁) (lblFun t₂) hnot (f t₁) ((p.map E).mem_support_iff _ |>.2 he1))
  · have ha : satIndicator (wFun t₁) (compl2 (lblFun t₁) (lblFun t₂)) ∅ = true := by
      rw [hW_repr t₁ ((p.map T).mem_support_iff _ |>.2 ht1)]
      exact (satIndicator_compl2_neg_iff _ _ _ _).2 ⟨hs1', Or.inl rfl⟩
    have hb : satIndicator (wFun t₂) (compl2 (lblFun t₁) (lblFun t₂)) ∅ = true := by
      rw [hW_repr t₂ ((p.map T).mem_support_iff _ |>.2 ht2)]
      exact (satIndicator_compl2_neg_iff _ _ _ _).2 ⟨hseq.symm.trans hs1', Or.inr rfl⟩
    exact satCount_pair_le_one htne hp1 hp2 ha hb
      (hSatNeg (lblFun t₁) (lblFun t₂) hnot (f t₁) ((p.map E).mem_support_iff _ |>.2 he1))

/-- Fixed-encoding soundness of `predOtori'` (`Lemma \label{lemma:statements}`, `Section 4.5`):
extracts sign constancy along torus steps, opposite signs across `Z`, and group pairings on
vertical and horizontal edges relative to a fixed `(φF, φW, φV, φVb, wFun)` witness. -/
theorem predOtori'_sound_with {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (h : predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F)
    {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iW : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hMI_WF : mutualInfoBits p W F = 0)
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support,
      (fun i ↦ φW i (W ω i)) = wFun (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) :
    let T := fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)
    ∃ (signFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin 2)
      (lblFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin k)
      (z₀ z₁ : αZ)
      (fwdX₂ bwdX₂ : α₁ → α₂) (fwdX₁ bwdX₁ : α₂ → α₁)
      (fwdY₂ bwdY₂ : γ₁ → γ₂) (fwdY₁ bwdY₁ : γ₂ → γ₁),
      z₀ ≠ z₁ ∧ (∀ z, p.map Z z ≠ 0 ↔ z = z₀ ∨ z = z₁) ∧
      supportCardRV p X₁ = supportCardRV p X₂ ∧ 2 ≤ supportCardRV p X₁ ∧
      supportCardRV p Y₁ = supportCardRV p Y₂ ∧ 2 ≤ supportCardRV p Y₁ ∧
      (∀ x₁, p.map X₁ x₁ ≠ 0 →
        p.map X₂ (fwdX₂ x₁) ≠ 0 ∧ p.map X₂ (bwdX₂ x₁) ≠ 0 ∧ fwdX₂ x₁ ≠ bwdX₂ x₁ ∧
        bwdX₁ (fwdX₂ x₁) = x₁ ∧ fwdX₁ (bwdX₂ x₁) = x₁) ∧
      (∀ x₂, p.map X₂ x₂ ≠ 0 →
        p.map X₁ (bwdX₁ x₂) ≠ 0 ∧ p.map X₁ (fwdX₁ x₂) ≠ 0 ∧ fwdX₁ x₂ ≠ bwdX₁ x₂ ∧
        fwdX₂ (bwdX₁ x₂) = x₂ ∧ bwdX₂ (fwdX₁ x₂) = x₂) ∧
      (∀ y₁, p.map Y₁ y₁ ≠ 0 →
        p.map Y₂ (fwdY₂ y₁) ≠ 0 ∧ p.map Y₂ (bwdY₂ y₁) ≠ 0 ∧ fwdY₂ y₁ ≠ bwdY₂ y₁ ∧
        bwdY₁ (fwdY₂ y₁) = y₁ ∧ fwdY₁ (bwdY₂ y₁) = y₁) ∧
      (∀ y₂, p.map Y₂ y₂ ≠ 0 →
        p.map Y₁ (bwdY₁ y₂) ≠ 0 ∧ p.map Y₁ (fwdY₁ y₂) ≠ 0 ∧ fwdY₁ y₂ ≠ bwdY₁ y₂ ∧
        fwdY₂ (bwdY₁ y₂) = y₂ ∧ bwdY₂ (fwdY₁ y₂) = y₂) ∧
      (∀ x₁ x₂ y₁ y₂ z,
        p.map T (x₁, x₂, y₁, y₂, z) ≠ 0 ↔
          p.map X₁ x₁ ≠ 0 ∧ (x₂ = fwdX₂ x₁ ∨ x₂ = bwdX₂ x₁) ∧
          p.map Y₁ y₁ ≠ 0 ∧ (y₂ = fwdY₂ y₁ ∨ y₂ = bwdY₂ y₁) ∧
          p.map Z z ≠ 0) ∧
      (∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t)) ∧
      (∀ x₁ x₂ y₁ y₂ z, p.map T (x₁, x₂, y₁, y₂, z) ≠ 0 →
        (signFun (x₁, x₂, y₁, fwdY₂ y₁, z) = signFun (x₁, x₂, y₁, bwdY₂ y₁, z) ∧
         signFun (x₁, x₂, fwdY₁ y₂, y₂, z) = signFun (x₁, x₂, bwdY₁ y₂, y₂, z) ∧
         signFun (x₁, fwdX₂ x₁, y₁, y₂, z) = signFun (x₁, bwdX₂ x₁, y₁, y₂, z) ∧
         signFun (fwdX₁ x₂, x₂, y₁, y₂, z) = signFun (bwdX₁ x₂, x₂, y₁, y₂, z) ∧
         signFun (x₁, x₂, y₁, y₂, z₀) ≠ signFun (x₁, x₂, y₁, y₂, z₁) ∧
         isVertGroupPair ((lblFun (x₁, x₂, y₁, fwdY₂ y₁, z)).1 % 4)
           ((lblFun (x₁, x₂, y₁, bwdY₂ y₁, z)).1 % 4) = true ∧
         isVertGroupPair ((lblFun (x₁, x₂, fwdY₁ y₂, y₂, z)).1 % 4)
           ((lblFun (x₁, x₂, bwdY₁ y₂, y₂, z)).1 % 4) = true ∧
         isHorizGroupPair ((lblFun (x₁, fwdX₂ x₁, y₁, y₂, z)).1 % 4)
           ((lblFun (x₁, bwdX₂ x₁, y₁, y₂, z)).1 % 4) = true ∧
         isHorizGroupPair ((lblFun (fwdX₁ x₂, x₂, y₁, y₂, z)).1 % 4)
           ((lblFun (bwdX₁ x₂, x₂, y₁, y₂, z)).1 % 4) = true)) := by
  classical
  rw [predOtori'_def] at h
  rcases h with ⟨hCt, hs1, hs2, hs3, hs4, hJ1, hJ2, hZ1, hZ0⟩
  rw [predCtori'_def] at hCt
  rcases hCt with ⟨hTori, hCold⟩
  obtain ⟨_, _, _, _, _, _, hcXeq, hXge2, hcYeq, hYge2, ⟨z₀, z₁, hzne, hzsupp, _, _⟩,
      hTprod, ⟨fwdX₂, bwdX₂, fwdX₁, bwdX₁, hX1p, hX2p, hXsupp, _⟩,
      ⟨fwdY₂, bwdY₂, fwdY₁, bwdY₁, hY1p, hY2p, hYsupp, _⟩,
      hS1, hS2, hS3, hS4, hSZ, _, _, _⟩ := predTori'_sound hBc hTori
  let T := fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)
  have hTsupp_iff : ∀ x₁ x₂ y₁ y₂ z,
      p.map T (x₁, x₂, y₁, y₂, z) ≠ 0 ↔
        p.map X₁ x₁ ≠ 0 ∧ (x₂ = fwdX₂ x₁ ∨ x₂ = bwdX₂ x₁) ∧
        p.map Y₁ y₁ ≠ 0 ∧ (y₂ = fwdY₂ y₁ ∨ y₂ = bwdY₂ y₁) ∧
        p.map Z z ≠ 0 := fun x₁ x₂ y₁ y₂ z ↦ by
    rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hXsupp, hYsupp]
    tauto
  have hXsupp_sym : ∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 ↔
      p.map X₂ x₂ ≠ 0 ∧ (x₁ = fwdX₁ x₂ ∨ x₁ = bwdX₁ x₂) := fun x₁ x₂ ↦ by
    rw [hXsupp]; constructor
    · rintro ⟨hx1, rfl | rfl⟩
      · exact ⟨(hX1p x₁ hx1).1, Or.inr (hX1p x₁ hx1).2.2.2.1.symm⟩
      · exact ⟨(hX1p x₁ hx1).2.1, Or.inl (hX1p x₁ hx1).2.2.2.2.symm⟩
    · rintro ⟨hx2, rfl | rfl⟩
      · exact ⟨(hX2p x₂ hx2).2.1, Or.inr (hX2p x₂ hx2).2.2.2.2.symm⟩
      · exact ⟨(hX2p x₂ hx2).1, Or.inl (hX2p x₂ hx2).2.2.2.1.symm⟩
  have hYsupp_sym : ∀ y₁ y₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) ≠ 0 ↔
      p.map Y₂ y₂ ≠ 0 ∧ (y₁ = fwdY₁ y₂ ∨ y₁ = bwdY₁ y₂) := fun y₁ y₂ ↦ by
    rw [hYsupp]; constructor
    · rintro ⟨hy1, rfl | rfl⟩
      · exact ⟨(hY1p y₁ hy1).1, Or.inr (hY1p y₁ hy1).2.2.2.1.symm⟩
      · exact ⟨(hY1p y₁ hy1).2.1, Or.inl (hY1p y₁ hy1).2.2.2.2.symm⟩
    · rintro ⟨hy2, rfl | rfl⟩
      · exact ⟨(hY2p y₂ hy2).2.1, Or.inr (hY2p y₂ hy2).2.2.2.2.symm⟩
      · exact ⟨(hY2p y₂ hy2).1, Or.inl (hY2p y₂ hy2).2.2.2.1.symm⟩
  have hCold' := hCold
  rw [predCold_def] at hCold'
  have hCol := (predCol'_iff_predCol hBc).1 hCold'.1
  rw [predCol_def] at hCol
  have hValid : ∀ ω ∈ p.support, IsValidLabelBitVec fun i ↦ φW i (W ω i) := fun ω hω ↦ by
    by_contra hnv
    have h0 := hCol.2 _ hnv
    rw [cor_sat iF iW iV iVb hF_law hMI_WF hrel _] at h0
    have hnz : p.map (fun ω' i ↦ φW i (W ω' i)) (fun i ↦ φW i (W ω i)) ≠ 0 :=
      ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩)
    have hpos := ENNReal.toReal_pos hnz ((p.map _).apply_ne_top _)
    linarith
  have hW_valid : ∀ t ∈ (p.map T).support, IsValidLabelBitVec (wFun t) := fun t ht ↦ by
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff T p t).1 ht
    rw [← hW_fun ω hω]; exact hValid ω hω
  let signFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin 2 := fun t ↦ wFun t (Fin.last k)
  let lblFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin k := fun t ↦
    if h : ∃ p : Fin 2 × Fin k, wFun t = labelBitVec p.1 p.2 then (Classical.choose h).2
    else if hk : 0 < k then ⟨0, hk⟩ else Classical.choice (by
      exfalso
      obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
      have ht0 := ((p.map T).mem_support_iff _).1
        ((PMF.mem_support_map_iff T p _).2 ⟨ω₀, hω₀, rfl⟩)
      obtain ⟨p0, _, _⟩ := exists_labelBitVec_of_isValidLabelBitVec (hW_valid _ ht0)
      exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) p0.2.isLt) hk)
  have hW_repr : ∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t) :=
    fun t ht ↦ by
      obtain ⟨⟨s, l⟩, hsl, _⟩ := exists_labelBitVec_of_isValidLabelBitVec (hW_valid t ht)
      have hex : ∃ p : Fin 2 × Fin k, wFun t = labelBitVec p.1 p.2 := ⟨(s, l), hsl⟩
      have hch := Classical.choose_spec hex
      have hs : signFun t = (Classical.choose hex).1 := by
        calc signFun t = wFun t (Fin.last k) := rfl
          _ = labelBitVec (Classical.choose hex).1 (Classical.choose hex).2 (Fin.last k) :=
            congrFun hch (Fin.last k)
          _ = (Classical.choose hex).1 := labelBitVec_last _ _
      have hl : lblFun t = (Classical.choose hex).2 := by
        dsimp only [lblFun]; rw [dite_eq_left hex]
      rw [hs, hl]; exact hch
  have hne1 := lemma_cold1_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hS1 hs1
  have hne2 := lemma_cold1_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hS2 hs2
  have hne3 := lemma_cold1_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hS3 hs3
  have hne4 := lemma_cold1_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hS4 hs4
  have hleZ1 := lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSZ hZ1
  have hleZ0 := lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSZ hZ0
  refine ⟨signFun, lblFun, z₀, z₁, fwdX₂, bwdX₂, fwdX₁, bwdX₁, fwdY₂, bwdY₂, fwdY₁, bwdY₁,
    hzne, hzsupp, hcXeq, hXge2, hcYeq, hYge2, hX1p, hX2p, hY1p, hY2p, hTsupp_iff, hW_repr, ?_⟩
  intro x₁ x₂ y₁ y₂ z hTnz
  obtain ⟨hx1, hx2, hy1, hy2, hz⟩ := (hTsupp_iff x₁ x₂ y₁ y₂ z).1 hTnz
  have hx2nz : p.map X₂ x₂ ≠ 0 := by
    rcases hx2 with rfl | rfl
    · exact (hX1p x₁ hx1).1
    · exact (hX1p x₁ hx1).2.1
  have hy2nz : p.map Y₂ y₂ ≠ 0 := by
    rcases hy2 with rfl | rfl
    · exact (hY1p y₁ hy1).1
    · exact (hY1p y₁ hy1).2.1
  -- Vertical edge `y₁` fixed (`fwdY₂ y₁` vs `bwdY₂ y₁`)
  let tY1f := (x₁, x₂, y₁, fwdY₂ y₁, z)
  let tY1b := (x₁, x₂, y₁, bwdY₂ y₁, z)
  have htY1f : p.map T tY1f ≠ 0 := (hTsupp_iff _ _ _ _ _).2 ⟨hx1, hx2, hy1, Or.inl rfl, hz⟩
  have htY1b : p.map T tY1b ≠ 0 := (hTsupp_iff _ _ _ _ _).2 ⟨hx1, hx2, hy1, Or.inr rfl, hz⟩
  have htY1_ne : tY1f ≠ tY1b := fun h ↦
    (hY1p y₁ hy1).2.2.1 (congrArg (fun t ↦ t.2.2.2.1) h)
  have hs_Y1 : signFun tY1f = signFun tY1b :=
    sign_eq_of_sat_ne_one hW_repr (fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.2)) rfl hne1
      htY1f htY1b htY1_ne rfl <| by
      rintro ⟨a₁, a₂, b₁, b₂, c⟩ ⟨hT, hf⟩
      obtain ⟨rfl, hf2⟩ := Prod.mk.inj hf
      obtain ⟨rfl, hf3⟩ := Prod.mk.inj hf2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf3
      rcases ((hTsupp_iff _ _ _ _ _).1 hT).2.2.2.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  -- Vertical edge `y₂` fixed (`fwdY₁ y₂` vs `bwdY₁ y₂`)
  let tY2f := (x₁, x₂, fwdY₁ y₂, y₂, z)
  let tY2b := (x₁, x₂, bwdY₁ y₂, y₂, z)
  have htY2f : p.map T tY2f ≠ 0 := by
    rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hXsupp, hYsupp_sym]
    exact ⟨⟨⟨hx1, hx2⟩, hy2nz, Or.inl rfl⟩, hz⟩
  have htY2b : p.map T tY2b ≠ 0 := by
    rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hXsupp, hYsupp_sym]
    exact ⟨⟨⟨hx1, hx2⟩, hy2nz, Or.inr rfl⟩, hz⟩
  have htY2_ne : tY2f ≠ tY2b := fun h ↦
    (hY2p y₂ hy2nz).2.2.1 (congrArg (fun t ↦ t.2.2.1) h)
  have hs_Y2 : signFun tY2f = signFun tY2b :=
    sign_eq_of_sat_ne_one hW_repr (fun t ↦ (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2)) rfl hne2
      htY2f htY2b htY2_ne rfl <| by
      rintro ⟨a₁, a₂, b₁, b₂, c⟩ ⟨hT, hf⟩
      obtain ⟨rfl, hf2⟩ := Prod.mk.inj hf
      obtain ⟨rfl, hf3⟩ := Prod.mk.inj hf2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf3
      rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hYsupp_sym] at hT
      rcases hT.1.2.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  -- Horizontal edge `x₁` fixed (`fwdX₂ x₁` vs `bwdX₂ x₁`)
  let tX1f := (x₁, fwdX₂ x₁, y₁, y₂, z)
  let tX1b := (x₁, bwdX₂ x₁, y₁, y₂, z)
  have htX1f : p.map T tX1f ≠ 0 := (hTsupp_iff _ _ _ _ _).2 ⟨hx1, Or.inl rfl, hy1, hy2, hz⟩
  have htX1b : p.map T tX1b ≠ 0 := (hTsupp_iff _ _ _ _ _).2 ⟨hx1, Or.inr rfl, hy1, hy2, hz⟩
  have htX1_ne : tX1f ≠ tX1b := fun h ↦
    (hX1p x₁ hx1).2.2.1 (congrArg (fun t ↦ t.2.1) h)
  have hs_X1 : signFun tX1f = signFun tX1b :=
    sign_eq_of_sat_ne_one hW_repr (fun t ↦ (t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) rfl hne3
      htX1f htX1b htX1_ne rfl <| by
      rintro ⟨a₁, a₂, b₁, b₂, c⟩ ⟨hT, hf⟩
      obtain ⟨rfl, hf2⟩ := Prod.mk.inj hf
      obtain ⟨rfl, hf3⟩ := Prod.mk.inj hf2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf3
      rcases ((hTsupp_iff _ _ _ _ _).1 hT).2.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  -- Horizontal edge `x₂` fixed (`fwdX₁ x₂` vs `bwdX₁ x₂`)
  let tX2f := (fwdX₁ x₂, x₂, y₁, y₂, z)
  let tX2b := (bwdX₁ x₂, x₂, y₁, y₂, z)
  have htX2f : p.map T tX2f ≠ 0 := by
    rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hXsupp_sym, hYsupp]
    exact ⟨⟨⟨hx2nz, Or.inl rfl⟩, hy1, hy2⟩, hz⟩
  have htX2b : p.map T tX2b ≠ 0 := by
    rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hXsupp_sym, hYsupp]
    exact ⟨⟨⟨hx2nz, Or.inr rfl⟩, hy1, hy2⟩, hz⟩
  have htX2_ne : tX2f ≠ tX2b := fun h ↦
    (hX2p x₂ hx2nz).2.2.1 (congrArg Prod.fst h)
  have hs_X2 : signFun tX2f = signFun tX2b :=
    sign_eq_of_sat_ne_one hW_repr (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) rfl hne4
      htX2f htX2b htX2_ne rfl <| by
      rintro ⟨a₁, a₂, b₁, b₂, c⟩ ⟨hT, hf⟩
      obtain ⟨rfl, hf2⟩ := Prod.mk.inj hf
      obtain ⟨rfl, hf3⟩ := Prod.mk.inj hf2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf3
      rw [hTprod, mul_ne_zero_iff, mul_ne_zero_iff, hXsupp_sym] at hT
      rcases hT.1.1.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  -- Opposite signs across Z (`z₀` vs `z₁`)
  let tZ0 := (x₁, x₂, y₁, y₂, z₀)
  let tZ1 := (x₁, x₂, y₁, y₂, z₁)
  have htZ0 : p.map T tZ0 ≠ 0 :=
    (hTsupp_iff _ _ _ _ _).2 ⟨hx1, hx2, hy1, hy2, (hzsupp z₀).2 (Or.inl rfl)⟩
  have htZ1 : p.map T tZ1 ≠ 0 :=
    (hTsupp_iff _ _ _ _ _).2 ⟨hx1, hx2, hy1, hy2, (hzsupp z₁).2 (Or.inr rfl)⟩
  have htZ_ne : tZ0 ≠ tZ1 := fun h ↦ hzne (congrArg (fun t ↦ t.2.2.2.2) h)
  have hs_Z : signFun tZ0 ≠ signFun tZ1 := by
    intro heq
    obtain ⟨hp0, he_s0⟩ := pmf_map_pair_ne_zero_of_det
      (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) (fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) rfl tZ0 htZ0
    obtain ⟨hp1, _⟩ := pmf_map_pair_ne_zero_of_det
      (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) (fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) rfl tZ1 htZ1
    change p.map (fun ω ↦ (T ω, (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω))) (tZ1, (x₁, x₂, y₁, y₂)) ≠ 0 at hp1
    rcases fin_two_cases_torus (signFun tZ0) with hs0 | hs1'
    · have ha : satIndicator (wFun tZ0) ∅ {Fin.last k} = true := by
        rw [hW_repr tZ0 ((p.map T).mem_support_iff _ |>.2 htZ0)]
        exact (satIndicator_last_neg_iff (signFun tZ0) (lblFun tZ0)).2 hs0
      have hb : satIndicator (wFun tZ1) ∅ {Fin.last k} = true := by
        rw [hW_repr tZ1 ((p.map T).mem_support_iff _ |>.2 htZ1)]
        exact (satIndicator_last_neg_iff (signFun tZ1) (lblFun tZ1)).2 (heq.symm.trans hs0)
      exact satCount_pair_le_one htZ_ne hp0 hp1 ha hb
        (hleZ0 (x₁, x₂, y₁, y₂) ((p.map _).mem_support_iff _ |>.2 he_s0))
    · have ha : satIndicator (wFun tZ0) {Fin.last k} ∅ = true := by
        rw [hW_repr tZ0 ((p.map T).mem_support_iff _ |>.2 htZ0)]
        exact (satIndicator_last_pos_iff (signFun tZ0) (lblFun tZ0)).2 hs1'
      have hb : satIndicator (wFun tZ1) {Fin.last k} ∅ = true := by
        rw [hW_repr tZ1 ((p.map T).mem_support_iff _ |>.2 htZ1)]
        exact (satIndicator_last_pos_iff (signFun tZ1) (lblFun tZ1)).2 (heq.symm.trans hs1')
      exact satCount_pair_le_one htZ_ne hp0 hp1 ha hb
        (hleZ1 (x₁, x₂, y₁, y₂) ((p.map _).mem_support_iff _ |>.2 he_s0))
  have hv1 := group_pair_of_sat_le_one hW_repr (fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.2)) rfl
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS1 (hJ1 j₁ j₂ hj).1)
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS1 (hJ1 j₁ j₂ hj).2.2.1) htY1f htY1b htY1_ne rfl hs_Y1
  have hv2 := group_pair_of_sat_le_one hW_repr (fun t ↦ (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2)) rfl
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS2 (hJ1 j₁ j₂ hj).2.1)
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS2 (hJ1 j₁ j₂ hj).2.2.2) htY2f htY2b htY2_ne rfl hs_Y2
  have hh1 := group_pair_of_sat_le_one hW_repr (fun t ↦ (t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) rfl
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS3 (hJ2 j₁ j₂ hj).1)
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS3 (hJ2 j₁ j₂ hj).2.2.1) htX1f htX1b htX1_ne rfl hs_X1
  have hh2 := group_pair_of_sat_le_one hW_repr (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) rfl
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS4 (hJ2 j₁ j₂ hj).2.1)
    (fun j₁ j₂ hj ↦ lemma_cold2_only_if_with hBc hCold iF iV iVb hF_law hrel wFun hW_fun
      hS4 (hJ2 j₁ j₂ hj).2.2.2) htX2f htX2b htX2_ne rfl hs_X2
  exact ⟨hs_Y1, hs_Y2, hs_X1, hs_X2, hs_Z, hv1, hv2, hh1, hh2⟩

/-- Existential soundness of `predOtori'` (`Lemma \label{lemma:statements}`, `Section 4.5`). -/
theorem predOtori'_sound {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (h : predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F) :
    let T := fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)
    ∃ (wFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin (k + 1) → Fin 2)
      (signFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin 2)
      (lblFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin k)
      (z₀ z₁ : αZ)
      (fwdX₂ bwdX₂ : α₁ → α₂) (fwdX₁ bwdX₁ : α₂ → α₁)
      (fwdY₂ bwdY₂ : γ₁ → γ₂) (fwdY₁ bwdY₁ : γ₂ → γ₁),
      z₀ ≠ z₁ ∧ (∀ z, p.map Z z ≠ 0 ↔ z = z₀ ∨ z = z₁) ∧
      (∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t)) ∧
      (∀ x₁ x₂ y₁ y₂ z, p.map T (x₁, x₂, y₁, y₂, z) ≠ 0 →
        (signFun (x₁, x₂, y₁, fwdY₂ y₁, z) = signFun (x₁, x₂, y₁, bwdY₂ y₁, z) ∧
         signFun (x₁, x₂, fwdY₁ y₂, y₂, z) = signFun (x₁, x₂, bwdY₁ y₂, y₂, z) ∧
         signFun (x₁, fwdX₂ x₁, y₁, y₂, z) = signFun (x₁, bwdX₂ x₁, y₁, y₂, z) ∧
         signFun (fwdX₁ x₂, x₂, y₁, y₂, z) = signFun (bwdX₁ x₂, x₂, y₁, y₂, z) ∧
         signFun (x₁, x₂, y₁, y₂, z₀) ≠ signFun (x₁, x₂, y₁, y₂, z₁) ∧
         isVertGroupPair ((lblFun (x₁, x₂, y₁, fwdY₂ y₁, z)).1 % 4)
           ((lblFun (x₁, x₂, y₁, bwdY₂ y₁, z)).1 % 4) = true ∧
         isVertGroupPair ((lblFun (x₁, x₂, fwdY₁ y₂, y₂, z)).1 % 4)
           ((lblFun (x₁, x₂, bwdY₁ y₂, y₂, z)).1 % 4) = true ∧
         isHorizGroupPair ((lblFun (x₁, fwdX₂ x₁, y₁, y₂, z)).1 % 4)
           ((lblFun (x₁, bwdX₂ x₁, y₁, y₂, z)).1 % 4) = true ∧
         isHorizGroupPair ((lblFun (fwdX₁ x₂, x₂, y₁, y₂, z)).1 % 4)
           ((lblFun (bwdX₁ x₂, x₂, y₁, y₂, z)).1 % 4) = true)) := by
  classical
  have hCt := h
  rw [predOtori'_def] at hCt
  have hCold := hCt.1
  rw [predCtori'_def] at hCold
  have hCold' := hCold.2
  rw [predCold_def] at hCold'
  obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, hMI_WF, hrel, _⟩ :=
    predCol'_sound hBc hCold'.1
  obtain ⟨gW, hgW⟩ := (condEntropyBits_eq_zero_iff_exists_fun p W _).1 hCold'.2.1
  let wFun : (α₁ × α₂ × γ₁ × γ₂ × αZ) → Fin (k + 1) → Fin 2 := fun x i ↦ φW i (gW x i)
  have hW_fun : ∀ ω ∈ p.support,
      (fun i ↦ φW i (W ω i)) = wFun (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω) := fun ω hω ↦ by
    funext i; exact congrArg (φW i) (congrFun (hgW ω hω) i)
  obtain ⟨signFun, lblFun, z₀, z₁, fwdX₂, bwdX₂, fwdX₁, bwdX₁, fwdY₂, bwdY₂, fwdY₁, bwdY₁,
    hzne, hzsupp, _, _, _, _, _, _, _, _, _, hw, hprops⟩ :=
    predOtori'_sound_with hBc h iF iW iV iVb hF_law hMI_WF hrel wFun hW_fun
  exact ⟨wFun, signFun, lblFun, z₀, z₁, fwdX₂, bwdX₂, fwdX₁, bwdX₁, fwdY₂, bwdY₂, fwdY₁,
    bwdY₁, hzne, hzsupp, hw, hprops⟩

end CtoriAndOtori

end Papers.arxiv_2408_02550
