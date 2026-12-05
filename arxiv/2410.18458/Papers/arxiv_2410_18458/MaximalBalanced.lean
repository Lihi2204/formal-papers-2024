module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18458.BalancedCodes

import PaperLib.Combinatorics.Words.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Almost Balanced Non-Overlapping Codes: Structural Foundations

Formalizes the Levy–Yaakobi polarity-balanced upper bound, reversal duality, and block-list
structural API supporting the characterization of maximal `ε`-balanced non-overlapping codes
extracted from `FimmelPartition` in Section 2.2 and Section 3 of Lidija Stanovnik, Miha Moškon,
and Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with
restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms; the main equivalence
theorem for Proposition 10 is proved in `MaximalBalancedCharacterization.lean`.

## Main declarations

- `Papers.arxiv_2410_18458.card_le_polarityBalanced_half_upperBound`,
  `Papers.arxiv_2410_18458.card_le_polarityBalanced_real_upperBound`:
  Levy–Yaakobi upper bound `|C| ≤ binom(n, n / 2) * (q / 2)^n / n` for `q`-ary polarity-balanced
  non-overlapping codes when `|Σ_P| = |Σ_N|`.
- `Papers.arxiv_2410_18458.epsBalancedNonOverlappingCodes`,
  `Papers.arxiv_2410_18458.IsCodePrefix`, `Papers.arxiv_2410_18458.IsCodeSuffix`:
  ambient finite set of `ε`-balanced non-overlapping codes of block length `n` and prefix/suffix
  occurrence predicates.
- `Papers.arxiv_2410_18458.FimmelPartition.MaximalLeftCond`,
  `Papers.arxiv_2410_18458.FimmelPartition.MaximalRightCond`:
  left-prefix and right-suffix avoidance conditions characterizing maximality of
  `P.epsBalancedCode posSet ε`.
- `Papers.arxiv_2410_18458.FimmelPartition.symm`,
  `Papers.arxiv_2410_18458.FimmelPartition.IsLeftBlock`,
  `Papers.arxiv_2410_18458.FimmelPartition.IsRightBlock`,
  `Papers.arxiv_2410_18458.FimmelPartition.left_not_proper_suffix_allWords`,
  `Papers.arxiv_2410_18458.FimmelPartition.right_not_proper_prefix_allWords`,
  `Papers.arxiv_2410_18458.FimmelPartition.isProperBifix_flatten_isLeftBlock`:
  reversal duality and block-flattening bifix structural API.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:preliminaries}` L125 and
`\label{section:balanced}` L357–L398):
- Section 2.2 L125 (`\cite{Levy:2018}`) — `card_le_polarityBalanced_half_upperBound`,
  `card_le_polarityBalanced_real_upperBound`.
- `\label{proposition:maximal_epsilon_balanced}` (Proposition 10, L360–L398) — ambient definitions
  and conditions (`epsBalancedNonOverlappingCodes`, `IsCodePrefix`, `IsCodeSuffix`,
  `FimmelPartition.MaximalLeftCond`, `FimmelPartition.MaximalRightCond`) and block-structure
  prerequisites for `MaximalBalancedCharacterization.lean`.

## Formalization Notes

None for the formalized statements; the printed real divisions `n / 2` and `p / 2` in
`\label{proposition:maximal_epsilon_balanced}` are expressed as exact divisibility relations
`2 * i₀ = n ∧ 2 * j₀ = p` (avoiding truncating integer division when `n` or `p` is odd).
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Levy–Yaakobi polarity-balanced upper bound -/

section PolarityBalancedUpperBound

private lemma card_wordsOfLength_posCount' {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) :
    ∀ d m : ℕ,
      ((List.wordsOfLength α d).filter fun w ↦ posCount posSet w = m).card =
        d.choose m * posSet.card ^ m * negSet.card ^ (d - m)
  | 0, 0 => by
    have h0 : List.wordsOfLength α 0 = {[]} := by
      ext w; simp [List.mem_wordsOfLength]
    rw [h0, Finset.filter_singleton]
    simp
  | 0, m + 1 => by
    have h0 : List.wordsOfLength α 0 = {[]} := by
      ext w; simp [List.mem_wordsOfLength]
    rw [h0, Finset.filter_singleton]
    simp
  | d + 1, m => by
    have hbij : List.wordsOfLength α (d + 1) =
        ((posSet ∪ negSet) ×ˢ List.wordsOfLength α d).image fun p ↦ p.1 :: p.2 := by
      ext w
      simp only [List.mem_wordsOfLength, Finset.mem_image, Finset.mem_product, hunion,
        Finset.mem_univ, true_and, Prod.exists]
      constructor
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons a xs => exact ⟨a, xs, by simpa using hlen, rfl⟩
      · rintro ⟨a, xs, rfl, rfl⟩; simp
    have hinj : Set.InjOn (fun p : α × List α ↦ p.1 :: p.2)
        ↑((posSet ∪ negSet) ×ˢ List.wordsOfLength α d) := by
      rintro ⟨a₁, l₁⟩ _ ⟨a₂, l₂⟩ _ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    rw [hbij, Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    rw [Finset.union_product, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (Finset.disjoint_product.mpr (Or.inl hdisj)))]
    have hpos_part : ((posSet ×ˢ List.wordsOfLength α d).filter
        fun p ↦ posCount posSet (p.1 :: p.2) = m).card =
        if m = 0 then 0
        else posSet.card * (d.choose (m - 1) * posSet.card ^ (m - 1) *
          negSet.card ^ (d - (m - 1))) := by
      have hfilt : (posSet ×ˢ List.wordsOfLength α d).filter
          (fun p ↦ posCount posSet (p.1 :: p.2) = m) =
          posSet ×ˢ ((List.wordsOfLength α d).filter fun xs ↦ posCount posSet xs + 1 = m) := by
        ext ⟨a, xs⟩
        simp only [Finset.mem_filter, Finset.mem_product, posCount_cons]
        constructor
        · rintro ⟨⟨ha, hxs⟩, hm⟩
          simp only [ha, ↓reduceIte] at hm
          exact ⟨ha, hxs, hm⟩
        · rintro ⟨ha, hxs, hm⟩
          exact ⟨⟨ha, hxs⟩, by simp [ha, hm]⟩
      rw [hfilt, Finset.card_product]
      rcases m with _ | m'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
        rw [card_wordsOfLength_posCount' hdisj hunion d m']
    have hneg_part : ((negSet ×ˢ List.wordsOfLength α d).filter
        fun p ↦ posCount posSet (p.1 :: p.2) = m).card =
        negSet.card * (d.choose m * posSet.card ^ m * negSet.card ^ (d - m)) := by
      have hfilt : (negSet ×ˢ List.wordsOfLength α d).filter
          (fun p ↦ posCount posSet (p.1 :: p.2) = m) =
          negSet ×ˢ ((List.wordsOfLength α d).filter fun xs ↦ posCount posSet xs = m) := by
        ext ⟨a, xs⟩
        simp only [Finset.mem_filter, Finset.mem_product, posCount_cons]
        constructor
        · rintro ⟨⟨ha, hxs⟩, hm⟩
          have hnot : a ∉ posSet := Finset.disjoint_right.mp hdisj ha
          simp only [hnot, ↓reduceIte, add_zero] at hm
          exact ⟨ha, hxs, hm⟩
        · rintro ⟨ha, hxs, hm⟩
          have hnot : a ∉ posSet := Finset.disjoint_right.mp hdisj ha
          exact ⟨⟨ha, hxs⟩, by simp [hnot, hm]⟩
      rw [hfilt, Finset.card_product, card_wordsOfLength_posCount' hdisj hunion d m]
    rw [hpos_part, hneg_part]
    rcases m with _ | m'
    · simp only [↓reduceIte, zero_add, Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero,
        pow_succ]
      ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
      rcases le_or_gt (m' + 1) d with hle | hgt
      · have hsub1 : d - m' = d - (m' + 1) + 1 := by omega
        have hsub2 : d + 1 - (m' + 1) = d - m' := by omega
        rw [hsub2, hsub1, pow_succ, pow_succ]
        ring
      · have hm_eq_or : m' = d ∨ d < m' := by omega
        rcases hm_eq_or with rfl | hgt'
        · simp [pow_succ]; ring
        · have hc1 : d.choose m' = 0 := Nat.choose_eq_zero_of_lt hgt'
          have hc2 : d.choose (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc1, hc2]

/-- Natural-number form of the Levy–Yaakobi upper bound for polarity-balanced non-overlapping codes
when positive and negative alphabets have equal size: `n * |C| ≤ binom(n, n / 2) * |Σ_P|^n`. -/
theorem card_le_polarityBalanced_half_upperBound {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) (hcard : posSet.card = negSet.card)
    {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {C : Finset (List α)}
    (hC : IsNonOverlapping n C) (hbal : ∀ w ∈ C, IsPolarityBalanced posSet w) :
    n * C.card ≤ n.choose (n / 2) * posSet.card ^ n := by
  have hup := card_le_epsBalanced_upperBound_repaired hn hC
    (fun w hw ↦ by rw [← isPolarityBalanced_def]; exact hbal w hw)
  have hsub : epsBalancedPrimitiveWords α posSet n 0 ⊆
      (List.wordsOfLength α n).filter fun w ↦ posCount posSet w = n / 2 := by
    intro w hw
    rw [mem_epsBalancedPrimitiveWords_iff] at hw
    rcases hw with ⟨hlen, hbal0, _⟩
    have hev_w : Even w.length := hlen ▸ heven
    rw [isEpsBalanced_zero_iff_even hev_w, hlen] at hbal0
    exact Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hlen, hbal0⟩
  have hcard_filt :
      ((List.wordsOfLength α n).filter fun w ↦ posCount posSet w = n / 2).card =
        n.choose (n / 2) * posSet.card ^ n := by
    rw [card_wordsOfLength_posCount' hdisj hunion n (n / 2), ← hcard, mul_assoc, ← pow_add]
    have hsum : n / 2 + (n - n / 2) = n := by omega
    rw [hsum]
  exact hup.trans ((Finset.card_le_card hsub).trans hcard_filt.le)

/-- Real-valued form of the Levy–Yaakobi upper bound for `q`-ary polarity-balanced non-overlapping
codes with `|Σ_P| = |Σ_N|`: `|C| ≤ binom(n, n / 2) * (q / 2)^n / n`. -/
theorem card_le_polarityBalanced_real_upperBound {α : Type*} [Fintype α] [DecidableEq α]
    {posSet negSet : Finset α} (hdisj : Disjoint posSet negSet)
    (hunion : posSet ∪ negSet = Finset.univ) (hcard : posSet.card = negSet.card)
    {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {C : Finset (List α)}
    (hC : IsNonOverlapping n C) (hbal : ∀ w ∈ C, IsPolarityBalanced posSet w) :
    (C.card : ℝ) ≤ (n.choose (n / 2) : ℝ) * ((Fintype.card α : ℝ) / 2) ^ n / (n : ℝ) := by
  have hnat := card_le_polarityBalanced_half_upperBound hdisj hunion hcard hn heven hC hbal
  have hreal : (n : ℝ) * (C.card : ℝ) ≤ (n.choose (n / 2) : ℝ) * (posSet.card : ℝ) ^ n := by
    exact_mod_cast hnat
  have halpha : (Fintype.card α : ℝ) = 2 * (posSet.card : ℝ) := by
    have hcard_univ : Fintype.card α = (posSet ∪ negSet).card := by
      rw [hunion, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj, ← hcard] at hcard_univ
    have : Fintype.card α = 2 * posSet.card := by omega
    exact_mod_cast this
  have hhalf : (Fintype.card α : ℝ) / 2 = (posSet.card : ℝ) := by rw [halpha]; ring
  rw [hhalf]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

end PolarityBalancedUpperBound

/-! ### Ambient class and left/right avoidance chain conditions -/

section MaximalCharacterizationDefs

/-- The finite set of all `ε`-balanced non-overlapping codes of block length `n` over `α`. -/
noncomputable def epsBalancedNonOverlappingCodes (α : Type*) [Fintype α] [DecidableEq α]
    (posSet : Finset α) (n : ℕ) (ε : ℝ) : Finset (Finset (List α)) := by
  classical
  exact (nonOverlappingCodes α n).filter fun D ↦ ∀ w ∈ D, IsEpsBalanced posSet ε w

lemma epsBalancedNonOverlappingCodes_def (α : Type*) [Fintype α] [DecidableEq α]
    (posSet : Finset α) (n : ℕ) (ε : ℝ) :
    epsBalancedNonOverlappingCodes α posSet n ε = by
      classical
      exact (nonOverlappingCodes α n).filter fun D ↦ ∀ w ∈ D, IsEpsBalanced posSet ε w := by
  rfl

@[simp, grind =] lemma mem_epsBalancedNonOverlappingCodes_iff {α : Type*} [Fintype α]
    [DecidableEq α] {posSet : Finset α} {n : ℕ} {ε : ℝ} {D : Finset (List α)} :
    D ∈ epsBalancedNonOverlappingCodes α posSet n ε ↔
      IsNonOverlapping n D ∧ ∀ w ∈ D, IsEpsBalanced posSet ε w := by
  classical
  change D ∈ (nonOverlappingCodes α n).filter (fun D ↦ ∀ w ∈ D, IsEpsBalanced posSet ε w) ↔
    IsNonOverlapping n D ∧ ∀ w ∈ D, IsEpsBalanced posSet ε w
  rw [Finset.mem_filter, mem_nonOverlappingCodes_iff]

/-- Predicate asserting that `x` occurs as a prefix of some codeword in `C`. -/
def IsCodePrefix {α : Type*} (C : Finset (List α)) (x : List α) : Prop :=
  ∃ w ∈ C, x <+: w

lemma isCodePrefix_def {α : Type*} (C : Finset (List α)) (x : List α) :
    IsCodePrefix C x = ∃ w ∈ C, x <+: w := by rfl

@[simp, grind =] lemma isCodePrefix_iff {α : Type*} {C : Finset (List α)} {x : List α} :
    IsCodePrefix C x ↔ ∃ w ∈ C, x <+: w := Iff.rfl

/-- Predicate asserting that `x` occurs as a suffix of some codeword in `C`. -/
def IsCodeSuffix {α : Type*} (C : Finset (List α)) (x : List α) : Prop :=
  ∃ w ∈ C, x <:+ w

lemma isCodeSuffix_def {α : Type*} (C : Finset (List α)) (x : List α) :
    IsCodeSuffix C x = ∃ w ∈ C, x <:+ w := by rfl

@[simp, grind =] lemma isCodeSuffix_iff {α : Type*} {C : Finset (List α)} {x : List α} :
    IsCodeSuffix C x ↔ ∃ w ∈ C, x <:+ w := Iff.rfl

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

/-- Left-prefix avoidance condition characterizing maximality of `P.epsBalancedCode posSet ε`. -/
def MaximalLeftCond (posSet : Finset α) (ε : ℝ) : Prop :=
  let C := P.epsBalancedCode posSet ε
  ∀ i₀ j₀ : ℕ, ∀ x₀ ∈ P.leftBal posSet i₀ j₀, ¬ IsCodePrefix C x₀ →
    ∀ (k : ℕ) (iSeq jSeq : Fin k → ℕ) (p : ℕ),
      i₀ + ∑ l : Fin k, iSeq l < n →
      j₀ + ∑ l : Fin k, jSeq l ≤ p →
      epsMinPos n ε ≤ p → p ≤ epsMaxPos n ε →
      (∃ xSeq : Fin (k + 1) → List α,
        xSeq 0 = x₀ ∧
        ∀ l : Fin k, ¬ IsCodePrefix C (xSeq l.succ) ∧
          xSeq l.succ ∈ wordMul (P.leftBal posSet (iSeq l) (jSeq l)) {xSeq l.castSucc}) →
      P.rightBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) ∪
          P.leftBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) =
        ∅ ∨
        (k = 0 ∧ 2 * i₀ = n ∧ 2 * j₀ = p ∧
          P.leftBal posSet i₀ j₀ ∪ P.rightBal posSet i₀ j₀ = {x₀})

lemma maximalLeftCond_def (posSet : Finset α) (ε : ℝ) :
    P.MaximalLeftCond posSet ε =
      (let C := P.epsBalancedCode posSet ε
      ∀ i₀ j₀ : ℕ, ∀ x₀ ∈ P.leftBal posSet i₀ j₀, ¬ IsCodePrefix C x₀ →
        ∀ (k : ℕ) (iSeq jSeq : Fin k → ℕ) (p : ℕ),
          i₀ + ∑ l : Fin k, iSeq l < n →
          j₀ + ∑ l : Fin k, jSeq l ≤ p →
          epsMinPos n ε ≤ p → p ≤ epsMaxPos n ε →
          (∃ xSeq : Fin (k + 1) → List α,
            xSeq 0 = x₀ ∧
            ∀ l : Fin k, ¬ IsCodePrefix C (xSeq l.succ) ∧
              xSeq l.succ ∈ wordMul (P.leftBal posSet (iSeq l) (jSeq l)) {xSeq l.castSucc}) →
          P.rightBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) ∪
              P.leftBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) =
            ∅ ∨
            (k = 0 ∧ 2 * i₀ = n ∧ 2 * j₀ = p ∧
              P.leftBal posSet i₀ j₀ ∪ P.rightBal posSet i₀ j₀ = {x₀})) := by
  rfl

/-- Right-suffix avoidance condition characterizing maximality of `P.epsBalancedCode posSet ε`. -/
def MaximalRightCond (posSet : Finset α) (ε : ℝ) : Prop :=
  let C := P.epsBalancedCode posSet ε
  ∀ i₀ j₀ : ℕ, ∀ x₀ ∈ P.rightBal posSet i₀ j₀, ¬ IsCodeSuffix C x₀ →
    ∀ (k : ℕ) (iSeq jSeq : Fin k → ℕ) (p : ℕ),
      i₀ + ∑ l : Fin k, iSeq l < n →
      j₀ + ∑ l : Fin k, jSeq l ≤ p →
      epsMinPos n ε ≤ p → p ≤ epsMaxPos n ε →
      (∃ xSeq : Fin (k + 1) → List α,
        xSeq 0 = x₀ ∧
        ∀ l : Fin k, ¬ IsCodeSuffix C (xSeq l.succ) ∧
          xSeq l.succ ∈ wordMul {xSeq l.castSucc} (P.rightBal posSet (iSeq l) (jSeq l))) →
      P.rightBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) ∪
          P.leftBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) =
        ∅ ∨
        (k = 0 ∧ 2 * i₀ = n ∧ 2 * j₀ = p ∧
          P.leftBal posSet i₀ j₀ ∪ P.rightBal posSet i₀ j₀ = {x₀})

lemma maximalRightCond_def (posSet : Finset α) (ε : ℝ) :
    P.MaximalRightCond posSet ε =
      (let C := P.epsBalancedCode posSet ε
      ∀ i₀ j₀ : ℕ, ∀ x₀ ∈ P.rightBal posSet i₀ j₀, ¬ IsCodeSuffix C x₀ →
        ∀ (k : ℕ) (iSeq jSeq : Fin k → ℕ) (p : ℕ),
          i₀ + ∑ l : Fin k, iSeq l < n →
          j₀ + ∑ l : Fin k, jSeq l ≤ p →
          epsMinPos n ε ≤ p → p ≤ epsMaxPos n ε →
          (∃ xSeq : Fin (k + 1) → List α,
            xSeq 0 = x₀ ∧
            ∀ l : Fin k, ¬ IsCodeSuffix C (xSeq l.succ) ∧
              xSeq l.succ ∈ wordMul {xSeq l.castSucc} (P.rightBal posSet (iSeq l) (jSeq l))) →
          P.rightBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) ∪
              P.leftBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l)) (p - (j₀ + ∑ l : Fin k, jSeq l)) =
            ∅ ∨
            (k = 0 ∧ 2 * i₀ = n ∧ 2 * j₀ = p ∧
              P.leftBal posSet i₀ j₀ ∪ P.rightBal posSet i₀ j₀ = {x₀})) := by
  rfl

end FimmelPartition

end MaximalCharacterizationDefs

/-! ### Reversal duality and block structural lemmas -/

section ReversalAndStructure

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

omit [Fintype α] in
private lemma disjoint_image_reverse {A B : Finset (List α)} (h : Disjoint A B) :
    Disjoint (A.image List.reverse) (B.image List.reverse) := by
  rw [Finset.disjoint_left] at h ⊢
  intro w hwA hwB
  rcases Finset.mem_image.mp hwA with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hwB with ⟨v, hv, heq⟩
  exact h hu ((List.reverse_injective heq).symm ▸ hv)

omit [Fintype α] in
private lemma wordMul_image_reverse (A B : Finset (List α)) :
    wordMul (A.image List.reverse) (B.image List.reverse) = (wordMul B A).image List.reverse := by
  ext w
  simp only [mem_wordMul, Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨u₀, hu₀, rfl⟩, v, ⟨v₀, hv₀, rfl⟩, rfl⟩
    exact ⟨v₀ ++ u₀, ⟨v₀, hv₀, u₀, hu₀, rfl⟩, by simp⟩
  · rintro ⟨x, ⟨v₀, hv₀, u₀, hu₀, rfl⟩, rfl⟩
    exact ⟨u₀.reverse, ⟨u₀, hu₀, rfl⟩, v₀.reverse, ⟨v₀, hv₀, rfl⟩, by simp⟩

/-- Reversal dual `P.symm` of a `FimmelPartition`, obtained by reversing all words in `left` and
`right` and swapping `left` and `right`. -/
def symm : FimmelPartition α n where
  left i := (P.right i).image List.reverse
  right i := (P.left i).image List.reverse
  left_one_nonempty := P.right_one_nonempty.image List.reverse
  right_one_nonempty := P.left_one_nonempty.image List.reverse
  disjoint_one := disjoint_image_reverse P.disjoint_one.symm
  union_one := by
    rw [← Finset.image_union, Finset.union_comm, P.union_one]
    ext w
    simp only [Finset.mem_image, List.mem_wordsOfLength]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (by simpa using hu),
      fun hw ↦ ⟨w.reverse, by simpa using hw, by simp⟩⟩
  disjoint_step hi2 hin := disjoint_image_reverse (P.disjoint_step hi2 hin).symm
  union_step {i} hi2 hin := by
    rw [← Finset.image_union, Finset.union_comm, P.union_step hi2 hin]
    ext w
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc, wordMul_image_reverse]
    constructor
    · rintro ⟨x, ⟨j, ⟨hj1, hj2⟩, hx⟩, rfl⟩
      exact ⟨i - j, ⟨by omega, by omega⟩, x,
        by simpa [show i - (i - j) = j by omega] using hx, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, x, hx, rfl⟩
      exact ⟨x, ⟨i - j, ⟨by omega, by omega⟩,
        by simpa [show i - (i - j) = j by omega] using hx⟩, rfl⟩
  outside_empty {i} hi := by
    have hem := P.outside_empty hi
    simp [hem.1, hem.2]

lemma symm_left (i : ℕ) : P.symm.left i = (P.right i).image List.reverse := by rfl

lemma symm_right (i : ℕ) : P.symm.right i = (P.left i).image List.reverse := by rfl

lemma symm_code : P.symm.code = P.code.image List.reverse := by
  ext w
  simp only [mem_code_iff, symm_left, symm_right, wordMul_image_reverse, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, x, hmul, rfl⟩
    rcases mem_wordMul.mp hmul with ⟨v, hv, u, hu, rfl⟩
    exact ⟨v ++ u, ⟨n - i, ⟨by omega, by omega⟩, mem_wordMul.mpr
      ⟨v, hv, u, by simpa [show n - (n - i) = i by omega] using hu, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨i, ⟨hi1, hi2⟩, hmul⟩, rfl⟩
    rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
    exact ⟨n - i, ⟨by omega, by omega⟩, u ++ v, mem_wordMul.mpr
      ⟨u, by simpa [show n - (n - i) = i by omega] using hu, v, hv, rfl⟩, rfl⟩

lemma symm_leftBal (posSet : Finset α) (i j : ℕ) :
    P.symm.leftBal posSet i j = (P.rightBal posSet i j).image List.reverse := by
  ext w
  simp only [mem_leftBal_iff, symm_left, Finset.mem_image, mem_rightBal_iff]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hpos⟩
    have hpr : posCount posSet u = j := by
      simpa [posCount_def, List.countP_reverse] using hpos
    exact ⟨u, ⟨hu, hpr⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hpos⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    simpa [posCount_def, List.countP_reverse] using hpos

lemma symm_rightBal (posSet : Finset α) (i j : ℕ) :
    P.symm.rightBal posSet i j = (P.leftBal posSet i j).image List.reverse := by
  ext w
  simp only [mem_rightBal_iff, symm_right, Finset.mem_image, mem_leftBal_iff]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hpos⟩
    have hpr : posCount posSet u = j := by
      simpa [posCount_def, List.countP_reverse] using hpos
    exact ⟨u, ⟨hu, hpr⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hpos⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    simpa [posCount_def, List.countP_reverse] using hpos

lemma symm_epsBalancedCode (posSet : Finset α) (ε : ℝ) :
    P.symm.epsBalancedCode posSet ε = (P.epsBalancedCode posSet ε).image List.reverse := by
  ext w
  simp only [epsBalancedCode_eq_filter, symm_code, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hbal⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    simpa [isEpsBalanced_def, posCount_def, List.countP_reverse] using hbal
  · rintro ⟨x, ⟨hx, hbal⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    simpa [isEpsBalanced_def, posCount_def, List.countP_reverse] using hbal

omit [Fintype α] in
private lemma isNonOverlapping_image_reverse {D : Finset (List α)} :
    IsNonOverlapping n (D.image List.reverse) ↔ IsNonOverlapping n D := by
  have hrev : ∀ {A : Finset (List α)}, IsNonOverlapping n A →
      IsNonOverlapping n (A.image List.reverse) := by
    intro A hA
    rw [isNonOverlapping_iff] at hA ⊢
    refine ⟨fun w hw ↦ ?_, fun u hu v hv p hp_ne hp_lt hp_pref hp_suff ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      simpa using hA.1 u hu
    · rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      have hpr_suff : p.reverse <:+ u₀ := List.reverse_prefix.mp (by simpa using hp_pref)
      have hpr_pref : p.reverse <+: v₀ := List.reverse_suffix.mp (by simpa using hp_suff)
      exact hA.2 v₀ hv₀ u₀ hu₀ p.reverse (by simpa using hp_ne)
        (by simpa [hA.1 u₀ hu₀, hA.1 v₀ hv₀] using hp_lt) hpr_pref hpr_suff
  constructor
  · intro h
    have h1 := hrev h
    have himg : (D.image List.reverse).image List.reverse = D := by
      ext w; simp [Finset.mem_image]
    rwa [himg] at h1
  · exact hrev

lemma symm_isMaximalIn_iff (posSet : Finset α) (ε : ℝ) :
    IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
        (P.symm.epsBalancedCode posSet ε) ↔
      IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
        (P.epsBalancedCode posSet ε) := by
  have himg_iff : ∀ {D : Finset (List α)},
      D.image List.reverse ∈ epsBalancedNonOverlappingCodes α posSet n ε ↔
        D ∈ epsBalancedNonOverlappingCodes α posSet n ε := by
    intro D
    simp only [mem_epsBalancedNonOverlappingCodes_iff, isNonOverlapping_image_reverse,
      Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine and_congr Iff.rfl ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
    · simpa [isEpsBalanced_def, posCount_def, List.countP_reverse] using h w hw
    · simpa [isEpsBalanced_def, posCount_def, List.countP_reverse] using h w hw
  have himg_inv : ∀ D : Finset (List α), (D.image List.reverse).image List.reverse = D := fun D ↦ by
    ext w; simp [Finset.mem_image]
  rw [isMaximalIn_def, isMaximalIn_def]
  constructor
  · rintro ⟨hmem, hmax⟩
    refine ⟨by rwa [P.symm_epsBalancedCode, himg_iff] at hmem, fun D hD hsub ↦ ?_⟩
    have hDrev := himg_iff.mpr hD
    have hsub_rev : P.symm.epsBalancedCode posSet ε ⊆ D.image List.reverse := by
      rw [P.symm_epsBalancedCode]
      exact Finset.image_subset_image hsub
    have heq := hmax (D.image List.reverse) hDrev hsub_rev
    rw [P.symm_epsBalancedCode] at heq
    have heq2 := congrArg (Finset.image List.reverse) heq
    simpa [himg_inv] using heq2
  · rintro ⟨hmem, hmax⟩
    refine ⟨by rw [P.symm_epsBalancedCode, himg_iff]; exact hmem, fun D hD hsub ↦ ?_⟩
    have hDrev : D.image List.reverse ∈ epsBalancedNonOverlappingCodes α posSet n ε :=
      himg_iff.mpr hD
    have hsub_rev : P.epsBalancedCode posSet ε ⊆ D.image List.reverse := by
      intro w hw
      have hw1 : w.reverse ∈ P.symm.epsBalancedCode posSet ε := by
        rw [P.symm_epsBalancedCode]
        exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      exact Finset.mem_image.mpr ⟨w.reverse, hsub hw1, by simp⟩
    have heq := hmax (D.image List.reverse) hDrev hsub_rev
    have heq2 := congrArg (Finset.image List.reverse) heq
    simpa [himg_inv, P.symm_epsBalancedCode] using heq2

lemma isCodePrefix_symm_iff (posSet : Finset α) (ε : ℝ) (x : List α) :
    IsCodePrefix (P.symm.epsBalancedCode posSet ε) x.reverse ↔
      IsCodeSuffix (P.epsBalancedCode posSet ε) x := by
  simp only [isCodePrefix_iff, isCodeSuffix_iff, P.symm_epsBalancedCode, Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨c, hc, rfl⟩, hpref⟩
    exact ⟨c, hc, List.reverse_prefix.mp (by simpa using hpref)⟩
  · rintro ⟨c, hc, hsuff⟩
    exact ⟨c.reverse, ⟨c, hc, rfl⟩, List.reverse_suffix.mp (by simpa using hsuff)⟩

lemma symm_maximalLeftCond_iff (posSet : Finset α) (ε : ℝ) :
    P.symm.MaximalLeftCond posSet ε ↔ P.MaximalRightCond posSet ε := by
  rw [maximalLeftCond_def, maximalRightCond_def]
  constructor
  · intro h
    dsimp only
    rintro i₀ j₀ x₀ hx₀ hnot k iSeq jSeq p hi hj hmin hmax ⟨xSeq, hx0_eq, hstep⟩
    have hx₀' : x₀.reverse ∈ P.symm.leftBal posSet i₀ j₀ := by
      rw [P.symm_leftBal]; exact Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩
    have hnot' : ¬ IsCodePrefix (P.symm.epsBalancedCode posSet ε) x₀.reverse := by
      rwa [P.isCodePrefix_symm_iff]
    have hchain' : ∃ xSeq' : Fin (k + 1) → List α,
        xSeq' 0 = x₀.reverse ∧
        ∀ l : Fin k, ¬ IsCodePrefix (P.symm.epsBalancedCode posSet ε) (xSeq' l.succ) ∧
          xSeq' l.succ ∈
            wordMul (P.symm.leftBal posSet (iSeq l) (jSeq l)) {xSeq' l.castSucc} := by
      refine ⟨fun m ↦ (xSeq m).reverse, by dsimp only; rw [hx0_eq], fun l ↦ ?_⟩
      refine ⟨(P.isCodePrefix_symm_iff posSet ε (xSeq l.succ)).not.mpr (hstep l).1, ?_⟩
      rcases mem_wordMul.mp (hstep l).2 with ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_singleton] at ha
      subst ha
      rw [mem_wordMul]
      refine ⟨b.reverse, by rw [P.symm_leftBal]; exact Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        (xSeq l.castSucc).reverse, Finset.mem_singleton_self _, ?_⟩
      rw [← List.reverse_append, hab]
    rcases h i₀ j₀ x₀.reverse hx₀' hnot' k iSeq jSeq p hi hj hmin hmax hchain' with hmt | hex
    · left
      ext w
      have hw := Finset.ext_iff.mp hmt w.reverse
      simp only [Finset.mem_union, symm_rightBal, symm_leftBal, Finset.mem_image,
        Finset.notMem_empty, iff_false] at hw ⊢
      rintro (h1 | h2)
      · exact hw (Or.inr ⟨w, h1, rfl⟩)
      · exact hw (Or.inl ⟨w, h2, rfl⟩)
    · right
      rcases hex with ⟨rfl, hi2, hj2, hsing⟩
      refine ⟨rfl, hi2, hj2, ?_⟩
      ext w
      have hw := Finset.ext_iff.mp hsing w.reverse
      simp only [Finset.mem_union, symm_leftBal, symm_rightBal, Finset.mem_image,
        Finset.mem_singleton] at hw ⊢
      constructor
      · rintro (h1 | h2)
        · exact List.reverse_injective (hw.mp (Or.inr ⟨w, h1, rfl⟩))
        · exact List.reverse_injective (hw.mp (Or.inl ⟨w, h2, rfl⟩))
      · rintro rfl
        rcases hw.mpr rfl with ⟨u, hu, hu_eq⟩ | ⟨u, hu, hu_eq⟩
        · exact Or.inr ((List.reverse_injective hu_eq).symm ▸ hu)
        · exact Or.inl ((List.reverse_injective hu_eq).symm ▸ hu)
  · intro h
    dsimp only
    rintro i₀ j₀ x₀ hx₀ hnot k iSeq jSeq p hi hj hmin hmax ⟨xSeq, hx0_eq, hstep⟩
    rw [P.symm_leftBal, Finset.mem_image] at hx₀
    rcases hx₀ with ⟨x₀', hx₀', rfl⟩
    have hnot' : ¬ IsCodeSuffix (P.epsBalancedCode posSet ε) x₀' := by
      rwa [← P.isCodePrefix_symm_iff]
    have hchain' : ∃ xSeq' : Fin (k + 1) → List α,
        xSeq' 0 = x₀' ∧
        ∀ l : Fin k, ¬ IsCodeSuffix (P.epsBalancedCode posSet ε) (xSeq' l.succ) ∧
          xSeq' l.succ ∈
            wordMul {xSeq' l.castSucc} (P.rightBal posSet (iSeq l) (jSeq l)) := by
      refine ⟨fun m ↦ (xSeq m).reverse, by dsimp only; rw [hx0_eq, List.reverse_reverse],
        fun l ↦ ?_⟩
      refine ⟨?_, ?_⟩
      · have hns := (hstep l).1
        rwa [← List.reverse_reverse (xSeq l.succ), P.isCodePrefix_symm_iff] at hns
      · rcases mem_wordMul.mp (hstep l).2 with ⟨a, ha, b, hb, hab⟩
        rw [Finset.mem_singleton] at hb
        rw [P.symm_leftBal, Finset.mem_image] at ha
        rcases ha with ⟨a', ha', rfl⟩
        rw [mem_wordMul]
        refine ⟨(xSeq l.castSucc).reverse, Finset.mem_singleton_self _, a', ha', ?_⟩
        have heq := congrArg List.reverse hab
        simp only [List.reverse_append, List.reverse_reverse, hb] at heq
        exact heq
    rcases h i₀ j₀ x₀' hx₀' hnot' k iSeq jSeq p hi hj hmin hmax hchain' with hmt | hex
    · left
      ext w
      have hw := Finset.ext_iff.mp hmt w.reverse
      simp only [Finset.mem_union, symm_rightBal, symm_leftBal, Finset.mem_image,
        Finset.notMem_empty, iff_false] at hw ⊢
      rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact hw (Or.inr (by simpa using hu))
      · exact hw (Or.inl (by simpa using hu))
    · right
      rcases hex with ⟨rfl, hi2, hj2, hsing⟩
      refine ⟨rfl, hi2, hj2, ?_⟩
      ext w
      have hw := Finset.ext_iff.mp hsing w.reverse
      simp only [Finset.mem_union, symm_leftBal, symm_rightBal, Finset.mem_image,
        Finset.mem_singleton] at hw ⊢
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact congrArg List.reverse (by simpa using hw.mp (Or.inr (by simpa using hu)))
        · exact congrArg List.reverse (by simpa using hw.mp (Or.inl (by simpa using hu)))
      · rintro rfl
        rcases hw.mpr (by simp) with h1 | h2
        · exact Or.inr ⟨x₀', by simpa using h1, rfl⟩
        · exact Or.inl ⟨x₀', by simpa using h2, rfl⟩

/-! ### Core structural lemmas on `P.left`, `P.right`, `P.allWords`, and block lists -/

lemma code_subset_allWords : P.code ⊆ P.allWords := by
  intro w hw; exact P.mem_allWords_iff.mpr (Or.inr hw)

lemma left_mem_allWords' {a : ℕ} {w : List α} (hw : w ∈ P.left a) :
    w ∈ P.allWords := by
  by_cases ha0 : a = 0 ∨ n ≤ a
  · rw [(P.outside_empty ha0).1] at hw; simp at hw
  · push Not at ha0
    exact P.mem_allWords_iff.mpr (Or.inl ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl hw⟩)

lemma right_mem_allWords' {b : ℕ} {w : List α} (hw : w ∈ P.right b) :
    w ∈ P.allWords := by
  by_cases hb0 : b = 0 ∨ n ≤ b
  · rw [(P.outside_empty hb0).2] at hw; simp at hw
  · push Not at hb0
    exact P.mem_allWords_iff.mpr (Or.inl ⟨b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr hw⟩)

lemma left_pos_of_mem {i : ℕ} {w : List α} (hw : w ∈ P.left i) : 1 ≤ i ∧ i < n := by
  by_cases hi : i = 0 ∨ n ≤ i
  · rw [(P.outside_empty hi).1] at hw; simp at hw
  · omega

lemma right_pos_of_mem {i : ℕ} {w : List α} (hw : w ∈ P.right i) : 1 ≤ i ∧ i < n := by
  by_cases hi : i = 0 ∨ n ≤ i
  · rw [(P.outside_empty hi).2] at hw; simp at hw
  · omega

lemma mem_levelUnion_decomp {v : List α} (hv : v ∈ P.allWords) (hv2 : 2 ≤ v.length) :
    ∃ a b : ℕ, ∃ v₁ v₂ : List α,
      1 ≤ a ∧ 1 ≤ b ∧ v₁ ∈ P.left a ∧ v₂ ∈ P.right b ∧ v₁ ++ v₂ = v := by
  rw [P.mem_allWords_iff] at hv
  rcases hv with ⟨m, hm, hv_lr⟩ | hv_c
  · rw [Finset.mem_Icc] at hm
    have hmem : v ∈ P.left m ∪ P.right m := by
      rcases hv_lr with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have hlen : v.length = m := P.length_of_mem_left_or_right hmem
    rw [P.union_step (by omega) (by omega), Finset.mem_biUnion] at hmem
    rcases hmem with ⟨j, hj, hmul⟩
    rw [Finset.mem_Icc] at hj
    rcases mem_wordMul.mp hmul with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨j, m - j, v₁, v₂, hj.1, by omega, hv₁, hv₂, rfl⟩
  · rcases P.mem_code_iff.mp hv_c with ⟨m, hm, hmul⟩
    rw [Finset.mem_Icc] at hm
    rcases mem_wordMul.mp hmul with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨m, n - m, v₁, v₂, hm.1, by omega, hv₁, hv₂, rfl⟩

/-- No word in `P.left i` occurs as a proper suffix of any word in `P.allWords`. -/
lemma left_not_proper_suffix_allWords {i : ℕ} {u v : List α} (hu : u ∈ P.left i)
    (hv : v ∈ P.allWords) (hlt : u.length < v.length) : ¬ (u <:+ v) := by
  suffices h : ∀ m : ℕ, ∀ v : List α, v.length = m → v ∈ P.allWords →
      u.length < v.length → ¬ (u <:+ v) from h v.length v rfl hv hlt
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v rfl hv hlt hsuff
    have hu_len : u.length = i := P.length_of_mem_left hu
    have hi_pos : 1 ≤ i ∧ i < n := P.left_pos_of_mem hu
    have hv2 : 2 ≤ v.length := by omega
    obtain ⟨a, b, v₁, v₂, _, hb, hv₁, hv₂, rfl⟩ := P.mem_levelUnion_decomp hv hv2
    have hv₁_len : v₁.length = a := P.length_of_mem_left hv₁
    have hv₂_len : v₂.length = b := P.length_of_mem_right hv₂
    rcases lt_trichotomy u.length v₂.length with hlt_v | heq_v | hgt_v
    · have hu_v₂ : u <:+ v₂ := by
        rcases hsuff with ⟨l, hl⟩
        have hl_len : l.length = v₁.length + (v₂.length - u.length) := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (v₁ ++ v₂).drop l.length = u := by rw [← hl, List.drop_left]
        rw [hl_len, ← List.drop_drop, List.drop_left] at h1
        exact h1 ▸ List.drop_suffix (v₂.length - u.length) v₂
      exact ih v₂.length (by simp only [List.length_append]; omega) v₂ rfl
        (P.right_mem_allWords' hv₂) hlt_v hu_v₂
    · have hu_eq_v₂ : u = v₂ := by
        rcases hsuff with ⟨l, hl⟩
        have hl_len : l.length = v₁.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (v₁ ++ v₂).drop l.length = u := by rw [← hl, List.drop_left]
        rw [hl_len, List.drop_left] at h1
        exact h1.symm
      exact P.not_mem_left_and_right hu (hu_eq_v₂ ▸ hv₂)
    · rcases hsuff with ⟨l, hl⟩
      have hl_lt : l.length < v₁.length := by
        have := congrArg List.length hl; simp only [List.length_append] at this ⊢; omega
      let s := v₁.drop l.length
      have hs_len : s.length = v₁.length - l.length := List.length_drop
      have hs_pos : 0 < s.length := by omega
      have hv2_pos : 0 < v₂.length := by rw [hv₂_len]; exact hb
      have hs_pref_u : s <+: u := by
        have h1 := congrArg (List.drop l.length) hl
        rw [List.drop_left, List.drop_append_of_le_length hl_lt.le] at h1
        exact ⟨v₂, h1.symm⟩
      have hs_lt_u : s.length < u.length := by
        have hlen_hl := congrArg List.length hl; simp only [List.length_append] at hlen_hl
        rw [hs_len]
        omega
      have hs_suff_v₁ : s <:+ v₁ := List.drop_suffix l.length v₁
      have hs_lt_v₁ : s.length < v₁.length := by
        have hlen_hl := congrArg List.length hl; simp only [List.length_append] at hlen_hl
        simp only [List.length_append] at hlt
        rw [hs_len]
        omega
      exact P.no_proper_prefix_eq_proper_suffix s u v₁
        (P.left_mem_allWords' hu) (P.left_mem_allWords' hv₁)
        (List.ne_nil_of_length_pos hs_pos) hs_lt_u hs_lt_v₁ hs_pref_u hs_suff_v₁

/-- No word in `P.right i` occurs as a proper prefix of any word in `P.allWords`. -/
lemma right_not_proper_prefix_allWords {i : ℕ} {u v : List α} (hu : u ∈ P.right i)
    (hv : v ∈ P.allWords) (hlt : u.length < v.length) : ¬ (u <+: v) := by
  have hu' : u.reverse ∈ P.symm.left i := by
    rw [P.symm_left]; exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hv' : v.reverse ∈ P.symm.allWords := by
    rw [mem_allWords_iff] at hv ⊢
    rcases hv with ⟨m, hm, h1 | h2⟩ | h3
    · exact Or.inl ⟨m, hm, Or.inr (by rw [P.symm_right]; exact Finset.mem_image.mpr ⟨v, h1, rfl⟩)⟩
    · exact Or.inl ⟨m, hm, Or.inl (by rw [P.symm_left]; exact Finset.mem_image.mpr ⟨v, h2, rfl⟩)⟩
    · exact Or.inr (by rw [P.symm_code]; exact Finset.mem_image.mpr ⟨v, h3, rfl⟩)
  intro hpref
  exact P.symm.left_not_proper_suffix_allWords hu' hv' (by simpa using hlt)
    (List.reverse_prefix.mp (by simpa using hpref))

/-- Predicate asserting that `w` is a left partition block `w ∈ P.left i` for some `i`. -/
def IsLeftBlock (w : List α) : Prop := ∃ i : ℕ, w ∈ P.left i

lemma isLeftBlock_def (w : List α) : P.IsLeftBlock w = (∃ i : ℕ, w ∈ P.left i) := by rfl

@[simp, grind =] lemma isLeftBlock_iff {w : List α} : P.IsLeftBlock w ↔ ∃ i : ℕ, w ∈ P.left i :=
  Iff.rfl

/-- Predicate asserting that `w` is a right partition block `w ∈ P.right i` for some `i`. -/
def IsRightBlock (w : List α) : Prop := ∃ i : ℕ, w ∈ P.right i

lemma isRightBlock_def (w : List α) : P.IsRightBlock w = (∃ i : ℕ, w ∈ P.right i) := by rfl

@[simp, grind =] lemma isRightBlock_iff {w : List α} :
    P.IsRightBlock w ↔ ∃ i : ℕ, w ∈ P.right i :=
  Iff.rfl

lemma isLeftBlock_allWords {w : List α} (hw : P.IsLeftBlock w) : w ∈ P.allWords := by
  rcases hw with ⟨i, hi⟩; exact P.left_mem_allWords' hi

lemma isLeftBlock_pos {w : List α} (hw : P.IsLeftBlock w) : 0 < w.length := by
  rcases hw with ⟨i, hi⟩
  have h1 := P.left_pos_of_mem hi
  rw [P.length_of_mem_left hi]
  exact h1.1

lemma isRightBlock_allWords {w : List α} (hw : P.IsRightBlock w) : w ∈ P.allWords := by
  rcases hw with ⟨i, hi⟩; exact P.right_mem_allWords' hi

lemma isRightBlock_pos {w : List α} (hw : P.IsRightBlock w) : 0 < w.length := by
  rcases hw with ⟨i, hi⟩
  have h1 := P.right_pos_of_mem hi
  rw [P.length_of_mem_right hi]
  exact h1.1

lemma drop_isLeftBlock_prefix_flatten_false {v : List α} {k : ℕ} {xs : List (List α)}
    (hv : P.IsLeftBlock v) (hk0 : 0 < k) (hkv : k < v.length)
    (hxs : ∀ x ∈ xs, P.IsLeftBlock x) (hpref : v.drop k <+: xs.flatten) : False := by
  induction xs generalizing k with
  | nil =>
    simp only [List.flatten_nil, List.prefix_nil] at hpref
    have : 0 < (v.drop k).length := by simp; omega
    simp [hpref] at this
  | cons x xs' ih =>
    simp only [List.flatten_cons] at hpref
    have hx : P.IsLeftBlock x := hxs x List.mem_cons_self
    have hv_drop_pos : 0 < (v.drop k).length := by simp; omega
    rcases lt_trichotomy (v.drop k).length x.length with hlt' | heq' | hgt'
    · have hpref_x : v.drop k <+: x := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take (v.drop k).length) ht
        rw [List.take_left, List.take_append_of_le_length hlt'.le] at h1
        exact h1 ▸ List.take_prefix _ x
      exact P.no_proper_prefix_eq_proper_suffix (v.drop k) x v
        (P.isLeftBlock_allWords hx) (P.isLeftBlock_allWords hv)
        (List.ne_nil_of_length_pos hv_drop_pos) hlt' (by simp; omega)
        hpref_x (List.drop_suffix k v)
    · have heq_x : v.drop k = x := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take x.length) ht
        rw [← heq', List.take_left, heq', List.take_append_of_le_length le_rfl,
          List.take_length] at h1
        exact h1
      rcases hx with ⟨ix, hix⟩
      have hix_lt : x.length < v.length := by rw [← heq_x]; simp; omega
      exact P.left_not_proper_suffix_allWords hix (P.isLeftBlock_allWords hv) hix_lt
        (heq_x ▸ List.drop_suffix k v)
    · have hp_new_pref : v.drop (k + x.length) <+: xs'.flatten := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.drop x.length) ht
        rw [List.drop_append_of_le_length hgt'.le, List.drop_left, List.drop_drop] at h1
        exact ⟨t, h1⟩
      have hkx : k + x.length < v.length := by simp at hgt'; omega
      exact ih (by omega) hkx (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)) hp_new_pref

lemma eq_of_isLeftBlock_prefix_eq {b c : List α} {rest₁ rest₂ : List (List α)}
    (hb : P.IsLeftBlock b) (hc : P.IsLeftBlock c)
    (hB : ∀ x ∈ rest₁, P.IsLeftBlock x) (hC : ∀ x ∈ rest₂, P.IsLeftBlock x)
    (heq : b ++ rest₁.flatten = c ++ rest₂.flatten) : b = c := by
  rcases lt_trichotomy b.length c.length with hlt | heq_len | hgt
  · have hdrop_pref : c.drop b.length <+: rest₁.flatten := by
      have h1 := congrArg (List.drop b.length) heq
      rw [List.drop_left, List.drop_append_of_le_length hlt.le] at h1
      exact ⟨rest₂.flatten, h1.symm⟩
    exact False.elim (P.drop_isLeftBlock_prefix_flatten_false hc
      (P.isLeftBlock_pos hb) hlt hB hdrop_pref)
  · have h1 := congrArg (List.take b.length) heq
    rw [List.take_left, heq_len, List.take_left] at h1
    exact h1
  · have hdrop_pref : b.drop c.length <+: rest₂.flatten := by
      have h1 := congrArg (List.drop c.length) heq.symm
      rw [List.drop_left, List.drop_append_of_le_length hgt.le] at h1
      exact ⟨rest₁.flatten, h1.symm⟩
    exact False.elim (P.drop_isLeftBlock_prefix_flatten_false hb
      (P.isLeftBlock_pos hc) hgt hC hdrop_pref)

lemma list_eq_of_isLeftBlock_flatten_eq {B₁ B₂ : List (List α)}
    (hB₁ : ∀ x ∈ B₁, P.IsLeftBlock x) (hB₂ : ∀ x ∈ B₂, P.IsLeftBlock x)
    (heq : B₁.flatten = B₂.flatten) : B₁ = B₂ := by
  induction B₁ generalizing B₂ with
  | nil =>
    cases B₂ with
    | nil => rfl
    | cons c B₂' =>
      have hc := P.isLeftBlock_pos (hB₂ c List.mem_cons_self)
      have hlen := congrArg List.length heq
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append] at hlen
      omega
  | cons b B₁' ih =>
    cases B₂ with
    | nil =>
      have hb := P.isLeftBlock_pos (hB₁ b List.mem_cons_self)
      have hlen := congrArg List.length heq
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] at hlen
      omega
    | cons c B₂' =>
      simp only [List.flatten_cons] at heq
      have hbc : b = c := P.eq_of_isLeftBlock_prefix_eq
        (hB₁ b List.mem_cons_self) (hB₂ c List.mem_cons_self)
        (fun x hx ↦ hB₁ x (List.mem_cons_of_mem b hx))
        (fun x hx ↦ hB₂ x (List.mem_cons_of_mem c hx)) heq
      subst hbc
      congr 1
      exact ih (fun x hx ↦ hB₁ x (List.mem_cons_of_mem b hx))
        (fun x hx ↦ hB₂ x (List.mem_cons_of_mem b hx)) (List.append_cancel_left heq)

lemma isLeftBlock_prefix_flatten_not_proper_suffix {xs : List (List α)} {v : List α}
    (hv : v ∈ P.allWords) (hxs : ∀ x ∈ xs, P.IsLeftBlock x)
    {q : List α} (hq_ne : q ≠ []) (hq_pref : q <+: xs.flatten)
    (hq_suff : q <:+ v) (hq_lt : q.length < v.length) : False := by
  induction xs generalizing q with
  | nil => simp only [List.flatten_nil, List.prefix_nil] at hq_pref; exact hq_ne hq_pref
  | cons x xs' ih =>
    simp only [List.flatten_cons] at hq_pref
    have hx : P.IsLeftBlock x := hxs x List.mem_cons_self
    rcases lt_trichotomy q.length x.length with hlt_x | heq_x | hgt_x
    · have hq_x : q <+: x := by
        rcases hq_pref with ⟨t, ht⟩
        have h1 := congrArg (List.take q.length) ht
        rw [List.take_left, List.take_append_of_le_length hlt_x.le] at h1
        exact h1 ▸ List.take_prefix q.length x
      exact P.no_proper_prefix_eq_proper_suffix q x v
        (P.isLeftBlock_allWords hx) hv hq_ne hlt_x hq_lt hq_x hq_suff
    · have hq_eq : q = x := by
        rcases hq_pref with ⟨t, ht⟩
        have h1 := congrArg (List.take x.length) ht
        rw [← heq_x, List.take_left, heq_x, List.take_append_of_le_length le_rfl,
          List.take_length] at h1
        exact h1
      rcases hx with ⟨ix, hix⟩
      exact P.left_not_proper_suffix_allWords hix hv
        (hq_eq ▸ hq_lt) (hq_eq ▸ hq_suff)
    · have hq'_pref : q.drop x.length <+: xs'.flatten := by
        rcases hq_pref with ⟨t, ht⟩
        have h1 := congrArg (List.take x.length) ht
        rw [List.take_append_of_le_length hgt_x.le, List.take_left] at h1
        have h2 := congrArg (List.drop x.length) ht
        rw [List.drop_append_of_le_length hgt_x.le, List.drop_left] at h2
        exact ⟨t, h2⟩
      have hq'_suff : q.drop x.length <:+ v :=
        (List.drop_suffix x.length q).trans hq_suff
      have hq'_pos : 0 < (q.drop x.length).length := by simp; omega
      exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
        (List.ne_nil_of_length_pos hq'_pos) hq'_pref hq'_suff (by simp; omega)

lemma isProperBifix_flatten_isLeftBlock {B : List (List α)}
    (hB : ∀ x ∈ B, P.IsLeftBlock x) {q : List α} (hq : List.IsProperBifix q B.flatten) :
    ∃ c : ℕ, 1 ≤ c ∧ c < B.length ∧ q = (B.drop c).flatten := by
  suffices h : ∀ (M : List (List α)) (k : ℕ), M = B.take k → k ≤ B.length →
      ∀ (q : List α), q ≠ [] → q.length < M.flatten.length → q <+: B.flatten →
      q <:+ M.flatten → ∃ c : ℕ, 1 ≤ c ∧ c < k ∧ q = ((B.take k).drop c).flatten by
    obtain ⟨c, hc1, hc2, hq_eq⟩ :=
      h B B.length (by simp) le_rfl q hq.ne_nil hq.length_lt hq.isPrefix hq.isSuffix
    refine ⟨c, hc1, hc2, ?_⟩
    simpa using hq_eq
  intro M k hM hk
  induction M using List.reverseRecOn generalizing k with
  | nil =>
    intro q _ hq_lt _ _
    simp at hq_lt
  | append_singleton M' last ih =>
    intro q hq_ne hq_lt hq_pref hq_suff
    have hk_pos : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hM
      · omega
    have hM_len : M'.length + 1 = k := by
      have := congrArg List.length hM
      simp [List.length_take, Nat.min_eq_left hk] at this
      omega
    have hlast_mem : last ∈ B := by
      have hmem : last ∈ B.take k := hM ▸ List.mem_append_right M' List.mem_cons_self
      exact List.mem_of_mem_take hmem
    have hlast_L : P.IsLeftBlock last := hB last hlast_mem
    have hM'_eq : M' = B.take (k - 1) := by
      have h1 := congrArg List.dropLast hM
      rw [List.dropLast_concat] at h1
      rw [h1]
      refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi₁ hi₂ ↦ ?_
      simp [List.getElem_take]
    simp only [List.flatten_append, List.flatten_singleton, List.length_append] at hq_lt hq_suff
    rcases lt_trichotomy q.length last.length with hlt | heq_len | hgt
    · have hq_suff_last : q <:+ last := by
        rcases hq_suff with ⟨l, hl⟩
        have hl_len : l.length = M'.flatten.length + (last.length - q.length) := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (M'.flatten ++ last).drop l.length = q := by rw [← hl, List.drop_left]
        rw [hl_len, ← List.drop_drop, List.drop_left] at h1
        exact h1 ▸ List.drop_suffix (last.length - q.length) last
      exact False.elim (P.isLeftBlock_prefix_flatten_not_proper_suffix
        (P.isLeftBlock_allWords hlast_L) hB hq_ne hq_pref hq_suff_last hlt)
    · have hq_eq_last : q = last := by
        rcases hq_suff with ⟨l, hl⟩
        have hl_len : l.length = M'.flatten.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (M'.flatten ++ last).drop l.length = q := by rw [← hl, List.drop_left]
        rw [hl_len, List.drop_left] at h1
        exact h1.symm
      have hdrop_eq : (B.take k).drop (k - 1) = [last] := by
        rw [← hM, show k - 1 = M'.length by omega, List.drop_left]
      have hc1 : 1 ≤ k - 1 := by
        by_contra hc0
        have hk1 : k = 1 := by omega
        have hM'_nil : M' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hM'_nil
        simp at hq_lt
        omega
      refine ⟨k - 1, hc1, by omega, ?_⟩
      rw [hdrop_eq]
      simp [hq_eq_last]
    · let q' := q.take (q.length - last.length)
      have hq'_len : q'.length = q.length - last.length := List.length_take_of_le (by omega)
      have hq'_pos : 0 < q'.length := by omega
      have hq'_pref : q' <+: B.flatten := (List.take_prefix _ q).trans hq_pref
      have hq'_eq_split : q' ++ last = q := by
        rcases hq_suff with ⟨l, hl⟩
        have hl_len : l.length = M'.flatten.length + last.length - q.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : q.drop (q.length - last.length) = last := by
          have h2 : (M'.flatten ++ last).drop (M'.flatten.length + last.length - q.length) =
              q := by rw [← hl, ← hl_len, List.drop_left]
          have h3 := congrArg (List.drop (q.length - last.length)) h2
          rw [List.drop_drop,
            show M'.flatten.length + last.length - q.length + (q.length - last.length) =
              M'.flatten.length by omega, List.drop_left] at h3
          exact h3.symm
        simpa [q', h1] using List.take_append_drop (q.length - last.length) q
      have hq'_suff : q' <:+ M'.flatten := by
        rcases hq_suff with ⟨l, hl⟩
        have h1 : l ++ q' ++ last = M'.flatten ++ last := by
          rw [List.append_assoc, hq'_eq_split, hl]
        exact ⟨l, List.append_cancel_right h1⟩
      obtain ⟨c, hc1, hck, hq'_drop⟩ := ih (k - 1) hM'_eq (by omega) q'
        (List.ne_nil_of_length_pos hq'_pos) (by omega) hq'_pref hq'_suff
      refine ⟨c, hc1, by omega, ?_⟩
      have htake_split : B.take k = B.take (k - 1) ++ [last] := by
        rw [← hM, hM'_eq]
      rw [htake_split, List.drop_append_of_le_length (by simp [List.length_take]; omega),
        List.flatten_append, List.flatten_singleton, ← hq'_drop, hq'_eq_split]

end FimmelPartition

end ReversalAndStructure

end Papers.arxiv_2410_18458
