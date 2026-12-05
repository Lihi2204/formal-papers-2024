module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Adler, Stefan Böttcher, Rita Hartel,
   "String Partition for Building Long Burrows-Wheeler Transforms", arXiv:2406.10610,
   https://arxiv.org/abs/2406.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10610.Defs
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# SA-IS LMS Characterization and Reduced Problem Size Bounds

This module formalizes Appendix B (`main.tex:785-798`) and the Step-1 word-count bound from
Section 6 (`main.tex:515`) of Enno Adler, Stefan Böttcher, and Rita Hartel,
*String Partition for Building Long Burrows-Wheeler Transforms* (`arXiv:2406.10610`).

We define the DNA alphabet `DNABase` (`A < C < G < T`), the SA-IS suffix types `IsSType`,
`IsLType`, and left-most S-type (`IsLMS`) positions (Nong et al., 2011) on `termString S`, prove
their standard inductive characterization, prove Theorem 3 (`main.tex:787-795`) in both general
least-symbol form and DNA form, deduce that the reduced problem size of `partDNA` is at most the
number of LMS positions of `S` (`main.tex:797`), prove the Step-1 run-count bound `≤ n / h`
(`main.tex:515`), and verify these results concretely on the paper's 30-base DNA example.

## Main definitions

* `DNABase`: the DNA alphabet `{A, C, G, T}` with linear order `A < C < G < T`.
* `IsSType`, `IsLType`, `IsLMS`: SA-IS suffix classification on `termString S`.
* `IsMinRunStart`, `reducedProblemPositions`, `lmsPositions`: reduced-problem split positions
  and SA-IS LMS positions.
* `allMinRunStarts`: all maximal runs of the minimum character of length at least `h`.

## Main results

* `isSType_iff_lt_or_eq`, `isLType_iff_gt_or_eq`, `isSType_or_isLType`,
  `not_isSType_and_isLType`: standard inductive SA-IS suffix-type characterization.
* `isLMS_of_minChar_run_or_sentinel`, `isLMS_of_dna_A_run_or_sentinel`:
  Theorem 3 (`main.tex:787-795`) characterizing `A`-runs and `$` as LMS positions.
* `card_reducedProblemPositions_le_card_lmsPositions`: reduced problem size `≤` SA-IS LMS count
  (`main.tex:797`).
* `card_allMinRunStarts_le_div`, `card_reducedProblemPositions_le_div_add_one`:
  Section 6 word-count bound `≤ n / h + 1` (`main.tex:515`).
* `paperExampleDNA_lms_witness`: concrete verification on the paper's running DNA example
  `CAAAACAAACCGTAAAACAAACCGGAACAA` (`h = 3`), showing `5` reduced positions vs. `6` LMS positions.
-/

public section

namespace Papers.arxiv_2406_10610

section DNAAlphabet

/-- The four-letter DNA alphabet `{A, C, G, T}` ordered by `A < C < G < T` (`main.tex:457`). -/
inductive DNABase where
  /-- Adenine (`A`), the minimal DNA symbol. -/
  | A
  /-- Cytosine (`C`). -/
  | C
  /-- Guanine (`G`). -/
  | G
  /-- Thymine (`T`). -/
  | T
  deriving DecidableEq

namespace DNABase

/-- Rank encoding `A ↦ 0, C ↦ 1, G ↦ 2, T ↦ 3`. -/
@[expose] def rank : DNABase → ℕ
  | .A => 0
  | .C => 1
  | .G => 2
  | .T => 3

instance instLE : LE DNABase := ⟨fun x y ↦ x.rank ≤ y.rank⟩
instance instLT : LT DNABase := ⟨fun x y ↦ x.rank < y.rank⟩

instance instDecidableLE : DecidableRel ((· ≤ ·) : DNABase → DNABase → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.rank ≤ y.rank))

instance instDecidableLT : DecidableRel ((· < ·) : DNABase → DNABase → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.rank < y.rank))

instance instLinearOrder : LinearOrder DNABase where
  le_refl x := Nat.le_refl x.rank
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm x y hxy hyx := by
    have hr : x.rank = y.rank := Nat.le_antisymm hxy hyx
    cases x <;> cases y <;> simp [rank] at hr ⊢
  le_total x y := Nat.le_total x.rank y.rank
  toDecidableLE := instDecidableLE
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLT

/-- `A` is the minimum letter in `DNABase`. -/
theorem A_le (c : DNABase) : DNABase.A ≤ c := by
  cases c <;> decide

end DNABase

end DNAAlphabet

section SuffixTypes

variable {α : Type*} [LinearOrder α]

/-- SA-IS S-type position of `termString S` (Nong et al., 2011):
the sentinel position `S.length` is S-type, and `p < S.length` is S-type iff
`S[p..] < S[p + 1..]`. -/
def IsSType (S : List α) (p : ℕ) : Prop :=
  p = S.length ∨ (p < S.length ∧ (termString S).drop p < (termString S).drop (p + 1))

/-- SA-IS L-type position of `termString S` (Nong et al., 2011):
`p < S.length` and `S[p + 1..] < S[p..]`. -/
def IsLType (S : List α) (p : ℕ) : Prop :=
  p < S.length ∧ (termString S).drop (p + 1) < (termString S).drop p

/-- Left-most S-type (LMS) position of `termString S` (Nong et al., 2011; `main.tex:788`):
`0 < p ≤ S.length`, `p` is S-type, and `p - 1` is L-type. -/
def IsLMS (S : List α) (p : ℕ) : Prop :=
  0 < p ∧ p ≤ S.length ∧ IsSType S p ∧ IsLType S (p - 1)

theorem isSType_iff (S : List α) (p : ℕ) :
    IsSType S p ↔
      p = S.length ∨ (p < S.length ∧ (termString S).drop p < (termString S).drop (p + 1)) := by
  rfl

theorem isLType_iff (S : List α) (p : ℕ) :
    IsLType S p ↔ p < S.length ∧ (termString S).drop (p + 1) < (termString S).drop p := by
  rfl

theorem isLMS_iff (S : List α) (p : ℕ) :
    IsLMS S p ↔ 0 < p ∧ p ≤ S.length ∧ IsSType S p ∧ IsLType S (p - 1) := by
  rfl

instance instDecidableIsSType (S : List α) (p : ℕ) : Decidable (IsSType S p) :=
  decidable_of_iff _ (isSType_iff S p).symm

instance instDecidableIsLType (S : List α) (p : ℕ) : Decidable (IsLType S p) :=
  decidable_of_iff _ (isLType_iff S p).symm

instance instDecidableIsLMS (S : List α) (p : ℕ) : Decidable (IsLMS S p) :=
  decidable_of_iff _ (isLMS_iff S p).symm

/-- The sentinel position `n = S.length` is always S-type (`main.tex:792`). -/
theorem isSType_length (S : List α) : IsSType S S.length :=
  Or.inl rfl

/-- The sentinel position `n = S.length` is never L-type. -/
theorem not_isLType_length (S : List α) : ¬ IsLType S S.length :=
  fun h ↦ lt_irrefl _ h.1

/-- No position is both S-type and L-type. -/
theorem not_isSType_and_isLType (S : List α) (p : ℕ) : ¬ (IsSType S p ∧ IsLType S p) := by
  rintro ⟨hs, hl⟩
  rcases hs with rfl | ⟨_, hlt⟩
  · exact lt_irrefl _ hl.1
  · exact lt_asymm hlt hl.2

/-- Every position `p ≤ S.length` is either S-type or L-type. -/
theorem isSType_or_isLType (S : List α) {p : ℕ} (hp : p ≤ S.length) :
    IsSType S p ∨ IsLType S p := by
  rcases hp.lt_or_eq with hlt | rfl
  · rcases lt_trichotomy ((termString S).drop p) ((termString S).drop (p + 1)) with h | heq | h
    · exact Or.inl (Or.inr ⟨hlt, h⟩)
    · exfalso
      have hlen := congrArg List.length heq
      simp only [List.length_drop, length_termString] at hlen
      omega
    · exact Or.inr ⟨hlt, h⟩
  · exact Or.inl (isSType_length S)

/-- Standard recursive SA-IS characterization of S-type positions for `p < S.length`:
`p` is S-type iff `S[p] < S[p + 1]` or (`S[p] = S[p + 1]` and `p + 1` is S-type). -/
theorem isSType_iff_lt_or_eq (S : List α) {p : ℕ} (hp : p < S.length) :
    IsSType S p ↔
      (termString S)[p]'(by simp; omega) < (termString S)[p + 1]'(by simp; omega) ∨
        ((termString S)[p]'(by simp; omega) = (termString S)[p + 1]'(by simp; omega) ∧
          IsSType S (p + 1)) := by
  have hp_ne : p ≠ S.length := Nat.ne_of_lt hp
  have hd1 : (termString S).drop p =
      (termString S)[p]'(by simp; omega) :: (termString S).drop (p + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hd2 : (termString S).drop (p + 1) =
      (termString S)[p + 1]'(by simp; omega) :: (termString S).drop (p + 2) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hlt_iff :
      (termString S).drop p < (termString S).drop (p + 1) ↔
        (termString S)[p]'(by simp; omega) < (termString S)[p + 1]'(by simp; omega) ∨
          ((termString S)[p]'(by simp; omega) = (termString S)[p + 1]'(by simp; omega) ∧
            (termString S).drop (p + 1) < (termString S).drop (p + 2)) := by
    conv_lhs =>
      arg 1
      rw [hd1]
    conv_lhs =>
      arg 2
      rw [hd2]
    change List.Lex (· < ·) _ _ ↔ _
    rw [List.cons_lex_cons_iff]
    rfl
  rw [isSType_iff, isSType_iff]
  simp only [hp_ne, false_or, hp, true_and, hlt_iff]
  constructor
  · rintro (hlt | ⟨heq, htail⟩)
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      by_cases hlast : p + 1 = S.length
      · exact Or.inl hlast
      · exact Or.inr ⟨by omega, htail⟩
  · rintro (hlt | ⟨heq, hnext⟩)
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rcases hnext with hlast | ⟨_, htail⟩
      · exfalso
        have hbot : (termString S)[p + 1]'(by simp; omega) = ⊥ := by
          simp only [hlast, getElem_termString_length]
        exact getElem_termString_ne_bot S hp (heq.trans hbot)
      · exact htail

/-- Standard recursive SA-IS characterization of L-type positions for `p < S.length`:
`p` is L-type iff `S[p + 1] < S[p]` or (`S[p] = S[p + 1]` and `p + 1` is L-type). -/
theorem isLType_iff_gt_or_eq (S : List α) {p : ℕ} (hp : p < S.length) :
    IsLType S p ↔
      (termString S)[p + 1]'(by simp; omega) < (termString S)[p]'(by simp; omega) ∨
        ((termString S)[p]'(by simp; omega) = (termString S)[p + 1]'(by simp; omega) ∧
          IsLType S (p + 1)) := by
  have hd1 : (termString S).drop p =
      (termString S)[p]'(by simp; omega) :: (termString S).drop (p + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hd2 : (termString S).drop (p + 1) =
      (termString S)[p + 1]'(by simp; omega) :: (termString S).drop (p + 2) :=
    List.drop_eq_getElem_cons (by simp; omega)
  have hgt_iff :
      (termString S).drop (p + 1) < (termString S).drop p ↔
        (termString S)[p + 1]'(by simp; omega) < (termString S)[p]'(by simp; omega) ∨
          ((termString S)[p + 1]'(by simp; omega) = (termString S)[p]'(by simp; omega) ∧
            (termString S).drop (p + 2) < (termString S).drop (p + 1)) := by
    conv_lhs =>
      arg 1
      rw [hd2]
    conv_lhs =>
      arg 2
      rw [hd1]
    change List.Lex (· < ·) _ _ ↔ _
    rw [List.cons_lex_cons_iff]
    rfl
  rw [isLType_iff, isLType_iff]
  simp only [hp, true_and, hgt_iff]
  constructor
  · rintro (hlt | ⟨heq, htail⟩)
    · exact Or.inl hlt
    · refine Or.inr ⟨heq.symm, ?_⟩
      have hlt' : p + 1 < S.length := by
        by_contra hge
        have hlast : p + 1 = S.length := by omega
        have hbot : (termString S)[p + 1]'(by simp; omega) = ⊥ := by
          simp only [hlast, getElem_termString_length]
        exact getElem_termString_ne_bot S hp (heq.symm.trans hbot)
      exact ⟨hlt', htail⟩
  · rintro (hlt | ⟨heq, hnext⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, hnext.2⟩

/-- **Theorem 3 (general least-symbol form)** (`main.tex:787-795`):
For any alphabet with minimum symbol `minChar`, each position `p > 0` with either
* a nonempty run `S[p] = ⋯ = S[p + d - 1] = minChar` followed by `S[p + d] ∉ {$, minChar}` and
  preceded by `S[p - 1] ≠ minChar`, or
* `S[p] = $`
is a left-most S-type (LMS) position. -/
theorem isLMS_of_minChar_run_or_sentinel (S : List α) {minChar : α}
    (hmin : ∀ c : α, minChar ≤ c) {p : ℕ} (hp0 : 0 < p) (hple : p ≤ S.length)
    (hcond :
      (∃ (d : ℕ) (hpd : p + d < S.length), 0 < d ∧
        (∀ (j : ℕ) (hj : j < d), (termString S)[p + j]'(by simp; omega) = WithBot.some minChar) ∧
        (termString S)[p + d]'(by simp; omega) ≠ ⊥ ∧
        (termString S)[p + d]'(by simp; omega) ≠ WithBot.some minChar ∧
        (termString S)[p - 1]'(by simp; omega) ≠ WithBot.some minChar) ∨
      (termString S)[p]'(by simp; omega) = ⊥) :
    IsLMS S p := by
  refine ⟨hp0, hple, ?_, ?_⟩
  · -- Prove `IsSType S p`
    rcases hcond with ⟨d, hpd, hd, hrun, _, hne_min, _⟩ | hbot
    · -- First, `p + d - 1` is S-type because `S[p + d - 1] = minChar < S[p + d]`.
      have hlast_S : IsSType S (p + d - 1) := by
        rw [isSType_iff_lt_or_eq S (by omega)]
        left
        have hprev : (termString S)[p + d - 1]'(by simp; omega) = WithBot.some minChar := by
          have hidx : p + d - 1 = p + (d - 1) := by omega
          simp only [hidx]
          exact hrun (d - 1) (by omega)
        have hnext : (termString S)[p + d - 1 + 1]'(by simp; omega) =
            WithBot.some (S[p + d]'hpd) := by
          have hidx : p + d - 1 + 1 = p + d := by omega
          simp only [hidx]
          exact getElem_termString_lt S hpd
        rw [hprev, hnext]
        have hne_a : S[p + d]'hpd ≠ minChar := by
          intro hEq
          apply hne_min
          rw [getElem_termString_lt S hpd, hEq]
        exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne (hmin _) hne_a.symm)
      -- Backward induction across the equal-letter run `p, p + 1, …, p + d - 1`.
      have hback : ∀ t < d, IsSType S (p + (d - 1 - t)) := by
        intro t ht
        induction t with
        | zero =>
          have hEq : p + (d - 1 - 0) = p + d - 1 := by omega
          rwa [hEq]
        | succ t ih =>
          have hSnext : IsSType S (p + (d - 1 - t)) := ih (by omega)
          rw [isSType_iff_lt_or_eq S (by omega)]
          right
          have hidx : p + (d - 1 - (t + 1)) + 1 = p + (d - 1 - t) := by omega
          refine ⟨?_, by rwa [hidx]⟩
          rw [hrun (d - 1 - (t + 1)) (by omega)]
          simp only [hidx]
          exact (hrun (d - 1 - t) (by omega)).symm
      have h0 : p + (d - 1 - (d - 1)) = p := by omega
      simpa only [h0] using hback (d - 1) (by omega)
    · -- Sentinel case `S[p] = $`, hence `p = S.length`.
      have hpeq : p = S.length := by
        rcases hple.lt_or_eq with hlt | hEq
        · exact absurd hbot (getElem_termString_ne_bot S hlt)
        · exact hEq
      subst hpeq
      exact isSType_length S
  · -- Prove `IsLType S (p - 1)`
    rw [isLType_iff_gt_or_eq S (by omega)]
    left
    have hidx : p - 1 + 1 = p := by omega
    simp only [hidx]
    rcases hcond with ⟨d, hpd, hd, hrun, _, _, hprev_ne⟩ | hbot
    · have hp_eq : (termString S)[p]'(by simp; omega) = WithBot.some minChar := by
        simpa using hrun 0 hd
      have hprev_eq : (termString S)[p - 1]'(by simp; omega) =
          WithBot.some (S[p - 1]'(by omega)) := getElem_termString_lt S (by omega)
      rw [hp_eq, hprev_eq]
      have hne_a : S[p - 1]'(by omega) ≠ minChar := by
        intro hEq
        apply hprev_ne
        rw [hprev_eq, hEq]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne (hmin _) hne_a.symm)
    · rw [hbot, getElem_termString_lt S (by omega)]
      exact WithBot.bot_lt_coe _

/-- **Theorem 3 (DNA form)** (`main.tex:787-795`):
For a DNA string `S` over `{A, C, G, T}`, each position `p > 0` with either
`S[p] = A = S[p + 1] = ⋯ = S[p + d - 1]`, `S[p + d] ∉ {$, A}`, and `S[p - 1] ≠ A`,
or `S[p] = $`, is an LMS position. -/
theorem isLMS_of_dna_A_run_or_sentinel (S : List DNABase) {p : ℕ} (hp0 : 0 < p)
    (hple : p ≤ S.length)
    (hcond :
      (∃ (d : ℕ) (hpd : p + d < S.length), 0 < d ∧
        (∀ (j : ℕ) (hj : j < d),
          (termString S)[p + j]'(by simp; omega) = WithBot.some DNABase.A) ∧
        (termString S)[p + d]'(by simp; omega) ≠ ⊥ ∧
        (termString S)[p + d]'(by simp; omega) ≠ WithBot.some DNABase.A ∧
        (termString S)[p - 1]'(by simp; omega) ≠ WithBot.some DNABase.A) ∨
      (termString S)[p]'(by simp; omega) = ⊥) :
    IsLMS S p :=
  isLMS_of_minChar_run_or_sentinel S DNABase.A_le hp0 hple hcond

end SuffixTypes

section SizeBounds

variable {α : Type*}

/-- Position `p > 0` starts a maximal `minChar`-run of length `d ≥ h` (`d > 0`) terminated by a
character other than `minChar` and `$` (`main.tex:473`, `main.tex:788`, `main.tex:797`). -/
def IsMinRunStart (S : List α) (minChar : α) (h : ℕ) (p : ℕ) : Prop :=
  0 < p ∧ ∃ (d : ℕ) (hpd : p + d < S.length), h ≤ d ∧ 0 < d ∧
    (∀ (j : ℕ) (hj : j < d), S[p + j]'(by omega) = minChar) ∧
    S[p + d]'hpd ≠ minChar ∧
    S[p - 1]'(by omega) ≠ minChar

/-- All positions `0 ≤ p < S.length` starting a maximal `minChar`-run of length at least `h`
(including runs at `p = 0` or ending directly at `$`). -/
def IsAnyMaxMinRunStart (S : List α) (minChar : α) (h : ℕ) (p : ℕ) : Prop :=
  ∃ (hph : p + h ≤ S.length),
    (∀ (j : ℕ) (hj : j < h), S[p + j]'(by omega) = minChar) ∧
    (∀ (hp : 0 < p), S[p - 1]'(by omega) ≠ minChar)

/-- Finset of all SA-IS LMS positions of `S` (`main.tex:788`). -/
def lmsPositions [LinearOrder α] (S : List α) : Finset ℕ :=
  (Finset.range (S.length + 1)).filter (IsLMS S)

/-- Finset of positions contributing one character to the reduced problem `R` of `partDNA`
(every maximal `minChar`-run of length `≥ h` at `p > 0` not preceding `$`, plus the sentinel
position `n` when `n > 0`) (`main.tex:482`, `main.tex:797`). -/
noncomputable def reducedProblemPositions (S : List α) (minChar : α) (h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (S.length + 1)).filter fun p ↦
    IsMinRunStart S minChar h p ∨ (0 < p ∧ p = S.length)

/-- Finset of all maximal `minChar`-run starts of length at least `h` in `S` (`main.tex:515`). -/
noncomputable def allMinRunStarts (S : List α) (minChar : α) (h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range S.length).filter (IsAnyMaxMinRunStart S minChar h)

/-- Every reduced-problem position is an SA-IS LMS position (`main.tex:797`). -/
theorem reducedProblemPositions_subset_lmsPositions [LinearOrder α] (S : List α) {minChar : α}
    (hmin : ∀ c : α, minChar ≤ c) (h : ℕ) :
    reducedProblemPositions S minChar h ⊆ lmsPositions S := by
  classical
  intro p hp
  simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range] at hp
  simp only [lmsPositions, Finset.mem_filter, Finset.mem_range]
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with ⟨hp0, d, hpd, _, hd, hrun, hne_after, hne_before⟩ | ⟨hp0, rfl⟩
  · refine isLMS_of_minChar_run_or_sentinel S hmin hp0 (by omega) (Or.inl ?_)
    refine ⟨d, hpd, hd, fun j hj ↦ ?_, ?_, ?_, ?_⟩
    · rw [getElem_termString_lt S (by omega), hrun j hj]
    · exact getElem_termString_ne_bot S hpd
    · rw [getElem_termString_lt S hpd]
      exact fun heq ↦ hne_after (WithBot.coe_inj.mp heq)
    · rw [getElem_termString_lt S (by omega)]
      exact fun heq ↦ hne_before (WithBot.coe_inj.mp heq)
  · exact isLMS_of_minChar_run_or_sentinel S hmin hp0 le_rfl (Or.inr (getElem_termString_length S))

/-- **Appendix B size comparison** (`main.tex:797`):
The reduced problem size of `partDNA` is at most the number of LMS positions in SA-IS. -/
theorem card_reducedProblemPositions_le_card_lmsPositions [LinearOrder α] (S : List α)
    {minChar : α} (hmin : ∀ c : α, minChar ≤ c) (h : ℕ) :
    (reducedProblemPositions S minChar h).card ≤ (lmsPositions S).card :=
  Finset.card_le_card (reducedProblemPositions_subset_lmsPositions S hmin h)

/-- Any two distinct maximal `minChar`-runs of length `≥ h` are separated by strictly more than
`h` positions. -/
private theorem sep_of_isAnyMaxMinRunStart (S : List α) {minChar : α} {h p₁ p₂ : ℕ}
    (hp₁ : IsAnyMaxMinRunStart S minChar h p₁) (hp₂ : IsAnyMaxMinRunStart S minChar h p₂)
    (hlt : p₁ < p₂) : p₁ + h < p₂ := by
  rcases hp₁ with ⟨hph₁, hrun₁, _⟩
  rcases hp₂ with ⟨_, _, hprev₂⟩
  by_contra hle
  have h1 : p₂ - 1 - p₁ < h := by omega
  have h2 : p₁ + (p₂ - 1 - p₁) = p₂ - 1 := by omega
  have heq := hrun₁ (p₂ - 1 - p₁) h1
  simp only [h2] at heq
  exact hprev₂ (by omega) heq

/-- **Section 6 Step-1 run-count bound** (`main.tex:515`):
For `h ≥ 1`, a string `S` of length `n` contains at most `n / h` maximal `minChar`-runs of
length at least `h`. -/
theorem card_allMinRunStarts_le_div (S : List α) (minChar : α) {h : ℕ} (hh : 0 < h) :
    (allMinRunStarts S minChar h).card ≤ S.length / h := by
  classical
  have hmul : (allMinRunStarts S minChar h).card * h ≤ S.length := by
    let block : ℕ → Finset ℕ := fun p ↦ Finset.Ico p (p + h)
    have hdisj : Set.PairwiseDisjoint (allMinRunStarts S minChar h : Set ℕ) block := by
      intro p₁ hp₁ p₂ hp₂ hne
      simp only [Finset.mem_coe, allMinRunStarts, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [block, Finset.mem_Ico] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := sep_of_isAnyMaxMinRunStart S hp₁.2 hp₂.2 hlt; omega
      · have := sep_of_isAnyMaxMinRunStart S hp₂.2 hp₁.2 hgt; omega
    have hsub : (allMinRunStarts S minChar h).biUnion block ⊆ Finset.range S.length := by
      intro x hx
      simp only [Finset.mem_biUnion, block, Finset.mem_Ico] at hx
      rcases hx with ⟨p, hp, _, hxlt⟩
      simp only [allMinRunStarts, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_range]
      rcases hp.2 with ⟨hph, _, _⟩
      omega
    have hcard_union : ((allMinRunStarts S minChar h).biUnion block).card =
        (allMinRunStarts S minChar h).card * h := by
      rw [Finset.card_biUnion hdisj]
      simp [block]
    have hle := Finset.card_le_card hsub
    rw [hcard_union, Finset.card_range] at hle
    exact hle
  exact (Nat.le_div_iff_mul_le hh).mpr hmul

/-- **Section 6 reduced-problem size bound** (`main.tex:515`, `main.tex:519`):
For `h ≥ 1`, `|reducedProblemPositions S minChar h| ≤ n / h + 1`. -/
theorem card_reducedProblemPositions_le_div_add_one (S : List α) (minChar : α) {h : ℕ}
    (hh : 0 < h) :
    (reducedProblemPositions S minChar h).card ≤ S.length / h + 1 := by
  classical
  have hsub : reducedProblemPositions S minChar h ⊆
      insert S.length (allMinRunStarts S minChar h) := by
    intro p hp
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_insert, allMinRunStarts, Finset.mem_filter, Finset.mem_range]
    rcases hp.2 with ⟨hp0, d, hpd, hhd, hd, hrun, _, hprev⟩ | ⟨_, rfl⟩
    · right
      exact ⟨by omega, by omega, fun j hj ↦ hrun j (lt_of_lt_of_le hj hhd), fun _ ↦ hprev⟩
    · left; rfl
  calc
    (reducedProblemPositions S minChar h).card
      ≤ (insert S.length (allMinRunStarts S minChar h)).card := Finset.card_le_card hsub
    _ ≤ (allMinRunStarts S minChar h).card + 1 := Finset.card_insert_le _ _
    _ ≤ S.length / h + 1 := Nat.add_le_add_right (card_allMinRunStarts_le_div S minChar hh) 1

end SizeBounds

section ConcreteDNAWitness

open DNABase

/-- The paper's 30-base running DNA example `CAAAACAAACCGTAAAACAAACCGGAACAA`
(`main.tex:327`, `main.tex:465`). -/
def paperExampleDNA : List DNABase :=
  [C, A, A, A, A, C, A, A, A, C, C, G, T, A, A, A, A, C, A, A, A, C, C, G, G, A, A, C, A, A]

theorem length_paperExampleDNA : paperExampleDNA.length = 30 := by decide

/-- **Intended-domain DNA non-vacuity witness** on the paper's 30-base example (`h = 3`):
positions `1, 6, 13, 18, 30` are all LMS positions by Theorem 3, position `25` (`AA` before `C`)
is an additional LMS position not in the `h = 3` reduced problem, so the reduced problem is
strictly smaller (`5 < 6`) and satisfies `5 ≤ 30 / 3 + 1`. -/
theorem paperExampleDNA_lms_witness :
    paperExampleDNA.length = 30 ∧
      ({1, 6, 13, 18, 30} : Finset ℕ) ⊆ reducedProblemPositions paperExampleDNA A 3 ∧
      25 ∈ lmsPositions paperExampleDNA ∧
      25 ∉ reducedProblemPositions paperExampleDNA A 3 ∧
      (reducedProblemPositions paperExampleDNA A 3).card < (lmsPositions paperExampleDNA).card ∧
      (reducedProblemPositions paperExampleDNA A 3).card ≤ paperExampleDNA.length / 3 + 1 := by
  classical
  have h1 : 1 ∈ reducedProblemPositions paperExampleDNA A 3 := by
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, Or.inl ⟨by decide, 4, by decide, by decide, by decide, ?_, ?_, ?_⟩⟩
    · intro j hj
      interval_cases j <;> simp [paperExampleDNA]
    · decide
    · decide
  have h6 : 6 ∈ reducedProblemPositions paperExampleDNA A 3 := by
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, Or.inl ⟨by decide, 3, by decide, by decide, by decide, ?_, ?_, ?_⟩⟩
    · intro j hj
      interval_cases j <;> simp [paperExampleDNA]
    · decide
    · decide
  have h13 : 13 ∈ reducedProblemPositions paperExampleDNA A 3 := by
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, Or.inl ⟨by decide, 4, by decide, by decide, by decide, ?_, ?_, ?_⟩⟩
    · intro j hj
      interval_cases j <;> simp [paperExampleDNA]
    · decide
    · decide
  have h18 : 18 ∈ reducedProblemPositions paperExampleDNA A 3 := by
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, Or.inl ⟨by decide, 3, by decide, by decide, by decide, ?_, ?_, ?_⟩⟩
    · intro j hj
      interval_cases j <;> simp [paperExampleDNA]
    · decide
    · decide
  have h30 : 30 ∈ reducedProblemPositions paperExampleDNA A 3 := by
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range]
    exact ⟨by decide, Or.inr ⟨by decide, rfl⟩⟩
  have hsub : ({1, 6, 13, 18, 30} : Finset ℕ) ⊆ reducedProblemPositions paperExampleDNA A 3 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h25_lms : 25 ∈ lmsPositions paperExampleDNA := by
    simp only [lmsPositions, Finset.mem_filter, Finset.mem_range]
    refine ⟨by decide, isLMS_of_dna_A_run_or_sentinel paperExampleDNA (by decide) (by decide)
      (Or.inl ⟨2, by decide, by decide, ?_, ?_, ?_, ?_⟩)⟩
    · intro j hj
      interval_cases j <;> simp [getElem_termString_lt, paperExampleDNA]
    · exact getElem_termString_ne_bot paperExampleDNA (by decide)
    · rw [getElem_termString_lt paperExampleDNA (by decide)]
      decide
    · rw [getElem_termString_lt paperExampleDNA (by decide)]
      decide
  have h25_not : 25 ∉ reducedProblemPositions paperExampleDNA A 3 := by
    simp only [reducedProblemPositions, Finset.mem_filter, Finset.mem_range, not_and]
    intro _ h
    rcases h with ⟨_, d, hpd, hd3, _, hrun, _, _⟩ | ⟨_, h30'⟩
    · have h27 := hrun 2 (by omega)
      simp [paperExampleDNA] at h27
    · simp [paperExampleDNA] at h30'
  have hstrict :
      (reducedProblemPositions paperExampleDNA A 3).card < (lmsPositions paperExampleDNA).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨reducedProblemPositions_subset_lmsPositions paperExampleDNA DNABase.A_le 3, fun hEq ↦ ?_⟩)
    exact h25_not (hEq ▸ h25_lms)
  exact ⟨length_paperExampleDNA, hsub, h25_lms, h25_not, hstrict,
    card_reducedProblemPositions_le_div_add_one paperExampleDNA A (by decide)⟩

end ConcreteDNAWitness

end Papers.arxiv_2406_10610
