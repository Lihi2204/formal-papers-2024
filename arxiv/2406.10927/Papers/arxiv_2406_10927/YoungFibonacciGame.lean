module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, "Ungar Games on
   the Young-Fibonacci and the Shifted Staircase Lattices", arXiv:2406.10927,
   https://arxiv.org/abs/2406.10927. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10927.YoungFibonacciLattice

import Mathlib.Algebra.Ring.Parity

/-!
# Ungar Games on the Young-Fibonacci Lattice

This module characterizes and enumerates the Eeta wins of the Ungar game on the Young-Fibonacci
lattice `YF`, corresponding to the Young-Fibonacci main theorem and corollary in Sections 1 and 3 of
Yunseo Choi and Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the Shifted Staircase
Lattices"* (`arXiv:2406.10927v1`), under standard Lean axioms.

For `r ≥ 2`, an element `v ∈ yfRank r` is an Eeta win if and only if either
`v_{1:|v|-1} = 1⋯1` and `v` contains an even number of `1`s, or `v_{1:|v|-1} ≠ 1⋯1` and `v` has an
odd number of `1`s to the left of its leftmost `2`; consequently `|𝐄_r(YF)| = f_{r-2} + (-1)^r`.

## Main declarations

- `Papers.«arxiv-2406.10927».isEetaWin_yf_iff`: characterization of Eeta wins in `yfRank r` for
  `r ≥ 2`.
- `Papers.«arxiv-2406.10927».isEetaWin_yf_iff_exists_cons_one_atniss`,
  `Papers.«arxiv-2406.10927».eetaWinsRank_yf_eq_image`: bijection between `eetaWinsRank YF r` and
  `atnissWinsRank YF (r - 1)` for `r ≥ 3` via `YF.cons .one`.
- `Papers.«arxiv-2406.10927».ncard_eetaWinsRank_yf`,
  `Papers.«arxiv-2406.10927».ncard_eetaWinsRank_yf_eq_fib`: exact count
  `((eetaWinsRank YF r).ncard : ℤ) = combFib (r - 2) + (-1) ^ r` for `r ≥ 2`, together with
  rank-`0..5` evaluations matching the Hasse diagram of `YF` up to rank `5`.

## Source correspondence

- `bjourdoc.tex`, Section 1 (`\label{main1}`, lines 117–123;
  `\label{corollary1}`, lines 127–129) and Section 3 (`\label{proof1}`, `\label{fiblat}`,
  lines 162–236): Eeta-win characterization, Fibonacci enumeration, and Hasse diagram up to
  rank `5`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

private def isYFEetaPattern (v : YF) : Prop :=
  (v.subword 1 (v.length - 1) = YF.ones (v.length - 1) ∧ Even v.countOnes) ∨
    (v.subword 1 (v.length - 1) ≠ YF.ones (v.length - 1) ∧ Odd v.onesLeftOfFirstTwo)

private lemma subword_one_length_sub_one_cons (a : YFLetter) {w : YF} (hw : w ≠ ⊥) :
    (YF.cons a w).subword 1 ((YF.cons a w).length - 1) =
      YF.cons a (w.subword 1 (w.length - 1)) := by
  have hwne : w.toList ≠ [] := fun h ↦ hw (YF.ext h)
  rw [YF.subword_one_length_sub_one, YF.subword_one_length_sub_one, YF.toList_cons,
    List.dropLast_cons_of_ne_nil hwne, YF.cons_def]

private lemma dropLast_eq_ones_cons_one_iff {w : YF} (hw : w ≠ ⊥) :
    (YF.cons .one w).subword 1 ((YF.cons .one w).length - 1) =
      YF.ones ((YF.cons .one w).length - 1) ↔
      w.subword 1 (w.length - 1) = YF.ones (w.length - 1) := by
  have hwlen : 1 ≤ w.length := by
    rcases w with ⟨_ | ⟨b, t⟩⟩
    · exact absurd rfl hw
    · simp
  have hlen : (YF.cons .one w).length - 1 = (w.length - 1) + 1 := by
    rw [YF.length_cons]; omega
  rw [subword_one_length_sub_one_cons .one hw, hlen, YF.ones_succ, YF.cons_inj]
  simp

private lemma dropLast_cons_two_ne_ones {w : YF} (hw : w ≠ ⊥) :
    (YF.cons .two w).subword 1 ((YF.cons .two w).length - 1) ≠
      YF.ones ((YF.cons .two w).length - 1) := by
  have hwlen : 1 ≤ w.length := by
    rcases w with ⟨_ | ⟨b, t⟩⟩
    · exact absurd rfl hw
    · simp
  have hlen : (YF.cons .two w).length - 1 = (w.length - 1) + 1 := by
    rw [YF.length_cons]; omega
  rw [subword_one_length_sub_one_cons .two hw, hlen, YF.ones_succ]
  intro h
  exact absurd (YF.cons_inj.mp h).1 (by decide)

private lemma not_isYFEetaPattern_cons_two {w : YF} (hw : w ≠ ⊥) :
    ¬ isYFEetaPattern (YF.cons .two w) := by
  rintro (⟨h1, -⟩ | ⟨-, hodd⟩)
  · exact dropLast_cons_two_ne_ones hw h1
  · rw [YF.onesLeftOfFirstTwo_cons_two] at hodd
    exact Nat.not_odd_zero hodd

private lemma isYFEetaPattern_cons_one_iff {w : YF} (hw : w.rank ≥ 2) :
    isYFEetaPattern (YF.cons .one w) ↔ ¬ isYFEetaPattern w := by
  have hwne : w ≠ ⊥ := by
    intro hbot
    rw [hbot] at hw
    simp at hw
  by_cases hd : w.subword 1 (w.length - 1) = YF.ones (w.length - 1)
  · have hd1 : (YF.cons .one w).subword 1 ((YF.cons .one w).length - 1) =
        YF.ones ((YF.cons .one w).length - 1) :=
      (dropLast_eq_ones_cons_one_iff hwne).mpr hd
    simp only [isYFEetaPattern, hd, hd1, ne_eq, not_true_eq_false, false_and, or_false, true_and,
      YF.countOnes_cons_one, Nat.even_add_one]
  · have hd1 : (YF.cons .one w).subword 1 ((YF.cons .one w).length - 1) ≠
        YF.ones ((YF.cons .one w).length - 1) :=
      fun h ↦ hd ((dropLast_eq_ones_cons_one_iff hwne).mp h)
    simp only [isYFEetaPattern, hd, hd1, ne_eq, not_false_eq_true, false_and, true_and, false_or,
      YF.onesLeftOfFirstTwo_cons_one, Nat.odd_add_one]

private lemma isYFEetaPattern_or_cons_one {w : YF} (hw : w.rank ≥ 2) :
    isYFEetaPattern w ∨ isYFEetaPattern (YF.cons .one w) := by
  rw [isYFEetaPattern_cons_one_iff hw]
  exact em (isYFEetaPattern w)

private lemma tail_mem_ungarMoves_cons_two {w : YF} (hw : w ≠ ⊥) :
    w ∈ ungarMoves (YF.cons .two w) := by
  rcases w with ⟨_ | ⟨a, l⟩⟩
  · exact absurd rfl hw
  · cases a
    · have hcov1 : YF.cons .one (YF.cons .one ⟨l⟩) ⋖ YF.cons .two (YF.cons .one ⟨l⟩) :=
        yf_covBy_iff.mpr (yfStep_cons_two_iff.mpr (.inl rfl))
      have hcov2 : YF.cons .two ⟨l⟩ ⋖ YF.cons .two (YF.cons .one ⟨l⟩) :=
        yf_covBy_iff.mpr (yfStep_cons_two_iff.mpr
          (.inr ⟨⟨l⟩, rfl, yfStep_cons_one_iff.mpr rfl⟩))
      have hinf : YF.cons .two ⟨l⟩ ⊓ YF.cons .one (YF.cons .one ⟨l⟩) = YF.cons .one ⟨l⟩ := by
        apply le_antisymm
        · have hz := le_inf_iff.mp
            (le_rfl (a := YF.cons .two ⟨l⟩ ⊓ YF.cons .one (YF.cons .one ⟨l⟩)))
          rcases yf_le_cons_one_iff.mp hz.2 with heq | hle
          · have hcontra : YF.cons .one ⟨l⟩ ≤ ⟨l⟩ := yf_cons_le_cons_two_iff.mp (heq ▸ hz.1)
            have hr := YF.rank_mono hcontra
            simp at hr
          · exact hle
        · exact le_inf (yf_cons_le_cons_two_iff.mpr le_rfl) (YF.le_cons .one _)
      have hmem := inf_mem_ungarMoves_of_covBy hcov2 hcov1
      rwa [hinf] at hmem
    · have hcov1 : YF.cons .one (YF.cons .two ⟨l⟩) ⋖ YF.cons .two (YF.cons .two ⟨l⟩) :=
        yf_covBy_iff.mpr (yfStep_cons_two_iff.mpr (.inl rfl))
      have hcov2 : YF.cons .two (YF.cons .one ⟨l⟩) ⋖ YF.cons .two (YF.cons .two ⟨l⟩) :=
        yf_covBy_iff.mpr (yfStep_cons_two_iff.mpr
          (.inr ⟨YF.cons .one ⟨l⟩, rfl, yfStep_cons_two_iff.mpr (.inl rfl)⟩))
      have hinf : YF.cons .two (YF.cons .one ⟨l⟩) ⊓ YF.cons .one (YF.cons .two ⟨l⟩) =
          YF.cons .two ⟨l⟩ := by
        apply le_antisymm
        · have hz := le_inf_iff.mp
            (le_rfl (a := YF.cons .two (YF.cons .one ⟨l⟩) ⊓ YF.cons .one (YF.cons .two ⟨l⟩)))
          rcases yf_le_cons_one_iff.mp hz.2 with heq | hle
          · have hcontra : YF.cons .two ⟨l⟩ ≤ YF.cons .one ⟨l⟩ :=
              yf_cons_le_cons_two_iff.mp (heq ▸ hz.1)
            have hr := YF.rank_mono hcontra
            simp at hr
          · exact hle
        · exact le_inf (YF.cons_two_mono (YF.le_cons .one ⟨l⟩)) (YF.le_cons .one _)
      have hmem := inf_mem_ungarMoves_of_covBy hcov2 hcov1
      rwa [hinf] at hmem

/-- `⟨[]⟩` (rank `0`) is an Eeta win in `YF`. -/
theorem isEetaWin_yf_nil : IsEetaWin (⟨[]⟩ : YF) := isEetaWin_bot

/-- `⟨[.one]⟩` (rank `1`) is an Atniss win in `YF`. -/
theorem isAtnissWin_yf_one : IsAtnissWin (⟨[.one]⟩ : YF) := by
  have hcov : (⟨[]⟩ : YF) ⋖ ⟨[.one]⟩ := yf_covBy_iff.mpr (yfStep_cons_one_iff.mpr rfl)
  exact isAtnissWin_of_covBy_isEetaWin hcov isEetaWin_yf_nil

/-- `⟨[.one, .one]⟩` (rank `2`) is an Eeta win in `YF`. -/
theorem isEetaWin_yf_one_one : IsEetaWin (⟨[.one, .one]⟩ : YF) :=
  (isEetaWin_iff_of_lowerCovers_eq_singleton (lowerCovers_yf_cons_one ⟨[.one]⟩)).mpr
    isAtnissWin_yf_one

/-- `⟨[.two]⟩` (rank `2`) has singleton lower-cover set `{⟨[.one]⟩}` and is an Eeta win in `YF`. -/
theorem isEetaWin_yf_two : IsEetaWin (⟨[.two]⟩ : YF) := by
  have hlc : lowerCovers (⟨[.two]⟩ : YF) = {⟨[.one]⟩} := by
    ext u
    rw [mem_lowerCovers_iff, yf_covBy_iff, Set.mem_singleton_iff]
    change YFStep u (YF.cons .two ⟨[]⟩) ↔ u = ⟨[.one]⟩
    rw [yfStep_cons_two_iff]
    simp [not_yfStep_nil, YF.cons_def]
  exact (isEetaWin_iff_of_lowerCovers_eq_singleton hlc).mpr isAtnissWin_yf_one

/-- `⟨[.one, .one, .one]⟩` (rank `3`) is an Atniss win in `YF`. -/
theorem isAtnissWin_yf_one_one_one : IsAtnissWin (⟨[.one, .one, .one]⟩ : YF) :=
  isAtnissWin_of_covBy_isEetaWin
    (yf_covBy_iff.mpr (yfStep_cons_one_iff.mpr rfl)) isEetaWin_yf_one_one

/-- `⟨[.one, .two]⟩` (rank `3`) is an Atniss win in `YF`. -/
theorem isAtnissWin_yf_one_two : IsAtnissWin (⟨[.one, .two]⟩ : YF) :=
  isAtnissWin_of_covBy_isEetaWin
    (yf_covBy_iff.mpr (yfStep_cons_one_iff.mpr rfl)) isEetaWin_yf_two

/-- `⟨[.two, .one]⟩` (rank `3`) is an Atniss win in `YF`. -/
theorem isAtnissWin_yf_two_one : IsAtnissWin (⟨[.two, .one]⟩ : YF) := by
  have hcov : (⟨[.one, .one]⟩ : YF) ⋖ ⟨[.two, .one]⟩ :=
    yf_covBy_iff.mpr (yfStep_cons_two_iff.mpr (.inl rfl))
  exact isAtnissWin_of_covBy_isEetaWin hcov isEetaWin_yf_one_one

/-- Characterization of Eeta wins in the Young-Fibonacci lattice `YF`: for `r ≥ 2`, an element
`v ∈ yfRank r` is an Eeta win if and only if either `v_{1:|v|-1} = 1⋯1` and `v` has an even number
of `1`s, or `v_{1:|v|-1} ≠ 1⋯1` and `v` has an odd number of `1`s to the left of its leftmost `2`.
-/
theorem isEetaWin_yf_iff {r : ℕ} (hr : 2 ≤ r) {v : YF} (hv : v ∈ yfRank r) :
    IsEetaWin v ↔
      (v.subword 1 (v.length - 1) = YF.ones (v.length - 1) ∧ Even v.countOnes) ∨
        (v.subword 1 (v.length - 1) ≠ YF.ones (v.length - 1) ∧ Odd v.onesLeftOfFirstTwo) := by
  change IsEetaWin v ↔ isYFEetaPattern v
  induction r using Nat.strong_induction_on generalizing v with
  | ind r ih =>
    rw [mem_yfRank_iff] at hv
    by_cases hr2 : r = 2
    · subst hr2
      have hmem : v ∈ yfRankFinset 2 := mem_yfRankFinset_iff.mpr hv
      rw [yfRankFinset_two] at hmem
      have hcases : v = ⟨[.one, .one]⟩ ∨ v = ⟨[.two]⟩ := by simpa using hmem
      rcases hcases with rfl | rfl
      · exact iff_of_true isEetaWin_yf_one_one (.inl ⟨by decide, by decide⟩)
      · exact iff_of_true isEetaWin_yf_two (.inl ⟨by decide, by decide⟩)
    · by_cases hr3 : r = 3
      · subst hr3
        have hmem : v ∈ yfRankFinset 3 := mem_yfRankFinset_iff.mpr hv
        rw [yfRankFinset_three] at hmem
        have hcases : v = ⟨[.one, .one, .one]⟩ ∨ v = ⟨[.one, .two]⟩ ∨ v = ⟨[.two, .one]⟩ := by
          simpa [or_assoc] using hmem
        rcases hcases with rfl | rfl | rfl
        · refine iff_of_false (isAtnissWin_iff_not_isEetaWin.mp isAtnissWin_yf_one_one_one) ?_
          rintro (⟨-, hev⟩ | ⟨hne, -⟩)
          · exact absurd hev (by decide)
          · exact hne (by decide)
        · refine iff_of_false (isAtnissWin_iff_not_isEetaWin.mp isAtnissWin_yf_one_two) ?_
          rintro (⟨-, hev⟩ | ⟨hne, -⟩)
          · exact absurd hev (by decide)
          · exact hne (by decide)
        · refine iff_of_false (isAtnissWin_iff_not_isEetaWin.mp isAtnissWin_yf_two_one) ?_
          rintro (⟨heq, -⟩ | ⟨-, hodd⟩)
          · exact absurd heq (by decide)
          · exact absurd hodd (by decide)
      · have hr4 : 4 ≤ r := by omega
        rcases v with ⟨_ | ⟨a, l⟩⟩
        · simp at hv; omega
        · cases a
          · have hwr : (⟨l⟩ : YF).rank = r - 1 := by
              simp only [YF.rank_cons_mk, YFLetter.val_one] at hv
              omega
            have hw2 : 2 ≤ r - 1 := by omega
            have hstep : IsEetaWin (YF.cons .one ⟨l⟩) ↔ ¬ IsEetaWin (⟨l⟩ : YF) := by
              rw [isEetaWin_iff_of_lowerCovers_eq_singleton (lowerCovers_yf_cons_one ⟨l⟩),
                isAtnissWin_iff_not_isEetaWin]
            change IsEetaWin (YF.cons .one ⟨l⟩) ↔ isYFEetaPattern (YF.cons .one ⟨l⟩)
            rw [hstep, ih (r - 1) (by omega) hw2 (mem_yfRank_iff.mpr hwr),
              isYFEetaPattern_cons_one_iff (by omega)]
          · have hwr : (⟨l⟩ : YF).rank = r - 2 := by
              simp only [YF.rank_cons_mk, YFLetter.val_two] at hv
              omega
            have hwne : (⟨l⟩ : YF) ≠ ⊥ := by
              intro hbot
              rw [hbot] at hwr
              simp at hwr
              omega
            change IsEetaWin (YF.cons .two ⟨l⟩) ↔ isYFEetaPattern (YF.cons .two ⟨l⟩)
            refine iff_of_false ?_ (not_isYFEetaPattern_cons_two hwne)
            rw [isEetaWin_iff_not_isAtnissWin, not_not]
            have ih_w : IsEetaWin (⟨l⟩ : YF) ↔ isYFEetaPattern ⟨l⟩ :=
              ih (r - 2) (by omega) (by omega) (mem_yfRank_iff.mpr hwr)
            have h1wr : (YF.cons .one ⟨l⟩).rank = r - 1 := by
              rw [YF.rank_cons, YFLetter.val_one, hwr]; omega
            have ih_1w : IsEetaWin (YF.cons .one ⟨l⟩) ↔ isYFEetaPattern (YF.cons .one ⟨l⟩) :=
              ih (r - 1) (by omega) (by omega) (mem_yfRank_iff.mpr h1wr)
            rcases isYFEetaPattern_or_cons_one (w := ⟨l⟩) (by omega) with hspec | hspec1
            · refine isAtnissWin_of_mem_ungarMoves_ne_isEetaWin
                (tail_mem_ungarMoves_cons_two hwne) ?_ (ih_w.mpr hspec)
              intro heq
              have hrk := congrArg YF.rank heq
              simp at hrk
            · have hcov : YF.cons .one ⟨l⟩ ⋖ YF.cons .two ⟨l⟩ :=
                yf_covBy_iff.mpr (yfStep_cons_two_iff.mpr (.inl rfl))
              exact isAtnissWin_of_covBy_isEetaWin hcov (ih_1w.mpr hspec1)

/-- For `r ≥ 3`, an element `v ∈ yfRank r` is an Eeta win if and only if `v = YF.cons .one w` for
some rank-`(r - 1)` Atniss win `w ∈ atnissWinsRank YF (r - 1)`. -/
theorem isEetaWin_yf_iff_exists_cons_one_atniss {r : ℕ} (hr : 3 ≤ r) {v : YF}
    (hv : v ∈ yfRank r) :
    IsEetaWin v ↔ ∃ w ∈ atnissWinsRank YF (r - 1), v = YF.cons .one w := by
  rw [mem_yfRank_iff] at hv
  constructor
  · intro he
    rcases v with ⟨_ | ⟨a, l⟩⟩
    · simp at hv; omega
    · cases a
      · refine ⟨⟨l⟩, ?_, rfl⟩
        rw [mem_atnissWinsRank_iff, grade_yf]
        have hlr : (⟨l⟩ : YF).rank = r - 1 := by
          simp only [YF.rank_cons_mk, YFLetter.val_one] at hv; omega
        refine ⟨hlr, ?_⟩
        exact (isEetaWin_iff_of_lowerCovers_eq_singleton (lowerCovers_yf_cons_one ⟨l⟩)).mp he
      · have hspec : isYFEetaPattern (YF.cons .two ⟨l⟩) :=
          (isEetaWin_yf_iff (by omega) (mem_yfRank_iff.mpr hv)).mp he
        have hlne : (⟨l⟩ : YF) ≠ ⊥ := by
          intro hbot
          have hnil : l = [] := YF.ext_iff.mp hbot
          subst hnil
          simp at hv
          omega
        exact absurd hspec (not_isYFEetaPattern_cons_two hlne)
  · rintro ⟨w, hw, rfl⟩
    rw [mem_atnissWinsRank_iff] at hw
    exact (isEetaWin_iff_of_lowerCovers_eq_singleton (lowerCovers_yf_cons_one w)).mpr hw.2

/-- For `r ≥ 3`, `eetaWinsRank YF r` is the image of `atnissWinsRank YF (r - 1)` under
`YF.cons .one`. -/
theorem eetaWinsRank_yf_eq_image {r : ℕ} (hr : 3 ≤ r) :
    eetaWinsRank YF r = (YF.cons .one) '' atnissWinsRank YF (r - 1) := by
  ext v
  simp only [mem_eetaWinsRank_iff, grade_yf, Set.mem_image, mem_atnissWinsRank_iff]
  constructor
  · rintro ⟨hvr, he⟩
    obtain ⟨w, hw, rfl⟩ :=
      (isEetaWin_yf_iff_exists_cons_one_atniss hr (mem_yfRank_iff.mpr hvr)).mp he
    rw [mem_atnissWinsRank_iff, grade_yf] at hw
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, ⟨hwr, ha⟩, rfl⟩
    refine ⟨by rw [YF.rank_cons, YFLetter.val_one, hwr]; omega, ?_⟩
    exact (isEetaWin_iff_of_lowerCovers_eq_singleton (lowerCovers_yf_cons_one w)).mpr ha

/-- Exact count of Eeta wins of rank `r ≥ 2` in the Young-Fibonacci lattice `YF`:
`((eetaWinsRank YF r).ncard : ℤ) = combFib (r - 2) + (-1) ^ r`. -/
theorem ncard_eetaWinsRank_yf {r : ℕ} (hr : 2 ≤ r) :
    ((eetaWinsRank YF r).ncard : ℤ) = (combFib (r - 2) : ℤ) + (-1 : ℤ) ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero =>
    have hset : eetaWinsRank YF 2 = {⟨[.one, .one]⟩, ⟨[.two]⟩} := by
      ext v
      rw [mem_eetaWinsRank_iff, grade_yf, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hv, -⟩
        have hmem : v ∈ yfRankFinset 2 := mem_yfRankFinset_iff.mpr hv
        rw [yfRankFinset_two] at hmem
        simpa using hmem
      · rintro (rfl | rfl)
        · exact ⟨rfl, isEetaWin_yf_one_one⟩
        · exact ⟨rfl, isEetaWin_yf_two⟩
    change ((eetaWinsRank YF 2).ncard : ℤ) = (combFib 0 : ℤ) + (-1 : ℤ) ^ 2
    rw [hset, Set.ncard_pair (by decide), combFib_zero]
    norm_num
  | succ d ih =>
    have h3 : 3 ≤ 2 + (d + 1) := by omega
    rw [eetaWinsRank_yf_eq_image h3,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ (YF.cons_inj.mp h).2)]
    have hfin : {v : YF | grade ℕ v = 2 + d}.Finite := by
      rw [← yfRank_eq_setOf_grade]
      exact finite_yfRank (2 + d)
    have hpart := ncard_atnissWinsRank_add_ncard_eetaWinsRank (L := YF) (n := 2 + d) hfin
    rw [← yfRank_eq_setOf_grade, ncard_yfRank] at hpart
    have hsub : 2 + (d + 1) - 1 = 2 + d := by omega
    rw [hsub]
    have hcast : ((atnissWinsRank YF (2 + d)).ncard : ℤ) =
        (combFib (2 + d) : ℤ) - ((eetaWinsRank YF (2 + d)).ncard : ℤ) := by
      omega
    rw [hcast, ih]
    have hfib : combFib (2 + d) = combFib (d + 1) + combFib d := by
      simpa [Nat.add_comm] using combFib_add_two d
    have hsub2 : 2 + d - 2 = d := by omega
    have hsub3 : 2 + (d + 1) - 2 = d + 1 := by omega
    have hexp : 2 + (d + 1) = (2 + d) + 1 := by omega
    rw [hsub2, hsub3, hfib, hexp, pow_succ]
    push_cast
    ring

/-- Standard `Nat.fib`-indexed version of `ncard_eetaWinsRank_yf`: for `r ≥ 2`,
`((eetaWinsRank YF r).ncard : ℤ) = Nat.fib (r - 1) + (-1) ^ r`. -/
theorem ncard_eetaWinsRank_yf_eq_fib {r : ℕ} (hr : 2 ≤ r) :
    ((eetaWinsRank YF r).ncard : ℤ) = (Nat.fib (r - 1) : ℤ) + (-1 : ℤ) ^ r := by
  have hsub : r - 2 + 1 = r - 1 := by omega
  rw [ncard_eetaWinsRank_yf hr, combFib_def, hsub]

/-- At rank `2`, `(eetaWinsRank YF 2).ncard = 2` (`11` and `2`). -/
theorem ncard_eetaWinsRank_yf_two : (eetaWinsRank YF 2).ncard = 2 := by
  have h := ncard_eetaWinsRank_yf_eq_fib (r := 2) (by decide)
  have hf : Nat.fib 1 = 1 := rfl
  norm_num [hf] at h
  exact_mod_cast h

/-- At rank `3`, `(eetaWinsRank YF 3).ncard = 0` (`111`, `12`, and `21` are all Atniss wins). -/
theorem ncard_eetaWinsRank_yf_three : (eetaWinsRank YF 3).ncard = 0 := by
  have h := ncard_eetaWinsRank_yf_eq_fib (r := 3) (by decide)
  have hf : Nat.fib 2 = 1 := rfl
  have h1 : (Nat.fib (3 - 1) : ℤ) + (-1 : ℤ) ^ 3 = 0 := by norm_num [hf]
  rw [h1] at h
  omega

/-- At rank `4`, `(eetaWinsRank YF 4).ncard = 3` (`1111`, `112`, and `121`). -/
theorem ncard_eetaWinsRank_yf_four : (eetaWinsRank YF 4).ncard = 3 := by
  have h := ncard_eetaWinsRank_yf_eq_fib (r := 4) (by decide)
  have hf : Nat.fib 3 = 2 := rfl
  norm_num [hf] at h
  exact_mod_cast h

/-- At rank `5`, `(eetaWinsRank YF 5).ncard = 2` (`1211` and `122`). -/
theorem ncard_eetaWinsRank_yf_five : (eetaWinsRank YF 5).ncard = 2 := by
  have h := ncard_eetaWinsRank_yf_eq_fib (r := 5) (by decide)
  have hf : Nat.fib 4 = 3 := rfl
  norm_num [hf] at h
  exact_mod_cast h

/-- Concrete rank-`5` benchmark: `1211` belongs to `eetaWinsRank YF 5`. -/
theorem mem_eetaWinsRank_yf_1211 : ⟨[.one, .two, .one, .one]⟩ ∈ eetaWinsRank YF 5 := by
  rw [mem_eetaWinsRank_iff, grade_yf]
  refine ⟨by decide, ?_⟩
  rw [isEetaWin_yf_iff (r := 5) (by decide) (mem_yfRank_iff.mpr (by decide))]
  exact .inr ⟨by decide, by decide⟩

/-- Concrete rank-`4` benchmark: `211` belongs to `atnissWinsRank YF 4`. -/
theorem mem_atnissWinsRank_yf_211 : ⟨[.two, .one, .one]⟩ ∈ atnissWinsRank YF 4 := by
  rw [mem_atnissWinsRank_iff, grade_yf, isAtnissWin_iff_not_isEetaWin]
  refine ⟨by decide, ?_⟩
  rw [isEetaWin_yf_iff (r := 4) (by decide) (mem_yfRank_iff.mpr (by decide))]
  rintro (⟨heq, -⟩ | ⟨-, hodd⟩)
  · exact absurd heq (by decide)
  · exact absurd hodd (by decide)

end Papers.arxiv_2406_10927
