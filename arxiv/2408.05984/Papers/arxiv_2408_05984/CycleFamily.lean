module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Dun Qiu, "On a family of
   universal cycles for multi-dimensional permutations", arXiv:2408.05984,
   https://arxiv.org/abs/2408.05984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05984.GreedyUniversalCycle
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Row-Complement Family of Universal Cycles for Multi-Dimensional Permutations

This module formalizes Remark 2.7 and the accompanying $U_{3;3}$
illustrations and non-universal-cycle counterexamples from Section 2 of Sergey Kitaev and Dun Qiu,
*"On a family of universal cycles for multi-dimensional permutations"* (`arXiv:2408.05984`), under
standard Lean axioms:

1. **Row-complementation and preservation of universal cycles (Section 2, Remark 2.7)**:
   `WordMatrix.rowComplement U mask` complements the rows of an $r \times L$ word matrix `U`
   selected by `mask : Fin r → Bool` by replacing each standardized rank $x \in \{0, \dots, L - 1\}$
   with $(L - 1) - x$ (swapping the smallest letter with the largest letter, the second smallest
   with the second largest, and so on). We prove that row-complementation preserves row distinctness
   (`WordMatrix.hasDistinctRows_rowComplement`), acts on cyclic $n$-window reduced forms by
   left-multiplying selected rows by `Fin.revPerm` (`WordMatrix.red_cyclicWindow_rowComplement`),
   and preserves the universal cycle property (`IsMultiDimPermUniversalCycle.rowComplement`).
2. **Cardinality $2^{d-1}$ of the greedy u-cycle family (Section 2, Remark 2.7)**:
   For $d \ge 2$ and $n \ge 2$, $L = (n!)^{d-1}$ is even, so $(L - 1) - x \ne x$ for every
   $x < L$. Consequently, the $2^{d-1}$ row-complements of any row-distinct $(d - 1) \times L$ word
   matrix already have pairwise distinct prefixes of length $n - 1$
   (`rowComplement_prefix_injective`), yielding $2^{d-1}$ distinct universal cycles when applied to
   `greedyCycle d n hn` (`rowComplement_greedyCycle_injective`, `card_greedyCycleFamily`).
3. **Explicit $U_{3;3}$ illustration and negative witnesses for row reversal and cyclic shift**:
   We verify the explicit $2 \times 36$ universal cycle $U_{3;3}$ from Section 2
   (`exampleUCycle33_isUniversalCycle`), confirm that complementing its second row yields the
   explicit matrix displayed after Remark 2.7 (`exampleUCycle33_rowComplement_snd`), and prove that
   reversing row 1 (`exampleUCycle33_rowReverse_not_ucycle`) or cyclically shifting row 1 by 1
   (`exampleUCycle33_rowCyclicShift_not_ucycle`) fails to produce a universal cycle for
   $3$-dimensional $3$-permutations.

## Main declarations

- `WordMatrix.rowComplement`, `WordMatrix.hasDistinctRows_rowComplement`,
  `WordMatrix.red_cyclicWindow_rowComplement`, `IsMultiDimPermUniversalCycle.rowComplement`
- `rowComplement_prefix_injective`, `rowComplement_greedyCycle_injective`, `card_greedyCycleFamily`
- `exampleUCycle33`, `exampleUCycle33ComplementSnd`, `exampleUCycle33_isUniversalCycle`,
  `exampleUCycle33_rowComplement_snd`
- `WordMatrix.rowReverse`, `WordMatrix.rowCyclicShift`,
  `exampleUCycle33_rowReverse_not_ucycle`, `exampleUCycle33_rowCyclicShift_not_ucycle`
-/

@[expose] public section

namespace Papers.arxiv_2408_05984

open Finset Function

section RowComplementAndUniversalCycles

/-- Complement the rows of an $r \times L$ word matrix `U` selected by `mask : Fin r → Bool`,
replacing each standardized entry $x \in \{0, \dots, L - 1\}$ in a selected row by $(L - 1) - x$
and leaving unselected rows in standardized form. -/
def WordMatrix.rowComplement {r L : ℕ} (U : WordMatrix r L ℕ) (mask : Fin r → Bool) :
    WordMatrix r L ℕ :=
  fun j c ↦ if mask j then (L - 1) - (U.red j c).1 else (U.red j c).1

lemma WordMatrix.rowComplement_def {r L : ℕ} (U : WordMatrix r L ℕ) (mask : Fin r → Bool) :
    U.rowComplement mask =
      fun j c ↦ if mask j then (L - 1) - (U.red j c).1 else (U.red j c).1 := rfl

@[simp, grind =]
theorem WordMatrix.rowComplement_apply {r L : ℕ} (U : WordMatrix r L ℕ) (mask : Fin r → Bool)
    (j : Fin r) (c : Fin L) :
    U.rowComplement mask j c = if mask j then (L - 1) - (U.red j c).1 else (U.red j c).1 := rfl

/-- Row-complementation preserves the property of having distinct elements in each row. -/
theorem WordMatrix.hasDistinctRows_rowComplement {r L : ℕ} {U : WordMatrix r L ℕ}
    (hU : U.HasDistinctRows) (mask : Fin r → Bool) :
    (U.rowComplement mask).HasDistinctRows := by
  intro j c₁ c₂ heq
  by_contra hne
  have hlt_or : U j c₁ < U j c₂ ∨ U j c₂ < U j c₁ :=
    lt_or_gt_of_ne fun hval ↦ hne (hU j hval)
  rcases hlt_or with h12 | h21
  · have hr : (U.red j c₁).1 < (U.red j c₂).1 :=
      (WordMatrix.red_apply_lt_iff_of_injective (hU j) c₁ c₂).mpr h12
    have hb₁ := (U.red j c₁).2
    have hb₂ := (U.red j c₂).2
    simp only [WordMatrix.rowComplement_apply] at heq
    split_ifs at heq with hm <;> omega
  · have hr : (U.red j c₂).1 < (U.red j c₁).1 :=
      (WordMatrix.red_apply_lt_iff_of_injective (hU j) c₂ c₁).mpr h21
    have hb₁ := (U.red j c₁).2
    have hb₂ := (U.red j c₂).2
    simp only [WordMatrix.rowComplement_apply] at heq
    split_ifs at heq with hm <;> omega

/-- When row `j` of `U` has distinct elements, the standardized value `(U.red j c).1` equals the
number of entries in row `j` strictly smaller than `U j c`. -/
theorem WordMatrix.red_val_eq_card_lt {r L : ℕ} {U : WordMatrix r L ℕ}
    (hU : U.HasDistinctRows) (j : Fin r) (c : Fin L) :
    (U.red j c).1 = #{c' : Fin L | U j c' < U j c} := by
  have hfilt : (Finset.univ.filter fun c' : Fin L ↦ U j c' < U j c) =
      Finset.univ.image (fun t : Fin (U.red j c).1 ↦ (U.red j).symm ⟨t.1, by omega⟩) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← WordMatrix.red_apply_lt_iff_of_injective (hU j)]
    refine ⟨fun hlt ↦ ⟨⟨(U.red j c').1, hlt⟩, (U.red j).symm_apply_apply c'⟩, ?_⟩
    rintro ⟨t, rfl⟩
    simp only [Equiv.apply_symm_apply]
    exact t.2
  rw [hfilt, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val ((U.red j).symm.injective h))),
    Finset.card_univ, Fintype.card_fin]

/-- Complementing rows of a row-distinct word matrix `U` acts on the reduced form of every cyclic
$n$-window (for `n ≤ L`) by left-multiplying each complemented row by `Fin.revPerm`. -/
theorem WordMatrix.red_cyclicWindow_rowComplement {d n L : ℕ} (hL : 0 < L) (hnL : n ≤ L)
    {U : WordMatrix (d - 1) L ℕ} (hU : U.HasDistinctRows) (mask : Fin (d - 1) → Bool) (k : ℕ) :
    ((U.rowComplement mask).cyclicWindow k n hL).red =
      fun j ↦ if mask j then Fin.revPerm * ((U.cyclicWindow k n hL).red j)
              else (U.cyclicWindow k n hL).red j := by
  have hc_inj : ∀ i₁ i₂ : Fin n,
      (⟨(k + i₁.1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
        ⟨(k + i₂.1) % L, Nat.mod_lt _ hL⟩ → i₁ = i₂ := by
    intro i₁ i₂ h
    have hmod : k + i₁.1 ≡ k + i₂.1 [MOD L] := congrArg Fin.val h
    have hmod' : i₁.1 ≡ i₂.1 [MOD L] := Nat.ModEq.add_left_cancel' k hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
    exact Fin.ext hmod'
  have hwinU : (U.cyclicWindow k n hL).HasDistinctRows :=
    fun j i₁ i₂ h ↦ hc_inj i₁ i₂ (hU j h)
  have hwinC : ((U.rowComplement mask).cyclicWindow k n hL).HasDistinctRows :=
    fun j i₁ i₂ h ↦ hc_inj i₁ i₂ (U.hasDistinctRows_rowComplement hU mask j h)
  symm
  apply WordMatrix.eq_red_of_lt_iff
  intro j i₁ i₂
  have hnot_tie :
      ¬ ((U.rowComplement mask).cyclicWindow k n hL j i₁ =
          (U.rowComplement mask).cyclicWindow k n hL j i₂ ∧ i₁ < i₂) :=
    fun ⟨heq, hlt⟩ ↦ absurd (hwinC j heq) hlt.ne
  rw [or_iff_left hnot_tie]
  let c₁ : Fin L := ⟨(k + i₁.1) % L, Nat.mod_lt _ hL⟩
  let c₂ : Fin L := ⟨(k + i₂.1) % L, Nat.mod_lt _ hL⟩
  by_cases hm : mask j
  · simp only [hm, ↓reduceIte, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
      WordMatrix.red_apply_lt_iff_of_injective (hwinU j), WordMatrix.cyclicWindow_apply,
      WordMatrix.rowComplement_apply]
    change U j c₂ < U j c₁ ↔ (L - 1) - (U.red j c₁).1 < (L - 1) - (U.red j c₂).1
    rw [← WordMatrix.red_apply_lt_iff_of_injective (hU j) c₂ c₁]
    have hb₁ := (U.red j c₁).2
    have hb₂ := (U.red j c₂).2
    change (U.red j c₂).1 < (U.red j c₁).1 ↔ (L - 1) - (U.red j c₁).1 < (L - 1) - (U.red j c₂).1
    omega
  · simp only [hm, Bool.false_eq_true, ↓reduceIte,
      WordMatrix.red_apply_lt_iff_of_injective (hwinU j), WordMatrix.cyclicWindow_apply,
      WordMatrix.rowComplement_apply]
    change U j c₁ < U j c₂ ↔ (U.red j c₁).1 < (U.red j c₂).1
    exact (WordMatrix.red_apply_lt_iff_of_injective (hU j) c₁ c₂).symm

/-- **Remark 2.7 (Row-complementation preserves universal cycles)**: complementing any subset of
rows of a universal cycle `U` for $d$-dimensional $n$-permutations yields another universal cycle
for $d$-dimensional $n$-permutations. -/
theorem IsMultiDimPermUniversalCycle.rowComplement {d n L : ℕ} {U : WordMatrix (d - 1) L ℕ}
    (hU : IsMultiDimPermUniversalCycle d n U) (mask : Fin (d - 1) → Bool) :
    IsMultiDimPermUniversalCycle d n (U.rowComplement mask) := by
  obtain ⟨hL, hdist, hbij⟩ := hU
  refine ⟨hL, U.hasDistinctRows_rowComplement hdist mask, ?_⟩
  have hL_pos : 0 < L := by
    have := Nat.factorial_pos n
    exact hL ▸ Nat.pow_pos this
  by_cases hd : 2 ≤ d
  · have hnL : n ≤ L := by
      calc n ≤ n.factorial := Nat.self_le_factorial n
        _ = (n.factorial) ^ 1 := (pow_one _).symm
        _ ≤ (n.factorial) ^ (d - 1) := Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)
        _ = L := hL.symm
    let act (P : MultiDimPerm d n) : MultiDimPerm d n :=
      fun j ↦ if mask j then Fin.revPerm * P j else P j
    have hact_inv : Function.Involutive act := by
      intro P
      funext j
      dsimp only [act]
      split_ifs with hm
      · ext x
        simp
      · rfl
    have hcomp :
        (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
          ((U.rowComplement mask).cyclicWindow k.1 n hL_pos).red) =
        act ∘ (fun k : Fin ((n.factorial) ^ (d - 1)) ↦ (U.cyclicWindow k.1 n hL_pos).red) := by
      funext k
      exact WordMatrix.red_cyclicWindow_rowComplement hL_pos hnL hdist mask k.1
    rw [hcomp]
    exact hact_inv.bijective.comp hbij
  · have hd0 : d - 1 = 0 := by omega
    have hfun :
        (fun k : Fin ((n.factorial) ^ (d - 1)) ↦
          ((U.rowComplement mask).cyclicWindow k.1 n hL_pos).red) =
        (fun k : Fin ((n.factorial) ^ (d - 1)) ↦ (U.cyclicWindow k.1 n hL_pos).red) := by
      funext k j
      exact Fin.elim0 (hd0 ▸ j)
    rw [hfun]
    exact hbij

end RowComplementAndUniversalCycles

section GreedyCycleFamilyCardinality

/-- For $d \ge 2$ and $n \ge 2$, the $2^{d-1}$ row-complements of any row-distinct
$(d - 1) \times (n!)^{d-1}$ word matrix already have pairwise distinct prefixes of length
$n - 1$. -/
theorem rowComplement_prefix_injective {d n L : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hL : L = (n.factorial) ^ (d - 1)) {U : WordMatrix (d - 1) L ℕ} (hU : U.HasDistinctRows) :
    Function.Injective
      (fun mask : Fin (d - 1) → Bool ↦
        (U.rowComplement mask).window 0 (n - 1)
          (by
            have hn_le : n ≤ (n.factorial) ^ (d - 1) := by
              calc n ≤ n.factorial := Nat.self_le_factorial n
                _ = (n.factorial) ^ 1 := (pow_one _).symm
                _ ≤ (n.factorial) ^ (d - 1) :=
                  Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)
            omega)) := by
  intro mask₁ mask₂ h
  have h2L : 2 ∣ L := by
    rw [hL]
    exact dvd_pow (Nat.dvd_factorial (by omega) hn) (by omega)
  obtain ⟨m, hmL⟩ := h2L
  funext j
  let c₀ : Fin L := ⟨0, by
    have := Nat.pow_pos (Nat.factorial_pos n) (n := d - 1)
    omega⟩
  have hcol := congrFun (congrFun h j) ⟨0, by omega⟩
  simp only [WordMatrix.window_apply, WordMatrix.rowComplement_apply, Nat.zero_add] at hcol
  have hrank := WordMatrix.red_val_eq_card_lt hU j c₀
  have hltL : (U.red j c₀).1 < L := (U.red j c₀).2
  cases h1 : mask₁ j <;> cases h2 : mask₂ j
  · rfl
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcol
    omega
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcol
    omega
  · rfl

/-- Applying all $2^{d-1}$ row-complement masks to the greedy universal cycle `greedyCycle d n hn`
produces pairwise distinct matrices. -/
theorem rowComplement_greedyCycle_injective {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    Function.Injective
      (fun mask : Fin (d - 1) → Bool ↦ (greedyCycle d n hn).rowComplement mask) := by
  intro mask₁ mask₂ h
  apply rowComplement_prefix_injective hd hn rfl (greedyCycle_hasDistinctRows d n hn)
  exact congrArg
    (fun M : WordMatrix (d - 1) ((n.factorial) ^ (d - 1)) ℕ ↦
      M.window 0 (n - 1)
        (by
          have hn_le : n ≤ (n.factorial) ^ (d - 1) := by
            calc n ≤ n.factorial := Nat.self_le_factorial n
              _ = (n.factorial) ^ 1 := (pow_one _).symm
              _ ≤ (n.factorial) ^ (d - 1) :=
                Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega)
          omega)) h

/-- **Remark 2.7 (Family of $2^{d-1}$ universal cycles)**: for every $d \ge 2$ and $n \ge 2$,
row-complementation generates $2^{d-1}$ distinct universal cycles for $d$-dimensional
$n$-permutations from `greedyCycle d n hn`. -/
theorem card_greedyCycleFamily {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (Finset.univ.image
      (fun mask : Fin (d - 1) → Bool ↦ (greedyCycle d n hn).rowComplement mask)).card =
      2 ^ (d - 1) := by
  rw [Finset.card_image_of_injective _ (rowComplement_greedyCycle_injective hd hn),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end GreedyCycleFamilyCardinality

section ConcreteComplementIllustrationAndCounterexamples

/-- The explicit $2 \times 36$ universal cycle $U_{3;3}$ for $3$-dimensional $3$-permutations
displayed in Section 2 of the paper. -/
def exampleUCycle33 : WordMatrix 2 36 ℕ :=
  ![![35, 36, 34, 33, 32, 31, 30, 26, 29, 25, 28, 24, 27, 23, 3, 22, 2, 21,
      1, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 18, 19, 20],
    ![35, 36, 34, 2, 3, 1, 33, 32, 31, 4, 6, 5, 7, 9, 30, 8, 11, 10,
      28, 29, 27, 26, 12, 14, 13, 16, 25, 15, 18, 17, 23, 24, 22, 19, 21, 20]]

/-- The explicit $2 \times 36$ universal cycle obtained by complementing the second row of
$U_{3;3}$, displayed after Remark 2.7 in Section 2 of the paper. -/
def exampleUCycle33ComplementSnd : WordMatrix 2 36 ℕ :=
  ![![35, 36, 34, 33, 32, 31, 30, 26, 29, 25, 28, 24, 27, 23, 3, 22, 2, 21,
      1, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 16, 17, 18, 19, 20],
    ![2, 1, 3, 35, 34, 36, 4, 5, 6, 33, 31, 32, 30, 28, 7, 29, 26, 27,
      9, 8, 10, 11, 25, 23, 24, 21, 12, 22, 19, 20, 14, 13, 15, 18, 16, 17]]

private lemma exampleUCycle33_hasDistinctRows : exampleUCycle33.HasDistinctRows := by
  rw [WordMatrix.hasDistinctRows_iff]
  decide

private lemma exampleUCycle33_cyclicWindow_hasDistinctRows (k : ℕ) :
    (exampleUCycle33.cyclicWindow k 3 (by decide)).HasDistinctRows := by
  intro j i₁ i₂ h
  have hcol :
      (⟨(k + i₁.1) % 36, Nat.mod_lt _ (by decide)⟩ : Fin 36) =
        ⟨(k + i₂.1) % 36, Nat.mod_lt _ (by decide)⟩ :=
    exampleUCycle33_hasDistinctRows j h
  have hmod : k + i₁.1 ≡ k + i₂.1 [MOD 36] := congrArg Fin.val hcol
  have hmod' : i₁.1 ≡ i₂.1 [MOD 36] := Nat.ModEq.add_left_cancel' k hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
  exact Fin.ext hmod'

private lemma exampleUCycle33_orderIso_inj :
    ∀ k₁ k₂ : Fin 36,
      (∀ (j : Fin 2) (i₁ i₂ : Fin 3),
        exampleUCycle33.cyclicWindow k₁.1 3 (by decide) j i₁ <
          exampleUCycle33.cyclicWindow k₁.1 3 (by decide) j i₂ ↔
        exampleUCycle33.cyclicWindow k₂.1 3 (by decide) j i₁ <
          exampleUCycle33.cyclicWindow k₂.1 3 (by decide) j i₂) →
      k₁ = k₂ := by
  decide

private lemma exampleUCycle33_cyclicWindow_injective :
    Function.Injective
      (fun k : Fin ((3).factorial ^ (3 - 1)) ↦
        (exampleUCycle33.cyclicWindow k.1 3 (by decide)).red) := by
  intro k₁ k₂ h
  dsimp only at h
  have hk := exampleUCycle33_orderIso_inj ⟨k₁.1, k₁.2⟩ ⟨k₂.1, k₂.2⟩ fun j i₁ i₂ ↦ by
    rw [← WordMatrix.red_apply_lt_iff_of_injective
          (exampleUCycle33_cyclicWindow_hasDistinctRows k₁.1 j),
      ← WordMatrix.red_apply_lt_iff_of_injective
          (exampleUCycle33_cyclicWindow_hasDistinctRows k₂.1 j),
      h]
  exact Fin.ext (congrArg Fin.val hk)

/-- Verification that the explicit $2 \times 36$ matrix $U_{3;3}$ from Section 2 is a universal
cycle for $3$-dimensional $3$-permutations. -/
theorem exampleUCycle33_isUniversalCycle :
    IsMultiDimPermUniversalCycle 3 3 exampleUCycle33 := by
  refine ⟨by decide, exampleUCycle33_hasDistinctRows, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨exampleUCycle33_cyclicWindow_injective, ?_⟩
  rw [Fintype.card_fin, MultiDimPerm.card]

/-- Complementing the second row (`mask = ![false, true]`) of `exampleUCycle33` yields the exact
$2 \times 36$ universal cycle displayed after Remark 2.7 in Section 2 of the paper (shifted from
$0$-indexed ranks $\{0, \dots, 35\}$ to $\{1, \dots, 36\}$). -/
theorem exampleUCycle33_rowComplement_snd :
    ∀ (j : Fin 2) (c : Fin 36),
      (exampleUCycle33.rowComplement ![false, true]) j c + 1 =
        exampleUCycle33ComplementSnd j c := by
  have hcomp :
      ∀ (j : Fin 2) (c : Fin 36),
        (if (![false, true] : Fin 2 → Bool) j then
            35 - #{c' : Fin 36 | exampleUCycle33 j c' < exampleUCycle33 j c}
          else #{c' : Fin 36 | exampleUCycle33 j c' < exampleUCycle33 j c}) + 1 =
          exampleUCycle33ComplementSnd j c := by
    decide
  intro j c
  simpa only [WordMatrix.rowComplement_apply,
    WordMatrix.red_val_eq_card_lt exampleUCycle33_hasDistinctRows j c] using hcomp j c

/-- Reverse row `j₀` of an $r \times L$ word matrix `M`, leaving all other rows unchanged. -/
def WordMatrix.rowReverse {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r) :
    WordMatrix r L α :=
  fun j c ↦ if j = j₀ then M j c.rev else M j c

lemma WordMatrix.rowReverse_def {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r) :
    M.rowReverse j₀ = fun j c ↦ if j = j₀ then M j c.rev else M j c := rfl

@[simp, grind =]
theorem WordMatrix.rowReverse_apply {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (j : Fin r) (c : Fin L) :
    M.rowReverse j₀ j c = if j = j₀ then M j c.rev else M j c := rfl

/-- Cyclically shift row `j₀` of an $r \times L$ word matrix `M` left by `s` positions modulo `L`,
leaving all other rows unchanged. -/
def WordMatrix.rowCyclicShift {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (s : ℕ) (hL : 0 < L) : WordMatrix r L α :=
  fun j c ↦ if j = j₀ then M j ⟨(c.1 + s) % L, Nat.mod_lt _ hL⟩ else M j c

lemma WordMatrix.rowCyclicShift_def {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (s : ℕ) (hL : 0 < L) :
    M.rowCyclicShift j₀ s hL =
      fun j c ↦ if j = j₀ then M j ⟨(c.1 + s) % L, Nat.mod_lt _ hL⟩ else M j c := rfl

@[simp, grind =]
theorem WordMatrix.rowCyclicShift_apply {r L : ℕ} {α : Type*} (M : WordMatrix r L α) (j₀ : Fin r)
    (s : ℕ) (hL : 0 < L) (j : Fin r) (c : Fin L) :
    M.rowCyclicShift j₀ s hL j c =
      if j = j₀ then M j ⟨(c.1 + s) % L, Nat.mod_lt _ hL⟩ else M j c := rfl

/-- **Remark 2.7 (Row reversal can fail for multi-dimensional permutations)**: reversing the second
row of the $3$-dimensional $3$-permutation universal cycle $U_{3;3}$ fails to produce a universal
cycle, because the cyclic $3$-windows starting at columns $1$ and $12$ both reduce to
`((2, 1, 0), (1, 0, 2))`. -/
theorem exampleUCycle33_rowReverse_not_ucycle :
    ¬ IsMultiDimPermUniversalCycle 3 3 (exampleUCycle33.rowReverse 1) := by
  intro h
  have hinj := h.2.2.1
  let k₁ : Fin ((3).factorial ^ (3 - 1)) := ⟨1, by decide⟩
  let k₂ : Fin ((3).factorial ^ (3 - 1)) := ⟨12, by decide⟩
  have heq :
      ((exampleUCycle33.rowReverse 1).cyclicWindow k₁.1 3 (by decide)).red =
        ((exampleUCycle33.rowReverse 1).cyclicWindow k₂.1 3 (by decide)).red := by
    apply WordMatrix.red_eq_red_of_lt_iff
    decide
  exact absurd (hinj heq) (by decide)

/-- **Remark 2.7 (Row cyclic shift can fail for multi-dimensional permutations)**: cyclically
shifting the second row of the $3$-dimensional $3$-permutation universal cycle $U_{3;3}$ left by
$1$ fails to produce a universal cycle, because the cyclic $3$-windows starting at columns $2$
and $12$ both reduce to `((2, 1, 0), (1, 2, 0))`. -/
theorem exampleUCycle33_rowCyclicShift_not_ucycle :
    ¬ IsMultiDimPermUniversalCycle 3 3 (exampleUCycle33.rowCyclicShift 1 1 (by decide)) := by
  intro h
  have hinj := h.2.2.1
  let k₁ : Fin ((3).factorial ^ (3 - 1)) := ⟨2, by decide⟩
  let k₂ : Fin ((3).factorial ^ (3 - 1)) := ⟨12, by decide⟩
  have heq :
      ((exampleUCycle33.rowCyclicShift 1 1 (by decide)).cyclicWindow k₁.1 3 (by decide)).red =
        ((exampleUCycle33.rowCyclicShift 1 1 (by decide)).cyclicWindow k₂.1 3 (by decide)).red := by
    apply WordMatrix.red_eq_red_of_lt_iff
    decide
  exact absurd (hinj heq) (by decide)

end ConcreteComplementIllustrationAndCounterexamples

end Papers.arxiv_2408_05984
