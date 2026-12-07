module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedDyck.Chebyshev
public import Papers.arxiv_2405_12435.SeriesEval
public import Papers.arxiv_2405_12435.StepWordSeries

import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Chebyshev Generating Functions for `1-11` and `2-11`

This module formalizes Section 2.3 of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`), proved under standard
Lean axioms:

- **Counting sequences and exponential bounds** (`hCount`, `jCount`, `gCount`,
  `jCount_le_mul_four_pow`): coefficient sequences of `HSeries`, `JSeries`, and `GSeries`, with
  exponential bounds obtained by prefix-padding `m`-ary step words to Catalan words.
- **Combinatorial decompositions** (`c12_111_eq_sum_choose_qCount`, `c12_211_eq_sum_pCount`):
  run-collapsing bijection for `1-11` and maximum-letter partition for `2-11`.
- **Closed `Polynomial.Chebyshev.recipS` forms and formal `HasSum` identities in `ℚ⟦X⟧`**
  (`uX`, `rS`, `HSeries_eq_recipS`, `JSeries_eq_recipS`, `GSeries_eq_recipS`,
  `QSeries_eq_recipS`, `KSeries_eq_recipS`, `PSeries_eq_recipS`,
  `hasSum_catalanAvoid12Series_111`, `hasSum_catalanAvoid12Series_211`).
- **Convergent real Chebyshev `U` generating-function formulas on `(0, 1 / 4)`**
  (`chebyshevArg`, `hasSum_hCount_eq_chebyshevU`, `hasSum_jCount_eq_chebyshevU`,
  `hasSum_gCount_eq_chebyshevU`, `hasSum_qCount_eq_chebyshevU`, `hasSum_pCount_eq_chebyshevU`,
  `c12_111_real_gf_eq_chebyshevU`, `c12_211_real_gf_eq_chebyshevU`).

## Main declarations

- `Papers.arxiv_2405_12435.hCount`, `jCount`, `gCount`, `jCount_le_mul_four_pow`
- `Papers.arxiv_2405_12435.c12_111_eq_sum_choose_qCount`, `c12_211_eq_sum_pCount`
- `Papers.arxiv_2405_12435.uX`, `rS`, `HSeries_eq_recipS`, `JSeries_eq_recipS`,
  `GSeries_eq_recipS`, `QSeries_eq_recipS`, `KSeries_eq_recipS`, `PSeries_eq_recipS`
- `Papers.arxiv_2405_12435.hasSum_catalanAvoid12Series_111`, `hasSum_catalanAvoid12Series_211`
- `Papers.arxiv_2405_12435.chebyshevArg`, `hasSum_hCount_eq_chebyshevU`,
  `hasSum_jCount_eq_chebyshevU`, `hasSum_gCount_eq_chebyshevU`, `hasSum_qCount_eq_chebyshevU`,
  `hasSum_pCount_eq_chebyshevU`, `c12_111_real_gf_eq_chebyshevU`, `c12_211_real_gf_eq_chebyshevU`

## Source correspondence

- `main.tex`, Section 2.3 (lines 335–483):
  - Lemma 2.8: `hasSum_hCount_eq_chebyshevU`, `HSeries_eq_recipS`.
  - Lemma 2.9: `hasSum_jCount_eq_chebyshevU`, `JSeries_eq_recipS`.
  - Lemma 2.10: `hasSum_gCount_eq_chebyshevU`, `GSeries_eq_recipS`.
  - Lemma 2.11: `hasSum_qCount_eq_chebyshevU`, `QSeries_eq_recipS`.
  - Theorem 2.12: `c12_111_eq_sum_choose_qCount`,
    `hasSum_catalanAvoid12Series_111`, `c12_111_real_gf_eq_chebyshevU`.
  - Theorem 2.13: `c12_211_eq_sum_pCount`, `KSeries_eq_recipS`,
    `PSeries_eq_recipS`, `hasSum_catalanAvoid12Series_211`, `c12_211_real_gf_eq_chebyshevU`.

## Formalization Notes

None in statements; minor proof-text typo `H_1 = 1` for `H_1 = t` on line 353 of
`main.tex` (with line 357 immediately evaluating `U_0(s) = 1` and
`U_2(s) = 1 / t`, giving `H_1(t) = t`).
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Counting sequences `hCount`, `jCount`, `gCount` and exponential bounds -/

/-- Number of level-free `m`-ary step words of length `n` ending in `m`. -/
def hCount (n m : ℕ) : ℕ := (maryStepNoLevelEndWords m n).card
theorem hCount_def (n m : ℕ) : hCount n m = (maryStepNoLevelEndWords m n).card := by
  unfold hCount; rfl

theorem coeff_HSeries_eq_hCount (m n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (HSeries m) = (hCount n m : ℚ) := by
  rw [coeff_HSeries, hCount_def]

/-- Number of level-free `m`-ary step words of length `n` (including `[]` at `n = 0`). -/
def jCount (n m : ℕ) : ℕ := (maryStepNoLevelWords m n).card
theorem jCount_def (n m : ℕ) : jCount n m = (maryStepNoLevelWords m n).card := by
  unfold jCount; rfl

theorem coeff_JSeries_eq_jCount (m n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (JSeries m) = (jCount n m : ℚ) := by
  rw [coeff_JSeries, jCount_def]

/-- Coefficient sequence of `GSeries m`: `G_1(t) = 1` at `m = 1` and
`|catalanNoLevelMaxEndWords n m|` for `m ≠ 1`. -/
def gCount (n m : ℕ) : ℕ :=
  if m = 1 then (if n = 0 then 1 else 0) else (catalanNoLevelMaxEndWords n m).card
theorem gCount_def (n m : ℕ) : gCount n m =
    if m = 1 then (if n = 0 then 1 else 0) else (catalanNoLevelMaxEndWords n m).card := by
  unfold gCount; rfl

theorem coeff_GSeries_eq_gCount (m n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (GSeries m) = (gCount n m : ℚ) := by
  rw [gCount_def]; rcases eq_or_ne m 1 with rfl | hm
  · cases n <;> simp [PowerSeries.coeff_one]
  · simp [hm]

/-- Every `hCount n m` is bounded by `jCount n m`. -/
theorem hCount_le_jCount (n m : ℕ) : hCount n m ≤ jCount n m := by
  rw [hCount_def, jCount_def]
  exact Finset.card_le_card fun w hw ↦ mem_maryStepNoLevelWords_iff.mpr
    ⟨(mem_maryStepNoLevelEndWords_iff.mp hw).1, (mem_maryStepNoLevelEndWords_iff.mp hw).2.1,
      (mem_maryStepNoLevelEndWords_iff.mp hw).2.2.1,
      (mem_maryStepNoLevelEndWords_iff.mp hw).2.2.2.1⟩

/-- Exponential growth bound `qCount n m ≤ 4 ^ n`. -/
theorem qCount_le_four_pow (n m : ℕ) : qCount n m ≤ 4 ^ n := by
  refine le_trans (b := catalan n) ?_ (Nat.catalan_le_four_pow n)
  rw [← card_catalanWords_eq_catalan]
  exact Finset.card_le_card fun w hw ↦ mem_catalanWords_iff.mpr
    ⟨(mem_catalanNoLevelMaxWords_iff.mp hw).1, (mem_catalanNoLevelMaxWords_iff.mp hw).2.1⟩

/-- Exponential growth bound `gCount n m ≤ 4 ^ n`. -/
theorem gCount_le_four_pow (n m : ℕ) : gCount n m ≤ 4 ^ n := by
  rw [gCount_def]; split_ifs with hm hn
  · subst hn; simp
  · exact Nat.zero_le _
  · refine le_trans (b := catalan n) ?_ (Nat.catalan_le_four_pow n)
    rw [← card_catalanWords_eq_catalan]
    exact Finset.card_le_card fun w hw ↦ mem_catalanWords_iff.mpr
      ⟨(mem_catalanNoLevelMaxEndWords_iff.mp hw).1,
        (mem_catalanNoLevelMaxEndWords_iff.mp hw).2.1⟩

/-- Exponential growth bound `pCount n m ≤ 4 ^ n`. -/
theorem pCount_le_four_pow (n m : ℕ) : pCount n m ≤ 4 ^ n :=
  (Finset.card_le_card fun _ hw ↦ mem_catalanAvoid12_iff.mpr
    ⟨(mem_catalanAvoid12MaxWords_iff.mp hw).1, (mem_catalanAvoid12MaxWords_iff.mp hw).2.1,
      (mem_catalanAvoid12MaxWords_iff.mp hw).2.2.1⟩).trans (c12_le_four_pow 2 1 1 n)

private def padStepToCatalan : ℕ → List ℕ → List ℕ
  | 0, u => u
  | k + 1, u => padStepToCatalan k ((k + 1) :: u)

private lemma padStepToCatalan_spec :
    ∀ (k : ℕ) {u : List ℕ} (hu : u ≠ []), IsStepWord u → u.head hu = k + 1 →
      (padStepToCatalan k u).length = u.length + k ∧ IsCatalanWord (padStepToCatalan k u)
  | 0, u, _, hs, hhd => ⟨by simp [padStepToCatalan],
      by simpa [padStepToCatalan] using (isCatalanWord_def u).mpr ⟨hs, fun _ ↦ hhd⟩⟩
  | k + 1, u, hu, hs, hhd => by
    rcases u with _ | ⟨b, bs⟩; · exact (hu rfl).elim
    simp only [List.head_cons] at hhd
    have hs' : IsStepWord ((k + 1) :: b :: bs) :=
      isStepWord_cons_cons.mpr ⟨by omega, by omega, hs⟩
    obtain ⟨hl, hc⟩ := padStepToCatalan_spec k (List.cons_ne_nil (k + 1) (b :: bs)) hs' rfl
    exact ⟨by simp only [padStepToCatalan, hl, List.length_cons]; omega,
      by simpa [padStepToCatalan] using hc⟩

private lemma padStepToCatalan_injective :
    ∀ (k : ℕ) {u₁ u₂ : List ℕ}, padStepToCatalan k u₁ = padStepToCatalan k u₂ → u₁ = u₂
  | 0, _, _, h => h
  | k + 1, _, _, h => (List.cons.inj (padStepToCatalan_injective k h)).2

/-- Exponential growth bound `jCount n m ≤ (m + 1) * 4 ^ (n + m)` obtained by prepending
`[1, …, w[0] - 1]` to embed nonempty `m`-ary step words into Catalan words. -/
theorem jCount_le_mul_four_pow (n m : ℕ) : jCount n m ≤ (m + 1) * 4 ^ (n + m) := by
  rw [jCount_def]
  rcases n with _ | l
  · simp only [maryStepNoLevelWords_zero_right, Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rcases m with _ | m'; · simp
  set m := m' + 1
  let T := (Finset.Icc 1 m).sigma fun a ↦ catalanWords ((l + 1) + (a - 1))
  let f : List ℕ → Σ _ : ℕ, List ℕ := fun w ↦ ⟨w.headD 1, padStepToCatalan (w.headD 1 - 1) w⟩
  have hmaps : Set.MapsTo f (maryStepNoLevelWords m (l + 1)) T := by
    intro w hw; rw [Finset.mem_coe, mem_maryStepNoLevelWords_iff] at hw
    rcases hw with ⟨hl, hs, _, hle⟩; rcases w with _ | ⟨a, ws⟩; · simp at hl
    obtain ⟨hplen, hpcat⟩ := padStepToCatalan_spec (a - 1) (List.cons_ne_nil a ws) hs
      (by have := hs.1 a List.mem_cons_self; simp; omega)
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, mem_catalanWords_iff]
    exact ⟨⟨hs.1 a List.mem_cons_self, hle a List.mem_cons_self⟩,
      by simpa [f, hl] using hplen, hpcat⟩
  have hinj : Set.InjOn f (maryStepNoLevelWords m (l + 1)) := by
    intro w₁ _ w₂ _ hfeq
    have ha : w₁.headD 1 = w₂.headD 1 := congrArg Sigma.fst hfeq
    have h2 : HEq (padStepToCatalan (w₁.headD 1 - 1) w₁)
        (padStepToCatalan (w₂.headD 1 - 1) w₂) := (Sigma.ext_iff.mp hfeq).2
    rw [← ha] at h2; exact padStepToCatalan_injective _ (eq_of_heq h2)
  refine (Finset.card_le_card_of_injOn f hmaps hinj).trans ?_
  rw [Finset.card_sigma]
  calc ∑ a ∈ Finset.Icc 1 m, (catalanWords ((l + 1) + (a - 1))).card
      ≤ ∑ _a ∈ Finset.Icc 1 m, 4 ^ (l + 1 + m) := Finset.sum_le_sum fun a ha ↦ by
        rw [Finset.mem_Icc] at ha; rw [card_catalanWords_eq_catalan]
        exact (Nat.catalan_le_four_pow _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ = m * 4 ^ (l + 1 + m) := by simp
    _ ≤ (m + 1) * 4 ^ (l + 1 + m) := Nat.mul_le_mul_right _ (Nat.le_succ m)

/-! ### Run-collapsing bijection for `1-11` and `2-11` maximum-letter partition -/

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private def collapseAdj : List ℕ → List ℕ
  | [] => [] | [x] => [x]
  | x :: y :: xs => if x = y then collapseAdj (y :: xs) else x :: collapseAdj (y :: xs)

private def adjDoubleSet : List ℕ → Finset ℕ
  | [] => ∅ | [_] => ∅
  | x :: y :: xs => if x = y then insert x (adjDoubleSet (y :: xs)) else adjDoubleSet (y :: xs)

private def expandFirstAux (S seen : Finset ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x ∈ S ∧ x ∉ seen then x :: x :: expandFirstAux S (insert x seen) xs
               else x :: expandFirstAux S (insert x seen) xs

private lemma collapseAdj_cons_cons (x y : ℕ) (xs : List ℕ) : collapseAdj (x :: y :: xs) =
    if x = y then collapseAdj (y :: xs) else x :: collapseAdj (y :: xs) := rfl

private lemma adjDoubleSet_cons_cons (x y : ℕ) (xs : List ℕ) : adjDoubleSet (x :: y :: xs) =
    if x = y then insert x (adjDoubleSet (y :: xs)) else adjDoubleSet (y :: xs) := rfl

private lemma expandFirstAux_cons (S seen : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    expandFirstAux S seen (x :: xs) =
      if x ∈ S ∧ x ∉ seen then x :: x :: expandFirstAux S (insert x seen) xs
      else x :: expandFirstAux S (insert x seen) xs := rfl

private lemma expandFirstAux_eq_cons (S seen : Finset ℕ) (y : ℕ) (ys : List ℕ) :
    ∃ t, expandFirstAux S seen (y :: ys) = y :: t := by
  rw [expandFirstAux_cons]; split_ifs <;> exact ⟨_, rfl⟩

private lemma expandFirstAux_head (S seen : Finset ℕ) (y : ℕ) (ys : List ℕ)
    (h : 0 < (expandFirstAux S seen (y :: ys)).length) :
    (expandFirstAux S seen (y :: ys))[0]'h = y := by
  obtain ⟨t, ht⟩ := expandFirstAux_eq_cons S seen y ys; simp [ht]

private lemma collapseAdj_head? : ∀ (w : List ℕ), (collapseAdj w).head? = w.head?
  | [] => rfl | [_] => rfl | x :: y :: xs => by
    rw [collapseAdj_cons_cons]; split_ifs with hxy
    · rw [collapseAdj_head? (y :: xs), List.head?_cons, List.head?_cons, hxy]
    · simp

private lemma foldr_max_collapseAdj : ∀ (w : List ℕ), (collapseAdj w).foldr max 0 = w.foldr max 0
  | [] => rfl | [_] => rfl | x :: y :: xs => by
    rw [collapseAdj_cons_cons]; split_ifs with hxy
    · rw [foldr_max_collapseAdj (y :: xs)]; simp [List.foldr, hxy]
    · simp [List.foldr, foldr_max_collapseAdj (y :: xs)]

private lemma inter_cons_sdiff_pos {S seen : Finset ℕ} {x : ℕ} {xs : List ℕ}
    (hx : x ∈ S ∧ x ∉ seen) :
    S ∩ ((x :: xs).toFinset \ seen) = insert x (S ∩ (xs.toFinset \ insert x seen)) := by
  ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons,
    Finset.mem_insert]
  by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*, hx.1, hx.2]

private lemma inter_cons_sdiff_neg {S seen : Finset ℕ} {x : ℕ} {xs : List ℕ}
    (hx : ¬ (x ∈ S ∧ x ∉ seen)) :
    S ∩ ((x :: xs).toFinset \ seen) = S ∩ (xs.toFinset \ insert x seen) := by
  ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons,
    Finset.mem_insert]
  by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*]

private lemma expandFirstAux_spec (S : Finset ℕ) :
    ∀ (seen : Finset ℕ) (σ : List ℕ), AvoidsLevels σ →
      (expandFirstAux S seen σ).length = σ.length + (S ∩ (σ.toFinset \ seen)).card ∧
      collapseAdj (expandFirstAux S seen σ) = σ ∧
      adjDoubleSet (expandFirstAux S seen σ) = S ∩ (σ.toFinset \ seen) ∧
      (expandFirstAux S seen σ).foldr max 0 = σ.foldr max 0 ∧
      (IsStepWord σ → IsStepWord (expandFirstAux S seen σ))
  | _, [], _ => by simp [expandFirstAux, adjDoubleSet, collapseAdj]
  | seen, [x], _ => by
    rw [expandFirstAux_cons]; split_ifs with hx
    · refine ⟨by rw [inter_cons_sdiff_pos hx]; simp [expandFirstAux],
        by simp [collapseAdj, expandFirstAux],
        by simp only [expandFirstAux, adjDoubleSet, ↓reduceIte]; ext z
           simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_inter,
             Finset.mem_sdiff, List.mem_toFinset, List.mem_singleton]
           exact ⟨by rintro rfl; exact ⟨hx.1, rfl, hx.2⟩, by rintro ⟨_, rfl, _⟩; rfl⟩,
        by simp [expandFirstAux, List.foldr],
        fun h ↦ by simp only [expandFirstAux]
                   exact isStepWord_cons_cons.mpr ⟨isStepWord_singleton.mp h, by omega, h⟩⟩
    · refine ⟨by rw [inter_cons_sdiff_neg hx]; simp [expandFirstAux],
        by simp [collapseAdj, expandFirstAux],
        by rw [inter_cons_sdiff_neg hx]; simp [expandFirstAux, adjDoubleSet],
        by simp [expandFirstAux], fun h ↦ by simpa [expandFirstAux] using h⟩
  | seen, x :: y :: ys, hno => by
    have ⟨hxy, hno'⟩ := avoidsLevels_cons_cons.mp hno
    obtain ⟨t, ht⟩ := expandFirstAux_eq_cons S (insert x seen) y ys
    obtain ⟨ihl, ihc, iha, ihm, ihs⟩ := expandFirstAux_spec S (insert x seen) (y :: ys) hno'
    rw [expandFirstAux_cons]; split_ifs with hx
    · refine ⟨by rw [List.length_cons, List.length_cons, ihl, inter_cons_sdiff_pos hx,
          Finset.card_insert_of_notMem (by simp)]; simp only [List.length_cons]; omega,
        by rw [ht, collapseAdj_cons_cons, ite_true_eq rfl, collapseAdj_cons_cons,
          ite_false_eq hxy, ← ht, ihc],
        by rw [ht, adjDoubleSet_cons_cons, ite_true_eq rfl, adjDoubleSet_cons_cons,
          ite_false_eq hxy, ← ht, iha, inter_cons_sdiff_pos hx],
        calc (x :: x :: expandFirstAux S (insert x seen) (y :: ys)).foldr max 0
            = max x (max x ((y :: ys).foldr max 0)) := by simp [List.foldr, ihm]
          _ = (x :: y :: ys).foldr max 0 := by rw [← max_assoc, max_self]; rfl,
        fun hs ↦ by
          obtain ⟨hx1, hxy1, hs'⟩ := isStepWord_cons_cons.mp hs
          have ihs' : IsStepWord (y :: t) := ht ▸ ihs hs'
          rw [ht, isStepWord_cons_cons, isStepWord_cons_cons]
          exact ⟨hx1, by omega, hx1, hxy1, ihs'⟩⟩
    · refine ⟨by rw [List.length_cons, ihl, inter_cons_sdiff_neg hx]
                 simp [List.length_cons]; omega,
        by rw [ht, collapseAdj_cons_cons, ite_false_eq hxy, ← ht, ihc],
        by rw [ht, adjDoubleSet_cons_cons, ite_false_eq hxy, ← ht, iha, inter_cons_sdiff_neg hx],
        by simp [List.foldr, ihm],
        fun hs ↦ by
          obtain ⟨hx1, hxy1, hs'⟩ := isStepWord_cons_cons.mp hs
          have ihs' : IsStepWord (y :: t) := ht ▸ ihs hs'
          rw [ht, isStepWord_cons_cons]; exact ⟨hx1, hxy1, ihs'⟩⟩

private lemma expandFirstAux_level_invariant_aux (S : Finset ℕ) :
    ∀ (seen : Finset ℕ) (σ w : List ℕ), w = expandFirstAux S seen σ → AvoidsLevels σ →
      ∀ b, (hb : b + 1 < w.length) → w[b] = w[b + 1] →
        w[b] ∉ seen ∧ ∀ a, (ha : a < b) → w[a] ≠ w[b]
  | _, [], _, hw, _, _, hb, _ => by subst hw; simp [expandFirstAux] at hb
  | seen, [x], _, hw, _, b, hb, _ => by
    rw [expandFirstAux_cons] at hw; split_ifs at hw with hx
    · subst hw; obtain rfl : b = 0 := by simp [expandFirstAux] at hb; omega
      exact ⟨hx.2, fun _ ha ↦ by omega⟩
    · subst hw; simp [expandFirstAux] at hb
  | seen, x :: y :: ys, w, hw, hno, b, hb, heq => by
    have ⟨hxy, hno'⟩ := avoidsLevels_cons_cons.mp hno
    rw [expandFirstAux_cons] at hw; split_ifs at hw with hx
    · subst hw; set wt := expandFirstAux S (insert x seen) (y :: ys)
      have ih := expandFirstAux_level_invariant_aux S (insert x seen) (y :: ys) wt rfl hno'
      rcases b with _ | _ | b''
      · exact ⟨hx.2, fun _ ha ↦ by omega⟩
      · have h0 := expandFirstAux_head S (insert x seen) y ys (by simp [wt] at hb; omega)
        exact (hxy (by simpa [wt, h0] using heq)).elim
      · obtain ⟨hnot, hprev⟩ := ih b'' (by simp only [List.length_cons] at hb; omega)
          (by simpa using heq)
        have hnex : wt[b'']'(by simp only [List.length_cons] at hb; omega) ≠ x :=
          fun h ↦ hnot (by rw [h]; exact Finset.mem_insert_self x seen)
        refine ⟨fun h ↦ hnot (Finset.mem_insert_of_mem h), fun a ha ↦ ?_⟩
        rcases a with _ | _ | a'' <;> [simpa using hnex.symm; simpa using hnex.symm;
          simpa using hprev a'' (by omega)]
    · subst hw; set wt := expandFirstAux S (insert x seen) (y :: ys)
      have ih := expandFirstAux_level_invariant_aux S (insert x seen) (y :: ys) wt rfl hno'
      rcases b with _ | b'
      · have h0 := expandFirstAux_head S (insert x seen) y ys (by simp [wt] at hb; omega)
        exact (hxy (by simpa [wt, h0] using heq)).elim
      · obtain ⟨hnot, hprev⟩ := ih b' (by simp only [List.length_cons] at hb; omega)
          (by simpa using heq)
        have hnex : wt[b']'(by simp only [List.length_cons] at hb; omega) ≠ x :=
          fun h ↦ hnot (by rw [h]; exact Finset.mem_insert_self x seen)
        refine ⟨fun h ↦ hnot (Finset.mem_insert_of_mem h), fun a ha ↦ ?_⟩
        rcases a with _ | a' <;> [simpa using hnex.symm; simpa using hprev a' (by omega)]

private lemma isStepWord_collapseAdj : ∀ (w : List ℕ), IsStepWord w → IsStepWord (collapseAdj w)
  | [], _ => isStepWord_nil | [_], h => h | x :: y :: xs, h => by
    obtain ⟨hx, hxy, hs'⟩ := isStepWord_cons_cons.mp h; rw [collapseAdj_cons_cons]; split_ifs
    · exact isStepWord_collapseAdj (y :: xs) hs'
    · rcases hc : collapseAdj (y :: xs) with _ | ⟨a, t⟩
      · have := collapseAdj_head? (y :: xs); rw [hc] at this; simp at this
      · have hh := collapseAdj_head? (y :: xs); rw [hc] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        have ih := isStepWord_collapseAdj (y :: xs) hs'; rw [hc] at ih
        exact isStepWord_cons_cons.mpr ⟨hx, hh ▸ hxy, ih⟩
termination_by w => w.length

private lemma avoidsLevels_collapseAdj :
    ∀ (w : List ℕ), AvoidsVincular12 1 1 1 w → AvoidsLevels (collapseAdj w)
  | [], _ => avoidsLevels_nil | [x], _ => avoidsLevels_singleton x | x :: y :: xs, h111 => by
    have h111' : AvoidsVincular12 1 1 1 (y :: xs) := by
      rw [avoidsVincular12_111_iff] at h111 ⊢; intro i j hij hj heq
      simpa using h111 (i + 1) (j + 1) (by omega) (by simpa using hj) (by simpa using heq)
    rw [collapseAdj_cons_cons]; split_ifs with hxy
    · exact avoidsLevels_collapseAdj (y :: xs) h111'
    · rcases hc : collapseAdj (y :: xs) with _ | ⟨a, t⟩
      · have := collapseAdj_head? (y :: xs); rw [hc] at this; simp at this
      · have hh := collapseAdj_head? (y :: xs); rw [hc] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        have ih := avoidsLevels_collapseAdj (y :: xs) h111'; rw [hc] at ih
        exact avoidsLevels_cons_cons.mpr ⟨hh ▸ hxy, ih⟩
termination_by w => w.length

private lemma mem_adjDoubleSet_iff : ∀ (w : List ℕ) (z : ℕ),
    z ∈ adjDoubleSet w ↔ ∃ j, ∃ (_ : j + 1 < w.length), w[j] = z ∧ w[j + 1] = z
  | [], _ => by simp [adjDoubleSet] | [_], _ => by simp [adjDoubleSet]
  | x :: y :: xs, z => by
    have ih := mem_adjDoubleSet_iff (y :: xs) z; rw [adjDoubleSet_cons_cons]; split_ifs with hxy
    · rw [Finset.mem_insert, ih]
      refine ⟨fun h ↦ h.elim (fun hzx ↦ ⟨0, by simp, hzx.symm, hxy.symm.trans hzx.symm⟩)
        (fun ⟨j, hj, h1, h2⟩ ↦ ⟨j + 1, by simpa using hj,
          by simpa using h1, by simpa using h2⟩), ?_⟩
      rintro ⟨_ | j', hj, h1, h2⟩
      · exact Or.inl (by simpa using h1.symm)
      · exact Or.inr ⟨j', by simpa using hj, by simpa using h1, by simpa using h2⟩
    · rw [ih]
      refine ⟨fun ⟨j, hj, h1, h2⟩ ↦
        ⟨j + 1, by simpa using hj, by simpa using h1, by simpa using h2⟩, ?_⟩
      rintro ⟨_ | j', hj, h1, h2⟩
      · exact (hxy (by simpa using h1.trans h2.symm)).elim
      · exact ⟨j', by simpa using hj, by simpa using h1, by simpa using h2⟩

private lemma expandFirstAux_congr : ∀ {S₁ S₂ s₁ s₂ : Finset ℕ} {σ : List ℕ},
    (∀ x ∈ σ, (x ∈ S₁ ∧ x ∉ s₁) ↔ (x ∈ S₂ ∧ x ∉ s₂)) →
    expandFirstAux S₁ s₁ σ = expandFirstAux S₂ s₂ σ
  | _, _, _, _, [], _ => rfl
  | S₁, S₂, s₁, s₂, x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih : expandFirstAux S₁ (insert x s₁) xs = expandFirstAux S₂ (insert x s₂) xs :=
      expandFirstAux_congr fun y hy ↦ by
        have hy' := h y (List.mem_cons_of_mem x hy)
        by_cases hyx : y = x <;> simp [hyx, hy']
    rw [expandFirstAux_cons, expandFirstAux_cons]; simp only [hx, ih]

private lemma expandFirstAux_collapseAdj : ∀ (w : List ℕ), AvoidsVincular12 1 1 1 w →
    expandFirstAux (adjDoubleSet w) ∅ (collapseAdj w) = w
  | [], _ => rfl | [x], _ => by simp [collapseAdj, adjDoubleSet, expandFirstAux]
  | x :: y :: xs, h111 => by
    have h111_tail : AvoidsVincular12 1 1 1 (y :: xs) := by
      rw [avoidsVincular12_111_iff] at h111 ⊢; intro i j hij hj heq
      simpa using h111 (i + 1) (j + 1) (by omega) (by simpa using hj) (by simpa using heq)
    by_cases hxy : x = y
    · subst hxy
      have hxs_head : ∀ zs, xs ≠ x :: zs := fun zs hzs ↦ by
        subst hzs; exact avoidsVincular12_111_iff.mp h111 0 1 (by omega) (by simp) rfl rfl
      have hcol_xs : collapseAdj (x :: xs) = x :: collapseAdj xs := by
        cases xs with | nil => rfl | cons z zs =>
          have hxz : x ≠ z := fun h ↦ hxs_head zs (h ▸ rfl); simp [collapseAdj_cons_cons, hxz]
      have hadj_xs : adjDoubleSet (x :: xs) = adjDoubleSet xs := by
        cases xs with | nil => rfl | cons z zs =>
          have hxz : x ≠ z := fun h ↦ hxs_head zs (h ▸ rfl); simp [adjDoubleSet_cons_cons, hxz]
      have hx_not_xs : x ∉ adjDoubleSet xs := by
        rw [mem_adjDoubleSet_iff]; rintro ⟨j, hj, h1, h2⟩
        exact avoidsVincular12_111_iff.mp h111 0 (j + 2) (by omega)
          (by simp only [List.length_cons]; omega) (by simpa using h1.trans h2.symm)
          (by simp [h1])
      have h111_xs : AvoidsVincular12 1 1 1 xs := by
        rw [avoidsVincular12_111_iff] at h111_tail ⊢; intro i j hij hj heq
        simpa using h111_tail (i + 1) (j + 1) (by omega) (by simpa using hj)
          (by simpa using heq)
      rw [collapseAdj_cons_cons, ite_true_eq rfl, hcol_xs, adjDoubleSet_cons_cons,
        ite_true_eq rfl, hadj_xs, expandFirstAux_cons,
        ite_true_eq ⟨Finset.mem_insert_self _ _, Finset.notMem_empty _⟩]
      congr 2; rw [expandFirstAux_congr (S₂ := adjDoubleSet xs) (s₂ := ∅) fun z _ ↦ by
        by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*],
        expandFirstAux_collapseAdj xs h111_xs]
    · have hx_not : x ∉ adjDoubleSet (y :: xs) := by
        rw [mem_adjDoubleSet_iff]; rintro ⟨j, hj, h1, h2⟩
        exact avoidsVincular12_111_iff.mp h111 0 (j + 1) (by omega) (by simpa using hj)
          (by simpa using h1.trans h2.symm) (by simp [h1])
      rw [collapseAdj_cons_cons, ite_false_eq hxy, adjDoubleSet_cons_cons, ite_false_eq hxy,
        expandFirstAux_cons, ite_false_eq (fun h ↦ hx_not h.1)]
      congr 1; rw [expandFirstAux_congr (S₂ := adjDoubleSet (y :: xs)) (s₂ := ∅) fun z _ ↦ by
        by_cases hzx : z = x <;> [subst hzx; skip] <;> simp [*],
        expandFirstAux_collapseAdj (y :: xs) h111_tail]
termination_by w => w.length

private lemma sigma3_eq {i₁ i₂ j₁ j₂ : ℕ} {a₁ a₂ : List ℕ} {b₁ b₂ : Finset ℕ}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (⟨i₁, ⟨j₁, (a₁, b₁)⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, List ℕ × Finset ℕ) =
      ⟨i₂, ⟨j₂, (a₂, b₂)⟩⟩ := by subst hi; subst hj; subst ha; subst hb; rfl

private lemma sub_toFinset_sdiff_empty {σ : List ℕ} {S : Finset ℕ} {m : ℕ}
    (hσc : IsCatalanWord σ) (hσm : σ.foldr max 0 = m) (hSs : S ⊆ Finset.Icc 1 m) :
    S ⊆ σ.toFinset \ ∅ := fun z hz ↦ by
  rw [Finset.mem_sdiff, List.mem_toFinset]; have hz_icc := Finset.mem_Icc.mp (hSs hz)
  exact ⟨mem_Icc_of_isCatalanWord_foldr_max hσc hσm hz_icc.1 hz_icc.2, Finset.notMem_empty z⟩

/-- Run-collapsing enumeration formula expressing `c12 1 1 1 n` in terms of `qCount`. -/
theorem c12_111_eq_sum_choose_qCount {n : ℕ} (hn : 1 ≤ n) :
    c12 1 1 1 n =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, Nat.choose j (n - i) * qCount i j := by
  let T := (Finset.Icc 1 n).sigma fun i ↦ (Finset.Icc 1 i).sigma fun j ↦
    catalanNoLevelMaxWords i j ×ˢ (Finset.Icc 1 j).powersetCard (n - i)
  have hbij : (catalanAvoid12 1 1 1 n).card = T.card := by
    refine Finset.card_nbij'
      (fun w ↦ ⟨(collapseAdj w).length, ⟨w.foldr max 0, (collapseAdj w, adjDoubleSet w)⟩⟩)
      (fun p ↦ expandFirstAux p.2.2.2 ∅ p.2.2.1) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_catalanAvoid12_iff] at hw; rcases hw with ⟨hl, hc, h111⟩
      have hw0 : w ≠ [] := fun h ↦ by subst h; simp at hl; omega
      have hcol0 : collapseAdj w ≠ [] := fun h ↦ by
        have := collapseAdj_head? w; rw [h] at this
        rcases w with _ | ⟨a, ws⟩ <;> [exact (hw0 rfl).elim; simp at this]
      have hcol_cat : IsCatalanWord (collapseAdj w) :=
        ⟨isStepWord_collapseAdj w hc.1, fun _ ↦ by
          have := collapseAdj_head? w
          rw [List.head?_eq_some_head hcol0, List.head?_eq_some_head hw0,
            Option.some.injEq] at this
          rw [this]; exact hc.2 hw0⟩
      have hcol_max := foldr_max_collapseAdj w
      have hcol_no := avoidsLevels_collapseAdj w h111
      have hadj_sub : adjDoubleSet w ⊆ Finset.Icc 1 (w.foldr max 0) := fun z hz ↦ by
        rw [mem_adjDoubleSet_iff] at hz; obtain ⟨k, hk, h1, _⟩ := hz
        have hmem : z ∈ w := h1 ▸ List.getElem_mem (Nat.lt_of_succ_lt hk)
        exact Finset.mem_Icc.mpr ⟨hc.1.1 z hmem, maxLetter_def w ▸ le_maxLetter_of_mem hmem⟩
      have hlen_w : (expandFirstAux (adjDoubleSet w) ∅ (collapseAdj w)).length = n := by
        rw [expandFirstAux_collapseAdj w h111, hl]
      rw [(expandFirstAux_spec (adjDoubleSet w) ∅ (collapseAdj w) hcol_no).1,
        Finset.inter_eq_left.mpr (sub_toFinset_sdiff_empty hcol_cat hcol_max hadj_sub)] at hlen_w
      have hcol_pos : 1 ≤ (collapseAdj w).length := List.length_pos_iff.mpr hcol0
      have hcol_le : (collapseAdj w).length ≤ n := by omega
      have hcard_eq : (adjDoubleSet w).card = n - (collapseAdj w).length := by omega
      rw [Finset.mem_coe]; dsimp only [T]
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_product, mem_catalanNoLevelMaxWords_iff, Finset.mem_powersetCard]
      exact ⟨⟨hcol_pos, hcol_le⟩, ⟨one_le_foldr_max_of_isCatalanWord hc hw0,
        hcol_max ▸ foldr_max_le_length_of_isCatalanWord hcol_cat⟩,
        ⟨rfl, hcol_cat, hcol_no, hcol_max⟩, ⟨hadj_sub, hcard_eq⟩⟩
    · intro ⟨i, ⟨j, ⟨σ, S⟩⟩⟩ hp
      rw [Finset.mem_coe] at hp ⊢; dsimp only [T] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_product, mem_catalanNoLevelMaxWords_iff, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hi1, _⟩, _, ⟨hσl, hσc, hσn, hσm⟩, ⟨hSs, hSc⟩⟩
      obtain ⟨hl_spec, _, _, _, hs_spec⟩ := expandFirstAux_spec S ∅ σ hσn
      have hwl : (expandFirstAux S ∅ σ).length = n := by
        rw [hl_spec, Finset.inter_eq_left.mpr (sub_toFinset_sdiff_empty hσc hσm hSs), hσl, hSc]
        omega
      have hσ0 : σ ≠ [] := fun h ↦ by
        rw [h, List.length_nil] at hσl; rw [← hσl] at hi1; exact absurd hi1 (by decide)
      have hwc : IsCatalanWord (expandFirstAux S ∅ σ) := ⟨hs_spec hσc.1, fun hne ↦ by
        revert hne; rcases σ with _ | ⟨a, as⟩
        · intro; exact (hσ0 rfl).elim
        · intro hne; obtain ⟨t, ht⟩ := expandFirstAux_eq_cons S ∅ a as
          have h1 : (expandFirstAux S ∅ (a :: as)).head hne = a := by simp [ht]
          rw [h1]; exact hσc.2 hσ0⟩
      rw [mem_catalanAvoid12_iff]; refine ⟨hwl, hwc, ?_⟩
      rw [avoidsVincular12_111_iff]; intro i' j' hij' hj' heq' hix
      exact (expandFirstAux_level_invariant_aux S ∅ σ _ rfl hσn j' hj' heq').2 i' hij' hix
    · intro w hw; exact expandFirstAux_collapseAdj w
        (mem_catalanAvoid12_iff.mp (Finset.mem_coe.mp hw)).2.2
    · intro ⟨i, ⟨j, ⟨σ, S⟩⟩⟩ hp; rw [Finset.mem_coe] at hp; dsimp only [T] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_product, mem_catalanNoLevelMaxWords_iff, Finset.mem_powersetCard] at hp
      rcases hp with ⟨_, _, ⟨hσl, hσc, hσn, hσm⟩, ⟨hSs, _⟩⟩
      obtain ⟨_, hcol, hadj0, hmax0, _⟩ := expandFirstAux_spec S ∅ σ hσn
      have hadj : adjDoubleSet (expandFirstAux S ∅ σ) = S := by
        rw [hadj0, Finset.inter_eq_left.mpr (sub_toFinset_sdiff_empty hσc hσm hSs)]
      exact sigma3_eq (by rw [hcol, hσl]) (by rw [hmax0, hσm]) hcol hadj
  have hTc : T.card =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i, Nat.choose j (n - i) * qCount i j := by
    simp only [T, Finset.card_sigma, Finset.card_product, Finset.card_powersetCard,
      Nat.card_Icc, show ∀ j, j + 1 - 1 = j by omega]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      mul_comm (qCount i j) (Nat.choose j (n - i))
  change (catalanAvoid12 1 1 1 n).card = _; rw [hbij, hTc]

/-- Partition of `c12 2 1 1 n` by largest letter `m + 1 ∈ {1, …, n}`. -/
theorem c12_211_eq_sum_pCount {n : ℕ} (hn : 1 ≤ n) :
    c12 2 1 1 n = ∑ m ∈ Finset.range n, pCount n (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmap : catalanAvoid12 2 1 1 (n + 1) =
      (Finset.range (n + 1)).biUnion fun m ↦ catalanAvoid12MaxWords (n + 1) (m + 1) := by
    ext w; simp only [mem_catalanAvoid12_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_catalanAvoid12MaxWords_iff]
    refine ⟨fun ⟨hl, hc, h211⟩ ↦ ?_, fun ⟨_, _, hl, hc, h211, _⟩ ↦ ⟨hl, hc, h211⟩⟩
    have hw0 : w ≠ [] := fun h ↦ by subst h; simp at hl
    have hpos := one_le_foldr_max_of_isCatalanWord hc hw0
    have hle := hl ▸ foldr_max_le_length_of_isCatalanWord hc
    exact ⟨w.foldr max 0 - 1, by omega, hl, hc, h211, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      fun m ↦ catalanAvoid12MaxWords (n + 1) (m + 1) := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun w hwa hwb ↦ by
      rw [mem_catalanAvoid12MaxWords_iff] at hwa hwb; omega
  change (catalanAvoid12 2 1 1 (n + 1)).card = _; rw [hmap, Finset.card_biUnion hdisj]; rfl

/-! ### Closed `recipS` forms and formal `HasSum` theorems in `ℚ⟦X⟧` -/

/-- Formal substitution series `uX = X / (1 + X) ∈ ℚ⟦X⟧`. -/
noncomputable def uX : ℚ⟦X⟧ := PowerSeries.X * Ring.inverse (1 + PowerSeries.X)
theorem uX_def : uX = PowerSeries.X * Ring.inverse (1 + PowerSeries.X) := by unfold uX; rfl

/-- The `k`-th reciprocal rescaled Chebyshev polynomial evaluated at `uX = X / (1 + X)`. -/
noncomputable def rS (k : ℕ) : ℚ⟦X⟧ :=
  Polynomial.aeval uX (PaperLib.Polynomial.Chebyshev.recipS ℚ k)
theorem rS_def (k : ℕ) :
    rS k = Polynomial.aeval uX (PaperLib.Polynomial.Chebyshev.recipS ℚ k) := by
  unfold rS; rfl

private lemma isUnit_one_add_X : IsUnit (1 + PowerSeries.X : ℚ⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private lemma one_add_X_mul_uX : (1 + PowerSeries.X) * uX = PowerSeries.X := by
  rw [uX_def, ← mul_assoc, mul_comm (1 + PowerSeries.X) PowerSeries.X, mul_assoc,
    Ring.mul_inverse_cancel _ isUnit_one_add_X, mul_one]

private lemma one_add_X_mul_one_sub_uX : (1 + PowerSeries.X) * (1 - uX) = 1 := by
  linear_combination -one_add_X_mul_uX

private lemma one_sub_uX_mul_X : (1 - uX) * PowerSeries.X = uX :=
  isUnit_one_add_X.mul_left_cancel
    (by linear_combination PowerSeries.X * one_add_X_mul_one_sub_uX - one_add_X_mul_uX)

@[simp] theorem constantCoeff_uX : PowerSeries.constantCoeff uX = 0 := by simp [uX_def]

@[simp] theorem constantCoeff_rS (k : ℕ) : PowerSeries.constantCoeff (rS k) = 1 := by
  rw [rS_def, PaperLib.Polynomial.Chebyshev.aeval_recipS,
    ← PaperLib.Polynomial.Chebyshev.map_recipS (algebraMap ℚ ℚ⟦X⟧) k,
    Polynomial.eval_map, Polynomial.hom_eval₂]
  have hid : PowerSeries.constantCoeff.comp (algebraMap ℚ ℚ⟦X⟧) = RingHom.id ℚ := by ext q; simp
  rw [hid]
  change (PaperLib.Polynomial.Chebyshev.recipS ℚ k).eval (PowerSeries.constantCoeff uX) = 1
  rw [constantCoeff_uX, PaperLib.Polynomial.Chebyshev.recipS_eval_zero]

theorem isUnit_rS (k : ℕ) : IsUnit (rS k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_rS]; exact isUnit_one)

@[simp] theorem rS_zero : rS 0 = 1 := by
  simp [rS_def, PaperLib.Polynomial.Chebyshev.recipS_zero]
@[simp] theorem rS_one : rS 1 = 1 := by
  simp [rS_def, PaperLib.Polynomial.Chebyshev.recipS_one]
theorem rS_add_two (k : ℕ) : rS (k + 2) = rS (k + 1) - uX * rS k := by
  simp [rS_def, PaperLib.Polynomial.Chebyshev.recipS_add_two]
theorem rS_two : rS 2 = 1 - uX := by simpa using rS_add_two 0

private lemma isUnit_mul_rS_inv_eq {a b u : ℚ⟦X⟧} (hu : IsUnit u) (h : a * u = b) :
    a = b * Ring.inverse u := by
  calc a = a * (u * Ring.inverse u) := by rw [Ring.mul_inverse_cancel u hu, mul_one]
       _ = b * Ring.inverse u := by rw [← mul_assoc, h]

private lemma mul_rS_add_three_eq {A B : ℚ⟦X⟧} {k : ℕ}
    (hH : HSeries (k + 1) = uX * rS k * Ring.inverse (rS (k + 2)))
    (hrec : (1 - PowerSeries.X * HSeries (k + 1)) * A = B) :
    A * rS (k + 3) = B * (1 - uX) * rS (k + 2) := by
  have hinv : Ring.inverse (rS (k + 2)) * rS (k + 2) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_rS (k + 2))
  have hstep : (1 - uX) * rS (k + 2) - uX ^ 2 * rS k = rS (k + 3) := by
    linear_combination -rS_add_two (k + 1) - uX * rS_add_two k
  rw [hH] at hrec
  calc A * rS (k + 3) = A * ((1 - uX) * rS (k + 2) - uX ^ 2 * rS k) := by rw [hstep]
    _ = (1 - PowerSeries.X * (uX * rS k * Ring.inverse (rS (k + 2)))) *
          A * (1 - uX) * rS (k + 2) := by
          linear_combination (A * uX * rS k) *
            (one_sub_uX_mul_X + (1 - uX) * PowerSeries.X * hinv)
    _ = B * (1 - uX) * rS (k + 2) := by rw [hrec]

/-- Closed `recipS` form `H_m = uX * rS (m - 1) / rS (m + 1)` in `ℚ⟦X⟧` for `m ≥ 1`. -/
theorem HSeries_eq_recipS {m : ℕ} (hm : 1 ≤ m) :
    HSeries m = uX * rS (m - 1) * Ring.inverse (rS (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show (1 - 1 : ℕ) = 0 by rfl, show (1 + 1 : ℕ) = 2 by rfl, rS_zero, mul_one]
    exact isUnit_mul_rS_inv_eq (isUnit_rS 2)
      (by rw [HSeries_one, rS_two, mul_comm]; exact one_sub_uX_mul_X)
  | succ m hm ih =>
    rw [show m + 1 - 1 = m by omega]; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have ih' : HSeries (k + 1) = uX * rS k * Ring.inverse (rS (k + 2)) := by simpa using ih
    have hinv : Ring.inverse (rS (k + 2)) * rS (k + 2) = 1 :=
      Ring.inverse_mul_cancel _ (isUnit_rS (k + 2))
    have hrec := HSeries_rec (by omega : 2 ≤ k + 2); rw [show k + 2 - 1 = k + 1 by omega] at hrec
    have hmul := mul_rS_add_three_eq ih' hrec; rw [ih'] at hmul
    refine isUnit_mul_rS_inv_eq (isUnit_rS (k + 3)) ?_
    calc HSeries (k + 2) * rS (k + 3)
        = PowerSeries.X * (1 + uX * rS k * Ring.inverse (rS (k + 2))) *
            (1 - uX) * rS (k + 2) := hmul
      _ = uX * (rS (k + 2) + uX * rS k) := by
            linear_combination (rS (k + 2) + uX * rS k * Ring.inverse (rS (k + 2)) * rS (k + 2)) *
              one_sub_uX_mul_X + (uX ^ 2 * rS k) * hinv
      _ = uX * rS (k + 1) := by linear_combination uX * rS_add_two k

/-- Closed `recipS` form `J_m = 1 / rS (m + 1)` in `ℚ⟦X⟧`. -/
theorem JSeries_eq_recipS (m : ℕ) : JSeries m = Ring.inverse (rS (m + 1)) := by
  induction m with
  | zero => simp [JSeries_zero]
  | succ m ih =>
    have hrec := JSeries_rec (by omega : 1 ≤ m + 1); rw [Nat.add_sub_cancel] at hrec
    rw [← one_mul (Ring.inverse (rS (m + 2)))]
    refine isUnit_mul_rS_inv_eq (isUnit_rS (m + 2)) ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [HSeries_zero, mul_zero, sub_zero, one_mul, JSeries_zero, mul_one] at hrec
      rw [show (0 + 2 : ℕ) = 2 by rfl, show (0 + 1 : ℕ) = 1 by rfl, hrec, rS_two]
      exact one_add_X_mul_one_sub_uX
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hinv := Ring.inverse_mul_cancel _ (isUnit_rS (k + 2))
      have hmul := mul_rS_add_three_eq (HSeries_eq_recipS (by omega)) hrec; rw [ih] at hmul
      calc JSeries (k + 2) * rS (k + 3)
          = (1 + PowerSeries.X) * (1 - uX) * (Ring.inverse (rS (k + 2)) * rS (k + 2)) := by
              rw [hmul]; ring
        _ = 1 := by rw [one_add_X_mul_one_sub_uX, hinv, mul_one]

/-- Closed `recipS` form `G_m = uX ^ (m - 1) / rS m` in `ℚ⟦X⟧` for `m ≥ 1`. -/
theorem GSeries_eq_recipS {m : ℕ} (hm : 1 ≤ m) :
    GSeries m = uX ^ (m - 1) * Ring.inverse (rS m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show m + 1 - 1 = m by omega]; have hrec := GSeries_rec (by omega : 2 ≤ m + 1)
    rw [Nat.add_sub_cancel, ih] at hrec; refine isUnit_mul_rS_inv_eq (isUnit_rS (m + 1)) ?_
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [show (1 + 1 : ℕ) = 2 by rfl, rS_two, pow_one, GSeries_two, mul_comm]
      exact one_sub_uX_mul_X
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 - 1 = k + 1 by omega] at hrec
      have hinv := Ring.inverse_mul_cancel _ (isUnit_rS (k + 2))
      have hmul := mul_rS_add_three_eq (HSeries_eq_recipS (by omega)) hrec
      calc GSeries (k + 3) * rS (k + 3)
          = uX ^ (k + 1) * ((1 - uX) * PowerSeries.X) *
              (Ring.inverse (rS (k + 2)) * rS (k + 2)) := by rw [hmul]; ring
        _ = uX ^ (k + 2) := by rw [one_sub_uX_mul_X, hinv, mul_one, ← pow_succ]

/-- Closed `recipS` form `Q_m = uX ^ m / (rS m * rS (m + 1))` in `ℚ⟦X⟧` for `m ≥ 1`. -/
theorem QSeries_eq_recipS {m : ℕ} (hm : 1 ≤ m) :
    QSeries m = uX ^ m * Ring.inverse (rS m * rS (m + 1)) := by
  refine isUnit_mul_rS_inv_eq ((isUnit_rS m).mul (isUnit_rS (m + 1))) ?_
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [QSeries_one, rS_one, one_mul, rS_two, pow_one, mul_comm]; exact one_sub_uX_mul_X
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hrec := QSeries_rec (by omega : 2 ≤ k + 2)
    rw [show k + 2 - 1 = k + 1 by omega, GSeries_eq_recipS (by omega),
      show k + 2 - 1 = k + 1 by omega, JSeries_eq_recipS (k + 1)] at hrec
    have hinv := Ring.inverse_mul_cancel _ (isUnit_rS (k + 2))
    have hmul := mul_rS_add_three_eq (HSeries_eq_recipS (by omega)) hrec
    calc QSeries (k + 2) * (rS (k + 2) * rS (k + 3))
        = (QSeries (k + 2) * rS (k + 3)) * rS (k + 2) := by ring
      _ = uX ^ (k + 1) * ((1 - uX) * PowerSeries.X) *
            (Ring.inverse (rS (k + 2)) * rS (k + 2)) *
            (Ring.inverse (rS (k + 2)) * rS (k + 2)) := by rw [hmul]; ring
      _ = uX ^ (k + 2) := by rw [one_sub_uX_mul_X, hinv, mul_one, mul_one, ← pow_succ]

private lemma one_sub_X_sub_X_mul_HSeries_mul_rS (i : ℕ) :
    (1 - PowerSeries.X - PowerSeries.X * HSeries i) * (1 - uX) * rS (i + 1) = rS (i + 3) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [HSeries_zero, mul_zero, sub_zero]
    have h1 : (1 - PowerSeries.X) * (1 - uX) = 1 - 2 * uX := by
      linear_combination -one_sub_uX_mul_X
    rw [h1, rS_add_two 1, rS_two, rS_one]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hH : HSeries (k + 1) = uX * rS k * Ring.inverse (rS (k + 2)) := by
      simpa using HSeries_eq_recipS (m := k + 1) (by omega)
    rw [hH]; have hinv := Ring.inverse_mul_cancel _ (isUnit_rS (k + 2))
    calc (1 - PowerSeries.X - PowerSeries.X * (uX * rS k * Ring.inverse (rS (k + 2)))) *
          (1 - uX) * rS (k + 2)
        = (1 - 2 * uX) * rS (k + 2) - uX ^ 2 * rS k := by
            linear_combination -rS (k + 2) * one_sub_uX_mul_X - (uX * rS k) * one_sub_uX_mul_X -
              ((1 - uX) * PowerSeries.X * uX * rS k) * hinv
      _ = rS (k + 4) := by
            linear_combination -rS_add_two (k + 2) - rS_add_two (k + 1) - uX * rS_add_two k

/-- Closed `recipS` form `K_m = (1 + X)⁻¹ * uX ^ (m - 1) / (rS m * rS (m + 1))` for `m ≥ 1`. -/
theorem KSeries_eq_recipS {m : ℕ} (hm : 1 ≤ m) :
    KSeries m =
      Ring.inverse (1 + PowerSeries.X) * uX ^ (m - 1) * Ring.inverse (rS m * rS (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [KSeries_one, Nat.sub_self, pow_zero, mul_one, show (1 + 1 : ℕ) = 2 by rfl]
    have h1 : Ring.inverse (1 + PowerSeries.X) = 1 - uX := isUnit_one_add_X.mul_left_cancel
      (by rw [Ring.mul_inverse_cancel _ isUnit_one_add_X, one_add_X_mul_one_sub_uX])
    rw [h1, ← rS_two, rS_one, one_mul, Ring.mul_inverse_cancel _ (isUnit_rS 2)]
  | succ m hm ih =>
    rw [show m + 1 - 1 = m by omega]; have hrec := KSeries_rec (by omega : 2 ≤ m + 1)
    rw [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega, ih] at hrec
    have hstep := one_sub_X_sub_X_mul_HSeries_mul_rS (m - 1)
    rw [show m - 1 + 1 = m by omega, show m - 1 + 3 = m + 2 by omega] at hstep
    have hinv_r := Ring.inverse_mul_cancel _ ((isUnit_rS m).mul (isUnit_rS (m + 1)))
    refine isUnit_mul_rS_inv_eq ((isUnit_rS (m + 1)).mul (isUnit_rS (m + 2))) ?_
    calc KSeries (m + 1) * (rS (m + 1) * rS (m + 2))
        = (1 - PowerSeries.X - PowerSeries.X * HSeries (m - 1)) * KSeries (m + 1) *
            (1 - uX) * rS m * rS (m + 1) := by rw [← hstep]; ring
      _ = Ring.inverse (1 + PowerSeries.X) * uX ^ (m - 1) * ((1 - uX) * PowerSeries.X) *
            (Ring.inverse (rS m * rS (m + 1)) * (rS m * rS (m + 1))) := by rw [hrec]; ring
      _ = Ring.inverse (1 + PowerSeries.X) * uX ^ m := by
            rw [one_sub_uX_mul_X, hinv_r, mul_one, mul_assoc, ← pow_succ]; congr 2; omega

/-- Closed `recipS` form `P_m = (1 + X)⁻¹ * uX ^ m / (rS m * rS (m + 1) * rS (m + 2))` for
`m ≥ 1`. -/
theorem PSeries_eq_recipS {m : ℕ} (hm : 1 ≤ m) :
    PSeries m = Ring.inverse (1 + PowerSeries.X) * uX ^ m *
      Ring.inverse (rS m * rS (m + 1) * rS (m + 2)) := by
  rw [PSeries_eq_KSeries_mul_JSeries hm, KSeries_eq_recipS (by omega),
    JSeries_eq_recipS (m - 1), show m + 1 - 1 = m by omega, show m - 1 + 1 = m by omega]
  refine isUnit_mul_rS_inv_eq (((isUnit_rS m).mul (isUnit_rS (m + 1))).mul (isUnit_rS (m + 2))) ?_
  have h1 := Ring.inverse_mul_cancel _ ((isUnit_rS (m + 1)).mul (isUnit_rS (m + 2)))
  have h2 := Ring.inverse_mul_cancel _ (isUnit_rS m)
  calc Ring.inverse (1 + PowerSeries.X) * uX ^ m * Ring.inverse (rS (m + 1) * rS (m + 2)) *
        Ring.inverse (rS m) * (rS m * rS (m + 1) * rS (m + 2))
      = Ring.inverse (1 + PowerSeries.X) * uX ^ m *
          (Ring.inverse (rS (m + 1) * rS (m + 2)) * (rS (m + 1) * rS (m + 2))) *
          (Ring.inverse (rS m) * rS m) := by ring
    _ = Ring.inverse (1 + PowerSeries.X) * uX ^ m := by rw [h1, h2, mul_one, mul_one]

private lemma coeff_QSeries_eq_zero_of_lt {m i : ℕ} (hi : i < m) :
    PowerSeries.coeff (R := ℚ) i (QSeries m) = 0 := by
  rw [coeff_QSeries]; change ((catalanNoLevelMaxWords i m).card : ℚ) = 0
  have h0 : catalanNoLevelMaxWords i m = ∅ := by
    ext w; simp only [mem_catalanNoLevelMaxWords_iff, Finset.notMem_empty, iff_false, not_and]
    intro hl hc _ hmax; have := foldr_max_le_length_of_isCatalanWord hc; omega
  simp [h0]

private lemma coeff_PSeries_eq_zero_of_lt {m i : ℕ} (hi : i < m) :
    PowerSeries.coeff (R := ℚ) i (PSeries m) = 0 := by
  rw [coeff_PSeries]; change ((catalanAvoid12MaxWords i m).card : ℚ) = 0
  have h0 : catalanAvoid12MaxWords i m = ∅ := by
    ext w; simp only [mem_catalanAvoid12MaxWords_iff, Finset.notMem_empty, iff_false, not_and]
    intro hl hc _ hmax; have := foldr_max_le_length_of_isCatalanWord hc; omega
  simp [h0]

private lemma coeff_one_add_X_pow_rat (k r : ℕ) :
    PowerSeries.coeff (R := ℚ) r ((1 + PowerSeries.X : ℚ⟦X⟧) ^ k) = (Nat.choose k r : ℚ) := by
  induction k generalizing r with
  | zero => cases r <;> simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih]
    rcases r with _ | r; · simp [PowerSeries.coeff_zero_mul_X]
    rw [mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul, ih, Nat.choose_succ_succ]
    push_cast; ring

/-- Formal generating-series decomposition `∑_{m ≥ 1} (1 + X)^m Q_m(X) = ∑_{n ≥ 1} c_n(1-11) X^n`
in `ℚ⟦X⟧`. -/
theorem hasSum_catalanAvoid12Series_111 :
    HasSum (fun m : ℕ ↦ (1 + PowerSeries.X) ^ (m + 1) * QSeries (m + 1))
      (catalanAvoid12Series ℚ 1 1 1) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  have hfin : ∀ m ∉ Finset.range d,
      PowerSeries.coeff d ((1 + PowerSeries.X) ^ (m + 1) * QSeries (m + 1)) = 0 := by
    intro m hm; rw [Finset.mem_range, not_lt] at hm; rw [PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun kl hkl ↦ by
      rw [Finset.mem_antidiagonal] at hkl; rw [coeff_QSeries_eq_zero_of_lt (by omega), mul_zero]
  have heq : ∑ m ∈ Finset.range d,
      PowerSeries.coeff d ((1 + PowerSeries.X) ^ (m + 1) * QSeries (m + 1)) =
      PowerSeries.coeff d (catalanAvoid12Series ℚ 1 1 1) := by
    rcases d with _ | n; · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [coeff_catalanAvoid12Series_succ, c12_111_eq_sum_choose_qCount (by omega)]; push_cast
    have hcoeff (m : ℕ) :
        PowerSeries.coeff (n + 1) ((1 + PowerSeries.X) ^ (m + 1) * QSeries (m + 1)) =
          ∑ i ∈ Finset.Icc 1 (n + 1),
            (Nat.choose (m + 1) (n + 1 - i) : ℚ) * (qCount i (m + 1) : ℚ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k i ↦ PowerSeries.coeff k ((1 + PowerSeries.X) ^ (m + 1)) *
          PowerSeries.coeff i (QSeries (m + 1))),
        ← Finset.sum_range_reflect (fun k ↦
          PowerSeries.coeff k ((1 + PowerSeries.X) ^ (m + 1)) *
            PowerSeries.coeff (n + 1 - k) (QSeries (m + 1))) (n + 2)]
      have h0 : qCount 0 (m + 1) = 0 := by
        simpa [coeff_QSeries] using coeff_QSeries_eq_zero_of_lt (Nat.succ_pos m)
      have hrefl : ∑ k ∈ Finset.range (n + 2),
          PowerSeries.coeff (n + 2 - 1 - k) ((1 + PowerSeries.X) ^ (m + 1)) *
            PowerSeries.coeff (n + 1 - (n + 2 - 1 - k)) (QSeries (m + 1)) =
          ∑ k ∈ Finset.range (n + 2),
          PowerSeries.coeff (n + 1 - k) ((1 + PowerSeries.X) ^ (m + 1)) *
            PowerSeries.coeff k (QSeries (m + 1)) := Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [show n + 2 - 1 - k = n + 1 - k by omega, show n + 1 - (n + 1 - k) = k by omega]
      rw [hrefl, Finset.sum_range_succ']
      simp only [coeff_QSeries, h0, Nat.cast_zero, mul_zero, add_zero]
      exact Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hi; omega),
          by simp only [Finset.mem_Icc] at hi; omega⟩)
        (fun _ _ ↦ by rw [coeff_one_add_X_pow_rat, mul_comm])
    simp_rw [hcoeff]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    rw [(Finset.sum_subset (Finset.range_mono hi.2) fun m _ hm2 ↦ by
      rw [Finset.mem_range, not_lt] at hm2
      have hq0 : qCount i (m + 1) = 0 := by
        simpa [coeff_QSeries] using coeff_QSeries_eq_zero_of_lt (m := m + 1) (i := i) (by omega)
      simp [hq0]).symm]
    exact Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj; omega),
        by simp only [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [← heq]; exact hasSum_sum_of_ne_finset_zero hfin

/-- Closed `recipS` formal `HasSum` identity for `catalanAvoid12Series ℚ 1 1 1`. -/
theorem hasSum_catalanAvoid12Series_111_recipS :
    HasSum (fun m : ℕ ↦ (1 + PowerSeries.X) ^ (m + 1) *
      (uX ^ (m + 1) * Ring.inverse (rS (m + 1) * rS (m + 2))))
      (catalanAvoid12Series ℚ 1 1 1) := by
  simpa only [fun m ↦ QSeries_eq_recipS (Nat.succ_pos m)] using hasSum_catalanAvoid12Series_111

/-- Formal generating-series decomposition `∑_{m ≥ 1} P_m(X) = ∑_{n ≥ 1} c_n(2-11) X^n` in
`ℚ⟦X⟧`. -/
theorem hasSum_catalanAvoid12Series_211 :
    HasSum (fun m : ℕ ↦ PSeries (m + 1)) (catalanAvoid12Series ℚ 2 1 1) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  have hfin : ∀ m ∉ Finset.range d, PowerSeries.coeff d (PSeries (m + 1)) = 0 := fun m hm ↦
    coeff_PSeries_eq_zero_of_lt (by rw [Finset.mem_range, not_lt] at hm; omega)
  have heq : ∑ m ∈ Finset.range d, PowerSeries.coeff d (PSeries (m + 1)) =
      PowerSeries.coeff d (catalanAvoid12Series ℚ 2 1 1) := by
    rcases d with _ | n; · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [coeff_catalanAvoid12Series_succ, c12_211_eq_sum_pCount (Nat.succ_pos n)]; push_cast
    exact Finset.sum_congr rfl fun m _ ↦ by rw [coeff_PSeries]
  rw [← heq]; exact hasSum_sum_of_ne_finset_zero hfin

/-- Closed `recipS` formal `HasSum` identity for `catalanAvoid12Series ℚ 2 1 1`. -/
theorem hasSum_catalanAvoid12Series_211_recipS :
    HasSum (fun m : ℕ ↦ Ring.inverse (1 + PowerSeries.X) * uX ^ (m + 1) *
      Ring.inverse (rS (m + 1) * rS (m + 2) * rS (m + 3)))
      (catalanAvoid12Series ℚ 2 1 1) := by
  simpa only [fun m ↦ PSeries_eq_recipS (Nat.succ_pos m)] using hasSum_catalanAvoid12Series_211

/-! ### Real Chebyshev `U` generating function formulas on `0 < t < 1 / 4` -/

/-- Transformed Chebyshev argument `s = √(1 + t) / (2 * √t)` for `t > 0`. -/
noncomputable def chebyshevArg (t : ℝ) : ℝ := Real.sqrt (1 + t) / (2 * Real.sqrt t)
theorem chebyshevArg_def (t : ℝ) :
    chebyshevArg t = Real.sqrt (1 + t) / (2 * Real.sqrt t) := by unfold chebyshevArg; rfl

private lemma abs_coeff_uX_le_one : ∀ n : ℕ, |((PowerSeries.coeff (R := ℚ) n uX) : ℝ)| ≤ 1
  | 0 => by simp
  | 1 => by
    have h := congrArg (PowerSeries.coeff (R := ℚ) 1) one_add_X_mul_uX
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_uX, add_zero,
      PowerSeries.coeff_X] at h
    simp [h]
  | n + 2 => by
    have h := congrArg (PowerSeries.coeff (R := ℚ) (n + 2)) one_add_X_mul_uX
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
      ite_false_eq (by omega)] at h
    rw [eq_neg_of_add_eq_zero_left h, Rat.cast_neg, abs_neg]
    exact abs_coeff_uX_le_one (n + 1)

/-- `uX = X / (1 + X)` is absolutely summable at every real `t` with `|t| < 1`. -/
theorem absSummableAt_uX {t : ℝ} (ht : |t| < 1) : AbsSummableAt uX t :=
  absSummableAt_of_coeff_le_pow (C := 1) (R := 1) (by norm_num) (by linarith) fun n ↦ by
    simpa using abs_coeff_uX_le_one n

/-- Real evaluation `evalAt uX t = t / (1 + t)` for `|t| < 1`. -/
theorem evalAt_uX {t : ℝ} (ht : |t| < 1) : evalAt uX t = t / (1 + t) := by
  have h1 : AbsSummableAt (1 + PowerSeries.X) t := (absSummableAt_one t).add (absSummableAt_X t)
  have hmul := congrArg (evalAt · t) one_add_X_mul_uX
  rw [evalAt_mul h1 (absSummableAt_uX ht), evalAt_add (absSummableAt_one t) (absSummableAt_X t),
    evalAt_one, evalAt_X] at hmul
  exact eq_div_of_mul_eq (by linarith [(abs_lt.mp ht).1] : (1 + t : ℝ) ≠ 0) (by linarith)

/-- Every rational polynomial evaluated at `uX` is absolutely summable and evaluates to the
mapped real polynomial at `t / (1 + t)` whenever `|t| < 1`. -/
theorem absSummableAt_and_evalAt_aeval_uX (p : Polynomial ℚ) {t : ℝ} (ht : |t| < 1) :
    AbsSummableAt (Polynomial.aeval uX p) t ∧
      evalAt (Polynomial.aeval uX p) t = (p.map (algebraMap ℚ ℝ)).eval (t / (1 + t)) := by
  induction p using Polynomial.induction_on with
  | C q =>
    have hC : Polynomial.aeval uX (Polynomial.C q) = PowerSeries.C q := by
      simp [Polynomial.aeval_C]
    rw [hC]; exact ⟨absSummableAt_C q t, by simp [Polynomial.map_C]⟩
  | add p q ihp ihq =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add]
    exact ⟨ihp.1.add ihq.1, by rw [evalAt_add ihp.1 ihq.1, ihp.2, ihq.2]⟩
  | monomial n q ih =>
    have hsplit : Polynomial.C q * Polynomial.X ^ (n + 1) =
        (Polynomial.C q * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [hsplit, map_mul, Polynomial.aeval_X, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_X]
    exact ⟨ih.1.mul (absSummableAt_uX ht),
      by rw [evalAt_mul ih.1 (absSummableAt_uX ht), ih.2, evalAt_uX ht]⟩

/-- `rS k` is absolutely summable at `t` whenever `|t| < 1`. -/
theorem absSummableAt_rS (k : ℕ) {t : ℝ} (ht : |t| < 1) : AbsSummableAt (rS k) t :=
  rS_def k ▸ (absSummableAt_and_evalAt_aeval_uX (PaperLib.Polynomial.Chebyshev.recipS ℚ k) ht).1

/-- Real evaluation `evalAt (rS k) t = (recipS ℝ k).eval (t / (1 + t))` for `|t| < 1`. -/
theorem evalAt_rS (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    evalAt (rS k) t = (PaperLib.Polynomial.Chebyshev.recipS ℝ k).eval (t / (1 + t)) := by
  rw [rS_def, (absSummableAt_and_evalAt_aeval_uX (PaperLib.Polynomial.Chebyshev.recipS ℚ k) ht).2,
    PaperLib.Polynomial.Chebyshev.map_recipS]

private lemma abs_lt_quarter_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    |t| < 1 / 4 := by rw [abs_of_pos ht.1]; exact ht.2
private lemma abs_lt_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) : |t| < 1 :=
  (abs_lt_quarter_of_mem_Ioo ht).trans (by norm_num)

private lemma div_one_add_pos_and_le_quarter {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    0 < t / (1 + t) ∧ t / (1 + t) ≤ 1 / 4 := by
  have h1 : 0 < 1 + t := by linarith [ht.1]
  exact ⟨div_pos ht.1 h1, (div_le_iff₀ h1).mpr (by linarith [ht.2])⟩

private lemma inv_two_mul_sqrt_div_eq_chebyshevArg {t : ℝ} (ht : 0 < t) :
    1 / (2 * Real.sqrt (t / (1 + t))) = chebyshevArg t := by
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs1 : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [Real.sqrt_div ht.le, chebyshevArg_def]; field_simp

/-- Chebyshev `U` bridge for `evalAt (rS k) t` on `t ∈ (0, 1 / 4)`. -/
theorem evalAt_rS_eq_sqrt_pow_mul_chebyshevU {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) (k : ℕ) :
    evalAt (rS k) t =
      Real.sqrt (t / (1 + t)) ^ k * (Polynomial.Chebyshev.U ℝ k).eval (chebyshevArg t) := by
  rw [evalAt_rS k (abs_lt_one_of_mem_Ioo ht),
    PaperLib.Polynomial.Chebyshev.eval_recipS_eq_real_sqrt_mul_U
      (div_one_add_pos_and_le_quarter ht).1 k,
    inv_two_mul_sqrt_div_eq_chebyshevArg ht.1]

/-- Strict positivity of `evalAt (rS k) t` on `t ∈ (0, 1 / 4)`. -/
theorem evalAt_rS_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) (k : ℕ) :
    0 < evalAt (rS k) t := by
  obtain ⟨hx_pos, hx_le⟩ := div_one_add_pos_and_le_quarter ht
  rw [evalAt_rS k (abs_lt_one_of_mem_Ioo ht)]
  exact PaperLib.Polynomial.Chebyshev.eval_recipS_pos_of_mem_Icc hx_pos.le hx_le k

/-- Strict positivity of `(Polynomial.Chebyshev.U ℝ k).eval (chebyshevArg t)` on
`t ∈ (0, 1 / 4)`, guarding all Chebyshev denominators. -/
theorem eval_chebyshevU_chebyshevArg_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) (k : ℕ) :
    0 < (Polynomial.Chebyshev.U ℝ k).eval (chebyshevArg t) := by
  have hrS := evalAt_rS_pos ht k; rw [evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht k] at hrS
  exact pos_of_mul_pos_right hrS (pow_nonneg (Real.sqrt_nonneg _) k)

private lemma absSummableAt_of_nat_le_four_pow {F : ℚ⟦X⟧} {t : ℝ} (ht : |t| < 1 / 4)
    (c : ℕ → ℕ) (hc : ∀ n, PowerSeries.coeff (R := ℚ) n F = c n) (hb : ∀ n, c n ≤ 4 ^ n) :
    AbsSummableAt F t := by
  refine absSummableAt_of_coeff_le_pow (C := 1) (R := 4) (by norm_num) (by linarith) fun n ↦ ?_
  rw [hc n, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), one_mul]; exact_mod_cast hb n

/-- `JSeries m` is absolutely summable at every `t` with `|t| < 1 / 4`. -/
theorem absSummableAt_JSeries (m : ℕ) {t : ℝ} (ht : |t| < 1 / 4) :
    AbsSummableAt (JSeries m) t := by
  refine absSummableAt_of_coeff_le_pow (C := ((m + 1 : ℝ) * 4 ^ m)) (R := 4)
    (by norm_num) (by linarith) fun n ↦ ?_
  rw [coeff_JSeries_eq_jCount, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hcast : (jCount n m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + m) := by
    exact_mod_cast jCount_le_mul_four_pow n m
  simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hcast

/-- `HSeries m` is absolutely summable at every `t` with `|t| < 1 / 4`. -/
theorem absSummableAt_HSeries (m : ℕ) {t : ℝ} (ht : |t| < 1 / 4) :
    AbsSummableAt (HSeries m) t := by
  refine absSummableAt_of_coeff_le_pow (C := ((m + 1 : ℝ) * 4 ^ m)) (R := 4)
    (by norm_num) (by linarith) fun n ↦ ?_
  rw [coeff_HSeries_eq_hCount, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hcast : (hCount n m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + m) := by
    exact_mod_cast (hCount_le_jCount n m).trans (jCount_le_mul_four_pow n m)
  simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using hcast

/-- `GSeries m` is absolutely summable at every `t` with `|t| < 1 / 4`. -/
theorem absSummableAt_GSeries (m : ℕ) {t : ℝ} (ht : |t| < 1 / 4) : AbsSummableAt (GSeries m) t :=
  absSummableAt_of_nat_le_four_pow ht (gCount · m) (coeff_GSeries_eq_gCount m)
    (gCount_le_four_pow · m)

/-- `QSeries m` is absolutely summable at every `t` with `|t| < 1 / 4`. -/
theorem absSummableAt_QSeries (m : ℕ) {t : ℝ} (ht : |t| < 1 / 4) : AbsSummableAt (QSeries m) t :=
  absSummableAt_of_nat_le_four_pow ht (qCount · m) (coeff_QSeries m) (qCount_le_four_pow · m)

/-- `PSeries m` is absolutely summable at every `t` with `|t| < 1 / 4`. -/
theorem absSummableAt_PSeries (m : ℕ) {t : ℝ} (ht : |t| < 1 / 4) : AbsSummableAt (PSeries m) t :=
  absSummableAt_of_nat_le_four_pow ht (pCount · m) (coeff_PSeries m) (pCount_le_four_pow · m)

private lemma evalAt_eq_div_of_eq_mul_inv {F A u : ℚ⟦X⟧} {t : ℝ} (hu : IsUnit u)
    (hEq : F = A * Ring.inverse u) (hF : AbsSummableAt F t) (hU : AbsSummableAt u t)
    (hU_ne : evalAt u t ≠ 0) : evalAt F t = evalAt A t / evalAt u t := by
  have hm : F * u = A := by rw [hEq, mul_assoc, Ring.inverse_mul_cancel u hu, mul_one]
  have hev := congrArg (evalAt · t) hm; rw [evalAt_mul hF hU] at hev
  exact eq_div_of_mul_eq hU_ne hev

private lemma inv_sqrt_div_pow_eq_rpow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (Real.sqrt (t / (1 + t)) ^ k)⁻¹ = ((1 + t) / t) ^ ((k : ℝ) / 2) := by
  have h1 : 0 < 1 + t := by linarith
  have hy : 0 < (1 + t) / t := div_pos h1 ht
  have hinv : (Real.sqrt (t / (1 + t)))⁻¹ = Real.sqrt ((1 + t) / t) := by
    rw [Real.sqrt_div ht.le, Real.sqrt_div h1.le, inv_div]
  rw [← inv_pow, hinv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  congr 1; ring

/-- Closed Chebyshev `U` evaluation of `HSeries m` on `t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem evalAt_HSeries_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    evalAt (HSeries m) t = ((Polynomial.Chebyshev.U ℝ (m - 1)).eval (chebyshevArg t)) /
      ((Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t)) := by
  have ht1 := abs_lt_one_of_mem_Ioo ht
  rw [evalAt_eq_div_of_eq_mul_inv (isUnit_rS (m + 1)) (HSeries_eq_recipS hm)
    (absSummableAt_HSeries m (abs_lt_quarter_of_mem_Ioo ht)) (absSummableAt_rS (m + 1) ht1)
    (evalAt_rS_pos ht (m + 1)).ne',
    evalAt_mul (absSummableAt_uX ht1) (absSummableAt_rS (m - 1) ht1), evalAt_uX ht1,
    evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht (m - 1),
    evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht (m + 1), Nat.cast_sub hm, Nat.cast_one]
  set r := Real.sqrt (t / (1 + t))
  have hr_ne := pow_ne_zero (m + 1) (Real.sqrt_pos.mpr (div_one_add_pos_and_le_quarter ht).1).ne'
  have hr_sq : t / (1 + t) = r ^ 2 := (Real.sq_sqrt (div_one_add_pos_and_le_quarter ht).1.le).symm
  have hr_pow : r ^ 2 * r ^ (m - 1) = r ^ (m + 1) := by
    rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
  rw [hr_sq, ← mul_assoc, hr_pow]; push_cast; exact mul_div_mul_left _ _ hr_ne

/-- Convergent real generating function of `hCount n m` in terms of Chebyshev polynomials `U` on
`t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem hasSum_hCount_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (hCount n m : ℝ) * t ^ n)
      (((Polynomial.Chebyshev.U ℝ (m - 1)).eval (chebyshevArg t)) /
        ((Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t))) := by
  simpa only [coeff_HSeries_eq_hCount, Rat.cast_natCast, evalAt_HSeries_eq_chebyshevU hm ht] using
    (absSummableAt_HSeries m (abs_lt_quarter_of_mem_Ioo ht)).hasSum

/-- Closed Chebyshev `U` evaluation of `JSeries m` on `t ∈ (0, 1 / 4)`. -/
theorem evalAt_JSeries_eq_chebyshevU (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    evalAt (JSeries m) t = (((1 + t) / t) ^ (((m : ℝ) + 1) / 2)) /
      ((Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t)) := by
  rw [evalAt_eq_div_of_eq_mul_inv (isUnit_rS (m + 1)) (by rw [JSeries_eq_recipS m, one_mul])
    (absSummableAt_JSeries m (abs_lt_quarter_of_mem_Ioo ht))
    (absSummableAt_rS (m + 1) (abs_lt_one_of_mem_Ioo ht)) (evalAt_rS_pos ht (m + 1)).ne',
    evalAt_one, evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht (m + 1)]
  have hpow := inv_sqrt_div_pow_eq_rpow ht.1 (m + 1)
  push_cast at hpow ⊢; rw [← hpow, one_div, mul_inv, ← div_eq_mul_inv]

/-- Convergent real generating function of `jCount n m` in terms of Chebyshev polynomials `U` on
`t ∈ (0, 1 / 4)`. -/
theorem hasSum_jCount_eq_chebyshevU (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (jCount n m : ℝ) * t ^ n)
      ((((1 + t) / t) ^ (((m : ℝ) + 1) / 2)) /
        ((Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t))) := by
  simpa only [coeff_JSeries_eq_jCount, Rat.cast_natCast, evalAt_JSeries_eq_chebyshevU m ht] using
    (absSummableAt_JSeries m (abs_lt_quarter_of_mem_Ioo ht)).hasSum

/-- Closed Chebyshev `U` evaluation of `GSeries m` on `t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem evalAt_GSeries_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    evalAt (GSeries m) t = ((t / (1 + t)) ^ (((m : ℝ) - 2) / 2)) /
      ((Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t)) := by
  have ht1 := abs_lt_one_of_mem_Ioo ht
  rw [evalAt_eq_div_of_eq_mul_inv (isUnit_rS m) (GSeries_eq_recipS hm)
    (absSummableAt_GSeries m (abs_lt_quarter_of_mem_Ioo ht)) (absSummableAt_rS m ht1)
    (evalAt_rS_pos ht m).ne', evalAt_pow (absSummableAt_uX ht1) (m - 1), evalAt_uX ht1,
    evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht m]
  set x := t / (1 + t); have hx_pos := (div_one_add_pos_and_le_quarter ht).1
  have hr_rpow : Real.sqrt x ^ m = x ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hrpow_mul : x ^ (m - 1) = x ^ ((m : ℝ) / 2) * x ^ (((m : ℝ) - 2) / 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_one, ← Real.rpow_add hx_pos]; congr 1; ring
  rw [hr_rpow, hrpow_mul]; exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx_pos _).ne'

/-- Convergent real generating function of `gCount n m` in terms of Chebyshev polynomials `U` on
`t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem hasSum_gCount_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (gCount n m : ℝ) * t ^ n)
      (((t / (1 + t)) ^ (((m : ℝ) - 2) / 2)) /
        ((Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t))) := by
  simpa only [coeff_GSeries_eq_gCount, Rat.cast_natCast, evalAt_GSeries_eq_chebyshevU hm ht] using
    (absSummableAt_GSeries m (abs_lt_quarter_of_mem_Ioo ht)).hasSum

/-- Closed Chebyshev `U` evaluation of `QSeries m` on `t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem evalAt_QSeries_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    evalAt (QSeries m) t = Real.sqrt (1 + t) /
      (Real.sqrt t * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t)) := by
  have ht1 := abs_lt_one_of_mem_Ioo ht
  have hr2_abs := (absSummableAt_rS m ht1).mul (absSummableAt_rS (m + 1) ht1)
  have hr2_ne : evalAt (rS m * rS (m + 1)) t ≠ 0 := by
    rw [evalAt_mul (absSummableAt_rS m ht1) (absSummableAt_rS (m + 1) ht1)]
    exact mul_ne_zero (evalAt_rS_pos ht m).ne' (evalAt_rS_pos ht (m + 1)).ne'
  rw [evalAt_eq_div_of_eq_mul_inv ((isUnit_rS m).mul (isUnit_rS (m + 1))) (QSeries_eq_recipS hm)
    (absSummableAt_QSeries m (abs_lt_quarter_of_mem_Ioo ht)) hr2_abs hr2_ne,
    evalAt_pow (absSummableAt_uX ht1) m, evalAt_uX ht1,
    evalAt_mul (absSummableAt_rS m ht1) (absSummableAt_rS (m + 1) ht1),
    evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht m, evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht (m + 1)]
  set r := Real.sqrt (t / (1 + t)); have hx_pos := (div_one_add_pos_and_le_quarter ht).1
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have hrm_ne : r ^ m ≠ 0 := pow_ne_zero m hr_ne; have hst_ne := (Real.sqrt_pos.mpr ht.1).ne'
  have hs1_ne := (Real.sqrt_pos.mpr (by linarith [ht.1] : 0 < 1 + t)).ne'
  have hUm_ne := (eval_chebyshevU_chebyshevArg_pos ht m).ne'
  have hUm1_ne : (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (chebyshevArg t) ≠ 0 := by
    exact_mod_cast (eval_chebyshevU_chebyshevArg_pos ht (m + 1)).ne'
  have hr_xm : (t / (1 + t)) ^ m = r ^ m * r ^ m := by rw [← Real.sq_sqrt hx_pos.le, sq, mul_pow]
  rw [hr_xm, pow_succ r m]; push_cast
  have hsimp : r ^ m * r ^ m /
      (r ^ m * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (r ^ m * r * (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (chebyshevArg t))) =
      1 / (r * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (chebyshevArg t)) := by field_simp
  rw [hsimp, show r = Real.sqrt t / Real.sqrt (1 + t) from Real.sqrt_div ht.1.le (1 + t)]
  field_simp

/-- Convergent real generating function of `qCount n m` in terms of Chebyshev polynomials `U` on
`t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem hasSum_qCount_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (qCount n m : ℝ) * t ^ n)
      (Real.sqrt (1 + t) / (Real.sqrt t * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t))) := by
  simpa only [coeff_QSeries, Rat.cast_natCast, evalAt_QSeries_eq_chebyshevU hm ht] using
    (absSummableAt_QSeries m (abs_lt_quarter_of_mem_Ioo ht)).hasSum

/-- Closed Chebyshev `U` evaluation of `PSeries m` on `t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem evalAt_PSeries_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    evalAt (PSeries m) t = (((1 + t) / t) ^ (((m : ℝ) + 1) / 2)) /
      (t * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t)) := by
  have ht1 := abs_lt_one_of_mem_Ioo ht; have ht4 := abs_lt_quarter_of_mem_Ioo ht
  have h1X : AbsSummableAt (1 + PowerSeries.X) t := (absSummableAt_one t).add (absSummableAt_X t)
  have hr2 := (absSummableAt_rS m ht1).mul (absSummableAt_rS (m + 1) ht1)
  have hr3 := hr2.mul (absSummableAt_rS (m + 2) ht1)
  have hEq : (1 + PowerSeries.X) * PSeries m =
      uX ^ m * Ring.inverse (rS m * rS (m + 1) * rS (m + 2)) := by
    rw [PSeries_eq_recipS hm, ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ isUnit_one_add_X, one_mul]
  have hr3_ne : evalAt (rS m * rS (m + 1) * rS (m + 2)) t ≠ 0 := by
    rw [evalAt_mul hr2 (absSummableAt_rS (m + 2) ht1),
      evalAt_mul (absSummableAt_rS m ht1) (absSummableAt_rS (m + 1) ht1)]
    exact mul_ne_zero (mul_ne_zero (evalAt_rS_pos ht m).ne' (evalAt_rS_pos ht (m + 1)).ne')
      (evalAt_rS_pos ht (m + 2)).ne'
  have hev := evalAt_eq_div_of_eq_mul_inv
    (((isUnit_rS m).mul (isUnit_rS (m + 1))).mul (isUnit_rS (m + 2)))
    hEq (h1X.mul (absSummableAt_PSeries m ht4)) hr3 hr3_ne
  rw [evalAt_mul h1X (absSummableAt_PSeries m ht4),
    evalAt_add (absSummableAt_one t) (absSummableAt_X t), evalAt_one, evalAt_X,
    evalAt_pow (absSummableAt_uX ht1) m, evalAt_uX ht1,
    evalAt_mul hr2 (absSummableAt_rS (m + 2) ht1),
    evalAt_mul (absSummableAt_rS m ht1) (absSummableAt_rS (m + 1) ht1),
    evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht m, evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht (m + 1),
    evalAt_rS_eq_sqrt_pow_mul_chebyshevU ht (m + 2)] at hev
  set r := Real.sqrt (t / (1 + t)); have hx_pos := (div_one_add_pos_and_le_quarter ht).1
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have hrm_ne : r ^ m ≠ 0 := pow_ne_zero m hr_ne; have ht_ne := ht.1.ne'
  have hrm1_ne : r ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr_ne
  have h1_ne : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
  have hr_sq : t / (1 + t) = r ^ 2 := (Real.sq_sqrt hx_pos.le).symm
  have hr_xm : (t / (1 + t)) ^ m = r ^ m * r ^ m := by rw [hr_sq, sq, mul_pow]
  have hpow : (r ^ (m + 1))⁻¹ = ((1 + t) / t) ^ ((((m + 1 : ℕ) : ℝ)) / 2) :=
    inv_sqrt_div_pow_eq_rpow ht.1 (m + 1)
  have hU0_ne := (eval_chebyshevU_chebyshevArg_pos ht m).ne'
  have hU1_ne : (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (chebyshevArg t) ≠ 0 := by
    exact_mod_cast (eval_chebyshevU_chebyshevArg_pos ht (m + 1)).ne'
  have hU2_ne : (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 2)).eval (chebyshevArg t) ≠ 0 := by
    exact_mod_cast (eval_chebyshevU_chebyshevArg_pos ht (m + 2)).ne'
  rw [hr_xm, pow_add r m 2] at hev; push_cast at hev hpow ⊢
  have hsimp : r ^ m * r ^ m /
      (r ^ m * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (r ^ (m + 1) * (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (chebyshevArg t)) *
        (r ^ m * r ^ 2 * (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 2)).eval (chebyshevArg t))) =
      1 / (r ^ 2 * r ^ (m + 1) * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 2)).eval (chebyshevArg t)) := by field_simp
  rw [hsimp] at hev
  have hp_eq : evalAt (PSeries m) t = ((1 + t) * evalAt (PSeries m) t) / (1 + t) := by field_simp
  rw [hp_eq, hev, div_div, ← hr_sq, ← hpow]; field_simp

/-- Convergent real generating function of `pCount n m` in terms of Chebyshev polynomials `U` on
`t ∈ (0, 1 / 4)` for `m ≥ 1`. -/
theorem hasSum_pCount_eq_chebyshevU {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (pCount n m : ℝ) * t ^ n)
      ((((1 + t) / t) ^ (((m : ℝ) + 1) / 2)) /
        (t * (Polynomial.Chebyshev.U ℝ m).eval (chebyshevArg t) *
           (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
           (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t))) := by
  simpa only [coeff_PSeries, Rat.cast_natCast, evalAt_PSeries_eq_chebyshevU hm ht] using
    (absSummableAt_PSeries m (abs_lt_quarter_of_mem_Ioo ht)).hasSum

/-- Monotone/Tonelli interchange for formal `HasSum` of non-negative series at `t ≥ 0`. -/
private theorem hasSum_evalAt_of_nonneg {G : ℕ → ℚ⟦X⟧} {F : ℚ⟦X⟧} {t : ℝ}
    (hformal : HasSum G F) (ht : 0 ≤ t) (hG_abs : ∀ i : ℕ, AbsSummableAt (G i) t)
    (hF_abs : AbsSummableAt F t)
    (hG_nonneg : ∀ i n : ℕ, 0 ≤ PowerSeries.coeff (R := ℚ) n (G i)) :
    HasSum (fun i : ℕ ↦ evalAt (G i) t) (evalAt F t) := by
  have hterm_nonneg : ∀ i n : ℕ,
      0 ≤ ((PowerSeries.coeff (R := ℚ) n (G i)) : ℝ) * t ^ n := fun i n ↦
    mul_nonneg (Rat.cast_nonneg.mpr (hG_nonneg i n)) (pow_nonneg ht n)
  have hnorm_eq : ∀ i : ℕ,
      (∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n (G i)) : ℝ) * t ^ n|) = evalAt (G i) t := by
    intro i; rw [evalAt_def]; exact tsum_congr fun n ↦ abs_of_nonneg (hterm_nonneg i n)
  have hev_nonneg : ∀ i : ℕ, 0 ≤ evalAt (G i) t := fun i ↦ by
    rw [evalAt_def]; exact tsum_nonneg (hterm_nonneg i)
  have hsum_le : ∀ u : Finset ℕ, ∑ i ∈ u, evalAt (G i) t ≤ evalAt F t := by
    intro u; rw [← evalAt_sum u fun i _ ↦ hG_abs i, evalAt_def, evalAt_def]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (absSummableAt_sum u fun i _ ↦ hG_abs i).summable hF_abs.summable
    have hc := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hformal n
    have hcr : HasSum (fun i : ℕ ↦ ((PowerSeries.coeff (R := ℚ) n (G i)) : ℝ))
        ((PowerSeries.coeff (R := ℚ) n F) : ℝ) := hc.map (Rat.castHom ℝ) (by fun_prop)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht n)
    rw [map_sum, Rat.cast_sum]
    exact sum_le_hasSum u (fun i _ ↦ Rat.cast_nonneg.mpr (hG_nonneg i n)) hcr
  have hdom : Summable fun i : ℕ ↦
      ∑' n : ℕ, |((PowerSeries.coeff (R := ℚ) n (G i)) : ℝ) * t ^ n| := by
    simp_rw [hnorm_eq]; exact summable_of_sum_le hev_nonneg hsum_le
  exact (hasSum_evalAt_of_summable_norm hformal hG_abs hdom).2

/-- Convergent real Chebyshev `U` generating function for `1-11`-avoiding Catalan words on
`t ∈ (0, 1 / 4)`. -/
theorem c12_111_real_gf_eq_chebyshevU {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (c12 1 1 1 (n + 1) : ℝ) * t ^ (n + 1))
        (evalAt (catalanAvoid12Series ℚ 1 1 1) t) ∧
      HasSum (fun m : ℕ ↦ (1 + t) ^ (m + 2) /
          (Real.sqrt (t * (1 + t)) * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
            (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t)))
        (evalAt (catalanAvoid12Series ℚ 1 1 1) t) ∧
      (∑' n : ℕ, (c12 1 1 1 (n + 1) : ℝ) * t ^ (n + 1)) = ∑' m : ℕ, (1 + t) ^ (m + 2) /
        (Real.sqrt (t * (1 + t)) * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
          (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t)) := by
  have ht4 := abs_lt_quarter_of_mem_Ioo ht
  have h1X : AbsSummableAt (1 + PowerSeries.X) t := (absSummableAt_one t).add (absSummableAt_X t)
  have hlhs := hasSum_catalanAvoid12Series_real 1 1 1 ht4
  have hG_nonneg : ∀ m n : ℕ,
      0 ≤ PowerSeries.coeff (R := ℚ) n ((1 + PowerSeries.X) ^ (m + 1) * QSeries (m + 1)) := by
    intro m n; rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun kl _ ↦ by
      rw [coeff_one_add_X_pow_rat, coeff_QSeries]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrhs := hasSum_evalAt_of_nonneg hasSum_catalanAvoid12Series_111 ht.1.le
    (fun m ↦ (h1X.pow (m + 1)).mul (absSummableAt_QSeries (m + 1) ht4))
    (absSummableAt_catalanAvoid12Series 1 1 1 ht4) hG_nonneg
  have hterm : (fun m : ℕ ↦ evalAt ((1 + PowerSeries.X) ^ (m + 1) * QSeries (m + 1)) t) =
      fun m : ℕ ↦ (1 + t) ^ (m + 2) /
        (Real.sqrt (t * (1 + t)) * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
          (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t)) := by
    funext m; have h1 : 0 < 1 + t := by linarith [ht.1]
    have hs1_ne : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    rw [evalAt_mul (h1X.pow (m + 1)) (absSummableAt_QSeries (m + 1) ht4),
      evalAt_pow h1X (m + 1), evalAt_add (absSummableAt_one t) (absSummableAt_X t),
      evalAt_one, evalAt_X, evalAt_QSeries_eq_chebyshevU (Nat.succ_pos m) ht,
      Real.sqrt_mul ht.1.le (1 + t)]
    have hnum : (1 + t) ^ (m + 2) =
        (1 + t) ^ (m + 1) * (Real.sqrt (1 + t) * Real.sqrt (1 + t)) := by
      rw [Real.mul_self_sqrt h1.le, pow_succ]
    rw [hnum]; push_cast; rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring]; field_simp
  rw [hterm] at hrhs; exact ⟨hlhs, hrhs, hlhs.tsum_eq.trans hrhs.tsum_eq.symm⟩

/-- Direct `tsum` identity for `c12 1 1 1` on `t ∈ (0, 1 / 4)`. -/
theorem tsum_c12_111_eq_chebyshevU {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (∑' n : ℕ, (c12 1 1 1 (n + 1) : ℝ) * t ^ (n + 1)) = ∑' m : ℕ, (1 + t) ^ (m + 2) /
      (Real.sqrt (t * (1 + t)) * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
        (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t)) :=
  (c12_111_real_gf_eq_chebyshevU ht).2.2

/-- Convergent real Chebyshev `U` generating function for `2-11`-avoiding Catalan words on
`t ∈ (0, 1 / 4)`. -/
theorem c12_211_real_gf_eq_chebyshevU {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ (c12 2 1 1 (n + 1) : ℝ) * t ^ (n + 1))
        (evalAt (catalanAvoid12Series ℚ 2 1 1) t) ∧
      HasSum (fun m : ℕ ↦ (((1 + t) / t) ^ (((m : ℝ) + 2) / 2)) /
          (t * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
            (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t) *
            (Polynomial.Chebyshev.U ℝ (m + 3)).eval (chebyshevArg t)))
        (evalAt (catalanAvoid12Series ℚ 2 1 1) t) ∧
      (∑' n : ℕ, (c12 2 1 1 (n + 1) : ℝ) * t ^ (n + 1)) =
        ∑' m : ℕ, (((1 + t) / t) ^ (((m : ℝ) + 2) / 2)) /
          (t * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
            (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t) *
            (Polynomial.Chebyshev.U ℝ (m + 3)).eval (chebyshevArg t)) := by
  have ht4 := abs_lt_quarter_of_mem_Ioo ht
  have hlhs := hasSum_catalanAvoid12Series_real 2 1 1 ht4
  have hrhs := hasSum_evalAt_of_nonneg hasSum_catalanAvoid12Series_211 ht.1.le
    (fun m ↦ absSummableAt_PSeries (m + 1) ht4)
    (absSummableAt_catalanAvoid12Series 2 1 1 ht4)
    (fun m n ↦ by rw [coeff_PSeries]; exact Nat.cast_nonneg _)
  have hterm : (fun m : ℕ ↦ evalAt (PSeries (m + 1)) t) =
      fun m : ℕ ↦ (((1 + t) / t) ^ (((m : ℝ) + 2) / 2)) /
        (t * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
          (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t) *
          (Polynomial.Chebyshev.U ℝ (m + 3)).eval (chebyshevArg t)) := by
    funext m; rw [evalAt_PSeries_eq_chebyshevU (Nat.succ_pos m) ht]
    have hexp : (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 := by push_cast; ring
    rw [hexp]; push_cast; rfl
  rw [hterm] at hrhs; exact ⟨hlhs, hrhs, hlhs.tsum_eq.trans hrhs.tsum_eq.symm⟩

/-- Direct `tsum` identity for `c12 2 1 1` on `t ∈ (0, 1 / 4)`. -/
theorem tsum_c12_211_eq_chebyshevU {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (∑' n : ℕ, (c12 2 1 1 (n + 1) : ℝ) * t ^ (n + 1)) =
      ∑' m : ℕ, (((1 + t) / t) ^ (((m : ℝ) + 2) / 2)) /
        (t * (Polynomial.Chebyshev.U ℝ (m + 1)).eval (chebyshevArg t) *
          (Polynomial.Chebyshev.U ℝ (m + 2)).eval (chebyshevArg t) *
          (Polynomial.Chebyshev.U ℝ (m + 3)).eval (chebyshevArg t)) :=
  (c12_211_real_gf_eq_chebyshevU ht).2.2

end Papers.arxiv_2405_12435
