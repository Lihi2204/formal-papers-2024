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

public import Papers.arxiv_2406_10927.UngarGame
public import Papers.arxiv_2406_10927.YoungFibonacciWords
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Interval.Finset.Basic

/-!
# Fomin–Stanley Covering Relation and Graded Lattice Structure on `\mathbb{YF}`

This module constructs the partial order, covering relation, locally finite bounded-below lattice
structure, and `ℕ`-grading on the Young-Fibonacci lattice `YF` from Section 3 of Yunseo Choi and
Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the Shifted Staircase Lattices"*
(`arXiv:2406.10927v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».YFStep`, `Papers.«arxiv-2406.10927».yf_covBy_iff`: the Fomin–Stanley
  covering step relation and its equivalence with `u ⋖ v` in the generated partial order on `YF`.
- `Papers.«arxiv-2406.10927».infYF`, `Papers.«arxiv-2406.10927».supYF`: explicit binary meet and
  join operations on `YF`, yielding `Lattice YF`, `OrderBot YF`, `LocallyFiniteOrderBot YF`,
  `LocallyFiniteOrder YF`, and `GradeMinOrder ℕ YF`.
- `Papers.«arxiv-2406.10927».lowerCovers_yf_cons_one`: singleton lower-cover set `{w}` of
  `YF.cons .one w`.

## Source correspondence

- `bjourdoc.tex`, Section 3 (`\label{proof1}`, lines 154–161,
  `\label{fiblat}`): Fomin–Stanley covering rules and graded lattice structure of `\mathbb{YF}`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-- The Fomin–Stanley covering step relation on `YF`: `v` covers `u` if either `v` inserts `1`
immediately after a `1`-free prefix `u_{1:i}`, or `v` replaces the leftmost `1` of `u` (at
1-indexed position `i`) by `2`. -/
def YFStep (u v : YF) : Prop :=
  (∃ i ≤ u.length, (u.subword 1 i).countOnes = 0 ∧
    v.toList = (u.subword 1 i).toList ++ [.one] ++ (u.subword (i + 1) u.length).toList) ∨
  (∃ i : ℕ, 1 ≤ i ∧ i ≤ u.length ∧ u.toList[i - 1]? = some .one ∧
    (u.subword 1 (i - 1)).countOnes = 0 ∧
    v.toList = (u.subword 1 (i - 1)).toList ++ [.two] ++ (u.subword (i + 1) u.length).toList)

/-- Definitional unfolding of `YFStep`. -/
lemma yfStep_def (u v : YF) :
    YFStep u v =
      ((∃ i ≤ u.length, (u.subword 1 i).countOnes = 0 ∧
        v.toList = (u.subword 1 i).toList ++ [.one] ++ (u.subword (i + 1) u.length).toList) ∨
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ u.length ∧ u.toList[i - 1]? = some .one ∧
        (u.subword 1 (i - 1)).countOnes = 0 ∧
        v.toList = (u.subword 1 (i - 1)).toList ++ [.two] ++
          (u.subword (i + 1) u.length).toList)) := rfl

private lemma yfStep_iff_list (u v : YF) :
    YFStep u v ↔
      (∃ i ≤ u.toList.length, (u.toList.take i).count .one = 0 ∧
        v.toList = u.toList.take i ++ [.one] ++ u.toList.drop i) ∨
      (∃ j < u.toList.length, u.toList[j]? = some .one ∧ (u.toList.take j).count .one = 0 ∧
        v.toList = u.toList.take j ++ [.two] ++ u.toList.drop (j + 1)) := by
  rw [yfStep_def]
  apply or_congr
  · constructor
    · rintro ⟨i, hi, hc, hv⟩
      rw [YF.subword_one, YF.countOnes_def] at hc
      rw [YF.subword_one, YF.subword_succ_length] at hv
      exact ⟨i, hi, hc, hv⟩
    · rintro ⟨i, hi, hc, hv⟩
      refine ⟨i, hi, ?_, ?_⟩
      · rw [YF.subword_one, YF.countOnes_def]; exact hc
      · rw [YF.subword_one, YF.subword_succ_length]; exact hv
  · constructor
    · rintro ⟨i, hi1, hiu, hget, hc, hv⟩
      refine ⟨i - 1, by rw [← YF.length_def]; omega, hget, ?_, ?_⟩
      · rw [YF.subword_one, YF.countOnes_def] at hc; exact hc
      · rw [YF.subword_one, YF.subword_succ_length] at hv
        simpa [Nat.sub_add_cancel hi1] using hv
    · rintro ⟨j, hj, hget, hc, hv⟩
      refine ⟨j + 1, by omega, by rw [YF.length_def]; omega, by simpa using hget, ?_, ?_⟩
      · rw [YF.subword_one, YF.countOnes_def]; simpa using hc
      · rw [YF.subword_one, YF.subword_succ_length]; simpa using hv

/-- No element is covered by the empty word `⟨[]⟩` under `YFStep`. -/
@[simp] theorem not_yfStep_nil (u : YF) : ¬ YFStep u ⟨[]⟩ := by
  rw [yfStep_iff_list]
  rintro (⟨i, -, -, hv⟩ | ⟨j, -, -, -, hv⟩)
  · have hlen := congrArg List.length hv
    simp at hlen
  · have hlen := congrArg List.length hv
    simp at hlen

/-- `YFStep u (YF.cons .one v)` holds if and only if `u = v`. -/
@[simp] theorem yfStep_cons_one_iff {u v : YF} :
    YFStep u (YF.cons .one v) ↔ u = v := by
  rw [yfStep_iff_list]
  constructor
  · rintro (⟨i, hi, hc, hv⟩ | ⟨j, -, -, hc, hv⟩)
    · rcases i with _ | i
      · simp only [YF.toList_cons, List.take_zero, List.nil_append, List.singleton_append,
          List.drop_zero, List.cons.injEq, true_and] at hv
        exact YF.ext hv.symm
      · rcases u with ⟨_ | ⟨a, l⟩⟩
        · simp at hi
        · cases a
          · simp at hc
          · simp [List.append_assoc] at hv
    · rcases j with _ | j
      · simp at hv
      · rcases u with ⟨_ | ⟨a, l⟩⟩
        · simp at hv
        · cases a
          · simp at hc
          · simp [List.append_assoc] at hv
  · rintro rfl
    exact .inl ⟨0, Nat.zero_le _, rfl, rfl⟩

/-- `YFStep u (YF.cons .two v)` holds iff `u = YF.cons .one v` or `u = YF.cons .two u'` with
`YFStep u' v`. -/
theorem yfStep_cons_two_iff {u v : YF} :
    YFStep u (YF.cons .two v) ↔
      u = YF.cons .one v ∨ ∃ u' : YF, u = YF.cons .two u' ∧ YFStep u' v := by
  rw [yfStep_iff_list]
  constructor
  · rintro (⟨i, hi, hc, hv⟩ | ⟨j, hj, hget, hc, hv⟩)
    · rcases i with _ | i
      · simp at hv
      · rcases u with ⟨_ | ⟨a, l⟩⟩
        · simp at hi
        · cases a
          · simp at hc
          · simp only [YF.toList_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
              List.cons.injEq, true_and] at hv
            simp only [List.length_cons, Nat.add_le_add_iff_right] at hi
            simp only [List.take_succ_cons, List.count_cons_of_ne (by decide : YFLetter.two ≠ .one)]
              at hc
            right
            refine ⟨⟨l⟩, rfl, (yfStep_iff_list ⟨l⟩ v).mpr (.inl ⟨i, hi, hc, hv⟩)⟩
    · rcases j with _ | j
      · rcases u with ⟨_ | ⟨a, l⟩⟩
        · simp at hj
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp only [YF.toList_cons, List.take_zero, List.nil_append, List.singleton_append,
            List.drop_succ_cons, List.drop_zero, List.cons.injEq, true_and] at hv
          left
          exact YF.ext (by simp [hv])
      · rcases u with ⟨_ | ⟨a, l⟩⟩
        · simp at hj
        · cases a
          · simp at hc
          · simp only [YF.toList_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
              List.cons.injEq, true_and] at hv
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
            simp only [List.getElem?_cons_succ] at hget
            simp only [List.take_succ_cons, List.count_cons_of_ne (by decide : YFLetter.two ≠ .one)]
              at hc
            right
            refine ⟨⟨l⟩, rfl, (yfStep_iff_list ⟨l⟩ v).mpr (.inr ⟨j, hj, hget, hc, hv⟩)⟩
  · rintro (rfl | ⟨u', rfl, hcov⟩)
    · exact .inr ⟨0, by simp, rfl, rfl, rfl⟩
    · rcases (yfStep_iff_list u' v).mp hcov with ⟨i, hi, hc, hv⟩ | ⟨j, hj, hget, hc, hv⟩
      · left
        refine ⟨i + 1, Nat.add_le_add_right hi 1, ?_, ?_⟩
        · simpa [List.take_succ_cons] using hc
        · simp [List.take_succ_cons, List.drop_succ_cons, hv]
      · right
        refine ⟨j + 1, Nat.add_lt_add_right hj 1, by simpa using hget, ?_, ?_⟩
        · simpa [List.take_succ_cons] using hc
        · simp [List.take_succ_cons, List.drop_succ_cons, hv]

/-- Every `YFStep` step increases rank by `1`. -/
theorem YFStep.rank_eq {u v : YF} (h : YFStep u v) : u.rank + 1 = v.rank := by
  rcases v with ⟨l⟩
  induction l generalizing u with
  | nil => exact (not_yfStep_nil u h).elim
  | cons a t ih =>
    cases a
    · have heq : u = ⟨t⟩ := yfStep_cons_one_iff.mp h
      subst heq
      simp; omega
    · rcases yfStep_cons_two_iff.mp h with rfl | ⟨u', rfl, hcov⟩
      · simp; omega
      · have hr := ih hcov
        simp; omega

private lemma rank_le_of_reflTransGen_yfStep {u v : YF}
    (h : Relation.ReflTransGen YFStep u v) : u.rank ≤ v.rank := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => have := hbc.rank_eq; omega

private lemma eq_of_reflTransGen_yfStep_of_rank_eq {u v : YF}
    (h : Relation.ReflTransGen YFStep u v) (hr : u.rank = v.rank) : u = v := by
  cases h with
  | refl => rfl
  | tail hab hbc =>
    have hle := rank_le_of_reflTransGen_yfStep hab
    have hstep := hbc.rank_eq
    omega

instance instPartialOrderYF : PartialOrder YF where
  le := Relation.ReflTransGen YFStep
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ huv hvu := by
    exact eq_of_reflTransGen_yfStep_of_rank_eq huv
      (le_antisymm (rank_le_of_reflTransGen_yfStep huv) (rank_le_of_reflTransGen_yfStep hvu))

/-- Order `u ≤ v` on `YF` is the reflexive-transitive closure of `YFStep`. -/
theorem yf_le_iff_reflTransGen {u v : YF} : u ≤ v ↔ Relation.ReflTransGen YFStep u v := .rfl

/-- `YFStep u v` implies `u < v`. -/
theorem YFStep.lt {u v : YF} (h : YFStep u v) : u < v := by
  refine lt_of_le_of_ne (Relation.ReflTransGen.single h) ?_
  rintro rfl
  have hr := h.rank_eq
  omega

/-- Rank `YF.rank` is monotone on `YF`. -/
theorem YF.rank_mono {u v : YF} (h : u ≤ v) : u.rank ≤ v.rank :=
  rank_le_of_reflTransGen_yfStep h

/-- Strict inequality `u < v` in `YF` implies `u.rank < v.rank`. -/
theorem YF.rank_strictMono : StrictMono YF.rank := by
  intro u v huv
  exact lt_of_le_of_ne (YF.rank_mono huv.le) fun hr ↦
    huv.ne (eq_of_reflTransGen_yfStep_of_rank_eq huv.le hr)

/-- Covering in `YF` coincides with the Fomin–Stanley covering step relation `YFStep`. -/
theorem yf_covBy_iff {u v : YF} : u ⋖ v ↔ YFStep u v := by
  constructor
  · intro hcov
    have hle : Relation.ReflTransGen YFStep u v := hcov.le
    cases hle with
    | refl => exact absurd rfl hcov.ne
    | @tail w _ huw hwv =>
      rcases eq_or_ne u w with rfl | hne
      · exact hwv
      · exact absurd hwv.lt (hcov.2 (lt_of_le_of_ne huw hne))
  · intro hspec
    refine ⟨hspec.lt, fun c huc hcv ↦ ?_⟩
    have h1 := YF.rank_strictMono huc
    have h2 := YF.rank_strictMono hcv
    have h3 := hspec.rank_eq
    omega

instance instOrderBotYF : OrderBot YF where
  bot := ⟨[]⟩
  bot_le v := by
    rcases v with ⟨l⟩
    induction l with
    | nil => exact le_rfl
    | cons a t ih =>
      cases a
      · exact ih.trans (yfStep_cons_one_iff.mpr rfl).lt.le
      · have h1 : (⟨t⟩ : YF) ≤ YF.cons .one ⟨t⟩ := (yfStep_cons_one_iff.mpr rfl).lt.le
        have h2 : YF.cons .one ⟨t⟩ ≤ YF.cons .two ⟨t⟩ :=
          (yfStep_cons_two_iff.mpr (.inl rfl)).lt.le
        exact ih.trans (h1.trans h2)

/-- The bottom element of `YF` is the empty word `⟨[]⟩`. -/
@[simp] theorem yf_bot_def : (⊥ : YF) = ⟨[]⟩ := rfl

/-- Underlying list of `(⊥ : YF)` is `[]`. -/
@[simp] theorem YF.toList_bot : (⊥ : YF).toList = [] := rfl

/-- Length of `(⊥ : YF)` is `0`. -/
@[simp] theorem YF.length_bot : (⊥ : YF).length = 0 := rfl

/-- Rank of `(⊥ : YF)` is `0`. -/
@[simp] theorem YF.rank_bot : (⊥ : YF).rank = 0 := rfl

/-- Rank of `v : YF` equals `0` iff `v = ⊥`. -/
theorem YF.rank_eq_zero_iff_eq_bot {v : YF} : v.rank = 0 ↔ v = ⊥ :=
  YF.rank_eq_zero_iff

/-- Every word `v` is `≤ YF.cons a v`. -/
theorem YF.le_cons (a : YFLetter) (v : YF) : v ≤ YF.cons a v := by
  cases a
  · exact (yfStep_cons_one_iff.mpr rfl).lt.le
  · exact (yfStep_cons_one_iff.mpr rfl).lt.le.trans
      (yfStep_cons_two_iff.mpr (.inl rfl)).lt.le

/-- Prepending `YFLetter.two` is monotone on `YF`. -/
theorem YF.cons_two_mono {u v : YF} (h : u ≤ v) : YF.cons .two u ≤ YF.cons .two v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    exact ih.trans (yfStep_cons_two_iff.mpr (.inr ⟨_, rfl, hbc⟩)).lt.le

/-- `u ≤ ⟨[]⟩` holds if and only if `u = ⟨[]⟩`. -/
@[simp] theorem yf_le_nil_iff {u : YF} : u ≤ ⟨[]⟩ ↔ u = ⟨[]⟩ :=
  le_bot_iff

/-- Recursive characterization of `u ≤ YF.cons .one v`. -/
theorem yf_le_cons_one_iff {u v : YF} :
    u ≤ YF.cons .one v ↔ u = YF.cons .one v ∨ u ≤ v := by
  constructor
  · intro h
    cases h with
    | refl => exact .inl rfl
    | tail huw hwv =>
      have hw : _ = v := yfStep_cons_one_iff.mp hwv
      exact .inr (hw ▸ huw)
  · rintro (rfl | huv)
    · exact le_rfl
    · exact huv.trans (YF.le_cons .one v)

private lemma yf_le_cons_two_tail {u w : YF} (h : u ≤ w) :
    ∀ v : YF, w = YF.cons .two v →
      u = ⟨[]⟩ ∨ ∃ a : YFLetter, ∃ u' : YF, u = YF.cons a u' ∧ u' ≤ v := by
  induction h with
  | refl =>
    intro v hw
    subst hw
    exact .inr ⟨.two, v, rfl, le_rfl⟩
  | tail hux hxw ih =>
    intro v hw
    subst hw
    rcases yfStep_cons_two_iff.mp hxw with rfl | ⟨v', rfl, hv'v⟩
    · rcases yf_le_cons_one_iff.mp hux with rfl | huv
      · exact .inr ⟨.one, v, rfl, le_rfl⟩
      · rcases u with ⟨_ | ⟨a, l⟩⟩
        · exact .inl rfl
        · exact .inr ⟨a, ⟨l⟩, rfl, (YF.le_cons a ⟨l⟩).trans huv⟩
    · have hv'le : v' ≤ v := Relation.ReflTransGen.single hv'v
      rcases ih v' rfl with rfl | ⟨a, u', rfl, hu'v'⟩
      · exact .inl rfl
      · exact .inr ⟨a, u', rfl, hu'v'.trans hv'le⟩

/-- Recursive characterization of `YF.cons a u ≤ YF.cons .two v` for any `a : YFLetter`. -/
@[simp] theorem yf_cons_le_cons_two_iff {a : YFLetter} {u v : YF} :
    YF.cons a u ≤ YF.cons .two v ↔ u ≤ v := by
  constructor
  · intro h
    rcases yf_le_cons_two_tail h v rfl with hnil | ⟨b, u', heq, hu'v⟩
    · exact absurd hnil (YF.cons_ne_nil a u)
    · exact (YF.cons_inj.mp heq).2 ▸ hu'v
  · intro huv
    cases a
    · exact (yfStep_cons_two_iff.mpr (.inl rfl)).lt.le.trans (YF.cons_two_mono huv)
    · exact YF.cons_two_mono huv

/-- Computable boolean order test on `YF`. -/
def yfLeBool : YF → YF → Bool
  | ⟨[]⟩, _ => true
  | ⟨_ :: _⟩, ⟨[]⟩ => false
  | ⟨a :: u⟩, ⟨.one :: v⟩ => decide (a = .one ∧ u = v) || yfLeBool ⟨a :: u⟩ ⟨v⟩
  | ⟨_ :: u⟩, ⟨.two :: v⟩ => yfLeBool ⟨u⟩ ⟨v⟩
termination_by u v => u.length + v.length

private lemma yfLeBool_iff (u v : YF) : yfLeBool u v = true ↔ u ≤ v := by
  fun_induction yfLeBool u v with
  | case1 v =>
    exact iff_of_true rfl (bot_le (a := v))
  | case2 a u =>
    simp only [Bool.false_eq_true, false_iff, yf_le_nil_iff]
    exact YF.cons_ne_nil a ⟨u⟩
  | case3 a u v ih =>
    rw [Bool.or_eq_true, decide_eq_true_eq, ih]
    change (a = .one ∧ u = v) ∨ YF.cons a ⟨u⟩ ≤ ⟨v⟩ ↔ YF.cons a ⟨u⟩ ≤ YF.cons .one ⟨v⟩
    rw [yf_le_cons_one_iff, YF.cons_inj, YF.ext_iff]
  | case4 a u v ih =>
    rw [ih]
    exact yf_cons_le_cons_two_iff.symm

instance instDecidableRelLeYF : DecidableRel (α := YF) (· ≤ ·) :=
  fun u v ↦ decidable_of_iff (yfLeBool u v = true) (by exact yfLeBool_iff u v)

instance instDecidableRelLtYF : DecidableRel (α := YF) (· < ·) :=
  fun u v ↦ decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) (by exact lt_iff_le_not_ge.symm)

instance instLocallyFiniteOrderBotYF : LocallyFiniteOrderBot YF :=
  LocallyFiniteOrderBot.ofIic' YF
    (fun v ↦ ((Finset.range (v.rank + 1)).biUnion yfRankFinset).filter (· ≤ v))
    (fun v x ↦ by
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_yfRankFinset_iff,
        and_iff_right_iff_imp]
      exact fun hle ↦ ⟨x.rank, Nat.lt_succ_of_le (YF.rank_mono hle), rfl⟩)

instance instLocallyFiniteOrderYF : LocallyFiniteOrder YF :=
  LocallyFiniteOrder.ofIcc' YF
    (fun u v ↦ (Finset.Iic v).filter (u ≤ ·))
    (fun u v x ↦ by rw [Finset.mem_filter, Finset.mem_Iic, and_comm])

/-- Explicit meet operation on the Young-Fibonacci lattice `YF`. -/
def infYF : YF → YF → YF
  | ⟨[]⟩, _ => ⟨[]⟩
  | _, ⟨[]⟩ => ⟨[]⟩
  | ⟨.two :: u⟩, ⟨.two :: v⟩ => YF.cons .two (infYF ⟨u⟩ ⟨v⟩)
  | ⟨.two :: u⟩, ⟨.one :: v⟩ => if ⟨v⟩ ≤ (⟨u⟩ : YF) then ⟨.one :: v⟩ else infYF ⟨.two :: u⟩ ⟨v⟩
  | ⟨.one :: u⟩, ⟨.two :: v⟩ => if ⟨u⟩ ≤ (⟨v⟩ : YF) then ⟨.one :: u⟩ else infYF ⟨u⟩ ⟨.two :: v⟩
  | ⟨.one :: u⟩, ⟨.one :: v⟩ =>
    if (⟨.one :: u⟩ : YF) ≤ ⟨.one :: v⟩ then ⟨.one :: u⟩
    else if (⟨.one :: v⟩ : YF) ≤ ⟨.one :: u⟩ then ⟨.one :: v⟩
    else infYF ⟨u⟩ ⟨v⟩
termination_by u v => u.rank + v.rank
decreasing_by
  all_goals
    simp only [YF.rank_cons_mk, YFLetter.val_one, YFLetter.val_two]
    omega

/-- Greatest-lower-bound universal property of `infYF`. -/
theorem le_infYF_iff (w u v : YF) : w ≤ infYF u v ↔ w ≤ u ∧ w ≤ v := by
  fun_induction infYF u v generalizing w with
  | case1 v =>
    constructor
    · intro hw
      rcases yf_le_nil_iff.mp hw with rfl
      exact ⟨le_rfl, bot_le (a := v)⟩
    · exact fun ⟨hw, _⟩ ↦ hw
  | case2 u _ =>
    constructor
    · intro hw
      rcases yf_le_nil_iff.mp hw with rfl
      exact ⟨bot_le (a := u), le_rfl⟩
    · exact fun ⟨_, hw⟩ ↦ hw
  | case3 u v ih =>
    rcases w with ⟨_ | ⟨a, tw⟩⟩
    · exact iff_of_true (bot_le (a := _)) ⟨bot_le (a := _), bot_le (a := _)⟩
    · change YF.cons a ⟨tw⟩ ≤ YF.cons .two (infYF ⟨u⟩ ⟨v⟩) ↔
        YF.cons a ⟨tw⟩ ≤ YF.cons .two ⟨u⟩ ∧ YF.cons a ⟨tw⟩ ≤ YF.cons .two ⟨v⟩
      rw [yf_cons_le_cons_two_iff, yf_cons_le_cons_two_iff, yf_cons_le_cons_two_iff, ih]
  | case4 u v hvu =>
    have hv2u : YF.cons .one ⟨v⟩ ≤ YF.cons .two ⟨u⟩ := yf_cons_le_cons_two_iff.mpr hvu
    exact ⟨fun hw ↦ ⟨hw.trans hv2u, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
  | case5 u v hvu ih =>
    rw [ih]
    refine and_congr_right fun hwu ↦ ?_
    change w ≤ ⟨v⟩ ↔ w ≤ YF.cons .one ⟨v⟩
    rw [yf_le_cons_one_iff]
    refine ⟨Or.inr, ?_⟩
    rintro (rfl | hwv)
    · exact absurd (yf_cons_le_cons_two_iff.mp hwu) hvu
    · exact hwv
  | case6 u v huv =>
    have hu2v : YF.cons .one ⟨u⟩ ≤ YF.cons .two ⟨v⟩ := yf_cons_le_cons_two_iff.mpr huv
    exact ⟨fun hw ↦ ⟨hw, hw.trans hu2v⟩, fun ⟨hw, _⟩ ↦ hw⟩
  | case7 u v huv ih =>
    rw [ih]
    refine and_congr_left fun hwv ↦ ?_
    change w ≤ ⟨u⟩ ↔ w ≤ YF.cons .one ⟨u⟩
    rw [yf_le_cons_one_iff]
    refine ⟨Or.inr, ?_⟩
    rintro (rfl | hwu)
    · exact absurd (yf_cons_le_cons_two_iff.mp hwv) huv
    · exact hwu
  | case8 u v huv =>
    exact ⟨fun hw ↦ ⟨hw, hw.trans huv⟩, fun ⟨hw, _⟩ ↦ hw⟩
  | case9 u v _ hvu =>
    exact ⟨fun hw ↦ ⟨hw.trans hvu, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
  | case10 u v huv hvu ih =>
    rw [ih]
    constructor
    · rintro ⟨hwu, hwv⟩
      exact ⟨hwu.trans (YF.le_cons .one ⟨u⟩), hwv.trans (YF.le_cons .one ⟨v⟩)⟩
    · rintro ⟨hwu1, hwv1⟩
      rcases yf_le_cons_one_iff.mp hwu1 with rfl | hwu
      · exact absurd hwv1 huv
      · rcases yf_le_cons_one_iff.mp hwv1 with rfl | hwv
        · exact absurd hwu1 hvu
        · exact ⟨hwu, hwv⟩

/-- Every word `u : YF` is bounded above by `YF.twos u.length`. -/
theorem YF.le_twos_length (u : YF) : u ≤ YF.twos u.length := by
  rcases u with ⟨l⟩
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    change YF.cons a ⟨t⟩ ≤ YF.cons .two (YF.twos (⟨t⟩ : YF).length)
    exact yf_cons_le_cons_two_iff.mpr ih

/-- `YF.twos` is monotone in `k`. -/
theorem YF.twos_mono {m n : ℕ} (h : m ≤ n) : YF.twos m ≤ YF.twos n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (YF.le_cons .two _)

instance instSemilatticeInfYF : SemilatticeInf YF where
  inf := infYF
  inf_le_left u v := ((le_infYF_iff (infYF u v) u v).mp le_rfl).1
  inf_le_right u v := ((le_infYF_iff (infYF u v) u v).mp le_rfl).2
  le_inf u v w h1 h2 := (le_infYF_iff u v w).mpr ⟨h1, h2⟩

/-- Explicit join operation on the Young-Fibonacci lattice `YF`. -/
def supYF (u v : YF) : YF :=
  let B := YF.twos (max u.length v.length)
  ((Finset.Iic B).filter (fun x ↦ u ≤ x ∧ v ≤ x)).inf'
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,
      u.le_twos_length.trans (YF.twos_mono (le_max_left _ _)),
      v.le_twos_length.trans (YF.twos_mono (le_max_right _ _))⟩⟩ id

/-- Least-upper-bound universal property of `supYF`. -/
theorem supYF_le_iff (u v z : YF) : supYF u v ≤ z ↔ u ≤ z ∧ v ≤ z := by
  let B := YF.twos (max u.length v.length)
  let S := (Finset.Iic B).filter (fun x ↦ u ≤ x ∧ v ≤ x)
  have huB : u ≤ B := u.le_twos_length.trans (YF.twos_mono (le_max_left _ _))
  have hvB : v ≤ B := v.le_twos_length.trans (YF.twos_mono (le_max_right _ _))
  have hne : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, huB, hvB⟩⟩
  constructor
  · intro h
    have hu : u ≤ supYF u v := Finset.le_inf' hne id fun x hx ↦ (Finset.mem_filter.mp hx).2.1
    have hv : v ≤ supYF u v := Finset.le_inf' hne id fun x hx ↦ (Finset.mem_filter.mp hx).2.2
    exact ⟨hu.trans h, hv.trans h⟩
  · rintro ⟨huz, hvz⟩
    have hmem : z ⊓ B ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr inf_le_right, le_inf huz huB, le_inf hvz hvB⟩
    have hle : supYF u v ≤ z ⊓ B := Finset.inf'_le id hmem
    exact hle.trans inf_le_left

instance instLatticeYF : Lattice YF where
  sup := supYF
  le_sup_left u v := ((supYF_le_iff u v (supYF u v)).mp le_rfl).1
  le_sup_right u v := ((supYF_le_iff u v (supYF u v)).mp le_rfl).2
  sup_le u v w h1 h2 := (supYF_le_iff u v w).mpr ⟨h1, h2⟩

/-- Binary meet `u ⊓ v` in `YF` unfolds to `infYF u v`. -/
theorem yf_inf_def (u v : YF) : u ⊓ v = infYF u v := rfl

/-- Binary join `u ⊔ v` in `YF` unfolds to `supYF u v`. -/
theorem yf_sup_def (u v : YF) : u ⊔ v = supYF u v := rfl

instance instGradeMinOrderYF : GradeMinOrder ℕ YF where
  grade := YF.rank
  grade_strictMono := YF.rank_strictMono
  covBy_grade _ _ h := Nat.covBy_iff_add_one_eq.mpr (yf_covBy_iff.mp h).rank_eq
  isMin_grade a ha := by
    rw [ha.eq_bot]
    exact isMin_bot

/-- The `ℕ`-grade of `v : YF` equals `v.rank`. -/
@[simp, grind =] theorem grade_yf (v : YF) : grade ℕ v = v.rank := rfl

/-- `yfRank r` agrees with `{v : YF | grade ℕ v = r}`. -/
theorem yfRank_eq_setOf_grade (r : ℕ) : yfRank r = {v : YF | grade ℕ v = r} := rfl

/-- The set of lower covers of `YF.cons .one w` is `{w}`. -/
@[simp] theorem lowerCovers_yf_cons_one (w : YF) : lowerCovers (YF.cons .one w) = {w} := by
  ext u
  rw [mem_lowerCovers_iff, yf_covBy_iff, yfStep_cons_one_iff, Set.mem_singleton_iff]

end Papers.arxiv_2406_10927
