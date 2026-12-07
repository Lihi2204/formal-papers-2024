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

public import Papers.arxiv_2405_12435.Basic
public import Papers.arxiv_2405_12435.SeriesEval

/-!
# Descent-Bottom Refinement and Recurrences for Catalan Words Avoiding `21-1`

This module formalizes the combinatorial definitions, decomposition, recurrences, and
finite-difference identities for Catalan words avoiding `21-1` from Section 3.5 of Toufik Mansour
and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`),
proved under standard Lean axioms:

- **Descents and smallest descent bottom** (`descentBottoms`, `minDescentBottom?`,
  `avoidsVincular21_211_iff`): characterization of `21-1` avoidance as prohibiting any repetition
  of a descent bottom strictly to the right of that descent.
- **Refinement sets and counts** (`catalanAvoid21_211_max`, `r211Max`,
  `catalanAvoid21_211_cell`, `r211`): counts `r_n(m)` of words in `C_n(21-1)` with greatest
  letter `m`, and `r_n(m, a)` of those having at least one descent with smallest descent bottom
  `a`, together with `r_6(4, 2) = 7`, `c_n(21-1) = ∑_{m=1}^n r_n(m)`, `r_n(n) = 1`, and
  `r_n(m) = C(n - 1, m - 1) + ∑_{a=1}^{m-1} r_n(m, a)`.
- **Recurrence for `r_n(m, a)`** (`r211_rec_gt_one`, `r211_rec_one`, initial values): full
  proof of Lemma 3.18.
- **Combinatorial and binomial finite-difference identities** (`r211_succ_diff_nat`,
  `r211_alt_sum_int`, `sum_r211_alt_sum_int`): the finite-difference core of Lemma 3.19.

## Main declarations

- `Papers.arxiv_2405_12435.descentBottoms`, `minDescentBottom?`, `avoidsVincular21_211_iff`
- `Papers.arxiv_2405_12435.catalanAvoid21_211_max`, `r211Max`
- `Papers.arxiv_2405_12435.catalanAvoid21_211_cell`, `r211`, `r211_six_four_two`
- `Papers.arxiv_2405_12435.c21_211_eq_sum_r211Max`, `r211Max_diag`,
  `r211Max_eq_choose_add_sum`
- `Papers.arxiv_2405_12435.r211_rec_gt_one`, `r211_rec_one`
- `Papers.arxiv_2405_12435.r211_succ_diff_nat`, `r211_alt_sum_int`, `sum_r211_alt_sum_int`

## Source correspondence

- `main.tex`, Section 3.5 (lines 952–1016):
  - Definitions of `r_n(m, a)`, `r_n(m)`, example `r_6(4, 2) = 7`, and `\eqref{rn(m)form}`
    (lines 954–960).
  - Lemma 3.18 (`\label{21-1lem1}`, `\eqref{21-1lem1e1}`, `\eqref{21-1lem1e2}`, lines 964–982).
  - Lemma 3.19 finite-difference identities (`\eqref{idr2r3e4}`, `\eqref{idr2r3e3}`,
    `\eqref{idr2r3e2}`, lines 999–1016).

## Formalization Notes

None (a harmless prose typo prints `r_m(n)` for `r_n(m)` on line 956).
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Descents, smallest descent bottom, and `21-1` avoidance -/

/-- List of descent bottoms `w[i + 1]` at all indices `i` with `w[i + 1] < w[i]`. -/
def descentBottoms : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: rest =>
    if y < x then y :: descentBottoms (y :: rest) else descentBottoms (y :: rest)

@[simp, grind =] theorem descentBottoms_nil : descentBottoms [] = [] := by rfl
@[simp, grind =] theorem descentBottoms_singleton (x : ℕ) : descentBottoms [x] = [] := by rfl
@[simp, grind =] theorem descentBottoms_cons_cons (x y : ℕ) (rest : List ℕ) :
    descentBottoms (x :: y :: rest) =
      if y < x then y :: descentBottoms (y :: rest) else descentBottoms (y :: rest) := by
  rw [descentBottoms]

private def minOption : List ℕ → Option ℕ
  | [] => none
  | x :: xs =>
    match minOption xs with
    | none => some x
    | some m => some (min x m)

private lemma minOption_eq_none_iff {l : List ℕ} : minOption l = none ↔ l = [] := by
  cases l with
  | nil => simp [minOption]
  | cons x xs =>
    simp only [minOption, reduceCtorEq, iff_false]
    cases minOption xs <;> simp

private lemma minOption_eq_some_iff {l : List ℕ} {a : ℕ} :
    minOption l = some a ↔ a ∈ l ∧ ∀ b ∈ l, a ≤ b := by
  induction l generalizing a with
  | nil => simp [minOption]
  | cons x xs ih =>
    simp only [minOption]
    cases hxs : minOption xs with
    | none =>
      have hnil : xs = [] := minOption_eq_none_iff.mp hxs
      subst hnil
      simp only [Option.some.injEq, List.mem_singleton, forall_eq]
      exact ⟨fun h ↦ ⟨h.symm, le_of_eq h.symm⟩, fun h ↦ h.1.symm⟩
    | some m =>
      obtain ⟨hm_mem, hm_le⟩ := ih.mp hxs
      simp only [Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rcases le_total x m with hle | hle
          · left; exact min_eq_left hle
          · right; rw [min_eq_right hle]; exact hm_mem
        · rintro b (hbx | hb)
          · rw [hbx]; exact min_le_left x m
          · exact (min_le_right x m).trans (hm_le b hb)
      · rintro ⟨ha_mem, ha_le⟩
        have hax : a ≤ x := ha_le x (Or.inl rfl)
        have ham : a ≤ m := ha_le m (Or.inr hm_mem)
        have hmin : min x m ≤ a := by
          rcases ha_mem with rfl | haxs
          · exact min_le_left a m
          · exact (min_le_right x m).trans (hm_le a haxs)
        omega

private lemma minOption_map_add_one (l : List ℕ) :
    minOption (l.map (· + 1)) = (minOption l).map (· + 1) := by
  induction l with
  | nil => simp [minOption]
  | cons x xs ih =>
    simp only [List.map_cons, minOption, ih]
    cases minOption xs with
    | none => rfl
    | some m => simp only [Option.map_some, Option.some.injEq]; omega

/-- Smallest descent bottom of a word `w`, or `none` if `w` is weakly increasing. -/
def minDescentBottom? (w : List ℕ) : Option ℕ :=
  minOption (descentBottoms w)

@[simp] theorem minDescentBottom?_nil : minDescentBottom? [] = none := by rfl
@[simp] theorem minDescentBottom?_singleton (x : ℕ) : minDescentBottom? [x] = none := by rfl

/-- Membership characterization of `descentBottoms w`. -/
theorem mem_descentBottoms_iff {w : List ℕ} {y : ℕ} :
    y ∈ descentBottoms w ↔
      ∃ (i : ℕ) (hi : i + 1 < w.length),
        w[i + 1]'hi < w[i]'(Nat.lt_of_succ_lt hi) ∧ w[i + 1]'hi = y := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [descentBottoms_singleton, List.not_mem_nil, List.length_singleton, false_iff]
      rintro ⟨i, hi, _⟩; omega
    | cons z rest =>
      rw [descentBottoms_cons_cons]
      constructor
      · intro hy
        split_ifs at hy with hzx
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨0, by simp, hzx, rfl⟩
          · obtain ⟨i, hi, hlt, heq⟩ := ih.mp hy'
            exact ⟨i + 1, by simpa using hi, hlt, heq⟩
        · obtain ⟨i, hi, hlt, heq⟩ := ih.mp hy
          exact ⟨i + 1, by simpa using hi, hlt, heq⟩
      · rintro ⟨i, hi, hlt, heq⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt heq
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), heq]
          exact List.mem_cons_self
        | succ j =>
          have hj : j + 1 < (z :: rest).length := by simpa using hi
          have hy' : y ∈ descentBottoms (z :: rest) := ih.mpr ⟨j, hj, hlt, heq⟩
          split_ifs
          · exact List.mem_cons_of_mem z hy'
          · exact hy'

/-- `descentBottoms w = []` iff `w` is weakly increasing (`w[i] ≤ w[i + 1]` for all `i`). -/
theorem descentBottoms_eq_nil_iff {w : List ℕ} :
    descentBottoms w = [] ↔
      ∀ (i : ℕ) (hi : i + 1 < w.length),
        w[i]'(Nat.lt_of_succ_lt hi) ≤ w[i + 1]'hi := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h i hi; by_contra hlt; push Not at hlt
    exact h _ (mem_descentBottoms_iff.mpr ⟨i, hi, hlt, rfl⟩)
  · intro h y hy; obtain ⟨i, hi, hlt, _⟩ := mem_descentBottoms_iff.mp hy
    exact Nat.not_le_of_gt hlt (h i hi)

theorem minDescentBottom?_eq_none_iff {w : List ℕ} :
    minDescentBottom? w = none ↔ descentBottoms w = [] :=
  minOption_eq_none_iff

theorem minDescentBottom?_eq_some_iff {w : List ℕ} {a : ℕ} :
    minDescentBottom? w = some a ↔ a ∈ descentBottoms w ∧ ∀ b ∈ descentBottoms w, a ≤ b :=
  minOption_eq_some_iff

private lemma descentBottoms_map_add_one (w : List ℕ) :
    descentBottoms (w.map (· + 1)) = (descentBottoms w).map (· + 1) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y rest =>
      simp only [List.map_cons] at ih
      simp only [List.map_cons, descentBottoms_cons_cons, add_lt_add_iff_right]
      split_ifs
      · rw [List.map_cons, ih]
      · exact ih

private lemma minDescentBottom?_map_add_one (w : List ℕ) :
    minDescentBottom? (w.map (· + 1)) = (minDescentBottom? w).map (· + 1) := by
  simp only [minDescentBottom?, descentBottoms_map_add_one, minOption_map_add_one]

private lemma descentBottoms_cons_one {w : List ℕ} (hpos : ∀ x ∈ w, 1 ≤ x) :
    descentBottoms (1 :: w) = descentBottoms w := by
  cases w with
  | nil => simp
  | cons y rest =>
    have hy : 1 ≤ y := hpos y List.mem_cons_self
    rw [descentBottoms_cons_cons, ite_eq_right_iff.mpr (by omega)]

private lemma minDescentBottom?_cons_one {w : List ℕ} (hpos : ∀ x ∈ w, 1 ≤ x) :
    minDescentBottom? (1 :: w) = minDescentBottom? w := by
  simp only [minDescentBottom?, descentBottoms_cons_one hpos]

private lemma descentBottoms_append {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []) :
    descentBottoms (u ++ v) =
      descentBottoms u ++
        (if v.head hv < u.getLast hu then [v.head hv] else []) ++
        descentBottoms v := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => exact (hv rfl).elim
      | cons b bs =>
        by_cases hba : b < a <;> simp [hba]
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hih := ih hne
      simp only [List.cons_append, descentBottoms_cons_cons, List.getLast_cons hne]
      rw [show b :: (bs ++ v) = (b :: bs) ++ v from rfl, hih]
      split_ifs <;> simp [List.append_assoc]

private lemma isTripleOrderIso_211_iff {x y z : ℕ} :
    IsTripleOrderIso x y z 2 1 1 ↔ y < x ∧ z = y :=
  ⟨fun ⟨_, h10, _, _, h12, h21⟩ ↦ by omega,
    fun ⟨_, _⟩ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- Avoiding `21-1` is equivalent to prohibiting any descent bottom `w[i + 1]` (with
`w[i + 1] < w[i]`) from reoccurring at any index `k > i + 1`. -/
theorem avoidsVincular21_211_iff {w : List ℕ} :
    AvoidsVincular21 2 1 1 w ↔
      ∀ (i k : ℕ) (hik : i + 1 < k) (hk : k < w.length),
        w[i + 1]'(Nat.lt_trans hik hk) < w[i]'(Nat.lt_trans (Nat.lt_of_succ_lt hik) hk) →
          w[k]'hk ≠ w[i + 1]'(Nat.lt_trans hik hk) := by
  constructor
  · intro hav i k hik hk hdesc heq
    exact hav ⟨i, k, hik, hk, isTripleOrderIso_211_iff.mpr ⟨hdesc, heq⟩⟩
  · rintro hall ⟨i, k, hik, hk, hiso⟩
    obtain ⟨hdesc, heq⟩ := isTripleOrderIso_211_iff.mp hiso
    exact hall i k hik hk hdesc heq

private lemma avoidsVincular21_211_of_descentBottoms_nil {w : List ℕ}
    (h : descentBottoms w = []) : AvoidsVincular21 2 1 1 w := by
  rw [avoidsVincular21_211_iff]
  intro i k hik hk hdesc
  have := descentBottoms_eq_nil_iff.mp h i (Nat.lt_trans hik hk); omega

private lemma avoidsVincular21_211_map_add_one {w : List ℕ} :
    AvoidsVincular21 2 1 1 (w.map (· + 1)) ↔ AvoidsVincular21 2 1 1 w := by
  rw [avoidsVincular21_211_iff, avoidsVincular21_211_iff]
  constructor
  · intro h i k hik hk hdesc heq
    have hk' : k < (w.map (· + 1)).length := by simpa using hk
    have hne := h i k hik hk' (by simpa using hdesc)
    simp [heq] at hne
  · intro h i k hik hk hdesc heq
    have hk' : k < w.length := by simpa using hk
    simp only [List.getElem_map, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] at hdesc heq
    exact h i k hik hk' hdesc heq

private lemma avoidsVincular21_211_cons_one {w : List ℕ} (hpos : ∀ x ∈ w, 1 ≤ x) :
    AvoidsVincular21 2 1 1 (1 :: w) ↔ AvoidsVincular21 2 1 1 w := by
  rw [avoidsVincular21_211_iff, avoidsVincular21_211_iff]
  constructor
  · intro h i k hik hk hdesc heq
    exact h (i + 1) (k + 1) (by omega) (by simpa using hk) hdesc heq
  · intro h i k hik hk hdesc heq
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdesc
      have := hpos _ (List.getElem_mem (by simpa using Nat.lt_trans hik hk)); omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k' => exact h j k' (by omega) (by simpa using hk) hdesc heq

private lemma maxLetter_map_add_one {w : List ℕ} (hw : w ≠ []) :
    maxLetter (w.map (· + 1)) = maxLetter w + 1 := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, maxLetter_cons, maxLetter_cons, ih (List.cons_ne_nil b bs)]; omega

private lemma isStepWord_map_add_one {w : List ℕ} (hw : IsStepWord w) :
    IsStepWord (w.map (· + 1)) := by
  rw [isStepWord_def] at hw ⊢
  refine ⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
  · simp only [List.length_map] at hi; simpa using hw.2 i hi

private lemma isCatalanWord_cons_one_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w) :
    IsCatalanWord (1 :: w) := by
  cases w with
  | nil => simp
  | cons a rest =>
    have ha : a = 1 := hw.2 (List.cons_ne_nil a rest); subst ha
    exact isCatalanWord_cons_iff.mpr ⟨rfl, isStepWord_cons_cons.mpr ⟨le_rfl, by omega, hw.1⟩⟩

private lemma isCatalanWord_cons_one_map_add_one {w : List ℕ} (hw : IsCatalanWord w) :
    IsCatalanWord (1 :: w.map (· + 1)) := by
  cases w with
  | nil => simp
  | cons a rest =>
    have ha : a = 1 := hw.2 (List.cons_ne_nil a rest); subst ha
    refine isCatalanWord_cons_iff.mpr ⟨rfl, ?_⟩
    rw [List.map_cons]
    exact isStepWord_cons_cons.mpr ⟨le_rfl, by omega, isStepWord_map_add_one hw.1⟩

private lemma map_sub_one_map_add_one {w : List ℕ} (hge : ∀ x ∈ w, 2 ≤ x) :
    (w.map (· - 1)).map (· + 1) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    have ha : 2 ≤ a := hge a List.mem_cons_self
    simp only [List.map_cons, ih (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)),
      List.cons.injEq, and_true]; omega

private lemma map_add_one_inj {u₁ u₂ : List ℕ} (h : u₁.map (· + 1) = u₂.map (· + 1)) :
    u₁ = u₂ := by
  have h' := congr_arg (List.map (· - 1)) h
  simpa [List.map_map, Function.comp_def] using h'

private lemma isCatalanWord_map_sub_one {w : List ℕ} (hstep : IsStepWord (1 :: w))
    (hge : ∀ x ∈ w, 2 ≤ x) : IsCatalanWord (w.map (· - 1)) := by
  cases w with
  | nil => simp
  | cons a rest =>
    have ha2 : 2 ≤ a := hge a List.mem_cons_self
    obtain ⟨_, ha_le, hrest_step⟩ := isStepWord_cons_cons.mp hstep
    obtain rfl : a = 2 := by omega
    refine ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, fun _ ↦ rfl⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; have := hge y hy; omega
    · simp only [List.length_map] at hi
      have hs := hrest_step.2 i hi
      have h1 := hge _ (List.getElem_mem hi)
      have h2 := hge _ (List.getElem_mem (Nat.lt_of_succ_lt hi))
      simp only [List.getElem_map]; omega

private lemma maxLetter_le_length_sub_one_of_hasDescent {w : List ℕ} (hw : IsCatalanWord w)
    (hd : descentBottoms w ≠ []) : maxLetter w ≤ w.length - 1 := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hd
  obtain ⟨i, hi, hdesc, _⟩ := mem_descentBottoms_iff.mp hy
  have hle_after : ∀ d : ℕ, (hd' : i + 1 + d < w.length) → w[i + 1 + d]'hd' ≤ i + d := by
    intro d
    induction d with
    | zero =>
      intro _; have := getElem_le_add_one_of_isCatalanWord hw i (Nat.lt_of_succ_lt hi)
      simp only [add_zero]; omega
    | succ d ih =>
      intro hd'
      have hprev := ih (Nat.lt_of_succ_lt hd')
      have hstep := hw.1.2 (i + 1 + d) (by omega)
      have heq : w[i + 1 + (d + 1)]'hd' = w[(i + 1 + d) + 1]'(by omega) := rfl
      omega
  rw [maxLetter_le_iff]; intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hki : k ≤ i
  · have := getElem_le_add_one_of_isCatalanWord hw k hk; omega
  · have h := hle_after (k - (i + 1)) (by omega)
    have hidx : w[i + 1 + (k - (i + 1))]'(by omega) = w[k]'hk := by congr 1; omega
    omega

private lemma split_first_one {l : List ℕ} (h1 : 1 ∈ l) (hhead : ∀ a t, l = a :: t → a ≠ 1) :
    ∃ α β : List ℕ, l = α ++ 1 :: β ∧ α ≠ [] ∧ ∀ x ∈ α, x ≠ 1 := by
  induction l with
  | nil => simp at h1
  | cons a rest ih =>
    have ha1 : a ≠ 1 := hhead a rest rfl
    rcases List.mem_cons.mp h1 with rfl | h1r
    · exact (ha1 rfl).elim
    · cases rest with
      | nil => simp at h1r
      | cons b bs =>
        by_cases hb1 : b = 1
        · subst hb1; exact ⟨[a], bs, rfl, List.cons_ne_nil a [], by simp [ha1]⟩
        · obtain ⟨α, β, heq, hαne, hno1⟩ := ih h1r (fun c _ hc ↦ by
            have := (List.cons.inj hc).1; subst this; exact hb1)
          refine ⟨a :: α, β, by rw [heq]; rfl, List.cons_ne_nil a α, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha1
          · exact hno1 x hx'

/-! ### Refinement subsets `R_{n,m}`, `R_{n,m,a}` and counts `r_n(m)`, `r_n(m,a)` -/

/-- Subset `R_{n,m}` of nonempty `21-1`-avoiding Catalan words of length `n` with greatest letter
`m`. -/
def catalanAvoid21_211_max (n m : ℕ) : Finset (List ℕ) :=
  (catalanAvoid21 2 1 1 n).filter fun w ↦ w ≠ [] ∧ maxLetter w = m

theorem catalanAvoid21_211_max_def (n m : ℕ) :
    catalanAvoid21_211_max n m =
      (catalanAvoid21 2 1 1 n).filter fun w ↦ w ≠ [] ∧ maxLetter w = m := by
  unfold catalanAvoid21_211_max; rfl

@[simp, grind =] theorem mem_catalanAvoid21_211_max_iff {n m : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid21_211_max n m ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular21 2 1 1 w ∧ w ≠ [] ∧ maxLetter w = m := by
  simp [catalanAvoid21_211_max_def, and_assoc]

/-- Number `r_n(m) = |R_{n,m}|` of `21-1`-avoiding Catalan words of length `n ≥ 1` with greatest
letter `m`. -/
def r211Max (n m : ℕ) : ℕ := (catalanAvoid21_211_max n m).card

theorem r211Max_def (n m : ℕ) : r211Max n m = (catalanAvoid21_211_max n m).card := by
  unfold r211Max; rfl

/-- Support condition: `r_n(m) = 0` unless `1 ≤ n ∧ 1 ≤ m ∧ m ≤ n`. -/
theorem r211Max_eq_zero_of_outside {n m : ℕ} (h : ¬ (1 ≤ n ∧ 1 ≤ m ∧ m ≤ n)) :
    r211Max n m = 0 := by
  rw [r211Max_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hlen, hcat, _, hne, hmax⟩ := mem_catalanAvoid21_211_max_iff.mp hw
  have hn : 1 ≤ n := by have := List.length_pos_iff.mpr hne; omega
  exact h ⟨hn, hmax ▸ one_le_maxLetter_of_isCatalanWord hcat hne,
    hlen ▸ hmax ▸ maxLetter_le_length_of_isCatalanWord hcat⟩

@[simp] theorem r211Max_zero_left (m : ℕ) : r211Max 0 m = 0 := r211Max_eq_zero_of_outside (by omega)
@[simp] theorem r211Max_zero_right (n : ℕ) : r211Max n 0 = 0 :=
  r211Max_eq_zero_of_outside (by omega)

/-- Subset `R_{n,m,a}` of `21-1`-avoiding Catalan words of length `n` having at least one descent,
greatest letter `m`, and smallest descent bottom `a`. -/
def catalanAvoid21_211_cell (n m a : ℕ) : Finset (List ℕ) :=
  (catalanAvoid21 2 1 1 n).filter fun w ↦ maxLetter w = m ∧ minDescentBottom? w = some a

theorem catalanAvoid21_211_cell_def (n m a : ℕ) :
    catalanAvoid21_211_cell n m a =
      (catalanAvoid21 2 1 1 n).filter fun w ↦ maxLetter w = m ∧ minDescentBottom? w = some a := by
  unfold catalanAvoid21_211_cell; rfl

@[simp, grind =] theorem mem_catalanAvoid21_211_cell_iff {n m a : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid21_211_cell n m a ↔
      w.length = n ∧ IsCatalanWord w ∧ AvoidsVincular21 2 1 1 w ∧
        maxLetter w = m ∧ minDescentBottom? w = some a := by
  simp [catalanAvoid21_211_cell_def, and_assoc]

/-- Number `r_n(m, a) = |R_{n,m,a}|` of `21-1`-avoiding Catalan words of length `n` with at least
one descent, greatest letter `m`, and smallest descent bottom `a`. -/
def r211 (n m a : ℕ) : ℕ := (catalanAvoid21_211_cell n m a).card

theorem r211_def (n m a : ℕ) : r211 n m a = (catalanAvoid21_211_cell n m a).card := by
  unfold r211; rfl

/-- Support condition: `r_n(m, a) = 0` unless `3 ≤ n ∧ 1 ≤ a ∧ a < m ∧ m ≤ n - 1`. -/
theorem r211_eq_zero_of_outside {n m a : ℕ} (h : ¬ (3 ≤ n ∧ 1 ≤ a ∧ a < m ∧ m ≤ n - 1)) :
    r211 n m a = 0 := by
  rw [r211_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hlen, hcat, _, hmax, hmin⟩ := mem_catalanAvoid21_211_cell_iff.mp hw
  obtain ⟨ha_mem, _⟩ := minDescentBottom?_eq_some_iff.mp hmin
  obtain ⟨i, hi, hdesc, hwi⟩ := mem_descentBottoms_iff.mp ha_mem
  have ha1 : 1 ≤ a := hwi ▸ hcat.1.1 _ (List.getElem_mem hi)
  have htop_le : w[i]'(Nat.lt_of_succ_lt hi) ≤ m :=
    hmax ▸ le_maxLetter_of_mem (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hm_le : m ≤ n - 1 :=
    hlen ▸ hmax ▸ maxLetter_le_length_sub_one_of_hasDescent hcat (List.ne_nil_of_mem ha_mem)
  exact h ⟨by omega, ha1, by omega, hm_le⟩

@[simp] theorem r211_zero_left (m a : ℕ) : r211 0 m a = 0 := r211_eq_zero_of_outside (by omega)
@[simp] theorem r211_zero_right (n m : ℕ) : r211 n m 0 = 0 := r211_eq_zero_of_outside (by omega)

/-- Partition of `c_n(21-1)` by greatest letter `m ∈ {1, …, n}` for `n ≥ 1`. -/
theorem c21_211_eq_sum_r211Max {n : ℕ} (hn : 1 ≤ n) :
    c21 2 1 1 n = ∑ m ∈ Finset.Icc 1 n, r211Max n m := by
  change (catalanAvoid21 2 1 1 n).card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := maxLetter) (t := Finset.Icc 1 n) fun w hw ↦ by
    obtain ⟨hlen, hcat, _⟩ := mem_catalanAvoid21_iff.mp (Finset.mem_coe.mp hw)
    have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨one_le_maxLetter_of_isCatalanWord hcat hne,
        hlen ▸ maxLetter_le_length_of_isCatalanWord hcat⟩)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [r211Max_def, catalanAvoid21_211_max_def]; congr 1; ext w
  simp only [Finset.mem_filter, mem_catalanAvoid21_iff]
  refine ⟨fun ⟨⟨hl, hc, ha⟩, hm⟩ ↦ ⟨⟨hl, hc, ha⟩, ?_, hm⟩,
    fun ⟨⟨hl, hc, ha⟩, _, hm⟩ ↦ ⟨⟨hl, hc, ha⟩, hm⟩⟩
  rintro rfl; simp at hl; omega

/-! ### Weakly increasing Catalan words and the decomposition of `r_n(m)` -/

private def weaklyIncCatalan (n m : ℕ) : Finset (List ℕ) :=
  (catalanWords n).filter fun w ↦ w ≠ [] ∧ descentBottoms w = [] ∧ maxLetter w = m

private lemma mem_weaklyIncCatalan_iff {n m : ℕ} {w : List ℕ} :
    w ∈ weaklyIncCatalan n m ↔
      w.length = n ∧ IsCatalanWord w ∧ w ≠ [] ∧ descentBottoms w = [] ∧ maxLetter w = m := by
  simp [weaklyIncCatalan, and_assoc]

private lemma maxLetter_eq_getLast_of_descentBottoms_nil {w : List ℕ} (hw : w ≠ [])
    (hinc : descentBottoms w = []) : maxLetter w = w.getLast hw := by
  have hle : ∀ i j : ℕ, (hij : i ≤ j) → (hj : j < w.length) →
      w[i]'(Nat.lt_of_le_of_lt hij hj) ≤ w[j]'hj := by
    intro i j hij hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (ih (by omega) (Nat.lt_of_succ_lt hj)).trans
        (descentBottoms_eq_nil_iff.mp hinc (i + d) hj)
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hw
  refine le_antisymm ?_ (le_maxLetter_of_mem (List.getLast_mem hw))
  rw [maxLetter_le_iff, List.getLast_eq_getElem hw]
  intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact hle i (w.length - 1) (by omega) (Nat.sub_lt hlen_pos Nat.zero_lt_one)

private lemma descentBottoms_concat_eq_nil_iff {u : List ℕ} (hu : u ≠ []) (b : ℕ) :
    descentBottoms (u ++ [b]) = [] ↔ descentBottoms u = [] ∧ u.getLast hu ≤ b := by
  rw [descentBottoms_append hu (List.cons_ne_nil b []), descentBottoms_singleton,
    List.append_nil, List.head_cons]
  split_ifs with hlt
  · simp only [List.append_eq_nil_iff, List.cons_ne_self, and_false, false_iff, not_and]
    intro _; omega
  · simp only [List.append_nil, iff_self_and]; intro _; omega

private lemma card_weaklyIncCatalan (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (weaklyIncCatalan n m).card = Nat.choose (n - 1) (m - 1) := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : m = 1 := by omega
      have hset : weaklyIncCatalan 1 1 = {[1]} := by
        ext w; simp only [mem_weaklyIncCatalan_iff, Finset.mem_singleton]
        refine ⟨fun ⟨hlen, hcat, _, _, _⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
        rcases w with _ | ⟨a, _ | ⟨_, _⟩⟩
        · simp at hlen
        · simp [show a = 1 from hcat.2 (List.cons_ne_nil a [])]
        · simp at hlen
      rw [hset]; simp
    | succ n =>
      have hinj : Function.Injective (fun u : List ℕ ↦ u ++ [m]) :=
        fun _ _ h ↦ List.append_cancel_right h
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · have hbij : weaklyIncCatalan (n + 2) 1 =
            (weaklyIncCatalan (n + 1) 1).image (· ++ [1]) := by
          ext w; simp only [Finset.mem_image, mem_weaklyIncCatalan_iff]
          constructor
          · rintro ⟨hlen, hcat, hne, hinc, hmax⟩
            obtain ⟨u, b, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hne
            rw [List.concat_eq_append] at hlen hcat hne hinc hmax ⊢
            have hulen : u.length = n + 1 := by simpa using hlen
            have hune : u ≠ [] := by rintro rfl; simp at hulen
            obtain ⟨hucat, _, _⟩ := (isCatalanWord_concat_iff hune b).mp hcat
            obtain ⟨huinc, hule⟩ := (descentBottoms_concat_eq_nil_iff hune b).mp hinc
            have hb_eq : b = 1 := by
              have hgl := maxLetter_eq_getLast_of_descentBottoms_nil hne hinc
              rw [List.getLast_concat] at hgl; omega
            subst hb_eq
            have humax : maxLetter u = 1 := by
              have h1 := one_le_maxLetter_of_isCatalanWord hucat hune
              rw [maxLetter_eq_getLast_of_descentBottoms_nil hune huinc] at h1 ⊢; omega
            exact ⟨u, ⟨hulen, hucat, hune, huinc, humax⟩, rfl⟩
          · rintro ⟨u, ⟨hulen, hucat, hune, huinc, humax⟩, rfl⟩
            have hgl : u.getLast hune = 1 :=
              (maxLetter_eq_getLast_of_descentBottoms_nil hune huinc).symm.trans humax
            exact ⟨by simp [hulen], (isCatalanWord_concat_iff hune 1).mpr ⟨hucat, le_rfl, by omega⟩,
              by simp, (descentBottoms_concat_eq_nil_iff hune 1).mpr ⟨huinc, by omega⟩,
              by simp [humax]⟩
        rw [hbij, Finset.card_image_of_injective _ hinj, ih 1 le_rfl (by omega)]; simp
      · have hdisj : Disjoint ((weaklyIncCatalan (n + 1) m).image (· ++ [m]))
            ((weaklyIncCatalan (n + 1) (m - 1)).image (· ++ [m])) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hw1
          obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp hw2
          have hu : u1 = u2 := List.append_cancel_right heq.symm; subst hu
          have h1 := (mem_weaklyIncCatalan_iff.mp hu1).2.2.2.2
          have h2 := (mem_weaklyIncCatalan_iff.mp hu2).2.2.2.2; omega
        have hunion : weaklyIncCatalan (n + 2) m =
            (weaklyIncCatalan (n + 1) m).image (· ++ [m]) ∪
              (weaklyIncCatalan (n + 1) (m - 1)).image (· ++ [m]) := by
          ext w; simp only [Finset.mem_union, Finset.mem_image, mem_weaklyIncCatalan_iff]
          constructor
          · rintro ⟨hlen, hcat, hne, hinc, hmax⟩
            obtain ⟨u, b, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hne
            rw [List.concat_eq_append] at hlen hcat hne hinc hmax ⊢
            have hulen : u.length = n + 1 := by simpa using hlen
            have hune : u ≠ [] := by rintro rfl; simp at hulen
            obtain ⟨hucat, _, hble⟩ := (isCatalanWord_concat_iff hune b).mp hcat
            obtain ⟨huinc, hule⟩ := (descentBottoms_concat_eq_nil_iff hune b).mp hinc
            have hb_eq : b = m := by
              have hgl := maxLetter_eq_getLast_of_descentBottoms_nil hne hinc
              rw [List.getLast_concat] at hgl; omega
            subst hb_eq
            have hgl : maxLetter u = u.getLast hune :=
              maxLetter_eq_getLast_of_descentBottoms_nil hune huinc
            rcases eq_or_lt_of_le hule with heq | hlt
            · exact Or.inl ⟨u, ⟨hulen, hucat, hune, huinc, hgl.trans heq⟩, rfl⟩
            · exact Or.inr ⟨u, ⟨hulen, hucat, hune, huinc, by omega⟩, rfl⟩
          · rintro (⟨u, ⟨hulen, hucat, hune, huinc, humax⟩, rfl⟩ |
              ⟨u, ⟨hulen, hucat, hune, huinc, humax⟩, rfl⟩)
            · have hgl : u.getLast hune = m :=
                (maxLetter_eq_getLast_of_descentBottoms_nil hune huinc).symm.trans humax
              exact ⟨by simp [hulen],
                (isCatalanWord_concat_iff hune m).mpr ⟨hucat, by omega, by omega⟩,
                by simp, (descentBottoms_concat_eq_nil_iff hune m).mpr ⟨huinc, by omega⟩,
                by simp [humax]⟩
            · have hgl : u.getLast hune = m - 1 :=
                (maxLetter_eq_getLast_of_descentBottoms_nil hune huinc).symm.trans humax
              exact ⟨by simp [hulen],
                (isCatalanWord_concat_iff hune m).mpr ⟨hucat, by omega, by omega⟩,
                by simp, (descentBottoms_concat_eq_nil_iff hune m).mpr ⟨huinc, by omega⟩,
                by simp [humax]⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
        rcases eq_or_lt_of_le hmn with rfl | hmlt
        · have hempty : weaklyIncCatalan (n + 1) (n + 2) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
            obtain ⟨hlen, hcat, _, _, hmax⟩ := mem_weaklyIncCatalan_iff.mp hu
            have := maxLetter_le_length_of_isCatalanWord hcat; omega
          rw [show n + 1 + 1 = n + 2 by omega, hempty, Finset.card_empty, zero_add,
            show n + 2 - 1 = n + 1 by omega, ih (n + 1) (by omega) le_rfl]; simp
        · rw [ih m (by omega) (by omega), ih (m - 1) (by omega) (by omega)]
          rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
            show m - 1 - 1 = m - 2 by omega, show m - 1 = (m - 2) + 1 by omega,
            Nat.choose_succ_succ, add_comm]

/-- Decomposition `\eqref{rn(m)form}`: for `1 ≤ m ≤ n`,
`r_n(m) = C(n - 1, m - 1) + ∑_{a=1}^{m-1} r_n(m, a)`. -/
theorem r211Max_eq_choose_add_sum {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    r211Max n m = Nat.choose (n - 1) (m - 1) + ∑ a ∈ Finset.Icc 1 (m - 1), r211 n m a := by
  have hdisj : Disjoint (weaklyIncCatalan n m)
      ((catalanAvoid21_211_max n m).filter fun w ↦ descentBottoms w ≠ []) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      (Finset.mem_filter.mp hw2).2 (mem_weaklyIncCatalan_iff.mp hw1).2.2.2.1
  have hunion : catalanAvoid21_211_max n m =
      weaklyIncCatalan n m ∪
        (catalanAvoid21_211_max n m).filter fun w ↦ descentBottoms w ≠ [] := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, mem_weaklyIncCatalan_iff,
      mem_catalanAvoid21_211_max_iff]
    constructor
    · rintro ⟨hlen, hcat, hav, hne, hmax⟩
      by_cases hinc : descentBottoms w = []
      · exact Or.inl ⟨hlen, hcat, hne, hinc, hmax⟩
      · exact Or.inr ⟨⟨hlen, hcat, hav, hne, hmax⟩, hinc⟩
    · rintro (⟨hlen, hcat, hne, hinc, hmax⟩ | ⟨h, _⟩)
      · exact ⟨hlen, hcat, avoidsVincular21_211_of_descentBottoms_nil hinc, hne, hmax⟩
      · exact h
  rw [r211Max_def, hunion, Finset.card_union_of_disjoint hdisj, card_weaklyIncCatalan n m hm1 hmn]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ (minDescentBottom? w).getD 0)
    (t := Finset.Icc 1 (m - 1)) fun w hw ↦ by
    obtain ⟨hwm, hne_d⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    obtain ⟨_, hcat, _, _, hmax⟩ := mem_catalanAvoid21_211_max_iff.mp hwm
    cases hmin : minDescentBottom? w with
    | none => exact (hne_d (minDescentBottom?_eq_none_iff.mp hmin)).elim
    | some a =>
      obtain ⟨ha_mem, _⟩ := minDescentBottom?_eq_some_iff.mp hmin
      obtain ⟨i, hi, hdesc, hwi⟩ := mem_descentBottoms_iff.mp ha_mem
      have ha1 : 1 ≤ a := hwi ▸ hcat.1.1 _ (List.getElem_mem hi)
      have htop : w[i]'(Nat.lt_of_succ_lt hi) ≤ m :=
        hmax ▸ le_maxLetter_of_mem (List.getElem_mem (Nat.lt_of_succ_lt hi))
      dsimp only; rw [hmin, Option.getD_some]
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [r211_def, catalanAvoid21_211_cell_def]; congr 1; ext w
  simp only [Finset.mem_filter, mem_catalanAvoid21_211_max_iff, mem_catalanAvoid21_iff]
  constructor
  · rintro ⟨⟨⟨hl, hc, hav, _, hm⟩, hd⟩, hget⟩
    cases hmin : minDescentBottom? w with
    | none => exact (hd (minDescentBottom?_eq_none_iff.mp hmin)).elim
    | some b =>
      rw [hmin, Option.getD_some] at hget; subst hget
      exact ⟨⟨hl, hc, hav⟩, hm, rfl⟩
  · rintro ⟨⟨hl, hc, hav⟩, hm, hmin⟩
    have hd : descentBottoms w ≠ [] := fun hnil ↦ by
      rw [minDescentBottom?_eq_none_iff.mpr hnil] at hmin; simp at hmin
    have hne : w ≠ [] := by rintro rfl; simp at hd
    exact ⟨⟨⟨hl, hc, hav, hne, hm⟩, hd⟩, by simp [hmin]⟩

/-- Diagonal value `r_n(n) = 1` for all `n ≥ 1`. -/
theorem r211Max_diag {n : ℕ} (hn : 1 ≤ n) : r211Max n n = 1 := by
  rw [r211Max_eq_choose_add_sum hn le_rfl, Nat.choose_self]
  have hzero : ∑ a ∈ Finset.Icc 1 (n - 1), r211 n n a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ r211_eq_zero_of_outside (by omega)
  omega

/-! ### Initial values, one-step shift identity, and Lemma 3.18 (`a > 1`) -/

@[simp] theorem r211Max_one_one : r211Max 1 1 = 1 := r211Max_diag le_rfl
@[simp] theorem r211Max_two_one : r211Max 2 1 = 1 := by
  rw [r211Max_eq_choose_add_sum le_rfl (by omega)]; simp
@[simp] theorem r211Max_two_two : r211Max 2 2 = 1 := r211Max_diag (by omega)

@[simp] theorem r211_three_two_one : r211 3 2 1 = 1 := by
  have hset : catalanAvoid21_211_cell 3 2 1 = {[1, 2, 1]} := by
    ext w; simp only [mem_catalanAvoid21_211_cell_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hlen, hcat, _, hmax, hmin⟩ ↦ ?_, fun h ↦ by
      subst h; exact ⟨rfl, by decide, by decide, by simp, by simp [minDescentBottom?, minOption]⟩⟩
    rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    have hx : x = 1 := hcat.2 (List.cons_ne_nil _ _); subst hx
    obtain ⟨_, hy1, hstep2⟩ := isStepWord_cons_cons.mp hcat.1
    obtain ⟨hy_pos, hz1, hstep3⟩ := isStepWord_cons_cons.mp hstep2
    have hz_pos : 1 ≤ z := isStepWord_singleton.mp hstep3
    have hmax' : max 1 (max y z) = 2 := by simpa using hmax
    obtain ⟨h1_desc, _⟩ := minDescentBottom?_eq_some_iff.mp hmin
    have hdesc_z : z < y := by
      simp only [descentBottoms_cons_cons, descentBottoms_singleton] at h1_desc
      split_ifs at h1_desc <;> simp at h1_desc <;> omega
    obtain ⟨rfl, rfl⟩ : y = 2 ∧ z = 1 := by omega
    rfl
  rw [r211_def, hset]; simp

/-- Combinatorial finite-difference identity `\eqref{idr2r3e4}` in `ℕ`: for `1 ≤ a < m` and all
`n`, `r_n(m, a) + r_n(m + 1, a + 1) = r_{n + 1}(m + 1, a + 1)`. -/
theorem r211_succ_diff_nat {n m a : ℕ} (ha : 1 ≤ a) (ham : a < m) :
    r211 n m a + r211 n (m + 1) (a + 1) = r211 (n + 1) (m + 1) (a + 1) := by
  let S1 : Finset (List ℕ) := (catalanAvoid21_211_cell n m a).image fun u ↦ 1 :: u.map (· + 1)
  let S2 : Finset (List ℕ) := (catalanAvoid21_211_cell n (m + 1) (a + 1)).image fun v ↦ 1 :: v
  have hinj1 : Function.Injective (fun u : List ℕ ↦ 1 :: u.map (· + 1)) :=
    fun _ _ h ↦ map_add_one_inj (List.cons.inj h).2
  have hinj2 : Function.Injective (fun v : List ℕ ↦ 1 :: v) := fun _ _ h ↦ (List.cons.inj h).2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hw2
    have htail : v = u.map (· + 1) := (List.cons.inj heq).2
    obtain ⟨_, hucat, _, _, _⟩ := mem_catalanAvoid21_211_cell_iff.mp hu
    obtain ⟨_, hvcat, _, _, hvmin⟩ := mem_catalanAvoid21_211_cell_iff.mp hv
    cases u with
    | nil => simp only [List.map_nil] at htail; subst htail; simp at hvmin
    | cons x xs =>
      simp only [List.map_cons] at htail; subst htail
      have hx1 : x = 1 := hucat.2 (List.cons_ne_nil x xs)
      have hx2 : x + 1 = 1 := hvcat.2 (List.cons_ne_nil _ _)
      omega
  have hunion : catalanAvoid21_211_cell (n + 1) (m + 1) (a + 1) = S1 ∪ S2 := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, S1, S2, mem_catalanAvoid21_211_cell_iff]
    constructor
    · rintro ⟨hlen, hcat, hav, hmax, hmin⟩
      cases w with
      | nil => simp at hlen
      | cons c rest =>
        have hc : c = 1 := hcat.2 (List.cons_ne_nil c rest); subst hc
        have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hcat.1.1 x (List.mem_cons_of_mem 1 hx)
        cases rest with
        | nil => simp at hmin
        | cons d tail =>
          by_cases hd1 : d = 1
          · subst hd1
            refine Or.inr ⟨1 :: tail, ⟨by simpa using hlen,
              isCatalanWord_cons_iff.mpr ⟨rfl, (isStepWord_cons_cons.mp hcat.1).2.2⟩,
              (avoidsVincular21_211_cons_one hrest_pos).mp hav, ?_, ?_⟩, rfl⟩
            · rw [maxLetter_cons] at hmax; omega
            · rwa [minDescentBottom?_cons_one hrest_pos] at hmin
          · have hge2 : ∀ x ∈ d :: tail, 2 ≤ x := by
              intro x hx; by_contra hlt
              have hx1 : x = 1 := by have := hrest_pos x hx; omega
              subst hx1
              obtain ⟨α, β, happ, hαne, hno1⟩ := split_first_one hx (fun c _ hc ↦ by
                have := (List.cons.inj hc).1; subst this; exact hd1)
              have hα_last_ge : 2 ≤ α.getLast hαne := by
                have hmem := happ ▸ List.mem_append_left (1 :: β) (List.getLast_mem hαne)
                have hne1 := hno1 _ (List.getLast_mem hαne); have := hrest_pos _ hmem; omega
              have h1_desc : 1 ∈ descentBottoms (d :: tail) := by
                rw [happ, descentBottoms_append hαne (List.cons_ne_nil 1 β), List.head_cons,
                  ite_eq_left_iff.mpr (by omega)]; simp
              rw [minDescentBottom?_cons_one hrest_pos, minDescentBottom?_eq_some_iff] at hmin
              have := hmin.2 1 h1_desc; omega
            let u := (d :: tail).map (· - 1)
            have hu_map : u.map (· + 1) = d :: tail := map_sub_one_map_add_one hge2
            have hune : u ≠ [] := by simp [u]
            refine Or.inl ⟨u, ⟨by simpa [u] using hlen,
              isCatalanWord_map_sub_one hcat.1 hge2, ?_, ?_, ?_⟩, by rw [hu_map]⟩
            · have hav' := (avoidsVincular21_211_cons_one hrest_pos).mp hav
              rw [← hu_map] at hav'; exact avoidsVincular21_211_map_add_one.mp hav'
            · rw [maxLetter_cons, ← hu_map, maxLetter_map_add_one hune] at hmax; omega
            · rw [minDescentBottom?_cons_one hrest_pos, ← hu_map,
                minDescentBottom?_map_add_one] at hmin
              cases hmu : minDescentBottom? u with
              | none => simp [hmu] at hmin
              | some b =>
                simp only [hmu, Option.map_some, Option.some.injEq] at hmin
                obtain rfl : b = a := by omega
                rfl
    · rintro (⟨u, ⟨hulen, hucat, huav, humax, humin⟩, rfl⟩ |
        ⟨v, ⟨hvlen, hvcat, hvav, hvmax, hvmin⟩, rfl⟩)
      · have hune : u ≠ [] := by rintro rfl; simp at humin
        have hpos : ∀ x ∈ u.map (· + 1), 1 ≤ x := fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
        refine ⟨by simp [hulen], isCatalanWord_cons_one_map_add_one hucat,
          (avoidsVincular21_211_cons_one hpos).mpr (avoidsVincular21_211_map_add_one.mpr huav),
          ?_, ?_⟩
        · rw [maxLetter_cons, maxLetter_map_add_one hune, humax]; omega
        · rw [minDescentBottom?_cons_one hpos, minDescentBottom?_map_add_one, humin]; rfl
      · refine ⟨by simp [hvlen], isCatalanWord_cons_one_of_isCatalanWord hvcat,
          (avoidsVincular21_211_cons_one hvcat.1.1).mpr hvav,
          by rw [maxLetter_cons, hvmax]; omega,
          by rw [minDescentBottom?_cons_one hvcat.1.1, hvmin]⟩
  rw [r211_def (n + 1), hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    ← r211_def, ← r211_def]

/-- Lemma 3.18 (`\eqref{21-1lem1e1}`): for `n ≥ 4` and `2 ≤ a < m ≤ n - 1`,
`r_n(m, a) = ∑_{i=1}^{n-m} r_{n-i}(m - 1, a - 1)`. -/
theorem r211_rec_gt_one {n m a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a) (ham : a < m) (hmn : m ≤ n - 1) :
    r211 n m a = ∑ i ∈ Finset.Icc 1 (n - m), r211 (n - i) (m - 1) (a - 1) := by
  have htel : ∀ d : ℕ,
      r211 (m + d) m a = ∑ i ∈ Finset.Icc 1 d, r211 (m + d - i) (m - 1) (a - 1) := by
    intro d
    induction d with
    | zero =>
      simp only [add_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      exact r211_eq_zero_of_outside (by omega)
    | succ d ih =>
      have hstep := r211_succ_diff_nat (n := m + d) (m := m - 1) (a := a - 1)
        (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega, show a - 1 + 1 = a by omega] at hstep
      rw [show m + (d + 1) = m + d + 1 by omega, ← hstep, ih]
      have hsplit : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), show m + d + 1 - 1 = m + d by omega]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ heq; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; congr 1; omega
  have h := htel (n - m)
  rw [show m + (n - m) = n by omega] at h
  exact h

/-! ### Lemma 3.18 (`a = 1`, `\eqref{21-1lem1e2}`) -/

private def join1 (u v : List ℕ) : List ℕ :=
  (1 :: u.map (· + 1)) ++ (1 :: v.map (· + 1))

private lemma join1_inj {u₁ v₁ u₂ v₂ : List ℕ}
    (hu₁ : ∀ x ∈ u₁, 1 ≤ x) (hu₂ : ∀ x ∈ u₂, 1 ≤ x)
    (h : join1 u₁ v₁ = join1 u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have htail : u₁.map (· + 1) ++ 1 :: v₁.map (· + 1) =
      u₂.map (· + 1) ++ 1 :: v₂.map (· + 1) := (List.cons.inj h).2
  have haux : ∀ (a₁ b₁ a₂ b₂ : List ℕ), (∀ x ∈ a₁, x ≠ 1) → (∀ x ∈ a₂, x ≠ 1) →
      a₁ ++ 1 :: b₁ = a₂ ++ 1 :: b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁
    induction a₁ with
    | nil =>
      rintro b₁ (_ | ⟨x, xs⟩) b₂ _ h2 heq
      · exact ⟨rfl, (List.cons.inj heq).2⟩
      · exact (h2 x List.mem_cons_self (List.cons.inj heq).1.symm).elim
    | cons x xs ih =>
      rintro b₁ (_ | ⟨y, ys⟩) b₂ h1 h2 heq
      · exact (h1 x List.mem_cons_self (List.cons.inj heq).1).elim
      · obtain ⟨rfl, hrest⟩ := List.cons.inj heq
        obtain ⟨rfl, rfl⟩ := ih b₁ ys b₂ (fun z hz ↦ h1 z (List.mem_cons_of_mem _ hz))
          (fun z hz ↦ h2 z (List.mem_cons_of_mem _ hz)) hrest
        exact ⟨rfl, rfl⟩
  have hno1 : ∀ u : List ℕ, (∀ y ∈ u, 1 ≤ y) → ∀ x ∈ u.map (· + 1), x ≠ 1 := fun u hu x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; have := hu y hy; omega
  obtain ⟨hum, hvm⟩ := haux _ _ _ _ (hno1 u₁ hu₁) (hno1 u₂ hu₂) htail
  exact ⟨map_add_one_inj hum, map_add_one_inj hvm⟩

private lemma isCatalanWord_join1 {u v : List ℕ} (hu : IsCatalanWord u) (hv : IsCatalanWord v) :
    IsCatalanWord (join1 u v) := by
  let L1 : List ℕ := 1 :: u.map (· + 1)
  let L2 : List ℕ := 1 :: v.map (· + 1)
  have hu_step : IsStepWord L1 := (isCatalanWord_cons_one_map_add_one hu).1
  have hv_step : IsStepWord L2 := (isCatalanWord_cons_one_map_add_one hv).1
  change IsCatalanWord (L1 ++ L2)
  refine ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, fun _ ↦ rfl⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hu_step.1 x hx
    · exact hv_step.1 x hx
  · by_cases hi1 : i + 1 < L1.length
    · rw [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1)]
      exact hu_step.2 i hi1
    · by_cases hi2 : i < L1.length
      · rw [List.getElem_append_right (by omega : L1.length ≤ i + 1)]
        have hzero : i + 1 - L1.length = 0 := by omega
        simp only [hzero, L2, List.getElem_cons_zero]; omega
      · rw [List.getElem_append_right (by omega : L1.length ≤ i + 1),
          List.getElem_append_right (by omega : L1.length ≤ i)]
        have hi' : (i - L1.length) + 1 < L2.length := by
          simp only [List.length_append] at hi; omega
        have hstep := hv_step.2 (i - L1.length) hi'
        have hidx : L2[i + 1 - L1.length]'(by omega) = L2[(i - L1.length) + 1]'hi' := by
          congr 1; omega
        omega

private lemma minDescentBottom?_join1 {u v : List ℕ} (hu : u ≠ []) (hupos : ∀ x ∈ u, 1 ≤ x) :
    minDescentBottom? (join1 u v) = some 1 := by
  have hpos : ∀ x ∈ join1 u v, 1 ≤ x := fun x hx ↦ by
    simp only [join1, List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩) <;> omega
  rw [minDescentBottom?_eq_some_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · have hne1 : 1 :: u.map (· + 1) ≠ [] := List.cons_ne_nil _ _
    have hne2 : 1 :: v.map (· + 1) ≠ [] := List.cons_ne_nil _ _
    have hlast : 2 ≤ (1 :: u.map (· + 1)).getLast hne1 := by
      have hmap_ne : u.map (· + 1) ≠ [] := by simpa using hu
      rw [List.getLast_cons hmap_ne]
      obtain ⟨y, hy_mem, hy⟩ := List.mem_map.mp (List.getLast_mem hmap_ne)
      have := hupos y hy_mem; omega
    rw [join1, descentBottoms_append hne1 hne2, List.head_cons, ite_eq_left_iff.mpr (by omega)]
    simp
  · obtain ⟨i, hi, _, hwi⟩ := mem_descentBottoms_iff.mp hb
    exact hwi ▸ hpos _ (List.getElem_mem hi)

private lemma maxLetter_join1 {u v : List ℕ} (hu : u ≠ []) :
    maxLetter (join1 u v) = max (maxLetter u) (maxLetter v) + 1 := by
  rw [join1, maxLetter_append, maxLetter_cons, maxLetter_cons, maxLetter_map_add_one hu]
  cases v with
  | nil => simp
  | cons a as => rw [maxLetter_map_add_one (List.cons_ne_nil a as)]; omega

private lemma avoidsVincular21_211_join1_iff {u v : List ℕ}
    (hupos : ∀ x ∈ u, 1 ≤ x) (hvpos : ∀ x ∈ v, 1 ≤ x) :
    AvoidsVincular21 2 1 1 (join1 u v) ↔
      AvoidsVincular21 2 1 1 u ∧ AvoidsVincular21 2 1 1 v ∧
        ∀ b ∈ descentBottoms u, b ∉ v := by
  unfold join1
  set L1 : List ℕ := 1 :: u.map (· + 1)
  set L2 : List ℕ := 1 :: v.map (· + 1)
  have hpos_u : ∀ x ∈ u.map (· + 1), 1 ≤ x := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
  have hpos_v : ∀ x ∈ v.map (· + 1), 1 ≤ x := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
  constructor
  · intro hav
    have hav' := avoidsVincular21_211_iff.mp hav
    refine ⟨?_, ?_, ?_⟩
    · rw [← avoidsVincular21_211_map_add_one, ← avoidsVincular21_211_cons_one hpos_u,
        avoidsVincular21_211_iff]
      intro i k hik hk hdesc heq
      have hkL : k < L1.length := hk
      have h1 := hav' i k hik (by simp only [List.length_append]; omega)
      rw [List.getElem_append_left (Nat.lt_trans hik hkL),
        List.getElem_append_left (Nat.lt_trans (Nat.lt_of_succ_lt hik) hkL),
        List.getElem_append_left hkL] at h1
      exact h1 hdesc heq
    · rw [← avoidsVincular21_211_map_add_one, ← avoidsVincular21_211_cons_one hpos_v,
        avoidsVincular21_211_iff]
      intro i k hik hk hdesc heq
      have hkL : k < L2.length := hk
      have h1 := hav' (L1.length + i) (L1.length + k) (by omega)
        (by simp only [List.length_append]; omega)
      simp only [show L1.length + i + 1 = L1.length + (i + 1) by omega,
        List.getElem_append_right (Nat.le_add_right L1.length _), Nat.add_sub_cancel_left] at h1
      exact h1 hdesc heq
    · intro b hb hbv
      obtain ⟨i, hi, hdesc, hwi⟩ := mem_descentBottoms_iff.mp hb
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hbv
      have h1 := hav' (i + 1) (L1.length + (k + 1)) (by simp [L1]; omega) (by simp [L2]; omega)
      have hi1 : i + 1 + 1 < L1.length := by simp [L1]; omega
      rw [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1),
        List.getElem_append_right (Nat.le_add_right L1.length _)] at h1
      simp only [Nat.add_sub_cancel_left, L1, L2, List.getElem_cons_succ, List.getElem_map] at h1
      exact h1 (by omega) (by omega)
  · rintro ⟨huav, hvav, hno⟩
    have hL1av : AvoidsVincular21 2 1 1 L1 :=
      (avoidsVincular21_211_cons_one hpos_u).mpr (avoidsVincular21_211_map_add_one.mpr huav)
    have hL2av : AvoidsVincular21 2 1 1 L2 :=
      (avoidsVincular21_211_cons_one hpos_v).mpr (avoidsVincular21_211_map_add_one.mpr hvav)
    rw [avoidsVincular21_211_iff]
    intro i k hik hk hdesc heq
    by_cases hk1 : k < L1.length
    · rw [List.getElem_append_left (Nat.lt_trans hik hk1),
        List.getElem_append_left (Nat.lt_trans (Nat.lt_of_succ_lt hik) hk1)] at hdesc
      rw [List.getElem_append_left (Nat.lt_trans hik hk1), List.getElem_append_left hk1] at heq
      exact avoidsVincular21_211_iff.mp hL1av i k hik hk1 hdesc heq
    · by_cases hi1 : i + 1 < L1.length
      · rw [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1)] at hdesc
        rw [List.getElem_append_left hi1,
          List.getElem_append_right (by omega : L1.length ≤ k)] at heq
        cases i with
        | zero =>
          simp only [L1, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hdesc
          omega
        | succ j =>
          have hj : j + 1 < u.length := by simp [L1] at hi1; omega
          have hdesc' : u[j + 1]'hj + 1 < u[j]'(Nat.lt_of_succ_lt hj) + 1 := by
            simpa [L1] using hdesc
          have hb_mem : u[j + 1]'hj ∈ descentBottoms u :=
            mem_descentBottoms_iff.mpr ⟨j, hj, by omega, rfl⟩
          have hk2 : k - L1.length < L2.length := by simp at hk; omega
          have hL1_j : L1[j + 1 + 1]'hi1 = u[j + 1]'hj + 1 := by simp [L1]
          rw [hL1_j] at heq
          by_cases hk0 : k - L1.length = 0
          · simp only [hk0, L2, List.getElem_cons_zero] at heq
            have := hupos _ (List.getElem_mem hj); omega
          · obtain ⟨d, hd⟩ : ∃ d, k - L1.length = d + 1 := ⟨k - L1.length - 1, by omega⟩
            have hdv : d < v.length := by simp [L2] at hk2; omega
            simp only [hd, L2, List.getElem_cons_succ, List.getElem_map] at heq
            have hmem : u[j + 1]'hj ∈ v := by
              have : v[d]'hdv = u[j + 1]'hj := by omega
              rw [← this]; exact List.getElem_mem hdv
            exact hno _ hb_mem hmem
      · by_cases hi2 : i < L1.length
        · rw [List.getElem_append_right (by omega : L1.length ≤ i + 1),
            List.getElem_append_right (by omega : L1.length ≤ k)] at heq
          have h0 : i + 1 - L1.length = 0 := by omega
          have hk2 : k - L1.length < L2.length := by simp at hk; omega
          obtain ⟨d, hd⟩ : ∃ d, k - L1.length = d + 1 := ⟨k - L1.length - 1, by omega⟩
          have hdv : d < v.length := by simp [L2] at hk2; omega
          simp only [h0, hd, L2, List.getElem_cons_zero, List.getElem_cons_succ,
            List.getElem_map] at heq
          have := hvpos _ (List.getElem_mem hdv); omega
        · rw [List.getElem_append_right (by omega : L1.length ≤ i + 1),
            List.getElem_append_right (by omega : L1.length ≤ i)] at hdesc
          rw [List.getElem_append_right (by omega : L1.length ≤ i + 1),
            List.getElem_append_right (by omega : L1.length ≤ k)] at heq
          have hidx : i + 1 - L1.length = (i - L1.length) + 1 := by omega
          have hk2 : k - L1.length < L2.length := by simp at hk; omega
          simp only [hidx] at hdesc heq
          exact avoidsVincular21_211_iff.mp hL2av (i - L1.length) (k - L1.length)
            (by omega) hk2 hdesc heq

private lemma no_descentBottom_mem_iff {u v : List ℕ} (hu : IsCatalanWord u) (hv : IsCatalanWord v)
    {i : ℕ} (hmin : minDescentBottom? u = some i) :
    (∀ b ∈ descentBottoms u, b ∉ v) ↔ maxLetter v < i := by
  obtain ⟨hi_mem, hi_le⟩ := minDescentBottom?_eq_some_iff.mp hmin
  obtain ⟨p, hp, _, hup⟩ := mem_descentBottoms_iff.mp hi_mem
  have hi1 : 1 ≤ i := hup ▸ hu.1.1 _ (List.getElem_mem hp)
  constructor
  · intro hno; by_contra hle; push Not at hle
    exact hno i hi_mem (mem_of_le_maxLetter_of_isCatalanWord hv hi1 hle)
  · intro hlt b hb hbv
    have := hi_le b hb; have := le_maxLetter_of_mem hbv; omega

private lemma decompose_single_one {n m : ℕ} {w : List ℕ}
    (hw : w ∈ catalanAvoid21_211_cell n m 1)
    (hsingle : ¬ ∃ t, w = 1 :: 1 :: t) :
    ∃ u v : List ℕ, w = join1 u v ∧ u ≠ [] ∧ IsCatalanWord u ∧ IsCatalanWord v ∧
      AvoidsVincular21 2 1 1 u ∧ AvoidsVincular21 2 1 1 v ∧
      u.length + v.length + 2 = n ∧
      max (maxLetter u) (maxLetter v) + 1 = m ∧
      ∀ b ∈ descentBottoms u, b ∉ v := by
  obtain ⟨hlen, hcat, hav, hmax, hmin⟩ := mem_catalanAvoid21_211_cell_iff.mp hw
  cases w with
  | nil => simp at hmin
  | cons c rest =>
    have hc : c = 1 := hcat.2 (List.cons_ne_nil c rest); subst hc
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hcat.1.1 x (List.mem_cons_of_mem 1 hx)
    have h1_in_desc : 1 ∈ descentBottoms rest := by
      rw [minDescentBottom?_cons_one hrest_pos, minDescentBottom?_eq_some_iff] at hmin; exact hmin.1
    have h1_in_rest : 1 ∈ rest := by
      obtain ⟨i, hi, _, hwi⟩ := mem_descentBottoms_iff.mp h1_in_desc
      exact hwi ▸ List.getElem_mem hi
    cases rest with
    | nil => simp at h1_in_rest
    | cons d tail =>
      have hd1 : d ≠ 1 := fun h ↦ hsingle ⟨tail, h ▸ rfl⟩
      obtain ⟨α, β, happ, hαne, hno1⟩ := split_first_one h1_in_rest (fun a _ ha ↦ by
        have := (List.cons.inj ha).1; subst this; exact hd1)
      have hw_eq : 1 :: d :: tail = (1 :: α) ++ (1 :: β) := by rw [happ]; rfl
      have hα_ge2 : ∀ x ∈ α, 2 ≤ x := fun x hx ↦ by
        have hmem := happ ▸ List.mem_append_left (1 :: β) hx
        have := hrest_pos x hmem; have := hno1 x hx; omega
      have hβ_ge2 : ∀ x ∈ β, 2 ≤ x := by
        intro x hx
        have hmem := happ ▸ List.mem_append_right α (List.mem_cons_of_mem 1 hx)
        have h1le := hrest_pos x hmem
        by_contra hlt; have hx1 : x = 1 := by omega
        subst hx1; obtain ⟨j, hj, hβj⟩ := List.getElem_of_mem hx
        rw [hw_eq] at hav
        have hαpos : 0 < α.length := List.length_pos_iff.mpr hαne
        obtain ⟨l, hl⟩ : ∃ l, α.length = l + 1 := ⟨α.length - 1, by omega⟩
        have hα_last_ge : 2 ≤ α[l]'(by omega) := hα_ge2 _ (List.getElem_mem _)
        have hlen_w : ((1 :: α) ++ (1 :: β)).length = α.length + β.length + 2 := by simp; omega
        have hdesc : ((1 :: α) ++ (1 :: β))[α.length + 1]'(by omega) <
            ((1 :: α) ++ (1 :: β))[α.length]'(by omega) := by
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
          simp only [List.length_cons, Nat.sub_self, List.getElem_cons_zero, hl,
            List.getElem_cons_succ]; omega
        have heq1 : ((1 :: α) ++ (1 :: β))[α.length + 2 + j]'(by omega) =
            ((1 :: α) ++ (1 :: β))[α.length + 1]'(by omega) := by
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp)]
          have hsub : α.length + 2 + j - (1 :: α).length = j + 1 := by simp; omega
          have h0 : α.length + 1 - (1 :: α).length = 0 := by simp
          simp only [hsub, h0, List.getElem_cons_zero, List.getElem_cons_succ, hβj]
        exact avoidsVincular21_211_iff.mp hav α.length (α.length + 2 + j)
          (by omega) (by omega) hdesc heq1
      have hstep_α : IsStepWord (1 :: α) := by
        rw [hw_eq] at hcat
        refine ⟨fun x hx ↦ hcat.1.1 x (List.mem_append_left (1 :: β) hx), fun i hi ↦ ?_⟩
        have hs := hcat.1.2 i (by simp at hi ⊢; omega)
        rwa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_of_succ_lt hi)] at hs
      have hstep_β : IsStepWord (1 :: β) := by
        rw [hw_eq] at hcat
        refine ⟨fun x hx ↦ hcat.1.1 x (List.mem_append_right (1 :: α) hx), fun i hi ↦ ?_⟩
        have hs := hcat.1.2 ((1 :: α).length + i) (by simp at hi ⊢; omega)
        simp only [show (1 :: α).length + i + 1 = (1 :: α).length + (i + 1) by omega,
          List.getElem_append_right (Nat.le_add_right (1 :: α).length _),
          Nat.add_sub_cancel_left] at hs
        exact hs
      let u := α.map (· - 1); let v := β.map (· - 1)
      have hucat : IsCatalanWord u := isCatalanWord_map_sub_one hstep_α hα_ge2
      have hvcat : IsCatalanWord v := isCatalanWord_map_sub_one hstep_β hβ_ge2
      have hjoin_eq : 1 :: d :: tail = join1 u v := by
        rw [hw_eq, join1, map_sub_one_map_add_one hα_ge2, map_sub_one_map_add_one hβ_ge2]
      have hune : u ≠ [] := by simpa [u] using hαne
      rw [hjoin_eq] at hlen hav hmax
      obtain ⟨huav, hvav, hno⟩ := (avoidsVincular21_211_join1_iff hucat.1.1 hvcat.1.1).mp hav
      refine ⟨u, v, hjoin_eq, hune, hucat, hvcat, huav, hvav, ?_, ?_, hno⟩
      · simp [join1] at hlen; omega
      · rwa [maxLetter_join1 hune] at hmax

/-- Lemma 3.18 (`\eqref{21-1lem1e2}`): recurrence for `r_n(m, 1)` when `n ≥ 4` and
`2 ≤ m ≤ n - 1`. -/
theorem r211_rec_one {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n - 1) :
    r211 n m 1 =
      r211 (n - 1) m 1 + r211Max (n - 2) (m - 1) +
        ∑ i ∈ Finset.Icc 1 (m - 2), ∑ j ∈ Finset.Icc i (n - m - 1),
          Nat.choose (j - 1) (i - 1) * r211Max (n - j - 2) (m - 1) +
        ∑ i ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc (m - 1) (n - i - 2),
          Nat.choose (j - 1) (m - 2) * r211Max (n - j - 2) i +
        ∑ i ∈ Finset.Icc 2 (m - 2), ∑ j ∈ Finset.Icc m (n - 3),
          ∑ k ∈ Finset.Icc 1 (min (i - 1) (n - j - 2)),
            r211 j (m - 1) i * r211Max (n - j - 2) k := by
  let P2 : Finset (List ℕ × List ℕ) :=
    (catalanAvoid21_211_max (n - 2) (m - 1)).image (fun u ↦ (u, []))
  let P3 : Finset (List ℕ × List ℕ) :=
    (Finset.Icc 1 (m - 2)).biUnion fun i ↦
      (Finset.Icc i (n - m - 1)).biUnion fun j ↦
        weaklyIncCatalan j i ×ˢ catalanAvoid21_211_max (n - j - 2) (m - 1)
  let P4 : Finset (List ℕ × List ℕ) :=
    (Finset.Icc 1 (m - 1)).biUnion fun i ↦
      (Finset.Icc (m - 1) (n - i - 2)).biUnion fun j ↦
        weaklyIncCatalan j (m - 1) ×ˢ catalanAvoid21_211_max (n - j - 2) i
  let P5 : Finset (List ℕ × List ℕ) :=
    (Finset.Icc 2 (m - 2)).biUnion fun i ↦
      (Finset.Icc m (n - 3)).biUnion fun j ↦
        (Finset.Icc 1 (min (i - 1) (n - j - 2))).biUnion fun k ↦
          catalanAvoid21_211_cell j (m - 1) i ×ˢ catalanAvoid21_211_max (n - j - 2) k
  let C1 : Finset (List ℕ) := (catalanAvoid21_211_cell (n - 1) m 1).image (fun v ↦ 1 :: v)
  let Ps : Finset (List ℕ × List ℕ) := P2 ∪ P3 ∪ P4 ∪ P5
  have hPs_cat : ∀ uv ∈ Ps, uv.1 ≠ [] ∧ IsCatalanWord uv.1 := by
    intro ⟨u, v⟩ huv
    simp only [Ps, P2, P3, P4, P5, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_product] at huv
    rcases huv with ((⟨u', hu', heq⟩ | ⟨_, _, _, _, hu, _⟩) | ⟨_, _, _, _, hu, _⟩) |
      ⟨_, _, _, _, _, _, hu, _⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      exact ⟨(mem_catalanAvoid21_211_max_iff.mp hu').2.2.2.1,
        (mem_catalanAvoid21_211_max_iff.mp hu').2.1⟩
    · exact ⟨(mem_weaklyIncCatalan_iff.mp hu).2.2.1, (mem_weaklyIncCatalan_iff.mp hu).2.1⟩
    · exact ⟨(mem_weaklyIncCatalan_iff.mp hu).2.2.1, (mem_weaklyIncCatalan_iff.mp hu).2.1⟩
    · refine ⟨?_, (mem_catalanAvoid21_211_cell_iff.mp hu).2.1⟩
      rintro rfl; have hmin := (mem_catalanAvoid21_211_cell_iff.mp hu).2.2.2.2; simp at hmin
  have hjoin_inj : Set.InjOn (fun uv : List ℕ × List ℕ ↦ join1 uv.1 uv.2) Ps := by
    intro ⟨_, _⟩ h1 ⟨_, _⟩ h2 h
    have h' := join1_inj (hPs_cat _ (Finset.mem_coe.mp h1)).2.1.1
      (hPs_cat _ (Finset.mem_coe.mp h2)).2.1.1 h
    exact Prod.ext h'.1 h'.2
  have hD1s : Disjoint C1 (Ps.image fun uv ↦ join1 uv.1 uv.2) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨⟨u, v'⟩, huv, heq⟩ := Finset.mem_image.mp hw2
    obtain ⟨hune, hucat⟩ := hPs_cat (u, v') huv
    cases u with
    | nil => exact (hune rfl).elim
    | cons b bs =>
      have hb : b = 1 := hucat.2 (List.cons_ne_nil b bs); subst hb
      cases v with
      | nil => have hlen := (mem_catalanAvoid21_211_cell_iff.mp hv).1; simp at hlen; omega
      | cons a t =>
        have ha : a = 1 := (mem_catalanAvoid21_211_cell_iff.mp hv).2.1.2 (List.cons_ne_nil a t)
        subst ha; simp [join1] at heq
  have hunion : catalanAvoid21_211_cell n m 1 = C1 ∪ Ps.image (fun uv ↦ join1 uv.1 uv.2) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, C1, Ps, P2, P3, P4, P5, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro hw
      by_cases hdbl : ∃ t, w = 1 :: 1 :: t
      · obtain ⟨t, rfl⟩ := hdbl
        obtain ⟨hlen, hcat, hav, hmax, hmin⟩ := mem_catalanAvoid21_211_cell_iff.mp hw
        have hpos : ∀ x ∈ 1 :: t, 1 ≤ x := fun x hx ↦ hcat.1.1 x (List.mem_cons_of_mem 1 hx)
        refine Or.inl ⟨1 :: t, mem_catalanAvoid21_211_cell_iff.mpr ⟨by simp at hlen ⊢; omega,
          isCatalanWord_cons_iff.mpr ⟨rfl, (isStepWord_cons_cons.mp hcat.1).2.2⟩,
          (avoidsVincular21_211_cons_one hpos).mp hav,
          by rw [maxLetter_cons] at hmax; omega,
          by rwa [minDescentBottom?_cons_one hpos] at hmin⟩, rfl⟩
      · obtain ⟨u, v, rfl, hune, hucat, hvcat, huav, hvav, hlen, hmax, hno⟩ :=
          decompose_single_one hw hdbl
        refine Or.inr ⟨(u, v), ?_, rfl⟩
        by_cases hv : v = []
        · subst hv
          simp only [List.length_nil, maxLetter_nil, Nat.max_zero] at hlen hmax
          exact Or.inl (Or.inl (Or.inl ⟨u, mem_catalanAvoid21_211_max_iff.mpr
            ⟨by omega, hucat, huav, hune, by omega⟩, rfl⟩))
        · by_cases huinc : descentBottoms u = []
          · by_cases humax : maxLetter u < m - 1
            · have hvmax : maxLetter v = m - 1 := by omega
              have hu1 := one_le_maxLetter_of_isCatalanWord hucat hune
              have hule := maxLetter_le_length_of_isCatalanWord hucat
              have hvle : m - 1 ≤ v.length := hvmax ▸ maxLetter_le_length_of_isCatalanWord hvcat
              refine Or.inl (Or.inl (Or.inr ⟨maxLetter u, ⟨hu1, by omega⟩, u.length,
                ⟨hule, by omega⟩, mem_weaklyIncCatalan_iff.mpr ⟨rfl, hucat, hune, huinc, rfl⟩,
                mem_catalanAvoid21_211_max_iff.mpr ⟨by dsimp only; omega, hvcat, hvav, hv, hvmax⟩⟩))
            · have humax_eq : maxLetter u = m - 1 := by omega
              have hv1 := one_le_maxLetter_of_isCatalanWord hvcat hv
              have hule : m - 1 ≤ u.length := humax_eq ▸ maxLetter_le_length_of_isCatalanWord hucat
              have hvle := maxLetter_le_length_of_isCatalanWord hvcat
              refine Or.inl (Or.inr ⟨maxLetter v, ⟨hv1, by omega⟩, u.length, ⟨hule, by omega⟩,
                mem_weaklyIncCatalan_iff.mpr ⟨rfl, hucat, hune, huinc, humax_eq⟩,
                mem_catalanAvoid21_211_max_iff.mpr ⟨by dsimp only; omega, hvcat, hvav, hv, rfl⟩⟩)
          · cases humin : minDescentBottom? u with
            | none => exact (huinc (minDescentBottom?_eq_none_iff.mp humin)).elim
            | some i =>
              have hvmax_lt : maxLetter v < i :=
                (no_descentBottom_mem_iff hucat hvcat humin).mp hno
              have hv1 := one_le_maxLetter_of_isCatalanWord hvcat hv
              obtain ⟨hi_mem, _⟩ := minDescentBottom?_eq_some_iff.mp humin
              obtain ⟨p, hp, hdesc, hup⟩ := mem_descentBottoms_iff.mp hi_mem
              have hi_lt_u : i < maxLetter u := by
                have := le_maxLetter_of_mem (List.getElem_mem (Nat.lt_of_succ_lt hp)); omega
              have humax_eq : maxLetter u = m - 1 := by omega
              have hule_ge : m ≤ u.length := by
                have := maxLetter_le_length_sub_one_of_hasDescent hucat huinc; omega
              have hvpos : 1 ≤ v.length := List.length_pos_iff.mpr hv
              have hvle := maxLetter_le_length_of_isCatalanWord hvcat
              refine Or.inr ⟨i, ⟨by omega, by omega⟩, u.length, ⟨hule_ge, by omega⟩,
                maxLetter v, ⟨hv1, le_min (by omega) (by omega)⟩,
                mem_catalanAvoid21_211_cell_iff.mpr ⟨rfl, hucat, huav, humax_eq, humin⟩,
                mem_catalanAvoid21_211_max_iff.mpr ⟨by dsimp only; omega, hvcat, hvav, hv, rfl⟩⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩)
      · obtain ⟨hlen, hcat, hav, hmax, hmin⟩ := mem_catalanAvoid21_211_cell_iff.mp hv
        refine mem_catalanAvoid21_211_cell_iff.mpr ⟨by simp [hlen]; omega,
          isCatalanWord_cons_one_of_isCatalanWord hcat,
          (avoidsVincular21_211_cons_one hcat.1.1).mpr hav,
          by rw [maxLetter_cons, hmax]; omega,
          by rw [minDescentBottom?_cons_one hcat.1.1, hmin]⟩
      · rcases huv with ((⟨u', hu', heq⟩ | ⟨i, hi, j, hj, hu, hv⟩) | ⟨i, hi, j, hj, hu, hv⟩) |
          ⟨i, hi, j, hj, k, hk, hu, hv⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨hlen, hcat, hav, hne, hmax⟩ := mem_catalanAvoid21_211_max_iff.mp hu'
          refine mem_catalanAvoid21_211_cell_iff.mpr ⟨by simp [join1, hlen]; omega,
            isCatalanWord_join1 hcat isCatalanWord_nil,
            (avoidsVincular21_211_join1_iff hcat.1.1 (by simp)).mpr
              ⟨hav, avoidsVincular21_211_of_descentBottoms_nil rfl, by simp⟩,
            by rw [maxLetter_join1 hne, maxLetter_nil, hmax]; omega,
            minDescentBottom?_join1 hne hcat.1.1⟩
        · obtain ⟨hulen, hucat, hune, huinc, humax⟩ := mem_weaklyIncCatalan_iff.mp hu
          obtain ⟨hvlen, hvcat, hvav, _, hvmax⟩ := mem_catalanAvoid21_211_max_iff.mp hv
          refine mem_catalanAvoid21_211_cell_iff.mpr ⟨by simp [join1, hulen, hvlen]; omega,
            isCatalanWord_join1 hucat hvcat,
            (avoidsVincular21_211_join1_iff hucat.1.1 hvcat.1.1).mpr
              ⟨avoidsVincular21_211_of_descentBottoms_nil huinc, hvav, by simp [huinc]⟩,
            by rw [maxLetter_join1 hune, humax, hvmax]; omega,
            minDescentBottom?_join1 hune hucat.1.1⟩
        · obtain ⟨hulen, hucat, hune, huinc, humax⟩ := mem_weaklyIncCatalan_iff.mp hu
          obtain ⟨hvlen, hvcat, hvav, _, hvmax⟩ := mem_catalanAvoid21_211_max_iff.mp hv
          refine mem_catalanAvoid21_211_cell_iff.mpr ⟨by simp [join1, hulen, hvlen]; omega,
            isCatalanWord_join1 hucat hvcat,
            (avoidsVincular21_211_join1_iff hucat.1.1 hvcat.1.1).mpr
              ⟨avoidsVincular21_211_of_descentBottoms_nil huinc, hvav, by simp [huinc]⟩,
            by rw [maxLetter_join1 hune, humax, hvmax]; omega,
            minDescentBottom?_join1 hune hucat.1.1⟩
        · obtain ⟨hulen, hucat, huav, humax, humin⟩ := mem_catalanAvoid21_211_cell_iff.mp hu
          obtain ⟨hvlen, hvcat, hvav, _, hvmax⟩ := mem_catalanAvoid21_211_max_iff.mp hv
          dsimp only at hulen hvlen humax hvmax humin
          have hune : u ≠ [] := by rintro rfl; simp at humin
          have hklt : maxLetter v < i := by have := le_min_iff.mp hk.2; omega
          refine mem_catalanAvoid21_211_cell_iff.mpr ⟨by simp [join1, hulen, hvlen]; omega,
            isCatalanWord_join1 hucat hvcat,
            (avoidsVincular21_211_join1_iff hucat.1.1 hvcat.1.1).mpr
              ⟨huav, hvav, (no_descentBottom_mem_iff hucat hvcat humin).mpr hklt⟩,
            by rw [maxLetter_join1 hune, humax, hvmax]; omega,
            minDescentBottom?_join1 hune hucat.1.1⟩
  have hP3 : P3.card = ∑ i ∈ Finset.Icc 1 (m - 2), ∑ j ∈ Finset.Icc i (n - m - 1),
      Nat.choose (j - 1) (i - 1) * r211Max (n - j - 2) (m - 1) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.card_product, card_weaklyIncCatalan j i (Finset.mem_Icc.mp hi).1
            (Finset.mem_Icc.mp hj).1, r211Max_def]
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
          hne ((mem_weaklyIncCatalan_iff.mp (Finset.mem_product.mp h1).1).1.symm.trans
            (mem_weaklyIncCatalan_iff.mp (Finset.mem_product.mp h2).1).1)
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_product] at h1 h2
        obtain ⟨_, _, hu1, _⟩ := h1; obtain ⟨_, _, hu2, _⟩ := h2
        exact hne ((mem_weaklyIncCatalan_iff.mp hu1).2.2.2.2.symm.trans
          (mem_weaklyIncCatalan_iff.mp hu2).2.2.2.2)
  have hP4 : P4.card = ∑ i ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc (m - 1) (n - i - 2),
      Nat.choose (j - 1) (m - 2) * r211Max (n - j - 2) i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.card_product, card_weaklyIncCatalan j (m - 1) (by omega)
            (Finset.mem_Icc.mp hj).1, show m - 1 - 1 = m - 2 by omega, r211Max_def]
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
          hne ((mem_weaklyIncCatalan_iff.mp (Finset.mem_product.mp h1).1).1.symm.trans
            (mem_weaklyIncCatalan_iff.mp (Finset.mem_product.mp h2).1).1)
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_product] at h1 h2
        obtain ⟨_, _, _, hv1⟩ := h1; obtain ⟨_, _, _, hv2⟩ := h2
        exact hne ((mem_catalanAvoid21_211_max_iff.mp hv1).2.2.2.2.symm.trans
          (mem_catalanAvoid21_211_max_iff.mp hv2).2.2.2.2)
  have hP5 : P5.card = ∑ i ∈ Finset.Icc 2 (m - 2), ∑ j ∈ Finset.Icc m (n - 3),
      ∑ k ∈ Finset.Icc 1 (min (i - 1) (n - j - 2)),
        r211 j (m - 1) i * r211Max (n - j - 2) k := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_product, r211_def, r211Max_def]
        · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
            hne ((mem_catalanAvoid21_211_max_iff.mp (Finset.mem_product.mp h1).2).2.2.2.2.symm.trans
              (mem_catalanAvoid21_211_max_iff.mp (Finset.mem_product.mp h2).2).2.2.2.2)
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
          simp only [Finset.mem_biUnion, Finset.mem_product] at h1 h2
          obtain ⟨_, _, hu1, _⟩ := h1; obtain ⟨_, _, hu2, _⟩ := h2
          exact hne ((mem_catalanAvoid21_211_cell_iff.mp hu1).1.symm.trans
            (mem_catalanAvoid21_211_cell_iff.mp hu2).1)
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_product] at h1 h2
        obtain ⟨_, _, _, _, hu1, _⟩ := h1; obtain ⟨_, _, _, _, hu2, _⟩ := h2
        exact hne (Option.some.inj ((mem_catalanAvoid21_211_cell_iff.mp hu1).2.2.2.2.symm.trans
          (mem_catalanAvoid21_211_cell_iff.mp hu2).2.2.2.2))
  have hPs_card : Ps.card = P2.card + P3.card + P4.card + P5.card := by
    have hD2 : Disjoint P2 ((P3 ∪ P4) ∪ P5) := Finset.disjoint_left.mpr fun ⟨_, _⟩ h2 hr ↦ by
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      simp only [P3, P4, P5, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product] at hr
      rcases hr with (⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩) | ⟨_, _, _, _, _, _, _, hv⟩ <;>
        exact (mem_catalanAvoid21_211_max_iff.mp hv).2.2.2.1 (Prod.mk.inj heq).2.symm
    have hD34 : Disjoint P3 P4 := Finset.disjoint_left.mpr fun ⟨_, _⟩ h3 h4 ↦ by
      simp only [P3, P4, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc] at h3 h4
      obtain ⟨_, hi1, _, _, hu1, _⟩ := h3; obtain ⟨_, _, _, _, hu2, _⟩ := h4
      have h1 := (mem_weaklyIncCatalan_iff.mp hu1).2.2.2.2
      have h2 := (mem_weaklyIncCatalan_iff.mp hu2).2.2.2.2; omega
    have hD345 : Disjoint (P3 ∪ P4) P5 := Finset.disjoint_left.mpr fun ⟨_, _⟩ h34 h5 ↦ by
      simp only [P3, P4, P5, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product] at h34 h5
      obtain ⟨_, _, _, _, _, _, hu2, _⟩ := h5
      have h2 := (mem_catalanAvoid21_211_cell_iff.mp hu2).2.2.2.2
      rcases h34 with ⟨_, _, _, _, hu1, _⟩ | ⟨_, _, _, _, hu1, _⟩ <;>
        · rw [minDescentBottom?_eq_none_iff.mpr (mem_weaklyIncCatalan_iff.mp hu1).2.2.2.1] at h2
          simp at h2
    have hEq : Ps = P2 ∪ ((P3 ∪ P4) ∪ P5) := by simp [Ps, Finset.union_assoc]
    rw [hEq, Finset.card_union_of_disjoint hD2, Finset.card_union_of_disjoint hD345,
      Finset.card_union_of_disjoint hD34]; omega
  rw [r211_def, hunion, Finset.card_union_of_disjoint hD1s,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
    Finset.card_image_of_injOn hjoin_inj, hPs_card,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    hP3, hP4, hP5, ← r211_def, ← r211Max_def]
  omega

/-- Concrete example check from the paper: `r_6(4, 2) = 7`. -/
theorem r211_six_four_two : r211 6 4 2 = 7 := by
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := rfl
  have h431 : r211 4 3 1 = 1 := by
    rw [r211_rec_one (by omega) (by omega) (by omega)]
    have h0 : r211 3 3 1 = 0 := r211_eq_zero_of_outside (by omega)
    simp only [show 4 - 1 = 3 by omega, show 4 - 2 = 2 by omega, show 3 - 2 = 1 by omega,
      show 4 - 3 - 1 = 0 by omega, h0, r211Max_two_two, hIcc12,
      Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
    simp
  have h32 : r211Max 3 2 = 3 := by
    rw [r211Max_eq_choose_add_sum (by omega) (by omega)]; simp
  have h531 : r211 5 3 1 = 6 := by
    rw [r211_rec_one (by omega) (by omega) (by omega)]
    simp only [show 5 - 1 = 4 by omega, show 5 - 2 = 3 by omega, show 3 - 1 = 2 by omega,
      show 3 - 2 = 1 by omega, h431, h32, Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty (by omega : ¬ 2 ≤ 1), Finset.sum_empty, add_zero]
    rw [hIcc12, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
    simp
  rw [r211_rec_gt_one (by omega) (by omega) (by omega) (by omega),
    show 6 - 4 = 2 by omega, show 4 - 1 = 3 by omega, show 2 - 1 = 1 by omega,
    hIcc12, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
  simp [h531, h431]

/-! ### Lemma 3.19 finite-difference identities (`\eqref{idr2r3e3}` and `\eqref{idr2r3e2}`) -/

/-- Binomial finite-difference identity `\eqref{idr2r3e3}` in `ℤ`: for all `k : ℕ` and
`1 ≤ a < m`, `r_n(m, a) = ∑_{ℓ=0}^k (-1)^{k-ℓ} C(k, ℓ) r_{n+ℓ}(m+k, a+k)`. -/
theorem r211_alt_sum_int (k : ℕ) {n m a : ℕ} (ha : 1 ≤ a) (ham : a < m) :
    (r211 n m a : ℤ) =
      ∑ ℓ ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * (r211 (n + ℓ) (m + k) (a + k) : ℤ) := by
  induction k generalizing n m a with
  | zero => simp
  | succ k ih =>
    rw [ih ha ham]
    let f : ℕ → ℤ := fun ℓ ↦ (r211 (n + ℓ) (m + (k + 1)) (a + (k + 1)) : ℤ)
    have hsub : ∀ ℓ, (r211 (n + ℓ) (m + k) (a + k) : ℤ) = f (ℓ + 1) - f ℓ := fun ℓ ↦ by
      have h := r211_succ_diff_nat (n := n + ℓ) (m := m + k) (a := a + k) (by omega) (by omega)
      dsimp only [f]
      rw [show n + (ℓ + 1) = n + ℓ + 1 by omega, show m + (k + 1) = m + k + 1 by omega,
        show a + (k + 1) = a + k + 1 by omega]
      omega
    have hS1 :
        ∑ ℓ ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * f (ℓ + 1) =
          (∑ ℓ ∈ Finset.range k, (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * f (ℓ + 1)) +
            f (k + 1) := by
      rw [Finset.sum_range_succ]; simp
    have hS2 :
        ∑ ℓ ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + 1 - ℓ) * (Nat.choose k ℓ : ℤ) * f ℓ =
          (∑ ℓ ∈ Finset.range k, (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k (ℓ + 1) : ℤ) * f (ℓ + 1)) +
            (-1 : ℤ) ^ (k + 1) * f 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [show k + 1 - (ℓ + 1) = k - ℓ by omega]
    have hRHS :
        ∑ ℓ ∈ Finset.range (k + 2), (-1 : ℤ) ^ (k + 1 - ℓ) * (Nat.choose (k + 1) ℓ : ℤ) * f ℓ =
          (∑ ℓ ∈ Finset.range k,
              (-1 : ℤ) ^ (k - ℓ) * (Nat.choose (k + 1) (ℓ + 1) : ℤ) * f (ℓ + 1)) +
            f (k + 1) + (-1 : ℤ) ^ (k + 1) * f 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_self,
        pow_zero, Nat.choose_self, one_mul]
      congr 1; congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [show k + 1 - (ℓ + 1) = k - ℓ by omega]
    have hmid :
        (∑ ℓ ∈ Finset.range k, (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * f (ℓ + 1)) +
          (∑ ℓ ∈ Finset.range k, (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k (ℓ + 1) : ℤ) * f (ℓ + 1)) =
        ∑ ℓ ∈ Finset.range k,
          (-1 : ℤ) ^ (k - ℓ) * (Nat.choose (k + 1) (ℓ + 1) : ℤ) * f (ℓ + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have hsplit :
        ∑ ℓ ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * (r211 (n + ℓ) (m + k) (a + k) : ℤ) =
        (∑ ℓ ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * f (ℓ + 1)) +
          ∑ ℓ ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + 1 - ℓ) * (Nat.choose k ℓ : ℤ) * f ℓ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ' : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      rw [hsub ℓ, show k + 1 - ℓ = (k - ℓ) + 1 by omega, pow_succ]; ring
    change _ = ∑ ℓ ∈ Finset.range (k + 2),
      (-1 : ℤ) ^ (k + 1 - ℓ) * (Nat.choose (k + 1) ℓ : ℤ) * f ℓ
    linarith [hsplit, hS1, hS2, hRHS, hmid]

/-- Summed finite-difference identity `\eqref{idr2r3e2}` in `ℤ`: for `k : ℕ`, `n : ℕ`, `m : ℕ`,
`∑_{a=1}^{m-1} r_n(m, a) = ∑_{a=1}^{m-1} ∑_{ℓ=0}^k (-1)^{k-ℓ} C(k, ℓ) r_{n+ℓ}(m+k, a+k)`. -/
theorem sum_r211_alt_sum_int (k n m : ℕ) :
    ∑ a ∈ Finset.Icc 1 (m - 1), (r211 n m a : ℤ) =
      ∑ a ∈ Finset.Icc 1 (m - 1), ∑ ℓ ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - ℓ) * (Nat.choose k ℓ : ℤ) * (r211 (n + ℓ) (m + k) (a + k) : ℤ) := by
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_Icc.mp ha
  exact r211_alt_sum_int k ha'.1 (by omega)

end Papers.arxiv_2405_12435
