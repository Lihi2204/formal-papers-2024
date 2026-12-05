module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hansen Shieh, Michael Yang, Ashley Yu,
   "Stack-Sorting with Dotted-Pattern-Avoiding Stacks", arXiv:2411.11914 (v2),
   https://arxiv.org/abs/2411.11914. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2411_11914.Runs

/-!
# Order, Near-Maximal Images of the `1\dot{2}` Machine, and Future Directions

Complete formalization under standard Lean axioms of the `1\dot{2}`-machine order bound, the
characterization of the image of `(s ∘ s_{1\dot{2}})^{\lfloor n/2 \rfloor - 1}` for even and odd
`n ≥ 4`, and the two open conjectures of Section 6 (with verified small-`n` witnesses) from
*Stack-Sorting with Dotted-Pattern-Avoiding Stacks* (`arXiv:2411.11914v2`).

## Main declarations

- **Prefix extension**: `extendPrefix` together with `extendPrefix_apply_lt`,
  `extendPrefix_apply_ge`, `extendPrefix_apply_castLE`, `extendPrefix_refl`, `extendPrefix_one`,
  `extendLast_extendPrefix`, `extendPrefix_extendLast`, `extendPrefix_trans`,
  `extendPrefix_injective`, `extendPrefix_swap`, `oneDotTwoMachine_extendPrefix`, and
  `iterate_oneDotTwoMachine_extendPrefix`.
- **Machine order**: `exists_extendLast_extendLast_oneDotTwoMachine`,
  `iterate_oneDotTwoMachine_div_two`, `isMapTStackSortable_oneDotTwoMachine_div_two`, and
  `exists_extendPrefix_iterate_oneDotTwoMachine`.
- **Near-maximal machine images**: `range_iterate_oneDotTwoMachine_even` and
  `range_iterate_oneDotTwoMachine_odd`.
- **Open conjectures and small-`n` witnesses**: `OneDotTwoMachineSortableConjecture`,
  `oneDotTwoMachineSortableConjecture_def`, `oneDotTwoMachine_sortable_card_one`,
  `oneDotTwoMachine_sortable_card_two`, `oneDotTwoMachine_sortable_card_three`,
  `TwoDotOneMachineEventuallyFixedConjecture`, `twoDotOneMachineEventuallyFixedConjecture_def`,
  `twoDotOneMachine_eventuallyFixed_one`, `twoDotOneMachine_eventuallyFixed_two`, and
  `twoDotOneMachine_eventuallyFixed_three`.

## Source correspondence

Corresponds to `highmin.tex` (lines 21–91) and `future_directions.tex` (`arXiv:2411.11914v2`):
- Lemma 5.3 (`highmin.tex:23-31`): `exists_extendLast_extendLast_oneDotTwoMachine`,
  `iterate_oneDotTwoMachine_div_two`, `isMapTStackSortable_oneDotTwoMachine_div_two`.
- Theorem 5.4 (`highmin.tex:35-91`): `extendPrefix`, `range_iterate_oneDotTwoMachine_even`,
  `range_iterate_oneDotTwoMachine_odd`.
- Conjecture 6.1 (`future_directions.tex:3-5`): `OneDotTwoMachineSortableConjecture` and
  `oneDotTwoMachine_sortable_card_{one,two,three}`.
- Conjecture 6.2 (`future_directions.tex:10-12`): `TwoDotOneMachineEventuallyFixedConjecture`
  and `twoDotOneMachine_eventuallyFixed_{one,two,three}`.
-/

public section

namespace Papers.arxiv_2411_11914

/-! ### 1. Prefix extension of permutations -/

section ExtendPrefix

/-- Extend a permutation `σ : Equiv.Perm (Fin k)` to `Equiv.Perm (Fin n)` (for `k ≤ n`) by fixing
every entry `i` with `k ≤ i.val`. -/
def extendPrefix {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun i := if hi : i.val < k then (σ ⟨i.val, hi⟩).castLE hkn else i
  invFun i := if hi : i.val < k then (σ.symm ⟨i.val, hi⟩).castLE hkn else i
  left_inv i := by
    by_cases hi : i.val < k
    · simp [hi]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.val < k
    · simp [hi]
    · simp [hi]

@[simp] theorem extendPrefix_apply_lt {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k))
    (i : Fin n) (hi : i.val < k) :
    extendPrefix hkn σ i = (σ ⟨i.val, hi⟩).castLE hkn := by
  simp [extendPrefix, hi]

@[simp] theorem extendPrefix_apply_ge {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k))
    (i : Fin n) (hi : k ≤ i.val) :
    extendPrefix hkn σ i = i := by
  simp [extendPrefix, not_lt.mpr hi]

theorem extendPrefix_apply_castLE {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k))
    (j : Fin k) :
    extendPrefix hkn σ (j.castLE hkn) = (σ j).castLE hkn := by
  simp [j.isLt]

@[simp] theorem extendPrefix_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPrefix le_rfl σ = σ := by
  ext i
  simp [i.isLt]

@[simp] theorem extendPrefix_one {k n : ℕ} (hkn : k ≤ n) :
    extendPrefix hkn (1 : Equiv.Perm (Fin k)) = 1 := by
  ext i
  by_cases hi : i.val < k
  · simp [hi]
  · simp [not_lt.mp hi]

@[simp] theorem extendLast_extendPrefix {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    extendLast (extendPrefix hkn σ) = extendPrefix (Nat.le_succ_of_le hkn) σ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [extendLast_last, extendPrefix_apply_ge _ _ _ (by simp [hkn])]
  · intro j
    rw [extendLast_castSucc]
    by_cases hj : j.val < k
    · simp [hj]
    · simp [not_lt.mp hj]

@[simp] theorem extendPrefix_extendLast {k n : ℕ} (hkn : k + 1 ≤ n) (σ : Equiv.Perm (Fin k)) :
    extendPrefix hkn (extendLast σ) = extendPrefix (Nat.le_of_succ_le hkn) σ := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hik : i.val < k
  · have hi1 : i.val < k + 1 := Nat.lt_succ_of_lt hik
    have hcs : (⟨i.val, hi1⟩ : Fin (k + 1)) = (⟨i.val, hik⟩ : Fin k).castSucc := rfl
    rw [extendPrefix_apply_lt hkn _ i hi1, hcs, extendLast_castSucc,
      extendPrefix_apply_lt _ _ i hik]
    rfl
  · by_cases hi1 : i.val < k + 1
    · have hlast : (⟨i.val, hi1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
      rw [extendPrefix_apply_lt hkn _ i hi1, hlast, extendLast_last,
        extendPrefix_apply_ge _ _ i (not_lt.mp hik)]
      exact Fin.ext (by simp; omega)
    · rw [extendPrefix_apply_ge hkn _ i (not_lt.mp hi1),
        extendPrefix_apply_ge _ _ i (not_lt.mp hik)]

theorem extendPrefix_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (σ : Equiv.Perm (Fin k)) :
    extendPrefix hmn (extendPrefix hkm σ) = extendPrefix (hkm.trans hmn) σ := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hik : i.val < k
  · have him : i.val < m := lt_of_lt_of_le hik hkm
    rw [extendPrefix_apply_lt hmn _ i him, extendPrefix_apply_lt hkm _ _ hik,
      extendPrefix_apply_lt (hkm.trans hmn) _ i hik]
    rfl
  · by_cases him : i.val < m
    · rw [extendPrefix_apply_lt hmn _ i him, extendPrefix_apply_ge hkm _ _ (not_lt.mp hik),
        extendPrefix_apply_ge (hkm.trans hmn) _ i (not_lt.mp hik)]
      rfl
    · rw [extendPrefix_apply_ge hmn _ i (not_lt.mp him),
        extendPrefix_apply_ge (hkm.trans hmn) _ i (not_lt.mp hik)]

theorem extendPrefix_injective {k n : ℕ} (hkn : k ≤ n) :
    Function.Injective (extendPrefix (k := k) (n := n) hkn) := by
  intro σ₁ σ₂ h
  ext j
  have hj := congrArg (fun τ ↦ (τ (j.castLE hkn)).val) h
  simpa using hj

theorem extendPrefix_swap {k n : ℕ} (hkn : k ≤ n) (a b : Fin k) :
    extendPrefix hkn (Equiv.swap a b) = Equiv.swap (a.castLE hkn) (b.castLE hkn) := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hi : i.val < k
  · rw [extendPrefix_apply_lt hkn _ i hi]
    have hi_eq : i = (⟨i.val, hi⟩ : Fin k).castLE hkn := Fin.ext rfl
    conv_rhs => rw [hi_eq]
    by_cases ha : (⟨i.val, hi⟩ : Fin k) = a
    · simp [ha]
    · by_cases hb : (⟨i.val, hi⟩ : Fin k) = b
      · simp [hb]
      · have ha' : (⟨i.val, hi⟩ : Fin k).castLE hkn ≠ a.castLE hkn := fun h ↦
          ha (Fin.castLE_injective hkn h)
        have hb' : (⟨i.val, hi⟩ : Fin k).castLE hkn ≠ b.castLE hkn := fun h ↦
          hb (Fin.castLE_injective hkn h)
        rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb']
  · rw [extendPrefix_apply_ge hkn _ i (not_lt.mp hi)]
    have ha : i ≠ a.castLE hkn := fun h ↦ hi (h ▸ a.isLt)
    have hb : i ≠ b.castLE hkn := fun h ↦ hi (h ▸ b.isLt)
    exact (Equiv.swap_apply_of_ne_of_ne ha hb).symm

/-- The `1\dot{2}` machine commutes with `extendPrefix`. -/
@[simp] theorem oneDotTwoMachine_extendPrefix {k n : ℕ} (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin k)) :
    oneDotTwoMachine (extendPrefix hkn σ) = extendPrefix hkn (oneDotTwoMachine σ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← extendLast_extendPrefix (Nat.le_add_right k d), oneDotTwoMachine_extendLast, ih,
      extendLast_extendPrefix]

/-- Iterated application of the `1\dot{2}` machine commutes with `extendPrefix`. -/
@[simp] theorem iterate_oneDotTwoMachine_extendPrefix {k n : ℕ} (hkn : k ≤ n) (t : ℕ)
    (σ : Equiv.Perm (Fin k)) :
    oneDotTwoMachine^[t] (extendPrefix hkn σ) = extendPrefix hkn (oneDotTwoMachine^[t] σ) := by
  induction t generalizing σ with
  | zero => rfl
  | succ t ih => simp [Function.iterate_succ_apply, ih]

end ExtendPrefix

/-! ### 2. Order of the `1\dot{2}` machine -/

section MachineOrder

private theorem stackSort_apply_last {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    τ.stackSort (Fin.last n) = Fin.last n := by
  have hsplit := Equiv.Perm.map_finRange_eq_take_append_drop_last τ
  have hss := Equiv.Perm.map_finRange_stackSort_eq_append τ hsplit
  have hw : τ.stackSort.toWord =
      (((List.finRange (n + 1)).map τ).take (τ.symm (Fin.last n)).val).stackSort ++
        (((List.finRange (n + 1)).map τ).drop ((τ.symm (Fin.last n)).val + 1)).stackSort ++
          [Fin.last n] := by
    simpa [Equiv.Perm.toWord_def] using hss
  have hlen : τ.stackSort.toWord.length = n + 1 := Equiv.Perm.length_toWord _
  have hpref_len :
      ((((List.finRange (n + 1)).map τ).take (τ.symm (Fin.last n)).val).stackSort ++
        (((List.finRange (n + 1)).map τ).drop ((τ.symm (Fin.last n)).val + 1)).stackSort).length =
      n := by
    have := congrArg List.length hw
    rw [hlen, List.length_append, List.length_singleton] at this
    omega
  have hget : τ.stackSort.toWord[n]'(by omega) = Fin.last n := by
    conv_lhs => simp only [hw]
    rw [List.getElem_append_right (by omega)]
    simp [hpref_len]
  rw [Equiv.Perm.getElem_toWord] at hget
  exact hget

/-- One pass through the `1\dot{2}` machine fixes the two largest entries at the end of the
permutation. -/
theorem exists_extendLast_extendLast_oneDotTwoMachine {n : ℕ}
    (ω : Equiv.Perm (Fin (n + 2))) :
    ∃ ρ : Equiv.Perm (Fin n), oneDotTwoMachine ω = extendLast (extendLast ρ) := by
  obtain ⟨τ, hτ⟩ := exists_extendLast_of_apply_last (oneDotTwoStackSort_apply_last ω)
  obtain ⟨ρ, hρ⟩ := exists_extendLast_of_apply_last (stackSort_apply_last τ)
  refine ⟨ρ, ?_⟩
  rw [oneDotTwoMachine_def, hτ, stackSort_extendLast, hρ]

/-- Every permutation of `Fin n` is sorted to the identity after `n / 2` passes through the
`1\dot{2}` machine. -/
theorem iterate_oneDotTwoMachine_div_two {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    oneDotTwoMachine^[n / 2] ω = 1 := by
  match n with
  | 0 => exact Subsingleton.elim _ _
  | 1 => exact Subsingleton.elim _ _
  | m + 2 =>
    obtain ⟨ρ, hρ⟩ := exists_extendLast_extendLast_oneDotTwoMachine ω
    have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [hdiv, Function.iterate_succ_apply, hρ, iterate_oneDotTwoMachine_extendLast,
      iterate_oneDotTwoMachine_extendLast, iterate_oneDotTwoMachine_div_two ρ,
      extendLast_one, extendLast_one]

/-- For `n ≥ 2`, every permutation `ω : Equiv.Perm (Fin n)` is `⌊n / 2⌋`-stack-sortable under the
`1\dot{2}` machine. -/
theorem isMapTStackSortable_oneDotTwoMachine_div_two {n : ℕ} (hn : 2 ≤ n)
    (ω : Equiv.Perm (Fin n)) :
    IsMapTStackSortable oneDotTwoMachine (n / 2) ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (isMapTStackSortable_iff _ _ _).mpr (iterate_oneDotTwoMachine_div_two ω)

/-- After `t` passes through the `1\dot{2}` machine on `Fin (k + 2 * t)`, the last `2 * t`
entries are fixed. -/
theorem exists_extendPrefix_iterate_oneDotTwoMachine {k t : ℕ}
    (ω : Equiv.Perm (Fin (k + 2 * t))) :
    ∃ σ : Equiv.Perm (Fin k),
      oneDotTwoMachine^[t] ω = extendPrefix (Nat.le_add_right k (2 * t)) σ := by
  induction t with
  | zero => exact ⟨ω, by simp⟩
  | succ t ih =>
    obtain ⟨ρ, hρ⟩ := exists_extendLast_extendLast_oneDotTwoMachine ω
    obtain ⟨σ, hσ⟩ := ih ρ
    refine ⟨σ, ?_⟩
    rw [Function.iterate_succ_apply, hρ, iterate_oneDotTwoMachine_extendLast,
      iterate_oneDotTwoMachine_extendLast, hσ, extendLast_extendPrefix, extendLast_extendPrefix]

end MachineOrder

/-! ### 3. Image of `(s ∘ s_{1\dot{2}})^{\lfloor n/2 \rfloor - 1}` -/

section MachineNearMaxImage

private theorem exists_stackSort_eq_append_max {α : Type*} [LinearOrder α] {l : List α}
    (hl : l ≠ []) :
    ∃ u m, l.stackSort = u ++ [m] ∧ ∀ x ∈ l.stackSort, x ≤ m := by
  obtain ⟨A, m, B, hsp⟩ := List.splitMax_ne_nil hl
  refine ⟨A.stackSort ++ B.stackSort, m, List.stackSort_eq_of_splitMax hsp, fun x hx ↦ ?_⟩
  rw [List.mem_stackSort, ← List.splitMax_append_eq hsp, List.mem_append, List.mem_cons] at hx
  rcases hx with hxA | rfl | hxB
  · exact (List.splitMax_left_lt hsp hxA).le
  · exact le_rfl
  · exact List.splitMax_right_le hsp hxB

private theorem not_stackSort_eq_of_mem_gt_last {α : Type*} [LinearOrder α] {l u : List α}
    {x m : α} (heq : l.stackSort = u ++ [m]) (hx : x ∈ u) (hmx : m < x) : False := by
  have hne : l ≠ [] := fun h ↦ by simp [h] at heq
  obtain ⟨u', m', hm', hle⟩ := exists_stackSort_eq_append_max hne
  have hm_eq : m = m' := by
    have h1 := congrArg List.getLast? heq
    have h2 := congrArg List.getLast? hm'
    simpa using h1.symm.trans h2
  exact not_le_of_gt hmx (hm_eq ▸ hle x (heq ▸ List.mem_append_left [m] hx))

private theorem not_mem_range_oneDotTwoMachine_fin5_32145 (τ : Equiv.Perm (Fin 5)) :
    oneDotTwoMachine τ ≠ extendPrefix (by decide : 3 ≤ 5) (Equiv.swap (0 : Fin 3) 2) := by
  intro heq
  obtain ⟨ρ, hρ⟩ := exists_extendLast_of_apply_last (oneDotTwoStackSort_apply_last τ)
  have hmach : oneDotTwoMachine τ = extendLast ρ.stackSort := by
    rw [oneDotTwoMachine_def, hρ, stackSort_extendLast]
  have htarget :
      extendPrefix (by decide : 3 ≤ 5) (Equiv.swap (0 : Fin 3) 2) =
        extendLast (extendPrefix (by decide : 3 ≤ 4) (Equiv.swap (0 : Fin 3) 2)) :=
    (extendLast_extendPrefix (by decide : 3 ≤ 4) (Equiv.swap (0 : Fin 3) 2)).symm
  have hρss : ρ.stackSort = extendPrefix (by decide : 3 ≤ 4) (Equiv.swap (0 : Fin 3) 2) :=
    extendLast_injective (hmach.symm.trans (heq.trans htarget))
  have hword : ρ.stackSort.toWord = [(2 : Fin 4), 1, 0, 3] := by
    rw [hρss, Equiv.Perm.toWord_def]; decide
  have hss := Equiv.Perm.map_finRange_stackSort_eq_append ρ
    (Equiv.Perm.map_finRange_eq_take_append_drop_last ρ)
  set L := ((List.finRange 4).map ρ).take (ρ.symm (Fin.last 3)).val
  set R := ((List.finRange 4).map ρ).drop ((ρ.symm (Fin.last 3)).val + 1)
  have hcat : L.stackSort ++ R.stackSort ++ [Fin.last 3] = [(2 : Fin 4), 1, 0] ++ [Fin.last 3] := by
    rw [← hss, ← Equiv.Perm.toWord_def, hword]; rfl
  have hcat' : L.stackSort ++ R.stackSort = [(2 : Fin 4), 1, 0] := List.append_cancel_right hcat
  rcases hL : L.stackSort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · exact not_stackSort_eq_of_mem_gt_last (l := R) (u := [(2 : Fin 4), 1]) (x := 2) (m := 0)
      (by simpa [hL] using hcat') (by simp) (by decide)
  · exact not_stackSort_eq_of_mem_gt_last (l := R) (u := [(1 : Fin 4)]) (x := 1) (m := 0)
      (by simpa [hL] using congrArg List.tail hcat') (by simp) (by decide)
  · exact not_stackSort_eq_of_mem_gt_last (l := L) (u := [(2 : Fin 4)]) (x := 2) (m := 1)
      (by simpa [hL] using congrArg (List.take 2) hcat') (by simp) (by decide)
  · exact not_stackSort_eq_of_mem_gt_last (l := L) (u := [(2 : Fin 4), 1]) (x := 2) (m := 0)
      (by simpa [hL] using congrArg (List.take 3) hcat') (by simp) (by decide)
  · have hlen := congrArg List.length hcat'
    rw [hL] at hlen; simp at hlen

private theorem peakRuns_of_pairwise_lt {α : Type*} [LinearOrder α] {l : List α}
    (hpw : l.Pairwise (· < ·)) :
    peakRuns l = l.map (fun x ↦ [x]) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [peakRuns_single]
    | cons b t' =>
      have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have hpw' : (b :: t').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      rw [peakRuns_cons]
      have hdec : decide (b ≤ a) = false := decide_eq_false (not_le_of_gt hab)
      simp only [List.takeWhile_cons, List.dropWhile_cons, hdec, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.cons.injEq, true_and]
      exact ih hpw'

private theorem stackSort_of_pairwise_gt {α : Type*} [LinearOrder α] {l : List α}
    (hpw : l.Pairwise (· > ·)) :
    l.stackSort = l.reverse := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hat : ∀ y ∈ t, y ≤ a := fun y hy ↦ ((List.pairwise_cons.mp hpw).1 y hy).le
    have hpw' : t.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hss := List.stackSort_append_max_append [] t a (by simp) hat
    simp only [List.nil_append, List.stackSort_nil] at hss
    rw [hss, ih hpw', List.reverse_cons]

private theorem stackSort_reverse_of_pairwise_lt {α : Type*} [LinearOrder α] {l : List α}
    (hpw : l.Pairwise (· < ·)) :
    l.reverse.stackSort = l := by
  have hgt : l.reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (by simpa [gt_iff_lt] using hpw)
  rw [stackSort_of_pairwise_gt hgt, List.reverse_reverse]

private theorem flatten_map_reverse_singleton {α : Type*} (l : List α) :
    ((l.map (fun x ↦ [x])).map List.reverse).flatten = l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.reverse_singleton, List.flatten_cons, List.singleton_append, ih]

private theorem oneDotTwoStackSort_word_of_inc_max {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {A B : List (Fin n)} {m : Fin n} (hword : ω.toWord = A ++ m :: B)
    (hA : A.Pairwise (· < ·)) (hAm : ∀ x ∈ A, x < m) (hBm : ∀ y ∈ B, y ≤ m) :
    (oneDotTwoStackSort ω).toWord = A ++ B.reverse ++ [m] := by
  rw [toWord_oneDotTwoStackSort, hword, peakRuns_append_of_lt A B hAm,
    peakRuns_of_pairwise_lt hA, peakRuns_single hBm, List.map_append, List.flatten_append,
    flatten_map_reverse_singleton]
  simp [List.reverse_cons, List.append_assoc]

private theorem toWord_extendLast_extendLast {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (extendLast (extendLast ω)).toWord =
      ω.toWord.map (Fin.castSucc ∘ Fin.castSucc) ++
        [Fin.castSucc (Fin.last n), Fin.last (n + 1)] := by
  rw [toWord_extendLast, toWord_extendLast, List.map_append, List.map_map, List.map_singleton,
    List.append_assoc]
  rfl

private theorem finRange_add_two (n : ℕ) :
    List.finRange (n + 2) =
      (List.finRange n).map (Fin.castSucc ∘ Fin.castSucc) ++
        [Fin.castSucc (Fin.last n), Fin.last (n + 1)] := by
  have h := toWord_extendLast_extendLast (1 : Equiv.Perm (Fin n))
  simpa [Equiv.Perm.toWord_def] using h

private theorem strictMono_castSucc2 (n : ℕ) :
    StrictMono (Fin.castSucc ∘ Fin.castSucc : Fin n → Fin (n + 2)) :=
  Fin.strictMono_castSucc.comp Fin.strictMono_castSucc

private theorem castSucc2_lt_penult {n : ℕ} (x : Fin n) :
    (Fin.castSucc (Fin.castSucc x) : Fin (n + 2)) < Fin.castSucc (Fin.last n) :=
  Fin.strictMono_castSucc (Fin.castSucc_lt_last x)

private theorem penult_lt_last (n : ℕ) :
    (Fin.castSucc (Fin.last n) : Fin (n + 2)) < Fin.last (n + 1) :=
  Fin.castSucc_lt_last (Fin.last n)

private theorem mem_map_castSucc2_lt_penult {n : ℕ} {l : List (Fin n)} {x : Fin (n + 2)}
    (hx : x ∈ l.map (Fin.castSucc ∘ Fin.castSucc)) :
    x < Fin.castSucc (Fin.last n) := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
  exact castSucc2_lt_penult u

private theorem pairwise_lt_map_castSucc2 {n : ℕ} {l : List (Fin n)} (hl : l.Pairwise (· < ·)) :
    (l.map (Fin.castSucc ∘ Fin.castSucc)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (hl.imp fun h ↦ strictMono_castSucc2 n h)

private theorem pairwise_lt_append_singleton {α : Type*} [LinearOrder α] {l : List α} {m : α}
    (hl : l.Pairwise (· < ·)) (hm : ∀ x ∈ l, x < m) :
    (l ++ [m]).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun x hx y hy ↦ by
    rw [List.mem_singleton.mp hy]; exact hm x hx⟩

private theorem stackSort_inc_pen_rev_top {n : ℕ} {A B : List (Fin n)}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    let f : Fin n → Fin (n + 2) := Fin.castSucc ∘ Fin.castSucc
    let pen : Fin (n + 2) := Fin.castSucc (Fin.last n)
    let top : Fin (n + 2) := Fin.last (n + 1)
    ((A.map f ++ pen :: (B.map f).reverse) ++ [top]).stackSort =
      (A ++ B).map f ++ [pen, top] := by
  intro f pen top
  have hlt_top : ∀ x ∈ A.map f ++ pen :: (B.map f).reverse, x < top := fun x hx ↦ by
    rcases List.mem_append.mp hx with hxA | hxR
    · exact lt_trans (mem_map_castSucc2_lt_penult hxA) (penult_lt_last n)
    · rcases List.mem_cons.mp hxR with rfl | hxB
      · exact penult_lt_last n
      · exact lt_trans (mem_map_castSucc2_lt_penult (List.mem_reverse.mp hxB)) (penult_lt_last n)
  have hss1 := List.stackSort_append_max_append (A.map f ++ pen :: (B.map f).reverse) [] top
    hlt_top (by simp)
  have hss2 := List.stackSort_append_max_append (A.map f) (B.map f).reverse pen
    (fun _ hx ↦ mem_map_castSucc2_lt_penult hx)
    (fun _ hx ↦ (mem_map_castSucc2_lt_penult (List.mem_reverse.mp hx)).le)
  simp only [List.stackSort_nil, List.append_nil] at hss1
  rw [hss1, hss2, List.stackSort_eq_self_of_pairwise_lt (pairwise_lt_map_castSucc2 hA),
    stackSort_reverse_of_pairwise_lt (pairwise_lt_map_castSucc2 hB)]
  simp [f, List.append_assoc]

/-- Single two-element lifting step `(A, B) ↦ (A' ++ [n + 1], B' ++ [n])` matching the recursive
witness families for `21`, `132`, and `312`. -/
private theorem step_split_inc {n : ℕ} (A B : List (Fin n))
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hperm : (A ++ B).Perm (List.finRange n)) :
    ∃ (A' B' : List (Fin (n + 2)))
      (_ : A'.Pairwise (· < ·)) (_ : B'.Pairwise (· < ·))
      (hp' : (A' ++ B').Perm (List.finRange (n + 2))),
      oneDotTwoMachine (Equiv.Perm.ofWord (A' ++ B') hp') =
        extendLast (extendLast (Equiv.Perm.ofWord (A ++ B) hperm)) := by
  let f : Fin n → Fin (n + 2) := Fin.castSucc ∘ Fin.castSucc
  let pen : Fin (n + 2) := Fin.castSucc (Fin.last n)
  let top : Fin (n + 2) := Fin.last (n + 1)
  let A' : List (Fin (n + 2)) := A.map f ++ [top]
  let B' : List (Fin (n + 2)) := B.map f ++ [pen]
  have hA' : A'.Pairwise (· < ·) :=
    pairwise_lt_append_singleton (pairwise_lt_map_castSucc2 hA)
      (fun _ hx ↦ lt_trans (mem_map_castSucc2_lt_penult hx) (penult_lt_last n))
  have hB' : B'.Pairwise (· < ·) :=
    pairwise_lt_append_singleton (pairwise_lt_map_castSucc2 hB)
      (fun _ hx ↦ mem_map_castSucc2_lt_penult hx)
  have hp' : (A' ++ B').Perm (List.finRange (n + 2)) := by
    rw [finRange_add_two]
    have h1 : A' ++ B' = A.map f ++ ([top] ++ (B.map f ++ [pen])) := by
      simp [A', B', List.append_assoc]
    have h2 : (A.map f ++ ([top] ++ (B.map f ++ [pen]))).Perm
        (A.map f ++ ((B.map f ++ [pen]) ++ [top])) :=
      List.Perm.append_left _ List.perm_append_comm
    have h3 : A.map f ++ ((B.map f ++ [pen]) ++ [top]) = (A ++ B).map f ++ [pen, top] := by
      simp [List.append_assoc]
    rw [h1]
    exact h2.trans (h3 ▸ (hperm.map f).append_right [pen, top])
  refine ⟨A', B', hA', hB', hp', ?_⟩
  apply Equiv.Perm.toWord_injective
  have hw1 : (Equiv.Perm.ofWord (A' ++ B') hp').toWord = A.map f ++ top :: B' := by
    rw [Equiv.Perm.toWord_ofWord]; simp [A', List.append_assoc]
  have h12 : (oneDotTwoStackSort (Equiv.Perm.ofWord (A' ++ B') hp')).toWord =
      (A.map f ++ pen :: (B.map f).reverse) ++ [top] := by
    have h := oneDotTwoStackSort_word_of_inc_max hw1 (pairwise_lt_map_castSucc2 hA)
      (fun _ hx ↦ lt_trans (mem_map_castSucc2_lt_penult hx) (penult_lt_last n))
      (fun y _ ↦ Fin.le_last y)
    simpa [B', List.reverse_append, List.append_assoc] using h
  rw [toWord_oneDotTwoMachine, h12, toWord_extendLast_extendLast, Equiv.Perm.toWord_ofWord]
  exact stackSort_inc_pen_rev_top hA hB

/-- Single two-element lifting step `(A, B) ↦ (A' ++ [n, n + 1], B')` matching the explicit
cyclic witness family `234...n 1` for `231`. -/
private theorem step_shift_inc {n : ℕ} (A B : List (Fin n))
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hperm : (A ++ B).Perm (List.finRange n)) :
    ∃ (A' B' : List (Fin (n + 2)))
      (_ : A'.Pairwise (· < ·)) (_ : B'.Pairwise (· < ·))
      (hp' : (A' ++ B').Perm (List.finRange (n + 2))),
      oneDotTwoMachine (Equiv.Perm.ofWord (A' ++ B') hp') =
        extendLast (extendLast (Equiv.Perm.ofWord (A ++ B) hperm)) := by
  let f : Fin n → Fin (n + 2) := Fin.castSucc ∘ Fin.castSucc
  let pen : Fin (n + 2) := Fin.castSucc (Fin.last n)
  let top : Fin (n + 2) := Fin.last (n + 1)
  let A' : List (Fin (n + 2)) := A.map f ++ [pen, top]
  let B' : List (Fin (n + 2)) := B.map f
  have hApen_pw : (A.map f ++ [pen]).Pairwise (· < ·) :=
    pairwise_lt_append_singleton (pairwise_lt_map_castSucc2 hA)
      (fun _ hx ↦ mem_map_castSucc2_lt_penult hx)
  have hApen_lt_top : ∀ x ∈ A.map f ++ [pen], x < top := fun x hx ↦ by
    rcases List.mem_append.mp hx with hxA | hxP
    · exact lt_trans (mem_map_castSucc2_lt_penult hxA) (penult_lt_last n)
    · rw [List.mem_singleton.mp hxP]; exact penult_lt_last n
  have hA' : A'.Pairwise (· < ·) := by
    have hsplit : A' = (A.map f ++ [pen]) ++ [top] := by simp [A', List.append_assoc]
    rw [hsplit]
    exact pairwise_lt_append_singleton hApen_pw hApen_lt_top
  have hp' : (A' ++ B').Perm (List.finRange (n + 2)) := by
    rw [finRange_add_two]
    have h1 : A' ++ B' = A.map f ++ ([pen, top] ++ B.map f) := by
      simp [A', B', List.append_assoc]
    have h2 : (A.map f ++ ([pen, top] ++ B.map f)).Perm
        (A.map f ++ (B.map f ++ [pen, top])) :=
      List.Perm.append_left _ List.perm_append_comm
    have h3 : A.map f ++ (B.map f ++ [pen, top]) = (A ++ B).map f ++ [pen, top] := by
      simp [List.append_assoc]
    rw [h1]
    exact h2.trans (h3 ▸ (hperm.map f).append_right [pen, top])
  refine ⟨A', B', hA', pairwise_lt_map_castSucc2 hB, hp', ?_⟩
  apply Equiv.Perm.toWord_injective
  have hw1 : (Equiv.Perm.ofWord (A' ++ B') hp').toWord =
      (A.map f ++ [pen]) ++ top :: B.map f := by
    rw [Equiv.Perm.toWord_ofWord]; simp [A', B', List.append_assoc]
  have h12 : (oneDotTwoStackSort (Equiv.Perm.ofWord (A' ++ B') hp')).toWord =
      (A.map f ++ pen :: (B.map f).reverse) ++ [top] := by
    have h := oneDotTwoStackSort_word_of_inc_max hw1 hApen_pw hApen_lt_top (fun y _ ↦ Fin.le_last y)
    simpa [List.append_assoc] using h
  rw [toWord_oneDotTwoMachine, h12, toWord_extendLast_extendLast, Equiv.Perm.toWord_ofWord]
  exact stackSort_inc_pen_rev_top hA hB

private theorem exists_preimage_of_step
    (hstep : ∀ {m : ℕ} (A B : List (Fin m)),
      A.Pairwise (· < ·) → B.Pairwise (· < ·) → ∀ hp : (A ++ B).Perm (List.finRange m),
      ∃ (A' B' : List (Fin (m + 2)))
        (_ : A'.Pairwise (· < ·)) (_ : B'.Pairwise (· < ·))
        (hp' : (A' ++ B').Perm (List.finRange (m + 2))),
        oneDotTwoMachine (Equiv.Perm.ofWord (A' ++ B') hp') =
          extendLast (extendLast (Equiv.Perm.ofWord (A ++ B) hp)))
    {n : ℕ} (A B : List (Fin n)) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hperm : (A ++ B).Perm (List.finRange n)) (k : ℕ) :
    ∃ (Ak Bk : List (Fin (n + 2 * k)))
      (_ : Ak.Pairwise (· < ·)) (_ : Bk.Pairwise (· < ·))
      (hp : (Ak ++ Bk).Perm (List.finRange (n + 2 * k))),
      oneDotTwoMachine^[k] (Equiv.Perm.ofWord (Ak ++ Bk) hp) =
        extendPrefix (Nat.le_add_right n (2 * k)) (Equiv.Perm.ofWord (A ++ B) hperm) := by
  induction k with
  | zero => exact ⟨A, B, hA, hB, hperm, by simp⟩
  | succ k ih =>
    obtain ⟨Ak, Bk, hAk, hBk, hpk, hiter⟩ := ih
    obtain ⟨Ak1, Bk1, hAk1, hBk1, hpk1, h1⟩ := hstep Ak Bk hAk hBk hpk
    refine ⟨Ak1, Bk1, hAk1, hBk1, hpk1, ?_⟩
    rw [Function.iterate_succ_apply, h1, iterate_oneDotTwoMachine_extendLast,
      iterate_oneDotTwoMachine_extendLast, hiter, extendLast_extendPrefix, extendLast_extendPrefix]

private theorem perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide +revert

private theorem perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨
    σ = Equiv.swap 1 2 ∨
    σ = Equiv.swap 0 1 ∨
    σ = Equiv.Perm.ofWord [(1 : Fin 3), 2, 0] (by decide) ∨
    σ = Equiv.Perm.ofWord [(2 : Fin 3), 0, 1] (by decide) ∨
    σ = Equiv.swap 0 2 := by
  decide +revert

/-- Characterization of the image of `(s ∘ s_{1\dot{2}})^{\lfloor n/2 \rfloor - 1}` for even
`n ≥ 4`: it consists of `1234...n` and `2134...n`. -/
theorem range_iterate_oneDotTwoMachine_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    Set.range (oneDotTwoMachine (n := n)^[n / 2 - 1]) =
      {1, Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩} := by
  obtain ⟨k, hk⟩ := heven
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 + 2 * (m + 1) := ⟨k - 2, by omega⟩
  have hexp : (2 + 2 * (m + 1)) / 2 - 1 = m + 1 := by omega
  rw [hexp]
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_extendPrefix_iterate_oneDotTwoMachine (k := 2) (t := m + 1) ω
    rw [hσ]
    rcases perm_fin2_cases σ with rfl | rfl
    · exact Or.inl (extendPrefix_one _)
    · right
      rw [extendPrefix_swap]
      rfl
  · rintro (rfl | rfl)
    · exact ⟨1, iterate_oneDotTwoMachine_one _ _⟩
    · have hp0 : ([(1 : Fin 2)] ++ [(0 : Fin 2)]).Perm (List.finRange 2) := by decide
      obtain ⟨Ak, Bk, _, _, hpk, hiter⟩ := exists_preimage_of_step step_split_inc
        [(1 : Fin 2)] [(0 : Fin 2)] (by decide) (by decide) hp0 (m + 1)
      refine ⟨Equiv.Perm.ofWord (Ak ++ Bk) hpk, ?_⟩
      rw [hiter]
      have hbase : Equiv.Perm.ofWord ([(1 : Fin 2)] ++ [(0 : Fin 2)]) hp0 = Equiv.swap 0 1 := by
        apply Equiv.Perm.toWord_injective
        rw [Equiv.Perm.toWord_ofWord, Equiv.Perm.toWord_def]
        decide
      rw [hbase, extendPrefix_swap]
      rfl

/-- Characterization of the image of `(s ∘ s_{1\dot{2}})^{\lfloor n/2 \rfloor - 1}` for odd
`n ≥ 4`: it consists of the five permutations fixing entries `4, ..., n` whose `3`-element prefix
is not `321`. -/
theorem range_iterate_oneDotTwoMachine_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    Set.range (oneDotTwoMachine (n := n)^[n / 2 - 1]) =
      {1,
       Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩,
       Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩,
       extendPrefix (by omega) (Equiv.Perm.ofWord [(1 : Fin 3), 2, 0] (by decide)),
       extendPrefix (by omega) (Equiv.Perm.ofWord [(2 : Fin 3), 0, 1] (by decide))} := by
  refine Set.Subset.antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 2 * m := ⟨k - 2, by omega⟩
    have hexp : (5 + 2 * m) / 2 - 1 = m + 1 := by omega
    rw [hexp]
    rintro _ ⟨ω, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain ⟨τ, hτ⟩ := exists_extendPrefix_iterate_oneDotTwoMachine (k := 5) (t := m) ω
    rw [Function.iterate_succ_apply', hτ, oneDotTwoMachine_extendPrefix]
    obtain ⟨σ, hσ⟩ := exists_extendLast_extendLast_oneDotTwoMachine τ
    have hσ' : oneDotTwoMachine τ = extendPrefix (by decide : 3 ≤ 5) σ := by
      conv_lhs => rw [hσ, ← extendPrefix_refl σ, extendLast_extendPrefix, extendLast_extendPrefix]
    rw [hσ', extendPrefix_trans]
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (extendPrefix_one _)
    · exact Or.inr (Or.inl (by rw [extendPrefix_swap]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [extendPrefix_swap]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hσ' (not_mem_range_oneDotTwoMachine_fin5_32145 τ)
  · rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, iterate_oneDotTwoMachine_one _ _⟩
    · obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 2 * (m + 1) := ⟨k - 2, by omega⟩
      have hexp : (3 + 2 * (m + 1)) / 2 - 1 = m + 1 := by omega
      rw [hexp]
      have hp0 : ([(0 : Fin 3), 2] ++ [(1 : Fin 3)]).Perm (List.finRange 3) := by decide
      obtain ⟨Ak, Bk, _, _, hpk, hiter⟩ := exists_preimage_of_step step_split_inc
        [(0 : Fin 3), 2] [(1 : Fin 3)] (by decide) (by decide) hp0 (m + 1)
      refine ⟨Equiv.Perm.ofWord (Ak ++ Bk) hpk, ?_⟩
      rw [hiter]
      have hbase : Equiv.Perm.ofWord ([(0 : Fin 3), 2] ++ [(1 : Fin 3)]) hp0 = Equiv.swap 1 2 := by
        apply Equiv.Perm.toWord_injective
        rw [Equiv.Perm.toWord_ofWord, Equiv.Perm.toWord_def]
        decide
      rw [hbase, extendPrefix_swap]
      rfl
    · obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, rfl⟩ : ∃ m, n = (2 + 2 * (m + 1)) + 1 := ⟨k - 2, by omega⟩
      have hexp : ((2 + 2 * (m + 1)) + 1) / 2 - 1 = (2 + 2 * (m + 1)) / 2 - 1 := by omega
      rw [hexp]
      have hev := range_iterate_oneDotTwoMachine_even (n := 2 + 2 * (m + 1)) (by omega)
        ⟨m + 2, by omega⟩
      have hmem :
          Equiv.swap (⟨0, by omega⟩ : Fin (2 + 2 * (m + 1))) ⟨1, by omega⟩ ∈
            Set.range (oneDotTwoMachine (n := 2 + 2 * (m + 1))^[(2 + 2 * (m + 1)) / 2 - 1]) := by
        rw [hev]
        simp
      obtain ⟨ω, hω⟩ := hmem
      refine ⟨extendLast ω, ?_⟩
      rw [iterate_oneDotTwoMachine_extendLast, hω]
      have hswap :
          extendLast (Equiv.swap (⟨0, by omega⟩ : Fin (2 + 2 * (m + 1))) ⟨1, by omega⟩) =
            Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [← extendPrefix_refl (Equiv.swap _ _), extendLast_extendPrefix, extendPrefix_swap]
        rfl
      exact hswap
    · obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 2 * (m + 1) := ⟨k - 2, by omega⟩
      have hexp : (3 + 2 * (m + 1)) / 2 - 1 = m + 1 := by omega
      rw [hexp]
      have hp0 : ([(1 : Fin 3), 2] ++ [(0 : Fin 3)]).Perm (List.finRange 3) := by decide
      obtain ⟨Ak, Bk, _, _, hpk, hiter⟩ := exists_preimage_of_step step_shift_inc
        [(1 : Fin 3), 2] [(0 : Fin 3)] (by decide) (by decide) hp0 (m + 1)
      refine ⟨Equiv.Perm.ofWord (Ak ++ Bk) hpk, ?_⟩
      exact hiter
    · obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 2 * (m + 1) := ⟨k - 2, by omega⟩
      have hexp : (3 + 2 * (m + 1)) / 2 - 1 = m + 1 := by omega
      rw [hexp]
      have hp0 : ([(2 : Fin 3)] ++ [(0 : Fin 3), 1]).Perm (List.finRange 3) := by decide
      obtain ⟨Ak, Bk, _, _, hpk, hiter⟩ := exists_preimage_of_step step_split_inc
        [(2 : Fin 3)] [(0 : Fin 3), 1] (by decide) (by decide) hp0 (m + 1)
      refine ⟨Equiv.Perm.ofWord (Ak ++ Bk) hpk, ?_⟩
      exact hiter

end MachineNearMaxImage

/-! ### 4. Future directions conjectures and small-`n` witnesses -/

section FutureDirections

/-- Conjecture 6.1 (`arXiv:2411.11914v2`): for every `n ≥ 1`, the number of permutations in `S_n`
sorted in a single pass by the `1\dot{2}` machine is the central binomial coefficient
`Nat.choose (2 * n - 2) (n - 1)`. -/
def OneDotTwoMachineSortableConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ oneDotTwoMachine ω = 1)).card =
      (2 * n - 2).choose (n - 1)

theorem oneDotTwoMachineSortableConjecture_def :
    OneDotTwoMachineSortableConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ oneDotTwoMachine ω = 1)).card =
          (2 * n - 2).choose (n - 1) :=
  Iff.rfl

/-- Verification of the `1\dot{2}`-machine sortability enumeration conjecture for `n = 1`. -/
theorem oneDotTwoMachine_sortable_card_one :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin 1) ↦ oneDotTwoMachine ω = 1)).card =
      (2 * 1 - 2).choose (1 - 1) := by
  have hall : ∀ ω : Equiv.Perm (Fin 1), oneDotTwoMachine ω = 1 := fun _ ↦ Subsingleton.elim _ _
  simp [hall]

/-- Verification of the `1\dot{2}`-machine sortability enumeration conjecture for `n = 2`. -/
theorem oneDotTwoMachine_sortable_card_two :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin 2) ↦ oneDotTwoMachine ω = 1)).card =
      (2 * 2 - 2).choose (2 - 1) := by
  have hall : ∀ ω : Equiv.Perm (Fin 2), oneDotTwoMachine ω = 1 := fun ω ↦ by
    simpa using iterate_oneDotTwoMachine_div_two ω
  simp only [hall, Finset.filter_true, Finset.card_univ]
  decide

/-- Verification of the `1\dot{2}`-machine sortability enumeration conjecture for `n = 3`. -/
theorem oneDotTwoMachine_sortable_card_three :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin 3) ↦ oneDotTwoMachine ω = 1)).card =
      (2 * 3 - 2).choose (3 - 1) := by
  have hall : ∀ ω : Equiv.Perm (Fin 3), oneDotTwoMachine ω = 1 := fun ω ↦ by
    simpa using iterate_oneDotTwoMachine_div_two ω
  simp only [hall, Finset.filter_true, Finset.card_univ]
  decide

/-- Conjecture 6.2 (`arXiv:2411.11914v2`): for every `n ≥ 1`, every permutation in `S_n` is
eventually mapped to a fixed point of the `2\dot{1}` machine (equivalently, the `2\dot{1}`
machine has no cycles of length `≥ 2`). -/
def TwoDotOneMachineEventuallyFixedConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ω : Equiv.Perm (Fin n),
    ∃ t : ℕ, twoDotOneMachine (twoDotOneMachine^[t] ω) = twoDotOneMachine^[t] ω

theorem twoDotOneMachineEventuallyFixedConjecture_def :
    TwoDotOneMachineEventuallyFixedConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∀ ω : Equiv.Perm (Fin n),
        ∃ t : ℕ, twoDotOneMachine (twoDotOneMachine^[t] ω) = twoDotOneMachine^[t] ω :=
  Iff.rfl

/-- Verification of eventual convergence to a fixed point of the `2\dot{1}` machine for `n = 1`. -/
theorem twoDotOneMachine_eventuallyFixed_one (ω : Equiv.Perm (Fin 1)) :
    ∃ t : ℕ, twoDotOneMachine (twoDotOneMachine^[t] ω) = twoDotOneMachine^[t] ω :=
  ⟨0, Subsingleton.elim _ _⟩

/-- Verification of eventual convergence to a fixed point of the `2\dot{1}` machine for `n = 2`. -/
theorem twoDotOneMachine_eventuallyFixed_two (ω : Equiv.Perm (Fin 2)) :
    ∃ t : ℕ, twoDotOneMachine (twoDotOneMachine^[t] ω) = twoDotOneMachine^[t] ω := by
  have hconst : ∀ τ : Equiv.Perm (Fin 2), twoDotOneMachine τ = 1 := fun τ ↦ by
    have hlast : twoDotOneStackSort τ (Fin.last 1) = 0 := twoDotOneStackSort_apply_last τ
    have hsw : twoDotOneStackSort τ = Equiv.swap 0 1 := by
      rcases perm_fin2_cases (twoDotOneStackSort τ) with h | h
      · exfalso; rw [h] at hlast; exact absurd hlast (by decide)
      · exact h
    apply Equiv.Perm.toWord_injective
    rw [toWord_twoDotOneMachine, hsw, Equiv.Perm.toWord_def, Equiv.Perm.toWord_def]
    decide
  exact ⟨1, by simp [hconst]⟩

private theorem twoDotOneMachine_fin3_id :
    twoDotOneMachine (1 : Equiv.Perm (Fin 3)) = 1 := by
  apply Equiv.Perm.toWord_injective
  rw [toWord_twoDotOneMachine, toWord_twoDotOneStackSort]
  have hw : (1 : Equiv.Perm (Fin 3)).toWord = [(0 : Fin 3), 1, 2] := by
    rw [Equiv.Perm.toWord_def]; decide
  have hvr : valleyRuns [(0 : Fin 3), 1, 2] = [[(0 : Fin 3), 1, 2]] :=
    valleyRuns_single (by decide)
  rw [hw, hvr]
  decide

private theorem twoDotOneMachine_fin3_swap01 :
    twoDotOneMachine (Equiv.swap (0 : Fin 3) 1) = Equiv.swap 0 1 := by
  apply Equiv.Perm.toWord_injective
  rw [toWord_twoDotOneMachine, toWord_twoDotOneStackSort]
  have hw : (Equiv.swap (0 : Fin 3) 1).toWord = [(1 : Fin 3), 0, 2] := by
    rw [Equiv.Perm.toWord_def]; decide
  have hvr : valleyRuns [(1 : Fin 3), 0, 2] = [[(1 : Fin 3)], [(0 : Fin 3), 2]] := by
    have h := valleyRuns_append_of_gt [(1 : Fin 3)] [(2 : Fin 3)] (y := (0 : Fin 3)) (by decide)
    simpa [valleyRuns_single (by decide : ∀ y ∈ ([] : List (Fin 3)), (1 : Fin 3) ≤ y),
      valleyRuns_single (by decide : ∀ y ∈ [(2 : Fin 3)], (0 : Fin 3) ≤ y)] using h
  rw [hw, hvr]
  decide

/-- Verification of eventual convergence to a fixed point of the `2\dot{1}` machine for `n = 3`. -/
theorem twoDotOneMachine_eventuallyFixed_three (ω : Equiv.Perm (Fin 3)) :
    ∃ t : ℕ, twoDotOneMachine (twoDotOneMachine^[t] ω) = twoDotOneMachine^[t] ω := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_one]
  have hlast : twoDotOneStackSort ω (Fin.last 2) = 0 := twoDotOneStackSort_apply_last ω
  have hcases :
      twoDotOneStackSort ω = Equiv.Perm.ofWord [(1 : Fin 3), 2, 0] (by decide) ∨
      twoDotOneStackSort ω = Equiv.swap 0 2 := by
    rcases perm_fin3_cases (twoDotOneStackSort ω) with h | h | h | h | h | h
    · exfalso; rw [h] at hlast; exact absurd hlast (by decide)
    · exfalso; rw [h] at hlast; exact absurd hlast (by decide)
    · exfalso; rw [h] at hlast; exact absurd hlast (by decide)
    · exact Or.inl h
    · exfalso; rw [h] at hlast; exact absurd hlast (by decide)
    · exact Or.inr h
  rcases hcases with h | h
  · have himg : twoDotOneMachine ω = Equiv.swap 0 1 := by
      apply Equiv.Perm.toWord_injective
      rw [toWord_twoDotOneMachine, h, Equiv.Perm.toWord_ofWord, Equiv.Perm.toWord_def]
      decide
    rw [himg, twoDotOneMachine_fin3_swap01]
  · have himg : twoDotOneMachine ω = 1 := by
      apply Equiv.Perm.toWord_injective
      rw [toWord_twoDotOneMachine, h, Equiv.Perm.toWord_def, Equiv.Perm.toWord_def]
      decide
    rw [himg, twoDotOneMachine_fin3_id]

end FutureDirections

end Papers.arxiv_2411_11914
