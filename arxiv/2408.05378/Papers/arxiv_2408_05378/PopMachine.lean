module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v1),
   https://arxiv.org/abs/2408.05378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sublists
public import Papers.arxiv_2408_05378.Defs

/-!
# Pop-Indexed Execution Machine Invariants (`arXiv:2408.05378v1`, Sections 2–3)

Establishes the structural execution invariants of `stateAfterPops`, `croAux`, `runState`, and
`stackCombination` underlying the proofs of Lemmas 3.1–3.4 and Theorems 3.7–3.10 in
`arXiv:2408.05378v1`: pop-count additivity, reachability via `consecutiveStackSortAux`, output
prefix extraction (`outRev_stateAfterPops_eq_take`), the combination sublist invariant
(`sublist_stackCombination_stateAfterPops`), zero-`CRO` flush reversal
(`runState_of_croAux_eq_zero`), single-`CRO`-pop decomposition (`exists_one_croPop_step`), and the
stack barrier invariant (`not_mem_below_next_pop`).

## Main declarations

- `stateAfterPops_add`, `exists_aux_eq_stateAfterPops`, `runState_stateAfterPops`.
- `length_stateAfterPops`, `isPrefix_outRev_runState`, `outRev_stateAfterPops_eq_take`.
- `sublist_stackCombination_stateAfterPops`, `runState_of_croAux_eq_zero`, `croAux_stateAfterPops`.
- `exists_one_croPop_step`, `not_mem_below_next_pop`.

## Source correspondence

Supports the execution-trace arguments in `proofs.tex` of `arXiv:2408.05378v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05378

section PopMachine

variable {α : Type*} [LinearOrder α]

/-- Step transitions of `runState` on empty input. -/
theorem runState_nil (σ : PatternPerm) (stack outRev : List α) :
    runState σ [] stack outRev = outRev.reverse ++ stack := by
  induction stack generalizing outRev with
  | nil => simp [runState_def]
  | cons a s ih =>
    rw [runState_def]
    rw [show 2 * ([] : List α).length + (a :: s).length = s.length + 1 by simp]
    rw [List.consecutiveStackSortAux_succ, List.consecutiveStackSortStep_nil_cons]
    have h := ih (a :: outRev)
    simp only [runState_def, List.length_nil, Nat.mul_zero, Nat.zero_add] at h
    rw [h]
    simp

/-- Step transition of `runState` pushing onto an empty stack. -/
theorem runState_cons_nil (σ : PatternPerm) (x : α) (xs outRev : List α) :
    runState σ (x :: xs) [] outRev = runState σ xs [x] outRev := by
  simp only [runState_def]
  have hlen : 2 * (x :: xs).length + ([] : List α).length =
      (2 * xs.length + [x].length) + 1 := by simp; omega
  rw [hlen, List.consecutiveStackSortAux_succ, List.consecutiveStackSortStep_cons_nil]

/-- Step transition of `runState` on a `CRO` pop. -/
theorem runState_cons_cons_pos (σ : PatternPerm) {x a : α} {xs s outRev : List α}
    (h : List.HasConsecutiveTop σ x (a :: s)) :
    runState σ (x :: xs) (a :: s) outRev = runState σ (x :: xs) s (a :: outRev) := by
  have hset : List.HasConsecutiveTopSet {σ} x (a :: s) :=
    (List.hasConsecutiveTopSet_singleton_iff σ x (a :: s)).mpr h
  simp only [runState_def]
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * (x :: xs).length + s.length) + 1 := by simp; omega
  rw [hlen, List.consecutiveStackSortAux_succ, List.consecutiveStackSortStep_cons_cons_pos _ hset]

/-- Step transition of `runState` on a non-popping push. -/
theorem runState_cons_cons_neg (σ : PatternPerm) {x a : α} {xs s outRev : List α}
    (h : ¬ List.HasConsecutiveTop σ x (a :: s)) :
    runState σ (x :: xs) (a :: s) outRev = runState σ xs (x :: a :: s) outRev := by
  have hset : ¬ List.HasConsecutiveTopSet {σ} x (a :: s) := by
    rwa [List.hasConsecutiveTopSet_singleton_iff]
  simp only [runState_def]
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * xs.length + (x :: a :: s).length) + 1 := by simp; omega
  rw [hlen, List.consecutiveStackSortAux_succ, List.consecutiveStackSortStep_cons_cons_neg _ hset]

private lemma stateAfterPops_add_aux (σ : PatternPerm) :
    ∀ (f a b : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      stateAfterPops σ (a + b) inp stack outRev =
        let st := stateAfterPops σ a inp stack outRev
        stateAfterPops σ b st.1 st.2.1 st.2.2
  | _, 0, b, inp, stack, outRev, _ => by simp
  | 0, a + 1, b, inp, stack, outRev, hf => by
    have hinp : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hst : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hinp; subst hst; simp
  | f + 1, a + 1, b, [], [], outRev, _ => by simp
  | f + 1, a + 1, b, [], y :: s, outRev, hf => by
    rw [Nat.succ_add, stateAfterPops_succ_nil_cons, stateAfterPops_succ_nil_cons]
    exact stateAfterPops_add_aux σ f a b [] s (y :: outRev) (by simp at hf ⊢; omega)
  | f + 1, a + 1, b, x :: xs, [], outRev, hf => by
    have hrew : a + 1 + b = (a + b) + 1 := by omega
    rw [hrew, stateAfterPops_succ_cons_nil, stateAfterPops_succ_cons_nil, ← hrew]
    exact stateAfterPops_add_aux σ f (a + 1) b xs [x] outRev (by simp at hf ⊢; omega)
  | f + 1, a + 1, b, x :: xs, y :: s, outRev, hf => by
    by_cases h : List.HasConsecutiveTop σ x (y :: s)
    · rw [Nat.succ_add, stateAfterPops_succ_cons_cons_pos σ _ h,
        stateAfterPops_succ_cons_cons_pos σ _ h]
      exact stateAfterPops_add_aux σ f a b (x :: xs) s (y :: outRev) (by simp at hf ⊢; omega)
    · have hrew : a + 1 + b = (a + b) + 1 := by omega
      rw [hrew, stateAfterPops_succ_cons_cons_neg σ _ h,
        stateAfterPops_succ_cons_cons_neg σ _ h, ← hrew]
      exact stateAfterPops_add_aux σ f (a + 1) b xs (x :: y :: s) outRev (by simp at hf ⊢; omega)

/-- Composition of `stateAfterPops`: advancing `a + b` pops equals advancing `a` pops and then
advancing `b` pops from the resulting state. -/
theorem stateAfterPops_add (σ : PatternPerm) (a b : ℕ) (inp stack outRev : List α) :
    stateAfterPops σ (a + b) inp stack outRev =
      let st := stateAfterPops σ a inp stack outRev
      stateAfterPops σ b st.1 st.2.1 st.2.2 :=
  stateAfterPops_add_aux σ (2 * inp.length + stack.length) a b inp stack outRev le_rfl

private lemma exists_aux_eq_stateAfterPops_aux (σ : PatternPerm) :
    ∀ (f k : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      ∃ t : ℕ,
        List.consecutiveStackSortAux {σ} t (inp, stack, outRev) =
          stateAfterPops σ k inp stack outRev
  | _, 0, inp, stack, outRev, _ => ⟨0, by simp⟩
  | 0, k + 1, inp, stack, outRev, hf => by
    have hinp : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hst : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hinp; subst hst; exact ⟨0, by simp⟩
  | f + 1, k + 1, [], [], outRev, _ => ⟨0, by simp⟩
  | f + 1, k + 1, [], a :: s, outRev, hf => by
    obtain ⟨t, ht⟩ := exists_aux_eq_stateAfterPops_aux σ f k [] s (a :: outRev)
      (by simp at hf ⊢; omega)
    exact ⟨t + 1, by rw [List.consecutiveStackSortAux_succ,
      List.consecutiveStackSortStep_nil_cons, stateAfterPops_succ_nil_cons, ht]⟩
  | f + 1, k + 1, x :: xs, [], outRev, hf => by
    obtain ⟨t, ht⟩ := exists_aux_eq_stateAfterPops_aux σ f (k + 1) xs [x] outRev
      (by simp at hf ⊢; omega)
    exact ⟨t + 1, by rw [List.consecutiveStackSortAux_succ,
      List.consecutiveStackSortStep_cons_nil, stateAfterPops_succ_cons_nil, ht]⟩
  | f + 1, k + 1, x :: xs, a :: s, outRev, hf => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · obtain ⟨t, ht⟩ := exists_aux_eq_stateAfterPops_aux σ f k (x :: xs) s (a :: outRev)
        (by simp at hf ⊢; omega)
      have hset : List.HasConsecutiveTopSet {σ} x (a :: s) :=
        (List.hasConsecutiveTopSet_singleton_iff σ x (a :: s)).mpr h
      exact ⟨t + 1, by rw [List.consecutiveStackSortAux_succ,
        List.consecutiveStackSortStep_cons_cons_pos _ hset,
        stateAfterPops_succ_cons_cons_pos σ k h, ht]⟩
    · obtain ⟨t, ht⟩ := exists_aux_eq_stateAfterPops_aux σ f (k + 1) xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega)
      have hset : ¬ List.HasConsecutiveTopSet {σ} x (a :: s) := by
        rwa [List.hasConsecutiveTopSet_singleton_iff]
      exact ⟨t + 1, by rw [List.consecutiveStackSortAux_succ,
        List.consecutiveStackSortStep_cons_cons_neg _ hset,
        stateAfterPops_succ_cons_cons_neg σ k h, ht]⟩

/-- `stateAfterPops` is reachable by `List.consecutiveStackSortAux`: there exists a step count `t`
taking `(inp, stack, outRev)` to `stateAfterPops σ k inp stack outRev`. -/
theorem exists_aux_eq_stateAfterPops (σ : PatternPerm) (k : ℕ) (inp stack outRev : List α) :
    ∃ t : ℕ,
      List.consecutiveStackSortAux {σ} t (inp, stack, outRev) =
        stateAfterPops σ k inp stack outRev :=
  exists_aux_eq_stateAfterPops_aux σ (2 * inp.length + stack.length) k inp stack outRev le_rfl

private lemma runState_stateAfterPops_aux (σ : PatternPerm) :
    ∀ (f k : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      let st := stateAfterPops σ k inp stack outRev
      runState σ st.1 st.2.1 st.2.2 = runState σ inp stack outRev
  | _, 0, inp, stack, outRev, _ => by simp
  | 0, k + 1, inp, stack, outRev, hf => by
    have hinp : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hst : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hinp; subst hst; simp
  | f + 1, k + 1, [], [], outRev, _ => by simp
  | f + 1, k + 1, [], a :: s, outRev, hf => by
    dsimp only
    rw [stateAfterPops_succ_nil_cons, runState_nil]
    have ih := runState_stateAfterPops_aux σ f k [] s (a :: outRev) (by simp at hf ⊢; omega)
    dsimp only at ih
    rw [ih, runState_nil]
    simp
  | f + 1, k + 1, x :: xs, [], outRev, hf => by
    dsimp only
    rw [stateAfterPops_succ_cons_nil, runState_cons_nil]
    exact runState_stateAfterPops_aux σ f (k + 1) xs [x] outRev (by simp at hf ⊢; omega)
  | f + 1, k + 1, x :: xs, a :: s, outRev, hf => by
    dsimp only
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [stateAfterPops_succ_cons_cons_pos σ k h, runState_cons_cons_pos σ h]
      exact runState_stateAfterPops_aux σ f k (x :: xs) s (a :: outRev) (by simp at hf ⊢; omega)
    · rw [stateAfterPops_succ_cons_cons_neg σ k h, runState_cons_cons_neg σ h]
      exact runState_stateAfterPops_aux σ f (k + 1) xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega)

/-- Advancing to `stateAfterPops σ k` leaves the final output `runState` unchanged. -/
theorem runState_stateAfterPops (σ : PatternPerm) (k : ℕ) (inp stack outRev : List α) :
    let st := stateAfterPops σ k inp stack outRev
    runState σ st.1 st.2.1 st.2.2 = runState σ inp stack outRev :=
  runState_stateAfterPops_aux σ (2 * inp.length + stack.length) k inp stack outRev le_rfl

private lemma length_stateAfterPops_aux (σ : PatternPerm) :
    ∀ (f k : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      k ≤ inp.length + stack.length →
      let st := stateAfterPops σ k inp stack outRev
      st.2.2.length = outRev.length + k ∧
        st.1.length + st.2.1.length + k = inp.length + stack.length
  | _, 0, inp, stack, outRev, _, _ => by simp
  | 0, k + 1, inp, stack, outRev, hf, hk => by omega
  | f + 1, k + 1, [], [], outRev, _, hk => by simp at hk
  | f + 1, k + 1, [], a :: s, outRev, hf, hk => by
    dsimp only
    rw [stateAfterPops_succ_nil_cons]
    have ih := length_stateAfterPops_aux σ f k [] s (a :: outRev)
      (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
    dsimp only at ih
    simp only [List.length_cons, List.length_nil] at ih ⊢
    omega
  | f + 1, k + 1, x :: xs, [], outRev, hf, hk => by
    dsimp only
    rw [stateAfterPops_succ_cons_nil]
    have ih := length_stateAfterPops_aux σ f (k + 1) xs [x] outRev
      (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
    dsimp only at ih
    simp only [List.length_cons, List.length_nil] at ih ⊢
    omega
  | f + 1, k + 1, x :: xs, a :: s, outRev, hf, hk => by
    dsimp only
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [stateAfterPops_succ_cons_cons_pos σ k h]
      have ih := length_stateAfterPops_aux σ f k (x :: xs) s (a :: outRev)
        (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
      dsimp only at ih
      simp only [List.length_cons] at ih ⊢
      omega
    · rw [stateAfterPops_succ_cons_cons_neg σ k h]
      have ih := length_stateAfterPops_aux σ f (k + 1) xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
      dsimp only at ih
      simp only [List.length_cons] at ih ⊢
      omega

/-- Length invariants of `stateAfterPops`: for `k ≤ inp.length + stack.length`, `k` pops move `k`
elements from `inp` and `stack` into `outRev`. -/
theorem length_stateAfterPops (σ : PatternPerm) {k : ℕ} {inp stack outRev : List α}
    (hk : k ≤ inp.length + stack.length) :
    let st := stateAfterPops σ k inp stack outRev
    st.2.2.length = outRev.length + k ∧
      st.1.length + st.2.1.length + k = inp.length + stack.length :=
  length_stateAfterPops_aux σ (2 * inp.length + stack.length) k inp stack outRev le_rfl hk

private lemma isPrefix_outRev_runState_aux (σ : PatternPerm) :
    ∀ (f : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      outRev.reverse <+: runState σ inp stack outRev
  | _, [], stack, outRev, _ => by rw [runState_nil]; exact ⟨stack, rfl⟩
  | 0, x :: _, _, _, hf => by simp at hf
  | f + 1, x :: xs, [], outRev, hf => by
    rw [runState_cons_nil]
    exact isPrefix_outRev_runState_aux σ f xs [x] outRev (by simp at hf ⊢; omega)
  | f + 1, x :: xs, a :: s, outRev, hf => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [runState_cons_cons_pos σ h]
      have hp := isPrefix_outRev_runState_aux σ f (x :: xs) s (a :: outRev)
        (by simp at hf ⊢; omega)
      simp only [List.reverse_cons] at hp
      exact (List.prefix_append outRev.reverse [a]).trans hp
    · rw [runState_cons_cons_neg σ h]
      exact isPrefix_outRev_runState_aux σ f xs (x :: a :: s) outRev (by simp at hf ⊢; omega)

/-- `outRev.reverse` is always a prefix of `runState σ inp stack outRev`. -/
theorem isPrefix_outRev_runState (σ : PatternPerm) (inp stack outRev : List α) :
    outRev.reverse <+: runState σ inp stack outRev :=
  isPrefix_outRev_runState_aux σ (2 * inp.length + stack.length) inp stack outRev le_rfl

/-- After `k ≤ l.length` pops from `(l, [], [])`, the accumulated output `(stateAfterPops ...).2.2`
reversed equals `(l.consecutiveStackSort {σ}).take k`. -/
theorem outRev_stateAfterPops_eq_take (σ : PatternPerm) {k : ℕ} {l : List α}
    (hk : k ≤ l.length) :
    (stateAfterPops σ k l [] []).2.2.reverse = (l.consecutiveStackSort {σ}).take k := by
  set st := stateAfterPops σ k l [] []
  have hrun : runState σ st.1 st.2.1 st.2.2 = l.consecutiveStackSort {σ} := by
    rw [runState_stateAfterPops, runState_init]
  have hpref : st.2.2.reverse <+: l.consecutiveStackSort {σ} := by
    rw [← hrun]; exact isPrefix_outRev_runState σ st.1 st.2.1 st.2.2
  have hlen : st.2.2.reverse.length = k := by
    rw [List.length_reverse, (length_stateAfterPops σ (outRev := []) (by simpa using hk)).1]
    simp
  obtain ⟨rest, hrest⟩ := hpref
  rw [← hrest, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private lemma sublist_stackCombination_stateAfterPops_aux (σ : PatternPerm) :
    ∀ (f k : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      let st := stateAfterPops σ k inp stack outRev
      (stackCombination st.2.1 st.1).Sublist (stackCombination stack inp)
  | _, 0, inp, stack, outRev, _ => by simp
  | 0, k + 1, inp, stack, outRev, hf => by
    have hinp : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hst : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hinp; subst hst; simp
  | f + 1, k + 1, [], [], outRev, _ => by simp
  | f + 1, k + 1, [], a :: s, outRev, hf => by
    dsimp only
    rw [stateAfterPops_succ_nil_cons]
    have ih := sublist_stackCombination_stateAfterPops_aux σ f k [] s (a :: outRev)
      (by simp at hf ⊢; omega)
    dsimp only at ih
    refine ih.trans ?_
    simp only [stackCombination_def, List.reverse_cons, List.append_nil]
    exact List.sublist_append_left s.reverse [a]
  | f + 1, k + 1, x :: xs, [], outRev, hf => by
    dsimp only
    rw [stateAfterPops_succ_cons_nil]
    have ih := sublist_stackCombination_stateAfterPops_aux σ f (k + 1) xs [x] outRev
      (by simp at hf ⊢; omega)
    simpa [stackCombination_def] using ih
  | f + 1, k + 1, x :: xs, a :: s, outRev, hf => by
    dsimp only
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [stateAfterPops_succ_cons_cons_pos σ k h]
      have ih := sublist_stackCombination_stateAfterPops_aux σ f k (x :: xs) s (a :: outRev)
        (by simp at hf ⊢; omega)
      dsimp only at ih
      refine ih.trans ?_
      simp only [stackCombination_def, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self a (x :: xs))
    · rw [stateAfterPops_succ_cons_cons_neg σ k h]
      have ih := sublist_stackCombination_stateAfterPops_aux σ f (k + 1) xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega)
      simpa [stackCombination_def, List.append_assoc] using ih

/-- Combination Sublist Invariant: advancing `k` pops produces a `stackCombination` that is a
`List.Sublist` of the initial `stackCombination`. -/
theorem sublist_stackCombination_stateAfterPops (σ : PatternPerm) (k : ℕ)
    (inp stack outRev : List α) :
    let st := stateAfterPops σ k inp stack outRev
    (stackCombination st.2.1 st.1).Sublist (stackCombination stack inp) :=
  sublist_stackCombination_stateAfterPops_aux σ (2 * inp.length + stack.length) k inp stack outRev
    le_rfl

private lemma runState_of_croAux_eq_zero_aux (σ : PatternPerm) :
    ∀ (f : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      croAux σ inp stack = 0 →
      runState σ inp stack outRev = outRev.reverse ++ (stackCombination stack inp).reverse
  | _, [], stack, outRev, _, _ => by rw [runState_nil]; simp [stackCombination_def]
  | 0, x :: _, _, _, hf, _ => by simp at hf
  | f + 1, x :: xs, [], outRev, hf, h0 => by
    rw [croAux_cons_nil] at h0
    rw [runState_cons_nil,
      runState_of_croAux_eq_zero_aux σ f xs [x] outRev (by simp at hf ⊢; omega) h0]
    simp [stackCombination_def]
  | f + 1, x :: xs, a :: s, outRev, hf, h0 => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [croAux_cons_cons_pos σ h] at h0; omega
    · rw [croAux_cons_cons_neg σ h] at h0
      rw [runState_cons_cons_neg σ h,
        runState_of_croAux_eq_zero_aux σ f xs (x :: a :: s) outRev (by simp at hf ⊢; omega) h0]
      simp [stackCombination_def, List.append_assoc]

/-- When `croAux σ inp stack = 0`, no further `CRO` pops occur, so `runState` simply appends the
reverse of `stackCombination stack inp` to `outRev.reverse`. -/
theorem runState_of_croAux_eq_zero (σ : PatternPerm) {inp stack : List α} (outRev : List α)
    (h0 : croAux σ inp stack = 0) :
    runState σ inp stack outRev = outRev.reverse ++ (stackCombination stack inp).reverse :=
  runState_of_croAux_eq_zero_aux σ (2 * inp.length + stack.length) inp stack outRev le_rfl h0

private lemma croAux_stateAfterPops_aux (σ : PatternPerm) :
    ∀ (f k : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      k ≤ croAux σ inp stack →
      let st := stateAfterPops σ k inp stack outRev
      croAux σ st.1 st.2.1 + k = croAux σ inp stack ∧
        k ≤ inp.length + stack.length
  | _, 0, inp, stack, outRev, _, _ => by simp
  | 0, k + 1, inp, stack, outRev, hf, hk => by
    have hinp : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hinp; simp at hk
  | f + 1, k + 1, [], stack, outRev, _, hk => by simp at hk
  | f + 1, k + 1, x :: xs, [], outRev, hf, hk => by
    rw [croAux_cons_nil] at hk
    dsimp only
    rw [stateAfterPops_succ_cons_nil, croAux_cons_nil]
    have ih := croAux_stateAfterPops_aux σ f (k + 1) xs [x] outRev (by simp at hf ⊢; omega) hk
    dsimp only at ih
    exact ⟨ih.1, by simp only [List.length_cons, List.length_nil] at ih ⊢; omega⟩
  | f + 1, k + 1, x :: xs, a :: s, outRev, hf, hk => by
    dsimp only
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · rw [croAux_cons_cons_pos σ h] at hk ⊢
      rw [stateAfterPops_succ_cons_cons_pos σ k h]
      have ih := croAux_stateAfterPops_aux σ f k (x :: xs) s (a :: outRev)
        (by simp at hf ⊢; omega) (by omega)
      dsimp only at ih
      exact ⟨by omega, by simp only [List.length_cons] at ih ⊢; omega⟩
    · rw [croAux_cons_cons_neg σ h] at hk ⊢
      rw [stateAfterPops_succ_cons_cons_neg σ k h]
      have ih := croAux_stateAfterPops_aux σ f (k + 1) xs (x :: a :: s) outRev
        (by simp at hf ⊢; omega) hk
      dsimp only at ih
      exact ⟨ih.1, by simp only [List.length_cons] at ih ⊢; omega⟩

/-- For `k ≤ croAux σ inp stack`, the first `k` pops are all `CRO` pops and reduce `croAux` by `k`
(with `croAux ≤ inp.length + stack.length` automatically). -/
theorem croAux_stateAfterPops (σ : PatternPerm) {k : ℕ} {inp stack : List α} (outRev : List α)
    (hk : k ≤ croAux σ inp stack) :
    let st := stateAfterPops σ k inp stack outRev
    croAux σ st.1 st.2.1 + k = croAux σ inp stack ∧
      k ≤ inp.length + stack.length :=
  croAux_stateAfterPops_aux σ (2 * inp.length + stack.length) k inp stack outRev le_rfl hk

private lemma exists_one_croPop_step_aux {σ : PatternPerm} (hsz : 3 ≤ σ.size) :
    ∀ (f : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      0 < croAux σ inp stack →
      ∃ (pushed : List α) (x y z : α) (xs s' : List α),
        inp = pushed ++ x :: xs ∧
          pushed.reverse ++ stack = y :: z :: s' ∧
          List.HasConsecutiveTop σ x (y :: z :: s') ∧
          stateAfterPops σ 1 inp stack outRev = (x :: xs, z :: s', y :: outRev)
  | _, [], stack, outRev, _, hpos => by simp at hpos
  | 0, x₀ :: _, _, _, hf, _ => by simp at hf
  | f + 1, x₀ :: xs₀, [], outRev, hf, hpos => by
    rw [croAux_cons_nil] at hpos
    obtain ⟨pushed, x, y, z, xs, s', hinp, hst, htop, hres⟩ :=
      exists_one_croPop_step_aux hsz f xs₀ [x₀] outRev (by simp at hf ⊢; omega) hpos
    refine ⟨x₀ :: pushed, x, y, z, xs, s', by simp [hinp], ?_, htop, ?_⟩
    · simpa [List.append_assoc] using hst
    · rw [stateAfterPops_succ_cons_nil, hres]
  | f + 1, x₀ :: xs₀, a :: s, outRev, hf, hpos => by
    by_cases h : List.HasConsecutiveTop σ x₀ (a :: s)
    · rcases h with ⟨h2, hlen, hiso⟩
      cases s with
      | nil => simp at hlen; omega
      | cons b s' =>
        refine ⟨[], x₀, a, b, xs₀, s', rfl, rfl, ⟨h2, hlen, hiso⟩, ?_⟩
        rw [stateAfterPops_succ_cons_cons_pos σ 0 ⟨h2, hlen, hiso⟩, stateAfterPops_zero]
    · rw [croAux_cons_cons_neg σ h] at hpos
      obtain ⟨pushed, x, y, z, xs, s', hinp, hst, htop, hres⟩ :=
        exists_one_croPop_step_aux hsz f xs₀ (x₀ :: a :: s) outRev (by simp at hf ⊢; omega) hpos
      refine ⟨x₀ :: pushed, x, y, z, xs, s', by simp [hinp], ?_, htop, ?_⟩
      · simpa [List.append_assoc] using hst
      · rw [stateAfterPops_succ_cons_cons_neg σ 0 h, hres]

/-- Characterization of a single `CRO` pop (`0 < croAux σ inp stack` with `3 ≤ σ.size`): starting
from `(inp, stack, outRev)`, elements from `inp` are pushed onto `stack` without popping until
some input head `x` triggers `HasConsecutiveTop σ x (y :: z :: s')`, producing
`stateAfterPops σ 1 inp stack outRev = (x :: xs, z :: s', y :: outRev)`. -/
theorem exists_one_croPop_step {σ : PatternPerm} (hsz : 3 ≤ σ.size) {inp stack : List α}
    (outRev : List α) (hpos : 0 < croAux σ inp stack) :
    ∃ (pushed : List α) (x y z : α) (xs s' : List α),
      inp = pushed ++ x :: xs ∧
        pushed.reverse ++ stack = y :: z :: s' ∧
        List.HasConsecutiveTop σ x (y :: z :: s') ∧
        stateAfterPops σ 1 inp stack outRev = (x :: xs, z :: s', y :: outRev) :=
  exists_one_croPop_step_aux hsz (2 * inp.length + stack.length) inp stack outRev le_rfl hpos

private lemma not_mem_below_next_pop_aux (σ : PatternPerm) :
    ∀ (f : ℕ) (inp above below : List α) (top : α) (outRev : List α),
      2 * inp.length + above.length ≤ f →
      ((above ++ top :: below).reverse ++ inp).Nodup →
      ∀ u ∈ below,
        (stateAfterPops σ 1 inp (above ++ top :: below) outRev).2.2 ≠ u :: outRev
  | _, [], [], below, top, outRev, _, hnodup => by
    intro u hu
    simp only [List.nil_append, stateAfterPops_succ_nil_cons, stateAfterPops_zero, ne_eq,
      List.cons.injEq, and_true]
    intro htu; subst htu
    have hnd := (List.nodup_append.mp hnodup).1
    rw [List.nil_append, List.nodup_reverse] at hnd
    exact (List.nodup_cons.mp hnd).1 hu
  | _, [], b :: above, below, top, outRev, _, hnodup => by
    intro u hu
    simp only [List.cons_append, stateAfterPops_succ_nil_cons, stateAfterPops_zero, ne_eq,
      List.cons.injEq, and_true]
    intro hbu; subst hbu
    have hnd := (List.nodup_append.mp hnodup).1
    rw [List.nodup_reverse] at hnd
    exact (List.nodup_cons.mp hnd).1
      (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem top hu)))
  | 0, x :: _, _, _, _, _, hf, _ => by simp at hf
  | f + 1, x :: xs, [], below, top, outRev, hf, hnodup => by
    by_cases h : List.HasConsecutiveTop σ x (top :: below)
    · intro u hu
      simp only [List.nil_append, stateAfterPops_succ_cons_cons_pos σ 0 h, stateAfterPops_zero,
        ne_eq, List.cons.injEq, and_true]
      intro htu; subst htu
      have hnd := (List.nodup_append.mp hnodup).1
      rw [List.nil_append, List.nodup_reverse] at hnd
      exact (List.nodup_cons.mp hnd).1 hu
    · intro u hu
      simp only [List.nil_append] at hnodup ⊢
      rw [stateAfterPops_succ_cons_cons_neg σ 0 h]
      have hsh : x :: top :: below = [x] ++ top :: below := rfl
      rw [hsh]
      refine not_mem_below_next_pop_aux σ f xs [x] below top outRev
        (by simp at hf ⊢; omega) ?_ u hu
      simpa [List.append_assoc] using hnodup
  | f + 1, x :: xs, b :: above', below, top, outRev, hf, hnodup => by
    by_cases h : List.HasConsecutiveTop σ x (b :: (above' ++ top :: below))
    · intro u hu
      simp only [List.cons_append, stateAfterPops_succ_cons_cons_pos σ 0 h, stateAfterPops_zero,
        ne_eq, List.cons.injEq, and_true]
      intro hbu; subst hbu
      have hnd := (List.nodup_append.mp hnodup).1
      rw [List.nodup_reverse] at hnd
      exact (List.nodup_cons.mp hnd).1
        (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem top hu)))
    · intro u hu
      simp only [List.cons_append] at hnodup ⊢
      rw [stateAfterPops_succ_cons_cons_neg σ 0 h]
      have hsh : x :: b :: (above' ++ top :: below) = (x :: b :: above') ++ top :: below := rfl
      rw [hsh]
      refine not_mem_below_next_pop_aux σ f xs (x :: b :: above') below top outRev
        (by simp at hf ⊢; omega) ?_ u hu
      simpa [List.append_assoc] using hnodup

/-- Stack Barrier Lemma: starting from `(inp, above ++ top :: below, outRev)` on a duplicate-free
state, the very next pop cannot emit any element belonging to `below`. -/
theorem not_mem_below_next_pop (σ : PatternPerm) {inp above below : List α} (top : α)
    (outRev : List α) (hnodup : ((above ++ top :: below).reverse ++ inp).Nodup) :
    ∀ u ∈ below,
      (stateAfterPops σ 1 inp (above ++ top :: below) outRev).2.2 ≠ u :: outRev :=
  not_mem_below_next_pop_aux σ (2 * inp.length + above.length) inp above below top outRev
    le_rfl hnodup

end PopMachine

end Papers.arxiv_2408_05378
