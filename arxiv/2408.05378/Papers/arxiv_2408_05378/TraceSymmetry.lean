module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v2),
   https://arxiv.org/abs/2408.05378v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05378.PopMachine

/-!
# Execution Trace Lemmas, Complement Symmetry, and $213$/$231$ Order Preservation
(`arXiv:2408.05378v2`, Section 3)

Formalizes the structural lemmas and symmetry theorems of Section 3 (`proofs.tex`) of Jurgis
Kemeklis, *Fertility Numbers of Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps*
(`arXiv:2408.05378v2`):
- Lemma 3.1: `lemma1_nth_pop_list`, `lemma1_nth_pop`, `next_pop_outRev_eq`
- Lemma 3.2 and `S_3` bottom-of-stack / `CRO` bounds:
  `lemma5_first_eq_last`, `stack_bottom_stateAfterPops`, `head_stackCombination_stateAfterPops`,
  `croCount_le_pred`
- Lemma 3.3: `lemma2_drop_listCroCount`, `lemma2_drop_croCount`,
  `scMap_of_croCount_eq_zero`, `sublist_reverse_drop_croCount`
- Lemma 3.4: `croCount_permRev_eq_zero_iff`, `lemma3_cro_rev_eq_zero_iff`
- Theorem 3.5 and Corollary 3.6:
  `scMap_permComp`, `theorem1_scMap_permComp`, `fertility_permComp`, `cor1_fertility_permComp`
- Theorem 3.9 and its $\sigma = 231$ complement version (`proofs.tex:144`):
  `cro_permInd_lt_perm213`, `cro_permInd_lt_perm231`, `targetPerm213`, `targetPerm231`,
  `lemma4_targetPerm213_relative_order`, `lemma4_targetPerm231_relative_order`

## Main declarations

- `perm_stackCombination_drop`, `lemma1_nth_pop_list`, `lemma1_nth_pop`, `next_pop_outRev_eq`.
- `stack_bottom_stateAfterPops`, `head_stackCombination_stateAfterPops`, `croCount_le_pred`,
  `lemma5_first_eq_last`.
- `lemma2_drop_listCroCount`, `lemma2_drop_croCount`, `scMap_of_croCount_eq_zero`,
  `sublist_reverse_drop_croCount`, `croCount_permRev_eq_zero_iff`, `lemma3_cro_rev_eq_zero_iff`.
- `scMap_permComp`, `theorem1_scMap_permComp`, `fertility_permComp`, `cor1_fertility_permComp`.
- `permInd_lt_of_sublist_toWord`, `cro_permInd_lt_perm213`, `cro_permInd_lt_perm231`,
  `targetPerm213`, `targetPerm231`, `lemma4_targetPerm213_relative_order`,
  `lemma4_targetPerm231_relative_order`, `lemma4_proof_prefix_counterexample`,
  `lemma4_proof_prefix_counterexample_forall`.

## Source correspondence

Corresponds to `proofs.tex` in `arXiv:2408.05378v2`:
- `proofs.tex:25-30`: `lemma1_nth_pop_list`, `lemma1_nth_pop`.
- `proofs.tex:32-37`: `lemma5_first_eq_last`.
- `proofs.tex:39-45`: `lemma2_drop_listCroCount`, `lemma2_drop_croCount`.
- `proofs.tex:46-56`: `croCount_permRev_eq_zero_iff`,
  `lemma3_cro_rev_eq_zero_iff`.
- `proofs.tex:60-71`: `theorem1_scMap_permComp`,
  `cor1_fertility_permComp`.
- `proofs.tex:138-144`: `cro_permInd_lt_perm213`,
  `lemma4_targetPerm213_relative_order`, `lemma4_targetPerm231_relative_order`,
  `lemma4_proof_prefix_counterexample`, `lemma4_proof_prefix_counterexample_forall`.

## Formalization Notes

- **Theorem 3.9 (`proofs.tex:138-142`)**: The statement writes
  $\tau \in S_n$ alongside length-$(n+1)$ output $\pi$, and its proof asserts
  $\pi_1 = 1, \dots, \pi_k = k$ (and that after $i - 2$ pops, $i - 1$ and $i$ are the two
  smallest remaining entries). This fails whenever $k \ge n - 3$ (`n ≥ 6`), e.g. at `n = 6`,
  `τ = 7124635` (`k = 4`, `0`-indexed `π ⟨2, _⟩ = 3 ≠ 2`, `π ⟨3, _⟩ = 2 ≠ 3`). The true
  theorem `lemma4_targetPerm213_relative_order` is proved directly via `cro_permInd_lt_perm213`
  on `Equiv.Perm (Fin (n + 1))`. Counterexample witnesses: `lemma4_proof_prefix_counterexample`
  and `lemma4_proof_prefix_counterexample_forall`.
-/

public section

namespace Papers.arxiv_2408_05378

/-! ### 1. Multiset invariant and Lemma 3.1 -/

/-- At any pop index `k ≤ l.length`, the combination of stack and remaining input is a list
permutation of the remaining output suffix `(l.consecutiveStackSort {σ}).drop k`. -/
theorem perm_stackCombination_drop {α : Type*} [LinearOrder α] (σ : PatternPerm) {k : ℕ}
    {l : List α} (hk : k ≤ l.length) :
    let st := stateAfterPops σ k l [] []
    (stackCombination st.2.1 st.1).Perm ((l.consecutiveStackSort {σ}).drop k) := by
  set st := stateAfterPops σ k l [] []
  obtain ⟨t, ht⟩ := exists_aux_eq_stateAfterPops σ k l [] []
  have hp1 := List.perm_consecutiveStackSortAux {σ} t (l, [], [])
  dsimp only at hp1
  rw [ht] at hp1
  simp only [List.reverse_nil, List.nil_append, List.append_assoc] at hp1
  have hp2 : (st.2.2.reverse ++ (l.consecutiveStackSort {σ}).drop k).Perm l := by
    rw [outRev_stateAfterPops_eq_take σ hk, List.take_append_drop]
    exact List.perm_consecutiveStackSort {σ} l
  exact (List.perm_append_left_iff st.2.2.reverse).mp (hp1.trans hp2.symm)

/-- **Lemma 3.1** (list form, `proofs.tex:25-27`): the `(i + 1)`-th pop of
`l.consecutiveStackSort {σ}` emits `(l.consecutiveStackSort {σ})[i]`. -/
theorem lemma1_nth_pop_list {α : Type*} [LinearOrder α] (σ : PatternPerm) {l : List α} {i : ℕ}
    (hi : i < l.length) :
    (stateAfterPops σ (i + 1) l [] []).2.2 =
      (l.consecutiveStackSort {σ})[i]'(by simpa using hi) ::
        (stateAfterPops σ i l [] []).2.2 := by
  have h1 := outRev_stateAfterPops_eq_take σ (l := l) (Nat.succ_le_of_lt hi)
  have h0 := outRev_stateAfterPops_eq_take σ (l := l) (Nat.le_of_lt hi)
  have hlen : i < (l.consecutiveStackSort {σ}).length := by simpa using hi
  have htake : (l.consecutiveStackSort {σ}).take (i + 1) =
      (l.consecutiveStackSort {σ}).take i ++ [(l.consecutiveStackSort {σ})[i]'hlen] := by
    simp [List.take_add_one]
  have hrev := congrArg List.reverse h1
  rw [List.reverse_reverse, htake, List.reverse_append, List.reverse_singleton, ← h0,
    List.reverse_reverse] at hrev
  simpa using hrev

/-- **Lemma 3.1** (`proofs.tex:25-27`): if $\mathrm{SC}_\sigma(\tau) = \pi$,
then $\pi_i$ is popped during the $(i + 1)$-th (`0`-indexed `i`-th) pop of the stack. -/
theorem lemma1_nth_pop (σ : PatternPerm) {n : ℕ} {τ π : Equiv.Perm (Fin n)}
    (hπ : scMap σ τ = π) (i : Fin n) :
    (stateAfterPops σ (i.val + 1) τ.toWord [] []).2.2 =
      π i :: (stateAfterPops σ i.val τ.toWord [] []).2.2 := by
  have hi : i.val < τ.toWord.length := by simp
  have h := lemma1_nth_pop_list σ hi
  have hget : (τ.toWord.consecutiveStackSort {σ})[i.val]'(by simp) = π i := by
    simp only [← toWord_scMap, hπ]
    simp [Equiv.Perm.toWord_def]
  rwa [hget] at h

/-- Single-step reformulation of Lemma 3.1 via `stateAfterPops_add`: from the state after `i`
pops, advancing `1` pop prepends `scMap σ τ i` to `outRev`. -/
theorem next_pop_outRev_eq (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    let st := stateAfterPops σ i.val τ.toWord [] []
    (stateAfterPops σ 1 st.1 st.2.1 st.2.2).2.2 = scMap σ τ i :: st.2.2 := by
  have h := lemma1_nth_pop σ (π := scMap σ τ) rfl i
  rw [stateAfterPops_add σ i.val 1] at h
  exact h

/-! ### 2. Bottom-of-stack invariant, `CRO` bound, and Lemma 3.2 -/

private lemma stack_bottom_aux {α : Type*} [LinearOrder α] {σ : PatternPerm} (hsz : 3 ≤ σ.size)
    (x₀ : α) :
    ∀ (f k : ℕ) (xs sInit outRev : List α),
      2 * xs.length + sInit.length ≤ f →
      k ≤ xs.length + sInit.length →
      ∃ s' : List α, (stateAfterPops σ k xs (sInit ++ [x₀]) outRev).2.1 = s' ++ [x₀]
  | _, 0, xs, sInit, outRev, _, _ => ⟨sInit, by simp⟩
  | 0, k + 1, xs, sInit, outRev, hf, hk => by omega
  | f + 1, k + 1, [], [], outRev, _, hk => by simp at hk
  | f + 1, k + 1, [], a :: sInit, outRev, hf, hk => by
    rw [List.cons_append, stateAfterPops_succ_nil_cons]
    exact stack_bottom_aux hsz x₀ f k [] sInit (a :: outRev)
      (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
  | f + 1, k + 1, y :: ys, [], outRev, hf, hk => by
    have hnot : ¬ List.HasConsecutiveTop σ y [x₀] :=
      List.hasConsecutiveTop_of_length_lt (by simp; omega)
    simp only [List.nil_append]
    rw [stateAfterPops_succ_cons_cons_neg σ k hnot]
    exact stack_bottom_aux hsz x₀ f (k + 1) ys [y] outRev
      (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
  | f + 1, k + 1, y :: ys, a :: sInit, outRev, hf, hk => by
    simp only [List.cons_append]
    by_cases h : List.HasConsecutiveTop σ y (a :: (sInit ++ [x₀]))
    · rw [stateAfterPops_succ_cons_cons_pos σ k h]
      exact stack_bottom_aux hsz x₀ f k (y :: ys) sInit (a :: outRev)
        (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)
    · rw [stateAfterPops_succ_cons_cons_neg σ k h]
      exact stack_bottom_aux hsz x₀ f (k + 1) ys (y :: a :: sInit) outRev
        (by simp at hf ⊢; omega) (by simp at hk ⊢; omega)

/-- For `3 ≤ σ.size` and `1 ≤ k ≤ xs.length`, the initial entry `x₀` of `x₀ :: xs` remains at the
bottom of the stack after `k` pops. -/
theorem stack_bottom_stateAfterPops {α : Type*} [LinearOrder α] {σ : PatternPerm}
    (hsz : 3 ≤ σ.size) (x₀ : α) (xs : List α) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ xs.length) :
    ∃ s' : List α, (stateAfterPops σ k (x₀ :: xs) [] []).2.1 = s' ++ [x₀] := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [stateAfterPops_succ_cons_nil]
  simpa using stack_bottom_aux hsz x₀ (2 * xs.length) (k' + 1) xs [] [] le_rfl (by simpa using hk2)

/-- For `3 ≤ σ.size` and `0 ≤ k ≤ xs.length`, the stack-input combination after `k` pops on
`x₀ :: xs` always starts with `x₀`. -/
theorem head_stackCombination_stateAfterPops {α : Type*} [LinearOrder α] {σ : PatternPerm}
    (hsz : 3 ≤ σ.size) (x₀ : α) (xs : List α) {k : ℕ} (hk : k ≤ xs.length) :
    let st := stateAfterPops σ k (x₀ :: xs) [] []
    ∃ rest : List α, stackCombination st.2.1 st.1 = x₀ :: rest := by
  cases k with
  | zero => exact ⟨xs, by simp [stackCombination_def]⟩
  | succ k' =>
    obtain ⟨s', hs'⟩ := stack_bottom_stateAfterPops hsz x₀ xs (Nat.succ_pos k') hk
    refine ⟨s'.reverse ++ (stateAfterPops σ (k' + 1) (x₀ :: xs) [] []).1, ?_⟩
    rw [stackCombination_def, hs']
    simp

private lemma croAux_le_pred_aux {α : Type*} [LinearOrder α] {σ : PatternPerm} (hsz : 3 ≤ σ.size)
    (x₀ : α) :
    ∀ (f : ℕ) (xs sInit : List α),
      2 * xs.length + sInit.length ≤ f →
      xs ≠ [] →
      croAux σ xs (sInit ++ [x₀]) + 1 ≤ xs.length + sInit.length
  | _, [], _, _, hne => absurd rfl hne
  | 0, _ :: _, _, hf, _ => by simp at hf
  | f + 1, y :: ys, [], hf, _ => by
    have hnot : ¬ List.HasConsecutiveTop σ y [x₀] :=
      List.hasConsecutiveTop_of_length_lt (by simp; omega)
    simp only [List.nil_append]
    rw [croAux_cons_cons_neg σ hnot]
    cases ys with
    | nil => simp
    | cons z zs =>
      have ih := croAux_le_pred_aux hsz x₀ f (z :: zs) [y] (by simp at hf ⊢; omega)
        (List.cons_ne_nil z zs)
      simp only [List.singleton_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  | f + 1, y :: ys, a :: sInit, hf, _ => by
    simp only [List.cons_append]
    by_cases h : List.HasConsecutiveTop σ y (a :: (sInit ++ [x₀]))
    · rw [croAux_cons_cons_pos σ h]
      have ih := croAux_le_pred_aux hsz x₀ f (y :: ys) sInit (by simp at hf ⊢; omega)
        (List.cons_ne_nil y ys)
      simp only [List.length_cons] at ih ⊢
      omega
    · rw [croAux_cons_cons_neg σ h]
      cases ys with
      | nil => simp
      | cons z zs =>
        have ih := croAux_le_pred_aux hsz x₀ f (z :: zs) (y :: a :: sInit)
          (by simp at hf ⊢; omega) (List.cons_ne_nil z zs)
        simp only [List.cons_append, List.length_cons] at ih ⊢
        omega

/-- For `3 ≤ σ.size` and `1 ≤ n`, any `τ : Equiv.Perm (Fin (n + 1))` has at most `n - 1` `CRO`
pops (`croCount σ τ ≤ n - 1`). -/
theorem croCount_le_pred {σ : PatternPerm} (hsz : 3 ≤ σ.size) {n : ℕ} (hn : 1 ≤ n)
    (τ : Equiv.Perm (Fin (n + 1))) :
    croCount σ τ ≤ n - 1 := by
  have hlen : τ.toWord.length = n + 1 := by simp
  cases hw : τ.toWord with
  | nil => simp [hw] at hlen
  | cons x₀ xs =>
    have hxs_len : xs.length = n := by simpa [hw] using hlen
    have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hb := croAux_le_pred_aux hsz x₀ (2 * xs.length) xs [] le_rfl hne
    rw [croCount_def, hw, listCroCount_def, croAux_cons_nil]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at hb
    omega

/-- **Lemma 3.2** (`proofs.tex:32-34`): for $\tau \in S_{n+1}$ and
$\sigma \in S_3$, if $\mathrm{SC}_\sigma(\tau) = \pi$, then $\tau_1 = \pi_{n+1}$ (`0`-indexed
`τ 0 = π (Fin.last n)`). -/
theorem lemma5_first_eq_last {σ : PatternPerm} (hσ : σ ∈ PatternPerm.permsOfSize 3) {n : ℕ}
    {τ π : Equiv.Perm (Fin (n + 1))} (hπ : scMap σ τ = π) :
    τ 0 = π (Fin.last n) := by
  have hsz : 3 ≤ σ.size := by rw [PatternPerm.mem_permsOfSize.mp hσ]
  have hw : τ.toWord = τ 0 :: ((List.finRange n).map fun i ↦ τ i.succ) := by
    simp [Equiv.Perm.toWord_def, List.finRange_succ, List.map_map]
  set xs := (List.finRange n).map fun i : Fin n ↦ τ i.succ
  have hxs_len : xs.length = n := by simp [xs]
  have hperm := perm_stackCombination_drop σ (l := τ 0 :: xs) (k := n) (by simp [hxs_len])
  dsimp only at hperm
  obtain ⟨rest, hcomb⟩ := head_stackCombination_stateAfterPops hsz (τ 0) xs (k := n)
    (by simp [hxs_len])
  have hcomb' : stackCombination (stateAfterPops σ n (τ 0 :: xs) [] []).2.1
      (stateAfterPops σ n (τ 0 :: xs) [] []).1 = τ 0 :: rest := hcomb
  have hcomb_len : (stackCombination (stateAfterPops σ n (τ 0 :: xs) [] []).2.1
      (stateAfterPops σ n (τ 0 :: xs) [] []).1).length = 1 := by
    rw [hperm.length_eq]
    simp [hxs_len]
  rw [hcomb'] at hcomb_len hperm
  have hrest : rest = [] := by simpa using hcomb_len
  subst hrest
  have hdrop_eq : ((τ 0 :: xs).consecutiveStackSort {σ}).drop n = [τ 0] :=
    List.Perm.eq_singleton hperm.symm
  have hpw : (τ 0 :: xs).consecutiveStackSort {σ} = π.toWord := by
    rw [← hw, ← toWord_scMap, hπ]
  rw [hpw] at hdrop_eq
  have hget := congrArg List.head? hdrop_eq
  simp [List.head?_drop, Equiv.Perm.toWord_def] at hget
  exact hget.symm

/-! ### 3. Lemma 3.3 and Lemma 3.4 -/

/-- **Lemma 3.3** (list form, `proofs.tex:39-41`): after `listCroCount σ l` pops,
the combination of stack and remaining input is popped in reverse order to the output. -/
theorem lemma2_drop_listCroCount {α : Type*} [LinearOrder α] (σ : PatternPerm) (l : List α) :
    let st := stateAfterPops σ (listCroCount σ l) l [] []
    (l.consecutiveStackSort {σ}).drop (listCroCount σ l) =
      (stackCombination st.2.1 st.1).reverse := by
  set m := listCroCount σ l
  set st := stateAfterPops σ m l [] []
  obtain ⟨hcro, hm_le⟩ := croAux_stateAfterPops σ (k := m) (inp := l) (stack := []) [] le_rfl
  simp only [List.length_nil, Nat.add_zero] at hm_le
  have h0 : croAux σ st.1 st.2.1 = 0 := by
    have hm_def : m = croAux σ l [] := rfl
    change croAux σ st.1 st.2.1 + m = croAux σ l [] at hcro
    omega
  have hrun : l.consecutiveStackSort {σ} =
      st.2.2.reverse ++ (stackCombination st.2.1 st.1).reverse := by
    rw [← runState_init, ← runState_stateAfterPops σ m l [] [], runState_of_croAux_eq_zero σ _ h0]
  have hlen : st.2.2.reverse.length = m := by
    rw [List.length_reverse, (length_stateAfterPops σ (outRev := []) (by simpa using hm_le)).1]
    simp
  rw [hrun, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
    List.nil_append]

/-- **Lemma 3.3** (`proofs.tex:39-41`): after `croCount σ τ` pops of
$\mathrm{SC}_\sigma(\tau)$, the remaining suffix of `(scMap σ τ).toWord` equals the reverse of the
stack-input combination. -/
theorem lemma2_drop_croCount (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    let st := stateAfterPops σ (croCount σ τ) τ.toWord [] []
    (scMap σ τ).toWord.drop (croCount σ τ) = (stackCombination st.2.1 st.1).reverse := by
  rw [toWord_scMap, croCount_def]
  exact lemma2_drop_listCroCount σ τ.toWord

/-- When `croCount σ τ = 0`, Lemma 3.3 yields `scMap σ τ = permRev τ`. -/
theorem scMap_of_croCount_eq_zero (σ : PatternPerm) {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (h0 : croCount σ τ = 0) :
    scMap σ τ = permRev τ := by
  apply Equiv.Perm.toWord_injective
  have h := lemma2_drop_croCount σ τ
  dsimp only at h
  rw [h0] at h
  simpa [stackCombination_def, toWord_permRev] using h

/-- Combining Lemma 3.3 with the Combination Sublist Invariant: the reversed post-`CRO` suffix of
`(scMap σ τ).toWord` is a `List.Sublist` of `τ.toWord`. -/
theorem sublist_reverse_drop_croCount (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ((scMap σ τ).toWord.drop (croCount σ τ)).reverse.Sublist τ.toWord := by
  rw [lemma2_drop_croCount σ τ, List.reverse_reverse]
  simpa [stackCombination_def] using
    sublist_stackCombination_stateAfterPops σ (croCount σ τ) τ.toWord [] []

private lemma exists_first_cro_split {α : Type*} [LinearOrder α] (σ : PatternPerm) :
    ∀ (f : ℕ) (inp stack outRev : List α),
      2 * inp.length + stack.length ≤ f →
      0 < croAux σ inp stack →
      ∃ (pre rem : List α) (y : α) (s' : List α),
        inp = pre ++ rem ∧
          rem ≠ [] ∧
          y ∈ pre.reverse ++ stack ∧
          stateAfterPops σ 1 inp stack outRev = (rem, s', y :: outRev)
  | _, [], _, _, _, hpos => by simp at hpos
  | 0, _ :: _, _, _, hf, _ => by simp at hf
  | f + 1, x :: xs, [], outRev, hf, hpos => by
    rw [croAux_cons_nil] at hpos
    obtain ⟨pre, rem, y, s', hinp, hrem, hy, hst⟩ :=
      exists_first_cro_split σ f xs [x] outRev (by simp at hf ⊢; omega) hpos
    refine ⟨x :: pre, rem, y, s', by simp [hinp], hrem, ?_, ?_⟩
    · simpa [List.append_assoc] using hy
    · rw [stateAfterPops_succ_cons_nil, hst]
  | f + 1, x :: xs, a :: s, outRev, hf, hpos => by
    by_cases h : List.HasConsecutiveTop σ x (a :: s)
    · refine ⟨[], x :: xs, a, s, rfl, List.cons_ne_nil x xs, List.mem_cons_self, ?_⟩
      rw [stateAfterPops_succ_cons_cons_pos σ 0 h, stateAfterPops_zero]
    · rw [croAux_cons_cons_neg σ h] at hpos
      obtain ⟨pre, rem, y, s', hinp, hrem, hy, hst⟩ :=
        exists_first_cro_split σ f xs (x :: a :: s) outRev (by simp at hf ⊢; omega) hpos
      refine ⟨x :: pre, rem, y, s', by simp [hinp], hrem, ?_, ?_⟩
      · simpa [List.append_assoc] using hy
      · rw [stateAfterPops_succ_cons_cons_neg σ 0 h, hst]

/-- Unconditional form of Lemma 3.4: for every `σ : PatternPerm` and `π : Equiv.Perm (Fin n)`,
`croCount σ (permRev π) = 0 ↔ scMap σ (permRev π) = π`. -/
theorem croCount_permRev_eq_zero_iff (σ : PatternPerm) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    croCount σ (permRev π) = 0 ↔ scMap σ (permRev π) = π := by
  refine ⟨fun h0 ↦ by rw [scMap_of_croCount_eq_zero σ h0, permRev_permRev], fun hsc ↦ ?_⟩
  by_contra hne
  have hpos : 0 < croCount σ (permRev π) := Nat.pos_of_ne_zero hne
  rw [croCount_def, listCroCount_def] at hpos
  obtain ⟨pre, rem, y, s', hinp, hrem, hy_mem, hst⟩ :=
    exists_first_cro_split σ (2 * (permRev π).toWord.length) (permRev π).toWord [] []
      (by simp) hpos
  simp only [List.append_nil, List.mem_reverse] at hy_mem
  have hlen_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := by omega
    subst hn
    have hnil : (permRev π).toWord = [] := by simp [Equiv.Perm.toWord_def]
    rw [hnil] at hinp
    exact hrem (List.append_eq_nil_iff.mp hinp.symm).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen_pos)
  have hy_eq : y = π 0 := by
    have h1 := lemma1_nth_pop σ hsc 0
    simp only [Fin.val_zero, Nat.zero_add, stateAfterPops_zero] at h1
    rw [hst] at h1
    exact List.cons.inj h1 |>.1
  subst hy_eq
  have hrev_word : (permRev π).toWord =
      ((List.finRange m).map fun i ↦ π i.succ).reverse ++ [π 0] := by
    rw [toWord_permRev]
    simp [Equiv.Perm.toWord_def, List.finRange_succ, List.map_map]
  have hlast_mem : π 0 ∈ rem := by
    have hrev_eq : rem.reverse ++ pre.reverse =
        π 0 :: ((List.finRange m).map fun i ↦ π i.succ) := by
      have hr := congrArg List.reverse (hinp.symm.trans hrev_word)
      simpa using hr
    cases hrr : rem.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrr) hrem
    | cons hd tl =>
      rw [hrr, List.cons_append] at hrev_eq
      have hhd : hd = π 0 := (List.cons.inj hrev_eq).1
      rw [← hhd, ← List.mem_reverse, hrr]
      exact List.mem_cons_self
  have hnd : (pre ++ rem).Nodup := by
    rw [← hinp]
    exact (permRev π).nodup_toWord
  exact (List.nodup_append.mp hnd).2.2 (π 0) hy_mem (π 0) hlast_mem rfl

/-- **Lemma 3.4** (`proofs.tex:46-48`): for $\pi = \mathrm{SC}_\sigma(\tau)$,
$\mathrm{CRO}(\mathrm{SC}_\sigma(\mathrm{rev}(\pi))) = 0 \iff
\mathrm{SC}_\sigma(\mathrm{rev}(\pi)) = \pi$. -/
theorem lemma3_cro_rev_eq_zero_iff (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    croCount σ (permRev (scMap σ τ)) = 0 ↔ scMap σ (permRev (scMap σ τ)) = scMap σ τ :=
  croCount_permRev_eq_zero_iff σ (scMap σ τ)

/-! ### 4. Complement symmetry: Theorem 3.5 and Corollary 3.6 -/

private lemma hasConsecutiveTop_map_of_strictAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictAnti f) (σ : PatternPerm) (x : α) (stack : List α) :
    List.HasConsecutiveTop σ.complement (f x) (stack.map f) ↔ List.HasConsecutiveTop σ x stack := by
  have hsz : σ.complement.size = σ.size := PatternPerm.size_complement σ
  have hget : ∀ (k : ℕ) (hk : k < (x :: stack).length),
      (f x :: stack.map f)[k]'(by simpa using hk) = f ((x :: stack)[k]'hk) := by
    intro k hk; cases k <;> simp
  have hp_val : ∀ u : Fin σ.size,
      (σ.complement.perm ⟨u.val, by have := u.isLt; omega⟩).val =
        σ.size - ((σ.perm u).val + 1) := fun u ↦
    (congrArg Fin.val (PatternPerm.perm_complement_apply σ u)).trans (Fin.val_rev (σ.perm u))
  rw [List.hasConsecutiveTop_def, List.hasConsecutiveTop_def]
  refine ⟨fun ⟨h2, hlen, hiso⟩ ↦ ⟨by omega, by rw [List.length_map, hsz] at hlen; exact hlen, ?_⟩,
    fun ⟨h2, hlen, hiso⟩ ↦ ⟨by omega, by rw [List.length_map, hsz]; exact hlen, ?_⟩⟩
  · rw [isOrderIsomorphic_def] at hiso ⊢
    intro i j
    have hij := hiso ⟨j.val, by have := j.isLt; omega⟩ ⟨i.val, by have := i.isLt; omega⟩
    dsimp only at hij ⊢
    have hj_lt : j.val < (x :: stack).length := by
      rw [List.length_map, hsz] at hlen; have := j.isLt; simp; omega
    have hi_lt : i.val < (x :: stack).length := by
      rw [List.length_map, hsz] at hlen; have := i.isLt; simp; omega
    rw [hget j.val hj_lt, hget i.val hi_lt, hf.lt_iff_gt] at hij
    rw [hij, Fin.lt_def, Fin.lt_def, hp_val j, hp_val i]
    have := (σ.perm i).isLt
    have := (σ.perm j).isLt
    omega
  · rw [isOrderIsomorphic_def] at hiso ⊢
    intro i j
    let i₀ : Fin σ.size := ⟨i.val, by have := i.isLt; omega⟩
    let j₀ : Fin σ.size := ⟨j.val, by have := j.isLt; omega⟩
    have hij := hiso j₀ i₀
    have hi_lt : i.val < (x :: stack).length := by have := i.isLt; simp; omega
    have hj_lt : j.val < (x :: stack).length := by have := j.isLt; simp; omega
    change (f x :: stack.map f)[i.val]'(by simpa using hi_lt) <
        (f x :: stack.map f)[j.val]'(by simpa using hj_lt) ↔
      σ.complement.perm i < σ.complement.perm j
    rw [hget i.val hi_lt, hget j.val hj_lt, hf.lt_iff_gt]
    change (x :: stack)[j₀.val] < (x :: stack)[i₀.val] ↔ _
    rw [hij, Fin.lt_def, Fin.lt_def]
    have hi_eq : (⟨i₀.val, by have := i₀.isLt; omega⟩ : Fin σ.complement.size) = i := rfl
    have hj_eq : (⟨j₀.val, by have := j₀.isLt; omega⟩ : Fin σ.complement.size) = j := rfl
    rw [← hi_eq, ← hj_eq, hp_val i₀, hp_val j₀]
    have := (σ.perm i₀).isLt
    have := (σ.perm j₀).isLt
    omega

private lemma consecutiveStackSortStep_map_strictAnti {α β : Type*} [LinearOrder α]
    [LinearOrder β] {f : α → β} (hf : StrictAnti f) (σ : PatternPerm)
    (inp stack outRev : List α) :
    List.consecutiveStackSortStep {σ.complement} (inp.map f, stack.map f, outRev.map f) =
      let st := List.consecutiveStackSortStep {σ} (inp, stack, outRev)
      (st.1.map f, st.2.1.map f, st.2.2.map f) := by
  cases inp with
  | nil => cases stack <;> simp
  | cons x xs =>
    cases stack with
    | nil => simp
    | cons a s =>
      simp only [List.map]
      have hiff : List.HasConsecutiveTopSet {σ.complement} (f x) (f a :: s.map f) ↔
          List.HasConsecutiveTopSet {σ} x (a :: s) := by
        simp only [List.hasConsecutiveTopSet_singleton_iff]
        exact hasConsecutiveTop_map_of_strictAnti hf σ x (a :: s)
      by_cases h : List.HasConsecutiveTopSet {σ} x (a :: s)
      · rw [List.consecutiveStackSortStep_cons_cons_pos _ (hiff.mpr h),
          List.consecutiveStackSortStep_cons_cons_pos _ h]; simp
      · have hn : ¬ List.HasConsecutiveTopSet {σ.complement} (f x) (f a :: s.map f) :=
          fun hc ↦ h (hiff.mp hc)
        rw [List.consecutiveStackSortStep_cons_cons_neg _ hn,
          List.consecutiveStackSortStep_cons_cons_neg _ h]; simp

private lemma consecutiveStackSortAux_map_strictAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictAnti f) (σ : PatternPerm) (k : ℕ) (inp stack outRev : List α) :
    List.consecutiveStackSortAux {σ.complement} k (inp.map f, stack.map f, outRev.map f) =
      let st := List.consecutiveStackSortAux {σ} k (inp, stack, outRev)
      (st.1.map f, st.2.1.map f, st.2.2.map f) := by
  induction k generalizing inp stack outRev with
  | zero => rfl
  | succ k ih =>
    rw [List.consecutiveStackSortAux_succ, consecutiveStackSortStep_map_strictAnti hf,
      List.consecutiveStackSortAux_succ]
    exact ih _ _ _

/-- Strictly antitone maps intertwine `consecutiveStackSort {σ}` with
`consecutiveStackSort {σ.complement}`. -/
theorem consecutiveStackSort_map_of_strictAnti {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictAnti f) (σ : PatternPerm) (l : List α) :
    (l.map f).consecutiveStackSort {σ.complement} = (l.consecutiveStackSort {σ}).map f := by
  rw [List.consecutiveStackSort_def, List.consecutiveStackSort_def, List.length_map]
  have h := congrArg (fun st ↦ st.2.2.reverse)
    (consecutiveStackSortAux_map_strictAnti hf σ (2 * l.length) l [] [])
  simpa only [List.map_nil, List.map_reverse] using h

/-- Equivariance of `scMap` under permutation complementation for any pattern `σ : PatternPerm`:
`scMap σ.complement (permComp τ) = permComp (scMap σ τ)`. -/
theorem scMap_permComp (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    scMap σ.complement (permComp τ) = permComp (scMap σ τ) := by
  apply Equiv.Perm.toWord_injective
  have hanti : StrictAnti (Fin.rev : Fin n → Fin n) := fun _ _ h ↦ Fin.rev_lt_rev.mpr h
  rw [toWord_scMap, toWord_permComp, consecutiveStackSort_map_of_strictAnti hanti,
    toWord_permComp, toWord_scMap]

/-- **Theorem 3.5** (`proofs.tex:60-62`): if $\mathrm{SC}_\sigma(\tau) = \pi$,
then $\mathrm{SC}_{\mathrm{comp}(\sigma)}(\mathrm{comp}(\tau)) = \mathrm{comp}(\pi)$. -/
theorem theorem1_scMap_permComp {σ : PatternPerm} {n : ℕ} {τ π : Equiv.Perm (Fin n)}
    (hπ : scMap σ τ = π) :
    scMap σ.complement (permComp τ) = permComp π := by
  rw [scMap_permComp, hπ]

/-- Invariance of fertility under simultaneous pattern and permutation complementation:
`fertility σ.complement (permComp π) = fertility σ π`. -/
theorem fertility_permComp (σ : PatternPerm) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fertility σ.complement (permComp π) = fertility σ π := by
  rw [fertility_eq_card_filter, fertility_eq_card_filter]
  refine Finset.card_bij (fun τ _ ↦ permComp τ) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    have h := scMap_permComp σ.complement τ
    rw [PatternPerm.complement_complement, hτ, permComp_permComp] at h
    exact h
  · intro τ₁ _ τ₂ _ h
    exact permComp_injective n h
  · intro τ hτ
    refine ⟨permComp τ, ?_, permComp_permComp τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [scMap_permComp, hτ]

/-- **Corollary 3.6** (`proofs.tex:66-68`): if $|\mathrm{SC}_\sigma^{-1}(\pi)| = f$,
then $|\mathrm{SC}_{\mathrm{comp}(\sigma)}^{-1}(\mathrm{comp}(\pi))| = f$. -/
theorem cor1_fertility_permComp {σ : PatternPerm} {n : ℕ} {π : Equiv.Perm (Fin n)} {f : ℕ}
    (hf : fertility σ π = f) :
    fertility σ.complement (permComp π) = f := by
  rw [fertility_permComp, hf]

/-- Complement transfer for `IsFertilityNumber`: if `f` is a fertility number for
`SC_σ`, then `f` is also a fertility number for `SC_{comp(σ)}`. -/
theorem isFertilityNumber_complement {σ : PatternPerm} {f : ℕ} (hf : IsFertilityNumber σ f) :
    IsFertilityNumber σ.complement f := by
  rw [isFertilityNumber_iff] at hf ⊢
  rcases hf with ⟨n, hn, π, hπ⟩
  exact ⟨n, hn, permComp π, cor1_fertility_permComp hπ⟩

/-! ### 5. Theorem 3.9 and its $231$ complement version -/

private lemma exists_idx_lt_of_pair_sublist {α : Type*} {u v : α} :
    ∀ {l : List α}, [u, v].Sublist l →
      ∃ i j : Fin l.length, i < j ∧ l[i.val] = u ∧ l[j.val] = v
  | [], h => by simp at h
  | a :: as, h => by
    cases h with
    | cons _ h' =>
      obtain ⟨i, j, hij, hu, hv⟩ := exists_idx_lt_of_pair_sublist h'
      exact ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij, hu, hv⟩
    | cons_cons _ h' =>
      have hv_mem : v ∈ as := List.singleton_sublist.mp h'
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv_mem
      exact ⟨0, ⟨k + 1, Nat.succ_lt_succ hk⟩, Nat.zero_lt_succ k, rfl, hvk⟩

/-- Sublist-to-index monotonicity on `τ.toWord`: if `(pre ++ u :: suf)` is a `List.Sublist` of
`τ.toWord` and `v ∈ suf`, then `permInd τ u < permInd τ v`. -/
theorem permInd_lt_of_sublist_toWord {m : ℕ} {τ : Equiv.Perm (Fin m)}
    {pre suf : List (Fin m)} {u v : Fin m}
    (hsub : (pre ++ u :: suf).Sublist τ.toWord) (hv : v ∈ suf) :
    permInd τ u < permInd τ v := by
  have hp : [u, v].Sublist (u :: suf) :=
    List.Sublist.cons_cons u (List.singleton_sublist.mpr hv)
  have hpair : [u, v].Sublist τ.toWord :=
    (hp.trans (List.sublist_append_right pre (u :: suf))).trans hsub
  obtain ⟨i, j, hij, hi, hj⟩ := exists_idx_lt_of_pair_sublist hpair
  have hlen : τ.toWord.length = m := by simp
  let i' : Fin m := ⟨i.val, by omega⟩
  let j' : Fin m := ⟨j.val, by omega⟩
  have hi' : τ i' = u := by simpa [i', Equiv.Perm.toWord_def] using hi
  have hj' : τ j' = v := by simpa [j', Equiv.Perm.toWord_def] using hj
  rw [← hi', ← hj', permInd_perm_apply, permInd_perm_apply]
  exact Fin.lt_def.mpr (Fin.lt_def.mp hij)

private lemma cro_permInd_step_perm213 {m : ℕ} (τ : Equiv.Perm (Fin m)) {a : ℕ}
    (ha_cro : a < croCount PatternPerm.perm213 τ) (ha1 : a + 1 < m) :
    permInd τ (scMap PatternPerm.perm213 τ ⟨a, by omega⟩) <
      permInd τ (scMap PatternPerm.perm213 τ ⟨a + 1, ha1⟩) := by
  set σ := PatternPerm.perm213
  set st := stateAfterPops σ a τ.toWord [] []
  obtain ⟨hcro, _⟩ := croAux_stateAfterPops σ (k := a) (inp := τ.toWord) (stack := []) []
    (Nat.le_of_lt ha_cro)
  have hpos : 0 < croAux σ st.1 st.2.1 := by
    change croAux σ st.1 st.2.1 + a = croCount σ τ at hcro
    omega
  obtain ⟨pushed, x, y, z, xs, s', hinp, hst_comb, htop, hst1⟩ :=
    exists_one_croPop_step (σ := σ) (by decide) st.2.2 hpos
  have hyz : y < x ∧ x < z := (List.hasConsecutiveTop_perm213_iff x y z s').mp htop
  have hy_eq : y = scMap σ τ ⟨a, by omega⟩ := by
    have hp := next_pop_outRev_eq σ τ ⟨a, by omega⟩
    dsimp only at hp
    rw [hst1] at hp
    exact (List.cons.inj hp).1
  have hnot2 : ¬ List.HasConsecutiveTop σ x (z :: s') := by
    cases s' with
    | nil => exact List.hasConsecutiveTop_of_length_lt (by simp [σ, PatternPerm.size_perm213])
    | cons w s'' =>
      rw [List.hasConsecutiveTop_perm213_iff]
      exact fun ⟨hzx, _⟩ ↦ absurd (hyz.2.trans hzx) (lt_irrefl x)
  have hnd1 : (([] ++ x :: (z :: s')).reverse ++ xs).Nodup := by
    have hsub1 := sublist_stackCombination_stateAfterPops σ (a + 1) τ.toWord [] []
    dsimp only at hsub1
    rw [stateAfterPops_add σ a 1, hst1] at hsub1
    have heq : ([] ++ x :: (z :: s')).reverse ++ xs = stackCombination (z :: s') (x :: xs) := by
      simp [stackCombination_def, List.append_assoc]
    rw [heq]
    exact hsub1.nodup (by simpa [stackCombination_def] using τ.nodup_toWord)
  have hbar := not_mem_below_next_pop σ (inp := xs) (above := []) (below := z :: s') x
    (y :: st.2.2) hnd1
  have hp2 : (stateAfterPops σ 1 xs ([] ++ x :: (z :: s')) (y :: st.2.2)).2.2 =
      scMap σ τ ⟨a + 1, ha1⟩ :: y :: st.2.2 := by
    have hnext := next_pop_outRev_eq σ τ ⟨a + 1, ha1⟩
    dsimp only at hnext
    rw [stateAfterPops_add σ a 1, hst1, stateAfterPops_succ_cons_cons_neg σ 0 hnot2] at hnext
    simpa using hnext
  have hnot_zs : scMap σ τ ⟨a + 1, ha1⟩ ∉ z :: s' :=
    fun hmem ↦ hbar (scMap σ τ ⟨a + 1, ha1⟩) hmem hp2
  have hmem_comb : scMap σ τ ⟨a + 1, ha1⟩ ∈ stackCombination (z :: s') (x :: xs) := by
    have hperm := perm_stackCombination_drop σ (l := τ.toWord) (k := a + 1)
      (by simp; omega)
    dsimp only at hperm
    rw [stateAfterPops_add σ a 1, hst1, ← toWord_scMap] at hperm
    refine hperm.mem_iff.mpr ?_
    have h0 : 0 < ((scMap σ τ).toWord.drop (a + 1)).length := by simp; omega
    have hmem0 := List.getElem_mem h0
    simpa [Equiv.Perm.toWord_def] using hmem0
  have hmem_xxs : scMap σ τ ⟨a + 1, ha1⟩ ∈ x :: xs := by
    rw [stackCombination_def, List.mem_append, List.mem_reverse] at hmem_comb
    exact hmem_comb.resolve_left hnot_zs
  have hsub_a := sublist_stackCombination_stateAfterPops σ a τ.toWord [] []
  dsimp only at hsub_a
  have hcomb_a : stackCombination st.2.1 st.1 = (s'.reverse ++ [z]) ++ y :: (x :: xs) := by
    have h1 : st.2.1.reverse ++ pushed = (pushed.reverse ++ st.2.1).reverse := by simp
    rw [stackCombination_def, hinp, ← List.append_assoc, h1, hst_comb]
    simp [List.append_assoc]
  rw [hcomb_a, stackCombination_nil_left] at hsub_a
  rw [← hy_eq]
  exact permInd_lt_of_sublist_toWord hsub_a hmem_xxs

/-- General `perm213` relative-order monotonicity (`proofs.tex:138-143`): for any
`τ : Equiv.Perm (Fin m)` and any `a < b` with `b ≤ croCount PatternPerm.perm213 τ` and `b < m`,
`scMap PatternPerm.perm213 τ ⟨a, _⟩` appears strictly to the left of
`scMap PatternPerm.perm213 τ ⟨b, _⟩` in `τ`. -/
theorem cro_permInd_lt_perm213 {m : ℕ} (τ : Equiv.Perm (Fin m)) {a b : ℕ} (hab : a < b)
    (hb_cro : b ≤ croCount PatternPerm.perm213 τ) (hb_m : b < m) :
    permInd τ (scMap PatternPerm.perm213 τ ⟨a, by omega⟩) <
      permInd τ (scMap PatternPerm.perm213 τ ⟨b, hb_m⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact cro_permInd_step_perm213 τ (by omega) hb_m
  | succ d ih =>
    have h1 := ih (by omega) (by omega) (by omega)
    have h2 := cro_permInd_step_perm213 τ (a := a + d + 1) (by omega) (by omega)
    simpa [Nat.add_assoc] using h1.trans h2

/-- Complemented `perm231` relative-order monotonicity (`proofs.tex:144`): via Theorem 3.5, for any
`τ : Equiv.Perm (Fin m)` and `a < b ≤ croCount PatternPerm.perm231 τ`, the first outputs of
`scMap PatternPerm.perm231 τ` appear in the same left-to-right order in `τ`. -/
theorem cro_permInd_lt_perm231 {m : ℕ} (τ : Equiv.Perm (Fin m)) {a b : ℕ} (hab : a < b)
    (hb_cro : b ≤ croCount PatternPerm.perm231 τ) (hb_m : b < m) :
    permInd τ (scMap PatternPerm.perm231 τ ⟨a, by omega⟩) <
      permInd τ (scMap PatternPerm.perm231 τ ⟨b, hb_m⟩) := by
  have hcro_eq : croCount PatternPerm.perm213 (permComp τ) = croCount PatternPerm.perm231 τ := by
    have hanti : StrictAnti (Fin.rev : Fin m → Fin m) := fun _ _ h ↦ Fin.rev_lt_rev.mpr h
    have haux : ∀ (f : ℕ) (inp stack : List (Fin m)),
        2 * inp.length + stack.length ≤ f →
        croAux PatternPerm.perm213 (inp.map Fin.rev) (stack.map Fin.rev) =
          croAux PatternPerm.perm231 inp stack := by
      intro f
      induction f with
      | zero =>
        intro inp stack hf
        have hinp : inp = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hinp; simp
      | succ f ih =>
        intro inp stack hf
        cases inp with
        | nil => simp
        | cons x xs =>
          cases stack with
          | nil =>
            simp only [List.map, croAux_cons_nil]
            exact ih xs [x] (by simp at hf ⊢; omega)
          | cons y ys =>
            simp only [List.map]
            have hiff : List.HasConsecutiveTop PatternPerm.perm213 x.rev (y.rev :: ys.map Fin.rev) ↔
                List.HasConsecutiveTop PatternPerm.perm231 x (y :: ys) := by
              rw [← PatternPerm.complement_perm231]
              exact hasConsecutiveTop_map_of_strictAnti hanti PatternPerm.perm231 x (y :: ys)
            by_cases h : List.HasConsecutiveTop PatternPerm.perm231 x (y :: ys)
            · rw [croAux_cons_cons_pos _ (hiff.mpr h), croAux_cons_cons_pos _ h]
              have ih' := ih (x :: xs) ys (by simp at hf ⊢; omega)
              simp only [List.map] at ih'
              omega
            · have hn : ¬ List.HasConsecutiveTop PatternPerm.perm213 x.rev
                  (y.rev :: ys.map Fin.rev) := fun hc ↦ h (hiff.mp hc)
              rw [croAux_cons_cons_neg _ hn, croAux_cons_cons_neg _ h]
              exact ih xs (x :: y :: ys) (by simp at hf ⊢; omega)
    rw [croCount_def, croCount_def, toWord_permComp, listCroCount_def, listCroCount_def]
    exact haux (2 * τ.toWord.length) τ.toWord [] (by simp)
  have h213 := cro_permInd_lt_perm213 (permComp τ) hab (by omega) hb_m
  have hsc : scMap PatternPerm.perm213 (permComp τ) = permComp (scMap PatternPerm.perm231 τ) := by
    rw [← PatternPerm.complement_perm231]
    exact scMap_permComp PatternPerm.perm231 τ
  have hind : ∀ u : Fin m, permInd (permComp τ) u.rev = permInd τ u := by
    intro u
    rw [permInd_eq_iff]
    simp [permComp_apply]
  rw [hsc, permComp_apply, permComp_apply, hind, hind] at h213
  exact h213

/-- Target permutation $\pi = 12\cdots(n-4)(n-2)(n-3)(n-1)n(n+1) \in S_{n+1}$ (`4 ≤ n`) for
$\sigma = 213$ in Theorems 3.9 and 3.10 (`proofs.tex:16, 139, 146`). -/
def targetPerm213 (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩

theorem targetPerm213_def (n : ℕ) (hn : 4 ≤ n) :
    targetPerm213 n hn = Equiv.swap ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩ := by rfl

/-- Target permutation $\mathrm{comp}(\pi) = (n+1)n(n-1)\cdots 645321 \in S_{n+1}$ (`4 ≤ n`) for
$\sigma = 231$ in the summary chart and Theorem 3.9 (`proofs.tex:18, 144`). -/
def targetPerm231 (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin (n + 1)) :=
  permComp (targetPerm213 n hn)

theorem targetPerm231_def (n : ℕ) (hn : 4 ≤ n) :
    targetPerm231 n hn = permComp (targetPerm213 n hn) := by rfl

/-- **Theorem 3.9** (`proofs.tex:138-140`): for $\sigma = 213$, $4 \le n$,
$\mathrm{SC}_{213}(\tau) = \pi = 12\cdots(n-4)(n-2)(n-3)(n-1)n(n+1)$, and
$\mathrm{CRO}(\mathrm{SC}_{213}(\tau)) = k \ge 1$, the first $k$ numbers of $\pi$ appear in the
same left-to-right order in $\tau$ and have identical `PatternPerm` standardization (`ofTuple`). -/
theorem lemma4_targetPerm213_relative_order {n k : ℕ} (hn : 4 ≤ n) (hk_pos : 0 < k)
    {τ : Equiv.Perm (Fin (n + 1))} (hπ : scMap PatternPerm.perm213 τ = targetPerm213 n hn)
    (hk : croCount PatternPerm.perm213 τ = k) :
    have hk_le : k ≤ n + 1 :=
      (hk ▸ croCount_le_pred (σ := PatternPerm.perm213) (by decide) (by omega) τ).trans (by omega)
    StrictMono (fun i : Fin k ↦ permInd τ (targetPerm213 n hn (Fin.castLE hk_le i))) ∧
      ∃ emb : Fin k ↪o Fin (n + 1),
        (∀ i : Fin k, τ (emb i) = targetPerm213 n hn (Fin.castLE hk_le i)) ∧
          PatternPerm.ofTuple hk_pos (fun i : Fin k ↦ τ (emb i)) (τ.injective.comp emb.injective) =
            PatternPerm.ofTuple hk_pos
              (fun i : Fin k ↦ targetPerm213 n hn (Fin.castLE hk_le i))
              ((targetPerm213 n hn).injective.comp (Fin.castLE_injective hk_le)) := by
  have hk_le : k ≤ n + 1 :=
    (hk ▸ croCount_le_pred (σ := PatternPerm.perm213) (by decide) (by omega) τ).trans (by omega)
  have hsm : StrictMono (fun i : Fin k ↦ permInd τ (targetPerm213 n hn (Fin.castLE hk_le i))) := by
    intro a b hab
    have hlt := cro_permInd_lt_perm213 τ (a := a.val) (b := b.val) (Fin.lt_def.mp hab)
      (by have := b.isLt; omega) (by have := b.isLt; omega)
    exact Fin.lt_def.mpr (by simpa [hπ, Fin.castLE] using Fin.lt_def.mp hlt)
  let emb : Fin k ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono _ hsm
  have hval : ∀ i : Fin k, τ (emb i) = targetPerm213 n hn (Fin.castLE hk_le i) := fun i ↦ by
    simp [emb]
  refine ⟨hsm, emb, hval, ?_⟩
  congr 1
  funext i
  exact hval i

/-- **Theorem 3.9 for $\sigma = 231$** (`proofs.tex:144`): applying Theorem 3.5
yields the same relative-order preservation for $\sigma = 231$ and `targetPerm231 n hn`. -/
theorem lemma4_targetPerm231_relative_order {n k : ℕ} (hn : 4 ≤ n) (hk_pos : 0 < k)
    {τ : Equiv.Perm (Fin (n + 1))} (hπ : scMap PatternPerm.perm231 τ = targetPerm231 n hn)
    (hk : croCount PatternPerm.perm231 τ = k) :
    have hk_le : k ≤ n + 1 :=
      (hk ▸ croCount_le_pred (σ := PatternPerm.perm231) (by decide) (by omega) τ).trans (by omega)
    StrictMono (fun i : Fin k ↦ permInd τ (targetPerm231 n hn (Fin.castLE hk_le i))) ∧
      ∃ emb : Fin k ↪o Fin (n + 1),
        (∀ i : Fin k, τ (emb i) = targetPerm231 n hn (Fin.castLE hk_le i)) ∧
          PatternPerm.ofTuple hk_pos (fun i : Fin k ↦ τ (emb i)) (τ.injective.comp emb.injective) =
            PatternPerm.ofTuple hk_pos
              (fun i : Fin k ↦ targetPerm231 n hn (Fin.castLE hk_le i))
              ((targetPerm231 n hn).injective.comp (Fin.castLE_injective hk_le)) := by
  have hk_le : k ≤ n + 1 :=
    (hk ▸ croCount_le_pred (σ := PatternPerm.perm231) (by decide) (by omega) τ).trans (by omega)
  have hsm : StrictMono (fun i : Fin k ↦ permInd τ (targetPerm231 n hn (Fin.castLE hk_le i))) := by
    intro a b hab
    have hlt := cro_permInd_lt_perm231 τ (a := a.val) (b := b.val) (Fin.lt_def.mp hab)
      (by have := b.isLt; omega) (by have := b.isLt; omega)
    exact Fin.lt_def.mpr (by simpa [hπ, Fin.castLE] using Fin.lt_def.mp hlt)
  let emb : Fin k ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono _ hsm
  have hval : ∀ i : Fin k, τ (emb i) = targetPerm231 n hn (Fin.castLE hk_le i) := fun i ↦ by
    simp [emb]
  refine ⟨hsm, emb, hval, ?_⟩
  congr 1
  funext i
  exact hval i

/-- Counterexample to the proof claim in `proofs.tex:142` asserting that
$\pi_1 = 1, \dots, \pi_k = k$ whenever $\mathrm{CRO}(\mathrm{SC}_{213}(\tau)) = k$: at `n = 6`
and `τ = 7124635` (`[6, 0, 1, 3, 5, 2, 4]`), $\mathrm{SC}_{213}(\tau) = 1243567$,
$\mathrm{CRO}(\mathrm{SC}_{213}(\tau)) = 4$, yet `0`-indexed `π 2 = 3 ≠ 2` and `π 3 = 2 ≠ 3`
(`1`-indexed $\pi_3 = 4 \ne 3$ and $\pi_4 = 3 \ne 4$). -/
theorem lemma4_proof_prefix_counterexample :
    let w : List (Fin 7) := [6, 0, 1, 3, 5, 2, 4]
    have hw : w.Perm (List.finRange 7) := by decide
    let τ : Equiv.Perm (Fin 7) := Equiv.Perm.ofWord w hw
    scMap PatternPerm.perm213 τ = targetPerm213 6 (by decide) ∧
      croCount PatternPerm.perm213 τ = 4 ∧
      (targetPerm213 6 (by decide) ⟨2, by decide⟩).val ≠ 2 ∧
      (targetPerm213 6 (by decide) ⟨3, by decide⟩).val ≠ 3 := by
  decide

/-- Family-level discrepancy of `proofs.tex:142`: for all `n ≥ 6` and `k`
with `n - 3 ≤ k ≤ n - 2`, `(targetPerm213 n _ ⟨n - 4, _⟩).val = n - 3 ≠ n - 4` (`π_{n-3} = n - 2`),
refuting $\pi_1 = 1, \dots, \pi_k = k$ in `proofs.tex:142`. -/
theorem lemma4_proof_prefix_counterexample_forall {n : ℕ} (hn : 6 ≤ n) :
    ¬ (∀ j : Fin (n + 1), j.val < n - 3 → (targetPerm213 n (by omega) j).val = j.val) := by
  intro h
  have hj := h ⟨n - 4, by omega⟩ (by dsimp; omega)
  rw [targetPerm213_def, Equiv.swap_apply_left] at hj
  dsimp at hj
  omega

end Papers.arxiv_2408_05378
