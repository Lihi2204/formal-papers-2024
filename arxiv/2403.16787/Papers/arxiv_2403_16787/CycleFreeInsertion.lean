module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy A. G. Araújo, Ernesto G. Birgin,
   Débora P. Ronconi, "Local search and trajectory metaheuristics for the flexible job shop
   scheduling problem with sequencing flexibility and position-based learning effect",
   arXiv:2403.16787 (v1), https://arxiv.org/abs/2403.16787v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16787.OperationRelocation

/-!
# Operation Reinsertion, Exact Cycle-Free Insertion Bounds, and Relocation Moves

This module formalizes the operation reinsertion operator (`InsertOp`), exact reachability-based
cycle-free insertion intervals, walk-lifting lower bounds under queue insertion, and single-move
relocation structures from Section 2 of Araújo, Birgin, and Ronconi (`arXiv:2403.16787v1`):

1. **Operation reinsertion (`Schedule.insertQueues`, `Schedule.insertSchedule`)**: inserting a
   removed operation `v` at 1-based position `γ` on machine `κ`, preserving queue-assignment
   consistency, recovering `S` under self-reinsertion, and characterizing post-insertion vertex
   weights before, at, and after `γ`.
2. **Cycle-free insertion bounds (`Schedule.lowerGamma`, `Schedule.upperGamma`)**: exact extremal
   queue bounds induced by `Schedule.reachesOp` and `Schedule.reachedFromOp`, nonemptiness
   `lowerGamma + 1 ≤ upperGamma`, and necessary-and-sufficient characterizations of solution-digraph
   acyclicity (`Schedule.isAcyclic_insertSchedule_iff`) and schedule feasibility
   (`Schedule.isFeasible_insertSchedule_iff`).
3. **Walk lifting and relocation moves
   (`Schedule.exists_walk_insertSchedule_ge_walk_reducedDigraph`, `RelocationMove`,
   `Schedule.applyMove`)**: lifting walks from `Schedule.reducedDigraph` to the reinserted schedule
   digraph under vertex-weight dominance, and packaging `(op, machine, pos)` relocations for local
   search and trajectory metaheuristics.

## Main declarations

- `Papers.arxiv_2403_16787.Schedule.insertQueues`,
  `Papers.arxiv_2403_16787.Schedule.insertSchedule`,
  `Papers.arxiv_2403_16787.Schedule.isQueueConsistent_insertSchedule`,
  `Papers.arxiv_2403_16787.Schedule.insertSchedule_self`
- `Papers.arxiv_2403_16787.Schedule.opWeight_insertSchedule_self`,
  `Papers.arxiv_2403_16787.Schedule.opWeight_insertSchedule_eq_reducedWeight_of_assign_ne`,
  `Papers.arxiv_2403_16787.Schedule.opWeight_insertSchedule_eq_reducedWeight_of_queuePos_lt`,
  `Papers.arxiv_2403_16787.Schedule.opWeight_insertSchedule_eq_of_queuePos_ge`
- `Papers.arxiv_2403_16787.Schedule.lowerGamma`,
  `Papers.arxiv_2403_16787.Schedule.upperGamma`,
  `Papers.arxiv_2403_16787.Schedule.lowerGamma_lt_upperGamma`,
  `Papers.arxiv_2403_16787.Schedule.isAcyclic_insertSchedule_iff`,
  `Papers.arxiv_2403_16787.Schedule.isFeasible_insertSchedule_iff`,
  `Papers.arxiv_2403_16787.Schedule.exists_walk_insertSchedule_ge_walk_reducedDigraph`
- `Papers.arxiv_2403_16787.RelocationMove`,
  `Papers.arxiv_2403_16787.Schedule.applyMove`,
  `Papers.arxiv_2403_16787.Schedule.isFeasible_applyMove_iff`

## Source correspondence

- `arbro2024.tex` (`arXiv:2403.16787v1`):
  - Section 2, Algorithm 5 (`\label{algo5}`, lines 290–309): `Schedule.insertQueues`,
    `Schedule.insertSchedule`, `Schedule.isQueueConsistent_insertSchedule`,
    `Schedule.insertSchedule_self`, `Schedule.opWeight_insertSchedule_self`,
    `Schedule.opWeight_insertSchedule_eq_reducedWeight_of_assign_ne`,
    `Schedule.opWeight_insertSchedule_eq_reducedWeight_of_queuePos_lt`,
    `Schedule.opWeight_insertSchedule_eq_of_queuePos_ge`,
    `Schedule.exists_walk_insertSchedule_ge_walk_reducedDigraph`.
  - Section 2, Algorithm 6 (`\label{algo6}`, lines 194–195, 290, 326–336):
    `Schedule.lowerGamma`, `Schedule.upperGamma`, `Schedule.lowerGamma_lt_upperGamma`,
    `Schedule.isAcyclic_insertSchedule_iff`, `Schedule.isFeasible_insertSchedule_iff`,
    `RelocationMove`, `Schedule.applyMove`, `Schedule.isFeasible_applyMove_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_16787

open Digraph Relation Scheduling TauCeti

universe u v

/-! ### Private list helpers for extremal `Prop` positions and 1-based queue insertion -/

section InsertionListHelpers

variable {O : Type u}

private lemma foldr_lastProp_le_length (P : O → Prop) :
    ∀ q : List O,
      q.foldr (fun u acc ↦
        if acc = 0 then @ite ℕ (P u) (Classical.propDecidable _) 1 0 else acc + 1) 0 ≤ q.length
  | [] => le_rfl
  | a :: qs => by
    have ih := foldr_lastProp_le_length P qs
    simp only [List.foldr_cons, List.length_cons]
    by_cases ha : P a <;> split_ifs <;> omega

private lemma foldr_lastProp_le_iff (P : O → Prop) :
    ∀ (q : List O) (τ' : ℕ),
      q.foldr (fun u acc ↦
          if acc = 0 then @ite ℕ (P u) (Classical.propDecidable _) 1 0 else acc + 1) 0 ≤ τ' ↔
        ∀ (idx : ℕ) (hidx : idx < q.length), τ' < idx + 1 → ¬ P q[idx]
  | [], τ' => by simp
  | a :: qs, τ' => by
    have ih := foldr_lastProp_le_iff P qs
    simp only [List.foldr_cons, List.length_cons]
    split_ifs with hzero hpa
    · have hqs : ∀ (idx : ℕ) (hidx : idx < qs.length), ¬ P qs[idx] :=
        fun idx hidx ↦ (ih 0).mp (by omega) idx hidx (by omega)
      refine ⟨fun _ idx hidx hlt ↦ ?_, fun hall ↦ ?_⟩
      · cases idx with
        | zero => omega
        | succ j => exact hqs j (by omega)
      · by_contra hgt
        exact hall 0 (by omega) (by omega) hpa
    · have hqs : ∀ (idx : ℕ) (hidx : idx < qs.length), ¬ P qs[idx] :=
        fun idx hidx ↦ (ih 0).mp (by omega) idx hidx (by omega)
      refine ⟨fun _ idx hidx _ ↦ ?_, fun _ ↦ Nat.zero_le _⟩
      cases idx with
      | zero => exact hpa
      | succ j => exact hqs j (by omega)
    · cases τ' with
      | zero =>
        refine ⟨fun _ ↦ by omega, fun hall ↦ ?_⟩
        exfalso
        have hnot : ¬ qs.foldr (fun u acc ↦
            if acc = 0 then @ite ℕ (P u) (Classical.propDecidable _) 1 0 else acc + 1) 0 ≤ 0 := by
          omega
        rw [ih 0] at hnot
        push Not at hnot
        obtain ⟨j, hj, -, hpj⟩ := hnot
        exact hall (j + 1) (by omega) (by omega) hpj
      | succ m =>
        rw [Nat.succ_le_succ_iff, ih m]
        refine ⟨fun h idx hidx hlt ↦ ?_, fun h j hj hlt ↦ h (j + 1) (by omega) (by omega)⟩
        cases idx with
        | zero => omega
        | succ j => exact h j (by omega) (by omega)

private lemma one_le_foldr_firstProp (P : O → Prop) :
    ∀ q : List O,
      1 ≤ q.foldr (fun u acc ↦ @ite ℕ (P u) (Classical.propDecidable _) 1 (acc + 1)) 1
  | [] => le_rfl
  | a :: qs => by
    simp only [List.foldr_cons]
    by_cases h : P a <;> simp [h]

private lemma foldr_firstProp_le_length_add_one (P : O → Prop) :
    ∀ q : List O,
      q.foldr (fun u acc ↦ @ite ℕ (P u) (Classical.propDecidable _) 1 (acc + 1)) 1 ≤
        q.length + 1
  | [] => le_rfl
  | a :: qs => by
    have ih := foldr_firstProp_le_length_add_one P qs
    simp only [List.foldr_cons, List.length_cons]
    by_cases h : P a
    · simp [h]
    · simp [h]; omega

private lemma le_foldr_firstProp_iff (P : O → Prop) :
    ∀ (q : List O) (γ' : ℕ), γ' ≤ q.length + 1 →
      (γ' ≤ q.foldr (fun u acc ↦ @ite ℕ (P u) (Classical.propDecidable _) 1 (acc + 1)) 1 ↔
        ∀ (idx : ℕ) (hidx : idx < q.length), idx + 1 < γ' → ¬ P q[idx])
  | [], γ', hγ' => by
    simp only [List.foldr_nil, List.length_nil, Nat.zero_add] at hγ' ⊢
    exact ⟨fun _ idx hidx ↦ (Nat.not_lt_zero _ hidx).elim, fun _ ↦ hγ'⟩
  | a :: qs, γ', hγ' => by
    simp only [List.foldr_cons, List.length_cons] at hγ' ⊢
    by_cases ha : P a
    · simp only [ha, ↓reduceIte]
      refine ⟨fun _ _ _ hlt ↦ by omega, fun hall ↦ ?_⟩
      by_contra hgt
      exact hall 0 (by omega) (by omega) ha
    · simp only [ha, ↓reduceIte]
      cases γ' with
      | zero => simp
      | succ m =>
        have ihm := le_foldr_firstProp_iff P qs m (by omega)
        simp only [Nat.succ_le_succ_iff, ihm]
        refine ⟨fun h idx hidx hlt ↦ ?_, fun h j hj hlt ↦ h (j + 1) (by omega) (by omega)⟩
        cases idx with
        | zero => exact ha
        | succ j => exact h j (by omega) (by omega)

private lemma nodup_take_append_cons_drop {q : List O} (hq : q.Nodup) {v : O} (hv : v ∉ q)
    (n : ℕ) : (q.take n ++ v :: q.drop n).Nodup := by
  have hsplit : (q.take n ++ q.drop n).Nodup := by rwa [List.take_append_drop]
  rcases List.nodup_append.mp hsplit with ⟨htake, hdrop, hdisj⟩
  rw [List.nodup_append]
  refine ⟨htake, List.nodup_cons.mpr ⟨fun h ↦ hv (List.mem_of_mem_drop h), hdrop⟩,
    fun x hx y hy hxy ↦ ?_⟩
  rcases List.mem_cons.mp hy with rfl | hydrop
  · exact hv (hxy ▸ List.mem_of_mem_take hx)
  · exact hdisj x hx y hydrop hxy

private lemma take_erase_append_cons_drop_erase [DecidableEq O] {q : List O} (hq : q.Nodup)
    {v : O} (hv : v ∈ q) :
    (q.erase v).take (q.idxOf v) ++ v :: (q.erase v).drop (q.idxOf v) = q := by
  induction q with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.nodup_cons.mp hq with ⟨_, hxs⟩
    by_cases hxv : x = v
    · subst hxv; simp
    · have hv_xs : v ∈ xs := by simpa [Ne.symm hxv] using hv
      rw [List.idxOf_cons_ne _ hxv, List.erase_cons_tail (by simp [hxv]),
        List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih hxs hv_xs]

private lemma queuePos_take_append_cons_drop_self [DecidableEq O] {q : List O} {v : O}
    (hv : v ∉ q) {n : ℕ} (hn : n ≤ q.length) :
    queuePos (q.take n ++ v :: q.drop n) v = n + 1 := by
  induction q generalizing n with
  | nil =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0; simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hxv : x ≠ v := fun h ↦ hv (h ▸ List.mem_cons_self)
      have hv_xs : v ∉ xs := fun h ↦ hv (List.mem_cons_of_mem x h)
      simp [List.take_succ_cons, List.drop_succ_cons, hxv,
        ih hv_xs (Nat.le_of_succ_le_succ hn)]

private lemma queuePos_take_append_cons_drop_of_ne [DecidableEq O] {q : List O} (hq : q.Nodup)
    {v i : O} (hv : v ∉ q) (hi : i ∈ q) {n : ℕ} (hn : n ≤ q.length) :
    queuePos (q.take n ++ v :: q.drop n) i =
      if queuePos q i ≤ n then queuePos q i else queuePos q i + 1 := by
  induction q generalizing n with
  | nil => cases hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp hq with ⟨_, hxs⟩
    have hvi : v ≠ i := fun h ↦ hv (h ▸ hi)
    have hv_xs : v ∉ xs := fun h ↦ hv (List.mem_cons_of_mem x h)
    cases n with
    | zero =>
      have hpos : 1 ≤ queuePos (x :: xs) i := one_le_queuePos (x :: xs) i
      simp only [List.take_zero, List.drop_zero, List.nil_append, queuePos_cons, hvi, ↓reduceIte]
      split_ifs <;> omega
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, queuePos_cons]
      by_cases hxi : x = i
      · subst hxi; simp
      · have hi_xs : i ∈ xs := by simpa [Ne.symm hxi] using hi
        simp only [hxi, ↓reduceIte, ih hxs hv_xs hi_xs (Nat.le_of_succ_le_succ hn)]
        split_ifs <;> omega

private lemma isConsecutiveIn_take_append_cons_drop {q : List O} {v a b : O} {n : ℕ}
    (hn : n ≤ q.length) (h : IsConsecutiveIn a b (q.take n ++ v :: q.drop n)) :
    IsConsecutiveIn a b q ∨
      (∃ h0 : 0 < n, a = q[n - 1]'(by omega) ∧ b = v) ∨
      (∃ hlt : n < q.length, a = v ∧ b = q[n]'hlt) := by
  let L := q.take n ++ v :: q.drop n
  have hlen : L.length = q.length + 1 := by simp [L, Nat.min_eq_left hn]; omega
  have hget_lt : ∀ (k : ℕ) (hk : k < n), L[k]'(by omega) = q[k]'(by omega) := fun k hk ↦ by
    simp only [L]
    rw [List.getElem_append_left (by simp [Nat.min_eq_left hn, hk]), List.getElem_take]
  have hget_eq : L[n]'(by omega) = v := by
    simp only [L]
    rw [List.getElem_append_right (by simp [Nat.min_eq_left hn])]
    simp [Nat.min_eq_left hn]
  have hget_gt : ∀ (k : ℕ) (h1 : n ≤ k) (h2 : k < q.length),
      L[k + 1]'(by omega) = q[k]'h2 := fun k h1 h2 ↦ by
    simp only [L]
    rw [List.getElem_append_right (by simp [Nat.min_eq_left hn]; omega)]
    have hsub : k + 1 - (q.take n).length = k - n + 1 := by simp [Nat.min_eq_left hn]; omega
    simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  obtain ⟨idx, hidx, ha, hb⟩ := isConsecutiveIn_iff_getElem.mp h
  change idx + 1 < L.length at hidx
  have haL : L[idx]'(by omega) = a := ha
  have hbL : L[idx + 1]'hidx = b := hb
  by_cases hlt1 : idx + 1 < n
  · exact .inl (isConsecutiveIn_iff_getElem.mpr ⟨idx, by omega,
      (hget_lt idx (by omega)).symm.trans haL, (hget_lt (idx + 1) hlt1).symm.trans hbL⟩)
  · by_cases heq1 : idx + 1 = n
    · refine .inr (.inl ⟨by omega, ?_, ?_⟩)
      · rw [← haL, ← hget_lt (n - 1) (by omega)]; congr 1; omega
      · rw [← hbL, ← hget_eq]; congr 1
    · by_cases heq2 : idx = n
      · subst heq2
        refine .inr (.inr ⟨by omega, haL.symm.trans hget_eq, ?_⟩)
        exact hbL.symm.trans (hget_gt idx le_rfl (by omega))
      · have h1 := hget_gt (idx - 1) (by omega) (by omega)
        have h2 := hget_gt idx (by omega) (by omega)
        refine .inl (isConsecutiveIn_iff_getElem.mpr ⟨idx - 1, by omega, ?_, ?_⟩)
        · exact (h1.symm.trans (by congr 1; omega)).trans haL
        · exact (by congr 1; omega : q[idx - 1 + 1] = q[idx]).trans (h2.symm.trans hbL)

private lemma isConsecutiveIn_left_take_append_cons_drop {q : List O} (v : O) {n : ℕ}
    (hn : n ≤ q.length) (h0 : 0 < n) :
    IsConsecutiveIn (q[n - 1]'(by omega)) v (q.take n ++ v :: q.drop n) := by
  refine ⟨q.take (n - 1), q.drop n, ?_⟩
  have htake : q.take n = q.take (n - 1) ++ [q[n - 1]'(by omega)] := by
    have h1 := List.take_succ_eq_append_getElem (l := q) (i := n - 1) (by omega)
    have hn1 : n - 1 + 1 = n := by omega
    rwa [hn1] at h1
  rw [htake, List.append_assoc]; simp

private lemma isConsecutiveIn_right_take_append_cons_drop {q : List O} (v : O) {n : ℕ}
    (hlt : n < q.length) :
    IsConsecutiveIn v (q[n]'hlt) (q.take n ++ v :: q.drop n) := by
  refine ⟨q.take n, q.drop (n + 1), ?_⟩
  rw [List.drop_eq_getElem_cons hlt]

private lemma isConsecutiveIn_preserved_or_subdivided {q : List O} (v : O) (n : ℕ)
    {a b : O} (h : IsConsecutiveIn a b q) :
    IsConsecutiveIn a b (q.take n ++ v :: q.drop n) ∨
      ∃ (h0 : 0 < n) (hlt : n < q.length), a = q[n - 1]'(by omega) ∧ b = q[n]'hlt := by
  obtain ⟨idx, hidx, rfl, rfl⟩ := isConsecutiveIn_iff_getElem.mp h
  by_cases hbefore : idx + 1 < n
  · refine .inl ⟨q.take idx, (q.drop (idx + 2)).take (n - (idx + 2)) ++ v :: q.drop n, ?_⟩
    have h1 := List.take_succ_eq_append_getElem (l := q) (i := idx) (by omega)
    have h2 := List.take_succ_eq_append_getElem (l := q) (i := idx + 1) hidx
    have hsplit : q.take n =
        q.take (idx + 1 + 1) ++ (q.drop (idx + 2)).take (n - (idx + 2)) := by
      simpa only [Nat.add_sub_of_le (by omega : idx + 2 ≤ n)] using
        List.take_add (i := idx + 2) (j := n - (idx + 2)) (l := q)
    have h21 : q.take (idx + 1 + 1) = q.take idx ++ [q[idx], q[idx + 1]] := by
      rw [h2, h1, List.append_assoc]; rfl
    rw [hsplit, h21]; simp [List.append_assoc]
  · by_cases hafter : n ≤ idx
    · refine .inl ⟨q.take n ++ v :: (q.drop n).take (idx - n), q.drop (idx + 2), ?_⟩
      have hdrop_split : q.drop n =
          (q.drop n).take (idx - n) ++ q[idx] :: q[idx + 1] :: q.drop (idx + 2) := by
        have hd1 : q.drop idx = q[idx] :: q[idx + 1] :: q.drop (idx + 2) := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hidx]
        have hd2 : (q.drop n).drop (idx - n) = q.drop idx := by
          rw [List.drop_drop]; congr 1; omega
        calc q.drop n = (q.drop n).take (idx - n) ++ (q.drop n).drop (idx - n) :=
              (List.take_append_drop _ _).symm
          _ = _ := by rw [hd2, hd1]
      conv_lhs => rw [hdrop_split]
      simp [List.append_assoc]
    · refine .inr ⟨by omega, by omega, ?_, ?_⟩
      · congr 1; omega
      · congr 1; omega

end InsertionListHelpers

/-! ### Operation reinsertion (`InsertOp`), exact cycle-free bounds, and relocation moves -/

section OperationInsertion

variable {O : Type u} {F : Type v}

/-- Machine queues `Q⁺` obtained by inserting `v` at 1-based position `γ` of machine `κ` in
`S.removeQueues v`. -/
def Schedule.insertQueues [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O) (κ : F)
    (γ : ℕ) (k : F) : List O :=
  if k = κ then (S.removeQueues v κ).take (γ - 1) ++ v :: (S.removeQueues v κ).drop (γ - 1)
  else S.removeQueues v k

/-- Definitional unfolding of `Schedule.insertQueues`. -/
lemma Schedule.insertQueues_def [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O)
    (κ : F) (γ : ℕ) (k : F) :
    S.insertQueues v κ γ k =
      if k = κ then (S.removeQueues v κ).take (γ - 1) ++ v :: (S.removeQueues v κ).drop (γ - 1)
      else S.removeQueues v k := rfl

/-- On the target machine `κ`, `S.insertQueues v κ γ κ` splices `v` between `take (γ - 1)` and
`drop (γ - 1)` of `S.removeQueues v κ`. -/
@[simp] theorem Schedule.insertQueues_self [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) (κ : F) (γ : ℕ) :
    S.insertQueues v κ γ κ =
      (S.removeQueues v κ).take (γ - 1) ++ v :: (S.removeQueues v κ).drop (γ - 1) := by
  simp [insertQueues_def]

/-- On any machine `k ≠ κ`, `S.insertQueues v κ γ k` coincides with `S.removeQueues v k`. -/
@[simp] theorem Schedule.insertQueues_of_ne [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) {κ k : F} (γ : ℕ) (hk : k ≠ κ) :
    S.insertQueues v κ γ k = S.removeQueues v k := by simp [insertQueues_def, hk]

/-- Inserting `v` on machine `κ` increases the reduced queue length on `κ` by `1`. -/
theorem Schedule.length_insertQueues_self [DecidableEq O] [DecidableEq F]
    (S : Schedule O F) (v : O) (κ : F) (γ : ℕ) :
    (S.insertQueues v κ γ κ).length = (S.removeQueues v κ).length + 1 := by
  have hsum : ((S.removeQueues v κ).take (γ - 1)).length +
      ((S.removeQueues v κ).drop (γ - 1)).length = (S.removeQueues v κ).length := by
    rw [← List.length_append, List.take_append_drop]
  simp only [insertQueues_self, List.length_append, List.length_cons]
  omega

/-- Schedule `S⁺` obtained by relocating operation `v` to 1-based position `γ` on machine `κ`. -/
def Schedule.insertSchedule [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O) (κ : F)
    (γ : ℕ) : Schedule O F where
  assign := Function.update S.assign v κ
  queues := S.insertQueues v κ γ

/-- Definitional unfolding of `Schedule.insertSchedule`. -/
lemma Schedule.insertSchedule_def [DecidableEq O] [DecidableEq F] (S : Schedule O F) (v : O)
    (κ : F) (γ : ℕ) :
    S.insertSchedule v κ γ =
      { assign := Function.update S.assign v κ, queues := S.insertQueues v κ γ } := rfl

/-- In `S.insertSchedule v κ γ`, operation `v` is assigned to machine `κ`. -/
@[simp] theorem Schedule.assign_insertSchedule_self [DecidableEq O] [DecidableEq F]
    (S : Schedule O F) (v : O) (κ : F) (γ : ℕ) :
    (S.insertSchedule v κ γ).assign v = κ := by simp [insertSchedule_def]

/-- In `S.insertSchedule v κ γ`, every operation `i ≠ v` retains its assignment `S.assign i`. -/
@[simp] theorem Schedule.assign_insertSchedule_of_ne [DecidableEq O] [DecidableEq F]
    (S : Schedule O F) {v i : O} (κ : F) (γ : ℕ) (hi : i ≠ v) :
    (S.insertSchedule v κ γ).assign i = S.assign i := by simp [insertSchedule_def, hi]

/-- Machine queues of `S.insertSchedule v κ γ` unfold to `S.insertQueues v κ γ`. -/
@[simp] theorem Schedule.queues_insertSchedule [DecidableEq O] [DecidableEq F]
    (S : Schedule O F) (v : O) (κ : F) (γ : ℕ) :
    (S.insertSchedule v κ γ).queues = S.insertQueues v κ γ := rfl

/-- Relocating an operation `v` in a queue-consistent schedule preserves `IsQueueConsistent`. -/
theorem Schedule.isQueueConsistent_insertSchedule [DecidableEq O] [DecidableEq F]
    {S : Schedule O F} (hcons : S.IsQueueConsistent) (v : O) (κ : F) (γ : ℕ) :
    (S.insertSchedule v κ γ).IsQueueConsistent := by
  refine ⟨fun k ↦ ?_, fun i k ↦ ?_⟩
  · rw [queues_insertSchedule, insertQueues_def]
    split_ifs with hk
    · exact nodup_take_append_cons_drop (hcons.nodup_removeQueues v κ)
        (hcons.not_mem_removeQueues_self v κ) (γ - 1)
    · exact hcons.nodup_removeQueues v k
  · rw [queues_insertSchedule, insertQueues_def]
    by_cases hiv : i = v
    · subst hiv
      rw [assign_insertSchedule_self]
      split_ifs with hk
      · subst hk; simp
      · simp [Ne.symm hk, hcons.not_mem_removeQueues_self i k]
    · rw [assign_insertSchedule_of_ne S κ γ hiv]
      split_ifs with hk
      · subst hk
        have hmem_iff : i ∈ (S.removeQueues v k).take (γ - 1) ++
            v :: (S.removeQueues v k).drop (γ - 1) ↔ i ∈ S.removeQueues v k := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_of_mem_take h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact (hiv rfl).elim
              · exact List.mem_of_mem_drop h3
          · have hsplit : i ∈ (S.removeQueues v k).take (γ - 1) ++
                (S.removeQueues v k).drop (γ - 1) := by rwa [List.take_append_drop]
            rcases List.mem_append.mp hsplit with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem v h2)
        rw [hmem_iff, hcons.mem_removeQueues_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hiv, h⟩⟩
      · rw [hcons.mem_removeQueues_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hiv, h⟩⟩

/-- Reinserting `v` on its original machine `S.assign v` at its original 1-based queue position
recovers `S` identically. -/
theorem Schedule.insertSchedule_self [DecidableEq O] [DecidableEq F] {S : Schedule O F}
    (hcons : S.IsQueueConsistent) (v : O) :
    S.insertSchedule v (S.assign v) (queuePos (S.queues (S.assign v)) v) = S := by
  ext i : 2
  · simp [insertSchedule_def]
  · rw [queues_insertSchedule, insertQueues_def]
    split_ifs with hk
    · subst hk
      rw [removeQueues_assign, queuePos_def, Nat.add_sub_cancel]
      exact take_erase_append_cons_drop_erase (hcons.nodup_queues _) (hcons.mem_queues_assign v)
    · exact removeQueues_of_ne S v hk

/-- Post-insertion weight of `v` at valid 1-based position `γ` on machine `κ`. -/
theorem Schedule.opWeight_insertSchedule_self [DecidableEq O] [DecidableEq F]
    {S : Schedule O F} (hcons : S.IsQueueConsistent) (I : FJSInstance O F) (v : O) (κ : F)
    {γ : ℕ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (S.removeQueues v κ).length + 1) :
    (S.insertSchedule v κ γ).opWeight I v =
      learningTime I.learningRate (I.procTime v κ) γ := by
  rw [opWeight_def, assign_insertSchedule_self, queues_insertSchedule, insertQueues_self,
    queuePos_take_append_cons_drop_self (hcons.not_mem_removeQueues_self v κ) (by omega),
    Nat.sub_add_cancel hγ1]

/-- For operations `i ≠ v` assigned to a machine `S.assign i ≠ κ`, reinsertion on `κ` leaves the
weight equal to `S.reducedWeight I v (Sum.inr i)`. -/
theorem Schedule.opWeight_insertSchedule_eq_reducedWeight_of_assign_ne
    [DecidableEq O] [DecidableEq F] (I : FJSInstance O F) (S : Schedule O F)
    {v i : O} {κ : F} (γ : ℕ) (hiv : i ≠ v) (hassign : S.assign i ≠ κ) :
    (S.insertSchedule v κ γ).opWeight I i = S.reducedWeight I v (Sum.inr i) := by
  rw [opWeight_def, assign_insertSchedule_of_ne S κ γ hiv, queues_insertSchedule,
    insertQueues_of_ne S v γ hassign, reducedWeight_inr_of_ne I S hiv]

/-- For operations `i ≠ v` on machine `κ` whose reduced queue position precedes `γ`, reinsertion at
`γ` preserves `S.reducedWeight I v (Sum.inr i)`. -/
theorem Schedule.opWeight_insertSchedule_eq_reducedWeight_of_queuePos_lt
    [DecidableEq O] [DecidableEq F] {S : Schedule O F} (hcons : S.IsQueueConsistent)
    (I : FJSInstance O F) {v i : O} {κ : F} {γ : ℕ} (hγ2 : γ ≤ (S.removeQueues v κ).length + 1)
    (hiv : i ≠ v) (hassign : S.assign i = κ)
    (hlt : queuePos (S.removeQueues v κ) i < γ) :
    (S.insertSchedule v κ γ).opWeight I i = S.reducedWeight I v (Sum.inr i) := by
  have hi_mem : i ∈ S.removeQueues v κ := hcons.mem_removeQueues_iff.mpr ⟨hiv, hassign⟩
  rw [opWeight_def, assign_insertSchedule_of_ne S κ γ hiv, hassign, queues_insertSchedule,
    insertQueues_self, queuePos_take_append_cons_drop_of_ne (hcons.nodup_removeQueues v κ)
      (hcons.not_mem_removeQueues_self v κ) hi_mem (by omega),
    reducedWeight_inr_of_ne I S hiv, hassign]
  have hle : queuePos (S.removeQueues v κ) i ≤ γ - 1 := by omega
  simp [hle]

/-- For operations `i ≠ v` on machine `κ` whose reduced queue position is at least `γ`,
reinsertion at `γ` shifts their position to `queuePos (S.removeQueues v κ) i + 1`. -/
theorem Schedule.opWeight_insertSchedule_eq_of_queuePos_ge
    [DecidableEq O] [DecidableEq F] {S : Schedule O F} (hcons : S.IsQueueConsistent)
    (I : FJSInstance O F) {v i : O} {κ : F} {γ : ℕ} (hγ1 : 1 ≤ γ)
    (hγ2 : γ ≤ (S.removeQueues v κ).length + 1) (hiv : i ≠ v) (hassign : S.assign i = κ)
    (hge : γ ≤ queuePos (S.removeQueues v κ) i) :
    (S.insertSchedule v κ γ).opWeight I i =
      learningTime I.learningRate (I.procTime i κ) (queuePos (S.removeQueues v κ) i + 1) := by
  have hi_mem : i ∈ S.removeQueues v κ := hcons.mem_removeQueues_iff.mpr ⟨hiv, hassign⟩
  rw [opWeight_def, assign_insertSchedule_of_ne S κ γ hiv, hassign, queues_insertSchedule,
    insertQueues_self, queuePos_take_append_cons_drop_of_ne (hcons.nodup_removeQueues v κ)
      (hcons.not_mem_removeQueues_self v κ) hi_mem (by omega)]
  have hnle : ¬ queuePos (S.removeQueues v κ) i ≤ γ - 1 := by omega
  simp [hnle]

/-- Lower insertion bound `γ̲` on machine `κ`: largest 1-based position in `S.removeQueues v κ`
whose operation belongs to `S.reachesOp I v`, or `0` if none exists. -/
noncomputable def Schedule.lowerGamma [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) : ℕ :=
  (S.removeQueues v κ).foldr
    (fun u acc ↦
      if acc = 0 then @ite ℕ (u ∈ S.reachesOp I v) (Classical.propDecidable _) 1 0
      else acc + 1) 0

/-- Definitional unfolding of `Schedule.lowerGamma`. -/
lemma Schedule.lowerGamma_def [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) :
    S.lowerGamma I v κ =
      (S.removeQueues v κ).foldr
        (fun u acc ↦
          if acc = 0 then @ite ℕ (u ∈ S.reachesOp I v) (Classical.propDecidable _) 1 0
          else acc + 1) 0 := rfl

/-- Upper insertion bound `γ̄` on machine `κ`: smallest 1-based position in `S.removeQueues v κ`
whose operation belongs to `S.reachedFromOp I v`, or `(S.removeQueues v κ).length + 1` if none
exists. -/
noncomputable def Schedule.upperGamma [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) : ℕ :=
  (S.removeQueues v κ).foldr
    (fun u acc ↦ @ite ℕ (u ∈ S.reachedFromOp I v) (Classical.propDecidable _) 1 (acc + 1)) 1

/-- Definitional unfolding of `Schedule.upperGamma`. -/
lemma Schedule.upperGamma_def [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) :
    S.upperGamma I v κ =
      (S.removeQueues v κ).foldr
        (fun u acc ↦ @ite ℕ (u ∈ S.reachedFromOp I v) (Classical.propDecidable _) 1 (acc + 1))
        1 := rfl

/-- `S.lowerGamma I v κ` never exceeds `(S.removeQueues v κ).length`. -/
theorem Schedule.lowerGamma_le_length [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) :
    S.lowerGamma I v κ ≤ (S.removeQueues v κ).length :=
  foldr_lastProp_le_length _ _

/-- Upper-bound characterization of `Schedule.lowerGamma`: `lowerGamma ≤ τ'` holds iff no operation
at a 1-based position `> τ'` in `S.removeQueues v κ` lies in `S.reachesOp I v`. -/
theorem Schedule.lowerGamma_le_iff [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) (τ' : ℕ) :
    S.lowerGamma I v κ ≤ τ' ↔
      ∀ (idx : ℕ) (hidx : idx < (S.removeQueues v κ).length),
        τ' < idx + 1 → (S.removeQueues v κ)[idx]'hidx ∉ S.reachesOp I v :=
  foldr_lastProp_le_iff _ _ _

/-- `1 ≤ S.upperGamma I v κ`. -/
theorem Schedule.one_le_upperGamma [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) :
    1 ≤ S.upperGamma I v κ :=
  one_le_foldr_firstProp _ _

/-- `S.upperGamma I v κ` is at most `(S.removeQueues v κ).length + 1`. -/
theorem Schedule.upperGamma_le_length_add_one [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) (κ : F) :
    S.upperGamma I v κ ≤ (S.removeQueues v κ).length + 1 :=
  foldr_firstProp_le_length_add_one _ _

/-- Lower-bound characterization of `Schedule.upperGamma`: for `γ' ≤ (S.removeQueues v κ).length +
1`, `γ' ≤ upperGamma` holds iff no operation at a 1-based position `< γ'` in `S.removeQueues v κ`
lies in `S.reachedFromOp I v`. -/
theorem Schedule.le_upperGamma_iff [DecidableEq O] [DecidableEq F] (I : FJSInstance O F)
    (S : Schedule O F) (v : O) (κ : F) {γ' : ℕ}
    (hγ' : γ' ≤ (S.removeQueues v κ).length + 1) :
    γ' ≤ S.upperGamma I v κ ↔
      ∀ (idx : ℕ) (hidx : idx < (S.removeQueues v κ).length),
        idx + 1 < γ' → (S.removeQueues v κ)[idx]'hidx ∉ S.reachedFromOp I v :=
  le_foldr_firstProp_iff _ _ γ' hγ'

private lemma reflTransGen_reducedDigraph_of_le_idx [DecidableEq O] [DecidableEq F]
    (I : FJSInstance O F) (S : Schedule O F) (v : O) (κ : F)
    {i j : ℕ} (hle : i ≤ j) (hj : j < (S.removeQueues v κ).length) :
    ReflTransGen (S.reducedDigraph I v).Adj
      (Sum.inr ((S.removeQueues v κ)[i]'(by omega)))
      (Sum.inr ((S.removeQueues v κ)[j]'hj)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => exact .refl
  | succ m ih =>
    have hm : i + m < (S.removeQueues v κ).length := by omega
    have hcon : IsConsecutiveIn ((S.removeQueues v κ)[i + m]'hm)
        ((S.removeQueues v κ)[i + m + 1]'hj) (S.removeQueues v κ) :=
      isConsecutiveIn_iff_getElem.mpr ⟨i + m, hj, rfl, rfl⟩
    exact (ih (Nat.le_add_right i m) hm).tail (Or.inr ⟨κ, _, _, rfl, rfl, hcon⟩)

private lemma mem_reachesOp_getElem_lowerGamma [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O} {κ : F}
    (hpos : 1 ≤ S.lowerGamma I v κ) :
    (S.removeQueues v κ)[S.lowerGamma I v κ - 1]'(by
      have := S.lowerGamma_le_length I v κ; omega) ∈ S.reachesOp I v := by
  by_contra hnot
  have hnle : ¬ S.lowerGamma I v κ ≤ S.lowerGamma I v κ - 1 := by omega
  rw [S.lowerGamma_le_iff] at hnle
  push Not at hnle
  obtain ⟨j, hj, hlt_j, hreach⟩ := hnle
  by_cases hj_eq : j = S.lowerGamma I v κ - 1
  · subst hj_eq; exact hnot hreach
  · exact (S.lowerGamma_le_iff I v κ (S.lowerGamma I v κ)).mp le_rfl j hj (by omega) hreach

private lemma mem_reachedFromOp_getElem_upperGamma [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} {v : O} {κ : F}
    (hle : S.upperGamma I v κ ≤ (S.removeQueues v κ).length) :
    (S.removeQueues v κ)[S.upperGamma I v κ - 1]'(by
      have := S.one_le_upperGamma I v κ; omega) ∈ S.reachedFromOp I v := by
  by_contra hnot
  have h1 := S.one_le_upperGamma I v κ
  have hnle : ¬ S.upperGamma I v κ + 1 ≤ S.upperGamma I v κ := by omega
  rw [S.le_upperGamma_iff I v κ (by omega)] at hnle
  push Not at hnle
  obtain ⟨i, hi, hlt_i, hreach⟩ := hnle
  by_cases hi_eq : i = S.upperGamma I v κ - 1
  · subst hi_eq; exact hnot hreach
  · exact (S.le_upperGamma_iff I v κ (by omega)).mp le_rfl i hi (by omega) hreach

/-- **Nonemptiness of the cycle-free insertion interval**: for every queue-consistent acyclic
schedule `S`, operation `v`, and machine `κ`, `S.lowerGamma I v κ + 1 ≤ S.upperGamma I v κ` and
`S.upperGamma I v κ ≤ (S.removeQueues v κ).length + 1`. -/
theorem Schedule.lowerGamma_lt_upperGamma [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hcons : S.IsQueueConsistent)
    (hacyc : (S.digraph I).IsAcyclic) (v : O) (κ : F) :
    S.lowerGamma I v κ + 1 ≤ S.upperGamma I v κ ∧
      S.upperGamma I v κ ≤ (S.removeQueues v κ).length + 1 := by
  refine ⟨?_, S.upperGamma_le_length_add_one I v κ⟩
  by_contra hgt
  push Not at hgt
  have h1_up : 1 ≤ S.upperGamma I v κ := S.one_le_upperGamma I v κ
  have hlow_len : S.lowerGamma I v κ ≤ (S.removeQueues v κ).length :=
    S.lowerGamma_le_length I v κ
  have hreach_jv := mem_reachesOp_getElem_lowerGamma (I := I) (S := S) (v := v) (κ := κ)
    (by omega)
  have hreach_vi := mem_reachedFromOp_getElem_upperGamma (I := I) (S := S) (v := v) (κ := κ)
    (by omega)
  have hij := reflTransGen_reducedDigraph_of_le_idx I S v κ
    (i := S.upperGamma I v κ - 1) (j := S.lowerGamma I v κ - 1) (by omega) (by omega)
  have heq := (S.isAcyclic_reducedDigraph hcons hacyc v).eq_of_reflTransGen
    (hreach_vi.trans hij) hreach_jv
  have hmem_j : (S.removeQueues v κ)[S.lowerGamma I v κ - 1]'(by omega) ∈ S.removeQueues v κ :=
    List.getElem_mem _
  rw [← Sum.inr.inj heq] at hmem_j
  exact hcons.not_mem_removeQueues_self v κ hmem_j

/-- **Exact cycle-free insertion characterization**: for any queue-consistent acyclic schedule `S`,
operation `v`, machine `κ`, and 1-based position `1 ≤ γ ≤ (S.removeQueues v κ).length + 1`, the
reinserted schedule `S.insertSchedule v κ γ` has an acyclic solution digraph if and only if
`S.lowerGamma I v κ + 1 ≤ γ ∧ γ ≤ S.upperGamma I v κ`. -/
theorem Schedule.isAcyclic_insertSchedule_iff [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hcons : S.IsQueueConsistent)
    (hacyc : (S.digraph I).IsAcyclic) (v : O) (κ : F) {γ : ℕ}
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (S.removeQueues v κ).length + 1) :
    ((S.insertSchedule v κ γ).digraph I).IsAcyclic ↔
      S.lowerGamma I v κ + 1 ≤ γ ∧ γ ≤ S.upperGamma I v κ := by
  let q := S.removeQueues v κ
  have hq_len : q.length = (S.removeQueues v κ).length := rfl
  let n := γ - 1
  have hn_eq : n = γ - 1 := rfl
  have hn : n ≤ q.length := by omega
  have hacyc_red : (S.reducedDigraph I v).IsAcyclic := S.isAcyclic_reducedDigraph hcons hacyc v
  let E : Digraph (Bool ⊕ O) :=
    ⟨fun x y ↦
      (∃ h0 : 0 < n, x = Sum.inr (q[n - 1]'(by omega)) ∧ y = Sum.inr v) ∨
      (∃ hlt : n < q.length, x = Sum.inr v ∧ y = Sum.inr (q[n]'hlt))⟩
  have hD_le : (S.insertSchedule v κ γ).digraph I ≤ S.reducedDigraph I v ⊔ E := by
    intro x y hadj
    rw [Schedule.digraph_adj] at hadj
    rcases hadj with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
    · exact .inl (.inl hbase)
    · rw [queues_insertSchedule, insertQueues_def] at hcon
      split_ifs at hcon with hk
      · subst hk
        rcases isConsecutiveIn_take_append_cons_drop hn hcon with
            hcon_q | ⟨h0, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩
        · exact .inl (.inr ⟨k, a, b, rfl, rfl, hcon_q⟩)
        · exact .inr (.inl ⟨h0, rfl, rfl⟩)
        · exact .inr (.inr ⟨hlt, rfl, rfl⟩)
      · exact .inl (.inr ⟨k, a, b, rfl, rfl, hcon⟩)
  have hE_to_D : ∀ {x y : Bool ⊕ O}, (S.reducedDigraph I v).Adj x y →
      TransGen ((S.insertSchedule v κ γ).digraph I).Adj x y := by
    intro x y hadj
    rcases hadj with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
    · exact .single ((Schedule.digraph_adj _ _ _ _).mpr (.inl hbase))
    · by_cases hk : k = κ
      · subst hk
        rcases isConsecutiveIn_preserved_or_subdivided v n hcon
          with hcon_ins | ⟨h0, hlt, rfl, rfl⟩
        · refine .single ((Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, a, b, rfl, rfl, ?_⟩))
          simpa [queues_insertSchedule, insertQueues_self, n, q] using hcon_ins
        · have h1 : ((S.insertSchedule v k γ).digraph I).Adj
              (Sum.inr (q[n - 1]'(by omega))) (Sum.inr v) := by
            refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, _, v, rfl, rfl, ?_⟩)
            simpa [queues_insertSchedule, insertQueues_self, n, q] using
              isConsecutiveIn_left_take_append_cons_drop v hn h0
          have h2 : ((S.insertSchedule v k γ).digraph I).Adj
              (Sum.inr v) (Sum.inr (q[n]'hlt)) := by
            refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, v, _, rfl, rfl, ?_⟩)
            simpa [queues_insertSchedule, insertQueues_self, n, q] using
              isConsecutiveIn_right_take_append_cons_drop v hlt
          exact (TransGen.single h1).tail h2
      · refine .single ((Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, a, b, rfl, rfl, ?_⟩))
        simpa [queues_insertSchedule, insertQueues_of_ne S v γ hk] using hcon
  have hlift_red : ∀ {x y : Bool ⊕ O}, ReflTransGen (S.reducedDigraph I v).Adj x y →
      ReflTransGen ((S.insertSchedule v κ γ).digraph I).Adj x y := by
    intro x y hr
    induction hr with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.trans (hE_to_D hadj).to_reflTransGen
  refine ⟨fun hacyc_ins ↦ ⟨?_, ?_⟩, fun ⟨hlow, hup⟩ ↦ ?_⟩
  · by_contra hlt_low
    have hlow_len : S.lowerGamma I v κ ≤ q.length := S.lowerGamma_le_length I v κ
    have hlt_q : n < q.length := by omega
    have hreach_jv := mem_reachesOp_getElem_lowerGamma (I := I) (S := S) (v := v) (κ := κ)
      (by omega)
    have hnj := reflTransGen_reducedDigraph_of_le_idx I S v κ
      (i := n) (j := S.lowerGamma I v κ - 1) (by omega) (by omega)
    have hnv : ReflTransGen ((S.insertSchedule v κ γ).digraph I).Adj
        (Sum.inr (q[n]'hlt_q)) (Sum.inr v) := hlift_red (hnj.trans hreach_jv)
    have hvn : ((S.insertSchedule v κ γ).digraph I).Adj
        (Sum.inr v) (Sum.inr (q[n]'hlt_q)) := by
      refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨κ, v, _, rfl, rfl, ?_⟩)
      simpa [queues_insertSchedule, insertQueues_self, n, q] using
        isConsecutiveIn_right_take_append_cons_drop v hlt_q
    exact hacyc_ins (Sum.inr v) (TransGen.head' hvn hnv)
  · by_contra hgt_up
    have h1_up : 1 ≤ S.upperGamma I v κ := S.one_le_upperGamma I v κ
    have h0 : 0 < n := by omega
    have hreach_vi := mem_reachedFromOp_getElem_upperGamma (I := I) (S := S) (v := v) (κ := κ)
      (by omega)
    have hin := reflTransGen_reducedDigraph_of_le_idx I S v κ
      (i := S.upperGamma I v κ - 1) (j := n - 1) (by omega) (by omega)
    have hvn : ReflTransGen ((S.insertSchedule v κ γ).digraph I).Adj
        (Sum.inr v) (Sum.inr (q[n - 1]'(by omega))) := hlift_red (hreach_vi.trans hin)
    have hnv : ((S.insertSchedule v κ γ).digraph I).Adj
        (Sum.inr (q[n - 1]'(by omega))) (Sum.inr v) := by
      refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨κ, _, v, rfl, rfl, ?_⟩)
      simpa [queues_insertSchedule, insertQueues_self, n, q] using
        isConsecutiveIn_left_take_append_cons_drop v hn h0
    exact hacyc_ins (Sum.inr v) (TransGen.tail' hvn hnv)
  · have hnot_left : ∀ h0 : 0 < n,
        ¬ ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr v) (Sum.inr (q[n - 1]'(by omega))) :=
      fun h0 hr ↦ (S.le_upperGamma_iff I v κ hγ2).mp hup (n - 1) (by omega) (by omega) hr
    have hnot_right : ∀ hlt : n < q.length,
        ¬ ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr (q[n]'hlt)) (Sum.inr v) :=
      fun hlt hr ↦ (S.lowerGamma_le_iff I v κ n).mp (by omega) n hlt (by omega) hr
    have hnot_cross : ∀ (h0 : 0 < n) (hlt : n < q.length),
        ¬ ReflTransGen (S.reducedDigraph I v).Adj
          (Sum.inr (q[n]'hlt)) (Sum.inr (q[n - 1]'(by omega))) := by
      intro h0 hlt hr
      have hadj : (S.reducedDigraph I v).Adj
          (Sum.inr (q[n - 1]'(by omega))) (Sum.inr (q[n]'hlt)) :=
        Or.inr ⟨κ, _, _, rfl, rfl,
          isConsecutiveIn_iff_getElem.mpr ⟨n - 1, by omega, rfl, by congr 1; omega⟩⟩
      exact hacyc_red _ (TransGen.head' hadj hr)
    have hshape : ∀ {x y : Bool ⊕ O}, TransGen (S.reducedDigraph I v ⊔ E).Adj x y →
        TransGen (S.reducedDigraph I v).Adj x y ∨
        (∃ h0 : 0 < n,
          ReflTransGen (S.reducedDigraph I v).Adj x (Sum.inr (q[n - 1]'(by omega))) ∧
          ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr v) y) ∨
        (∃ hlt : n < q.length,
          ReflTransGen (S.reducedDigraph I v).Adj x (Sum.inr v) ∧
          ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr (q[n]'hlt)) y) ∨
        (∃ (h0 : 0 < n) (hlt : n < q.length),
          ReflTransGen (S.reducedDigraph I v).Adj x (Sum.inr (q[n - 1]'(by omega))) ∧
          ReflTransGen (S.reducedDigraph I v).Adj (Sum.inr (q[n]'hlt)) y) := by
      intro x y ht
      induction ht with
      | single hadj =>
        rcases hadj with hred | ⟨h0, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩
        · exact .inl (.single hred)
        · exact .inr (.inl ⟨h0, .refl, .refl⟩)
        · exact .inr (.inr (.inl ⟨hlt, .refl, .refl⟩))
      | tail _ hadj ih =>
        rcases hadj with hred | ⟨h0, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩
        · rcases ih with h1 | ⟨h0', ha, hb⟩ | ⟨hlt', ha, hb⟩ | ⟨h0', hlt', ha, hb⟩
          · exact .inl (h1.tail hred)
          · exact .inr (.inl ⟨h0', ha, hb.tail hred⟩)
          · exact .inr (.inr (.inl ⟨hlt', ha, hb.tail hred⟩))
          · exact .inr (.inr (.inr ⟨h0', hlt', ha, hb.tail hred⟩))
        · rcases ih with h1 | ⟨_, _, hb⟩ | ⟨hlt', _, hb⟩ | ⟨_, hlt', _, hb⟩
          · exact .inr (.inl ⟨h0, h1.to_reflTransGen, .refl⟩)
          · exact (hnot_left h0 hb).elim
          · exact (hnot_cross h0 hlt' hb).elim
          · exact (hnot_cross h0 hlt' hb).elim
        · rcases ih with h1 | ⟨h0', ha, _⟩ | ⟨_, _, hb⟩ | ⟨_, _, _, hb⟩
          · exact .inr (.inr (.inl ⟨hlt, h1.to_reflTransGen, .refl⟩))
          · exact .inr (.inr (.inr ⟨h0', hlt, ha, .refl⟩))
          · exact (hnot_right hlt hb).elim
          · exact (hnot_right hlt hb).elim
    refine IsAcyclic.anti hD_le fun x hxx ↦ ?_
    rcases hshape hxx with h1 | ⟨h0, ha, hb⟩ | ⟨hlt, ha, hb⟩ | ⟨h0, hlt, ha, hb⟩
    · exact hacyc_red x h1
    · exact hnot_left h0 (hb.trans ha)
    · exact hnot_right hlt (hb.trans ha)
    · exact hnot_cross h0 hlt (hb.trans ha)

/-- **Exact feasible-insertion characterization**: given a feasible schedule `S`, operation `v`,
eligible machine `κ ∈ I.eligible v`, and `1 ≤ γ ≤ (S.removeQueues v κ).length + 1`, the relocated
schedule `S.insertSchedule v κ γ` is feasible if and only if
`S.lowerGamma I v κ + 1 ≤ γ ∧ γ ≤ S.upperGamma I v κ`. -/
theorem Schedule.isFeasible_insertSchedule_iff [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I) (v : O)
    {κ : F} (hκ : κ ∈ I.eligible v) {γ : ℕ}
    (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (S.removeQueues v κ).length + 1) :
    (S.insertSchedule v κ γ).IsFeasible I ↔
      S.lowerGamma I v κ + 1 ≤ γ ∧ γ ≤ S.upperGamma I v κ := by
  rw [Schedule.isFeasible_iff,
    S.isAcyclic_insertSchedule_iff hS.queueConsistent hS.digraph_isAcyclic v κ hγ1 hγ2]
  have helig : ∀ i : O, (S.insertSchedule v κ γ).assign i ∈ I.eligible i := fun i ↦ by
    by_cases hiv : i = v
    · subst hiv; simpa using hκ
    · simpa [hiv] using hS.assign_mem_eligible i
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨helig, S.isQueueConsistent_insertSchedule hS.queueConsistent v κ γ, h⟩⟩

/-- **Reduced-to-reinserted walk-lifting lower bound**: for any valid 1-based insertion position
`1 ≤ γ ≤ (S.removeQueues v κ).length + 1`, nonnegative weight `0 ≤ w₂ (Sum.inr v)`, and walk
`P_minus` from `sourceNode` to `sinkNode` in `S.reducedDigraph I v` on whose vertices `w₁ ≤ w₂`,
there exists a walk `Q_plus` from `sourceNode` to `sinkNode` in `(S.insertSchedule v κ γ).digraph I`
whose `w₂`-weight is at least the `w₁`-weight of `P_minus`. -/
theorem Schedule.exists_walk_insertSchedule_ge_walk_reducedDigraph
    [DecidableEq O] [DecidableEq F] {I : FJSInstance O F} {S : Schedule O F}
    {v : O} {κ : F} {γ : ℕ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ (S.removeQueues v κ).length + 1)
    {w₁ w₂ : (Bool ⊕ O) → ℤ} (hv0 : 0 ≤ w₂ (Sum.inr v))
    (P_minus : ArrowWalk (S.reducedDigraph I v).AdjHom sourceNode sinkNode)
    (hw : ∀ x ∈ P_minus.vertices, w₁ x ≤ w₂ x) :
    ∃ Q_plus : ArrowWalk ((S.insertSchedule v κ γ).digraph I).AdjHom sourceNode sinkNode,
      (S.reducedDigraph I v).walkVertexWeight w₁ P_minus ≤
        ((S.insertSchedule v κ γ).digraph I).walkVertexWeight w₂ Q_plus := by
  let q := S.removeQueues v κ
  have hq_len : q.length = (S.removeQueues v κ).length := rfl
  let n := γ - 1
  have hn_eq : n = γ - 1 := rfl
  have hn : n ≤ q.length := by omega
  by_cases hmid : 0 < n ∧ n < q.length
  · rcases hmid with ⟨h0, hlt⟩
    have ham : ((S.insertSchedule v κ γ).digraph I).Adj
        (Sum.inr (q[n - 1]'(by omega))) (Sum.inr v) := by
      refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨κ, _, v, rfl, rfl, ?_⟩)
      simpa [Schedule.queues_insertSchedule, Schedule.insertQueues_self, n, q] using
        isConsecutiveIn_left_take_append_cons_drop v hn h0
    have hmb : ((S.insertSchedule v κ γ).digraph I).Adj
        (Sum.inr v) (Sum.inr (q[n]'hlt)) := by
      refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨κ, v, _, rfl, rfl, ?_⟩)
      simpa [Schedule.queues_insertSchedule, Schedule.insertQueues_self, n, q] using
        isConsecutiveIn_right_take_append_cons_drop v hlt
    have hsub : ∀ x y, (S.reducedDigraph I v).Adj x y →
        (x = Sum.inr (q[n - 1]'(by omega)) ∧ y = Sum.inr (q[n]'hlt)) ∨
          ((S.insertSchedule v κ γ).digraph I).Adj x y := by
      intro x y hadj
      rcases hadj with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
      · exact .inr ((Schedule.digraph_adj _ _ _ _).mpr (.inl hbase))
      · by_cases hk : k = κ
        · subst hk
          rcases isConsecutiveIn_preserved_or_subdivided v n hcon
            with hcon_ins | ⟨_, _, rfl, rfl⟩
          · refine .inr ((Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, a, b, rfl, rfl, ?_⟩))
            simpa [Schedule.queues_insertSchedule, Schedule.insertQueues_self, n, q] using hcon_ins
          · exact .inl ⟨rfl, rfl⟩
        · refine .inr ((Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, a, b, rfl, rfl, ?_⟩))
          simpa [Schedule.queues_insertSchedule, Schedule.insertQueues_of_ne S v γ hk] using hcon
    exact Digraph.exists_arrowWalk_of_subdivide ham hmb hsub P_minus hv0 hw
  · have hle_dig : S.reducedDigraph I v ≤ (S.insertSchedule v κ γ).digraph I := by
      intro x y hadj
      rcases hadj with hbase | ⟨k, a, b, rfl, rfl, hcon⟩
      · exact (Schedule.digraph_adj _ _ _ _).mpr (.inl hbase)
      · by_cases hk : k = κ
        · subst hk
          rcases isConsecutiveIn_preserved_or_subdivided v n hcon
            with hcon_ins | ⟨h0, hlt, _, _⟩
          · refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, a, b, rfl, rfl, ?_⟩)
            simpa [Schedule.queues_insertSchedule, Schedule.insertQueues_self, n, q] using hcon_ins
          · exact (hmid ⟨h0, hlt⟩).elim
        · refine (Schedule.digraph_adj _ _ _ _).mpr (.inr ⟨k, a, b, rfl, rfl, ?_⟩)
          simpa [Schedule.queues_insertSchedule, Schedule.insertQueues_of_ne S v γ hk] using hcon
    refine ⟨Digraph.mapArrowWalkOfLe hle_dig P_minus, ?_⟩
    calc (S.reducedDigraph I v).walkVertexWeight w₁ P_minus
        ≤ (S.reducedDigraph I v).walkVertexWeight w₂ P_minus :=
          (S.reducedDigraph I v).walkVertexWeight_mono_weight P_minus hw
      _ = ((S.insertSchedule v κ γ).digraph I).walkVertexWeight w₂
            (Digraph.mapArrowWalkOfLe hle_dig P_minus) :=
          (Digraph.walkVertexWeight_mapArrowWalkOfLe hle_dig w₂ P_minus).symm

end OperationInsertion

/-! ### Single-operation relocation move carrier -/

section RelocationMoves

/-- Single-operation relocation move removing `op` from its current machine queue and reinserting
it on `machine` at 1-based queue position `pos`. -/
@[ext]
structure RelocationMove (O : Type u) (F : Type v) where
  /-- Operation removed and reinserted. -/
  op : O
  /-- Target machine receiving `op`. -/
  machine : F
  /-- 1-based queue position on `machine` at which `op` is inserted. -/
  pos : ℕ
  deriving DecidableEq

variable {O : Type u} {F : Type v}

/-- Apply a single-operation relocation move `m` to schedule `S`. -/
def Schedule.applyMove [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (m : RelocationMove O F) : Schedule O F :=
  S.insertSchedule m.op m.machine m.pos

/-- Definitional unfolding of `Schedule.applyMove`. -/
lemma Schedule.applyMove_def [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (m : RelocationMove O F) :
    S.applyMove m = S.insertSchedule m.op m.machine m.pos := rfl

/-- Evaluating `Schedule.applyMove` on `RelocationMove.mk` unfolds to `Schedule.insertSchedule`. -/
@[simp] theorem Schedule.applyMove_mk [DecidableEq O] [DecidableEq F] (S : Schedule O F)
    (v : O) (κ : F) (γ : ℕ) :
    S.applyMove ⟨v, κ, γ⟩ = S.insertSchedule v κ γ := rfl

/-- Feasibility characterization of `S.applyMove m` when `m.machine ∈ I.eligible m.op` and
`1 ≤ m.pos ≤ (S.removeQueues m.op m.machine).length + 1`. -/
theorem Schedule.isFeasible_applyMove_iff [DecidableEq O] [DecidableEq F]
    {I : FJSInstance O F} {S : Schedule O F} (hS : S.IsFeasible I) {m : RelocationMove O F}
    (hκ : m.machine ∈ I.eligible m.op) (hγ1 : 1 ≤ m.pos)
    (hγ2 : m.pos ≤ (S.removeQueues m.op m.machine).length + 1) :
    (S.applyMove m).IsFeasible I ↔
      S.lowerGamma I m.op m.machine + 1 ≤ m.pos ∧ m.pos ≤ S.upperGamma I m.op m.machine :=
  S.isFeasible_insertSchedule_iff hS m.op hκ hγ1 hγ2

end RelocationMoves

end Papers.arxiv_2403_16787
