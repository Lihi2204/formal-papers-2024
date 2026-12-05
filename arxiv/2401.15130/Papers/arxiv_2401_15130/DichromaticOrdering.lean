module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Charbit, Stéphan Thomassé,
   "Dichromatic Number and Cycle Inversions", arXiv:2401.15130,
   https://arxiv.org/abs/2401.15130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Papers.arxiv_2401_15130.IncidenceFarkas

/-!
# Dichromatic Number and Forward-Arc Cycle Ordering Characterization

Formalization of Theorem `\label{thm:main}` in Section 2 of Pierre Charbit and Stéphan Thomassé,
"Dichromatic Number and Cycle Inversions" (`arXiv:2401.15130`,
`main.tex`).

For any finite digraph `D` on `V` and integer `k ≥ 1`, `D` admits a `k`-acyclic coloring
(`D.AcyclicColorable k`, equivalently `D.echromaticNumber ≤ k`, partitioning `V` into `k` acyclic
induced subdigraphs, and when `D.IsLoopless`, `D.chromaticNumber ≤ k`) if and only if there exists
a vertex ordering `σ : V ≃ Fin (Fintype.card V)` such that every directed circuit `C` of `D` has
at least `|C| / k` forward arcs with respect to `σ` (stated both in `ℕ` as
`C.length ≤ k * cycleForwardArcCount σ C` and in `ℝ` as `(C.length : ℝ) / k ≤ ...`).

## Main declarations

- `Papers.arxiv_2401_15130.cycleForwardArcCount`,
  `Papers.arxiv_2401_15130.cycleBackwardArcCount`
- `Papers.arxiv_2401_15130.cycleForwardArcCount_add_cycleBackwardArcCount_eq_length`,
  `Papers.arxiv_2401_15130.one_le_cycleForwardArcCount_of_isDirectedCycle`
- `Papers.arxiv_2401_15130.theorem_acyclicColorable_iff_exists_ordering`,
  `Papers.arxiv_2401_15130.theorem_acyclicColorable_iff_exists_ordering_real`,
  `Papers.arxiv_2401_15130.theorem_echromaticNumber_le_iff_exists_ordering`,
  `Papers.arxiv_2401_15130.theorem_chromaticNumber_le_iff_exists_ordering`,
  `Papers.arxiv_2401_15130.theorem_partition_iff_exists_ordering`,
  `Papers.arxiv_2401_15130.theorem_acyclicColorable_iff_exists_ordering_arrowWalk`
- `Papers.arxiv_2401_15130.exists_fin_three_cycTournament_ordering_witness`,
  `Papers.arxiv_2401_15130.exists_boundary_witness_dichromatic_ordering`

## Source correspondence

- `main.tex` (`arXiv:2401.15130`):
  - Theorem `\label{thm:main}` (`main.tex:97-99, 120-138`):
    `theorem_acyclicColorable_iff_exists_ordering`,
    `theorem_acyclicColorable_iff_exists_ordering_real`,
    `theorem_echromaticNumber_le_iff_exists_ordering`,
    `theorem_chromaticNumber_le_iff_exists_ordering`,
    `theorem_partition_iff_exists_ordering`,
    `theorem_acyclicColorable_iff_exists_ordering_arrowWalk`

## Formalization Notes

None for Theorem `\label{thm:main}`. The assumption `1 ≤ k` corresponds to the division `|C| / k`
in `main.tex:98` and interval indices `t ∈ {0, ..., k - 1}` in `main.tex:130`, and `D.IsLoopless`
in the `D.chromaticNumber` variant guards `ENat.toNat ⊤ = 0` on self-loops.
-/

public section

namespace Papers.arxiv_2401_15130

open Finset Function
open scoped Matrix

/-! ### Cycle Forward and Backward Arc Counts -/

section CycleArcCounts

variable {V α : Type*}

/-- The number of forward arcs `(u, v)` along `cycleArcList C` relative to `σ : V → α`, i.e.,
consecutive pairs `(u, v)` around `C` with `σ u < σ v`. -/
@[expose] noncomputable def cycleForwardArcCount [LT α] (σ : V → α) (C : List V) : ℕ :=
  let _ := Classical.propDecidable
  ((cycleArcList C).map fun e ↦ if σ e.1 < σ e.2 then (1 : ℕ) else 0).sum

/-- Definitional unfolding of `cycleForwardArcCount`. -/
lemma cycleForwardArcCount_def [LT α] (σ : V → α) (C : List V) :
    cycleForwardArcCount σ C =
      let _ := Classical.propDecidable
      ((cycleArcList C).map fun e ↦ if σ e.1 < σ e.2 then (1 : ℕ) else 0).sum :=
  rfl

/-- The number of backward arcs `(u, v)` along `cycleArcList C` relative to `σ : V → α`, i.e.,
consecutive pairs `(u, v)` around `C` with `σ v < σ u`. -/
@[expose] noncomputable def cycleBackwardArcCount [LT α] (σ : V → α) (C : List V) : ℕ :=
  let _ := Classical.propDecidable
  ((cycleArcList C).map fun e ↦ if σ e.2 < σ e.1 then (1 : ℕ) else 0).sum

/-- Definitional unfolding of `cycleBackwardArcCount`. -/
lemma cycleBackwardArcCount_def [LT α] (σ : V → α) (C : List V) :
    cycleBackwardArcCount σ C =
      let _ := Classical.propDecidable
      ((cycleArcList C).map fun e ↦ if σ e.2 < σ e.1 then (1 : ℕ) else 0).sum :=
  rfl

@[simp] theorem cycleForwardArcCount_nil [LT α] (σ : V → α) :
    cycleForwardArcCount σ [] = 0 := rfl

@[simp] theorem cycleBackwardArcCount_nil [LT α] (σ : V → α) :
    cycleBackwardArcCount σ [] = 0 := rfl

@[simp] theorem cycleForwardArcCount_singleton [Preorder α] (σ : V → α) (v : V) :
    cycleForwardArcCount σ [v] = 0 := by
  classical
  simp [cycleForwardArcCount_def, cycleArcList_singleton]

@[simp] theorem cycleBackwardArcCount_singleton [Preorder α] (σ : V → α) (v : V) :
    cycleBackwardArcCount σ [v] = 0 := by
  classical
  simp [cycleBackwardArcCount_def, cycleArcList_singleton]

/-- Evaluation of `cycleForwardArcCount σ C` as a `ℕ` list sum when `<` is decidable. -/
theorem cycleForwardArcCount_eq_list_sum [LT α] [DecidableLT α] (σ : V → α) (C : List V) :
    cycleForwardArcCount σ C =
      ((cycleArcList C).map fun e ↦ if σ e.1 < σ e.2 then (1 : ℕ) else 0).sum := by
  rw [cycleForwardArcCount_def]
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  by_cases h : σ e.1 < σ e.2 <;> simp [h]

/-- Evaluation of `cycleBackwardArcCount σ C` as a `ℕ` list sum when `<` is decidable. -/
theorem cycleBackwardArcCount_eq_list_sum [LT α] [DecidableLT α] (σ : V → α) (C : List V) :
    cycleBackwardArcCount σ C =
      ((cycleArcList C).map fun e ↦ if σ e.2 < σ e.1 then (1 : ℕ) else 0).sum := by
  rw [cycleBackwardArcCount_def]
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  by_cases h : σ e.2 < σ e.1 <;> simp [h]

/-- Evaluation of `cycleForwardArcCount σ C` as a real sum over `cycleArcFinset D C`. -/
theorem cycleForwardArcCount_eq_sum_cycleArcFinset [LT α] [DecidableLT α]
    {D : Digraph V} [Fintype (Arc D)] {C : List V} (hC : D.IsDirectedCycle C) (σ : V → α) :
    (cycleForwardArcCount σ C : ℝ) =
      ∑ a ∈ cycleArcFinset D C, if σ a.1.1 < σ a.1.2 then (1 : ℝ) else 0 := by
  rw [sum_cycleArcFinset_eq_list_sum hC fun e ↦ if σ e.1 < σ e.2 then (1 : ℝ) else 0,
    cycleForwardArcCount_eq_list_sum, Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply]
  by_cases h : σ e.1 < σ e.2 <;> simp [h]

/-- Evaluation of `cycleBackwardArcCount σ C` as a real sum over `cycleArcFinset D C`. -/
theorem cycleBackwardArcCount_eq_sum_cycleArcFinset [LT α] [DecidableLT α]
    {D : Digraph V} [Fintype (Arc D)] {C : List V} (hC : D.IsDirectedCycle C) (σ : V → α) :
    (cycleBackwardArcCount σ C : ℝ) =
      ∑ a ∈ cycleArcFinset D C, if σ a.1.2 < σ a.1.1 then (1 : ℝ) else 0 := by
  rw [sum_cycleArcFinset_eq_list_sum hC fun e ↦ if σ e.2 < σ e.1 then (1 : ℝ) else 0,
    cycleBackwardArcCount_eq_list_sum, Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply]
  by_cases h : σ e.2 < σ e.1 <;> simp [h]

private lemma list_sum_indicator_eq_ncard {β : Type*} (l : List β) (hnd : l.Nodup)
    (P : β → Prop) (d : ∀ x, Decidable (P x)) :
    (l.map fun x ↦ @ite ℕ (P x) (d x) 1 0).sum = {x : β | x ∈ l ∧ P x}.ncard := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hset : {x : β | x ∈ a :: t ∧ P x} =
        @ite (Set β) (P a) (d a) (insert a {x : β | x ∈ t ∧ P x})
          {x : β | x ∈ t ∧ P x} := by
      ext x
      by_cases hPa : P a <;> simp only [Set.mem_ofPred_eq, List.mem_cons, hPa]
      · refine ⟨?_, ?_⟩
        · rintro ⟨rfl | hxt, hPx⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem a ⟨hxt, hPx⟩
        · intro hx
          rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxt, hPx⟩
          · exact ⟨.inl rfl, hPa⟩
          · exact ⟨.inr hxt, hPx⟩
      · exact ⟨fun ⟨hx, hPx⟩ ↦ ⟨hx.resolve_left fun h ↦ hPa (h ▸ hPx), hPx⟩,
          fun ⟨hxt, hPx⟩ ↦ ⟨.inr hxt, hPx⟩⟩
    have hnot : a ∉ {x : β | x ∈ t ∧ P x} := fun h ↦ hnd.1 h.1
    have hfin : {x : β | x ∈ t ∧ P x}.Finite :=
      t.finite_toSet.subset fun _ h ↦ h.1
    rw [List.map_cons, List.sum_cons, ih hnd.2, hset]
    by_cases hPa : P a
    · simp only [hPa, ↓reduceIte, Set.ncard_insert_of_notMem hnot hfin]
      omega
    · simp [hPa]

/-- For any duplicate-free arc list `cycleArcList C`, `cycleForwardArcCount σ C` equals the
cardinality of `{e | e ∈ cycleArcList C ∧ σ e.1 < σ e.2}`. -/
theorem cycleForwardArcCount_eq_ncard [LT α] (σ : V → α) {C : List V}
    (hnd : (cycleArcList C).Nodup) :
    cycleForwardArcCount σ C = {e : V × V | e ∈ cycleArcList C ∧ σ e.1 < σ e.2}.ncard := by
  rw [cycleForwardArcCount_def]
  exact list_sum_indicator_eq_ncard (cycleArcList C) hnd (fun e ↦ σ e.1 < σ e.2)
    (fun _ ↦ Classical.propDecidable _)

/-- For any duplicate-free arc list `cycleArcList C`, `cycleBackwardArcCount σ C` equals the
cardinality of `{e | e ∈ cycleArcList C ∧ σ e.2 < σ e.1}`. -/
theorem cycleBackwardArcCount_eq_ncard [LT α] (σ : V → α) {C : List V}
    (hnd : (cycleArcList C).Nodup) :
    cycleBackwardArcCount σ C = {e : V × V | e ∈ cycleArcList C ∧ σ e.2 < σ e.1}.ncard := by
  rw [cycleBackwardArcCount_def]
  exact list_sum_indicator_eq_ncard (cycleArcList C) hnd (fun e ↦ σ e.2 < σ e.1)
    (fun _ ↦ Classical.propDecidable _)

private lemma list_sum_indicator_le_length {β : Type*} (l : List β) (P : β → Prop)
    (d : ∀ x, Decidable (P x)) :
    (l.map fun x ↦ @ite ℕ (P x) (d x) 1 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases h : P a <;> simp [h] <;> omega

/-- The forward arc count of `C` never exceeds `C.length`. -/
theorem cycleForwardArcCount_le_length [LT α] (σ : V → α) (C : List V) :
    cycleForwardArcCount σ C ≤ C.length := by
  rw [cycleForwardArcCount_def, ← length_cycleArcList C]
  exact list_sum_indicator_le_length (cycleArcList C) (fun e ↦ σ e.1 < σ e.2)
    (fun _ ↦ Classical.propDecidable _)

/-- The backward arc count of `C` never exceeds `C.length`. -/
theorem cycleBackwardArcCount_le_length [LT α] (σ : V → α) (C : List V) :
    cycleBackwardArcCount σ C ≤ C.length := by
  rw [cycleBackwardArcCount_def, ← length_cycleArcList C]
  exact list_sum_indicator_le_length (cycleArcList C) (fun e ↦ σ e.2 < σ e.1)
    (fun _ ↦ Classical.propDecidable _)

/-- Reversing the codomain order `Fin n` via `Fin.rev` exchanges `cycleForwardArcCount` and
`cycleBackwardArcCount`. -/
theorem cycleForwardArcCount_finRev {n : ℕ} (σ : V → Fin n) (C : List V) :
    cycleForwardArcCount (Fin.rev ∘ σ) C = cycleBackwardArcCount σ C := by
  rw [cycleForwardArcCount_eq_list_sum, cycleBackwardArcCount_eq_list_sum]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply, Fin.rev_lt_rev]

private lemma cycleArcList_rotate_one (C : List V) :
    cycleArcList (C.rotate 1) = (cycleArcList C).rotate 1 := by
  cases C with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlen_zip : (y :: ys).length = (ys ++ [x]).length := by simp
      have hrot1 : (x :: y :: ys).rotate 1 = (y :: ys) ++ [x] := by
        simp [List.rotate_cons_succ]
      have hrot2 : ((y :: ys) ++ [x]).rotate 1 = (ys ++ [x]) ++ [y] := by
        change (y :: (ys ++ [x])).rotate 1 = (ys ++ [x]) ++ [y]
        simp [List.rotate_cons_succ]
      have hcyc1 : cycleArcList (x :: y :: ys) = (x, y) :: (y :: ys).zip (ys ++ [x]) := by
        simp [cycleArcList_def, List.rotate_cons_succ]
      rw [cycleArcList_def, hrot1, hrot2, List.zip_append hlen_zip, hcyc1,
        List.rotate_cons_succ]
      simp

private lemma cycleArcList_rotate (C : List V) (r : ℕ) :
    cycleArcList (C.rotate r) = (cycleArcList C).rotate r := by
  induction r generalizing C with
  | zero => simp
  | succ r ih =>
    rw [← List.rotate_rotate, cycleArcList_rotate_one, ih, List.rotate_rotate]

/-- Cyclically rotating `C` leaves `cycleForwardArcCount σ C` invariant. -/
@[simp] theorem cycleForwardArcCount_rotate [LT α] (σ : V → α) (C : List V) (r : ℕ) :
    cycleForwardArcCount σ (C.rotate r) = cycleForwardArcCount σ C := by
  have hperm : (cycleArcList (C.rotate r)).Perm (cycleArcList C) := by
    rw [cycleArcList_rotate C r]
    exact List.rotate_perm (cycleArcList C) r
  simp only [cycleForwardArcCount_def]
  exact (hperm.map _).sum_eq

/-- Cyclically rotating `C` leaves `cycleBackwardArcCount σ C` invariant. -/
@[simp] theorem cycleBackwardArcCount_rotate [LT α] (σ : V → α) (C : List V) (r : ℕ) :
    cycleBackwardArcCount σ (C.rotate r) = cycleBackwardArcCount σ C := by
  have hperm : (cycleArcList (C.rotate r)).Perm (cycleArcList C) := by
    rw [cycleArcList_rotate C r]
    exact List.rotate_perm (cycleArcList C) r
  simp only [cycleBackwardArcCount_def]
  exact (hperm.map _).sum_eq

private lemma ne_of_mem_cycleArcList_of_nodup {C : List V} (hnd : C.Nodup) (hlen : 2 ≤ C.length)
    {e : V × V} (he : e ∈ cycleArcList C) : e.1 ≠ e.2 := by
  rw [cycleArcList_def] at he
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he
  have hi_len : i < C.length := by
    rw [List.length_zip, List.length_rotate, min_self] at hi
    exact hi
  have hrot_len : i < (C.rotate 1).length := (List.length_rotate C 1).symm ▸ hi_len
  rw [List.getElem_zip] at hi_eq
  rw [← hi_eq]
  change C[i]'hi_len ≠ (C.rotate 1)[i]'hrot_len
  rw [List.getElem_rotate]
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hidx := congrArg Fin.val (@hinj ⟨i, hi_len⟩
    ⟨(i + 1) % C.length, Nat.mod_lt _ (by omega)⟩ heq)
  dsimp at hidx
  rcases Nat.lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hi_len) with hlt | heq_len
  · rw [Nat.mod_eq_of_lt hlt] at hidx
    omega
  · have hmod : (i + 1) % C.length = 0 := by rw [heq_len, Nat.mod_self]
    rw [hmod] at hidx
    omega

private lemma list_sum_ite_add_ite {β : Type*} (l : List β) (p q : β → Prop)
    (dp : ∀ x, Decidable (p x)) (dq : ∀ x, Decidable (q x)) :
    (l.map fun x ↦ @ite ℕ (p x) (dp x) 1 0).sum +
        (l.map fun x ↦ @ite ℕ (q x) (dq x) 1 0).sum =
      (l.map fun x ↦ @ite ℕ (p x) (dp x) 1 0 + @ite ℕ (q x) (dq x) 1 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- In any loopless digraph `D`, for any directed cycle `C` and injective map `σ : V → α` into a
linear order, forward and backward arc counts along `C` sum to `C.length`. -/
theorem cycleForwardArcCount_add_cycleBackwardArcCount_eq_length [LinearOrder α]
    {D : Digraph V} (hD : D.IsLoopless) {C : List V} (hC : D.IsDirectedCycle C)
    {σ : V → α} (hσ : Function.Injective σ) :
    cycleForwardArcCount σ C + cycleBackwardArcCount σ C = C.length := by
  have hlen : 2 ≤ C.length := hC.two_le_length_of_isLoopless hD
  rw [cycleForwardArcCount_def, cycleBackwardArcCount_def,
    list_sum_ite_add_ite (cycleArcList C) (fun e ↦ σ e.1 < σ e.2) (fun e ↦ σ e.2 < σ e.1)
      (fun _ ↦ Classical.propDecidable _) (fun _ ↦ Classical.propDecidable _)]
  have hones : (cycleArcList C).map (fun e ↦
      @ite ℕ (σ e.1 < σ e.2) (Classical.propDecidable _) 1 0 +
        @ite ℕ (σ e.2 < σ e.1) (Classical.propDecidable _) 1 0) =
      (cycleArcList C).map (fun _ ↦ 1) := by
    refine List.map_congr_left fun e he ↦ ?_
    have hne : e.1 ≠ e.2 := ne_of_mem_cycleArcList_of_nodup hC.nodup hlen he
    rcases lt_or_gt_of_ne (hσ.ne hne) with hlt | hgt
    · have hnot : ¬ (σ e.2 < σ e.1) := lt_asymm hlt
      simp [hlt, hnot]
    · have hnot : ¬ (σ e.1 < σ e.2) := lt_asymm hgt
      simp [hgt, hnot]
  rw [hones]
  simp

/-- In any loopless digraph `D`, every directed cycle `C` has at least one forward arc relative to
any injective ordering `σ : V → Fin n`. -/
theorem one_le_cycleForwardArcCount_of_isDirectedCycle {n : ℕ} {D : Digraph V}
    (hD : D.IsLoopless) {C : List V} (hC : D.IsDirectedCycle C) {σ : V → Fin n}
    (hσ : Function.Injective σ) : 1 ≤ cycleForwardArcCount σ C := by
  by_contra hlt
  have hzero : cycleForwardArcCount σ C = 0 := by omega
  have hsum0 : ((cycleArcList C).map fun e ↦ if σ e.1 < σ e.2 then (1 : ℕ) else 0).sum = 0 := by
    rwa [← cycleForwardArcCount_eq_list_sum]
  have hall_zero : ∀ (l : List (V × V)),
      (l.map fun e ↦ if σ e.1 < σ e.2 then (1 : ℕ) else 0).sum = 0 →
      ∀ e ∈ l, ¬ (σ e.1 < σ e.2) := by
    intro l hl e he
    induction l with
    | nil => simp at he
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl
      rcases List.mem_cons.mp he with rfl | het
      · by_cases h : σ e.1 < σ e.2 <;> simp [h] at hl ⊢
      · exact ih hl.2 het
  have hlen : 2 ≤ C.length := hC.two_le_length_of_isLoopless hD
  have hneg : ∀ e ∈ cycleArcList C, ((σ e.2).1 : ℤ) - ((σ e.1).1 : ℤ) ≤ -1 := fun e he ↦ by
    have hnot := hall_zero (cycleArcList C) hsum0 e he
    have hne : e.1 ≠ e.2 := ne_of_mem_cycleArcList_of_nodup hC.nodup hlen he
    have hback : σ e.2 < σ e.1 := lt_of_le_of_ne (not_lt.mp hnot) (hσ.ne hne).symm
    have := Fin.lt_def.mp hback
    omega
  have hsum_neg : ∀ l : List (V × V),
      (∀ e ∈ l, ((σ e.2).1 : ℤ) - ((σ e.1).1 : ℤ) ≤ -1) →
      (l.map fun e ↦ ((σ e.2).1 : ℤ) - ((σ e.1).1 : ℤ)).sum ≤ -(l.length : ℤ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hl a (List.mem_cons_self ..)
      have ht := ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)
      linarith
  have hsub := sum_sub_cycleArcList C fun v ↦ ((σ v).1 : ℤ)
  have hle := hsum_neg (cycleArcList C) hneg
  rw [length_cycleArcList] at hle
  omega

end CycleArcCounts

/-! ### Main Theorem (`thm:main`): Dichromatic Number via Cyclic Vertex Orderings -/

section MainTheorem

variable {V : Type*}

private lemma exists_equiv_fin_of_injective_rank [Fintype V] (rank : V → ℕ)
    (hrank : Function.Injective rank) :
    ∃ σ : V ≃ Fin (Fintype.card V), ∀ u v : V, σ u < σ v ↔ rank u < rank v := by
  let l : LinearOrder V := @LinearOrder.lift' V ℕ _ rank hrank
  let e := (@Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl).symm
  exact ⟨e.toEquiv, fun u v ↦
    @OrderIso.lt_iff_lt V (Fin (Fintype.card V)) l.toPreorder _ e u v⟩

private lemma sum_ite_int_sub_one_eq {β : Type*} (l : List β) (p : β → Prop)
    (d₁ d₂ : ∀ x, Decidable (p x)) (k : ℤ) :
    (l.map fun x ↦ @ite ℤ (p x) (d₁ x) k 0 - 1).sum =
      k * ((l.map fun x ↦ @ite ℕ (p x) (d₂ x) 1 0).sum : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    by_cases h : p a <;> simp [h] <;> ring

private lemma acyclicColorable_imp_exists_ordering [Fintype V] {D : Digraph V} {k : ℕ}
    (hc : D.AcyclicColorable k) :
    ∃ σ : V ≃ Fin (Fintype.card V), ∀ C : List V, D.IsDirectedCycle C →
      C.length ≤ k * cycleForwardArcCount σ C := by
  classical
  obtain ⟨c, hcol⟩ := hc
  have hD : D.IsLoopless := hcol.isLoopless
  have hτ : ∀ i : Fin k, ∃ τ : (c ⁻¹' {i}) ≃ Fin (Fintype.card (c ⁻¹' {i})),
      ∀ ⦃u v : c ⁻¹' {i}⦄, (D.induce (c ⁻¹' {i})).Adj u v → τ u < τ v :=
    fun i ↦ Digraph.isAcyclic_iff_exists_equiv_fin.mp (hcol i)
  let τ : ∀ i : Fin k, (c ⁻¹' {i}) ≃ Fin (Fintype.card (c ⁻¹' {i})) :=
    fun i ↦ (hτ i).choose
  have hτ_lt : ∀ (i : Fin k) ⦃u v : c ⁻¹' {i}⦄,
      (D.induce (c ⁻¹' {i})).Adj u v → τ i u < τ i v :=
    fun i ↦ (hτ i).choose_spec
  have hτ_eq : ∀ {i j : Fin k} (_hij : i = j) {x : V} (hx : x ∈ c ⁻¹' {i})
      (hx' : x ∈ c ⁻¹' {j}), (τ i ⟨x, hx⟩).1 = (τ j ⟨x, hx'⟩).1 := by
    rintro i _ rfl x hx hx'
    rfl
  let M : ℕ := Fintype.card V + 1
  let rank : V → ℕ := fun v ↦ (c v).1 * M + (τ (c v) ⟨v, rfl⟩).1
  have hrem_lt : ∀ v : V, (τ (c v) ⟨v, rfl⟩).1 < M := fun v ↦ by
    have h1 : (τ (c v) ⟨v, rfl⟩).1 < Fintype.card (c ⁻¹' {c v}) :=
      (τ (c v) ⟨v, rfl⟩).isLt
    have h2 : Fintype.card (c ⁻¹' {c v}) ≤ Fintype.card V :=
      Fintype.card_subtype_le _
    omega
  have hrank_inj : Function.Injective rank := by
    intro u v huv
    rcases lt_trichotomy (c u).1 (c v).1 with hlt | heq | hgt
    · have hru := hrem_lt u
      have h1 : (c u).1 + 1 ≤ (c v).1 := hlt
      have h2 : ((c u).1 + 1) * M ≤ (c v).1 * M := Nat.mul_le_mul_right M h1
      dsimp only [rank] at huv
      nlinarith
    · have hceq : c u = c v := Fin.ext heq
      have hrem : (τ (c u) ⟨u, rfl⟩).1 = (τ (c v) ⟨v, rfl⟩).1 := by
        dsimp only [rank] at huv
        rw [heq] at huv
        omega
      have hτeq : τ (c v) ⟨u, hceq.symm ▸ rfl⟩ = τ (c v) ⟨v, rfl⟩ := by
        apply Fin.ext
        rw [← hτ_eq hceq rfl (hceq.symm ▸ rfl)]
        exact hrem
      exact congrArg Subtype.val ((τ (c v)).injective hτeq)
    · have hrv := hrem_lt v
      have h1 : (c v).1 + 1 ≤ (c u).1 := hgt
      have h2 : ((c v).1 + 1) * M ≤ (c u).1 * M := Nat.mul_le_mul_right M h1
      dsimp only [rank] at huv
      nlinarith
  obtain ⟨σ, hσ_lt⟩ := exists_equiv_fin_of_injective_rank rank hrank_inj
  refine ⟨σ, fun C hC ↦ ?_⟩
  have hback : ∀ {u v : V}, D.Adj u v → σ v < σ u → (c v).1 < (c u).1 := by
    intro u v huv hlt
    rw [hσ_lt] at hlt
    rcases lt_trichotomy (c u).1 (c v).1 with hltc | heqc | hgtc
    · have hru := hrem_lt u
      have h1 : (c u).1 + 1 ≤ (c v).1 := hltc
      have h2 : ((c u).1 + 1) * M ≤ (c v).1 * M := Nat.mul_le_mul_right M h1
      dsimp only [rank] at hlt
      nlinarith
    · have hceq : c u = c v := Fin.ext heqc
      have hinc : (D.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, hceq.symm ▸ rfl⟩ :=
        Digraph.induce_adj.mpr huv
      have hlt_tau : (τ (c u) ⟨u, rfl⟩).1 < (τ (c u) ⟨v, hceq.symm ▸ rfl⟩).1 :=
        hτ_lt (c u) hinc
      have heq_tau : (τ (c u) ⟨v, hceq.symm ▸ rfl⟩).1 = (τ (c v) ⟨v, rfl⟩).1 :=
        hτ_eq hceq (hceq.symm ▸ rfl) rfl
      dsimp only [rank] at hlt
      rw [heqc, ← heq_tau] at hlt
      omega
    · exact hgtc
  have hstep : ∀ e ∈ cycleArcList C,
      ((c e.2).1 : ℤ) - ((c e.1).1 : ℤ) ≤
        (if σ e.1 < σ e.2 then (k : ℤ) else 0) - 1 := by
    intro p hp
    have hadj : D.Adj p.1 p.2 := adj_of_mem_cycleArcList hC hp
    have hne : p.1 ≠ p.2 := hD.ne_of_adj hadj
    by_cases hfwd : σ p.1 < σ p.2
    · have hc2 : ((c p.2).1 : ℤ) ≤ (k : ℤ) - 1 := by
        have := (c p.2).isLt
        omega
      have hc1 : (0 : ℤ) ≤ ((c p.1).1 : ℤ) := Int.natCast_nonneg _
      simp only [hfwd, ↓reduceIte]
      omega
    · have hlt_back : σ p.2 < σ p.1 :=
        lt_of_le_of_ne (not_lt.mp hfwd) (σ.injective.ne hne.symm)
      have hclt : (c p.2).1 < (c p.1).1 := hback hadj hlt_back
      simp only [hfwd, ↓reduceIte]
      omega
  have hsum_le :
      ((cycleArcList C).map fun e ↦ ((c e.2).1 : ℤ) - ((c e.1).1 : ℤ)).sum ≤
        ((cycleArcList C).map fun e ↦
          (if σ e.1 < σ e.2 then (k : ℤ) else 0) - 1).sum :=
    List.sum_le_sum fun e he ↦ hstep e he
  have hzero : ((cycleArcList C).map fun e ↦ ((c e.2).1 : ℤ) - ((c e.1).1 : ℤ)).sum = 0 :=
    sum_sub_cycleArcList C fun v ↦ ((c v).1 : ℤ)
  have hrhs :
      ((cycleArcList C).map fun e ↦ (if σ e.1 < σ e.2 then (k : ℤ) else 0) - 1).sum =
        (k : ℤ) * (cycleForwardArcCount σ C : ℤ) - (C.length : ℤ) := by
    rw [cycleForwardArcCount_def,
      sum_ite_int_sub_one_eq (cycleArcList C) (fun e ↦ σ e.1 < σ e.2) _
        (fun _ ↦ Classical.propDecidable _) (k : ℤ),
      length_cycleArcList]
  rw [hzero, hrhs] at hsum_le
  have hint : (C.length : ℤ) ≤ (k : ℤ) * (cycleForwardArcCount σ C : ℤ) := by linarith
  exact Int.ofNat_le.mp hint

private lemma exists_ordering_imp_acyclicColorable [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hσ : ∃ σ : V ≃ Fin (Fintype.card V),
      ∀ C : List V, D.IsDirectedCycle C → C.length ≤ k * cycleForwardArcCount σ C) :
    D.AcyclicColorable k := by
  classical
  obtain ⟨σ, hcycle⟩ := hσ
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos_int : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (by omega)
  let p : Arc D → ℝ := fun a ↦ (if σ a.1.1 < σ a.1.2 then (1 : ℝ) else 0) - 1 / (k : ℝ)
  have hp : ∀ C : List V, D.IsDirectedCycle C → 0 ≤ ∑ a ∈ cycleArcFinset D C, p a := by
    intro C hC
    have hsum : ∑ a ∈ cycleArcFinset D C, p a =
        (cycleForwardArcCount σ C : ℝ) - (C.length : ℝ) / (k : ℝ) := by
      simp only [p, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        card_cycleArcFinset_of_isDirectedCycle hC,
        ← cycleForwardArcCount_eq_sum_cycleArcFinset hC σ]
      ring
    rw [hsum]
    have hle_real : (C.length : ℝ) ≤ (k : ℝ) * (cycleForwardArcCount σ C : ℝ) := by
      exact_mod_cast hcycle C hC
    rw [sub_nonneg, div_le_iff₀ hk_pos_real, mul_comm]
    exact hle_real
  obtain ⟨z, hz⟩ := (proposition_cycle_iff_potential D p).mp hp
  let m : V → ℤ := fun v ↦ Int.floor ((k : ℝ) * z v)
  let q : V → ℤ := fun v ↦ m v / (k : ℤ)
  let c : V → Fin k := fun v ↦
    ⟨(m v % (k : ℤ)).toNat, by
      have hmod_nonneg : 0 ≤ m v % (k : ℤ) := Int.emod_nonneg (m v) hk_pos_int.ne'
      have hmod_lt : m v % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos (m v) hk_pos_int
      omega⟩
  refine ⟨c, fun t ↦ ?_⟩
  have hdecom : ∀ v : V, (k : ℝ) * (q v : ℝ) + ((c v).1 : ℝ) ≤ (k : ℝ) * z v ∧
      (k : ℝ) * z v < (k : ℝ) * (q v : ℝ) + ((c v).1 : ℝ) + 1 := by
    intro v
    have hmod_nonneg : 0 ≤ m v % (k : ℤ) := Int.emod_nonneg (m v) hk_pos_int.ne'
    have hdiv_mod : (k : ℤ) * q v + ((c v).1 : ℤ) = m v := by
      have hcval : ((c v).1 : ℤ) = m v % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      rw [hcval]
      exact Int.mul_ediv_add_emod (m v) (k : ℤ)
    have hcast : (k : ℝ) * (q v : ℝ) + ((c v).1 : ℝ) = (m v : ℝ) := by
      exact_mod_cast hdiv_mod
    rw [hcast]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  let R (u v : c ⁻¹' {t}) : Prop := q v.1 < q u.1 ∨ (q v.1 = q u.1 ∧ σ u.1 < σ v.1)
  have hR_trans : ∀ ⦃u v w : c ⁻¹' {t}⦄, R u v → R v w → R u w := by
    intro u v w huv hvw
    rcases huv with hlt1 | ⟨heq1, hσ1⟩ <;> rcases hvw with hlt2 | ⟨heq2, hσ2⟩
    · exact .inl (hlt2.trans hlt1)
    · exact .inl (heq2 ▸ hlt1)
    · exact .inl (heq1 ▸ hlt2)
    · exact .inr ⟨heq2.trans heq1, hσ1.trans hσ2⟩
  have hR_irrefl : ∀ u : c ⁻¹' {t}, ¬ R u u := by
    intro u hu
    rcases hu with hlt | ⟨_, hσ⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ hσ
  have hstep : ∀ ⦃u v : c ⁻¹' {t}⦄, (D.induce (c ⁻¹' {t})).Adj u v → R u v := by
    intro u v huv
    have hadj : D.Adj u.1 v.1 := Digraph.induce_adj.mp huv
    have hc_u : c u.1 = t := u.2
    have hc_v : c v.1 = t := v.2
    have hza := hz ⟨(u.1, v.1), hadj⟩
    rw [transpose_mulVec_incidenceMatrix_apply] at hza
    have hpot : (k : ℝ) * z v.1 - (k : ℝ) * z u.1 ≤
        (if σ u.1 < σ v.1 then (k : ℝ) else 0) - 1 := by
      have hkza : (k : ℝ) * (z v.1 - z u.1) ≤ (k : ℝ) * p ⟨(u.1, v.1), hadj⟩ :=
        mul_le_mul_of_nonneg_left hza hk_pos_real.le
      have hrhs_eq : (k : ℝ) * p ⟨(u.1, v.1), hadj⟩ =
          (if σ u.1 < σ v.1 then (k : ℝ) else 0) - 1 := by
        simp only [p, mul_sub, mul_one_div, div_self hk_pos_real.ne']
        split_ifs <;> simp
      linarith
    have hu_bnd := hdecom u.1
    have hv_bnd := hdecom v.1
    have hcval_eq : ((c u.1).1 : ℝ) = ((c v.1).1 : ℝ) := by
      rw [hc_u, hc_v]
    have hdiff_lt : (k : ℝ) * ((q v.1 : ℝ) - (q u.1 : ℝ)) - 1 <
        (k : ℝ) * z v.1 - (k : ℝ) * z u.1 := by
      linarith
    have hrhs_le : (if σ u.1 < σ v.1 then (k : ℝ) else 0) - 1 ≤ (k : ℝ) - 1 := by
      split_ifs <;> linarith
    have hq_lt : (k : ℝ) * ((q v.1 : ℝ) - (q u.1 : ℝ)) < (k : ℝ) := by linarith
    have hq_diff_lt : (q v.1 : ℝ) - (q u.1 : ℝ) < 1 := by
      have : (k : ℝ) * ((q v.1 : ℝ) - (q u.1 : ℝ)) < (k : ℝ) * 1 := by simpa using hq_lt
      exact lt_of_mul_lt_mul_left this hk_pos_real.le
    have hq_le : q v.1 ≤ q u.1 := by
      have : ((q v.1 - q u.1 : ℤ) : ℝ) < (1 : ℤ) := by simpa using hq_diff_lt
      have : q v.1 - q u.1 < 1 := Int.cast_lt.mp this
      omega
    rcases lt_or_eq_of_le hq_le with hlt | heq
    · exact .inl hlt
    · refine .inr ⟨heq, ?_⟩
      have hdiff_gt : -1 < (k : ℝ) * z v.1 - (k : ℝ) * z u.1 := by
        rw [heq, sub_self, mul_zero, zero_sub] at hdiff_lt
        exact hdiff_lt
      have hif_pos : 0 < if σ u.1 < σ v.1 then (k : ℝ) else 0 := by linarith
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hif_pos
      exact lt_irrefl (0 : ℝ) hif_pos
  have htrans : ∀ ⦃u v : c ⁻¹' {t}⦄, Relation.TransGen (D.induce (c ⁻¹' {t})).Adj u v → R u v := by
    intro u v huv
    induction huv with
    | single hadj => exact hstep hadj
    | tail _ hadj ih => exact hR_trans ih (hstep hadj)
  exact fun v hv ↦ hR_irrefl v (htrans hv)

/-- **Theorem (`thm:main`, Charbit–Thomassé)**: a finite digraph `D` is `k`-acyclically colorable
(`k ≥ 1`) if and only if there exists a vertex ordering `σ : V ≃ Fin (Fintype.card V)` such that
every directed circuit `C` has `C.length ≤ k * cycleForwardArcCount σ C`. -/
theorem theorem_acyclicColorable_iff_exists_ordering [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    D.AcyclicColorable k ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ C : List V, D.IsDirectedCycle C →
        C.length ≤ k * cycleForwardArcCount σ C :=
  ⟨acyclicColorable_imp_exists_ordering, exists_ordering_imp_acyclicColorable hk⟩

/-- Real-division phrasing of `theorem_acyclicColorable_iff_exists_ordering`, matching
`main.tex:98`: at least `|C| / k` forward arcs on every directed circuit `C`. -/
theorem theorem_acyclicColorable_iff_exists_ordering_real [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    D.AcyclicColorable k ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ C : List V, D.IsDirectedCycle C →
        (C.length : ℝ) / k ≤ cycleForwardArcCount σ C := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [theorem_acyclicColorable_iff_exists_ordering D hk]
  refine exists_congr fun σ ↦ forall_congr' fun C ↦ imp_congr_right fun _ ↦ ?_
  rw [div_le_iff₀ hk_pos, mul_comm]
  exact_mod_cast Iff.rfl

/-- Extended dichromatic-number characterization corresponding to
`theorem_acyclicColorable_iff_exists_ordering`. -/
theorem theorem_echromaticNumber_le_iff_exists_ordering [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    D.echromaticNumber ≤ k ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ C : List V, D.IsDirectedCycle C →
        C.length ≤ k * cycleForwardArcCount σ C :=
  Digraph.echromaticNumber_le_iff_acyclicColorable.trans
    (theorem_acyclicColorable_iff_exists_ordering D hk)

/-- Finite dichromatic-number characterization for finite loopless digraphs. -/
theorem theorem_chromaticNumber_le_iff_exists_ordering [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k) :
    D.chromaticNumber ≤ k ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ C : List V, D.IsDirectedCycle C →
        C.length ≤ k * cycleForwardArcCount σ C :=
  (Digraph.chromaticNumber_le_iff_acyclicColorable hD).trans
    (theorem_acyclicColorable_iff_exists_ordering D hk)

/-- Acyclic-partition phrasing of `theorem_acyclicColorable_iff_exists_ordering`, matching
`main.tex:98`. -/
theorem theorem_partition_iff_exists_ordering [Fintype V] (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) :
    (∃ P : Fin k → Set V, Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i, (D.induce (P i)).IsAcyclic) ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ C : List V, D.IsDirectedCycle C →
        C.length ≤ k * cycleForwardArcCount σ C := by
  have hpart :
      (∃ P : Fin k → Set V, Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
        ∀ i, (D.induce (P i)).IsAcyclic) ↔ D.AcyclicColorable k := by
    constructor
    · rintro ⟨P, hdisj, hcov, hacyc⟩
      have hex : ∀ v : V, ∃ i : Fin k, v ∈ P i :=
        fun v ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
      let c : V → Fin k := fun v ↦ (hex v).choose
      have hcmem : ∀ v : V, v ∈ P (c v) := fun v ↦ (hex v).choose_spec
      have hpre : ∀ i : Fin k, c ⁻¹' {i} = P i := fun i ↦ Set.ext fun v ↦
        ⟨fun h ↦ h ▸ hcmem v, fun hv ↦ by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hcmem v) hv⟩
      exact ⟨c, fun i ↦ (hpre i).symm ▸ hacyc i⟩
    · rintro ⟨c, hc⟩
      exact ⟨fun i ↦ c ⁻¹' {i}, fun i j hij ↦
        Set.disjoint_left.mpr fun v hvi hvj ↦ hij (hvi.symm.trans hvj), by ext v; simp, hc⟩
  exact hpart.trans (theorem_acyclicColorable_iff_exists_ordering D hk)

/-- `TauCeti.ArrowWalk.IsCycle` formulation of `theorem_acyclicColorable_iff_exists_ordering`. -/
theorem theorem_acyclicColorable_iff_exists_ordering_arrowWalk [Fintype V] (D : Digraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    D.AcyclicColorable k ↔
      ∃ σ : V ≃ Fin (Fintype.card V), ∀ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
        c.IsCycle →
          c.length ≤ k * (c.arrows.countP fun a ↦ decide (σ a.1 < σ a.2.1)) := by
  rw [theorem_acyclicColorable_iff_exists_ordering D hk]
  refine exists_congr fun σ ↦ ?_
  have hcount : ∀ {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle),
      (c.arrows.countP fun a ↦ decide (σ a.1 < σ a.2.1)) =
        cycleForwardArcCount σ c.vertices.dropLast ∧
      c.length = c.vertices.dropLast.length := by
    intro v c hc
    have hmap := arrows_map_eq_cycleArcList_dropLast hc
    have hlen_arrows : c.arrows.length = c.length := TauCeti.ArrowWalk.length_arrows c
    have hlen_drop : c.length = c.vertices.dropLast.length := by
      rw [← hlen_arrows, ← List.length_map (fun a : Σ x y, D.AdjHom x y ↦ (a.1, a.2.1)), hmap,
        length_cycleArcList]
    refine ⟨?_, hlen_drop⟩
    have haux : ∀ (l₁ : List (Σ x y, D.AdjHom x y)) (l₂ : List (V × V)),
        l₁.map (fun a ↦ (a.1, a.2.1)) = l₂ →
        (l₁.countP fun a ↦ decide (σ a.1 < σ a.2.1)) =
          (l₂.map fun e ↦ if σ e.1 < σ e.2 then (1 : ℕ) else 0).sum := by
      intro l₁ l₂ h
      subst h
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons]
        by_cases hlt : σ a.1 < σ a.2.1
        · simp [hlt, ih, add_comm]
        · simp [hlt, ih]
    exact (haux c.arrows (cycleArcList c.vertices.dropLast) hmap).trans
      (cycleForwardArcCount_eq_list_sum σ c.vertices.dropLast).symm
  constructor
  · intro h v c hc
    obtain ⟨hcnt, hlen⟩ := hcount hc
    rw [hcnt, hlen]
    exact h c.vertices.dropLast (isDirectedCycle_dropLast_of_isCycle hc)
  · intro h C hC
    obtain ⟨v, c, hc, rfl⟩ := exists_isCycle_of_isDirectedCycle hC
    obtain ⟨hcnt, hlen⟩ := hcount hc
    rw [← hlen, ← hcnt]
    exact h v c hc

end MainTheorem

/-! ### Non-Vacuity and Sharpness Boundary Witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness on `Digraph.cycTournamentFinThree`: the cyclic 3-tournament
satisfies `chromaticNumber = 2` (ordering `id` realizes `|C| ≤ 2 * cycleForwardArcCount id C` for
every directed cycle) and fails `k = 1` (every permutation `σ : Fin 3 ≃ Fin 3` leaves at least one
directed cycle with fewer than `C.length` forward arcs). -/
theorem exists_fin_three_cycTournament_ordering_witness :
    Digraph.cycTournamentFinThree.AcyclicColorable 2 ∧
      (∀ C : List (Fin 3), Digraph.cycTournamentFinThree.IsDirectedCycle C →
        C.length ≤ 2 * cycleForwardArcCount (Equiv.refl (Fin 3)) C) ∧
      ¬ Digraph.cycTournamentFinThree.AcyclicColorable 1 ∧
      (∀ σ : Fin 3 ≃ Fin 3, ∃ C : List (Fin 3),
        Digraph.cycTournamentFinThree.IsDirectedCycle C ∧
          ¬ C.length ≤ 1 * cycleForwardArcCount σ C) := by
  have hcol2 : Digraph.cycTournamentFinThree.AcyclicColorable 2 :=
    Digraph.echromaticNumber_le_iff_acyclicColorable.mp
      (by simp [Digraph.echromaticNumber_cycTournamentFinThree])
  have hnot1 : ¬ Digraph.cycTournamentFinThree.AcyclicColorable 1 := by
    rw [← Digraph.echromaticNumber_le_iff_acyclicColorable,
      Digraph.echromaticNumber_cycTournamentFinThree]
    norm_num
  have hloop := Digraph.isTournament_cycTournamentFinThree.isLoopless
  have hid : ∀ C : List (Fin 3), Digraph.cycTournamentFinThree.IsDirectedCycle C →
      C.length ≤ 2 * cycleForwardArcCount (Equiv.refl (Fin 3)) C := by
    intro C hC
    have hc_nodup : C.Nodup := hC.nodup
    have hlen_le : C.length ≤ 3 := by
      simpa using hc_nodup.length_le_card
    have hc_fwd : 1 ≤ cycleForwardArcCount (Equiv.refl (Fin 3)) C :=
      one_le_cycleForwardArcCount_of_isDirectedCycle hloop hC (Equiv.refl (Fin 3)).injective
    rcases Nat.lt_or_eq_of_le hlen_le with hlen2 | hlen3
    · have : C.length = 2 := by
        have := hC.two_le_length_of_isLoopless hloop
        omega
      omega
    · have hmem_all : ∀ x : Fin 3, x ∈ C := by
        have hcard : C.toFinset.card = 3 := by
          rw [List.toFinset_card_of_nodup hc_nodup, hlen3]
        have huniv : C.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard)
        intro x
        have hx : x ∈ C.toFinset := huniv.symm ▸ Finset.mem_univ x
        exact List.mem_toFinset.mp hx
      obtain ⟨i, hi, hi0⟩ := List.getElem_of_mem (hmem_all 0)
      have hr : (C.rotate i).head? = some 0 := by
        have hmod : i % C.length = i := Nat.mod_eq_of_lt hi
        rw [List.head?_eq_some_head (by simpa using hC.ne_nil),
          List.head_eq_getElem_zero, List.getElem_rotate, Nat.zero_add]
        simp_rw [hmod]
        exact congrArg some hi0
      have hCr : Digraph.cycTournamentFinThree.IsDirectedCycle (C.rotate i) := hC.rotate i
      have hC_eq : C.rotate i = [0, 1, 2] := by
        cases hCr_list : C.rotate i with
        | nil => simp [hCr_list] at hr
        | cons a t =>
          cases t with
          | nil =>
            have hlenr : (C.rotate i).length = 3 := by simpa using hlen3
            simp [hCr_list] at hlenr
          | cons b t' =>
            cases t' with
            | nil =>
              have hlenr : (C.rotate i).length = 3 := by simpa using hlen3
              simp [hCr_list] at hlenr
            | cons c t'' =>
              cases t'' with
              | cons _ _ =>
                have hlenr : (C.rotate i).length = 3 := by simpa using hlen3
                simp [hCr_list] at hlenr
              | nil =>
                have ha : a = 0 := by simpa [hCr_list] using hr
                subst ha
                have hchain := hCr.isChain
                rw [hCr_list, List.isChain_cons_cons, List.isChain_cons_cons] at hchain
                have hb : b = 1 := by
                  have h0b := hchain.1
                  fin_cases b <;> simp_all [Digraph.cycTournamentFinThree_adj]
                subst hb
                have hc : c = 2 := by
                  have h1c := hchain.2.1
                  fin_cases c <;> simp_all [Digraph.cycTournamentFinThree_adj]
                subst hc
                rfl
      have hfwd2 : cycleForwardArcCount (Equiv.refl (Fin 3)) C = 2 := by
        rw [← cycleForwardArcCount_rotate (Equiv.refl (Fin 3)) C i, hC_eq,
          cycleForwardArcCount_eq_list_sum, cycleArcList_triple]
        decide
      omega
  refine ⟨hcol2, hid, hnot1, fun σ ↦ ?_⟩
  by_contra hok
  push Not at hok
  let τ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := σ.trans (finCongr (Fintype.card_fin 3).symm)
  have hcnt_eq : ∀ C : List (Fin 3),
      cycleForwardArcCount τ C = cycleForwardArcCount σ C := fun C ↦ by
    rw [cycleForwardArcCount_eq_list_sum, cycleForwardArcCount_eq_list_sum]
    refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
    have hiff : τ e.1 < τ e.2 ↔ σ e.1 < σ e.2 := by
      simp only [τ, Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
    simp only [hiff]
  exact hnot1 ((theorem_acyclicColorable_iff_exists_ordering Digraph.cycTournamentFinThree
    (le_refl 1)).mpr ⟨τ, fun C hC ↦ by rw [hcnt_eq]; exact hok C hC⟩)

/-- Boundary sharpness witnesses for `theorem_acyclicColorable_iff_exists_ordering` and
`theorem_chromaticNumber_le_iff_exists_ordering`:
1. at `k = 0`, the empty digraph on `Fin 1` satisfies the multiplicative cycle inequality vacuously
   while failing `AcyclicColorable 0` (justifying `1 ≤ k`);
2. on the self-loop `(⊤ : Digraph (Fin 1))`, `chromaticNumber = 0 ≤ 1` because
   `echromaticNumber = ⊤` (`ENat.toNat ⊤ = 0`), while `¬ AcyclicColorable 1` and the 1-cycle `[0]`
   violates `1 ≤ 1 * 0` (justifying `D.IsLoopless` in the `chromaticNumber` characterization). -/
theorem exists_boundary_witness_dichromatic_ordering :
    (¬ (⊥ : Digraph (Fin 1)).AcyclicColorable 0 ∧
      ∃ σ : Fin 1 ≃ Fin (Fintype.card (Fin 1)),
        ∀ C : List (Fin 1), (⊥ : Digraph (Fin 1)).IsDirectedCycle C →
          C.length ≤ 0 * cycleForwardArcCount σ C) ∧
      ((⊤ : Digraph (Fin 1)).chromaticNumber ≤ 1 ∧
        ¬ (⊤ : Digraph (Fin 1)).AcyclicColorable 1 ∧
        ∀ σ : Fin 1 ≃ Fin (Fintype.card (Fin 1)),
          ∃ C : List (Fin 1), (⊤ : Digraph (Fin 1)).IsDirectedCycle C ∧
            ¬ C.length ≤ 1 * cycleForwardArcCount σ C) := by
  refine ⟨⟨?_, ⟨Equiv.refl (Fin 1), fun C hC ↦ ?_⟩⟩, ⟨?_, ?_, fun σ ↦ ⟨[0], ?_, ?_⟩⟩⟩
  · simp [Digraph.acyclicColorable_zero_iff]
  · cases C with
    | nil => exact absurd rfl hC.ne_nil
    | cons v t =>
      cases t with
      | nil => exact False.elim hC.adj_getLast_head
      | cons w _ => exact False.elim (List.isChain_cons_cons.mp hC.isChain).1
  · have htop : (⊤ : Digraph (Fin 1)).echromaticNumber = ⊤ := by
      by_contra hne
      exact (Digraph.acyclicColorable_chromaticNumber_of_ne_top hne).isLoopless 0 trivial
    simp [Digraph.chromaticNumber_def, htop]
  · intro h
    exact h.isLoopless 0 trivial
  · exact ⟨by decide, by decide, by simp, trivial⟩
  · simp

end Witnesses

end Papers.arxiv_2401_15130
