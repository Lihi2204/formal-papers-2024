module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19249.DynamicLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate exact bitvector static and dynamic filters over
arbitrary universes `Fin u` (and specializes to `u = 8, n = 2`) to prove unconditional joint
satisfiability of all hypotheses of the headline theorems in `Papers.arxiv_2412_19249`.

## Main definitions

* `Papers.arxiv_2412_19249.exactStaticFilter`: exact `u`-bit static filter representing every
  dataset `S ⊆ [u]` with zero initialization failure and zero false negatives/positives.
* `Papers.arxiv_2412_19249.exactDynamicFilter`: exact `u`-bit dynamic filter supporting all
  `(u, n)`-sequences with zero failure and zero false negatives/positives.

## Main results

* `Papers.arxiv_2412_19249.exactStaticFilter_isNStatic`:
  `exactStaticFilter u ∈ F_static(u, n, 0, 0)`.
* `Papers.arxiv_2412_19249.exactDynamicFilter_isDynamicFilter`:
  `exactDynamicFilter u ∈ F_dynamic(u, n, 0, 0)`.
* `Papers.arxiv_2412_19249.nonvacuity_staticLowerBound`: concrete non-degenerate witness
  (`u = 8, n = 2, pFail = 0, epsNeg = 1 / 4, α = 2`) jointly satisfying all hypotheses of
  `nStaticFilter_space_ineq` and `nStaticFilter_space_lower_bound`.
* `Papers.arxiv_2412_19249.nonvacuity_dynamicLowerBound`: concrete non-degenerate witness
  (`u = 8, n = 2, pFail = 0, epsPos = 1 / 4`) jointly satisfying all hypotheses of
  `dynamicFilter_space_lower_bound` and `IsReachWitnessBased`.
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib

/-- Exact `u`-bit static filter over universe `Fin u`: stores the characteristic vector of `S`. -/
@[expose] def exactStaticFilter (u : ℕ) : StaticFilter u where
  randLen := 0
  space := u
  init _ S := some fun x ↦ decide (x ∈ S)
  query _ M x :=
    match M with
    | none => false
    | some m => m x

/-- `exactStaticFilter u` belongs to `F_static(u, n, pFail, epsNeg)` for all `pFail, epsNeg ≥ 0`. -/
theorem exactStaticFilter_isNStatic (u n : ℕ) {pFail epsNeg : ℝ}
    (hp : 0 ≤ pFail) (he : 0 ≤ epsNeg) :
    (exactStaticFilter u).IsNStatic n pFail epsNeg := by
  refine ⟨hp, he, ?_, ?_, ?_⟩
  · intro S _
    have hzero : unifProb (fun r ↦ (exactStaticFilter u).init r S = none) = 0 := by
      rw [unifProb_eq_zero_iff]
      intro r h
      simp [exactStaticFilter] at h
    linarith
  · intro S _ x hx
    refine (condProb_le_iff _ _ _).mpr ?_
    have hzero : unifProb (fun r ↦ (exactStaticFilter u).query r
          ((exactStaticFilter u).init r S) x = false ∧
          (exactStaticFilter u).init r S ≠ none) = 0 := by
      rw [unifProb_eq_zero_iff]
      intro r ⟨hq, _⟩
      simp [exactStaticFilter, hx] at hq
    rw [hzero]
    exact mul_nonneg he (unifProb_nonneg _)
  · intro S _ r x hcond
    rcases hcond with hx | hnone
    · simp [exactStaticFilter, hx]
    · simp [exactStaticFilter] at hnone

/-- Exact `u`-bit dynamic filter over universe `Fin u`: maintains the exact characteristic vector
of the current dataset. -/
@[expose] def exactDynamicFilter (u : ℕ) : DynamicFilter u where
  randLen := 0
  space := u
  init _ := some fun _ ↦ false
  ins _ M x := M.map fun m y ↦ if y = x then true else m y
  del _ M x := M.map fun m y ↦ if y = x then false else m y
  query _ M x :=
    match M with
    | none => (none, true)
    | some m => (some m, m x)

private theorem exactDynamicFilter_stateAfter {u : ℕ}
    (r : BitString (exactDynamicFilter u).randLen) {ops : List (Op u)}
    (hhead : ops.head? = some .init) :
    (exactDynamicFilter u).stateAfter r ops =
      (some fun x : Fin u ↦ decide (x ∈ datasetAfter ops) :
        Option (BitString (exactDynamicFilter u).space)) := by
  cases ops with
  | nil => simp at hhead
  | cons o rest =>
    have ho : o = .init := Option.some.inj hhead
    subst ho
    suffices h : ∀ (S : Finset (Fin u)) (l : List (Op u)),
        (exactDynamicFilter u).stateAfterFrom r
            (some fun x : Fin u ↦ decide (x ∈ S)) l =
          (some fun x : Fin u ↦ decide (x ∈ datasetAfterFrom S l) :
            Option (BitString (exactDynamicFilter u).space)) by
      rw [DynamicFilter.stateAfter_cons_init, datasetAfter_cons_init,
        datasetAfter_eq_datasetAfterFrom]
      have h0 : (exactDynamicFilter u).init r =
          (some fun x : Fin u ↦ decide (x ∈ (∅ : Finset (Fin u))) :
            Option (BitString (exactDynamicFilter u).space)) := by
        simp [exactDynamicFilter]
      rw [h0]
      exact h ∅ rest
    intro S l
    induction l generalizing S with
    | nil => rfl
    | cons op xs ih =>
      cases op with
      | init =>
        rw [DynamicFilter.stateAfterFrom_cons, DynamicFilter.stepState_init,
          datasetAfterFrom_cons, stepDataset_init]
        have h0 : (exactDynamicFilter u).init r =
            (some fun x : Fin u ↦ decide (x ∈ (∅ : Finset (Fin u))) :
              Option (BitString (exactDynamicFilter u).space)) := by
          simp [exactDynamicFilter]
        rw [h0]
        exact ih ∅
      | insert y =>
        rw [DynamicFilter.stateAfterFrom_cons, DynamicFilter.stepState_insert,
          datasetAfterFrom_cons, stepDataset_insert]
        have hstep : (exactDynamicFilter u).ins r
              (some fun x : Fin u ↦ decide (x ∈ S)) y =
            (some fun x : Fin u ↦ decide (x ∈ insert y S) :
              Option (BitString (exactDynamicFilter u).space)) := by
          simp only [exactDynamicFilter, Option.map_some, Option.some.injEq]
          funext x
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hstep]
        exact ih (insert y S)
      | delete y =>
        rw [DynamicFilter.stateAfterFrom_cons, DynamicFilter.stepState_delete,
          datasetAfterFrom_cons, stepDataset_delete]
        have hstep : (exactDynamicFilter u).del r
              (some fun x : Fin u ↦ decide (x ∈ S)) y =
            (some fun x : Fin u ↦ decide (x ∈ S.erase y) :
              Option (BitString (exactDynamicFilter u).space)) := by
          simp only [exactDynamicFilter, Option.map_some, Option.some.injEq]
          funext x
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hstep]
        exact ih (S.erase y)
      | query y =>
        exact ih S

/-- `exactDynamicFilter u` belongs to `F_dynamic(u, n, pFail, epsPos)` for all
`pFail, epsPos ≥ 0`. -/
theorem exactDynamicFilter_isDynamicFilter (u n : ℕ) {pFail epsPos : ℝ}
    (hp : 0 ≤ pFail) (he : 0 ≤ epsPos) :
    (exactDynamicFilter u).IsDynamicFilter n pFail epsPos := by
  rw [DynamicFilter.isDynamicFilter_iff]
  refine ⟨hp, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ops _ t hop r
    rw [(exactDynamicFilter u).stateAt_eq_stepState r hop, DynamicFilter.stepState_init]
    simp [exactDynamicFilter]
  · intro ops _ t op hop hne r hprev
    rw [(exactDynamicFilter u).stateAt_eq_stepState r hop, hprev]
    cases op with
    | init => exact absurd rfl hne
    | insert _ => rfl
    | delete _ => rfl
    | query _ => rfl
  · intro ops hops t x _
    refine (condProb_le_iff _ _ _).mpr ?_
    have hzero : unifProb (fun r ↦ (exactDynamicFilter u).stateAt r ops t = none ∧
        (exactDynamicFilter u).stateBefore r ops t ≠ none) = 0 := by
      rw [unifProb_eq_zero_iff]
      intro r ⟨hfin, _⟩
      rw [DynamicFilter.stateAt_eq_stateAfter_take,
        exactDynamicFilter_stateAfter r (hops.take_succ t).head_init] at hfin
      exact nomatch hfin
    rw [hzero]
    exact mul_nonneg hp (unifProb_nonneg _)
  · intro ops hops t x _
    refine (condProb_le_iff _ _ _).mpr ?_
    have hzero : unifProb (fun r ↦ (exactDynamicFilter u).stateAt r ops t = none ∧
        (exactDynamicFilter u).stateBefore r ops t ≠ none) = 0 := by
      rw [unifProb_eq_zero_iff]
      intro r ⟨hfin, _⟩
      rw [DynamicFilter.stateAt_eq_stateAfter_take,
        exactDynamicFilter_stateAfter r (hops.take_succ t).head_init] at hfin
      exact nomatch hfin
    rw [hzero]
    exact mul_nonneg hp (unifProb_nonneg _)
  · intro ops hops t x _ r _
    rw [DynamicFilter.stateAt_eq_stateAfter_take,
      exactDynamicFilter_stateAfter r (hops.take_succ t).head_init]
    exact Option.some_ne_none _
  · intro ops hops t x hop r hcond
    cases t with
    | zero =>
      have h0 := hops.getElem?_zero
      rw [h0] at hop
      exact nomatch hop
    | succ t' =>
      have hst := exactDynamicFilter_stateAfter r (hops.take_succ t').head_init
      have hds : datasetAt ops (t' + 1) = datasetBefore ops (t' + 1) := by
        rw [datasetAt_eq_stepDataset hop, stepDataset_query]
      rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take, hst]
      rcases hcond with hx | hnone
      · rw [hds, datasetBefore_eq_datasetAfter_take] at hx
        simp [exactDynamicFilter, hx]
      · rw [DynamicFilter.stateBefore_eq_stateAfter_take, hst] at hnone
        exact nomatch hnone
  · intro ops hops t x hop hx
    refine (condProb_le_iff _ _ _).mpr ?_
    cases t with
    | zero =>
      have h0 := hops.getElem?_zero
      rw [h0] at hop
      exact nomatch hop
    | succ t' =>
      have hzero : unifProb (fun r ↦ (exactDynamicFilter u).queryAnsAt r ops (t' + 1) x = true ∧
          (exactDynamicFilter u).stateBefore r ops (t' + 1) ≠ none) = 0 := by
        rw [unifProb_eq_zero_iff]
        intro r ⟨hq, _⟩
        have hst := exactDynamicFilter_stateAfter r (hops.take_succ t').head_init
        have hds : datasetAt ops (t' + 1) = datasetBefore ops (t' + 1) := by
          rw [datasetAt_eq_stepDataset hop, stepDataset_query]
        rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take, hst] at hq
        simp only [exactDynamicFilter, decide_eq_true_eq] at hq
        exact hx (hds ▸ hq)
      rw [hzero]
      exact mul_nonneg he (unifProb_nonneg _)

/-- Joint non-vacuity witness for `nStaticFilter_space_ineq` and `nStaticFilter_space_lower_bound`
on a concrete non-degenerate intended-domain instance (`u = 8, n = 2, pFail = 0, epsNeg = 1 / 4`,
`α = 2`). -/
theorem nonvacuity_staticLowerBound :
    ∃ F : StaticFilter 8,
      F.IsNStatic 2 0 (1 / 4 : ℝ) ∧
      (1 : ℝ) < 2 ∧
      (1 / 4 : ℝ) ≤ 1 - 1 / (2 : ℝ) ∧
      2 * 2 ≤ 8 ∧
      (0 : ℝ) ≤ 1 / (1 + (2 : ℝ) * (1 / 4 : ℝ)) - (2 : ℝ) ^ (-(2 : ℤ)) ∧
      F.space = 8 := by
  refine ⟨exactStaticFilter 8, exactStaticFilter_isNStatic 8 2 le_rfl (by norm_num),
    by norm_num, by norm_num, by omega, by norm_num, rfl⟩

/-- Joint non-vacuity witness for `dynamicFilter_space_lower_bound`, `toReachWitnessBased`, and
`toNStaticFilter_isNStatic` on a concrete non-degenerate intended-domain instance
(`u = 8, n = 2, pFail = 0, epsPos = 1 / 4`). -/
theorem nonvacuity_dynamicLowerBound :
    ∃ F : DynamicFilter 8,
      F.IsDynamicFilter 2 0 (1 / 4 : ℝ) ∧
      F.IsReachWitnessBased (IsUNSeq 8 2) ∧
      2 * (2 : ℝ) * 0 ≤ 1 / (1 + (2 : ℝ) * (1 / 4 : ℝ)) - (2 : ℝ) ^ (-(2 : ℤ)) ∧
      (1 / 4 : ℝ) ≤ 1 - 1 / (2 : ℝ) ∧
      2 * 2 ≤ 8 ∧
      F.space = 8 := by
  let F0 := exactDynamicFilter 8
  let F := F0.toReachWitnessBased (IsUNSeq 8 2)
  have hF0 : F0.IsDynamicFilter 2 0 (1 / 4 : ℝ) :=
    exactDynamicFilter_isDynamicFilter 8 2 le_rfl (by norm_num)
  have hF_valid : F.IsDynamicFilter 2 0 (1 / 4 : ℝ) := by
    rw [DynamicFilter.isDynamicFilter_iff]
    exact F0.toReachWitnessBased_isValidOnSeqClass
      ((DynamicFilter.isDynamicFilter_iff _ _ _ _).mp hF0)
      (fun _ h ↦ h.getElem?_zero)
      (fun _ k h ↦ h.take_succ k)
      (fun _ x h ↦ isUNSeq_append_query h x)
  have hF_wb : F.IsReachWitnessBased (IsUNSeq 8 2) :=
    F0.toReachWitnessBased_isReachWitnessBased (IsUNSeq 8 2)
  refine ⟨F, hF_valid, hF_wb, by norm_num, by norm_num, by omega, ?_⟩
  simp [F, F0, exactDynamicFilter]

end Papers.arxiv_2412_19249
