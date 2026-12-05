module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15871.Resolution
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Dedup

/-!
# Refutation Completeness of Regular Resolution

This module proves that every unsatisfiable CNF formula admits a regular resolution refutation
(hence also a general resolution refutation) by ordered Davis–Putnam variable elimination.

## Main results

* `Papers.arxiv_2402_15871.exists_regular_refutation_of_not_satisfiable`: every unsatisfiable
  propositional CNF formula has a regular resolution refutation.
* `Papers.arxiv_2402_15871.exists_refutation_iff_not_satisfiable`: resolution refutes exactly
  the unsatisfiable CNF formulas.
* `Papers.arxiv_2402_15871.exists_regular_refutation_iff_not_satisfiable`: regular resolution
  refutes exactly the unsatisfiable CNF formulas.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL

variable {V : Type*}

private def dpPosIdx [DecidableEq V] (steps : List (ResStep V)) (active : List ℕ) (x : V) :
    List ℕ :=
  active.filter fun i =>
    decide ((x, true) ∈ (steps.getD i ⟨[], .init⟩).clause ∧
      (x, false) ∉ (steps.getD i ⟨[], .init⟩).clause)

private def dpNegIdx [DecidableEq V] (steps : List (ResStep V)) (active : List ℕ) (x : V) :
    List ℕ :=
  active.filter fun j =>
    decide ((x, false) ∈ (steps.getD j ⟨[], .init⟩).clause ∧
      (x, true) ∉ (steps.getD j ⟨[], .init⟩).clause)

private def dpKeptIdx [DecidableEq V] (steps : List (ResStep V)) (active : List ℕ) (x : V) :
    List ℕ :=
  active.filter fun i =>
    decide (x ∉ Clause.vars (steps.getD i ⟨[], .init⟩).clause)

private def dpNewSteps [DecidableEq V] (steps : List (ResStep V)) (active : List ℕ) (x : V) :
    List (ResStep V) :=
  ((dpPosIdx steps active x).flatMap fun i =>
    (dpNegIdx steps active x).map fun j => (i, j)).filterMap fun (i, j) =>
      let r := resolveClause (steps.getD i ⟨[], .init⟩).clause (steps.getD j ⟨[], .init⟩).clause x
      if r.any fun l => decide ((l.1, !l.2) ∈ r) then none
      else some ⟨r, .resolve i j x⟩

/-- One round of Davis–Putnam elimination on variable `x`: append all non-tautological resolvents
of existing clauses on `x` (filtering out clauses that mention `x` from the active set). -/
private def dpElimStep [DecidableEq V] (steps : List (ResStep V)) (active : List ℕ) (x : V) :
    List (ResStep V) × List ℕ :=
  let newSteps := dpNewSteps steps active x
  (steps ++ newSteps,
    dpKeptIdx steps active x ++ (List.range newSteps.length).map (· + steps.length))

private theorem dpElimStep_preserves [DecidableEq V] {φ : CNF V}
    {steps : List (ResStep V)} {active : List ℕ} {x : V} {rem : List V}
    (hx_rem : x ∉ rem)
    (hdag : IsResDAG φ steps)
    (hact_lt : ∀ i ∈ active, i < steps.length)
    (hact_nt : ∀ i ∈ active, ¬ Clause.IsTautology (steps.getD i ⟨[], .init⟩).clause)
    (hact_vars : ∀ i ∈ active, ∀ l ∈ (steps.getD i ⟨[], .init⟩).clause, l.1 ∈ x :: rem)
    (hord : ∀ k, k < steps.length → ∀ (y : V), stepPivot steps k = some y → y ∉ x :: rem) :
    let res := dpElimStep steps active x
    IsResDAG φ res.1 ∧
    (∀ i ∈ res.2, i < res.1.length) ∧
    (∀ i ∈ res.2, ¬ Clause.IsTautology (res.1.getD i ⟨[], .init⟩).clause) ∧
    (∀ i ∈ res.2, ∀ l ∈ (res.1.getD i ⟨[], .init⟩).clause, l.1 ∈ rem) ∧
    (∀ k, k < res.1.length → ∀ (y : V), stepPivot res.1 k = some y → y ∉ rem) ∧
    (∀ k (hk : k < res.1.length), steps.length ≤ k →
      stepPivot res.1 k = some x ∧
      (∀ l ∈ res.1[k].clause, l.1 ∈ rem) ∧
      ∀ a (he : StepEdge res.1 a k),
        ∀ l ∈ (res.1[a]'he.left_lt).clause, l.1 ∈ x :: rem) ∧
    (∀ i (hi : i < steps.length),
      res.1[i]'(Nat.lt_of_lt_of_le hi (by simp [res, dpElimStep])) = steps[i]) ∧
    (∀ σ : V → Bool, (∀ i ∈ res.2, (res.1.getD i ⟨[], .init⟩).clause.eval σ = true) →
      ∃ b : Bool, ∀ i ∈ active,
        (steps.getD i ⟨[], .init⟩).clause.eval (Function.update σ x b) = true) := by
  dsimp only [dpElimStep]
  set posIdx := dpPosIdx steps active x
  set negIdx := dpNegIdx steps active x
  set keptIdx := dpKeptIdx steps active x
  set newSteps := dpNewSteps steps active x
  set base := steps.length
  set newIdx := (List.range newSteps.length).map (· + base)
  have hmem_new : ∀ s ∈ newSteps, ∃ i j, i ∈ posIdx ∧ j ∈ negIdx ∧
      s = ⟨resolveClause (steps.getD i ⟨[], .init⟩).clause
        (steps.getD j ⟨[], .init⟩).clause x, .resolve i j x⟩ ∧
      ¬ Clause.IsTautology s.clause := by
    intro s hs
    obtain ⟨⟨i, j⟩, hp, hfs⟩ := List.mem_filterMap.1 hs
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨i', hi', j', hj', hi_eq, hj_eq⟩ := hp
    subst i'; subst j'
    dsimp only at hfs
    cases htaut : (resolveClause (steps.getD i ⟨[], .init⟩).clause
        (steps.getD j ⟨[], .init⟩).clause x).any fun l =>
          decide ((l.1, !l.2) ∈ resolveClause (steps.getD i ⟨[], .init⟩).clause
            (steps.getD j ⟨[], .init⟩).clause x) with
    | true =>
      simp only [htaut, ↓reduceIte] at hfs
      cases hfs
    | false =>
      simp only [htaut, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfs
      subst hfs
      refine ⟨i, j, hi', hj', rfl, ?_⟩
      rintro ⟨y, hy1, hy2⟩
      have htr : ((resolveClause (steps.getD i ⟨[], .init⟩).clause
          (steps.getD j ⟨[], .init⟩).clause x).any fun l =>
            decide ((l.1, !l.2) ∈ resolveClause (steps.getD i ⟨[], .init⟩).clause
              (steps.getD j ⟨[], .init⟩).clause x)) = true :=
        List.any_eq_true.2 ⟨(y, true), hy1, decide_eq_true hy2⟩
      exact Bool.noConfusion (htaut.symm.trans htr)
  have hgetD_steps : ∀ {i} (hi : i < steps.length), steps.getD i ⟨[], .init⟩ = steps[i] := by
    intro i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hgetD_app : ∀ {i} (hi : i < steps.length),
      (steps ++ newSteps).getD i ⟨[], .init⟩ = steps[i] := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hdag' : IsResDAG φ (steps ++ newSteps) := by
    intro k hk
    by_cases hks : k < steps.length
    · obtain ⟨_, hval⟩ := hdag k hks
      refine ⟨hk, ?_⟩
      rw [List.getElem_append_left hks]
      cases hj : steps[k].just with
      | init => simpa [hj] using hval
      | resolve i j y =>
        rw [hj] at hval
        obtain ⟨hi, hjk, hres⟩ := hval
        refine ⟨hi, hjk, ?_⟩
        simpa [List.getElem_append_left (hi.trans hks),
          List.getElem_append_left (hjk.trans hks)] using hres
    · have hge : steps.length ≤ k := Nat.le_of_not_lt hks
      have hk_new : k - steps.length < newSteps.length := by
        simp only [List.length_append] at hk; omega
      obtain ⟨i, j, hi_pos, hj_neg, hseq, -⟩ := hmem_new _ (List.getElem_mem hk_new)
      have hi_act : i ∈ active := (List.mem_filter.1 hi_pos).1
      have hj_act : j ∈ active := (List.mem_filter.1 hj_neg).1
      have hi_lt : i < steps.length := hact_lt i hi_act
      have hj_lt : j < steps.length := hact_lt j hj_act
      have hi_cond := of_decide_eq_true (List.mem_filter.1 hi_pos).2
      have hj_cond := of_decide_eq_true (List.mem_filter.1 hj_neg).2
      refine ⟨hk, ?_⟩
      rw [List.getElem_append_right hge, hseq]
      refine ⟨Nat.lt_of_lt_of_le hi_lt hge, Nat.lt_of_lt_of_le hj_lt hge, ?_⟩
      rw [hgetD_steps hi_lt] at hi_cond
      rw [hgetD_steps hj_lt] at hj_cond
      rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt,
        hgetD_steps hi_lt, hgetD_steps hj_lt]
      exact isResolvent_resolveClause hi_cond.1 hi_cond.2 hj_cond.1 hj_cond.2
  refine ⟨hdag', ?_, ?_, ?_, ?_, ?_, fun i hi => List.getElem_append_left hi, ?_⟩
  · intro i hi
    rcases List.mem_append.1 hi with h1 | h2
    · have := hact_lt i (List.mem_filter.1 h1).1
      simp only [List.length_append]; omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at hr
      simp only [List.length_append]; omega
  · intro i hi
    rcases List.mem_append.1 hi with h1 | h2
    · have hi_act := (List.mem_filter.1 h1).1
      have hi_lt := hact_lt i hi_act
      rw [hgetD_app hi_lt, ← hgetD_steps hi_lt]
      exact hact_nt i hi_act
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at hr
      have hlt : r + base < (steps ++ newSteps).length := by
        simp only [List.length_append, newSteps, base]; omega
      have hget_rb : (steps ++ newSteps).getD (r + base) ⟨[], .init⟩ = newSteps[r] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem_append_right (Nat.le_add_left base r), base, Nat.add_sub_cancel]
      rw [hget_rb]
      obtain ⟨-, -, -, -, -, hnt⟩ := hmem_new _ (List.getElem_mem hr)
      exact hnt
  · intro i hi l hl
    rcases List.mem_append.1 hi with h1 | h2
    · have hi_act := (List.mem_filter.1 h1).1
      have hnox : x ∉ Clause.vars (steps.getD i ⟨[], .init⟩).clause :=
        of_decide_eq_true (List.mem_filter.1 h1).2
      have hi_lt := hact_lt i hi_act
      rw [hgetD_app hi_lt, ← hgetD_steps hi_lt] at hl
      rcases List.mem_cons.1 (hact_vars i hi_act l hl) with hxeq | hrem
      · exfalso
        exact hnox (Clause.mem_vars.2 ⟨l.2, hxeq ▸ hl⟩)
      · exact hrem
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_range] at hr
      have hlt : r + base < (steps ++ newSteps).length := by
        simp only [List.length_append, newSteps, base]; omega
      have hget_rb : (steps ++ newSteps).getD (r + base) ⟨[], .init⟩ = newSteps[r] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem_append_right (Nat.le_add_left base r), base, Nat.add_sub_cancel]
      rw [hget_rb] at hl
      obtain ⟨i₀, j₀, hi₀, hj₀, hseq, -⟩ := hmem_new _ (List.getElem_mem hr)
      rw [hseq] at hl
      have hi₀_act := (List.mem_filter.1 hi₀).1
      have hj₀_act := (List.mem_filter.1 hj₀).1
      have hi₀_cond := of_decide_eq_true (List.mem_filter.1 hi₀).2
      have hj₀_cond := of_decide_eq_true (List.mem_filter.1 hj₀).2
      rcases mem_resolveClause.1 hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
      · rcases List.mem_cons.1 (hact_vars i₀ hi₀_act l h1) with hxeq | hrem
        · obtain ⟨v, b⟩ := l
          dsimp only at hxeq; subst hxeq
          cases b
          · exact absurd h1 hi₀_cond.2
          · exact absurd rfl hne1
        · exact hrem
      · rcases List.mem_cons.1 (hact_vars j₀ hj₀_act l h2) with hxeq | hrem
        · obtain ⟨v, b⟩ := l
          dsimp only at hxeq; subst hxeq
          cases b
          · exact absurd rfl hne2
          · exact absurd h2 hj₀_cond.2
        · exact hrem
  · intro k hk y hpiv
    by_cases hks : k < steps.length
    · have hpiv' : stepPivot steps k = some y := by
        rwa [stepPivot_append_left hks] at hpiv
      exact fun hy => hord k hks y hpiv' (List.mem_cons_of_mem _ hy)
    · have hge : steps.length ≤ k := Nat.le_of_not_lt hks
      have hk_new : k - steps.length < newSteps.length := by
        simp only [List.length_append, newSteps] at hk ⊢; omega
      obtain ⟨i₀, j₀, _, _, hseq, -⟩ := hmem_new _ (List.getElem_mem hk_new)
      rw [stepPivot_eq_just_pivot hk, List.getElem_append_right hge, hseq] at hpiv
      have hyeq : y = x := (Option.some.inj hpiv).symm
      subst hyeq
      exact hx_rem
  · intro k hk hge
    have hk_new : k - steps.length < newSteps.length := by
      simp only [List.length_append, newSteps] at hk ⊢; omega
    obtain ⟨i₀, j₀, hi₀, hj₀, hseq, -⟩ := hmem_new _ (List.getElem_mem hk_new)
    have hi₀_act := (List.mem_filter.1 hi₀).1
    have hj₀_act := (List.mem_filter.1 hj₀).1
    have hi₀_cond := of_decide_eq_true (List.mem_filter.1 hi₀).2
    have hj₀_cond := of_decide_eq_true (List.mem_filter.1 hj₀).2
    refine ⟨by rw [stepPivot_eq_just_pivot hk, List.getElem_append_right hge, hseq]; rfl, ?_, ?_⟩
    · intro l hl
      rw [List.getElem_append_right hge, hseq] at hl
      rcases mem_resolveClause.1 hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
      · rcases List.mem_cons.1 (hact_vars i₀ hi₀_act l h1) with hxeq | hrem
        · obtain ⟨v, b⟩ := l; dsimp only at hxeq; subst hxeq
          cases b
          · exact absurd h1 hi₀_cond.2
          · exact absurd rfl hne1
        · exact hrem
      · rcases List.mem_cons.1 (hact_vars j₀ hj₀_act l h2) with hxeq | hrem
        · obtain ⟨v, b⟩ := l; dsimp only at hxeq; subst hxeq
          cases b
          · exact absurd rfl hne2
          · exact absurd h2 hj₀_cond.2
        · exact hrem
    · intro a ha l hl
      obtain ⟨_, _, _, _, hjk | hjk⟩ := ha
      · rw [List.getElem_append_right hge, hseq] at hjk
        injection hjk with haeq _ _
        subst i₀
        have ha_lt : a < steps.length := hact_lt a hi₀_act
        rw [List.getElem_append_left ha_lt, ← hgetD_steps ha_lt] at hl
        exact hact_vars a hi₀_act l hl
      · rw [List.getElem_append_right hge, hseq] at hjk
        injection hjk with _ haeq _
        subst j₀
        have ha_lt : a < steps.length := hact_lt a hj₀_act
        rw [List.getElem_append_left ha_lt, ← hgetD_steps ha_lt] at hl
        exact hact_vars a hj₀_act l hl
  · intro σ hσ
    by_cases hpos : ∀ i ∈ posIdx,
        (steps.getD i ⟨[], .init⟩).clause.eval (Function.update σ x false) = true
    · refine ⟨false, fun i hi => ?_⟩
      by_cases hxin : x ∈ Clause.vars (steps.getD i ⟨[], .init⟩).clause
      · by_cases hxf : (x, false) ∈ (steps.getD i ⟨[], .init⟩).clause
        · exact (Clause.eval_eq_true_iff _ _).2 ⟨(x, false), hxf, by simp⟩
        · have hxt : (x, true) ∈ (steps.getD i ⟨[], .init⟩).clause := by
            obtain ⟨b, hb⟩ := Clause.mem_vars.1 hxin
            cases b
            · exact absurd hb hxf
            · exact hb
          exact hpos i (List.mem_filter.2 ⟨hi, decide_eq_true ⟨hxt, hxf⟩⟩)
      · have hi_kept : i ∈ keptIdx := List.mem_filter.2 ⟨hi, decide_eq_true hxin⟩
        have hsat := hσ i (List.mem_append_left _ hi_kept)
        rw [hgetD_app (hact_lt i hi), ← hgetD_steps (hact_lt i hi)] at hsat
        rw [Clause.eval_eq_true_iff] at hsat ⊢
        obtain ⟨l, hl, hσl⟩ := hsat
        have hne : l.1 ≠ x := fun h => hxin (Clause.mem_vars.2 ⟨l.2, h ▸ hl⟩)
        exact ⟨l, hl, by simpa [Function.update_of_ne hne] using hσl⟩
    · push Not at hpos
      obtain ⟨i, hi_pos, hi_false⟩ := hpos
      have hi_false' :
          (steps.getD i ⟨[], .init⟩).clause.eval (Function.update σ x false) = false :=
        Bool.eq_false_iff.2 hi_false
      refine ⟨true, fun j hj => ?_⟩
      by_cases hxin : x ∈ Clause.vars (steps.getD j ⟨[], .init⟩).clause
      · by_cases hxt : (x, true) ∈ (steps.getD j ⟨[], .init⟩).clause
        · exact (Clause.eval_eq_true_iff _ _).2 ⟨(x, true), hxt, by simp⟩
        · have hxf : (x, false) ∈ (steps.getD j ⟨[], .init⟩).clause := by
            obtain ⟨b, hb⟩ := Clause.mem_vars.1 hxin
            cases b
            · exact hb
            · exact absurd hb hxt
          have hj_neg : j ∈ negIdx := List.mem_filter.2 ⟨hj, decide_eq_true ⟨hxf, hxt⟩⟩
          by_contra hj_false
          have hj_false' :
              (steps.getD j ⟨[], .init⟩).clause.eval (Function.update σ x true) = false :=
            Bool.eq_false_iff.2 hj_false
          let r := resolveClause (steps.getD i ⟨[], .init⟩).clause
            (steps.getD j ⟨[], .init⟩).clause x
          have hr_false : r.eval σ = false := by
            rw [Clause.eval_eq_false_iff]
            intro l hl
            rcases mem_resolveClause.1 hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
            · have hne : l.1 ≠ x := by
                intro hx
                obtain ⟨v, b⟩ := l; dsimp only at hx; subst hx
                cases b
                · exact (of_decide_eq_true (List.mem_filter.1 hi_pos).2).2 h1
                · exact hne1 rfl
              have := (Clause.eval_eq_false_iff _ _).1 hi_false' l h1
              simpa [Function.update_of_ne hne] using this
            · have hne : l.1 ≠ x := by
                intro hx
                obtain ⟨v, b⟩ := l; dsimp only at hx; subst hx
                cases b
                · exact hne2 rfl
                · exact (of_decide_eq_true (List.mem_filter.1 hj_neg).2).2 h2
              have := (Clause.eval_eq_false_iff _ _).1 hj_false' l h2
              simpa [Function.update_of_ne hne] using this
          have hr_nt : ¬ r.any fun l => decide ((l.1, !l.2) ∈ r) := by
            intro ht
            obtain ⟨l, hl, hneg⟩ := List.any_eq_true.1 ht
            have h1 := (Clause.eval_eq_false_iff _ _).1 hr_false l hl
            have h2 := (Clause.eval_eq_false_iff _ _).1 hr_false (l.1, !l.2)
              (of_decide_eq_true hneg)
            dsimp only at h2
            cases hσv : σ l.1 <;> cases hb : l.2 <;> rw [hσv, hb] at h1 h2 <;>
              first | exact h1 rfl | exact h2 rfl
          have hr_mem : ⟨r, .resolve i j x⟩ ∈ newSteps := by
            refine List.mem_filterMap.2 ⟨(i, j), ?_, ?_⟩
            · exact List.mem_flatMap.2 ⟨i, hi_pos, List.mem_map.2 ⟨j, hj_neg, rfl⟩⟩
            · dsimp only
              exact ite_eq_right hr_nt
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hr_mem
          have hmem_res : idx + base ∈ newIdx :=
            List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩
          have hsat := hσ (idx + base) (List.mem_append_right _ hmem_res)
          have hlt : idx + base < (steps ++ newSteps).length := by
            simp only [List.length_append, newSteps, base] at hidx ⊢; omega
          have hget_ib : (steps ++ newSteps).getD (idx + base) ⟨[], .init⟩ = newSteps[idx] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
              List.getElem_append_right (Nat.le_add_left base idx), base, Nat.add_sub_cancel]
          rw [hget_ib, hget] at hsat
          exact Bool.noConfusion (hr_false.symm.trans hsat)
      · have hj_kept : j ∈ keptIdx := List.mem_filter.2 ⟨hj, decide_eq_true hxin⟩
        have hsat := hσ j (List.mem_append_left _ hj_kept)
        rw [hgetD_app (hact_lt j hj), ← hgetD_steps (hact_lt j hj)] at hsat
        rw [Clause.eval_eq_true_iff] at hsat ⊢
        obtain ⟨l, hl, hσl⟩ := hsat
        have hne : l.1 ≠ x := fun h => hxin (Clause.mem_vars.2 ⟨l.2, h ▸ hl⟩)
        exact ⟨l, hl, by simpa [Function.update_of_ne hne] using hσl⟩

/-- **Refutation completeness of regular resolution**: every unsatisfiable CNF formula admits a
regular resolution refutation (constructed by ordered Davis–Putnam elimination). -/
theorem exists_regular_refutation_of_not_satisfiable {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) : ∃ steps : List (ResStep V), IsRegularResRefutation φ steps := by
  classical
  let vs : List V := φ.vars.dedup
  have hvs_nodup : vs.Nodup := List.nodup_dedup _
  let initClauses : List (Clause V) :=
    φ.filter fun c => !c.any fun l => decide ((l.1, !l.2) ∈ c)
  let steps₀ : List (ResStep V) := initClauses.map fun c => ⟨c.dedup, .init⟩
  let act₀ : List ℕ := List.range steps₀.length
  have hrun : ∀ (rem : List V) (steps : List (ResStep V)) (active : List ℕ),
      rem.Nodup →
      (∀ x ∈ rem, x ∈ vs) →
      (∀ x ∈ rem, ∀ y ∈ rem, rem.idxOf x < rem.idxOf y → vs.idxOf x < vs.idxOf y) →
      IsResDAG φ steps →
      (∀ i ∈ active, i < steps.length) →
      (∀ i ∈ active, ¬ Clause.IsTautology (steps.getD i ⟨[], .init⟩).clause) →
      (∀ i ∈ active, ∀ l ∈ (steps.getD i ⟨[], .init⟩).clause, l.1 ∈ rem) →
      (∀ k (hk : k < steps.length) (y : V), stepPivot steps k = some y →
        y ∈ vs ∧ y ∉ rem ∧
        (∀ l ∈ steps[k].clause, l.1 ∈ vs ∧ vs.idxOf y < vs.idxOf l.1) ∧
        ∀ a (he : StepEdge steps a k),
          ∀ l ∈ (steps[a]'he.left_lt).clause, l.1 ∈ vs ∧ vs.idxOf y ≤ vs.idxOf l.1) →
      ∃ steps' : List (ResStep V), ∃ active' : List ℕ,
        IsResDAG φ steps' ∧
        (∀ i ∈ active', i < steps'.length ∧ (steps'.getD i ⟨[], .init⟩).clause = []) ∧
        (∀ k (hk : k < steps'.length) (y : V), stepPivot steps' k = some y →
          y ∈ vs ∧
          (∀ l ∈ steps'[k].clause, l.1 ∈ vs ∧ vs.idxOf y < vs.idxOf l.1) ∧
          ∀ a (he : StepEdge steps' a k),
            ∀ l ∈ (steps'[a]'he.left_lt).clause, l.1 ∈ vs ∧ vs.idxOf y ≤ vs.idxOf l.1) ∧
        (∀ σ : V → Bool, (∀ i ∈ active', (steps'.getD i ⟨[], .init⟩).clause.eval σ = true) →
          ∃ τ : V → Bool, ∀ i ∈ active, (steps.getD i ⟨[], .init⟩).clause.eval τ = true) := by
    intro rem
    induction rem with
    | nil =>
      intro steps active _ _ _ hdag hlt _ hvars hord
      refine ⟨steps, active, hdag, fun i hi => ⟨hlt i hi, ?_⟩,
        fun k hk y hp => ⟨(hord k hk y hp).1, (hord k hk y hp).2.2⟩,
        fun σ hσ => ⟨σ, hσ⟩⟩
      exact List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hvars i hi l hl
    | cons x rem ih =>
      intro steps active hnodup hsub hmono hdag hlt hnt hvars hord
      rw [List.nodup_cons] at hnodup
      have hx_vs : x ∈ vs := hsub x List.mem_cons_self
      have hrem_vs : ∀ z ∈ rem, z ∈ vs := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
      have hx_lt_rem : ∀ z ∈ rem, vs.idxOf x < vs.idxOf z := by
        intro z hz
        have h1 : (x :: rem).idxOf x = 0 := by simp
        have h2 : 0 < (x :: rem).idxOf z := by
          have hne : z ≠ x := fun h => hnodup.1 (h ▸ hz)
          simp [List.idxOf_cons_ne _ hne.symm]
        exact hmono x List.mem_cons_self z (List.mem_cons_of_mem _ hz) (by omega)
      have hrem_mono : ∀ a ∈ rem, ∀ b ∈ rem,
          rem.idxOf a < rem.idxOf b → vs.idxOf a < vs.idxOf b := by
        intro a ha b hb hab
        have hna : a ≠ x := fun h => hnodup.1 (h ▸ ha)
        have hnb : b ≠ x := fun h => hnodup.1 (h ▸ hb)
        apply hmono a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
        simp only [List.idxOf_cons_ne _ hna.symm, List.idxOf_cons_ne _ hnb.symm]
        omega
      have hstep := dpElimStep_preserves hnodup.1 hdag hlt hnt hvars
        (fun k hk y hp => (hord k hk y hp).2.1)
      set res := dpElimStep steps active x
      have hord' : ∀ k (hk : k < res.1.length) (y : V), stepPivot res.1 k = some y →
          y ∈ vs ∧ y ∉ rem ∧
          (∀ l ∈ res.1[k].clause, l.1 ∈ vs ∧ vs.idxOf y < vs.idxOf l.1) ∧
          ∀ a (he : StepEdge res.1 a k),
            ∀ l ∈ (res.1[a]'he.left_lt).clause, l.1 ∈ vs ∧ vs.idxOf y ≤ vs.idxOf l.1 := by
        intro k hk y hp
        by_cases hks : k < steps.length
        · have hget_k : res.1[k] = steps[k] := hstep.2.2.2.2.2.2.1 k hks
          have hp' : stepPivot steps k = some y := by
            rw [stepPivot_eq_just_pivot hk, hget_k, ← stepPivot_eq_just_pivot hks] at hp
            exact hp
          obtain ⟨hy_vs, hy_not, hcl, hedges⟩ := hord k hks y hp'
          refine ⟨hy_vs, fun hy => hy_not (List.mem_cons_of_mem _ hy),
            by rwa [hget_k], fun a he l hl => ?_⟩
          have ha_lt : a < steps.length := he.1.trans hks
          have he' : StepEdge steps a k := by
            obtain ⟨hak, _, j, z, hj | hj⟩ := he
            · rw [hget_k] at hj; exact ⟨hak, hks, j, z, Or.inl hj⟩
            · rw [hget_k] at hj; exact ⟨hak, hks, j, z, Or.inr hj⟩
          rw [hstep.2.2.2.2.2.2.1 a ha_lt] at hl
          exact hedges a he' l hl
        · have hge : steps.length ≤ k := Nat.le_of_not_lt hks
          obtain ⟨hpx, hcl, hedges⟩ := hstep.2.2.2.2.2.1 k hk hge
          have hyeq : y = x := Option.some.inj (hp.symm.trans hpx)
          subst hyeq
          refine ⟨hx_vs, hnodup.1, fun l hl => ⟨hrem_vs l.1 (hcl l hl), hx_lt_rem l.1 (hcl l hl)⟩,
            fun a he l hl => ?_⟩
          rcases List.mem_cons.1 (hedges a he l hl) with rfl | hz
          · exact ⟨hx_vs, le_rfl⟩
          · exact ⟨hrem_vs l.1 hz, (hx_lt_rem l.1 hz).le⟩
      obtain ⟨steps', active', hdag', hact', hord_end, hpull⟩ :=
        ih res.1 res.2 hnodup.2 hrem_vs hrem_mono hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hord'
      refine ⟨steps', active', hdag', hact', hord_end, fun σ hσ => ?_⟩
      obtain ⟨τ, hτ⟩ := hpull σ hσ
      obtain ⟨b, hb⟩ := hstep.2.2.2.2.2.2.2 τ hτ
      exact ⟨Function.update τ x b, hb⟩
  have hdag₀ : IsResDAG φ steps₀ := by
    intro k hk
    refine ⟨hk, ?_⟩
    simp only [steps₀, List.getElem_map]
    refine ⟨initClauses[k]'(by simpa [steps₀] using hk),
      (List.mem_filter.1 (List.getElem_mem _)).1, fun l => ?_⟩
    simp
  have hact₀_nt : ∀ i ∈ act₀, ¬ Clause.IsTautology (steps₀.getD i ⟨[], .init⟩).clause := by
    intro i hi
    have hilt : i < steps₀.length := List.mem_range.1 hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
      steps₀, List.getElem_map]
    have hfilt := (List.mem_filter.1 (List.getElem_mem (by simpa [steps₀] using hilt))).2
    rintro ⟨v, h1, h2⟩
    simp only [List.mem_dedup] at h1 h2
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hfilt
    exact hfilt (v, true) h1 h2
  have hact₀_vars : ∀ i ∈ act₀, ∀ l ∈ (steps₀.getD i ⟨[], .init⟩).clause, l.1 ∈ vs := by
    intro i hi l hl
    have hilt : i < steps₀.length := List.mem_range.1 hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
      steps₀, List.getElem_map, List.mem_dedup] at hl
    have hc_mem := (List.mem_filter.1 (List.getElem_mem (by simpa [steps₀] using hilt))).1
    exact List.mem_dedup.2 (CNF.mem_vars.2 ⟨_, hc_mem, l.2, hl⟩)
  have hord₀ : ∀ k (hk : k < steps₀.length) (y : V), stepPivot steps₀ k = some y → False := by
    intro k hk y hp
    rw [stepPivot_eq_just_pivot hk] at hp
    simp [steps₀] at hp
  obtain ⟨steps', active', hdag', hact', hord', hpull⟩ :=
    hrun vs steps₀ act₀ hvs_nodup (fun _ h => h) (fun _ _ _ _ h => h) hdag₀
      (fun i hi => List.mem_range.1 hi) hact₀_nt hact₀_vars
      (fun k hk y hp => False.elim (hord₀ k hk y hp))
  have hact'_ne : active' ≠ [] := by
    intro hemp
    obtain ⟨τ, hτ⟩ := hpull (fun _ => false) (by simp [hemp])
    apply hunsat
    refine ⟨τ, (CNF.eval_eq_true_iff τ φ).2 fun c hc => ?_⟩
    by_cases htaut : c.any fun l => decide ((l.1, !l.2) ∈ c)
    · obtain ⟨l, hl, hneg⟩ := List.any_eq_true.1 htaut
      have hnt : Clause.IsTautology c := by
        cases hb : l.2
        · exact ⟨l.1, by simpa [hb] using of_decide_eq_true hneg, hb ▸ hl⟩
        · exact ⟨l.1, hb ▸ hl, by simpa [hb] using of_decide_eq_true hneg⟩
      exact hnt.eval_eq_true τ
    · have hc_init : c ∈ initClauses :=
        List.mem_filter.2 ⟨hc, by simp [htaut]⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hc_init
      have hi : idx ∈ act₀ := List.mem_range.2 (by simpa [steps₀] using hidx)
      have hsat := hτ idx hi
      have hilt : idx < steps₀.length := List.mem_range.1 hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
        steps₀, List.getElem_map, hget] at hsat
      have hse : Clause.SetEq c.dedup c := fun _ => List.mem_dedup
      rw [← hse.eval_eq τ]
      exact hsat
  obtain ⟨k₀, hk₀_mem⟩ := List.exists_mem_of_ne_nil active' hact'_ne
  obtain ⟨hk₀_lt, hk₀_nil⟩ := hact' k₀ hk₀_mem
  have hk₀_nil' : steps'[k₀].clause = [] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀_lt] using hk₀_nil
  obtain ⟨steps'', href'', -, hstep_map, hedge_map⟩ := hdag'.dedup_refutation hk₀_lt hk₀_nil'
  let level : V → ℕ := fun x => vs.length - vs.idxOf x
  let Φ : Finset (Literal V) → Unit → ℕ := fun S _ =>
    S.sup fun l => vs.length - vs.idxOf l.1
  have hreg'' : IsRegular steps'' := by
    refine isRegular_of_potential (fun _ => ()) level Φ ?_ ?_
    · intro k hk x hp
      obtain ⟨orig, horig, hcl, hp_eq⟩ := hstep_map k hk
      have hp' : stepPivot steps' orig = some x := hp_eq.symm.trans hp
      obtain ⟨hx_vs, hcl_lt, -⟩ := hord' orig horig x hp'
      have hx_lt : vs.idxOf x < vs.length := List.idxOf_lt_length_iff.2 hx_vs
      simp only [Φ, level, hcl]
      rw [Finset.sup_lt_iff (by omega : 0 < vs.length - vs.idxOf x)]
      intro l hl
      have hl' := hcl_lt l (List.mem_toFinset.1 hl)
      omega
    · intro u v he x hp _
      obtain ⟨a₀, b₀, he₀, hfin_a, hfin_b, hp_eq⟩ := hedge_map u v he
      have hp' : stepPivot steps' b₀ = some x := hp_eq.symm.trans hp
      obtain ⟨hx_vs, hcl_lt, -⟩ := hord' b₀ he₀.right_lt x hp'
      have hx_lt : vs.idxOf x < vs.length := List.idxOf_lt_length_iff.2 hx_vs
      have hax : ∃ b : Bool, (x, b) ∈ (steps'[a₀]'he₀.left_lt).clause := by
        obtain ⟨_, hb₀, _, y, hj | hj⟩ := he₀
        · rw [stepPivot_eq_just_pivot hb₀, hj] at hp'
          have hyx : y = x := Option.some.inj hp'
          subst hyx
          obtain ⟨_, hval⟩ := hdag' b₀ hb₀
          rw [hj] at hval
          obtain ⟨_, _, hres⟩ := hval
          exact ⟨true, hres.1⟩
        · rw [stepPivot_eq_just_pivot hb₀, hj] at hp'
          have hyx : y = x := Option.some.inj hp'
          subst hyx
          obtain ⟨_, hval⟩ := hdag' b₀ hb₀
          rw [hj] at hval
          obtain ⟨_, _, hres⟩ := hval
          exact ⟨false, hres.2.2.1⟩
      have hlevel_le : level x ≤ Φ (steps''[u]'he.left_lt).clause.toFinset () := by
        rw [hfin_a]
        obtain ⟨b, hb⟩ := hax
        exact Finset.le_sup (f := fun l : Literal V => vs.length - vs.idxOf l.1)
          (List.mem_toFinset.2 hb)
      have hphi_lt : Φ (steps''[v]'he.right_lt).clause.toFinset () < level x := by
        rw [hfin_b]
        simp only [Φ, level]
        rw [Finset.sup_lt_iff (by omega : 0 < vs.length - vs.idxOf x)]
        intro l hl
        have hl' := hcl_lt l (List.mem_toFinset.1 hl)
        omega
      exact ⟨fun _ => hphi_lt.le.trans hlevel_le, hlevel_le⟩
  exact ⟨steps'', href'', hreg''⟩

/-- **Soundness and completeness of resolution refutations**. -/
theorem exists_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ steps : List (ResStep V), IsResRefutation φ steps) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨steps, hr, _⟩ := exists_regular_refutation_of_not_satisfiable h; ⟨steps, hr⟩⟩

/-- **Soundness and completeness of regular resolution refutations**. -/
theorem exists_regular_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ steps : List (ResStep V), IsRegularResRefutation φ steps) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h, _⟩ => h.not_satisfiable, exists_regular_refutation_of_not_satisfiable⟩

end Papers.arxiv_2402_15871
