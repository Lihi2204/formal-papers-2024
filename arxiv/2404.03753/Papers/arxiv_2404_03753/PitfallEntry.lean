module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxiao Li, Charlie Liu, Jonathan Chung,
   Zhengyang Lu, Piyush Jha, Vijay Ganesh, "A Reinforcement Learning based Reset Policy for CDCL
   SAT Solvers", arXiv:2404.03753, https://arxiv.org/abs/2404.03753. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03753.PitfallGadget
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Pitfall Entry (Phase 1) and Unconditional Exponential Lower Bound

This module completes the deterministic exponential lower bound for CDCL with VSIDS under
traditional restarts (`ResetPolicy.restart`) and `Ω(N)`-partial resets
(`ResetPolicy.partialReset k` with `hardCount m + 2 * m ≤ k`) on `pitfallFormula m`
(`main.tex:234-236, 265-267`).

## Main definitions

- `Papers.arxiv_2404_03753.doneBumped`: easy variables bumped in pre-trap conflict windows.
- `Papers.arxiv_2404_03753.PreTrapInv`: Phase-1 invariant prior to triggering the pitfall gadget.

## Main results

- `Papers.arxiv_2404_03753.preTrapInv_window_step`: each pre-trap window either learns one easy
  selector unit clause inside `E_pref` while preserving `PreTrapInv`, or triggers `pitfallVar m j*`
  and enters `TrappedInv`.
- `Papers.arxiv_2404_03753.pitfall_lower_bound_of_prefix_trigger`: whenever the initial random
  tie-breaking permutation `π₀` places at least one pitfall variable among its first `m - 2`
  positions, any `.unsat c` termination of `runSolver` satisfies
  `2 ^ (m / 24) ≤ (pitfallFormula m).length + (c + 1) * pitfallNumVars m`.
-/

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

public section

/-! ### Phase 1 invariant (`PreTrapInv`) -/

/-- Set of easy selector and auxiliary variables bumped in pre-trap conflict windows for
`doneSet : Finset (Fin m)`. -/
def doneBumped (m : ℕ) (doneSet : Finset (Fin m)) : Finset (Fin (pitfallNumVars m)) :=
  doneSet.biUnion fun i => {easySelVar m i, easyAuxVar m i}

/-- Membership characterization for `doneBumped`. -/
theorem mem_doneBumped_iff {m : ℕ} {doneSet : Finset (Fin m)} {v : Fin (pitfallNumVars m)} :
    v ∈ doneBumped m doneSet ↔ ∃ i ∈ doneSet, v = easySelVar m i ∨ v = easyAuxVar m i := by
  simp [doneBumped]

/-- Cardinality upper bound on `doneBumped`. -/
theorem card_doneBumped_le (m : ℕ) (doneSet : Finset (Fin m)) :
    (doneBumped m doneSet).card ≤ 2 * doneSet.card := by
  calc
    (doneBumped m doneSet).card
      ≤ ∑ i ∈ doneSet, ({easySelVar m i, easyAuxVar m i} : Finset _).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ doneSet, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * doneSet.card := by simp [mul_comm]

private theorem pitfallVar_notMem_doneBumped {m : ℕ} {doneSet : Finset (Fin m)}
    (j : Fin (hardCount m)) : pitfallVar m j ∉ doneBumped m doneSet := by
  rw [mem_doneBumped_iff]
  rintro ⟨i, _, h | h⟩
  · exact pitfallVar_ne_easySelVar m j i h
  · exact pitfallVar_ne_easyAuxVar m j i h

private theorem hardVar_notMem_doneBumped {m : ℕ} {doneSet : Finset (Fin m)}
    {v : Fin (pitfallNumVars m)} (hv : v ∈ hardVars m) : v ∉ doneBumped m doneSet := by
  rw [mem_hardVars_iff] at hv
  rw [mem_doneBumped_iff]
  rintro ⟨i, _, rfl | rfl⟩
  · have := easySelVar_val_bounds m i; omega
  · have := easyAuxVar_val_bounds m i; omega

/-- Phase-1 invariant prior to triggering the pitfall variable `pitfallVar m j_star`. -/
structure PreTrapInv (m : ℕ) (pol : ResetPolicy)
    (P_pref : Finset (Fin (pitfallNumVars m))) (E_pref : Finset (Fin m))
    (j_star : Fin (hardCount m)) (i₀ i₁ : Fin m) (doneSet : Finset (Fin m))
    (S : SolverState (pitfallNumVars m))
    (ls : List (Clause (Fin (pitfallNumVars m)))) : Prop where
  /-- Size lower bound `m ≥ 4`. -/
  hm : 4 ≤ m
  /-- Policy is either traditional restarts or `k`-partial resets with `hardCount m + 2 * m ≤ k`. -/
  hpol : pol = .restart ∨ ∃ k, pol = .partialReset k ∧ hardCount m + 2 * m ≤ k
  /-- The initial prefix before `j_star` has at most `m - 3` variables. -/
  hPcard : P_pref.card ≤ m - 3
  /-- No pitfall variable lies in `P_pref`. -/
  hP_nopit : ∀ j : Fin (hardCount m), pitfallVar m j ∉ P_pref
  /-- Every easy variable in `P_pref` has its index in `E_pref`. -/
  hE_cover : ∀ i : Fin m, easySelVar m i ∈ P_pref ∨ easyAuxVar m i ∈ P_pref → i ∈ E_pref
  /-- At most `m - 3` easy indices are touched by `P_pref`. -/
  hE_card : E_pref.card ≤ m - 3
  /-- First untouched easy selector index. -/
  hi₀ : i₀ ∉ E_pref
  /-- Second untouched easy selector index. -/
  hi₁ : i₁ ∉ E_pref
  /-- The two untouched indices are distinct. -/
  hi_ne : i₀ ≠ i₁
  /-- All learned easy selector indices lie in `E_pref`. -/
  hdone_sub : doneSet ⊆ E_pref
  /-- Clause database equals `pitfallFormula m ++ learnt` where `learnt` consists exactly of the
  learned double-unit clauses for `doneSet`. -/
  hdb : ∃ learnt, S.db = pitfallFormula m ++ learnt ∧
    (∀ c ∈ learnt, ∃ i ∈ doneSet, c = [(easySelVar m i, true), (easySelVar m i, true)]) ∧
    (∀ i ∈ doneSet, [(easySelVar m i, true), (easySelVar m i, true)] ∈ learnt)
  /-- `ls` is a valid resolution proof from `easySubformula m i₀`. -/
  hproof : (easySubformula m i₀).IsProof ls
  /-- Every clause in `S.db` other than `easyClausePos m i₀` is already in `ls`. -/
  hdb_ls : ∀ c ∈ S.db, c ≠ easyClausePos m i₀ → c ∈ ls
  /-- All variable activities are nonnegative. -/
  hact_nonneg : ∀ v, 0 ≤ S.act v
  /-- Previously bumped easy variables sit strictly above all other variables. -/
  hB_gt : ∀ b ∈ doneBumped m doneSet, ∀ w ∉ doneBumped m doneSet, S.act w < S.act b
  /-- All unbumped variables have activity strictly below `S.bumpInc`. -/
  hrest_small : ∀ w ∉ doneBumped m doneSet, S.act w < S.bumpInc
  /-- Every variable strictly preceding `pitfallVar m j_star` in `varOrder` belongs to
  `doneBumped m doneSet ∪ P_pref`. -/
  hpref_sub : ∀ v, (varOrder S.act S.tie).idxOf v <
      (varOrder S.act S.tie).idxOf (pitfallVar m j_star) →
      v ∈ doneBumped m doneSet ∨ v ∈ P_pref
  /-- Bump increment is at least `1`. -/
  hbump : 1 ≤ S.bumpInc
  /-- Decay factor is positive. -/
  hdecay_pos : 0 < S.decay
  /-- Decay factor is at most `1`. -/
  hdecay_le : S.decay ≤ 1

/-! ### Trail invariants during a Phase-1 window -/

private def PreTrail (m : ℕ) (P_pref : Finset (Fin (pitfallNumVars m))) (E_pref : Finset (Fin m))
    (M : List (TrailEntry (pitfallNumVars m))) : Prop :=
  ∀ l ∈ trailLits M,
    (∃ t : Fin (hardCount m), l = (hardIdxVar m t, false) ∧ hardIdxVar m t ∈ P_pref) ∨
    (∃ i ∈ E_pref, l = (easyAuxVar m i, false)) ∨
    (∃ i ∈ E_pref, l = (easySelVar m i, true))

private theorem preTrail_hard_card_le {m : ℕ} {P_pref : Finset (Fin (pitfallNumVars m))}
    {E_pref : Finset (Fin m)} {M : List (TrailEntry (pitfallNumVars m))}
    (hpre : PreTrail m P_pref E_pref M) :
    ((hardVars m).filter fun v => v ∈ trailVars M).card ≤ P_pref.card := by
  refine Finset.card_le_card ?_
  intro v hv
  simp only [Finset.mem_filter, mem_hardVars_iff] at hv
  rcases mem_trailVars_iff.mp hv.2 with ht | hf
  · rcases hpre _ ht with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨i, _, h⟩
    · simp at h
    · simp at h
    · have h1 : v = easySelVar m i := congrArg Prod.fst h
      have := easySelVar_val_bounds m i
      have hv1 := hv.1
      rw [h1] at hv1
      omega
  · rcases hpre _ hf with ⟨t, h, htP⟩ | ⟨i, _, h⟩ | ⟨_, _, h⟩
    · have h1 : v = hardIdxVar m t := congrArg Prod.fst h
      exact h1 ▸ htP
    · have h1 : v = easyAuxVar m i := congrArg Prod.fst h
      have := easyAuxVar_val_bounds m i
      have hv1 := hv.1
      rw [h1] at hv1
      omega
    · simp at h

private theorem preTrail_pitfall_notMem {m : ℕ} {P_pref : Finset (Fin (pitfallNumVars m))}
    {E_pref : Finset (Fin m)} {M : List (TrailEntry (pitfallNumVars m))}
    (hpre : PreTrail m P_pref E_pref M) (j : Fin (hardCount m)) :
    pitfallVar m j ∉ trailVars M := by
  intro hmem
  rcases mem_trailVars_iff.mp hmem with ht | hf
  · rcases hpre _ ht with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨i, _, h⟩
    · simp at h
    · simp at h
    · exact pitfallVar_ne_easySelVar m j i (congrArg Prod.fst h)
  · rcases hpre _ hf with ⟨t, h, _⟩ | ⟨i, _, h⟩ | ⟨_, _, h⟩
    · exact pitfallVar_ne_hardIdxVar m j t (congrArg Prod.fst h)
    · exact pitfallVar_ne_easyAuxVar m j i (congrArg Prod.fst h)
    · simp at h

private theorem preTrail_easySel_notMem_of_notMem {m : ℕ}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {M : List (TrailEntry (pitfallNumVars m))} (hpre : PreTrail m P_pref E_pref M)
    {i : Fin m} (hi : i ∉ E_pref) : easySelVar m i ∉ trailVars M := by
  intro hmem
  rcases mem_trailVars_iff.mp hmem with ht | hf
  · rcases hpre _ ht with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨i', hi', h⟩
    · simp at h
    · simp at h
    · exact hi ((easySelVar_injective m (congrArg Prod.fst h)) ▸ hi')
  · rcases hpre _ hf with ⟨t, h, _⟩ | ⟨i', _, h⟩ | ⟨_, _, h⟩
    · exact hardIdxVar_ne_easySelVar m t i (congrArg Prod.fst h).symm
    · exact easySelVar_ne_easyAuxVar m i i' (congrArg Prod.fst h)
    · simp at h

private theorem preTrail_easySel_false_notMem {m : ℕ}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {M : List (TrailEntry (pitfallNumVars m))} (hpre : PreTrail m P_pref E_pref M) (i : Fin m) :
    (easySelVar m i, false) ∉ trailLits M := by
  intro hf
  rcases hpre _ hf with ⟨t, h, _⟩ | ⟨i', _, h⟩ | ⟨_, _, h⟩
  · exact hardIdxVar_ne_easySelVar m t i (congrArg Prod.fst h).symm
  · exact easySelVar_ne_easyAuxVar m i i' (congrArg Prod.fst h)
  · simp at h

private theorem preTrail_easyAux_true_notMem {m : ℕ}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {M : List (TrailEntry (pitfallNumVars m))} (hpre : PreTrail m P_pref E_pref M) (i : Fin m) :
    (easyAuxVar m i, true) ∉ trailLits M := by
  intro ht
  rcases hpre _ ht with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨i', _, h⟩
  · simp at h
  · simp at h
  · exact easySelVar_ne_easyAuxVar m i' i (congrArg Prod.fst h).symm

private theorem preTrail_hard_true_notMem {m : ℕ}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {M : List (TrailEntry (pitfallNumVars m))} (hpre : PreTrail m P_pref E_pref M)
    {v : Fin (pitfallNumVars m)} (hv : v ∈ hardVars m) :
    (v, true) ∉ trailLits M := by
  intro ht
  rw [mem_hardVars_iff] at hv
  rcases hpre _ ht with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨i, _, h⟩
  · simp at h
  · simp at h
  · have := easySelVar_val_bounds m i
    have h1 : v = easySelVar m i := congrArg Prod.fst h
    rw [h1] at hv
    omega

private theorem preTrail_clause_behavior {m : ℕ} {pol : ResetPolicy}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {j_star : Fin (hardCount m)} {i₀ i₁ : Fin m} {doneSet : Finset (Fin m)}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (hpt : PreTrapInv m pol P_pref E_pref j_star i₀ i₁ doneSet S ls)
    {M : List (TrailEntry (pitfallNumVars m))} (hpre : PreTrail m P_pref E_pref M)
    {c : Clause (Fin (pitfallNumVars m))} (hc : c ∈ S.db) :
    isFalsified M c = false ∧
      ∀ l, findUnitLit M c = some l → ∃ i ∈ E_pref, l = (easySelVar m i, true) := by
  rcases hpt.hdb with ⟨learnt, hdb_eq, hlearnt_only, _⟩
  rw [hdb_eq] at hc
  rcases List.mem_append.mp hc with hpf | hl
  · rcases mem_pitfallFormula_iff.mp hpf with hpu | hpb | hh | he
    · rcases mem_pitfallUnitClauses.mp hpu with ⟨j, t, rfl⟩
      have h1 : Std.Sat.Literal.negate (pitfallVar m j, true) ∉ trailLits M := fun h =>
        preTrail_pitfall_notMem hpre j
          (by simpa [Std.Sat.Literal.negate] using mem_trailVars_of_mem_trailLits h)
      have h2 : Std.Sat.Literal.negate (hardIdxVar m t, false) ∉ trailLits M := by
        simpa [Std.Sat.Literal.negate] using
          preTrail_hard_true_notMem hpre (mem_hardVars_iff.mpr (hardIdxVar_val_lt m t))
      have hres := not_falsified_and_not_unit_of_two_nonfalsified
        (l₁ := (pitfallVar m j, true)) (l₂ := (hardIdxVar m t, false))
        (mem_pitfallUnitClause.mpr (Or.inl rfl)) (mem_pitfallUnitClause.mpr (Or.inr rfl))
        (by simp) h1 h2
      exact ⟨hres.1, fun l hl => by simp [hres.2] at hl⟩
    · rcases mem_pitfallBigClauses.mp hpb with ⟨j, rfl⟩
      have hcard_un : 0 < ((hardVars m).filter fun v => v ∉ trailVars M).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := hardVars m)
          (p := fun v => v ∈ trailVars M)
        have hle := preTrail_hard_card_le hpre
        have hhc := card_hardVars m
        have hm := hpt.hm
        have hP : P_pref.card ≤ m := le_trans hpt.hPcard (Nat.sub_le m 3)
        have hceq := hardCount_eq m
        nlinarith
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_un
      simp only [Finset.mem_filter, mem_hardVars_iff] at hv
      let t : Fin (hardCount m) := ⟨v.1, hv.1⟩
      have htv : hardIdxVar m t = v := Fin.ext (hardIdxVar_val m t)
      have hres := not_falsified_and_not_unit_of_two_unassigned
        (mem_pitfallBigClause.mpr (Or.inl rfl))
        (mem_pitfallBigClause.mpr (Or.inr ⟨t, rfl⟩))
        (fun h => pitfallVar_ne_hardIdxVar m j t (congrArg Prod.fst h))
        (preTrail_pitfall_notMem hpre j) (htv ▸ hv.2)
      exact ⟨hres.1, fun l hl => by simp [hres.2] at hl⟩
    · rcases hardClauses_structure hh with ⟨hclen, hcnd, hcpos⟩ | ⟨u, v, huv, rfl⟩
      · have hcard_c : 1 < (c.toFinset.filter fun l => l.1 ∉ trailVars M).card := by
          have hsub : (c.toFinset.filter fun l => l.1 ∈ trailVars M).image Prod.fst ⊆
              (hardVars m).filter fun v => v ∈ trailVars M := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            simp only [Finset.mem_filter, List.mem_toFinset] at hl ⊢
            exact ⟨hardClauses_vars_mem_hardVars hh hl.1, hl.2⟩
          have hinj : Set.InjOn (Prod.fst : Literal (Fin (pitfallNumVars m)) → _)
              ((c.toFinset.filter fun l => l.1 ∈ trailVars M) : Set _) := by
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at ha hb
            exact Prod.ext hab ((hcpos a ha.1).trans (hcpos b hb.1).symm)
          have hle1 : (c.toFinset.filter fun l => l.1 ∈ trailVars M).card ≤ P_pref.card := by
            calc
              (c.toFinset.filter fun l => l.1 ∈ trailVars M).card
                = ((c.toFinset.filter fun l => l.1 ∈ trailVars M).image Prod.fst).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ ((hardVars m).filter fun v => v ∈ trailVars M).card :=
                  Finset.card_le_card hsub
              _ ≤ P_pref.card := preTrail_hard_card_le hpre
          have htot := Finset.card_filter_add_card_filter_not (s := c.toFinset)
            (p := fun l => l.1 ∈ trailVars M)
          rw [List.toFinset_card_of_nodup hcnd, hclen] at htot
          have := hpt.hm
          have := hpt.hPcard
          omega
        obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp hcard_c
        simp only [Finset.mem_filter, List.mem_toFinset] at hl₁ hl₂
        have hres := not_falsified_and_not_unit_of_two_unassigned hl₁.1 hl₂.1 hne hl₁.2 hl₂.2
        exact ⟨hres.1, fun l hl => by simp [hres.2] at hl⟩
      · have hu_hard : u ∈ hardVars m :=
          hardClauses_vars_mem_hardVars hh (l := (u, false)) List.mem_cons_self
        have hv_hard : v ∈ hardVars m :=
          hardClauses_vars_mem_hardVars hh (l := (v, false))
            (List.mem_cons_of_mem _ List.mem_cons_self)
        have hres := not_falsified_and_not_unit_of_two_nonfalsified
          (c := [(u, false), (v, false)]) (l₁ := (u, false)) (l₂ := (v, false)) List.mem_cons_self
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (fun h => huv (congrArg Prod.fst h))
          (by simpa [Std.Sat.Literal.negate] using preTrail_hard_true_notMem hpre hu_hard)
          (by simpa [Std.Sat.Literal.negate] using preTrail_hard_true_notMem hpre hv_hard)
        exact ⟨hres.1, fun l hl => by simp [hres.2] at hl⟩
    · rcases mem_easyClauses.mp he with rfl | ⟨i, rfl | rfl⟩
      · have hres := not_falsified_and_not_unit_of_two_unassigned
          (mem_easyTopClause.mpr ⟨i₀, rfl⟩) (mem_easyTopClause.mpr ⟨i₁, rfl⟩)
          (fun h => hpt.hi_ne (easySelVar_injective m (congrArg Prod.fst h)))
          (preTrail_easySel_notMem_of_notMem hpre hpt.hi₀)
          (preTrail_easySel_notMem_of_notMem hpre hpt.hi₁)
        exact ⟨hres.1, fun l hl => by simp [hres.2] at hl⟩
      · have hnf_s : Std.Sat.Literal.negate (easySelVar m i, true) ∉ trailLits M := by
          simpa [Std.Sat.Literal.negate] using preTrail_easySel_false_notMem hpre i
        constructor
        · rw [Bool.eq_false_iff]
          intro hf
          exact hnf_s ((trailFalsifies_iff.mp ((isFalsified_eq_true_iff M _).mp hf))
            (easySelVar m i, true) (mem_easyClausePos.mpr (Or.inl rfl)))
        · intro l hl
          obtain ⟨hlc, _, hrest, _⟩ := findUnitLit_spec hl
          rcases mem_easyClausePos.mp hlc with rfl | rfl
          · have haf : (easyAuxVar m i, false) ∈ trailLits M := by
              simpa [Std.Sat.Literal.negate] using
                hrest (easyAuxVar m i, true) (mem_easyClausePos.mpr (Or.inr rfl))
                  (fun h => easySelVar_ne_easyAuxVar m i i (congrArg Prod.fst h).symm)
            rcases hpre _ haf with ⟨t, h, _⟩ | ⟨i', hi', h⟩ | ⟨_, _, h⟩
            · exact absurd (congrArg Prod.fst h).symm (hardIdxVar_ne_easyAuxVar m t i)
            · exact ⟨i, (easyAuxVar_injective m (congrArg Prod.fst h)) ▸ hi', rfl⟩
            · simp at h
          · exact absurd (hrest (easySelVar m i, true) (mem_easyClausePos.mpr (Or.inl rfl))
              (fun h => easySelVar_ne_easyAuxVar m i i (congrArg Prod.fst h))) hnf_s
      · have hres := not_falsified_and_not_unit_of_two_nonfalsified
          (mem_easyClauseNeg.mpr (Or.inl rfl)) (mem_easyClauseNeg.mpr (Or.inr rfl))
          (fun h => easySelVar_ne_easyAuxVar m i i (congrArg Prod.fst h))
          (by simpa [Std.Sat.Literal.negate] using preTrail_easySel_false_notMem hpre i)
          (by simpa [Std.Sat.Literal.negate] using preTrail_easyAux_true_notMem hpre i)
        exact ⟨hres.1, fun l hl => by simp [hres.2] at hl⟩
  · rcases hlearnt_only c hl with ⟨i, hi_done, rfl⟩
    have hiE : i ∈ E_pref := hpt.hdone_sub hi_done
    have hnf_s : Std.Sat.Literal.negate (easySelVar m i, true) ∉ trailLits M := by
      simpa [Std.Sat.Literal.negate] using preTrail_easySel_false_notMem hpre i
    constructor
    · rw [Bool.eq_false_iff]
      intro hf
      exact hnf_s ((trailFalsifies_iff.mp ((isFalsified_eq_true_iff M _).mp hf))
        (easySelVar m i, true) List.mem_cons_self)
    · intro l hl
      obtain ⟨hlc, _, _, _⟩ := findUnitLit_spec hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
      rcases hlc with rfl | rfl <;> exact ⟨i, hiE, rfl⟩

private theorem unitPropagate_preTrail {m : ℕ} {pol : ResetPolicy}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {j_star : Fin (hardCount m)} {i₀ i₁ : Fin m} {doneSet : Finset (Fin m)}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (hpt : PreTrapInv m pol P_pref E_pref j_star i₀ i₁ doneSet S ls)
    {M : List (TrailEntry (pitfallNumVars m))} (hinv : TrailInv S.db M)
    (hpre : PreTrail m P_pref E_pref M) :
    ∃ M', unitPropagate S.db M = .quiescent M' ∧
      TrailInv S.db M' ∧ unitStep S.db M' = .done ∧
      PreTrail m P_pref E_pref M' ∧ M.length ≤ M'.length := by
  have hfuel : ∀ (fuel : ℕ) (M : List (TrailEntry (pitfallNumVars m))),
      TrailInv S.db M → PreTrail m P_pref E_pref M →
      pitfallNumVars m - M.length < fuel →
      ∃ M', unitPropagateFuel fuel S.db M = .quiescent M' ∧
        TrailInv S.db M' ∧ unitStep S.db M' = .done ∧
        PreTrail m P_pref E_pref M' ∧ M.length ≤ M'.length := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; omega
    | succ fuel ih =>
      intro M hinv hpre hflt
      rw [unitPropagateFuel_succ]
      have hspec := unitStep_spec S.db M
      cases hstep : unitStep S.db M with
      | conflict c =>
        rw [hstep] at hspec
        have hnf := (preTrail_clause_behavior hpt hpre hspec.1).1
        rw [Bool.eq_false_iff] at hnf
        exact absurd ((isFalsified_eq_true_iff M c).mpr hspec.2) hnf
      | done =>
        exact ⟨M, rfl, hinv, hstep, hpre, le_rfl⟩
      | prop l r =>
        rw [hstep] at hspec
        obtain ⟨hlr, hv, hfalse, _⟩ := findUnitLit_spec hspec.2
        obtain ⟨i, hiE, rfl⟩ := (preTrail_clause_behavior hpt hpre hspec.1).2 l hspec.2
        have hinv' := hinv.push_prop hspec.1 hlr hv hfalse (trailLevel M)
        have hpre' : PreTrail m P_pref E_pref
            (⟨(easySelVar m i, true), trailLevel M, some r⟩ :: M) := by
          intro x hx
          rw [trailLits_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inr (Or.inr ⟨i, hiE, rfl⟩)
          · exact hpre x hx'
        have hlen' := length_le_of_nodup_trailVars hinv'.nodup
        obtain ⟨M', hres', hinv'', hdone'', hpre'', hle''⟩ :=
          ih _ hinv' hpre' (by simp only [List.length_cons] at hlen' ⊢; omega)
        exact ⟨M', hres', hinv'', hdone'', hpre'', by simp only [List.length_cons] at hle''; omega⟩
  rw [unitPropagate_eq]
  exact hfuel (pitfallNumVars m + 1) M hinv hpre (by omega)

/-! ### Pitfall trigger propagation and conflict -/

private structure PitfallPropInv (m : ℕ) (E_pref : Finset (Fin m)) (j_star : Fin (hardCount m))
    (lv : ℕ) (S : SolverState (pitfallNumVars m))
    (M : List (TrailEntry (pitfallNumVars m))) : Prop where
  hinv : TrailInv S.db M
  hlv : trailLevel M = lv
  hlv_pos : 0 < lv
  hp_fals : (pitfallVar m j_star, false) ∈ trailLits M
  hlits : ∀ l ∈ trailLits M,
    l = (pitfallVar m j_star, false) ∨
    (∃ t : Fin (hardCount m), l = (hardIdxVar m t, false)) ∨
    (∃ j : Fin (hardCount m), j ≠ j_star ∧ l = (pitfallVar m j, true)) ∨
    (∃ i ∈ E_pref, l = (easyAuxVar m i, false)) ∨
    (∃ i ∈ E_pref, l = (easySelVar m i, true))
  hreas : ∀ M₁ e M₂, M = M₁ ++ e :: M₂ → ∀ r, e.reason = some r →
    e.lit.1 ∈ hardVars m ∨ e.lit.1 = pitfallVar m j_star →
    ∀ l ∈ r, l.1 ∈ hardVars m ∨ l.1 = pitfallVar m j_star

private theorem unitPropagate_pitfall_trigger {m : ℕ} {pol : ResetPolicy}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {j_star : Fin (hardCount m)} {i₀ i₁ : Fin m} {doneSet : Finset (Fin m)}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (hpt : PreTrapInv m pol P_pref E_pref j_star i₀ i₁ doneSet S ls)
    {M : List (TrailEntry (pitfallNumVars m))} (hinv : TrailInv S.db M)
    (hpre : PreTrail m P_pref E_pref M) :
    ∃ M', unitPropagate S.db (⟨(pitfallVar m j_star, false), trailLevel M + 1, none⟩ :: M) =
      .conflict M' (pitfallBigClause m j_star) ∧
      PitfallPropInv m E_pref j_star (trailLevel M + 1) S M' := by
  rcases hpt.hdb with ⟨learnt, hdb_eq, _, _⟩
  have hstep_prop : ∀ (M' : List (TrailEntry (pitfallNumVars m))),
      PitfallPropInv m E_pref j_star (trailLevel M + 1) S M' →
      (∃ t : Fin (hardCount m),
        unitStep S.db M' = .prop (hardIdxVar m t, false) (pitfallUnitClause m j_star t)) ∨
      (∃ j : Fin (hardCount m), j ≠ j_star ∧
        unitStep S.db M' = .prop (pitfallVar m j, true) (pitfallBigClause m j)) ∨
      unitStep S.db M' = .conflict (pitfallBigClause m j_star) := by
    intro M' hpp
    have hno_hard_true : ∀ t : Fin (hardCount m), (hardIdxVar m t, true) ∉ trailLits M' := by
      intro t ht
      rcases hpp.hlits _ ht with h | ⟨_, h⟩ | ⟨j, _, h⟩ | ⟨_, _, h⟩ | ⟨i, _, h⟩
      · simp at h
      · simp at h
      · exact pitfallVar_ne_hardIdxVar m j t (congrArg Prod.fst h).symm
      · simp at h
      · exact hardIdxVar_ne_easySelVar m t i (congrArg Prod.fst h)
    have hno_other_pit_false : ∀ j : Fin (hardCount m), j ≠ j_star →
        (pitfallVar m j, false) ∉ trailLits M' := by
      intro j hne hf
      rcases hpp.hlits _ hf with h | ⟨t, h⟩ | ⟨_, _, h⟩ | ⟨i, _, h⟩ | ⟨_, _, h⟩
      · exact hne (pitfallVar_injective m (congrArg Prod.fst h))
      · exact pitfallVar_ne_hardIdxVar m j t (congrArg Prod.fst h)
      · simp at h
      · exact pitfallVar_ne_easyAuxVar m j i (congrArg Prod.fst h)
      · simp at h
    by_cases hall : ∀ t : Fin (hardCount m), hardIdxVar m t ∈ trailVars M'
    · have hall_false : ∀ t : Fin (hardCount m), (hardIdxVar m t, false) ∈ trailLits M' := by
        intro t
        rcases mem_trailVars_iff.mp (hall t) with ht | hf
        · exact absurd ht (hno_hard_true t)
        · exact hf
      have hpu_done : unitStep (pitfallUnitClauses m) M' = .done := by
        refine unitStep_eq_done_of_all fun c hc => ?_
        rcases mem_pitfallUnitClauses.mp hc with ⟨j, t, rfl⟩
        exact not_falsified_and_not_unit_of_satisfied hpp.hinv.nodup
          (mem_pitfallUnitClause.mpr (Or.inr rfl)) (hall_false t)
      have hpb_res : (∃ j : Fin (hardCount m), j ≠ j_star ∧
          unitStep (pitfallBigClauses m) M' = .prop (pitfallVar m j, true) (pitfallBigClause m j)) ∨
          unitStep (pitfallBigClauses m) M' = .conflict (pitfallBigClause m j_star) := by
        have hspec_pb := unitStep_spec (pitfallBigClauses m) M'
        cases hst : unitStep (pitfallBigClauses m) M' with
        | done =>
          rw [hst] at hspec_pb
          have hmem : pitfallBigClause m j_star ∈ pitfallBigClauses m :=
            mem_pitfallBigClauses.mpr ⟨j_star, rfl⟩
          exfalso
          apply (hspec_pb _ hmem).1
          rw [trailFalsifies_iff]
          intro l hl
          rcases mem_pitfallBigClause.mp hl with rfl | ⟨t, rfl⟩
          · exact hpp.hp_fals
          · exact hall_false t
        | conflict c =>
          rw [hst] at hspec_pb
          rcases mem_pitfallBigClauses.mp hspec_pb.1 with ⟨j, rfl⟩
          have hpf : (pitfallVar m j, false) ∈ trailLits M' :=
            (trailFalsifies_iff.mp hspec_pb.2) (pitfallVar m j, true)
              (mem_pitfallBigClause.mpr (Or.inl rfl))
          by_cases hjj : j = j_star
          · subst hjj; exact Or.inr rfl
          · exact absurd hpf (hno_other_pit_false j hjj)
        | prop l c =>
          rw [hst] at hspec_pb
          rcases mem_pitfallBigClauses.mp hspec_pb.1 with ⟨j, rfl⟩
          obtain ⟨hlc, hl_un, _, _⟩ := findUnitLit_spec hspec_pb.2
          rcases mem_pitfallBigClause.mp hlc with rfl | ⟨t, rfl⟩
          · have hne : j ≠ j_star := by
              intro heq; subst heq
              exact hl_un
                (mem_trailVars_of_mem_trailLits (l := (pitfallVar m j, false)) hpp.hp_fals)
            exact Or.inl ⟨j, hne, rfl⟩
          · exact absurd (hall t) hl_un
      rw [hdb_eq, pitfallFormula_eq_append, List.append_assoc, List.append_assoc,
        List.append_assoc, unitStep_append_of_done hpu_done]
      rcases hpb_res with ⟨j, hne, hst⟩ | hst
      · rw [unitStep_append_of_ne_done (by rw [hst]; simp), hst]
        exact Or.inr (Or.inl ⟨j, hne, rfl⟩)
      · rw [unitStep_append_of_ne_done (by rw [hst]; simp), hst]
        exact Or.inr (Or.inr rfl)
    · push Not at hall
      rcases hall with ⟨t₀, ht₀_un⟩
      have hpu_res : ∃ t : Fin (hardCount m),
          unitStep (pitfallUnitClauses m) M' =
            .prop (hardIdxVar m t, false) (pitfallUnitClause m j_star t) := by
        have hspec_pu := unitStep_spec (pitfallUnitClauses m) M'
        cases hst : unitStep (pitfallUnitClauses m) M' with
        | done =>
          rw [hst] at hspec_pu
          have hmem : pitfallUnitClause m j_star t₀ ∈ pitfallUnitClauses m :=
            mem_pitfallUnitClauses.mpr ⟨j_star, t₀, rfl⟩
          have hunit : findUnitLit M' (pitfallUnitClause m j_star t₀) =
              some (hardIdxVar m t₀, false) := by
            refine findUnitLit_of_unit hpp.hinv.nodup
              (mem_pitfallUnitClause.mpr (Or.inr rfl)) ht₀_un ?_
            intro l' hl' hne
            rcases mem_pitfallUnitClause.mp hl' with rfl | rfl
            · exact hpp.hp_fals
            · exact absurd rfl hne
          have := (hspec_pu _ hmem).2
          rw [hunit] at this
          simp at this
        | conflict c =>
          rw [hst] at hspec_pu
          rcases mem_pitfallUnitClauses.mp hspec_pu.1 with ⟨_, t, rfl⟩
          have ht_true : (hardIdxVar m t, true) ∈ trailLits M' := by
            simpa [Std.Sat.Literal.negate] using
              (trailFalsifies_iff.mp hspec_pu.2) (hardIdxVar m t, false)
                (mem_pitfallUnitClause.mpr (Or.inr rfl))
          exact absurd ht_true (hno_hard_true t)
        | prop l c =>
          rw [hst] at hspec_pu
          rcases mem_pitfallUnitClauses.mp hspec_pu.1 with ⟨j, t, rfl⟩
          obtain ⟨hlc, _, hrest, _⟩ := findUnitLit_spec hspec_pu.2
          rcases mem_pitfallUnitClause.mp hlc with rfl | rfl
          · have ht_true : (hardIdxVar m t, true) ∈ trailLits M' := by
              simpa [Std.Sat.Literal.negate] using
                hrest (hardIdxVar m t, false) (mem_pitfallUnitClause.mpr (Or.inr rfl)) (by simp)
            exact absurd ht_true (hno_hard_true t)
          · have hpf : (pitfallVar m j, false) ∈ trailLits M' :=
              hrest (pitfallVar m j, true) (mem_pitfallUnitClause.mpr (Or.inl rfl)) (by simp)
            by_cases hjj : j = j_star
            · subst hjj; exact ⟨t, rfl⟩
            · exact absurd hpf (hno_other_pit_false j hjj)
      rcases hpu_res with ⟨t, hst⟩
      rw [hdb_eq, pitfallFormula_eq_append, List.append_assoc, List.append_assoc,
        List.append_assoc, unitStep_append_of_ne_done (by rw [hst]; simp), hst]
      exact Or.inl ⟨t, rfl⟩
  have hfuel : ∀ (fuel : ℕ) (M' : List (TrailEntry (pitfallNumVars m))),
      PitfallPropInv m E_pref j_star (trailLevel M + 1) S M' →
      pitfallNumVars m - M'.length < fuel →
      ∃ M'', unitPropagateFuel fuel S.db M' = .conflict M'' (pitfallBigClause m j_star) ∧
        PitfallPropInv m E_pref j_star (trailLevel M + 1) S M'' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; omega
    | succ fuel ih =>
      intro M' hpp hflt
      rw [unitPropagateFuel_succ]
      have hspec := unitStep_spec S.db M'
      rcases hstep_prop M' hpp with ⟨t, hst⟩ | ⟨j, hne, hst⟩ | hst
      · rw [hst] at hspec ⊢
        dsimp only
        obtain ⟨hlr, hv, hfalse, _⟩ := findUnitLit_spec hspec.2
        have hinv' := hpp.hinv.push_prop hspec.1 hlr hv hfalse (trailLevel M')
        have hpp' : PitfallPropInv m E_pref j_star (trailLevel M + 1) S
            (⟨(hardIdxVar m t, false), trailLevel M', some (pitfallUnitClause m j_star t)⟩ ::
              M') := by
          refine ⟨hinv', by simp [hpp.hlv], hpp.hlv_pos,
            by rw [trailLits_cons]; exact List.mem_cons_of_mem _ hpp.hp_fals, ?_, ?_⟩
          · intro x hx
            rw [trailLits_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact Or.inr (Or.inl ⟨t, rfl⟩)
            · exact hpp.hlits x hx'
          · intro M₁ e M₂ heq r hr heS l hl
            cases M₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, _⟩
              simp only [Option.some.injEq] at hr
              subst hr
              rcases mem_pitfallUnitClause.mp hl with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (mem_hardVars_iff.mpr (hardIdxVar_val_lt m t))
            | cons a M₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact hpp.hreas M₁' e M₂ heq.2 r hr heS l hl
        have hlen' := length_le_of_nodup_trailVars hinv'.nodup
        exact ih _ hpp' (by simp only [List.length_cons] at hlen' ⊢; omega)
      · rw [hst] at hspec ⊢
        dsimp only
        obtain ⟨hlr, hv, hfalse, _⟩ := findUnitLit_spec hspec.2
        have hinv' := hpp.hinv.push_prop hspec.1 hlr hv hfalse (trailLevel M')
        have hpp' : PitfallPropInv m E_pref j_star (trailLevel M + 1) S
            (⟨(pitfallVar m j, true), trailLevel M', some (pitfallBigClause m j)⟩ :: M') := by
          refine ⟨hinv', by simp [hpp.hlv], hpp.hlv_pos,
            by rw [trailLits_cons]; exact List.mem_cons_of_mem _ hpp.hp_fals, ?_, ?_⟩
          · intro x hx
            rw [trailLits_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact Or.inr (Or.inr (Or.inl ⟨j, hne, rfl⟩))
            · exact hpp.hlits x hx'
          · intro M₁ e M₂ heq r hr heS l hl
            cases M₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, _⟩
              dsimp only at heS
              rcases heS with hh | hp
              · rw [mem_hardVars_iff] at hh
                have := pitfallVar_val_bounds m j
                omega
              · exact absurd (pitfallVar_injective m hp) hne
            | cons a M₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact hpp.hreas M₁' e M₂ heq.2 r hr heS l hl
        have hlen' := length_le_of_nodup_trailVars hinv'.nodup
        exact ih _ hpp' (by simp only [List.length_cons] at hlen' ⊢; omega)
      · rw [hst]
        exact ⟨M', rfl, hpp⟩
  have hinv₀ : TrailInv S.db (⟨(pitfallVar m j_star, false), trailLevel M + 1, none⟩ :: M) :=
    hinv.push_decision (l := (pitfallVar m j_star, false))
      (preTrail_pitfall_notMem hpre j_star) (trailLevel M + 1)
  have hpp₀ : PitfallPropInv m E_pref j_star (trailLevel M + 1) S
      (⟨(pitfallVar m j_star, false), trailLevel M + 1, none⟩ :: M) := by
    refine ⟨hinv₀, trailLevel_cons_none _ _ _, Nat.succ_pos _,
      by rw [trailLits_cons]; exact List.mem_cons_self, ?_, ?_⟩
    · intro x hx
      rw [trailLits_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · rcases hpre x hx' with ⟨t, h, _⟩ | ⟨i, hiE, h⟩ | ⟨i, hiE, h⟩
        · exact Or.inr (Or.inl ⟨t, h⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiE, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hiE, h⟩)))
    · intro M₁ e M₂ heq r hr heS _ _
      cases M₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        simp at hr
      | cons a M₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have heM : e.lit ∈ trailLits M := by
          have : e ∈ M := by rw [heq.2]; exact List.mem_append_right _ List.mem_cons_self
          exact mem_trailLits_of_mem this
        rcases hpre e.lit heM with ⟨t, he_eq, _⟩ | ⟨i, _, he_eq⟩ | ⟨i, _, he_eq⟩
        · exfalso
          have hinv_e := hinv.reasons M₁' e M₂ heq.2 r hr
          have hpre_M₂ : PreTrail m P_pref E_pref M₂ := fun l hl => hpre l (by
            rw [heq.2, trailLits_append, trailLits_cons]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hl))
          have hinv_M₂ : TrailInv S.db M₂ := by
            have hdrop : ∀ p (h : TrailInv S.db (p ++ e :: M₂)), TrailInv S.db M₂ := by
              intro p
              induction p with
              | nil => intro h; exact h.tail
              | cons _ rest ihp => intro h; exact ihp h.tail
            exact hdrop M₁' (heq.2 ▸ hinv)
          have he_un2 : e.lit.1 ∉ trailVars M₂ := by
            have hnd : (trailVars (M₁' ++ e :: M₂)).Nodup := heq.2 ▸ hinv.nodup
            rw [trailVars_append, List.nodup_append, trailVars_cons] at hnd
            exact (List.nodup_cons.mp hnd.2.1).1
          have hunit2 := findUnitLit_of_unit hinv_M₂.nodup hinv_e.2.1 he_un2 hinv_e.2.2
          obtain ⟨i, _, heq_s⟩ := (preTrail_clause_behavior hpt hpre_M₂ hinv_e.1).2 e.lit hunit2
          rw [he_eq] at heq_s
          simp at heq_s
        · exfalso
          rw [he_eq] at heS
          dsimp only at heS
          rcases heS with hh | hp
          · rw [mem_hardVars_iff] at hh
            have := easyAuxVar_val_bounds m i; omega
          · exact pitfallVar_ne_easyAuxVar m j_star i hp.symm
        · exfalso
          rw [he_eq] at heS
          dsimp only at heS
          rcases heS with hh | hp
          · rw [mem_hardVars_iff] at hh
            have := easySelVar_val_bounds m i; omega
          · exact pitfallVar_ne_easySelVar m j_star i hp.symm
  rw [unitPropagate_eq]
  exact hfuel (pitfallNumVars m + 1) _ hpp₀ (by omega)

/-! ### Phase 1 window step and full lower bound -/

/-- Single-window Phase-1 step: starting from `PreTrapInv`, `runWindow S` always returns
`.conflict S' _ _`, and after `applyPolicy pol S' π`, either:
- an easy selector `i ∈ E_pref \ doneSet` conflicted and `PreTrapInv` is preserved with
  `insert i doneSet`, or
- `pitfallVar m j_star` was decided and the solver enters `TrappedInv`. -/
theorem preTrapInv_window_step {m : ℕ} {pol : ResetPolicy}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {j_star : Fin (hardCount m)} {i₀ i₁ : Fin m} {doneSet : Finset (Fin m)}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (hpt : PreTrapInv m pol P_pref E_pref j_star i₀ i₁ doneSet S ls)
    (π : Equiv.Perm (Fin (pitfallNumVars m))) :
    match runWindow S with
    | .sat _ => False
    | .unsat _ _ => False
    | .conflict S' _ _ =>
      ∃ ls', ls'.length ≤ ls.length + pitfallNumVars m ∧
        ((∃ i ∈ E_pref, i ∉ doneSet ∧
            PreTrapInv m pol P_pref E_pref j_star i₀ i₁ (insert i doneSet)
              (applyPolicy pol S' π) ls') ∨
         (∃ G : Finset (Fin (pitfallNumVars m)),
            TrappedInv m pol G i₀ i₁ (applyPolicy pol S' π) ls')) := by
  have hfuel_step : ∀ (fuel : ℕ) (M : List (TrailEntry (pitfallNumVars m))),
      TrailInv S.db M → PreTrail m P_pref E_pref M →
      pitfallNumVars m - M.length < fuel →
      match runWindowFuel fuel S M with
      | .sat _ => False
      | .unsat _ _ => False
      | .conflict S' _ _ =>
        ∃ ls', ls'.length ≤ ls.length + pitfallNumVars m ∧
          ((∃ i ∈ E_pref, i ∉ doneSet ∧
              PreTrapInv m pol P_pref E_pref j_star i₀ i₁ (insert i doneSet)
                (applyPolicy pol S' π) ls') ∨
           (∃ G : Finset (Fin (pitfallNumVars m)),
              TrappedInv m pol G i₀ i₁ (applyPolicy pol S' π) ls')) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; omega
    | succ fuel ih =>
      intro M hinv hpre hflt
      rw [runWindowFuel_succ]
      obtain ⟨M', hup, hinv', hdone', hpre', hMle⟩ := unitPropagate_preTrail hpt hinv hpre
      rw [hup]
      dsimp only
      cases hpick : pickBranchVar S.act S.tie M' with
      | none =>
        exact preTrail_pitfall_notMem hpre' j_star
          (pickBranchVar_none_spec hpick (pitfallVar m j_star))
      | some v =>
        dsimp only
        obtain ⟨hv_un, hv_min⟩ := pickBranchVar_some_spec hpick
        have hle_j : (varOrder S.act S.tie).idxOf v ≤
            (varOrder S.act S.tie).idxOf (pitfallVar m j_star) :=
          hv_min (pitfallVar m j_star) (preTrail_pitfall_notMem hpre' j_star)
        rcases eq_or_lt_of_le hle_j with heq_idx | hlt_idx
        · have hv_eq : v = pitfallVar m j_star := by
            have hlt1 := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie v)
            have hlt2 := List.idxOf_lt_length_of_mem
              (mem_varOrder S.act S.tie (pitfallVar m j_star))
            rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
            congr 1
          subst hv_eq
          have hfuel_pos : 0 < fuel := by
            have hlen' := length_le_of_nodup_trailVars
              (hinv'.push_decision (l := (pitfallVar m j_star, false)) hv_un
                (trailLevel M' + 1)).nodup
            simp only [List.length_cons] at hlen'
            omega
          obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
          rw [runWindowFuel_succ]
          obtain ⟨M'', htrig, hpp⟩ := unitPropagate_pitfall_trigger hpt hinv' hpre'
          rw [htrig]
          dsimp only
          have hlv_ne : trailLevel M'' ≠ 0 := by
            have := hpp.hlv; have := hpp.hlv_pos; omega
          simp only [hlv_ne, ↓reduceIte]
          set c := pitfallBigClause m j_star
          set res := analyzeConflict M'' c
          set S' := vsidsBump { S with db := S.db ++ [res.1] } res.2.2
          set ls' := res.2.1 ++ ls
          set G : Finset (Fin (pitfallNumVars m)) :=
            hardVars m ∪ ({pitfallVar m j_star} ∪ doneBumped m doneSet)
          have hcdb : c ∈ S.db := by
            rcases hpt.hdb with ⟨_, hdb_eq, _, _⟩
            rw [hdb_eq]
            exact List.mem_append_left _ (mem_pitfallFormula_iff.mpr
              (Or.inr (Or.inl (mem_pitfallBigClauses.mpr ⟨j_star, rfl⟩))))
          have hspec_up := unitPropagate_spec
            (hinv'.push_decision (l := (pitfallVar m j_star, false)) hv_un (trailLevel M' + 1))
          rw [htrig] at hspec_up
          have hfals : trailFalsifies M'' c := hspec_up.2.2.1
          set Hset : Set (Fin (pitfallNumVars m)) :=
            { x | x ∈ hardVars m ∨ x = pitfallVar m j_star }
          have hdb_ls_H : ∀ r ∈ S.db, (∀ l ∈ r, l.1 ∈ Hset) → r ∈ ls := by
            intro r hr hrH
            refine hpt.hdb_ls r hr ?_
            intro heq
            subst heq
            have hsel := hrH (easySelVar m i₀, true) (mem_easyClausePos.mpr (Or.inl rfl))
            rcases hsel with hh | hp
            · rw [mem_hardVars_iff] at hh
              dsimp only at hh
              have := easySelVar_val_bounds m i₀; omega
            · exact pitfallVar_ne_easySelVar m j_star i₀ hp.symm
          have hc_supp : ∀ l ∈ c, l.1 ∈ Hset := by
            intro l hl
            rcases mem_pitfallBigClause.mp hl with rfl | ⟨t, rfl⟩
            · exact Or.inr rfl
            · exact Or.inl (mem_hardVars_iff.mpr (hardIdxVar_val_lt m t))
          have ha := analyzeConflict_spec hpt.hproof hpp.hinv hcdb hfals
            (S := Hset) hdb_ls_H hc_supp hpp.hreas
          have hMlen := length_le_of_nodup_trailVars hpp.hinv.nodup
          have hlen' : ls'.length ≤ ls.length + pitfallNumVars m := by
            have hres_len : res.2.1.length ≤ M''.length := ha.2.2.2.1
            simp only [ls', List.length_append]
            omega
          have hG_hard : hardVars m ⊆ G := Finset.subset_union_left
          have hG_card : G.card ≤ hardCount m + 2 * m := by
            have h1 : G.card ≤ (hardVars m).card +
                ({pitfallVar m j_star} ∪ doneBumped m doneSet).card := Finset.card_union_le _ _
            have h2 : ({pitfallVar m j_star} ∪ doneBumped m doneSet).card ≤
                1 + (doneBumped m doneSet).card := by
              simpa using Finset.card_union_le {pitfallVar m j_star} (doneBumped m doneSet)
            have h3 := card_doneBumped_le m doneSet
            have h4 : doneSet.card ≤ E_pref.card := Finset.card_le_card hpt.hdone_sub
            have h5 := hpt.hE_card
            have h6 := card_hardVars m
            have h7 := hpt.hm
            omega
          have hG_easy_closed : ∀ i : Fin m, easySelVar m i ∈ G ↔ easyAuxVar m i ∈ G := by
            intro i
            simp only [G, Finset.mem_union, Finset.mem_singleton, mem_hardVars_iff,
              mem_doneBumped_iff]
            constructor
            · rintro (hh | hp | ⟨j, hj, heq | heq⟩)
              · have := easySelVar_val_bounds m i; omega
              · exact absurd hp.symm (pitfallVar_ne_easySelVar m j_star i)
              · exact Or.inr (Or.inr ⟨j, hj, Or.inr (by rw [easySelVar_injective m heq])⟩)
              · exact absurd heq (easySelVar_ne_easyAuxVar m i j)
            · rintro (hh | hp | ⟨j, hj, heq | heq⟩)
              · have := easyAuxVar_val_bounds m i; omega
              · exact absurd hp.symm (pitfallVar_ne_easyAuxVar m j_star i)
              · exact absurd heq.symm (easySelVar_ne_easyAuxVar m j i)
              · exact Or.inr (Or.inr ⟨j, hj, Or.inl (by rw [easyAuxVar_injective m heq])⟩)
          have hG_not_i : ∀ i, i ∉ E_pref → easySelVar m i ∉ G := by
            intro i hi hmem
            simp only [G, Finset.mem_union, Finset.mem_singleton, mem_hardVars_iff,
              mem_doneBumped_iff] at hmem
            rcases hmem with hh | hp | ⟨j, hj, heq | heq⟩
            · have := easySelVar_val_bounds m i; omega
            · exact pitfallVar_ne_easySelVar m j_star i hp.symm
            · exact hi ((easySelVar_injective m heq) ▸ hpt.hdone_sub hj)
            · exact easySelVar_ne_easyAuxVar m i j heq
          have hbumped_sub_G : ∀ v ∈ res.2.2, v ∈ G := by
            intro v hv
            rcases ha.2.2.2.2.2.2 v hv with hh | hp
            · exact Finset.mem_union_left _ hh
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hp))
          have hH_bumped : ∀ u, u ∈ hardVars m ∨ u = pitfallVar m j_star → u ∈ res.2.2 := by
            intro u hu
            rcases hu with hh | rfl
            · rw [mem_hardVars_iff] at hh
              let t : Fin (hardCount m) := ⟨u.1, hh⟩
              have ht : hardIdxVar m t = u := Fin.ext (hardIdxVar_val m t)
              rw [← ht]
              exact mem_bumped_of_mem_conflict M'' c (mem_pitfallBigClause.mpr (Or.inr ⟨t, rfl⟩))
            · exact mem_bumped_of_mem_conflict M'' c (mem_pitfallBigClause.mpr (Or.inl rfl))
          have hact' : ∀ u ∈ G, ∀ w ∉ G, S'.act w < S'.act u := by
            intro u hu w hw
            have hw_not_b : w ∉ res.2.2 := fun h => hw (hbumped_sub_G w h)
            have hw_not_B : w ∉ doneBumped m doneSet := fun h =>
              hw (Finset.mem_union_right _ (Finset.mem_union_right _ h))
            dsimp only [S']
            rw [vsidsBump_act, vsidsBump_act]
            simp only [hw_not_b, ↓reduceIte]
            simp only [G, Finset.mem_union, Finset.mem_singleton] at hu
            rcases hu with hh | hp | hB
            · have hub : u ∈ res.2.2 := hH_bumped u (Or.inl hh)
              simp only [hub, ↓reduceIte]
              linarith [hpt.hact_nonneg u, hpt.hrest_small w hw_not_B]
            · have hub : u ∈ res.2.2 := hH_bumped u (Or.inr hp)
              simp only [hub, ↓reduceIte]
              linarith [hpt.hact_nonneg u, hpt.hrest_small w hw_not_B]
            · have h1 := hpt.hB_gt u hB w hw_not_B
              split_ifs
              · linarith [hpt.hbump]
              · exact h1
          have hact_pol : ∀ u ∈ G, ∀ w ∉ G,
              (applyPolicy pol S' π).act w < (applyPolicy pol S' π).act u := by
            rcases hpt.hpol with rfl | ⟨k, rfl, hk⟩
            · rw [applyPolicy_restart]; exact hact'
            · rw [applyPolicy_partialReset]
              exact partialReset_preserves_act_sep π (le_trans hG_card hk) hact'
          have hpol_G : pol = .restart ∨ ∃ k, pol = .partialReset k ∧ G.card ≤ k := by
            rcases hpt.hpol with rfl | ⟨k, rfl, hk⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨k, rfl, le_trans hG_card hk⟩
          have hdb_sub : ∃ learnt', (applyPolicy pol S' π).db = pitfallFormula m ++ learnt' ∧
              ∀ c' ∈ learnt', ∀ l ∈ c', l.1 ∈ G := by
            rcases hpt.hdb with ⟨learnt, hdb_eq, hlearnt_only, _⟩
            refine ⟨learnt ++ [res.1], ?_, ?_⟩
            · rw [applyPolicy_db]; dsimp only [S']; rw [vsidsBump_db, hdb_eq, List.append_assoc]
            · intro c' hc' l hl
              rcases List.mem_append.mp hc' with h1 | h2
              · rcases hlearnt_only c' h1 with ⟨i, hi_done, rfl⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                have hls : l.1 = easySelVar m i := by rcases hl with rfl | rfl <;> rfl
                rw [hls]
                exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (mem_doneBumped_iff.mpr ⟨i, hi_done, Or.inl rfl⟩))
              · simp only [List.mem_singleton] at h2
                subst h2
                rcases ha.2.2.2.2.2.1 l hl with hh | hp
                · exact Finset.mem_union_left _ hh
                · exact Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_singleton.mpr hp))
          have hdb_ls' : ∀ r ∈ (applyPolicy pol S' π).db, (∀ l ∈ r, l.1 ∈ G) → r ∈ ls' := by
            intro r hr hrG
            rw [applyPolicy_db] at hr
            dsimp only [S'] at hr
            rw [vsidsBump_db] at hr
            rcases List.mem_append.mp hr with hrS | hrNew
            · refine List.mem_append_right _ (hpt.hdb_ls r hrS ?_)
              intro heq; subst heq
              exact hG_not_i i₀ hpt.hi₀ (hrG _ (mem_easyClausePos.mpr (Or.inl rfl)))
            · simp only [List.mem_singleton] at hrNew
              subst hrNew
              exact ha.2.2.1
          have hbump_pol : 0 < (applyPolicy pol S' π).bumpInc := by
            rw [applyPolicy_bumpInc]; dsimp only [S']; rw [vsidsBump_bumpInc]
            exact div_pos (by linarith [hpt.hbump]) hpt.hdecay_pos
          have hdecay_pol : 0 < (applyPolicy pol S' π).decay := by
            rw [applyPolicy_decay]; dsimp only [S']; rw [vsidsBump_decay]; exact hpt.hdecay_pos
          exact ⟨ls', hlen', Or.inr ⟨G, ⟨hpt.hi_ne, hG_hard, hG_easy_closed,
            hG_not_i i₀ hpt.hi₀, hG_not_i i₁ hpt.hi₁, hpol_G, hact_pol, hbump_pol, hdecay_pol,
            hdb_sub, ha.2.1, hdb_ls'⟩⟩⟩
        · have hv_mem := hpt.hpref_sub v hlt_idx
          rcases var_classify v with ⟨t, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
          · have htP : hardIdxVar m t ∈ P_pref := by
              rcases hv_mem with hB | hP
              · exact absurd hB (hardVar_notMem_doneBumped
                  (mem_hardVars_iff.mpr (hardIdxVar_val_lt m t)))
              · exact hP
            have hinv'' := hinv'.push_decision (l := (hardIdxVar m t, false)) hv_un
              (trailLevel M' + 1)
            have hpre'' : PreTrail m P_pref E_pref
                (⟨(hardIdxVar m t, false), trailLevel M' + 1, none⟩ :: M') := by
              intro x hx
              rw [trailLits_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact Or.inl ⟨t, rfl, htP⟩
              · exact hpre' x hx'
            have hlen'' := length_le_of_nodup_trailVars hinv''.nodup
            exact ih _ hinv'' hpre'' (by simp only [List.length_cons] at hlen'' ⊢; omega)
          · exfalso
            rcases hv_mem with hB | hP
            · exact pitfallVar_notMem_doneBumped j hB
            · exact hpt.hP_nopit j hP
          · have hiE : i ∈ E_pref := by
              rcases hv_mem with hB | hP
              · rcases mem_doneBumped_iff.mp hB with ⟨i', hi', h | h⟩
                · exact (easySelVar_injective m h) ▸ hpt.hdone_sub hi'
                · exact absurd h (easySelVar_ne_easyAuxVar m i i')
              · exact hpt.hE_cover i (Or.inl hP)
            have hfuel_pos : 0 < fuel := by
              have hlen' := length_le_of_nodup_trailVars
                (hinv'.push_decision (l := (easySelVar m i, false)) hv_un
                  (trailLevel M' + 1)).nodup
              simp only [List.length_cons] at hlen'
              omega
            obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
            rw [runWindowFuel_succ]
            rcases hpt.hdb with ⟨learnt, hdb_eq, _, hlearnt_all⟩
            have hi_not_done : i ∉ doneSet := by
              intro hid
              have hstep_done := unitStep_spec S.db M'
              rw [hdone'] at hstep_done
              have hmem : [(easySelVar m i, true), (easySelVar m i, true)] ∈ S.db := by
                rw [hdb_eq]; exact List.mem_append_right _ (hlearnt_all i hid)
              have hunit : findUnitLit M' [(easySelVar m i, true), (easySelVar m i, true)] =
                  some (easySelVar m i, true) := by
                refine findUnitLit_of_unit hinv'.nodup List.mem_cons_self hv_un ?_
                intro l' hl' hne
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
                rcases hl' with rfl | rfl <;> exact absurd rfl hne
              have := (hstep_done _ hmem).2
              rw [hunit] at this
              simp at this
            have hm1 : 1 ≤ m := by have := hpt.hm; omega
            have hconf_gen := unitPropagate_easySel_conflict hm1
              (hdb_eq ▸ hinv') (hdb_eq ▸ hdone') hv_un
            rw [← hdb_eq] at hconf_gen
            obtain ⟨hconf, _, hres_eq⟩ := hconf_gen
            rw [hconf]
            dsimp only
            set M₁ : List (TrailEntry (pitfallNumVars m)) :=
              ⟨(easySelVar m i, false), trailLevel M' + 1, none⟩ :: M'
            set M₂ : List (TrailEntry (pitfallNumVars m)) :=
              ⟨(easyAuxVar m i, true), trailLevel M' + 1, some (easyClausePos m i)⟩ :: M₁
            have hlv2 : trailLevel M₂ = trailLevel M' + 1 := by
              simp [M₂, M₁, trailLevel_cons_some, trailLevel_cons_none]
            have hlv2_ne : trailLevel M₂ ≠ 0 := by omega
            simp only [hlv2_ne, ↓reduceIte]
            set res := analyzeConflict M₂ (easyClauseNeg m i)
            set S' := vsidsBump { S with db := S.db ++ [res.1] } res.2.2
            set uClause : Clause (Fin (pitfallNumVars m)) :=
              [(easySelVar m i, true), (easySelVar m i, true)]
            have hres1 : res.1 = uClause := congrArg Prod.fst hres_eq
            have hres2 : res.2.2 =
                (easyClausePos m i).map Prod.fst ++ (easyClauseNeg m i).map Prod.fst :=
              congrArg (fun x => x.2.2) hres_eq
            have hmem_bumped : ∀ x, x ∈ res.2.2 ↔ x = easySelVar m i ∨ x = easyAuxVar m i := by
              intro x
              rw [hres2, easyClausePos_eq, easyClauseNeg_eq]
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
                fun h => by rcases h with h | h <;> simp [h]⟩
            set ls' := uClause :: ls
            have hne_i₀ : i ≠ i₀ := fun h => hpt.hi₀ (h ▸ hiE)
            have hpos_ls : easyClausePos m i ∈ ls := by
              refine hpt.hdb_ls _ (by
                rw [hdb_eq]; exact List.mem_append_left _
                  (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
                    (mem_easyClauses.mpr (Or.inr ⟨i, Or.inl rfl⟩))))))) ?_
              intro heq
              have h1 : (easySelVar m i, true) ∈ easyClausePos m i₀ :=
                heq ▸ mem_easyClausePos.mpr (Or.inl rfl)
              rcases mem_easyClausePos.mp h1 with h | h
              · exact hne_i₀ (easySelVar_injective m (congrArg Prod.fst h))
              · exact easySelVar_ne_easyAuxVar m i i₀ (congrArg Prod.fst h)
            have hneg_ls : easyClauseNeg m i ∈ ls := by
              refine hpt.hdb_ls _ (by
                rw [hdb_eq]; exact List.mem_append_left _
                  (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
                    (mem_easyClauses.mpr (Or.inr ⟨i, Or.inr rfl⟩))))))) ?_
              intro heq
              have h1 : (easyAuxVar m i, false) ∈ easyClausePos m i₀ :=
                heq ▸ mem_easyClauseNeg.mpr (Or.inr rfl)
              rcases mem_easyClausePos.mp h1 with h | h <;> simp at h
            have hproof' : (easySubformula m i₀).IsProof ls' := by
              have hres_eq_u : resolveOn (easyClauseNeg m i) (easyClausePos m i)
                  (easyAuxVar m i, false) = uClause := by
                rw [resolveOn_false, easyClausePos_eq, easyClauseNeg_eq]
                simp [uClause, Clause.resolvent, easySelVar_ne_easyAuxVar m i i]
              rw [show ls' = resolveOn (easyClauseNeg m i) (easyClausePos m i)
                  (easyAuxVar m i, false) :: ls by rw [hres_eq_u]]
              exact isProof_resolveOn hpt.hproof hneg_ls hpos_ls
                (mem_easyClauseNeg.mpr (Or.inr rfl))
                (by simpa [Std.Sat.Literal.negate] using mem_easyClausePos.mpr (Or.inr rfl))
            have hlen' : ls'.length ≤ ls.length + pitfallNumVars m := by
              have hm4 := hpt.hm
              have hnv : 1 ≤ pitfallNumVars m := by
                rw [pitfallNumVars_eq, hardCount_eq]; nlinarith
              simp only [ls', List.length_cons]
              omega
            have hdone_sub' : insert i doneSet ⊆ E_pref :=
              Finset.insert_subset hiE hpt.hdone_sub
            have hB_eq : ∀ x, x ∈ doneBumped m (insert i doneSet) ↔
                x ∈ doneBumped m doneSet ∨ x = easySelVar m i ∨ x = easyAuxVar m i := by
              intro x
              simp only [mem_doneBumped_iff, Finset.mem_insert]
              constructor
              · rintro ⟨j, rfl | hj, hx⟩
                · exact Or.inr hx
                · exact Or.inl ⟨j, hj, hx⟩
              · rintro (⟨j, hj, hx⟩ | hx)
                · exact ⟨j, Or.inr hj, hx⟩
                · exact ⟨i, Or.inl rfl, hx⟩
            have hbump_ge : S.bumpInc ≤ S'.bumpInc := by
              dsimp only [S']; rw [vsidsBump_bumpInc]
              rw [le_div_iff₀ hpt.hdecay_pos]
              nlinarith [hpt.hbump, hpt.hdecay_le]
            have hbump' : 1 ≤ S'.bumpInc := le_trans hpt.hbump hbump_ge
            have hact_nn' : ∀ w, 0 ≤ S'.act w := by
              intro w; dsimp only [S']; rw [vsidsBump_act]
              split_ifs <;> linarith [hpt.hact_nonneg w, hpt.hbump]
            have hB_gt' : ∀ b ∈ doneBumped m (insert i doneSet),
                ∀ w ∉ doneBumped m (insert i doneSet), S'.act w < S'.act b := by
              intro b hb w hw
              have hw_not_old : w ∉ doneBumped m doneSet := fun h =>
                hw ((hB_eq w).mpr (Or.inl h))
              have hw_not_new : w ∉ res.2.2 := by
                rw [hmem_bumped]; intro h; exact hw ((hB_eq w).mpr (Or.inr h))
              dsimp only [S']
              rw [vsidsBump_act, vsidsBump_act]
              simp only [hw_not_new, ↓reduceIte]
              rcases (hB_eq b).mp hb with hb_old | hb_new
              · have := hpt.hB_gt b hb_old w hw_not_old
                split_ifs <;> linarith [hpt.hbump]
              · have hb_b : b ∈ res.2.2 := (hmem_bumped b).mpr hb_new
                simp only [hb_b, ↓reduceIte]
                linarith [hpt.hact_nonneg b, hpt.hrest_small w hw_not_old]
            have hpref_S' : ∀ x, (varOrder S'.act S'.tie).idxOf x <
                (varOrder S'.act S'.tie).idxOf (pitfallVar m j_star) →
                x ∈ doneBumped m (insert i doneSet) ∨ x ∈ P_pref := by
              intro x hx
              by_cases hxB : x ∈ doneBumped m (insert i doneSet)
              · exact Or.inl hxB
              · have hx_not_b : x ∉ res.2.2 := by
                  rw [hmem_bumped]; intro h; exact hxB ((hB_eq x).mpr (Or.inr h))
                have hp_not_b : pitfallVar m j_star ∉ res.2.2 := by
                  rw [hmem_bumped]
                  rintro (h | h)
                  · exact pitfallVar_ne_easySelVar m j_star i h
                  · exact pitfallVar_ne_easyAuxVar m j_star i h
                have hpw := pairwise_varOrder S'.act S'.tie
                have hx_lt := List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie x)
                have hp_lt := List.idxOf_lt_length_of_mem
                  (mem_varOrder S'.act S'.tie (pitfallVar m j_star))
                have hrel := List.pairwise_iff_getElem.mp hpw _ _ hx_lt hp_lt hx
                rw [List.getElem_idxOf hx_lt, List.getElem_idxOf hp_lt, varLe_iff] at hrel
                have hact_x : S'.act x = S.act x := by
                  dsimp only [S']; rw [vsidsBump_act]; simp [hx_not_b]
                have hact_p : S'.act (pitfallVar m j_star) = S.act (pitfallVar m j_star) := by
                  dsimp only [S']; rw [vsidsBump_act]; simp [hp_not_b]
                have htie_eq : S'.tie = S.tie := by dsimp only [S']; rw [vsidsBump_tie]
                rw [hact_x, hact_p, htie_eq] at hrel
                have hlt_old : (varOrder S.act S.tie).idxOf x <
                    (varOrder S.act S.tie).idxOf (pitfallVar m j_star) := by
                  by_contra hge
                  push Not at hge
                  rcases eq_or_lt_of_le hge with heq | hgt
                  · have h1 := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie x)
                    have h2 := List.idxOf_lt_length_of_mem
                      (mem_varOrder S.act S.tie (pitfallVar m j_star))
                    have hxp : x = pitfallVar m j_star := by
                      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
                      congr 1
                      exact heq.symm
                    subst hxp
                    omega
                  · have hpw_old := pairwise_varOrder S.act S.tie
                    have h1 := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie x)
                    have h2 := List.idxOf_lt_length_of_mem
                      (mem_varOrder S.act S.tie (pitfallVar m j_star))
                    have hrev := List.pairwise_iff_getElem.mp hpw_old _ _ h2 h1 hgt
                    rw [List.getElem_idxOf h2, List.getElem_idxOf h1, varLe_iff] at hrev
                    rcases hrel with h1 | ⟨h1, h2⟩ <;> rcases hrev with h3 | ⟨h3, h4⟩
                    · linarith
                    · linarith
                    · linarith
                    · have hxp : x = pitfallVar m j_star :=
                        S.tie.injective (le_antisymm h2 h4)
                      subst hxp
                      omega
                rcases hpt.hpref_sub x hlt_old with h1 | h2
                · exact Or.inl ((hB_eq x).mpr (Or.inl h1))
                · exact Or.inr h2
            have hdb' : ∃ learnt', (applyPolicy pol S' π).db = pitfallFormula m ++ learnt' ∧
                (∀ c ∈ learnt', ∃ j ∈ insert i doneSet,
                  c = [(easySelVar m j, true), (easySelVar m j, true)]) ∧
                (∀ j ∈ insert i doneSet,
                  [(easySelVar m j, true), (easySelVar m j, true)] ∈ learnt') := by
              rcases hpt.hdb with ⟨learnt0, hdb_eq0, honly, hall⟩
              refine ⟨learnt0 ++ [uClause], ?_, ?_, ?_⟩
              · rw [applyPolicy_db]; dsimp only [S']
                rw [vsidsBump_db, hres1, hdb_eq0, List.append_assoc]
              · intro c hc
                rcases List.mem_append.mp hc with h1 | h2
                · rcases honly c h1 with ⟨j, hj, rfl⟩
                  exact ⟨j, Finset.mem_insert_of_mem hj, rfl⟩
                · simp only [List.mem_singleton] at h2
                  exact ⟨i, Finset.mem_insert_self i doneSet, h2⟩
              · intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · exact List.mem_append_right _ List.mem_cons_self
                · exact List.mem_append_left _ (hall j hj')
            have hdb_ls' : ∀ c ∈ (applyPolicy pol S' π).db, c ≠ easyClausePos m i₀ → c ∈ ls' := by
              intro c hc hne
              rw [applyPolicy_db] at hc
              dsimp only [S'] at hc
              rw [vsidsBump_db, hres1] at hc
              rcases List.mem_append.mp hc with h1 | h2
              · exact List.mem_cons_of_mem _ (hpt.hdb_ls c h1 hne)
              · simp only [List.mem_singleton] at h2
                subst h2
                exact List.mem_cons_self
            have hbump_pol : 1 ≤ (applyPolicy pol S' π).bumpInc := by
              rw [applyPolicy_bumpInc]; exact hbump'
            have hdecay_pos_pol : 0 < (applyPolicy pol S' π).decay := by
              rw [applyPolicy_decay]; dsimp only [S']; rw [vsidsBump_decay]; exact hpt.hdecay_pos
            have hdecay_le_pol : (applyPolicy pol S' π).decay ≤ 1 := by
              rw [applyPolicy_decay]; dsimp only [S']; rw [vsidsBump_decay]; exact hpt.hdecay_le
            have hact_pol_all :
                (∀ w, 0 ≤ (applyPolicy pol S' π).act w) ∧
                (∀ b ∈ doneBumped m (insert i doneSet),
                  ∀ w ∉ doneBumped m (insert i doneSet),
                  (applyPolicy pol S' π).act w < (applyPolicy pol S' π).act b) ∧
                (∀ w ∉ doneBumped m (insert i doneSet),
                  (applyPolicy pol S' π).act w < (applyPolicy pol S' π).bumpInc) ∧
                (∀ x, (varOrder (applyPolicy pol S' π).act (applyPolicy pol S' π).tie).idxOf x <
                  (varOrder (applyPolicy pol S' π).act (applyPolicy pol S' π).tie).idxOf
                    (pitfallVar m j_star) →
                  x ∈ doneBumped m (insert i doneSet) ∨ x ∈ P_pref) := by
              rcases hpt.hpol with rfl | ⟨k, rfl, hk⟩
              · rw [applyPolicy_restart]
                refine ⟨hact_nn', hB_gt', ?_, hpref_S'⟩
                intro w hw
                have hw_not_old : w ∉ doneBumped m doneSet := fun h =>
                  hw ((hB_eq w).mpr (Or.inl h))
                have hw_not_new : w ∉ res.2.2 := by
                  rw [hmem_bumped]; intro h; exact hw ((hB_eq w).mpr (Or.inr h))
                have hact_w : S'.act w = S.act w := by
                  dsimp only [S']; rw [vsidsBump_act]; simp [hw_not_new]
                linarith [hpt.hrest_small w hw_not_old, hbump_ge]
              · rw [applyPolicy_partialReset]
                have hBcard : (doneBumped m (insert i doneSet)).card ≤ k := by
                  have h1 := card_doneBumped_le m (insert i doneSet)
                  have h2 : (insert i doneSet).card ≤ E_pref.card :=
                    Finset.card_le_card hdone_sub'
                  have h3 := hpt.hE_card
                  have h4 := hpt.hm
                  omega
                have hUcard : (doneBumped m (insert i doneSet) ∪ P_pref).card < k := by
                  have h1 := Finset.card_union_le (doneBumped m (insert i doneSet)) P_pref
                  have h2 := card_doneBumped_le m (insert i doneSet)
                  have h3 : (insert i doneSet).card ≤ E_pref.card :=
                    Finset.card_le_card hdone_sub'
                  have h4 : E_pref.card ≤ m := le_trans hpt.hE_card (Nat.sub_le m 3)
                  have h5 : P_pref.card ≤ m := le_trans hpt.hPcard (Nat.sub_le m 3)
                  have h6 := hpt.hm
                  have hceq := hardCount_eq m
                  nlinarith
                refine ⟨fun w => le_of_lt (applyPartialReset_act_lt k S' π w).1,
                  partialReset_preserves_act_sep π hBcard hB_gt', ?_, ?_⟩
                · intro w _
                  have hlt := (applyPartialReset_act_lt k S' π w).2
                  have hmax : max 1 S'.bumpInc = S'.bumpInc := max_eq_right hbump'
                  rw [hmax] at hlt
                  have hbe : (applyPartialReset k S' π).bumpInc = S'.bumpInc := by
                    rw [← applyPolicy_partialReset, applyPolicy_bumpInc]
                  rw [hbe]
                  linarith
                · intro x hx
                  have hmemU := partialReset_preserves_prefix
                    (A := doneBumped m (insert i doneSet) ∪ P_pref) π hUcard
                    (fun y hy => Finset.mem_union.mpr (hpref_S' y hy)) x hx
                  exact Finset.mem_union.mp hmemU
            exact ⟨ls', hlen', Or.inl ⟨i, hiE, hi_not_done, ⟨hpt.hm, hpt.hpol, hpt.hPcard,
              hpt.hP_nopit, hpt.hE_cover, hpt.hE_card, hpt.hi₀, hpt.hi₁, hpt.hi_ne, hdone_sub',
              hdb', hproof', hdb_ls', hact_pol_all.1, hact_pol_all.2.1, hact_pol_all.2.2.1,
              hact_pol_all.2.2.2, hbump_pol, hdecay_pos_pol, hdecay_le_pol⟩⟩⟩
          · have hiE : i ∈ E_pref := by
              rcases hv_mem with hB | hP
              · rcases mem_doneBumped_iff.mp hB with ⟨i', hi', h | h⟩
                · exact absurd h (easySelVar_ne_easyAuxVar m i' i).symm
                · exact (easyAuxVar_injective m h) ▸ hpt.hdone_sub hi'
              · exact hpt.hE_cover i (Or.inr hP)
            have hinv'' := hinv'.push_decision (l := (easyAuxVar m i, false)) hv_un
              (trailLevel M' + 1)
            have hpre'' : PreTrail m P_pref E_pref
                (⟨(easyAuxVar m i, false), trailLevel M' + 1, none⟩ :: M') := by
              intro x hx
              rw [trailLits_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact Or.inr (Or.inl ⟨i, hiE, rfl⟩)
              · exact hpre' x hx'
            have hlen'' := length_le_of_nodup_trailVars hinv''.nodup
            exact ih _ hinv'' hpre'' (by simp only [List.length_cons] at hlen'' ⊢; omega)
  rw [runWindow_eq]
  exact hfuel_step (pitfallNumVars m + 1) [] (trailInv_nil S.db) (by simp [PreTrail]) (by omega)

/-- Multi-window Phase-1 + Phase-2 consequence: starting from `PreTrapInv`, any `.unsat k`
termination of `runSolverAux` satisfies
`2 ^ (m / 24) ≤ ls.length + (k - elapsed + 1) * pitfallNumVars m`. -/
theorem preTrapInv_unsat_lower_bound {m : ℕ} {pol : ResetPolicy}
    {P_pref : Finset (Fin (pitfallNumVars m))} {E_pref : Finset (Fin m)}
    {j_star : Fin (hardCount m)} {i₀ i₁ : Fin m}
    {πs : ℕ → Equiv.Perm (Fin (pitfallNumVars m))}
    {rem elapsed k : ℕ} {doneSet : Finset (Fin m)}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (hpt : PreTrapInv m pol P_pref E_pref j_star i₀ i₁ doneSet S ls)
    (hres : runSolverAux pol πs rem elapsed S = .unsat k) :
    elapsed ≤ k ∧ 2 ^ (m / 24) ≤ ls.length + (k - elapsed + 1) * pitfallNumVars m := by
  induction rem generalizing elapsed doneSet S ls with
  | zero => rw [runSolverAux_zero] at hres; simp at hres
  | succ rem ih =>
    rw [runSolverAux_succ] at hres
    have hstep := preTrapInv_window_step hpt (πs elapsed)
    cases hwin : runWindow S with
    | sat _ => rw [hwin] at hstep; exact False.elim hstep
    | unsat _ _ => rw [hwin] at hstep; exact False.elim hstep
    | conflict S' learnt depth =>
      rw [hwin] at hstep hres
      dsimp only at hstep hres
      obtain ⟨ls', hlen', hnext⟩ := hstep
      rcases hnext with ⟨i, _, _, hpt'⟩ | ⟨G, htrap'⟩
      · obtain ⟨hle, hbound⟩ := ih hpt' hres
        refine ⟨by omega, ?_⟩
        have hstep_eq : k - (elapsed + 1) + 1 + 1 = k - elapsed + 1 := by omega
        calc
          2 ^ (m / 24)
            ≤ ls'.length + (k - (elapsed + 1) + 1) * pitfallNumVars m := hbound
          _ ≤ (ls.length + pitfallNumVars m) + (k - (elapsed + 1) + 1) * pitfallNumVars m := by
              omega
          _ = ls.length + (k - elapsed + 1) * pitfallNumVars m := by
              have : (k - (elapsed + 1) + 1) * pitfallNumVars m + pitfallNumVars m =
                  (k - (elapsed + 1) + 1 + 1) * pitfallNumVars m := by ring
              rw [← hstep_eq]
              omega
      · obtain ⟨hle, hbound⟩ := trappedInv_unsat_lower_bound htrap' hres
        refine ⟨by omega, ?_⟩
        have hstep_eq : k - (elapsed + 1) + 1 + 1 = k - elapsed + 1 := by omega
        calc
          2 ^ (m / 24)
            ≤ ls'.length + (k - (elapsed + 1) + 1) * pitfallNumVars m := hbound
          _ ≤ (ls.length + pitfallNumVars m) + (k - (elapsed + 1) + 1) * pitfallNumVars m := by
              omega
          _ = ls.length + (k - elapsed + 1) * pitfallNumVars m := by
              have : (k - (elapsed + 1) + 1) * pitfallNumVars m + pitfallNumVars m =
                  (k - (elapsed + 1) + 1 + 1) * pitfallNumVars m := by ring
              rw [← hstep_eq]
              omega

/-- **Deterministic pitfall lower bound (Phase 1 + Phase 2)**:
for `m ≥ 4`, decay `γ ∈ (0, 1]`, and policy `pol` equal to either `.restart` or
`.partialReset k` with `hardCount m + 2 * m ≤ k`, whenever the initial random permutation `π₀`
places at least one pitfall variable in its first `m - 2` positions, any `.unsat c` termination of
`runSolver` requires
`2 ^ (m / 24) ≤ (pitfallFormula m).length + (c + 1) * pitfallNumVars m`. -/
theorem pitfall_lower_bound_of_prefix_trigger {m : ℕ} (hm : 4 ≤ m)
    {pol : ResetPolicy}
    (hpol : pol = .restart ∨ ∃ k, pol = .partialReset k ∧ hardCount m + 2 * m ≤ k)
    {π₀ : Equiv.Perm (Fin (pitfallNumVars m))} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (htrig : ∃ j : Fin (hardCount m), (π₀ (pitfallVar m j)).1 < m - 2)
    {T c : ℕ} {πs : ℕ → Equiv.Perm (Fin (pitfallNumVars m))}
    (hres : runSolver pol T (SolverState.init (pitfallFormula m) π₀ γ) πs = .unsat c) :
    2 ^ (m / 24) ≤ (pitfallFormula m).length + (c + 1) * pitfallNumVars m := by
  have hne : (Finset.univ : Finset (Fin (hardCount m))).Nonempty := by
    rcases htrig with ⟨j, _⟩
    exact ⟨j, Finset.mem_univ j⟩
  obtain ⟨j_star, _, hj_min⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin (hardCount m) => (π₀ (pitfallVar m j)).1) hne
  have hj_lt : (π₀ (pitfallVar m j_star)).1 < m - 2 := by
    rcases htrig with ⟨j, hj⟩
    exact lt_of_le_of_lt (hj_min j (Finset.mem_univ j)) hj
  set r : ℕ := (π₀ (pitfallVar m j_star)).1
  set P_pref : Finset (Fin (pitfallNumVars m)) := Finset.univ.filter fun v => (π₀ v).1 < r
  have hPcard_eq : P_pref.card = r := by
    have himg : P_pref.image π₀ = Finset.univ.filter fun x : Fin (pitfallNumVars m) => x.1 < r := by
      ext x
      simp only [P_pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hx; exact ⟨π₀.symm x, by simpa using hx, by simp⟩
    have hcard_fin : (Finset.univ.filter fun x : Fin (pitfallNumVars m) => x.1 < r).card = r := by
      have hr_le : r ≤ pitfallNumVars m := le_of_lt (π₀ (pitfallVar m j_star)).isLt
      have hbi : (Finset.univ.filter fun x : Fin (pitfallNumVars m) => x.1 < r).image Fin.val =
          Finset.range r := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk hr_le⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
    rw [← Finset.card_image_of_injective _ π₀.injective, himg, hcard_fin]
  have hPcard : P_pref.card ≤ m - 3 := by omega
  have hP_nopit : ∀ j : Fin (hardCount m), pitfallVar m j ∉ P_pref := by
    intro j hj
    simp only [P_pref, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := hj_min j (Finset.mem_univ j)
    omega
  set E_pref : Finset (Fin m) :=
    Finset.univ.filter fun i => easySelVar m i ∈ P_pref ∨ easyAuxVar m i ∈ P_pref
  have hE_card : E_pref.card ≤ m - 3 := by
    have hcard_le : E_pref.card ≤ P_pref.card := by
      let f : Fin m → Fin (pitfallNumVars m) := fun i =>
        if easySelVar m i ∈ P_pref then easySelVar m i else easyAuxVar m i
      have hf_mem : ∀ i ∈ E_pref, f i ∈ P_pref := by
        intro i hi
        simp only [E_pref, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        dsimp only [f]
        split_ifs with h1
        · exact h1
        · exact hi.resolve_left h1
      have hf_inj : Set.InjOn f (E_pref : Set (Fin m)) := by
        intro a _ b _ hab
        dsimp only [f] at hab
        split_ifs at hab
        · exact easySelVar_injective m hab
        · exact absurd hab (easySelVar_ne_easyAuxVar m a b)
        · exact absurd hab (easySelVar_ne_easyAuxVar m b a).symm
        · exact easyAuxVar_injective m hab
      calc
        E_pref.card = (E_pref.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ P_pref.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    omega
  have hcompl_card : 1 < (Finset.univ \ E_pref).card := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ E_pref)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨i₀, hi₀_mem, i₁, hi₁_mem, hi_ne⟩ := Finset.one_lt_card.mp hcompl_card
  have hi₀ : i₀ ∉ E_pref := (Finset.mem_sdiff.mp hi₀_mem).2
  have hi₁ : i₁ ∉ E_pref := (Finset.mem_sdiff.mp hi₁_mem).2
  set S₀ := SolverState.init (pitfallFormula m) π₀ γ
  have hpref_init : ∀ v, (varOrder S₀.act S₀.tie).idxOf v <
      (varOrder S₀.act S₀.tie).idxOf (pitfallVar m j_star) →
      v ∈ doneBumped m ∅ ∨ v ∈ P_pref := by
    intro v hv
    right
    simp only [P_pref, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpw := pairwise_varOrder S₀.act S₀.tie
    have hv_lt := List.idxOf_lt_length_of_mem (mem_varOrder S₀.act S₀.tie v)
    have hp_lt := List.idxOf_lt_length_of_mem (mem_varOrder S₀.act S₀.tie (pitfallVar m j_star))
    have hrel := List.pairwise_iff_getElem.mp hpw _ _ hv_lt hp_lt hv
    rw [List.getElem_idxOf hv_lt, List.getElem_idxOf hp_lt, varLe_iff] at hrel
    rcases hrel with hlt | ⟨_, hle⟩
    · exfalso; simp only [S₀, SolverState.init_act] at hlt; linarith
    · simp only [S₀, SolverState.init_tie] at hle
      have hne_v : v ≠ pitfallVar m j_star := by
        intro heq; subst heq; omega
      exact lt_of_le_of_ne hle (fun h => hne_v (π₀.injective (Fin.ext h)))
  have hpt₀ : PreTrapInv m pol P_pref E_pref j_star i₀ i₁ ∅ S₀ (easySubformula m i₀) := by
    refine ⟨hm, hpol, hPcard, hP_nopit,
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
      hE_card, hi₀, hi₁, hi_ne, Finset.empty_subset _,
      ⟨[], by simp [S₀], by simp, by simp⟩,
      isProof_self (easySubformula m i₀),
      fun c hc hne => mem_easySubformula_of_ne (by simpa [S₀] using hc) hne,
      fun _ => by simp [S₀],
      fun b hb => by simp [doneBumped] at hb,
      fun _ _ => by simp [S₀],
      hpref_init, by simp [S₀], by simpa [S₀] using hγ0, by simpa [S₀] using hγ1⟩
  rw [runSolver_eq] at hres
  have hbound := (preTrapInv_unsat_lower_bound hpt₀ hres).2
  have hsub_len := easySubformula_length_le m i₀
  have : c - 0 + 1 = c + 1 := by omega
  rw [this] at hbound
  omega

end

end Papers.arxiv_2404_03753
