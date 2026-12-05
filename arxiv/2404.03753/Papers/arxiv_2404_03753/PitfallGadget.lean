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

public import Papers.arxiv_2404_03753.PitfallLower
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Shared Pitfall-Gadget Propagation and Ordering Lemmas

This module collects the reusable unit-propagation, conflict-analysis, and partial-reset
order-preservation lemmas shared between the Phase-1 lower-bound entry analysis (`PitfallEntry`)
and the randomized reset upper-bound progress analysis (`PitfallUpper`).

## Main results

- `Papers.arxiv_2404_03753.quiescent_easySel_false_notMem`: no easy selector variable can be
  assigned `false` on a quiescent trail for `pitfallFormula m ++ learnt`.
- `Papers.arxiv_2404_03753.quiescent_easyAux_notMem_of_easySel_notMem`: on a quiescent trail,
  an unassigned easy selector forces its paired auxiliary variable to be unassigned.
- `Papers.arxiv_2404_03753.quiescent_exists_unassigned_easySel`: every quiescent trail leaves
  at least one easy selector variable unassigned (for `m ≥ 1`).
- `Papers.arxiv_2404_03753.unitPropagate_easySel_conflict`: deciding any unassigned easy selector
  `false` on a quiescent trail immediately propagates its auxiliary variable and conflicts on
  `easyClauseNeg`, learning `[(easySelVar m i, true), (easySelVar m i, true)]`.
- `Papers.arxiv_2404_03753.partialReset_preserves_act_sep`: `k`-partial resets preserve any
  strict activity separation for sets of size `≤ k`.
- `Papers.arxiv_2404_03753.partialReset_preserves_prefix`: `k`-partial resets preserve any
  prefix before a variable `p` contained in a set of size `< k`.
-/

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

public section

/-! ### Variable classification and disjointness -/

/-- Easy selector variables are disjoint from easy auxiliary variables. -/
theorem easySelVar_ne_easyAuxVar (m : ℕ) (i₁ i₂ : Fin m) :
    easySelVar m i₁ ≠ easyAuxVar m i₂ := by
  intro h
  have := easySelVar_val_bounds m i₁
  have := easyAuxVar_val_bounds m i₂
  have hv := congrArg Fin.val h
  omega

/-- Hard variables are disjoint from easy selector variables. -/
theorem hardIdxVar_ne_easySelVar (m : ℕ) (t : Fin (hardCount m)) (i : Fin m) :
    hardIdxVar m t ≠ easySelVar m i := by
  intro h
  have := hardIdxVar_val_lt m t
  have := easySelVar_val_bounds m i
  have hv := congrArg Fin.val h
  omega

/-- Hard variables are disjoint from easy auxiliary variables. -/
theorem hardIdxVar_ne_easyAuxVar (m : ℕ) (t : Fin (hardCount m)) (i : Fin m) :
    hardIdxVar m t ≠ easyAuxVar m i := by
  intro h
  have := hardIdxVar_val_lt m t
  have := easyAuxVar_val_bounds m i
  have hv := congrArg Fin.val h
  omega

/-- Pitfall trigger variables are disjoint from hard variables. -/
theorem pitfallVar_ne_hardIdxVar (m : ℕ) (j t : Fin (hardCount m)) :
    pitfallVar m j ≠ hardIdxVar m t := by
  intro h
  have := pitfallVar_val_bounds m j
  have := hardIdxVar_val_lt m t
  have hv := congrArg Fin.val h
  omega

/-- Pitfall trigger variables are disjoint from easy selector variables. -/
theorem pitfallVar_ne_easySelVar (m : ℕ) (j : Fin (hardCount m)) (i : Fin m) :
    pitfallVar m j ≠ easySelVar m i := by
  intro h
  have := pitfallVar_val_bounds m j
  have := easySelVar_val_bounds m i
  have hv := congrArg Fin.val h
  omega

/-- Pitfall trigger variables are disjoint from easy auxiliary variables. -/
theorem pitfallVar_ne_easyAuxVar (m : ℕ) (j : Fin (hardCount m)) (i : Fin m) :
    pitfallVar m j ≠ easyAuxVar m i := by
  intro h
  have := pitfallVar_val_bounds m j
  have := easyAuxVar_val_bounds m i
  have hv := congrArg Fin.val h
  omega

/-- Four-way classification of every variable in `Fin (pitfallNumVars m)`. -/
theorem var_classify {m : ℕ} (v : Fin (pitfallNumVars m)) :
    (∃ t : Fin (hardCount m), v = hardIdxVar m t) ∨
    (∃ j : Fin (hardCount m), v = pitfallVar m j) ∨
    (∃ i : Fin m, v = easySelVar m i) ∨
    (∃ i : Fin m, v = easyAuxVar m i) := by
  have hv : v.1 < 2 * hardCount m + 2 * m := by
    have h1 := v.2
    have h2 := pitfallNumVars_eq m
    omega
  by_cases h1 : v.1 < hardCount m
  · left
    exact ⟨⟨v.1, h1⟩, Fin.ext (hardIdxVar_val m ⟨v.1, h1⟩).symm⟩
  · by_cases h2 : v.1 < 2 * hardCount m
    · right; left
      refine ⟨⟨v.1 - hardCount m, by omega⟩, Fin.ext ?_⟩
      rw [pitfallVar_val]
      dsimp only
      omega
    · by_cases h3 : v.1 < 2 * hardCount m + m
      · right; right; left
        refine ⟨⟨v.1 - 2 * hardCount m, by omega⟩, Fin.ext ?_⟩
        rw [easySelVar_val]
        dsimp only
        omega
      · right; right; right
        refine ⟨⟨v.1 - (2 * hardCount m + m), by omega⟩, Fin.ext ?_⟩
        rw [easyAuxVar_val]
        dsimp only
        omega

/-! ### Generic clause quiescence helpers -/

/-- A clause with two distinct unassigned literals is neither falsified nor unit. -/
theorem not_falsified_and_not_unit_of_two_unassigned {N : ℕ}
    {M : List (TrailEntry N)} {c : Clause (Fin N)} {l₁ l₂ : Literal (Fin N)}
    (h1 : l₁ ∈ c) (h2 : l₂ ∈ c) (hne : l₁ ≠ l₂)
    (hu1 : l₁.1 ∉ trailVars M) (hu2 : l₂.1 ∉ trailVars M) :
    isFalsified M c = false ∧ findUnitLit M c = none := by
  have hnf1 : l₁.negate ∉ trailLits M := fun h =>
    hu1 (by simpa [Std.Sat.Literal.negate] using mem_trailVars_of_mem_trailLits h)
  have hnf2 : l₂.negate ∉ trailLits M := fun h =>
    hu2 (by simpa [Std.Sat.Literal.negate] using mem_trailVars_of_mem_trailLits h)
  constructor
  · rw [Bool.eq_false_iff]
    intro hf
    exact hnf1 ((trailFalsifies_iff.mp ((isFalsified_eq_true_iff M c).mp hf)) l₁ h1)
  · cases hfu : findUnitLit M c with
    | none => rfl
    | some l =>
      obtain ⟨_, _, hrest, _⟩ := findUnitLit_spec hfu
      by_cases heq : l₁ = l
      · exact absurd (hrest l₂ h2 (fun h => hne (heq.trans h.symm))) hnf2
      · exact absurd (hrest l₁ h1 heq) hnf1

/-- A clause satisfied by a consistent trail `M` is neither falsified nor unit. -/
theorem not_falsified_and_not_unit_of_satisfied {N : ℕ}
    {M : List (TrailEntry N)} (hnd : (trailVars M).Nodup) {c : Clause (Fin N)}
    {l : Literal (Fin N)} (hlc : l ∈ c) (hlM : l ∈ trailLits M) :
    isFalsified M c = false ∧ findUnitLit M c = none := by
  constructor
  · rw [Bool.eq_false_iff]
    intro hf
    exact negate_notMem_trailLits hnd hlM
      ((trailFalsifies_iff.mp ((isFalsified_eq_true_iff M c).mp hf)) l hlc)
  · cases hfu : findUnitLit M c with
    | none => rfl
    | some u =>
      exact absurd (trailSatisfies_iff.mpr ⟨l, hlc, hlM⟩) (findUnitLit_spec hfu).2.2.2

/-- A clause with two distinct non-falsified literals is neither falsified nor unit. -/
theorem not_falsified_and_not_unit_of_two_nonfalsified {N : ℕ}
    {M : List (TrailEntry N)} {c : Clause (Fin N)} {l₁ l₂ : Literal (Fin N)}
    (h1 : l₁ ∈ c) (h2 : l₂ ∈ c) (hne : l₁ ≠ l₂)
    (hnf1 : l₁.negate ∉ trailLits M) (hnf2 : l₂.negate ∉ trailLits M) :
    isFalsified M c = false ∧ findUnitLit M c = none := by
  constructor
  · rw [Bool.eq_false_iff]
    intro hf
    exact hnf1 ((trailFalsifies_iff.mp ((isFalsified_eq_true_iff M c).mp hf)) l₁ h1)
  · cases hfu : findUnitLit M c with
    | none => rfl
    | some l =>
      obtain ⟨_, _, hrest, _⟩ := findUnitLit_spec hfu
      by_cases heq : l₁ = l
      · exact absurd (hrest l₂ h2 (fun h => hne (heq.trans h.symm))) hnf2
      · exact absurd (hrest l₁ h1 heq) hnf1

/-- If every clause in `db` is neither falsified nor unit on `M`, then `unitStep db M = .done`. -/
theorem unitStep_eq_done_of_all {N : ℕ} {db : CNF (Fin N)} {M : List (TrailEntry N)}
    (h : ∀ c ∈ db, isFalsified M c = false ∧ findUnitLit M c = none) :
    unitStep db M = .done := by
  induction db with
  | nil => exact unitStep_nil M
  | cons c rest ih =>
    rw [unitStep_cons]
    obtain ⟨hf, hu⟩ := h c List.mem_cons_self
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hu]
    exact ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))

/-! ### Quiescence properties of easy blocks in `pitfallFormula m` -/

/-- On any quiescent trail `M` for `pitfallFormula m ++ learnt`, no easy selector variable is
assigned `false`. -/
theorem quiescent_easySel_false_notMem {m : ℕ} {learnt : CNF (Fin (pitfallNumVars m))}
    {M : List (TrailEntry (pitfallNumVars m))} (hinv : TrailInv (pitfallFormula m ++ learnt) M)
    (hdone : unitStep (pitfallFormula m ++ learnt) M = .done) (i : Fin m) :
    (easySelVar m i, false) ∉ trailLits M := by
  intro hf
  have hstep := unitStep_spec (pitfallFormula m ++ learnt) M
  rw [hdone] at hstep
  have hpos_db : easyClausePos m i ∈ pitfallFormula m ++ learnt :=
    List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
      (mem_easyClauses.mpr (Or.inr ⟨i, Or.inl rfl⟩))))))
  have hneg_db : easyClauseNeg m i ∈ pitfallFormula m ++ learnt :=
    List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
      (mem_easyClauses.mpr (Or.inr ⟨i, Or.inr rfl⟩))))))
  by_cases ha : easyAuxVar m i ∈ trailVars M
  · rcases mem_trailVars_iff.mp ha with hat | haf
    · apply (hstep _ hneg_db).1
      rw [trailFalsifies_iff]
      intro l hl
      rcases mem_easyClauseNeg.mp hl with rfl | rfl
      · exact hf
      · simpa [Std.Sat.Literal.negate] using hat
    · apply (hstep _ hpos_db).1
      rw [trailFalsifies_iff]
      intro l hl
      rcases mem_easyClausePos.mp hl with rfl | rfl
      · exact hf
      · simpa [Std.Sat.Literal.negate] using haf
  · have hunit : findUnitLit M (easyClausePos m i) = some (easyAuxVar m i, true) := by
      refine findUnitLit_of_unit hinv.nodup (mem_easyClausePos.mpr (Or.inr rfl)) ha ?_
      intro l' hl' hne
      rcases mem_easyClausePos.mp hl' with rfl | rfl
      · exact hf
      · exact absurd rfl hne
    have := (hstep _ hpos_db).2
    rw [hunit] at this
    simp at this

/-- On any quiescent trail `M` for `pitfallFormula m ++ learnt`, if `easySelVar m i` is unassigned,
then `easyAuxVar m i` is also unassigned. -/
theorem quiescent_easyAux_notMem_of_easySel_notMem {m : ℕ}
    {learnt : CNF (Fin (pitfallNumVars m))} {M : List (TrailEntry (pitfallNumVars m))}
    (hinv : TrailInv (pitfallFormula m ++ learnt) M)
    (hdone : unitStep (pitfallFormula m ++ learnt) M = .done) {i : Fin m}
    (hs_un : easySelVar m i ∉ trailVars M) :
    easyAuxVar m i ∉ trailVars M := by
  intro ha
  have hstep := unitStep_spec (pitfallFormula m ++ learnt) M
  rw [hdone] at hstep
  rcases mem_trailVars_iff.mp ha with hat | haf
  · have hneg_db : easyClauseNeg m i ∈ pitfallFormula m ++ learnt :=
      List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
        (mem_easyClauses.mpr (Or.inr ⟨i, Or.inr rfl⟩))))))
    have hunit : findUnitLit M (easyClauseNeg m i) = some (easySelVar m i, true) := by
      refine findUnitLit_of_unit hinv.nodup (mem_easyClauseNeg.mpr (Or.inl rfl)) hs_un ?_
      intro l' hl' hne
      rcases mem_easyClauseNeg.mp hl' with rfl | rfl
      · exact absurd rfl hne
      · simpa [Std.Sat.Literal.negate] using hat
    have := (hstep _ hneg_db).2
    rw [hunit] at this
    simp at this
  · have hpos_db : easyClausePos m i ∈ pitfallFormula m ++ learnt :=
      List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
        (mem_easyClauses.mpr (Or.inr ⟨i, Or.inl rfl⟩))))))
    have hunit : findUnitLit M (easyClausePos m i) = some (easySelVar m i, true) := by
      refine findUnitLit_of_unit hinv.nodup (mem_easyClausePos.mpr (Or.inl rfl)) hs_un ?_
      intro l' hl' hne
      rcases mem_easyClausePos.mp hl' with rfl | rfl
      · exact absurd rfl hne
      · simpa [Std.Sat.Literal.negate] using haf
    have := (hstep _ hpos_db).2
    rw [hunit] at this
    simp at this

/-- Every quiescent trail `M` for `pitfallFormula m ++ learnt` leaves at least one easy selector
variable `easySelVar m i` unassigned. -/
theorem quiescent_exists_unassigned_easySel {m : ℕ}
    {learnt : CNF (Fin (pitfallNumVars m))} {M : List (TrailEntry (pitfallNumVars m))}
    (hinv : TrailInv (pitfallFormula m ++ learnt) M)
    (hdone : unitStep (pitfallFormula m ++ learnt) M = .done) :
    ∃ i : Fin m, easySelVar m i ∉ trailVars M := by
  by_contra hall
  push Not at hall
  have hstep := unitStep_spec (pitfallFormula m ++ learnt) M
  rw [hdone] at hstep
  have htop_db : easyTopClause m ∈ pitfallFormula m ++ learnt :=
    List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
      (mem_easyClauses.mpr (Or.inl rfl))))))
  apply (hstep _ htop_db).1
  rw [trailFalsifies_iff]
  intro l hl
  rcases mem_easyTopClause.mp hl with ⟨i, rfl⟩
  rcases mem_trailVars_iff.mp (hall i) with ht | hf
  · simpa [Std.Sat.Literal.negate] using ht
  · exact absurd hf (quiescent_easySel_false_notMem hinv hdone i)

/-- **Universal easy-block conflict theorem**: on ANY quiescent trail `M` for
`db = pitfallFormula m ++ learnt` (`m ≥ 1`), deciding any unassigned `easySelVar m i` to `false`
immediately propagates `(easyAuxVar m i, true)` via `easyClausePos m i`, immediately conflicts on
`easyClauseNeg m i`, and causes `analyzeConflict` to learn the exact level-0 double-unit clause
`[(easySelVar m i, true), (easySelVar m i, true)]` while bumping `{easySelVar m i, easyAuxVar m i}`.
-/
theorem unitPropagate_easySel_conflict {m : ℕ} (hm : 1 ≤ m)
    {learnt : CNF (Fin (pitfallNumVars m))} {M : List (TrailEntry (pitfallNumVars m))}
    (hinv : TrailInv (pitfallFormula m ++ learnt) M)
    (hdone : unitStep (pitfallFormula m ++ learnt) M = .done)
    {i : Fin m} (hi_un : easySelVar m i ∉ trailVars M) :
    let db := pitfallFormula m ++ learnt
    let M₁ : List (TrailEntry (pitfallNumVars m)) :=
      ⟨(easySelVar m i, false), trailLevel M + 1, none⟩ :: M
    let M₂ : List (TrailEntry (pitfallNumVars m)) :=
      ⟨(easyAuxVar m i, true), trailLevel M + 1, some (easyClausePos m i)⟩ :: M₁
    unitPropagate db M₁ = .conflict M₂ (easyClauseNeg m i) ∧
    TrailInv db M₂ ∧
    analyzeConflict M₂ (easyClauseNeg m i) =
      ([(easySelVar m i, true), (easySelVar m i, true)],
       [[(easySelVar m i, true), (easySelVar m i, true)]],
       (easyClausePos m i).map Prod.fst ++ (easyClauseNeg m i).map Prod.fst) := by
  intro db M₁ M₂
  have hstep_done := unitStep_spec db M
  rw [hdone] at hstep_done
  have ha_un : easyAuxVar m i ∉ trailVars M :=
    quiescent_easyAux_notMem_of_easySel_notMem hinv hdone hi_un
  have hinv₁ : TrailInv db M₁ :=
    hinv.push_decision (l := (easySelVar m i, false)) hi_un (trailLevel M + 1)
  have hstep1_unchanged : ∀ c ∈ pitfallFormula m,
      (easySelVar m i, true) ∉ c →
      isFalsified M₁ c = false ∧ findUnitLit M₁ c = none := by
    intro c hc hnot
    have hc_db : c ∈ db := List.mem_append_left _ hc
    obtain ⟨hnfM, hnuM⟩ := hstep_done c hc_db
    have hnf1 : isFalsified M₁ c = false := by
      rw [Bool.eq_false_iff]
      intro hf
      apply hnfM
      rw [trailFalsifies_iff]
      intro l hl
      have hlm := (trailFalsifies_iff.mp ((isFalsified_eq_true_iff M₁ c).mp hf)) l hl
      rw [trailLits_cons, List.mem_cons] at hlm
      rcases hlm with heq | hrest
      · have hls : l = (easySelVar m i, true) := by rw [← negate_negate l, heq]; rfl
        exact absurd (hls ▸ hl) hnot
      · exact hrest
    refine ⟨hnf1, ?_⟩
    cases hfu : findUnitLit M₁ c with
    | none => rfl
    | some l =>
      obtain ⟨hlc, hl_un1, hrest1, _⟩ := findUnitLit_spec hfu
      have hl_unM : l.1 ∉ trailVars M := fun h =>
        hl_un1 (by rw [trailVars_cons]; exact List.mem_cons_of_mem _ h)
      have hrestM : ∀ l' ∈ c, l' ≠ l → l'.negate ∈ trailLits M := by
        intro l' hl' hne
        have h1 := hrest1 l' hl' hne
        rw [trailLits_cons, List.mem_cons] at h1
        rcases h1 with heq | hrest
        · have hls : l' = (easySelVar m i, true) := by rw [← negate_negate l', heq]; rfl
          exact absurd (hls ▸ hl') hnot
        · exact hrest
      have hunitM := findUnitLit_of_unit hinv.nodup hlc hl_unM hrestM
      rw [hnuM] at hunitM
      simp at hunitM
  have hstep1_pf : unitStep (pitfallFormula m) M₁ =
      .prop (easyAuxVar m i, true) (easyClausePos m i) := by
    rw [pitfallFormula_eq_append]
    have h1 : unitStep (pitfallUnitClauses m ++ pitfallBigClauses m ++ hardClauses m) M₁ =
        .done := by
      refine unitStep_eq_done_of_all fun c hc => ?_
      have hc_pf : c ∈ pitfallFormula m := by
        rw [pitfallFormula_eq_append]; exact List.mem_append_left _ hc
      refine hstep1_unchanged c hc_pf ?_
      intro hmem
      simp only [List.mem_append] at hc
      rcases hc with (hpu | hpb) | hh
      · rcases mem_pitfallUnitClauses.mp hpu with ⟨j, t, rfl⟩
        rcases mem_pitfallUnitClause.mp hmem with h | h
        · exact pitfallVar_ne_easySelVar m j i (congrArg Prod.fst h).symm
        · simp at h
      · rcases mem_pitfallBigClauses.mp hpb with ⟨j, rfl⟩
        rcases mem_pitfallBigClause.mp hmem with h | ⟨t, h⟩
        · exact pitfallVar_ne_easySelVar m j i (congrArg Prod.fst h).symm
        · exact hardIdxVar_ne_easySelVar m t i (congrArg Prod.fst h).symm
      · have hhv := hardClauses_vars_mem_hardVars hh hmem
        rw [mem_hardVars_iff] at hhv
        dsimp only at hhv
        have := easySelVar_val_bounds m i
        omega
    rw [unitStep_append_of_done h1, easyClauses_eq, unitStep_cons]
    have htop := hstep1_unchanged (easyTopClause m)
      (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr (mem_easyClauses.mpr (Or.inl rfl))))))
      (by intro h; rcases mem_easyTopClause.mp h with ⟨i', heq⟩; simp at heq)
    simp only [htop.1, Bool.false_eq_true, ↓reduceIte, htop.2]
    have hflat : ∀ (L : List (Fin m)), i ∈ L →
        unitStep (L.flatMap fun j => [easyClausePos m j, easyClauseNeg m j]) M₁ =
          .prop (easyAuxVar m i, true) (easyClausePos m i) := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons j rest ih =>
        rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, unitStep_cons]
        by_cases hji : j = i
        · subst hji
          have hnf_pos : isFalsified M₁ (easyClausePos m j) = false := by
            rw [Bool.eq_false_iff]
            intro hf
            have ha_f : (easyAuxVar m j, false) ∈ trailLits M₁ :=
              (trailFalsifies_iff.mp ((isFalsified_eq_true_iff M₁ _).mp hf))
                (easyAuxVar m j, true) (mem_easyClausePos.mpr (Or.inr rfl))
            rw [trailLits_cons, List.mem_cons] at ha_f
            rcases ha_f with h | h
            · exact easySelVar_ne_easyAuxVar m j j (congrArg Prod.fst h).symm
            · exact ha_un (mem_trailVars_of_mem_trailLits h)
          have hunit_pos : findUnitLit M₁ (easyClausePos m j) = some (easyAuxVar m j, true) := by
            refine findUnitLit_of_unit hinv₁.nodup (mem_easyClausePos.mpr (Or.inr rfl)) ?_ ?_
            · rw [trailVars_cons, List.mem_cons]
              rintro (h | h)
              · exact easySelVar_ne_easyAuxVar m j j h.symm
              · exact ha_un h
            · intro l' hl' hne
              rcases mem_easyClausePos.mp hl' with rfl | rfl
              · rw [trailLits_cons]; exact List.mem_cons_self
              · exact absurd rfl hne
          simp only [hnf_pos, Bool.false_eq_true, ↓reduceIte, hunit_pos]
        · have hpos_un := hstep1_unchanged (easyClausePos m j)
            (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
              (mem_easyClauses.mpr (Or.inr ⟨j, Or.inl rfl⟩))))))
            (by
              intro h
              rcases mem_easyClausePos.mp h with h1 | h2
              · exact hji (easySelVar_injective m (congrArg Prod.fst h1)).symm
              · exact easySelVar_ne_easyAuxVar m i j (congrArg Prod.fst h2))
          have hneg_un := hstep1_unchanged (easyClauseNeg m j)
            (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
              (mem_easyClauses.mpr (Or.inr ⟨j, Or.inr rfl⟩))))))
            (by
              intro h
              rcases mem_easyClauseNeg.mp h with h1 | h2
              · exact hji (easySelVar_injective m (congrArg Prod.fst h1)).symm
              · simp at h2)
          simp only [hpos_un.1, Bool.false_eq_true, ↓reduceIte, hpos_un.2]
          rw [unitStep_cons]
          simp only [hneg_un.1, Bool.false_eq_true, ↓reduceIte, hneg_un.2]
          rcases List.mem_cons.mp hL with rfl | hrest
          · exact absurd rfl hji
          · exact ih hrest
    exact hflat (List.finRange m) (List.mem_finRange i)
  have hstep1 : unitStep db M₁ = .prop (easyAuxVar m i, true) (easyClausePos m i) := by
    rw [unitStep_append_of_ne_done (by rw [hstep1_pf]; simp), hstep1_pf]
  have hpos_db : easyClausePos m i ∈ db :=
    List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
      (mem_easyClauses.mpr (Or.inr ⟨i, Or.inl rfl⟩))))))
  have hinv₂ : TrailInv db M₂ := by
    refine hinv₁.push_prop hpos_db (mem_easyClausePos.mpr (Or.inr rfl)) ?_ ?_ (trailLevel M + 1)
    · rw [trailVars_cons, List.mem_cons]
      rintro (h | h)
      · exact easySelVar_ne_easyAuxVar m i i h.symm
      · exact ha_un h
    · intro l' hl' hne
      rcases mem_easyClausePos.mp hl' with rfl | rfl
      · rw [trailLits_cons]; exact List.mem_cons_self
      · exact absurd rfl hne
  have hstep2_unchanged : ∀ c ∈ pitfallFormula m,
      (easyAuxVar m i, false) ∉ c → (easySelVar m i, true) ∉ c →
      isFalsified M₂ c = false ∧ findUnitLit M₂ c = none := by
    intro c hc hnotA hnotS
    have hc_db : c ∈ db := List.mem_append_left _ hc
    obtain ⟨hnfM, hnuM⟩ := hstep_done c hc_db
    have hnf2 : isFalsified M₂ c = false := by
      rw [Bool.eq_false_iff]
      intro hf
      apply hnfM
      rw [trailFalsifies_iff]
      intro l hl
      have hlm := (trailFalsifies_iff.mp ((isFalsified_eq_true_iff M₂ c).mp hf)) l hl
      simp only [M₂, M₁, trailLits_cons, List.mem_cons] at hlm
      rcases hlm with heq | heq | hrest
      · have : l = (easyAuxVar m i, false) := by rw [← negate_negate l, heq]; rfl
        exact absurd (this ▸ hl) hnotA
      · have : l = (easySelVar m i, true) := by rw [← negate_negate l, heq]; rfl
        exact absurd (this ▸ hl) hnotS
      · exact hrest
    refine ⟨hnf2, ?_⟩
    cases hfu : findUnitLit M₂ c with
    | none => rfl
    | some l =>
      obtain ⟨hlc, hl_un2, hrest2, _⟩ := findUnitLit_spec hfu
      have hl_unM : l.1 ∉ trailVars M := fun h =>
        hl_un2 (by simp [M₂, M₁, trailVars_cons, h])
      have hrestM : ∀ l' ∈ c, l' ≠ l → l'.negate ∈ trailLits M := by
        intro l' hl' hne
        have h1 := hrest2 l' hl' hne
        simp only [M₂, M₁, trailLits_cons, List.mem_cons] at h1
        rcases h1 with heq | heq | hrest
        · have : l' = (easyAuxVar m i, false) := by rw [← negate_negate l', heq]; rfl
          exact absurd (this ▸ hl') hnotA
        · have : l' = (easySelVar m i, true) := by rw [← negate_negate l', heq]; rfl
          exact absurd (this ▸ hl') hnotS
        · exact hrest
      have hunitM := findUnitLit_of_unit hinv.nodup hlc hl_unM hrestM
      rw [hnuM] at hunitM
      simp at hunitM
  have hstep2_pf : unitStep (pitfallFormula m) M₂ = .conflict (easyClauseNeg m i) := by
    rw [pitfallFormula_eq_append]
    have h1 : unitStep (pitfallUnitClauses m ++ pitfallBigClauses m ++ hardClauses m) M₂ =
        .done := by
      refine unitStep_eq_done_of_all fun c hc => ?_
      have hc_pf : c ∈ pitfallFormula m := by
        rw [pitfallFormula_eq_append]; exact List.mem_append_left _ hc
      refine hstep2_unchanged c hc_pf ?_ ?_
      · intro hmem
        simp only [List.mem_append] at hc
        rcases hc with (hpu | hpb) | hh
        · rcases mem_pitfallUnitClauses.mp hpu with ⟨j, t, rfl⟩
          rcases mem_pitfallUnitClause.mp hmem with h | h
          · simp at h
          · exact hardIdxVar_ne_easyAuxVar m t i (congrArg Prod.fst h).symm
        · rcases mem_pitfallBigClauses.mp hpb with ⟨j, rfl⟩
          rcases mem_pitfallBigClause.mp hmem with h | ⟨_, h⟩ <;> simp at h
        · have hhv := hardClauses_vars_mem_hardVars hh hmem
          rw [mem_hardVars_iff] at hhv
          dsimp only at hhv
          have := easyAuxVar_val_bounds m i
          omega
      · intro hmem
        simp only [List.mem_append] at hc
        rcases hc with (hpu | hpb) | hh
        · rcases mem_pitfallUnitClauses.mp hpu with ⟨j, t, rfl⟩
          rcases mem_pitfallUnitClause.mp hmem with h | h
          · exact pitfallVar_ne_easySelVar m j i (congrArg Prod.fst h).symm
          · simp at h
        · rcases mem_pitfallBigClauses.mp hpb with ⟨j, rfl⟩
          rcases mem_pitfallBigClause.mp hmem with h | ⟨t, h⟩
          · exact pitfallVar_ne_easySelVar m j i (congrArg Prod.fst h).symm
          · exact hardIdxVar_ne_easySelVar m t i (congrArg Prod.fst h).symm
        · have hhv := hardClauses_vars_mem_hardVars hh hmem
          rw [mem_hardVars_iff] at hhv
          dsimp only at hhv
          have := easySelVar_val_bounds m i
          omega
    rw [unitStep_append_of_done h1, easyClauses_eq, unitStep_cons]
    have htop := hstep2_unchanged (easyTopClause m)
      (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr (mem_easyClauses.mpr (Or.inl rfl))))))
      (by intro h; rcases mem_easyTopClause.mp h with ⟨i', heq⟩
          exact easySelVar_ne_easyAuxVar m i' i (congrArg Prod.fst heq).symm)
      (by intro h; rcases mem_easyTopClause.mp h with ⟨i', heq⟩; simp at heq)
    simp only [htop.1, Bool.false_eq_true, ↓reduceIte, htop.2]
    have hflat : ∀ (L : List (Fin m)), i ∈ L →
        unitStep (L.flatMap fun j => [easyClausePos m j, easyClauseNeg m j]) M₂ =
          .conflict (easyClauseNeg m i) := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons j rest ih =>
        rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, unitStep_cons]
        by_cases hji : j = i
        · subst hji
          have hpos_sat := not_falsified_and_not_unit_of_satisfied hinv₂.nodup
            (l := (easyAuxVar m j, true))
            (mem_easyClausePos.mpr (Or.inr rfl)) (by simp [M₂, trailLits_cons])
          have hneg_fals : isFalsified M₂ (easyClauseNeg m j) = true := by
            rw [isFalsified_eq_true_iff, trailFalsifies_iff]
            intro l hl
            rcases mem_easyClauseNeg.mp hl with rfl | rfl <;>
              simp [M₂, M₁, trailLits_cons, Std.Sat.Literal.negate]
          simp only [hpos_sat.1, Bool.false_eq_true, ↓reduceIte, hpos_sat.2]
          rw [unitStep_cons]
          simp only [hneg_fals, ↓reduceIte]
        · have hpos_un := hstep2_unchanged (easyClausePos m j)
            (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
              (mem_easyClauses.mpr (Or.inr ⟨j, Or.inl rfl⟩))))))
            (by intro h; rcases mem_easyClausePos.mp h with h1 | h2
                · simp at h1
                · simp at h2)
            (by
              intro h
              rcases mem_easyClausePos.mp h with h1 | h2
              · exact hji (easySelVar_injective m (congrArg Prod.fst h1)).symm
              · exact easySelVar_ne_easyAuxVar m i j (congrArg Prod.fst h2))
          have hneg_un := hstep2_unchanged (easyClauseNeg m j)
            (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inr
              (mem_easyClauses.mpr (Or.inr ⟨j, Or.inr rfl⟩))))))
            (by
              intro h
              rcases mem_easyClauseNeg.mp h with h1 | h2
              · simp at h1
              · exact hji (easyAuxVar_injective m (congrArg Prod.fst h2)).symm)
            (by
              intro h
              rcases mem_easyClauseNeg.mp h with h1 | h2
              · exact hji (easySelVar_injective m (congrArg Prod.fst h1)).symm
              · simp at h2)
          simp only [hpos_un.1, Bool.false_eq_true, ↓reduceIte, hpos_un.2]
          rw [unitStep_cons]
          simp only [hneg_un.1, Bool.false_eq_true, ↓reduceIte, hneg_un.2]
          rcases List.mem_cons.mp hL with rfl | hrest
          · exact absurd rfl hji
          · exact ih hrest
    exact hflat (List.finRange m) (List.mem_finRange i)
  have hstep2 : unitStep db M₂ = .conflict (easyClauseNeg m i) := by
    rw [unitStep_append_of_ne_done (by rw [hstep2_pf]; simp), hstep2_pf]
  have hres_val : resolveOn (easyClauseNeg m i) (easyClausePos m i) (easyAuxVar m i, false) =
      [(easySelVar m i, true), (easySelVar m i, true)] := by
    rw [resolveOn_false, easyClausePos_eq, easyClauseNeg_eq]
    simp [Clause.resolvent, easySelVar_ne_easyAuxVar m i i]
  have han : analyzeConflict M₂ (easyClauseNeg m i) =
      ([(easySelVar m i, true), (easySelVar m i, true)],
       [[(easySelVar m i, true), (easySelVar m i, true)]],
       (easyClausePos m i).map Prod.fst ++ (easyClauseNeg m i).map Prod.fst) := by
    have hsp := analyzeConflict_single_prop (M := M₁)
      (l := (easyAuxVar m i, true)) (lv := trailLevel M + 1)
      (r := easyClausePos m i) (c := easyClauseNeg m i)
      (by simpa [Std.Sat.Literal.negate] using mem_easyClauseNeg.mpr (Or.inr rfl))
      (by
        intro e he hsome
        change e.lit.negate ∉ resolveOn (easyClauseNeg m i) (easyClausePos m i)
          (easyAuxVar m i, false)
        rw [hres_val]
        simp only [M₁, List.mem_cons] at he
        rcases he with rfl | heM
        · simp at hsome
        · intro hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have he_lit : e.lit ∈ trailLits M := mem_trailLits_of_mem heM
          have he_f : e.lit = (easySelVar m i, false) := by
            rcases hmem with h | h <;> (rw [← negate_negate e.lit, h]; rfl)
          exact hi_un (by
            have := mem_trailVars_of_mem_trailLits he_lit
            rwa [he_f] at this))
    simpa [M₂, Std.Sat.Literal.negate, hres_val] using hsp
  have hnum_ge : 2 ≤ pitfallNumVars m := by
    rw [pitfallNumVars_eq, hardCount_eq]
    nlinarith
  have hfuel_eq : pitfallNumVars m + 1 = (pitfallNumVars m - 1) + 2 := by omega
  refine ⟨?_, hinv₂, han⟩
  rw [unitPropagate_eq, hfuel_eq, unitPropagateFuel_succ, hstep1]
  dsimp only
  have hlv1 : trailLevel M₁ = trailLevel M + 1 := trailLevel_cons_none _ _ _
  rw [hlv1, unitPropagateFuel_succ, hstep2]

/-! ### Partial-reset ordering preservation helpers -/

/-- If `G.card ≤ k` and every `u ∈ G` has strictly higher activity than every `w ∉ G` in `S`,
then after `applyPartialReset k S π`, every `u ∈ G` still has strictly higher activity than every
`w ∉ G`. -/
theorem partialReset_preserves_act_sep {N k : ℕ} {G : Finset (Fin N)}
    {S : SolverState N} (π : Equiv.Perm (Fin N)) (hGk : G.card ≤ k)
    (hact : ∀ u ∈ G, ∀ w ∉ G, S.act w < S.act u) :
    ∀ u ∈ G, ∀ w ∉ G, (applyPartialReset k S π).act w < (applyPartialReset k S π).act u := by
  intro u hu w hw
  rw [applyPartialReset_act_lt_iff]
  set ord := varOrder S.act S.tie
  set pord := partialResetOrder k S π
  have hord_len : ord.length = N := length_varOrder S.act S.tie
  have hpord_len : pord.length = N := length_partialResetOrder k S π
  have hu_lt : ord.idxOf u < G.card := idxOf_lt_card_of_act_gt hact u hu
  have htake : pord.take k = ord.take k := by
    have := partialReset_preserves_topK k S π
    rwa [varOrder_applyPartialReset] at this
  have hu_lt_k : ord.idxOf u < k := lt_of_lt_of_le hu_lt hGk
  have hu_lt_ord : ord.idxOf u < ord.length :=
    List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie u)
  have hu_idx_eq : pord.idxOf u = ord.idxOf u := by
    have hlt1 : ord.idxOf u < pord.length := by omega
    have hlt2 : ord.idxOf u < (pord.take k).length := by
      rw [List.length_take]; omega
    have hget_eq : pord[ord.idxOf u]'hlt1 = u := by
      have h1 : (pord.take k)[ord.idxOf u]'hlt2 = pord[ord.idxOf u]'hlt1 := List.getElem_take
      rw [← h1]
      have h2 : (pord.take k)[ord.idxOf u]'hlt2 =
          (ord.take k)[ord.idxOf u]'(by rw [← htake]; exact hlt2) := by simp [htake]
      rw [h2, List.getElem_take]
      exact List.getElem_idxOf hu_lt_ord
    have hjlt : pord.idxOf u < pord.length :=
      List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π u)
    exact (List.Nodup.getElem_inj_iff (partialResetOrder_nodup k S π)).mp
      (by rw [List.getElem_idxOf hjlt, hget_eq])
  have hw_ge : G.card ≤ pord.idxOf w := by
    by_contra hlt
    push Not at hlt
    have hlt_k : pord.idxOf w < k := lt_of_lt_of_le hlt hGk
    have hw_lt_p : pord.idxOf w < pord.length :=
      List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π w)
    have hlt_take : pord.idxOf w < (ord.take k).length := by
      rw [← htake, List.length_take]; omega
    have hget_w : ord[pord.idxOf w]'(by omega) = w := by
      have h1 : (ord.take k)[pord.idxOf w]'hlt_take = ord[pord.idxOf w]'(by omega) :=
        List.getElem_take
      rw [← h1]
      have h2 : (ord.take k)[pord.idxOf w]'hlt_take =
          (pord.take k)[pord.idxOf w]'(by rw [htake]; exact hlt_take) := by simp [htake]
      rw [h2, List.getElem_take, List.getElem_idxOf hw_lt_p]
    have hw_idx_s : ord.idxOf w < G.card := by
      have hw_lt_s := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie w)
      have heq_idx : ord.idxOf w = pord.idxOf w :=
        (List.Nodup.getElem_inj_iff (varOrder_nodup S.act S.tie)).mp
          (by rw [List.getElem_idxOf hw_lt_s, hget_w])
      omega
    have hsub : (G.image fun x => ord.idxOf x) ⊆ Finset.range G.card := by
      intro idx hidx
      rcases Finset.mem_image.mp hidx with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (idxOf_lt_card_of_act_gt hact x hx)
    have hinj : Set.InjOn (fun x => ord.idxOf x) (G : Set _) := by
      intro a _ b _ hab
      have ha := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie a)
      have hb := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie b)
      rw [← List.getElem_idxOf ha, ← List.getElem_idxOf hb]
      congr 1
    have hEq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
    have hw_in : ord.idxOf w ∈ G.image (fun x => ord.idxOf x) := by
      rw [hEq]; exact Finset.mem_range.mpr hw_idx_s
    rcases Finset.mem_image.mp hw_in with ⟨x, hxG, hxw⟩
    have hxlt := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie x)
    have hwlt := List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie w)
    have hxw_eq : x = w := by
      rw [← List.getElem_idxOf hxlt, ← List.getElem_idxOf hwlt]; congr 1
    exact hw (hxw_eq ▸ hxG)
  omega

/-- If every variable preceding `p` in `varOrder S.act S.tie` lies in a finite set `A` with
`A.card < k`, then `applyPartialReset k S π` preserves the exact set of variables preceding `p`. -/
theorem partialReset_preserves_prefix {N k : ℕ} {A : Finset (Fin N)} {p : Fin N}
    {S : SolverState N} (π : Equiv.Perm (Fin N)) (hAk : A.card < k)
    (hpref : ∀ v, (varOrder S.act S.tie).idxOf v < (varOrder S.act S.tie).idxOf p → v ∈ A) :
    ∀ v, (varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie).idxOf v <
        (varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie).idxOf p →
        v ∈ A := by
  rw [varOrder_applyPartialReset]
  set ord := varOrder S.act S.tie
  set pord := partialResetOrder k S π
  have hord_len : ord.length = N := length_varOrder S.act S.tie
  have hpord_len : pord.length = N := length_partialResetOrder k S π
  have hp_lt_ord : ord.idxOf p < ord.length :=
    List.idxOf_lt_length_of_mem (mem_varOrder S.act S.tie p)
  have hp_le_A : ord.idxOf p ≤ A.card := by
    have hsub : (ord.take (ord.idxOf p)).toFinset ⊆ A := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [List.length_take] at hj
      have hj_ord : j < ord.length := by omega
      rw [List.getElem_take]
      apply hpref
      have : ord.idxOf ord[j] = j :=
        (List.Nodup.getElem_inj_iff (varOrder_nodup S.act S.tie)).mp
          (List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_varOrder _ _ _)))
      omega
    have hnd_take : (ord.take (ord.idxOf p)).Nodup :=
      (varOrder_nodup S.act S.tie).sublist (List.take_sublist _ _)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_take, List.length_take, Nat.min_eq_left (by omega)] at hcard
    exact hcard
  have hp_lt_k : ord.idxOf p < k := lt_of_le_of_lt hp_le_A hAk
  have htake : pord.take k = ord.take k := by
    have := partialReset_preserves_topK k S π
    rwa [varOrder_applyPartialReset] at this
  have hp_idx_eq : pord.idxOf p = ord.idxOf p := by
    have hlt1 : ord.idxOf p < pord.length := by omega
    have hlt2 : ord.idxOf p < (pord.take k).length := by rw [List.length_take]; omega
    have hget : pord[ord.idxOf p]'hlt1 = p := by
      have h1 : (pord.take k)[ord.idxOf p]'hlt2 = pord[ord.idxOf p]'hlt1 := List.getElem_take
      rw [← h1]
      have h2 : (pord.take k)[ord.idxOf p]'hlt2 =
          (ord.take k)[ord.idxOf p]'(by rw [← htake]; exact hlt2) := by simp [htake]
      rw [h2, List.getElem_take]
      exact List.getElem_idxOf hp_lt_ord
    have hjlt := List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π p)
    exact (List.Nodup.getElem_inj_iff (partialResetOrder_nodup k S π)).mp
      (by rw [List.getElem_idxOf hjlt, hget])
  intro v hv
  rw [hp_idx_eq] at hv
  have hv_lt_k : pord.idxOf v < k := lt_trans hv hp_lt_k
  have hv_lt_p : pord.idxOf v < pord.length :=
    List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π v)
  have hv_lt_take : pord.idxOf v < (ord.take k).length := by
    rw [← htake, List.length_take]; omega
  have hget_v : ord[pord.idxOf v]'(by omega) = v := by
    have h1 : (ord.take k)[pord.idxOf v]'hv_lt_take = ord[pord.idxOf v]'(by omega) :=
      List.getElem_take
    rw [← h1]
    have h2 : (ord.take k)[pord.idxOf v]'hv_lt_take =
        (pord.take k)[pord.idxOf v]'(by rw [htake]; exact hv_lt_take) := by simp [htake]
    rw [h2, List.getElem_take, List.getElem_idxOf hv_lt_p]
  have hv_idx_eq : ord.idxOf v = pord.idxOf v :=
    (List.Nodup.getElem_inj_iff (varOrder_nodup S.act S.tie)).mp
      (by rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_varOrder _ _ v)), hget_v])
  exact hpref v (hv_idx_eq ▸ hv)

end

end Papers.arxiv_2404_03753
