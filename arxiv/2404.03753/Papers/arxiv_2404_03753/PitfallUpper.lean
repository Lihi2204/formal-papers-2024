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
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-!
# Upper-Bound Progress Analysis for Full and `k`-Partial Resets

This module proves the deterministic per-window progress dichotomy for `k`-partial resets (and
hence `0`-partial / full resets) on `pitfallFormula m` (`main.tex:242-244, 255-257`).

## Main definitions

- `Papers.arxiv_2404_03753.learnedEasySels`: the set of easy selector indices `i : Fin m` whose
  level-0 double-unit clause `[(easySelVar m i, true), (easySelVar m i, true)]` is already present
  in the clause database.
- `Papers.arxiv_2404_03753.HasPitfallPrefix`: predicate asserting that a solver state's database
  extends `pitfallFormula m` by learned clauses.
- `Papers.arxiv_2404_03753.preResetTrace`: pre-reset state sequence indexed by the number of
  randomized reset steps `t`.
- `Papers.arxiv_2404_03753.preDepthLeCount`: cumulative count of depth-`≤ k` conflicts along
  `preResetTrace`.

## Main results

- `Papers.arxiv_2404_03753.partialReset_window_progress`: for any `k : ℕ` and any state `R`
  satisfying `HasPitfallPrefix m R`, either (1) every permutation `π` causes
  `runWindow (applyPartialReset k R π)` to terminate or conflict at decision depth `≤ k`, or
  (2) there exist an unassigned easy selector `i*` and a nonempty unassigned subset `U` (both
  independent of `π`) such that whenever `π` minimizes `U` at `easySelVar m i*`, the window learns
  `[(easySelVar m i*, true), (easySelVar m i*, true)]`, strictly increasing
  `(learnedEasySels m R.db).card` by `1`.
- `Papers.arxiv_2404_03753.preDepthLeCount_le`: along any execution, the total number of
  depth-`≤ k` conflicts is at most `(2 * pitfallNumVars m + 1) ^ k`.
- `Papers.arxiv_2404_03753.solverTrace_eq_preResetTrace_map`: exact bridge between `solverTrace`
  and `preResetTrace`.
-/

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

public section

/-! ### Learned easy selectors and pitfall-prefix invariant -/

/-- Set of easy selector indices `i : Fin m` whose level-0 double-unit clause
`[(easySelVar m i, true), (easySelVar m i, true)]` already belongs to `db`. -/
def learnedEasySels (m : ℕ) (db : CNF (Fin (pitfallNumVars m))) : Finset (Fin m) :=
  Finset.univ.filter fun i => [(easySelVar m i, true), (easySelVar m i, true)] ∈ db

/-- Membership characterization for `learnedEasySels`. -/
theorem mem_learnedEasySels_iff {m : ℕ} {db : CNF (Fin (pitfallNumVars m))} {i : Fin m} :
    i ∈ learnedEasySels m db ↔ [(easySelVar m i, true), (easySelVar m i, true)] ∈ db := by
  simp [learnedEasySels]

/-- Cardinality of `learnedEasySels m db` is at most `m`. -/
theorem card_learnedEasySels_le (m : ℕ) (db : CNF (Fin (pitfallNumVars m))) :
    (learnedEasySels m db).card ≤ m := by
  have := Finset.card_le_univ (learnedEasySels m db)
  rwa [Fintype.card_fin] at this

/-- Appending any clause to `db` monotonically increases `learnedEasySels`. -/
theorem learnedEasySels_subset_append (m : ℕ) (db : CNF (Fin (pitfallNumVars m)))
    (c : Clause (Fin (pitfallNumVars m))) :
    learnedEasySels m db ⊆ learnedEasySels m (db ++ [c]) := by
  intro i hi
  rw [mem_learnedEasySels_iff] at hi ⊢
  exact List.mem_append_left _ hi

/-- Appending a new double-unit clause `[(easySelVar m i, true), (easySelVar m i, true)]` strictly
increases `(learnedEasySels m db).card` by `1`. -/
theorem card_learnedEasySels_append_unit {m : ℕ} {db : CNF (Fin (pitfallNumVars m))} {i : Fin m}
    (hnot : i ∉ learnedEasySels m db) :
    (learnedEasySels m (db ++ [[(easySelVar m i, true), (easySelVar m i, true)]])).card =
      (learnedEasySels m db).card + 1 := by
  have heq : learnedEasySels m (db ++ [[(easySelVar m i, true), (easySelVar m i, true)]]) =
      insert i (learnedEasySels m db) := by
    ext j
    simp only [mem_learnedEasySels_iff, Finset.mem_insert, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · left
        have hhead := congrArg (fun l => l.head?) h
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact easySelVar_injective m (congrArg Prod.fst hhead)
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- A solver state `S` has `pitfallFormula m` as a prefix of its clause database. -/
def HasPitfallPrefix (m : ℕ) (S : SolverState (pitfallNumVars m)) : Prop :=
  ∃ learnt, S.db = pitfallFormula m ++ learnt

/-- `SolverState.init (pitfallFormula m) π₀ γ` satisfies `HasPitfallPrefix m`. -/
theorem hasPitfallPrefix_init (m : ℕ) (π₀ : Equiv.Perm (Fin (pitfallNumVars m))) (γ : ℝ) :
    HasPitfallPrefix m (SolverState.init (pitfallFormula m) π₀ γ) :=
  ⟨[], by simp⟩

/-- `applyPolicy` preserves `HasPitfallPrefix m`. -/
theorem HasPitfallPrefix.applyPolicy {m : ℕ} {S : SolverState (pitfallNumVars m)}
    (h : HasPitfallPrefix m S) (pol : ResetPolicy) (π : Equiv.Perm (Fin (pitfallNumVars m))) :
    HasPitfallPrefix m (applyPolicy pol S π) := by
  rcases h with ⟨learnt, hdb⟩
  exact ⟨learnt, by rw [applyPolicy_db, hdb]⟩

/-- `applyPartialReset` preserves `HasPitfallPrefix m`. -/
theorem HasPitfallPrefix.applyPartialReset {m : ℕ} {S : SolverState (pitfallNumVars m)}
    (h : HasPitfallPrefix m S) (k : ℕ) (π : Equiv.Perm (Fin (pitfallNumVars m))) :
    HasPitfallPrefix m (applyPartialReset k S π) := by
  rw [← applyPolicy_partialReset]
  exact h.applyPolicy (.partialReset k) π

/-- If `HasPitfallPrefix m S`, then `runWindow S` never returns `.sat`, and on `.conflict S' _ _`
the successor state `S'` still satisfies `HasPitfallPrefix m`. -/
theorem HasPitfallPrefix.runWindow_spec {m : ℕ} {S : SolverState (pitfallNumVars m)}
    (h : HasPitfallPrefix m S) :
    match runWindow S with
    | .sat _ => False
    | .unsat _ _ => True
    | .conflict S' learnt _ => HasPitfallPrefix m S' ∧ S'.db = S.db ++ [learnt] := by
  have hsp := _root_.Papers.arxiv_2404_03753.runWindow_spec S
  cases hwin : runWindow S with
  | unsat _ _ => trivial
  | sat M' =>
    rw [hwin] at hsp
    rcases h with ⟨learnt, hdb⟩
    have hsat := eval_trailAssignment_of_complete hsp.1.nodup hsp.2.1 hsp.2.2
    apply pitfallFormula_not_satisfiable m
    refine ⟨trailAssignment M', ?_⟩
    rw [CNF.eval_eq_true_iff] at hsat ⊢
    exact fun c hc => hsat c (by rw [hdb]; exact List.mem_append_left _ hc)
  | conflict S' learnt depth =>
    rw [hwin] at hsp
    rcases h with ⟨old, hdb⟩
    exact ⟨⟨old ++ [learnt], by rw [hsp.1, hdb, List.append_assoc]⟩, hsp.1⟩

/-! ### Top-`k` deterministic prefix simulation and progress dichotomy -/

/-- **Single-window progress dichotomy for `k`-partial resets (`main.tex:242-244, 255-257`)**:
given `m ≥ 1`, `k : ℕ`, and any state `R` satisfying `HasPitfallPrefix m R`, either:
1. *(Low-depth / termination branch, independent of `π`)*: for every permutation `π`,
   `runWindow (applyPartialReset k R π)` either terminates (`.unsat`) or returns
   `.conflict R' learnt depth` with `depth ≤ k` (and `R'.db = R.db ++ [learnt]`); or
2. *(Easy-selector learning branch)*: there exist an easy index `i* ∉ learnedEasySels m R.db` and
   a nonempty subset `U : Finset (Fin (pitfallNumVars m))` with `easySelVar m i* ∈ U` (both
   independent of `π`) such that whenever `π` minimizes `U` at `easySelVar m i*`
   (`∀ u ∈ U, π (easySelVar m i*) ≤ π u`), `runWindow (applyPartialReset k R π)` returns
   `.conflict R' [(easySelVar m i*, true), (easySelVar m i*, true)] _` with
   `(learnedEasySels m R'.db).card = (learnedEasySels m R.db).card + 1`. -/
theorem partialReset_window_progress {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {R : SolverState (pitfallNumVars m)} (hpref : HasPitfallPrefix m R) :
    (∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
      match runWindow (applyPartialReset k R π) with
      | .sat _ => False
      | .unsat _ _ => True
      | .conflict R' learnt depth => depth ≤ k ∧ R'.db = R.db ++ [learnt]) ∨
    (∃ (i_star : Fin m) (U : Finset (Fin (pitfallNumVars m))),
      i_star ∉ learnedEasySels m R.db ∧
      easySelVar m i_star ∈ U ∧
      ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
        (∀ u ∈ U, π (easySelVar m i_star) ≤ π u) →
        match runWindow (applyPartialReset k R π) with
        | .sat _ => False
        | .unsat _ _ => True
        | .conflict R' _ _ =>
          (learnedEasySels m R'.db).card = (learnedEasySels m R.db).card + 1) := by
  set topK := (varOrder R.act R.tie).take k
  have htopK_len : topK.length ≤ k := List.length_take_le k _
  have htopK_eq : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
      (varOrder (applyPartialReset k R π).act (applyPartialReset k R π).tie).take k = topK :=
    fun π => partialReset_preserves_topK k R π
  have hdb_eq : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
      (applyPartialReset k R π).db = R.db :=
    fun π => applyPartialReset_db k R π
  have hfuel : ∀ (fuel : ℕ) (M : List (TrailEntry (pitfallNumVars m))),
      TrailInv R.db M →
      (∀ l ∈ trailDecisions M, l.1 ∈ topK) →
      pitfallNumVars m - M.length < fuel →
      (∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
        match runWindowFuel fuel (applyPartialReset k R π) M with
        | .sat _ => False
        | .unsat _ _ => True
        | .conflict R' learnt depth => depth ≤ k ∧ R'.db = R.db ++ [learnt]) ∨
      (∃ (i_star : Fin m) (U : Finset (Fin (pitfallNumVars m))),
        i_star ∉ learnedEasySels m R.db ∧
        easySelVar m i_star ∈ U ∧
        ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
          (∀ u ∈ U, π (easySelVar m i_star) ≤ π u) →
          match runWindowFuel fuel (applyPartialReset k R π) M with
          | .sat _ => False
          | .unsat _ _ => True
          | .conflict R' _ _ =>
            (learnedEasySels m R'.db).card = (learnedEasySels m R.db).card + 1) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; omega
    | succ fuel ih =>
      intro M hinv hdec_top hflt
      have hup_spec := unitPropagate_spec hinv
      cases hup : unitPropagate R.db M with
      | conflict M' c =>
        rw [hup] at hup_spec
        rcases hup_spec with ⟨hinv', _, _, pre, hM', hpre⟩
        have hdec_eq : trailDecisions M' = trailDecisions M := by
          rw [hM', trailDecisions_append_of_isSome hpre]
        have hlv_le : trailLevel M' ≤ k := by
          have hnd_dec : ((trailDecisions M').map Prod.fst).Nodup :=
            hinv'.nodup.sublist (trailDecisions_vars_sublist M')
          have hsub_fin : ((trailDecisions M').map Prod.fst).toFinset ⊆ topK.toFinset := by
            intro v hv
            rw [List.mem_toFinset] at hv ⊢
            rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
            rw [hdec_eq] at hl
            exact hdec_top l hl
          have hcard := Finset.card_le_card hsub_fin
          rw [List.toFinset_card_of_nodup hnd_dec, List.length_map] at hcard
          have htop_card : topK.toFinset.card ≤ topK.length := List.toFinset_card_le _
          have hlv_def := trailLevel_eq_length_trailDecisions M'
          omega
        left
        intro π
        rw [runWindowFuel_succ, hdb_eq π, hup]
        dsimp only
        by_cases hlv0 : trailLevel M' = 0
        · simp only [hlv0, ↓reduceIte]
        · simp only [hlv0, ↓reduceIte]
          refine ⟨hlv_le, ?_⟩
          rw [vsidsBump_db]
      | quiescent M' =>
        rw [hup] at hup_spec
        rcases hup_spec with ⟨hinv', hdone', pre, hM', hpre⟩
        have hdec_eq : trailDecisions M' = trailDecisions M := by
          rw [hM', trailDecisions_append_of_isSome hpre]
        cases hfind : topK.find? (fun x => !decide (x ∈ trailVars M')) with
        | some v =>
          have hv_mem : v ∈ topK := List.mem_of_find?_eq_some hfind
          have hv_un : v ∉ trailVars M' := by
            have := List.find?_some hfind
            simpa using this
          have hinv'' : TrailInv R.db (⟨(v, false), trailLevel M' + 1, none⟩ :: M') :=
            hinv'.push_decision (l := (v, false)) hv_un (trailLevel M' + 1)
          have hdec_top'' : ∀ l ∈ trailDecisions (⟨(v, false), trailLevel M' + 1, none⟩ :: M'),
              l.1 ∈ topK := by
            intro l hl
            rw [trailDecisions_cons_none, List.mem_cons] at hl
            rcases hl with rfl | hl'
            · exact hv_mem
            · rw [hdec_eq] at hl'; exact hdec_top l hl'
          have hMle : M.length ≤ M'.length := by simp [hM']
          have hlen'' := length_le_of_nodup_trailVars hinv''.nodup
          have hrec := ih _ hinv'' hdec_top'' (by simp only [List.length_cons] at hlen'' ⊢; omega)
          have hpick_all : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
              pickBranchVar (applyPartialReset k R π).act (applyPartialReset k R π).tie M' =
                some v := by
            intro π
            refine pickBranchVar_eq_of_find_take (k := k) ?_
            rw [htopK_eq π]
            exact hfind
          rcases hrec with hL | ⟨i_star, U, hi_not, hi_mem, hR⟩
          · left
            intro π
            rw [runWindowFuel_succ, hdb_eq π, hup]
            dsimp only
            rw [hpick_all π]
            exact hL π
          · right
            refine ⟨i_star, U, hi_not, hi_mem, fun π hmin => ?_⟩
            rw [runWindowFuel_succ, hdb_eq π, hup]
            dsimp only
            rw [hpick_all π]
            exact hR π hmin
        | none =>
          have htopK_all : ∀ x ∈ topK, x ∈ trailVars M' := by
            intro x hx
            have := List.find?_eq_none.mp hfind x hx
            simpa using this
          rcases hpref with ⟨learnt, hRdb⟩
          obtain ⟨i_star, hi_un⟩ :=
            quiescent_exists_unassigned_easySel (hRdb ▸ hinv') (hRdb ▸ hdone')
          have hi_not_learned : i_star ∉ learnedEasySels m R.db := by
            intro hmem
            rw [mem_learnedEasySels_iff] at hmem
            have hstep_done := unitStep_spec R.db M'
            rw [hdone'] at hstep_done
            have hunit : findUnitLit M' [(easySelVar m i_star, true), (easySelVar m i_star, true)] =
                some (easySelVar m i_star, true) := by
              refine findUnitLit_of_unit hinv'.nodup List.mem_cons_self hi_un ?_
              intro l' hl' hne
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
              rcases hl' with rfl | rfl <;> exact absurd rfl hne
            have := (hstep_done _ hmem).2
            rw [hunit] at this
            simp at this
          set U : Finset (Fin (pitfallNumVars m)) := Finset.univ.filter fun v => v ∉ trailVars M'
          have hi_mem_U : easySelVar m i_star ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_un⟩
          right
          refine ⟨i_star, U, hi_not_learned, hi_mem_U, ?_⟩
          intro π hmin
          have hpick_star : pickBranchVar (applyPartialReset k R π).act
              (applyPartialReset k R π).tie M' = some (easySelVar m i_star) := by
            cases hp : pickBranchVar (applyPartialReset k R π).act
                (applyPartialReset k R π).tie M' with
            | none =>
              exact absurd (pickBranchVar_none_spec hp (easySelVar m i_star)) hi_un
            | some v =>
              obtain ⟨hv_un, hv_min⟩ := pickBranchVar_some_spec hp
              have hv_U : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_un⟩
              have hv_not_top : v ∉ topK := fun h => hv_un (htopK_all v h)
              have hi_not_top : easySelVar m i_star ∉ topK := fun h => hi_un (htopK_all _ h)
              have hle1 : (varOrder (applyPartialReset k R π).act
                  (applyPartialReset k R π).tie).idxOf (easySelVar m i_star) ≤
                  (varOrder (applyPartialReset k R π).act
                    (applyPartialReset k R π).tie).idxOf v :=
                partialReset_rest_idxOf_le hi_not_top hv_not_top (hmin v hv_U)
              have hle2 : (varOrder (applyPartialReset k R π).act
                  (applyPartialReset k R π).tie).idxOf v ≤
                  (varOrder (applyPartialReset k R π).act
                    (applyPartialReset k R π).tie).idxOf (easySelVar m i_star) :=
                hv_min (easySelVar m i_star) hi_un
              have heq_idx : (varOrder (applyPartialReset k R π).act
                  (applyPartialReset k R π).tie).idxOf v =
                  (varOrder (applyPartialReset k R π).act
                    (applyPartialReset k R π).tie).idxOf (easySelVar m i_star) :=
                le_antisymm hle2 hle1
              have hlt1 := List.idxOf_lt_length_of_mem
                (mem_varOrder (applyPartialReset k R π).act (applyPartialReset k R π).tie v)
              have hlt2 := List.idxOf_lt_length_of_mem
                (mem_varOrder (applyPartialReset k R π).act (applyPartialReset k R π).tie
                  (easySelVar m i_star))
              have hveq : v = easySelVar m i_star := by
                rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
                congr 1
              rw [hveq]
          have hMle : M.length ≤ M'.length := by simp [hM']
          have hfuel_pos : 0 < fuel := by
            have hlen' := length_le_of_nodup_trailVars
              (hinv'.push_decision (l := (easySelVar m i_star, false)) hi_un
                (trailLevel M' + 1)).nodup
            simp only [List.length_cons] at hlen'
            omega
          obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
          rw [runWindowFuel_succ, hdb_eq π, hup]
          dsimp only
          rw [hpick_star]
          dsimp only
          rw [runWindowFuel_succ, hdb_eq π]
          have hconf := unitPropagate_easySel_conflict hm (hRdb ▸ hinv') (hRdb ▸ hdone') hi_un
          rw [← hRdb] at hconf
          obtain ⟨hup_conf, _, han⟩ := hconf
          rw [hup_conf]
          dsimp only
          set M₁ : List (TrailEntry (pitfallNumVars m)) :=
            ⟨(easySelVar m i_star, false), trailLevel M' + 1, none⟩ :: M'
          set M₂ : List (TrailEntry (pitfallNumVars m)) :=
            ⟨(easyAuxVar m i_star, true), trailLevel M' + 1, some (easyClausePos m i_star)⟩ :: M₁
          have hlv2 : trailLevel M₂ = trailLevel M' + 1 := by
            simp [M₂, M₁, trailLevel_cons_some, trailLevel_cons_none]
          have hlv2_ne : trailLevel M₂ ≠ 0 := by omega
          simp only [hlv2_ne, ↓reduceIte]
          rw [vsidsBump_db, han]
          exact card_learnedEasySels_append_unit hi_not_learned
  have hmain := hfuel (pitfallNumVars m + 1) [] (trailInv_nil R.db) (by simp) (by omega)
  rcases hmain with hL | ⟨i_star, U, hi_not, hi_mem, hR⟩
  · left
    intro π
    rw [runWindow_eq]
    exact hL π
  · right
    refine ⟨i_star, U, hi_not, hi_mem, fun π hmin => ?_⟩
    rw [runWindow_eq]
    exact hR π hmin

/-! ### Shifted pre-reset trace and depth-`≤ k` conflict counter -/

/-- Shifted solver trace starting from a pre-reset state `R₀`: at step `t`, applies
`applyPartialReset k R (πs t)` and executes one CDCL conflict window. -/
noncomputable def preResetTrace {N : ℕ} (k : ℕ) (R₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) : ℕ → Option (SolverState N)
  | 0 => some R₀
  | t + 1 =>
    match preResetTrace k R₀ πs t with
    | none => none
    | some R =>
      match runWindow (applyPartialReset k R (πs t)) with
      | .unsat _ _ => none
      | .sat _ => none
      | .conflict R' _ _ => some R'

/-- Base equation for `preResetTrace`. -/
@[simp]
theorem preResetTrace_zero {N : ℕ} (k : ℕ) (R₀ : SolverState N) (πs : ℕ → Equiv.Perm (Fin N)) :
    preResetTrace k R₀ πs 0 = some R₀ := by
  rfl

/-- Step equation for `preResetTrace`. -/
theorem preResetTrace_succ {N : ℕ} (k : ℕ) (R₀ : SolverState N) (πs : ℕ → Equiv.Perm (Fin N))
    (t : ℕ) :
    preResetTrace k R₀ πs (t + 1) =
      match preResetTrace k R₀ πs t with
      | none => none
      | some R =>
        match runWindow (applyPartialReset k R (πs t)) with
        | .unsat _ _ => none
        | .sat _ => none
        | .conflict R' _ _ => some R' := by
  rfl

/-- Exact bridge between `solverTrace (.partialReset k)` and `preResetTrace k`: after the initial
conflict `runWindow S₀ = .conflict R₀ _ _`, window `t + 1` of `solverTrace` is the `k`-partial
reset of `preResetTrace k R₀ πs t` under `πs t`. -/
theorem solverTrace_eq_preResetTrace_map {N : ℕ} {k : ℕ} {S₀ R₀ : SolverState N}
    {learnt : Clause (Fin N)} {depth : ℕ}
    (hwin0 : runWindow S₀ = .conflict R₀ learnt depth)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    solverTrace (.partialReset k) S₀ πs (t + 1) =
      (preResetTrace k R₀ πs t).map (fun R => applyPartialReset k R (πs t)) := by
  induction t with
  | zero =>
    rw [solverTrace_succ, solverTrace_zero]
    dsimp only
    rw [hwin0, preResetTrace_zero]
    dsimp only [Option.map]
    rw [applyPolicy_partialReset]
  | succ t ih =>
    rw [solverTrace_succ, ih, preResetTrace_succ]
    cases preResetTrace k R₀ πs t with
    | none => rfl
    | some R =>
      dsimp only [Option.map]
      cases runWindow (applyPartialReset k R (πs t)) with
      | unsat _ _ => rfl
      | sat _ => rfl
      | conflict R' _ _ =>
        dsimp only [Option.map]
        rw [applyPolicy_partialReset]

/-- Cumulative number of conflicts at decision depth `≤ k` along the first `t` steps of
`preResetTrace`. -/
noncomputable def preDepthLeCount {N : ℕ} (k : ℕ) (R₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    preDepthLeCount k R₀ πs t +
      match preResetTrace k R₀ πs t with
      | none => 0
      | some R =>
        match runWindow (applyPartialReset k R (πs t)) with
        | .conflict _ _ depth => if depth ≤ k then 1 else 0
        | _ => 0

/-- Base equation for `preDepthLeCount`. -/
@[simp]
theorem preDepthLeCount_zero {N : ℕ} (k : ℕ) (R₀ : SolverState N) (πs : ℕ → Equiv.Perm (Fin N)) :
    preDepthLeCount k R₀ πs 0 = 0 := by
  rfl

/-- Step equation for `preDepthLeCount`. -/
theorem preDepthLeCount_succ {N : ℕ} (k : ℕ) (R₀ : SolverState N) (πs : ℕ → Equiv.Perm (Fin N))
    (t : ℕ) :
    preDepthLeCount k R₀ πs (t + 1) =
      preDepthLeCount k R₀ πs t +
        match preResetTrace k R₀ πs t with
        | none => 0
        | some R =>
          match runWindow (applyPartialReset k R (πs t)) with
          | .conflict _ _ depth => if depth ≤ k then 1 else 0
          | _ => 0 := by
  rfl

/-- `preDepthLeCount` never exceeds the number of elapsed steps `t`. -/
theorem preDepthLeCount_le_step {N : ℕ} (k : ℕ) (R₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    preDepthLeCount k R₀ πs t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [preDepthLeCount_succ]
    cases preResetTrace k R₀ πs t with
    | none => dsimp only; omega
    | some R =>
      dsimp only
      cases runWindow (applyPartialReset k R (πs t)) with
      | unsat _ _ => dsimp only; omega
      | sat _ => dsimp only; omega
      | conflict _ _ depth =>
        dsimp only
        split_ifs <;> omega

/-- `preResetTrace` preserves `HasPitfallPrefix m`. -/
theorem preResetTrace_hasPitfallPrefix {m : ℕ} {k : ℕ} {R₀ : SolverState (pitfallNumVars m)}
    (h0 : HasPitfallPrefix m R₀) (πs : ℕ → Equiv.Perm (Fin (pitfallNumVars m))) (t : ℕ)
    {R : SolverState (pitfallNumVars m)} (h : preResetTrace k R₀ πs t = some R) :
    HasPitfallPrefix m R := by
  induction t generalizing R with
  | zero =>
    rw [preResetTrace_zero] at h
    injection h with heq
    exact heq ▸ h0
  | succ t ih =>
    rw [preResetTrace_succ] at h
    cases ht : preResetTrace k R₀ πs t with
    | none => rw [ht] at h; simp at h
    | some Rprev =>
      rw [ht] at h
      dsimp only at h
      have hprev := ih ht
      have hsp := (hprev.applyPartialReset k (πs t)).runWindow_spec
      cases hwin : runWindow (applyPartialReset k Rprev (πs t)) with
      | unsat _ _ => rw [hwin] at h; simp at h
      | sat _ => rw [hwin] at h; simp at h
      | conflict R' _ _ =>
        rw [hwin] at h hsp
        simp only [Option.some.injEq] at h
        exact h ▸ hsp.1

/-- `preDepthLeCount` agrees with the shifted `depthLeConflictCount`, and hence is bounded by
`(2 * N + 1) ^ k` across all executions. -/
theorem preDepthLeCount_le {N : ℕ} {k : ℕ} {S₀ R₀ : SolverState N}
    {learnt : Clause (Fin N)} {depth : ℕ}
    (hwin0 : runWindow S₀ = .conflict R₀ learnt depth)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    preDepthLeCount k R₀ πs t ≤ (2 * N + 1) ^ k := by
  have hle :
      preDepthLeCount k R₀ πs t ≤ depthLeConflictCount k (.partialReset k) S₀ πs (t + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [preDepthLeCount_succ, depthLeConflictCount_succ,
        solverTrace_eq_preResetTrace_map hwin0 πs t]
      cases preResetTrace k R₀ πs t with
      | none => dsimp only [Option.map]; omega
      | some R =>
        dsimp only [Option.map]
        cases runWindow (applyPartialReset k R (πs t)) with
        | unsat _ _ => dsimp only; omega
        | sat _ => dsimp only; omega
        | conflict _ _ d => dsimp only; split_ifs <;> omega
  exact le_trans hle (depthLeConflictCount_le k (.partialReset k) S₀ πs (t + 1))

/-- `preResetTrace k R₀ πs t` depends only on the first `t` permutations `πs 0, ..., πs (t - 1)`. -/
theorem preResetTrace_congr {N : ℕ} {k : ℕ} {R₀ : SolverState N}
    {πs₁ πs₂ : ℕ → Equiv.Perm (Fin N)} {t : ℕ}
    (h : ∀ j < t, πs₁ j = πs₂ j) :
    preResetTrace k R₀ πs₁ t = preResetTrace k R₀ πs₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [preResetTrace_succ, preResetTrace_succ,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h t (Nat.lt_succ_self t)]

/-- `preDepthLeCount k R₀ πs t` depends only on `πs 0, ..., πs (t - 1)`. -/
theorem preDepthLeCount_congr {N : ℕ} {k : ℕ} {R₀ : SolverState N}
    {πs₁ πs₂ : ℕ → Equiv.Perm (Fin N)} {t : ℕ}
    (h : ∀ j < t, πs₁ j = πs₂ j) :
    preDepthLeCount k R₀ πs₁ t = preDepthLeCount k R₀ πs₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [preDepthLeCount_succ, preDepthLeCount_succ,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      preResetTrace_congr (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h t (Nat.lt_succ_self t)]

end

end Papers.arxiv_2404_03753
