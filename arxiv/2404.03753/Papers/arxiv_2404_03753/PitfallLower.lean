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

public import Papers.arxiv_2404_03753.PitfallFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase-2 Absorbing Trap Invariant for Pitfall Formulas

Formalizes the Phase-2 absorbing trap invariant `TrappedInv` for CDCL with VSIDS under traditional
restarts (`ResetPolicy.restart`) and `k`-partial resets with `hardCount m + 2 * m ≤ k`
(`ResetPolicy.partialReset k`): once all hard variables have strictly larger activity than two
untouched easy blocks, every subsequent conflict occurs exclusively within the hard core, keeping
the solver trapped inside `easySubformula m i₀` and enforcing the exponential resolution lower bound
`2 ^ (m / 24)`.

## Main definitions

* `Papers.arxiv_2404_03753.easySubformula`: `pitfallFormula m` with a single easy clause
  `easyClausePos m i₀` removed.
* `Papers.arxiv_2404_03753.TrappedInv`: absorbing trap invariant keeping all hard variables
  strictly above two untouched easy blocks.

## Main results

* `Papers.arxiv_2404_03753.trappedInv_window_step`: `TrappedInv` is preserved across conflict
  windows and under both traditional restarts and `k`-partial resets (`hardCount m + 2 * m ≤ k`).
* `Papers.arxiv_2404_03753.trappedInv_unsat_lower_bound`: any `.unsat c` termination from a
  `TrappedInv` state forces `2 ^ (m / 24) ≤ (pitfallFormula m).length + (c + 1) * pitfallNumVars m`.
-/

public section

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

/-! ### Phase 2: The absorbing trap invariant `TrappedInv` -/

/-- `pitfallFormula m` with the single easy clause `easyClausePos m i₀` filtered out. -/
def easySubformula (m : ℕ) (i₀ : Fin m) : CNF (Fin (pitfallNumVars m)) :=
  (pitfallFormula m).filter fun c => decide (c ≠ easyClausePos m i₀)

/-- Every clause of `easySubformula m i₀` belongs to `pitfallFormula m`. -/
theorem easySubformula_subset (m : ℕ) (i₀ : Fin m) :
    ∀ c ∈ easySubformula m i₀, c ∈ pitfallFormula m := fun _ hc =>
  (List.mem_filter.mp hc).1

/-- `easyClausePos m i₀` does not belong to `easySubformula m i₀`. -/
theorem easyClausePos_notMem_easySubformula (m : ℕ) (i₀ : Fin m) :
    easyClausePos m i₀ ∉ easySubformula m i₀ := by
  intro h
  have := (List.mem_filter.mp h).2
  simp at this

/-- Every clause of `pitfallFormula m` distinct from `easyClausePos m i₀` lies in
`easySubformula m i₀`. -/
theorem mem_easySubformula_of_ne {m : ℕ} {i₀ : Fin m} {c : Clause (Fin (pitfallNumVars m))}
    (hc : c ∈ pitfallFormula m) (hne : c ≠ easyClausePos m i₀) :
    c ∈ easySubformula m i₀ :=
  List.mem_filter.mpr ⟨hc, by simp [hne]⟩

/-- Every clause of `easySubformula m i₀` has at most `(pitfallFormula m).length` clauses. -/
theorem easySubformula_length_le (m : ℕ) (i₀ : Fin m) :
    (easySubformula m i₀).length ≤ (pitfallFormula m).length :=
  List.length_filter_le _ _

/-- Absorbing trap invariant: all hard variables belong to a closed set `G` avoiding two easy
blocks `i₀ ≠ i₁`, every variable of `G` has strictly higher VSIDS activity than every variable
outside `G`, all learned clauses are supported in `G`, and `ls` is a resolution proof from
`easySubformula m i₀` containing every `G`-supported clause of `S.db`. -/
structure TrappedInv (m : ℕ) (pol : ResetPolicy) (G : Finset (Fin (pitfallNumVars m)))
    (i₀ i₁ : Fin m) (S : SolverState (pitfallNumVars m))
    (ls : List (Clause (Fin (pitfallNumVars m)))) : Prop where
  /-- Two distinct untouched easy blocks. -/
  hi_ne : i₀ ≠ i₁
  /-- All hard variables lie in `G`. -/
  hhard : hardVars m ⊆ G
  /-- Easy blocks are either wholly inside or wholly outside `G`. -/
  heasy_closed : ∀ i : Fin m, easySelVar m i ∈ G ↔ easyAuxVar m i ∈ G
  /-- Untouched block `i₀` lies outside `G`. -/
  hi0_out : easySelVar m i₀ ∉ G
  /-- Untouched block `i₁` lies outside `G`. -/
  hi1_out : easySelVar m i₁ ∉ G
  /-- Reset policy preserves all `G.card` top variables. -/
  hpol : pol = .restart ∨ ∃ k, pol = .partialReset k ∧ G.card ≤ k
  /-- Every variable in `G` has strictly greater activity than every variable outside `G`. -/
  hact : ∀ u ∈ G, ∀ w ∉ G, S.act w < S.act u
  /-- VSIDS bump increment is positive. -/
  hbump : 0 < S.bumpInc
  /-- VSIDS decay factor is positive. -/
  hdecay : 0 < S.decay
  /-- Database extends `pitfallFormula m` solely by `G`-supported learned clauses. -/
  hdb_sub : ∃ learnt, S.db = pitfallFormula m ++ learnt ∧ ∀ c ∈ learnt, ∀ l ∈ c, l.1 ∈ G
  /-- `ls` is a valid resolution proof from `easySubformula m i₀`. -/
  hproof : (easySubformula m i₀).IsProof ls
  /-- Every `G`-supported clause in `S.db` appears in `ls`. -/
  hdb_ls : ∀ c ∈ S.db, (∀ l ∈ c, l.1 ∈ G) → c ∈ ls

private theorem easySelVar_ne_pitfallVar (m : ℕ) (i : Fin m) (j : Fin (hardCount m)) :
    easySelVar m i ≠ pitfallVar m j := by
  intro h
  have := congrArg Fin.val h
  have h1 := easySelVar_val_bounds m i
  have h2 := pitfallVar_val_bounds m j
  omega

private theorem easyAuxVar_ne_pitfallVar (m : ℕ) (i : Fin m) (j : Fin (hardCount m)) :
    easyAuxVar m i ≠ pitfallVar m j := by
  intro h
  have := congrArg Fin.val h
  have h1 := easyAuxVar_val_bounds m i
  have h2 := pitfallVar_val_bounds m j
  omega

private theorem hardIdxVar_ne_pitfallVar (m : ℕ) (i j : Fin (hardCount m)) :
    hardIdxVar m i ≠ pitfallVar m j := by
  intro h
  have := congrArg Fin.val h
  have h1 := hardIdxVar_val_lt m i
  have h2 := pitfallVar_val_bounds m j
  omega

/-- A trail is safe for `G` if every literal on it either lies in `G` or is a positive pitfall
literal `(pitfallVar m j, true)`. -/
private def SafeTrail (m : ℕ) (G : Finset (Fin (pitfallNumVars m)))
    (M : List (TrailEntry (pitfallNumVars m))) : Prop :=
  ∀ l ∈ trailLits M, l.1 ∈ G ∨ ∃ j : Fin (hardCount m), l = (pitfallVar m j, true)

private theorem safeTrail_falsified_supp {m : ℕ} {pol : ResetPolicy}
    {G : Finset (Fin (pitfallNumVars m))} {i₀ i₁ : Fin m}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (htrap : TrappedInv m pol G i₀ i₁ S ls) {M : List (TrailEntry (pitfallNumVars m))}
    (hsafe : SafeTrail m G M) {c : Clause (Fin (pitfallNumVars m))}
    (hc : c ∈ S.db) (hfals : trailFalsifies M c) :
    ∀ l ∈ c, l.1 ∈ G := by
  rcases htrap.hdb_sub with ⟨learnt, hdb_eq, hlearnt_supp⟩
  rw [hdb_eq] at hc
  rcases List.mem_append.mp hc with hpf | hl
  · rcases mem_pitfallFormula_iff.mp hpf with hpu | hpb | hh | he
    · rcases mem_pitfallUnitClauses.mp hpu with ⟨j, i, rfl⟩
      have hpneg : (pitfallVar m j, false) ∈ trailLits M :=
        (trailFalsifies_iff.mp hfals) (pitfallVar m j, true)
          (mem_pitfallUnitClause.mpr (Or.inl rfl))
      have hpG : pitfallVar m j ∈ G := by
        rcases hsafe _ hpneg with hG | ⟨j', heq⟩
        · exact hG
        · simp at heq
      intro l hl
      rcases mem_pitfallUnitClause.mp hl with rfl | rfl
      · exact hpG
      · exact htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))
    · rcases mem_pitfallBigClauses.mp hpb with ⟨j, rfl⟩
      have hpneg : (pitfallVar m j, false) ∈ trailLits M :=
        (trailFalsifies_iff.mp hfals) (pitfallVar m j, true) (mem_pitfallBigClause.mpr (Or.inl rfl))
      have hpG : pitfallVar m j ∈ G := by
        rcases hsafe _ hpneg with hG | ⟨j', heq⟩
        · exact hG
        · simp at heq
      intro l hl
      rcases mem_pitfallBigClause.mp hl with rfl | ⟨i, rfl⟩
      · exact hpG
      · exact htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))
    · exact fun l hl => htrap.hhard (hardClauses_vars_mem_hardVars hh hl)
    · rcases mem_easyClauses.mp he with rfl | ⟨i, rfl | rfl⟩
      · have hmem : (easySelVar m i₀, false) ∈ easyTopClause m :=
          mem_easyTopClause.mpr ⟨i₀, rfl⟩
        have hpos : (easySelVar m i₀, true) ∈ trailLits M := (trailFalsifies_iff.mp hfals) _ hmem
        rcases hsafe _ hpos with hG | ⟨j, heq⟩
        · exact absurd hG htrap.hi0_out
        · exact absurd (congrArg Prod.fst heq) (easySelVar_ne_pitfallVar m i₀ j)
      · have hsneg : (easySelVar m i, false) ∈ trailLits M :=
          (trailFalsifies_iff.mp hfals) (easySelVar m i, true) (mem_easyClausePos.mpr (Or.inl rfl))
        have hsG : easySelVar m i ∈ G := by
          rcases hsafe _ hsneg with hG | ⟨j, heq⟩
          · exact hG
          · simp at heq
        intro l hl
        rcases mem_easyClausePos.mp hl with rfl | rfl
        · exact hsG
        · exact (htrap.heasy_closed i).mp hsG
      · have hsneg : (easySelVar m i, false) ∈ trailLits M :=
          (trailFalsifies_iff.mp hfals) (easySelVar m i, true) (mem_easyClauseNeg.mpr (Or.inl rfl))
        have hsG : easySelVar m i ∈ G := by
          rcases hsafe _ hsneg with hG | ⟨j, heq⟩
          · exact hG
          · simp at heq
        intro l hl
        rcases mem_easyClauseNeg.mp hl with rfl | rfl
        · exact hsG
        · exact (htrap.heasy_closed i).mp hsG
  · exact hlearnt_supp c hl

private theorem safeTrail_unit_step {m : ℕ} {pol : ResetPolicy}
    {G : Finset (Fin (pitfallNumVars m))} {i₀ i₁ : Fin m}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (htrap : TrappedInv m pol G i₀ i₁ S ls) {M : List (TrailEntry (pitfallNumVars m))}
    (hsafe : SafeTrail m G M) {c : Clause (Fin (pitfallNumVars m))}
    {l : Literal (Fin (pitfallNumVars m))}
    (hc : c ∈ S.db) (hunit : findUnitLit M c = some l) :
    (l.1 ∈ G ∨ ∃ j : Fin (hardCount m), l = (pitfallVar m j, true)) ∧
      (l.1 ∈ G → ∀ x ∈ c, x.1 ∈ G) := by
  obtain ⟨hlc, _, hfalse, _⟩ := findUnitLit_spec hunit
  rcases htrap.hdb_sub with ⟨learnt, hdb_eq, hlearnt_supp⟩
  rw [hdb_eq] at hc
  rcases List.mem_append.mp hc with hpf | hlm
  · rcases mem_pitfallFormula_iff.mp hpf with hpu | hpb | hh | he
    · rcases mem_pitfallUnitClauses.mp hpu with ⟨j, i, rfl⟩
      rcases mem_pitfallUnitClause.mp hlc with rfl | rfl
      · refine ⟨Or.inr ⟨j, rfl⟩, fun hpG x hx => ?_⟩
        rcases mem_pitfallUnitClause.mp hx with rfl | rfl
        · exact hpG
        · exact htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))
      · have hne : (pitfallVar m j, true) ≠ (hardIdxVar m i, false) := by simp
        have hpneg : (pitfallVar m j, false) ∈ trailLits M :=
          hfalse (pitfallVar m j, true) (mem_pitfallUnitClause.mpr (Or.inl rfl)) hne
        have hpG : pitfallVar m j ∈ G := by
          rcases hsafe _ hpneg with hG | ⟨j', heq⟩
          · exact hG
          · simp at heq
        refine ⟨Or.inl (htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))),
          fun _ x hx => ?_⟩
        rcases mem_pitfallUnitClause.mp hx with rfl | rfl
        · exact hpG
        · exact htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))
    · rcases mem_pitfallBigClauses.mp hpb with ⟨j, rfl⟩
      rcases mem_pitfallBigClause.mp hlc with rfl | ⟨i, rfl⟩
      · refine ⟨Or.inr ⟨j, rfl⟩, fun hpG x hx => ?_⟩
        rcases mem_pitfallBigClause.mp hx with rfl | ⟨i, rfl⟩
        · exact hpG
        · exact htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))
      · have hne : (pitfallVar m j, true) ≠ (hardIdxVar m i, true) := fun h =>
          hardIdxVar_ne_pitfallVar m i j (congrArg Prod.fst h).symm
        have hpneg : (pitfallVar m j, false) ∈ trailLits M :=
          hfalse (pitfallVar m j, true) (mem_pitfallBigClause.mpr (Or.inl rfl)) hne
        have hpG : pitfallVar m j ∈ G := by
          rcases hsafe _ hpneg with hG | ⟨j', heq⟩
          · exact hG
          · simp at heq
        refine ⟨Or.inl (htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i))),
          fun _ x hx => ?_⟩
        rcases mem_pitfallBigClause.mp hx with rfl | ⟨i', rfl⟩
        · exact hpG
        · exact htrap.hhard (mem_hardVars_iff.mpr (hardIdxVar_val_lt m i'))
    · exact ⟨Or.inl (htrap.hhard (hardClauses_vars_mem_hardVars hh hlc)),
        fun _ x hx => htrap.hhard (hardClauses_vars_mem_hardVars hh hx)⟩
    · rcases mem_easyClauses.mp he with rfl | ⟨i, rfl | rfl⟩
      · exfalso
        have hm0 : (easySelVar m i₀, false) ∈ easyTopClause m := mem_easyTopClause.mpr ⟨i₀, rfl⟩
        have hm1 : (easySelVar m i₁, false) ∈ easyTopClause m := mem_easyTopClause.mpr ⟨i₁, rfl⟩
        have hne01 : (easySelVar m i₀, false) ≠ (easySelVar m i₁, false) := fun h =>
          htrap.hi_ne (easySelVar_injective m (congrArg Prod.fst h))
        by_cases h0 : (easySelVar m i₀, false) = l
        · have h1ne : (easySelVar m i₁, false) ≠ l := h0 ▸ hne01.symm
          have hpos : (easySelVar m i₁, true) ∈ trailLits M := hfalse _ hm1 h1ne
          rcases hsafe _ hpos with hG | ⟨j, heq⟩
          · exact htrap.hi1_out hG
          · exact easySelVar_ne_pitfallVar m i₁ j (congrArg Prod.fst heq)
        · have hpos : (easySelVar m i₀, true) ∈ trailLits M := hfalse _ hm0 h0
          rcases hsafe _ hpos with hG | ⟨j, heq⟩
          · exact htrap.hi0_out hG
          · exact easySelVar_ne_pitfallVar m i₀ j (congrArg Prod.fst heq)
      · have hne_sa : easySelVar m i ≠ easyAuxVar m i := by
          intro h
          have := congrArg Fin.val h
          have h1 := easySelVar_val_bounds m i
          have h2 := easyAuxVar_val_bounds m i
          omega
        rcases mem_easyClausePos.mp hlc with rfl | rfl
        · have hneg : (easyAuxVar m i, false) ∈ trailLits M :=
            hfalse (easyAuxVar m i, true) (mem_easyClausePos.mpr (Or.inr rfl))
              (fun h => hne_sa (congrArg Prod.fst h).symm)
          have haG : easyAuxVar m i ∈ G := by
            rcases hsafe _ hneg with hG | ⟨j, heq⟩
            · exact hG
            · simp at heq
          have hsG : easySelVar m i ∈ G := (htrap.heasy_closed i).mpr haG
          refine ⟨Or.inl hsG, fun _ x hx => ?_⟩
          rcases mem_easyClausePos.mp hx with rfl | rfl <;> assumption
        · have hneg : (easySelVar m i, false) ∈ trailLits M :=
            hfalse (easySelVar m i, true) (mem_easyClausePos.mpr (Or.inl rfl))
              (fun h => hne_sa (congrArg Prod.fst h))
          have hsG : easySelVar m i ∈ G := by
            rcases hsafe _ hneg with hG | ⟨j, heq⟩
            · exact hG
            · simp at heq
          have haG : easyAuxVar m i ∈ G := (htrap.heasy_closed i).mp hsG
          refine ⟨Or.inl haG, fun _ x hx => ?_⟩
          rcases mem_easyClausePos.mp hx with rfl | rfl <;> assumption
      · have hne_sa : easySelVar m i ≠ easyAuxVar m i := by
          intro h
          have := congrArg Fin.val h
          have h1 := easySelVar_val_bounds m i
          have h2 := easyAuxVar_val_bounds m i
          omega
        rcases mem_easyClauseNeg.mp hlc with rfl | rfl
        · have hpos : (easyAuxVar m i, true) ∈ trailLits M :=
            hfalse (easyAuxVar m i, false) (mem_easyClauseNeg.mpr (Or.inr rfl)) (by simp)
          have haG : easyAuxVar m i ∈ G := by
            rcases hsafe _ hpos with hG | ⟨j, heq⟩
            · exact hG
            · exact absurd (congrArg Prod.fst heq) (easyAuxVar_ne_pitfallVar m i j)
          have hsG : easySelVar m i ∈ G := (htrap.heasy_closed i).mpr haG
          refine ⟨Or.inl hsG, fun _ x hx => ?_⟩
          rcases mem_easyClauseNeg.mp hx with rfl | rfl <;> assumption
        · have hneg : (easySelVar m i, false) ∈ trailLits M :=
            hfalse (easySelVar m i, true) (mem_easyClauseNeg.mpr (Or.inl rfl)) (by simp)
          have hsG : easySelVar m i ∈ G := by
            rcases hsafe _ hneg with hG | ⟨j, heq⟩
            · exact hG
            · simp at heq
          have haG : easyAuxVar m i ∈ G := (htrap.heasy_closed i).mp hsG
          refine ⟨Or.inl haG, fun _ x hx => ?_⟩
          rcases mem_easyClauseNeg.mp hx with rfl | rfl <;> assumption
  · exact ⟨Or.inl (hlearnt_supp c hlm l hlc), fun _ x hx => hlearnt_supp c hlm x hx⟩

/-- Reason-support invariant on a trail `M`: every propagated entry whose variable lies in `G` has
all literals of its reason clause supported in `G`. -/
private def SafeReasons (m : ℕ) (G : Finset (Fin (pitfallNumVars m)))
    (M : List (TrailEntry (pitfallNumVars m))) : Prop :=
  ∀ M₁ e M₂, M = M₁ ++ e :: M₂ → ∀ r, e.reason = some r → e.lit.1 ∈ G → ∀ l ∈ r, l.1 ∈ G

private theorem unitPropagateFuel_safe {m : ℕ} {pol : ResetPolicy}
    {G : Finset (Fin (pitfallNumVars m))} {i₀ i₁ : Fin m}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (htrap : TrappedInv m pol G i₀ i₁ S ls) {fuel : ℕ}
    {M : List (TrailEntry (pitfallNumVars m))}
    (hinv : TrailInv S.db M) (hsafe : SafeTrail m G M) (hreas : SafeReasons m G M)
    (hfuel : pitfallNumVars m - M.length < fuel) :
    match unitPropagateFuel fuel S.db M with
    | .conflict M' c =>
      TrailInv S.db M' ∧ c ∈ S.db ∧ trailFalsifies M' c ∧
        SafeTrail m G M' ∧ SafeReasons m G M' ∧ ∀ l ∈ c, l.1 ∈ G
    | .quiescent M' =>
      TrailInv S.db M' ∧ unitStep S.db M' = .done ∧
        SafeTrail m G M' ∧ SafeReasons m G M' := by
  induction fuel generalizing M with
  | zero => omega
  | succ fuel ih =>
    rw [unitPropagateFuel_succ]
    have hspec := unitStep_spec S.db M
    cases hstep : unitStep S.db M with
    | conflict c =>
      rw [hstep] at hspec
      dsimp only
      exact ⟨hinv, hspec.1, hspec.2, hsafe, hreas,
        safeTrail_falsified_supp htrap hsafe hspec.1 hspec.2⟩
    | done =>
      dsimp only
      exact ⟨hinv, hstep, hsafe, hreas⟩
    | prop l r =>
      rw [hstep] at hspec
      dsimp only
      obtain ⟨hlr, hv, hfalse, _⟩ := findUnitLit_spec hspec.2
      obtain ⟨hl_safe, hr_supp⟩ := safeTrail_unit_step htrap hsafe hspec.1 hspec.2
      have hinv' := hinv.push_prop hspec.1 hlr hv hfalse (trailLevel M)
      have hsafe' : SafeTrail m G (⟨l, trailLevel M, some r⟩ :: M) := by
        intro x hx
        rw [trailLits_cons] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl_safe
        · exact hsafe x hx'
      have hreas' : SafeReasons m G (⟨l, trailLevel M, some r⟩ :: M) := by
        intro M₁ e M₂ heq r' hr' heG
        cases M₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          simp only [Option.some.injEq] at hr'
          subst hr'
          exact hr_supp heG
        | cons a M₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hreas M₁' e M₂ heq.2 r' hr' heG
      have hlen' : (⟨l, trailLevel M, some r⟩ :: M).length ≤ pitfallNumVars m :=
        length_le_of_nodup_trailVars hinv'.nodup
      exact ih hinv' hsafe' hreas' (by simp only [List.length_cons] at hlen' ⊢; omega)

private theorem pickBranchVar_mem_G {m : ℕ} {pol : ResetPolicy}
    {G : Finset (Fin (pitfallNumVars m))} {i₀ i₁ : Fin m}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (htrap : TrappedInv m pol G i₀ i₁ S ls) {M : List (TrailEntry (pitfallNumVars m))}
    (hinv : TrailInv S.db M) (hdone : unitStep S.db M = .done)
    {v : Fin (pitfallNumVars m)} (hpick : pickBranchVar S.act S.tie M = some v) :
    v ∈ G := by
  by_contra hvG
  obtain ⟨hv_un, hv_min⟩ := pickBranchVar_some_spec hpick
  have hG_assigned : ∀ u ∈ G, u ∈ trailVars M := by
    intro u hu
    by_contra hu_un
    have h1 : (varOrder S.act S.tie).idxOf u < G.card :=
      idxOf_lt_card_of_act_gt htrap.hact u hu
    have h2 : (varOrder S.act S.tie).idxOf v ≤ (varOrder S.act S.tie).idxOf u :=
      hv_min u hu_un
    have h3 : G.card ≤ (varOrder S.act S.tie).idxOf v := by
      by_contra hlt
      push Not at hlt
      have hsub : (G.image fun x => (varOrder S.act S.tie).idxOf x) ⊆ Finset.range G.card := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
        exact Finset.mem_range.mpr (idxOf_lt_card_of_act_gt htrap.hact x hx)
      have hinj : Set.InjOn (fun x => (varOrder S.act S.tie).idxOf x) (G : Set _) := by
        intro a _ b _ hab
        have ha : (varOrder S.act S.tie).idxOf a < (varOrder S.act S.tie).length :=
          List.idxOf_lt_length_of_mem (mem_varOrder _ _ a)
        have hb : (varOrder S.act S.tie).idxOf b < (varOrder S.act S.tie).length :=
          List.idxOf_lt_length_of_mem (mem_varOrder _ _ b)
        have hgeta := List.getElem_idxOf ha
        have hgetb := List.getElem_idxOf hb
        rw [← hgeta, ← hgetb]
        congr 1
      have hcard_eq : (G.image fun x => (varOrder S.act S.tie).idxOf x).card =
          (Finset.range G.card).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
      have hv_in : (varOrder S.act S.tie).idxOf v ∈
          G.image (fun x => (varOrder S.act S.tie).idxOf x) := by
        rw [hEq]
        exact Finset.mem_range.mpr hlt
      rcases Finset.mem_image.mp hv_in with ⟨x, hxG, hxv⟩
      have hxv_eq : x = v := by
        have hxlt : (varOrder S.act S.tie).idxOf x < (varOrder S.act S.tie).length :=
          List.idxOf_lt_length_of_mem (mem_varOrder _ _ x)
        have hvlt : (varOrder S.act S.tie).idxOf v < (varOrder S.act S.tie).length :=
          List.idxOf_lt_length_of_mem (mem_varOrder _ _ v)
        rw [← List.getElem_idxOf hxlt, ← List.getElem_idxOf hvlt]
        congr 1
      exact hvG (hxv_eq ▸ hxG)
    omega
  have hstep := unitStep_spec S.db M
  rw [hdone] at hstep
  apply hardClauses_not_satisfiable m
  refine ⟨trailAssignment M, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  have hc_db : c ∈ S.db := by
    rcases htrap.hdb_sub with ⟨learnt, hdb_eq, _⟩
    rw [hdb_eq]
    exact List.mem_append_left _ (mem_pitfallFormula_iff.mpr (Or.inr (Or.inr (Or.inl hc))))
  have hnf := (hstep c hc_db).1
  exact eval_clause_trailAssignment_of_assigned hinv.nodup
    (fun l hlc => hG_assigned l.1 (htrap.hhard (hardClauses_vars_mem_hardVars hc hlc))) hnf

/-- Single-window preservation of `TrappedInv`: while trapped, `runWindow` never returns `.sat`;
if it returns `.unsat`, `2 ^ (m / 24) ≤ ls.length + pitfallNumVars m`; if it returns `.conflict`,
the post-policy state preserves `TrappedInv` with a resolution proof longer by at most
`pitfallNumVars m` lines. -/
theorem trappedInv_window_step {m : ℕ} {pol : ResetPolicy}
    {G : Finset (Fin (pitfallNumVars m))} {i₀ i₁ : Fin m}
    {S : SolverState (pitfallNumVars m)} {ls : List (Clause (Fin (pitfallNumVars m)))}
    (htrap : TrappedInv m pol G i₀ i₁ S ls) (π : Equiv.Perm (Fin (pitfallNumVars m))) :
    match runWindow S with
    | .sat _ => False
    | .unsat _ _ => 2 ^ (m / 24) ≤ ls.length + pitfallNumVars m
    | .conflict S' _ _ =>
      ∃ ls', ls'.length ≤ ls.length + pitfallNumVars m ∧
        TrappedInv m pol G i₀ i₁ (applyPolicy pol S' π) ls' := by
  have hfuel_step : ∀ (fuel : ℕ) (M : List (TrailEntry (pitfallNumVars m))),
      TrailInv S.db M → SafeTrail m G M → SafeReasons m G M →
      pitfallNumVars m - M.length < fuel →
      match runWindowFuel fuel S M with
      | .sat _ => False
      | .unsat _ _ => 2 ^ (m / 24) ≤ ls.length + pitfallNumVars m
      | .conflict S' _ _ =>
        ∃ ls', ls'.length ≤ ls.length + pitfallNumVars m ∧
          TrappedInv m pol G i₀ i₁ (applyPolicy pol S' π) ls' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h; omega
    | succ fuel ih =>
      intro M hinv hsafe hreas hfuel
      rw [runWindowFuel_succ]
      have hup := unitPropagateFuel_safe htrap hinv hsafe hreas
        (by omega : pitfallNumVars m - M.length < pitfallNumVars m + 1)
      rw [← unitPropagate_eq] at hup
      cases hres : unitPropagate S.db M with
      | conflict M' c =>
        rw [hres] at hup
        dsimp only
        rcases hup with ⟨hinv', hcdb, hfals, _, hreas', hc_supp⟩
        have ha := analyzeConflict_spec htrap.hproof hinv' hcdb hfals (S := (G : Set _))
          htrap.hdb_ls hc_supp (fun M₁ e M₂ heq r hr heG => hreas' M₁ e M₂ heq r hr heG)
        by_cases hlv : trailLevel M' = 0
        · simp only [hlv, ↓reduceIte]
          have hnil := analyzeConflict_eq_nil_of_level_zero hinv' hcdb hfals hlv
          have hMlen := length_le_of_nodup_trailVars hinv'.nodup
          have href : (easySubformula m i₀).RefutableInSize (ls.length + pitfallNumVars m) := by
            refine ⟨(analyzeConflict M' c).2.1 ++ ls, ha.2.1, ?_, ?_⟩
            · rw [← hnil]; exact ha.2.2.1
            · have := ha.2.2.2.1
              simp only [List.length_append]
              omega
          exact pitfallFormula_omit_easy_refutable_ge (easySubformula_subset m i₀)
            (easyClausePos_notMem_easySubformula m i₀) href
        · simp only [hlv, ↓reduceIte]
          set res := analyzeConflict M' c
          set S' := vsidsBump { S with db := S.db ++ [res.1] } res.2.2
          set ls' := res.2.1 ++ ls
          have hMlen := length_le_of_nodup_trailVars hinv'.nodup
          have hlen' : ls'.length ≤ ls.length + pitfallNumVars m := by
            have := ha.2.2.2.1
            simp only [ls', List.length_append]
            omega
          have hact' : ∀ u ∈ G, ∀ w ∉ G, S'.act w < S'.act u := by
            intro u hu w hw
            have hw_not_bumped : w ∉ res.2.2 := fun hmem => hw (ha.2.2.2.2.2.2 w hmem)
            have hact_uw := htrap.hact u hu w hw
            dsimp only [S']
            rw [vsidsBump_act, vsidsBump_act]
            simp only [hw_not_bumped, ↓reduceIte]
            split_ifs
            · linarith [htrap.hbump]
            · exact hact_uw
          have hact_pol : ∀ u ∈ G, ∀ w ∉ G,
              (applyPolicy pol S' π).act w < (applyPolicy pol S' π).act u := by
            rcases htrap.hpol with rfl | ⟨k, rfl, hGk⟩
            · rw [applyPolicy_restart]; exact hact'
            · intro u hu w hw
              rw [applyPolicy_partialReset, applyPartialReset_act_lt_iff]
              set ord := varOrder S'.act S'.tie
              set pord := partialResetOrder k S' π
              have hord_len : ord.length = pitfallNumVars m := length_varOrder S'.act S'.tie
              have hpord_len : pord.length = pitfallNumVars m := length_partialResetOrder k S' π
              have hu_lt : ord.idxOf u < G.card := idxOf_lt_card_of_act_gt hact' u hu
              have htake : pord.take k = ord.take k := by
                have := partialReset_preserves_topK k S' π
                rwa [varOrder_applyPartialReset] at this
              have hu_lt_k : ord.idxOf u < k := lt_of_lt_of_le hu_lt hGk
              have hu_lt_ord : ord.idxOf u < ord.length :=
                List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie u)
              have hu_idx_eq : pord.idxOf u = ord.idxOf u := by
                have hlt1 : ord.idxOf u < pord.length := by omega
                have hlt2 : ord.idxOf u < (pord.take k).length := by
                  rw [List.length_take]; omega
                have hget_eq : pord[ord.idxOf u]'hlt1 = u := by
                  have h1 : (pord.take k)[ord.idxOf u]'hlt2 = pord[ord.idxOf u]'hlt1 :=
                    List.getElem_take
                  rw [← h1]
                  have h2 : (pord.take k)[ord.idxOf u]'hlt2 =
                      (ord.take k)[ord.idxOf u]'(by rw [← htake]; exact hlt2) := by
                    simp [htake]
                  rw [h2, List.getElem_take]
                  exact List.getElem_idxOf hu_lt_ord
                have hndp := partialResetOrder_nodup k S' π
                have hjlt : pord.idxOf u < pord.length :=
                  List.idxOf_lt_length_of_mem (mem_partialResetOrder k S' π u)
                exact (List.Nodup.getElem_inj_iff hndp).mp
                  (by rw [List.getElem_idxOf hjlt, hget_eq])
              have hw_ge : G.card ≤ pord.idxOf w := by
                by_contra hlt
                push Not at hlt
                have hlt_k : pord.idxOf w < k := lt_of_lt_of_le hlt hGk
                have hw_lt_p : pord.idxOf w < pord.length :=
                  List.idxOf_lt_length_of_mem (mem_partialResetOrder k S' π w)
                have hlt_take : pord.idxOf w < (ord.take k).length := by
                  rw [← htake, List.length_take]; omega
                have hget_w : ord[pord.idxOf w]'(by omega) = w := by
                  have h1 : (ord.take k)[pord.idxOf w]'hlt_take = ord[pord.idxOf w]'(by omega) :=
                    List.getElem_take
                  rw [← h1]
                  have h2 : (ord.take k)[pord.idxOf w]'hlt_take =
                      (pord.take k)[pord.idxOf w]'(by rw [htake]; exact hlt_take) := by
                    simp [htake]
                  rw [h2, List.getElem_take, List.getElem_idxOf hw_lt_p]
                have hw_idx_s : ord.idxOf w < G.card := by
                  have hnd_s := varOrder_nodup S'.act S'.tie
                  have hw_lt_s := List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie w)
                  have heq_idx : ord.idxOf w = pord.idxOf w :=
                    (List.Nodup.getElem_inj_iff hnd_s).mp
                      (by rw [List.getElem_idxOf hw_lt_s, hget_w])
                  omega
                have hsub : (G.image fun x => (varOrder S'.act S'.tie).idxOf x) ⊆
                    Finset.range G.card := by
                  intro idx hidx
                  rcases Finset.mem_image.mp hidx with ⟨x, hx, rfl⟩
                  exact Finset.mem_range.mpr (idxOf_lt_card_of_act_gt hact' x hx)
                have hinj : Set.InjOn (fun x => (varOrder S'.act S'.tie).idxOf x) (G : Set _) := by
                  intro a _ b _ hab
                  have ha_lt := List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie a)
                  have hb_lt := List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie b)
                  rw [← List.getElem_idxOf ha_lt, ← List.getElem_idxOf hb_lt]
                  congr 1
                have hEq := Finset.eq_of_subset_of_card_le hsub
                  (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])
                have hw_in : (varOrder S'.act S'.tie).idxOf w ∈
                    G.image (fun x => (varOrder S'.act S'.tie).idxOf x) := by
                  rw [hEq]; exact Finset.mem_range.mpr hw_idx_s
                rcases Finset.mem_image.mp hw_in with ⟨x, hxG, hxw⟩
                have hxlt := List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie x)
                have hwlt := List.idxOf_lt_length_of_mem (mem_varOrder S'.act S'.tie w)
                have hxv : x = w := by
                  rw [← List.getElem_idxOf hxlt, ← List.getElem_idxOf hwlt]; congr 1
                exact hw (hxv ▸ hxG)
              omega
          refine ⟨ls', hlen', ?_⟩
          refine ⟨htrap.hi_ne, htrap.hhard, htrap.heasy_closed, htrap.hi0_out, htrap.hi1_out,
            htrap.hpol, hact_pol, ?_, ?_, ?_, ha.2.1, ?_⟩
          · rw [applyPolicy_bumpInc]; dsimp only [S']; rw [vsidsBump_bumpInc]
            exact div_pos htrap.hbump htrap.hdecay
          · rw [applyPolicy_decay]; dsimp only [S']; rw [vsidsBump_decay]; exact htrap.hdecay
          · rcases htrap.hdb_sub with ⟨learnt, hdb_eq, hlearnt_supp⟩
            refine ⟨learnt ++ [res.1], ?_, ?_⟩
            · rw [applyPolicy_db]; dsimp only [S']; rw [vsidsBump_db]
              rw [hdb_eq, List.append_assoc]
            · intro d hd
              rcases List.mem_append.mp hd with hd1 | hd2
              · exact hlearnt_supp d hd1
              · simp only [List.mem_singleton] at hd2
                subst hd2
                exact ha.2.2.2.2.2.1
          · intro d hd hdG
            rw [applyPolicy_db] at hd
            dsimp only [S'] at hd
            rw [vsidsBump_db] at hd
            rcases List.mem_append.mp hd with hd1 | hd2
            · exact List.mem_append_right _ (htrap.hdb_ls d hd1 hdG)
            · simp only [List.mem_singleton] at hd2
              subst hd2
              exact ha.2.2.1
      | quiescent M' =>
        rw [hres] at hup
        dsimp only
        rcases hup with ⟨hinv', hdone, hsafe', hreas'⟩
        cases hpick : pickBranchVar S.act S.tie M' with
        | none =>
          dsimp only
          have hstep := unitStep_spec S.db M'
          rw [hdone] at hstep
          have hsat_db := eval_trailAssignment_of_complete hinv'.nodup
            (pickBranchVar_none_spec hpick) (fun c hc => (hstep c hc).1)
          apply pitfallFormula_not_satisfiable m
          refine ⟨trailAssignment M', ?_⟩
          rw [CNF.eval_eq_true_iff] at hsat_db ⊢
          rcases htrap.hdb_sub with ⟨_, hdb_eq, _⟩
          exact fun c hc => hsat_db c (by rw [hdb_eq]; exact List.mem_append_left _ hc)
        | some v =>
          dsimp only
          have hvG := pickBranchVar_mem_G htrap hinv' hdone hpick
          obtain ⟨hv_un, _⟩ := pickBranchVar_some_spec hpick
          have hinv'' := hinv'.push_decision (l := (v, false)) hv_un (trailLevel M' + 1)
          have hsafe'' : SafeTrail m G (⟨(v, false), trailLevel M' + 1, none⟩ :: M') := by
            intro x hx
            rw [trailLits_cons] at hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inl hvG
            · exact hsafe' x hx'
          have hreas'' : SafeReasons m G (⟨(v, false), trailLevel M' + 1, none⟩ :: M') := by
            intro M₁ e M₂ heq r hr heG
            cases M₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, _⟩
              simp at hr
            | cons a M₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact hreas' M₁' e M₂ heq.2 r hr heG
          have hlen'' := length_le_of_nodup_trailVars hinv''.nodup
          have hMle : M.length ≤ M'.length := by
            have hsp := unitPropagate_spec hinv
            rw [hres] at hsp
            rcases hsp with ⟨_, _, pre, hpre, _⟩
            simp [hpre]
          exact ih _ hinv'' hsafe'' hreas'' (by simp only [List.length_cons] at hlen'' ⊢; omega)
  rw [runWindow_eq]
  exact hfuel_step (pitfallNumVars m + 1) [] (trailInv_nil S.db) (by simp [SafeTrail])
    (fun M₁ e _ h => by cases M₁ <;> simp at h) (by omega)

/-- Multi-window consequence of `TrappedInv`: starting from a trapped state `S` with proof `ls`,
if `runSolverAux` returns `.unsat k` at elapsed conflicts `elapsed`, then
`2 ^ (m / 24) ≤ ls.length + (k - elapsed + 1) * pitfallNumVars m`. -/
theorem trappedInv_unsat_lower_bound {m : ℕ} {pol : ResetPolicy}
    {G : Finset (Fin (pitfallNumVars m))} {i₀ i₁ : Fin m}
    {πs : ℕ → Equiv.Perm (Fin (pitfallNumVars m))}
    {rem elapsed k : ℕ} {S : SolverState (pitfallNumVars m)}
    {ls : List (Clause (Fin (pitfallNumVars m)))}
    (htrap : TrappedInv m pol G i₀ i₁ S ls)
    (hres : runSolverAux pol πs rem elapsed S = .unsat k) :
    elapsed ≤ k ∧ 2 ^ (m / 24) ≤ ls.length + (k - elapsed + 1) * pitfallNumVars m := by
  induction rem generalizing elapsed S ls with
  | zero => rw [runSolverAux_zero] at hres; simp at hres
  | succ rem ih =>
    rw [runSolverAux_succ] at hres
    have hstep := trappedInv_window_step htrap (πs elapsed)
    cases hwin : runWindow S with
    | sat _ =>
      rw [hwin] at hstep
      exact False.elim hstep
    | unsat _ _ =>
      rw [hwin] at hstep
      simp only [hwin, SolverResult.unsat.injEq] at hres
      subst hres
      refine ⟨le_rfl, ?_⟩
      simpa using hstep
    | conflict S' _ _ =>
      rw [hwin] at hstep
      simp only [hwin] at hres
      rcases hstep with ⟨ls', hlen', htrap'⟩
      obtain ⟨hek, hbound⟩ := ih htrap' hres
      refine ⟨by omega, ?_⟩
      have hksub : k - elapsed = (k - (elapsed + 1)) + 1 := by omega
      calc
        2 ^ (m / 24)
          ≤ ls'.length + (k - (elapsed + 1) + 1) * pitfallNumVars m := hbound
        _ ≤ (ls.length + pitfallNumVars m) + (k - (elapsed + 1) + 1) * pitfallNumVars m := by omega
        _ = ls.length + (k - elapsed + 1) * pitfallNumVars m := by
          rw [hksub]
          ring

end Papers.arxiv_2404_03753
