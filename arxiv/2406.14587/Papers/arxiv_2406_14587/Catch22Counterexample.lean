module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Butyrin, Vladimir Gurvich, Anton
   Lutsenko, Mariya Naumova, Maxim Peskin, "A counterexample to conjecture "Catch 22"",
   arXiv:2406.14587, https://arxiv.org/abs/2406.14587. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14587.MainExampleData
public import Papers.arxiv_2406_14587.BipolarSAT

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Conjecture Catch-22, Merged Nash-Solvability, and Figure 2 Notes

This module proves the main theorems of Section 4 ("Main example") of Butyrin, Gurvich, Lutsenko,
Naumova, and Peskin (`arXiv:2406.14587v2`) on `mainGame` under standard Lean axioms:

1. **Preference chains, rank vector `(1, 2, 1)`, and rank conditions**: strict preference chains
   `mainPref_chains`, top outcomes `mainPref_top_outcomes`, player rank vector
   `mainGame_playerRank_vec`, and failure of `ConditionC22` and `ConditionC0`.
2. **NE-freeness and universe-polymorphic refutation of `Catch22Conjecture`**: exhaustive proof
   that `(mainGame.normalForm, mainPref)` has no pure Nash equilibrium (`mainGame_ne_free`),
   refutation of `mainGame.Catch22Property`, `Catch22Conjecture.{0, 0, 0}`, and
   `Catch22Conjecture.{uι, uV, uE}` across all universe levels (`not_catch22Conjecture_univ`),
   together with bipolar SAT satisfiability (`dgBipolarCNF_mainGame_satisfiable`,
   `evalCNF_bipolarGameCNF_mainGame_prefAssignment`).
3. **Nash-solvability after merging cyclic outcomes**: universal equilibrium `mainNEZero` of
   `mainGame.mergedNormalForm`, proving `IsNashSolvable mainGame.mergedNormalForm`,
   `mainGame.MergedCatch22Property`, and `mainGame.SatisfiesMergedC0Property` (so `mainGame` does
   not disprove `ConjectureC22Merged`, `ConjectureC0`, or `ConjectureC0Merged`).
4. **Figure 2 normal-form table discrepancy**: exact encoding of the printed 4 × 12 × 4 table
   (`fig2Subtables`, `fig2LiteralOutcome`, `fig2PrintedImproves`, `fig2LiteralForm`), proving that
   swapping `a1 ↔ a2` recovers `mainEval` at all `192/192` cells and matches all `192/192` printed
   improving-player superscripts, whereas the literal unswapped table disagrees with `mainEval` at
   `111/192` cells, admits `22` Nash equilibria under `mainPref`, and prints impossible improving
   superscripts on strictly top-ranked outcomes at `59` cells.

## Source correspondence

- `arXiv:2406.14587v2` (`main.tex`, Section 4, lines 768–1023,
  Figures 1 and 2).

## Formalization notes

- In Figure 2 (`main.tex`, lines 883–1016), terminal outcomes `a_1` and `a_2` are transposed
  relative to Figure 1 (`w_1 → a_1`, `w_2 → a_2`), creating 22 spurious Nash equilibria and 59
  cells where a strictly top-ranked terminal outcome carries an improving-player superscript;
  subtable headers also use TikZ internal node names (`v_2` for `u_3`, `w_1` for `v_2`, `w_2` for
  `v_3`). See `Papers/arxiv_2406_14587/README.md`.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory Relation

/-! ### 1. Preference Chains, Rank Vector `(1, 2, 1)`, and Rank Conditions -/

theorem mainPref_chains :
    ((mainPref 0).lt (mainOutcomeEquiv .c1) (mainOutcomeEquiv .a1) ∧
     (mainPref 0).lt (mainOutcomeEquiv .a1) (mainOutcomeEquiv .c2) ∧
     (mainPref 0).lt (mainOutcomeEquiv .c2) (mainOutcomeEquiv .c3) ∧
     (mainPref 0).lt (mainOutcomeEquiv .c3) (mainOutcomeEquiv .a2)) ∧
    ((mainPref 1).lt (mainOutcomeEquiv .a2) (mainOutcomeEquiv .c1) ∧
     (mainPref 1).lt (mainOutcomeEquiv .c1) (mainOutcomeEquiv .c2) ∧
     (mainPref 1).lt (mainOutcomeEquiv .c2) (mainOutcomeEquiv .a1) ∧
     (mainPref 1).lt (mainOutcomeEquiv .a1) (mainOutcomeEquiv .c3)) ∧
    ((mainPref 2).lt (mainOutcomeEquiv .c3) (mainOutcomeEquiv .c1) ∧
     (mainPref 2).lt (mainOutcomeEquiv .c1) (mainOutcomeEquiv .a2) ∧
     (mainPref 2).lt (mainOutcomeEquiv .a2) (mainOutcomeEquiv .c2) ∧
     (mainPref 2).lt (mainOutcomeEquiv .c2) (mainOutcomeEquiv .a1)) := by
  simp only [mainPref_lt_iff]
  decide

theorem mainPref_top_outcomes :
    (∀ ω : mainGame.Outcome, (mainPref 0).le ω (mainOutcomeEquiv .a2)) ∧
    (∀ ω : mainGame.Outcome, (mainPref 2).le ω (mainOutcomeEquiv .a1)) := by
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩ <;>
  · obtain ⟨m, rfl⟩ := mainOutcomeEquiv.surjective ω
    rw [mainPref_le_iff]
    cases m <;> decide

private theorem mem_mainGame_terminalOutcomes_iff {ω : mainGame.Outcome} :
    ω ∈ mainGame.terminalOutcomes ↔ ω = mainOutcomeEquiv .a1 ∨ ω = mainOutcomeEquiv .a2 := by
  obtain ⟨m, rfl⟩ := mainOutcomeEquiv.surjective ω
  simp only [GraphicalGame.mem_terminalOutcomes, mainOutcomeEquiv.apply_eq_iff_eq,
    mainOutcome_isTerminal_iff]

private theorem mem_mainGame_innerOutcomes_iff {ω : mainGame.Outcome} :
    ω ∈ mainGame.innerOutcomes ↔
      ω = mainOutcomeEquiv .c1 ∨ ω = mainOutcomeEquiv .c2 ∨ ω = mainOutcomeEquiv .c3 := by
  obtain ⟨m, rfl⟩ := mainOutcomeEquiv.surjective ω
  simp only [GraphicalGame.mem_innerOutcomes, mainOutcomeEquiv.apply_eq_iff_eq,
    mainOutcome_isInner_iff]

private theorem mainGame_playerRank_eq (i : Fin 3) (S : Finset mainGame.Outcome)
    (hS : ∀ m : MainOutcome,
      ((m = .a1 ∨ m = .a2) ∧ (mainOrderRank i m < mainOrderRank i .c1 ∨
        mainOrderRank i m < mainOrderRank i .c2 ∨ mainOrderRank i m < mainOrderRank i .c3)) ↔
        mainOutcomeEquiv m ∈ S) :
    mainGame.playerRank mainPref i = S.card := by
  classical
  rw [mainGame.playerRank_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun ω ↦ ?_)
  obtain ⟨m, rfl⟩ := mainOutcomeEquiv.surjective ω
  simp only [Finset.mem_filter, mem_mainGame_terminalOutcomes_iff, mem_mainGame_innerOutcomes_iff,
    mainOutcomeEquiv.apply_eq_iff_eq]
  refine ⟨fun ⟨ht, c, hc, hlt⟩ ↦ (hS m).mp ⟨ht, ?_⟩, fun h ↦ ?_⟩
  · rcases hc with rfl | rfl | rfl
    · exact Or.inl ((mainPref_lt_iff i).mp hlt)
    · exact Or.inr (Or.inl ((mainPref_lt_iff i).mp hlt))
    · exact Or.inr (Or.inr ((mainPref_lt_iff i).mp hlt))
  · obtain ⟨ht, hc⟩ := (hS m).mpr h
    rcases hc with h1 | h2 | h3
    · exact ⟨ht, _, Or.inl rfl, mainPref_lt_iff i |>.mpr h1⟩
    · exact ⟨ht, _, Or.inr (Or.inl rfl), mainPref_lt_iff i |>.mpr h2⟩
    · exact ⟨ht, _, Or.inr (Or.inr rfl), mainPref_lt_iff i |>.mpr h3⟩

/-- Exact player rank vector `r = (1, 2, 1)` of `mainGame` under `mainPref`. -/
theorem mainGame_playerRank_vec :
    mainGame.playerRank mainPref 0 = 1 ∧
    mainGame.playerRank mainPref 1 = 2 ∧
    mainGame.playerRank mainPref 2 = 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [mainGame_playerRank_eq 0 {mainOutcomeEquiv .a1} fun m ↦ by
      simp only [Finset.mem_singleton, mainOutcomeEquiv.apply_eq_iff_eq]; cases m <;> decide]
    exact Finset.card_singleton _
  · rw [mainGame_playerRank_eq 1 {mainOutcomeEquiv .a1, mainOutcomeEquiv .a2} fun m ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, mainOutcomeEquiv.apply_eq_iff_eq]
      cases m <;> decide]
    exact Finset.card_pair (by simp)
  · rw [mainGame_playerRank_eq 2 {mainOutcomeEquiv .a2} fun m ↦ by
      simp only [Finset.mem_singleton, mainOutcomeEquiv.apply_eq_iff_eq]; cases m <;> decide]
    exact Finset.card_singleton _

theorem not_conditionC22_mainPref : ¬ mainGame.ConditionC22 mainPref := by
  rw [GraphicalGame.conditionC22_iff]; rintro ⟨i₁, i₂, hne, h₁, h₂⟩
  obtain ⟨r0, r1, r2⟩ := mainGame_playerRank_vec
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all

theorem not_conditionC0_mainPref : ¬ mainGame.ConditionC0 mainPref := by
  rw [mainGame.conditionC0_iff_forall_playerRank_eq_zero]
  intro h; have := h 0; rw [mainGame_playerRank_vec.1] at this; omega

/-! ### 2. NE-Freeness and Refutation of Conjecture Catch-22 -/

/-- Whether player `i` admits a strictly improving unilateral deviation at indexed profile `p`
for an indexed outcome table `f : Fin 12 × Fin 4 × Fin 4 → MainOutcome` under `mainOrderRank`. -/
def hasImproverAt (f : Fin 12 × Fin 4 × Fin 4 → MainOutcome) (i : Fin 3)
    (p : Fin 12 × Fin 4 × Fin 4) : Bool :=
  match i with
  | 0 => Fin.foldl 12 (fun acc q ↦
      acc || decide (mainOrderRank 0 (f p) < mainOrderRank 0 (f (q, p.2.1, p.2.2)))) false
  | 1 => Fin.foldl 4 (fun acc q ↦
      acc || decide (mainOrderRank 1 (f p) < mainOrderRank 1 (f (p.1, q, p.2.2)))) false
  | 2 => Fin.foldl 4 (fun acc q ↦
      acc || decide (mainOrderRank 2 (f p) < mainOrderRank 2 (f (p.1, p.2.1, q)))) false

private def allProfilesHaveImprover : Bool :=
  Fin.foldl 12 (fun a1 p1 ↦ a1 && Fin.foldl 4 (fun a2 p2 ↦ a2 &&
    Fin.foldl 4 (fun a3 p3 ↦ a3 && (hasImproverAt mainEval 0 (p1, p2, p3) ||
      hasImproverAt mainEval 1 (p1, p2, p3) || hasImproverAt mainEval 2 (p1, p2, p3)))
      true) true) true

private theorem allProfilesHaveImprover_eq_true : allProfilesHaveImprover = true := by decide

private theorem foldl_or_eq_true_iff {n : ℕ} (f : Fin n → Bool) :
    Fin.foldl n (fun acc q ↦ acc || f q) false = true ↔ ∃ q : Fin n, f q = true := by
  induction n with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last, Bool.or_eq_true, ih]
    exact ⟨fun h ↦ h.elim (fun ⟨q, hq⟩ ↦ ⟨q.castSucc, hq⟩) (fun hl ↦ ⟨Fin.last n, hl⟩),
      fun ⟨q, hq⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h) (fun q0 h0 ↦ Or.inl ⟨q0, h0⟩) q hq⟩

private theorem foldl_and_eq_true_iff {n : ℕ} (f : Fin n → Bool) :
    Fin.foldl n (fun acc q ↦ acc && f q) true = true ↔ ∀ q : Fin n, f q = true := by
  induction n with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last, Bool.and_eq_true, ih]
    exact ⟨fun ⟨hi, hl⟩ q ↦ Fin.lastCases hl hi q, fun h ↦ ⟨fun q ↦ h q.castSucc, h (Fin.last n)⟩⟩

/-- Every pure stationary strategy profile in `(mainGame.normalForm, mainPref)` admits a strictly
profitable unilateral deviation. -/
theorem mainGame_ne_free :
    ∀ x : mainGame.StrategyProfile, ¬ IsNashEquilibriumPref mainGame.normalForm mainPref x := by
  intro x hne; rw [isNashEquilibriumPref_iff] at hne
  let p := mainStratEquiv x
  have h12 := (foldl_and_eq_true_iff _).mp allProfilesHaveImprover_eq_true p.1
  have h4a := (foldl_and_eq_true_iff _).mp h12 p.2.1
  have h4b := (foldl_and_eq_true_iff _).mp h4a p.2.2
  simp only [Bool.or_eq_true] at h4b
  rcases h4b with (h0 | h1) | h2
  · obtain ⟨q, hq⟩ := (foldl_or_eq_true_iff _).mp h0
    have hdev := hne 0 (mainStratEquiv0.symm q)
    rw [← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm _),
      ← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm x),
      mainGame_normalForm_eq, mainGame_normalForm_eq, mainStratEquiv_update_0,
      mainStratEquiv0.apply_symm_apply, mainPref_le_iff] at hdev
    exact not_lt_of_ge hdev (decide_eq_true_eq.mp hq)
  · obtain ⟨q, hq⟩ := (foldl_or_eq_true_iff _).mp h1
    have hdev := hne 1 (mainStratEquiv1.symm q)
    rw [← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm _),
      ← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm x),
      mainGame_normalForm_eq, mainGame_normalForm_eq, mainStratEquiv_update_1,
      mainStratEquiv1.apply_symm_apply, mainPref_le_iff] at hdev
    exact not_lt_of_ge hdev (decide_eq_true_eq.mp hq)
  · obtain ⟨q, hq⟩ := (foldl_or_eq_true_iff _).mp h2
    have hdev := hne 2 (mainStratEquiv2.symm q)
    rw [← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm _),
      ← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm x),
      mainGame_normalForm_eq, mainGame_normalForm_eq, mainStratEquiv_update_2,
      mainStratEquiv2.apply_symm_apply, mainPref_le_iff] at hdev
    exact not_lt_of_ge hdev (decide_eq_true_eq.mp hq)

/-- Real-payoff form of `mainGame_ne_free`: under the tie-free utility function
`fun i ω ↦ (mainOrderRank i (mainOutcomeEquiv.symm ω) : ℝ)`, `mainGame.normalForm` has no
pure Nash equilibrium. -/
theorem mainGame_payoff_ne_free :
    ∀ x : mainGame.StrategyProfile,
      ¬ IsNashEquilibrium
        (fun i y ↦ (mainOrderRank i (mainOutcomeEquiv.symm (mainGame.normalForm y)) : ℝ)) x := by
  intro x hx
  refine mainGame_ne_free x (isNashEquilibriumPref_iff.mpr fun i y ↦ ?_)
  rw [mainPref_le]
  exact Nat.cast_le.mp ((isNashEquilibrium_iff.mp hx) i y)

theorem not_catch22Property_mainGame : ¬ mainGame.Catch22Property := by
  rw [GraphicalGame.catch22Property_iff]
  exact fun h ↦ not_conditionC22_mainPref (h mainPref mainGame_ne_free)

theorem not_catch22Conjecture : ¬ GraphicalGame.Catch22Conjecture.{0, 0, 0} := by
  rw [GraphicalGame.catch22Conjecture_iff]
  exact fun h ↦ not_catch22Property_mainGame (h (Fin 3) MainVertex mainGame)

/-- **Main Counterexample Theorem (Universe-Polymorphic)**: Gurvich's Conjecture Catch-22 is false
for every choice of player, position, and arc universes `uι, uV, uE`. -/
theorem not_catch22Conjecture_univ.{uι, uV, uE} :
    ¬ GraphicalGame.Catch22Conjecture.{uι, uV, uE} := by
  rw [GraphicalGame.catch22Conjecture_iff]; intro hconj
  let instQ : Quiver.{uE, uV} (ULift.{uV} MainVertex) :=
    { Hom := fun u v ↦ ULift.{uE} (u.down ⟶ v.down) }
  let uGame : @GraphicalGame (ULift.{uι} (Fin 3)) (ULift.{uV} MainVertex) instQ :=
    { playerOf := fun v ↦ ULift.up (mainGame.playerOf ⟨v.1.down,
        let ⟨w, hw⟩ := v.2.some; ⟨⟨w.down, hw.down⟩⟩⟩)
      init := ULift.up mainGame.init }
  have hadj : ∀ {u v : ULift.{uV} MainVertex},
      uGame.toDigraph.Adj u v ↔ mainGame.toDigraph.Adj u.down v.down := by
    intro u v; rw [uGame.toDigraph_adj, mainGame.toDigraph_adj]
    exact ⟨fun ⟨h⟩ ↦ ⟨h.down⟩, fun ⟨h⟩ ↦ ⟨ULift.up h⟩⟩
  have hrtg : ∀ {u v : ULift.{uV} MainVertex},
      ReflTransGen uGame.toDigraph.Adj u v ↔
        ReflTransGen mainGame.toDigraph.Adj u.down v.down := by
    intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact .refl
      | tail _ hxy ih => exact ih.trans (.single (hadj.mp hxy))
    · have hid : ∀ {a b : MainVertex}, ReflTransGen mainGame.toDigraph.Adj a b →
          ReflTransGen uGame.toDigraph.Adj (ULift.up a) (ULift.up b) := by
        intro a b hab; induction hab with
        | refl => exact .refl
        | tail _ hxy ih => exact ih.trans (.single (hadj.mpr hxy))
      exact hid h
  let sccEquiv : uGame.toDigraph.SCC ≃ mainGame.toDigraph.SCC :=
    { toFun := Quotient.lift (fun u ↦ mainGame.toDigraph.toSCC u.down) fun _ _ h ↦
        Digraph.toSCC_eq_iff.mpr ⟨hrtg.mp (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1),
          hrtg.mp (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2)⟩
      invFun := Quotient.lift (fun v ↦ uGame.toDigraph.toSCC (ULift.up v)) fun _ _ h ↦
        Digraph.toSCC_eq_iff.mpr ⟨hrtg.mpr (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1),
          hrtg.mpr (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2)⟩
      left_inv := fun C ↦ by obtain ⟨u, rfl⟩ := uGame.toDigraph.toSCC_surjective C; rfl
      right_inv := fun C ↦ by obtain ⟨v, rfl⟩ := mainGame.toDigraph.toSCC_surjective C; rfl }
  have htrans : ∀ C : uGame.toDigraph.SCC,
      uGame.IsTransientSCC C ↔ mainGame.IsTransientSCC (sccEquiv C) := by
    intro C; obtain ⟨u, rfl⟩ := uGame.toDigraph.toSCC_surjective C
    have hscc : sccEquiv (uGame.toDigraph.toSCC u) = mainGame.toDigraph.toSCC u.down := rfl
    rw [hscc, GraphicalGame.isTransientSCC_iff, GraphicalGame.isTransientSCC_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hcar, ⟨z, hwz⟩, hnloop⟩
      refine ⟨w.down, ?_, ⟨⟨z.down, hwz.down⟩⟩, ⟨fun h ↦ hnloop.false (ULift.up h)⟩⟩
      ext x; simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ?_⟩
      · have hux : ULift.up x ∈ (uGame.toDigraph.toSCC u).carrier :=
          Digraph.toSCC_eq_iff.mpr ⟨hrtg.mpr (Digraph.toSCC_eq_iff.mp hx).1,
            hrtg.mpr (Digraph.toSCC_eq_iff.mp hx).2⟩
        rw [hcar, Set.mem_singleton_iff] at hux; exact congrArg ULift.down hux
      · have hwu : w ∈ (uGame.toDigraph.toSCC u).carrier := hcar ▸ Set.mem_singleton w
        exact Digraph.toSCC_eq_iff.mpr ⟨hrtg.mp (Digraph.toSCC_eq_iff.mp hwu).1,
          hrtg.mp (Digraph.toSCC_eq_iff.mp hwu).2⟩
    · rintro ⟨w, hcar, ⟨z, hwz⟩, hnloop⟩
      refine ⟨ULift.up w, ?_, ⟨⟨ULift.up z, ULift.up hwz⟩⟩, ⟨fun h ↦ hnloop.false h.down⟩⟩
      ext x; simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ?_⟩
      · have hxd : x.down ∈ (mainGame.toDigraph.toSCC u.down).carrier :=
          Digraph.toSCC_eq_iff.mpr ⟨hrtg.mp (Digraph.toSCC_eq_iff.mp hx).1,
            hrtg.mp (Digraph.toSCC_eq_iff.mp hx).2⟩
        rw [hcar, Set.mem_singleton_iff] at hxd; exact ULift.ext hxd
      · have hwu : w ∈ (mainGame.toDigraph.toSCC u.down).carrier := hcar ▸ Set.mem_singleton w
        exact Digraph.toSCC_eq_iff.mpr ⟨hrtg.mpr (Digraph.toSCC_eq_iff.mp hwu).1,
          hrtg.mpr (Digraph.toSCC_eq_iff.mp hwu).2⟩
  let outEquiv : uGame.Outcome ≃ mainGame.Outcome :=
    { toFun := fun ω ↦ ⟨sccEquiv ω.1, fun h ↦ ω.2 ((htrans ω.1).mpr h)⟩
      invFun := fun ω ↦ ⟨sccEquiv.symm ω.1, fun h ↦
        ω.2 ((sccEquiv.apply_symm_apply ω.1) ▸ (htrans _).mp h)⟩
      left_inv := fun _ ↦ Subtype.ext (sccEquiv.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (sccEquiv.apply_symm_apply _) }
  have hterm : ∀ ω : uGame.Outcome, ω.IsTerminal ↔ (outEquiv ω).IsTerminal := by
    intro ω; obtain ⟨u, hu⟩ := uGame.toDigraph.toSCC_surjective ω.1
    rw [GraphicalGame.Outcome.isTerminal_iff, GraphicalGame.Outcome.isTerminal_iff,
      Digraph.SCC.isSink_iff_forall_adj, Digraph.SCC.isSink_iff_forall_adj]
    have hcar : ∀ x : MainVertex, x ∈ (outEquiv ω).1.carrier ↔ ULift.up x ∈ ω.1.carrier := by
      intro x
      change mainGame.toDigraph.toSCC x = sccEquiv ω.1 ↔ uGame.toDigraph.toSCC (ULift.up x) = ω.1
      rw [← hu]
      change mainGame.toDigraph.toSCC x = mainGame.toDigraph.toSCC u.down ↔ _
      rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff, hrtg, hrtg]
    exact ⟨fun h x hx y hxy ↦ (hcar y).mpr (h (ULift.up x) ((hcar x).mp hx) (ULift.up y)
      (hadj.mpr hxy)), fun h x hx y hxy ↦
        (hcar y.down).mp (h x.down ((hcar x.down).mpr hx) y.down (hadj.mp hxy))⟩
  let stratEquiv : ∀ i : ULift.{uι} (Fin 3), uGame.Strategy i ≃ mainGame.Strategy i.down :=
    fun i ↦
      { toFun := fun s v ↦
          let hne : @Nonempty (Σ w : ULift.{uV} MainVertex,
              @Quiver.Hom _ instQ (ULift.up v.1.1) w) :=
            let ⟨w, hw⟩ := v.1.2.some; ⟨⟨ULift.up w, ULift.up hw⟩⟩
          let res := s ⟨⟨ULift.up v.1.1, hne⟩, congrArg ULift.up v.2⟩
          ⟨res.1.down, res.2.down⟩
        invFun := fun s v ↦
          let hne : Nonempty (Σ w : MainVertex, v.1.1.down ⟶ w) :=
            let ⟨w, hw⟩ := v.1.2.some; ⟨⟨w.down, hw.down⟩⟩
          let res := s ⟨⟨v.1.1.down, hne⟩, congrArg ULift.down v.2⟩
          ⟨ULift.up res.1, ULift.up res.2⟩
        left_inv := fun s ↦ by
          funext ⟨⟨⟨u⟩, hu⟩, hp⟩; dsimp only; rcases s ⟨⟨⟨u⟩, hu⟩, hp⟩ with ⟨⟨w⟩, ⟨⟨hw⟩⟩⟩; rfl
        right_inv := fun s ↦ by
          funext v
          have hps : ∀ {u : MainVertex} (p q : Σ' w : MainVertex, u ⟶ w), p.1 = q.1 → p = q := by
            rintro u ⟨w₁, ⟨h₁⟩⟩ ⟨w₂, ⟨h₂⟩⟩ h; cases h; rfl
          exact hps _ _ rfl }
  let profEquiv : uGame.StrategyProfile ≃ mainGame.StrategyProfile :=
    { toFun := fun x i ↦ stratEquiv (ULift.up i) (x (ULift.up i))
      invFun := fun x i ↦ (stratEquiv i).symm (x i.down)
      left_inv := fun x ↦ by funext ⟨i⟩; exact (stratEquiv (ULift.up i)).symm_apply_apply _
      right_inv := fun x ↦ by funext i; exact (stratEquiv (ULift.up i)).apply_symm_apply _ }
  have hnorm : ∀ x : uGame.StrategyProfile,
      outEquiv (uGame.normalForm x) = mainGame.normalForm (profEquiv x) := by
    intro x
    have hstep : ∀ v : ULift.{uV} MainVertex,
        (uGame.step x v).down = mainGame.step (profEquiv x) v.down := by
      intro v
      by_cases h : @Nonempty (Σ w : ULift.{uV} MainVertex, @Quiver.Hom _ instQ v w)
      · have hd : Nonempty (Σ w : MainVertex, v.down ⟶ w) :=
          let ⟨w, hw⟩ := h.some; ⟨⟨w.down, hw.down⟩⟩
        rw [uGame.step_of_nonempty x h, mainGame.step_of_nonempty _ hd]
        dsimp only [profEquiv, stratEquiv]; rcases v with ⟨u⟩
        have hv : (⟨⟨ULift.up u, _⟩, _⟩ :
            {z : {z : ULift.{uV} MainVertex // _} //
              uGame.playerOf z = uGame.playerOf ⟨⟨u⟩, h⟩}) = ⟨⟨⟨u⟩, h⟩, rfl⟩ :=
          Subtype.ext (Subtype.ext rfl)
        exact congrArg (fun z ↦ (x (uGame.playerOf ⟨⟨u⟩, h⟩) z).1.down) hv
      · have hemp : @IsEmpty (Σ w : ULift.{uV} MainVertex, @Quiver.Hom _ instQ v w) :=
          not_nonempty_iff.mp h
        have hempd : IsEmpty (Σ w : MainVertex, v.down ⟶ w) :=
          ⟨fun ⟨w, hw⟩ ↦ hemp.false ⟨ULift.up w, ULift.up hw⟩⟩
        rw [uGame.step_of_isEmpty x hemp, mainGame.step_of_isEmpty _ hempd]
    have hplay : ∀ t : ℕ, (uGame.play x t).down = mainGame.play (profEquiv x) t := by
      intro t; induction t with
      | zero => rw [uGame.play_zero, mainGame.play_zero]
      | succ t ih => rw [uGame.play_succ, mainGame.play_succ, hstep, ih]
    apply Subtype.ext
    change sccEquiv (uGame.normalForm x).1 = (mainGame.normalForm (profEquiv x)).1
    rw [uGame.normalForm_val, mainGame.normalForm_val]
    change mainGame.toDigraph.toSCC
        (uGame.play x (Fintype.card (ULift.{uV} MainVertex))).down =
      mainGame.toDigraph.toSCC (mainGame.play (profEquiv x) (Fintype.card MainVertex))
    rw [Fintype.card_ulift, hplay]
  have hprop := @hconj (ULift.{uι} (Fin 3)) (ULift.{uV} MainVertex) _ _ _ instQ uGame
  rw [GraphicalGame.catch22Property_iff] at hprop
  let upref : ULift.{uι} (Fin 3) → LinearOrder uGame.Outcome :=
    fun i ↦ transferLinearOrder outEquiv (mainPref i.down)
  have hne_free : ∀ x : uGame.StrategyProfile,
      ¬ IsNashEquilibriumPref uGame.normalForm upref x := by
    intro x hx; apply mainGame_ne_free (profEquiv x)
    rw [isNashEquilibriumPref_iff] at hx ⊢; intro i y
    have hdev := hx (ULift.up i) ((stratEquiv (ULift.up i)).symm y)
    rw [transferLinearOrder_le_iff, hnorm, hnorm] at hdev
    have hupd : profEquiv (Function.update x (ULift.up i) ((stratEquiv (ULift.up i)).symm y)) =
        Function.update (profEquiv x) i y := by
      funext j; by_cases hij : j = i
      · subst hij; simp [profEquiv]
      · simp [profEquiv, hij, show ULift.up j ≠ (ULift.up i : ULift.{uι} (Fin 3)) from
          fun h ↦ hij (congrArg ULift.down h)]
    rwa [hupd] at hdev
  have hc22 := hprop upref hne_free
  rw [GraphicalGame.conditionC22_iff] at hc22
  obtain ⟨i₁, i₂, hne, hr₁, hr₂⟩ := hc22
  have hrank : ∀ i : ULift.{uι} (Fin 3),
      uGame.playerRank upref i = mainGame.playerRank mainPref i.down := by
    classical intro i
    rw [uGame.playerRank_eq_card_filter, mainGame.playerRank_eq_card_filter]
    refine Finset.card_bij (fun a _ ↦ outEquiv a) ?_ (fun _ _ _ _ h ↦ outEquiv.injective h) ?_
    · intro a ha
      rw [Finset.mem_filter, uGame.mem_terminalOutcomes] at ha
      rw [Finset.mem_filter, mainGame.mem_terminalOutcomes]
      obtain ⟨c, hc, hlt⟩ := ha.2
      rw [uGame.mem_innerOutcomes, GraphicalGame.Outcome.isInner_iff_not_isTerminal,
        hterm, ← GraphicalGame.Outcome.isInner_iff_not_isTerminal] at hc
      exact ⟨(hterm a).mp ha.1, outEquiv c, mainGame.mem_innerOutcomes.mpr hc,
        (transferLinearOrder_lt_iff _ _).mp hlt⟩
    · intro b hb
      rw [Finset.mem_filter, mainGame.mem_terminalOutcomes] at hb
      obtain ⟨c, hc, hlt⟩ := hb.2
      refine ⟨outEquiv.symm b, ?_, outEquiv.apply_symm_apply b⟩
      rw [Finset.mem_filter, uGame.mem_terminalOutcomes, hterm, outEquiv.apply_symm_apply]
      refine ⟨hb.1, outEquiv.symm c, ?_, ?_⟩
      · rw [uGame.mem_innerOutcomes, GraphicalGame.Outcome.isInner_iff_not_isTerminal,
          hterm, outEquiv.apply_symm_apply, ← GraphicalGame.Outcome.isInner_iff_not_isTerminal]
        exact mainGame.mem_innerOutcomes.mp hc
      · rw [transferLinearOrder_lt_iff, outEquiv.apply_symm_apply, outEquiv.apply_symm_apply]
        exact hlt
  apply not_conditionC22_mainPref; rw [GraphicalGame.conditionC22_iff]
  exact ⟨i₁.down, i₂.down, fun h ↦ hne (ULift.ext h), hrank i₁ ▸ hr₁, hrank i₂ ▸ hr₂⟩

private theorem fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### 3. Merged Normal-Form Nash-Solvability and Bipolar SAT Witness -/

/-- Baseline pure strategy profile `(0, 0, 0)` (`s1→u2, u1→u2, v1→u3; u2→u1, v2→v3; u3→v1,
v3→v2`), which traps every unilateral deviation inside `{c1, c2, c3}`. -/
def mainNEZero : mainGame.StrategyProfile :=
  mainStratEquiv.symm (0, 0, 0)

private theorem mainEval_update_zero_isInner (i : Fin 3) (y : mainGame.Strategy i) :
    (mainGame.normalForm (Function.update mainNEZero i y)).IsInner := by
  have hz : mainStratEquiv mainNEZero = (0, 0, 0) :=
    mainStratEquiv.apply_symm_apply (0, 0, 0)
  rw [← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm _), mainOutcome_isInner_iff,
    mainGame_normalForm_eq]
  rcases fin3_eq_cases i with rfl | rfl | rfl
  · rw [mainStratEquiv_update_0, hz]; generalize mainStratEquiv0 y = q; revert q; decide
  · rw [mainStratEquiv_update_1, hz]; generalize mainStratEquiv1 y = q; revert q; decide
  · rw [mainStratEquiv_update_2, hz]; generalize mainStratEquiv2 y = q; revert q; decide

/-- Under every unilateral deviation by any player from `mainNEZero`, `mainGame.mergedNormalForm`
evaluates to the unique merged cyclic outcome. -/
theorem mainGame_mergedNormalForm_const_at_zero (i : Fin 3) (y : mainGame.Strategy i) :
    mainGame.mergedNormalForm (Function.update mainNEZero i y) =
      mainGame.mergedNormalForm mainNEZero := by
  have hdev := mainEval_update_zero_isInner i y
  have hbase : (mainGame.normalForm mainNEZero).IsInner := by
    have h := mainEval_update_zero_isInner 0 (mainNEZero 0)
    rwa [Function.update_eq_self] at h
  rw [GraphicalGame.mergedNormalForm_apply, GraphicalGame.mergedNormalForm_apply,
    mainGame.mergeCyclic_of_isInner hdev, mainGame.mergeCyclic_of_isInner hbase]

/-- Merging the three cyclic outcomes `c1, c2, c3` makes `mainGame` Nash-solvable over all real
payoffs. -/
theorem isNashSolvable_mainGame_mergedNormalForm :
    IsNashSolvable mainGame.mergedNormalForm := by
  rw [isNashSolvable_iff]
  intro u
  refine ⟨mainNEZero, isNashEquilibrium_iff.mpr fun i y ↦ ?_⟩
  rw [mainGame_mergedNormalForm_const_at_zero i y]

theorem mergedCatch22Property_mainGame : mainGame.MergedCatch22Property := by
  rw [GraphicalGame.mergedCatch22Property_iff]
  intro pref' hne
  obtain ⟨x, hx⟩ :=
    (isNashSolvable_iff_forall_linearOrder mainGame.mergedNormalForm).mp
      isNashSolvable_mainGame_mergedNormalForm pref'
  exact False.elim (hne x hx)

theorem satisfiesMergedC0Property_mainGame : mainGame.SatisfiesMergedC0Property :=
  mergedCatch22Property_mainGame.satisfiesMergedC0Property

theorem dgBipolarCNF_mainGame_satisfiable :
    (∃ σ : DirectedPrefVar (Fin 3) mainGame.Outcome → Bool,
      IsAntisymmPrefAssignment σ ∧ evalCNF (dgBipolarCNF mainGame) σ = true) ∧
    ¬ IsNashSolvable mainGame.normalForm := by
  have h1 := (dgBipolarCNF_satisfiable_iff_exists_ne_free_pref mainGame).mpr
    ⟨mainPref, mainGame_ne_free⟩
  exact ⟨h1, (dgBipolarCNF_satisfiable_iff_not_isNashSolvable mainGame).mp h1⟩

theorem evalCNF_bipolarGameCNF_mainGame_prefAssignment :
    let _ : ∀ i, Fintype (mainGame.Strategy i) := fun i ↦ match i with
      | 0 => Fintype.ofEquiv _ mainStratEquiv0.symm
      | 1 => Fintype.ofEquiv _ mainStratEquiv1.symm
      | 2 => Fintype.ofEquiv _ mainStratEquiv2.symm
    let _ : DecidableEq mainGame.Outcome := Equiv.decidableEq mainOutcomeEquiv.symm
    let _ : Fintype mainGame.Outcome := Fintype.ofEquiv MainOutcome mainOutcomeEquiv
    evalCNF (bipolarGameCNF mainGame.normalForm) (prefAssignment mainPref) = true := by
  intro _ _ _
  exact (evalCNF_bipolarGameCNF_prefAssignment_iff mainGame.normalForm mainPref).mpr
    mainGame_ne_free

/-! ### 4. Figure 2 Compiled-Source Table Discrepancy (`a1 ↔ a2` Swap) -/

/-- Literal 4 × 12 × 4 normal-form entries `(outcome, bitmask)` printed in Figure 2, indexed by
`(p3, p1, p2)`, where bit `i` of `Fin 8` records superscript `i + 1`. -/
def fig2Subtables : Vector (Vector (Vector (MainOutcome × Fin 8) 4) 12) 4 := #v[
  #v[#v[(.c1, 3), (.c1, 3), (.c2, 1), (.c2, 4)], #v[(.c1, 3), (.c1, 3), (.c3, 4), (.a2, 3)],
     #v[(.c2, 1), (.c2, 4), (.c2, 1), (.c2, 4)], #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)],
     #v[(.c2, 1), (.c2, 4), (.c2, 1), (.c2, 4)], #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)],
     #v[(.c2, 1), (.c2, 4), (.c2, 1), (.c2, 4)], #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)],
     #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)], #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)],
     #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)], #v[(.c3, 4), (.a2, 3), (.c3, 4), (.a2, 3)]],
  #v[#v[(.c1, 3), (.c1, 3), (.c2, 1), (.c2, 4)], #v[(.c1, 3), (.c1, 3), (.a1, 2), (.a2, 1)],
     #v[(.c2, 1), (.c2, 4), (.c2, 1), (.c2, 4)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.c2, 1), (.c2, 4), (.c2, 1), (.c2, 4)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.c2, 1), (.c2, 4), (.c2, 1), (.c2, 4)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)]],
  #v[#v[(.c1, 3), (.c1, 3), (.c3, 4), (.a2, 2)], #v[(.c1, 3), (.c1, 3), (.c3, 4), (.a2, 2)],
     #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)], #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)],
     #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)], #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)],
     #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)], #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)],
     #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)], #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)],
     #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)], #v[(.c3, 4), (.a2, 2), (.c3, 4), (.a2, 2)]],
  #v[#v[(.c1, 1), (.c1, 1), (.a1, 6), (.a1, 6)], #v[(.c1, 1), (.c1, 1), (.a1, 2), (.a1, 6)],
     #v[(.a1, 4), (.a1, 4), (.a1, 4), (.a1, 4)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a1, 6)],
     #v[(.a1, 4), (.a1, 4), (.a1, 4), (.a1, 4)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.a1, 4), (.a1, 4), (.a1, 4), (.a1, 4)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)],
     #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)], #v[(.a1, 2), (.a2, 1), (.a1, 2), (.a2, 1)]]]

/-- Literal unswapped outcome printed at indexed strategy profile `p = (p1, p2, p3)`. -/
def fig2LiteralOutcome (p : Fin 12 × Fin 4 × Fin 4) : MainOutcome :=
  (fig2Subtables[p.2.2][p.1][p.2.1]).1

/-- Whether player `i` (`0, 1, 2` for printed superscripts `1, 2, 3`) is listed as an improving
superscript at indexed strategy profile `p` in the printed table. -/
def fig2PrintedImproves (p : Fin 12 × Fin 4 × Fin 4) (i : Fin 3) : Bool :=
  (((fig2Subtables[p.2.2][p.1][p.2.1]).2.1 >>> i.1) &&& 1) == 1

/-- Strategic game form on `mainGame.StrategyProfile` induced by the literal unswapped table. -/
noncomputable def fig2LiteralForm (x : mainGame.StrategyProfile) : mainGame.Outcome :=
  mainOutcomeEquiv (fig2LiteralOutcome (mainStratEquiv x))

theorem fig2LiteralForm_apply (x : mainGame.StrategyProfile) :
    fig2LiteralForm x = mainOutcomeEquiv (fig2LiteralOutcome (mainStratEquiv x)) := by rfl

/-- Swapping `a1 ↔ a2` in the printed Figure 2 outcome table recovers `mainEval` identically at all
`192` strategy profiles. -/
theorem swapTerminals_fig2LiteralOutcome_eq_mainEval (p : Fin 12 × Fin 4 × Fin 4) :
    swapTerminals (fig2LiteralOutcome p) = mainEval p := by
  have hall : (Fin.foldl 12 (fun a1 p1 ↦ a1 && Fin.foldl 4 (fun a2 p2 ↦ a2 &&
      Fin.foldl 4 (fun a3 p3 ↦ a3 && decide (swapTerminals (fig2LiteralOutcome (p1, p2, p3)) =
        mainEval (p1, p2, p3))) true) true) true) = true := by decide
  have h1 := (foldl_and_eq_true_iff _).mp hall p.1
  have h2 := (foldl_and_eq_true_iff _).mp h1 p.2.1
  exact decide_eq_true_eq.mp ((foldl_and_eq_true_iff _).mp h2 p.2.2)

/-- Every printed improving-player superscript in Figure 2 matches the genuine improving players of
`mainGame` under `mainPref` across all `192 × 3` player-profile pairs. -/
theorem fig2PrintedImproves_iff_mainGame_improves (x : mainGame.StrategyProfile) (i : Fin 3) :
    fig2PrintedImproves (mainStratEquiv x) i = true ↔
      ∃ y : mainGame.Strategy i,
        (mainPref i).lt (mainGame.normalForm x) (mainGame.normalForm (Function.update x i y)) := by
  have hall : (Fin.foldl 12 (fun a1 p1 ↦ a1 && Fin.foldl 4 (fun a2 p2 ↦ a2 &&
      Fin.foldl 4 (fun a3 p3 ↦ a3 && Fin.foldl 3 (fun a4 j ↦ a4 &&
        decide (fig2PrintedImproves (p1, p2, p3) j = hasImproverAt mainEval j (p1, p2, p3)))
        true) true) true) true) = true := by decide
  have h1 := (foldl_and_eq_true_iff _).mp hall (mainStratEquiv x).1
  have h2 := (foldl_and_eq_true_iff _).mp h1 (mainStratEquiv x).2.1
  have h3 := (foldl_and_eq_true_iff _).mp h2 (mainStratEquiv x).2.2
  rw [decide_eq_true_eq.mp ((foldl_and_eq_true_iff _).mp h3 i)]
  have hbridge : ∀ y : mainGame.Strategy i,
      (mainPref i).lt (mainGame.normalForm x) (mainGame.normalForm (Function.update x i y)) ↔
        mainOrderRank i (mainEval (mainStratEquiv x)) <
          mainOrderRank i (mainEval (mainStratEquiv (Function.update x i y))) := fun y ↦ by
    conv_lhs =>
      rw [← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm x),
        ← mainOutcomeEquiv.apply_symm_apply (mainGame.normalForm (Function.update x i y)),
        mainGame_normalForm_eq, mainGame_normalForm_eq, mainPref_lt_iff]
  simp_rw [hbridge]; rcases fin3_eq_cases i with rfl | rfl | rfl
  · dsimp [hasImproverAt]; rw [foldl_or_eq_true_iff]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨mainStratEquiv0.symm q, by
        simpa [mainStratEquiv_update_0] using decide_eq_true_eq.mp hq⟩, fun ⟨y, hy⟩ ↦
      ⟨mainStratEquiv0 y, decide_eq_true (by simpa [mainStratEquiv_update_0] using hy)⟩⟩
  · dsimp [hasImproverAt]; rw [foldl_or_eq_true_iff]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨mainStratEquiv1.symm q, by
        simpa [mainStratEquiv_update_1] using decide_eq_true_eq.mp hq⟩, fun ⟨y, hy⟩ ↦
      ⟨mainStratEquiv1 y, decide_eq_true (by simpa [mainStratEquiv_update_1] using hy)⟩⟩
  · dsimp [hasImproverAt]; rw [foldl_or_eq_true_iff]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨mainStratEquiv2.symm q, by
        simpa [mainStratEquiv_update_2] using decide_eq_true_eq.mp hq⟩, fun ⟨y, hy⟩ ↦
      ⟨mainStratEquiv2 y, decide_eq_true (by simpa [mainStratEquiv_update_2] using hy)⟩⟩

private theorem card_filter_192_eq_sum (P : Fin 12 × Fin 4 × Fin 4 → Bool) :
    (Finset.univ.filter fun p : Fin 12 × Fin 4 × Fin 4 ↦ P p = true).card =
      ∑ p2 : Fin 4, ∑ p3 : Fin 4,
        (Finset.univ.filter fun p1 : Fin 12 ↦ P (p1, p2, p3) = true).card := by
  simp_rw [Finset.card_filter]; rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext p1; rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Exact counts quantifying the Figure 2 `a1 ↔ a2` discrepancy on `Fin 12 × Fin 4 × Fin 4`:
`111` of `192` cells differ from `mainEval`, `22` cells are pure Nash equilibria of the literal
unswapped table under `mainPref0`, and `59` cells print an impossible improving superscript on a
player's strictly top-ranked outcome (`mainOrderRank i = 4`). -/
theorem fig2LiteralOutcome_discrepancy_counts :
    (Finset.univ.filter fun p : Fin 12 × Fin 4 × Fin 4 ↦
      decide (fig2LiteralOutcome p ≠ mainEval p) = true).card = 111 ∧
    (Finset.univ.filter fun p : Fin 12 × Fin 4 × Fin 4 ↦
      (!(hasImproverAt fig2LiteralOutcome 0 p || hasImproverAt fig2LiteralOutcome 1 p ||
        hasImproverAt fig2LiteralOutcome 2 p)) = true).card = 22 ∧
    (Finset.univ.filter fun p : Fin 12 × Fin 4 × Fin 4 ↦
      ((fig2PrintedImproves p 0 && decide (mainOrderRank 0 (fig2LiteralOutcome p) = 4)) ||
       (fig2PrintedImproves p 1 && decide (mainOrderRank 1 (fig2LiteralOutcome p) = 4)) ||
       (fig2PrintedImproves p 2 && decide (mainOrderRank 2 (fig2LiteralOutcome p) = 4))) =
        true).card = 59 := by
  rw [card_filter_192_eq_sum, card_filter_192_eq_sum, card_filter_192_eq_sum]
  exact ⟨by decide, by decide, by decide⟩

/-- Concrete counterexample on the literal unswapped Figure 2 game form `fig2LiteralForm`: profile
`(0, 2, 3)` (Subtable 4, Row 1, Column 3, printed `a_1^{2, 3}`) is a pure Nash equilibrium of
`(fig2LiteralForm, mainPref)` even though superscript `3` (player `2`) is printed on player `2`'s
strictly top-ranked outcome `a1`, and profile `(1, 3, 0)` (Subtable 1, Row 2, Column 4, printed
`a_2^{1, 2}`) prints superscript `1` (player `0`) on player `0`'s strictly top-ranked outcome
`a2`. -/
theorem fig2LiteralForm_has_nash_and_impossible_superscripts :
    IsNashEquilibriumPref fig2LiteralForm mainPref (mainStratEquiv.symm (0, 2, 3)) ∧
    (fig2LiteralOutcome (0, 2, 3) = .a1 ∧ fig2PrintedImproves (0, 2, 3) 2 = true ∧
      ∀ ω : mainGame.Outcome, (mainPref 2).le ω (fig2LiteralForm (mainStratEquiv.symm (0, 2, 3)))) ∧
    (fig2LiteralOutcome (1, 3, 0) = .a2 ∧ fig2PrintedImproves (1, 3, 0) 0 = true ∧
      ∀ ω : mainGame.Outcome,
        (mainPref 0).le ω (fig2LiteralForm (mainStratEquiv.symm (1, 3, 0)))) := by
  refine ⟨isNashEquilibriumPref_iff.mpr fun i y ↦ ?_, ⟨by decide, by decide, fun ω ↦ ?_⟩,
    ⟨by decide, by decide, fun ω ↦ ?_⟩⟩
  · rw [fig2LiteralForm_apply, fig2LiteralForm_apply, mainStratEquiv.apply_symm_apply,
      mainPref_le_iff]
    rcases fin3_eq_cases i with rfl | rfl | rfl
    · rw [mainStratEquiv_update_0, mainStratEquiv.apply_symm_apply]
      generalize mainStratEquiv0 y = q; revert q; decide
    · rw [mainStratEquiv_update_1, mainStratEquiv.apply_symm_apply]
      generalize mainStratEquiv1 y = q; revert q; decide
    · rw [mainStratEquiv_update_2, mainStratEquiv.apply_symm_apply]
      generalize mainStratEquiv2 y = q; revert q; decide
  · rw [fig2LiteralForm_apply, mainStratEquiv.apply_symm_apply,
      show fig2LiteralOutcome (0, 2, 3) = .a1 by decide]
    exact mainPref_top_outcomes.2 ω
  · rw [fig2LiteralForm_apply, mainStratEquiv.apply_symm_apply,
      show fig2LiteralOutcome (1, 3, 0) = .a2 by decide]
    exact mainPref_top_outcomes.1 ω

end Papers.arxiv_2406_14587

end
