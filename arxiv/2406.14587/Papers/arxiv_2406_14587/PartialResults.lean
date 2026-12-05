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

public import PaperLib.Optimization.GameTheory.GraphicalGame.TwoPlayer
public import Papers.arxiv_2406_14587.Catch22Counterexample
public import Papers.arxiv_2406_14587.PreTerminalReduction

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Partial Results, Structural Foundations, Symmetries, and Example 1

Formalizes Sections 1, 2, 3.1, and Subsection 3.2 (Remark 1 & Example 1) of Butyrin, Gurvich,
Lutsenko, Naumova, and Peskin (`arXiv:2406.14587v1`) under standard Lean axioms: digraph SCCs,
lasso stabilization & sink contraction witness (`scc_partition_and_condensation_acyclic`,
`play_lasso_stabilizes`, `exists_multiVertex_sink_outcome`, `remark1_sink_contraction_witness`),
perturbations, rank `0`, & strict play-once equivalence
(`graphicalGame_tieBreaking_and_perturbation`, `conditionC0_iff_playerRank_zero`,
`playOnceCycleGame_isStrictPlayOnce`, `playOnceNashSolvableConjecture_iff_strict`,
`conjecture_implications_and_disjunction`), the merged Catch-22 implication comparison
(`not_forall_mergedCatch22Property_imp_catch22Property`), symmetric DG digraphs & the symmetric
cycle-outcome example (`IsSymmetricDG`, `isSymmetricDG_symCycleGame`, `symCycleGame`,
`symCycleForm`, `symCycleGame_play_periodic`), two-player solvability vs. `n = 3`
(`theorem1_two_player_dg_nash_solvable`, `two_player_tight_zeroSum_nash_tfae`,
`two_player_dg_tight_and_zeroSum`, `not_nashSolvable_three_player_dg`), and the blackmail example
(`blackmailGame`, `blackmailGame_ne_iff`, `deleteBadTerminalEdge_blackmailGame_unique_ne`,
`blackmailGame_deleted_existsUnique_ne`).

## Source correspondence

- `arXiv:2406.14587v1` (`main.tex`, Section 1 lines 215–407,
  Section 2 lines 408–605, Subsection `\ref{ss20}` Theorem 1 lines 608–650, Subsection
  `\ref{ss-01}` Remark 1 lines 731–740 and Example 1 lines 742–762).

## Formalization notes

- At `main.tex:353`, the text describes $\mathrm{CNJ}(C'_{22})$ as stronger than
  $\mathrm{CNJ}(C_{22})$, whereas `main.tex:766, 835` describe it as weaker;
  `Catch22Conjecture.conjectureC22Merged` and
  `not_forall_mergedCatch22Property_imp_catch22Property` confirm the latter.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory GraphicalGame Relation

private theorem fin2_eq_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. Strongly Connected Components, Lasso Stabilization, and Sink Outcomes -/

/-- Any digraph `D` is partitioned into strongly connected components whose induced subdigraphs
are strongly connected and whose condensation digraph is acyclic. -/
theorem scc_partition_and_condensation_acyclic {V : Type*} (D : Digraph V) :
    (⋃ C : D.SCC, C.carrier) = Set.univ ∧
    Pairwise (fun C₁ C₂ : D.SCC ↦ Disjoint C₁.carrier C₂.carrier) ∧
    (∀ C : D.SCC, C.carrier.Nonempty ∧ (D.induce C.carrier).IsStronglyConnected) ∧
    D.condensation.IsAcyclic :=
  ⟨Digraph.SCC.iUnion_carrier D, Digraph.SCC.pairwise_disjoint_carrier D,
    fun C ↦ ⟨C.carrier_nonempty, D.isStronglyConnected_induce_scc C⟩, D.isAcyclic_condensation⟩

/-- Every play `G.play x` in a finite DG game enters a simple directed cycle after a prefix of
strictly distinct vertices of total length `a + p ≤ Fintype.card V`, repeats with period `p > 0`,
and stabilizes inside a non-transient SCC `G.normalForm x`. -/
theorem play_lasso_stabilizes {ι V : Type*} [Quiver V] [Fintype V]
    (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    ∃ a p : ℕ, 0 < p ∧ a + p ≤ Fintype.card V ∧
      (∀ r s : ℕ, r < s → s < a + p → G.play x r ≠ G.play x s) ∧
      (∀ t : ℕ, a ≤ t → G.play x (t + p) = G.play x t) ∧
      (∀ t : ℕ, a ≤ t → G.play x t ∈ (G.normalForm x).1.carrier) ∧
      ¬ G.IsTransientSCC (G.normalForm x).1 := by
  classical
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card V + 1) ↦ G.play x k.1) (by simp)
  wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂ with H
  · exact H i₂ i₁ hne.symm heq.symm
      (lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  have hex : ∃ j : ℕ, ∃ i < j, G.play x i = G.play x j := ⟨i₂.1, i₁.1, hlt, heq⟩
  let j₀ := Nat.find hex
  have hj₀_le : j₀ ≤ Fintype.card V :=
    (Nat.find_le ⟨i₁.1, hlt, heq⟩).trans (Nat.lt_succ_iff.mp i₂.2)
  obtain ⟨a, ha_lt, ha_eq⟩ := Nat.find_spec hex; let p := j₀ - a
  have hap_eq : a + p = j₀ := Nat.add_sub_cancel' ha_lt.le
  have hper : ∀ t : ℕ, a ≤ t → G.play x (t + p) = G.play x t := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht; induction k with
    | zero => simpa only [add_zero, hap_eq] using ha_eq.symm
    | succ k ih => rw [show a + (k + 1) + p = a + k + p + 1 by omega,
        show a + (k + 1) = a + k + 1 by omega, G.play_succ, G.play_succ, ih]
  refine ⟨a, p, Nat.sub_pos_of_lt ha_lt, hap_eq.symm ▸ hj₀_le,
    fun r s hrs hs hreq ↦ Nat.find_min hex (hap_eq ▸ hs : s < j₀) ⟨r, hrs, hreq⟩,
    hper, fun t ht ↦ ?_, (G.normalForm x).2⟩
  have hmul : ∀ m, G.play x (t + m * p) = G.play x t := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hper _ (ht.trans (Nat.le_add_right _ _)), ih]
  rw [Digraph.SCC.mem_carrier, G.normalForm_val, ← hmul (Fintype.card V)]
  exact G.toSCC_play_eq_of_le x <| (Nat.mul_one _).symm.le.trans
    ((Nat.mul_le_mul_left _ (Nat.sub_pos_of_lt ha_lt)).trans (Nat.le_add_left _ _))

private inductive TwoCycleVertex : Type | v0 | v1 deriving DecidableEq
private instance instFintypeTwoCycleVertex : Fintype TwoCycleVertex :=
  ⟨{.v0, .v1}, fun x ↦ by cases x <;> simp⟩
private inductive TwoCycleEdge : TwoCycleVertex → TwoCycleVertex → Type
  | zeroToOne : TwoCycleEdge .v0 .v1 | oneToZero : TwoCycleEdge .v1 .v0
private instance instQuiverTwoCycleVertex : Quiver TwoCycleVertex := ⟨TwoCycleEdge⟩
private def twoCycleGame : GraphicalGame (Fin 2) TwoCycleVertex :=
  ⟨fun | ⟨.v0, _⟩ => 0 | ⟨.v1, _⟩ => 1, .v0⟩

/-- Every dead-end vertex defines a terminal outcome, and conversely there exists a finite
two-player DG game with no dead-end terminal vertices whose unique outcome is a two-vertex sink
SCC. -/
theorem exists_multiVertex_sink_outcome.{uι, uV, uE} :
    (∀ {ι : Type uι} {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame ι V) (v : V)
      (hv : IsEmpty (Σ w : V, v ⟶ w)), (G.toOutcomeOfTerminal v hv).IsTerminal) ∧
    ∃ (V : Type) (_ : Fintype V) (_ : Quiver.{0} V) (G : GraphicalGame (Fin 2) V),
      Fintype.card V = 2 ∧ G.terminals = ∅ ∧
      (∃ ω : G.Outcome, (∀ ω' : G.Outcome, ω' = ω) ∧ ω.IsTerminal ∧
        ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ v₁ ∈ ω.1.carrier ∧ v₂ ∈ ω.1.carrier) := by
  refine ⟨fun G v hv ↦ G.toOutcomeOfTerminal_isTerminal v hv, TwoCycleVertex,
    instFintypeTwoCycleVertex, instQuiverTwoCycleVertex, twoCycleGame, rfl, ?_, ?_⟩
  · ext v; rw [twoCycleGame.mem_terminals_iff]
    cases v <;> simp only [Set.mem_empty_iff_false, iff_false, not_isEmpty_iff] <;>
      [exact ⟨⟨.v1, .zeroToOne⟩⟩; exact ⟨⟨.v0, .oneToZero⟩⟩]
  · have hscc : twoCycleGame.toDigraph.toSCC .v0 = twoCycleGame.toDigraph.toSCC .v1 :=
      Digraph.toSCC_eq_iff.mpr ⟨.single (twoCycleGame.toDigraph_adj.mpr ⟨.zeroToOne⟩),
        .single (twoCycleGame.toDigraph_adj.mpr ⟨.oneToZero⟩)⟩
    have hsink : (twoCycleGame.toDigraph.toSCC .v0).IsSink :=
      Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ w _ ↦ by cases w; exacts [rfl, hscc.symm]
    refine ⟨twoCycleGame.toOutcomeOfIsSink _ hsink, fun ω' ↦ Subtype.ext ?_,
      twoCycleGame.toOutcomeOfIsSink_isTerminal _ hsink, .v0, .v1, by decide,
      by rw [Digraph.SCC.mem_carrier, twoCycleGame.toOutcomeOfIsSink_val],
      by rw [Digraph.SCC.mem_carrier, twoCycleGame.toOutcomeOfIsSink_val, hscc]⟩
    obtain ⟨v, hv⟩ := twoCycleGame.toDigraph.toSCC_surjective ω'.1
    rw [twoCycleGame.toOutcomeOfIsSink_val]; cases v; exacts [hv.symm, hv.symm.trans hscc.symm]

/-- Three positions `s` (initial), `v₀`, and `v₁` (two-vertex sink cycle) of the Remark 1
sink-contraction witness game. -/
inductive SinkContractWitnessVertex : Type | s | v₀ | v₁ deriving DecidableEq, Repr

/-- `Fintype` instance on `SinkContractWitnessVertex`. -/
instance instFintypeSinkContractWitnessVertex : Fintype SinkContractWitnessVertex :=
  ⟨{.s, .v₀, .v₁}, fun x ↦ by cases x <;> simp⟩

/-- Three directed arcs `s → v₀`, `v₀ → v₁`, and `v₁ → v₀` of `sinkContractWitnessGame`. -/
inductive SinkContractWitnessEdge :
    SinkContractWitnessVertex → SinkContractWitnessVertex → Type
  | sv0 : SinkContractWitnessEdge .s .v₀
  | v01 : SinkContractWitnessEdge .v₀ .v₁
  | v10 : SinkContractWitnessEdge .v₁ .v₀
  deriving DecidableEq, Repr

/-- Quiver instance on `SinkContractWitnessVertex`. -/
instance instQuiverSinkContractWitnessVertex : Quiver SinkContractWitnessVertex :=
  ⟨SinkContractWitnessEdge⟩

/-- Three-vertex two-player DG game `s → v₀ ↔ v₁` with `terminals = ∅` and initial position `s`
outside the unique sink SCC `{v₀, v₁}`. -/
def sinkContractWitnessGame : GraphicalGame (Fin 2) SinkContractWitnessVertex where
  playerOf | ⟨.s, _⟩ => 0 | ⟨.v₀, _⟩ => 0 | ⟨.v₁, _⟩ => 1
  init := .s

/-- Non-vacuity witness for Remark 1 (`remark1_sink_contraction`): `sinkContractWitnessGame` has
`terminals = ∅`, and `remark1_sink_contraction` yields sink SCC `S = {.v₀, .v₁}` with
`init ∉ S.carrier` and `.v₀ ∈ S.carrier \ terminals`, so contracting `S` yields dead-end `.sink`
and strictly decreases `nonTerminalCount` and `playOnceMeasure`. -/
theorem remark1_sink_contraction_witness :
    sinkContractWitnessGame.terminals = ∅ ∧
    ∃ (S : sinkContractWitnessGame.toDigraph.SCC)
      (hinit : sinkContractWitnessGame.init ∉ S.carrier),
      S.IsSink ∧ S.carrier = {.v₀, .v₁} ∧
      SinkContractWitnessVertex.v₀ ∈ S.carrier ∧
      SinkContractWitnessVertex.v₀ ∉ sinkContractWitnessGame.terminals ∧
      let G' := contractSink sinkContractWitnessGame S hinit
      (ContractSinkVertex.sink : ContractSinkVertex sinkContractWitnessGame S) ∈ G'.terminals ∧
      Nonempty (G'.Outcome ≃ sinkContractWitnessGame.Outcome) ∧
      nonTerminalCount G' < nonTerminalCount sinkContractWitnessGame ∧
      playOnceMeasure G' < playOnceMeasure sinkContractWitnessGame := by
  have hterm : sinkContractWitnessGame.terminals = ∅ := by
    ext v; rw [sinkContractWitnessGame.mem_terminals_iff]
    cases v <;> simp only [Set.mem_empty_iff_false, iff_false, not_isEmpty_iff] <;>
      [exact ⟨⟨.v₀, .sv0⟩⟩; exact ⟨⟨.v₁, .v01⟩⟩; exact ⟨⟨.v₀, .v10⟩⟩]
  obtain ⟨S, hS, _, _, hcon⟩ := remark1_sink_contraction sinkContractWitnessGame
  have hno_s : ∀ x : SinkContractWitnessVertex,
      ReflTransGen sinkContractWitnessGame.toDigraph.Adj x .s → x = .s := fun x hx ↦ by
    induction hx using ReflTransGen.head_induction_on with
    | refl => rfl
    | @head _ _ hab _ ih =>
      obtain ⟨e⟩ := sinkContractWitnessGame.toDigraph_adj.mp hab; cases e <;> cases ih
  have hinit : sinkContractWitnessGame.init ∉ S.carrier := fun hs ↦ by
    have hv₀ : SinkContractWitnessVertex.v₀ ∈ S.carrier :=
      hS.mem_carrier_of_adj hs (sinkContractWitnessGame.toDigraph_adj.mpr ⟨.sv0⟩)
    cases hno_s .v₀ (Digraph.SCC.reflTransGen_of_mem_carrier hv₀ hs)
  have hscc01 : sinkContractWitnessGame.toDigraph.toSCC .v₀ =
      sinkContractWitnessGame.toDigraph.toSCC .v₁ :=
    Digraph.toSCC_eq_iff.mpr ⟨.single (sinkContractWitnessGame.toDigraph_adj.mpr ⟨.v01⟩),
      .single (sinkContractWitnessGame.toDigraph_adj.mpr ⟨.v10⟩)⟩
  have hv₀_mem : SinkContractWitnessVertex.v₀ ∈ S.carrier := by
    obtain ⟨w, hw⟩ := S.carrier_nonempty
    cases w with | s => exact (hinit hw).elim | v₀ => exact hw | v₁ => exact hscc01.trans hw
  have hcar : S.carrier = {.v₀, .v₁} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x with
    | s => exact ⟨fun hs ↦ (hinit hs).elim, by rintro (h | h) <;> cases h⟩
    | v₀ => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hv₀_mem⟩
    | v₁ => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hscc01.symm.trans hv₀_mem⟩
  have hv₀_nt : SinkContractWitnessVertex.v₀ ∉ sinkContractWitnessGame.terminals := by simp [hterm]
  obtain ⟨hsink, heqv, hnt_lt, hmeas_lt⟩ := hcon hinit hv₀_mem hv₀_nt
  exact ⟨hterm, S, hinit, hS, hcar, hv₀_mem, hv₀_nt, hsink, heqv, hnt_lt, hmeas_lt⟩

/-! ### 2. Tie-Breaking, Perturbation Stability, Rank `0`, Conjectures & Erratum -/

private theorem finite_strategy {ι V : Type*} [Quiver V] [Finite V]
    [∀ u v : V, Finite (u ⟶ v)] (G : GraphicalGame ι V) (i : ι) : Finite (G.Strategy i) :=
  let _ (v : {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i}) :
      Finite (Σ' w : V, v.1.1 ⟶ w) := Finite.of_equiv (Σ w : V, v.1.1 ⟶ w)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  inferInstance

/-- Tie-breaking refinement, characterization of real-payoff vs. preference Nash-solvability,
arbitrarily small tie-free perturbations preserving NE-freeness, openness of NE-freeness, and
preservation of Nash-solvability under cyclic-outcome merging for finite DG games. -/
theorem graphicalGame_tieBreaking_and_perturbation {ι V : Type*} [Quiver V]
    [Finite ι] [DecidableEq ι] [Fintype V] [∀ u v : V, Finite (u ⟶ v)]
    (G : GraphicalGame ι V) :
    (∀ (base : LinearOrder G.Outcome) (u : ι → G.Outcome → ℝ) (x : G.StrategyProfile),
      IsNashEquilibriumPref G.normalForm (fun i ↦ tieBreakLinearOrder base (u i)) x →
        IsNashEquilibrium (fun i y ↦ u i (G.normalForm y)) x) ∧
    (IsNashSolvable G.normalForm ↔
      ∀ pref : ι → LinearOrder G.Outcome,
        ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x) ∧
    (∀ (u : ι → G.Outcome → ℝ),
      (∀ x : G.StrategyProfile, ¬ IsNashEquilibrium (fun i y ↦ u i (G.normalForm y)) x) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (u' : ι → G.Outcome → ℝ) (pref : ι → LinearOrder G.Outcome),
          (∀ i ω, |u' i ω - u i ω| < ε) ∧ (∀ i, Function.Injective (u' i)) ∧
          (∀ i ω₁ ω₂, (pref i).lt ω₁ ω₂ ↔ u' i ω₁ < u' i ω₂) ∧
          (∀ x : G.StrategyProfile, ¬ IsNashEquilibrium (fun i y ↦ u' i (G.normalForm y)) x) ∧
          (∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x)) ∧
    (∀ (u : ι → G.Outcome → ℝ),
      (∀ x : G.StrategyProfile, ¬ IsNashEquilibrium (fun i y ↦ u i (G.normalForm y)) x) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ u' : ι → G.Outcome → ℝ,
        (∀ i ω, |u' i ω - u i ω| < δ) →
        ∀ x : G.StrategyProfile, ¬ IsNashEquilibrium (fun i y ↦ u' i (G.normalForm y)) x) ∧
    (IsNashSolvable G.normalForm → IsNashSolvable G.mergedNormalForm) :=
  let _ : ∀ i : ι, Finite (G.Strategy i) := finite_strategy G
  ⟨fun _ _ _ hx ↦ isNashEquilibrium_of_tieBreakLinearOrder hx,
    isNashSolvable_iff_forall_linearOrder G.normalForm,
    fun u hne _ hε ↦ exists_tieFree_perturbation_ne_free G.normalForm u hne hε,
    fun u hne ↦ exists_pos_perturbation_ne_free G.normalForm u hne,
    isNashSolvable_mergedNormalForm_of_isNashSolvable⟩

/-- Merging outcomes arbitrarily via any map `φ : G.Outcome → Ω'` preserves Nash-solvability
(`main.tex:274–275`). -/
theorem isNashSolvable_arbitrary_merge {ι V Ω' : Type*} [Quiver V] [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) (φ : G.Outcome → Ω') (hsol : IsNashSolvable G.normalForm) :
    IsNashSolvable (φ ∘ G.normalForm) :=
  isNashSolvable_map_outcomes φ hsol

/-- Condition `(C_0)` holds if and only if every player has rank `0`. -/
theorem conditionC0_iff_playerRank_zero {ι V : Type*} [Quiver V] [Finite V]
    (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) :
    G.ConditionC0 pref ↔ ∀ i : ι, G.playerRank pref i = 0 :=
  G.conditionC0_iff_forall_playerRank_eq_zero pref

/-- Three positions `p0`, `p1`, and terminal `term` of `playOnceCycleGame`. -/
inductive PlayOnceCyclePos : Type | p0 | p1 | term deriving DecidableEq

/-- `Fintype` instance on `PlayOnceCyclePos`. -/
instance instFintypePlayOnceCyclePos : Fintype PlayOnceCyclePos :=
  ⟨{.p0, .p1, .term}, fun x ↦ by cases x <;> simp⟩

/-- Three directed arcs `p0 → p1`, `p1 → p0`, and `p1 → term` of `playOnceCycleGame`. -/
inductive PlayOnceCycleEdge : PlayOnceCyclePos → PlayOnceCyclePos → Type
  | toP1 : PlayOnceCycleEdge .p0 .p1 | toP0 : PlayOnceCycleEdge .p1 .p0
  | toTerm : PlayOnceCycleEdge .p1 .term

/-- Quiver instance on `PlayOnceCyclePos`. -/
instance instQuiverPlayOnceCyclePos : Quiver PlayOnceCyclePos := ⟨PlayOnceCycleEdge⟩

/-- Two-player strictly play-once DG game with a 2-cycle `p0 ↔ p1` and exit `p1 → term`. -/
def playOnceCycleGame : GraphicalGame (Fin 2) PlayOnceCyclePos where
  playerOf
    | ⟨.p0, _⟩ => 0 | ⟨.p1, _⟩ => 1
    | ⟨.term, h⟩ => False.elim (by rcases h with ⟨_, e⟩; cases e)
  init := .p0

/-- `playOnceCycleGame` is strictly play-once: each player in `Fin 2` controls a unique
position (`0` controls `.p0` and `1` controls `.p1`). -/
theorem playOnceCycleGame_isStrictPlayOnce : playOnceCycleGame.IsStrictPlayOnce := by
  rw [isStrictPlayOnce_iff]; intro i
  have huniq : ∀ (v : PlayOnceCyclePos) (j : Fin 2), playOnceCycleGame.owner v = some j →
      (j = 0 ∧ v = .p0) ∨ (j = 1 ∧ v = .p1) := by
    intro v j hv; obtain ⟨⟨_, e⟩, hpv⟩ := playOnceCycleGame.owner_eq_some_iff.mp hv
    cases e with
    | toP1 => exact .inl ⟨hpv.symm, rfl⟩
    | toP0 | toTerm => exact .inr ⟨hpv.symm, rfl⟩
  fin_cases i
  · refine ⟨.p0, playOnceCycleGame.owner_of_nonempty ⟨⟨.p1, .toP1⟩⟩, fun v hv ↦ ?_⟩
    rcases huniq v 0 hv with ⟨_, rfl⟩ | ⟨h, _⟩ <;> [rfl; cases h]
  · refine ⟨.p1, playOnceCycleGame.owner_of_nonempty ⟨⟨.p0, .toP0⟩⟩, fun v hv ↦ ?_⟩
    rcases huniq v 1 hv with ⟨h, _⟩ | ⟨_, rfl⟩ <;> [cases h; rfl]

section StrictPlayOnceEquivalence
universe uι uV uE

@[reducible]
private def PadDummy (ι : Type uι) (V : Type uV) [Quiver.{uE} V] (G : GraphicalGame ι V) :
    Type uV :=
  ULift.{uV} (Fin (Nat.card {i : ι // ∀ v : V, G.owner v ≠ some i}))

private noncomputable def padDummyEquiv {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) :
    {i : ι // ∀ v : V, G.owner v ≠ some i} ≃ PadDummy ι V G :=
  (Finite.equivFin {i : ι // ∀ v : V, G.owner v ≠ some i}).trans Equiv.ulift.symm

private def PadHom {ι : Type uι} {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame ι V) :
    V ⊕ PadDummy ι V G → V ⊕ PadDummy ι V G → Type uE
  | .inl x, .inl y => x ⟶ y
  | .inr d₁, .inr d₂ => ULift.{uE} (PLift (d₁ = d₂))
  | _, _ => PEmpty.{uE + 1}

@[instance_reducible]
private def padQuiver {ι : Type uι} {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame ι V) :
    Quiver.{uE} (V ⊕ PadDummy ι V G) :=
  ⟨PadHom G⟩

private theorem pad_inl_out_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (v : V) :
    (let _ := padQuiver G; Nonempty (Σ y : V ⊕ PadDummy ι V G, Sum.inl v ⟶ y)) ↔
      Nonempty (Σ w : V, v ⟶ w) := by
  let _ := padQuiver G
  refine ⟨fun ⟨⟨y, e⟩⟩ ↦ ?_, fun ⟨⟨w, e⟩⟩ ↦ ⟨⟨.inl w, e⟩⟩⟩
  rcases y with w | d
  · exact ⟨⟨w, e⟩⟩
  · exact PEmpty.elim e

private noncomputable def padGame {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) :
    let _ := padQuiver G
    GraphicalGame ι (V ⊕ PadDummy ι V G) :=
  let _ := padQuiver G
  { playerOf := fun ⟨x, hx⟩ ↦ match x with
      | .inl v => G.playerOf ⟨v, (pad_inl_out_iff G v).mp hx⟩
      | .inr d => ((padDummyEquiv G).symm d).1
    init := .inl G.init }

private theorem padGame_owner_inl {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (v : V) :
    (let _ := padQuiver G; (padGame G).owner (.inl v)) = G.owner v := by
  let _ := padQuiver G
  by_cases h : Nonempty (Σ w : V, v ⟶ w)
  · rw [(padGame G).owner_of_nonempty ((pad_inl_out_iff G v).mpr h), G.owner_of_nonempty h]; rfl
  · have hemp : IsEmpty (Σ w : V, v ⟶ w) := not_nonempty_iff.mp h
    have hemp' : IsEmpty (Σ y : V ⊕ PadDummy ι V G, Sum.inl v ⟶ y) :=
      ⟨fun ⟨y, e⟩ ↦ match y, e with | .inl w, e' => h ⟨⟨w, e'⟩⟩ | .inr _, e' => PEmpty.elim e'⟩
    rw [(padGame G).owner_of_isEmpty hemp', G.owner_of_isEmpty hemp]

private theorem padGame_owner_inr {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (d : PadDummy ι V G) :
    (let _ := padQuiver G; (padGame G).owner (.inr d)) =
      some ((padDummyEquiv G).symm d).1 := by
  let _ := padQuiver G
  rw [(padGame G).owner_of_nonempty ⟨⟨.inr d, ULift.up (PLift.up rfl)⟩⟩]; rfl

private theorem padGame_isStrictPlayOnce {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (hpo : G.IsPlayOnce) :
    let _ := padQuiver G
    (padGame G).IsStrictPlayOnce := by
  let _ := padQuiver G; rw [isStrictPlayOnce_iff]; intro i
  by_cases hex : ∃ v : V, G.owner v = some i
  · obtain ⟨v₀, hv₀⟩ := hex
    refine ⟨.inl v₀, (padGame_owner_inl G v₀).trans hv₀, fun x hx ↦ ?_⟩
    rcases x with v | d
    · rw [padGame_owner_inl] at hx
      exact congrArg Sum.inl (congrArg Subtype.val (@Subsingleton.elim _
        ((G.isPlayOnce_iff_subsingleton_owner.mp hpo) i) ⟨v, hx⟩ ⟨v₀, hv₀⟩))
    · rw [padGame_owner_inr, Option.some.injEq] at hx
      exact False.elim (((padDummyEquiv G).symm d).2 v₀ (hv₀.trans (congrArg some hx.symm)))
  · push Not at hex
    let d₀ := padDummyEquiv G ⟨i, hex⟩
    have hd₀ : (padGame G).owner (.inr d₀) = some i := by
      rw [padGame_owner_inr, (padDummyEquiv G).symm_apply_apply]
    refine ⟨.inr d₀, hd₀, fun x hx ↦ ?_⟩
    rcases x with v | d
    · rw [padGame_owner_inl] at hx; exact False.elim (hex v hx)
    · rw [padGame_owner_inr, Option.some.injEq] at hx
      exact congrArg Sum.inr ((Equiv.symm_apply_eq (padDummyEquiv G)).mp (Subtype.ext hx))

private noncomputable def padProjStrategy {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (x' : let _ := padQuiver G; (padGame G).StrategyProfile) :
    G.StrategyProfile :=
  let _ := padQuiver G
  fun i v ↦ match x' i ⟨⟨.inl v.1.1, (pad_inl_out_iff G v.1.1).mpr v.1.2⟩, v.2⟩ with
    | ⟨.inl w, e⟩ => ⟨w, e⟩
    | ⟨.inr _, e⟩ => PEmpty.elim e

private theorem padGame_step_inl {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (x' : let _ := padQuiver G; (padGame G).StrategyProfile) (v : V) :
    (let _ := padQuiver G; (padGame G).step x' (.inl v)) =
      Sum.inl (G.step (padProjStrategy G x') v) := by
  let _ := padQuiver G
  by_cases h : Nonempty (Σ w : V, v ⟶ w)
  · rw [(padGame G).step_of_nonempty x' ((pad_inl_out_iff G v).mpr h),
      G.step_of_nonempty (padProjStrategy G x') h]
    have hEq : x' ((padGame G).playerOf ⟨.inl v, (pad_inl_out_iff G v).mpr h⟩)
        ⟨⟨.inl v, (pad_inl_out_iff G v).mpr h⟩, rfl⟩ =
        x' (G.playerOf ⟨v, h⟩) ⟨⟨.inl v, (pad_inl_out_iff G v).mpr h⟩, rfl⟩ := rfl
    dsimp only [padProjStrategy]; rw [← hEq]
    rcases x' ((padGame G).playerOf ⟨.inl v, (pad_inl_out_iff G v).mpr h⟩)
      ⟨⟨.inl v, (pad_inl_out_iff G v).mpr h⟩, rfl⟩ with ⟨y, e⟩
    rcases y with w | d
    · rfl
    · exact PEmpty.elim e
  · have hemp : IsEmpty (Σ w : V, v ⟶ w) := not_nonempty_iff.mp h
    have hemp' : IsEmpty (Σ y : V ⊕ PadDummy ι V G, Sum.inl v ⟶ y) :=
      ⟨fun ⟨y, e⟩ ↦ match y, e with | .inl w, e' => h ⟨⟨w, e'⟩⟩ | .inr _, e' => PEmpty.elim e'⟩
    rw [(padGame G).step_of_isEmpty x' hemp', G.step_of_isEmpty (padProjStrategy G x') hemp]

private theorem padGame_play_eq {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (x' : let _ := padQuiver G; (padGame G).StrategyProfile) (t : ℕ) :
    (let _ := padQuiver G; (padGame G).play x' t) =
      Sum.inl (G.play (padProjStrategy G x') t) := by
  dsimp only; let _ := padQuiver G
  induction t with
  | zero => rw [(padGame G).play_zero, G.play_zero]; rfl
  | succ t ih => rw [(padGame G).play_succ, ih, padGame_step_inl, G.play_succ]

private theorem padGame_rtg_inl_iff {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (u : V) (y : V ⊕ PadDummy ι V G) :
    (let _ := padQuiver G; ReflTransGen (padGame G).toDigraph.Adj (.inl u) y) ↔
      ∃ v : V, y = .inl v ∧ ReflTransGen G.toDigraph.Adj u v := by
  let _ := padQuiver G; refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact ⟨u, rfl, .refl⟩
    | @tail _ c _ hbc ih =>
      obtain ⟨v, rfl, huv⟩ := ih; obtain ⟨e⟩ := (padGame G).toDigraph_adj.mp hbc
      rcases c with w | d
      · exact ⟨w, rfl, huv.tail (G.toDigraph_adj.mpr ⟨e⟩)⟩
      · exact PEmpty.elim e
  · rintro ⟨v, rfl, h⟩; induction h with
    | refl => exact .refl
    | tail _ hab ih =>
      exact ih.tail ((padGame G).toDigraph_adj.mpr (G.toDigraph_adj.mp hab))

private theorem padGame_scc_inl_iff {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (u v : V) :
    (let _ := padQuiver G; (padGame G).toDigraph.toSCC (.inl u) =
      (padGame G).toDigraph.toSCC (.inl v)) ↔ G.toDigraph.toSCC u = G.toDigraph.toSCC v := by
  let _ := padQuiver G; simp only [Digraph.toSCC_eq_iff, padGame_rtg_inl_iff]
  exact ⟨fun ⟨⟨_, h₁, a⟩, ⟨_, h₂, b⟩⟩ ↦ ⟨Sum.inl.inj h₁ ▸ a, Sum.inl.inj h₂ ▸ b⟩,
    fun ⟨a, b⟩ ↦ ⟨⟨v, rfl, a⟩, ⟨u, rfl, b⟩⟩⟩

private theorem padGame_isTransient_inl_iff {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (u : V) :
    (let _ := padQuiver G; (padGame G).IsTransientSCC ((padGame G).toDigraph.toSCC (.inl u))) ↔
      G.IsTransientSCC (G.toDigraph.toSCC u) := by
  let _ := padQuiver G; rw [isTransientSCC_iff, isTransientSCC_iff]
  refine ⟨fun ⟨y, hcar, hne, hnl⟩ ↦ ?_, fun ⟨w, hcar, hne, hnl⟩ ↦ ?_⟩
  · obtain rfl : Sum.inl u = y := Set.mem_singleton_iff.mp
      (hcar ▸ Digraph.SCC.mem_carrier_self (padGame G).toDigraph (.inl u))
    refine ⟨u, Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (Sum.inl.inj
      (Set.mem_singleton_iff.mp (hcar ▸ Digraph.SCC.mem_carrier.mpr
        ((padGame_scc_inl_iff G z u).mpr (Digraph.SCC.mem_carrier.mp hz))))),
      fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ rfl⟩,
      (pad_inl_out_iff G u).mp hne, ⟨fun e ↦ hnl.false e⟩⟩
  · obtain rfl : u = w := Set.mem_singleton_iff.mp
      (hcar ▸ Digraph.SCC.mem_carrier_self G.toDigraph u)
    refine ⟨.inl u, Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ rfl⟩,
      (pad_inl_out_iff G u).mpr hne, ⟨fun e ↦ hnl.false e⟩⟩
    obtain ⟨z, rfl, _⟩ := (padGame_rtg_inl_iff G u y).mp
      (Digraph.SCC.reflTransGen_of_mem_carrier rfl hy)
    exact Set.mem_singleton_iff.mpr (congrArg Sum.inl (Set.mem_singleton_iff.mp
      (hcar ▸ Digraph.SCC.mem_carrier.mpr
        ((padGame_scc_inl_iff G z u).mp (Digraph.SCC.mem_carrier.mp hy)))))

private noncomputable def padOutcomeMap {ι : Type uι} {V : Type uV} [Finite ι] [Fintype V]
    [Quiver.{uE} V] (G : GraphicalGame ι V)
    (ω' : let _ := padQuiver G; (padGame G).Outcome) : G.Outcome := by
  classical
  let _ := padQuiver G
  exact if h : ∃ u : V, Sum.inl u ∈ ω'.1.carrier then
    ⟨G.toDigraph.toSCC h.choose, fun ht ↦ ω'.2
      ((Digraph.SCC.mem_carrier.mp h.choose_spec) ▸ (padGame_isTransient_inl_iff G _).mpr ht)⟩
  else G.normalForm (fun _ ↦ Classical.arbitrary _)

private theorem padOutcomeMap_of_inl_mem {ι : Type uι} {V : Type uV} [Finite ι] [Fintype V]
    [Quiver.{uE} V] (G : GraphicalGame ι V)
    {ω' : let _ := padQuiver G; (padGame G).Outcome} {u : V}
    (hu : let _ := padQuiver G; Sum.inl u ∈ ω'.1.carrier) :
    (padOutcomeMap G ω').1 = G.toDigraph.toSCC u := by
  classical
  let _ := padQuiver G; have h : ∃ w : V, Sum.inl w ∈ ω'.1.carrier := ⟨u, hu⟩
  dsimp only [padOutcomeMap]; rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (padGame_scc_inl_iff G h.choose u).mp
    ((Digraph.SCC.mem_carrier.mp h.choose_spec).trans (Digraph.SCC.mem_carrier.mp hu).symm)

private noncomputable def padLiftStrategy {ι : Type uι} {V : Type uV} [Finite ι] [Quiver.{uE} V]
    (G : GraphicalGame ι V) (i : ι) (y : G.Strategy i) :
    let _ := padQuiver G
    (padGame G).Strategy i :=
  let _ := padQuiver G
  fun x ↦ match x with
  | ⟨⟨.inl v, hv⟩, hp⟩ =>
    let m := y ⟨⟨v, (pad_inl_out_iff G v).mp hv⟩, hp⟩; ⟨.inl m.1, m.2⟩
  | ⟨⟨.inr d, _⟩, _⟩ => ⟨.inr d, ULift.up (PLift.up rfl)⟩

private theorem padProjStrategy_update {ι : Type uι} {V : Type uV} [Finite ι] [DecidableEq ι]
    [Quiver.{uE} V] (G : GraphicalGame ι V)
    (x' : let _ := padQuiver G; (padGame G).StrategyProfile) (i : ι) (y : G.Strategy i) :
    padProjStrategy G (Function.update x' i (padLiftStrategy G i y)) =
      Function.update (padProjStrategy G x') i y := by
  let _ := padQuiver G; funext j v; by_cases hj : j = i
  · subst hj; simp only [padProjStrategy, Function.update_self, padLiftStrategy]
  · simp only [padProjStrategy, Function.update_of_ne hj]

/-- `PlayOnceNashSolvableConjecture` is equivalent to its restriction to strictly play-once finite
DG games (`IsStrictPlayOnce`), obtained by adjoining dummy self-loop vertices for players who
control no positions in `G`. -/
theorem playOnceNashSolvableConjecture_iff_strict :
    PlayOnceNashSolvableConjecture.{uι, uV, uE} ↔
      ∀ (ι : Type uι) (V : Type uV) [Fintype ι] [DecidableEq ι] [Fintype V] [Quiver.{uE} V]
        (G : GraphicalGame ι V), G.IsStrictPlayOnce → IsNashSolvable G.normalForm := by
  rw [playOnceNashSolvableConjecture_iff]
  refine ⟨fun h ι V _ _ _ _ G hstrict ↦ h ι V G hstrict.isPlayOnce,
    fun hstrict ι V _ _ _ _ G hpo ↦ ?_⟩
  classical
  let _ : Quiver.{uE} (V ⊕ PadDummy ι V G) := padQuiver G
  let G' := padGame G
  have hsol' : IsNashSolvable G'.normalForm :=
    hstrict ι (V ⊕ PadDummy ι V G) G' (padGame_isStrictPlayOnce G hpo)
  have hplay_inl : ∀ (x' : G'.StrategyProfile) (t : ℕ),
      G'.play x' t ∈ Sum.inl '' (Set.univ : Set V) := fun x' t ↦
    ⟨G.play (padProjStrategy G x') t, Set.mem_univ _, (padGame_play_eq G x' t).symm⟩
  have hnf_eq : ∀ x' : G'.StrategyProfile,
      padOutcomeMap G (G'.normalForm x') = G.normalForm (padProjStrategy G x') := fun x' ↦ by
    obtain ⟨w, _, hw⟩ := hplay_inl x' (Fintype.card (V ⊕ PadDummy ι V G))
    have hmem : Sum.inl w ∈ (G'.normalForm x').1.carrier := by
      rw [Digraph.SCC.mem_carrier, G'.normalForm_val, hw]
    apply Subtype.ext; rw [padOutcomeMap_of_inl_mem G hmem, G.normalForm_val]
    rw [Sum.inl.inj (hw.trans (padGame_play_eq G x' _))]
    exact G.toSCC_play_eq_of_le (padProjStrategy G x')
      (Fintype.card_le_of_injective Sum.inl Sum.inl_injective)
  rw [isNashSolvable_iff]; intro u
  obtain ⟨x', hx'⟩ := (isNashSolvable_iff.mp hsol') (fun i ω' ↦ u i (padOutcomeMap G ω'))
  refine ⟨padProjStrategy G x', isNashEquilibrium_iff.mpr fun i y ↦ ?_⟩
  have hdev := (isNashEquilibrium_iff.mp hx') i (padLiftStrategy G i y)
  rwa [hnf_eq, hnf_eq, padProjStrategy_update] at hdev

end StrictPlayOnceEquivalence

/-- The five canonical conjecture implications, universe-polymorphic refutation of Catch-22, and
witnesses separating `IsPlayOnce ∧ ConditionC0` from `IsPlayOnce ∨ ConditionC0`. -/
theorem conjecture_implications_and_disjunction.{uι, uV, uE} :
    (Catch22Conjecture.{uι, uV, uE} → ConjectureC22Merged.{uι, uV, uE}) ∧
    (ConjectureC22Merged.{uι, uV, uE} → ConjectureC22UniqueCyclic.{uι, uV, uE}) ∧
    (ConjectureC22Merged.{uι, uV, uE} → ConjectureC0Merged.{uι, uV, uE}) ∧
    (Catch22Conjecture.{uι, uV, uE} → ConjectureC0.{uι, uV, uE}) ∧
    (ConjectureC0.{uι, uV, uE} → ConjectureC0Merged.{uι, uV, uE}) ∧
    ¬ Catch22Conjecture.{uι, uV, uE} ∧
    (∃ (V : Type) (_ : Fintype V) (_ : Quiver.{0} V)
        (G : GraphicalGame (Fin 2) V) (pref : Fin 2 → LinearOrder G.Outcome),
      G.IsPlayOnce ∧ ¬ G.ConditionC0 pref) ∧
    (∃ (G : GraphicalGame (Fin 3) MainVertex) (pref : Fin 3 → LinearOrder G.Outcome),
      ¬ G.IsPlayOnce ∧ G.ConditionC0 pref ∧ (∃ c : G.Outcome, c.IsInner)) := by
  refine ⟨Catch22Conjecture.conjectureC22Merged, ConjectureC22Merged.conjectureC22UniqueCyclic,
    ConjectureC22Merged.conjectureC0Merged, Catch22Conjecture.conjectureC0,
    ConjectureC0.conjectureC0Merged, not_catch22Conjecture_univ.{uι, uV, uE}, ?_, ?_⟩
  · classical
    have hpo : playOnceCycleGame.IsPlayOnce := (GraphicalGame.isPlayOnce_def _).mpr fun _ ↦
      ⟨fun ⟨⟨_, ⟨_, e₁⟩⟩, hpu⟩ ⟨⟨_, ⟨_, e₂⟩⟩, hpv⟩ ↦ by
        cases e₁ <;> cases e₂ <;>
          (first | rfl | exact (Fin.zero_ne_one (hpu.trans hpv.symm)).elim
                 | exact (Fin.zero_ne_one (hpv.trans hpu.symm)).elim)⟩
    let ht_e : IsEmpty (Σ w, PlayOnceCyclePos.term ⟶ w) := ⟨fun ⟨_, e⟩ ↦ nomatch e⟩
    let t := playOnceCycleGame.toOutcomeOfTerminal .term ht_e
    have ht : t.IsTerminal := playOnceCycleGame.toOutcomeOfTerminal_isTerminal .term ht_e
    have hc_nt : ¬ playOnceCycleGame.IsTransientSCC (playOnceCycleGame.toDigraph.toSCC .p0) := by
      rw [GraphicalGame.isTransientSCC_iff]; intro ⟨w, hcar, _, _⟩
      have h1 : PlayOnceCyclePos.p1 ∈ (playOnceCycleGame.toDigraph.toSCC .p0).carrier :=
        Digraph.toSCC_eq_iff.mpr ⟨.single (playOnceCycleGame.toDigraph_adj.mpr ⟨.toP0⟩),
          .single (playOnceCycleGame.toDigraph_adj.mpr ⟨.toP1⟩)⟩
      exact PlayOnceCyclePos.noConfusion ((Set.mem_singleton_iff.mp (hcar ▸
        Digraph.SCC.mem_carrier_self playOnceCycleGame.toDigraph .p0)).trans
        (Set.mem_singleton_iff.mp (hcar ▸ h1)).symm)
    let c : playOnceCycleGame.Outcome := ⟨playOnceCycleGame.toDigraph.toSCC .p0, hc_nt⟩
    have hc_inner : c.IsInner := Outcome.isInner_iff.mpr fun hsink ↦ by
      have hm := hsink.mem_carrier_of_adj (hsink.mem_carrier_of_adj (Digraph.SCC.mem_carrier_self
        playOnceCycleGame.toDigraph .p0) (playOnceCycleGame.toDigraph_adj.mpr ⟨.toP1⟩))
        (playOnceCycleGame.toDigraph_adj.mpr ⟨.toTerm⟩)
      exact (ReflTransGen.cases_head (Digraph.toSCC_eq_iff.mp
        (Digraph.SCC.mem_carrier.mp hm)).1).elim PlayOnceCyclePos.noConfusion
        fun ⟨_, htz, _⟩ ↦ nomatch (playOnceCycleGame.toDigraph_adj.mp htz).some
    have htc : t ≠ c :=
      fun h ↦ playOnceCycleGame.outcome_not_isTerminal_and_isInner c ⟨h ▸ ht, hc_inner⟩
    let _ : Fintype playOnceCycleGame.Outcome := Fintype.ofFinite _
    let pref : Fin 2 → LinearOrder playOnceCycleGame.Outcome := fun _ ↦ tieBreakLinearOrder
      (LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective)
      (fun ω ↦ if ω = c then 1 else 0)
    refine ⟨PlayOnceCyclePos, instFintypePlayOnceCyclePos, instQuiverPlayOnceCyclePos,
      playOnceCycleGame, pref, hpo, fun hc0 ↦ ?_⟩
    have hlt := (tieBreakLinearOrder_lt_iff _ _).mp ((conditionC0_iff.mp hc0) 0 t ht c hc_inner)
    simp only [htc, ↓reduceIte] at hlt; rcases hlt with h | ⟨h, _⟩ <;> linarith
  · classical
    let pref : Fin 3 → LinearOrder mainGame.Outcome :=
      fun i ↦ tieBreakLinearOrder (mainPref i) (fun ω ↦ if ω.IsTerminal then 1 else 0)
    have hnot_po : ¬ mainGame.IsPlayOnce := fun hpo ↦ by
      rw [GraphicalGame.isPlayOnce_def] at hpo
      let _ : Fintype (mainGame.Strategy 0) := Fintype.ofEquiv (Fin 12) mainStratEquiv0.symm
      have hcard12 : Fintype.card (mainGame.Strategy 0) = 12 := card_mainGame_strategy_0 _
      obtain ⟨_, _, hne⟩ := (Fintype.one_lt_card_iff (α := mainGame.Strategy 0)).mp (by omega)
      obtain ⟨v₀, _⟩ := Function.ne_iff.mp hne
      have hinj : Injective (fun s : mainGame.Strategy 0 ↦ (s v₀).1) := fun a b he ↦
        funext fun v ↦ by
          rw [(hpo 0).elim v v₀]; rcases h1 : a v₀ with ⟨w₁, ⟨_⟩⟩; rcases h2 : b v₀ with ⟨w₂, ⟨_⟩⟩
          obtain rfl : w₁ = w₂ := (by simpa [h1, h2] using he); rfl
      have := (Fintype.card_le_of_injective _ hinj).trans_eq card_mainVertex; omega
    have hc0 : mainGame.ConditionC0 pref := conditionC0_iff.mpr fun _ _ ha _ hc ↦ by
      rw [tieBreakLinearOrder_lt_iff]; left
      simp only [ha, ↓reduceIte, Outcome.isInner_iff_not_isTerminal.mp hc]; norm_num
    exact ⟨mainGame, pref, hnot_po, hc0, ⟨mainOutcomeEquiv .c1, mainOutcome_c1_isInner⟩⟩

/-- Strict separation between `MergedCatch22Property` and `Catch22Property`: not every finite
DG game satisfying `MergedCatch22Property` satisfies `Catch22Property`, witnessed by `mainGame`.
-/
theorem not_forall_mergedCatch22Property_imp_catch22Property :
    ¬ (∀ G : GraphicalGame (Fin 3) MainVertex, G.MergedCatch22Property → G.Catch22Property) :=
  fun h ↦ not_catch22Property_mainGame (h mainGame mergedCatch22Property_mainGame)

/-- Companion comparison pairing `Catch22Property → MergedCatch22Property` with the refutation
of its converse. -/
theorem catch22Property_mergedCatch22Property_strict :
    (∀ {ι V : Type*} [Quiver V] [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V),
      G.Catch22Property → G.MergedCatch22Property) ∧
    ¬ (∀ G : GraphicalGame (Fin 3) MainVertex, G.MergedCatch22Property → G.Catch22Property) :=
  ⟨fun _ h ↦ h.mergedCatch22Property, not_forall_mergedCatch22Property_imp_catch22Property⟩

/-! ### 3. Symmetric 2-Vertex 4-Parallel-Edge Cycle-Outcome Counterexample (`BGMW11`) -/

/-- Two vertices `s` (controlled by player `0`) and `v` (controlled by player `1`) of the
symmetric four-arc cycle-outcome counterexample. -/
inductive SymCycleVertex : Type | s | v deriving DecidableEq, Repr
instance instFintypeSymCycleVertex : Fintype SymCycleVertex :=
  ⟨{.s, .v}, fun x ↦ by cases x <;> simp⟩

/-- Four parallel directed arcs: two (`Fin 2`) from `s` to `v` and two (`Fin 2`) from `v` to
`s`. -/
inductive SymCycleEdge : SymCycleVertex → SymCycleVertex → Type
  | sv (k : Fin 2) : SymCycleEdge .s .v | vs (k : Fin 2) : SymCycleEdge .v .s
  deriving DecidableEq, Repr
instance instQuiverSymCycleVertex : Quiver SymCycleVertex := ⟨SymCycleEdge⟩

/-- Two-player DG game structure on `SymCycleVertex` starting at `s`. -/
def symCycleGame : GraphicalGame (Fin 2) SymCycleVertex :=
  ⟨fun | ⟨.s, _⟩ => 0 | ⟨.v, _⟩ => 1, .s⟩

/-- `symCycleGame` has a symmetric underlying digraph whose every SCC is a sink, and its
SCC-merged normal form is Nash-solvable. -/
theorem symCycleGame_isSymmetric_and_nashSolvable :
    symCycleGame.toDigraph.IsSymmetric ∧
    (∀ C : symCycleGame.toDigraph.SCC, C.IsSink) ∧ IsNashSolvable symCycleGame.normalForm := by
  have hsymm : symCycleGame.toDigraph.IsSymmetric := fun _ _ hab ↦ by
    rw [symCycleGame.toDigraph_adj] at hab ⊢
    obtain ⟨e⟩ := hab; cases e with | sv k => exact ⟨.vs k⟩ | vs k => exact ⟨.sv k⟩
  exact ⟨hsymm, Digraph.isSink_of_isSymmetric hsymm, symCycleGame.isNashSolvable_two_player⟩

/-- Paper's symmetric DG digraph condition (`main.tex:376–378`): `(u, v)` is a directed edge
whenever `(v, u)` is, unless `u` is a terminal position or `v` is the initial position. -/
def IsSymmetricDG {ι V : Type*} [Quiver V] (G : GraphicalGame ι V) : Prop :=
  ∀ u v : V, G.toDigraph.Adj v u → u ∉ G.terminals → v ≠ G.init → G.toDigraph.Adj u v

/-- Definitional equality for `IsSymmetricDG`. -/
theorem isSymmetricDG_def {ι V : Type*} [Quiver V] (G : GraphicalGame ι V) :
    IsSymmetricDG G =
      (∀ u v : V, G.toDigraph.Adj v u → u ∉ G.terminals → v ≠ G.init → G.toDigraph.Adj u v) := by
  rfl

/-- Logical characterization of `IsSymmetricDG`. -/
@[simp, grind =]
theorem isSymmetricDG_iff {ι V : Type*} [Quiver V] {G : GraphicalGame ι V} :
    IsSymmetricDG G ↔
      ∀ u v : V, G.toDigraph.Adj v u → u ∉ G.terminals → v ≠ G.init → G.toDigraph.Adj u v :=
  Iff.rfl

/-- Any DG game whose underlying digraph is symmetric (`Digraph.IsSymmetric`) satisfies
`IsSymmetricDG`. -/
theorem IsSymmetricDG.of_isSymmetric {ι V : Type*} [Quiver V] {G : GraphicalGame ι V}
    (h : G.toDigraph.IsSymmetric) : IsSymmetricDG G :=
  fun _ _ hvu _ _ ↦ h hvu

/-- `symCycleGame` satisfies the paper's symmetric DG digraph condition `IsSymmetricDG`. -/
theorem isSymmetricDG_symCycleGame : IsSymmetricDG symCycleGame :=
  IsSymmetricDG.of_isSymmetric symCycleGame_isSymmetric_and_nashSolvable.1

/-- Bijection between player `0`'s strategies in `symCycleGame` and `Fin 2`. -/
def symCycleStratEquiv0 : symCycleGame.Strategy 0 ≃ Fin 2 where
  toFun s := match s ⟨⟨.s, ⟨⟨.v, .sv 0⟩⟩⟩, rfl⟩ with | ⟨.v, .sv k⟩ => k
  invFun k | ⟨⟨.s, _⟩, _⟩ => ⟨.v, .sv k⟩ | ⟨⟨.v, _⟩, hp⟩ => False.elim (by cases hp)
  left_inv s := funext fun ⟨⟨u, _⟩, hp⟩ ↦ by cases u with | v => cases hp | s =>
    dsimp only; rcases s ⟨⟨.s, ⟨⟨.v, .sv 0⟩⟩⟩, rfl⟩ with ⟨_, e⟩; cases e; rfl
  right_inv _ := rfl

/-- Bijection between player `1`'s strategies in `symCycleGame` and `Fin 2`. -/
def symCycleStratEquiv1 : symCycleGame.Strategy 1 ≃ Fin 2 where
  toFun s := match s ⟨⟨.v, ⟨⟨.s, .vs 0⟩⟩⟩, rfl⟩ with | ⟨.s, .vs k⟩ => k
  invFun k | ⟨⟨.v, _⟩, _⟩ => ⟨.s, .vs k⟩ | ⟨⟨.s, _⟩, hp⟩ => False.elim (by cases hp)
  left_inv s := funext fun ⟨⟨u, _⟩, hp⟩ ↦ by cases u with | s => cases hp | v =>
    dsimp only; rcases s ⟨⟨.v, ⟨⟨.s, .vs 0⟩⟩⟩, rfl⟩ with ⟨_, e⟩; cases e; rfl
  right_inv _ := rfl

/-- Bijection between `symCycleGame.StrategyProfile` and `Fin 2 → Fin 2`. -/
def symCycleStratEquiv : symCycleGame.StrategyProfile ≃ (Fin 2 → Fin 2) where
  toFun x := finTwoPair (X := fun _ ↦ Fin 2) (symCycleStratEquiv0 (x 0))
    (symCycleStratEquiv1 (x 1))
  invFun p | 0 => symCycleStratEquiv0.symm (p 0) | 1 => symCycleStratEquiv1.symm (p 1)
  left_inv x := funext fun i ↦ by rcases fin2_eq_cases i with rfl | rfl <;> simp
  right_inv p := funext fun i ↦ by rcases fin2_eq_cases i with rfl | rfl <;> simp

@[simp] theorem symCycleStratEquiv_zero (x : symCycleGame.StrategyProfile) :
    symCycleStratEquiv x 0 = symCycleStratEquiv0 (x 0) := finTwoPair_zero (X := fun _ ↦ Fin 2) _ _
@[simp] theorem symCycleStratEquiv_one (x : symCycleGame.StrategyProfile) :
    symCycleStratEquiv x 1 = symCycleStratEquiv1 (x 1) := finTwoPair_one (X := fun _ ↦ Fin 2) _ _
@[simp] theorem symCycleStratEquiv_update_0 (x : symCycleGame.StrategyProfile)
    (y : symCycleGame.Strategy 0) : symCycleStratEquiv (Function.update x 0 y) =
      Function.update (symCycleStratEquiv x) 0 (symCycleStratEquiv0 y) :=
  funext fun i ↦ by rcases fin2_eq_cases i with rfl | rfl <;> simp
@[simp] theorem symCycleStratEquiv_update_1 (x : symCycleGame.StrategyProfile)
    (y : symCycleGame.Strategy 1) : symCycleStratEquiv (Function.update x 1 y) =
      Function.update (symCycleStratEquiv x) 1 (symCycleStratEquiv1 y) :=
  funext fun i ↦ by rcases fin2_eq_cases i with rfl | rfl <;> simp

/-- Cycle-as-outcome game form recording the `(e₀, e₁) : Fin 2 × Fin 2` pair of directed arcs
chosen at `s` and `v`, distinguishing the four distinct 2-cycles. -/
def symCycleForm (x : symCycleGame.StrategyProfile) : Fin 2 × Fin 2 :=
  (symCycleStratEquiv0 (x 0), symCycleStratEquiv1 (x 1))
theorem symCycleForm_def :
    symCycleForm = fun x ↦ (symCycleStratEquiv0 (x 0), symCycleStratEquiv1 (x 1)) := by rfl
@[simp] theorem symCycleForm_apply (x : symCycleGame.StrategyProfile) :
    symCycleForm x = (symCycleStratEquiv0 (x 0), symCycleStratEquiv1 (x 1)) := by rfl

/-- Player `0` owns vertex `s` in `symCycleGame`. -/
@[simp] theorem symCycleGame_playerOf_s (h : Nonempty (Σ w, SymCycleVertex.s ⟶ w)) :
    symCycleGame.playerOf ⟨.s, h⟩ = 0 := by rfl

/-- Player `1` owns vertex `v` in `symCycleGame`. -/
@[simp] theorem symCycleGame_playerOf_v (h : Nonempty (Σ w, SymCycleVertex.v ⟶ w)) :
    symCycleGame.playerOf ⟨.v, h⟩ = 1 := by rfl

/-- The pair `symCycleForm x` records the exact edges selected at `s` and `v`. -/
theorem symCycleForm_edges (x : symCycleGame.StrategyProfile) :
    x 0 ⟨⟨.s, ⟨⟨.v, .sv 0⟩⟩⟩, symCycleGame_playerOf_s _⟩ = ⟨.v, .sv (symCycleForm x).1⟩ ∧
    x 1 ⟨⟨.v, ⟨⟨.s, .vs 0⟩⟩⟩, symCycleGame_playerOf_v _⟩ = ⟨.s, .vs (symCycleForm x).2⟩ := by
  refine ⟨?_, ?_⟩
  · dsimp [symCycleForm, symCycleStratEquiv0]
    rcases x 0 ⟨⟨.s, ⟨⟨.v, .sv 0⟩⟩⟩, symCycleGame_playerOf_s _⟩ with ⟨_, e⟩; cases e; rfl
  · dsimp [symCycleForm, symCycleStratEquiv1]
    rcases x 1 ⟨⟨.v, ⟨⟨.s, .vs 0⟩⟩⟩, symCycleGame_playerOf_v _⟩ with ⟨_, e⟩; cases e; rfl

/-- For every strategy profile `x`, `symCycleGame.play x` alternates with period `2` between `.s`
and `.v`, traversing the 2-cycle `(.sv (symCycleForm x).1, .vs (symCycleForm x).2)`. -/
theorem symCycleGame_play_periodic (x : symCycleGame.StrategyProfile) (t : ℕ) :
    symCycleGame.play x (2 * t) = .s ∧ symCycleGame.play x (2 * t + 1) = .v := by
  have hs : symCycleGame.step x .s = .v := by
    rw [symCycleGame.step_eq_of_playerOf x ⟨⟨.v, .sv 0⟩⟩ (symCycleGame_playerOf_s _)]
    exact congrArg PSigma.fst (symCycleForm_edges x).1
  have hv : symCycleGame.step x .v = .s := by
    rw [symCycleGame.step_eq_of_playerOf x ⟨⟨.s, .vs 0⟩⟩ (symCycleGame_playerOf_v _)]
    exact congrArg PSigma.fst (symCycleForm_edges x).2
  induction t with
  | zero =>
    rw [mul_zero, zero_add, symCycleGame.play_succ, symCycleGame.play_zero]
    exact ⟨rfl, hs⟩
  | succ t ih =>
    have heven : symCycleGame.play x (2 * (t + 1)) = .s := by
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, symCycleGame.play_succ, ih.2, hv]
    have hodd : symCycleGame.play x (2 * (t + 1) + 1) = .v := by
      rw [symCycleGame.play_succ, heven, hs]
    exact ⟨heven, hodd⟩

/-- Under `symCycleStratEquiv`, `symCycleForm` coincides with `freeTwoByTwoGameForm`. -/
theorem symCycleForm_eq_freeTwoByTwoGameForm (x : symCycleGame.StrategyProfile) :
    symCycleForm x = freeTwoByTwoGameForm (symCycleStratEquiv x) := by
  rw [freeTwoByTwoGameForm_apply, symCycleStratEquiv_zero, symCycleStratEquiv_one]; rfl

/-- Treating distinct 2-cycles as distinct outcomes makes `symCycleForm` non-Nash-solvable. -/
theorem not_isNashSolvable_symCycleForm : ¬ IsNashSolvable symCycleForm := fun hsol ↦
  not_isNashSolvable_freeTwoByTwoGameForm <| isNashSolvable_iff.mpr fun u ↦ by
    obtain ⟨x, hx⟩ := (isNashSolvable_iff.mp hsol) u
    refine ⟨symCycleStratEquiv x, isNashEquilibrium_iff.mpr fun i y ↦ ?_⟩
    rcases fin2_eq_cases i with rfl | rfl <;> first
      | simpa [symCycleForm_eq_freeTwoByTwoGameForm] using
          (isNashEquilibrium_iff.mp hx) 0 (symCycleStratEquiv0.symm y)
      | simpa [symCycleForm_eq_freeTwoByTwoGameForm] using
          (isNashEquilibrium_iff.mp hx) 1 (symCycleStratEquiv1.symm y)

/-- The zero-sum diagonal-vs-off-diagonal payoff `u (a, b) := if a = b then 1 else 0` has no pure
saddle point and no pure Nash equilibrium on `symCycleForm`. -/
theorem no_saddlePoint_symCycleForm_diag :
    let u : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = p.2 then 1 else 0
    (∀ x : symCycleGame.StrategyProfile,
      ¬ ((∀ y₀ : symCycleGame.Strategy 0,
            u (symCycleForm (Function.update x 0 y₀)) ≤ u (symCycleForm x)) ∧
         (∀ y₁ : symCycleGame.Strategy 1,
            u (symCycleForm x) ≤ u (symCycleForm (Function.update x 1 y₁))))) ∧
    (∀ x : symCycleGame.StrategyProfile,
      ¬ IsNashEquilibrium (fun i y ↦ (if i = 0 then u else -u) (symCycleForm y)) x) := by
  intro u
  have hsad : ∀ x : symCycleGame.StrategyProfile, ¬ ((∀ y₀, u (symCycleForm
      (Function.update x 0 y₀)) ≤ u (symCycleForm x)) ∧ (∀ y₁, u (symCycleForm x) ≤
      u (symCycleForm (Function.update x 1 y₁)))) := fun x ⟨h0, h1⟩ ↦ by
    rcases fin2_eq_cases (symCycleStratEquiv0 (x 0)) with ha | ha <;>
      rcases fin2_eq_cases (symCycleStratEquiv1 (x 1)) with hb | hb
    · have h' := h1 (symCycleStratEquiv1.symm 1); simp [u, ha, hb] at h'; norm_num at h'
    · have h' := h0 (symCycleStratEquiv0.symm 1); simp [u, ha, hb] at h'; norm_num at h'
    · have h' := h0 (symCycleStratEquiv0.symm 0); simp [u, ha, hb] at h'; norm_num at h'
    · have h' := h1 (symCycleStratEquiv1.symm 0); simp [u, ha, hb] at h'; norm_num at h'
  refine ⟨hsad, fun x hx ↦ hsad x ⟨fun y₀ ↦ (isNashEquilibrium_iff.mp hx) 0 y₀, fun y₁ ↦ ?_⟩⟩
  have h1 := (isNashEquilibrium_iff.mp hx) 1 y₁
  rw [ite_eq_right_iff.mpr (fun h ↦ (Fin.zero_ne_one.symm h).elim)] at h1
  exact neg_le_neg_iff.mp h1

/-! ### 4. Two-Player Solvability (`Theorem 1`) and Three-Player Failure -/

/-- Every finite two-person DG game (`Fintype.card ι = 2`) has a Nash-solvable normal form and
admits a pure stationary Nash equilibrium under every strict preference profile. -/
theorem theorem1_two_player_dg_nash_solvable {ι V : Type*} [Quiver V]
    [Fintype ι] [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V) (hcard : Fintype.card ι = 2) :
    IsNashSolvable G.normalForm ∧ ∀ pref : ι → LinearOrder G.Outcome,
        ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x :=
  ⟨G.isNashSolvable_of_card_two hcard, G.exists_isNashEquilibriumPref_of_card_two hcard⟩

/-- Equivalence of tightness, zero-sum saddle-point solvability, and Nash-solvability for finite
nonempty two-person game forms. -/
theorem two_player_tight_zeroSum_nash_tfae {X : Fin 2 → Type*} {Ω : Type*}
    [Finite (X 0)] [Nonempty (X 0)] [Finite (X 1)] [Nonempty (X 1)] (g : (∀ i : Fin 2, X i) → Ω) :
    List.TFAE
      [IsTightTwo (fun x₀ x₁ ↦ g (finTwoPair x₀ x₁)),
       IsZeroSumSolvableTwo (fun x₀ x₁ ↦ g (finTwoPair x₀ x₁)), IsNashSolvable g] := by
  tfae_have 1 ↔ 2 := isTightTwo_iff_isZeroSumSolvableTwo
  tfae_have 2 ↔ 3 := isZeroSumSolvableTwo_iff_isNashSolvable; tfae_finish

/-- Normal-form tightness, zero-sum solvability, and Nash-solvability for any finite two-player
DG game on `Fin 2`. -/
theorem two_player_dg_tight_and_zeroSum {V : Type*} [Quiver V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) :
    IsTightTwo (fun x₀ x₁ ↦ G.normalForm (finTwoPair x₀ x₁)) ∧
    IsZeroSumSolvableTwo (fun x₀ x₁ ↦ G.normalForm (finTwoPair x₀ x₁)) ∧
    IsNashSolvable G.normalForm :=
  ⟨G.isTightTwo_normalForm, isZeroSumSolvableTwo_of_isNashSolvable G.isNashSolvable_two_player,
   G.isNashSolvable_two_player⟩

/-- Two-player DG Nash-solvability fails for `n = 3 > 2`, witnessed by `mainGame`. -/
theorem not_nashSolvable_three_player_dg : ¬ IsNashSolvable mainGame.normalForm :=
  dgBipolarCNF_mainGame_satisfiable.2

/-! ### 5. Blackmail Equilibrium vs. Backward Induction (`Example 1`) -/

/-- Five positions of the blackmail game: initial `s`, threat `v`, and terminals `t`, `t'`,
`t''`. -/
inductive BlackmailVertex : Type | s | v | t | t' | t'' deriving DecidableEq, Repr
instance instFintypeBlackmailVertex : Fintype BlackmailVertex :=
  ⟨{.s, .v, .t, .t', .t''}, fun x ↦ by cases x <;> simp⟩

/-- Four directed moves `(s, v)`, `(s, t)`, `(v, t')`, `(v, t'')` of the blackmail game. -/
inductive BlackmailEdge : BlackmailVertex → BlackmailVertex → Type
  | sv : BlackmailEdge .s .v | st : BlackmailEdge .s .t
  | vt' : BlackmailEdge .v .t' | vt'' : BlackmailEdge .v .t''
  deriving DecidableEq, Repr
instance instQuiverBlackmailVertex : Quiver BlackmailVertex := ⟨BlackmailEdge⟩

private theorem isEmpty_hom_t : IsEmpty (Σ w, BlackmailVertex.t ⟶ w) := ⟨fun ⟨_, e⟩ ↦ nomatch e⟩
private theorem isEmpty_hom_t' : IsEmpty (Σ w, BlackmailVertex.t' ⟶ w) := ⟨fun ⟨_, e⟩ ↦ nomatch e⟩
private theorem isEmpty_hom_t'' : IsEmpty (Σ w, BlackmailVertex.t'' ⟶ w) :=
  ⟨fun ⟨_, e⟩ ↦ nomatch e⟩

/-- Two-player DG game structure of the blackmail example (`s` controlled by player `0`, `v`
controlled by player `1`, starting at `s`). -/
def blackmailGame : GraphicalGame (Fin 2) BlackmailVertex where
  playerOf
    | ⟨.s, _⟩ => 0 | ⟨.v, _⟩ => 1 | ⟨.t, h⟩ => False.elim (isEmpty_hom_t.elim h.some)
    | ⟨.t', h⟩ => False.elim (isEmpty_hom_t'.elim h.some)
    | ⟨.t'', h⟩ => False.elim (isEmpty_hom_t''.elim h.some)
  init := .s

private def blackmailLayer : BlackmailVertex → ℕ
  | .s => 0 | .v => 1 | .t => 2 | .t' => 3 | .t'' => 4
private theorem blackmail_eq_of_toSCC_eq {a b : BlackmailVertex}
    (h : blackmailGame.toDigraph.toSCC a = blackmailGame.toDigraph.toSCC b) : a = b := by
  have hle : ∀ x y, ReflTransGen blackmailGame.toDigraph.Adj x y →
      blackmailLayer x ≤ blackmailLayer y := fun _ _ hr ↦ by
    induction hr with | refl => exact le_rfl | tail _ hxy ih =>
      obtain ⟨e⟩ := blackmailGame.toDigraph_adj.mp hxy; exact ih.trans (by cases e <;> decide)
  obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp h
  have := le_antisymm (hle a b h1) (hle b a h2); cases a <;> cases b <;> simp_all [blackmailLayer]
private theorem blackmail_trans {u w : BlackmailVertex} (e : u ⟶ w) :
    blackmailGame.IsTransientSCC (blackmailGame.toDigraph.toSCC u) :=
  GraphicalGame.isTransientSCC_iff.mpr ⟨u, Set.ext fun _ ↦
    ⟨blackmail_eq_of_toSCC_eq, fun h ↦ h ▸ rfl⟩, ⟨⟨w, e⟩⟩, ⟨fun l ↦ nomatch l⟩⟩

/-- Symbolic terminal outcomes `.t`, `.t'`, `.t''` of `blackmailGame`. -/
inductive BlackmailOutcome : Type | t | t' | t'' deriving DecidableEq, Repr
private instance instFintypeBlackmailOutcome : Fintype BlackmailOutcome :=
  ⟨{.t, .t', .t''}, fun x ↦ by cases x <;> simp⟩
private def vertexToBlackmailOutcome : BlackmailVertex → BlackmailOutcome
  | .s | .v | .t => .t | .t' => .t' | .t'' => .t''

/-- Bijection between symbolic terminal outcomes `BlackmailOutcome` and
`blackmailGame.Outcome`. -/
noncomputable def blackmailOutcomeEquiv : BlackmailOutcome ≃ blackmailGame.Outcome where
  toFun
    | .t => blackmailGame.toOutcomeOfTerminal .t isEmpty_hom_t
    | .t' => blackmailGame.toOutcomeOfTerminal .t' isEmpty_hom_t'
    | .t'' => blackmailGame.toOutcomeOfTerminal .t'' isEmpty_hom_t''
  invFun ω := Quotient.liftOn ω.1 vertexToBlackmailOutcome fun _ _ h ↦ by
    rw [blackmail_eq_of_toSCC_eq (Digraph.toSCC_eq_iff.mpr
      ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
       Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)]
  left_inv m := by cases m <;> (dsimp only; rw [blackmailGame.toOutcomeOfTerminal_val]; rfl)
  right_inv := fun ⟨C, hnt⟩ ↦ by
    obtain ⟨u, rfl⟩ := blackmailGame.toDigraph.toSCC_surjective C; cases u with
    | s => exact (hnt (blackmail_trans .sv)).elim | v => exact (hnt (blackmail_trans .vt')).elim
    | t | t' | t'' => exact Subtype.ext (blackmailGame.toOutcomeOfTerminal_val _ _)

/-- Symbolic payoff matrix mapping `.t ↦ (2, 3)`, `.t' ↦ (3, 2)`, `.t'' ↦ (1, 1)`. -/
@[expose] def blackmailPayoff0 : Fin 2 → BlackmailOutcome → ℝ
  | 0, .t => 2 | 0, .t' => 3 | 0, .t'' => 1 | 1, .t => 3 | 1, .t' => 2 | 1, .t'' => 1

/-- Real payoff profile on `blackmailGame.Outcome`. -/
noncomputable def blackmailPayoff (i : Fin 2) (ω : blackmailGame.Outcome) : ℝ :=
  blackmailPayoff0 i (blackmailOutcomeEquiv.symm ω)
theorem blackmailPayoff_def :
    blackmailPayoff = fun i ω ↦ blackmailPayoff0 i (blackmailOutcomeEquiv.symm ω) := by rfl
@[simp] theorem blackmailPayoff_apply (i : Fin 2) (m : BlackmailOutcome) :
    blackmailPayoff i (blackmailOutcomeEquiv m) = blackmailPayoff0 i m := by
  simp only [blackmailPayoff, blackmailOutcomeEquiv.symm_apply_apply]

/-- Player `0`'s strategies in `blackmailGame` (`true` for `s → v`, `false` for `s → t`). -/
def blackmailS0 (b : Bool) : blackmailGame.Strategy 0
  | ⟨⟨.s, _⟩, _⟩ => if b then ⟨.v, .sv⟩ else ⟨.t, .st⟩
  | ⟨⟨.v, _⟩, hp⟩ => False.elim (by cases hp)
  | ⟨⟨.t, h⟩, _⟩ | ⟨⟨.t', h⟩, _⟩ | ⟨⟨.t'', h⟩, _⟩ => False.elim (by rcases h with ⟨_, e⟩; cases e)

/-- Player `1`'s strategies in `blackmailGame` (`true` for `v → t'`, `false` for `v → t''`). -/
def blackmailS1 (b : Bool) : blackmailGame.Strategy 1
  | ⟨⟨.v, _⟩, _⟩ => if b then ⟨.t', .vt'⟩ else ⟨.t'', .vt''⟩
  | ⟨⟨.s, _⟩, hp⟩ => False.elim (by cases hp)
  | ⟨⟨.t, h⟩, _⟩ | ⟨⟨.t', h⟩, _⟩ | ⟨⟨.t'', h⟩, _⟩ => False.elim (by rcases h with ⟨_, e⟩; cases e)

private def blackmailStratEquiv0 : blackmailGame.Strategy 0 ≃ Bool where
  toFun s := match s ⟨⟨.s, ⟨⟨.v, .sv⟩⟩⟩, rfl⟩ with | ⟨.v, .sv⟩ => true | ⟨.t, .st⟩ => false
  invFun := blackmailS0
  left_inv s := funext fun ⟨⟨_, ⟨_, e⟩⟩, hp⟩ ↦ by cases e <;> cases hp; all_goals
    (dsimp [blackmailS0]; rcases s ⟨⟨.s, ⟨⟨.v, .sv⟩⟩⟩, rfl⟩ with ⟨_, e'⟩; cases e' <;> rfl)
  right_inv b := by cases b <;> rfl
private def blackmailStratEquiv1 : blackmailGame.Strategy 1 ≃ Bool where
  toFun s := match s ⟨⟨.v, ⟨⟨.t', .vt'⟩⟩⟩, rfl⟩ with
    | ⟨.t', .vt'⟩ => true | ⟨.t'', .vt''⟩ => false
  invFun := blackmailS1
  left_inv s := funext fun ⟨⟨_, ⟨_, e⟩⟩, hp⟩ ↦ by cases e <;> cases hp; all_goals
    (dsimp [blackmailS1]; rcases s ⟨⟨.v, ⟨⟨.t', .vt'⟩⟩⟩, rfl⟩ with ⟨_, e'⟩; cases e' <;> rfl)
  right_inv b := by cases b <;> rfl
private def blackmailStratEquiv : blackmailGame.StrategyProfile ≃ Bool × Bool where
  toFun x := (blackmailStratEquiv0 (x 0), blackmailStratEquiv1 (x 1))
  invFun p := finTwoPair (blackmailStratEquiv0.symm p.1) (blackmailStratEquiv1.symm p.2)
  left_inv x := funext fun i ↦ by rcases fin2_eq_cases i with rfl | rfl <;> simp
  right_inv p := by rcases p with ⟨_, _⟩; simp
private theorem blackmailStratEquiv_update_0 (x : blackmailGame.StrategyProfile)
    (y : blackmailGame.Strategy 0) : blackmailStratEquiv (Function.update x 0 y) =
      (blackmailStratEquiv0 y, (blackmailStratEquiv x).2) := by simp [blackmailStratEquiv]
private theorem blackmailStratEquiv_update_1 (x : blackmailGame.StrategyProfile)
    (y : blackmailGame.Strategy 1) : blackmailStratEquiv (Function.update x 1 y) =
      ((blackmailStratEquiv x).1, blackmailStratEquiv1 y) := by simp [blackmailStratEquiv]

private theorem blackmailGame_normalForm_eq (x : blackmailGame.StrategyProfile) :
    blackmailGame.normalForm x = blackmailOutcomeEquiv (if (blackmailStratEquiv x).1 then
      if (blackmailStratEquiv x).2 then .t' else .t'' else .t) := by
  rcases hxy : blackmailStratEquiv x with ⟨b₀, b₁⟩
  have hx : x = finTwoPair (blackmailS0 b₀) (blackmailS1 b₁) :=
    (blackmailStratEquiv.symm_apply_apply x).symm.trans (congrArg blackmailStratEquiv.symm hxy)
  have hs : blackmailGame.step x .s = if b₀ then .v else .t := by
    rw [blackmailGame.step_eq_of_playerOf x ⟨⟨.v, .sv⟩⟩ (i := 0) rfl, hx, finTwoPair_zero]
    cases b₀ <;> rfl
  have hv : blackmailGame.step x .v = if b₁ then .t' else .t'' := by
    rw [blackmailGame.step_eq_of_playerOf x ⟨⟨.t', .vt'⟩⟩ (i := 1) rfl, hx, finTwoPair_one]
    cases b₁ <;> rfl
  have hterm {w} (hw : IsEmpty (Σ z, w ⟶ z)) {k : ℕ} (hp : blackmailGame.play x k = w) :
      (blackmailGame.normalForm x).1 = (blackmailGame.toOutcomeOfTerminal w hw).1 :=
    (blackmailGame.normalForm_eq_of_terminal x hw hp).trans
      (blackmailGame.toOutcomeOfTerminal_val _ hw).symm
  apply Subtype.ext; cases b₀
  · exact hterm isEmpty_hom_t (by rw [blackmailGame.play_succ, blackmailGame.play_zero]; exact hs)
  · cases b₁ <;> [refine hterm isEmpty_hom_t'' (k := 2) ?_;
      refine hterm isEmpty_hom_t' (k := 2) ?_] <;>
      (rw [blackmailGame.play_succ, blackmailGame.play_succ, blackmailGame.play_zero];
       change blackmailGame.step x (blackmailGame.step x .s) = _; simp [hs, hv])

/-- The standard backward-induction Nash equilibrium `{(s, v), (v, t')}` of `blackmailGame`. -/
def blackmailNEBackward : blackmailGame.StrategyProfile :=
  finTwoPair (blackmailS0 true) (blackmailS1 true)
/-- The blackmail Nash equilibrium `{(s, t), (v, t'')}` of `blackmailGame`. -/
def blackmailNEBlackmail : blackmailGame.StrategyProfile :=
  finTwoPair (blackmailS0 false) (blackmailS1 false)
theorem blackmailNEBackward_def :
    blackmailNEBackward = finTwoPair (blackmailS0 true) (blackmailS1 true) := by rfl
theorem blackmailNEBlackmail_def :
    blackmailNEBlackmail = finTwoPair (blackmailS0 false) (blackmailS1 false) := by rfl

private theorem blackmailStratEquiv_pair (b₀ b₁ : Bool) :
    blackmailStratEquiv (finTwoPair (blackmailS0 b₀) (blackmailS1 b₁)) = (b₀, b₁) := by
  cases b₀ <;> cases b₁ <;> simp [blackmailStratEquiv, blackmailStratEquiv0,
    blackmailStratEquiv1, blackmailS0, blackmailS1, finTwoPair_zero, finTwoPair_one]

theorem blackmailNEBackward_ne_blackmailNEBlackmail :
    blackmailNEBackward ≠ blackmailNEBlackmail := fun h ↦
  Bool.noConfusion (Prod.ext_iff.mp ((blackmailStratEquiv_pair true true).symm.trans
    ((congrArg blackmailStratEquiv h).trans (blackmailStratEquiv_pair false false)))).1

/-- Exact normal-form outcomes and terminal payoffs `(3, 2)` and `(2, 3)` at
`blackmailNEBackward` and `blackmailNEBlackmail`. -/
theorem blackmailNE_payoffs :
    (blackmailGame.normalForm blackmailNEBackward = blackmailOutcomeEquiv .t' ∧
     blackmailPayoff 0 (blackmailGame.normalForm blackmailNEBackward) = 3 ∧
     blackmailPayoff 1 (blackmailGame.normalForm blackmailNEBackward) = 2) ∧
    (blackmailGame.normalForm blackmailNEBlackmail = blackmailOutcomeEquiv .t ∧
     blackmailPayoff 0 (blackmailGame.normalForm blackmailNEBlackmail) = 2 ∧
     blackmailPayoff 1 (blackmailGame.normalForm blackmailNEBlackmail) = 3) := by
  have hnb : blackmailGame.normalForm blackmailNEBackward = blackmailOutcomeEquiv .t' := by
    rw [blackmailGame_normalForm_eq, blackmailNEBackward, blackmailStratEquiv_pair]; rfl
  have hnk : blackmailGame.normalForm blackmailNEBlackmail = blackmailOutcomeEquiv .t := by
    rw [blackmailGame_normalForm_eq, blackmailNEBlackmail, blackmailStratEquiv_pair]; rfl
  refine ⟨⟨hnb, ?_, ?_⟩, ⟨hnk, ?_, ?_⟩⟩ <;> simp only [hnb, hnk, blackmailPayoff_apply] <;> rfl

/-- Exact two-equilibrium characterization of `blackmailGame` under `blackmailPayoff`. -/
theorem blackmailGame_ne_iff (x : blackmailGame.StrategyProfile) :
    IsNashEquilibrium (fun i y ↦ blackmailPayoff i (blackmailGame.normalForm y)) x ↔
      x = blackmailNEBackward ∨ x = blackmailNEBlackmail := by
  rw [isNashEquilibrium_iff, ← blackmailStratEquiv.apply_eq_iff_eq (x := x),
    ← blackmailStratEquiv.apply_eq_iff_eq (x := x), blackmailNEBackward_def,
    blackmailNEBlackmail_def, blackmailStratEquiv_pair, blackmailStratEquiv_pair]
  rcases hxy : blackmailStratEquiv x with ⟨b₀, b₁⟩
  have hnf := blackmailGame_normalForm_eq
  have hs0 : ∀ b, blackmailStratEquiv0 (blackmailS0 b) = b := fun b ↦ by cases b <;> rfl
  cases b₀ <;> cases b₁
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ i y ↦ ?_⟩
    rcases fin2_eq_cases i with rfl | rfl <;> simp only [hnf, hxy, blackmailStratEquiv_update_0,
      blackmailStratEquiv_update_1, blackmailPayoff_apply] <;>
      [cases blackmailStratEquiv0 y; cases blackmailStratEquiv1 y] <;> simp [blackmailPayoff0]
  · refine ⟨fun h ↦ ?_, by rintro (h | h) <;> cases h⟩
    have h' := h 0 (blackmailS0 true); simp only [hnf, hxy, blackmailStratEquiv_update_0, hs0,
      blackmailPayoff_apply, blackmailPayoff0] at h'; norm_num at h'
  · refine ⟨fun h ↦ ?_, by rintro (h | h) <;> cases h⟩
    have h' := h 0 (blackmailS0 false); simp only [hnf, hxy, blackmailStratEquiv_update_0, hs0,
      blackmailPayoff_apply, blackmailPayoff0] at h'; norm_num at h'
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ i y ↦ ?_⟩
    rcases fin2_eq_cases i with rfl | rfl <;> simp only [hnf, hxy, blackmailStratEquiv_update_0,
      blackmailStratEquiv_update_1, blackmailPayoff_apply] <;>
      [cases blackmailStratEquiv0 y; cases blackmailStratEquiv1 y] <;>
      simp [blackmailPayoff0]; norm_num

theorem blackmail_t'_ne_t'' : BlackmailVertex.t' ≠ BlackmailVertex.t'' := by decide
theorem blackmail_v_to_t' : Nonempty (BlackmailVertex.v ⟶ BlackmailVertex.t') := ⟨.vt'⟩
theorem blackmail_t''_mem_terminals : BlackmailVertex.t'' ∈ blackmailGame.terminals :=
  blackmailGame.mem_terminals_iff.mpr isEmpty_hom_t''

private def boMap (a b c : Fin 3) : BlackmailOutcome → Fin 3
  | .t => a | .t' => b | .t'' => c
@[instance_reducible]
private noncomputable def boOrder (a b c : Fin 3) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    LinearOrder blackmailGame.Outcome :=
  transferLinearOrder blackmailOutcomeEquiv.symm
    (LinearOrder.lift' (boMap a b c) fun x y e ↦ by cases x <;> cases y <;> simp_all [boMap])
private theorem boOrder_le {a b c : Fin 3} {h : a ≠ b ∧ a ≠ c ∧ b ≠ c} (x y : BlackmailOutcome) :
    (boOrder a b c h).le (blackmailOutcomeEquiv x) (blackmailOutcomeEquiv y) ↔
      boMap a b c x ≤ boMap a b c y := by
  simp only [transferLinearOrder_le_iff, Equiv.symm_apply_apply]; rfl
private theorem boOrder_lt {a b c : Fin 3} {h : a ≠ b ∧ a ≠ c ∧ b ≠ c} (x y : BlackmailOutcome) :
    (boOrder a b c h).lt (blackmailOutcomeEquiv x) (blackmailOutcomeEquiv y) ↔
      boMap a b c x < boMap a b c y := by
  simp only [transferLinearOrder_lt_iff, Equiv.symm_apply_apply]; rfl

private theorem blackmail_pref_eq_backward {L₀ L₁ : LinearOrder blackmailGame.Outcome}
    (h01 : L₀.lt (blackmailOutcomeEquiv .t) (blackmailOutcomeEquiv .t'))
    (h02 : L₀.lt (blackmailOutcomeEquiv .t) (blackmailOutcomeEquiv .t''))
    (h1 : L₁.lt (blackmailOutcomeEquiv .t'') (blackmailOutcomeEquiv .t'))
    {z : blackmailGame.StrategyProfile} (hz : IsNashEquilibriumPref
      blackmailGame.normalForm (fun i : Fin 2 ↦ if i = 0 then L₀ else L₁) z) :
    z = blackmailNEBackward := by
  rw [isNashEquilibriumPref_iff] at hz; rcases hzb : blackmailStratEquiv z with ⟨b₀, b₁⟩
  cases b₀
  · have h0 := hz 0 (blackmailS0 true); rw [blackmailGame_normalForm_eq,
      blackmailGame_normalForm_eq, blackmailStratEquiv_update_0, hzb] at h0
    cases b₁ <;> exact ((@lt_iff_not_ge _ L₀ _ _).mp (by first | exact h02 | exact h01) h0).elim
  · cases b₁
    · have h1' := hz 1 (blackmailS1 true); rw [blackmailGame_normalForm_eq,
        blackmailGame_normalForm_eq, blackmailStratEquiv_update_1, hzb] at h1'
      exact ((@lt_iff_not_ge _ L₁ _ _).mp h1 h1').elim
    · exact blackmailStratEquiv.injective (hzb.trans (blackmailStratEquiv_pair true true).symm)

private theorem blackmail_deleted_ne_step_s :
    let G' := deleteBadTerminalEdge blackmailGame .v .t' .t'' blackmail_t'_ne_t''
      blackmail_v_to_t'
    let eqv := deleteBadTerminalEdgeOutcomeEquiv blackmailGame blackmail_t''_mem_terminals
      blackmail_t'_ne_t'' blackmail_v_to_t'
    let lift := liftStrategyDeleteBadTerminalEdge blackmailGame .v .t' .t''
      blackmail_t'_ne_t'' blackmail_v_to_t'
    ∀ x' : G'.StrategyProfile,
      IsNashEquilibrium (fun i y ↦ blackmailPayoff i (eqv (G'.normalForm y))) x' →
      (fun j ↦ lift j (x' j)) = blackmailNEBackward ∧ G'.step x' ⟨.s⟩ = ⟨.v⟩ := by
  classical
  intro G' eqv lift x' hx'
  let ord0A := boOrder 0 1 2 (by decide); let ord0B := boOrder 2 1 0 (by decide)
  let ord0C := boOrder 0 2 1 (by decide)
  let mkPref (L₀ : LinearOrder blackmailGame.Outcome) :
      Fin 2 → LinearOrder blackmailGame.Outcome := fun i ↦ if i = 0 then L₀ else ord0B
  let hlift L₀ y' hy' := isNashEquilibriumPref_lift_of_deleteBadTerminalEdge blackmailGame
    (blackmailGame.mem_terminals_iff.mpr isEmpty_hom_t') blackmail_t''_mem_terminals
    blackmail_t'_ne_t'' blackmail_v_to_t'
    (blackmailGame.owner_eq_some_iff.mpr ⟨⟨⟨.t', .vt'⟩⟩, rfl⟩) (mkPref L₀)
    (by change ord0B.le (blackmailOutcomeEquiv .t'') (blackmailOutcomeEquiv .t')
        rw [boOrder_le]; decide) y' hy'
  have hno_AB (y' : G'.StrategyProfile) : ¬ (IsNashEquilibriumPref G'.normalForm (fun i ↦
      transferLinearOrder eqv (mkPref ord0A i)) y' ∧ IsNashEquilibriumPref G'.normalForm (fun i ↦
      transferLinearOrder eqv (mkPref ord0B i)) y') := fun ⟨hyA, hyB⟩ ↦ by
    have hz := hlift ord0B y' hyB
    rw [blackmail_pref_eq_backward (by rw [boOrder_lt]; decide) (by rw [boOrder_lt]; decide)
      (by rw [boOrder_lt]; decide) (hlift ord0A y' hyA)] at hz
    have h0' := (isNashEquilibriumPref_iff.mp hz) 0 (blackmailS0 false)
    rw [blackmailNEBackward_def, blackmailGame_normalForm_eq, blackmailGame_normalForm_eq,
      blackmailStratEquiv_update_0, blackmailStratEquiv_pair] at h0'
    exact (@lt_iff_not_ge _ ord0B _ _).mp (by rw [boOrder_lt]; decide) h0'
  let V' := DeleteArcVertex BlackmailVertex .v .t''
  have hs_ne : Nonempty (Σ w : V', ⟨.s⟩ ⟶ w) := ⟨⟨⟨.v⟩, ⟨.sv, by decide⟩⟩⟩
  have hv_ne : Nonempty (Σ w : V', ⟨.v⟩ ⟶ w) := ⟨⟨⟨.t'⟩, ⟨.vt', by decide⟩⟩⟩
  have hterm_e {w} (hw : IsEmpty (Σ z, w ⟶ z)) : IsEmpty (Σ z : V', ⟨w⟩ ⟶ z) :=
    ⟨fun ⟨_, e⟩ ↦ hw.elim ⟨_, e.1⟩⟩
  have hstep_v (y' : G'.StrategyProfile) : G'.step y' ⟨.v⟩ = ⟨.t'⟩ := by
    rw [G'.step_of_nonempty y' hv_ne]
    rcases y' (G'.playerOf ⟨⟨.v⟩, hv_ne⟩) ⟨⟨⟨.v⟩, hv_ne⟩, rfl⟩ with ⟨⟨w⟩, ⟨e, hnot⟩⟩
    cases e with | vt' => rfl | vt'' => exact (hnot ⟨rfl, rfl⟩).elim
  have hstep_s_cases (y' : G'.StrategyProfile) :
      G'.step y' ⟨.s⟩ = ⟨.v⟩ ∨ G'.step y' ⟨.s⟩ = ⟨.t⟩ := by
    rw [G'.step_of_nonempty y' hs_ne]
    rcases y' (G'.playerOf ⟨⟨.s⟩, hs_ne⟩) ⟨⟨⟨.s⟩, hs_ne⟩, rfl⟩ with ⟨⟨w⟩, ⟨e, _⟩⟩
    cases e with | sv => exact Or.inl rfl | st => exact Or.inr rfl
  have hnf_t (y' : G'.StrategyProfile) {u : BlackmailVertex}
      (hu' : IsEmpty (Σ w : BlackmailVertex, u ⟶ w)) k (hk : G'.play y' k = ⟨u⟩) :
      eqv (G'.normalForm y') = blackmailGame.toOutcomeOfTerminal u hu' :=
    Subtype.ext <| (deleteBadTerminalEdgeOutcomeEquiv_val _ _ _ _ _
      (by rw [Digraph.SCC.mem_carrier, G'.normalForm_eq_of_terminal y' (hterm_e hu') hk])).trans
      (blackmailGame.toOutcomeOfTerminal_val _ hu').symm
  have hconst_term {w} (hw' : IsEmpty (Σ z, w ⟶ z)) t (hp : ∀ y', G'.play y' t = ⟨w⟩) : False :=
    let x'₀ : G'.StrategyProfile := fun _ ↦ Classical.arbitrary _
    let hne L : IsNashEquilibriumPref G'.normalForm (fun i ↦ transferLinearOrder eqv
        (mkPref L i)) x'₀ := isNashEquilibriumPref_iff.mpr fun i _ ↦ by
      rw [transferLinearOrder_le_iff, eqv.injective ((hnf_t _ hw' t (hp _)).trans
        (hnf_t x'₀ hw' t (hp x'₀)).symm)]; exact (mkPref L i).le_refl _
    hno_AB x'₀ ⟨hne ord0A, hne ord0B⟩
  have hinit : G'.init = ⟨.s⟩ := by
    by_contra hne; rcases hiu : G'.init with ⟨u⟩; cases u
    · exact hne hiu
    · exact hconst_term isEmpty_hom_t' 1 fun y' ↦
        (G'.play_succ y' 0).trans (by rw [G'.play_zero, hiu, hstep_v])
    all_goals
      refine hconst_term ?_ 0 fun y' ↦ (G'.play_zero y').trans hiu
      exact ⟨fun ⟨_, e⟩ ↦ nomatch e⟩
  have hnf_s_t (y' : G'.StrategyProfile) (hst : G'.step y' ⟨.s⟩ = ⟨.t⟩) :
      eqv (G'.normalForm y') = blackmailOutcomeEquiv .t :=
    hnf_t y' isEmpty_hom_t 1 (by rw [G'.play_succ, G'.play_zero, hinit, hst])
  have hnf_s_v (y' : G'.StrategyProfile) (hsv : G'.step y' ⟨.s⟩ = ⟨.v⟩) :
      eqv (G'.normalForm y') = blackmailOutcomeEquiv .t' := hnf_t y' isEmpty_hom_t' 2
    (by rw [G'.play_succ, G'.play_succ, G'.play_zero, hinit, hsv, hstep_v])
  have hs0 : G'.playerOf ⟨⟨.s⟩, hs_ne⟩ = 0 := by
    rcases fin2_eq_cases (G'.playerOf ⟨⟨.s⟩, hs_ne⟩) with h0 | h1; · exact h0
    let y't : G'.StrategyProfile := fun _ q ↦ if hq : q.1.1 = ⟨.s⟩ then
      ⟨⟨.t⟩, ⟨by rw [hq]; exact .st, fun h ↦ BlackmailVertex.noConfusion h.2⟩⟩
      else ⟨q.1.2.some.1, q.1.2.some.2⟩
    have hupd0 z₀ : eqv (G'.normalForm (Function.update y't 0 z₀)) = blackmailOutcomeEquiv .t :=
      hnf_s_t _ <| by rw [G'.step_eq_of_playerOf _ hs_ne h1, Function.update_of_ne
        Fin.zero_ne_one.symm]; dsimp only [y't]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
    have hyt_t := Function.update_eq_self 0 y't ▸ hupd0 (y't 0)
    have hne_pref L₀ : IsNashEquilibriumPref G'.normalForm
        (fun i ↦ transferLinearOrder eqv (mkPref L₀ i)) y't :=
      isNashEquilibriumPref_iff.mpr fun i yi ↦ by
        rw [transferLinearOrder_le_iff]; rcases fin2_eq_cases i with rfl | rfl
        · rw [hupd0 yi, hyt_t]; exact L₀.le_refl _
        · rw [hyt_t]; rcases hstep_s_cases (Function.update y't 1 yi) with h | h
          · rw [hnf_s_v _ h]; change ord0B.le _ _; rw [boOrder_le]; decide
          · rw [hnf_s_t _ h]; exact ord0B.le_refl _
    exact False.elim (hno_AB y't ⟨hne_pref ord0A, hne_pref ord0B⟩)
  have hx'_v : G'.step x' ⟨.s⟩ = ⟨.v⟩ := (hstep_s_cases x').elim id fun hst ↦ False.elim <| by
    let z₀ : G'.Strategy 0 := fun q ↦ if hq : q.1.1 = ⟨.s⟩ then
      ⟨⟨.v⟩, ⟨by rw [hq]; exact .sv, fun h ↦ BlackmailVertex.noConfusion h.2⟩⟩ else x' 0 q
    have hzv : G'.step (Function.update x' 0 z₀) ⟨.s⟩ = ⟨.v⟩ := by
      rw [G'.step_eq_of_playerOf _ hs_ne hs0, Function.update_self]
      dsimp only [z₀]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
    have hdev := (isNashEquilibrium_iff.mp hx') 0 z₀
    rw [hnf_s_v _ hzv, hnf_s_t _ hst] at hdev
    simp only [blackmailPayoff_apply, blackmailPayoff0] at hdev; norm_num at hdev
  have hx'_prefC : IsNashEquilibriumPref G'.normalForm
      (fun i ↦ transferLinearOrder eqv (mkPref ord0C i)) x' :=
    isNashEquilibriumPref_iff.mpr fun i yi ↦ by
      rw [transferLinearOrder_le_iff, hnf_s_v x' hx'_v]
      rcases fin2_eq_cases i with rfl | rfl
      · rcases hstep_s_cases (Function.update x' 0 yi) with h | h
        · rw [hnf_s_v _ h]; exact ord0C.le_refl _
        · rw [hnf_s_t _ h]; change ord0C.le _ _; rw [boOrder_le]; decide
      · have h1v : G'.step (Function.update x' 1 yi) ⟨.s⟩ = ⟨.v⟩ := by
          rw [G'.step_eq_of_playerOf _ hs_ne hs0, Function.update_of_ne Fin.zero_ne_one]
          rwa [G'.step_eq_of_playerOf x' hs_ne hs0] at hx'_v
        rw [hnf_s_v _ h1v]; exact ord0B.le_refl _
  exact ⟨blackmail_pref_eq_backward (by rw [boOrder_lt]; decide) (by rw [boOrder_lt]; decide)
    (by rw [boOrder_lt]; decide) (hlift ord0C x' hx'_prefC), hx'_v⟩

/-- Applying `deleteBadTerminalEdge` to delete `(v, t'')` strictly reduces `playOnceMeasure`,
admits a Nash equilibrium in the reduced game, and lifts every reduced-game equilibrium uniquely
to `blackmailNEBackward`, eliminating `blackmailNEBlackmail`. -/
theorem deleteBadTerminalEdge_blackmailGame_unique_ne :
    let G' := deleteBadTerminalEdge blackmailGame .v .t' .t'' blackmail_t'_ne_t''
      blackmail_v_to_t'
    let eqv := deleteBadTerminalEdgeOutcomeEquiv blackmailGame blackmail_t''_mem_terminals
      blackmail_t'_ne_t'' blackmail_v_to_t'
    let lift := liftStrategyDeleteBadTerminalEdge blackmailGame .v .t' .t''
      blackmail_t'_ne_t'' blackmail_v_to_t'
    playOnceMeasure G' < playOnceMeasure blackmailGame ∧
    (∃ x' : G'.StrategyProfile,
      IsNashEquilibrium (fun i y ↦ blackmailPayoff i (eqv (G'.normalForm y))) x') ∧
    (∀ x' : G'.StrategyProfile,
      IsNashEquilibrium (fun i y ↦ blackmailPayoff i (eqv (G'.normalForm y))) x' →
      (fun j ↦ lift j (x' j)) = blackmailNEBackward ∧
      (fun j ↦ lift j (x' j)) ≠ blackmailNEBlackmail) := by
  intro G' eqv _
  refine ⟨playOnceMeasure_deleteBadTerminalEdge_lt blackmailGame blackmail_t'_ne_t''
      blackmail_v_to_t' ⟨.vt''⟩,
    (isNashSolvable_iff.mp G'.isNashSolvable_two_player) (fun i ω' ↦ blackmailPayoff i (eqv ω')),
    fun x' hx' ↦ ?_⟩
  have heq := (blackmail_deleted_ne_step_s x' hx').1
  exact ⟨heq, heq ▸ blackmailNEBackward_ne_blackmailNEBlackmail⟩

/-- After deleting `(v, t'')`, `blackmailGame` admits a unique pure Nash equilibrium strategy
profile, which lifts to `blackmailNEBackward`. -/
theorem blackmailGame_deleted_existsUnique_ne :
    let G' := deleteBadTerminalEdge blackmailGame .v .t' .t'' blackmail_t'_ne_t''
      blackmail_v_to_t'
    let eqv := deleteBadTerminalEdgeOutcomeEquiv blackmailGame blackmail_t''_mem_terminals
      blackmail_t'_ne_t'' blackmail_v_to_t'
    ∃! x' : G'.StrategyProfile,
      IsNashEquilibrium (fun i y ↦ blackmailPayoff i (eqv (G'.normalForm y))) x' := by
  intro G' eqv
  obtain ⟨_, ⟨x', hx'⟩, _⟩ := deleteBadTerminalEdge_blackmailGame_unique_ne
  refine ⟨x', hx', fun y' hy' ↦ funext fun j ↦ funext fun ⟨⟨⟨u⟩, hne'⟩, hp⟩ ↦ ?_⟩
  cases u with
  | s =>
    subst hp
    have hy_v : (y' (G'.playerOf ⟨⟨.s⟩, hne'⟩) ⟨⟨⟨.s⟩, hne'⟩, rfl⟩).1 = ⟨.v⟩ :=
      (G'.step_eq_of_playerOf y' hne' rfl).symm.trans (blackmail_deleted_ne_step_s y' hy').2
    have hx_v : (x' (G'.playerOf ⟨⟨.s⟩, hne'⟩) ⟨⟨⟨.s⟩, hne'⟩, rfl⟩).1 = ⟨.v⟩ :=
      (G'.step_eq_of_playerOf x' hne' rfl).symm.trans (blackmail_deleted_ne_step_s x' hx').2
    rcases hy : y' (G'.playerOf ⟨⟨.s⟩, hne'⟩) ⟨⟨⟨.s⟩, hne'⟩, rfl⟩ with ⟨⟨wy⟩, ⟨ey, py⟩⟩
    rcases hx : x' (G'.playerOf ⟨⟨.s⟩, hne'⟩) ⟨⟨⟨.s⟩, hne'⟩, rfl⟩ with ⟨⟨wx⟩, ⟨ex, px⟩⟩
    rw [hy] at hy_v; rw [hx] at hx_v
    cases ey <;> cases ex <;> simp at hy_v hx_v ⊢
  | v =>
    rcases hy : y' j ⟨⟨⟨.v⟩, hne'⟩, hp⟩ with ⟨⟨wy⟩, ⟨ey, py⟩⟩
    rcases hx : x' j ⟨⟨⟨.v⟩, hne'⟩, hp⟩ with ⟨⟨wx⟩, ⟨ex, px⟩⟩
    cases ey with
    | vt'' => exact (py ⟨rfl, rfl⟩).elim
    | vt' => cases ex with
      | vt'' => exact (px ⟨rfl, rfl⟩).elim
      | vt' => rfl
  | t | t' | t'' => obtain ⟨⟨w⟩, ⟨e, _⟩⟩ := hne'; cases e

end Papers.arxiv_2406_14587

end
