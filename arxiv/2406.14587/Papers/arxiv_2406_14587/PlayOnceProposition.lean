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

public import PaperLib.Optimization.GameTheory.GraphicalGame.RankConditions

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Papers.arxiv_2406_14587.PreTerminalReduction

/-!
# Play-Once Deterministic Graphical Games under Condition `C0`

Formalizes Proposition 1 of Butyrin, Gurvich, Lutsenko, Naumova, and Peskin (`arXiv:2406.14587v2`,
Subsection 3.2): every finite play-once (and strictly play-once) `n`-person
deterministic graphical (DG) game satisfying `ConditionC0` admits a pure Nash equilibrium under
standard Lean axioms, proved via thin-quiver normalization (`toThinGame`), strong induction on
`playOnceMeasure`, and a shortest-terminal-walk strategy in the irreducible base case.

Also establishes the real-payoff corollary (breaking ties against cyclic outcomes) and constructs
a three-player strictly play-once cyclic non-vacuity witness (`playOnceCyclicGame`).

## Source correspondence

- `arXiv:2406.14587v2` (`main.tex`, Subsection 3.2,
  Proposition 1, lines 662–665, 692–733).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory GraphicalGame Relation

section PlayOnceProof

universe uι uV uE

/-! ### 1. Thin-Quiver Normalization (`Quiver.{1}`) -/

@[ext]
private structure ThinVertex (V : Type uV) : Type uV where
  val : V
private instance instQuiverThinVertex (V : Type uV) [Quiver.{uE} V] :
    Quiver.{1} (ThinVertex V) where
  Hom a b := PLift (PLift (Nonempty (a.val ⟶ b.val)))
private instance instFintypeThinVertex (V : Type uV) [Fintype V] : Fintype (ThinVertex V) :=
  Fintype.ofEquiv V ⟨ThinVertex.mk, ThinVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
private theorem thinOut_iff {V : Type uV} [Quiver.{uE} V] (a : ThinVertex V) :
    Nonempty (Σ b : ThinVertex V, a ⟶ b) ↔ Nonempty (Σ w : V, a.val ⟶ w) :=
  ⟨fun ⟨⟨b, ⟨⟨h⟩⟩⟩⟩ ↦ ⟨⟨b.val, h.some⟩⟩, fun ⟨⟨w, e⟩⟩ ↦ ⟨⟨⟨w⟩, ⟨⟨⟨e⟩⟩⟩⟩⟩⟩
private def toThinGame {ι : Type uι} {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame ι V) :
    GraphicalGame ι (ThinVertex V) where
  playerOf := fun ⟨a, h⟩ ↦ G.playerOf ⟨a.val, (thinOut_iff a).mp h⟩
  init := ⟨G.init⟩
private theorem toThinGame_adj_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) {a b : ThinVertex V} :
    (toThinGame G).toDigraph.Adj a b ↔ G.toDigraph.Adj a.val b.val := by
  rw [(toThinGame G).toDigraph_adj, G.toDigraph_adj]; exact ⟨fun ⟨⟨⟨h⟩⟩⟩ ↦ h, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩
private theorem toThinGame_rtg_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) {a b : ThinVertex V} :
    ReflTransGen (toThinGame G).toDigraph.Adj a b ↔ ReflTransGen G.toDigraph.Adj a.val b.val :=
  ⟨fun h ↦ by induction h with
    | refl => exact .refl | tail _ hab ih => exact ih.tail ((toThinGame_adj_iff G).mp hab),
   fun h ↦ by
    have aux : ∀ {x y : V}, ReflTransGen G.toDigraph.Adj x y →
        ReflTransGen (toThinGame G).toDigraph.Adj ⟨x⟩ ⟨y⟩ := fun hxy ↦ by induction hxy with
      | refl => exact .refl | tail _ hpq ih => exact ih.tail ((toThinGame_adj_iff G).mpr hpq)
    exact aux h⟩
private theorem toThinGame_scc_eq_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (a b : ThinVertex V) :
    (toThinGame G).toDigraph.toSCC a = (toThinGame G).toDigraph.toSCC b ↔
      G.toDigraph.toSCC a.val = G.toDigraph.toSCC b.val := by
  simp only [Digraph.toSCC_eq_iff, toThinGame_rtg_iff]
private theorem toThinGame_mem_terminals_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (a : ThinVertex V) :
    a ∈ (toThinGame G).terminals ↔ a.val ∈ G.terminals := by
  rw [(toThinGame G).mem_terminals_iff, G.mem_terminals_iff,
    ← not_nonempty_iff, ← not_nonempty_iff, thinOut_iff]
private theorem toThinGame_isPlayOnce {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (hpo : G.IsPlayOnce) : (toThinGame G).IsPlayOnce := by
  rw [isPlayOnce_def] at hpo ⊢; intro i
  refine ⟨fun ⟨⟨a, ha⟩, hpa⟩ ⟨⟨b, hb⟩, hpb⟩ ↦ Subtype.ext (Subtype.ext (ThinVertex.ext
    (congrArg (fun z ↦ z.1.1) ((hpo i).elim ⟨⟨a.val, (thinOut_iff a).mp ha⟩, hpa⟩
      ⟨⟨b.val, (thinOut_iff b).mp hb⟩, hpb⟩))))⟩
private theorem toThinGame_isTransient_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (a : ThinVertex V) :
    (toThinGame G).IsTransientSCC ((toThinGame G).toDigraph.toSCC a) ↔
      G.IsTransientSCC (G.toDigraph.toSCC a.val) := by
  rw [isTransientSCC_iff, isTransientSCC_iff]
  refine ⟨fun ⟨b, hcar, hne, hnl⟩ ↦ ?_, fun ⟨w, hcar, hne, hnl⟩ ↦ ?_⟩
  · obtain rfl : a = b := Set.mem_singleton_iff.mp
      (hcar ▸ (Digraph.SCC.mem_carrier_self (toThinGame G).toDigraph a))
    refine ⟨a.val, Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (congrArg ThinVertex.val
      (Set.mem_singleton_iff.mp (hcar ▸ Digraph.SCC.mem_carrier.mpr
        ((toThinGame_scc_eq_iff G ⟨z⟩ a).mpr (Digraph.SCC.mem_carrier.mp hz))))),
      fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ rfl⟩,
      (thinOut_iff a).mp hne, ⟨fun e ↦ hnl.false ⟨⟨⟨e⟩⟩⟩⟩⟩
  · obtain rfl : a.val = w := Set.mem_singleton_iff.mp
      (hcar ▸ (Digraph.SCC.mem_carrier_self G.toDigraph a.val))
    refine ⟨a, Set.ext fun b ↦ ⟨fun hb ↦ Set.mem_singleton_iff.mpr (ThinVertex.ext
      (Set.mem_singleton_iff.mp (hcar ▸ Digraph.SCC.mem_carrier.mpr
        ((toThinGame_scc_eq_iff G b a).mp (Digraph.SCC.mem_carrier.mp hb))))),
      fun hb ↦ (Set.mem_singleton_iff.mp hb) ▸ rfl⟩,
      (thinOut_iff a).mpr hne, ⟨fun ⟨⟨h⟩⟩ ↦ h.elim fun e ↦ hnl.false e⟩⟩
private noncomputable def toThinGameOutcomeEquiv {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) : (toThinGame G).Outcome ≃ G.Outcome where
  toFun ω' := let a := ω'.1.carrier_nonempty.choose; ⟨G.toDigraph.toSCC a.val, fun ht ↦ ω'.2
    ((Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.choose_spec) ▸
      (toThinGame_isTransient_iff G a).mpr ht)⟩
  invFun ω := let u := ω.1.carrier_nonempty.choose; ⟨(toThinGame G).toDigraph.toSCC ⟨u⟩,
    fun ht ↦ ω.2 ((Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.choose_spec) ▸
      (toThinGame_isTransient_iff G ⟨u⟩).mp ht)⟩
  left_inv ω' := Subtype.ext (((toThinGame_scc_eq_iff G _ _).mpr (Digraph.SCC.mem_carrier.mp
    (G.toDigraph.toSCC ω'.1.carrier_nonempty.choose.val).carrier_nonempty.choose_spec)).trans
    (Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.choose_spec))
  right_inv ω := Subtype.ext (((toThinGame_scc_eq_iff G _ _).mp (Digraph.SCC.mem_carrier.mp
    ((toThinGame G).toDigraph.toSCC
      ⟨ω.1.carrier_nonempty.choose⟩).carrier_nonempty.choose_spec)).trans
    (Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.choose_spec))
private theorem toThinGameOutcomeEquiv_val {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (ω' : (toThinGame G).Outcome) {a : ThinVertex V}
    (ha : a ∈ ω'.1.carrier) : (toThinGameOutcomeEquiv G ω').1 = G.toDigraph.toSCC a.val :=
  (toThinGame_scc_eq_iff G _ a).mp ((Digraph.SCC.mem_carrier.mp
    ω'.1.carrier_nonempty.choose_spec).trans (Digraph.SCC.mem_carrier.mp ha).symm)
private theorem toThinGameOutcomeEquiv_isTerminal_iff {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (ω' : (toThinGame G).Outcome) :
    (toThinGameOutcomeEquiv G ω').IsTerminal ↔ ω'.IsTerminal := by
  obtain ⟨a, ha⟩ := ω'.1.carrier_nonempty
  rw [Outcome.isTerminal_iff, Outcome.isTerminal_iff, toThinGameOutcomeEquiv_val G ω' ha]
  have hmem : ∀ b : ThinVertex V,
      b.val ∈ (G.toDigraph.toSCC a.val).carrier ↔ b ∈ ω'.1.carrier := fun b ↦ by
    rw [Digraph.SCC.mem_carrier, Digraph.SCC.mem_carrier, ← toThinGame_scc_eq_iff G b a,
      Digraph.SCC.mem_carrier.mp ha]
  refine ⟨fun hs ↦ Digraph.SCC.isSink_iff_forall_adj.mpr fun x hx y hxy ↦
    (hmem y).mp (hs.mem_carrier_of_adj ((hmem x).mpr hx) ((toThinGame_adj_iff G).mp hxy)),
    fun hs' ↦ Digraph.SCC.isSink_iff_forall_adj.mpr fun x hx y hxy ↦ (hmem ⟨y⟩).mpr
      (hs'.mem_carrier_of_adj ((hmem ⟨x⟩).mp hx) ((toThinGame_adj_iff G).mpr hxy))⟩
private theorem toThinGame_conditionC0 {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome) (hc0 : G.ConditionC0 pref) :
    (toThinGame G).ConditionC0
      (fun i ↦ transferLinearOrder (toThinGameOutcomeEquiv G) (pref i)) := by
  rw [conditionC0_iff] at hc0 ⊢; intro i ωt' ht ωc' hc; rw [transferLinearOrder_lt_iff]
  exact hc0 i _ ((toThinGameOutcomeEquiv_isTerminal_iff G ωt').mpr ht) _
    (Outcome.isInner_iff_not_isTerminal.mpr (mt (toThinGameOutcomeEquiv_isTerminal_iff G ωc').mp
      (Outcome.isInner_iff_not_isTerminal.mp hc)))
private noncomputable def liftStrategyToThin {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (i : ι) (x'i : (toThinGame G).Strategy i) : G.Strategy i :=
  fun ⟨⟨v, hne⟩, hp⟩ ↦ let m := x'i ⟨⟨⟨v⟩, (thinOut_iff ⟨v⟩).mpr hne⟩, hp⟩
    ⟨m.1.val, Classical.choice m.2.down.down⟩
private def projStrategyToThin {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (i : ι) (yi : G.Strategy i) : (toThinGame G).Strategy i :=
  fun ⟨⟨a, hne'⟩, hp⟩ ↦ let m := yi ⟨⟨a.val, (thinOut_iff a).mp hne'⟩, hp⟩
    ⟨⟨m.1⟩, ⟨⟨⟨m.2⟩⟩⟩⟩
private theorem play_projStrategyToThin {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (y : G.StrategyProfile) (t : ℕ) :
    (toThinGame G).play (fun j ↦ projStrategyToThin G j (y j)) t = ⟨G.play y t⟩ := by
  let y' : (toThinGame G).StrategyProfile := fun j ↦ projStrategyToThin G j (y j)
  induction t with
  | zero => rw [(toThinGame G).play_zero, G.play_zero]; rfl
  | succ t ih =>
    rw [(toThinGame G).play_succ, G.play_succ, ih]; set v := G.play y t
    by_cases hne : Nonempty (Σ w : V, v ⟶ w)
    · rw [(toThinGame G).step_of_nonempty y' ((thinOut_iff ⟨v⟩).mpr hne),
        G.step_of_nonempty y hne]; rfl
    · rw [(toThinGame G).step_of_isEmpty y' (not_nonempty_iff.mp (mt (thinOut_iff ⟨v⟩).mp hne)),
        G.step_of_isEmpty y (not_nonempty_iff.mp hne)]
private theorem isNashEquilibriumPref_lift_of_toThinGame {ι : Type uι} {V : Type uV}
    [DecidableEq ι] [Quiver.{uE} V] [Fintype V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (x' : (toThinGame G).StrategyProfile)
    (hx' : IsNashEquilibriumPref (toThinGame G).normalForm
      (fun i ↦ transferLinearOrder (toThinGameOutcomeEquiv G) (pref i)) x') :
    IsNashEquilibriumPref G.normalForm pref (fun i ↦ liftStrategyToThin G i (x' i)) := by
  have hnf : ∀ y : G.StrategyProfile, toThinGameOutcomeEquiv G
      ((toThinGame G).normalForm (fun j ↦ projStrategyToThin G j (y j))) = G.normalForm y := by
    intro y
    have hm : (toThinGame G).play (fun j ↦ projStrategyToThin G j (y j)) (Fintype.card V) ∈
        ((toThinGame G).normalForm (fun j ↦ projStrategyToThin G j (y j))).1.carrier := by
      rw [Digraph.SCC.mem_carrier, (toThinGame G).normalForm_val]
      exact (toThinGame G).toSCC_play_eq_of_le _
        (Fintype.card_congr ⟨ThinVertex.val, ThinVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩).le
    exact Subtype.ext ((toThinGameOutcomeEquiv_val G _ hm).trans
      (by rw [play_projStrategyToThin G y (Fintype.card V), G.normalForm_val]))
  have hpl : ∀ i (x'i : (toThinGame G).Strategy i),
      projStrategyToThin G i (liftStrategyToThin G i x'i) = x'i := fun i x'i ↦ funext fun s ↦
    PSigma.ext rfl (heq_of_eq (by rcases (x'i s).2 with ⟨⟨_⟩⟩; rfl))
  rw [isNashEquilibriumPref_iff] at hx' ⊢; intro i yi
  let x : G.StrategyProfile := fun j ↦ liftStrategyToThin G j (x' j)
  have hpx : (fun j ↦ projStrategyToThin G j (x j)) = x' := funext fun j ↦ hpl j (x' j)
  have hpupd : (fun j ↦ projStrategyToThin G j (Function.update x i yi j)) =
      Function.update x' i (projStrategyToThin G i yi) := funext fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp
    · simp [x, hij, hpl j (x' j)]
  have hspec := (transferLinearOrder_le_iff _ _).mp (hx' i (projStrategyToThin G i yi))
  rwa [← hpupd, ← hpx, hnf, hnf] at hspec
private theorem playOnceMeasure_toThinGame {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    [Fintype V] (G : GraphicalGame ι V) :
    playOnceMeasure (toThinGame G) = playOnceMeasure G := by classical
  rw [playOnceMeasure_def, playOnceMeasure_def,
    Fintype.card_congr ⟨ThinVertex.val, ThinVertex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩]
  have hnt : nonTerminalCount (toThinGame G) = nonTerminalCount G := by
    rw [nonTerminalCount_def, nonTerminalCount_def]; simp only [← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, mt (toThinGame_mem_terminals_iff G a).mpr ha⟩,
      fun ⟨v, hv⟩ ↦ ⟨⟨v⟩, mt (toThinGame_mem_terminals_iff G ⟨v⟩).mp hv⟩,
      fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hedge : digraphEdgeCount (toThinGame G) = digraphEdgeCount G := by
    rw [digraphEdgeCount_def, digraphEdgeCount_def]; simp only [← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨(p.1.val, p.2.val), (toThinGame_adj_iff G).mp hp⟩,
      fun ⟨q, hq⟩ ↦ ⟨(⟨q.1⟩, ⟨q.2⟩), (toThinGame_adj_iff G).mpr hq⟩,
      fun ⟨⟨⟨_⟩, ⟨_⟩⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [hnt, hedge]

/-! ### 2. Shortest Terminal Walk and Irreducible Base Case (`main.tex:692-733`) -/

private theorem exists_walk_of_reflTransGen {V : Type uV} (D : Digraph V) {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ (m : ℕ) (w : Fin (m + 1) → V), w 0 = u ∧
      w (Fin.last m) = v ∧ ∀ k : Fin m, D.Adj (w k.castSucc) (w k.succ) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ ↦ v, rfl, rfl, fun k ↦ Fin.elim0 k⟩
  | @head a b hab _ ih =>
    obtain ⟨m, w, hw0, hwm, hadj⟩ := ih
    refine ⟨m + 1, Fin.cons a w, rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact hwm, ?_⟩
    exact fun k ↦ Fin.cases
      (by rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hw0]; exact hab)
      (fun j ↦ by rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]; exact hadj j) k

private theorem exists_ne_irreducible {ι : Type uι} {V : Type uV} [DecidableEq ι]
    [Quiver.{1} V] [Fintype V] (G : GraphicalGame ι V) (hpo : G.IsPlayOnce)
    (pref : ι → LinearOrder G.Outcome) (hc0 : G.ConditionC0 pref)
    (h1 : ¬ ∃ S : G.toDigraph.SCC, S.IsSink ∧ G.init ∈ S.carrier)
    (h2 : ¬ ∃ S : G.toDigraph.SCC, S.IsSink ∧ G.init ∉ S.carrier ∧
      ∃ s ∈ S.carrier, s ∉ G.terminals)
    (h4 : ¬ ∃ v₀ t₁ t₂ : V, t₁ ∈ G.terminals ∧ t₂ ∈ G.terminals ∧ t₁ ≠ t₂ ∧
      Nonempty (v₀ ⟶ t₁) ∧ Nonempty (v₀ ⟶ t₂))
    (h5 : ¬ ∃ v₀ w₀ : V, v₀ ≠ w₀ ∧ Nonempty (v₀ ⟶ w₀) ∧
      ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀) :
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x := by
  classical
  have hsink_term : ∀ S : G.toDigraph.SCC, S.IsSink → ∀ s ∈ S.carrier, s ∈ G.terminals :=
    fun S hS s hs ↦ by_contra fun hs_nt ↦ h2 ⟨S, hS, fun hi ↦ h1 ⟨S, hS, hi⟩, s, hs, hs_nt⟩
  have hinit_nt : G.init ∉ G.terminals := fun hi ↦ h1 ⟨G.toDigraph.toSCC G.init,
    G.isSink_toSCC_of_isEmpty G.init (G.mem_terminals_iff.mp hi),
    Digraph.SCC.mem_carrier_self _ _⟩
  have hterm_uniq : ∀ {v t₁ t₂ : V}, t₁ ∈ G.terminals → t₂ ∈ G.terminals →
      Nonempty (v ⟶ t₁) → Nonempty (v ⟶ t₂) → t₁ = t₂ :=
    fun ht₁ ht₂ he₁ he₂ ↦ by_contra fun hne ↦ h4 ⟨_, _, _, ht₁, ht₂, hne, he₁, he₂⟩
  have hex_nonterm : ∀ v : V, v ∉ G.terminals → ∃ w : V, w ∉ G.terminals ∧ Nonempty (v ⟶ w) := by
    intro v hv; by_contra hall; push Not at hall
    obtain ⟨w₀, hw₀⟩ := not_isEmpty_iff.mp (mt G.mem_terminals_iff.mpr hv)
    have hw₀_t : w₀ ∈ G.terminals := by_contra fun hw₀_nt ↦ (hall w₀ hw₀_nt).false hw₀
    exact h5 ⟨v, w₀, fun heq ↦ hv (heq ▸ hw₀_t), ⟨hw₀⟩,
      fun w hw ↦ hterm_uniq (by_contra fun hw_nt ↦ (hall w hw_nt).false hw.some) hw₀_t hw ⟨hw₀⟩⟩
  have hex_walk : ∃ m : ℕ, ∃ w : Fin (m + 1) → V, w 0 = G.init ∧ w (Fin.last m) ∈ G.terminals ∧
      ∀ k : Fin m, G.toDigraph.Adj (w k.castSucc) (w k.succ) := by
    obtain ⟨S₀, hS₀, hle₀⟩ := G.exists_isSink; obtain ⟨t₀, ht₀_mem⟩ := S₀.carrier_nonempty
    obtain ⟨m, w, hw0, hwm, hadj⟩ := exists_walk_of_reflTransGen G.toDigraph
      (Digraph.toSCC_le_iff.mp ((Digraph.SCC.mem_carrier.mp ht₀_mem).symm ▸ hle₀))
    exact ⟨m, w, hw0, hwm ▸ hsink_term S₀ hS₀ t₀ ht₀_mem, hadj⟩
  let m := Nat.find hex_walk; obtain ⟨w, hw0, hwm, hadj⟩ := Nat.find_spec hex_walk
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hz ↦ hinit_nt (by
    have hl : (Fin.last m : Fin (m + 1)) = 0 := by ext; simp [hz]
    rw [← hw0, ← hl]; exact hwm)
  have hw_nt : ∀ k : Fin m, w k.castSucc ∉ G.terminals := fun k hk ↦
    (G.mem_terminals_iff.mp hk).elim ⟨w k.succ, (G.toDigraph_adj.mp (hadj k)).some⟩
  have hw_inj : Injective w := by
    intro i j hij; by_contra hne
    suffices hlt : ∀ a b : Fin (m + 1), a.1 < b.1 → w a = w b → False by
      rcases lt_trichotomy i.1 j.1 with h1 | h2 | h3
      · exact hlt i j h1 hij
      · exact hne (Fin.ext h2)
      · exact hlt j i h3 hij.symm
    intro a b hab hwa_wb
    let d := b.1 - a.1; let m' := m - d
    have hm'_lt : m' < m := Nat.sub_lt hm_pos (Nat.sub_pos_of_lt hab)
    have hmd : m' + d = m := Nat.sub_add_cancel (by omega)
    let f : Fin (m' + 1) → Fin (m + 1) := fun r ↦
      if r.1 ≤ a.1 then ⟨r.1, by omega⟩ else ⟨r.1 + d, by omega⟩
    have hf0 : w (f 0) = G.init := by rw [show f 0 = 0 from rfl, hw0]
    have hfm : w (f (Fin.last m')) ∈ G.terminals := by
      dsimp [f]; split_ifs with hma
      · have hbm : b.1 = m := by omega
        have ham : m' = a.1 := by omega
        rw [show (⟨m', by omega⟩ : Fin (m + 1)) = a from Fin.ext ham, hwa_wb,
          show b = Fin.last m from Fin.ext hbm]; exact hwm
      · rw [show (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hmd]; exact hwm
    have hf_adj : ∀ r : Fin m', G.toDigraph.Adj (w (f r.castSucc)) (w (f r.succ)) := fun r ↦ by
      rcases lt_trichotomy r.1 a.1 with hra | hra | hra
      · have h1 : f r.castSucc = (⟨r.1, by omega⟩ : Fin m).castSucc :=
          by dsimp [f]; split_ifs <;> [rfl; omega]
        have h2 : f r.succ = (⟨r.1, by omega⟩ : Fin m).succ :=
          by dsimp [f]; split_ifs <;> [rfl; omega]
        rw [h1, h2]; exact hadj ⟨r.1, by omega⟩
      · have h1 : f r.castSucc = a := by dsimp [f]; split_ifs <;> [exact Fin.ext hra; omega]
        have h2 : f r.succ = (⟨b.1, by omega⟩ : Fin m).succ := by
          dsimp [f]; split_ifs with h <;> [omega; (ext; simp [d]; omega)]
        rw [h1, hwa_wb, h2]; exact hadj ⟨b.1, by omega⟩
      · have h1 : f r.castSucc = (⟨r.1 + d, by omega⟩ : Fin m).castSucc :=
          by dsimp [f]; split_ifs <;> [omega; rfl]
        have h2 : f r.succ = (⟨r.1 + d, by omega⟩ : Fin m).succ :=
          by dsimp [f]; split_ifs <;> [omega; exact Fin.ext (by simp; omega)]
        rw [h1, h2]; exact hadj ⟨r.1 + d, by omega⟩
    exact Nat.find_min hex_walk hm'_lt ⟨fun r ↦ w (f r), hf0, hfm, hf_adj⟩
  have hno_short : ∀ k : Fin m, k.1 + 1 < m → ∀ z ∈ G.terminals,
      ¬ Nonempty (w k.castSucc ⟶ z) := fun k hk z hz hxz ↦ by
    let w' : Fin ((k.1 + 1) + 1) → V := fun j ↦ if j.1 ≤ k.1 then w ⟨j.1, by omega⟩ else z
    refine Nat.find_min hex_walk hk ⟨w', hw0, by dsimp [w']; split_ifs <;> [omega; exact hz],
      fun j ↦ ?_⟩
    by_cases hjk : j.1 < k.1
    · dsimp [w']; split_ifs <;> [exact hadj ⟨j.1, by omega⟩; omega; omega; omega]
    · have hjeq : j.1 = k.1 := by have := j.2; omega
      dsimp [w']; split_ifs <;> [omega; skip; omega; omega]
      rw [show (⟨j.1, by omega⟩ : Fin (m + 1)) = k.castSucc from Fin.ext hjeq]
      exact G.toDigraph_adj.mpr hxz
  let x : G.StrategyProfile := fun _ s ↦
    if h : ∃ k : Fin m, w k.castSucc = s.1.1 then
      ⟨w h.choose.succ, Classical.choice
        (Eq.mp (congrArg (fun a ↦ Nonempty (a ⟶ w h.choose.succ)) h.choose_spec)
          (G.toDigraph_adj.mp (hadj h.choose)))⟩
    else
      have hv_nt : s.1.1 ∉ G.terminals := fun ht ↦ (G.mem_terminals_iff.mp ht).elim s.1.2.some
      ⟨(hex_nonterm s.1.1 hv_nt).choose, Classical.choice (hex_nonterm s.1.1 hv_nt).choose_spec.2⟩
  have hx_step_on : ∀ k : Fin m, G.step x (w k.castSucc) = w k.succ := fun k ↦ by
    rw [G.step_of_nonempty x ⟨⟨w k.succ, (G.toDigraph_adj.mp (hadj k)).some⟩⟩]
    change (if h : ∃ k' : Fin m, w k'.castSucc = w k.castSucc then
      (⟨w h.choose.succ, _⟩ : Σ' z, w k.castSucc ⟶ z) else _).1 = w k.succ
    split_ifs with hexk
    · have heq : hexk.choose = k := Fin.ext (by
        simpa only [Fin.val_castSucc] using congrArg Fin.val (hw_inj hexk.choose_spec))
      dsimp only; rw [heq]
    · exact (hexk ⟨k, rfl⟩).elim
  have hx_step_off : ∀ u : V, u ∉ G.terminals → (¬ ∃ k : Fin m, w k.castSucc = u) →
      G.step x u ∉ G.terminals := fun u hu_nt hu_off ↦ by
    rw [G.step_of_nonempty x (not_isEmpty_iff.mp (mt G.mem_terminals_iff.mpr hu_nt))]
    change (if h : ∃ k : Fin m, w k.castSucc = u then
      (⟨w h.choose.succ, _⟩ : Σ' z, u ⟶ z) else _).1 ∉ G.terminals
    rw [dite_eq_right_of_eq_false (eq_false hu_off)]; exact (hex_nonterm u hu_nt).choose_spec.1
  have hx_play : ∀ r (hr : r ≤ m), G.play x r = w ⟨r, Nat.lt_succ_of_le hr⟩ := fun r hr ↦ by
    induction r with
    | zero => rw [G.play_zero]; exact hw0.symm
    | succ r ih => rw [G.play_succ, ih (Nat.le_of_lt hr)]; exact hx_step_on ⟨r, hr⟩
  have hx_nf : G.normalForm x =
      G.toOutcomeOfTerminal (w (Fin.last m)) (G.mem_terminals_iff.mp hwm) :=
    Subtype.ext ((G.normalForm_eq_of_terminal x (G.mem_terminals_iff.mp hwm)
      (t := m) (hx_play m le_rfl)).trans (G.toOutcomeOfTerminal_val _ _).symm)
  have hx_term : (G.normalForm x).IsTerminal := hx_nf ▸ G.toOutcomeOfTerminal_isTerminal _ _
  refine ⟨x, ?_⟩
  rw [isNashEquilibriumPref_iff]; intro i y; let x' := Function.update x i y
  have hplay_term : ∀ t : ℕ, G.play x' t ∈ G.terminals → G.play x' t = w (Fin.last m) := by
    intro t ht; have hex : ∃ n : ℕ, G.play x' n ∈ G.terminals := ⟨t, ht⟩
    let t₀ := Nat.find hex; have ht₀_term : G.play x' t₀ ∈ G.terminals := Nat.find_spec hex
    have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦
      hinit_nt ((by rw [h0, G.play_zero] : G.play x' t₀ = G.init) ▸ ht₀_term)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_pos.ne'
    have hs_nt : G.play x' s ∉ G.terminals := Nat.find_min hex (by omega)
    let u := G.play x' s
    have hstep_term : G.step x' u ∈ G.terminals :=
      (show G.step x' u = G.play x' t₀ by rw [hs, G.play_succ]) ▸ ht₀_term
    have hstep_hom : Nonempty (u ⟶ G.step x' u) := G.toDigraph_adj.mp (G.adj_step_of_nonempty x'
      (not_isEmpty_iff.mp (mt G.mem_terminals_iff.mpr hs_nt)))
    have ht₀_eq : G.play x' t₀ = w (Fin.last m) := by
      rw [show G.play x' t₀ = G.step x' u by rw [hs, G.play_succ]]
      by_cases hown : G.owner u = some i
      · have hu_on : ∃ k : Fin m, w k.castSucc = u := by_contra fun hu_off ↦ by
          have hno_own : ∀ k : Fin m, G.owner (w k.castSucc) ≠ some i := fun k hk ↦ hu_off ⟨k,
            (congrArg Subtype.val ((G.isPlayOnce_iff_subsingleton_owner.mp hpo i).elim ⟨u, hown⟩
              ⟨w k.castSucc, hk⟩)).symm⟩
          have hagree : ∀ r (hr : r ≤ m), G.play x' r = w ⟨r, Nat.lt_succ_of_le hr⟩ :=
            fun r hr ↦ by induction r with
              | zero => rw [G.play_zero]; exact hw0.symm
              | succ r ihr =>
                rw [G.play_succ, ihr (Nat.le_of_lt hr)]
                exact (G.step_update_ne x y (hno_own ⟨r, hr⟩)).trans (hx_step_on ⟨r, hr⟩)
          have ht₀_le : t₀ ≤ m := Nat.find_min' hex (by rw [hagree m le_rfl]; exact hwm)
          have hs_lt : s < m := by omega
          exact hno_own ⟨s, hs_lt⟩ ((hagree s hs_lt.le).symm ▸ hown)
        obtain ⟨k, hk⟩ := hu_on
        have hk_last : k.1 + 1 = m := by_contra fun hk_ne ↦ hno_short k
          (lt_of_le_of_ne k.2 hk_ne) (G.step x' u) hstep_term
          (Eq.mp (congrArg (fun a ↦ Nonempty (a ⟶ G.step x' u)) hk.symm) hstep_hom)
        exact hterm_uniq hstep_term hwm
          (Eq.mp (congrArg (fun a ↦ Nonempty (a ⟶ G.step x' u)) hk.symm) hstep_hom)
          ((Fin.ext hk_last : k.succ = Fin.last m) ▸ G.toDigraph_adj.mp (hadj k))
      · rw [G.step_update_ne x y hown] at hstep_term ⊢
        obtain ⟨k, hk⟩ : ∃ k : Fin m, w k.castSucc = u :=
          by_contra fun hu_off ↦ hx_step_off u hs_nt hu_off hstep_term
        rw [← hk, hx_step_on k] at hstep_term ⊢
        have hk_last : k.1 + 1 = m := by_contra fun hk_ne ↦
          hw_nt ⟨k.1 + 1, lt_of_le_of_ne k.2 hk_ne⟩ hstep_term
        rw [show k.succ = Fin.last m from Fin.ext hk_last]
    have hstay : ∀ d : ℕ, G.play x' (t₀ + d) = G.play x' t₀ := fun d ↦ by
      induction d with | zero => rfl | succ d ihd =>
        rw [← Nat.add_assoc, G.play_succ, ihd,
          G.step_of_isEmpty x' (G.mem_terminals_iff.mp ht₀_term)]
    rw [← Nat.add_sub_cancel' (Nat.find_min' hex ht), hstay (t - t₀), ht₀_eq]
  by_cases hN : G.play x' (Fintype.card V) ∈ G.terminals
  · have heq : G.normalForm x' = G.normalForm x := Subtype.ext (by
      rw [G.normalForm_val, hplay_term (Fintype.card V) hN, hx_nf, G.toOutcomeOfTerminal_val])
    rw [heq]; exact (pref i).le_refl _
  · have hinner : (G.normalForm x').IsInner := Outcome.isInner_iff.mpr fun hs ↦ hN
      (hsink_term (G.normalForm x').1 hs _ (by rw [Digraph.SCC.mem_carrier, G.normalForm_val]))
    exact ((pref i).lt_iff_le_not_ge _ _ |>.mp (conditionC0_iff.mp hc0 i _ hx_term _ hinner)).1

/-! ### 3. Strong Induction and Public Existence Theorems -/

private theorem step_toThin {ι : Type uι} [DecidableEq ι] {W : Type uV} [Quiver.{uE} W]
    [Fintype W] (G1 : GraphicalGame ι W) (pref1 : ι → LinearOrder G1.Outcome) (n : ℕ)
    (ih : ∀ m < n, ∀ {Z : Type uV} [Quiver.{1} Z] [Fintype Z] (H : GraphicalGame ι Z),
      playOnceMeasure H = m → H.IsPlayOnce → ∀ q : ι → LinearOrder H.Outcome,
      H.ConditionC0 q → ∃ x : H.StrategyProfile, IsNashEquilibriumPref H.normalForm q x)
    (hlt : playOnceMeasure G1 < n) (hpo1 : G1.IsPlayOnce) (hc01 : G1.ConditionC0 pref1) :
    ∃ x : G1.StrategyProfile, IsNashEquilibriumPref G1.normalForm pref1 x := by
  obtain ⟨x2, hx2⟩ := ih _ (by rw [playOnceMeasure_toThinGame]; exact hlt)
    (toThinGame G1) rfl (toThinGame_isPlayOnce G1 hpo1)
    (fun i ↦ transferLinearOrder (toThinGameOutcomeEquiv G1) (pref1 i))
    (toThinGame_conditionC0 G1 pref1 hc01)
  exact ⟨_, isNashEquilibriumPref_lift_of_toThinGame G1 pref1 x2 hx2⟩

private theorem exists_ne_quiver1 {ι : Type uι} [DecidableEq ι] :
    ∀ n : ℕ, ∀ {V : Type uV} [Quiver.{1} V] [Fintype V] (G : GraphicalGame ι V),
      playOnceMeasure G = n → G.IsPlayOnce → ∀ pref : ι → LinearOrder G.Outcome,
      G.ConditionC0 pref →
      ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro V _ _ G hn hpo pref hc0
    by_cases h1 : ∃ S : G.toDigraph.SCC, S.IsSink ∧ G.init ∈ S.carrier
    · obtain ⟨S, hS, hinit⟩ := h1
      exact ⟨fun _ ↦ Classical.choice (GraphicalGame.instNonemptyStrategy G _),
        isNashEquilibriumPref_of_init_mem_isSink G hS hinit pref _⟩
    · by_cases h2 : ∃ S : G.toDigraph.SCC, S.IsSink ∧ G.init ∉ S.carrier ∧
          ∃ s ∈ S.carrier, s ∉ G.terminals
      · obtain ⟨S, hS, hinit, s, hsS, hs_nt⟩ := h2
        obtain ⟨x1, hx1⟩ := step_toThin (contractSink G S hinit)
          (fun i ↦ transferLinearOrder (contractSinkOutcomeEquiv G hS hinit) (pref i)) n ih
          (hn ▸ playOnceMeasure_contractSink_lt G hinit hsS hs_nt)
          (contractSink_isPlayOnce G S hinit hpo) (contractSink_conditionC0 G hS hinit pref hc0)
        exact ⟨_, isNashEquilibriumPref_lift_of_contractSink G hS hinit pref x1 hx1⟩
      · by_cases h3 : ∃ u : V, ¬ ReflTransGen G.toDigraph.Adj G.init u
        · obtain ⟨u, hu⟩ := h3
          obtain ⟨x1, hx1⟩ := step_toThin (restrictReachable G)
            (fun i ↦ embedLinearOrder (restrictReachableOutcomeEmb G) (pref i)) n ih
            (hn ▸ playOnceMeasure_restrictReachable_lt G hu)
            (restrictReachable_isPlayOnce G hpo) (restrictReachable_conditionC0 G pref hc0)
          exact ⟨_, isNashEquilibriumPref_lift_of_restrictReachable G pref x1 hx1⟩
        · by_cases h4 : ∃ v₀ t₁ t₂ : V, t₁ ∈ G.terminals ∧ t₂ ∈ G.terminals ∧ t₁ ≠ t₂ ∧
              Nonempty (v₀ ⟶ t₁) ∧ Nonempty (v₀ ⟶ t₂)
          · obtain ⟨v₀, t₁, t₂, ht₁, ht₂, hne, he₁, he₂⟩ := h4
            let hne₀ : Nonempty (Σ w : V, v₀ ⟶ w) := ⟨⟨t₁, he₁.some⟩⟩
            let i₀ := G.playerOf ⟨v₀, hne₀⟩
            have hown : G.owner v₀ = some i₀ := G.owner_of_nonempty hne₀
            have hdel : ∀ {t₁ t₂ : V} (ht₁ : t₁ ∈ G.terminals) (ht₂ : t₂ ∈ G.terminals),
                t₁ ≠ t₂ → Nonempty (v₀ ⟶ t₁) → Nonempty (v₀ ⟶ t₂) →
                (pref i₀).le (G.toOutcomeOfTerminal t₂ (G.mem_terminals_iff.mp ht₂))
                  (G.toOutcomeOfTerminal t₁ (G.mem_terminals_iff.mp ht₁)) →
                ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x := by
              intro t₁ t₂ ht₁ ht₂ hne he₁ he₂ hle
              obtain ⟨x1, hx1⟩ := step_toThin (deleteBadTerminalEdge G v₀ t₁ t₂ hne he₁)
                (fun i ↦ transferLinearOrder
                  (deleteBadTerminalEdgeOutcomeEquiv G ht₂ hne he₁) (pref i)) n ih
                (hn ▸ playOnceMeasure_deleteBadTerminalEdge_lt G hne he₁ he₂)
                (deleteBadTerminalEdge_isPlayOnce G v₀ t₁ t₂ hne he₁ hpo)
                (deleteBadTerminalEdge_conditionC0 G ht₁ ht₂ hne he₁ pref hc0)
              exact ⟨_, isNashEquilibriumPref_lift_of_deleteBadTerminalEdge G ht₁ ht₂ hne he₁
                hown pref hle x1 hx1⟩
            rcases (pref i₀).le_total (G.toOutcomeOfTerminal t₂ (G.mem_terminals_iff.mp ht₂))
              (G.toOutcomeOfTerminal t₁ (G.mem_terminals_iff.mp ht₁)) with hle | hle <;>
              [exact hdel ht₁ ht₂ hne he₁ he₂ hle; exact hdel ht₂ ht₁ hne.symm he₂ he₁ hle]
          · by_cases h5 : ∃ v₀ w₀ : V, v₀ ≠ w₀ ∧ Nonempty (v₀ ⟶ w₀) ∧
                ∀ w : V, Nonempty (v₀ ⟶ w) → w = w₀
            · obtain ⟨v₀, w₀, hne, hw₀, huniq⟩ := h5
              obtain ⟨x1, hx1⟩ := step_toThin (contractForcedMove G v₀ w₀ hne)
                (fun i ↦ transferLinearOrder
                  (contractForcedMoveOutcomeEquiv G hne hw₀ huniq) (pref i)) n ih
                (hn ▸ playOnceMeasure_contractForcedMove_lt G hne hw₀)
                (contractForcedMove_isPlayOnce G v₀ w₀ hne hpo)
                (contractForcedMove_conditionC0 G hne hw₀ huniq pref hc0)
              exact ⟨_, isNashEquilibriumPref_lift_of_contractForcedMove
                G hne hw₀ huniq pref x1 hx1⟩
            · exact exists_ne_irreducible G hpo pref hc0 h1 h2 h4 h5

/-- Every finite play-once deterministic graphical game satisfying condition `ConditionC0` admits a
pure Nash equilibrium in stationary strategies under strict linear preferences. -/
theorem exists_isNashEquilibriumPref_of_isPlayOnce_of_conditionC0
    {ι : Type uι} {V : Type uV} [DecidableEq ι] [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame ι V) (hpo : G.IsPlayOnce) (pref : ι → LinearOrder G.Outcome)
    (hc0 : G.ConditionC0 pref) :
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x := by
  let G' := toThinGame G
  obtain ⟨x', hx'⟩ := exists_ne_quiver1 (playOnceMeasure G') G' rfl (toThinGame_isPlayOnce G hpo)
    (fun i ↦ transferLinearOrder (toThinGameOutcomeEquiv G) (pref i))
    (toThinGame_conditionC0 G pref hc0)
  exact ⟨_, isNashEquilibriumPref_lift_of_toThinGame G pref x' hx'⟩

/-- Every finite strictly play-once deterministic graphical game satisfying `ConditionC0` admits
a pure Nash equilibrium under strict linear preferences. -/
theorem exists_isNashEquilibriumPref_of_isStrictPlayOnce_of_conditionC0
    {ι : Type uι} {V : Type uV} [DecidableEq ι] [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame ι V) (hspo : G.IsStrictPlayOnce) (pref : ι → LinearOrder G.Outcome)
    (hc0 : G.ConditionC0 pref) :
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x :=
  exists_isNashEquilibriumPref_of_isPlayOnce_of_conditionC0 G hspo.isPlayOnce pref hc0

/-- Real-payoff play-once existence theorem: if every player's payoff function `u i` gives no
inner cyclic outcome a strictly higher payoff than any terminal outcome, then any finite play-once
DG game admits a pure Nash equilibrium. -/
theorem exists_isNashEquilibrium_of_isPlayOnce_of_conditionC0_payoff
    {ι : Type uι} {V : Type uV} [DecidableEq ι] [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame ι V) (hpo : G.IsPlayOnce) (u : ι → G.Outcome → ℝ)
    (hu : ∀ i : ι, ∀ a : G.Outcome, a.IsTerminal → ∀ c : G.Outcome, c.IsInner →
      u i c ≤ u i a) :
    ∃ x : G.StrategyProfile, IsNashEquilibrium (fun i y ↦ u i (G.normalForm y)) x := by
  classical
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  let base0 := LinearOrder.lift' (Fintype.equivFin G.Outcome)
    (Fintype.equivFin G.Outcome).injective
  let ind : G.Outcome → ℝ := fun ω ↦ if ω.IsTerminal then 1 else 0
  let pref : ι → LinearOrder G.Outcome := fun i ↦
    tieBreakLinearOrder (tieBreakLinearOrder base0 ind) (u i)
  have hc0 : G.ConditionC0 pref := by
    rw [conditionC0_iff]; intro i a ha c hc; rw [tieBreakLinearOrder_lt_iff]
    rcases lt_or_eq_of_le (hu i a ha c hc) with hlt | heq
    · exact .inl hlt
    · refine .inr ⟨heq, (tieBreakLinearOrder_lt_iff base0 ind).mpr (.inl ?_)⟩
      have hnc : ¬ c.IsTerminal := Outcome.isInner_iff_not_isTerminal.mp hc
      dsimp [ind]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnc h).elim, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
      norm_num
  obtain ⟨x, hx⟩ := exists_isNashEquilibriumPref_of_isPlayOnce_of_conditionC0 G hpo pref hc0
  exact ⟨x, isNashEquilibrium_of_tieBreakLinearOrder hx⟩

/-- Real-payoff existence theorem for strictly play-once finite DG games under condition `C0`. -/
theorem exists_isNashEquilibrium_of_isStrictPlayOnce_of_conditionC0_payoff
    {ι : Type uι} {V : Type uV} [DecidableEq ι] [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame ι V) (hspo : G.IsStrictPlayOnce) (u : ι → G.Outcome → ℝ)
    (hu : ∀ i : ι, ∀ a : G.Outcome, a.IsTerminal → ∀ c : G.Outcome, c.IsInner →
      u i c ≤ u i a) :
    ∃ x : G.StrategyProfile, IsNashEquilibrium (fun i y ↦ u i (G.normalForm y)) x :=
  exists_isNashEquilibrium_of_isPlayOnce_of_conditionC0_payoff G hspo.isPlayOnce u hu

end PlayOnceProof

/-! ### 4. Three-Player Strictly Play-Once Cyclic Non-Vacuity Witness -/

/-- Five positions of the three-player strictly play-once cyclic witness: three cycle vertices
`v0, v1, v2` controlled by players `0, 1, 2` and two dead-end terminal vertices `t0, t1`. -/
inductive PlayOnceCyclicVertex : Type
  | v0 | v1 | v2 | t0 | t1
  deriving DecidableEq, Repr

/-- `Fintype` instance on `PlayOnceCyclicVertex`. -/
instance instFintypePlayOnceCyclicVertex : Fintype PlayOnceCyclicVertex :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .t0 | 4 => .t1,
     fun | .v0 => 0 | .v1 => 1 | .v2 => 2 | .t0 => 3 | .t1 => 4,
     fun k ↦ by fin_cases k <;> rfl, fun v ↦ by cases v <;> rfl⟩

/-- Adjacency predicate of `PlayOnceCyclicVertex`: directed 3-cycle `v0 → v1 → v2 → v0` with
exit arcs `v0 → v2`, `v1 → t1`, and `v2 → t0`. -/
def playOnceCyclicAdj : PlayOnceCyclicVertex → PlayOnceCyclicVertex → Bool
  | .v0, .v1 | .v0, .v2 | .v1, .v2 | .v1, .t1 | .v2, .v0 | .v2, .t0 => true
  | _, _ => false

/-- Thin quiver instance on `PlayOnceCyclicVertex` induced by `playOnceCyclicAdj`. -/
instance instQuiverPlayOnceCyclicVertex : Quiver.{0} PlayOnceCyclicVertex where
  Hom u v := PLift (playOnceCyclicAdj u v = true)

private theorem cyclic_isEmpty_t0 :
    IsEmpty (Σ w : PlayOnceCyclicVertex, PlayOnceCyclicVertex.t0 ⟶ w) :=
  ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> simp_all [playOnceCyclicAdj]⟩
private theorem cyclic_isEmpty_t1 :
    IsEmpty (Σ w : PlayOnceCyclicVertex, PlayOnceCyclicVertex.t1 ⟶ w) :=
  ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> simp_all [playOnceCyclicAdj]⟩
private def playOnceCyclicPlayerOf :
    {v : PlayOnceCyclicVertex // Nonempty (Σ w : PlayOnceCyclicVertex, v ⟶ w)} → Fin 3
  | ⟨.v0, _⟩ => 0 | ⟨.v1, _⟩ => 1 | ⟨.v2, _⟩ => 2
  | ⟨.t0, h⟩ => False.elim (not_nonempty_iff.mpr cyclic_isEmpty_t0 h)
  | ⟨.t1, h⟩ => False.elim (not_nonempty_iff.mpr cyclic_isEmpty_t1 h)

/-- Concrete three-player deterministic graphical game on `PlayOnceCyclicVertex` starting at `v0`,
where player `i` controls position `vi`. -/
def playOnceCyclicGame : GraphicalGame (Fin 3) PlayOnceCyclicVertex :=
  ⟨playOnceCyclicPlayerOf, .v0⟩

private theorem cyclic_nonempty_of (u v : PlayOnceCyclicVertex)
    (h : playOnceCyclicAdj u v = true) :
    Nonempty (Σ w : PlayOnceCyclicVertex, u ⟶ w) := ⟨⟨v, PLift.up h⟩⟩

/-- `playOnceCyclicGame` is strictly play-once: each of the three players controls a unique
position. -/
theorem playOnceCyclicGame_isStrictPlayOnce : playOnceCyclicGame.IsStrictPlayOnce := by
  rw [isStrictPlayOnce_iff]; intro i
  have huniq : ∀ (v : PlayOnceCyclicVertex) (j : Fin 3), playOnceCyclicGame.owner v = some j →
      (j = 0 ∧ v = .v0) ∨ (j = 1 ∧ v = .v1) ∨ (j = 2 ∧ v = .v2) := by
    intro v j hv; obtain ⟨hnev, hpv⟩ := playOnceCyclicGame.owner_eq_some_iff.mp hv
    cases v <;> [exact .inl ⟨hpv.symm, rfl⟩; exact .inr (.inl ⟨hpv.symm, rfl⟩);
      exact .inr (.inr ⟨hpv.symm, rfl⟩);
      exact False.elim (not_nonempty_iff.mpr cyclic_isEmpty_t0 hnev);
      exact False.elim (not_nonempty_iff.mpr cyclic_isEmpty_t1 hnev)]
  fin_cases i
  · refine ⟨.v0, playOnceCyclicGame.owner_of_nonempty (cyclic_nonempty_of .v0 .v1 rfl), ?_⟩
    intro v hv; rcases huniq v 0 hv with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [rfl; cases h; cases h]
  · refine ⟨.v1, playOnceCyclicGame.owner_of_nonempty (cyclic_nonempty_of .v1 .v2 rfl), ?_⟩
    intro v hv; rcases huniq v 1 hv with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> [cases h; rfl; cases h]
  · refine ⟨.v2, playOnceCyclicGame.owner_of_nonempty (cyclic_nonempty_of .v2 .v0 rfl), ?_⟩
    intro v hv; rcases huniq v 2 hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> [cases h; cases h; rfl]

private def cyclicLayer : PlayOnceCyclicVertex → ℕ
  | .v0 | .v1 | .v2 => 0 | .t0 => 1 | .t1 => 2
private theorem cyclicLayer_eq_of_toSCC_eq {u v : PlayOnceCyclicVertex}
    (h : playOnceCyclicGame.toDigraph.toSCC u = playOnceCyclicGame.toDigraph.toSCC v) :
    cyclicLayer u = cyclicLayer v := by
  have hle : ∀ {a b : PlayOnceCyclicVertex},
      ReflTransGen playOnceCyclicGame.toDigraph.Adj a b → cyclicLayer a ≤ cyclicLayer b :=
    fun hab ↦ by induction hab with
      | refl => exact le_rfl
      | @tail b c _ hxy ih =>
        rcases (playOnceCyclicGame.toDigraph_adj.mp hxy).some with ⟨hadj⟩
        exact ih.trans (by cases b <;> cases c <;> simp_all [playOnceCyclicAdj, cyclicLayer])
  rw [Digraph.toSCC_eq_iff] at h; exact le_antisymm (hle h.1) (hle h.2)
private theorem cyclic_rtg (u v : PlayOnceCyclicVertex) (h : playOnceCyclicAdj u v = true) :
    ReflTransGen playOnceCyclicGame.toDigraph.Adj u v :=
  .single (playOnceCyclicGame.toDigraph_adj.mpr ⟨PLift.up h⟩)
private theorem cyclic_toSCC_v0_eq_v1 :
    playOnceCyclicGame.toDigraph.toSCC .v0 = playOnceCyclicGame.toDigraph.toSCC .v1 :=
  Digraph.toSCC_eq_iff.mpr ⟨cyclic_rtg .v0 .v1 rfl,
    (cyclic_rtg .v1 .v2 rfl).trans (cyclic_rtg .v2 .v0 rfl)⟩
private theorem cyclic_toSCC_v0_eq_v2 :
    playOnceCyclicGame.toDigraph.toSCC .v0 = playOnceCyclicGame.toDigraph.toSCC .v2 :=
  Digraph.toSCC_eq_iff.mpr ⟨(cyclic_rtg .v0 .v1 rfl).trans (cyclic_rtg .v1 .v2 rfl),
    cyclic_rtg .v2 .v0 rfl⟩
private theorem cyclic_not_isTransient_v0 :
    ¬ playOnceCyclicGame.IsTransientSCC (playOnceCyclicGame.toDigraph.toSCC .v0) := by
  rw [isTransientSCC_iff]; rintro ⟨w, hcar, _, _⟩
  have h0 := Digraph.SCC.mem_carrier_self playOnceCyclicGame.toDigraph .v0
  have h1 := Digraph.SCC.mem_carrier.mpr cyclic_toSCC_v0_eq_v1.symm
  rw [hcar, Set.mem_singleton_iff] at h0 h1; cases h0.trans h1.symm
private theorem cyclic_not_isSink_v0 : ¬ (playOnceCyclicGame.toDigraph.toSCC .v0).IsSink :=
  fun hs ↦ absurd (cyclicLayer_eq_of_toSCC_eq (hs.mem_carrier_of_adj (v := .t0)
    cyclic_toSCC_v0_eq_v2.symm (playOnceCyclicGame.toDigraph_adj.mpr ⟨PLift.up
      (rfl : playOnceCyclicAdj .v2 .t0 = true)⟩))) (by decide)

/-- `playOnceCyclicGame` has an inner cyclic outcome corresponding to `{v0, v1, v2}`. -/
theorem playOnceCyclicGame_exists_isInner : ∃ ω : playOnceCyclicGame.Outcome, ω.IsInner :=
  ⟨⟨playOnceCyclicGame.toDigraph.toSCC .v0, cyclic_not_isTransient_v0⟩,
    Outcome.isInner_iff.mpr cyclic_not_isSink_v0⟩

private inductive CyclicOutcome | cyc | t0 | t1 deriving DecidableEq, Repr
private def vertexToCyclicOutcome : PlayOnceCyclicVertex → CyclicOutcome
  | .v0 | .v1 | .v2 => .cyc | .t0 => .t0 | .t1 => .t1
private theorem vertexToCyclicOutcome_eq_of_toSCC_eq {u v : PlayOnceCyclicVertex}
    (h : playOnceCyclicGame.toDigraph.toSCC u = playOnceCyclicGame.toDigraph.toSCC v) :
    vertexToCyclicOutcome u = vertexToCyclicOutcome v := by
  have hl := cyclicLayer_eq_of_toSCC_eq h
  cases u <;> cases v <;> simp_all [cyclicLayer, vertexToCyclicOutcome]
private noncomputable def cyclicOutcomeEquiv : CyclicOutcome ≃ playOnceCyclicGame.Outcome where
  toFun
    | .cyc => ⟨playOnceCyclicGame.toDigraph.toSCC .v0, cyclic_not_isTransient_v0⟩
    | .t0 => ⟨playOnceCyclicGame.toDigraph.toSCC .t0,
        playOnceCyclicGame.not_isTransientSCC_of_isSink
          (playOnceCyclicGame.isSink_toSCC_of_isEmpty .t0 cyclic_isEmpty_t0)⟩
    | .t1 => ⟨playOnceCyclicGame.toDigraph.toSCC .t1,
        playOnceCyclicGame.not_isTransientSCC_of_isSink
          (playOnceCyclicGame.isSink_toSCC_of_isEmpty .t1 cyclic_isEmpty_t1)⟩
  invFun ω := vertexToCyclicOutcome ω.1.carrier_nonempty.choose
  left_inv c := by
    cases c <;> exact vertexToCyclicOutcome_eq_of_toSCC_eq (Digraph.SCC.mem_carrier.mp
      (playOnceCyclicGame.toDigraph.toSCC _).carrier_nonempty.choose_spec)
  right_inv := by
    rintro ⟨C, _⟩; dsimp only
    have hv := (Digraph.SCC.mem_carrier.mp C.carrier_nonempty.choose_spec).symm
    cases h : C.carrier_nonempty.choose <;> rw [h] at hv <;> exact Subtype.ext (by
      first | exact hv.symm | exact cyclic_toSCC_v0_eq_v1.trans hv.symm |
        exact cyclic_toSCC_v0_eq_v2.trans hv.symm)
private def cyclicOrderRank : Fin 3 → CyclicOutcome → Fin 3
  | 0, .cyc => 0 | 0, .t0 => 1 | 0, .t1 => 2
  | 1, .cyc => 0 | 1, .t1 => 1 | 1, .t0 => 2
  | 2, .cyc => 0 | 2, .t0 => 1 | 2, .t1 => 2
private theorem cyclicOrderRank_injective (i : Fin 3) : Injective (cyclicOrderRank i) := by
  fin_cases i <;> intro x y h <;> cases x <;> cases y <;> simp_all [cyclicOrderRank]

/-- Explicit strict preference profile on `playOnceCyclicGame.Outcome` satisfying `ConditionC0`:
every player strictly prefers both terminal outcomes `t0, t1` over the cyclic outcome `cyc`. -/
@[instance_reducible]
noncomputable def playOnceCyclicPref (i : Fin 3) : LinearOrder playOnceCyclicGame.Outcome :=
  transferLinearOrder cyclicOutcomeEquiv.symm
    (LinearOrder.lift' (cyclicOrderRank i) (cyclicOrderRank_injective i))

/-- `playOnceCyclicPref` satisfies condition `ConditionC0`. -/
theorem playOnceCyclicPref_conditionC0 : playOnceCyclicGame.ConditionC0 playOnceCyclicPref := by
  rw [conditionC0_iff]; intro i a ha c hc
  obtain ⟨ma, rfl⟩ := cyclicOutcomeEquiv.surjective a
  obtain ⟨mc, rfl⟩ := cyclicOutcomeEquiv.surjective c
  have hma : ma = .t0 ∨ ma = .t1 := by
    cases ma <;> [exact False.elim (cyclic_not_isSink_v0 (Outcome.isTerminal_iff.mp ha));
      exact .inl rfl; exact .inr rfl]
  have hmc : mc = .cyc := by
    cases mc <;> [rfl;
      exact False.elim ((Outcome.isInner_iff.mp hc)
        (playOnceCyclicGame.isSink_toSCC_of_isEmpty .t0 cyclic_isEmpty_t0));
      exact False.elim ((Outcome.isInner_iff.mp hc)
        (playOnceCyclicGame.isSink_toSCC_of_isEmpty .t1 cyclic_isEmpty_t1))]
  subst hmc
  change (transferLinearOrder cyclicOutcomeEquiv.symm
    (LinearOrder.lift' (cyclicOrderRank i) (cyclicOrderRank_injective i))).lt _ _
  rw [transferLinearOrder_lt_iff, cyclicOutcomeEquiv.symm_apply_apply,
    cyclicOutcomeEquiv.symm_apply_apply]
  fin_cases i <;> rcases hma with rfl | rfl <;> decide

/-- Explicit pure strategy profile `v0 ↦ v2`, `v1 ↦ v2`, `v2 ↦ t0` realizing terminal outcome
`t0` in `playOnceCyclicGame`. -/
def playOnceCyclicNE : playOnceCyclicGame.StrategyProfile := fun _ v ↦ match v with
  | ⟨⟨.v0, _⟩, _⟩ => ⟨.v2, PLift.up rfl⟩ | ⟨⟨.v1, _⟩, _⟩ => ⟨.v2, PLift.up rfl⟩
  | ⟨⟨.v2, _⟩, _⟩ => ⟨.t0, PLift.up rfl⟩
  | ⟨⟨.t0, h⟩, _⟩ => False.elim (not_nonempty_iff.mpr cyclic_isEmpty_t0 h)
  | ⟨⟨.t1, h⟩, _⟩ => False.elim (not_nonempty_iff.mpr cyclic_isEmpty_t1 h)

private theorem cyclic_step_v0 (x : playOnceCyclicGame.StrategyProfile) :
    playOnceCyclicGame.step x .v0 = (x 0 ⟨⟨.v0, cyclic_nonempty_of .v0 .v1 rfl⟩, rfl⟩).1 :=
  playOnceCyclicGame.step_eq_of_playerOf x (cyclic_nonempty_of .v0 .v1 rfl) rfl
private theorem cyclic_step_v1 (x : playOnceCyclicGame.StrategyProfile) :
    playOnceCyclicGame.step x .v1 = (x 1 ⟨⟨.v1, cyclic_nonempty_of .v1 .v2 rfl⟩, rfl⟩).1 :=
  playOnceCyclicGame.step_eq_of_playerOf x (cyclic_nonempty_of .v1 .v2 rfl) rfl
private theorem cyclic_step_v2 (x : playOnceCyclicGame.StrategyProfile) :
    playOnceCyclicGame.step x .v2 = (x 2 ⟨⟨.v2, cyclic_nonempty_of .v2 .v0 rfl⟩, rfl⟩).1 :=
  playOnceCyclicGame.step_eq_of_playerOf x (cyclic_nonempty_of .v2 .v0 rfl) rfl
private theorem cyclic_init : playOnceCyclicGame.init = .v0 := rfl
private theorem cyclic_nf_t0 (x : playOnceCyclicGame.StrategyProfile)
    (h0 : (x 0 ⟨⟨.v0, cyclic_nonempty_of .v0 .v1 rfl⟩, rfl⟩).1 = .v2)
    (h2 : (x 2 ⟨⟨.v2, cyclic_nonempty_of .v2 .v0 rfl⟩, rfl⟩).1 = .t0) :
    playOnceCyclicGame.normalForm x = cyclicOutcomeEquiv .t0 := by
  have hp2 : playOnceCyclicGame.play x 2 = .t0 := by
    simp only [playOnceCyclicGame.play_succ, playOnceCyclicGame.play_zero, cyclic_init]
    rw [cyclic_step_v0, h0, cyclic_step_v2, h2]
  exact Subtype.ext (playOnceCyclicGame.normalForm_eq_of_terminal x cyclic_isEmpty_t0 hp2)

/-- `playOnceCyclicNE` is a pure Nash equilibrium of `(playOnceCyclicGame.normalForm,
playOnceCyclicPref)`. -/
theorem playOnceCyclicNE_isNashEquilibriumPref :
    IsNashEquilibriumPref playOnceCyclicGame.normalForm playOnceCyclicPref playOnceCyclicNE := by
  rw [isNashEquilibriumPref_iff]; intro i yi
  rw [cyclic_nf_t0 playOnceCyclicNE rfl rfl]
  change (transferLinearOrder cyclicOutcomeEquiv.symm
    (LinearOrder.lift' (cyclicOrderRank i) (cyclicOrderRank_injective i))).le _ _
  rw [transferLinearOrder_le_iff, cyclicOutcomeEquiv.symm_apply_apply]
  fin_cases i
  · let x' := Function.update playOnceCyclicNE 0 yi
    change cyclicOrderRank 0 (cyclicOutcomeEquiv.symm (playOnceCyclicGame.normalForm x')) ≤ _
    have hw := (yi ⟨⟨.v0, cyclic_nonempty_of .v0 .v1 rfl⟩, rfl⟩).2.down
    cases h0 : (yi ⟨⟨.v0, cyclic_nonempty_of .v0 .v1 rfl⟩, rfl⟩).1 with
    | v0 | t0 | t1 => simp [playOnceCyclicAdj, h0] at hw
    | v1 =>
      have hp3 : playOnceCyclicGame.play x' 3 = .t0 := by
        simp only [playOnceCyclicGame.play_succ, playOnceCyclicGame.play_zero, cyclic_init]
        rw [cyclic_step_v0, show (x' 0 _).1 = .v1 from h0, cyclic_step_v1,
          show (x' 1 _).1 = .v2 from rfl, cyclic_step_v2]; rfl
      rw [show playOnceCyclicGame.normalForm x' = cyclicOutcomeEquiv .t0 from
        Subtype.ext (playOnceCyclicGame.normalForm_eq_of_terminal x' cyclic_isEmpty_t0 hp3),
        cyclicOutcomeEquiv.symm_apply_apply]; exact le_rfl
    | v2 => rw [cyclic_nf_t0 x' h0 rfl, cyclicOutcomeEquiv.symm_apply_apply]; exact le_rfl
  · let x' := Function.update playOnceCyclicNE 1 yi
    change cyclicOrderRank 1 (cyclicOutcomeEquiv.symm (playOnceCyclicGame.normalForm x')) ≤ _
    rw [cyclic_nf_t0 x' rfl rfl, cyclicOutcomeEquiv.symm_apply_apply]; exact le_rfl
  · let x' := Function.update playOnceCyclicNE 2 yi
    change cyclicOrderRank 2 (cyclicOutcomeEquiv.symm (playOnceCyclicGame.normalForm x')) ≤ _
    have hw := (yi ⟨⟨.v2, cyclic_nonempty_of .v2 .v0 rfl⟩, rfl⟩).2.down
    cases h2 : (yi ⟨⟨.v2, cyclic_nonempty_of .v2 .v0 rfl⟩, rfl⟩).1 with
    | v1 | v2 | t1 => simp [playOnceCyclicAdj, h2] at hw
    | t0 => rw [cyclic_nf_t0 x' rfl h2, cyclicOutcomeEquiv.symm_apply_apply]; exact le_rfl
    | v0 =>
      have hper : ∀ t : ℕ, playOnceCyclicGame.play x' t = .v0 ∨
          playOnceCyclicGame.play x' t = .v2 := fun t ↦ by
        induction t with
        | zero => rw [playOnceCyclicGame.play_zero, cyclic_init]; exact .inl rfl
        | succ t iht =>
          rw [playOnceCyclicGame.play_succ]
          rcases iht with ht | ht
          · rw [ht, cyclic_step_v0, show (x' 0 _).1 = .v2 from rfl]; exact .inr rfl
          · rw [ht, cyclic_step_v2]; exact .inl h2
      have hnf : playOnceCyclicGame.normalForm x' = cyclicOutcomeEquiv .cyc := Subtype.ext (by
        rw [playOnceCyclicGame.normalForm_val]
        rcases hper (Fintype.card PlayOnceCyclicVertex) with h5 | h5 <;>
          [rw [h5]; (rw [h5]; exact cyclic_toSCC_v0_eq_v2.symm)]; rfl)
      rw [hnf, cyclicOutcomeEquiv.symm_apply_apply]; decide

end Papers.arxiv_2406_14587

end
