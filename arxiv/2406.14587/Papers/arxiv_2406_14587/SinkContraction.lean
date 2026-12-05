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

import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Sink Component Contraction for Deterministic Graphical Games

Formalizes Remark 1 of Butyrin, Gurvich, Lutsenko, Naumova, and Peskin (`arXiv:2406.14587v1`,
Subsection `\ref{ss-01}`): contracting a sink SCC `S` of a finite deterministic graphical (DG) game
structure `G` into a single dead-end terminal vertex `.sink`, preserving `IsPlayOnce` and
`ConditionC0`, lifting Nash equilibria, and strictly decreasing `playOnceMeasure` whenever `S`
contains a non-terminal position.

## Source correspondence

- `arXiv:2406.14587v1` (`main.tex`, Subsection `\ref{ss-01}`,
  Remark 1, lines 731–740).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory GraphicalGame Relation

section SinkContractionTheory

universe uι uV uE

variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

private theorem eq_of_reflTransGen_of_isEmpty (G : GraphicalGame ι V) {u v : V}
    (hu : IsEmpty (Σ w : V, u ⟶ w)) (hreach : ReflTransGen G.toDigraph.Adj u v) : u = v := by
  induction hreach using ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x z hxz _ _ => exact hu.elim ⟨z, (G.toDigraph_adj.mp hxz).some⟩

/-! ### 1. Sink-Contracted Quiver and Game Structure -/

/-- Vertex type obtained by contracting an SCC `S` of `G.toDigraph` into a single dead-end
terminal vertex `.sink`, keeping all vertices outside `S.carrier`. -/
inductive ContractSinkVertex (G : GraphicalGame ι V) (S : G.toDigraph.SCC) : Type uV
  | outside (v : V) (hv : v ∉ S.carrier) : ContractSinkVertex G S
  | sink : ContractSinkVertex G S

/-- Explicit bijection between `ContractSinkVertex G S` and `{v : V // v ∉ S.carrier} ⊕ Unit`. -/
def contractSinkEquivSum (G : GraphicalGame ι V) (S : G.toDigraph.SCC) :
    ContractSinkVertex G S ≃ {v : V // v ∉ S.carrier} ⊕ Unit where
  toFun | .outside v hv => Sum.inl ⟨v, hv⟩ | .sink => Sum.inr ()
  invFun | Sum.inl v => .outside v.1 v.2 | Sum.inr () => .sink
  left_inv | .outside _ _ => rfl | .sink => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr () => rfl

noncomputable instance instFintypeContractSinkVertex [Fintype V]
    (G : GraphicalGame ι V) (S : G.toDigraph.SCC) : Fintype (ContractSinkVertex G S) := by
  classical exact Fintype.ofEquiv _ (contractSinkEquivSum G S).symm

/-- Directed edges in the sink-contracted quiver: arcs among vertices outside `S` are preserved,
arcs entering `S` are redirected to `.sink`, and `.sink` has no outgoing edges. -/
inductive ContractSinkEdge (G : GraphicalGame ι V) (S : G.toDigraph.SCC) :
    ContractSinkVertex G S → ContractSinkVertex G S → Type (max uV uE)
  | between {u v : V} (hu : u ∉ S.carrier) (hv : v ∉ S.carrier) (e : u ⟶ v) :
      ContractSinkEdge G S (.outside u hu) (.outside v hv)
  | toSink {u : V} (hu : u ∉ S.carrier) {w : V} (hw : w ∈ S.carrier) (e : u ⟶ w) :
      ContractSinkEdge G S (.outside u hu) .sink

instance instQuiverContractSinkVertex (G : GraphicalGame ι V) (S : G.toDigraph.SCC) :
    Quiver (ContractSinkVertex G S) where
  Hom := ContractSinkEdge G S

/-- `.sink` has no outgoing moves in `ContractSinkVertex G S`. -/
theorem isEmpty_outgoing_sink (G : GraphicalGame ι V) (S : G.toDigraph.SCC) :
    IsEmpty (Σ w : ContractSinkVertex G S,
      (ContractSinkVertex.sink : ContractSinkVertex G S) ⟶ w) :=
  ⟨fun ⟨_, e⟩ ↦ nomatch e⟩

private def contractSinkOutEdgeHom {G : GraphicalGame ι V} {S : G.toDigraph.SCC} :
    {a b : ContractSinkVertex G S} → ContractSinkEdge G S a b →
      (match a with | .outside u _ => Σ w : V, u ⟶ w | .sink => PUnit.{max uV uE + 1})
  | _, _, .between _ _ e => ⟨_, e⟩
  | _, _, .toSink _ _ e => ⟨_, e⟩

/-- Convert an outgoing move from `.outside u hu` back into an outgoing move from `u` in `G`. -/
def contractSinkOutEdge {G : GraphicalGame ι V} {S : G.toDigraph.SCC} {u : V} {hu : u ∉ S.carrier}
    (p : Σ w : ContractSinkVertex G S, ContractSinkVertex.outside u hu ⟶ w) : Σ w : V, u ⟶ w :=
  contractSinkOutEdgeHom p.2

theorem contractSinkOutEdge_nonempty {G : GraphicalGame ι V} {S : G.toDigraph.SCC}
    {u : V} {hu : u ∉ S.carrier}
    (hne : Nonempty (Σ w : ContractSinkVertex G S, ContractSinkVertex.outside u hu ⟶ w)) :
    Nonempty (Σ w : V, u ⟶ w) := ⟨contractSinkOutEdge hne.some⟩

/-- Convert an outgoing move from `u ∉ S.carrier` in `G` into a move in `ContractSinkVertex`. -/
noncomputable def contractSinkInEdge (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    {u : V} (hu : u ∉ S.carrier) (m : Σ w : V, u ⟶ w) :
    Σ w' : ContractSinkVertex G S, ContractSinkVertex.outside u hu ⟶ w' := by
  classical exact if hmS : m.1 ∈ S.carrier then ⟨.sink, .toSink hu hmS m.2⟩
    else ⟨.outside m.1 hmS, .between hu hmS m.2⟩

@[simp]
theorem contractSinkOutEdge_inEdge (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    {u : V} (hu : u ∉ S.carrier) (m : Σ w : V, u ⟶ w) :
    contractSinkOutEdge (contractSinkInEdge G S hu m) = m := by
  classical dsimp only [contractSinkOutEdge, contractSinkInEdge]
  by_cases hmS : m.1 ∈ S.carrier
  · rw [dite_eq_left_of_eq_true (eq_true hmS)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hmS)]; rfl

@[simp]
theorem contractSinkInEdge_outEdge (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    {u : V} (hu : u ∉ S.carrier)
    (p : Σ w' : ContractSinkVertex G S, ContractSinkVertex.outside u hu ⟶ w') :
    contractSinkInEdge G S hu (contractSinkOutEdge p) = p := by
  classical rcases p with ⟨_, e⟩; cases e with
  | between _ hv' _ =>
    dsimp only [contractSinkOutEdge, contractSinkOutEdgeHom, contractSinkInEdge]
    rw [dite_eq_right_of_eq_false (eq_false hv')]
  | toSink _ hw _ =>
    dsimp only [contractSinkOutEdge, contractSinkOutEdgeHom, contractSinkInEdge]
    rw [dite_eq_left_of_eq_true (eq_true hw)]

/-- Sink-contracted DG game structure `G / S` when `G.init ∉ S.carrier`, obtained by collapsing
sink SCC `S` into the dead-end terminal vertex `.sink`. -/
def contractSink (G : GraphicalGame ι V) (S : G.toDigraph.SCC) (hinit : G.init ∉ S.carrier) :
    GraphicalGame ι (ContractSinkVertex G S) where
  playerOf
    | ⟨.sink, hne⟩ => False.elim ((isEmpty_outgoing_sink G S).elim hne.some)
    | ⟨.outside u _, hne⟩ => G.playerOf ⟨u, contractSinkOutEdge_nonempty hne⟩
  init := .outside G.init hinit

@[simp]
theorem contractSink_init (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) : (contractSink G S hinit).init = .outside G.init hinit := by rfl

theorem contractSink_sink_mem_terminals (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) :
    (ContractSinkVertex.sink : ContractSinkVertex G S) ∈ (contractSink G S hinit).terminals :=
  (contractSink G S hinit).mem_terminals_iff.mpr (isEmpty_outgoing_sink G S)

theorem contractSink_outside_mem_terminals_iff (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) {u : V} (hu : u ∉ S.carrier) :
    ContractSinkVertex.outside u hu ∈ (contractSink G S hinit).terminals ↔ u ∈ G.terminals := by
  rw [GraphicalGame.mem_terminals_iff, GraphicalGame.mem_terminals_iff]
  exact ⟨fun h ↦ ⟨fun m ↦ h.elim (contractSinkInEdge G S hu m)⟩,
    fun h ↦ ⟨fun p ↦ h.elim (contractSinkOutEdge p)⟩⟩

/-- Contraction of a sink component preserves the play-once property `IsPlayOnce`. -/
theorem contractSink_isPlayOnce (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) (hpo : G.IsPlayOnce) : (contractSink G S hinit).IsPlayOnce := by
  rw [isPlayOnce_def] at hpo ⊢
  intro i
  refine ⟨fun ⟨⟨va, hnea⟩, ha⟩ ⟨⟨vb, hneb⟩, hb⟩ ↦ ?_⟩
  rcases va with ⟨ua, hua⟩ | _
  · rcases vb with ⟨ub, hub⟩ | _
    · have hu : ua = ub := congrArg (fun z ↦ z.1.1) ((hpo i).elim
        ⟨⟨ua, contractSinkOutEdge_nonempty hnea⟩, ha⟩
        ⟨⟨ub, contractSinkOutEdge_nonempty hneb⟩, hb⟩)
      subst hu; rfl
    · exact False.elim ((isEmpty_outgoing_sink G S).elim hneb.some)
  · exact False.elim ((isEmpty_outgoing_sink G S).elim hnea.some)

/-! ### 2. Reachability and Outcome Equivalence -/

private theorem eq_sink_of_reflTransGen (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hinit : G.init ∉ S.carrier) {y : ContractSinkVertex G S}
    (hreach : ReflTransGen (contractSink G S hinit).toDigraph.Adj .sink y) : y = .sink :=
  (eq_of_reflTransGen_of_isEmpty (contractSink G S hinit) (isEmpty_outgoing_sink G S) hreach).symm

private theorem reflTransGen_outside_iff (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) {u v : V} (hu : u ∉ S.carrier)
    (hv : v ∉ S.carrier) :
    ReflTransGen (contractSink G S hinit).toDigraph.Adj (.outside u hu) (.outside v hv) ↔
      ReflTransGen G.toDigraph.Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have aux : ∀ {x y}, ReflTransGen (contractSink G S hinit).toDigraph.Adj x y →
        ∀ u (hu : u ∉ S.carrier) v (hv : v ∉ S.carrier),
          x = .outside u hu → y = .outside v hv → ReflTransGen G.toDigraph.Adj u v := by
      intro x y hr; induction hr using ReflTransGen.head_induction_on with
      | refl => intro u _ v _ hx hy; cases hx.symm.trans hy; exact .refl
      | @head a b hab hbc ih =>
        intro u hu v hv hx hy; subst hx
        rcases b with ⟨vb, hvb⟩ | _
        · cases ((toDigraph_adj _).mp hab).some with
          | between _ _ e => exact .head (G.toDigraph_adj.mpr ⟨e⟩) (ih vb hvb v hv rfl hy)
        · cases (eq_sink_of_reflTransGen G hinit hbc).symm.trans hy
    exact aux h u hu v hv rfl rfl
  · induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab hbc ih =>
      by_cases hbS : b ∈ S.carrier
      · exact False.elim (hv (hS.mem_carrier_of_reflTransGen hbS hbc))
      · exact .head ((toDigraph_adj _).mpr ⟨.between hu hbS (G.toDigraph_adj.mp hab).some⟩)
          (ih hbS)

private theorem not_sink_mem_of_outside_mem (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hinit : G.init ∉ S.carrier) {C : (contractSink G S hinit).toDigraph.SCC}
    {u : V} {hu : u ∉ S.carrier} (hu_mem : ContractSinkVertex.outside u hu ∈ C.carrier) :
    (ContractSinkVertex.sink : ContractSinkVertex G S) ∉ C.carrier := fun hs ↦ by
  obtain ⟨h1, _⟩ := Digraph.toSCC_eq_iff.mp
    ((Digraph.SCC.mem_carrier.mp hs).trans (Digraph.SCC.mem_carrier.mp hu_mem).symm)
  cases eq_sink_of_reflTransGen G hinit h1

private theorem exists_outside_of_not_sink_mem (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hinit : G.init ∉ S.carrier) {C : (contractSink G S hinit).toDigraph.SCC}
    (hns : (ContractSinkVertex.sink : ContractSinkVertex G S) ∉ C.carrier) :
    ∃ u : {v : V // v ∉ S.carrier}, ContractSinkVertex.outside u.1 u.2 ∈ C.carrier := by
  obtain ⟨⟨u, hu⟩ | _, hx⟩ := C.carrier_nonempty
  · exact ⟨⟨u, hu⟩, hx⟩
  · exact (hns hx).elim

private theorem outside_scc_eq_iff (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) {u v : V} (hu : u ∉ S.carrier)
    (hv : v ∉ S.carrier) :
    (contractSink G S hinit).toDigraph.toSCC (.outside u hu) =
        (contractSink G S hinit).toDigraph.toSCC (.outside v hv) ↔
      G.toDigraph.toSCC u = G.toDigraph.toSCC v := by
  simp only [Digraph.toSCC_eq_iff, reflTransGen_outside_iff G hS hinit]

private theorem not_isTransientSCC_orig_of_outside (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) {ω' : (contractSink G S hinit).Outcome}
    {u : V} (hu : u ∉ S.carrier) (hu_mem : ContractSinkVertex.outside u hu ∈ ω'.1.carrier) :
    ¬ G.IsTransientSCC (G.toDigraph.toSCC u) := by
  rw [isTransientSCC_iff]; rintro ⟨w, hcar, hne, hnloop⟩
  have hu_in : u ∈ (G.toDigraph.toSCC u).carrier := rfl
  rw [hcar, Set.mem_singleton_iff] at hu_in; subst hu_in
  have hns := not_sink_mem_of_outside_mem G hinit hu_mem
  have hcar' : ω'.1.carrier = {.outside u hu} := by
    ext z; rcases z with ⟨vz, hvz⟩ | _
    · rw [Set.mem_singleton_iff]; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hu_mem⟩
      have hin : vz ∈ (G.toDigraph.toSCC u).carrier := Digraph.SCC.mem_carrier.mpr
        ((outside_scc_eq_iff G hS hinit hvz hu).mp
          ((Digraph.SCC.mem_carrier.mp hz).trans (Digraph.SCC.mem_carrier.mp hu_mem).symm))
      rw [hcar, Set.mem_singleton_iff] at hin; subst hin; rfl
    · exact ⟨fun h ↦ (hns h).elim, fun h ↦ by cases h⟩
  exact ω'.2 (isTransientSCC_iff.mpr ⟨.outside u hu, hcar',
    ⟨contractSinkInEdge G S hu hne.some⟩, ⟨fun | .between _ _ e' => hnloop.false e'⟩⟩)

private theorem not_isTransientSCC_contractSink_of_orig (G : GraphicalGame ι V)
    {S : G.toDigraph.SCC} (hS : S.IsSink) (hinit : G.init ∉ S.carrier) {ω : G.Outcome}
    (hωS : ω.1 ≠ S) {u : V} (hu_mem : u ∈ ω.1.carrier) (huS : u ∉ S.carrier) :
    ¬ (contractSink G S hinit).IsTransientSCC
      ((contractSink G S hinit).toDigraph.toSCC (.outside u huS)) := by
  rw [isTransientSCC_iff]; rintro ⟨v, hcar, hne, hnloop⟩
  have hv_mem : ContractSinkVertex.outside u huS ∈
      ((contractSink G S hinit).toDigraph.toSCC (.outside u huS)).carrier := rfl
  rw [hcar, Set.mem_singleton_iff] at hv_mem; cases hv_mem
  have hcar_orig : ω.1.carrier = {u} := by
    ext z; rw [Set.mem_singleton_iff]; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hu_mem⟩
    have hzS : z ∉ S.carrier := fun hzS ↦ hωS
      ((Digraph.SCC.mem_carrier.mp hz).symm.trans (Digraph.SCC.mem_carrier.mp hzS))
    have hin : ContractSinkVertex.outside z hzS ∈
        ((contractSink G S hinit).toDigraph.toSCC (.outside u huS)).carrier :=
      Digraph.SCC.mem_carrier.mpr ((outside_scc_eq_iff G hS hinit hzS huS).mpr
        ((Digraph.SCC.mem_carrier.mp hz).trans (Digraph.SCC.mem_carrier.mp hu_mem).symm))
    rw [hcar, Set.mem_singleton_iff] at hin; exact ContractSinkVertex.outside.inj hin
  exact ω.2 (isTransientSCC_iff.mpr
    ⟨u, hcar_orig, ⟨contractSinkOutEdge hne.some⟩, ⟨fun e ↦ hnloop.false (.between huS huS e)⟩⟩)

private theorem exists_orig_outside_mem {V : Type uV} {D : Digraph V} {C S : D.SCC} (hCS : C ≠ S) :
    ∃ u : V, u ∈ C.carrier ∧ u ∉ S.carrier := by
  obtain ⟨u, hu⟩ := C.carrier_nonempty
  exact ⟨u, hu, fun huS ↦ hCS ((Digraph.SCC.mem_carrier.mp hu).symm.trans
    (Digraph.SCC.mem_carrier.mp huS))⟩

private noncomputable def contractSinkOutcomeFwd (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) (ω' : (contractSink G S hinit).Outcome) :
    G.Outcome := by
  classical
  exact if hs : (ContractSinkVertex.sink : ContractSinkVertex G S) ∈ ω'.1.carrier then
    G.toOutcomeOfIsSink S hS
  else
    let hrep := exists_outside_of_not_sink_mem G hinit hs
    ⟨G.toDigraph.toSCC hrep.choose.1,
      not_isTransientSCC_orig_of_outside G hS hinit hrep.choose.2 hrep.choose_spec⟩

private noncomputable def contractSinkOutcomeBwd (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) (ω : G.Outcome) :
    (contractSink G S hinit).Outcome := by
  classical
  exact if hωS : ω.1 = S then
    ⟨(contractSink G S hinit).toDigraph.toSCC .sink,
      not_isTransientSCC_of_isSink _ ((contractSink G S hinit).isSink_toSCC_of_isEmpty .sink
        (isEmpty_outgoing_sink G S))⟩
  else
    let hrep := exists_orig_outside_mem hωS
    ⟨(contractSink G S hinit).toDigraph.toSCC (.outside hrep.choose hrep.choose_spec.2),
      not_isTransientSCC_contractSink_of_orig G hS hinit hωS hrep.choose_spec.1
        hrep.choose_spec.2⟩

/-- Canonical bijection of outcome sets induced by contracting a sink strongly connected component
`S` into a single dead-end terminal vertex `.sink`. -/
noncomputable def contractSinkOutcomeEquiv (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) :
    (contractSink G S hinit).Outcome ≃ G.Outcome where
  toFun := contractSinkOutcomeFwd G hS hinit
  invFun := contractSinkOutcomeBwd G hS hinit
  left_inv ω' := by
    classical
    by_cases hs : (ContractSinkVertex.sink : ContractSinkVertex G S) ∈ ω'.1.carrier
    · simp only [contractSinkOutcomeFwd, dite_eq_left_of_eq_true (eq_true hs),
        contractSinkOutcomeBwd]
      split_ifs with heq
      · exact Subtype.ext (Digraph.SCC.mem_carrier.mp hs)
      · exact (heq (G.toOutcomeOfIsSink_val S hS)).elim
    · simp only [contractSinkOutcomeFwd, dite_eq_right_of_eq_false (eq_false hs),
        contractSinkOutcomeBwd]
      set hrep := exists_outside_of_not_sink_mem G hinit hs
      split_ifs with heq
      · exact (hrep.choose.2 (Digraph.SCC.mem_carrier.mpr heq)).elim
      · set hrep2 := exists_orig_outside_mem heq
        exact Subtype.ext (((outside_scc_eq_iff G hS hinit hrep2.choose_spec.2 hrep.choose.2).mpr
          (Digraph.SCC.mem_carrier.mp hrep2.choose_spec.1)).trans
          (Digraph.SCC.mem_carrier.mp hrep.choose_spec))
  right_inv ω := by
    classical
    by_cases hωS : ω.1 = S
    · have hs : (ContractSinkVertex.sink : ContractSinkVertex G S) ∈
          ((contractSink G S hinit).toDigraph.toSCC .sink).carrier := rfl
      simp only [contractSinkOutcomeBwd, dite_eq_left_of_eq_true (eq_true hωS),
        contractSinkOutcomeFwd, dite_eq_left_of_eq_true (eq_true hs)]
      exact Subtype.ext ((G.toOutcomeOfIsSink_val S hS).trans hωS.symm)
    · simp only [contractSinkOutcomeBwd, dite_eq_right_of_eq_false (eq_false hωS)]
      set hrep := exists_orig_outside_mem hωS
      have hnotSink := not_sink_mem_of_outside_mem G hinit
        (Digraph.SCC.mem_carrier_self (contractSink G S hinit).toDigraph
          (.outside hrep.choose hrep.choose_spec.2))
      simp only [contractSinkOutcomeFwd, dite_eq_right_of_eq_false (eq_false hnotSink)]
      set hrep2 := exists_outside_of_not_sink_mem G hinit hnotSink
      exact Subtype.ext (((outside_scc_eq_iff G hS hinit hrep2.choose.2 hrep.choose_spec.2).mp
        (Digraph.SCC.mem_carrier.mp hrep2.choose_spec)).trans
        (Digraph.SCC.mem_carrier.mp hrep.choose_spec.1))

@[simp]
theorem contractSinkOutcomeEquiv_sink (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) {ω' : (contractSink G S hinit).Outcome}
    (hs : (ContractSinkVertex.sink : ContractSinkVertex G S) ∈ ω'.1.carrier) :
    contractSinkOutcomeEquiv G hS hinit ω' = G.toOutcomeOfIsSink S hS := by
  classical
  change contractSinkOutcomeFwd G hS hinit ω' = G.toOutcomeOfIsSink S hS
  rw [contractSinkOutcomeFwd, dite_eq_left_of_eq_true (eq_true hs)]

theorem contractSinkOutcomeEquiv_outside (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) {ω' : (contractSink G S hinit).Outcome}
    {u : V} (hu : u ∉ S.carrier) (hu_mem : ContractSinkVertex.outside u hu ∈ ω'.1.carrier) :
    (contractSinkOutcomeEquiv G hS hinit ω').1 = G.toDigraph.toSCC u := by
  classical
  have hnotSink := not_sink_mem_of_outside_mem G hinit hu_mem
  change (contractSinkOutcomeFwd G hS hinit ω').1 = G.toDigraph.toSCC u
  rw [contractSinkOutcomeFwd, dite_eq_right_of_eq_false (eq_false hnotSink)]
  set hrep := exists_outside_of_not_sink_mem G hinit hnotSink
  exact (outside_scc_eq_iff G hS hinit hrep.choose.2 hu).mp
    ((Digraph.SCC.mem_carrier.mp hrep.choose_spec).trans (Digraph.SCC.mem_carrier.mp hu_mem).symm)

/-- Sink contraction preserves the classification of outcomes into terminal vs. inner outcomes. -/
theorem contractSinkOutcomeEquiv_isTerminal_iff (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) (ω' : (contractSink G S hinit).Outcome) :
    (contractSinkOutcomeEquiv G hS hinit ω').IsTerminal ↔ ω'.IsTerminal := by
  classical
  rw [Outcome.isTerminal_iff, Outcome.isTerminal_iff]
  by_cases hs : (ContractSinkVertex.sink : ContractSinkVertex G S) ∈ ω'.1.carrier
  · rw [contractSinkOutcomeEquiv_sink G hS hinit hs, G.toOutcomeOfIsSink_val]
    refine ⟨fun _ ↦ Digraph.SCC.isSink_iff_forall_adj.mpr fun x hx y hxy ↦ ?_, fun _ ↦ hS⟩
    obtain rfl : x = .sink := eq_sink_of_reflTransGen G hinit ((Digraph.toSCC_eq_iff.mp
      ((Digraph.SCC.mem_carrier.mp hs).trans (Digraph.SCC.mem_carrier.mp hx).symm)).1)
    exact False.elim ((isEmpty_outgoing_sink G S).elim ⟨y, ((toDigraph_adj _).mp hxy).some⟩)
  · obtain ⟨u, hu_mem⟩ := exists_outside_of_not_sink_mem G hinit hs
    rw [Digraph.SCC.isSink_iff_forall_adj, Digraph.SCC.isSink_iff_forall_adj,
      contractSinkOutcomeEquiv_outside G hS hinit u.2 hu_mem]
    refine ⟨fun hsink x hx y hxy ↦ ?_, fun hsink' x hx y hxy ↦ ?_⟩
    · rcases x with ⟨vx, hvx⟩ | _
      · have hvx_mem : vx ∈ (G.toDigraph.toSCC u.1).carrier := Digraph.SCC.mem_carrier.mpr
          ((outside_scc_eq_iff G hS hinit hvx u.2).mp
            ((Digraph.SCC.mem_carrier.mp hx).trans (Digraph.SCC.mem_carrier.mp hu_mem).symm))
        cases ((toDigraph_adj _).mp hxy).some with
        | between _ hvy e =>
          exact (Digraph.SCC.mem_carrier.mpr ((outside_scc_eq_iff G hS hinit hvy u.2).mpr
            (Digraph.SCC.mem_carrier.mp (hsink vx hvx_mem _ (G.toDigraph_adj.mpr ⟨e⟩))))).trans
            hu_mem
        | toSink _ hsS e =>
          exact (u.2 ((Digraph.SCC.mem_carrier.mp (hsink vx hvx_mem _
            (G.toDigraph_adj.mpr ⟨e⟩))).symm.trans (Digraph.SCC.mem_carrier.mp hsS))).elim
      · exact (hs hx).elim
    · have hxS : x ∉ S.carrier := fun hxS ↦
        u.2 ((Digraph.SCC.mem_carrier.mp hx).symm.trans (Digraph.SCC.mem_carrier.mp hxS))
      have hx'_mem : ContractSinkVertex.outside x hxS ∈ ω'.1.carrier :=
        (Digraph.SCC.mem_carrier.mpr ((outside_scc_eq_iff G hS hinit hxS u.2).mpr
          (Digraph.SCC.mem_carrier.mp hx))).trans hu_mem
      have he := (G.toDigraph_adj.mp hxy).some
      by_cases hyS : y ∈ S.carrier
      · exact (hs (hsink' (.outside x hxS) hx'_mem .sink
          ((toDigraph_adj _).mpr ⟨.toSink hxS hyS he⟩))).elim
      · have hy'_mem := hsink' (.outside x hxS) hx'_mem (.outside y hyS)
          ((toDigraph_adj _).mpr ⟨.between hxS hyS he⟩)
        exact Digraph.SCC.mem_carrier.mpr ((outside_scc_eq_iff G hS hinit hyS u.2).mp
          ((Digraph.SCC.mem_carrier.mp hy'_mem).trans (Digraph.SCC.mem_carrier.mp hu_mem).symm))

theorem contractSinkOutcomeEquiv_isInner_iff (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    (hS : S.IsSink) (hinit : G.init ∉ S.carrier) (ω' : (contractSink G S hinit).Outcome) :
    (contractSinkOutcomeEquiv G hS hinit ω').IsInner ↔ ω'.IsInner := by
  simp only [Outcome.isInner_iff_not_isTerminal, contractSinkOutcomeEquiv_isTerminal_iff G hS hinit]

/-- Sink contraction preserves condition `ConditionC0` under `transferLinearOrder`. -/
theorem contractSink_conditionC0 (G : GraphicalGame ι V) {S : G.toDigraph.SCC} (hS : S.IsSink)
    (hinit : G.init ∉ S.carrier) (pref : ι → LinearOrder G.Outcome) (hc0 : G.ConditionC0 pref) :
    (contractSink G S hinit).ConditionC0
      (fun i ↦ transferLinearOrder (contractSinkOutcomeEquiv G hS hinit) (pref i)) := by
  rw [conditionC0_iff] at hc0 ⊢
  intro i ωt' hωt' ωc' hωc'; rw [transferLinearOrder_lt_iff]
  exact hc0 i _ ((contractSinkOutcomeEquiv_isTerminal_iff G hS hinit ωt').mpr hωt') _
    ((contractSinkOutcomeEquiv_isInner_iff G hS hinit ωc').mpr hωc')

/-! ### 3. Nash Equilibrium Lifting and `G.init ∈ S.carrier` -/

/-- When `G.init` already lies in a sink SCC `S`, every strategy profile realizes outcome `S`, so
every strategy profile is a pure Nash equilibrium for every preference profile. -/
theorem isNashEquilibriumPref_of_init_mem_isSink [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) {S : G.toDigraph.SCC} (hS : S.IsSink) (hinit : G.init ∈ S.carrier)
    (pref : ι → LinearOrder G.Outcome) (x : G.StrategyProfile) :
    IsNashEquilibriumPref G.normalForm pref x := by
  rw [isNashEquilibriumPref_iff]; intro i yi
  have hx : G.normalForm x = G.toOutcomeOfIsSink S hS := Subtype.ext
    ((G.normalForm_eq_of_mem_sink x hS (t := 0) (by simpa only [play_zero])).trans
      (G.toOutcomeOfIsSink_val S hS).symm)
  have hy : G.normalForm (Function.update x i yi) = G.toOutcomeOfIsSink S hS := Subtype.ext
    ((G.normalForm_eq_of_mem_sink (Function.update x i yi) hS (t := 0)
      (by simpa only [play_zero])).trans (G.toOutcomeOfIsSink_val S hS).symm)
  rw [hx, hy]; exact (pref i).le_refl _

/-- Lift a strategy of `contractSink G S hinit` to a strategy of `G` by assigning an arbitrary
valid move at positions inside `S.carrier`. -/
noncomputable def liftStrategyContractSink (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) (i : ι) (x'i : (contractSink G S hinit).Strategy i) :
    G.Strategy i := by
  classical
  exact fun v ↦ if hvS : v.1.1 ∈ S.carrier then ⟨v.1.2.some.1, v.1.2.some.2⟩ else
    have hne' : Nonempty (Σ w' : ContractSinkVertex G S,
        ContractSinkVertex.outside v.1.1 hvS ⟶ w') :=
      ⟨contractSinkInEdge G S hvS ⟨v.1.2.some.1, v.1.2.some.2⟩⟩
    let p := contractSinkOutEdge (let m := x'i ⟨⟨.outside v.1.1 hvS, hne'⟩, v.2⟩; ⟨m.1, m.2⟩)
    ⟨p.1, p.2⟩

/-- Project a strategy of `G` to a strategy of `contractSink G S hinit`. -/
noncomputable def projStrategyContractSink (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) (i : ι) (xi : G.Strategy i) :
    (contractSink G S hinit).Strategy i :=
  fun ⟨⟨va, hne⟩, hp⟩ ↦ match va, hne, hp with
    | .sink, hne, _ => False.elim ((isEmpty_outgoing_sink G S).elim hne.some)
    | .outside u hu, hne, hp =>
      let p := contractSinkInEdge G S hu
        (let m := xi ⟨⟨u, contractSinkOutEdge_nonempty hne⟩, hp⟩; ⟨m.1, m.2⟩)
      ⟨p.1, p.2⟩

private theorem step_projStrategyContractSink (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hinit : G.init ∉ S.carrier) (y : G.StrategyProfile) {u : V} (hu : u ∉ S.carrier) :
    (contractSink G S hinit).step (fun j ↦ projStrategyContractSink G S hinit j (y j))
        (.outside u hu) =
      by classical exact if h : G.step y u ∈ S.carrier then .sink
        else .outside (G.step y u) h := by
  classical
  by_cases hne : Nonempty (Σ w : V, u ⟶ w)
  · have hne' : Nonempty (Σ w' : ContractSinkVertex G S,
        ContractSinkVertex.outside u hu ⟶ w') := ⟨contractSinkInEdge G S hu hne.some⟩
    rw [(contractSink G S hinit).step_of_nonempty _ hne', G.step_of_nonempty _ hne]
    simp only [projStrategyContractSink, contractSinkInEdge]
    have hstep_eq :
        (y ((contractSink G S hinit).playerOf ⟨.outside u hu, hne'⟩)
          ⟨⟨u, contractSinkOutEdge_nonempty hne'⟩, rfl⟩).1 =
        (y (G.playerOf ⟨u, hne⟩) ⟨⟨u, hne⟩, rfl⟩).1 := rfl
    by_cases hmS : (y (G.playerOf ⟨u, hne⟩) ⟨⟨u, hne⟩, rfl⟩).1 ∈ S.carrier
    · have hmS' : (y ((contractSink G S hinit).playerOf ⟨.outside u hu, hne'⟩)
          ⟨⟨u, contractSinkOutEdge_nonempty hne'⟩, rfl⟩).1 ∈ S.carrier := hstep_eq ▸ hmS
      rw [dite_eq_left_of_eq_true (eq_true hmS'), dite_eq_left_of_eq_true (eq_true hmS)]
    · have hmS' : (y ((contractSink G S hinit).playerOf ⟨.outside u hu, hne'⟩)
          ⟨⟨u, contractSinkOutEdge_nonempty hne'⟩, rfl⟩).1 ∉ S.carrier := hstep_eq ▸ hmS
      rw [dite_eq_right_of_eq_false (eq_false hmS'), dite_eq_right_of_eq_false (eq_false hmS)]
      simp only [hstep_eq]
  · have hemp := not_nonempty_iff.mp hne
    have hemp' : IsEmpty (Σ w' : ContractSinkVertex G S,
        ContractSinkVertex.outside u hu ⟶ w') := ⟨fun p ↦ hemp.elim (contractSinkOutEdge p)⟩
    rw [(contractSink G S hinit).step_of_isEmpty _ hemp', G.step_of_isEmpty _ hemp,
      dite_eq_right_of_eq_false (eq_false hu)]

private theorem card_contractSinkVertex_le [Fintype V] (G : GraphicalGame ι V)
    (S : G.toDigraph.SCC) : Fintype.card (ContractSinkVertex G S) ≤ Fintype.card V := by
  classical
  obtain ⟨s₀, hs₀⟩ := S.carrier_nonempty
  let f : {v : V // v ∉ S.carrier} ⊕ Unit → V | Sum.inl v => v.1 | Sum.inr () => s₀
  have hinj : Function.Injective f := by
    rintro (va | ⟨⟩) (vb | ⟨⟩) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact False.elim (va.2 ((show va.1 = s₀ from hab) ▸ hs₀))
    · exact False.elim (vb.2 ((show vb.1 = s₀ from hab.symm) ▸ hs₀))
    · rfl
  rw [Fintype.card_congr (contractSinkEquivSum G S)]; exact Fintype.card_le_of_injective f hinj

private theorem normalForm_projStrategyContractSink [Fintype V] (G : GraphicalGame ι V)
    {S : G.toDigraph.SCC} (hS : S.IsSink) (hinit : G.init ∉ S.carrier) (y : G.StrategyProfile) :
    contractSinkOutcomeEquiv G hS hinit
      ((contractSink G S hinit).normalForm
        (fun j ↦ projStrategyContractSink G S hinit j (y j))) =
      G.normalForm y := by
  classical
  let G' := contractSink G S hinit
  let y' : G'.StrategyProfile := fun j ↦ projStrategyContractSink G S hinit j (y j)
  by_cases hexS : ∃ t : ℕ, G.play y t ∈ S.carrier
  · let t₀ := Nat.find hexS
    have hplay_prefix : ∀ t ≤ t₀,
        G'.play y' t = if h : G.play y t ∈ S.carrier then ContractSinkVertex.sink
          else ContractSinkVertex.outside (G.play y t) h := by
      intro t ht; induction t with
      | zero =>
        simp only [G'.play_zero, G.play_zero]; change (contractSink G S hinit).init = _
        rw [contractSink_init]; exact (dite_eq_right_of_eq_false (eq_false hinit)).symm
      | succ t ih =>
        rw [G'.play_succ, G.play_succ]
        have ht_notS := Nat.find_min hexS ht
        have ih' := ih (Nat.le_of_lt ht)
        rw [dite_eq_right_of_eq_false (eq_false ht_notS)] at ih'
        rw [ih', step_projStrategyContractSink G S hinit y ht_notS]
    have ht₀_sink : G'.play y' t₀ = ContractSinkVertex.sink := by
      have hspec := hplay_prefix t₀ le_rfl
      rwa [dite_eq_left_of_eq_true (eq_true (Nat.find_spec hexS))] at hspec
    rw [contractSinkOutcomeEquiv_sink G hS hinit (Digraph.SCC.mem_carrier.mpr
      (G'.normalForm_eq_of_terminal y' (isEmpty_outgoing_sink G S) ht₀_sink).symm)]
    exact Subtype.ext ((G.toOutcomeOfIsSink_val S hS).trans
      (G.normalForm_eq_of_mem_sink y hS (Nat.find_spec hexS)).symm)
  · push Not at hexS
    have hplay_all : ∀ t : ℕ, G'.play y' t = ContractSinkVertex.outside (G.play y t) (hexS t) := by
      intro t; induction t with
      | zero =>
        rw [G'.play_zero]; change (contractSink G S hinit).init = _
        rw [contractSink_init]; simp_rw [G.play_zero]
      | succ t ih =>
        have hstep : G.step y (G.play y t) ∉ S.carrier := (G.play_succ y t) ▸ hexS (t + 1)
        rw [G'.play_succ, ih, step_projStrategyContractSink G S hinit y (hexS t),
          dite_eq_right_of_eq_false (eq_false hstep)]; simp only [G.play_succ]
    have hmem' : ContractSinkVertex.outside (G.play y (Fintype.card V)) (hexS _) ∈
        (G'.normalForm y').1.carrier := by
      rw [Digraph.SCC.mem_carrier, G'.normalForm_val, ← hplay_all (Fintype.card V)]
      exact G'.toSCC_play_eq_of_le y' (card_contractSinkVertex_le G S)
    exact Subtype.ext ((contractSinkOutcomeEquiv_outside G hS hinit (hexS _) hmem').trans
      (G.normalForm_val y).symm)

/-- Any pure Nash equilibrium of `(contractSink G S hinit).normalForm` under transferred
preferences lifts to a pure Nash equilibrium of `G.normalForm`. -/
theorem isNashEquilibriumPref_lift_of_contractSink [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) {S : G.toDigraph.SCC} (hS : S.IsSink) (hinit : G.init ∉ S.carrier)
    (pref : ι → LinearOrder G.Outcome) (x' : (contractSink G S hinit).StrategyProfile)
    (hx' : IsNashEquilibriumPref (contractSink G S hinit).normalForm
      (fun i ↦ transferLinearOrder (contractSinkOutcomeEquiv G hS hinit) (pref i)) x') :
    IsNashEquilibriumPref G.normalForm pref
      (fun i ↦ liftStrategyContractSink G S hinit i (x' i)) := by
  rw [isNashEquilibriumPref_iff] at hx' ⊢
  intro i yi
  let x : G.StrategyProfile := fun j ↦ liftStrategyContractSink G S hinit j (x' j)
  let yi' : (contractSink G S hinit).Strategy i := projStrategyContractSink G S hinit i yi
  have hproj_lift : ∀ j v',
      projStrategyContractSink G S hinit j (liftStrategyContractSink G S hinit j (x' j)) v' =
        x' j v' := by
    intro j ⟨⟨va, hne⟩, hp⟩
    rcases va with ⟨u, hu⟩ | _
    · dsimp [projStrategyContractSink, liftStrategyContractSink]
      rw [dite_eq_right_of_eq_false (eq_false hu)]
      rcases hval : x' j ⟨⟨.outside u hu, hne⟩, hp⟩ with ⟨w, e⟩
      cases e with
      | between _ hv' _ =>
        dsimp only [contractSinkOutEdge, contractSinkOutEdgeHom, contractSinkInEdge]
        rw [dite_eq_right_of_eq_false (eq_false hv')]
      | toSink _ hw _ =>
        dsimp only [contractSinkOutEdge, contractSinkOutEdgeHom, contractSinkInEdge]
        rw [dite_eq_left_of_eq_true (eq_true hw)]
    · exact False.elim ((isEmpty_outgoing_sink G S).elim hne.some)
  have hproj_x : (fun j ↦ projStrategyContractSink G S hinit j (x j)) = x' :=
    funext fun j ↦ funext (hproj_lift j)
  have hproj_upd : (fun j ↦ projStrategyContractSink G S hinit j (Function.update x i yi j)) =
      Function.update x' i yi' := funext fun j ↦ funext fun v' ↦ by
    by_cases hij : j = i
    · subst hij; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]; exact hproj_lift j v'
  have hspec := (transferLinearOrder_le_iff _ _).mp (hx' i yi')
  rwa [← hproj_upd, ← hproj_x, normalForm_projStrategyContractSink,
    normalForm_projStrategyContractSink] at hspec

/-! ### 4. Termination Measure and Remark 1 Summary -/

/-- Number of non-terminal positions in `G`. -/
noncomputable def nonTerminalCount [Fintype V] (G : GraphicalGame ι V) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ v ∉ G.terminals).card

theorem nonTerminalCount_def [Fintype V] (G : GraphicalGame ι V) :
    nonTerminalCount G =
      by classical exact (Finset.univ.filter fun v : V ↦ v ∉ G.terminals).card := by rfl

/-- Number of directed adjacency pairs `(u, v)` in `G.toDigraph`. -/
noncomputable def digraphEdgeCount [Fintype V] (G : GraphicalGame ι V) : ℕ := by
  classical exact (Finset.univ.filter fun p : V × V ↦ G.toDigraph.Adj p.1 p.2).card

theorem digraphEdgeCount_def [Fintype V] (G : GraphicalGame ι V) :
    digraphEdgeCount G =
      by classical exact (Finset.univ.filter fun p : V × V ↦ G.toDigraph.Adj p.1 p.2).card := by rfl

/-- Combined well-founded measure `|V| + |V \ V_T| + |E(G)|` decreasing strictly under sink
contraction, reachability pruning, bad-terminal-arc deletion, and forced-move contraction. -/
noncomputable def playOnceMeasure [Fintype V] (G : GraphicalGame ι V) : ℕ :=
  Fintype.card V + nonTerminalCount G + digraphEdgeCount G

theorem playOnceMeasure_def [Fintype V] (G : GraphicalGame ι V) :
    playOnceMeasure G = Fintype.card V + nonTerminalCount G + digraphEdgeCount G := by rfl

theorem nonTerminalCount_contractSink_lt [Fintype V] (G : GraphicalGame ι V)
    {S : G.toDigraph.SCC} (hinit : G.init ∉ S.carrier) {s : V} (hsS : s ∈ S.carrier)
    (hs_nt : s ∉ G.terminals) :
    nonTerminalCount (contractSink G S hinit) < nonTerminalCount G := by
  classical
  let f : {v' : ContractSinkVertex G S // v' ∉ (contractSink G S hinit).terminals} →
      {v : V // v ∉ G.terminals} := fun ⟨v', hv'⟩ ↦ match v' with
    | .outside u hu =>
      ⟨u, fun h ↦ hv' ((contractSink_outside_mem_terminals_iff G S hinit hu).mpr h)⟩
    | .sink => False.elim (hv' (contractSink_sink_mem_terminals G S hinit))
  have hinj : Function.Injective f := by
    rintro ⟨⟨ua, _⟩ | _, hva⟩ ⟨⟨ub, _⟩ | _, hvb⟩ hab
    · obtain rfl : ua = ub := Subtype.ext_iff.mp hab; rfl
    all_goals exact False.elim (by first
      | exact hva (contractSink_sink_mem_terminals G S hinit)
      | exact hvb (contractSink_sink_mem_terminals G S hinit))
  rw [nonTerminalCount, nonTerminalCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  convert Fintype.card_lt_of_injective_of_notMem f hinj (b := ⟨s, hs_nt⟩) (by
    rintro ⟨⟨⟨ua, hua⟩ | _, hva⟩, ha⟩
    · exact hua ((show ua = s from Subtype.ext_iff.mp ha) ▸ hsS)
    · exact hva (contractSink_sink_mem_terminals G S hinit)) using 2

theorem digraphEdgeCount_contractSink_le [Fintype V] (G : GraphicalGame ι V)
    {S : G.toDigraph.SCC} (hinit : G.init ∉ S.carrier) :
    digraphEdgeCount (contractSink G S hinit) ≤ digraphEdgeCount G := by
  classical
  have hex_sink : ∀ u (hu : u ∉ S.carrier),
      (contractSink G S hinit).toDigraph.Adj (.outside u hu) .sink →
      ∃ w ∈ S.carrier, G.toDigraph.Adj u w := fun u hu h ↦ by
    cases ((toDigraph_adj _).mp h).some with
    | toSink _ hw e' => exact ⟨_, hw, G.toDigraph_adj.mpr ⟨e'⟩⟩
  let f : {p : ContractSinkVertex G S × ContractSinkVertex G S //
        (contractSink G S hinit).toDigraph.Adj p.1 p.2} →
      {p : V × V // G.toDigraph.Adj p.1 p.2} := fun ⟨⟨a, b⟩, hab⟩ ↦ match a, b with
    | .sink, _ => False.elim ((isEmpty_outgoing_sink G S).elim ⟨_, ((toDigraph_adj _).mp hab).some⟩)
    | .outside u hu, .outside v hv => ⟨(u, v), G.toDigraph_adj.mpr
        ⟨match ((toDigraph_adj _).mp hab).some with | .between _ _ e' => e'⟩⟩
    | .outside u hu, .sink => let hw := hex_sink u hu hab; ⟨(u, hw.choose), hw.choose_spec.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨u₁, hu₁⟩ | _, b₁⟩, h₁⟩ ⟨⟨⟨u₂, hu₂⟩ | _, b₂⟩, h₂⟩ heq
    · rcases b₁ with ⟨v₁, hv₁⟩ | _ <;> rcases b₂ with ⟨v₂, hv₂⟩ | _
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp heq); rfl
      · exact False.elim (hv₁ ((show v₁ = (hex_sink u₂ hu₂ h₂).choose from
          (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).2) ▸ (hex_sink u₂ hu₂ h₂).choose_spec.1))
      · exact False.elim (hv₂ ((show (hex_sink u₁ hu₁ h₁).choose = v₂ from
          (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).2) ▸ (hex_sink u₁ hu₁ h₁).choose_spec.1))
      · obtain rfl : u₁ = u₂ := (Prod.ext_iff.mp (Subtype.ext_iff.mp heq)).1; rfl
    all_goals exact False.elim ((isEmpty_outgoing_sink G S).elim ⟨_,
      ((toDigraph_adj _).mp (by first | exact h₁ | exact h₂)).some⟩)
  rw [digraphEdgeCount, digraphEdgeCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  convert Fintype.card_le_of_injective f hinj using 2

/-- `playOnceMeasure` strictly decreases under sink contraction whenever `S.carrier` contains at
least one non-terminal vertex. -/
theorem playOnceMeasure_contractSink_lt [Fintype V] (G : GraphicalGame ι V)
    {S : G.toDigraph.SCC} (hinit : G.init ∉ S.carrier) {s : V} (hsS : s ∈ S.carrier)
    (hs_nt : s ∉ G.terminals) : playOnceMeasure (contractSink G S hinit) < playOnceMeasure G := by
  have := card_contractSinkVertex_le G S
  have := nonTerminalCount_contractSink_lt G hinit hsS hs_nt
  have := digraphEdgeCount_contractSink_le G hinit
  simp only [playOnceMeasure]; omega

private theorem exists_terminal_play_to_sink_aux (G : GraphicalGame ι V) {S : G.toDigraph.SCC}
    {u v : V} (hv : v ∈ S.carrier) (huv : ReflTransGen G.toDigraph.Adj u v) :
    ∃ x : G.StrategyProfile, ∃ t : ℕ, (G.step x)^[t] u ∈ S.carrier := by
  classical
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact ⟨fun _ w ↦ ⟨w.1.2.some.1, w.1.2.some.2⟩, 0, hv⟩
  | @head a b hab _ ih =>
    obtain ⟨x, t, ht⟩ := ih
    by_cases hex_a : ∃ r < t, (G.step x)^[r] b = a
    · obtain ⟨r, hr_lt, hr_eq⟩ := hex_a
      refine ⟨x, t - r, ?_⟩
      rwa [← hr_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hr_lt)]
    · push Not at hex_a
      have he_ab := (G.toDigraph_adj.mp hab).some
      let x' : G.StrategyProfile := fun j w ↦ if hwa : w.1.1 = a then ⟨b, hwa ▸ he_ab⟩ else x j w
      have hagree : ∀ k ≤ t, (G.step x')^[k] b = (G.step x)^[k] b := fun k hk ↦ by
        induction k with | zero => rfl | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk (Nat.le_of_lt hk)]
          by_cases hne : Nonempty (Σ w : V, (G.step x)^[k] b ⟶ w)
          · rw [G.step_of_nonempty x' hne, G.step_of_nonempty x hne]
            dsimp [x']; rw [dite_eq_right_of_eq_false (eq_false (hex_a k hk))]
          · have hemp := not_nonempty_iff.mp hne
            rw [G.step_of_isEmpty x' hemp, G.step_of_isEmpty x hemp]
      have hstep_a : G.step x' a = b := by
        rw [G.step_of_nonempty x' ⟨⟨b, he_ab⟩⟩]; dsimp [x']
        exact congrArg PSigma.fst (dite_eq_left_of_eq_true (eq_true rfl))
      refine ⟨x', t + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep_a, hagree t le_rfl]; exact ht

/-- Reachability and contraction of a sink SCC: every finite DG game structure `G` admits a
reachable sink SCC `S` and a play reaching `S.carrier` (realizing a terminal outcome). Whenever
`G.init ∉ S.carrier` and `S` contains a non-terminal vertex, contracting `S` yields an equivalent
game with a dead-end terminal vertex `.sink` and strictly smaller `nonTerminalCount` and
`playOnceMeasure`.
-/
theorem remark1_sink_contraction [Fintype V] (G : GraphicalGame ι V) :
    ∃ S : G.toDigraph.SCC, S.IsSink ∧ G.toDigraph.toSCC G.init ≤ S ∧
      (∃ x : G.StrategyProfile, ∃ t : ℕ, G.play x t ∈ S.carrier ∧
        (G.normalForm x).IsTerminal) ∧
      (∀ (hinit : G.init ∉ S.carrier) {s : V}, s ∈ S.carrier → s ∉ G.terminals →
        let G' := contractSink G S hinit
        (ContractSinkVertex.sink : ContractSinkVertex G S) ∈ G'.terminals ∧
        Nonempty (G'.Outcome ≃ G.Outcome) ∧
        nonTerminalCount G' < nonTerminalCount G ∧
        playOnceMeasure G' < playOnceMeasure G) := by
  classical
  obtain ⟨S, hS, hle⟩ := G.exists_isSink; obtain ⟨s₀, hs₀⟩ := S.carrier_nonempty
  obtain ⟨x, t, ht⟩ := exists_terminal_play_to_sink_aux G hs₀
    (Digraph.toSCC_le_iff.mp ((Digraph.SCC.mem_carrier.mp hs₀).symm ▸ hle))
  have ht_play : G.play x t ∈ S.carrier := by rw [G.play_def]; exact ht
  refine ⟨S, hS, hle, ⟨x, t, ht_play, (Outcome.isTerminal_iff).mpr
    ((G.normalForm_eq_of_mem_sink x hS (t := t) ht_play) ▸ hS)⟩, fun hinit s hsS hs_nt ↦
    ⟨contractSink_sink_mem_terminals G S hinit, ⟨contractSinkOutcomeEquiv G hS hinit⟩,
      nonTerminalCount_contractSink_lt G hinit hsS hs_nt,
      playOnceMeasure_contractSink_lt G hinit hsS hs_nt⟩⟩

end SinkContractionTheory

end Papers.arxiv_2406_14587
