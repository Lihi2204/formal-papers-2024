module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.VertexCover
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2410_16231.TerminalSteiner
public import Papers.arxiv_2410_16231.TwoEdgeVertexCover

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complexity Analysis: Conrad–Lam Reduction and Terminal-Steiner NP-Completeness

Formalizes Section 4 (`Complexity Analysis`, Theorem 1, `main.tex` lines 148–189) of Tina
Radvand, Alireza Talebpour, and Homa Khosravian, *"A Quantum Optimization Algorithm for Optimal
Electric Vehicle Charging Station Placement for Intercity Trips"* (`arXiv:2410.16231v3`),
building on `Papers/arxiv_2410_16231/TwoEdgeVertexCover.lean` and
`Papers/arxiv_2410_16231/TerminalSteiner.lean`, under standard Lean axioms.

## Main declarations

- **Unconstrained connected-subgraph formulation & $\mathrm{P}$ collapse**:
  `literalSection6CSLPLanguage`, `mem_literalSection6CSLPLanguage_iff`,
  `literalSection6CSLPLanguage_inP`.
- **Conrad–Lam graph $G'$ & exact edge count**: `conradLamGraph`, `conradLamNodeCost`,
  `card_conradLamVertices`, `conradLamGraph_card_edgeFinset`,
  `conradLam_edgeCount_counterexample_K3`, `conradLam_literal_claim_counterexample_K3`.
- **Terminal-Steiner formulation, single-edge counterexample, & sharp equivalence (`|E| ≥ 2`)**:
  `HasTerminalConnectedSubgraph`, `conradLam_single_edge_counterexample_K2`,
  `conradLam_vertexCover_iff_of_two_edges`, `conradLamToTerminalSteiner`,
  `conradLamToTerminalSteiner_mem_iff_of_two_edges`, `vertexCoverToTerminalSteiner`,
  `vertexCoverToTerminalSteiner_mem_iff`, `computableInPolyTime_conradLamToTerminalSteiner`,
  `computableInPolyTime_vertexCoverToTerminalSteiner`,
  `polyTimeManyOneReducible_vertexCover_terminalSteiner`,
  `polyTimeManyOneReducible_twoEdgeVertexCover_terminalSteiner`,
  `terminalSteinerSubgraphLanguage_isNPHard`, `terminalSteinerSubgraphLanguage_isNPComplete`,
  `exists_mem_and_not_mem_terminalSteinerSubgraphLanguage`.

## Source correspondence

- `main.tex`, Section 4 (`Complexity Analysis`, lines 148–189), Theorem 1 (`theorem1`).
- Requiring only a connected induced subgraph $H$ of $G$ with $|V(H)| \le C$ (omitting terminal
  coverage of $E$) collapses to $\mathrm{P}$ (`literalSection6CSLPLanguage_inP`,
  `conradLam_literal_claim_counterexample_K3`); even with terminal coverage, $|E| = 1, C = 0$
  admits $H = \{e\}$ on $K_2$ (`conradLam_single_edge_counterexample_K2`), whereas $|E| \ge 2$
  yields `conradLam_vertexCover_iff_of_two_edges` and
  `terminalSteinerSubgraphLanguage_isNPComplete`.
  (`conradLam_edgeCount_counterexample_K3` records the `v1`-only `|V|/2 + 2|E|` formula that
  was corrected to `|N|(|N|-1)/2 + 2|E|` in `v3` `main.tex:161`.)
-/

public section

namespace Papers.arxiv_2410_16231

open Computability

/-! ### Section 1: Literal Section 6 Formulation & Polynomial-Time Collapse -/

/-- Unconstrained connected-subgraph decision language: instances `(⟨n, G⟩, C)` admitting a
connected induced subgraph `H` of `G` with `|H| ≤ C`. -/
def literalSection6CSLPLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {I | ∃ H : Finset (Fin I.1.1), (I.1.2.induce (H : Set (Fin I.1.1))).Connected ∧ H.card ≤ I.2}

/-- Characterization of `literalSection6CSLPLanguage`: `(⟨n, G⟩, C)` belongs to the unconstrained
connected-subgraph language if and only if `1 ≤ n ∧ 1 ≤ C` (every singleton vertex induces a
connected subgraph). -/
theorem mem_literalSection6CSLPLanguage_iff (I : SimpleGraph.FinGraph × ℕ) :
    I ∈ literalSection6CSLPLanguage ↔ 1 ≤ I.1.1 ∧ 1 ≤ I.2 := by
  constructor
  · rintro ⟨H, hconn, hcard⟩
    rcases hconn.nonempty with ⟨⟨v, hv⟩⟩
    have hpos : 0 < H.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hn : 1 ≤ I.1.1 := by have := v.isLt; omega
    exact ⟨hn, hpos.trans_le hcard⟩
  · rintro ⟨hn, hC⟩
    let v0 : Fin I.1.1 := ⟨0, hn⟩
    refine ⟨{v0}, ?_, by simpa using hC⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨v0, by simp⟩, fun b ↦ ?_⟩
    have hb : b.1 = v0 := by simpa using b.2
    have heq : (⟨v0, by simp⟩ : ({v0} : Finset (Fin I.1.1))) = b := Subtype.ext hb.symm
    rw [heq]

/-- Polynomial-time decidability of the unconstrained connected-subgraph language:
`literalSection6CSLPLanguage ∈ P` under `encodeIndependentSet`. -/
theorem literalSection6CSLPLanguage_inP :
    InP encodeIndependentSet literalSection6CSLPLanguage := by
  have h1 : ComputableInPolyTime encodeIndependentSet unaryUnit (fun _ ↦ 1) :=
    computableInPolyTime_const encodeIndependentSet unaryUnit 1
  have hn : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I ↦ decide (1 ≤ I.1.1)) :=
    (h1.prodMk computableInPolyTime_numVertices_independentSet).comp computableInPolyTime_le_unary
  have hC : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I ↦ decide (1 ≤ I.2)) :=
    (h1.prodMk computableInPolyTime_target_independentSet).comp computableInPolyTime_le_unary
  have heq : literalSection6CSLPLanguage =
      {I : SimpleGraph.FinGraph × ℕ | (decide (1 ≤ I.1.1) && decide (1 ≤ I.2)) = true} := by
    ext I
    simp [mem_literalSection6CSLPLanguage_iff]
  rw [heq]
  exact InP.of_bool_computableInPolyTime _ (hn.and hC)

/-! ### Section 2: Conrad–Lam Graph Construction, Exact Edge Count, and Errata Witnesses -/

/-- Conrad–Lam auxiliary graph $G' = (V \sqcup E, E')$: original vertices `V` form a clique, each
edge vertex `e ∈ E` is adjacent to its two endpoints in `V`, and no two edge vertices are
adjacent. -/
def conradLamGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => u ≠ v
    | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl v => v ∈ (e : Sym2 V)
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Computable decidability of adjacency on `conradLamGraph G` from `[DecidableEq V]`. -/
instance instDecidableRelConradLamGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (conradLamGraph G).Adj := fun x y ↦
  match x, y with
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v))
  | .inl u, .inr e => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr e, .inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 V)))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Node-cost function $c : V \sqcup E \to \mathbb{N}$ on the Conrad–Lam graph: original vertices
have cost `1` and edge vertices have cost `0`. -/
def conradLamNodeCost {V : Type*} {G : SimpleGraph V} : V ⊕ G.edgeSet → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Exact vertex count of the Conrad–Lam graph $G'$: $|V'| = |V| + |E|$. -/
theorem card_conradLamVertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + G.edgeFinset.card := by
  classical
  rw [Fintype.card_sum, SimpleGraph.card_edgeSet]

private lemma conradLamGraph_degree_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (conradLamGraph G).Adj] (u : V) :
    (conradLamGraph G).degree (.inl u) = (Fintype.card V - 1) + G.degree u := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (conradLamGraph G).neighborFinset (.inl u) =
      ((Finset.univ.erase u).image Sum.inl) ∪
      ((Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)).image Sum.inr) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [conradLamGraph, ne_comm]
    | inr e => simp [conradLamGraph]
  have hdisj : Disjoint ((Finset.univ.erase u).image (Sum.inl : V → V ⊕ G.edgeSet))
      ((Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
    cases h
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  congr 1
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ (e : Sym2 V))
    (fun e he ↦ Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr e.2,
      (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)

private lemma conradLamGraph_degree_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (conradLamGraph G).Adj] (e : G.edgeSet) :
    (conradLamGraph G).degree (.inr e) = 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : (conradLamGraph G).neighborFinset (.inr e) =
      (e : Sym2 V).toFinset.image Sum.inl := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl v => simp [conradLamGraph]
    | inr e' => simp [conradLamGraph]
  rw [hpart, Finset.card_image_of_injective _ Sum.inl_injective]
  exact SimpleGraph.card_toFinset_mem_edgeFinset ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩

/-- Exact edge count of the Conrad–Lam graph $G'$:
$|E(G')| = \binom{|V|}{2} + 2|E|$. -/
theorem conradLamGraph_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (conradLamGraph G).Adj] :
    (conradLamGraph G).edgeFinset.card = (Fintype.card V).choose 2 + 2 * G.edgeFinset.card := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := conradLamGraph G)
  rw [Fintype.sum_sum_type] at hsum
  have hleft : ∑ u : V, (conradLamGraph G).degree (.inl u) =
      Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeFinset.card := by
    simp_rw [conradLamGraph_degree_inl, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hright : ∑ e : G.edgeSet, (conradLamGraph G).degree (.inr e) =
      2 * G.edgeFinset.card := by
    simp_rw [conradLamGraph_degree_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      SimpleGraph.card_edgeSet, mul_comm]
  have hch : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  omega

/-- Concrete witness on $K_3$ (`|V| = 3`, `|E| = 3`) showing
$|E(G')| = \binom{3}{2} + 2 \cdot 3 = 9$ (comparing against the `v1`-only $|V| / 2 + 2|E| = 15 / 2$
formula, corrected to $|N|(|N|-1)/2 + 2|E|$ in `v3` `main.tex:161`). -/
theorem conradLam_edgeCount_counterexample_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    Fintype.card (Fin 3) = 3 ∧
    G.edgeFinset.card = 3 ∧
    (conradLamGraph G).edgeFinset.card = 9 ∧
    2 * (conradLamGraph G).edgeFinset.card ≠ Fintype.card (Fin 3) + 4 * G.edgeFinset.card ∧
    ((conradLamGraph G).edgeFinset.card : ℝ) ≠
      (Fintype.card (Fin 3) : ℝ) / 2 + 2 * (G.edgeFinset.card : ℝ) := by
  dsimp only
  have hV : Fintype.card (Fin 3) = 3 := by decide
  have hE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have hE' : (conradLamGraph (⊤ : SimpleGraph (Fin 3))).edgeFinset.card = 9 := by
    rw [conradLamGraph_card_edgeFinset, hE]; decide
  refine ⟨hV, hE, hE', by rw [hE', hV, hE]; decide, ?_⟩
  rw [hE', hV, hE]
  norm_num

/-- Concrete witness on $K_3$ with budget `C = 1`: the singleton `H = {Sum.inl 0}` induces a
connected subgraph of `conradLamGraph K₃` with `|H| = 1 ≤ 1`, yet `H ∩ V = {0}` fails to cover
edge `{1, 2}` of `K₃`. -/
theorem conradLam_literal_claim_counterexample_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let H : Finset (Fin 3 ⊕ G.edgeSet) := {Sum.inl 0}
    ((conradLamGraph G).induce (H : Set (Fin 3 ⊕ G.edgeSet))).Connected ∧
    H.card ≤ 1 ∧
    ¬ G.IsVertexCover {v : Fin 3 | Sum.inl v ∈ H} := by
  dsimp only
  refine ⟨?_, by decide, fun hvc ↦ ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨Sum.inl 0, by simp⟩, fun b ↦ ?_⟩
    have hb : b.1 = Sum.inl 0 := by simpa using b.2
    have heq : (⟨Sum.inl 0, by simp⟩ :
        ({Sum.inl 0} : Finset (Fin 3 ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet))) = b :=
      Subtype.ext hb.symm
    rw [heq]
  · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    rcases hvc hadj with h | h <;> simp at h

/-! ### Section 3: Terminal-Steiner Equivalence (`|E| ≥ 2`) & Single-Edge Counterexample -/

/-- Terminal-covering connected-subgraph predicate on `conradLamGraph G`: there exists a subset
`H ⊆ V ⊔ E` containing every edge terminal `Sum.inr e`, inducing a connected subgraph of
`conradLamGraph G`, with total `conradLamNodeCost` at most `C`. -/
def HasTerminalConnectedSubgraph {V : Type*} (G : SimpleGraph V) (C : ℕ) : Prop :=
  ∃ H : Finset (V ⊕ G.edgeSet),
    (∀ e : G.edgeSet, Sum.inr e ∈ H) ∧
    ((conradLamGraph G).induce (H : Set (V ⊕ G.edgeSet))).Connected ∧
    (∑ x ∈ H, conradLamNodeCost x) ≤ C

/-- Single-edge boundary witness on $K_2$ (`|E| = 1`) with budget `C = 0`: the singleton
`H = {Sum.inr e}` satisfies `HasTerminalConnectedSubgraph K₂ 0`, yet `K₂` has no vertex cover of
cardinality `≤ 0`. -/
theorem conradLam_single_edge_counterexample_K2 :
    HasTerminalConnectedSubgraph (⊤ : SimpleGraph (Fin 2)) 0 ∧
    ¬ ∃ S : Finset (Fin 2), (⊤ : SimpleGraph (Fin 2)).IsVertexCover (S : Set (Fin 2)) ∧
      S.card ≤ 0 := by
  constructor
  · let e0 : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩
    refine ⟨{Sum.inr e0}, fun e ↦ ?_, ?_, by simp [conradLamNodeCost]⟩
    · have he : e = e0 := by
        apply Subtype.ext
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at hs
          fin_cases u <;> fin_cases v
          · exact (hs rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hs rfl).elim
      simp [he]
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨Sum.inr e0, by simp⟩, fun b ↦ ?_⟩
      have hb : b.1 = Sum.inr e0 := by simpa using b.2
      have heq : (⟨Sum.inr e0, by simp⟩ :
          ({Sum.inr e0} : Finset (Fin 2 ⊕ (⊤ : SimpleGraph (Fin 2)).edgeSet))) = b :=
        Subtype.ext hb.symm
      rw [heq]
  · rintro ⟨S, hvc, hcard⟩
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS
    rcases hvc (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide) with h | h <;> simp at h

/-- **Sharp Conrad–Lam Equivalence (`|E| ≥ 2`)**: whenever `G` has at least two distinct edges,
`G` admits a vertex cover of size `≤ C` if and only if `HasTerminalConnectedSubgraph G C`. -/
theorem conradLam_vertexCover_iff_of_two_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h2 : 2 ≤ G.edgeFinset.card) (C : ℕ) :
    (∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card ≤ C) ↔
      HasTerminalConnectedSubgraph G C := by
  classical
  constructor
  · rintro ⟨S, hvc, hcard⟩
    let H : Finset (V ⊕ G.edgeSet) := S.image Sum.inl ∪ Finset.univ.image Sum.inr
    have hmem_inl : ∀ v ∈ S, Sum.inl v ∈ H := fun v hv ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
    have hmem_inr : ∀ e : G.edgeSet, Sum.inr e ∈ H := fun e ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    have hcover_e : ∀ e : G.edgeSet, ∃ v ∈ S, v ∈ (e : Sym2 V) := by
      intro ⟨s, hs⟩
      induction s using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at hs
        rcases hvc hs with hu | hv
        · exact ⟨u, Finset.mem_coe.mp hu, Sym2.mem_mk_left u v⟩
        · exact ⟨v, Finset.mem_coe.mp hv, Sym2.mem_mk_right u v⟩
    have hconn : ((conradLamGraph G).induce (H : Set (V ⊕ G.edgeSet))).Connected := by
      obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
      have he0' : e0 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he0
      obtain ⟨v0, hv0, _⟩ := hcover_e ⟨e0, he0'⟩
      have hreach_inl : ∀ (a b : V) (ha : Sum.inl a ∈ H) (hb : Sum.inl b ∈ H),
          ((conradLamGraph G).induce (H : Set (V ⊕ G.edgeSet))).Reachable
            ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
        intro a b ha hb
        by_cases hab : a = b
        · subst hab; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable hab
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨Sum.inl v0, hmem_inl v0 hv0⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      cases x with
      | inl u => exact hreach_inl v0 u (hmem_inl v0 hv0) hx
      | inr e =>
        obtain ⟨v, hv, hve⟩ := hcover_e e
        have hadj : ((conradLamGraph G).induce (H : Set (V ⊕ G.edgeSet))).Adj
            ⟨Sum.inl v, hmem_inl v hv⟩ ⟨Sum.inr e, hx⟩ := hve
        exact (hreach_inl v0 v (hmem_inl v0 hv0) (hmem_inl v hv)).trans hadj.reachable
    have hcost : (∑ x ∈ H, conradLamNodeCost x) = S.card := by
      have hdisj : Disjoint (S.image (Sum.inl : V → V ⊕ G.edgeSet))
          ((Finset.univ : Finset G.edgeSet).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
        cases h
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
      simp [conradLamNodeCost]
    exact ⟨H, hmem_inr, hconn, hcost.trans_le hcard⟩
  · rintro ⟨H, hterms, hconn, hcost⟩
    let S : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ H
    have hS_vc : G.IsVertexCover (S : Set V) := by
      intro u v hadj
      let e : G.edgeSet := ⟨s(u, v), hadj⟩
      obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.edgeFinset.card)
      have hex_ne : ∃ e' : G.edgeSet, e' ≠ e := by
        by_cases h1 : e1 = s(u, v)
        · exact ⟨⟨e2, SimpleGraph.mem_edgeFinset.mp he2⟩, fun h ↦
            hne (h1.trans (congrArg Subtype.val h).symm)⟩
        · exact ⟨⟨e1, SimpleGraph.mem_edgeFinset.mp he1⟩, fun h ↦
            h1 (congrArg Subtype.val h)⟩
      obtain ⟨e', he'_ne⟩ := hex_ne
      have hreach : ((conradLamGraph G).induce (H : Set (V ⊕ G.edgeSet))).Reachable
          ⟨Sum.inr e, hterms e⟩ ⟨Sum.inr e', hterms e'⟩ := hconn _ _
      have hne_sub : (⟨Sum.inr e, hterms e⟩ : (H : Set (V ⊕ G.edgeSet))) ≠
          ⟨Sum.inr e', hterms e'⟩ :=
        fun h ↦ he'_ne (Sum.inr_injective (congrArg Subtype.val h)).symm
      obtain ⟨⟨w, hw⟩, hwadj⟩ := hreach.nonempty_neighborSet_left hne_sub
      cases w with
      | inr _ => exact hwadj.elim
      | inl z =>
        have hz_mem : z ∈ s(u, v) := hwadj
        rcases Sym2.mem_iff.mp hz_mem with rfl | rfl
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
    have hS_card : S.card ≤ ∑ x ∈ H, conradLamNodeCost x := by
      have hsub : S.image (Sum.inl : V → V ⊕ G.edgeSet) ⊆ H := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
      have hsum_img :
          ∑ x ∈ S.image (Sum.inl : V → V ⊕ G.edgeSet), conradLamNodeCost x = S.card := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
        simp [conradLamNodeCost]
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset hsub
    exact ⟨S, hS_vc, hS_card.trans hcost⟩

/-! ### Section 4: NP-Completeness of the Repaired Terminal-Steiner Connected-Subgraph Problem -/

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyComb

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- Indexed Conrad–Lam transformation on `Fin (n + n * n)`: indices `0, ..., n - 1` represent
original vertices `V`, and index `n + u * n + v` (for `u < v` with `G.Adj u v`) is a mandatory
cost-`0` terminal adjacent to `u` and `v`; non-edge pair slots are unused non-terminal isolated
vertices. -/
noncomputable def conradLamToTerminalSteiner (I : SimpleGraph.FinGraph × ℕ) :
    TerminalSteinerInstance :=
  let n := I.1.1
  let G := I.1.2
  let m := n + n * n
  let _ := Classical.decRel G.Adj
  let isEdgeSlot (x : ℕ) : Prop :=
    n ≤ x ∧ (x - n) / n < (x - n) % n ∧
    ∃ (hu : (x - n) / n < n) (hv : (x - n) % n < n),
      G.Adj ⟨(x - n) / n, hu⟩ ⟨(x - n) % n, hv⟩
  let adj (a b : Fin m) : Prop :=
    (a.1 < n ∧ b.1 < n ∧ a.1 ≠ b.1) ∨
    (a.1 < n ∧ isEdgeSlot b.1 ∧ (a.1 = (b.1 - n) / n ∨ a.1 = (b.1 - n) % n)) ∨
    (b.1 < n ∧ isEdgeSlot a.1 ∧ (b.1 = (a.1 - n) / n ∨ b.1 = (a.1 - n) % n))
  { graph := ⟨m, {
      Adj := adj
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨ha, hb, hne⟩ | h1 | h2
        · exact Or.inl ⟨hb, ha, hne.symm⟩
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨_, _, hne⟩ | ⟨ha, ⟨hge, _⟩, _⟩ | ⟨ha, ⟨hge, _⟩, _⟩ <;> omega⟩ }⟩
    costMask := fun a ↦ decide (a.1 < n)
    termMask := fun a ↦ decide (isEdgeSlot a.1)
    budget := I.2 }

/-- Exact soundness and completeness of `conradLamToTerminalSteiner` on graphs with at least two
distinct edges: `conradLamToTerminalSteiner I ∈ terminalSteinerSubgraphLanguage` if and only if
`I ∈ vertexCoverLanguage`. -/
theorem conradLamToTerminalSteiner_mem_iff_of_two_edges (I : SimpleGraph.FinGraph × ℕ)
    (h2 : ∃ e₁ e₂ : Sym2 (Fin I.1.1),
      e₁ ≠ e₂ ∧ e₁ ∈ I.1.2.edgeSet ∧ e₂ ∈ I.1.2.edgeSet) :
    conradLamToTerminalSteiner I ∈ terminalSteinerSubgraphLanguage ↔
      I ∈ vertexCoverLanguage := by
  classical
  rcases I with ⟨⟨n, G⟩, C⟩
  rw [mem_vertexCoverLanguage_iff, mem_terminalSteinerSubgraphLanguage_iff]
  dsimp only [conradLamToTerminalSteiner]
  let isEdgeSlot (x : ℕ) : Prop :=
    n ≤ x ∧ (x - n) / n < (x - n) % n ∧
    ∃ (hu : (x - n) / n < n) (hv : (x - n) % n < n),
      G.Adj ⟨(x - n) / n, hu⟩ ⟨(x - n) % n, hv⟩
  have hslot_lt : ∀ u v : Fin n, n + (u.1 * n + v.1) < n + n * n := by
    intro u v; have hu := u.2; have hv := v.2
    have h1 : u.1 * n + v.1 < n * n := by
      calc u.1 * n + v.1 < u.1 * n + n := Nat.add_lt_add_left hv _
        _ = (u.1 + 1) * n := by rw [Nat.add_one_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n hu
    omega
  have hslot_dm : ∀ (u v : Fin n),
      (n + (u.1 * n + v.1) - n) / n = u.1 ∧ (n + (u.1 * n + v.1) - n) % n = v.1 := by
    intro u v
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
    rw [Nat.add_sub_cancel_left]
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.2, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
  have hslot_term : ∀ (u v : Fin n), u.1 < v.1 → G.Adj u v →
      decide (isEdgeSlot (n + (u.1 * n + v.1))) = true := by
    intro u v huv hadj
    obtain ⟨hd, hm⟩ := hslot_dm u v
    simp only [isEdgeSlot, decide_eq_true_eq]
    refine ⟨Nat.le_add_right _ _, by rw [hd, hm]; exact huv,
      by rw [hd]; exact u.2, by rw [hm]; exact v.2, ?_⟩
    convert hadj using 1 <;> exact Fin.ext (by assumption)
  have hedge_ord : ∀ e : Sym2 (Fin n), e ∈ G.edgeSet →
      ∃ c d : Fin n, c.1 < d.1 ∧ G.Adj c d ∧ e = s(c, d) := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      have hne : x.1 ≠ y.1 := fun h ↦ G.ne_of_adj he (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x, y, hlt, he, rfl⟩
      · exact ⟨y, x, hgt, he.symm, Sym2.eq_swap⟩
  constructor
  · rintro ⟨H, hterms, hconn, hcost⟩
    let S : Finset (Fin n) :=
      Finset.univ.filter fun v ↦ (⟨v.1, by omega⟩ : Fin (n + n * n)) ∈ H
    have hcover_ord : ∀ a b : Fin n, a.1 < b.1 → G.Adj a b → a ∈ S ∨ b ∈ S := by
      intro a b hab hadj
      rcases h2 with ⟨e₁, e₂, hne12, he₁, he₂⟩
      have hex_other : ∃ e' : Sym2 (Fin n), e' ∈ G.edgeSet ∧ e' ≠ s(a, b) := by
        by_cases h1 : e₁ = s(a, b)
        · exact ⟨e₂, he₂, fun h ↦ hne12 (h1.trans h.symm)⟩
        · exact ⟨e₁, he₁, h1⟩
      obtain ⟨e', he'_mem, he'_ne⟩ := hex_other
      obtain ⟨c, d, hcd, hadj_cd, rfl⟩ := hedge_ord e' he'_mem
      let ta : Fin (n + n * n) := ⟨n + (a.1 * n + b.1), hslot_lt a b⟩
      let tc : Fin (n + n * n) := ⟨n + (c.1 * n + d.1), hslot_lt c d⟩
      have hta : ta ∈ H := hterms ta (hslot_term a b hab hadj)
      have htc : tc ∈ H := hterms tc (hslot_term c d hcd hadj_cd)
      have hne_t : (⟨ta, hta⟩ : (H : Set (Fin (n + n * n)))) ≠ ⟨tc, htc⟩ := by
        intro heq
        have hval : n + (a.1 * n + b.1) = n + (c.1 * n + d.1) :=
          congrArg (fun z : (H : Set (Fin (n + n * n))) ↦ z.1.1) heq
        have hdm_a := hslot_dm a b
        have hdm_c := hslot_dm c d
        rw [hval] at hdm_a
        have hac : a = c := Fin.ext (hdm_a.1.symm.trans hdm_c.1)
        have hbd : b = d := Fin.ext (hdm_a.2.symm.trans hdm_c.2)
        subst hac hbd
        exact he'_ne rfl
      have hreach := hconn ⟨ta, hta⟩ ⟨tc, htc⟩
      obtain ⟨⟨w, hw⟩, hwadj⟩ := hreach.nonempty_neighborSet_left hne_t
      have hta_ge : n ≤ ta.1 := Nat.le_add_right n _
      change (ta.1 < n ∧ w.1 < n ∧ ta.1 ≠ w.1) ∨
        (ta.1 < n ∧ isEdgeSlot w.1 ∧ (ta.1 = (w.1 - n) / n ∨ ta.1 = (w.1 - n) % n)) ∨
        (w.1 < n ∧ isEdgeSlot ta.1 ∧ (w.1 = (ta.1 - n) / n ∨ w.1 = (ta.1 - n) % n)) at hwadj
      rcases hwadj with ⟨hta_lt, _⟩ | ⟨hta_lt, _⟩ | ⟨hw_lt, _, hdiv_or_mod⟩
      · omega
      · omega
      · obtain ⟨hd, hm⟩ := hslot_dm a b
        change (ta.1 - n) / n = a.1 at hd
        change (ta.1 - n) % n = b.1 at hm
        rcases hdiv_or_mod with hwa | hwb
        · left
          rw [hd] at hwa
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨a.1, by omega⟩ : Fin (n + n * n)) = w := Fin.ext hwa.symm
          rwa [heq]
        · right
          rw [hm] at hwb
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨b.1, by omega⟩ : Fin (n + n * n)) = w := Fin.ext hwb.symm
          rwa [heq]
    have hS_vc : G.IsVertexCover (S : Set (Fin n)) := by
      intro u v hadj
      have hne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj hadj (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rcases hcover_ord u v hlt hadj with h | h
        · exact Or.inl (Finset.mem_coe.mpr h)
        · exact Or.inr (Finset.mem_coe.mpr h)
      · rcases hcover_ord v u hgt hadj.symm with h | h
        · exact Or.inr (Finset.mem_coe.mpr h)
        · exact Or.inl (Finset.mem_coe.mpr h)
    have hS_card : S.card ≤ (H.filter fun a : Fin (n + n * n) ↦ decide (a.1 < n) = true).card := by
      let emb : Fin n ↪ Fin (n + n * n) :=
        ⟨fun v ↦ ⟨v.1, by omega⟩,
          fun x y h ↦ Fin.ext (congrArg (fun z : Fin (n + n * n) ↦ z.1) h)⟩
      have hsub : S.map emb ⊆ H.filter fun a : Fin (n + n * n) ↦ decide (a.1 < n) = true := by
        intro a ha
        rcases Finset.mem_map.mp ha with ⟨v, hv, rfl⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, decide_eq_true v.2⟩
      simpa using Finset.card_le_card hsub
    exact ⟨S, hS_vc, hS_card.trans hcost⟩
  · rintro ⟨S, hvc, hcard⟩
    rcases h2 with ⟨e₁, _, _, he₁, _⟩
    let H : Finset (Fin (n + n * n)) :=
      Finset.univ.filter fun a ↦
        (∃ h : a.1 < n, ⟨a.1, h⟩ ∈ S) ∨ decide (isEdgeSlot a.1) = true
    have hterms : ∀ a : Fin (n + n * n), decide (isEdgeSlot a.1) = true → a ∈ H := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ha⟩
    have hS_nonempty : S.Nonempty := by
      induction e₁ using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he₁
        rcases hvc he₁ with hu | hv
        · exact ⟨u, Finset.mem_coe.mp hu⟩
        · exact ⟨v, Finset.mem_coe.mp hv⟩
    obtain ⟨v0, hv0⟩ := hS_nonempty
    let a0 : Fin (n + n * n) := ⟨v0.1, by omega⟩
    have ha0 : a0 ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨v0.2, hv0⟩⟩
    let G' : SimpleGraph (Fin (n + n * n)) :=
      { Adj := fun a b ↦
          (a.1 < n ∧ b.1 < n ∧ a.1 ≠ b.1) ∨
          (a.1 < n ∧ isEdgeSlot b.1 ∧ (a.1 = (b.1 - n) / n ∨ a.1 = (b.1 - n) % n)) ∨
          (b.1 < n ∧ isEdgeSlot a.1 ∧ (b.1 = (a.1 - n) / n ∨ b.1 = (a.1 - n) % n))
        symm := ⟨fun a b h ↦ by
          rcases h with ⟨ha, hb, hne⟩ | h1 | h2
          · exact Or.inl ⟨hb, ha, hne.symm⟩
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h2)⟩
        loopless := ⟨fun a h ↦ by
          rcases h with ⟨_, _, hne⟩ | ⟨ha, ⟨hge, _⟩, _⟩ | ⟨ha, ⟨hge, _⟩, _⟩ <;> omega⟩ }
    have hreach_v : ∀ (a b : Fin (n + n * n)) (ha : a ∈ H) (hb : b ∈ H),
        a.1 < n → b.1 < n →
        (G'.induce (H : Set (Fin (n + n * n)))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb ha_lt hb_lt
      by_cases hab : a.1 = b.1
      · have : (⟨a, ha⟩ : (H : Set (Fin (n + n * n)))) = ⟨b, hb⟩ := Subtype.ext (Fin.ext hab)
        rw [this]
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨ha_lt, hb_lt, hab⟩)
    have hconn : (G'.induce (H : Set (Fin (n + n * n)))).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨a0, ha0⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxn, _⟩ | hterm
      · exact hreach_v a0 x ha0 hx v0.2 hxn
      · simp only [isEdgeSlot, decide_eq_true_eq] at hterm
        rcases hterm with ⟨hge, hlt, hu, hv, hadj⟩
        rcases hvc hadj with huS | hvS
        · let au : Fin (n + n * n) := ⟨(x.1 - n) / n, by omega⟩
          have hau : au ∈ H :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hu, Finset.mem_coe.mp huS⟩⟩
          have hadj_x : (G'.induce (H : Set (Fin (n + n * n)))).Adj ⟨au, hau⟩ ⟨x, hx⟩ :=
            Or.inr (Or.inl ⟨hu, ⟨hge, hlt, hu, hv, hadj⟩, Or.inl rfl⟩)
          exact (hreach_v a0 au ha0 hau v0.2 hu).trans hadj_x.reachable
        · let av : Fin (n + n * n) := ⟨(x.1 - n) % n, by omega⟩
          have hav : av ∈ H :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hv, Finset.mem_coe.mp hvS⟩⟩
          have hadj_x : (G'.induce (H : Set (Fin (n + n * n)))).Adj ⟨av, hav⟩ ⟨x, hx⟩ :=
            Or.inr (Or.inl ⟨hv, ⟨hge, hlt, hu, hv, hadj⟩, Or.inr rfl⟩)
          exact (hreach_v a0 av ha0 hav v0.2 hv).trans hadj_x.reachable
    have hcost_le : (H.filter fun a : Fin (n + n * n) ↦ decide (a.1 < n) = true).card ≤ C := by
      have hcard_eq : (H.filter fun a : Fin (n + n * n) ↦ decide (a.1 < n) = true).card =
          S.card := by
        refine Finset.card_bij (fun a ha ↦ ⟨a.1, by simpa using (Finset.mem_filter.mp ha).2⟩)
          (fun a ha ↦ by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have h2 : a.1 < n := by simpa using (Finset.mem_filter.mp ha).2
            rcases h1 with ⟨_, hS⟩ | hterm
            · exact hS
            · simp only [isEdgeSlot, decide_eq_true_eq] at hterm; omega)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z : Fin n ↦ z.1) h))
          (fun v hv ↦ ⟨⟨v.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨v.2, hv⟩⟩,
              by simp [v.2]⟩, rfl⟩)
      exact hcard_eq.trans_le hcard
    exact ⟨H, hterms, hconn, hcost_le⟩

/-- Unconditional polynomial-time reduction from `SimpleGraph.FinGraph × ℕ` to
`TerminalSteinerInstance` obtained by composing `padTwoDisjointEdges` with
`conradLamToTerminalSteiner`. -/
noncomputable def vertexCoverToTerminalSteiner (I : SimpleGraph.FinGraph × ℕ) :
    TerminalSteinerInstance :=
  conradLamToTerminalSteiner (padTwoDisjointEdges I)

/-- Exact soundness and completeness of `vertexCoverToTerminalSteiner` for all
`I : SimpleGraph.FinGraph × ℕ`. -/
theorem vertexCoverToTerminalSteiner_mem_iff (I : SimpleGraph.FinGraph × ℕ) :
    vertexCoverToTerminalSteiner I ∈ terminalSteinerSubgraphLanguage ↔
      I ∈ vertexCoverLanguage :=
  (conradLamToTerminalSteiner_mem_iff_of_two_edges (padTwoDisjointEdges I)
    (hasTwoDistinctEdges_iff.mp (padTwoDisjointEdges_has_two_edges I))).trans
    (padTwoDisjointEdges_mem_vertexCoverLanguage_iff I)

/-- `conradLamToTerminalSteiner` is computable in polynomial time from `encodeIndependentSet` to
`encodeTerminalSteiner`. -/
theorem computableInPolyTime_conradLamToTerminalSteiner :
    ComputableInPolyTime encodeIndependentSet encodeTerminalSteiner
      conradLamToTerminalSteiner := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hm : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : SimpleGraph.FinGraph × ℕ ↦ I.1.1 + I.1.1 * I.1.1) := padd hn (pmul hn hn)
  have hm1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.1.1 + p.1.1.1 * p.1.1.1) := pfst.comp hm
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.1.1.1) :=
    pfst.comp hn
  have hbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_independentSet).comp hbits0
  have ha1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ p.2) := psnd
  have hisSlot1 :=
    let d := pdiv (psub ha1 hn1) hn1
    let r := pmod (psub ha1 hn1) hn1
    (ple hn1 ha1).and ((plt d r).and (((plt d hn1).and (plt r hn1)).and
      (pgetD hbits1 (padd (pmul d hn1) r))))
  have hI2 : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) := hI2.comp hn
  have ha2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hb2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hSlotA : ComputableInPolyTime enc2 encodeBool _ := pfst.comp hisSlot1
  have hSlotB : ComputableInPolyTime enc2 encodeBool _ :=
    ((hI2.prodMk hb2).comp hisSlot1)
  have hadjBool :=
    (((plt ha2 hn2).and (plt hb2 hn2)).and (peq ha2 hb2).not).or
      ((((plt ha2 hn2).and hSlotB).and
        ((peq ha2 (pdiv (psub hb2 hn2) hn2)).or (peq ha2 (pmod (psub hb2 hn2) hn2)))).or
       (((plt hb2 hn2).and hSlotA).and
        ((peq hb2 (pdiv (psub ha2 hn2) hn2)).or (peq hb2 (pmod (psub ha2 hn2) hn2)))))
  have hSlotIff : ∀ (I : SimpleGraph.FinGraph × ℕ) (x : ℕ),
      ((decide (I.1.1 ≤ x) &&
        (decide ((x - I.1.1) / I.1.1 < (x - I.1.1) % I.1.1) &&
          ((decide ((x - I.1.1) / I.1.1 < I.1.1) && decide ((x - I.1.1) % I.1.1 < I.1.1)) &&
            (SimpleGraph.encodeFinGraph I.1).getD
              (((x - I.1.1) / I.1.1) * I.1.1 + (x - I.1.1) % I.1.1) false))) = true) ↔
        (I.1.1 ≤ x ∧ (x - I.1.1) / I.1.1 < (x - I.1.1) % I.1.1 ∧
          ∃ (hu : (x - I.1.1) / I.1.1 < I.1.1) (hv : (x - I.1.1) % I.1.1 < I.1.1),
            I.1.2.Adj ⟨(x - I.1.1) / I.1.1, hu⟩ ⟨(x - I.1.1) % I.1.1, hv⟩) := by
    intro I x
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hge, hlt, ⟨hu, hv⟩, hbit⟩
      have hent := encodeFinGraph_getD_entry I.1 ⟨_, hu⟩ ⟨_, hv⟩
      change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
      rw [hent] at hbit
      let _ := Classical.decRel I.1.2.Adj
      exact ⟨hge, hlt, hu, hv, of_decide_eq_true hbit⟩
    · rintro ⟨hge, hlt, hu, hv, hadj⟩
      refine ⟨hge, hlt, ⟨hu, hv⟩, ?_⟩
      have hent := encodeFinGraph_getD_entry I.1 ⟨_, hu⟩ ⟨_, hv⟩
      change (SimpleGraph.encodeFinGraph I.1).getD _ false = _ at hent
      rw [hent]
      let _ := Classical.decRel I.1.2.Adj
      exact decide_eq_true hadj
  have hSlotProp : ∀ (I : SimpleGraph.FinGraph × ℕ) (x : ℕ),
      (I.1.1 ≤ x ∧ (x - I.1.1) / I.1.1 < (x - I.1.1) % I.1.1 ∧
        ((x - I.1.1) / I.1.1 < I.1.1 ∧ (x - I.1.1) % I.1.1 < I.1.1) ∧
        (SimpleGraph.encodeFinGraph I.1).getD
          (((x - I.1.1) / I.1.1) * I.1.1 + (x - I.1.1) % I.1.1) false = true) ↔
        (I.1.1 ≤ x ∧ (x - I.1.1) / I.1.1 < (x - I.1.1) % I.1.1 ∧
          ∃ (hu : (x - I.1.1) / I.1.1 < I.1.1) (hv : (x - I.1.1) % I.1.1 < I.1.1),
            I.1.2.Adj ⟨(x - I.1.1) / I.1.1, hu⟩ ⟨(x - I.1.1) % I.1.1, hv⟩) := by
    intro I x
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hSlotIff I x
  have hGraph : ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph
      (fun I ↦ (conradLamToTerminalSteiner I).graph) := by
    refine (hm.build_flatMap_bool (hm1.build_bool_list hadjBool)).of_encode_eq fun I ↦ ?_
    rw [SimpleGraph.encodeFinGraph_def]
    dsimp only [conradLamToTerminalSteiner]
    refine flatMap_finRange_eq_range (I.1.1 + I.1.1 * I.1.1) _ _ fun a ↦ ?_
    refine map_finRange_eq_range (I.1.1 + I.1.1 * I.1.1) _ _ fun b ↦ ?_
    classical
    apply Bool.eq_iff_iff.mpr
    dsimp only [Function.comp_apply]
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hSlotProp I b.1, hSlotProp I a.1]
    simp only [and_assoc, ne_eq]
  have hCost : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ (List.finRange (conradLamToTerminalSteiner I).graph.1).map
        (conradLamToTerminalSteiner I).costMask) := by
    refine (hm.build_bool_list (plt ha1 hn1)).of_eq fun I ↦ ?_
    exact (map_finRange_eq_range (I.1.1 + I.1.1 * I.1.1) _ _ fun a ↦ rfl).symm
  have hTerm : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ (List.finRange (conradLamToTerminalSteiner I).graph.1).map
        (conradLamToTerminalSteiner I).termMask) := by
    refine (hm.build_bool_list hisSlot1).of_eq fun I ↦ ?_
    refine (map_finRange_eq_range (I.1.1 + I.1.1 * I.1.1) _ _ fun a ↦ ?_).symm
    classical
    apply Bool.eq_iff_iff.mpr
    simpa [conradLamToTerminalSteiner] using (hSlotIff I a.1).symm
  have hBudget : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I ↦ (conradLamToTerminalSteiner I).budget) :=
    computableInPolyTime_target_independentSet.of_eq fun _ ↦ rfl
  exact computableInPolyTime_encodeTerminalSteiner_of conradLamToTerminalSteiner
    hGraph hCost hTerm hBudget

/-- `vertexCoverToTerminalSteiner` is computable in polynomial time from `encodeIndependentSet` to
`encodeTerminalSteiner`. -/
theorem computableInPolyTime_vertexCoverToTerminalSteiner :
    ComputableInPolyTime encodeIndependentSet encodeTerminalSteiner vertexCoverToTerminalSteiner :=
  computableInPolyTime_padTwoDisjointEdges.comp computableInPolyTime_conradLamToTerminalSteiner

/-- Polynomial-time many-one reduction from `vertexCoverLanguage` to
`terminalSteinerSubgraphLanguage`. -/
theorem polyTimeManyOneReducible_vertexCover_terminalSteiner :
    PolyTimeManyOneReducible encodeIndependentSet encodeTerminalSteiner
      vertexCoverLanguage terminalSteinerSubgraphLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨vertexCoverToTerminalSteiner, computableInPolyTime_vertexCoverToTerminalSteiner,
      fun I ↦ (vertexCoverToTerminalSteiner_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `twoEdgeVertexCoverLanguage` to
`terminalSteinerSubgraphLanguage`. -/
theorem polyTimeManyOneReducible_twoEdgeVertexCover_terminalSteiner :
    PolyTimeManyOneReducible encodeIndependentSet encodeTerminalSteiner
      twoEdgeVertexCoverLanguage terminalSteinerSubgraphLanguage :=
  (polyTimeManyOneReducible_of_inNP_threeSAT twoEdgeVertexCoverLanguage_inNP).trans
    (polyTimeManyOneReducible_threeSAT_vertexCover.trans
      polyTimeManyOneReducible_vertexCover_terminalSteiner)

/-- `terminalSteinerSubgraphLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeTerminalSteiner`. -/
theorem terminalSteinerSubgraphLanguage_isNPHard :
    IsNPHard encodeTerminalSteiner terminalSteinerSubgraphLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_vertexCover.trans
      polyTimeManyOneReducible_vertexCover_terminalSteiner)

/-- `terminalSteinerSubgraphLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeTerminalSteiner`. -/
theorem terminalSteinerSubgraphLanguage_isNPComplete :
    IsNPComplete encodeTerminalSteiner terminalSteinerSubgraphLanguage :=
  IsNPComplete.of_threeSAT_reducible terminalSteinerSubgraphLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_vertexCover.trans
      polyTimeManyOneReducible_vertexCover_terminalSteiner)

/-- Non-vacuity: `terminalSteinerSubgraphLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_terminalSteinerSubgraphLanguage :
    ∃ I₁ I₂ : TerminalSteinerInstance,
      I₁ ∈ terminalSteinerSubgraphLanguage ∧ I₂ ∉ terminalSteinerSubgraphLanguage :=
  ⟨vertexCoverToTerminalSteiner yesWitnessVertexCover,
    vertexCoverToTerminalSteiner noWitnessVertexCover,
    (vertexCoverToTerminalSteiner_mem_iff yesWitnessVertexCover).mpr
      (yesWitnessVertexCover_def ▸ yesWitnessVertexCover_mem),
    fun h ↦ noWitnessVertexCover_not_mem
      (noWitnessVertexCover_def ▸
        (vertexCoverToTerminalSteiner_mem_iff noWitnessVertexCover).mp h)⟩

end Papers.arxiv_2410_16231
