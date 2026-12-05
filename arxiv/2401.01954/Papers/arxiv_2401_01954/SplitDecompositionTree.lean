module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.SplitRecomposition
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

/-!
# Split Decomposition Trees, Perfect Graphs, and Parity Graphs

This module formalizes Theorem 2, Corollary 2,
and Corollary 3 of Section 3 of Tithi Dwary and K. V. Krishna,
*Word-Representability of Graphs with respect to Split Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.IsSplit.connected_splitCompLeft`,
  `Papers.arxiv_2401_01954.IsSplit.connected_splitCompRight`: split components of a connected
  graph are connected.
- `Papers.arxiv_2401_01954.SplitDecompTree`: recursive split-decomposition tree of a graph.
- `Papers.arxiv_2401_01954.SplitDecompTree.isWordRepresentable_iff`,
  `Papers.arxiv_2401_01954.SplitDecompTree.repNumber_eq`: Theorem 2,
  characterizing word-representability and representation number via split-decomposition
  components.
- `SplitDecompTree.not_isWordRepresentable_iff_prime`: Corollary 2, characterizing
  non-word-representable perfect graphs via prime
  components.
- `Papers.arxiv_2401_01954.IsParityGraph`,
  `Papers.arxiv_2401_01954.HasCliqueOrBipartiteSplitDecomp`,
  `isWordRepresentable_of_hasCliqueOrBipartiteSplitDecomp`: Corollary 3, establishing
  word-representability of parity graphs from Cicerone–Di
  Stefano's split-decomposition characterization and Theorem 2.

## Source correspondence

- Section 3 (`paper.tex`, lines 146–164): Theorem 2, Corollary 2, and Corollary 3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section SplitDecompositionTrees

universe u

/-- If $G$ is connected and $\{V_1, V_2\}$ is a split of $G$, then the left split component
$G[V_1 \cup \{v_1\}]$ is connected. -/
theorem IsSplit.connected_splitCompLeft {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    (splitCompLeft G V₁ V₂).Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices hreach : ∀ w : V₁ ⊕ Unit, (splitCompLeft G V₁ V₂).Reachable w (.inr ()) by
    exact (hreach u).trans (hreach v).symm
  intro w
  cases w with
  | inr u => cases u; exact Reachable.refl _
  | inl x =>
    obtain ⟨b, hb, _, _, _⟩ := h.nontrivial_right
    obtain ⟨p⟩ := hconn x.1 b
    let rec haux : ∀ (a c : V) (q : G.Walk a c) (ha : a ∈ V₁),
        c ∉ V₁ → (splitCompLeft G V₁ V₂).Reachable (.inl ⟨a, ha⟩) (.inr ())
      | _, _, .nil, ha, hc => absurd ha hc
      | _, _, @Walk.cons _ _ a d c hadj q, ha, hc => by
        by_cases hd : d ∈ V₁
        · have hadj' : (splitCompLeft G V₁ V₂).Adj (.inl ⟨a, ha⟩) (.inl ⟨d, hd⟩) := hadj
          exact hadj'.reachable.trans (haux d c q hd hc)
        · have ha_nb : a ∈ openNeighbors G V₂ :=
            ⟨fun ha2 ↦ Set.disjoint_left.mp h.disjoint ha ha2, d,
              h.notMem_left_iff_mem_right.mp hd, hadj.symm⟩
          have hadj' : (splitCompLeft G V₁ V₂).Adj (.inl ⟨a, ha⟩) (.inr ()) := ha_nb
          exact hadj'.reachable
    exact haux x.1 b p x.2 (fun hb1 ↦ Set.disjoint_left.mp h.disjoint hb1 hb)

/-- If $G$ is connected and $\{V_1, V_2\}$ is a split of $G$, then the right split component
$G[V_2 \cup \{v_2\}]$ is connected. -/
theorem IsSplit.connected_splitCompRight {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    (splitCompRight G V₁ V₂).Connected :=
  h.symm.connected_splitCompLeft hconn

/-- A recursive split-decomposition tree of a simple graph $G$:
- `leaf G`: a single component graph $G$,
- `node V₁ V₂ hsplit left right`: a split $\{V_1, V_2\}$ of $G$ together with split-decomposition
  trees for the left and right split components. -/
inductive SplitDecompTree : {V : Type u} → SimpleGraph V → Type (u + 1)
  | leaf {V : Type u} (G : SimpleGraph V) : SplitDecompTree G
  | node {V : Type u} {G : SimpleGraph V} (V₁ V₂ : Set V) (hsplit : IsSplit G V₁ V₂)
      (left : SplitDecompTree (splitCompLeft G V₁ V₂))
      (right : SplitDecompTree (splitCompRight G V₁ V₂)) :
      SplitDecompTree G

/-- Predicate asserting that every leaf component $H_i$ in a split-decomposition tree is
word-representable. -/
def SplitDecompTree.AllLeavesWordRepresentable :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => IsWordRepresentable G
  | _, _, .node _ _ _ left right =>
    left.AllLeavesWordRepresentable ∧ right.AllLeavesWordRepresentable

/-- **Theorem 2 (`\label{Theorem_2}`, part 1)**: a finite connected graph $G$ is word-representable
if and only if every component $H_i$ ($1 \le i \le s$) of a split decomposition of $G$ is
word-representable. -/
theorem SplitDecompTree.isWordRepresentable_iff {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (T : SplitDecompTree G) :
    IsWordRepresentable G ↔ T.AllLeavesWordRepresentable := by
  revert ‹Finite V›
  induction T with
  | leaf H => intro _; rfl
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro hfin
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    refine ⟨fun hG ↦ ?_, fun ⟨hL, hR⟩ ↦ ?_⟩
    · exact ⟨(ihL (hsplit.connected_splitCompLeft hconn)).mp
          (splitCompLeft_isWordRepresentable hconn hG hsplit),
        (ihR (hsplit.connected_splitCompRight hconn)).mp
          (splitCompRight_isWordRepresentable hconn hG hsplit)⟩
    · have hL' := (ihL (hsplit.connected_splitCompLeft hconn)).mpr hL
      have hR' := (ihR (hsplit.connected_splitCompRight hconn)).mpr hR
      exact (hL'.splitRecomp hR').of_embedding (splitRecomp_splitComp_iso hsplit).symm.toEmbedding

/-- The maximum representation number $\max_{1 \le i \le s} \mathcal{R}(H_i)$ over all leaf
components $H_i$ in a split-decomposition tree of a finite graph. -/
noncomputable def SplitDecompTree.maxLeafRepNumber :
    {V : Type u} → {G : SimpleGraph V} → [Finite V] → SplitDecompTree G → ℕ
  | _, G, _, .leaf _ => repNumber G
  | _, _, _, .node _ _ _ left right =>
    max left.maxLeafRepNumber right.maxLeafRepNumber

/-- **Theorem 2 (`\label{Theorem_2}`, part 2)**: if $G$ is a finite connected word-representable
graph with split-decomposition components $H_1, \dots, H_s$, then
$\mathcal{R}(G) = \max_{1 \le i \le s} \mathcal{R}(H_i)$. -/
theorem SplitDecompTree.repNumber_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsWordRepresentable G) (T : SplitDecompTree G) :
    repNumber G = T.maxLeafRepNumber := by
  revert ‹Finite V›
  induction T with
  | leaf H => intro _; rfl
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro hfin
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    have hconnL := hsplit.connected_splitCompLeft hconn
    have hconnR := hsplit.connected_splitCompRight hconn
    have hGL := splitCompLeft_isWordRepresentable hconn hG hsplit
    have hGR := splitCompRight_isWordRepresentable hconn hG hsplit
    have hbL : ∃ b : V₁, (splitCompLeft G' V₁ V₂).Adj (.inl b) (.inr ()) := by
      obtain ⟨b, hb⟩ := hsplit.openNeighbors_right_nonempty hconn
      exact ⟨⟨b, hsplit.symm.notMem_left_iff_mem_right.mp hb.1⟩, hb⟩
    have hbR : ∃ b' : V₂, (splitCompRight G' V₁ V₂).Adj (.inl b') (.inr ()) := by
      obtain ⟨b', hb'⟩ := hsplit.openNeighbors_left_nonempty hconn
      exact ⟨⟨b', hsplit.notMem_left_iff_mem_right.mp hb'.1⟩, hb'⟩
    rw [repNumber_congr (splitRecomp_splitComp_iso hsplit).symm,
      repNumber_splitRecomp hGL hGR hbL hbR, ihL hconnL hGL, ihR hconnR hGR]
    rfl

/-- Predicate asserting that every leaf component in a split-decomposition tree is prime. -/
def SplitDecompTree.IsCompleteDecomp :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => IsPrimeGraph G
  | _, _, .node _ _ _ left right =>
    left.IsCompleteDecomp ∧ right.IsCompleteDecomp

/-- Predicate asserting that every leaf component in a split-decomposition tree is perfect. -/
def SplitDecompTree.AllLeavesPerfect :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => G.IsPerfect
  | _, _, .node _ _ _ left right =>
    left.AllLeavesPerfect ∧ right.AllLeavesPerfect

/-- Predicate asserting that at least one leaf component in a split-decomposition tree is a
non-word-representable perfect graph. -/
def SplitDecompTree.HasNonWordRepresentablePerfectLeaf :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => G.IsPerfect ∧ ¬ IsWordRepresentable G
  | _, _, .node _ _ _ left right =>
    left.HasNonWordRepresentablePerfectLeaf ∨ right.HasNonWordRepresentablePerfectLeaf

/-- Every split-decomposition component of a connected perfect graph is perfect, since each
component is isomorphic to an induced subgraph of $G$ and perfection is hereditary. -/
theorem SplitDecompTree.allLeaves_isPerfect {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) (hperf : G.IsPerfect) (T : SplitDecompTree G) :
    T.AllLeavesPerfect := by
  induction T with
  | leaf H => exact hperf
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    obtain ⟨b₀, hb₀⟩ := hsplit.openNeighbors_left_nonempty hconn
    obtain ⟨a₀, ha₀⟩ := hsplit.openNeighbors_right_nonempty hconn
    have hperfL : (splitCompLeft G' V₁ V₂).IsPerfect :=
      SimpleGraph.Embedding.isPerfect
        ((splitCompLeft_iso_induce hsplit hb₀).toEmbedding.trans (Embedding.induce _)) hperf
    have hperfR : (splitCompRight G' V₁ V₂).IsPerfect :=
      SimpleGraph.Embedding.isPerfect
        ((splitCompRight_iso_induce hsplit ha₀).toEmbedding.trans (Embedding.induce _)) hperf
    exact ⟨ihL (hsplit.connected_splitCompLeft hconn) hperfL,
      ihR (hsplit.connected_splitCompRight hconn) hperfR⟩

/-- **Corollary 2**: a finite connected perfect graph $G$ is not
word-representable if and only if at least one of its prime split-decomposition components is a
non-word-representable perfect graph. -/
theorem SplitDecompTree.not_isWordRepresentable_iff_prime {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hperf : G.IsPerfect) (T : SplitDecompTree G) :
    ¬ IsWordRepresentable G ↔ T.HasNonWordRepresentablePerfectLeaf := by
  rw [T.isWordRepresentable_iff hconn]
  revert ‹Finite V›
  induction T with
  | leaf H =>
    intro _
    simp only [SplitDecompTree.AllLeavesWordRepresentable,
      SplitDecompTree.HasNonWordRepresentablePerfectLeaf] at *
    exact ⟨fun h ↦ ⟨hperf, h⟩, fun h ↦ h.2⟩
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro hfin
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    obtain ⟨b₀, hb₀⟩ := hsplit.openNeighbors_left_nonempty hconn
    obtain ⟨a₀, ha₀⟩ := hsplit.openNeighbors_right_nonempty hconn
    have hperfL : (splitCompLeft G' V₁ V₂).IsPerfect :=
      SimpleGraph.Embedding.isPerfect
        ((splitCompLeft_iso_induce hsplit hb₀).toEmbedding.trans (Embedding.induce _)) hperf
    have hperfR : (splitCompRight G' V₁ V₂).IsPerfect :=
      SimpleGraph.Embedding.isPerfect
        ((splitCompRight_iso_induce hsplit ha₀).toEmbedding.trans (Embedding.induce _)) hperf
    simp only [SplitDecompTree.AllLeavesWordRepresentable,
      SplitDecompTree.HasNonWordRepresentablePerfectLeaf, not_and_or]
    rw [ihL (hsplit.connected_splitCompLeft hconn) hperfL,
      ihR (hsplit.connected_splitCompRight hconn) hperfR]

/-- A graph $G$ is a **parity graph** if any two chordless (induced) paths between the same pair
of vertices have lengths of the same parity (`paper.tex`, line 159). -/
def IsParityGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath →
    (∀ i j : ℕ, i + 2 ≤ j → j ≤ p.length → ¬ G.Adj (p.getVert i) (p.getVert j)) →
    (∀ i j : ℕ, i + 2 ≤ j → j ≤ q.length → ¬ G.Adj (q.getVert i) (q.getVert j)) →
    p.length % 2 = q.length % 2

/-- Predicate asserting that every leaf component in a split-decomposition tree is either a
clique (`⊤`) or a bipartite graph (`IsBipartite`). -/
def SplitDecompTree.AllLeavesCliqueOrBipartite :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => G = ⊤ ∨ G.IsBipartite
  | _, _, .node _ _ _ left right =>
    left.AllLeavesCliqueOrBipartite ∧ right.AllLeavesCliqueOrBipartite

/-- A graph admits a split decomposition into cliques and bipartite graphs (characterizing
finite parity graphs by Cicerone–Di Stefano 1999; `paper.tex`, line 159). -/
def HasCliqueOrBipartiteSplitDecomp {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ T : SplitDecompTree G, T.AllLeavesCliqueOrBipartite

/-- **Corollary 3**: every finite connected graph whose minimal split
decomposition consists of cliques and bipartite graphs (i.e., every finite connected parity
graph by Cicerone–Di Stefano 1999) is word-representable. -/
theorem isWordRepresentable_of_hasCliqueOrBipartiteSplitDecomp {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h : HasCliqueOrBipartiteSplitDecomp G) :
    IsWordRepresentable G := by
  obtain ⟨T, hT⟩ := h
  rw [T.isWordRepresentable_iff hconn]
  revert ‹Finite V›
  induction T with
  | @leaf V' H =>
    intro hfin
    rcases hT with rfl | hbip
    · cases nonempty_fintype V'
      refine ⟨Finset.univ.toList, fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v),
        fun a b hab ↦ ?_⟩
      simp only [top_adj, hab, ne_eq, not_false_eq_true, true_iff]
      exact ⟨hab, Finset.mem_toList.mpr (Finset.mem_univ a),
        Finset.mem_toList.mpr (Finset.mem_univ b),
        ((Finset.nodup_toList _).sublist (subword_sublist _ _)).isChain⟩
    · exact IsBipartite.isWordRepresentable hbip
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro hfin
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    exact ⟨ihL (hsplit.connected_splitCompLeft hconn) hT.1,
      ihR (hsplit.connected_splitCompRight hconn) hT.2⟩

end SplitDecompositionTrees

end Papers.arxiv_2401_01954
