module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hall.BipartiteMatching
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Independence and Matching Inequalities for Regular Graphs

This module formalizes the introductory independence-order inequalities, the bipartite-cut
reduction, Hall's marriage double-counting argument, the Caro–Davila–Pepper theorem
$\alpha(G) \le \mu(G)$ for positive-degree regular graphs, and its cubic corollaries and
sharpness families from Randy Davila, *Artificial intelligence and machine learning generated
conjectures with TxGraffiti* (`arXiv:2407.02731v1`).

## Main declarations

- **Introductory order bounds**:
  - `Papers.arxiv_2407_02731.indepNum_le_card`,
    `Papers.arxiv_2407_02731.indepNum_le_natCard`: $\alpha(G) \le n(G)$ for every finite simple
    graph $G$.
  - `Papers.arxiv_2407_02731.indepNum_bot`,
    `Papers.arxiv_2407_02731.indepNum_eq_card_iff`: sharpness of $\alpha(G) \le n(G)$ on edgeless
    graphs $G = \bot$.
  - `Papers.arxiv_2407_02731.indepNum_add_one_le_card_of_connected`,
    `Papers.arxiv_2407_02731.indepNum_le_card_sub_one_of_connected`,
    `Papers.arxiv_2407_02731.indepNum_le_natCard_sub_one_of_connected`: $\alpha(G) \le n(G) - 1$
    for every finite nontrivial connected graph $G$.
  - `Papers.arxiv_2407_02731.indepNum_starGraph`,
    `Papers.arxiv_2407_02731.not_indepNum_le_card_sub_one_bot_fin_two`,
    `Papers.arxiv_2407_02731.not_indepNum_le_card_sub_one_bot_fin_one`: sharpness of
    $\alpha(G) \le n(G) - 1$ on star graphs $K_{1,n-1}$ and necessity of connectedness and
    nontriviality.
- **Bipartite cut and Hall double-counting**:
  - `Papers.arxiv_2407_02731.bipartiteCut`, `Papers.arxiv_2407_02731.bipartiteCut_def`,
    `Papers.arxiv_2407_02731.bipartiteCut_adj`, `Papers.arxiv_2407_02731.bipartiteCut_le`,
    `Papers.arxiv_2407_02731.isBipartiteWith_bipartiteCut`: the bipartite subgraph $H$ with parts
    $X$ and $Y = V(G) \setminus X$ obtained by deleting edges with both endpoints in $Y$ when $X$
    is independent.
  - `Papers.arxiv_2407_02731.neighborSet_bipartiteCut_eq_of_isIndepSet`,
    `Papers.arxiv_2407_02731.neighborFinset_bipartiteCut_eq_of_isIndepSet`,
    `Papers.arxiv_2407_02731.degree_bipartiteCut_of_isIndepSet_of_isRegularOfDegree`,
    `Papers.arxiv_2407_02731.degree_bipartiteCut_le_of_isRegularOfDegree`: open-neighborhood
    preservation on $X$, exact degree $r$ on $X$, and degree bound $\le r$ on $Y$.
  - `Papers.arxiv_2407_02731.bipartiteCutEdges`,
    `Papers.arxiv_2407_02731.card_bipartiteCutEdges_eq_mul_of_isRegularOfDegree`,
    `Papers.arxiv_2407_02731.card_bipartiteCutEdges_le_mul_of_isRegularOfDegree`,
    `Papers.arxiv_2407_02731.card_le_card_neighborsIn_bipartiteCut_of_isRegularOfDegree`:
    the double-counting identity $e_H(S, N_H(S)) = r|S| \le r|N_H(S)|$ and Hall's marriage
    condition $|S| \le |N_H(S)|$ for all $S \subseteq X$.
  - `Papers.arxiv_2407_02731.exists_isMatching_bipartiteCut_of_isIndepSet`,
    `Papers.arxiv_2407_02731.card_le_matchingNumber_of_isIndepSet_of_isRegularOfDegree`:
    existence of a matching saturating $X$ in $H$ and the resulting bound $|X| \le \mu(G)$.
- **Main theorem and cubic/regular corollaries**:
  - `Papers.arxiv_2407_02731.indepNum_le_matchingNumber_of_isRegularOfDegree`,
    `Papers.arxiv_2407_02731.indepNum_le_matchingNumber_of_isRegularOfDegree_finite`:
    $\alpha(G) \le \mu(G)$ for every finite $r$-regular graph $G$ with $r > 0$ (Caro–Davila–Pepper).
  - `Papers.arxiv_2407_02731.one_le_indepNum_of_connected`,
    `Papers.arxiv_2407_02731.indepNum_le_matchingNumber_of_connected_of_isRegularOfDegree`:
    confirmation of Conjecture 3.
  - `Papers.arxiv_2407_02731.IsCubic`, `Papers.arxiv_2407_02731.isCubic_def`,
    `Papers.arxiv_2407_02731.isCubic_iff`,
    `Papers.arxiv_2407_02731.indepNum_le_matchingNumber_of_isCubic`,
    `Papers.arxiv_2407_02731.indepNum_le_matchingNumber_of_connected_of_isCubic`:
    confirmation of Conjectures 2 and 4
    for cubic ($3$-regular) graphs.
  - `Papers.arxiv_2407_02731.connected_completeBipartiteGraph_fin`,
    `Papers.arxiv_2407_02731.isRegularOfDegree_completeBipartiteGraph_fin`,
    `Papers.arxiv_2407_02731.indepNum_completeBipartiteGraph_fin`,
    `Papers.arxiv_2407_02731.matchingNumber_completeBipartiteGraph_fin`,
    `Papers.arxiv_2407_02731.indepNum_eq_matchingNumber_completeBipartiteGraph_fin`,
    `Papers.arxiv_2407_02731.indepNum_eq_matchingNumber_completeBipartiteGraph_fin_three`,
    `Papers.arxiv_2407_02731.not_indepNum_le_matchingNumber_bot`:
    sharpness of $\alpha(G) \le \mu(G)$ on connected $r$-regular graphs $K_{r,r}$ for every $r > 0$
    (and $K_{3,3}$ for connected cubic graphs), plus necessity of $r > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`):
- Section 1:
  `indepNum_le_card`, `indepNum_le_natCard`, `indepNum_bot`, `indepNum_eq_card_iff`,
  `indepNum_add_one_le_card_of_connected`, `indepNum_le_card_sub_one_of_connected`,
  `indepNum_le_natCard_sub_one_of_connected`, `indepNum_starGraph`,
  `not_indepNum_le_card_sub_one_bot_fin_two`, `not_indepNum_le_card_sub_one_bot_fin_one`.
- Section 3.3 and
  Section 4:
  `bipartiteCut`, `neighborSet_bipartiteCut_eq_of_isIndepSet`,
  `degree_bipartiteCut_of_isIndepSet_of_isRegularOfDegree`,
  `degree_bipartiteCut_le_of_isRegularOfDegree`,
  `card_bipartiteCutEdges_eq_mul_of_isRegularOfDegree`,
  `card_bipartiteCutEdges_le_mul_of_isRegularOfDegree`,
  `card_le_card_neighborsIn_bipartiteCut_of_isRegularOfDegree`,
  `exists_isMatching_bipartiteCut_of_isIndepSet`,
  `card_le_matchingNumber_of_isIndepSet_of_isRegularOfDegree`,
  `indepNum_le_matchingNumber_of_isRegularOfDegree`,
  `indepNum_le_matchingNumber_of_isRegularOfDegree_finite`,
  `one_le_indepNum_of_connected`,
  `indepNum_le_matchingNumber_of_connected_of_isRegularOfDegree`,
  `IsCubic`, `indepNum_le_matchingNumber_of_isCubic`,
  `indepNum_le_matchingNumber_of_connected_of_isCubic`,
  `indepNum_eq_matchingNumber_completeBipartiteGraph_fin`,
  `indepNum_eq_matchingNumber_completeBipartiteGraph_fin_three`,
  `not_indepNum_le_matchingNumber_bot`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2407_02731

/-! ### 1. Introductory Independence Number Bounds -/

section IntroBounds

variable {V : Type*}

/-- **Equation (1)** (`Fintype` form): for every finite simple graph `G`,
the independence number $\alpha(G)$ is at most the order $n(G) = |V(G)|$. -/
theorem indepNum_le_card [Fintype V] (G : SimpleGraph V) : G.indepNum ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact s.card_le_univ

/-- **Equation (1)** (`Nat.card` form): for every finite simple graph `G`,
`G.indepNum ≤ Nat.card V`. -/
theorem indepNum_le_natCard [Finite V] (G : SimpleGraph V) : G.indepNum ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact indepNum_le_card G

/-- The edgeless graph `⊥` on a finite vertex type `V` attains equality $\alpha(\bot) = |V|$. -/
theorem indepNum_bot [Fintype V] : (⊥ : SimpleGraph V).indepNum = Fintype.card V := by
  refine le_antisymm (indepNum_le_card ⊥) ?_
  have huniv : (⊥ : SimpleGraph V).IsIndepSet ((Finset.univ : Finset V) : Set V) := by
    intro _ _ _ _ _ hadj
    exact hadj
  simpa using huniv.card_le_indepNum

/-- Equality holds in $\alpha(G) \le n(G)$ if and only if $G$ is the edgeless graph `⊥`. -/
theorem indepNum_eq_card_iff [Fintype V] (G : SimpleGraph V) :
    G.indepNum = Fintype.card V ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ indepNum_bot⟩
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (hs.card_eq.trans h)
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  have hu : u ∈ (s : Set V) := by simp [hs_univ]
  have hv : v ∈ (s : Set V) := by simp [hs_univ]
  exact hs.isIndepSet hu hv hadj.ne hadj

/-- **Equation (2)** (additive guarded form): for every finite, nontrivial,
connected simple graph `G`, $\alpha(G) + 1 \le n(G)$. -/
theorem indepNum_add_one_le_card_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.indepNum + 1 ≤ Fintype.card V := by
  have hle := indepNum_le_card G
  by_contra hgt
  have heq : G.indepNum = Fintype.card V := by omega
  have hbot : G = ⊥ := (indepNum_eq_card_iff G).mp heq
  subst hbot
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

/-- **Equation (2)** (`Fintype` form): for every finite, nontrivial,
connected simple graph `G`, $\alpha(G) \le n(G) - 1$. -/
theorem indepNum_le_card_sub_one_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.indepNum ≤ Fintype.card V - 1 := by
  have h := indepNum_add_one_le_card_of_connected hconn
  omega

/-- **Equation (2)** (`Nat.card` form): for every finite, nontrivial,
connected simple graph `G`, `G.indepNum ≤ Nat.card V - 1`. -/
theorem indepNum_le_natCard_sub_one_of_connected [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.indepNum ≤ Nat.card V - 1 := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact indepNum_le_card_sub_one_of_connected hconn

/-- **Sharpness of Equation (2)**: on any finite nontrivial type `V`,
the star graph `starGraph r` is connected and attains $\alpha(K_{1,n-1}) = |V| - 1$. -/
theorem indepNum_starGraph [Fintype V] [Nontrivial V] (r : V) :
    (starGraph r).indepNum = Fintype.card V - 1 := by
  classical
  refine le_antisymm (indepNum_le_card_sub_one_of_connected (connected_starGraph r)) ?_
  let L : Finset V := Finset.univ.erase r
  have hL : (starGraph r).IsIndepSet (L : Set V) := by
    intro u hu v hv huv hadj
    have hur : u ≠ r := (Finset.mem_erase.mp hu).1
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    rcases (starGraph_adj.mp hadj).2 with rfl | rfl
    · exact hur rfl
    · exact hvr rfl
  have hcard : L.card = Fintype.card V - 1 := by
    simp [L, Finset.card_erase_of_mem (Finset.mem_univ r)]
  simpa [hcard] using hL.card_le_indepNum

/-- **Necessity of connectedness in Equation (2)**: the disconnected edgeless graph `⊥` on `Fin 2`
is nontrivial but has $\alpha(\bot) = 2 > 2 - 1$. -/
theorem not_indepNum_le_card_sub_one_bot_fin_two :
    ¬ ((⊥ : SimpleGraph (Fin 2)).indepNum ≤ Fintype.card (Fin 2) - 1) := by
  rw [indepNum_bot, Fintype.card_fin]
  decide

/-- **Necessity of nontriviality in Equation (2)**: the $1$-vertex graph `⊥` on `Fin 1` is
connected (`Subsingleton.connected`) but has $\alpha(K_1) = 1 > 1 - 1 = 0$. -/
theorem not_indepNum_le_card_sub_one_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      ¬ ((⊥ : SimpleGraph (Fin 1)).indepNum ≤ Fintype.card (Fin 1) - 1) := by
  refine ⟨{ preconnected := fun u v ↦ by rw [Subsingleton.elim u v] }, ?_⟩
  rw [indepNum_bot, Fintype.card_fin]
  decide

end IntroBounds

/-! ### 2. Bipartite Cut Construction and Hall Double-Counting -/

section BipartiteCut

variable {V : Type*}

/-- Given a simple graph `G` and a vertex subset `X : Finset V`, `bipartiteCut G X` is the
spanning bipartite subgraph $H \le G$ with partite sets $X$ and $Y = V \setminus X$ retaining only
the edges of `G` with one endpoint in `X` and the other outside `X`. When `X` is an independent
set of `G`, this is precisely the graph obtained by removing all edges of `G` with both endpoints
in $Y = V \setminus X$. -/
def bipartiteCut (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X))
  symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩

/-- Definitional equality for `bipartiteCut`. -/
lemma bipartiteCut_def (G : SimpleGraph V) (X : Finset V) :
    bipartiteCut G X =
      { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X))
        symm := ⟨fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G.loopless.irrefl _ hadj⟩ } := by rfl

/-- Adjacency characterization in `bipartiteCut G X`. -/
@[simp, grind =]
lemma bipartiteCut_adj (G : SimpleGraph V) (X : Finset V) (u v : V) :
    (bipartiteCut G X).Adj u v ↔ G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X)) := by
  exact Iff.rfl

/-- Decidable adjacency instance for `bipartiteCut G X`. -/
instance instDecidableRelBipartiteCutAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : DecidableRel (bipartiteCut G X).Adj := fun u v ↦
  decidable_of_iff (G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X))) (bipartiteCut_adj G X u v).symm

/-- `bipartiteCut G X` is a spanning subgraph of `G`. -/
theorem bipartiteCut_le (G : SimpleGraph V) (X : Finset V) :
    bipartiteCut G X ≤ G := fun _ _ h ↦ (bipartiteCut_adj G X _ _).mp h |>.1

/-- On a finite vertex type, `bipartiteCut G X` is bipartite with parts `X` and `Xᶜ`. -/
theorem isBipartiteWith_bipartiteCut [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) :
    (bipartiteCut G X).IsBipartiteWith (X : Set V) ((Xᶜ : Finset V) : Set V) := by
  refine ⟨Finset.disjoint_coe.mpr disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_compl]
  exact ((bipartiteCut_adj G X u v).mp huv).2

/-- When `X` is an independent set of `G`, `bipartiteCut G X` is obtained from `G` by deleting
precisely the edges with both endpoints outside `X` (i.e. in $Y = V \setminus X$). -/
theorem bipartiteCut_adj_iff_of_isIndepSet {G : SimpleGraph V} {X : Finset V}
    (hX : G.IsIndepSet (X : Set V)) (u v : V) :
    (bipartiteCut G X).Adj u v ↔ G.Adj u v ∧ ¬ (u ∉ X ∧ v ∉ X) := by
  rw [bipartiteCut_adj]
  refine and_congr_right fun hadj ↦ ?_
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · exact False.elim (hX hu hv hadj.ne hadj)
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-- In `bipartiteCut G X`, every vertex `u ∈ X` has the exact same open neighborhood as in `G`,
and all of its neighbors lie outside `X`. -/
theorem neighborSet_bipartiteCut_eq_of_isIndepSet {G : SimpleGraph V}
    {X : Finset V} (hX : G.IsIndepSet (X : Set V)) {u : V} (hu : u ∈ X) :
    (bipartiteCut G X).neighborSet u = G.neighborSet u := by
  ext v
  simp only [mem_neighborSet, bipartiteCut_adj, and_iff_left_iff_imp]
  intro hadj
  refine Or.inl ⟨hu, fun hv ↦ hX hu hv hadj.ne hadj⟩

/-- Finset version of `neighborSet_bipartiteCut_eq_of_isIndepSet`: for `u ∈ X` in an independent
set `X`, `(bipartiteCut G X).neighborFinset u = G.neighborFinset u`. -/
theorem neighborFinset_bipartiteCut_eq_of_isIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
    (hX : G.IsIndepSet (X : Set V)) {u : V} (hu : u ∈ X) :
    (bipartiteCut G X).neighborFinset u = G.neighborFinset u := by
  ext v
  simp only [mem_neighborFinset]
  exact Set.ext_iff.mp (neighborSet_bipartiteCut_eq_of_isIndepSet hX hu) v

/-- In an $r$-regular graph `G` with independent set `X`, every vertex `u ∈ X` has degree `r` in
the bipartite cut `H = bipartiteCut G X`. -/
theorem degree_bipartiteCut_of_isIndepSet_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ}
    (hX : G.IsIndepSet (X : Set V)) (hreg : G.IsRegularOfDegree r) {u : V} (hu : u ∈ X) :
    (bipartiteCut G X).degree u = r := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_bipartiteCut_eq_of_isIndepSet hX hu,
    card_neighborFinset_eq_degree, hreg u]

/-- In an $r$-regular graph `G`, every vertex `v : V` (in particular every $v \in N_H(S)$)
has degree at most `r` in `H = bipartiteCut G X`. -/
theorem degree_bipartiteCut_le_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (v : V) :
    (bipartiteCut G X).degree v ≤ r :=
  (degree_le_of_le (bipartiteCut_le G X)).trans_eq (hreg v)

/-- The set of directed edges of $H = \mathrm{bipartiteCut}\ G\ X$ from a subset $S \subseteq X$
to its neighborhood $N_H(S)$ in $Y = Xᶜ$, modeling $e(S, N_H(S))$ in the proof of Theorem 5. -/
noncomputable def bipartiteCutEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X S : Finset V) : Finset (V × V) :=
  (S ×ˢ (bipartiteCut G X).neighborsIn Xᶜ S).filter fun e ↦ (bipartiteCut G X).Adj e.1 e.2

/-- Definitional equality for `bipartiteCutEdges`. -/
lemma bipartiteCutEdges_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X S : Finset V) :
    bipartiteCutEdges G X S =
      (S ×ˢ (bipartiteCut G X).neighborsIn Xᶜ S).filter fun e ↦ (bipartiteCut G X).Adj e.1 e.2 := by
  rfl

/-- Membership characterization for `bipartiteCutEdges`. -/
@[simp, grind =]
lemma mem_bipartiteCutEdges [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X S : Finset V} {e : V × V} :
    e ∈ bipartiteCutEdges G X S ↔
      e.1 ∈ S ∧ e.2 ∈ (bipartiteCut G X).neighborsIn Xᶜ S ∧ (bipartiteCut G X).Adj e.1 e.2 := by
  simp [bipartiteCutEdges_def, and_assoc]

/-- **Double-counting identity $e(S, N_H(S)) = r |S|$** in the proof of Theorem 5: if `G` is
$r$-regular, `X` is an independent set, and $S \subseteq X$, then every vertex in $S$ has
exactly $r$ neighbors in $N_H(S) \subseteq Y$, so `#(bipartiteCutEdges G X S) = r * S.card`. -/
theorem card_bipartiteCutEdges_eq_mul_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} {r : ℕ}
    (hX : G.IsIndepSet (X : Set V)) (hreg : G.IsRegularOfDegree r) (hSX : S ⊆ X) :
    #(bipartiteCutEdges G X S) = r * S.card := by
  let H := bipartiteCut G X
  let N := H.neighborsIn Xᶜ S
  have hmaps : Set.MapsTo Prod.fst (bipartiteCutEdges G X S : Set (V × V)) (S : Set V) :=
    fun e he ↦ (mem_bipartiteCutEdges.mp he).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ u ∈ S,
      #((bipartiteCutEdges G X S).filter fun e ↦ e.1 = u) = r := fun u huS ↦ by
    have huX : u ∈ X := hSX huS
    rw [← degree_bipartiteCut_of_isIndepSet_of_isRegularOfDegree hX hreg huX,
      ← H.card_neighborFinset_eq_degree u]
    refine Finset.card_bij (fun e _ ↦ e.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun w hw ↦ ?_)
    · obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he
      exact (mem_neighborFinset H e.1 e.2).mpr (mem_bipartiteCutEdges.mp heE).2.2
    · exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq
    · have hadj : H.Adj u w := (mem_neighborFinset H u w).mp hw
      have hwXc : w ∈ Xᶜ := Finset.mem_compl.mpr <| by
        rcases ((bipartiteCut_adj G X u w).mp hadj).2 with ⟨_, hwX⟩ | ⟨huX', _⟩
        · exact hwX
        · exact absurd huX huX'
      have hwN : w ∈ N := mem_neighborsIn.mpr ⟨hwXc, u, huS, hadj⟩
      exact ⟨(u, w), Finset.mem_filter.mpr
        ⟨mem_bipartiteCutEdges.mpr ⟨huS, hwN, hadj⟩, rfl⟩, rfl⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Double-counting upper bound $e(S, N_H(S)) \le r |N_H(S)|$** in the proof of Theorem 5:
if `G` is $r$-regular, each vertex in $N_H(S)$ has at most $r$ neighbors in $S$, so
`#(bipartiteCutEdges G X S) ≤ r * ((bipartiteCut G X).neighborsIn Xᶜ S).card`. -/
theorem card_bipartiteCutEdges_le_mul_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} {r : ℕ}
    (hreg : G.IsRegularOfDegree r) :
    #(bipartiteCutEdges G X S) ≤ r * ((bipartiteCut G X).neighborsIn Xᶜ S).card := by
  let H := bipartiteCut G X
  let N := H.neighborsIn Xᶜ S
  have hmaps : Set.MapsTo Prod.snd (bipartiteCutEdges G X S : Set (V × V)) (N : Set V) :=
    fun e he ↦ (mem_bipartiteCutEdges.mp he).2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ w ∈ N,
      #((bipartiteCutEdges G X S).filter fun e ↦ e.2 = w) ≤ r := fun w _ ↦ by
    have hinj : #((bipartiteCutEdges G X S).filter fun e ↦ e.2 = w) ≤
        (H.neighborFinset w).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      · obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he
        rw [Finset.mem_coe, mem_neighborFinset]
        exact (mem_bipartiteCutEdges.mp heE).2.2.symm
      · exact Prod.ext heq ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
    rw [H.card_neighborFinset_eq_degree w] at hinj
    exact hinj.trans (degree_bipartiteCut_le_of_isRegularOfDegree (X := X) hreg w)
  calc
    ∑ w ∈ N, #((bipartiteCutEdges G X S).filter fun e ↦ e.2 = w)
        ≤ ∑ _w ∈ N, r := Finset.sum_le_sum hfib
    _ = r * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Hall's Marriage Condition $|S| \le |N_H(S)|$** in the proof of Theorem 5: in an $r$-regular
graph `G` with $r > 0$ and independent set `X`, every subset $S \subseteq X$ satisfies
`S.card ≤ ((bipartiteCut G X).neighborsIn Xᶜ S).card`. -/
theorem card_le_card_neighborsIn_bipartiteCut_of_isRegularOfDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} {r : ℕ}
    (hX : G.IsIndepSet (X : Set V)) (hreg : G.IsRegularOfDegree r) (hr : 0 < r) (hSX : S ⊆ X) :
    S.card ≤ ((bipartiteCut G X).neighborsIn Xᶜ S).card := by
  have h1 := card_bipartiteCutEdges_eq_mul_of_isRegularOfDegree hX hreg hSX
  have h2 := card_bipartiteCutEdges_le_mul_of_isRegularOfDegree (X := X) (S := S) hreg
  rw [h1] at h2
  exact Nat.le_of_mul_le_mul_left h2 hr

/-- **Hall's Theorem application in Theorem 5**: in an $r$-regular graph `G` with $r > 0$, for any
independent set `X`, the bipartite cut $H = \mathrm{bipartiteCut}\ G\ X$ admits a matching
covering `X`. -/
theorem exists_isMatching_bipartiteCut_of_isIndepSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ}
    (hX : G.IsIndepSet (X : Set V)) (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    ∃ M : (bipartiteCut G X).Subgraph, M.IsMatching ∧ (X : Set V) ⊆ M.verts := by
  classical
  rw [(isBipartiteWith_bipartiteCut G X).exists_isMatching_iff_hall]
  intro S hSX
  exact card_le_card_neighborsIn_bipartiteCut_of_isRegularOfDegree hX hreg hr hSX

/-- Every independent set `X` in a finite $r$-regular graph `G` with $r > 0$ has cardinality at
most the matching number $\mu(G)$ (`G.matchingNumber`). -/
theorem card_le_matchingNumber_of_isIndepSet_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {r : ℕ}
    (hX : G.IsIndepSet (X : Set V)) (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    X.card ≤ G.matchingNumber := by
  classical
  have hM := exists_isMatching_bipartiteCut_of_isIndepSet hX hreg hr
  rw [(isBipartiteWith_bipartiteCut G X).exists_isMatching_iff_exists_isOneToRMasterMap_one] at hM
  obtain ⟨m, hm⟩ := hM
  obtain ⟨hmap, hinj⟩ := (isOneToRMasterMap_one_iff (bipartiteCut G X) X Xᶜ m).mp hm
  let φ : Fin X.card ≃ X := (Finset.equivFin X).symm
  let f : Fin X.card → V := fun i ↦ (φ i).1
  let g : Fin X.card → V := fun i ↦ m (φ i).1
  have hcont : cliqueUnion (fun _ : Fin X.card ↦ 2) ⊑ G := by
    refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact φ.injective (Subtype.ext hij)
    · intro i j hij
      exact φ.injective (Subtype.ext (hinj (φ i).2 (φ j).2 hij))
    · intro i j hij
      have hfi : f i ∈ X := (φ i).2
      have hgj : g j ∈ Xᶜ := (hmap (φ j).1 (φ j).2).1
      exact Finset.mem_compl.mp hgj (hij ▸ hfi)
    · intro i
      exact (bipartiteCut_le G X) (hmap (φ i).1 (φ i).2).2
  exact le_matchingNumber_iff.mpr hcont

end BipartiteCut

/-! ### 3. Main Theorem 5 and Conjectures 2, 3, 4 -/

section MainTheorem

variable {V : Type*}

/-- **Theorem 5 (`\label{thm:alpha-mu}`, Caro–Davila–Pepper)**: if `G` is a finite $r$-regular
simple graph with $r > 0$, then its independence number $\alpha(G)$ (`G.indepNum`) is at most its
matching number $\mu(G)$ (`G.matchingNumber`). -/
theorem indepNum_le_matchingNumber_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    G.indepNum ≤ G.matchingNumber := by
  obtain ⟨X, hX⟩ := G.exists_isNIndepSet_indepNum
  rw [← hX.card_eq]
  exact card_le_matchingNumber_of_isIndepSet_of_isRegularOfDegree hX.isIndepSet hreg hr

/-- **Theorem 5** (`[Finite V]` formulation without `DecidableRel`):
for any $r$-regular graph `G` on a finite vertex type `V` with $r > 0$,
`G.indepNum ≤ G.matchingNumber`. -/
theorem indepNum_le_matchingNumber_of_isRegularOfDegree_finite [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    G.indepNum ≤ G.matchingNumber := by
  classical
  cases nonempty_fintype V
  refine indepNum_le_matchingNumber_of_isRegularOfDegree (fun v ↦ ?_) hr
  convert hreg v

/-- Every finite connected simple graph has independence number at least `1`. -/
theorem one_le_indepNum_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    1 ≤ G.indepNum := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have hv : G.IsIndepSet (({v} : Finset V) : Set V) := by
    simp [IsIndepSet]
  simpa using hv.card_le_indepNum

/-- **Confirmation of Conjecture 3**: if `G` is a connected and
$r$-regular finite graph with $r > 0$, then $1 \le \alpha(G) \le \mu(G)$. -/
theorem indepNum_le_matchingNumber_of_connected_of_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree r) (hr : 0 < r) :
    1 ≤ G.indepNum ∧ G.indepNum ≤ G.matchingNumber :=
  ⟨one_le_indepNum_of_connected hconn, indepNum_le_matchingNumber_of_isRegularOfDegree hreg hr⟩

/-- A simple graph `G` is **cubic** if it is $3$-regular (`G.IsRegularOfDegree 3`). -/
def IsCubic (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.IsRegularOfDegree 3

/-- Definitional equality for `IsCubic`. -/
lemma isCubic_def (G : SimpleGraph V) [G.LocallyFinite] :
    IsCubic G = G.IsRegularOfDegree 3 := by rfl

/-- Characterization of `IsCubic` as $3$-regularity. -/
@[simp, grind =]
lemma isCubic_iff (G : SimpleGraph V) [G.LocallyFinite] :
    IsCubic G ↔ G.IsRegularOfDegree 3 := by exact Iff.rfl

/-- **Confirmation of Table 1 Row 1**: if `G` is a finite
cubic ($3$-regular) graph, then $\alpha(G) \le \mu(G)$. -/
theorem indepNum_le_matchingNumber_of_isCubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : IsCubic G) :
    G.indepNum ≤ G.matchingNumber :=
  indepNum_le_matchingNumber_of_isRegularOfDegree ((isCubic_iff G).mp hcub) (by decide)

/-- **Confirmation of Conjectures 2 and 4**: if `G` is a connected and cubic ($3$-regular) finite
graph, then $1 \le \alpha(G) \le \mu(G)$. -/
theorem indepNum_le_matchingNumber_of_connected_of_isCubic [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcub : IsCubic G) :
    1 ≤ G.indepNum ∧ G.indepNum ≤ G.matchingNumber :=
  ⟨one_le_indepNum_of_connected hconn, indepNum_le_matchingNumber_of_isCubic hcub⟩

end MainTheorem

/-! ### 4. Sharpness of Theorem 5 and Conjectures 2, 3, 4 on $K_{r,r}$ and $K_{3,3}$ -/

section Sharpness

/-- Scoped decidable adjacency instance for `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-- For every `r > 0`, the complete bipartite graph $K_{r,r}$
(`completeBipartiteGraph (Fin r) (Fin r)`) is connected. -/
theorem connected_completeBipartiteGraph_fin {r : ℕ} (hr : 0 < r) :
    (completeBipartiteGraph (Fin r) (Fin r)).Connected := by
  let z : Fin r := ⟨0, hr⟩
  have hreach : ∀ x : Fin r ⊕ Fin r,
      (completeBipartiteGraph (Fin r) (Fin r)).Reachable (.inl z) x := by
    rintro (u | w)
    · exact (Adj.reachable (v := .inr z) (by simp)).trans (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨.inl z⟩ }

/-- The complete bipartite graph $K_{r,r}$ (`completeBipartiteGraph (Fin r) (Fin r)`) is
$r$-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_fin (r : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin r)).IsRegularOfDegree r := by
  rintro (u | w)
  · have hN : (completeBipartiteGraph (Fin r) (Fin r)).neighborFinset (.inl u) =
        Finset.univ.map Function.Embedding.inr := by
      ext (x | y) <;> simp
    rw [← card_neighborFinset_eq_degree, hN, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hN : (completeBipartiteGraph (Fin r) (Fin r)).neighborFinset (.inr w) =
        Finset.univ.map Function.Embedding.inl := by
      ext (x | y) <;> simp
    rw [← card_neighborFinset_eq_degree, hN, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The matching number of $K_{r,r}$ (`completeBipartiteGraph (Fin r) (Fin r)`) is `r`. -/
theorem matchingNumber_completeBipartiteGraph_fin (r : ℕ) :
    (completeBipartiteGraph (Fin r) (Fin r)).matchingNumber = r := by
  refine le_antisymm ?_ ?_
  · have hle := matchingNumber_le_card_div_two (completeBipartiteGraph (Fin r) (Fin r))
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hle
    omega
  · rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
    refine ⟨Sum.inl, Sum.inr, Sum.inl_injective, Sum.inr_injective,
      fun i j h ↦ Sum.inl_ne_inr h, fun i ↦ by simp⟩

/-- For every `r > 0`, the independence number of $K_{r,r}$
(`completeBipartiteGraph (Fin r) (Fin r)`) is `r`. -/
theorem indepNum_completeBipartiteGraph_fin {r : ℕ} (hr : 0 < r) :
    (completeBipartiteGraph (Fin r) (Fin r)).indepNum = r := by
  refine le_antisymm ?_ ?_
  · exact (indepNum_le_matchingNumber_of_isRegularOfDegree
      (isRegularOfDegree_completeBipartiteGraph_fin r) hr).trans_eq
      (matchingNumber_completeBipartiteGraph_fin r)
  · let L : Finset (Fin r ⊕ Fin r) := Finset.univ.map Function.Embedding.inl
    have hL : (completeBipartiteGraph (Fin r) (Fin r)).IsIndepSet (L : Set (Fin r ⊕ Fin r)) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, -, rfl⟩
      simp at hadj
    have hcard : L.card = r := by simp [L]
    simpa [hcard] using hL.card_le_indepNum

/-- **Sharpness of Theorem 5 and Conjecture 3**: for every `r > 0`, the complete bipartite graph
$K_{r,r}$ is connected and $r$-regular and attains $\alpha(K_{r,r}) = \mu(K_{r,r}) = r$. -/
theorem indepNum_eq_matchingNumber_completeBipartiteGraph_fin {r : ℕ} (hr : 0 < r) :
    (completeBipartiteGraph (Fin r) (Fin r)).Connected ∧
      (completeBipartiteGraph (Fin r) (Fin r)).IsRegularOfDegree r ∧
      (completeBipartiteGraph (Fin r) (Fin r)).indepNum =
        (completeBipartiteGraph (Fin r) (Fin r)).matchingNumber ∧
      (completeBipartiteGraph (Fin r) (Fin r)).matchingNumber = r :=
  ⟨connected_completeBipartiteGraph_fin hr, isRegularOfDegree_completeBipartiteGraph_fin r,
    (indepNum_completeBipartiteGraph_fin hr).trans
      (matchingNumber_completeBipartiteGraph_fin r).symm,
    matchingNumber_completeBipartiteGraph_fin r⟩

/-- **Sharpness of Conjectures 2 and 4**:
the utility graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) is connected and cubic
($3$-regular) and attains $\alpha(K_{3,3}) = \mu(K_{3,3}) = 3$. -/
theorem indepNum_eq_matchingNumber_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      IsCubic (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).indepNum =
        (completeBipartiteGraph (Fin 3) (Fin 3)).matchingNumber ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).matchingNumber = 3 :=
  indepNum_eq_matchingNumber_completeBipartiteGraph_fin (by decide)

/-- **Necessity of the hypothesis $r > 0$ in Theorem 5**: for any nonempty finite vertex type `V`,
the $0$-regular graph `⊥ : SimpleGraph V` violates $\alpha(G) \le \mu(G)$ since
$\alpha(\bot) = |V| \ge 1 > 0 = \mu(\bot)$. -/
theorem not_indepNum_le_matchingNumber_bot {V : Type*} [Fintype V] [Nonempty V] :
    (⊥ : SimpleGraph V).IsRegularOfDegree 0 ∧
      ¬ ((⊥ : SimpleGraph V).indepNum ≤ (⊥ : SimpleGraph V).matchingNumber) := by
  refine ⟨IsRegularOfDegree.bot, ?_⟩
  rw [indepNum_bot, matchingNumber_bot]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end Sharpness

end Papers.arxiv_2407_02731
