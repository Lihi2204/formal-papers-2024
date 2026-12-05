module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14364.RegularityLemma

/-!
# Pure Graph, Reduced Graph, Triangle-Free Stability, and Super-Regular Triples

This module formalizes the pure-graph and reduced-graph constructions associated with the
degree-form regularity lemma, edge-count lower bounds, triangle-free stability lifting, and the
existence of large super-regular triples in dense graphs that are far from bipartite, all under
standard Lean axioms on canonical `SimpleGraph` carriers:

1. **Canonical degree-regularity outputs, pure graph, and reduced graph**: `reducedGraph`,
   `regularityClusterCount`, `regularityExceptionalSet`, `regularityClusters`,
   `regularityClusterSize`, `regularityCleanedGraph`, `regularityCleanedGraph_spec`,
   `regularityPureGraph`, `regularityReducedGraph`, and `regularityReducedGraph_spec`.
2. **Pure-graph and reduced-graph edge-count lower bounds**:
   `card_edgeFinset_regularityPureGraph_ge` and `card_edgeFinset_regularityReducedGraph_ge`.
3. **Erdős–Simonovits triangle-free stability and reduced-graph closeness lifting**:
   `triangleFree_isBetaCloseBipartite` and `isBetaCloseBipartite_of_regularityReducedGraph`.
4. **Triangles in the reduced graph and super-regular triples**:
   `not_cliqueFree_three_regularityReducedGraph` and
   `exists_superRegular_triple_of_isBetaFarBipartite`.

## Main declarations

- `Papers.«arxiv-2412.14364».reducedGraph`,
  `Papers.«arxiv-2412.14364».regularityClusterCount`,
  `Papers.«arxiv-2412.14364».regularityExceptionalSet`,
  `Papers.«arxiv-2412.14364».regularityClusters`,
  `Papers.«arxiv-2412.14364».regularityClusterSize`,
  `Papers.«arxiv-2412.14364».regularityCleanedGraph`,
  `Papers.«arxiv-2412.14364».regularityCleanedGraph_spec`,
  `Papers.«arxiv-2412.14364».regularityPureGraph`,
  `Papers.«arxiv-2412.14364».regularityReducedGraph`,
  `Papers.«arxiv-2412.14364».regularityReducedGraph_spec`.
- `Papers.«arxiv-2412.14364».card_edgeFinset_regularityPureGraph_ge`,
  `Papers.«arxiv-2412.14364».card_edgeFinset_regularityReducedGraph_ge`.
- `Papers.«arxiv-2412.14364».triangleFree_isBetaCloseBipartite`,
  `Papers.«arxiv-2412.14364».isBetaCloseBipartite_of_regularityReducedGraph`,
  `Papers.«arxiv-2412.14364».not_cliqueFree_three_regularityReducedGraph`,
  `Papers.«arxiv-2412.14364».exists_superRegular_triple_of_isBetaFarBipartite`.

## Source correspondence

Corresponds to `dirac.tex`:
- Subsection 4.2, pure/reduced graph definitions (lines 1308–1320): `reducedGraph`,
  `regularityPureGraph`, `regularityReducedGraph`, `regularityReducedGraph_spec`.
- Lemma `\label{lem:pure:size}`: `card_edgeFinset_regularityPureGraph_ge`.
- Corollary `\label{cor:reduced:size}`: `card_edgeFinset_regularityReducedGraph_ge`.
- Lemma `\label{lem:far:triangle}`: `not_cliqueFree_three_regularityReducedGraph`.
- Theorem `\label{thm:stab}`: `triangleFree_isBetaCloseBipartite`.
- Lemma `\label{lem:close}`: `isBetaCloseBipartite_of_regularityReducedGraph`.
- Corollary `\label{cor:supertriple}`: `exists_superRegular_triple_of_isBetaFarBipartite`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2412_14364

/-! ### Pure Graph, Reduced Graph, Stability, and Super-Regular Triples -/

section ReducedAndSuperTriple

/-- The reduced graph `R(G, P, ε, δ)` on cluster indices `Fin ℓ`, where `i` and `j` are adjacent
iff `i ≠ j` and `(P i, P j)` is `(ε, δ)`-regular in `G`. -/
def reducedGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ}
    (P : Fin ℓ → Finset V) (ε δ : ℝ) : SimpleGraph (Fin ℓ) where
  Adj i j := i ≠ j ∧ IsEpsDeltaRegular G ε δ (P i) (P j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem reducedGraph_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ}
    (P : Fin ℓ → Finset V) (ε δ : ℝ) (i j : Fin ℓ) :
    (reducedGraph G P ε δ).Adj i j ↔ i ≠ j ∧ IsEpsDeltaRegular G ε δ (P i) (P j) := Iff.rfl

@[simp, grind =]
theorem reducedGraph_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    {P : Fin ℓ → Finset V} {ε δ : ℝ} {i j : Fin ℓ} :
    (reducedGraph G P ε δ).Adj i j ↔ i ≠ j ∧ IsEpsDeltaRegular G ε δ (P i) (P j) := Iff.rfl

/-- Classical decidability instance for `reducedGraph` adjacency. -/
noncomputable instance instDecidableRelReducedGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (P : Fin ℓ → Finset V) (ε δ : ℝ) :
    DecidableRel (reducedGraph G P ε δ).Adj :=
  Classical.decRel _

/-- Raw output tuple of `szemeredi_regularity_degree_version` under valid parameters, with a
default fallback tuple otherwise. -/
noncomputable def regularityRawTuple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    (ℓ : ℕ) × Finset V × (Fin ℓ → Finset V) × ℕ × (G' : SimpleGraph V) × DecidableRel G'.Adj :=
  if h : 0 < ε ∧ 0 < ℓ₀ ∧ regularityBound ε ℓ₀ ≤ Fintype.card V ∧ δ ∈ Set.Icc (0 : ℝ) 1 then
    let hex := szemeredi_regularity_degree_version G h.1 h.2.1 h.2.2.1 h.2.2.2
    ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
  else
    ⟨0, Finset.univ, Fin.elim0, 1, G, inferInstance⟩

/-- Number of non-exceptional clusters `ℓ` produced by the degree-version regularity lemma. -/
noncomputable def regularityClusterCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) : ℕ :=
  (regularityRawTuple G ε ℓ₀ δ).1

/-- Exceptional vertex set `V₀` produced by the degree-version regularity lemma. -/
noncomputable def regularityExceptionalSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) : Finset V :=
  (regularityRawTuple G ε ℓ₀ δ).2.1

/-- Indexed family of non-exceptional clusters `P : Fin ℓ → Finset V` produced by the
degree-version regularity lemma. -/
noncomputable def regularityClusters {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    Fin (regularityClusterCount G ε ℓ₀ δ) → Finset V :=
  (regularityRawTuple G ε ℓ₀ δ).2.2.1

/-- Common cluster size `M` of each cluster in `regularityClusters`. -/
noncomputable def regularityClusterSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) : ℕ :=
  (regularityRawTuple G ε ℓ₀ δ).2.2.2.1

/-- Cleaned spanning subgraph `G' ≤ G` produced by the degree-version regularity lemma. -/
noncomputable def regularityCleanedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) : SimpleGraph V :=
  (regularityRawTuple G ε ℓ₀ δ).2.2.2.2.1

/-- Decidable adjacency instance for `regularityCleanedGraph`. -/
noncomputable instance instDecidableRelRegularityCleanedGraphAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    DecidableRel (regularityCleanedGraph G ε ℓ₀ δ).Adj :=
  (regularityRawTuple G ε ℓ₀ δ).2.2.2.2.2

/-- Specification of the canonical degree-regularity outputs `regularityClusterCount`,
`regularityExceptionalSet`, `regularityClusters`, `regularityClusterSize`, and
`regularityCleanedGraph`. -/
theorem regularityCleanedGraph_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    let ℓ := regularityClusterCount G ε ℓ₀ δ
    let V₀ := regularityExceptionalSet G ε ℓ₀ δ
    let P := regularityClusters G ε ℓ₀ δ
    let M := regularityClusterSize G ε ℓ₀ δ
    let G' := regularityCleanedGraph G ε ℓ₀ δ
    (ℓ₀ ≤ ℓ ∧ ℓ ≤ regularityBound ε ℓ₀) ∧
      G' ≤ G ∧
      (Disjoint V₀ (Finset.univ.biUnion P) ∧
        (∀ i j : Fin ℓ, i ≠ j → Disjoint (P i) (P j)) ∧
        V₀ ∪ Finset.univ.biUnion P = Finset.univ) ∧
      ((V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧ 0 < M ∧ ∀ i : Fin ℓ, (P i).card = M) ∧
      (∀ v : V, (G.degree v : ℝ) - (δ + ε) * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)) ∧
      (∀ i : Fin ℓ, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v) ∧
      (∀ i j : Fin ℓ, i ≠ j →
        (∀ u ∈ P i, ∀ v ∈ P j, ¬ G'.Adj u v) ∨ IsEpsDeltaRegular G' ε δ (P i) (P j)) := by
  let hex := szemeredi_regularity_degree_version G hε hℓ₀ hn hδ
  have hraw : regularityRawTuple G ε ℓ₀ δ =
      ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩ :=
    dite_eq_left_of_eq_true (eq_true ⟨hε, hℓ₀, hn, hδ⟩)
  let specOf (ℓ : ℕ) (V₀ : Finset V) (P : Fin ℓ → Finset V) (M : ℕ)
      (G' : SimpleGraph V) [DecidableRel G'.Adj] : Prop :=
    (ℓ₀ ≤ ℓ ∧ ℓ ≤ regularityBound ε ℓ₀) ∧
      G' ≤ G ∧
      (Disjoint V₀ (Finset.univ.biUnion P) ∧
        (∀ i j : Fin ℓ, i ≠ j → Disjoint (P i) (P j)) ∧
        V₀ ∪ Finset.univ.biUnion P = Finset.univ) ∧
      ((V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧ 0 < M ∧ ∀ i : Fin ℓ, (P i).card = M) ∧
      (∀ v : V, (G.degree v : ℝ) - (δ + ε) * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)) ∧
      (∀ i : Fin ℓ, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v) ∧
      (∀ i j : Fin ℓ, i ≠ j →
        (∀ u ∈ P i, ∀ v ∈ P j, ¬ G'.Adj u v) ∨ IsEpsDeltaRegular G' ε δ (P i) (P j))
  change (fun t : (ℓ : ℕ) × Finset V × (Fin ℓ → Finset V) × ℕ ×
      (G' : SimpleGraph V) × DecidableRel G'.Adj ↦
    @specOf t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
    (regularityRawTuple G ε ℓ₀ δ)
  rw [hraw]
  exact hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

private lemma card_biUnion_regularityClusters {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (Finset.univ.biUnion (regularityClusters G ε ℓ₀ δ)).card =
      regularityClusterCount G ε ℓ₀ δ * regularityClusterSize G ε ℓ₀ δ := by
  obtain ⟨_, _, ⟨_, hP_disj, _⟩, ⟨_, _, hP_card⟩, _, _, _⟩ :=
    regularityCleanedGraph_spec G hε hℓ₀ hn hδ
  have hpdisj : ((Finset.univ : Finset (Fin (regularityClusterCount G ε ℓ₀ δ))) :
      Set (Fin (regularityClusterCount G ε ℓ₀ δ))).PairwiseDisjoint
        (regularityClusters G ε ℓ₀ δ) :=
    fun i _ j _ hij ↦ hP_disj i j hij
  rw [Finset.card_biUnion hpdisj, Finset.sum_congr rfl fun i _ ↦ hP_card i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The pure graph `G''` obtained from `regularityCleanedGraph` by deleting all edges incident to
the exceptional vertex set `regularityExceptionalSet` (spanning representation of `G'[V \ V₀]`). -/
noncomputable def regularityPureGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) : SimpleGraph V where
  Adj u v := (regularityCleanedGraph G ε ℓ₀ δ).Adj u v ∧
    u ∉ regularityExceptionalSet G ε ℓ₀ δ ∧ v ∉ regularityExceptionalSet G ε ℓ₀ δ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ (regularityCleanedGraph G ε ℓ₀ δ).loopless.irrefl _ h.1⟩

theorem regularityPureGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) (u v : V) :
    (regularityPureGraph G ε ℓ₀ δ).Adj u v ↔
      (regularityCleanedGraph G ε ℓ₀ δ).Adj u v ∧
        u ∉ regularityExceptionalSet G ε ℓ₀ δ ∧ v ∉ regularityExceptionalSet G ε ℓ₀ δ := Iff.rfl

@[simp, grind =]
theorem regularityPureGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {ℓ₀ : ℕ} {δ : ℝ} {u v : V} :
    (regularityPureGraph G ε ℓ₀ δ).Adj u v ↔
      (regularityCleanedGraph G ε ℓ₀ δ).Adj u v ∧
        u ∉ regularityExceptionalSet G ε ℓ₀ δ ∧ v ∉ regularityExceptionalSet G ε ℓ₀ δ := Iff.rfl

/-- Decidable adjacency instance for `regularityPureGraph`. -/
noncomputable instance instDecidableRelRegularityPureGraphAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    DecidableRel (regularityPureGraph G ε ℓ₀ δ).Adj :=
  inferInstanceAs (DecidableRel fun u v ↦ (regularityCleanedGraph G ε ℓ₀ δ).Adj u v ∧
    u ∉ regularityExceptionalSet G ε ℓ₀ δ ∧ v ∉ regularityExceptionalSet G ε ℓ₀ δ)

/-- `regularityPureGraph` is a subgraph of `regularityCleanedGraph`. -/
theorem regularityPureGraph_le_cleanedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    regularityPureGraph G ε ℓ₀ δ ≤ regularityCleanedGraph G ε ℓ₀ δ :=
  fun _ _ h ↦ h.1

/-- Under the degree-regularity hypotheses, `regularityPureGraph` is a subgraph of `G`. -/
theorem regularityPureGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    regularityPureGraph G ε ℓ₀ δ ≤ G :=
  (regularityPureGraph_le_cleanedGraph G ε ℓ₀ δ).trans
    (regularityCleanedGraph_spec G hε hℓ₀ hn hδ).2.1

/-- Equivalence of the edge count of `regularityPureGraph` with the edge count of the induced
subgraph `(regularityCleanedGraph G ε ℓ₀ δ).induce (V₀ᶜ : Set V)`. -/
theorem card_edgeFinset_regularityPureGraph_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    (regularityPureGraph G ε ℓ₀ δ).edgeFinset.card =
      ((regularityCleanedGraph G ε ℓ₀ δ).induce
        ((regularityExceptionalSet G ε ℓ₀ δ)ᶜ : Set V)).edgeFinset.card := by
  refine (Finset.card_bij
    (fun e _ ↦ e.map (fun v ↦ v.1))
    (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ ?_)
    (fun e he ↦ ?_)).symm
  · induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact ⟨he, (Set.mem_compl_iff _ _).mp u.2, (Set.mem_compl_iff _ _).mp v.2⟩
  · exact Sym2.map.injective Subtype.coe_injective h
  · induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    refine ⟨s(⟨u, Set.mem_compl he.2.1⟩, ⟨v, Set.mem_compl he.2.2⟩), ?_, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr he.1

/-- The canonical reduced graph `R = R(G'', (P₀, …, P_{ℓ-1}), ε, δ)` associated with the pure graph
and cluster family of `szemeredi_regularity_degree_version`. -/
noncomputable def regularityReducedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    SimpleGraph (Fin (regularityClusterCount G ε ℓ₀ δ)) :=
  reducedGraph (regularityPureGraph G ε ℓ₀ δ) (regularityClusters G ε ℓ₀ δ) ε δ

theorem regularityReducedGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    regularityReducedGraph G ε ℓ₀ δ =
      reducedGraph (regularityPureGraph G ε ℓ₀ δ) (regularityClusters G ε ℓ₀ δ) ε δ := rfl

/-- Decidable adjacency instance for `regularityReducedGraph`. -/
noncomputable instance instDecidableRelRegularityReducedGraphAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (ℓ₀ : ℕ) (δ : ℝ) :
    DecidableRel (regularityReducedGraph G ε ℓ₀ δ).Adj :=
  Classical.decRel _

/-- Full specification of `regularityPureGraph` and `regularityReducedGraph`: `G'' ≤ G`, `G''` has
no edges incident to `V₀`, no edges inside any cluster `P i`, and for distinct clusters `P i, P j`,
either `G''` has no edges between `P i` and `P j` or `(P i, P j)` is `(ε, δ)`-regular in `G''`
(i.e. `i` and `j` are adjacent in `regularityReducedGraph`). -/
theorem regularityReducedGraph_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    let ℓ := regularityClusterCount G ε ℓ₀ δ
    let V₀ := regularityExceptionalSet G ε ℓ₀ δ
    let P := regularityClusters G ε ℓ₀ δ
    let M := regularityClusterSize G ε ℓ₀ δ
    let G'' := regularityPureGraph G ε ℓ₀ δ
    let R := regularityReducedGraph G ε ℓ₀ δ
    (ℓ₀ ≤ ℓ ∧ ℓ ≤ regularityBound ε ℓ₀) ∧
      G'' ≤ G ∧
      (∀ v ∈ V₀, ∀ w : V, ¬ G''.Adj v w) ∧
      (∀ i : Fin ℓ, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G''.Adj u v) ∧
      (∀ i j : Fin ℓ, i ≠ j →
        (R.Adj i j ↔ IsEpsDeltaRegular G'' ε δ (P i) (P j)) ∧
        (¬ R.Adj i j → ∀ u ∈ P i, ∀ v ∈ P j, ¬ G''.Adj u v)) ∧
      ((V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧ 0 < M ∧ ∀ i : Fin ℓ, (P i).card = M) := by
  have hspec := regularityCleanedGraph_spec G hε hℓ₀ hn hδ
  obtain ⟨hℓ_bd, hG'_le, ⟨hV₀_disj, _, _⟩, hcards, _, hG'_indep, hG'_pairs⟩ := hspec
  let P := regularityClusters G ε ℓ₀ δ
  let G' := regularityCleanedGraph G ε ℓ₀ δ
  let G'' := regularityPureGraph G ε ℓ₀ δ
  have hP_not_V₀ : ∀ {i : Fin (regularityClusterCount G ε ℓ₀ δ)} {u : V},
      u ∈ P i → u ∉ regularityExceptionalSet G ε ℓ₀ δ := fun {i u} hu hu0 ↦
    Finset.disjoint_right.mp hV₀_disj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩) hu0
  have hinter_eq : ∀ {i j : Fin (regularityClusterCount G ε ℓ₀ δ)} {X Y : Finset V},
      X ⊆ P i → Y ⊆ P j → G''.interedges X Y = G'.interedges X Y := by
    intro i j X Y hX hY
    ext ⟨u, v⟩
    simp only [SimpleGraph.mk_mem_interedges_iff]
    exact and_congr_right fun huX ↦ and_congr_right fun hvY ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hP_not_V₀ (hX huX), hP_not_V₀ (hY hvY)⟩⟩
  have hreg_iff : ∀ {i j : Fin (regularityClusterCount G ε ℓ₀ δ)},
      IsEpsDeltaRegular G'' ε δ (P i) (P j) ↔ IsEpsDeltaRegular G' ε δ (P i) (P j) := by
    intro i j
    have hdens : ∀ {X Y : Finset V}, X ⊆ P i → Y ⊆ P j →
        pairDensity G'' X Y = pairDensity G' X Y := fun hX hY ↦ by
      rw [pairDensity_def, pairDensity_def, hinter_eq hX hY]
    simp only [isEpsDeltaRegular_def, isEpsRegular_def]
    refine and_congr (and_congr_right fun _ ↦ ?_) ?_
    · refine forall₂_congr fun X hX ↦ forall₂_congr fun Y hY ↦ ?_
      rw [hdens hX hY, hdens Subset.rfl Subset.rfl]
    · rw [hdens Subset.rfl Subset.rfl]
  refine ⟨hℓ_bd, (regularityPureGraph_le_cleanedGraph G ε ℓ₀ δ).trans hG'_le,
    fun v hv0 _ hadj ↦ hadj.2.1 hv0,
    fun i u hu v hv hadj ↦ hG'_indep i u hu v hv hadj.1,
    fun i j hij ↦ ⟨and_iff_right hij, ?_⟩,
    hcards⟩
  intro hnotR u hu v hv hadj
  rcases hG'_pairs i j hij with hemp | hreg'
  · exact hemp u hu v hv hadj.1
  · exact hnotR ⟨hij, hreg_iff.mpr hreg'⟩

/-- Strict pure-graph edge-loss bound: when `0 < ε`, `0 < ℓ₀`, `regularityBound ε ℓ₀ ≤ n`, and
`δ ∈ [0, 1]`, the pure graph `G''` retains strictly more than `|E(G)| - (δ + 3 * ε) * n ^ 2 / 2`
edges. -/
private lemma card_edgeFinset_regularityPureGraph_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (G.edgeFinset.card : ℝ) - (δ + 3 * ε) * (Fintype.card V : ℝ) ^ 2 / 2 <
      ((regularityPureGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) := by
  have hspec := regularityCleanedGraph_spec G hε hℓ₀ hn hδ
  obtain ⟨_, _, _, ⟨hV₀_le, _, _⟩, hG'_deg, _, _⟩ := hspec
  let V₀ := regularityExceptionalSet G ε ℓ₀ δ
  let G' := regularityCleanedGraph G ε ℓ₀ δ
  let G'' := regularityPureGraph G ε ℓ₀ δ
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := (regularityBound_pos ε ℓ₀).trans_le hn
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hdeg_G''_zero : ∀ v ∈ V₀, G''.degree v = 0 := by
    intro v hv0
    rw [← G''.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact hw.2.1 hv0
  have hdeg_G''_ge : ∀ v ∉ V₀, (G.degree v : ℝ) - (δ + 2 * ε) * (n : ℝ) ≤ (G''.degree v : ℝ) := by
    intro v hv0
    have hsub : G'.neighborFinset v \ V₀ ⊆ G''.neighborFinset v := by
      intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      exact (G''.mem_neighborFinset v w).mpr ⟨hw.1, hv0, hw.2⟩
    have hcard : G'.degree v ≤ G''.degree v + V₀.card := by
      rw [← G'.card_neighborFinset_eq_degree, ← G''.card_neighborFinset_eq_degree]
      calc (G'.neighborFinset v).card
          ≤ (G'.neighborFinset v \ V₀ ∪ V₀).card :=
            Finset.card_le_card fun w hw ↦ by
              by_cases hw0 : w ∈ V₀
              · exact Finset.mem_union_right _ hw0
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hw0⟩)
        _ ≤ (G'.neighborFinset v \ V₀).card + V₀.card := Finset.card_union_le _ _
        _ ≤ (G''.neighborFinset v).card + V₀.card :=
          Nat.add_le_add_right (Finset.card_le_card hsub) _
    have hreal : (G'.degree v : ℝ) ≤ (G''.degree v : ℝ) + (V₀.card : ℝ) := by
      exact_mod_cast hcard
    linarith [hG'_deg v]
  have hsum_G'' : 2 * (G''.edgeFinset.card : ℝ) = ∑ v ∈ Finset.univ \ V₀, (G''.degree v : ℝ) := by
    have h2 : 2 * (G''.edgeFinset.card : ℝ) = ∑ v : V, (G''.degree v : ℝ) := by
      exact_mod_cast G''.sum_degrees_eq_twice_card_edges.symm
    have hsplit : ∑ v : V, (G''.degree v : ℝ) =
        ∑ v ∈ Finset.univ \ V₀, (G''.degree v : ℝ) + ∑ v ∈ V₀, (G''.degree v : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ V₀)]
    have h0 : ∑ v ∈ V₀, (G''.degree v : ℝ) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [hdeg_G''_zero v hv]
    linarith
  have hsum_G : 2 * (G.edgeFinset.card : ℝ) =
      ∑ v ∈ Finset.univ \ V₀, (G.degree v : ℝ) + ∑ v ∈ V₀, (G.degree v : ℝ) := by
    have h2 : 2 * (G.edgeFinset.card : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
    rw [h2, ← Finset.sum_sdiff (Finset.subset_univ V₀)]
  have hsum_ge : ∑ v ∈ Finset.univ \ V₀, ((G.degree v : ℝ) - (δ + 2 * ε) * (n : ℝ)) ≤
      ∑ v ∈ Finset.univ \ V₀, (G''.degree v : ℝ) :=
    Finset.sum_le_sum fun v hv ↦ hdeg_G''_ge v (Finset.mem_sdiff.mp hv).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hsdiff_le : ((Finset.univ \ V₀).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.subset_univ _))
  have hloss1 : ((Finset.univ \ V₀).card : ℝ) * ((δ + 2 * ε) * (n : ℝ)) ≤
      (δ + 2 * ε) * (n : ℝ) ^ 2 := by
    have hnn : 0 ≤ (δ + 2 * ε) * (n : ℝ) :=
      mul_nonneg (by linarith [hδ.1]) (Nat.cast_nonneg n)
    calc ((Finset.univ \ V₀).card : ℝ) * ((δ + 2 * ε) * (n : ℝ))
        ≤ (n : ℝ) * ((δ + 2 * ε) * (n : ℝ)) := mul_le_mul_of_nonneg_right hsdiff_le hnn
      _ = (δ + 2 * ε) * (n : ℝ) ^ 2 := by ring
  have hV₀_deg_lt : ∑ v ∈ V₀, (G.degree v : ℝ) < ε * (n : ℝ) ^ 2 := by
    rcases V₀.eq_empty_or_nonempty with hV₀_emp | hV₀_ne
    · rw [hV₀_emp, Finset.sum_empty]
      positivity
    · have hlt : ∑ v ∈ V₀, (G.degree v : ℝ) < ∑ _v ∈ V₀, (n : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hV₀_ne fun v _ ↦ by
          exact_mod_cast G.degree_lt_card_verts v
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hmul : (V₀.card : ℝ) * (n : ℝ) ≤ (ε * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hV₀_le hn_real_pos.le
      linarith [show (ε * (n : ℝ)) * (n : ℝ) = ε * (n : ℝ) ^ 2 by ring]
  linarith

/-- **Pure-graph edge count lower bound.** The pure graph `G''` obtained from the degree-version
regularity lemma has at least `|E(G)| - (δ + 3 * ε) * n ^ 2 / 2` edges. -/
theorem card_edgeFinset_regularityPureGraph_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (G.edgeFinset.card : ℝ) - (δ + 3 * ε) * (Fintype.card V : ℝ) ^ 2 / 2 ≤
      ((regularityPureGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) :=
  (card_edgeFinset_regularityPureGraph_gt G hε hℓ₀ hn hδ).le

private lemma card_filter_univ_adj_eq_two_mul_card_edgeFinset {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (((Finset.univ : Finset W) ×ˢ (Finset.univ : Finset W)).filter
      fun uv ↦ H.Adj uv.1 uv.2).card = 2 * H.edgeFinset.card := by
  rw [← SimpleGraph.interedges_def, ← SimpleGraph.cutEdgeCount_def,
    H.cutEdgeCount_eq_sum_degreeIn_left]
  simp only [H.degreeIn_univ]
  exact H.sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_pure_le_mul_reduced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (regularityPureGraph G ε ℓ₀ δ).edgeFinset.card ≤
      regularityClusterSize G ε ℓ₀ δ ^ 2 *
        (regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card ∧
    regularityClusterCount G ε ℓ₀ δ * regularityClusterSize G ε ℓ₀ δ ≤ Fintype.card V := by
  obtain ⟨_, _, _, hP_indep, hR_pairs, ⟨_, _, hP_card⟩⟩ :=
    regularityReducedGraph_spec G hε hℓ₀ hn hδ
  obtain ⟨_, _, ⟨_, hP_disj, hV₀_union⟩, _, _, _, _⟩ :=
    regularityCleanedGraph_spec G hε hℓ₀ hn hδ
  have hℓM_le :
      regularityClusterCount G ε ℓ₀ δ * regularityClusterSize G ε ℓ₀ δ ≤ Fintype.card V := by
    rw [← card_biUnion_regularityClusters G hε hℓ₀ hn hδ, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  refine ⟨?_, hℓM_le⟩
  let ℓ := regularityClusterCount G ε ℓ₀ δ
  let V₀ := regularityExceptionalSet G ε ℓ₀ δ
  let P := regularityClusters G ε ℓ₀ δ
  let M := regularityClusterSize G ε ℓ₀ δ
  let G'' := regularityPureGraph G ε ℓ₀ δ
  let R := regularityReducedGraph G ε ℓ₀ δ
  have h2_G'' : 2 * G''.edgeFinset.card =
      ∑ p ∈ (Finset.univ : Finset (Fin ℓ)).offDiag.filter (fun p ↦ R.Adj p.1 p.2),
        (G''.interedges (P p.1) (P p.2)).card := by
    rw [← card_filter_univ_adj_eq_two_mul_card_edgeFinset G'']
    let target := ((Finset.univ : Finset (Fin ℓ)).offDiag.filter fun p ↦ R.Adj p.1 p.2).biUnion
      fun p ↦ G''.interedges (P p.1) (P p.2)
    have heq_set : (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        fun uv ↦ G''.Adj uv.1 uv.2) = target := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, target,
        Finset.mem_biUnion, Finset.mem_offDiag, SimpleGraph.mk_mem_interedges_iff]
      constructor
      · intro hadj
        have hu_not_V₀ : u ∉ V₀ := hadj.2.1
        have hv_not_V₀ : v ∉ V₀ := hadj.2.2
        have huP : u ∈ Finset.univ.biUnion P :=
          (Finset.mem_union.mp (hV₀_union.symm ▸ Finset.mem_univ u)).resolve_left hu_not_V₀
        have hvP : v ∈ Finset.univ.biUnion P :=
          (Finset.mem_union.mp (hV₀_union.symm ▸ Finset.mem_univ v)).resolve_left hv_not_V₀
        obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.mp huP
        obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.mp hvP
        have hij : i ≠ j := fun h ↦ by subst h; exact hP_indep i u hui v hvj hadj
        have hRadj : R.Adj i j := by
          by_contra hnotR
          exact (hR_pairs i j hij).2 hnotR u hui v hvj hadj
        exact ⟨(i, j), ⟨hij, hRadj⟩, hui, hvj, hadj⟩
      · rintro ⟨⟨_, _⟩, -, _, _, hadj⟩
        exact hadj
    have hpdisj_inter : (((Finset.univ : Finset (Fin ℓ)).offDiag.filter fun p ↦ R.Adj p.1 p.2) :
        Set (Fin ℓ × Fin ℓ)).PairwiseDisjoint (fun p ↦ G''.interedges (P p.1) (P p.2)) := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ ?_
      rw [SimpleGraph.mk_mem_interedges_iff] at h1 h2
      have hi : i₁ = i₂ := by
        by_contra h; exact Finset.disjoint_left.mp (hP_disj i₁ i₂ h) h1.1 h2.1
      have hj : j₁ = j₂ := by
        by_contra h; exact Finset.disjoint_left.mp (hP_disj j₁ j₂ h) h1.2.1 h2.2.1
      exact hne (Prod.ext hi hj)
    rw [heq_set, Finset.card_biUnion hpdisj_inter]
  have h2_R : 2 * R.edgeFinset.card =
      ((Finset.univ : Finset (Fin ℓ)).offDiag.filter fun p ↦ R.Adj p.1 p.2).card := by
    rw [← card_filter_univ_adj_eq_two_mul_card_edgeFinset R]
    congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ⟨fun h ↦ ⟨R.ne_of_adj h, h⟩, fun h ↦ h.2⟩
  have hsum_le : ∑ p ∈ (Finset.univ : Finset (Fin ℓ)).offDiag.filter (fun p ↦ R.Adj p.1 p.2),
      (G''.interedges (P p.1) (P p.2)).card ≤
      ((Finset.univ : Finset (Fin ℓ)).offDiag.filter fun p ↦ R.Adj p.1 p.2).card * M ^ 2 := by
    calc ∑ p ∈ (Finset.univ : Finset (Fin ℓ)).offDiag.filter (fun p ↦ R.Adj p.1 p.2),
          (G''.interedges (P p.1) (P p.2)).card
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin ℓ)).offDiag.filter (fun p ↦ R.Adj p.1 p.2),
            M ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h := G''.card_interedges_le_mul (P p.1) (P p.2)
          rw [hP_card p.1, hP_card p.2, ← sq] at h
          exact h
      _ = ((Finset.univ : Finset (Fin ℓ)).offDiag.filter fun p ↦ R.Adj p.1 p.2).card * M ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
  have hmul : 2 * G''.edgeFinset.card ≤ (2 * R.edgeFinset.card) * M ^ 2 := by
    rw [h2_G'', h2_R]; exact hsum_le
  have hcomm : (2 * R.edgeFinset.card) * M ^ 2 = 2 * (M ^ 2 * R.edgeFinset.card) := by ring
  rw [hcomm] at hmul
  exact Nat.le_of_mul_le_mul_left hmul zero_lt_two

/-- **Reduced-graph edge count lower bound.** The reduced graph `R` obtained from the
degree-version regularity lemma has at least `(ℓ ^ 2 / n ^ 2) * |E(G)| - (δ + 3 * ε) * ℓ ^ 2 / 2`
edges. -/
theorem card_edgeFinset_regularityReducedGraph_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ((regularityClusterCount G ε ℓ₀ δ : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) *
        (G.edgeFinset.card : ℝ) -
      (δ + 3 * ε) * (regularityClusterCount G ε ℓ₀ δ : ℝ) ^ 2 / 2 ≤
      ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) := by
  have hpure := card_edgeFinset_regularityPureGraph_ge G hε hℓ₀ hn hδ
  obtain ⟨hER_nat, hℓM_nat⟩ := card_edgeFinset_pure_le_mul_reduced G hε hℓ₀ hn hδ
  let ℓ := regularityClusterCount G ε ℓ₀ δ
  let M := regularityClusterSize G ε ℓ₀ δ
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((regularityBound_pos ε ℓ₀).trans_le hn)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hER : ((regularityPureGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) ≤
      (M : ℝ) ^ 2 * ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) := by
    exact_mod_cast hER_nat
  have hℓM : (ℓ : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓM_nat
  have hℓ2M2 : (ℓ : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : ((ℓ : ℝ) * (M : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hℓM 2
    linarith [show ((ℓ : ℝ) * (M : ℝ)) ^ 2 = (ℓ : ℝ) ^ 2 * (M : ℝ) ^ 2 by ring]
  have hmul : ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
      ((G.edgeFinset.card : ℝ) - (δ + 3 * ε) * (n : ℝ) ^ 2 / 2) ≤
      ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        ((M : ℝ) ^ 2 * ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpure.trans hER) (by positivity)
  have hlhs : ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
      ((G.edgeFinset.card : ℝ) - (δ + 3 * ε) * (n : ℝ) ^ 2 / 2) =
      ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * (G.edgeFinset.card : ℝ) -
        (δ + 3 * ε) * (ℓ : ℝ) ^ 2 / 2 := by
    rw [mul_sub]
    congr 1
    calc ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((δ + 3 * ε) * (n : ℝ) ^ 2 / 2)
        = (δ + 3 * ε) * (ℓ : ℝ) ^ 2 / 2 * ((n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
      _ = (δ + 3 * ε) * (ℓ : ℝ) ^ 2 / 2 := by rw [div_self hn2_pos.ne', mul_one]
  have hrhs : ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
      ((M : ℝ) ^ 2 * ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ)) ≤
      ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) := by
    have hfrac : ((ℓ : ℝ) ^ 2 * (M : ℝ) ^ 2) / (n : ℝ) ^ 2 ≤ 1 :=
      (div_le_one hn2_pos).mpr hℓ2M2
    calc ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ((M : ℝ) ^ 2 * ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ))
        = (((ℓ : ℝ) ^ 2 * (M : ℝ) ^ 2) / (n : ℝ) ^ 2) *
            ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) := by ring
      _ ≤ 1 * ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
      _ = ((regularityReducedGraph G ε ℓ₀ δ).edgeFinset.card : ℝ) := one_mul _
  linarith

/-- **Erdős–Simonovits triangle-free stability.** For every `0 < β` there exist `0 < η` and
`1 ≤ n₀` such that every triangle-free graph `G` on `n ≥ n₀` vertices with at least
`(1 / 4 - η) * n ^ 2` edges is `β`-close to being bipartite. -/
theorem triangleFree_isBetaCloseBipartite {β : ℝ} (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → G.CliqueFree 3 →
        (1 / 4 - η) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
        IsBetaCloseBipartite G β := by
  refine ⟨β / 2, by positivity, 1, le_rfl, fun {V} _ _ G _ hn hcf hedges ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hedges' : (Fintype.card V : ℝ) ^ 2 / 4 - (β / 2) * (Fintype.card V : ℝ) ^ 2 ≤
      (G.edgeFinset.card : ℝ) := by linarith
  have hdist := (SimpleGraph.bipartiteDist_le_of_cliqueFree_three hcf (by positivity) hedges').2
  rw [isBetaCloseBipartite_def]
  have hlt : (β / 2) * (Fintype.card V : ℝ) ^ 2 < β * (Fintype.card V : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (half_lt_self hβ) hn2_pos
  exact hdist.trans_lt hlt

/-- **Lifting closeness to bipartite from the reduced graph.** If `(δ + 3 * ε) / 2 ≤ β` and the
reduced graph `R` is `(β - (δ + 3 * ε) / 2)`-close to being bipartite, then `G` is `β`-close to
being bipartite. -/
theorem isBetaCloseBipartite_of_regularityReducedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ β : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hβ : (δ + 3 * ε) / 2 ≤ β)
    (hR : IsBetaCloseBipartite (regularityReducedGraph G ε ℓ₀ δ) (β - (δ + 3 * ε) / 2)) :
    IsBetaCloseBipartite G β := by
  have hpure_gt := card_edgeFinset_regularityPureGraph_gt G hε hℓ₀ hn hδ
  obtain ⟨_, hG''_le, _, hP_indep, hR_pairs, ⟨_, _, hP_card⟩⟩ :=
    regularityReducedGraph_spec G hε hℓ₀ hn hδ
  obtain ⟨_, _, ⟨hV₀_disj, hP_disj, hV₀_union⟩, _, _, _, _⟩ :=
    regularityCleanedGraph_spec G hε hℓ₀ hn hδ
  obtain ⟨_, hℓM_nat⟩ := card_edgeFinset_pure_le_mul_reduced G hε hℓ₀ hn hδ
  obtain ⟨A_R, B_R, hAB_R, hR_internal⟩ := exists_bipartition_of_isBetaCloseBipartite hR
  rw [Fintype.card_fin] at hR_internal
  let V₀ := regularityExceptionalSet G ε ℓ₀ δ
  let P := regularityClusters G ε ℓ₀ δ
  let A : Finset V := V₀ ∪ A_R.biUnion P
  let B : Finset V := B_R.biUnion P
  have hAB_disj : Disjoint A B := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine hV₀_disj.mono_right fun x hx ↦ ?_
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩
    · rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hP_disj i j fun hij ↦ Finset.disjoint_left.mp hAB_R.1 hi (hij ▸ hj)
  have hAB_bip : SimpleGraph.IsBipartition A B := by
    refine ⟨hAB_disj, ?_⟩
    have hunion : A_R.biUnion P ∪ B_R.biUnion P = (A_R ∪ B_R).biUnion P := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hv⟩ ↦ ⟨i, Or.inl hi, hv⟩)
          (fun ⟨i, hi, hv⟩ ↦ ⟨i, Or.inr hi, hv⟩),
        fun ⟨i, hi, hv⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hv⟩) (fun h ↦ Or.inr ⟨i, h, hv⟩)⟩
    calc A ∪ B = V₀ ∪ (A_R.biUnion P ∪ B_R.biUnion P) := by rw [Finset.union_assoc]
      _ = V₀ ∪ (A_R ∪ B_R).biUnion P := by rw [hunion]
      _ = V₀ ∪ Finset.univ.biUnion P := by rw [hAB_R.2]
      _ = Finset.univ := hV₀_union
  let ℓ := regularityClusterCount G ε ℓ₀ δ
  let M := regularityClusterSize G ε ℓ₀ δ
  let G'' := regularityPureGraph G ε ℓ₀ δ
  let R := regularityReducedGraph G ε ℓ₀ δ
  have h_induce_le : ∀ (S_R : Finset (Fin ℓ)) (X : Finset V),
      (∀ v ∈ X, v ∈ V₀ ∨ v ∈ S_R.biUnion P) →
      (G''.induce (X : Set V)).edgeFinset.card ≤
        M ^ 2 * (R.induce (S_R : Set (Fin ℓ))).edgeFinset.card := by
    intro S_R X hX
    have h2_X : 2 * (G''.induce (X : Set V)).edgeFinset.card =
        ∑ v ∈ X, G''.degreeIn X v :=
      (G''.sum_degreeIn_eq_two_mul_card_edgeFinset_induce X).symm
    have h2_SR : 2 * (R.induce (S_R : Set (Fin ℓ))).edgeFinset.card =
        ∑ i ∈ S_R, R.degreeIn S_R i :=
      (R.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S_R).symm
    have hX_pairs : ((X ×ˢ X).filter fun uv ↦ G''.Adj uv.1 uv.2) ⊆
        ((S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2).biUnion
          fun ij ↦ G''.interedges (P ij.1) (P ij.2) := by
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_filter, Finset.mem_product] at huv
      obtain ⟨⟨huX, hvX⟩, hadj⟩ := huv
      have huP : u ∈ S_R.biUnion P := (hX u huX).resolve_left hadj.2.1
      have hvP : v ∈ S_R.biUnion P := (hX v hvX).resolve_left hadj.2.2
      obtain ⟨i, hiS, hui⟩ := Finset.mem_biUnion.mp huP
      obtain ⟨j, hjS, hvj⟩ := Finset.mem_biUnion.mp hvP
      have hij : i ≠ j := fun h ↦ by subst h; exact hP_indep i u hui v hvj hadj
      have hRadj : R.Adj i j := by
        by_contra hnotR
        exact (hR_pairs i j hij).2 hnotR u hui v hvj hadj
      refine Finset.mem_biUnion.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiS, hjS⟩, hRadj⟩, ?_⟩
      rw [SimpleGraph.mk_mem_interedges_iff]
      exact ⟨hui, hvj, hadj⟩
    have hcard_X : ((X ×ˢ X).filter fun uv ↦ G''.Adj uv.1 uv.2).card =
        ∑ v ∈ X, G''.degreeIn X v := by
      rw [← SimpleGraph.interedges_def, ← SimpleGraph.cutEdgeCount_def,
        G''.cutEdgeCount_eq_sum_degreeIn_left]
    have hcard_SR : ((S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2).card =
        ∑ i ∈ S_R, R.degreeIn S_R i := by
      rw [← SimpleGraph.interedges_def, ← SimpleGraph.cutEdgeCount_def,
        R.cutEdgeCount_eq_sum_degreeIn_left]
    have hbi_le : (((S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2).biUnion
        fun ij ↦ G''.interedges (P ij.1) (P ij.2)).card ≤
        ((S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2).card * M ^ 2 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ ij ∈ (S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2,
            (G''.interedges (P ij.1) (P ij.2)).card
          ≤ ∑ _ij ∈ (S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2, M ^ 2 := by
            refine Finset.sum_le_sum fun ij _ ↦ ?_
            have h := G''.card_interedges_le_mul (P ij.1) (P ij.2)
            rw [hP_card ij.1, hP_card ij.2, ← sq] at h
            exact h
        _ = ((S_R ×ˢ S_R).filter fun ij ↦ R.Adj ij.1 ij.2).card * M ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul]
    have hmul : 2 * (G''.induce (X : Set V)).edgeFinset.card ≤
        (2 * (R.induce (S_R : Set (Fin ℓ))).edgeFinset.card) * M ^ 2 := by
      rw [h2_X, ← hcard_X, h2_SR, ← hcard_SR]
      exact (Finset.card_le_card hX_pairs).trans hbi_le
    have hcomm : (2 * (R.induce (S_R : Set (Fin ℓ))).edgeFinset.card) * M ^ 2 =
        2 * (M ^ 2 * (R.induce (S_R : Set (Fin ℓ))).edgeFinset.card) := by ring
    rw [hcomm] at hmul
    exact Nat.le_of_mul_le_mul_left hmul zero_lt_two
  have hA_le := h_induce_le A_R A fun v hv ↦ Finset.mem_union.mp hv
  have hB_le := h_induce_le B_R B fun v hv ↦ Or.inr hv
  have hG''_dist : G''.bipartiteDist ≤
      M ^ 2 * ((R.induce (A_R : Set (Fin ℓ))).edgeFinset.card +
        (R.induce (B_R : Set (Fin ℓ))).edgeFinset.card) := by
    calc G''.bipartiteDist
        ≤ (G''.induce (A : Set V)).edgeFinset.card +
            (G''.induce (B : Set V)).edgeFinset.card :=
          G''.bipartiteDist_le_card_edgeFinset_induce_add hAB_bip
      _ ≤ M ^ 2 * (R.induce (A_R : Set (Fin ℓ))).edgeFinset.card +
            M ^ 2 * (R.induce (B_R : Set (Fin ℓ))).edgeFinset.card :=
          Nat.add_le_add hA_le hB_le
      _ = M ^ 2 * ((R.induce (A_R : Set (Fin ℓ))).edgeFinset.card +
            (R.induce (B_R : Set (Fin ℓ))).edgeFinset.card) :=
          (Nat.mul_add _ _ _).symm
  have hG''_dist_real : (G''.bipartiteDist : ℝ) ≤
      (β - (δ + 3 * ε) / 2) * (Fintype.card V : ℝ) ^ 2 := by
    have h1 : (G''.bipartiteDist : ℝ) ≤
        (M : ℝ) ^ 2 * (((R.induce (A_R : Set (Fin ℓ))).edgeFinset.card : ℝ) +
          ((R.induce (B_R : Set (Fin ℓ))).edgeFinset.card : ℝ)) := by
      exact_mod_cast hG''_dist
    have h2 : (M : ℝ) ^ 2 * (((R.induce (A_R : Set (Fin ℓ))).edgeFinset.card : ℝ) +
          ((R.induce (B_R : Set (Fin ℓ))).edgeFinset.card : ℝ)) ≤
        (M : ℝ) ^ 2 * ((β - (δ + 3 * ε) / 2) * (ℓ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hR_internal.le (sq_nonneg _)
    have hℓM : (ℓ : ℝ) * (M : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hℓM_nat
    have hMℓ_sq : (M : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hℓM 2
      linarith [show ((ℓ : ℝ) * (M : ℝ)) ^ 2 = (M : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 by ring]
    have hβ_sub_nn : 0 ≤ β - (δ + 3 * ε) / 2 := by linarith
    have h3 : (M : ℝ) ^ 2 * ((β - (δ + 3 * ε) / 2) * (ℓ : ℝ) ^ 2) ≤
        (β - (δ + 3 * ε) / 2) * (Fintype.card V : ℝ) ^ 2 := by
      calc (M : ℝ) ^ 2 * ((β - (δ + 3 * ε) / 2) * (ℓ : ℝ) ^ 2)
          = (β - (δ + 3 * ε) / 2) * ((M : ℝ) ^ 2 * (ℓ : ℝ) ^ 2) := by ring
        _ ≤ (β - (δ + 3 * ε) / 2) * (Fintype.card V : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hMℓ_sq hβ_sub_nn
    exact h1.trans (h2.trans h3)
  let H_rem : SimpleGraph V :=
    { Adj u v := G.Adj u v ∧ ¬ G''.Adj u v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let _ : DecidableRel H_rem.Adj :=
    inferInstanceAs (DecidableRel fun u v ↦ G.Adj u v ∧ ¬ G''.Adj u v)
  have hG_le_sup : G ≤ G'' ⊔ H_rem := by
    intro u v hadj
    by_cases h : G''.Adj u v
    · exact Or.inl h
    · exact Or.inr ⟨hadj, h⟩
  have hdist_sub : G.bipartiteDist ≤ G''.bipartiteDist + H_rem.edgeFinset.card :=
    SimpleGraph.bipartiteDist_le_add_of_le_sup hG_le_sup
  have hrem_card : H_rem.edgeFinset.card = G.edgeFinset.card - G''.edgeFinset.card := by
    have hsdiff : H_rem.edgeFinset = G.edgeFinset \ G''.edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeSet]
      rfl
    rw [hsdiff, Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hG''_le)]
  have hG''_le_G_card : G''.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hG''_le)
  have hrem_real : (H_rem.edgeFinset.card : ℝ) <
      ((δ + 3 * ε) / 2) * (Fintype.card V : ℝ) ^ 2 := by
    rw [hrem_card, Nat.cast_sub hG''_le_G_card]
    linarith
  have hdist_real : (G.bipartiteDist : ℝ) ≤
      (G''.bipartiteDist : ℝ) + (H_rem.edgeFinset.card : ℝ) := by
    exact_mod_cast hdist_sub
  rw [isBetaCloseBipartite_def]
  linarith

/-- **Triangle in the reduced graph of a dense graph far from bipartite.** For every `0 < β` there
exist `0 < ε` (`ε ≤ 1 / 8` and `ε < 1 / 4`) and `1 ≤ ℓ₀` such that whenever `G` is an `n`-vertex
graph with `n ≥ regularityBound ε ℓ₀`, `|E(G)| ≥ n ^ 2 / 4`, and `IsBetaFarBipartite G β`, the
reduced graph `regularityReducedGraph G ε ℓ₀ (8 * ε)` is not triangle-free. -/
theorem not_cliqueFree_three_regularityReducedGraph {β : ℝ} (hβ : 0 < β) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        regularityBound ε ℓ₀ ≤ Fintype.card V →
        (Fintype.card V : ℝ) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) →
        IsBetaFarBipartite G β →
        ¬ (regularityReducedGraph G ε ℓ₀ (8 * ε)).CliqueFree 3 := by
  obtain ⟨η, hη, ℓ₀, hℓ₀, hstab⟩ := triangleFree_isBetaCloseBipartite (half_pos hβ)
  let ε : ℝ := min (1 / 8) (min (η / 6) (β / 22))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_le_8 : ε ≤ 1 / 8 := min_le_left _ _
  have hε_le_η : ε ≤ η / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_β : ε ≤ β / 22 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε_pos, hε_le_8, ℓ₀, hℓ₀, fun {V} _ _ G _ hn hedges hfar hcf ↦ ?_⟩
  have hδ_mem : 8 * ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hclean := regularityCleanedGraph_spec G hε_pos (by omega) hn hδ_mem
  have hℓ_ge : ℓ₀ ≤ regularityClusterCount G ε ℓ₀ (8 * ε) := hclean.1.1
  have hR_edges := card_edgeFinset_regularityReducedGraph_ge G hε_pos (by omega) hn hδ_mem
  let ℓ := regularityClusterCount G ε ℓ₀ (8 * ε)
  let R := regularityReducedGraph G ε ℓ₀ (8 * ε)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr ((regularityBound_pos ε ℓ₀).trans_le hn)
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hfrac_ge : (1 / 4 : ℝ) * (ℓ : ℝ) ^ 2 ≤
      ((ℓ : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeFinset.card : ℝ) := by
    have h1 : ((ℓ : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * ((Fintype.card V : ℝ) ^ 2 / 4) ≤
        ((ℓ : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * (G.edgeFinset.card : ℝ) :=
      mul_le_mul_of_nonneg_left hedges (by positivity)
    have h2 : ((ℓ : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * ((Fintype.card V : ℝ) ^ 2 / 4) =
        (1 / 4 : ℝ) * (ℓ : ℝ) ^ 2 := by
      calc ((ℓ : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) * ((Fintype.card V : ℝ) ^ 2 / 4)
          = (1 / 4 : ℝ) * (ℓ : ℝ) ^ 2 *
              ((Fintype.card V : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2) := by ring
        _ = (1 / 4 : ℝ) * (ℓ : ℝ) ^ 2 := by rw [div_self hn2_pos.ne', mul_one]
    linarith
  have hR_ge_η : (1 / 4 - η) * (Fintype.card (Fin ℓ) : ℝ) ^ 2 ≤ (R.edgeFinset.card : ℝ) := by
    rw [Fintype.card_fin]
    have h11 : (11 / 2 : ℝ) * ε ≤ η := by linarith
    have hmul : ((11 / 2 : ℝ) * ε) * (ℓ : ℝ) ^ 2 ≤ η * (ℓ : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
    linarith
  have hR_close_half : IsBetaCloseBipartite R (β / 2) :=
    hstab R (by simpa using hℓ_ge) hcf hR_ge_η
  have hβ_le : β / 2 ≤ β - (8 * ε + 3 * ε) / 2 := by linarith
  have hR_close : IsBetaCloseBipartite R (β - (8 * ε + 3 * ε) / 2) :=
    hR_close_half.mono hβ_le
  have hG_close : IsBetaCloseBipartite G β :=
    isBetaCloseBipartite_of_regularityReducedGraph G hε_pos (by omega) hn hδ_mem
      (by linarith) hR_close
  exact (not_isBetaCloseBipartite_iff.mpr hfar) hG_close

/-- **Existence of a large super-regular triple in dense graphs far from bipartite.** For every
`0 < β` there exist `0 < δ`, `0 < α`, and `1 ≤ n₀` such that every graph `G` on `n ≥ n₀` vertices
with `|E(G)| ≥ n ^ 2 / 4` that is `β`-far from being bipartite contains pairwise disjoint vertex
subsets `A₁, A₂, A₃` of common size `|A₁| = |A₂| = |A₃| ≥ α * n` and a spanning subgraph
`G'' ≤ G` in which `(A₁, A₂)`, `(A₁, A₃)`, and `(A₂, A₃)` are all `(δ, 2 * δ)`-super-regular. -/
theorem exists_superRegular_triple_of_isBetaFarBipartite {β : ℝ} (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (Fintype.card V : ℝ) ^ 2 / 4 ≤ (G.edgeFinset.card : ℝ) →
        IsBetaFarBipartite G β →
        ∃ (A₁ A₂ A₃ : Finset V) (G'' : SimpleGraph V),
          ∃ _ : DecidableRel G''.Adj,
            G'' ≤ G ∧
            Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
            A₁.card = A₂.card ∧ A₂.card = A₃.card ∧
            α * (Fintype.card V : ℝ) ≤ (A₁.card : ℝ) ∧
            IsEpsDeltaSuperRegular G'' δ (2 * δ) A₁ A₂ ∧
            IsEpsDeltaSuperRegular G'' δ (2 * δ) A₁ A₃ ∧
            IsEpsDeltaSuperRegular G'' δ (2 * δ) A₂ A₃ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le8, ℓ₀, hℓ₀, hnot_cf_raw⟩ :=
    not_cliqueFree_three_regularityReducedGraph hβ
  let L : ℕ := regularityBound ε₀ ℓ₀
  have hL_pos : 1 ≤ L := regularityBound_pos ε₀ ℓ₀
  have hε₀_lt4 : ε₀ < 1 / 4 := by linarith
  let δ : ℝ := 2 * ε₀
  let α : ℝ := (1 - 2 * ε₀) * (1 - ε₀) / (L : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hα_pos : 0 < α := by
    have h1 : 0 < 1 - 2 * ε₀ := by linarith
    have h2 : 0 < 1 - ε₀ := by linarith
    have h3 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    positivity
  refine ⟨δ, hδ_pos, α, hα_pos, L, hL_pos, fun {V} _ _ G _ hn hedges hfar ↦ ?_⟩
  have hnot_cf := hnot_cf_raw G hn hedges hfar
  have hδ'_mem : 8 * ε₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hspec := regularityReducedGraph_spec G hε₀_pos (by omega) hn hδ'_mem
  obtain ⟨⟨_, hℓ_le⟩, hG''_le, _, _, hR_pairs, ⟨hV₀_le, _, hP_card⟩⟩ := hspec
  have hclean := regularityCleanedGraph_spec G hε₀_pos (by omega) hn hδ'_mem
  obtain ⟨_, _, ⟨hV₀_disj, hP_disj, hV₀_union⟩, _, _, _, _⟩ := hclean
  let ℓ := regularityClusterCount G ε₀ ℓ₀ (8 * ε₀)
  let V₀ := regularityExceptionalSet G ε₀ ℓ₀ (8 * ε₀)
  let P := regularityClusters G ε₀ ℓ₀ (8 * ε₀)
  let M := regularityClusterSize G ε₀ ℓ₀ (8 * ε₀)
  let G'' := regularityPureGraph G ε₀ ℓ₀ (8 * ε₀)
  let R := regularityReducedGraph G ε₀ ℓ₀ (8 * ε₀)
  have hex_tri : ∃ t : Finset (Fin ℓ), R.IsNClique 3 t := by
    by_contra hno
    exact hnot_cf fun t ht ↦ hno ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex_tri
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨i₁, i₂, i₃, hadj12, hadj13, hadj23, _⟩ := ht
  have hij12 : i₁ ≠ i₂ := R.ne_of_adj hadj12
  have hij13 : i₁ ≠ i₃ := R.ne_of_adj hadj13
  have hij23 : i₂ ≠ i₃ := R.ne_of_adj hadj23
  have hreg12 : IsEpsDeltaRegular G'' ε₀ (8 * ε₀) (P i₁) (P i₂) :=
    ((hR_pairs i₁ i₂ hij12).1).mp hadj12
  have hreg13 : IsEpsDeltaRegular G'' ε₀ (8 * ε₀) (P i₁) (P i₃) :=
    ((hR_pairs i₁ i₃ hij13).1).mp hadj13
  have hreg23 : IsEpsDeltaRegular G'' ε₀ (8 * ε₀) (P i₂) (P i₃) :=
    ((hR_pairs i₂ i₃ hij23).1).mp hadj23
  obtain ⟨M', A₁, A₂, A₃, hd12, hd13, hd23, _, _, _, hM'_ge, hc1, hc2, hc3, hs12, hs13, hs23⟩ :=
    exists_superRegular_subtriple hε₀_pos hε₀_lt4 (by linarith : 4 * ε₀ < 8 * ε₀)
      (hP_disj i₁ i₂ hij12) (hP_disj i₁ i₃ hij13) (hP_disj i₂ i₃ hij23)
      (hP_card i₁) (hP_card i₂) (hP_card i₃) hreg12 hreg13 hreg23
  have h2δ_eq : 8 * ε₀ - 4 * ε₀ = 2 * δ := by change 8 * ε₀ - 4 * ε₀ = 2 * (2 * ε₀); ring
  rw [h2δ_eq] at hs12 hs13 hs23
  have hM_lower : (1 - ε₀) * (Fintype.card V : ℝ) / (L : ℝ) ≤ (M : ℝ) := by
    have hcard_u : (Finset.univ.biUnion P).card = ℓ * M :=
      card_biUnion_regularityClusters G hε₀_pos (by omega) hn hδ'_mem
    have hpart_sum : V₀.card + ℓ * M = Fintype.card V := by
      rw [← hcard_u, ← Finset.card_union_of_disjoint hV₀_disj, hV₀_union, Finset.card_univ]
    have hpart_real : (V₀.card : ℝ) + (ℓ : ℝ) * (M : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hpart_sum
    have hℓ_le_L : (ℓ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hℓ_le
    have hLM_ge : (1 - ε₀) * (Fintype.card V : ℝ) ≤ (L : ℝ) * (M : ℝ) := by
      have h1 : (1 - ε₀) * (Fintype.card V : ℝ) ≤ (ℓ : ℝ) * (M : ℝ) := by linarith
      have h2 : (ℓ : ℝ) * (M : ℝ) ≤ (L : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hℓ_le_L (Nat.cast_nonneg M)
      exact h1.trans h2
    have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    exact (div_le_iff₀ hL_real_pos).mpr (by linarith)
  have hA₁_ge : α * (Fintype.card V : ℝ) ≤ (A₁.card : ℝ) := by
    rw [hc1]
    have h12 : 0 ≤ 1 - 2 * ε₀ := by linarith
    calc α * (Fintype.card V : ℝ)
        = (1 - 2 * ε₀) * ((1 - ε₀) * (Fintype.card V : ℝ) / (L : ℝ)) := by
            change ((1 - 2 * ε₀) * (1 - ε₀) / (L : ℝ)) * _ = _; ring
      _ ≤ (1 - 2 * ε₀) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_lower h12
      _ ≤ (M' : ℝ) := hM'_ge
  exact ⟨A₁, A₂, A₃, G'', inferInstance, hG''_le, hd12, hd13, hd23,
    hc1.trans hc2.symm, hc2.trans hc3.symm, hA₁_ge, hs12, hs13, hs23⟩

end ReducedAndSuperTriple

end Papers.arxiv_2412_14364
