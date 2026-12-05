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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2412_14364.Preliminaries

/-!
# Small Dimension Minimum-Degree Rigidity

Formalization of Section 3 (`\label{sec:small}`) and `\label{thm:exact}` of Michael Krivelevich,
Alan Lew, and Peleg Michaeli, *Minimum degree conditions for graph rigidity* (`arXiv:2412.14364`),
under standard Lean axioms on canonical `SimpleGraph` carriers:

1. **Simplicial vertices and ordering subgraph**: `SimpleGraph.IsSimplicial`, `precedingNeighbors`,
   `precedingDegree`, `chosenPrecedingNeighbors`, `orderingSubgraph`, `orderingSubgraphFin`,
   subgraph inclusion, and exact edge-count decomposition.
2. **Henneberg independence bound for $G_\sigma$ (`\label{lem:Gsigma}`)**:
   `isRigidityIndep_orderingSubgraph`, `card_edgeFinset_orderingSubgraph_le`, and
   `card_edgeFinset_orderingSubgraphFin_le`.
3. **Probabilistic lower bound on $G_\sigma$ (`\label{lem:dpuz}`)**:
   `exists_perm_card_edgeFinset_orderingSubgraph_ge` and
   `exists_perm_card_edgeFinset_orderingSubgraphFin_ge`.
4. **Existence of simplicial vertices in $d$-closed graphs (`\label{lem:simpvx}`)**:
   `exists_isSimplicialVertex_of_isRigidityClosed`.
5. **Large-clique completeness in $d$-closed graphs (`\label{lem:largerigid}`)**:
   `eq_top_of_isRigidityClosed_exists_clique`.
6. **Exact small-dimension Dirac-type rigidity (`\label{thm:exact}`)**:
   `isRigidGraph_of_minDegree_ge_small_dim` and `minDegreeRigidityConjectureAt_of_small_dim`.

## Main declarations

* `Papers.«arxiv-2412.14364».precedingNeighbors`, `Papers.«arxiv-2412.14364».precedingDegree`,
  `Papers.«arxiv-2412.14364».chosenPrecedingNeighbors`,
  `Papers.«arxiv-2412.14364».orderingSubgraph`, `Papers.«arxiv-2412.14364».orderingSubgraphFin`.
* `Papers.«arxiv-2412.14364».isRigidityIndep_orderingSubgraph`,
  `Papers.«arxiv-2412.14364».card_edgeFinset_orderingSubgraph_le`,
  `Papers.«arxiv-2412.14364».exists_perm_card_edgeFinset_orderingSubgraph_ge`,
  `Papers.«arxiv-2412.14364».exists_isSimplicialVertex_of_isRigidityClosed`,
  `Papers.«arxiv-2412.14364».eq_top_of_isRigidityClosed_exists_clique`,
  `Papers.«arxiv-2412.14364».isRigidGraph_of_minDegree_ge_small_dim`,
  `Papers.«arxiv-2412.14364».minDegreeRigidityConjectureAt_of_small_dim`.

## Source correspondence

* Section 3 (`\label{sec:small}`, `dirac.tex`, lines 759--841): `SimpleGraph.IsSimplicial`,
  `precedingNeighbors`, `precedingDegree`, `chosenPrecedingNeighbors`, `orderingSubgraph`,
  `card_edgeFinset_orderingSubgraph_le` (`\label{lem:Gsigma}`),
  `exists_perm_card_edgeFinset_orderingSubgraph_ge` (`\label{lem:dpuz}`),
  `exists_isSimplicialVertex_of_isRigidityClosed` (`\label{lem:simpvx}`),
  `eq_top_of_isRigidityClosed_exists_clique` (`\label{lem:largerigid}`),
  `isRigidGraph_of_minDegree_ge_small_dim` (`\label{thm:exact}`).
* Section 1 (`dirac.tex`, lines 556--568) and Section 5 (`dirac.tex`, lines 1723--1724):
  `isRigidGraph_of_minDegree_ge_small_dim`, `minDegreeRigidityConjectureAt_of_small_dim`.

-/

@[expose] public section

open Finset

namespace Papers.arxiv_2412_14364

/-! ### 1. Simplicial vertices and the ordering subgraph $G_\sigma$ -/

section SimplicialAndOrderingSubgraph

private lemma isSimplicial_iff_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.IsSimplicial v ↔ G.IsClique (G.neighborFinset v : Set V) := by
  rw [SimpleGraph.isSimplicial_iff, G.coe_neighborFinset]

/-- Neighbors of $u$ in $G$ preceding $u$ in the vertex ordering $\sigma$. -/
def precedingNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (u : V) : Finset V :=
  (G.neighborFinset u).filter (fun v ↦ σ v < σ u)

theorem precedingNeighbors_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (u : V) :
    precedingNeighbors G σ u = (G.neighborFinset u).filter (fun v ↦ σ v < σ u) := rfl

@[simp, grind =]
theorem mem_precedingNeighbors_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : V ≃ Fin (Fintype.card V)} {u v : V} :
    v ∈ precedingNeighbors G σ u ↔ G.Adj u v ∧ σ v < σ u := by
  simp [precedingNeighbors, SimpleGraph.mem_neighborFinset]

/-- The number of neighbors of $u$ preceding $u$ in the ordering $\sigma$. -/
def precedingDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (u : V) : ℕ :=
  (precedingNeighbors G σ u).card

theorem precedingDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin (Fintype.card V)) (u : V) :
    precedingDegree G σ u = (precedingNeighbors G σ u).card := rfl

/-- Any non-clique finset of size at least $d + 1$ ($d \ge 1$) contains a $(d + 1)$-element
non-clique subset. -/
theorem exists_nonclique_subset_of_not_isClique {V : Type*}
    (G : SimpleGraph V) {N : Finset V} {d : ℕ} (hd : 1 ≤ d) (hN : d + 1 ≤ N.card)
    (hnot : ¬ G.IsClique (N : Set V)) :
    ∃ S : Finset V, S ⊆ N ∧ S.card = d + 1 ∧ ¬ G.IsClique (S : Set V) := by
  classical
  simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnot
  obtain ⟨x, hx, y, hy, hxy, hnotadj⟩ := hnot
  have hsub : ({x, y} : Finset V) ⊆ N := Finset.insert_subset_iff.mpr ⟨hx,
    Finset.singleton_subset_iff.mpr hy⟩
  have hcard : ({x, y} : Finset V).card ≤ d + 1 := by rw [Finset.card_pair hxy]; omega
  obtain ⟨S, hxyS, hSN, hScard⟩ := Finset.exists_subsuperset_card_eq hsub hcard hN
  refine ⟨S, hSN, hScard, fun hcl ↦ hnotadj (hcl ?_ ?_ hxy)⟩
  · exact Finset.mem_coe.mpr (hxyS (Finset.mem_insert_self x {y}))
  · exact Finset.mem_coe.mpr (hxyS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))

/-- Selected preceding neighbors of $v$ in the construction of the ordering subgraph $G_\sigma$:
all of `precedingNeighbors G σ v` if its size is at most $d$, its first $d$ vertices under
$\sigma$ if it is a clique of size at least $d + 1$, or (for $d \ge 1$) a $(d + 1)$-element
non-clique subset of `precedingNeighbors G σ v` otherwise (and $\emptyset$ when $d = 0$). -/
noncomputable def chosenPrecedingNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V))
    (v : V) : Finset V :=
  let N := precedingNeighbors G σ v
  if hle : N.card ≤ d then N
  else if hcl : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → G.Adj x y then
    N.filter (fun u ↦ (N.filter (fun w ↦ σ w < σ u)).card < d)
  else if hd : 1 ≤ d then
    (exists_nonclique_subset_of_not_isClique G hd (Nat.lt_of_not_le hle)
      (fun h ↦ hcl (fun _ hx _ hy hxy ↦ h hx hy hxy))).choose
  else ∅

theorem chosenPrecedingNeighbors_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) (v : V) :
    chosenPrecedingNeighbors G d σ v ⊆ precedingNeighbors G σ v := by
  dsimp only [chosenPrecedingNeighbors]
  split_ifs with hle hcl hd
  · exact Finset.Subset.rfl
  · exact Finset.filter_subset _ _
  · exact (exists_nonclique_subset_of_not_isClique G hd (Nat.lt_of_not_le hle)
      (fun h ↦ hcl (fun _ hx _ hy hxy ↦ h hx hy hxy))).choose_spec.1
  · exact Finset.empty_subset _

private lemma rank_injOn_and_image_eq {V : Type*} [Fintype V]
    (σ : V ≃ Fin (Fintype.card V)) (N : Finset V) :
    let rank : V → ℕ := fun u ↦ (N.filter (fun w ↦ σ w < σ u)).card
    Set.InjOn rank (N : Set V) ∧ N.image rank = Finset.range N.card := by
  classical
  intro rank
  have hrank_lt : ∀ u ∈ N, rank u < N.card := fun u hu ↦ by
    have hsub : N.filter (fun w ↦ σ w < σ u) ⊆ N.erase u := fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hwN, hlt⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ lt_irrefl (σ u) (h ▸ hlt), hwN⟩
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hu)
  have hrank_inj : Set.InjOn rank (N : Set V) := by
    intro u hu v hv heq; by_contra huv
    have hss : ∀ {a b : V}, a ∈ N → σ a < σ b →
        N.filter (fun w ↦ σ w < σ a) ⊂ N.filter (fun w ↦ σ w < σ b) := fun {a b} ha hlt ↦
      Finset.ssubset_iff_subset_ne.mpr
        ⟨fun w hw ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hlt⟩,
         fun heq' ↦ lt_irrefl (σ a) (Finset.mem_filter.mp
          ((Finset.ext_iff.mp heq' a).mpr (Finset.mem_filter.mpr ⟨ha, hlt⟩))).2⟩
    rcases lt_or_gt_of_ne (fun h ↦ huv (σ.injective h)) with hlt | hlt
    · exact (Finset.card_lt_card (hss hu hlt)).ne heq
    · exact (Finset.card_lt_card (hss hv hlt)).ne heq.symm
  refine ⟨hrank_inj, Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hrank_lt u hu)
  · rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj]

private lemma card_filter_rank_lt {V : Type*} [Fintype V]
    (σ : V ≃ Fin (Fintype.card V)) (N : Finset V) (d : ℕ) :
    (N.filter (fun u ↦ (N.filter (fun w ↦ σ w < σ u)).card < d)).card = min d N.card := by
  obtain ⟨hrank_inj, himg_eq⟩ := rank_injOn_and_image_eq σ N
  let rank : V → ℕ := fun u ↦ (N.filter (fun w ↦ σ w < σ u)).card
  have hfilter_img : (N.filter (fun u ↦ rank u < d)).image rank =
      (Finset.range N.card).filter (· < d) := by
    rw [← himg_eq]; ext k; simp only [Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hlt⟩
    · rintro ⟨⟨u, hu, rfl⟩, hlt⟩; exact ⟨u, ⟨hu, hlt⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (hrank_inj.mono (Finset.filter_subset _ N)), hfilter_img]
  have hrange : (Finset.range N.card).filter (· < d) = Finset.range (min d N.card) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]
  rw [hrange, Finset.card_range]

theorem card_chosenPrecedingNeighbors_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) (v : V)
    (hle : precedingDegree G σ v ≤ d) :
    (chosenPrecedingNeighbors G d σ v).card = precedingDegree G σ v := by
  dsimp only [chosenPrecedingNeighbors]
  split_ifs with h1
  · rfl
  all_goals exact absurd hle h1

theorem card_chosenPrecedingNeighbors_of_isClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) (v : V)
    (hgt : d + 1 ≤ precedingDegree G σ v) (hcl : G.IsClique (precedingNeighbors G σ v : Set V)) :
    (chosenPrecedingNeighbors G d σ v).card = d := by
  dsimp only [chosenPrecedingNeighbors]
  split_ifs with h1 h2
  · rw [← precedingDegree_def] at h1; omega
  · rw [card_filter_rank_lt, ← precedingDegree_def]; omega
  all_goals exact absurd (fun _ hx _ hy hxy ↦ hcl hx hy hxy) h2

theorem card_chosenPrecedingNeighbors_of_not_isClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (σ : V ≃ Fin (Fintype.card V)) (v : V) (hgt : d + 1 ≤ precedingDegree G σ v)
    (hnot : ¬ G.IsClique (precedingNeighbors G σ v : Set V)) :
    (chosenPrecedingNeighbors G d σ v).card = d + 1 ∧
      ¬ G.IsClique (chosenPrecedingNeighbors G d σ v : Set V) := by
  dsimp only [chosenPrecedingNeighbors]
  split_ifs with h1 h2
  · rw [← precedingDegree_def] at h1; omega
  · exact absurd (fun _ hx _ hy hxy ↦ h2 _ hx _ hy hxy) hnot
  · exact ⟨(exists_nonclique_subset_of_not_isClique G hd (Nat.lt_of_not_le h1)
      (fun h ↦ h2 (fun _ hx _ hy hxy ↦ h hx hy hxy))).choose_spec.2.1,
      (exists_nonclique_subset_of_not_isClique G hd (Nat.lt_of_not_le h1)
        (fun h ↦ h2 (fun _ hx _ hy hxy ↦ h hx hy hxy))).choose_spec.2.2⟩

theorem chosenPrecedingNeighbors_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V ≃ Fin (Fintype.card V)) (v : V) :
    chosenPrecedingNeighbors G 0 σ v = ∅ := by
  dsimp only [chosenPrecedingNeighbors]
  split_ifs with hle hcl hd
  · exact Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
  · simp
  · omega
  · rfl

/-- The ordering subgraph $G_\sigma$ of $G$ associated with vertex ordering $\sigma$ and
dimension $d$. -/
noncomputable def orderingSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) :
    SimpleGraph V where
  Adj u v := u ∈ chosenPrecedingNeighbors G d σ v ∨ v ∈ chosenPrecedingNeighbors G d σ u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hu | hu <;>
      exact lt_irrefl (σ u) (mem_precedingNeighbors_iff.mp
        (chosenPrecedingNeighbors_subset G d σ u hu)).2⟩

noncomputable instance instDecidableRelOrderingSubgraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) :
    DecidableRel (orderingSubgraph G d σ).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ∈ chosenPrecedingNeighbors G d σ v ∨ v ∈ chosenPrecedingNeighbors G d σ u))

theorem orderingSubgraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V))
    (u v : V) :
    (orderingSubgraph G d σ).Adj u v =
      (u ∈ chosenPrecedingNeighbors G d σ v ∨ v ∈ chosenPrecedingNeighbors G d σ u) := rfl

@[simp, grind =]
theorem orderingSubgraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {σ : V ≃ Fin (Fintype.card V)}
    {u v : V} :
    (orderingSubgraph G d σ).Adj u v ↔
      u ∈ chosenPrecedingNeighbors G d σ v ∨ v ∈ chosenPrecedingNeighbors G d σ u := Iff.rfl

/-- Permutation specialization of the ordering subgraph $G_\sigma$ on `Fin n`. -/
noncomputable def orderingSubgraphFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  orderingSubgraph G d (σ.trans (finCongr (Fintype.card_fin n).symm))

noncomputable instance instDecidableRelOrderingSubgraphFinAdj {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (σ : Equiv.Perm (Fin n)) :
    DecidableRel (orderingSubgraphFin G d σ).Adj :=
  instDecidableRelOrderingSubgraphAdj G d (σ.trans (finCongr (Fintype.card_fin n).symm))

theorem orderingSubgraphFin_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (σ : Equiv.Perm (Fin n)) :
    orderingSubgraphFin G d σ =
      orderingSubgraph G d (σ.trans (finCongr (Fintype.card_fin n).symm)) := rfl

theorem orderingSubgraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) :
    orderingSubgraph G d σ ≤ G := by
  intro u v huv
  rcases orderingSubgraph_adj.mp huv with h | h
  · exact (mem_precedingNeighbors_iff.mp (chosenPrecedingNeighbors_subset G d σ v h)).1.symm
  · exact (mem_precedingNeighbors_iff.mp (chosenPrecedingNeighbors_subset G d σ u h)).1

theorem card_edgeFinset_orderingSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V)) :
    #(orderingSubgraph G d σ).edgeFinset =
      ∑ v : V, (chosenPrecedingNeighbors G d σ v).card := by
  rw [← Finset.card_sigma]
  refine (Finset.card_bij (fun (p : Σ _ : V, V) _ ↦ s(p.2, p.1)) ?_ ?_ ?_).symm
  · intro ⟨v, u⟩ hp
    rw [Finset.mem_sigma] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, orderingSubgraph_adj]
    exact Or.inl hp.2
  · rintro ⟨v₁, u₁⟩ h₁ ⟨v₂, u₂⟩ h₂ heq
    rw [Finset.mem_sigma] at h₁ h₂
    have hlt₁ : σ u₁ < σ v₁ :=
      (mem_precedingNeighbors_iff.mp (chosenPrecedingNeighbors_subset G d σ v₁ h₁.2)).2
    have hlt₂ : σ u₂ < σ v₂ :=
      (mem_precedingNeighbors_iff.mp (chosenPrecedingNeighbors_subset G d σ v₂ h₂.2)).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hlt₁.trans hlt₂) (lt_irrefl _)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with | _ a b =>
    rw [SimpleGraph.mem_edgeSet, orderingSubgraph_adj] at he
    rcases he with ha | hb
    · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b, ha⟩, rfl⟩
    · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, hb⟩, Sym2.eq_swap⟩

end SimplicialAndOrderingSubgraph

/-! ### 2. Rigidity independence and edge-count bound for $G_\sigma$ (`\label{lem:Gsigma}`) -/

section OrderingSubgraphIndep

private lemma chosenPrecedingNeighbors_card_le_or_not_isClique {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (σ : V ≃ Fin (Fintype.card V)) (v : V) :
    (chosenPrecedingNeighbors G d σ v).card ≤ d ∨
      (1 ≤ d ∧ (chosenPrecedingNeighbors G d σ v).card = d + 1 ∧
        ¬ G.IsClique (chosenPrecedingNeighbors G d σ v : Set V)) := by
  by_cases hle : precedingDegree G σ v ≤ d
  · left; rw [card_chosenPrecedingNeighbors_of_le G d σ v hle]; exact hle
  · have hgt : d + 1 ≤ precedingDegree G σ v := Nat.lt_of_not_le hle
    by_cases hcl : G.IsClique (precedingNeighbors G σ v : Set V)
    · left; rw [card_chosenPrecedingNeighbors_of_isClique G d σ v hgt hcl]
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · left; rw [chosenPrecedingNeighbors_zero, Finset.card_empty]
      · right; exact ⟨hd, card_chosenPrecedingNeighbors_of_not_isClique G hd σ v hgt hcl⟩

private def prefixVerts {V : Type*} [Fintype V] (σ : V ≃ Fin (Fintype.card V)) (k : ℕ) :
    Finset V :=
  Finset.univ.filter (fun v : V ↦ (σ v).val < k)

private lemma card_prefixVerts {V : Type*} [Fintype V] (σ : V ≃ Fin (Fintype.card V))
    {k : ℕ} (hk : k ≤ Fintype.card V) : (prefixVerts σ k).card = k := by
  refine (Finset.card_bij (fun v _ ↦ (σ v).val)
    (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ σ.injective (Fin.ext h)) fun i hi ↦ ?_).trans (Finset.card_range k)
  have hiV : i < Fintype.card V := (Finset.mem_range.mp hi).trans_le hk
  refine ⟨σ.symm ⟨i, hiV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · simpa using Finset.mem_range.mp hi
  · simp

private lemma fintype_card_prefixVerts {V : Type*} [Fintype V] (σ : V ≃ Fin (Fintype.card V))
    {k : ℕ} (hk : k ≤ Fintype.card V) [Fintype ↥(prefixVerts σ k : Set V)] :
    Fintype.card ↥(prefixVerts σ k : Set V) = k := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_prefixVerts σ hk]

private lemma prefixVerts_succ {V : Type*} [Fintype V] [DecidableEq V]
    (σ : V ≃ Fin (Fintype.card V)) {k : ℕ} (hk : k < Fintype.card V) :
    let v := σ.symm ⟨k, hk⟩
    v ∉ prefixVerts σ k ∧ prefixVerts σ (k + 1) = insert v (prefixVerts σ k) := by
  intro v
  have hv : σ v = ⟨k, hk⟩ := σ.apply_symm_apply ⟨k, hk⟩
  refine ⟨fun hmem ↦ by
    have := (Finset.mem_filter.mp hmem).2; rw [hv] at this; exact lt_irrefl k this, ?_⟩
  ext u
  simp only [prefixVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    by_cases hval : (σ u).val = k
    · left; exact σ.injective (Fin.ext (by simp [hv, hval]))
    · right; omega
  · rintro (rfl | hlt)
    · rw [hv]; exact Nat.lt_succ_self k
    · exact hlt.trans (Nat.lt_succ_self k)

private lemma orderingSubgraph_adj_prefix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : V ≃ Fin (Fintype.card V))
    {k : ℕ} (hk : k < Fintype.card V) {u : V} (hu : u ∈ prefixVerts σ k) :
    (orderingSubgraph G d σ).Adj (σ.symm ⟨k, hk⟩) u ↔
      u ∈ chosenPrecedingNeighbors G d σ (σ.symm ⟨k, hk⟩) := by
  let v := σ.symm ⟨k, hk⟩
  have hv : σ v = ⟨k, hk⟩ := σ.apply_symm_apply ⟨k, hk⟩
  have hlt : σ u < σ v := by
    change (σ u).val < (σ v).val
    rw [hv]; exact (Finset.mem_filter.mp hu).2
  rw [orderingSubgraph_adj, or_comm, or_iff_left]
  intro hv_ch
  have hlt' : σ v < σ u :=
    (mem_precedingNeighbors_iff.mp (chosenPrecedingNeighbors_subset G d σ u hv_ch)).2
  exact absurd (hlt.trans hlt') (lt_irrefl _)

/-- Every ordering subgraph $G_\sigma$ of a $d$-closed graph $G$ is $\mathcal{R}_d$-independent. -/
theorem isRigidityIndep_orderingSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hclosed : IsRigidityClosed G d)
    (σ : V ≃ Fin (Fintype.card V)) :
    (orderingSubgraph G d σ).IsRigidityIndep d := by
  classical
  let Gσ := orderingSubgraph G d σ
  have hind : ∀ k : ℕ, k ≤ Fintype.card V →
      (Gσ.induce (prefixVerts σ k : Set V)).IsRigidityIndep d := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine SimpleGraph.isRigidityIndep_of_card_le _ ?_
      rw [fintype_card_prefixVerts σ hk]
      exact Nat.zero_le _
    | succ k ih =>
      intro hk1
      by_cases hsmall : k + 1 ≤ d + 1
      · refine SimpleGraph.isRigidityIndep_of_card_le _ ?_
        rwa [fintype_card_prefixVerts σ hk1]
      · have hih := ih (Nat.le_of_succ_le hk1)
        have hdk : d + 1 ≤ k := by omega
        have hk : k < Fintype.card V := hk1
        let v : V := σ.symm ⟨k, hk⟩
        obtain ⟨hv_not, hsucc_eq⟩ := prefixVerts_succ σ hk
        let Vk := prefixVerts σ k
        let Vk1 := prefixVerts σ (k + 1)
        let Hk := Gσ.induce (Vk : Set V)
        let Hk1 := Gσ.induce (Vk1 : Set V)
        let e : Option ↥(Vk : Set V) ≃ ↥(Vk1 : Set V) :=
          { toFun := fun
              | none => ⟨v, by
                  dsimp only [Vk1]; rw [hsucc_eq]
                  exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
              | some x => ⟨x.1, by
                  dsimp only [Vk1]; rw [hsucc_eq]
                  exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem x.2)⟩
            invFun := fun ⟨z, hz⟩ ↦ if hzv : z = v then none else
              some ⟨z, by
                have hz' : z ∈ prefixVerts σ (k + 1) := Finset.mem_coe.mp hz
                rw [hsucc_eq] at hz'
                exact Finset.mem_coe.mpr ((Finset.mem_insert.mp hz').resolve_left hzv)⟩
            left_inv := fun
              | none => by simp
              | some x => by
                  have hxVk : x.1 ∈ prefixVerts σ k := x.2
                  have hxv : x.1 ≠ v := fun h ↦ by rw [h] at hxVk; exact hv_not hxVk
                  simp [hxv]
            right_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| by by_cases hzv : z = v <;> simp [hzv] }
        let S := chosenPrecedingNeighbors G d σ v
        have hS_sub : S ⊆ Vk := fun u hu ↦ by
          have hlt : σ u < σ v :=
            (mem_precedingNeighbors_iff.mp (chosenPrecedingNeighbors_subset G d σ v hu)).2
          have hv_eq : σ v = ⟨k, hk⟩ := σ.apply_symm_apply ⟨k, hk⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hlt' : (σ u).val < (σ v).val := hlt
          rwa [hv_eq] at hlt'
        let S' : Finset ↥(Vk : Set V) := Vk.attach.filter (fun x ↦ x.1 ∈ S)
        have hS'_card : S'.card = S.card := by
          refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦
              ⟨⟨u, hS_sub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩, rfl⟩
        rcases chosenPrecedingNeighbors_card_le_or_not_isClique G d σ v with hS_le |
            ⟨hd1, hS_card, hS_not⟩
        · have hS'_le_d : S'.card ≤ d := hS'_card ▸ hS_le
          have hd_le_card : d ≤ (Finset.univ : Finset ↥(Vk : Set V)).card := by
            rw [Finset.card_univ, fintype_card_prefixVerts σ (Nat.le_of_succ_le hk1)]
            omega
          obtain ⟨T, hST, -, hTcard⟩ :=
            Finset.exists_subsuperset_card_eq (Finset.subset_univ S') hS'_le_d hd_le_card
          have hzero := hih.zeroExtension hTcard
          let φ : Hk1.comap e ≃g Hk1 := { toEquiv := e, map_rel_iff' := Iff.rfl }
          have hle : Hk1.comap e ≤ Hk.zeroExtension (T : Set ↥(Vk : Set V)) := by
            intro a b hab
            rcases a with _ | a <;> rcases b with _ | b
            · exact (Hk1.loopless.irrefl (e none) hab).elim
            · have hadj : Gσ.Adj v b.1 := hab
              have hbS : b.1 ∈ S := (orderingSubgraph_adj_prefix_iff G d σ hk b.2).mp hadj
              have hb' : (⟨b.1, b.2⟩ : ↥(Vk : Set V)) ∈ S' :=
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hbS⟩
              exact Finset.mem_coe.mpr (hST hb')
            · have hadj : Gσ.Adj v a.1 := Gσ.adj_symm hab
              have haS : a.1 ∈ S := (orderingSubgraph_adj_prefix_iff G d σ hk a.2).mp hadj
              have ha' : (⟨a.1, a.2⟩ : ↥(Vk : Set V)) ∈ S' :=
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, haS⟩
              exact Finset.mem_coe.mpr (hST ha')
            · exact hab
          exact (φ.isRigidityIndep_iff d).mp (hzero.mono hle)
        · have hS_not' := hS_not
          simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hS_not'
          obtain ⟨x, hxS, y, hyS, hxy, hnotadj⟩ := hS_not'
          let x' : ↥(Vk : Set V) := ⟨x, hS_sub hxS⟩
          let y' : ↥(Vk : Set V) := ⟨y, hS_sub hyS⟩
          have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
          have hnot_Hk : ¬ Hk.Adj x' y' := fun h ↦ hnotadj (orderingSubgraph_le G d σ h)
          let HkPlus := Hk ⊔ SimpleGraph.fromEdgeSet {s(x', y')}
          have hnot_edge : s(x', y') ∉ Hk.edgeSet := fun h ↦ hnot_Hk h
          have hedge_eq : HkPlus.edgeSet = insert s(x', y') Hk.edgeSet := by
            ext z; induction z using Sym2.inductionOn with | _ a b =>
            simp only [SimpleGraph.mem_edgeSet, HkPlus, SimpleGraph.sup_adj,
              SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Set.mem_insert_iff]
            exact ⟨fun h ↦ h.elim Or.inr (Or.inl ∘ And.left), fun h ↦ h.elim
              (fun heq ↦ .inr ⟨heq, fun hab_eq ↦ (Sym2.eq_iff.mp heq).elim
                (fun ⟨h1, h2⟩ ↦ hx'y' (h1.symm.trans (hab_eq.trans h2)))
                (fun ⟨h1, h2⟩ ↦ hx'y' (h2.symm.trans (hab_eq.symm.trans h1)))⟩) Or.inl⟩
          have hcard_edge : Nat.card HkPlus.edgeSet = Nat.card Hk.edgeSet + 1 := by
            rw [hedge_eq, Nat.card_coe_set_eq,
              Set.ncard_insert_of_notMem hnot_edge (Set.toFinite _), Nat.card_coe_set_eq]
          have hrank_ne : HkPlus.rigidityRank d ≠ Hk.rigidityRank d := fun heq ↦ by
            have hcl_Hk : (rigidityClosure Hk d).Adj x' y' := ⟨hx'y', heq⟩
            obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericConfig V d
            rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig Hk
              (hp.comp_injective Subtype.val_injective) hx'y'] at hcl_Hk
            have hcl_G : (rigidityClosure G d).Adj x y := by
              rw [rigidityClosure_adj_iff_forall_mem_ker_of_isGenericConfig G hp hxy]
              intro ξ hξ; refine hcl_Hk (ξ ∘ Subtype.val) ?_
              rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
                EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hξ ⊢
              exact fun a b hab ↦ hξ a.1 b.1 (orderingSubgraph_le G d σ hab)
            exact hnotadj ((isRigidityClosed_iff.mp hclosed) ▸ hcl_G)
          have hHk_rk := (SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet Hk d).mp hih
          have hmono_rk : Hk.rigidityRank d ≤ HkPlus.rigidityRank d :=
            SimpleGraph.rigidityRank_mono (le_sup_left : Hk ≤ HkPlus) d
          have hle_edge := SimpleGraph.rigidityRank_le_card_edgeSet HkPlus d
          have hHkPlus_indep : HkPlus.IsRigidityIndep d :=
            (SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet HkPlus d).mpr (by omega)
          let N' : Finset ↥(Vk : Set V) := (S'.erase x').erase y'
          have hx'N' : x' ∉ N' := fun h ↦ Finset.notMem_erase x' S' (Finset.erase_subset y' _ h)
          have hx'S' : x' ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxS⟩
          have hy'S' : y' ∈ S'.erase x' :=
            Finset.mem_erase.mpr ⟨hx'y'.symm, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hyS⟩⟩
          have hN'_card : N'.card + 1 = d := by
            rw [Finset.card_erase_of_mem hy'S', Finset.card_erase_of_mem hx'S', hS'_card, hS_card]
            omega
          have hone := hHkPlus_indep.oneExtension (Or.inr ⟨Set.mem_singleton _, hx'y'⟩) hx'N'
            (Finset.notMem_erase y' _) hN'_card
          have hiff_mem : ∀ z : ↥(Vk : Set V), (z = x' ∨ z = y' ∨ z ∈ N') ↔ z.1 ∈ S := fun z ↦ by
            simp only [N', Finset.mem_erase, Finset.mem_filter, S']
            refine ⟨fun h ↦ by rcases h with rfl | rfl | ⟨-, -, -, hzS⟩ <;> assumption,
              fun hzS ↦ ?_⟩
            by_cases hzx : z = x'
            · exact Or.inl hzx
            · by_cases hzy : z = y'
              · exact Or.inr (Or.inl hzy)
              · exact Or.inr (Or.inr ⟨hzy, hzx, Finset.mem_attach _ _, hzS⟩)
          let ψ : HkPlus.oneExtension x' y' (N' : Set ↥(Vk : Set V)) ≃g Hk1 :=
            { toEquiv := e
              map_rel_iff' := fun {a b} ↦ by
                rcases a with _ | a <;> rcases b with _ | b
                · simp [Hk1, e]
                · change (orderingSubgraph G d σ).Adj (σ.symm ⟨k, hk⟩) b.1 ↔ _
                  rw [orderingSubgraph_adj_prefix_iff G d σ hk b.2,
                    SimpleGraph.oneExtension_adj_none_some]
                  exact (hiff_mem b).symm
                · change (orderingSubgraph G d σ).Adj a.1 (σ.symm ⟨k, hk⟩) ↔ _
                  rw [(orderingSubgraph G d σ).adj_comm,
                    orderingSubgraph_adj_prefix_iff G d σ hk a.2,
                    SimpleGraph.oneExtension_adj_some_none]
                  exact (hiff_mem a).symm
                · change Hk.Adj a b ↔
                    ((Hk.Adj a b ∨ s(a, b) = s(x', y') ∧ a ≠ b) ∧ s(a, b) ≠ s(x', y'))
                  exact ⟨fun hab ↦ ⟨Or.inl hab, fun heq ↦ (Sym2.eq_iff.mp heq).elim
                    (fun ⟨h1, h2⟩ ↦ hnot_Hk (h1 ▸ h2 ▸ hab))
                    (fun ⟨h1, h2⟩ ↦ hnot_Hk (h1 ▸ h2 ▸ hab).symm)⟩,
                    fun ⟨h, hne⟩ ↦ h.elim id (fun ⟨heq, _⟩ ↦ absurd heq hne)⟩ }
          exact (ψ.isRigidityIndep_iff d).mp hone
  have hfull : prefixVerts σ (Fintype.card V) = Finset.univ := by ext v; simp [prefixVerts]
  have hind_full := hind (Fintype.card V) le_rfl
  rw [hfull, Finset.coe_univ] at hind_full
  let ψ_top : Gσ.induce Set.univ ≃g Gσ := { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  exact (ψ_top.isRigidityIndep_iff d).mp hind_full

/-- If $G$ is $d$-closed with $d \le |V|$, then every ordering subgraph $G_\sigma$ has at most
$d|V| - \binom{d + 1}{2}$ edges. -/
theorem card_edgeFinset_orderingSubgraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hclosed : IsRigidityClosed G d)
    (hdV : d ≤ Fintype.card V) (σ : V ≃ Fin (Fintype.card V)) :
    #(orderingSubgraph G d σ).edgeFinset ≤ d * Fintype.card V - (d + 1).choose 2 := by
  have hind := isRigidityIndep_orderingSubgraph G hclosed σ
  have hrk := (SimpleGraph.isRigidityIndep_iff_rigidityRank_eq_card_edgeSet
    (orderingSubgraph G d σ) d).mp hind
  have hmax := SimpleGraph.rigidityRank_add_choose_le_of_le (orderingSubgraph G d σ) hdV
  rw [hrk, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hmax
  omega

/-- Permutation specialization on `Fin n`: if $G$ is $d$-closed with $d \le n$, then
$G_\sigma$ has at most $dn - \binom{d + 1}{2}$ edges for every $\sigma \in S_n$. -/
theorem card_edgeFinset_orderingSubgraphFin_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {d : ℕ} (hclosed : IsRigidityClosed G d) (hdn : d ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    #(orderingSubgraphFin G d σ).edgeFinset ≤ d * n - (d + 1).choose 2 := by
  have h := card_edgeFinset_orderingSubgraph_le G hclosed (by simpa using hdn)
    (σ.trans (finCongr (Fintype.card_fin n).symm))
  have hcard : #(orderingSubgraphFin G d σ).edgeFinset =
      #(orderingSubgraph G d (σ.trans (finCongr (Fintype.card_fin n).symm))).edgeFinset := by
    dsimp only [orderingSubgraphFin]
    congr!
  rw [hcard]
  exact h.trans_eq (by rw [Fintype.card_fin])

end OrderingSubgraphIndep

/-! ### 3. Probabilistic lower bound on $G_\sigma$ (`\label{lem:dpuz}`) -/

section OrderingSubgraphAvg

private lemma exists_maximal_clique_subset {V : Type*} (G : SimpleGraph V) {M S : Finset V}
    (hSM : S ⊆ M) (hS : G.IsClique (S : Set V)) :
    ∃ H : Finset V, S ⊆ H ∧
      Maximal (fun H : Finset V ↦ H ⊆ M ∧ G.IsClique (H : Set V)) H := by
  classical
  let ℱ : Finset (Finset V) := M.powerset.filter (fun H ↦ S ⊆ H ∧ G.IsClique (H : Set V))
  have hS_mem : S ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSM, Finset.Subset.rfl, hS⟩
  obtain ⟨H, hH_mem, hH_eq⟩ := Finset.mem_image.mp
    (Finset.max'_mem (ℱ.image Finset.card) (Finset.Nonempty.image ⟨S, hS_mem⟩ Finset.card))
  have hH_max : ∀ H' ∈ ℱ, H'.card ≤ H.card := fun H' hH' ↦
    hH_eq ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem Finset.card hH')
  rcases Finset.mem_filter.mp hH_mem with ⟨hHM_pow, hSH, hH_cl⟩
  refine ⟨H, hSH, ⟨⟨Finset.mem_powerset.mp hHM_pow, hH_cl⟩, fun H' hH' hHH' ↦ ?_⟩⟩
  exact (Finset.eq_of_subset_of_card_le hHH' (hH_max H'
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH'.1, hSH.trans hHH', hH'.2⟩))).symm.subset

private def isFinsetClique {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

private instance instDecidablePredIsFinsetClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (isFinsetClique G) :=
  fun S ↦ inferInstanceAs (Decidable (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y))

private lemma isFinsetClique_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    isFinsetClique G S ↔ G.IsClique (S : Set V) :=
  ⟨fun h _ hx _ hy hxy ↦ h _ hx _ hy hxy, fun h _ hx _ hy hxy ↦ h hx hy hxy⟩

private def precedingWeight {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset V) : ℕ :=
  if S.card ≤ d then S.card else if isFinsetClique G S then d else d + 1

private lemma card_chosenPrecedingNeighbors_eq_precedingWeight {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (σ : V ≃ Fin (Fintype.card V)) (v : V) :
    (chosenPrecedingNeighbors G d σ v).card =
      precedingWeight G d (precedingNeighbors G σ v) := by
  dsimp only [precedingWeight]; split_ifs with hle hcl
  · exact card_chosenPrecedingNeighbors_of_le G d σ v hle
  · exact card_chosenPrecedingNeighbors_of_isClique G d σ v
      (by rw [precedingDegree_def]; omega) (isFinsetClique_iff.mp hcl)
  · exact (card_chosenPrecedingNeighbors_of_not_isClique G hd σ v
      (by rw [precedingDegree_def]; omega) (fun h ↦ hcl (isFinsetClique_iff.mpr h))).1

private lemma card_filter_rank_eq_one {V : Type*} [Fintype V]
    (σ : V ≃ Fin (Fintype.card V)) (M : Finset V) {j : ℕ} (hj : j < M.card) :
    (M.filter (fun u ↦ (M.filter (fun w ↦ σ w < σ u)).card = j)).card = 1 := by
  classical
  obtain ⟨hrank_inj, himg_eq⟩ := rank_injOn_and_image_eq σ M
  obtain ⟨u₀, hu₀M, hu₀_eq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ Finset.mem_range.mpr hj)
  suffices M.filter (fun u ↦ (M.filter (fun w ↦ σ w < σ u)).card = j) = {u₀} by rw [this]; rfl
  ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨huM, hu_eq⟩ ↦ hrank_inj huM hu₀M (hu_eq.trans hu₀_eq.symm),
    fun h ↦ h ▸ ⟨hu₀M, hu₀_eq⟩⟩

private lemma mul_card_perm_precedingDegree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ₀ : V ≃ Fin (Fintype.card V)) (v : V)
    {j : ℕ} (hj : j ≤ (G.neighborFinset v).card) :
    ((G.neighborFinset v).card + 1) *
      #{π : Equiv.Perm V | (precedingNeighbors G (π.trans σ₀) v).card = j} =
      Fintype.card (Equiv.Perm V) := by
  let N := G.neighborFinset v
  let M := insert v N
  have hMcard : M.card = N.card + 1 := Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
  have hjM : j < M.card := hMcard ▸ Nat.lt_succ_of_le hj
  have hprec_eq : ∀ σ : V ≃ Fin (Fintype.card V),
      precedingNeighbors G σ v = M.filter (fun w ↦ σ w < σ v) := fun σ ↦ by
    ext w; simp only [mem_precedingNeighbors_iff, M, N, Finset.mem_filter, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hadj, hlt⟩ ↦ ⟨Or.inr hadj, hlt⟩,
      fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left (fun heq ↦ lt_irrefl _ (heq ▸ hlt)), hlt⟩⟩
  have hswap_card : ∀ x ∈ M, ∀ π : Equiv.Perm V,
      (precedingNeighbors G (((Equiv.swap v x).trans π).trans σ₀) v).card =
        (M.filter (fun w ↦ σ₀ (π w) < σ₀ (π x))).card := fun x hxM π ↦ by
    rw [hprec_eq]
    have hmem : ∀ w ∈ M, Equiv.swap v x w ∈ M := fun w hwM ↦ by
      by_cases hwv : w = v
      · subst hwv; simpa using hxM
      · by_cases hwx : w = x
        · subst hwx; simp [M]
        · rwa [Equiv.swap_apply_of_ne_of_ne hwv hwx]
    refine Finset.card_bij (fun w _ ↦ Equiv.swap v x w)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨hmem w (Finset.mem_filter.mp hw).1,
        by simpa [Equiv.swap_apply_left] using (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ (Equiv.swap v x).injective h) fun w' hw' ↦
      ⟨Equiv.swap v x w', Finset.mem_filter.mpr ⟨hmem w' (Finset.mem_filter.mp hw').1,
        by simpa [Equiv.swap_apply_left] using (Finset.mem_filter.mp hw').2⟩,
       Equiv.swap_apply_self v x w'⟩
  have hswap_bij : ∀ x ∈ M,
      #{π : Equiv.Perm V | (precedingNeighbors G (π.trans σ₀) v).card = j} =
      #{π : Equiv.Perm V |
        (precedingNeighbors G (((Equiv.swap v x).trans π).trans σ₀) v).card = j} := fun x _ ↦ by
    have invol : ∀ π : Equiv.Perm V, (Equiv.swap v x).trans ((Equiv.swap v x).trans π) = π :=
      fun π ↦ Equiv.ext fun u ↦ by simp
    refine Finset.card_bij (fun π _ ↦ (Equiv.swap v x).trans π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [invol]; exact (Finset.mem_filter.mp hπ).2⟩)
      (fun π₁ _ π₂ _ h ↦ Equiv.ext fun u ↦ by simpa using Equiv.congr_fun h (Equiv.swap v x u))
      fun π hπ ↦ ⟨(Equiv.swap v x).trans π,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩, invol π⟩
  calc
    (N.card + 1) * #{π : Equiv.Perm V | (precedingNeighbors G (π.trans σ₀) v).card = j}
      = ∑ x ∈ M, #{π : Equiv.Perm V | (M.filter (fun w ↦ σ₀ (π w) < σ₀ (π x))).card = j} := by
        rw [← hMcard, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun x hxM ↦ (hswap_bij x hxM).trans ?_
        congr 1; ext π; simp [hswap_card x hxM π]
    _ = ∑ π : Equiv.Perm V, ∑ x ∈ M,
          if (M.filter (fun w ↦ σ₀ (π w) < σ₀ (π x))).card = j then 1 else 0 := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _π : Equiv.Perm V, 1 := Finset.sum_congr rfl fun π _ ↦ by
        rw [← Finset.card_filter]; exact card_filter_rank_eq_one (π.trans σ₀) M hjM
    _ = Fintype.card (Equiv.Perm V) := by simp

private lemma card_perm_precedingNeighbors_eq_of_mem_powersetCard {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ₀ : V ≃ Fin (Fintype.card V)) (v : V) {j : ℕ} {S₁ S₂ : Finset V}
    (hS₁_mem : S₁ ∈ (G.neighborFinset v).powersetCard j)
    (hS₂_mem : S₂ ∈ (G.neighborFinset v).powersetCard j) :
    #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S₁} =
      #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S₂} := by
  let N := G.neighborFinset v
  have hvN : v ∉ N := G.notMem_neighborFinset_self v
  rcases Finset.mem_powersetCard.mp hS₁_mem with ⟨hS₁N, hS₁card⟩
  rcases Finset.mem_powersetCard.mp hS₂_mem with ⟨hS₂N, hS₂card⟩
  have hsdiff₁ : (N \ S₁).card + S₁.card = N.card := Finset.card_sdiff_add_card_eq_card hS₁N
  have hsdiff₂ : (N \ S₂).card + S₂.card = N.card := Finset.card_sdiff_add_card_eq_card hS₂N
  let e₁ : ↥S₂ ≃ ↥S₁ := Fintype.equivOfCardEq (by simp [hS₂card, hS₁card])
  let e₂ : ↥(N \ S₂) ≃ ↥(N \ S₁) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
  let α : Equiv.Perm V :=
    { toFun := fun x ↦
        if hxS : x ∈ S₂ then (e₁ ⟨x, hxS⟩).1
        else if hxN : x ∈ N then (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxN, hxS⟩⟩).1 else x
      invFun := fun y ↦
        if hyS : y ∈ S₁ then (e₁.symm ⟨y, hyS⟩).1
        else if hyN : y ∈ N then (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyN, hyS⟩⟩).1 else y
      left_inv := fun x ↦ by
        by_cases hxS : x ∈ S₂
        · simp [hxS, (e₁ ⟨x, hxS⟩).2]
        · by_cases hxN : x ∈ N
          · rcases Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxN, hxS⟩⟩).2 with ⟨h1N, h1S⟩
            simp [hxS, hxN, h1S, h1N]
          · simp [hxS, hxN, show x ∉ S₁ from fun h ↦ hxN (hS₁N h)]
      right_inv := fun y ↦ by
        by_cases hyS : y ∈ S₁
        · simp [hyS, (e₁.symm ⟨y, hyS⟩).2]
        · by_cases hyN : y ∈ N
          · rcases Finset.mem_sdiff.mp (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyN, hyS⟩⟩).2 with
              ⟨h2N, h2S⟩
            simp [hyS, hyN, h2S, h2N]
          · simp [hyS, hyN, show y ∉ S₂ from fun h ↦ hyN (hS₂N h)] }
  have hαv : α v = v := by simp [α, hvN, show v ∉ S₂ from fun h ↦ hvN (hS₂N h)]
  have hαN : ∀ x : V, α x ∈ N ↔ x ∈ N := fun x ↦ by
    simp only [α, Equiv.coe_fn_mk]; split_ifs with hxS hxN
    · exact iff_of_true (hS₁N (e₁ ⟨x, hxS⟩).2) (hS₂N hxS)
    · exact iff_of_true (Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxN, hxS⟩⟩).2).1 hxN
    · rfl
  have hαS : ∀ x : V, α x ∈ S₁ ↔ x ∈ S₂ := fun x ↦ by
    simp only [α, Equiv.coe_fn_mk]; split_ifs with hxS hxN
    · exact iff_of_true (e₁ ⟨x, hxS⟩).2 hxS
    · exact iff_of_false (Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxN, hxS⟩⟩).2).2 hxS
    · exact iff_of_false (fun h ↦ hxN (hS₁N h)) hxS
  have hshift : ∀ π : Equiv.Perm V, ∀ x : V,
      x ∈ precedingNeighbors G ((α.trans π).trans σ₀) v ↔
        α x ∈ precedingNeighbors G (π.trans σ₀) v := fun π x ↦ by
    simp only [mem_precedingNeighbors_iff, ← SimpleGraph.mem_neighborFinset]
    change (x ∈ N ∧ σ₀ (π (α x)) < σ₀ (π (α v))) ↔ (α x ∈ N ∧ σ₀ (π (α x)) < σ₀ (π v))
    rw [hαN x, hαv]
  refine Finset.card_bij (fun π _ ↦ α.trans π)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun x ↦ by
      rw [hshift π x, (Finset.mem_filter.mp hπ).2, hαS x]⟩)
    (fun π₁ _ π₂ _ h ↦ Equiv.ext fun y ↦ by simpa using Equiv.congr_fun h (α.symm y))
    fun π' hπ' ↦ ⟨α.symm.trans π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun y ↦ by
      have hsh := hshift (α.symm.trans π') (α.symm y)
      have heq : α.trans (α.symm.trans π') = π' := Equiv.ext fun z ↦ by simp
      rw [heq, α.apply_symm_apply, (Finset.mem_filter.mp hπ').2, ← hαS (α.symm y),
        α.apply_symm_apply] at hsh
      exact hsh.symm⟩, Equiv.ext fun z ↦ by simp⟩

private lemma mul_card_perm_precedingNeighbors_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ₀ : V ≃ Fin (Fintype.card V)) (v : V)
    {j : ℕ} (hj : j ≤ (G.neighborFinset v).card) {S : Finset V}
    (hS : S ∈ (G.neighborFinset v).powersetCard j) :
    (((G.neighborFinset v).card + 1) * (G.neighborFinset v).card.choose j) *
      #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} =
      Fintype.card (Equiv.Perm V) := by
  let N := G.neighborFinset v
  have hsub_N : ∀ π : Equiv.Perm V, precedingNeighbors G (π.trans σ₀) v ⊆ N :=
    fun _ _ hw ↦ (Finset.mem_filter.mp hw).1
  have hlayer : N.card.choose j *
      #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} =
      #{π : Equiv.Perm V | (precedingNeighbors G (π.trans σ₀) v).card = j} := by
    calc
      N.card.choose j * #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S}
        = ∑ T ∈ N.powersetCard j,
            #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = T} := by
          rw [← Finset.card_powersetCard j N, ← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun T hT ↦
            card_perm_precedingNeighbors_eq_of_mem_powersetCard G σ₀ v hS hT
      _ = ∑ π : Equiv.Perm V, ∑ T ∈ N.powersetCard j,
            if precedingNeighbors G (π.trans σ₀) v = T then 1 else 0 := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = #{π : Equiv.Perm V | (precedingNeighbors G (π.trans σ₀) v).card = j} := by
          rw [Finset.card_filter]; refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp [Finset.mem_powersetCard, hsub_N π]
  rw [mul_assoc, hlayer]; exact mul_card_perm_precedingDegree_eq G σ₀ v hj

private lemma sum_Icc_choose_div_choose_eq {r h k : ℕ} (_hrh : r ≤ h) (hhk : h ≤ k) :
    ∑ j ∈ Finset.Icc r h, (h.choose j : ℝ) / (k.choose j : ℝ) =
      ((k - r + 1).choose (k - h + 1) : ℝ) / (k.choose h : ℝ) := by
  have hkh_pos : (0 : ℝ) < (k.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hhk)
  have hterm : ∀ j ∈ Finset.Icc r h,
      (h.choose j : ℝ) / (k.choose j : ℝ) =
        ((k - j).choose (k - h) : ℝ) / (k.choose h : ℝ) := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjh⟩
    have hkj_pos : (0 : ℝ) < (k.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hjh.trans hhk))
    have hmul := Nat.choose_mul (n := k) (k := h) (s := j) hjh
    rw [← (by omega : k - j - (k - h) = h - j), Nat.choose_symm (by omega)] at hmul
    have hmulR : (k.choose h : ℝ) * (h.choose j : ℝ) =
        (k.choose j : ℝ) * ((k - j).choose (k - h) : ℝ) := by exact_mod_cast hmul
    rw [div_eq_div_iff hkj_pos.ne' hkh_pos.ne']; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]; congr 2
  refine (Finset.sum_bij (fun j _ ↦ k - j)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun m hm ↦ ⟨k - m, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hm; omega),
      by simp only [Finset.mem_Icc] at hm; omega⟩)
    (fun _ _ ↦ rfl)).trans (Nat.sum_Icc_choose (k - r) (k - h))

private lemma three_mul_choose_le {A q : ℕ} (hq2 : 2 ≤ q) (hqA : q ≤ A) :
    3 * A.choose (q + 1) ≤ (A - 1) * (A + 1).choose q := by
  have h1 := Nat.choose_succ_right_eq A q
  have h2 := Nat.choose_mul_succ_eq A q
  have hid : (3 * A.choose (q + 1)) * ((q + 1) * (A + 1)) =
      (A + 1).choose q * (3 * (A + 1 - q) * (A - q)) := by
    calc
      (3 * A.choose (q + 1)) * ((q + 1) * (A + 1))
        = 3 * (A.choose (q + 1) * (q + 1)) * (A + 1) := by ring
      _ = 3 * (A.choose q * (A + 1)) * (A - q) := by rw [h1]; ring
      _ = (A + 1).choose q * (3 * (A + 1 - q) * (A - q)) := by rw [h2]; ring
  have hle1 : 3 * (A + 1 - q) ≤ (q + 1) * (A - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hfac : 3 * (A + 1 - q) * (A - q) ≤ (A - 1) * ((q + 1) * (A + 1)) :=
    (Nat.mul_le_mul hle1 (by omega : A - q ≤ A + 1)).trans_eq (by generalize A - 1 = B; ring)
  have hmul_le : (3 * A.choose (q + 1)) * ((q + 1) * (A + 1)) ≤
      ((A - 1) * (A + 1).choose q) * ((q + 1) * (A + 1)) := by
    rw [hid, show ((A - 1) * (A + 1).choose q) * ((q + 1) * (A + 1)) =
      (A + 1).choose q * ((A - 1) * ((q + 1) * (A + 1))) by generalize A - 1 = B; ring]
    exact Nat.mul_le_mul_left _ hfac
  exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)

private lemma sum_range_cast_eq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma clique_fraction_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d) (v : V)
    (hdeg : d * (d + 1) ≤ (G.neighborFinset v).card) (hnosimp : ¬ G.IsSimplicial v)
    (hinter : ∀ ⦃H₁ H₂ : Finset V⦄,
      Maximal (fun H : Finset V ↦ H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set V)) H₁ →
      Maximal (fun H : Finset V ↦ H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set V)) H₂ →
      H₁ ≠ H₂ → ((H₁ ∩ H₂).card : ℤ) ≤ (d : ℤ) - 2) :
    ∑ j ∈ Finset.Icc (d + 1) (G.neighborFinset v).card,
      (#(((G.neighborFinset v).powersetCard j).filter (isFinsetClique G)) : ℝ) /
        ((G.neighborFinset v).card.choose j : ℝ) ≤
      ((G.neighborFinset v).card : ℝ) - (d : ℝ) * (d + 3) / 2 := by
  classical
  let N := G.neighborFinset v
  let k := N.card
  change ∑ j ∈ Finset.Icc (d + 1) k,
      (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ) ≤
    (k : ℝ) - (d : ℝ) * (d + 3) / 2
  have hk_ge : d * (d + 1) ≤ k := hdeg
  have hdk : d + 2 ≤ k := by nlinarith
  have hnot_cl_N : ¬ G.IsClique (N : Set V) :=
    fun h ↦ hnosimp ((isSimplicial_iff_neighborFinset G v).mpr h)
  let IsMaxN : Finset V → Prop :=
    fun H ↦ Maximal (fun H : Finset V ↦ H ⊆ N ∧ G.IsClique (H : Set V)) H
  let ℳ : Finset (Finset V) := N.powerset.filter (fun H ↦ IsMaxN H ∧ d + 1 ≤ H.card)
  have hinter_nat : ∀ ⦃H₁ H₂ : Finset V⦄, IsMaxN H₁ → IsMaxN H₂ → H₁ ≠ H₂ →
      (H₁ ∩ H₂).card ≤ d - 2 := fun _ _ h₁ h₂ hne ↦ by have := hinter h₁ h₂ hne; omega
  have hH_le_k1 : ∀ H ∈ ℳ, H.card ≤ k - 1 := fun H hH ↦ by
    rcases Finset.mem_filter.mp hH with ⟨hHN_pow, hHmax, _⟩
    have hHN : H ⊆ N := Finset.mem_powerset.mp hHN_pow
    have hle : H.card ≤ k := Finset.card_le_card hHN
    by_contra hgt
    exact hnot_cl_N (Finset.eq_of_subset_of_card_le hHN (by omega) ▸ hHmax.prop.2)
  have hcj_le : ∀ j ∈ Finset.Icc (d + 1) k,
      #((N.powersetCard j).filter (isFinsetClique G)) ≤ ∑ H ∈ ℳ, H.card.choose j := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hdj, _⟩
    have hsub : (N.powersetCard j).filter (isFinsetClique G) ⊆
        ℳ.biUnion (fun H ↦ H.powersetCard j) := fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hScl⟩
      rcases Finset.mem_powersetCard.mp hSpow with ⟨hSN, hScard⟩
      obtain ⟨H, hSH, hHmax⟩ := exists_maximal_clique_subset G hSN (isFinsetClique_iff.mp hScl)
      have hHcard : d + 1 ≤ H.card := by have := Finset.card_le_card hSH; omega
      exact Finset.mem_biUnion.mpr
        ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hHmax.prop.1, hHmax, hHcard⟩,
         Finset.mem_powersetCard.mpr ⟨hSH, hScard⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl fun H _ ↦ Finset.card_powersetCard j H))
  have hsum_le_swap :
      ∑ j ∈ Finset.Icc (d + 1) k,
        (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ) ≤
      ∑ H ∈ ℳ, ∑ j ∈ Finset.Icc (d + 1) H.card,
        (H.card.choose j : ℝ) / (k.choose j : ℝ) := by
    calc
      ∑ j ∈ Finset.Icc (d + 1) k,
          (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ)
        ≤ ∑ j ∈ Finset.Icc (d + 1) k, ∑ H ∈ ℳ, (H.card.choose j : ℝ) / (k.choose j : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [← Finset.sum_div, ← Nat.cast_sum]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hcj_le j hj) (Nat.cast_nonneg _)
      _ = ∑ H ∈ ℳ, ∑ j ∈ Finset.Icc (d + 1) k, (H.card.choose j : ℝ) / (k.choose j : ℝ) :=
          Finset.sum_comm
      _ = ∑ H ∈ ℳ, ∑ j ∈ Finset.Icc (d + 1) H.card,
            (H.card.choose j : ℝ) / (k.choose j : ℝ) := Finset.sum_congr rfl fun H hH ↦ by
          refine (Finset.sum_subset
            (Finset.Icc_subset_Icc_right ((hH_le_k1 H hH).trans (Nat.sub_le k 1))) ?_).symm
          intro j hj hnot
          have hgt : H.card < j := by simp only [Finset.mem_Icc] at hj hnot; omega
          simp [Nat.choose_eq_zero_of_lt hgt]
  have hd1_disj : ∑ H ∈ ℳ, (H.card.choose (d - 1) : ℝ) / (k.choose (d - 1) : ℝ) ≤ 1 := by
    have hpw : (ℳ : Set (Finset V)).PairwiseDisjoint (fun H ↦ H.powersetCard (d - 1)) :=
      fun H₁ h₁ H₂ h₂ hne ↦ Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ by
        rcases Finset.mem_powersetCard.mp hT₁ with ⟨hTH₁, hTcard⟩
        have hle1 : d - 1 ≤ (H₁ ∩ H₂).card := hTcard ▸
          Finset.card_le_card (Finset.subset_inter hTH₁ (Finset.mem_powersetCard.mp hT₂).1)
        have hle2 := hinter_nat (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1 hne
        omega
    have hbi_sub : ℳ.biUnion (fun H ↦ H.powersetCard (d - 1)) ⊆ N.powersetCard (d - 1) :=
      fun T hT ↦ by
        obtain ⟨H, hH, hTH⟩ := Finset.mem_biUnion.mp hT
        rcases Finset.mem_powersetCard.mp hTH with ⟨hTH', hTcard⟩
        exact Finset.mem_powersetCard.mpr
          ⟨hTH'.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1), hTcard⟩
    have hcard_le := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hpw, Finset.card_powersetCard] at hcard_le
    have hpos : (0 : ℝ) < (k.choose (d - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [← Finset.sum_div, ← Nat.cast_sum, div_le_one hpos]
    exact_mod_cast (by simpa [Finset.card_powersetCard] using hcard_le :
      ∑ H ∈ ℳ, H.card.choose (d - 1) ≤ k.choose (d - 1))
  by_cases hcaseA : ∃ H₁ ∈ ℳ, H₁.card = k - 1
  · obtain ⟨H₁, hH₁_mem, hH₁_card⟩ := hcaseA
    have hℳ_eq : ℳ = {H₁} := by
      ext H₂; simp only [Finset.mem_singleton]
      refine ⟨fun hH₂_mem ↦ ?_, fun h ↦ h ▸ hH₁_mem⟩
      by_contra hne
      rcases Finset.mem_filter.mp hH₁_mem with ⟨hH₁N_pow, hH₁max, _⟩
      rcases Finset.mem_filter.mp hH₂_mem with ⟨hH₂N_pow, hH₂max, hH₂_ge⟩
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hH₁N_pow)
      have hH₂_sub : H₂ ⊆ (H₂ ∩ H₁) ∪ (N \ H₁) := fun x hx ↦ by
        by_cases hx1 : x ∈ H₁
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hH₂N_pow hx, hx1⟩)
      have hcard2 := (Finset.card_le_card hH₂_sub).trans (Finset.card_union_le _ _)
      have hint_le := hinter_nat hH₂max hH₁max hne
      omega
    refine hsum_le_swap.trans ?_
    rw [hℳ_eq, Finset.sum_singleton, hH₁_card,
      sum_Icc_choose_div_choose_eq (by omega) (by omega),
      show k - (d + 1) + 1 = k - d by omega, show k - (k - 1) + 1 = 2 by omega]
    have hchoose_k1 : k.choose (k - 1) = k := by
      rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
        Nat.choose_one_right]
    have htwo_choose : 2 * (k - d).choose 2 = (k - d) * (k - d - 1) := by
      have h := Nat.choose_succ_right_eq (k - d) 1; rw [Nat.choose_one_right] at h; linarith
    have htwo_R : ((k - d).choose 2 : ℝ) = ((k : ℝ) - d) * ((k : ℝ) - d - 1) / 2 := by
      have hcast : (2 : ℝ) * ((k - d).choose 2 : ℝ) =
          (((k - d : ℕ) : ℝ)) * (((k - d - 1 : ℕ) : ℝ)) := by exact_mod_cast htwo_choose
      rw [Nat.cast_sub (by omega : d ≤ k), Nat.cast_sub (by omega : 1 ≤ k - d),
        Nat.cast_sub (by omega : d ≤ k), Nat.cast_one] at hcast
      linarith
    rw [hchoose_k1, htwo_R, div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k)]
    have hk_ge_R : (d : ℝ) * ((d : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    nlinarith
  · push Not at hcaseA
    have hterm_B : ∀ H ∈ ℳ,
        ∑ j ∈ Finset.Icc (d + 1) H.card, (H.card.choose j : ℝ) / (k.choose j : ℝ) ≤
          ((H.card.choose (d - 1) : ℝ) / (k.choose (d - 1) : ℝ)) * (((k : ℝ) - d - 1) / 3) := by
      intro H hH
      let h := H.card
      have hh_ge : d + 1 ≤ h := (Finset.mem_filter.mp hH).2.2
      have hh_le2 : h ≤ k - 2 := by have := hH_le_k1 H hH; have := hcaseA H hH; omega
      have hh_le : h ≤ k := by omega
      rw [sum_Icc_choose_div_choose_eq hh_ge hh_le, show k - (d + 1) + 1 = k - d by omega]
      have hd1_ratio : (h.choose (d - 1) : ℝ) / (k.choose (d - 1) : ℝ) =
          ((k - d + 1).choose (k - h) : ℝ) / (k.choose h : ℝ) := by
        have hkd_pos : (0 : ℝ) < (k.choose (d - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hkh_pos : (0 : ℝ) < (k.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh_le)
        have hmul := Nat.choose_mul (n := k) (k := h) (s := d - 1) (by omega)
        rw [show k - (d - 1) = k - d + 1 by omega,
          show h - (d - 1) = k - d + 1 - (k - h) by omega, Nat.choose_symm (by omega)] at hmul
        have hmulR : (k.choose h : ℝ) * (h.choose (d - 1) : ℝ) =
            (k.choose (d - 1) : ℝ) * ((k - d + 1).choose (k - h) : ℝ) := by exact_mod_cast hmul
        rw [div_eq_div_iff hkd_pos.ne' hkh_pos.ne']; linarith
      rw [hd1_ratio, show (((k - d + 1).choose (k - h) : ℝ) / (k.choose h : ℝ)) *
          (((k : ℝ) - d - 1) / 3) =
          (((k - d + 1).choose (k - h) : ℝ) * (((k : ℝ) - d - 1) / 3)) / (k.choose h : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hthree := three_mul_choose_le (A := k - d) (q := k - h) (by omega) (by omega)
      have hthreeR : (3 : ℝ) * ((k - d).choose (k - h + 1) : ℝ) ≤
          (((k - d - 1 : ℕ) : ℝ)) * ((k - d + 1).choose (k - h) : ℝ) := by exact_mod_cast hthree
      rw [Nat.cast_sub (by omega : 1 ≤ k - d), Nat.cast_sub (by omega : d ≤ k), Nat.cast_one]
        at hthreeR
      linarith
    have hk_ge_R : (d : ℝ) * ((d : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hd2_R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    exact (hsum_le_swap.trans (Finset.sum_le_sum hterm_B)).trans <| by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hd1_disj (by nlinarith)).trans (by nlinarith)

/-- Villányi's probabilistic edge-count lower bound: if $\delta(G) \ge d(d + 1)$, no vertex of $G$
is simplicial, and every two distinct maximal cliques in $G[N(v)]$ intersect in at most $d - 2$
vertices, then there exists a vertex ordering $\sigma$ for which $G_\sigma$ has at least $d|V|$
edges. -/
theorem exists_perm_card_edgeFinset_orderingSubgraph_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hmin : d * (d + 1) ≤ G.minDegree) (hnosimp : ∀ v : V, ¬ G.IsSimplicial v)
    (hinter : ∀ (v : V) ⦃H₁ H₂ : Finset V⦄,
      Maximal (fun H : Finset V ↦ H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set V)) H₁ →
      Maximal (fun H : Finset V ↦ H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set V)) H₂ →
      H₁ ≠ H₂ → ((H₁ ∩ H₂).card : ℤ) ≤ (d : ℤ) - 2) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      d * Fintype.card V ≤ #(orderingSubgraph G d σ).edgeFinset := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact ⟨Fintype.equivFin V, by rw [Fintype.card_eq_zero, mul_zero]; exact Nat.zero_le _⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd1
    · exact ⟨Fintype.equivFin V, by simp⟩
    · by_cases hd_eq1 : d = 1
      · subst hd_eq1
        let v₀ : V := Classical.arbitrary V
        let N := G.neighborFinset v₀
        have hdeg : 2 ≤ N.card := by
          have := G.minDegree_le_degree v₀; rw [← G.card_neighborFinset_eq_degree] at this
          dsimp only [N]; omega
        obtain ⟨x, hxN⟩ : N.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨H₁, _, hH₁⟩ := exists_maximal_clique_subset G
          (Finset.singleton_subset_iff.mpr hxN) (by simp : G.IsClique (({x} : Finset V) : Set V))
        have hnot_cl_N : ¬ G.IsClique (N : Set V) :=
          fun h ↦ hnosimp v₀ ((isSimplicial_iff_neighborFinset G v₀).mpr h)
        obtain ⟨y, hyN, hyH₁⟩ := Finset.not_subset.mp (fun hsub ↦
          hnot_cl_N ((Finset.Subset.antisymm hH₁.prop.1 hsub) ▸ hH₁.prop.2))
        obtain ⟨H₂, hyH₂, hH₂⟩ := exists_maximal_clique_subset G
          (Finset.singleton_subset_iff.mpr hyN) (by simp : G.IsClique (({y} : Finset V) : Set V))
        have hbad := hinter v₀ hH₁ hH₂
          (fun heq ↦ hyH₁ (heq ▸ hyH₂ (Finset.mem_singleton_self y)))
        have hnonneg : (0 : ℤ) ≤ ((H₁ ∩ H₂).card : ℤ) := Nat.cast_nonneg _
        omega
      · have hd2 : 2 ≤ d := by omega
        let σ₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
        let F : ℝ := (Fintype.card (Equiv.Perm V) : ℝ)
        have hF_pos : 0 < F := Nat.cast_pos.mpr Fintype.card_pos
        have hv_avg : ∀ v : V, F * (d : ℝ) ≤ ∑ π : Equiv.Perm V,
            ((chosenPrecedingNeighbors G d (π.trans σ₀) v).card : ℝ) := fun v ↦ by
          let N := G.neighborFinset v
          let k := N.card
          have hk_ge : d * (d + 1) ≤ k := by
            have := G.minDegree_le_degree v; rw [← G.card_neighborFinset_eq_degree] at this
            dsimp only [N, k]; omega
          have hdk : d + 1 ≤ k := by nlinarith
          have hsum_eq :
              ∑ π : Equiv.Perm V, ((chosenPrecedingNeighbors G d (π.trans σ₀) v).card : ℝ) =
                (F / (k + 1 : ℝ)) * ∑ j ∈ Finset.range (k + 1),
                  (∑ S ∈ N.powersetCard j, (precedingWeight G d S : ℝ)) / (k.choose j : ℝ) := by
            have hstep1 :
                ∑ π : Equiv.Perm V, ((chosenPrecedingNeighbors G d (π.trans σ₀) v).card : ℝ) =
                  ∑ j ∈ Finset.range (k + 1), ∑ S ∈ N.powersetCard j,
                    (#{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} : ℝ) *
                      (precedingWeight G d S : ℝ) := by
              simp_rw [card_chosenPrecedingNeighbors_eq_precedingWeight G hd1 _ v]
              have hpoint : ∀ π : Equiv.Perm V,
                  (precedingWeight G d (precedingNeighbors G (π.trans σ₀) v) : ℝ) =
                    ∑ j ∈ Finset.range (k + 1), ∑ S ∈ N.powersetCard j,
                      if precedingNeighbors G (π.trans σ₀) v = S then
                        (precedingWeight G d S : ℝ) else 0 := fun π ↦ by
                have hsub : precedingNeighbors G (π.trans σ₀) v ⊆ N :=
                  fun _ hw ↦ (Finset.mem_filter.mp hw).1
                have hlt : (precedingNeighbors G (π.trans σ₀) v).card < k + 1 :=
                  Nat.lt_succ_of_le (Finset.card_le_card hsub)
                have hinner_eq : ∀ j ∈ Finset.range (k + 1),
                    (∑ S ∈ N.powersetCard j,
                      if precedingNeighbors G (π.trans σ₀) v = S then
                        (precedingWeight G d S : ℝ) else 0) =
                      if (precedingNeighbors G (π.trans σ₀) v).card = j then
                        (precedingWeight G d (precedingNeighbors G (π.trans σ₀) v) : ℝ) else 0 :=
                  fun j _ ↦ by simp [Finset.mem_powersetCard, hsub]
                rw [Finset.sum_congr rfl hinner_eq]
                simp [Finset.mem_range, hlt]
              calc
                ∑ π : Equiv.Perm V, (precedingWeight G d (precedingNeighbors G (π.trans σ₀) v) : ℝ)
                  = ∑ j ∈ Finset.range (k + 1), ∑ S ∈ N.powersetCard j, ∑ π : Equiv.Perm V,
                      if precedingNeighbors G (π.trans σ₀) v = S then
                        (precedingWeight G d S : ℝ) else 0 := by
                    rw [Finset.sum_congr rfl fun π _ ↦ hpoint π, Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ j ∈ Finset.range (k + 1), ∑ S ∈ N.powersetCard j,
                      (#{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} : ℝ) *
                        (precedingWeight G d S : ℝ) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                        nsmul_eq_mul]
            rw [hstep1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hkj_pos : (0 : ℝ) < (k.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjk)
            have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
            have hterm : ∀ S ∈ N.powersetCard j,
                (#{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} : ℝ) *
                  (precedingWeight G d S : ℝ) =
                  (F / (k + 1 : ℝ)) * ((precedingWeight G d S : ℝ) / (k.choose j : ℝ)) := by
              intro S hS
              have hcnt : ((k + 1) * k.choose j) *
                  #{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} =
                  Fintype.card (Equiv.Perm V) :=
                mul_card_perm_precedingNeighbors_eq G σ₀ v hjk hS
              have hcntR : ((k + 1 : ℝ) * (k.choose j : ℝ)) *
                  (#{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} : ℝ) = F := by
                have := congrArg (Nat.cast (R := ℝ)) hcnt; push_cast at this; exact this
              have hcnt_div :
                  (#{π : Equiv.Perm V | precedingNeighbors G (π.trans σ₀) v = S} : ℝ) =
                    F / ((k + 1 : ℝ) * (k.choose j : ℝ)) := by
                rw [eq_div_iff (mul_ne_zero hk1_pos.ne' hkj_pos.ne'), mul_comm]; exact hcntR
              rw [hcnt_div]; field_simp
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_div]
          have hsplit_range : Finset.range (k + 1) =
              Finset.range (d + 1) ∪ Finset.Icc (d + 1) k := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj_range : Disjoint (Finset.range (d + 1)) (Finset.Icc (d + 1) k) :=
            Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
              simp only [Finset.mem_range, Finset.mem_Icc] at h₁ h₂; omega
          have hlow : ∑ j ∈ Finset.range (d + 1),
              (∑ S ∈ N.powersetCard j, (precedingWeight G d S : ℝ)) / (k.choose j : ℝ) =
              (d : ℝ) * (d + 1) / 2 := by
            have heq : ∀ j ∈ Finset.range (d + 1),
                (∑ S ∈ N.powersetCard j, (precedingWeight G d S : ℝ)) / (k.choose j : ℝ) =
                  (j : ℝ) := fun j hj ↦ by
              have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hkj_pos : (0 : ℝ) < (k.choose j : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              have hS_eq : ∀ S ∈ N.powersetCard j, (precedingWeight G d S : ℝ) = (j : ℝ) :=
                fun S hS ↦ by simp [precedingWeight, (Finset.mem_powersetCard.mp hS).2, hjd]
              rw [Finset.sum_congr rfl hS_eq, Finset.sum_const, Finset.card_powersetCard,
                nsmul_eq_mul, mul_div_cancel_left₀ _ hkj_pos.ne']
            rw [Finset.sum_congr rfl heq, sum_range_cast_eq d]
          have hhigh : ∑ j ∈ Finset.Icc (d + 1) k,
              (∑ S ∈ N.powersetCard j, (precedingWeight G d S : ℝ)) / (k.choose j : ℝ) =
              ((k : ℝ) - d) * (d + 1) - ∑ j ∈ Finset.Icc (d + 1) k,
                (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ) := by
            have heq : ∀ j ∈ Finset.Icc (d + 1) k,
                (∑ S ∈ N.powersetCard j, (precedingWeight G d S : ℝ)) / (k.choose j : ℝ) =
                  (d + 1 : ℝ) -
                    (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ) := by
              intro j hj
              rcases Finset.mem_Icc.mp hj with ⟨hdj, hjk⟩
              have hkj_pos : (0 : ℝ) < (k.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjk)
              have hS_eq : ∀ S ∈ N.powersetCard j,
                  (precedingWeight G d S : ℝ) =
                    (d + 1 : ℝ) - if isFinsetClique G S then 1 else 0 := fun S hS ↦ by
                have hnotle : ¬ S.card ≤ d := by
                  have := (Finset.mem_powersetCard.mp hS).2; omega
                rw [precedingWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hnotle]
                split_ifs <;> · push_cast; ring
              rw [Finset.sum_congr rfl hS_eq, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_powersetCard, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
                add_zero, Finset.sum_const, nsmul_one, sub_div,
                mul_div_cancel_left₀ _ hkj_pos.ne']
            rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_const,
              Nat.card_Icc, show k + 1 - (d + 1) = k - d by omega, nsmul_eq_mul,
              Nat.cast_sub (by omega : d ≤ k)]
          have hcl_bound : ∑ j ∈ Finset.Icc (d + 1) k,
              (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ) ≤
              (k : ℝ) - (d : ℝ) * (d + 3) / 2 :=
            clique_fraction_sum_le G hd2 v hk_ge (hnosimp v) (hinter v)
          rw [hsum_eq, hsplit_range, Finset.sum_union hdisj_range, hlow, hhigh]
          have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
          have hinner : ((k : ℝ) + 1) * (d : ℝ) ≤
              (d : ℝ) * (d + 1) / 2 + (((k : ℝ) - d) * (d + 1) -
                ∑ j ∈ Finset.Icc (d + 1) k,
                  (#((N.powersetCard j).filter (isFinsetClique G)) : ℝ) / (k.choose j : ℝ)) := by
            linarith
          exact (by field_simp : F * (d : ℝ) = (F / (k + 1 : ℝ)) * (((k : ℝ) + 1) * d)).trans_le
            (mul_le_mul_of_nonneg_left hinner (div_nonneg hF_pos.le hk1_pos.le))
        have htotal : F * ((d * Fintype.card V : ℕ) : ℝ) ≤
            ∑ π : Equiv.Perm V, (#(orderingSubgraph G d (π.trans σ₀)).edgeFinset : ℝ) := by
          calc
            F * ((d * Fintype.card V : ℕ) : ℝ) = ∑ _v : V, F * (d : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring
            _ ≤ ∑ v : V, ∑ π : Equiv.Perm V,
                  ((chosenPrecedingNeighbors G d (π.trans σ₀) v).card : ℝ) :=
                Finset.sum_le_sum fun v _ ↦ hv_avg v
            _ = ∑ π : Equiv.Perm V, (#(orderingSubgraph G d (π.trans σ₀)).edgeFinset : ℝ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun π _ ↦ ?_
                rw [card_edgeFinset_orderingSubgraph, Nat.cast_sum]
        by_contra hnone; push Not at hnone
        have hlt_sum :
            ∑ π : Equiv.Perm V, (#(orderingSubgraph G d (π.trans σ₀)).edgeFinset : ℝ) <
              ∑ _π : Equiv.Perm V, ((d * Fintype.card V : ℕ) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_univ 1⟩ fun π _ ↦ by
            exact_mod_cast hnone (π.trans σ₀)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt_sum; linarith

/-- Permutation specialization of `exists_perm_card_edgeFinset_orderingSubgraph_ge` on `Fin n`. -/
theorem exists_perm_card_edgeFinset_orderingSubgraphFin_ge {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ}
    (hmin : d * (d + 1) ≤ G.minDegree) (hnosimp : ∀ v : Fin n, ¬ G.IsSimplicial v)
    (hinter : ∀ (v : Fin n) ⦃H₁ H₂ : Finset (Fin n)⦄,
      Maximal (fun H : Finset (Fin n) ↦
        H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set (Fin n))) H₁ →
      Maximal (fun H : Finset (Fin n) ↦
        H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set (Fin n))) H₂ →
      H₁ ≠ H₂ → ((H₁ ∩ H₂).card : ℤ) ≤ (d : ℤ) - 2) :
    ∃ σ : Equiv.Perm (Fin n), d * n ≤ #(orderingSubgraphFin G d σ).edgeFinset := by
  obtain ⟨σ, hσ⟩ := exists_perm_card_edgeFinset_orderingSubgraph_ge G hmin hnosimp hinter
  let π : Equiv.Perm (Fin n) := σ.trans (finCongr (Fintype.card_fin n))
  refine ⟨π, ?_⟩
  have hπ_eq : π.trans (finCongr (Fintype.card_fin n).symm) = σ := Equiv.ext fun x ↦ by simp [π]
  have hcard : #(orderingSubgraphFin G d π).edgeFinset = #(orderingSubgraph G d σ).edgeFinset := by
    rw [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card, orderingSubgraphFin_def, hπ_eq,
      Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  rw [hcard]; simpa [Fintype.card_fin] using hσ

end OrderingSubgraphAvg

/-! ### 4. Simplicial vertices and large-clique completeness
(`\label{lem:simpvx}`, `\label{lem:largerigid}`) -/

section SimplicialAndLargeClique

private lemma isClique_insert_of_forall_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {v : V} (hS : G.IsClique (S : Set V)) (hv : ∀ u ∈ S, G.Adj v u) :
    G.IsClique ((insert v S : Finset V) : Set V) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact (hab rfl).elim
  · exact hv b hb'
  · exact (hv a ha').symm
  · exact hS ha' hb' hab

/-- Every nonempty $d$-closed graph with minimum degree at least $d(d + 1)$ contains a simplicial
vertex. -/
theorem exists_isSimplicialVertex_of_isRigidityClosed {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hclosed : IsRigidityClosed G d) (hmin : d * (d + 1) ≤ G.minDegree) :
    ∃ v : V, G.IsSimplicial v := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hle := SimpleGraph.rigidityRank_add_choose_le_of_le G (Nat.zero_le (Fintype.card V))
    have hrig0 : G.IsRigidGraph 0 :=
      (SimpleGraph.isRigidGraph_iff_rigidityRank (Nat.zero_le (Fintype.card V))).mpr (by omega)
    have htop : G = ⊤ := (isRigidityClosed_iff.mp hclosed).symm.trans
      ((isRigidGraph_iff_rigidityClosure_eq_top G 0).mp hrig0)
    exact ⟨Classical.arbitrary V, by rw [htop]; exact SimpleGraph.isSimplicial_top _⟩
  · by_contra hnosimp
    push Not at hnosimp
    let v₀ : V := Classical.arbitrary V
    have hdV : d ≤ Fintype.card V := by
      have h1 := G.minDegree_le_degree v₀
      have h2 := G.degree_lt_card_verts v₀
      have : d + 1 ≤ d * (d + 1) := by nlinarith
      omega
    have hinter : ∀ (v : V) ⦃H₁ H₂ : Finset V⦄,
        Maximal (fun H : Finset V ↦ H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set V)) H₁ →
        Maximal (fun H : Finset V ↦ H ⊆ G.neighborFinset v ∧ G.IsClique (H : Set V)) H₂ →
        H₁ ≠ H₂ → ((H₁ ∩ H₂).card : ℤ) ≤ (d : ℤ) - 2 := by
      intro v H₁ H₂ hH₁ hH₂ hne
      by_contra hgt
      have hvH₁ : v ∉ H₁ := fun hv ↦ G.notMem_neighborFinset_self v (hH₁.prop.1 hv)
      let K₁ : Finset V := insert v H₁
      let K₂ : Finset V := insert v H₂
      have hK₁_cl := isClique_insert_of_forall_adj G hH₁.prop.2
        (fun b hb ↦ (G.mem_neighborFinset v b).mp (hH₁.prop.1 hb))
      have hK₂_cl := isClique_insert_of_forall_adj G hH₂.prop.2
        (fun b hb ↦ (G.mem_neighborFinset v b).mp (hH₂.prop.1 hb))
      have hinter_eq : K₁ ∩ K₂ = insert v (H₁ ∩ H₂) := by
        ext x; simp only [K₁, K₂, Finset.mem_inter, Finset.mem_insert]; tauto
      have hv_not_int : v ∉ H₁ ∩ H₂ := fun h ↦ hvH₁ (Finset.mem_inter.mp h).1
      have hinter_ge : d ≤ (K₁ ∩ K₂).card := by
        rw [hinter_eq, Finset.card_insert_of_notMem hv_not_int]; omega
      have hcl_K := isClique_of_isRigidityClosed_induce_isRigidGraph hclosed
        (isRigidGraph_induce_union_cliques_of_inter_ge G hK₁_cl hK₂_cl hinter_ge)
      have hsub_K : ((H₁ ∪ H₂ : Finset V) : Set V) ⊆ ((K₁ ∪ K₂ : Finset V) : Set V) := fun x hx ↦
        (Finset.mem_union.mp hx).elim
          (fun hx1 ↦ Finset.mem_union_left _ (Finset.mem_insert_of_mem hx1))
          (fun hx2 ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem hx2))
      have hH_cl : G.IsClique ((H₁ ∪ H₂ : Finset V) : Set V) := hcl_K.subset hsub_K
      have hH_sub : H₁ ∪ H₂ ⊆ G.neighborFinset v := Finset.union_subset hH₁.prop.1 hH₂.prop.1
      have heq₁ := Finset.Subset.antisymm Finset.subset_union_left
        (hH₁.2 ⟨hH_sub, hH_cl⟩ Finset.subset_union_left)
      have heq₂ := Finset.Subset.antisymm Finset.subset_union_right
        (hH₂.2 ⟨hH_sub, hH_cl⟩ Finset.subset_union_right)
      exact hne (heq₁.trans heq₂.symm)
    obtain ⟨σ, hσ_ge⟩ := exists_perm_card_edgeFinset_orderingSubgraph_ge G hmin hnosimp hinter
    have hσ_le := card_edgeFinset_orderingSubgraph_le G hclosed hdV σ
    have hchoose_pos : 0 < (d + 1).choose 2 := Nat.choose_pos (by omega)
    have hmul_pos : 0 < d * Fintype.card V := Nat.mul_pos hd1 Fintype.card_pos
    omega

/-- Positive-dimension version of `exists_isSimplicialVertex_of_isRigidityClosed` without an
explicit `[Nonempty V]` hypothesis (since $d \ge 1$ and $\delta(G) \ge d(d + 1)$ force
$V \ne \emptyset$). -/
theorem exists_isSimplicialVertex_of_isRigidityClosed_of_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hclosed : IsRigidityClosed G d) (hmin : d * (d + 1) ≤ G.minDegree) :
    ∃ v : V, G.IsSimplicial v := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp only [SimpleGraph.minDegree, Finset.univ_eq_empty, Finset.image_empty, Finset.min_empty,
      WithTop.untopD_top] at hmin
    have : 2 ≤ d * (d + 1) := by nlinarith
    omega
  · exact exists_isSimplicialVertex_of_isRigidityClosed G hclosed hmin

/-- Large-clique completeness in $d$-closed graphs: if $G$ is $d$-closed with $\delta(G) \ge \delta$
and contains a clique of size at least $d + (|V| - 1 - \delta)$, then $G$ is complete. -/
theorem eq_top_of_isRigidityClosed_exists_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {δ : ℝ}
    (hclosed : IsRigidityClosed G d) (hmin : δ ≤ (G.minDegree : ℝ))
    (hclique : ∃ S₀ : Finset V, G.IsClique (S₀ : Set V) ∧
      (d : ℝ) + ((Fintype.card V : ℝ) - 1 - δ) ≤ (S₀.card : ℝ)) :
    G = ⊤ := by
  classical
  obtain ⟨S₀, hS₀_cl, hS₀_card⟩ := hclique
  obtain ⟨S, hS₀S, hSmax⟩ := exists_maximal_clique_subset G (Finset.subset_univ S₀) hS₀_cl
  have hS_card : (d : ℝ) + ((Fintype.card V : ℝ) - 1 - δ) ≤ (S.card : ℝ) :=
    hS₀_card.trans (by exact_mod_cast Finset.card_le_card hS₀S)
  by_cases hS_univ : S = Finset.univ
  · ext u w; simp only [SimpleGraph.top_adj]
    refine ⟨G.ne_of_adj, fun huw ↦ ?_⟩
    have hcl_univ : G.IsClique (Set.univ : Set V) := by simpa [hS_univ] using hSmax.prop.2
    exact hcl_univ (Set.mem_univ u) (Set.mem_univ w) huw
  · obtain ⟨v, hv_compl⟩ : (Sᶜ : Finset V).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hS_univ (Finset.ext fun x ↦ by
        have hx : x ∉ (Sᶜ : Finset V) := hemp ▸ Finset.notMem_empty x
        simpa using hx)
    have hvS : v ∉ S := Finset.mem_compl.mp hv_compl
    have _ : Nonempty V := ⟨v⟩
    have hv_deg_R : δ ≤ (G.degree v : ℝ) := hmin.trans (by exact_mod_cast G.minDegree_le_degree v)
    have hnat_ineq : d + Fintype.card V ≤ S.card + G.degree v + 1 := by
      have hR : ((d + Fintype.card V : ℕ) : ℝ) ≤ ((S.card + G.degree v + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    let NS : Finset V := S.filter (fun u ↦ G.Adj v u)
    have hneigh_sub : G.neighborFinset v ⊆ NS ∪ (Sᶜ.erase v) := fun u hu ↦ by
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      by_cases huS : u ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS, hadj⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_compl.mpr huS⟩)
    have hSc_card : (Sᶜ.erase v).card + 1 + S.card = Fintype.card V := by
      rw [Finset.card_erase_add_one hv_compl, Finset.card_compl]
      have := S.card_le_univ; omega
    have hdeg_le : G.degree v ≤ NS.card + (Sᶜ.erase v).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hneigh_sub).trans (Finset.card_union_le _ _)
    obtain ⟨U, hU_NS, hU_card⟩ := Finset.exists_subset_card_eq (by omega : d ≤ NS.card)
    have hU_S : U ⊆ S := hU_NS.trans (Finset.filter_subset _ S)
    have hU_cl : G.IsClique (U : Set V) := hSmax.prop.2.subset hU_S
    have hvU : v ∉ U := fun h ↦ hvS (hU_S h)
    have hv_adj_U : ∀ u ∈ U, G.Adj v u := fun u hu ↦ (Finset.mem_filter.mp (hU_NS hu)).2
    have hv_adj_S : ∀ w ∈ S, G.Adj v w := fun w hwS ↦ by
      by_cases hwU : w ∈ U
      · exact hv_adj_U w hwU
      · exact adj_of_isRigidityClosed_common_clique_neighbors hclosed hU_cl hU_card hvU hwU
          (fun h ↦ hvS (h ▸ hwS)) hv_adj_U
          (fun u hu ↦ hSmax.prop.2 hwS (hU_S hu) (fun h ↦ hwU (h ▸ hu)))
    have hins_cl := isClique_insert_of_forall_adj G hSmax.prop.2 hv_adj_S
    exact (hvS (hSmax.2 ⟨Finset.subset_univ _, hins_cl⟩
      (Finset.subset_insert v S) (Finset.mem_insert_self v S))).elim

/-- Integer-threshold specialization of `eq_top_of_isRigidityClosed_exists_clique` for natural
parameters $d, \delta \in \mathbb{N}$. -/
theorem eq_top_of_isRigidityClosed_exists_clique_nat {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d δ : ℕ}
    (hclosed : IsRigidityClosed G d) (hmin : δ ≤ G.minDegree)
    (hclique : ∃ S₀ : Finset V, G.IsClique (S₀ : Set V) ∧
      (d : ℤ) + ((Fintype.card V : ℤ) - 1 - (δ : ℤ)) ≤ (S₀.card : ℤ)) :
    G = ⊤ := by
  obtain ⟨S₀, hcl, hcard⟩ := hclique
  refine eq_top_of_isRigidityClosed_exists_clique (δ := (δ : ℝ)) G hclosed
    (by exact_mod_cast hmin) ⟨S₀, hcl, ?_⟩
  have hR : (((d : ℤ) + ((Fintype.card V : ℤ) - 1 - (δ : ℤ)) : ℤ) : ℝ) ≤ ((S₀.card : ℤ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hR; exact hR

end SimplicialAndLargeClique

/-! ### 5. Exact small-dimension minimum-degree rigidity (`\label{thm:exact}`) -/

section SmallDimensionMain

private lemma mul_succ_le_half_add_sub_one_of_le_sqrt {n d : ℕ} (hn : 2 ≤ n)
    (hd : (d : ℝ) ≤ (Real.sqrt (8 * (n : ℝ) - 15) - 1) / 4) :
    (d : ℝ) * ((d : ℝ) + 1) ≤ ((n : ℝ) + d) / 2 - 1 := by
  have hn_R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrad_nonneg : (0 : ℝ) ≤ 8 * (n : ℝ) - 15 := by linarith
  have h4d : 4 * (d : ℝ) + 1 ≤ Real.sqrt (8 * (n : ℝ) - 15) := by linarith
  have h4d_nonneg : (0 : ℝ) ≤ 4 * (d : ℝ) + 1 := by positivity
  have hsq : (4 * (d : ℝ) + 1) ^ 2 ≤ 8 * (n : ℝ) - 15 :=
    (by nlinarith : (4 * (d : ℝ) + 1) ^ 2 ≤ (Real.sqrt (8 * (n : ℝ) - 15)) ^ 2).trans_eq
      (Real.sq_sqrt hrad_nonneg)
  linarith

/-- Exact small-dimension Dirac-type rigidity theorem: for $|V| \ge 2$ and
$d \le (\sqrt{8|V| - 15} - 1) / 4$, every graph $G$ on $V$ with
$\delta(G) \ge (|V| + d)/2 - 1$ is $d$-rigid. -/
theorem isRigidGraph_of_minDegree_ge_small_dim {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hn : 2 ≤ Fintype.card V)
    (hd : (d : ℝ) ≤ (Real.sqrt (8 * (Fintype.card V : ℝ) - 15) - 1) / 4)
    (hmin : ((Fintype.card V : ℝ) + d) / 2 - 1 ≤ (G.minDegree : ℝ)) :
    G.IsRigidGraph d := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdd_R : ((d * (d + 1) : ℕ) : ℝ) ≤ (G.minDegree : ℝ) := by
    push_cast; exact (mul_succ_le_half_add_sub_one_of_le_sqrt hn hd).trans hmin
  have hdd : d * (d + 1) ≤ G.minDegree := by exact_mod_cast hdd_R
  let G' := rigidityClosure G d
  have hle_G' : G ≤ G' := le_rigidityClosure G d
  have hmin_le : G.minDegree ≤ G'.minDegree :=
    G'.le_minDegree_of_forall_le_degree G.minDegree fun u ↦ (G.minDegree_le_degree u).trans <| by
      rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦
        (G'.mem_neighborFinset u w).mpr (hle_G' ((G.mem_neighborFinset u w).mp hw))
  have hclosed_G' : IsRigidityClosed G' d := isRigidityClosed_rigidityClosure G d
  obtain ⟨v, hv_simp⟩ :=
    exists_isSimplicialVertex_of_isRigidityClosed G' hclosed_G' (hdd.trans hmin_le)
  let S : Finset V := insert v (G'.neighborFinset v)
  have hS_cl := isClique_insert_of_forall_adj G'
    ((isSimplicial_iff_neighborFinset G' v).mp hv_simp)
    (fun b hb ↦ (G'.mem_neighborFinset v b).mp hb)
  have hS_card : G'.minDegree + 1 ≤ S.card := by
    rw [Finset.card_insert_of_notMem (G'.notMem_neighborFinset_self v),
      G'.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (G'.minDegree_le_degree v) 1
  have hmin_G'_R : ((Fintype.card V : ℝ) + d) / 2 - 1 ≤ (G'.minDegree : ℝ) :=
    hmin.trans (by exact_mod_cast hmin_le)
  have hS_card_R :
      (d : ℝ) + ((Fintype.card V : ℝ) - 1 - (G'.minDegree : ℝ)) ≤ (S.card : ℝ) := by
    have hScast : ((G'.minDegree : ℝ) + 1) ≤ (S.card : ℝ) := by exact_mod_cast hS_card
    linarith
  exact (isRigidGraph_iff_rigidityClosure_eq_top G d).mpr
    (eq_top_of_isRigidityClosed_exists_clique G' hclosed_G' le_rfl ⟨S, hS_cl, hS_card_R⟩)

/-- In the small-dimension regime $n \ge 2$ and $d \le (\sqrt{8n - 15} - 1) / 4$, the conjectured
minimum-degree threshold equals the connectivity bound $(n + d) / 2 - 1$. -/
theorem max_minDegree_threshold_eq_of_small_dim {n d : ℕ} (hn : 2 ≤ n)
    (hd : (d : ℝ) ≤ (Real.sqrt (8 * (n : ℝ) - 15) - 1) / 4) :
    max (((n : ℝ) + d) / 2 - 1) (2 * (d : ℝ) - (d : ℝ) * (d + 1) / n) =
      ((n : ℝ) + d) / 2 - 1 := by
  refine max_eq_left ?_
  have hn_R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp; linarith
  · have hd1_R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hdd := mul_succ_le_half_add_sub_one_of_le_sqrt hn hd
    have hdiv_nonneg : (0 : ℝ) ≤ (d : ℝ) * (d + 1) / n := by positivity
    nlinarith

/-- Confirmation of `MinDegreeRigidityConjectureAt n d` in the small-dimension regime
$n \ge 2$, $d \le (\sqrt{8n - 15} - 1) / 4$. -/
theorem minDegreeRigidityConjectureAt_of_small_dim {n d : ℕ} (hn : 2 ≤ n)
    (hd : (d : ℝ) ≤ (Real.sqrt (8 * (n : ℝ) - 15) - 1) / 4) :
    MinDegreeRigidityConjectureAt n d := by
  intro V _ _ G _ hcard hmin
  exact isRigidGraph_of_minDegree_ge_small_dim G (hcard ▸ hn) (hcard ▸ hd)
    (hcard ▸ le_of_max_le_left hmin)

end SmallDimensionMain

end Papers.arxiv_2412_14364
