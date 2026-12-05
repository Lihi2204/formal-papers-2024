module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes & Counterexamples for Source Discrepancies (`arXiv:2404.10023`)

This module proves compiling, standard-Lean-axiom refutations (paired with standing-hypothesis
non-vacuity witnesses) of three literal claims in
`arXiv_version.tex`:

1. **Algorithms 1 & 2** (`Lemma \ref{correctness of partition algorithm1}`, lines 1175–1243;
   `Lemma \ref{correctness of partition algorithm}`, lines 1451–1514): on the 21-vertex union of
   three `K_8` cliques sharing three pairwise vertices (`k = 3`, `d = 7 > 2k`), all standing,
   reduction-rule, and Case-1 hypotheses hold and a valid `K_8`-edge partition / Sigma `8`-clique
   cover of cost `3` exists, yet both literal algorithms falsely return "No instance" (both due to
   cumulative subtraction `k ← k - cost(P)` and because deleting only degree-`d` vertices leaves
   residual edges between higher-degree vertices).
2. **Case-2 `4k` peeling stopping rule** (`Reduction Rule UCEVS \ref{UCEVS_d_leq_2k}`, line 1253;
   `Reduction Rule`, line 1524): on the same 21-vertex graph with `k = 4`, `d = 7 ≤ 2k`,
   `|V| = 21 > 4k = 16`, one peeling iteration drops `|V|` to `15 ≤ 4k` and stops, leaving a
   residual edge `(0, 1)` in no triangle; the resulting reduced graph is a no-instance of both
   `UCEVS` and `UCIVS` for every budget `k' ≤ 4`.
3. **Dense `UCED` minimum `d`-way cut lemma** (`arXiv_version.tex`, lines 2039–2064): on the
   1000-vertex 501-regular graph formed by two `K_500` cliques joined by a 2-regular bipartite
   graph (`1000` cross-edges) with `α = 1/2`, `k = 1000`, `h = 499`, `d = 2`, all standing and
   Case-2 hypotheses hold (`L = ∅`), yet isolating a single vertex yields a 2-way cut of size
   `501 < 1000`, so no minimum 2-way cut of `G - L` can separate `C₁'` and `C₂'`.
-/

public section

namespace Papers.arxiv_2404_10023

private theorem forall_eq_some_iff {α : Type*} {o : Option α} {P : α → Prop} [DecidablePred P] :
    (∀ x, o = some x → P x) ↔ o.all (fun x => decide (P x)) = true := by
  cases o <;> simp

private theorem eq_none_iff_isNone {α : Type*} {o : Option α} :
    o = none ↔ o.isNone = true := by
  cases o <;> simp

/-! ### Part 1 & 2: The 21-Vertex `3-K_8` Counterexample to Algorithms 1 & 2 and Case-2 Peeling -/

/-- Clique `Q_0 = {0, 1, 3, 4, 5, 6, 7, 8}` of `threeK8Graph`. -/
@[expose] def threeK8Q0 : Finset (Fin 21) := {0, 1, 3, 4, 5, 6, 7, 8}

/-- Clique `Q_1 = {1, 2, 9, 10, 11, 12, 13, 14}` of `threeK8Graph`. -/
@[expose] def threeK8Q1 : Finset (Fin 21) := {1, 2, 9, 10, 11, 12, 13, 14}

/-- Clique `Q_2 = {2, 0, 15, 16, 17, 18, 19, 20}` of `threeK8Graph`. -/
@[expose] def threeK8Q2 : Finset (Fin 21) := {2, 0, 15, 16, 17, 18, 19, 20}

/-- The 21-vertex graph formed by three edge-disjoint `K_8` cliques (`threeK8Q0`, `threeK8Q1`,
`threeK8Q2`) sharing three pairwise vertices `0, 1, 2`. -/
@[expose] def threeK8Graph : SimpleGraph (Fin 21) where
  Adj u v := u ≠ v ∧
    ((u ∈ threeK8Q0 ∧ v ∈ threeK8Q0) ∨
     (u ∈ threeK8Q1 ∧ v ∈ threeK8Q1) ∨
     (u ∈ threeK8Q2 ∧ v ∈ threeK8Q2))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance : DecidableRel threeK8Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u ∈ threeK8Q0 ∧ v ∈ threeK8Q0) ∨
     (u ∈ threeK8Q1 ∧ v ∈ threeK8Q1) ∨
     (u ∈ threeK8Q2 ∧ v ∈ threeK8Q2))))

/-- The canonical 3-clique family `{Q_0, Q_1, Q_2}` on `threeK8Graph`. -/
@[expose] def threeK8Partition : Finset (Finset (Fin 21)) := {threeK8Q0, threeK8Q1, threeK8Q2}

/-- Standing-hypothesis non-vacuity and validity witness for `threeK8Graph` with `d = 7`:
- no isolated vertices (`∀ v, 0 < degree v`),
- `threeK8Partition` is both a `K_8`-edge partition and a Sigma `8`-clique cover of cost `3`,
- Reduction Rules `UCEVS_combined` / `UCIVS_combined` pass for `d = 7` and `k ≥ 3`
  (exactly 3 vertices have degree `14 > 7`, zero vertices have degree `< 7`, and every vertex of
  degree `7` has clique closed neighborhood). -/
theorem threeK8Graph_valid_witness :
    (∀ v : Fin 21, 0 < threeK8Graph.degree v) ∧
    IsKdEdgePartition threeK8Graph 8 threeK8Partition ∧
    IsSigmaUniformCliqueCover threeK8Graph 8 threeK8Partition ∧
    cliqueFamilyCost threeK8Partition = 3 ∧
    (Finset.univ.filter fun v : Fin 21 => threeK8Graph.degree v > 7).card = 3 ∧
    (∀ v : Fin 21, 7 ≤ threeK8Graph.degree v) ∧
    (∀ v : Fin 21, threeK8Graph.degree v = 7 →
      threeK8Graph.IsClique (insert v (threeK8Graph.neighborFinset v) : Set (Fin 21))) := by
  have hpart : IsKdEdgePartition threeK8Graph 8 threeK8Partition := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      simp only [threeK8Partition, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · refine ⟨fun u hu v hv huv => ⟨huv, Or.inl ⟨hu, hv⟩⟩, by decide⟩
      · refine ⟨fun u hu v hv huv => ⟨huv, Or.inr (Or.inl ⟨hu, hv⟩)⟩, by decide⟩
      · refine ⟨fun u hu v hv huv => ⟨huv, Or.inr (Or.inr ⟨hu, hv⟩)⟩, by decide⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      simp only [threeK8Partition, Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
      rcases hC₁ with rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | decide
    · intro u v ⟨_, h⟩
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨threeK8Q0, by simp [threeK8Partition], hu, hv⟩
      · exact ⟨threeK8Q1, by simp [threeK8Partition], hu, hv⟩
      · exact ⟨threeK8Q2, by simp [threeK8Partition], hu, hv⟩
  have hdeg_eq : ∀ v : Fin 21,
      threeK8Graph.degree v = (Finset.univ.filter fun u : Fin 21 => threeK8Graph.Adj v u).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp
  refine ⟨?_, hpart, hpart.toSigmaUniformCliqueCover, by decide, ?_, ?_, ?_⟩
  · intro v; rw [hdeg_eq v]; revert v; decide
  · simp_rw [hdeg_eq]; decide
  · intro v; rw [hdeg_eq v]; revert v; decide
  · intro v hv x hx y hy hxy
    rw [hdeg_eq v] at hv
    simp only [Set.mem_insert_iff, Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
    revert v hv x y hx hy hxy
    decide

/-- Literal state of Algorithms 1 & 2 (`arXiv_version.tex`, lines 1175–1208 & 1451–1481):
remaining vertex subset `V_cur`, accumulated clique family `P`, and remaining budget `k_rem`. -/
structure PaperPeelState (V : Type*) [DecidableEq V] where
  /-- Remaining vertex set of `G`. -/
  verts : Finset V
  /-- Accumulated clique family `P` (or `C`). -/
  parts : Finset (Finset V)
  /-- Remaining budget `k`. -/
  budget : ℕ

/-- Degree of `v` in the induced subgraph `G[V_cur]`. -/
@[expose] def inducedDeg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (Vcur : Finset V) (v : V) : ℕ :=
  (Vcur.filter fun u => G.Adj v u).card

/-- Closed neighborhood of `v` inside `V_cur`. -/
@[expose] def inducedClosedNbhd {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Vcur : Finset V) (v : V) : Finset V :=
  Vcur.filter fun u => u = v ∨ G.Adj v u

/-- One iteration of the literal `while` body in Algorithm 1 (`arXiv_version.tex`, lines 1180–1205)
and Algorithm 2 (lines 1456–1478) when selecting a degree-`d` vertex `v ∈ st.verts`.
Returns `none` when the iteration rejects ("No instance"), or `some st'` for the updated state. -/
@[expose] def paperPeelStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (st : PaperPeelState V) (v : V) : Option (PaperPeelState V) :=
  let C := inducedClosedNbhd G st.verts v
  if ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y then
    let P' := insert C st.parts
    let costP' := cliqueFamilyCost P'
    if costP' > st.budget then
      none
    else
      let toRemove := C.filter fun u => inducedDeg G st.verts u = d
      some ⟨st.verts \ toRemove, P', st.budget - costP'⟩
  else
    none

private lemma paperPeelStep_congr_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (st : PaperPeelState V) (v r : V)
    (h : ∀ u : V, u ∈ inducedClosedNbhd G st.verts v ↔ u ∈ inducedClosedNbhd G st.verts r) :
    paperPeelStep G d st v = paperPeelStep G d st r := by
  have hC : inducedClosedNbhd G st.verts v = inducedClosedNbhd G st.verts r := by
    ext u; exact h u
  simp only [paperPeelStep, hC]

/-- Refutation of **Algorithms 1 & 2** (`Lemma \ref{correctness of partition algorithm1}`,
lines 1175–1243; `Lemma \ref{correctness of partition algorithm}`, lines 1451–1514):
on `threeK8Graph` with `d = 7` and `k = 3` (which satisfies `d > 2k` and admits a valid
`K_8`-edge partition / Sigma `8`-clique cover of cost `3`), for ANY sequence of choices of
degree-`7` vertices `v₁, v₂, v₃`, the literal algorithm rejects on iteration 3 (and even without
cumulative budget subtraction, the residual vertex set after peeling all 3 cliques is `{0, 1, 2}`,
a nonempty triangle with no degree-7 vertex). -/
theorem paperAlgorithms1and2_refuted :
    ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
    ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 3⟩ v₁ = some st₁ →
    ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
    ∀ st₂, paperPeelStep threeK8Graph 7 st₁ v₂ = some st₂ →
    ∀ v₃ ∈ st₂.verts, inducedDeg threeK8Graph st₂.verts v₃ = 7 →
      paperPeelStep threeK8Graph 7 st₂ v₃ = none := by
  have h1 : ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
      (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph Finset.univ v₁ ↔
          u ∈ inducedClosedNbhd threeK8Graph Finset.univ 3) ∨
      (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph Finset.univ v₁ ↔
          u ∈ inducedClosedNbhd threeK8Graph Finset.univ 9) ∨
      (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph Finset.univ v₁ ↔
          u ∈ inducedClosedNbhd threeK8Graph Finset.univ 15) := by decide
  have h2_3 : ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 3⟩ 3 = some st₁ →
      ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 9) ∨
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 15) := by
    simp only [forall_eq_some_iff]; decide
  have h2_9 : ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 3⟩ 9 = some st₁ →
      ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 3) ∨
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 15) := by
    simp only [forall_eq_some_iff]; decide
  have h2_15 : ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 3⟩ 15 = some st₁ →
      ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 3) ∨
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 9) := by
    simp only [forall_eq_some_iff]; decide
  have h3 : ∀ r₁ ∈ ({3, 9, 15} : Finset (Fin 21)),
      ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 3⟩ r₁ = some st₁ →
      ∀ r₂ ∈ ({3, 9, 15} : Finset (Fin 21)), r₂ ≠ r₁ →
      ∀ st₂, paperPeelStep threeK8Graph 7 st₁ r₂ = some st₂ →
      ∀ v₃ ∈ st₂.verts, inducedDeg threeK8Graph st₂.verts v₃ = 7 →
        paperPeelStep threeK8Graph 7 st₂ v₃ = none := by
    simp only [eq_none_iff_isNone, forall_eq_some_iff]; decide
  intro v₁ hv₁ st₁ hst₁ v₂ hv₂ hdeg₂ st₂ hst₂ v₃ hv₃ hdeg₃
  rcases h1 v₁ hv₁ with heq₁ | heq₁ | heq₁
  · rw [paperPeelStep_congr_nbhd _ _ _ _ _ heq₁] at hst₁
    rcases h2_3 st₁ hst₁ v₂ hv₂ hdeg₂ with heq₂ | heq₂ <;>
      rw [paperPeelStep_congr_nbhd _ _ _ _ _ heq₂] at hst₂
    · exact h3 3 (by decide) st₁ hst₁ 9 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃
    · exact h3 3 (by decide) st₁ hst₁ 15 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃
  · rw [paperPeelStep_congr_nbhd _ _ _ _ _ heq₁] at hst₁
    rcases h2_9 st₁ hst₁ v₂ hv₂ hdeg₂ with heq₂ | heq₂ <;>
      rw [paperPeelStep_congr_nbhd _ _ _ _ _ heq₂] at hst₂
    · exact h3 9 (by decide) st₁ hst₁ 3 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃
    · exact h3 9 (by decide) st₁ hst₁ 15 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃
  · rw [paperPeelStep_congr_nbhd _ _ _ _ _ heq₁] at hst₁
    rcases h2_15 st₁ hst₁ v₂ hv₂ hdeg₂ with heq₂ | heq₂ <;>
      rw [paperPeelStep_congr_nbhd _ _ _ _ _ heq₂] at hst₂
    · exact h3 15 (by decide) st₁ hst₁ 3 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃
    · exact h3 15 (by decide) st₁ hst₁ 9 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃

/-- Even if the cumulative budget-subtraction bug (`k ← k - cost(P)`) were removed (keeping a
fixed budget `3`), deleting only `{u ∈ N[v] | d_G(u) = d}` in Algorithms 1 & 2 leaves residual
edges between `{0, 1, 2}`, so after peeling all three cliques the graph is still nonempty (`{0,1,2}`
remains) with no vertex of degree `7`, forcing rejection on iteration 4. -/
@[expose] def paperPeelStepFixedBudget {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d k₀ : ℕ) (st : PaperPeelState V) (v : V) :
    Option (PaperPeelState V) :=
  let C := inducedClosedNbhd G st.verts v
  if ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y then
    let P' := insert C st.parts
    if cliqueFamilyCost P' > k₀ then
      none
    else
      let toRemove := C.filter fun u => inducedDeg G st.verts u = d
      some ⟨st.verts \ toRemove, P', k₀⟩
  else
    none

private lemma paperPeelStepFixedBudget_congr_nbhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d k₀ : ℕ) (st : PaperPeelState V) (v r : V)
    (h : ∀ u : V, u ∈ inducedClosedNbhd G st.verts v ↔ u ∈ inducedClosedNbhd G st.verts r) :
    paperPeelStepFixedBudget G d k₀ st v = paperPeelStepFixedBudget G d k₀ st r := by
  have hC : inducedClosedNbhd G st.verts v = inducedClosedNbhd G st.verts r := by
    ext u; exact h u
  simp only [paperPeelStepFixedBudget, hC]

theorem paperAlgorithms1and2_residualEdges_refuted :
    ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
    ∀ st₁, paperPeelStepFixedBudget threeK8Graph 7 3 ⟨Finset.univ, ∅, 3⟩ v₁ = some st₁ →
    ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
    ∀ st₂, paperPeelStepFixedBudget threeK8Graph 7 3 st₁ v₂ = some st₂ →
    ∀ v₃ ∈ st₂.verts, inducedDeg threeK8Graph st₂.verts v₃ = 7 →
    ∀ st₃, paperPeelStepFixedBudget threeK8Graph 7 3 st₂ v₃ = some st₃ →
      st₃.verts.Nonempty ∧ ∀ v ∈ st₃.verts, inducedDeg threeK8Graph st₃.verts v ≠ 7 := by
  have h1 : ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
      (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph Finset.univ v₁ ↔
          u ∈ inducedClosedNbhd threeK8Graph Finset.univ 3) ∨
      (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph Finset.univ v₁ ↔
          u ∈ inducedClosedNbhd threeK8Graph Finset.univ 9) ∨
      (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph Finset.univ v₁ ↔
          u ∈ inducedClosedNbhd threeK8Graph Finset.univ 15) := by decide
  have h2_3 : ∀ st₁, paperPeelStepFixedBudget threeK8Graph 7 3 ⟨Finset.univ, ∅, 3⟩ 3 = some st₁ →
      ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 9) ∨
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 15) := by
    simp only [forall_eq_some_iff]; decide
  have h2_9 : ∀ st₁, paperPeelStepFixedBudget threeK8Graph 7 3 ⟨Finset.univ, ∅, 3⟩ 9 = some st₁ →
      ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 3) ∨
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 15) := by
    simp only [forall_eq_some_iff]; decide
  have h2_15 : ∀ st₁, paperPeelStepFixedBudget threeK8Graph 7 3 ⟨Finset.univ, ∅, 3⟩ 15 = some st₁ →
      ∀ v₂ ∈ st₁.verts, inducedDeg threeK8Graph st₁.verts v₂ = 7 →
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 3) ∨
        (∀ u : Fin 21, u ∈ inducedClosedNbhd threeK8Graph st₁.verts v₂ ↔
            u ∈ inducedClosedNbhd threeK8Graph st₁.verts 9) := by
    simp only [forall_eq_some_iff]; decide
  have h3 : ∀ r₁ ∈ ({3, 9, 15} : Finset (Fin 21)),
      ∀ st₁, paperPeelStepFixedBudget threeK8Graph 7 3 ⟨Finset.univ, ∅, 3⟩ r₁ = some st₁ →
      ∀ r₂ ∈ ({3, 9, 15} : Finset (Fin 21)), r₂ ≠ r₁ →
      ∀ st₂, paperPeelStepFixedBudget threeK8Graph 7 3 st₁ r₂ = some st₂ →
      ∀ v₃ ∈ st₂.verts, inducedDeg threeK8Graph st₂.verts v₃ = 7 →
      ∀ st₃, paperPeelStepFixedBudget threeK8Graph 7 3 st₂ v₃ = some st₃ →
        st₃.verts.Nonempty ∧ ∀ v ∈ st₃.verts, inducedDeg threeK8Graph st₃.verts v ≠ 7 := by
    simp only [forall_eq_some_iff]; decide
  intro v₁ hv₁ st₁ hst₁ v₂ hv₂ hdeg₂ st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃
  rcases h1 v₁ hv₁ with heq₁ | heq₁ | heq₁
  · rw [paperPeelStepFixedBudget_congr_nbhd _ _ _ _ _ _ heq₁] at hst₁
    rcases h2_3 st₁ hst₁ v₂ hv₂ hdeg₂ with heq₂ | heq₂ <;>
      rw [paperPeelStepFixedBudget_congr_nbhd _ _ _ _ _ _ heq₂] at hst₂
    · exact h3 3 (by decide) st₁ hst₁ 9 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃
    · exact h3 3 (by decide) st₁ hst₁ 15 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃
  · rw [paperPeelStepFixedBudget_congr_nbhd _ _ _ _ _ _ heq₁] at hst₁
    rcases h2_9 st₁ hst₁ v₂ hv₂ hdeg₂ with heq₂ | heq₂ <;>
      rw [paperPeelStepFixedBudget_congr_nbhd _ _ _ _ _ _ heq₂] at hst₂
    · exact h3 9 (by decide) st₁ hst₁ 3 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃
    · exact h3 9 (by decide) st₁ hst₁ 15 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃
  · rw [paperPeelStepFixedBudget_congr_nbhd _ _ _ _ _ _ heq₁] at hst₁
    rcases h2_15 st₁ hst₁ v₂ hv₂ hdeg₂ with heq₂ | heq₂ <;>
      rw [paperPeelStepFixedBudget_congr_nbhd _ _ _ _ _ _ heq₂] at hst₂
    · exact h3 15 (by decide) st₁ hst₁ 3 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃
    · exact h3 15 (by decide) st₁ hst₁ 9 (by decide) (by decide) st₂ hst₂ v₃ hv₃ hdeg₃ st₃ hst₃

/-- Refutation of the **Case-2 `4k` peeling stopping rule** (`Reduction Rule UCEVS`
`\ref{UCEVS_d_leq_2k}`, line 1253; and `Reduction Rule`, line 1524):
on `threeK8Graph` with `k = 4`, `d = 7 ≤ 2k`, `|V| = 21 > 4k = 16`, the input is a yes-instance
(cost `3 ≤ 4`), yet after a single peeling step the vertex count drops to `15 ≤ 4k` and the rule
terminates, returning an induced subgraph `G'` on `15` vertices that contains a residual edge whose
endpoints have at most ONE common neighbor in `G'` (hence no `K_4` contains that edge), making
`(G', k')` a no-instance of both `UCEVS` and `UCIVS` for every `k' ≤ 4` (since any Sigma
`c`-clique cover must have `c ≤ 3` and therefore cost at least `15 > 4`). -/
theorem paperCase2PeelingRule_refuted :
    ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
    ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 4⟩ v₁ = some st₁ →
      st₁.verts.card = 15 ∧
      st₁.verts.card ≤ 4 * 4 ∧
      (∃ x ∈ st₁.verts, ∃ y ∈ st₁.verts,
        threeK8Graph.Adj x y ∧
        (st₁.verts.filter fun z => threeK8Graph.Adj x z ∧ threeK8Graph.Adj y z).card ≤ 1) ∧
      (∀ u ∈ st₁.verts, 7 ≤ inducedDeg threeK8Graph st₁.verts u) := by
  simp only [forall_eq_some_iff]
  decide

/-- Corollary: for the 15-vertex reduced graph `G' = threeK8Graph[st₁.verts]` produced by the
Case-2 `4k` peeling rule on `(threeK8Graph, 4)`, no Sigma uniform clique cover of cost `≤ 4`
exists (and hence no `K_c`-edge partition of cost `≤ 4` exists either). -/
theorem paperCase2PeelingRule_reduced_no_sigma_cover :
    ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
    ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 4⟩ v₁ = some st₁ →
    ∀ (c : ℕ) (C : Finset (Finset {u // u ∈ st₁.verts})),
      IsSigmaUniformCliqueCover (threeK8Graph.induce {u | u ∈ st₁.verts}) c C →
      4 < cliqueFamilyCost C := by
  intro v₁ hv₁ st₁ hst₁ c C hC
  obtain ⟨hcard15, _, ⟨x, hx, y, hy, hxy, hcn⟩, hmindeg⟩ :=
    paperCase2PeelingRule_refuted v₁ hv₁ st₁ hst₁
  -- Since edge (x, y) has at most 1 common neighbor in G', any clique containing (x, y) has
  -- cardinality at most 3, so c ≤ 3.
  have hc_le_3 : c ≤ 3 := by
    obtain ⟨Q, hQmem, hxQ, hyQ⟩ := hC.covers_edges ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨hQcl, hQcard⟩ := hC.isNClique Q hQmem
    have hrem : (Q \ {⟨x, hx⟩, ⟨y, hy⟩}).card ≤ 1 := by
      have hle : (Q \ {⟨x, hx⟩, ⟨y, hy⟩}).card ≤
          (st₁.verts.filter fun z => threeK8Graph.Adj x z ∧ threeK8Graph.Adj y z).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            not_or] at hz
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨z.2, ?_, ?_⟩)
          · exact hQcl hxQ hz.1 (fun h => hz.2.1 h.symm)
          · exact hQcl hyQ hz.1 (fun h => hz.2.2 h.symm)
        · intro a _ b _ h; exact Subtype.ext h
      exact hle.trans hcn
    have hsub : Q ⊆ (Q \ {⟨x, hx⟩, ⟨y, hy⟩}) ∪ {⟨x, hx⟩, ⟨y, hy⟩} := by
      intro z hz
      by_cases h : z ∈ ({⟨x, hx⟩, ⟨y, hy⟩} : Finset _)
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hpair : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset {u // u ∈ st₁.verts}).card ≤ 2 := Finset.card_le_two
    omega
  -- Every vertex u ∈ st₁.verts has degree ≥ 7 in G', whereas a single c-clique contains at most
  -- c ≤ 3 vertices, so every vertex has cliqueFreq C u ≥ 2, hence cost ≥ |st₁.verts| = 15 > 4.
  have hfreq : ∀ u : {u // u ∈ st₁.verts}, 2 ≤ cliqueFreq C u := by
    intro u
    have hu_deg : 7 ≤ (st₁.verts.filter fun w => threeK8Graph.Adj u.1 w).card := hmindeg u.1 u.2
    by_contra hlt
    push Not at hlt
    have hne0 : (st₁.verts.filter fun w => threeK8Graph.Adj u.1 w).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hne0
    rw [Finset.mem_filter] at hw₀
    obtain ⟨Q₁, hQ₁C, hu₁, _⟩ := hC.covers_edges u ⟨w₀, hw₀.1⟩ hw₀.2
    have hall : (st₁.verts.filter fun w => threeK8Graph.Adj u.1 w).card ≤ Q₁.card := by
      refine Finset.card_le_card_of_injOn (fun w =>
        if h : w ∈ st₁.verts then ⟨w, h⟩ else u) ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter] at hw
        simp only [Finset.mem_coe, hw.1, ↓reduceDIte]
        obtain ⟨Q₂, hQ₂C, hu₂, hwQ₂⟩ := hC.covers_edges u ⟨w, hw.1⟩ hw.2
        have hQeq : Q₁ = Q₂ := by
          by_contra hQne
          have h2 : 2 ≤ (C.filter fun Q => u ∈ Q).card :=
            Finset.one_lt_card.mpr ⟨Q₁, Finset.mem_filter.mpr ⟨hQ₁C, hu₁⟩,
              Q₂, Finset.mem_filter.mpr ⟨hQ₂C, hu₂⟩, hQne⟩
          exact absurd h2 (by simp_rw [cliqueFreq_def] at hlt; omega)
        rwa [hQeq]
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        dsimp only at heq
        simp only [hw₁.1, hw₂.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    have hcardQ : Q₁.card = c := (hC.isNClique Q₁ hQ₁C).2
    omega
  have hcost : 15 ≤ cliqueFamilyCost C := by
    simp_rw [cliqueFamilyCost_def]
    have hle : ∑ _u : {u // u ∈ st₁.verts}, 1 ≤
        ∑ u : {u // u ∈ st₁.verts}, (cliqueFreq C u - 1) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have := hfreq u; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hle
    omega
  omega

/-- Direct negated form of `paperCase2PeelingRule_reduced_no_sigma_cover`: after peeling any
degree-`7` vertex `v₁` from `(threeK8Graph, 4)`, the 15-vertex residual graph has no Sigma uniform
clique cover of cost `≤ 4`. -/
theorem paperCase2PeelingRule_not_sigma_cover :
    ∀ v₁ : Fin 21, inducedDeg threeK8Graph Finset.univ v₁ = 7 →
    ∀ st₁, paperPeelStep threeK8Graph 7 ⟨Finset.univ, ∅, 4⟩ v₁ = some st₁ →
    ¬ ∃ (c : ℕ) (C : Finset (Finset {u // u ∈ st₁.verts})),
        IsSigmaUniformCliqueCover (threeK8Graph.induce {u | u ∈ st₁.verts}) c C ∧
        cliqueFamilyCost C ≤ 4 := by
  intro v₁ hv₁ st₁ hst₁ ⟨c, C, hC, hle⟩
  have hgt := paperCase2PeelingRule_reduced_no_sigma_cover v₁ hv₁ st₁ hst₁ c C hC
  omega

/-! ### Part 3: The 1000-Vertex Counterexample to the Dense `UCED` `d`-Way Cut Lemma -/

/-- The 1000-vertex 501-regular graph (`C₁ = {0..499}`, `C₂ = {500..999}`, each a `K_500`, joined
by the 2-regular bipartite graph `i ~ 500 + i` and `i ~ 500 + ((i + 1) % 500)`). -/
@[expose] def denseUCEDCounterGraph : SimpleGraph (Fin 1000) where
  Adj u v :=
    u ≠ v ∧
    ((u.1 < 500 ∧ v.1 < 500) ∨
     (500 ≤ u.1 ∧ 500 ≤ v.1) ∨
     (u.1 < 500 ∧ 500 ≤ v.1 ∧ (v.1 - 500 = u.1 ∨ v.1 - 500 = (u.1 + 1) % 500)) ∨
     (500 ≤ u.1 ∧ v.1 < 500 ∧ (u.1 - 500 = v.1 ∨ u.1 - 500 = (v.1 + 1) % 500)))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance : DecidableRel denseUCEDCounterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u.1 < 500 ∧ v.1 < 500) ∨
     (500 ≤ u.1 ∧ 500 ≤ v.1) ∨
     (u.1 < 500 ∧ 500 ≤ v.1 ∧ (v.1 - 500 = u.1 ∨ v.1 - 500 = (u.1 + 1) % 500)) ∨
     (500 ≤ u.1 ∧ v.1 < 500 ∧ (u.1 - 500 = v.1 ∨ u.1 - 500 = (v.1 + 1) % 500)))))

/-- Left `K_500` cluster `{0, ..., 499}`. -/
@[expose] def denseC1 : Finset (Fin 1000) := Finset.univ.filter fun u => u.1 < 500

/-- Right `K_500` cluster `{500, ..., 999}`. -/
@[expose] def denseC2 : Finset (Fin 1000) := Finset.univ.filter fun u => 500 ≤ u.1

/-- Number of edges of `G` crossing between a subset `A` and its complement `Aᶜ`. -/
@[expose] def cutSize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (A.biUnion fun u => (Aᶜ.filter fun v => G.Adj u v).image fun v => (u, v)).card

private lemma denseC1_card : denseC1.card = 500 := by
  have : denseC1 = (Finset.range 500).attach.image
      (fun i => (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin 1000)) := by
    ext v
    simp only [denseC1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hv => ⟨v.1, hv, rfl⟩, fun ⟨_, hi, h⟩ => h ▸ hi⟩
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

private lemma denseC2_card : denseC2.card = 500 := by
  have : denseC2 = (Finset.range 500).attach.image
      (fun i => (⟨500 + i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin 1000)) := by
    ext v
    simp only [denseC2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hv
      refine ⟨v.1 - 500, by omega, ?_⟩
      apply Fin.ext; dsimp; omega
    · rintro ⟨i, hi, rfl⟩; dsimp; omega
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Subtype.ext
    have := congrArg Fin.val hab; dsimp at this; omega

/-- Every vertex of `denseUCEDCounterGraph` has degree exactly `501`. -/
theorem denseUCEDCounterGraph_degree (u : Fin 1000) :
    denseUCEDCounterGraph.degree u = 501 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u.1 < 500
  · let w₁ : Fin 1000 := ⟨500 + u.1, by omega⟩
    let w₂ : Fin 1000 := ⟨500 + (u.1 + 1) % 500, by omega⟩
    have hne12 : w₁ ≠ w₂ := by
      intro h; have := congrArg Fin.val h; simp [w₁, w₂] at this; omega
    have hnb : denseUCEDCounterGraph.neighborFinset u =
        insert w₁ (insert w₂ (denseC1.erase u)) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_erase, denseC1, Finset.mem_filter,
        Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
      dsimp only [denseUCEDCounterGraph, w₁, w₂]
      constructor
      · rintro ⟨huv, ⟨_, hv⟩ | ⟨h500, _⟩ | ⟨_, hv500, h⟩ | ⟨h500, _⟩⟩
        · exact Or.inr (Or.inr ⟨fun h => huv (Fin.ext h.symm), hv⟩)
        · omega
        · rcases h with h | h
          · left; omega
          · right; left; omega
        · omega
      · rintro (hv | hv | ⟨hvu, hv⟩)
        · exact ⟨fun h => by have := congrArg Fin.val h; omega,
            Or.inr (Or.inr (Or.inl ⟨hu, by omega, Or.inl (by omega)⟩))⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; omega,
            Or.inr (Or.inr (Or.inl ⟨hu, by omega, Or.inr (by omega)⟩))⟩
        · exact ⟨fun h => hvu (congrArg Fin.val h).symm, Or.inl ⟨hu, hv⟩⟩
    rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_erase_of_mem, denseC1_card]
    · simp [denseC1, hu]
    · simp [denseC1, w₂]
    · simp [denseC1, w₁, hne12]
  · have hu500 : 500 ≤ u.1 := Nat.le_of_not_lt hu
    let r := u.1 - 500
    let w₁ : Fin 1000 := ⟨r, by omega⟩
    let w₂ : Fin 1000 := ⟨(r + 499) % 500, by omega⟩
    have hne12 : w₁ ≠ w₂ := by
      intro h; have := congrArg Fin.val h; simp [w₁, w₂, r] at this; omega
    have hnb : denseUCEDCounterGraph.neighborFinset u =
        insert w₁ (insert w₂ (denseC2.erase u)) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_erase, denseC2, Finset.mem_filter,
        Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
      dsimp only [denseUCEDCounterGraph, w₁, w₂]
      constructor
      · rintro ⟨huv, ⟨h500, _⟩ | ⟨_, hv⟩ | ⟨h500, _⟩ | ⟨_, hv500, h⟩⟩
        · omega
        · exact Or.inr (Or.inr ⟨fun h => huv (Fin.ext h.symm), hv⟩)
        · omega
        · rcases h with h | h
          · left; omega
          · right; left; omega
      · rintro (hv | hv | ⟨hvu, hv⟩)
        · exact ⟨fun h => by have := congrArg Fin.val h; omega,
            Or.inr (Or.inr (Or.inr ⟨hu500, by omega, Or.inl (by omega)⟩))⟩
        · exact ⟨fun h => by have := congrArg Fin.val h; omega,
            Or.inr (Or.inr (Or.inr ⟨hu500, by omega, Or.inr (by omega)⟩))⟩
        · exact ⟨fun h => hvu (congrArg Fin.val h).symm, Or.inr (Or.inl ⟨hu500, hv⟩)⟩
    rw [hnb, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_erase_of_mem, denseC2_card]
    · simp [denseC2, hu500]
    · simp [denseC2, w₂]; omega
    · simp [denseC2, w₁, hne12]; omega

private lemma denseUCED_cutSize_0 : cutSize denseUCEDCounterGraph {0} = 501 := by
  unfold cutSize
  rw [Finset.singleton_biUnion, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hfilt : (({0} : Finset (Fin 1000))ᶜ.filter fun v => denseUCEDCounterGraph.Adj 0 v) =
      denseUCEDCounterGraph.neighborFinset 0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨fun hv => denseUCEDCounterGraph.loopless.irrefl 0 (hv ▸ h), h⟩⟩
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, denseUCEDCounterGraph_degree 0]

private lemma denseUCED_cutSize_C1 : cutSize denseUCEDCounterGraph denseC1 = 1000 := by
  unfold cutSize
  rw [Finset.card_biUnion]
  · have hterm : ∀ u ∈ denseC1,
        ((denseC1ᶜ.filter fun v => denseUCEDCounterGraph.Adj u v).image fun v => (u, v)).card =
          2 := by
      intro u hu
      have hu500 : u.1 < 500 := (Finset.mem_filter.mp hu).2
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      let w₁ : Fin 1000 := ⟨500 + u.1, by omega⟩
      let w₂ : Fin 1000 := ⟨500 + (u.1 + 1) % 500, by omega⟩
      have hne12 : w₁ ≠ w₂ := by
        intro h; have := congrArg Fin.val h; simp [w₁, w₂] at this; omega
      have hset : (denseC1ᶜ.filter fun v => denseUCEDCounterGraph.Adj u v) = {w₁, w₂} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_compl, denseC1, Finset.mem_univ, true_and,
          not_lt, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [denseUCEDCounterGraph, w₁, w₂]
        constructor
        · rintro ⟨hv500, _, ⟨_, hlt⟩ | ⟨hge, _⟩ | ⟨_, _, h⟩ | ⟨hge, _⟩⟩
          · omega
          · omega
          · rcases h with h | h
            · left; omega
            · right; omega
          · omega
        · rintro (hv | hv)
          · exact ⟨by omega, fun h => by have := congrArg Fin.val h; omega,
              Or.inr (Or.inr (Or.inl ⟨hu500, by omega, Or.inl (by omega)⟩))⟩
          · exact ⟨by omega, fun h => by have := congrArg Fin.val h; omega,
              Or.inr (Or.inr (Or.inl ⟨hu500, by omega, Or.inr (by omega)⟩))⟩
      rw [hset, Finset.card_pair hne12]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, denseC1_card]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, heq⟩ := hp₂
    exact hxy (congrArg Prod.fst heq).symm

private def denseCrossEdges : Finset (Sym2 (Fin 1000)) :=
  denseC1.biUnion fun u =>
    (denseC1ᶜ.filter fun v => denseUCEDCounterGraph.Adj u v).image fun v => s(u, v)

private lemma denseUCED_deleteEdges_adj (u v : Fin 1000) :
    (denseUCEDCounterGraph.deleteEdges (denseCrossEdges : Set (Sym2 (Fin 1000)))).Adj u v ↔
      u ≠ v ∧ ((u.1 < 500 ∧ v.1 < 500) ∨ (500 ≤ u.1 ∧ 500 ≤ v.1)) := by
  rw [SimpleGraph.deleteEdges_adj]
  simp only [Finset.mem_coe, denseCrossEdges, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_compl, denseC1, Finset.mem_univ, true_and, not_lt, not_exists,
    not_and]
  constructor
  · rintro ⟨⟨hne, h⟩, hnotF⟩
    refine ⟨hne, ?_⟩
    rcases h with h | h | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      exact hnotF u hu v ⟨hv, ⟨hne, Or.inr (Or.inr (Or.inl ⟨hu, hv, h⟩))⟩⟩ rfl
    · exfalso
      exact hnotF v hv u ⟨hu, ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨hv, hu, h⟩))⟩⟩ Sym2.eq_swap
  · rintro ⟨hne, h⟩
    refine ⟨⟨hne, h.elim Or.inl (fun h' => Or.inr (Or.inl h'))⟩, ?_⟩
    intro a ha b ⟨hb, _⟩ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma denseCrossEdges_card_le : denseCrossEdges.card ≤ 1000 := by
  have hFle : denseCrossEdges.card ≤ cutSize denseUCEDCounterGraph denseC1 := by
    unfold cutSize
    have hmap : denseCrossEdges = (denseC1.biUnion fun u =>
        (denseC1ᶜ.filter fun v => denseUCEDCounterGraph.Adj u v).image fun v => (u, v)).image
        (fun p => s(p.1, p.2)) := by
      ext e
      simp only [denseCrossEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨(u, v), ⟨u, hu, v, hv, rfl⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨u', hu', v', hv', heq⟩, rfl⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨u', hu', v', hv', rfl⟩
    rw [hmap]
    exact Finset.card_image_le
  rwa [denseUCED_cutSize_C1] at hFle

private lemma denseUCED_deleted_uniform :
    IsUniformClusterGraphOfSize
      (denseUCEDCounterGraph.deleteEdges (denseCrossEdges : Set (Sym2 (Fin 1000)))) 500 := by
  rw [isUniformClusterGraphOfSize_iff_exists_partition (by norm_num)]
  refine ⟨{denseC1, denseC2}, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · refine ⟨fun u hu v hv huv => (denseUCED_deleteEdges_adj u v).mpr ⟨huv, Or.inl ⟨?_, ?_⟩⟩,
        denseC1_card⟩
      · exact (Finset.mem_filter.mp hu).2
      · exact (Finset.mem_filter.mp hv).2
    · refine ⟨fun u hu v hv huv => (denseUCED_deleteEdges_adj u v).mpr ⟨huv, Or.inr ⟨?_, ?_⟩⟩,
        denseC2_card⟩
      · exact (Finset.mem_filter.mp hu).2
      · exact (Finset.mem_filter.mp hv).2
  · intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC₁ hC₂
    rcases hC₁ with rfl | rfl <;> rcases hC₂ with rfl | rfl
    · exact absurd rfl hne
    · rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2; omega
    · rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2; omega
    · exact absurd rfl hne
  · intro v
    by_cases hv : v.1 < 500
    · exact ⟨denseC1, by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · exact ⟨denseC2, by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.le_of_not_lt hv⟩⟩
  · intro u v huv
    obtain ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := (denseUCED_deleteEdges_adj u v).mp huv
    · exact ⟨denseC1, by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · exact ⟨denseC2, by simp, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

private lemma denseCrossEdges_subset_edgeSet :
    (denseCrossEdges : Set (Sym2 (Fin 1000))) ⊆ denseUCEDCounterGraph.edgeSet := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Finset.coe_subset, denseCrossEdges, Finset.biUnion_subset]
  intro u _
  rw [Finset.image_subset_iff]
  intro v hv
  exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hv).2

private lemma denseUCED_hasSolution : HasUCEDSolution denseUCEDCounterGraph 1000 :=
  ⟨denseCrossEdges, denseCrossEdges_subset_edgeSet, denseCrossEdges_card_le,
    500, denseUCED_deleted_uniform⟩

/-- Refutation of the **Dense `UCED` minimum `d`-way cut lemma** (`arXiv_version.tex`,
lines 2039–2064):
with `n = 1000`, `α = 1/2`, `k = 1000`, `h = 499` (`h + 1 = 500`), `d = 2`:
1. `denseUCEDCounterGraph` is everywhere-`(1/2)`-dense (`degree v = 501 ≥ 500`),
2. `(α n)^2 = 250000 ≥ 49000 = 49 k` and `h + 1 = 500 ≥ α n - √k`,
3. `L = {v | d(v) ≥ h + √k} = ∅` (since `501 < 499 + √1000`),
4. Deleting the `1000` cross-edges between `denseC1` and `denseC2` yields a uniform cluster graph
   with two `K_500` components (`HasUCEDSolution denseUCEDCounterGraph 1000`),
5. Yet the cut isolating vertex `0` (`{0}` vs `({0} : Finset (Fin 1000))ᶜ`) has size `501`,
   strictly smaller than the cut size `1000` between `denseC1` and `denseC2`.
Therefore no minimum 2-way cut of `G - L` can produce components `{C₁', C₂'}`. -/
theorem denseUCED_dWayCut_lemma_refuted :
    IsEverywhereAlphaDense denseUCEDCounterGraph (1 / 2 : ℝ) ∧
    ((1 / 2 : ℝ) * 1000) ^ 2 ≥ 49 * (1000 : ℝ) ∧
    (∀ v : Fin 1000, (denseUCEDCounterGraph.degree v : ℝ) < (499 : ℝ) + Real.sqrt 1000) ∧
    HasUCEDSolution denseUCEDCounterGraph 1000 ∧
    cutSize denseUCEDCounterGraph {0} = 501 ∧
    cutSize denseUCEDCounterGraph denseC1 = 1000 ∧
    cutSize denseUCEDCounterGraph {0} < cutSize denseUCEDCounterGraph denseC1 := by
  have hdense : IsEverywhereAlphaDense denseUCEDCounterGraph (1 / 2 : ℝ) := by
    intro v
    rw [Fintype.card_fin, denseUCEDCounterGraph_degree v]
    norm_num
  have hL : ∀ v : Fin 1000,
      (denseUCEDCounterGraph.degree v : ℝ) < (499 : ℝ) + Real.sqrt 1000 := by
    intro v
    rw [denseUCEDCounterGraph_degree v]
    have hsq : (2 : ℝ) < Real.sqrt 1000 := by
      have h1 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    push_cast
    linarith
  exact ⟨hdense, by norm_num, hL, denseUCED_hasSolution, denseUCED_cutSize_0,
    denseUCED_cutSize_C1, by rw [denseUCED_cutSize_0, denseUCED_cutSize_C1]; omega⟩

/-- Direct negated form of `denseUCED_dWayCut_lemma_refuted`: the solution partition
`(denseC1, denseC2)` is NOT a minimum 2-way cut of `denseUCEDCounterGraph`. -/
theorem denseUCED_dWayCut_not_min :
    ¬ ∀ S : Finset (Fin 1000), S.Nonempty → Sᶜ.Nonempty →
        cutSize denseUCEDCounterGraph denseC1 ≤ cutSize denseUCEDCounterGraph S := by
  intro hall
  have hle := hall {0} (Finset.singleton_nonempty 0)
    ⟨1, Finset.mem_compl.mpr (by decide)⟩
  have hlt := denseUCED_dWayCut_lemma_refuted.2.2.2.2.2.2
  omega

end Papers.arxiv_2404_10023
