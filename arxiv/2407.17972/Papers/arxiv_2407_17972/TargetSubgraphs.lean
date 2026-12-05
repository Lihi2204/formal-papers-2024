/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Tactic.FinCases

/-!
# Target Twisted Subgraphs for Non-Negative Euler Characteristic Re-Embeddings

Canonical target graphs for Enami's classification and Theorem 1 (`arXiv:2407.17972`):
`completeTripartiteGraph`, `kleinA1`–`kleinA6`, `edgeSubgraph`, `EdgeSubgraphIso`,
`IsStrongK2mSubgraph`, `subgraphIsoEquivEdgeSet`, `Subgraph.IsStrongK2m`,
`subgraphStrongK2mEquivEdgeSet`, `Subgraph.mapEquiv`, `Subgraph.mapCoeIso`, and target-family
predicates `Subgraph.IsEnamiProjective`/`Torus`/`KleinBottle` and
`Subgraph.IsStrongProjective`/`Torus`/`KleinBottle`.

## Main declarations

* `Papers.«arxiv-2407.17972».completeTripartiteGraph`,
  `Papers.«arxiv-2407.17972».kleinA1`–`Papers.«arxiv-2407.17972».kleinA6`,
  `Papers.«arxiv-2407.17972».edgeSubgraph`, `Papers.«arxiv-2407.17972».EdgeSubgraphIso`,
  `Papers.«arxiv-2407.17972».IsStrongK2mSubgraph`.
* `Papers.«arxiv-2407.17972».Subgraph.eq_edgeSubgraph_of_no_isolated`,
  `Papers.«arxiv-2407.17972».subgraphIsoEquivEdgeSet`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongK2m`,
  `Papers.«arxiv-2407.17972».subgraphStrongK2mEquivEdgeSet`,
  `Papers.«arxiv-2407.17972».Subgraph.mapEquiv`,
  `Papers.«arxiv-2407.17972».Subgraph.mapCoeIso`.
* `Papers.«arxiv-2407.17972».Subgraph.IsEnamiProjective`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiTorus`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiKleinBottle`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongProjective`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongTorus`,
  `Papers.«arxiv-2407.17972».Subgraph.IsStrongKleinBottle`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: `\label{theorem:main}`,
  `\label{theorem:enami}`, `Figures/SubgraphsKleinBottle.tex`,
  `Figures/SubgraphsKleinBottleGeneral.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17972

open SimpleGraph

/-! ### 1. Complete Tripartite Graphs and Enami's Sporadic Graphs $A_1, \dots, A_6$ -/

/-- Complete tripartite graph $K_{n_1, n_2, n_3}$ on `Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃`, where two
vertices are adjacent iff they lie in distinct parts. -/
def completeTripartiteGraph (n₁ n₂ n₃ : ℕ) : SimpleGraph (Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inr _), .inr (.inr _) => False | _, _ => True
  symm := ⟨fun u v h ↦ by rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> exact h⟩
  loopless := ⟨fun u ↦ by rcases u with _ | _ | _ <;> simp⟩

instance instDecidableRelCompleteTripartiteGraphAdj (n₁ n₂ n₃ : ℕ) :
    DecidableRel (completeTripartiteGraph n₁ n₂ n₃).Adj := fun u v ↦ by
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;>
    first | exact isFalse id | exact isTrue trivial

@[simp] theorem completeTripartiteGraph_adj_inl_inl {n₁ n₂ n₃ : ℕ} (a b : Fin n₁) :
    ¬ (completeTripartiteGraph n₁ n₂ n₃).Adj (.inl a) (.inl b) := id
@[simp] theorem completeTripartiteGraph_adj_inl_inr {n₁ n₂ n₃ : ℕ} (a : Fin n₁)
    (b : Fin n₂ ⊕ Fin n₃) : (completeTripartiteGraph n₁ n₂ n₃).Adj (.inl a) (.inr b) := by
  cases b <;> trivial
@[simp] theorem completeTripartiteGraph_adj_inr_inl {n₁ n₂ n₃ : ℕ} (a : Fin n₂ ⊕ Fin n₃)
    (b : Fin n₁) : (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr a) (.inl b) := by
  cases a <;> trivial
@[simp] theorem completeTripartiteGraph_adj_inr_inl_inr_inr {n₁ n₂ n₃ : ℕ} (a : Fin n₂)
    (b : Fin n₃) : (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr (.inl a)) (.inr (.inr b)) :=
  trivial
@[simp] theorem completeTripartiteGraph_adj_inr_inl_inr_inl {n₁ n₂ n₃ : ℕ} (a b : Fin n₂) :
    ¬ (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr (.inl a)) (.inr (.inl b)) := id
@[simp] theorem completeTripartiteGraph_adj_inr_inr_inr_inl {n₁ n₂ n₃ : ℕ} (a : Fin n₃)
    (b : Fin n₂) : (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr (.inr a)) (.inr (.inl b)) :=
  trivial
@[simp] theorem completeTripartiteGraph_adj_inr_inr_inr_inr {n₁ n₂ n₃ : ℕ} (a b : Fin n₃) :
    ¬ (completeTripartiteGraph n₁ n₂ n₃).Adj (.inr (.inr a)) (.inr (.inr b)) := id

/-- Graph $A_1$: disjoint union of two copies of $K_2$ on `Fin 4` (edges `{0,1}` and `{2,3}`). -/
def kleinA1 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩
instance instDecidableRelKleinA1Adj : DecidableRel kleinA1.Adj := fun _ _ ↦ by
  dsimp only [kleinA1]; infer_instance

/-- Graph $A_2$: disjoint union of $K_2$ (on `{0,1}`) and $K_4$ (on `{2,3,4,5}`) on `Fin 6`. -/
def kleinA2 : SimpleGraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ u ≠ v)
  symm := ⟨fun u v h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩ <;> tauto⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩ <;> simp_all⟩
instance instDecidableRelKleinA2Adj : DecidableRel kleinA2.Adj := fun _ _ ↦ by
  dsimp only [kleinA2]; infer_instance

/-- Graph $A_3$: disjoint union of two copies of $K_4$ on `Fin 8`. -/
def kleinA3 : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ((u.1 < 4 ∧ v.1 < 4) ∨ (4 ≤ u.1 ∧ 4 ≤ v.1))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelKleinA3Adj : DecidableRel kleinA3.Adj := fun _ _ ↦ by
  dsimp only [kleinA3]; infer_instance

/-- Graph $A_4$: a $K_4$ on `{0,1,2,3}` with a pendant edge `{3,4}` on `Fin 5`. -/
def kleinA4 : SimpleGraph (Fin 5) where
  Adj u v := (u.1 < 4 ∧ v.1 < 4 ∧ u ≠ v) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun u v h ↦ by rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨_, _, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩
instance instDecidableRelKleinA4Adj : DecidableRel kleinA4.Adj := fun _ _ ↦ by
  dsimp only [kleinA4]; infer_instance

/-- Graph $A_5$: two copies of $K_4$ sharing vertex `3`, on `Fin 7`. -/
def kleinA5 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.1 ≤ 3 ∧ v.1 ≤ 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelKleinA5Adj : DecidableRel kleinA5.Adj := fun _ _ ↦ by
  dsimp only [kleinA5]; infer_instance

/-- Graph $A_6$: two copies of $K_4 \setminus \{2,3\}$ glued along `{2,3}`, on `Fin 6`. -/
def kleinA6 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2) ∧
    ((u.1 ≤ 3 ∧ v.1 ≤ 3) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1.symm, fun ⟨a, b⟩ ↦ h3 ⟨b, a⟩, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩, h4.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
instance instDecidableRelKleinA6Adj : DecidableRel kleinA6.Adj := fun _ _ ↦ by
  dsimp only [kleinA6]; infer_instance

/-! ### 2. Edge-Induced Subgraphs and Twisted Subgraphs -/

/-- The subgraph of `G` formed by a set of edges `S : Set (Sym2 V)`: its vertex set consists of
all endpoints of edges in `S ∩ G.edgeSet`, and two vertices are adjacent iff the pair is in
`S ∩ G.edgeSet`. -/
def edgeSubgraph {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) : G.Subgraph where
  verts := {v : V | ∃ w : V, G.Adj v w ∧ s(v, w) ∈ S}
  Adj u v := G.Adj u v ∧ s(u, v) ∈ S
  adj_sub h := h.1
  edge_vert h := ⟨_, h.1, h.2⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩

theorem edgeSubgraph_verts_def {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (edgeSubgraph G S).verts = {v : V | ∃ w : V, G.Adj v w ∧ s(v, w) ∈ S} := rfl
@[simp, grind =] theorem mem_edgeSubgraph_verts_iff {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {v : V} :
    v ∈ (edgeSubgraph G S).verts ↔ ∃ w : V, G.Adj v w ∧ s(v, w) ∈ S := Iff.rfl
@[simp, grind =] theorem edgeSubgraph_adj_iff {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} : (edgeSubgraph G S).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ S := Iff.rfl
@[simp] theorem edgeSubgraph_edgeSet {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (edgeSubgraph G S).edgeSet = S ∩ G.edgeSet := by
  ext e; induction e using Sym2.ind with | _ u v => simp [Subgraph.mem_edgeSet, and_comm]

/-- Every vertex of `edgeSubgraph G S` has at least one incident edge in `edgeSubgraph G S`. -/
theorem edgeSubgraph_no_isolated {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V))
    (v : (edgeSubgraph G S).verts) :
    ∃ w : (edgeSubgraph G S).verts, (edgeSubgraph G S).coe.Adj v w := by
  obtain ⟨w, hadj, hmem⟩ := v.2
  exact ⟨⟨w, v.1, hadj.symm, Sym2.eq_swap ▸ hmem⟩, hadj, hmem⟩

/-- An edge set `S ⊆ G.edgeSet` gives a subgraph isomorphic to `H` (`SimpleGraph W`) if the
coerced graph `(edgeSubgraph G S).coe` is isomorphic to `H`. -/
def EdgeSubgraphIso {V W : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (H : SimpleGraph W) :
    Prop := Nonempty ((edgeSubgraph G S).coe ≃g H)
theorem edgeSubgraphIso_def {V W : Type*} (G : SimpleGraph V) (S : Set (Sym2 V))
    (H : SimpleGraph W) :
    EdgeSubgraphIso G S H = Nonempty ((edgeSubgraph G S).coe ≃g H) := rfl
@[simp, grind =] theorem edgeSubgraphIso_iff {V W : Type*} (G : SimpleGraph V) (S : Set (Sym2 V))
    (H : SimpleGraph W) :
    EdgeSubgraphIso G S H ↔ Nonempty ((edgeSubgraph G S).coe ≃g H) := Iff.rfl

/-- Condition for a $K_{2,m}$ edge-induced subgraph (`m ≥ 2`) to have no ambient edge in `G`
within any partition set of size `2`. -/
def IsStrongK2mSubgraph {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (m : ℕ) : Prop :=
  ∃ e : (edgeSubgraph G S).coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
    ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
    (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1)
theorem isStrongK2mSubgraph_def {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (m : ℕ) :
    IsStrongK2mSubgraph G S m =
      (∃ e : (edgeSubgraph G S).coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
        ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
        (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1)) := rfl
@[simp, grind =] theorem isStrongK2mSubgraph_iff {V : Type*} (G : SimpleGraph V)
    (S : Set (Sym2 V)) (m : ℕ) : IsStrongK2mSubgraph G S m ↔
      (∃ e : (edgeSubgraph G S).coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
        ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
        (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1)) :=
  Iff.rfl

/-! ### 3. Non-Isolation and Bipartite Degrees -/

/-- Decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-- The complete graph `completeGraph (Fin n)` has no isolated vertices for `2 ≤ n`. -/
theorem completeGraph_fin_no_isolated {n : ℕ} (hn : 2 ≤ n) (w : Fin n) :
    ∃ u : Fin n, (completeGraph (Fin n)).Adj w u := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact (exists_ne w).imp fun _ h ↦ h.symm

/-- `completeBipartiteGraph (Fin m) (Fin n)` has no isolated vertices when `1 ≤ m` and `1 ≤ n`. -/
theorem completeBipartiteGraph_fin_no_isolated {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : Fin m ⊕ Fin n) :
    ∃ u : Fin m ⊕ Fin n, (completeBipartiteGraph (Fin m) (Fin n)).Adj w u := by
  rcases w with _ | _ <;> [exact ⟨.inr ⟨0, hn⟩, by simp⟩; exact ⟨.inl ⟨0, hm⟩, by simp⟩]

/-- `completeTripartiteGraph n₁ n₂ n₃` has no isolated vertices when at least two of
`n₁`, `n₂`, `n₃` are at least `1`. -/
theorem completeTripartiteGraph_no_isolated {n₁ n₂ n₃ : ℕ}
    (h : (1 ≤ n₁ ∧ 1 ≤ n₂) ∨ (1 ≤ n₁ ∧ 1 ≤ n₃) ∨ (1 ≤ n₂ ∧ 1 ≤ n₃))
    (w : Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃) :
    ∃ u : Fin n₁ ⊕ Fin n₂ ⊕ Fin n₃, (completeTripartiteGraph n₁ n₂ n₃).Adj w u := by
  rcases w with _ | _ | _ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩ <;> first
    | exact ⟨.inl ⟨0, h1⟩, trivial⟩
    | exact ⟨.inr (.inl ⟨0, h2⟩), trivial⟩
    | exact ⟨.inr (.inr ⟨0, h3⟩), trivial⟩

/-- Graph `kleinA1` has no isolated vertices. -/
theorem kleinA1_no_isolated (w : Fin 4) : ∃ u : Fin 4, kleinA1.Adj w u := by revert w; decide
/-- Graph `kleinA2` has no isolated vertices. -/
theorem kleinA2_no_isolated (w : Fin 6) : ∃ u : Fin 6, kleinA2.Adj w u := by revert w; decide
/-- Graph `kleinA3` has no isolated vertices. -/
theorem kleinA3_no_isolated (w : Fin 8) : ∃ u : Fin 8, kleinA3.Adj w u := by revert w; decide
/-- Graph `kleinA4` has no isolated vertices. -/
theorem kleinA4_no_isolated (w : Fin 5) : ∃ u : Fin 5, kleinA4.Adj w u := by revert w; decide
/-- Graph `kleinA5` has no isolated vertices. -/
theorem kleinA5_no_isolated (w : Fin 7) : ∃ u : Fin 7, kleinA5.Adj w u := by revert w; decide
/-- Graph `kleinA6` has no isolated vertices. -/
theorem kleinA6_no_isolated (w : Fin 6) : ∃ u : Fin 6, kleinA6.Adj w u := by revert w; decide

private lemma card_neighborSet_eq_of_bij {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {f : W → V}
    (hf : Function.Injective f) (hmem : ∀ w, G.Adj v (f w))
    (hsurj : ∀ u, G.Adj v u → ∃ w, f w = u) : G.degree v = Fintype.card W := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_of_bijective (α := W) (β := G.neighborSet v) (f := fun w ↦ ⟨f w, hmem w⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ ?_⟩).symm
  obtain ⟨w, rfl⟩ := hsurj u hu; exact ⟨w, rfl⟩

/-- Every left vertex of `completeBipartiteGraph (Fin m) (Fin n)` has degree `n`. -/
@[simp] theorem completeBipartiteGraph_degree_inl {m n : ℕ} (a : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl a) = n := by
  simpa using card_neighborSet_eq_of_bij (G := completeBipartiteGraph (Fin m) (Fin n)) (v := .inl a)
    (f := Sum.inr) Sum.inr_injective (fun _ ↦ by simp)
    (fun | .inr b, _ => ⟨b, rfl⟩ | .inl _, hu => False.elim (by simp at hu))

/-- Every right vertex of `completeBipartiteGraph (Fin m) (Fin n)` has degree `m`. -/
@[simp] theorem completeBipartiteGraph_degree_inr {m n : ℕ} (b : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr b) = m := by
  simpa using card_neighborSet_eq_of_bij (G := completeBipartiteGraph (Fin m) (Fin n)) (v := .inr b)
    (f := Sum.inl) Sum.inl_injective (fun _ ↦ by simp)
    (fun | .inl a, _ => ⟨a, rfl⟩ | .inr _, hu => False.elim (by simp at hu))

/-! ### 4. Subgraph Equivalences, `IsStrongK2m`, and Target Family Predicates -/

namespace Subgraph

section
variable {V W : Type*} {G : SimpleGraph V}

/-- Every subgraph with no isolated vertices equals `edgeSubgraph G H.edgeSet`. -/
theorem eq_edgeSubgraph_of_no_isolated (H : G.Subgraph)
    (hni : ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w) : H = edgeSubgraph G H.edgeSet := by
  ext v w
  · constructor
    · intro hv; obtain ⟨w', hw'⟩ := hni ⟨v, hv⟩; exact ⟨w'.1, H.adj_sub hw', hw'⟩
    · rintro ⟨w', _, hw'⟩; exact H.edge_vert hw'
  · exact ⟨fun h ↦ ⟨H.adj_sub h, h⟩, fun h ↦ h.2⟩

/-- A subgraph isomorphic to a graph without isolated vertices has no isolated vertices. -/
theorem no_isolated_of_iso {H : G.Subgraph} {K : SimpleGraph W}
    (hIso : Nonempty (H.coe ≃g K)) (hni : ∀ w : W, ∃ u : W, K.Adj w u) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := by
  obtain ⟨e⟩ := hIso; obtain ⟨u, hu⟩ := hni (e v)
  exact ⟨e.symm u, e.map_rel_iff.mp (by simpa using hu)⟩

/-- A subgraph isomorphic to a graph without isolated vertices equals `edgeSubgraph G H.edgeSet`. -/
theorem eq_edgeSubgraph_of_iso {H : G.Subgraph} {K : SimpleGraph W}
    (hIso : Nonempty (H.coe ≃g K)) (hni : ∀ w : W, ∃ u : W, K.Adj w u) :
    H = edgeSubgraph G H.edgeSet :=
  eq_edgeSubgraph_of_no_isolated H (no_isolated_of_iso hIso hni)

/-- Canonical `Subgraph` predicate for a $K_{2,m}$ subgraph whose size-$2$ partition sets have no
edges between their vertices in the ambient graph `G`. -/
def IsStrongK2m (H : G.Subgraph) (m : ℕ) : Prop :=
  ∃ e : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
    ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
    (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1)

theorem isStrongK2m_def (H : G.Subgraph) (m : ℕ) : IsStrongK2m H m =
    (∃ e : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
      ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
      (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1)) := rfl

@[simp, grind =] theorem isStrongK2m_iff (H : G.Subgraph) (m : ℕ) : IsStrongK2m H m ↔
    (∃ e : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
      ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
      (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1)) :=
  Iff.rfl

/-- `IsStrongK2m` on `edgeSubgraph G S` agrees definitionally with `IsStrongK2mSubgraph`. -/
theorem isStrongK2m_edgeSubgraph_iff (G : SimpleGraph V) (S : Set (Sym2 V)) (m : ℕ) :
    IsStrongK2m (edgeSubgraph G S) m ↔ IsStrongK2mSubgraph G S m := Iff.rfl

private lemma k2m_pair_invariant {H : G.Subgraph} {m : ℕ}
    {e₁ : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin m)}
    (h₁_inl : ¬ G.Adj (e₁.symm (.inl 0)).1 (e₁.symm (.inl 1)).1)
    (h₁_inr : m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e₁.symm (.inr a)).1 (e₁.symm (.inr b)).1)
    (f : completeBipartiteGraph (Fin 2) (Fin m) ≃g completeBipartiteGraph (Fin 2) (Fin m))
    {x y : Fin 2 ⊕ Fin m} (hxy : x ≠ y)
    (hnadj : ¬ (completeBipartiteGraph (Fin 2) (Fin m)).Adj x y)
    (hdeg : m = 2 ∨ (completeBipartiteGraph (Fin 2) (Fin m)).degree x = m) :
    ¬ G.Adj (e₁.symm (f x)).1 (e₁.symm (f y)).1 := by
  have hne : f x ≠ f y := f.injective.ne hxy
  have hf_nadj : ¬ (completeBipartiteGraph (Fin 2) (Fin m)).Adj (f x) (f y) := by
    rwa [f.map_rel_iff]
  rcases hfx : f x with i | a <;> rcases hfy : f y with j | b
  · have hij : i ≠ j := by simpa [hfx, hfy] using hne
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact h₁_inl | exact fun h ↦ h₁_inl h.symm
  · exact absurd (by simp) (hfx ▸ hfy ▸ hf_nadj)
  · exact absurd (by simp) (hfx ▸ hfy ▸ hf_nadj)
  · have hab : a ≠ b := by simpa [hfx, hfy] using hne
    rcases hdeg with rfl | hdx
    · exact h₁_inr rfl a b hab
    · by_cases hm2 : m = 2
      · exact h₁_inr hm2 a b hab
      · have hdeg_fx : (completeBipartiteGraph (Fin 2) (Fin m)).degree (f x) = m := by
          rw [f.degree_eq x, hdx]
        rw [hfx, completeBipartiteGraph_degree_inr] at hdeg_fx; exact absurd hdeg_fx.symm hm2

/-- Isomorphism-independence of the size-$2$ partition non-adjacency condition for `IsStrongK2m`. -/
theorem isStrongK2m_iff_forall_iso {H : G.Subgraph} {m : ℕ} :
    IsStrongK2m H m ↔ Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin m)) ∧
      ∀ e : H.coe ≃g completeBipartiteGraph (Fin 2) (Fin m),
        ¬ G.Adj (e.symm (.inl 0)).1 (e.symm (.inl 1)).1 ∧
        (m = 2 → ∀ a b : Fin m, a ≠ b → ¬ G.Adj (e.symm (.inr a)).1 (e.symm (.inr b)).1) := by
  constructor
  · rintro ⟨e₁, h₁_inl, h₁_inr⟩; refine ⟨⟨e₁⟩, fun e₂ ↦ ?_⟩
    let f := e₂.symm.trans e₁
    have hinv : ∀ z, e₂.symm z = e₁.symm (f z) := fun z ↦ (e₁.symm_apply_apply (e₂.symm z)).symm
    refine ⟨?_, fun hm2 a b hab ↦ ?_⟩
    · rw [hinv (.inl 0), hinv (.inl 1)]
      exact k2m_pair_invariant h₁_inl h₁_inr f (by simp) (by simp)
        (Or.inr (completeBipartiteGraph_degree_inl 0))
    · rw [hinv (.inr a), hinv (.inr b)]
      exact k2m_pair_invariant h₁_inl h₁_inr f (by simp [hab]) (by simp) (Or.inl hm2)
  · rintro ⟨⟨e⟩, hAll⟩; exact ⟨e, hAll e⟩
end

section
variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
/-- Equivalence on subgraphs induced by an ambient graph isomorphism `φ : G ≃g G'`. -/
def mapEquiv : G.Subgraph ≃ G'.Subgraph where
  toFun := SimpleGraph.Subgraph.map φ.toHom
  invFun := SimpleGraph.Subgraph.map φ.symm.toHom
  left_inv H := by
    rw [← SimpleGraph.Subgraph.map_comp, φ.symm_toHom_comp_toHom, SimpleGraph.Subgraph.map_id]
  right_inv H := by
    rw [← SimpleGraph.Subgraph.map_comp, φ.toHom_comp_symm_toHom, SimpleGraph.Subgraph.map_id]
@[simp] theorem mapEquiv_apply (H : G.Subgraph) :
    mapEquiv φ H = H.map φ.toHom := rfl
@[simp] theorem mapEquiv_symm_apply (H' : G'.Subgraph) :
    (mapEquiv φ).symm H' = H'.map φ.symm.toHom := rfl

/-- Canonical graph isomorphism `H.coe ≃g (H.map φ.toHom).coe` induced by `φ : G ≃g G'`. -/
def mapCoeIso (H : G.Subgraph) : H.coe ≃g (H.map φ.toHom).coe where
  toFun v := ⟨φ v.1, v.1, v.2, rfl⟩
  invFun w := ⟨φ.symm w.1, by obtain ⟨x, hx, hwx⟩ := w.2; simpa [← hwx] using hx⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.Subgraph.coe_adj,
      SimpleGraph.Subgraph.map_adj, Relation.map_apply]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ φ.injective ha ▸ φ.injective hb ▸ hab,
      fun huv ↦ ⟨u.1, v.1, huv, rfl, rfl⟩⟩
@[simp] theorem mapCoeIso_apply (H : G.Subgraph) (v : H.verts) :
    (mapCoeIso φ H v).1 = φ v.1 := rfl
@[simp] theorem mapCoeIso_symm_apply (H : G.Subgraph) (w : (H.map φ.toHom).verts) :
    ((mapCoeIso φ H).symm w).1 = φ.symm w.1 := rfl
lemma nonempty_iso_map_iff {U : Type*} (H : G.Subgraph) (K : SimpleGraph U) :
    Nonempty ((H.map φ.toHom).coe ≃g K) ↔ Nonempty (H.coe ≃g K) :=
  ⟨fun ⟨e⟩ ↦ ⟨(mapCoeIso φ H).trans e⟩, fun ⟨e⟩ ↦ ⟨(mapCoeIso φ H).symm.trans e⟩⟩

/-- Ambient graph isomorphisms preserve `Subgraph.IsStrongK2m`. -/
theorem isStrongK2m_map_iff (H : G.Subgraph) (m : ℕ) :
    IsStrongK2m (H.map φ.toHom) m ↔ IsStrongK2m H m := by
  constructor
  · rintro ⟨e, h_inl, h_inr⟩; refine ⟨(mapCoeIso φ H).trans e, ?_, ?_⟩
    · simpa [φ.symm.map_adj_iff] using h_inl
    · intro hm a b hab; simpa [φ.symm.map_adj_iff] using h_inr hm a b hab
  · rintro ⟨e, h_inl, h_inr⟩; refine ⟨(mapCoeIso φ H).symm.trans e, ?_, ?_⟩
    · simpa [φ.map_adj_iff] using h_inl
    · intro hm a b hab; simpa [φ.map_adj_iff] using h_inr hm a b hab

/-- Transport equivalence on strong-$K_{2,m}$ subgraphs induced by `φ : G ≃g G'`. -/
def strongK2mEquiv (m : ℕ) :
    {H : G.Subgraph // IsStrongK2m H m} ≃ {H' : G'.Subgraph // IsStrongK2m H' m} :=
  Equiv.subtypeEquiv (mapEquiv φ) (fun H ↦ (isStrongK2m_map_iff φ H m).symm)
@[simp] theorem strongK2mEquiv_apply (m : ℕ) (H : {H : G.Subgraph // IsStrongK2m H m}) :
    (strongK2mEquiv φ m H).1 = H.1.map φ.toHom := rfl
@[simp] theorem strongK2mEquiv_symm_apply (m : ℕ)
    (H' : {H' : G'.Subgraph // IsStrongK2m H' m}) :
    ((strongK2mEquiv φ m).symm H').1 = H'.1.map φ.symm.toHom := rfl
end

section
variable {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
/-- Target family predicate for Enami's projective-plane re-embeddings: $K_2$ or $K_4$. -/
def IsEnamiProjective : Prop :=
  Nonempty (H.coe ≃g completeGraph (Fin 2)) ∨ Nonempty (H.coe ≃g completeGraph (Fin 4))
theorem isEnamiProjective_def : IsEnamiProjective H =
    (Nonempty (H.coe ≃g completeGraph (Fin 2)) ∨ Nonempty (H.coe ≃g completeGraph (Fin 4))) := rfl
@[simp, grind =] theorem isEnamiProjective_iff : IsEnamiProjective H ↔
    Nonempty (H.coe ≃g completeGraph (Fin 2)) ∨ Nonempty (H.coe ≃g completeGraph (Fin 4)) := Iff.rfl

/-- Target family predicate for Enami's torus re-embeddings: $K_{2,2,2}$, $K_{2,2m}$, or
$K_{1,1,2m-1}$ ($m \ge 1$). -/
def IsEnamiTorus : Prop := Nonempty (H.coe ≃g completeTripartiteGraph 2 2 2) ∨
  (∃ m ≥ 1, Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m)))) ∨
  (∃ m ≥ 1, Nonempty (H.coe ≃g completeTripartiteGraph 1 1 (2 * m - 1)))
theorem isEnamiTorus_def : IsEnamiTorus H = (Nonempty (H.coe ≃g completeTripartiteGraph 2 2 2) ∨
    (∃ m ≥ 1, Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m)))) ∨
    (∃ m ≥ 1, Nonempty (H.coe ≃g completeTripartiteGraph 1 1 (2 * m - 1)))) := rfl
@[simp, grind =] theorem isEnamiTorus_iff : IsEnamiTorus H ↔
    Nonempty (H.coe ≃g completeTripartiteGraph 2 2 2) ∨
      (∃ m ≥ 1, Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m)))) ∨
      (∃ m ≥ 1, Nonempty (H.coe ≃g completeTripartiteGraph 1 1 (2 * m - 1))) := Iff.rfl

/-- Target family predicate for Enami's Klein-bottle re-embeddings: $K_{2,2m-1}$, $K_{1,1,2m}$
($m \ge 1$), or $A_1, \dots, A_6$. -/
def IsEnamiKleinBottle : Prop :=
  (∃ m ≥ 1, Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m - 1)))) ∨
    (∃ m ≥ 1, Nonempty (H.coe ≃g completeTripartiteGraph 1 1 (2 * m))) ∨
    Nonempty (H.coe ≃g kleinA1) ∨ Nonempty (H.coe ≃g kleinA2) ∨ Nonempty (H.coe ≃g kleinA3) ∨
    Nonempty (H.coe ≃g kleinA4) ∨ Nonempty (H.coe ≃g kleinA5) ∨ Nonempty (H.coe ≃g kleinA6)
theorem isEnamiKleinBottle_def : IsEnamiKleinBottle H =
    ((∃ m ≥ 1, Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m - 1)))) ∨
      (∃ m ≥ 1, Nonempty (H.coe ≃g completeTripartiteGraph 1 1 (2 * m))) ∨
      Nonempty (H.coe ≃g kleinA1) ∨ Nonempty (H.coe ≃g kleinA2) ∨ Nonempty (H.coe ≃g kleinA3) ∨
      Nonempty (H.coe ≃g kleinA4) ∨ Nonempty (H.coe ≃g kleinA5) ∨ Nonempty (H.coe ≃g kleinA6)) :=
  rfl
@[simp, grind =] theorem isEnamiKleinBottle_iff : IsEnamiKleinBottle H ↔
    (∃ m ≥ 1, Nonempty (H.coe ≃g completeBipartiteGraph (Fin 2) (Fin (2 * m - 1)))) ∨
      (∃ m ≥ 1, Nonempty (H.coe ≃g completeTripartiteGraph 1 1 (2 * m))) ∨
      Nonempty (H.coe ≃g kleinA1) ∨ Nonempty (H.coe ≃g kleinA2) ∨ Nonempty (H.coe ≃g kleinA3) ∨
      Nonempty (H.coe ≃g kleinA4) ∨ Nonempty (H.coe ≃g kleinA5) ∨ Nonempty (H.coe ≃g kleinA6) :=
  Iff.rfl

/-- Target family predicate for strong projective-plane re-embeddings: $K_4$. -/
def IsStrongProjective : Prop := Nonempty (H.coe ≃g completeGraph (Fin 4))
theorem isStrongProjective_def :
    IsStrongProjective H = Nonempty (H.coe ≃g completeGraph (Fin 4)) := rfl
@[simp, grind =] theorem isStrongProjective_iff :
    IsStrongProjective H ↔ Nonempty (H.coe ≃g completeGraph (Fin 4)) := Iff.rfl

/-- Target family predicate for strong torus re-embeddings: $K_{2,2,2}$ or strong $K_{2,2m}$
($m \ge 1$). -/
def IsStrongTorus : Prop :=
  Nonempty (H.coe ≃g completeTripartiteGraph 2 2 2) ∨ ∃ m ≥ 1, IsStrongK2m H (2 * m)
theorem isStrongTorus_def : IsStrongTorus H =
    (Nonempty (H.coe ≃g completeTripartiteGraph 2 2 2) ∨ ∃ m ≥ 1, IsStrongK2m H (2 * m)) := rfl
@[simp, grind =] theorem isStrongTorus_iff : IsStrongTorus H ↔
    Nonempty (H.coe ≃g completeTripartiteGraph 2 2 2) ∨ ∃ m ≥ 1, IsStrongK2m H (2 * m) := Iff.rfl

/-- Target family predicate for strong Klein-bottle re-embeddings: $A_3, A_5, A_6$, or strong
$K_{2,2m-1}$ ($m \ge 2$). -/
def IsStrongKleinBottle : Prop := Nonempty (H.coe ≃g kleinA3) ∨ Nonempty (H.coe ≃g kleinA5) ∨
  Nonempty (H.coe ≃g kleinA6) ∨ ∃ m ≥ 2, IsStrongK2m H (2 * m - 1)
theorem isStrongKleinBottle_def : IsStrongKleinBottle H =
    (Nonempty (H.coe ≃g kleinA3) ∨ Nonempty (H.coe ≃g kleinA5) ∨
      Nonempty (H.coe ≃g kleinA6) ∨ ∃ m ≥ 2, IsStrongK2m H (2 * m - 1)) := rfl
@[simp, grind =] theorem isStrongKleinBottle_iff : IsStrongKleinBottle H ↔
    Nonempty (H.coe ≃g kleinA3) ∨ Nonempty (H.coe ≃g kleinA5) ∨
      Nonempty (H.coe ≃g kleinA6) ∨ ∃ m ≥ 2, IsStrongK2m H (2 * m - 1) := Iff.rfl

variable {H}
/-- Every strong projective-plane target subgraph belongs to Enami's projective-plane family. -/
theorem IsStrongProjective.isEnamiProjective (h : IsStrongProjective H) : IsEnamiProjective H :=
  Or.inr h
/-- Every strong torus target subgraph belongs to Enami's torus family. -/
theorem IsStrongTorus.isEnamiTorus (h : IsStrongTorus H) : IsEnamiTorus H := by
  rw [isStrongTorus_iff] at h
  rcases h with h222 | ⟨m, hm, e, _⟩ <;> [exact Or.inl h222; exact Or.inr (Or.inl ⟨m, hm, ⟨e⟩⟩)]
/-- Every strong Klein-bottle target subgraph belongs to Enami's Klein-bottle family. -/
theorem IsStrongKleinBottle.isEnamiKleinBottle (h : IsStrongKleinBottle H) :
    IsEnamiKleinBottle H := by
  rw [isStrongKleinBottle_iff] at h; rcases h with h3 | h5 | h6 | ⟨m, hm, e, _⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))
  · exact Or.inl ⟨m, by omega, ⟨e⟩⟩

/-- Any subgraph in `IsEnamiProjective` has no isolated vertices. -/
theorem IsEnamiProjective.no_isolated (h : IsEnamiProjective H) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := by
  rw [isEnamiProjective_iff] at h
  rcases h with h2 | h4 <;>
    exact no_isolated_of_iso (by assumption) (completeGraph_fin_no_isolated (by decide)) v
/-- Any subgraph in `IsEnamiTorus` has no isolated vertices. -/
theorem IsEnamiTorus.no_isolated (h : IsEnamiTorus H) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := by
  rw [isEnamiTorus_iff] at h; rcases h with h222 | ⟨m, _, h2m⟩ | ⟨m, _, h11⟩
  · exact no_isolated_of_iso h222 (completeTripartiteGraph_no_isolated (by decide)) v
  · exact no_isolated_of_iso h2m (completeBipartiteGraph_fin_no_isolated (by decide) (by omega)) v
  · exact no_isolated_of_iso h11
      (completeTripartiteGraph_no_isolated (Or.inl ⟨by decide, by decide⟩)) v
/-- Any subgraph in `IsEnamiKleinBottle` has no isolated vertices. -/
theorem IsEnamiKleinBottle.no_isolated (h : IsEnamiKleinBottle H) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := by
  rw [isEnamiKleinBottle_iff] at h
  rcases h with ⟨m, _, h2m⟩ | ⟨m, _, h11⟩ | h1 | h2 | h3 | h4 | h5 | h6
  · exact no_isolated_of_iso h2m (completeBipartiteGraph_fin_no_isolated (by decide) (by omega)) v
  · exact no_isolated_of_iso h11
      (completeTripartiteGraph_no_isolated (Or.inl ⟨by decide, by decide⟩)) v
  · exact no_isolated_of_iso h1 kleinA1_no_isolated v
  · exact no_isolated_of_iso h2 kleinA2_no_isolated v
  · exact no_isolated_of_iso h3 kleinA3_no_isolated v
  · exact no_isolated_of_iso h4 kleinA4_no_isolated v
  · exact no_isolated_of_iso h5 kleinA5_no_isolated v
  · exact no_isolated_of_iso h6 kleinA6_no_isolated v
/-- Any subgraph in `IsStrongProjective` has no isolated vertices. -/
theorem IsStrongProjective.no_isolated (h : IsStrongProjective H) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := h.isEnamiProjective.no_isolated v
/-- Any subgraph in `IsStrongTorus` has no isolated vertices. -/
theorem IsStrongTorus.no_isolated (h : IsStrongTorus H) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := h.isEnamiTorus.no_isolated v
/-- Any subgraph in `IsStrongKleinBottle` has no isolated vertices. -/
theorem IsStrongKleinBottle.no_isolated (h : IsStrongKleinBottle H) (v : H.verts) :
    ∃ w : H.verts, H.coe.Adj v w := h.isEnamiKleinBottle.no_isolated v

/-- Every subgraph in `IsEnamiProjective` equals `edgeSubgraph G H.edgeSet`. -/
theorem IsEnamiProjective.eq_edgeSubgraph (h : IsEnamiProjective H) :
    H = edgeSubgraph G H.edgeSet := eq_edgeSubgraph_of_no_isolated H h.no_isolated
/-- Every subgraph in `IsEnamiTorus` equals `edgeSubgraph G H.edgeSet`. -/
theorem IsEnamiTorus.eq_edgeSubgraph (h : IsEnamiTorus H) :
    H = edgeSubgraph G H.edgeSet := eq_edgeSubgraph_of_no_isolated H h.no_isolated
/-- Every subgraph in `IsEnamiKleinBottle` equals `edgeSubgraph G H.edgeSet`. -/
theorem IsEnamiKleinBottle.eq_edgeSubgraph (h : IsEnamiKleinBottle H) :
    H = edgeSubgraph G H.edgeSet := eq_edgeSubgraph_of_no_isolated H h.no_isolated
/-- Every subgraph in `IsStrongProjective` equals `edgeSubgraph G H.edgeSet`. -/
theorem IsStrongProjective.eq_edgeSubgraph (h : IsStrongProjective H) :
    H = edgeSubgraph G H.edgeSet := eq_edgeSubgraph_of_no_isolated H h.no_isolated
/-- Every subgraph in `IsStrongTorus` equals `edgeSubgraph G H.edgeSet`. -/
theorem IsStrongTorus.eq_edgeSubgraph (h : IsStrongTorus H) :
    H = edgeSubgraph G H.edgeSet := eq_edgeSubgraph_of_no_isolated H h.no_isolated
/-- Every subgraph in `IsStrongKleinBottle` equals `edgeSubgraph G H.edgeSet`. -/
theorem IsStrongKleinBottle.eq_edgeSubgraph (h : IsStrongKleinBottle H) :
    H = edgeSubgraph G H.edgeSet := eq_edgeSubgraph_of_no_isolated H h.no_isolated
end

section
variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
/-- Transport equivalence on `IsEnamiProjective` subgraphs induced by `φ : G ≃g G'`. -/
def enamiProjectiveEquiv : {H : G.Subgraph // IsEnamiProjective H} ≃
    {H' : G'.Subgraph // IsEnamiProjective H'} := Equiv.subtypeEquiv (mapEquiv φ) fun H ↦ by
  simp only [mapEquiv_apply, isEnamiProjective_iff, nonempty_iso_map_iff]
/-- Transport equivalence on `IsEnamiTorus` subgraphs induced by `φ : G ≃g G'`. -/
def enamiTorusEquiv :
    {H : G.Subgraph // IsEnamiTorus H} ≃ {H' : G'.Subgraph // IsEnamiTorus H'} :=
  Equiv.subtypeEquiv (mapEquiv φ) fun H ↦ by
    simp only [mapEquiv_apply, isEnamiTorus_iff, nonempty_iso_map_iff]
/-- Transport equivalence on `IsEnamiKleinBottle` subgraphs induced by `φ : G ≃g G'`. -/
def enamiKleinBottleEquiv : {H : G.Subgraph // IsEnamiKleinBottle H} ≃
    {H' : G'.Subgraph // IsEnamiKleinBottle H'} := Equiv.subtypeEquiv (mapEquiv φ) fun H ↦ by
  simp only [mapEquiv_apply, isEnamiKleinBottle_iff, nonempty_iso_map_iff]
/-- Transport equivalence on `IsStrongProjective` subgraphs induced by `φ : G ≃g G'`. -/
def strongProjectiveEquiv : {H : G.Subgraph // IsStrongProjective H} ≃
    {H' : G'.Subgraph // IsStrongProjective H'} := Equiv.subtypeEquiv (mapEquiv φ) fun H ↦ by
  simp only [mapEquiv_apply, isStrongProjective_iff, nonempty_iso_map_iff]
/-- Transport equivalence on `IsStrongTorus` subgraphs induced by `φ : G ≃g G'`. -/
def strongTorusEquiv :
    {H : G.Subgraph // IsStrongTorus H} ≃ {H' : G'.Subgraph // IsStrongTorus H'} :=
  Equiv.subtypeEquiv (mapEquiv φ) fun H ↦ by
    simp only [mapEquiv_apply, isStrongTorus_iff, nonempty_iso_map_iff, isStrongK2m_map_iff]
/-- Transport equivalence on `IsStrongKleinBottle` subgraphs induced by `φ : G ≃g G'`. -/
def strongKleinBottleEquiv : {H : G.Subgraph // IsStrongKleinBottle H} ≃
    {H' : G'.Subgraph // IsStrongKleinBottle H'} := Equiv.subtypeEquiv (mapEquiv φ) fun H ↦ by
  simp only [mapEquiv_apply, isStrongKleinBottle_iff, nonempty_iso_map_iff, isStrongK2m_map_iff]

@[simp] theorem enamiProjectiveEquiv_apply (H : {H : G.Subgraph // IsEnamiProjective H}) :
    (enamiProjectiveEquiv φ H).1 = H.1.map φ.toHom := rfl
@[simp] theorem enamiProjectiveEquiv_symm_apply
    (H' : {H' : G'.Subgraph // IsEnamiProjective H'}) :
    ((enamiProjectiveEquiv φ).symm H').1 = H'.1.map φ.symm.toHom := rfl
@[simp] theorem enamiTorusEquiv_apply (H : {H : G.Subgraph // IsEnamiTorus H}) :
    (enamiTorusEquiv φ H).1 = H.1.map φ.toHom := rfl
@[simp] theorem enamiTorusEquiv_symm_apply (H' : {H' : G'.Subgraph // IsEnamiTorus H'}) :
    ((enamiTorusEquiv φ).symm H').1 = H'.1.map φ.symm.toHom := rfl
@[simp] theorem enamiKleinBottleEquiv_apply
    (H : {H : G.Subgraph // IsEnamiKleinBottle H}) :
    (enamiKleinBottleEquiv φ H).1 = H.1.map φ.toHom := rfl
@[simp] theorem enamiKleinBottleEquiv_symm_apply
    (H' : {H' : G'.Subgraph // IsEnamiKleinBottle H'}) :
    ((enamiKleinBottleEquiv φ).symm H').1 = H'.1.map φ.symm.toHom := rfl
@[simp] theorem strongProjectiveEquiv_apply (H : {H : G.Subgraph // IsStrongProjective H}) :
    (strongProjectiveEquiv φ H).1 = H.1.map φ.toHom := rfl
@[simp] theorem strongProjectiveEquiv_symm_apply
    (H' : {H' : G'.Subgraph // IsStrongProjective H'}) :
    ((strongProjectiveEquiv φ).symm H').1 = H'.1.map φ.symm.toHom := rfl
@[simp] theorem strongTorusEquiv_apply (H : {H : G.Subgraph // IsStrongTorus H}) :
    (strongTorusEquiv φ H).1 = H.1.map φ.toHom := rfl
@[simp] theorem strongTorusEquiv_symm_apply (H' : {H' : G'.Subgraph // IsStrongTorus H'}) :
    ((strongTorusEquiv φ).symm H').1 = H'.1.map φ.symm.toHom := rfl
@[simp] theorem strongKleinBottleEquiv_apply
    (H : {H : G.Subgraph // IsStrongKleinBottle H}) :
    (strongKleinBottleEquiv φ H).1 = H.1.map φ.toHom := rfl
@[simp] theorem strongKleinBottleEquiv_symm_apply
    (H' : {H' : G'.Subgraph // IsStrongKleinBottle H'}) :
    ((strongKleinBottleEquiv φ).symm H').1 = H'.1.map φ.symm.toHom := rfl
end

end Subgraph

section
variable {V W : Type*} (G : SimpleGraph V) (K : SimpleGraph W) (hni : ∀ w : W, ∃ u : W, K.Adj w u)

/-- Subgraphs of `G` isomorphic to `K` (without isolated vertices) correspond bijectively to edge
subsets `S ⊆ G.edgeSet` whose edge-induced subgraph is isomorphic to `K`. -/
def subgraphIsoEquivEdgeSet : {H : G.Subgraph // Nonempty (H.coe ≃g K)} ≃
    {S : Set (Sym2 V) // S ⊆ G.edgeSet ∧ EdgeSubgraphIso G S K} where
  toFun H := ⟨H.1.edgeSet, H.1.edgeSet_subset,
    by rw [edgeSubgraphIso_iff, ← Subgraph.eq_edgeSubgraph_of_iso H.2 hni]; exact H.2⟩
  invFun S := ⟨edgeSubgraph G S.1, S.2.2⟩
  left_inv H := Subtype.ext (Subgraph.eq_edgeSubgraph_of_iso H.2 hni).symm
  right_inv S := Subtype.ext ((edgeSubgraph_edgeSet G S.1).trans (Set.inter_eq_left.mpr S.2.1))
@[simp] theorem subgraphIsoEquivEdgeSet_apply (H : {H : G.Subgraph // Nonempty (H.coe ≃g K)}) :
    (subgraphIsoEquivEdgeSet G K hni H).1 = H.1.edgeSet := rfl
@[simp] theorem subgraphIsoEquivEdgeSet_symm_apply
    (S : {S : Set (Sym2 V) // S ⊆ G.edgeSet ∧ EdgeSubgraphIso G S K}) :
    ((subgraphIsoEquivEdgeSet G K hni).symm S).1 = edgeSubgraph G S.1 := rfl
end

/-- Subgraphs of `G` satisfying `Subgraph.IsStrongK2m m` (`1 ≤ m`) correspond bijectively to edge
subsets `S ⊆ G.edgeSet` satisfying `IsStrongK2mSubgraph G S m`. -/
def subgraphStrongK2mEquivEdgeSet {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) :
    {H : G.Subgraph // Subgraph.IsStrongK2m H m} ≃
      {S : Set (Sym2 V) // S ⊆ G.edgeSet ∧ IsStrongK2mSubgraph G S m} where
  toFun H := ⟨H.1.edgeSet, H.1.edgeSet_subset, by
    obtain ⟨e, he⟩ := H.2
    have heq := Subgraph.eq_edgeSubgraph_of_iso ⟨e⟩
      (completeBipartiteGraph_fin_no_isolated (by decide : 1 ≤ 2) hm)
    rw [← Subgraph.isStrongK2m_edgeSubgraph_iff, ← heq]; exact ⟨e, he⟩⟩
  invFun S := ⟨edgeSubgraph G S.1, S.2.2⟩
  left_inv H := Subtype.ext <| by
    obtain ⟨e, _⟩ := H.2
    exact (Subgraph.eq_edgeSubgraph_of_iso ⟨e⟩
      (completeBipartiteGraph_fin_no_isolated (by decide : 1 ≤ 2) hm)).symm
  right_inv S := Subtype.ext <| (edgeSubgraph_edgeSet G S.1).trans (Set.inter_eq_left.mpr S.2.1)
@[simp] theorem subgraphStrongK2mEquivEdgeSet_apply {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (hm : 1 ≤ m) (H : {H : G.Subgraph // Subgraph.IsStrongK2m H m}) :
    (subgraphStrongK2mEquivEdgeSet G hm H).1 = H.1.edgeSet := rfl
@[simp] theorem subgraphStrongK2mEquivEdgeSet_symm_apply {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (hm : 1 ≤ m) (S : {S : Set (Sym2 V) // S ⊆ G.edgeSet ∧ IsStrongK2mSubgraph G S m}) :
    ((subgraphStrongK2mEquivEdgeSet G hm).symm S).1 = edgeSubgraph G S.1 := rfl

end Papers.arxiv_2407_17972
