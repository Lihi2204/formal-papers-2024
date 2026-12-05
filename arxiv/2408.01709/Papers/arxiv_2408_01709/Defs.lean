/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions and Spectral-Graph Utilities for `arxiv-2408.01709`

Defines the extremal graphs `Y_{n,2,q}` (`matchingTuranGraph`), `T_{n,2,q}` (`starTuranGraph`),
and the `C_4`-augmented bipartite Turán graph (`c4TuranGraph`), together with the paper's
`ε`-far-from-bipartite predicate (`IsFarFromBipartite`), the vertex triangle covering number
`τ_3(G)` (`triangleCoveringNumber`), and shared Rayleigh, Perron-vector, quadratic-form
(`dotProduct_adjMatrix_mulVec_eq`), and Turán-graph utilities.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Extremal Graph Constructions: `Y_{n,2,q}`, `T_{n,2,q}`, and `T_{n,2} + C_4` -/

/-- The matching of `q` pairwise disjoint edges `{(4*i, 4*i+2) : i < q}` embedded inside the
even-indexed (larger) partite set `{v : Fin n | v.1 % 2 = 0}` of `turanGraph n 2`. -/
def matchingOnEven (n q : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    ∃ i < q, (u.1 = 4 * i ∧ v.1 = 4 * i + 2) ∨ (u.1 = 4 * i + 2 ∧ v.1 = 4 * i)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨i, hi, Or.inr ⟨hv, hu⟩⟩
    · exact ⟨i, hi, Or.inl ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨i, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega⟩

/-- Decidability of adjacency for `matchingOnEven`. -/
instance instDecidableRelMatchingOnEven (n q : ℕ) : DecidableRel (matchingOnEven n q).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (∃ i < q,
    (u.1 = 4 * i ∧ v.1 = 4 * i + 2) ∨ (u.1 = 4 * i + 2 ∧ v.1 = 4 * i)))

/-- Adjacency characterization of `matchingOnEven`. -/
@[simp]
theorem matchingOnEven_adj (n q : ℕ) (u v : Fin n) :
    (matchingOnEven n q).Adj u v ↔
      ∃ i < q, (u.1 = 4 * i ∧ v.1 = 4 * i + 2) ∨ (u.1 = 4 * i + 2 ∧ v.1 = 4 * i) := by
  rfl

/-- The graph `Y_{n,2,q}` obtained from the bipartite Turán graph `T_{n,2}` by embedding `q`
pairwise disjoint edges into the larger partite set of size `⌈n/2⌉`. -/
def matchingTuranGraph (n q : ℕ) : SimpleGraph (Fin n) :=
  turanGraph n 2 ⊔ matchingOnEven n q

/-- Decidability of adjacency for `matchingTuranGraph`. -/
instance instDecidableRelMatchingTuranGraph (n q : ℕ) :
    DecidableRel (matchingTuranGraph n q).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((turanGraph n 2).Adj u v ∨ (matchingOnEven n q).Adj u v))

/-- Definitional unfolding of `matchingTuranGraph`. -/
theorem matchingTuranGraph_def (n q : ℕ) :
    matchingTuranGraph n q = turanGraph n 2 ⊔ matchingOnEven n q := by
  rfl

/-- Adjacency characterization of `matchingTuranGraph`. -/
@[simp]
theorem matchingTuranGraph_adj (n q : ℕ) (u v : Fin n) :
    (matchingTuranGraph n q).Adj u v ↔
      (u.1 % 2 ≠ v.1 % 2) ∨
        ∃ i < q, (u.1 = 4 * i ∧ v.1 = 4 * i + 2) ∨ (u.1 = 4 * i + 2 ∧ v.1 = 4 * i) := by
  simp [matchingTuranGraph, turanGraph_adj]

/-- The star `K_{1,q}` with center `0` and leaves `2, 4, ..., 2*q` embedded inside the even-indexed
(larger) partite set of `turanGraph n 2`. -/
def starOnEven (n q : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.1 = 0 ∧ ∃ i < q, v.1 = 2 * (i + 1)) ∨ (v.1 = 0 ∧ ∃ i < q, u.1 = 2 * (i + 1))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hu, i, _, hv⟩ | ⟨hv, i, _, hu⟩ <;> omega⟩

/-- Decidability of adjacency for `starOnEven`. -/
instance instDecidableRelStarOnEven (n q : ℕ) : DecidableRel (starOnEven n q).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = 0 ∧ ∃ i < q, v.1 = 2 * (i + 1)) ∨ (v.1 = 0 ∧ ∃ i < q, u.1 = 2 * (i + 1))))

/-- Adjacency characterization of `starOnEven`. -/
@[simp]
theorem starOnEven_adj (n q : ℕ) (u v : Fin n) :
    (starOnEven n q).Adj u v ↔
      (u.1 = 0 ∧ ∃ i < q, v.1 = 2 * (i + 1)) ∨ (v.1 = 0 ∧ ∃ i < q, u.1 = 2 * (i + 1)) := by
  rfl

/-- The graph `T_{n,2,q}` obtained from the bipartite Turán graph `T_{n,2}` by embedding a star
`K_{1,q}` into the larger partite set of size `⌈n/2⌉`. -/
def starTuranGraph (n q : ℕ) : SimpleGraph (Fin n) :=
  turanGraph n 2 ⊔ starOnEven n q

/-- Decidability of adjacency for `starTuranGraph`. -/
instance instDecidableRelStarTuranGraph (n q : ℕ) : DecidableRel (starTuranGraph n q).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((turanGraph n 2).Adj u v ∨ (starOnEven n q).Adj u v))

/-- Definitional unfolding of `starTuranGraph`. -/
theorem starTuranGraph_def (n q : ℕ) :
    starTuranGraph n q = turanGraph n 2 ⊔ starOnEven n q := by
  rfl

/-- Adjacency characterization of `starTuranGraph`. -/
@[simp]
theorem starTuranGraph_adj (n q : ℕ) (u v : Fin n) :
    (starTuranGraph n q).Adj u v ↔
      (u.1 % 2 ≠ v.1 % 2) ∨
        (u.1 = 0 ∧ ∃ i < q, v.1 = 2 * (i + 1)) ∨ (v.1 = 0 ∧ ∃ i < q, u.1 = 2 * (i + 1)) := by
  simp [starTuranGraph, turanGraph_adj]

/-- A 4-cycle on vertices `{0, 2, 4, 6}` (with edges `{0,2}, {2,4}, {4,6}, {6,0}`) inside the
even-indexed partite set of `turanGraph n 2`. -/
def c4OnEven (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    ((u.1 = 0 ∨ u.1 = 4) ∧ (v.1 = 2 ∨ v.1 = 6)) ∨
      ((v.1 = 0 ∨ v.1 = 4) ∧ (u.1 = 2 ∨ u.1 = 6))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Decidability of adjacency for `c4OnEven`. -/
instance instDecidableRelC4OnEven (n : ℕ) : DecidableRel (c4OnEven n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u.1 = 0 ∨ u.1 = 4) ∧ (v.1 = 2 ∨ v.1 = 6)) ∨
      ((v.1 = 0 ∨ v.1 = 4) ∧ (u.1 = 2 ∨ u.1 = 6))))

/-- Adjacency characterization of `c4OnEven`. -/
@[simp]
theorem c4OnEven_adj (n : ℕ) (u v : Fin n) :
    (c4OnEven n).Adj u v ↔
      ((u.1 = 0 ∨ u.1 = 4) ∧ (v.1 = 2 ∨ v.1 = 6)) ∨
        ((v.1 = 0 ∨ v.1 = 4) ∧ (u.1 = 2 ∨ u.1 = 6)) := by
  rfl

/-- The graph obtained from `T_{n,2}` by embedding a 4-cycle `C_4` into the larger partite set. -/
def c4TuranGraph (n : ℕ) : SimpleGraph (Fin n) :=
  turanGraph n 2 ⊔ c4OnEven n

/-- Decidability of adjacency for `c4TuranGraph`. -/
instance instDecidableRelC4TuranGraph (n : ℕ) : DecidableRel (c4TuranGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((turanGraph n 2).Adj u v ∨ (c4OnEven n).Adj u v))

/-- Definitional unfolding of `c4TuranGraph`. -/
theorem c4TuranGraph_def (n : ℕ) :
    c4TuranGraph n = turanGraph n 2 ⊔ c4OnEven n := by
  rfl

/-- Adjacency characterization of `c4TuranGraph`. -/
@[simp]
theorem c4TuranGraph_adj (n : ℕ) (u v : Fin n) :
    (c4TuranGraph n).Adj u v ↔
      (u.1 % 2 ≠ v.1 % 2) ∨
        ((u.1 = 0 ∨ u.1 = 4) ∧ (v.1 = 2 ∨ v.1 = 6)) ∨
          ((v.1 = 0 ∨ v.1 = 4) ∧ (u.1 = 2 ∨ u.1 = 6)) := by
  simp [c4TuranGraph, turanGraph_adj]

/-- For `q = 1`, `Y_{n,2,1}` and `T_{n,2,1}` coincide identically. -/
theorem matchingTuranGraph_one_eq_starTuranGraph (n : ℕ) :
    matchingTuranGraph n 1 = starTuranGraph n 1 := by
  ext u v
  simp only [matchingTuranGraph_adj, starTuranGraph_adj]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · right
    rcases h with ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact Or.inl ⟨hu, 0, by omega, by omega⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact Or.inr ⟨hv, 0, by omega, by omega⟩
  · exact Or.inl h
  · right
    rcases h with ⟨hu, i, hi, hv⟩ | ⟨hv, i, hi, hu⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨0, by omega, Or.inl ⟨hu, by omega⟩⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨0, by omega, Or.inr ⟨by omega, hv⟩⟩

/-- `T_{n,2}` is a subgraph of `Y_{n,2,q}`. -/
theorem turanGraph_le_matchingTuranGraph (n q : ℕ) :
    turanGraph n 2 ≤ matchingTuranGraph n q :=
  le_sup_left

/-- `T_{n,2}` is a subgraph of `T_{n,2,q}`. -/
theorem turanGraph_le_starTuranGraph (n q : ℕ) :
    turanGraph n 2 ≤ starTuranGraph n q :=
  le_sup_left

/-- `T_{n,2}` is a subgraph of `c4TuranGraph n`. -/
theorem turanGraph_le_c4TuranGraph (n : ℕ) :
    turanGraph n 2 ≤ c4TuranGraph n :=
  le_sup_left

/-! ### 2. `ε`-Far from Bipartite and Triangle Covering Number `τ_3(G)` -/

section FarFromBipartite

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is `ε`-far from being bipartite if every bipartite subgraph `G' ≤ G`
satisfies `e(G') ≤ e(G) - ε` (Section 3.3 of the paper). -/
def IsFarFromBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : Prop :=
  ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    G' ≤ G → G'.IsBipartite → (G'.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - ε

/-- Definitional unfolding of `IsFarFromBipartite`. -/
theorem isFarFromBipartite_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    IsFarFromBipartite G ε ↔
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        G' ≤ G → G'.IsBipartite → (G'.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - ε := by
  rfl

/-- `IsFarFromBipartite G ε` is equivalent to `ε ≤ G.bipartiteDist`, where `G.bipartiteDist` is
the canonical bipartite edit distance from `PaperLib`. -/
theorem isFarFromBipartite_iff_le_bipartiteDist [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    IsFarFromBipartite G ε ↔ ε ≤ (G.bipartiteDist : ℝ) := by
  constructor
  · intro hfar
    obtain ⟨S, T, hmax⟩ := G.exists_isMaxCut
    classical
    let G' : SimpleGraph V := G.between (S : Set V) (T : Set V)
    have hle : G' ≤ G := fun _ _ huv ↦ huv.1
    have hbip : G'.IsBipartite := by
      refine ⟨Coloring.mk (fun v ↦ if v ∈ S then (0 : Fin 2) else 1) ?_⟩
      intro u v huv
      rcases huv.2 with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
      · have hvS : v ∉ S := Finset.disjoint_right.mp hmax.1.1 hvT
        simp [Finset.mem_coe.mp huS, hvS]
      · have huS : u ∉ S := Finset.disjoint_right.mp hmax.1.1 huT
        simp [huS, Finset.mem_coe.mp hvS]
    have hcard : G'.edgeFinset.card = G.maxCutSize := by
      rw [← G.cutEdgeCount_eq_card_edgeFinset_between hmax.1.1]
      exact (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hmax).2
    have h1 := hfar G' hle hbip
    rw [hcard] at h1
    have hadd : (G.bipartiteDist : ℝ) + (G.maxCutSize : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.bipartiteDist_add_maxCutSize
    linarith
  · intro hε G' _ hle hbip
    obtain ⟨c⟩ := hbip
    let S : Finset V := Finset.univ.filter (fun v ↦ c v = 0)
    let T : Finset V := Finset.univ.filter (fun v ↦ c v = 1)
    have hpart : IsBipartition S T := by
      rw [isBipartition_iff]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hvS hvT
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvT
        omega
      · ext v
        simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hlt := (c v).isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext (by omega)
    have hG'_le : G' ≤ G.between (S : Set V) (T : Set V) := by
      intro u v huv
      refine ⟨hle huv, ?_⟩
      have hne : c u ≠ c v := c.valid huv
      simp only [Finset.mem_coe, S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu : (c u).1 = 0 ∨ (c u).1 = 1 := by omega
      have hv : (c v).1 = 0 ∨ (c v).1 = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · exact absurd (Fin.ext (hu0.trans hv0.symm)) hne
      · exact Or.inl ⟨Fin.ext hu0, Fin.ext hv1⟩
      · exact Or.inr ⟨Fin.ext hu1, Fin.ext hv0⟩
      · exact absurd (Fin.ext (hu1.trans hv1.symm)) hne
    classical
    have hcard_le : G'.edgeFinset.card ≤ G.cutEdgeCount S T := by
      rw [G.cutEdgeCount_eq_card_edgeFinset_between hpart.1]
      exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hG'_le)
    have hcut_le : G.cutEdgeCount S T ≤ G.maxCutSize := G.cutEdgeCount_le_maxCutSize hpart
    have hadd : (G.bipartiteDist : ℝ) + (G.maxCutSize : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.bipartiteDist_add_maxCutSize
    have h1 : (G'.edgeFinset.card : ℝ) ≤ (G.maxCutSize : ℝ) := by
      exact_mod_cast hcard_le.trans hcut_le
    linarith

/-- If `G` is `ε`-far from being bipartite, then every bipartition `(S, T)` satisfies
`ε ≤ e(S) + e(T)`. -/
theorem IsFarFromBipartite.le_induce_add_induce [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} (hfar : IsFarFromBipartite G ε) {S T : Finset V}
    (hST : IsBipartition S T) :
    ε ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) := by
  have h1 : ε ≤ (G.bipartiteDist : ℝ) := (isFarFromBipartite_iff_le_bipartiteDist G ε).mp hfar
  have h2 : (G.bipartiteDist : ℝ) ≤
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast G.bipartiteDist_le_card_edgeFinset_induce_add hST
  exact h1.trans h2

/-- If `G` is NOT `ε`-far from being bipartite, then there exists a bipartition `(S, T)` with
`e(S) + e(T) < ε`. -/
theorem exists_isBipartition_induce_add_lt_of_not_isFarFromBipartite [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hnot : ¬ IsFarFromBipartite G ε) :
    ∃ S T : Finset V, IsBipartition S T ∧
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (T : Set V)).edgeFinset.card : ℝ) < ε := by
  have hlt : (G.bipartiteDist : ℝ) < ε :=
    lt_of_not_ge (mt (isFarFromBipartite_iff_le_bipartiteDist G ε).mpr hnot)
  obtain ⟨S, T, hmax⟩ := G.exists_isMaxCut
  refine ⟨S, T, hmax.1, ?_⟩
  have heq : ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (T : Set V)).edgeFinset.card : ℝ) = (G.bipartiteDist : ℝ) := by
    exact_mod_cast hmax.card_edgeFinset_induce_add_eq_bipartiteDist
  linarith

end FarFromBipartite

section TriangleCover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex set `S` is a triangle cover (hitting set for triangles) of `G` if `S` intersects
every triangle of `G`. -/
def IsTriangleCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ t ∈ G.cliqueFinset 3, (t ∩ S).Nonempty

/-- Decidability of `IsTriangleCover`. -/
instance instDecidableIsTriangleCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsTriangleCover G S) :=
  inferInstanceAs (Decidable (∀ t ∈ G.cliqueFinset 3, (t ∩ S).Nonempty))

/-- Definitional unfolding of `IsTriangleCover`. -/
theorem isTriangleCover_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsTriangleCover G S ↔ ∀ t ∈ G.cliqueFinset 3, (t ∩ S).Nonempty := by
  rfl

/-- The full vertex set `Finset.univ` is always a triangle cover. -/
theorem isTriangleCover_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTriangleCover G Finset.univ := by
  intro t ht
  rw [Finset.inter_univ]
  have hcard : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp ht).2
  exact Finset.card_pos.mp (by omega)

/-- The triangle covering number `τ_3(G)`: the minimum cardinality of a vertex set hitting every
triangle of `G`. -/
def triangleCoveringNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter (IsTriangleCover G)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTriangleCover_univ G⟩⟩ Finset.card

/-- Definitional unfolding of `triangleCoveringNumber`. -/
theorem triangleCoveringNumber_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleCoveringNumber G =
      ((Finset.univ : Finset (Finset V)).filter (IsTriangleCover G)).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTriangleCover_univ G⟩⟩
        Finset.card := by
  rfl

/-- Every triangle cover `S` has cardinality at least `τ_3(G)`. -/
theorem triangleCoveringNumber_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsTriangleCover G S) :
    triangleCoveringNumber G ≤ S.card :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- There exists a triangle cover achieving `triangleCoveringNumber G`. -/
theorem exists_isTriangleCover_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, IsTriangleCover G S ∧ S.card = triangleCoveringNumber G := by
  have hne : ((Finset.univ : Finset (Finset V)).filter (IsTriangleCover G)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTriangleCover_univ G⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hmin.symm⟩

/-- For any bipartition `(S, T)`, `τ_3(G) ≤ e(S) + e(T)`, since picking one endpoint of every
edge in `G[S]` and `G[T]` hits all triangles. -/
theorem triangleCoveringNumber_le_induce_add_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) :
    triangleCoveringNumber G ≤
      (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card := by
  classical
  let pick : Sym2 V → V := fun e ↦ e.out.1
  let E_S : Finset (Sym2 V) := (G.induce (S : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_T : Finset (Sym2 V) := (G.induce (T : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let C : Finset V := (E_S ∪ E_T).image pick
  have hcover : IsTriangleCover G C := by
    intro t ht
    obtain ⟨hcl, hcard⟩ := SimpleGraph.mem_cliqueFinset_iff.mp ht
    rw [Finset.card_eq_three] at hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
    have hab_adj : G.Adj a b := hcl (by simp) (by simp) hab
    have hac_adj : G.Adj a c := hcl (by simp) (by simp) hac
    have hbc_adj : G.Adj b c := hcl (by simp) (by simp) hbc
    have hmem_pair : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
        G.Adj x y → ((x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T)) →
        ({a, b, c} ∩ C).Nonempty := by
      intro x y hx hy hxy hsame
      have he : s(x, y) ∈ E_S ∪ E_T := by
        rcases hsame with ⟨hxS, hyS⟩ | ⟨hxT, hyT⟩
        · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), ?_, rfl⟩)
          rw [SimpleGraph.mem_edgeFinset]
          exact hxy
        · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s(⟨x, hxT⟩, ⟨y, hyT⟩), ?_, rfl⟩)
          rw [SimpleGraph.mem_edgeFinset]
          exact hxy
      refine ⟨pick s(x, y), Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨s(x, y), he, rfl⟩⟩⟩
      have hmem_out : pick s(x, y) ∈ s(x, y) := by
        have h : (Quot.out s(x, y)).1 ∈ s((Quot.out s(x, y)).1, (Quot.out s(x, y)).2) :=
          Sym2.mem_mk_left _ _
        change (Quot.out s(x, y)).1 ∈ Quot.mk _ (Quot.out s(x, y)) at h
        rwa [Quot.out_eq] at h
      rw [Sym2.mem_iff] at hmem_out
      rcases hmem_out with hpx | hpy
      · rw [hpx]; exact hx
      · rw [hpy]; exact hy
    rcases hST.mem_or_mem a with haS | haT <;>
      rcases hST.mem_or_mem b with hbS | hbT <;>
      rcases hST.mem_or_mem c with hcS | hcT
    · exact hmem_pair a b (by simp) (by simp) hab_adj (Or.inl ⟨haS, hbS⟩)
    · exact hmem_pair a b (by simp) (by simp) hab_adj (Or.inl ⟨haS, hbS⟩)
    · exact hmem_pair a c (by simp) (by simp) hac_adj (Or.inl ⟨haS, hcS⟩)
    · exact hmem_pair b c (by simp) (by simp) hbc_adj (Or.inr ⟨hbT, hcT⟩)
    · exact hmem_pair b c (by simp) (by simp) hbc_adj (Or.inl ⟨hbS, hcS⟩)
    · exact hmem_pair a c (by simp) (by simp) hac_adj (Or.inr ⟨haT, hcT⟩)
    · exact hmem_pair a b (by simp) (by simp) hab_adj (Or.inr ⟨haT, hbT⟩)
    · exact hmem_pair a b (by simp) (by simp) hab_adj (Or.inr ⟨haT, hbT⟩)
  calc
    triangleCoveringNumber G ≤ C.card := triangleCoveringNumber_le_card hcover
    _ ≤ (E_S ∪ E_T).card := Finset.card_image_le
    _ ≤ E_S.card + E_T.card := Finset.card_union_le _ _
    _ = (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card := by
      simp [E_S, E_T]

end TriangleCover

/-! ### 3. General Spectral Radius & Perron-Vector Utilities -/

section SpectralUtils

variable {V : Type*} [Fintype V]

/-- Entrywise expansion of `G.adjMatrix ℝ *ᵥ x`. -/
theorem adjMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.adjMatrix ℝ *ᵥ x) v = ∑ w ∈ G.neighborFinset v, x w := by
  classical
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Quadratic form expansion: `x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ v, x v * ∑ w ∈ N(v), x w`. -/
theorem dotProduct_adjMatrix_mulVec_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ v : V, x v * ∑ w ∈ G.neighborFinset v, x w := by
  simp only [dotProduct, adjMatrix_mulVec_apply]

/-- Quadratic form expressed as twice the sum over undirected edges. -/
theorem dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩ e := by
  classical
  have h1 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ d : G.Dart, x d.fst * x d.snd := by
    rw [dotProduct_adjMatrix_mulVec_eq]
    trans ∑ v : V, ∑ w ∈ G.neighborFinset v, x v * x w
    · exact Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
    · symm
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset V))
        (g := fun d : G.Dart ↦ d.fst) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [G.dart_fst_fiber v, Finset.sum_image]
      · refine Finset.sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
        · intro w _
          exact (G.mem_neighborFinset v w.1).mpr w.2
        · intro w₁ _ w₂ _ h
          exact Subtype.ext h
        · intro w hw
          exact ⟨⟨w, (G.mem_neighborFinset v w).mp hw⟩, Finset.mem_univ _, rfl⟩
        · intro _ _
          rfl
      · intro _ _ _ _ hab
        exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) hab)
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset)
    (g := fun d : G.Dart ↦ d.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = e).card = 2 := by
    simpa using G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)
  have hval : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
      x d.fst * x d.snd = Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm _ _⟩ e := by
    intro d hd
    have hde : d.edge = e := (Finset.mem_filter.mp hd).2
    rw [← hde]
    rfl
  rw [Finset.sum_congr rfl hval, Finset.sum_const, hfib, nsmul_eq_mul, Nat.cast_ofNat]

/-- Rayleigh degree-average lower bound: `2 * e(G) / n ≤ λ(G)` for nonempty `V`. -/
theorem two_mul_card_edgeFinset_div_le_adjSpectralRadius [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ≤ G.adjSpectralRadius := by
  let ones : V → ℝ := Function.const V 1
  have hne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, by simp [ones]⟩
  have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
    simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) = 2 * (G.edgeFinset.card : ℝ) := by
    rw [dotProduct_adjMatrix_mulVec_eq]
    simp only [ones, Function.const_apply, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hne ?_
  rw [hdot, hquad, div_mul_cancel₀ _ hcard_pos.ne']

/-- Minimum degree lower bound: `δ(G) ≤ λ(G)` for nonempty `V`. -/
theorem minDegree_le_adjSpectralRadius [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.minDegree : ℝ) ≤ G.adjSpectralRadius := by
  have h1 := two_mul_card_edgeFinset_div_le_adjSpectralRadius G
  have hsum : Fintype.card V * G.minDegree ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      Fintype.card V * G.minDegree = ∑ _v : V, G.minDegree := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : (G.minDegree : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hcard_pos, mul_comm]
    exact_mod_cast hsum
  exact h2.trans h1

/-- Maximum degree upper bound: `λ(G) ≤ Δ(G)`. -/
theorem adjSpectralRadius_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (G.maxDegree : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [SimpleGraph.adjSpectralRadius_isEmpty]
    exact Nat.cast_nonneg _
  · obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hv₀_pos : 0 < x v₀ := by
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hx_ne
      have hu_pos : 0 < x u := (hx_nn u).lt_of_ne' hu
      exact hu_pos.trans_le (hv₀_max u (Finset.mem_univ u))
    have hrow : G.adjSpectralRadius * x v₀ = ∑ w ∈ G.neighborFinset v₀, x w := by
      have h := congrFun heig v₀
      rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h.symm
    have hle : ∑ w ∈ G.neighborFinset v₀, x w ≤ (G.maxDegree : ℝ) * x v₀ := by
      calc
        ∑ w ∈ G.neighborFinset v₀, x w ≤ ∑ _w ∈ G.neighborFinset v₀, x v₀ :=
          Finset.sum_le_sum fun w _ ↦ hv₀_max w (Finset.mem_univ w)
        _ = (G.degree v₀ : ℝ) * x v₀ := by
          simp [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ (G.maxDegree : ℝ) * x v₀ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree v₀)) hv₀_pos.le
    exact le_of_mul_le_mul_right (hrow ▸ hle) hv₀_pos

/-- Existence of a Perron eigenvector normalized to have maximum entry `1`. -/
theorem exists_max_one_perronVector [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ (∀ v, x v ≤ 1) ∧ (∃ z : V, x z = 1) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  obtain ⟨u, hu_nn, hu1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  obtain ⟨z, _, hz_max⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hz_pos : 0 < u z := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hu_ne
    exact ((hu_nn w).lt_of_ne' hw).trans_le (hz_max w (Finset.mem_univ w))
  let x : V → ℝ := (u z)⁻¹ • u
  refine ⟨x, fun v ↦ mul_nonneg (inv_nonneg.mpr hz_pos.le) (hu_nn v), fun v ↦ ?_,
    ⟨z, ?_⟩, ?_⟩
  · change (u z)⁻¹ * u v ≤ 1
    rw [inv_mul_le_iff₀ hz_pos, mul_one]
    exact hz_max v (Finset.mem_univ v)
  · change (u z)⁻¹ * u z = 1
    exact inv_mul_cancel₀ hz_pos.ne'
  · rw [Matrix.mulVec_smul, heig, smul_comm]

/-- Cauchy-Schwarz inequality on a finite set: `(∑ u ∈ S, f u)^2 ≤ |S| * ∑ u ∈ S, (f u)^2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ u ∈ S, f u) ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, (f u) ^ 2 := by
  have hnn : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 =
      2 * ((S.card : ℝ) * ∑ u ∈ S, (f u) ^ 2 - (∑ u ∈ S, f u) ^ 2) := by
    have h1 : ∀ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 =
        (S.card : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v ∈ S, f v) + ∑ v ∈ S, (f v) ^ 2 := by
      intro u _
      have : ∀ v ∈ S, (f u - f v) ^ 2 = (f u) ^ 2 - 2 * f u * f v + (f v) ^ 2 := fun v _ ↦ by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [show ∑ x ∈ S, 2 * f x = 2 * ∑ x ∈ S, f x from (Finset.mul_sum _ _ _).symm]
    ring
  linarith

/-- For any bipartition `(S, T)`, the complete bipartite graph `K_{S,T}` satisfies the quadratic
form bound `2 * (∑_{u ∈ S} x u) * (∑_{v ∈ T} x v) ≤ √(|S| * |T|) * (x ⬝ᵥ x)`. -/
theorem completeBipartite_quad_le [DecidableEq V] {S T : Finset V} (hST : IsBipartition S T)
    (x : V → ℝ) :
    2 * (∑ u ∈ S, x u) * (∑ v ∈ T, x v) ≤
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) * (x ⬝ᵥ x) := by
  have hS : (∑ u ∈ S, x u) ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, (x u) ^ 2 :=
    sq_sum_le_card_mul_sum_sq S x
  have hT : (∑ v ∈ T, x v) ^ 2 ≤ (T.card : ℝ) * ∑ v ∈ T, (x v) ^ 2 :=
    sq_sum_le_card_mul_sum_sq T x
  have hsum_sq : (∑ u ∈ S, (x u) ^ 2) + (∑ v ∈ T, (x v) ^ 2) = x ⬝ᵥ x := by
    rw [← Finset.sum_union hST.1, hST.2]
    simp [dotProduct, sq]
  set A := ∑ u ∈ S, (x u) ^ 2
  set B := ∑ v ∈ T, (x v) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : ((∑ u ∈ S, x u) * (∑ v ∈ T, x v)) ^ 2 ≤
      ((S.card : ℝ) * (T.card : ℝ)) * (A * B) := by
    calc
      ((∑ u ∈ S, x u) * (∑ v ∈ T, x v)) ^ 2
          = (∑ u ∈ S, x u) ^ 2 * (∑ v ∈ T, x v) ^ 2 := by ring
      _ ≤ ((S.card : ℝ) * A) * ((T.card : ℝ) * B) :=
        mul_le_mul hS hT (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)
      _ = ((S.card : ℝ) * (T.card : ℝ)) * (A * B) := by ring
  have hAB : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have hsq : (2 * ((∑ u ∈ S, x u) * (∑ v ∈ T, x v))) ^ 2 ≤
      (Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) * (A + B)) ^ 2 := by
    rw [mul_pow (2 : ℝ), mul_pow (Real.sqrt _),
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    calc
      2 ^ 2 * ((∑ u ∈ S, x u) * (∑ v ∈ T, x v)) ^ 2
          ≤ 4 * (((S.card : ℝ) * (T.card : ℝ)) * (A * B)) := by linarith
      _ = ((S.card : ℝ) * (T.card : ℝ)) * (4 * (A * B)) := by ring
      _ ≤ ((S.card : ℝ) * (T.card : ℝ)) * (A + B) ^ 2 :=
        mul_le_mul_of_nonneg_left hAB (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hrhs_nn : 0 ≤ Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) * (A + B) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hA hB)
  have hfin := le_of_sq_le_sq hsq hrhs_nn
  rw [← hsum_sq]
  linarith

end SpectralUtils

/-! ### 4. Basic Properties of `T_{n,2}`, `Y_{n,2,q}`, `T_{n,2,q}`, and `c4TuranGraph n` -/

section TuranFamilies

/-- Even-indexed vertices of `Fin n` (the larger partite set of `T_{n,2}`). -/
def evenPart (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.1 % 2 = 0

/-- Odd-indexed vertices of `Fin n` (the smaller partite set of `T_{n,2}`). -/
def oddPart (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.1 % 2 = 1

/-- Membership in `evenPart n`. -/
@[simp]
theorem mem_evenPart {n : ℕ} {v : Fin n} : v ∈ evenPart n ↔ v.1 % 2 = 0 := by
  simp [evenPart]

/-- Membership in `oddPart n`. -/
@[simp]
theorem mem_oddPart {n : ℕ} {v : Fin n} : v ∈ oddPart n ↔ v.1 % 2 = 1 := by
  simp [oddPart]

/-- `(evenPart n, oddPart n)` is a bipartition of `Fin n`. -/
theorem isBipartition_evenPart_oddPart (n : ℕ) : IsBipartition (evenPart n) (oddPart n) := by
  rw [isBipartition_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_evenPart, mem_oddPart] at hv1 hv2
    omega
  · ext v
    simp only [Finset.mem_union, mem_evenPart, mem_oddPart, Finset.mem_univ, iff_true]
    omega

/-- Cardinality of `evenPart n` is `(n + 1) / 2` (`⌈n/2⌉`). -/
theorem card_evenPart (n : ℕ) : (evenPart n).card = (n + 1) / 2 := by
  have hbij : (evenPart n).card = (Finset.range ((n + 1) / 2)).card := by
    refine Finset.card_bij (fun v _ ↦ v.1 / 2) ?_ ?_ ?_
    · intro v hv
      simp only [mem_evenPart] at hv
      simp only [Finset.mem_range]
      omega
    · intro u hu v hv heq
      simp only [mem_evenPart] at hu hv
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨2 * k, by omega⟩, ?_, ?_⟩
      · simp [mem_evenPart]
      · dsimp; omega
  simpa using hbij

/-- Cardinality of `oddPart n` is `n / 2` (`⌊n/2⌋`). -/
theorem card_oddPart (n : ℕ) : (oddPart n).card = n / 2 := by
  have hsum := (isBipartition_evenPart_oddPart n).card_add_card
  rw [card_evenPart, Fintype.card_fin] at hsum
  omega

/-- Product of the two partite sizes of `T_{n,2}` equals `n ^ 2 / 4`. -/
theorem card_evenPart_mul_card_oddPart (n : ℕ) :
    (evenPart n).card * (oddPart n).card = n ^ 2 / 4 := by
  rw [card_evenPart, card_oddPart]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k) / 2 = k := by omega
    have h3 : (2 * k) ^ 2 / 4 = k * k := by
      have : (2 * k) ^ 2 = 4 * (k * k) := by ring
      omega
    rw [h1, h2, h3]
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (2 * k + 1) ^ 2 / 4 = (k + 1) * k := by
      have : (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by ring
      omega
    rw [h1, h2, h3]

/-- `turanGraph n 2` is connected for `n ≥ 2`. -/
theorem connected_turanGraph_two {n : ℕ} (hn : 2 ≤ n) : (turanGraph n 2).Connected := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u.1 % 2 ≠ v.1 % 2
  · exact ((turanGraph_adj).mpr huv).reachable
  · push Not at huv
    by_cases hu : u.1 % 2 = 0
    · let w : Fin n := ⟨1, by omega⟩
      have huw : (turanGraph n 2).Adj u w := (turanGraph_adj).mpr (by simp [w, hu])
      have hwv : (turanGraph n 2).Adj w v := (turanGraph_adj).mpr (by simp [w, ← huv, hu])
      exact huw.reachable.trans hwv.reachable
    · let w : Fin n := ⟨0, by omega⟩
      have huw : (turanGraph n 2).Adj u w := (turanGraph_adj).mpr (by simp [w]; omega)
      have hwv : (turanGraph n 2).Adj w v := (turanGraph_adj).mpr (by simp [w, ← huv]; omega)
      exact huw.reachable.trans hwv.reachable

/-- `matchingTuranGraph n q` is connected for `n ≥ 2`. -/
theorem connected_matchingTuranGraph {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (matchingTuranGraph n q).Connected :=
  (connected_turanGraph_two hn).mono (turanGraph_le_matchingTuranGraph n q)

/-- `starTuranGraph n q` is connected for `n ≥ 2`. -/
theorem connected_starTuranGraph {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (starTuranGraph n q).Connected :=
  (connected_turanGraph_two hn).mono (turanGraph_le_starTuranGraph n q)

/-- `c4TuranGraph n` is connected for `n ≥ 2`. -/
theorem connected_c4TuranGraph {n : ℕ} (hn : 2 ≤ n) :
    (c4TuranGraph n).Connected :=
  (connected_turanGraph_two hn).mono (turanGraph_le_c4TuranGraph n)

/-- The spectral radius of `T_{n,2}` is `√(⌊n^2 / 4⌋)`. -/
theorem adjSpectralRadius_turanGraph_two (n : ℕ) :
    (turanGraph n 2).adjSpectralRadius = Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) := by
  by_cases hn : n < 2
  · interval_cases n
    · simp
    · have hbot : turanGraph 1 2 = ⊥ := by
        ext u v
        fin_cases u; fin_cases v
        simp
      have hsr : (turanGraph 1 2).adjSpectralRadius =
          (⊥ : SimpleGraph (Fin 1)).adjSpectralRadius := by
        refine SimpleGraph.Iso.adjSpectralRadius_eq ⟨Equiv.refl (Fin 1), ?_⟩
        intro a b
        rw [hbot]
        rfl
      rw [hsr, SimpleGraph.adjSpectralRadius_bot]
      norm_num
  · push Not at hn
    set a : ℝ := ((evenPart n).card : ℝ)
    set b : ℝ := ((oddPart n).card : ℝ)
    have ha : 0 < a := by
      rw [show a = ((evenPart n).card : ℝ) from rfl, card_evenPart]
      exact Nat.cast_pos.mpr (by omega)
    have hb : 0 < b := by
      rw [show b = ((oddPart n).card : ℝ) from rfl, card_oddPart]
      exact Nat.cast_pos.mpr (by omega)
    let v : Fin n → ℝ := fun u ↦ if u.1 % 2 = 0 then Real.sqrt b else Real.sqrt a
    have hv_nn : ∀ u, 0 ≤ v u := fun u ↦ by dsimp [v]; split_ifs <;> exact Real.sqrt_nonneg _
    have hv_ne : v ≠ 0 := by
      refine Function.ne_iff.mpr ⟨⟨0, by omega⟩, ?_⟩
      simp [v, (Real.sqrt_pos.mpr hb).ne']
    have heig : (turanGraph n 2).adjMatrix ℝ *ᵥ v = Real.sqrt (a * b) • v := by
      ext u
      rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hu : u.1 % 2 = 0
      · have hN : (turanGraph n 2).neighborFinset u = oddPart n := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, turanGraph_adj, mem_oddPart]
          omega
        rw [hN]
        have hval : ∀ w ∈ oddPart n, v w = Real.sqrt a := fun w hw ↦ by
          simp only [mem_oddPart] at hw
          simp [v, hw]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        simp only [v, hu, ↓reduceIte]
        rw [Real.sqrt_mul ha.le, mul_assoc, Real.mul_self_sqrt hb.le, mul_comm]
      · have hu1 : u.1 % 2 = 1 := by omega
        have hN : (turanGraph n 2).neighborFinset u = evenPart n := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, turanGraph_adj, mem_evenPart]
          omega
        rw [hN]
        have hval : ∀ w ∈ evenPart n, v w = Real.sqrt b := fun w hw ↦ by
          simp only [mem_evenPart] at hw
          simp [v, hw]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        simp only [v, hu, ↓reduceIte]
        rw [Real.sqrt_mul ha.le, mul_comm (Real.sqrt a) (Real.sqrt b), mul_assoc,
          Real.mul_self_sqrt ha.le, mul_comm]
    have hsr := ((connected_turanGraph_two hn).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      hv_nn hv_ne heig).symm
    rw [hsr]
    congr 1
    change ((evenPart n).card : ℝ) * ((oddPart n).card : ℝ) = ((n ^ 2 / 4 : ℕ) : ℝ)
    exact_mod_cast card_evenPart_mul_card_oddPart n

/-- Edge count of `T_{n,2}` is `⌊n^2 / 4⌋`. -/
theorem card_edgeFinset_turanGraph_two (n : ℕ) :
    (turanGraph n 2).edgeFinset.card = n ^ 2 / 4 := by
  have h1 : (turanGraph n 2).edgeFinset.card = SimpleGraph.turanNumber n 2 := by
    simp [SimpleGraph.turanNumber]
  rw [h1, SimpleGraph.turanNumber_two]

/-- Triangle count of `T_{n,2}` is `0`. -/
theorem triangleCount_turanGraph_two (n : ℕ) :
    (turanGraph n 2).triangleCount = 0 := by
  rw [SimpleGraph.triangleCount_eq_zero_iff]
  exact SimpleGraph.turanGraph_cliqueFree (by omega : 0 < 2)

/-- Edge count of `matchingOnEven n q` is `q` when `2 * q ≤ (n + 1) / 2`. -/
theorem card_edgeFinset_matchingOnEven {n q : ℕ} (hq : 2 * q ≤ (n + 1) / 2) :
    (matchingOnEven n q).edgeFinset.card = q := by
  have heq : (matchingOnEven n q).edgeFinset =
      (Finset.range q).attach.image (fun i ↦
        s((⟨4 * i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin n),
          (⟨4 * i.1 + 2, by have := Finset.mem_range.mp i.2; omega⟩ : Fin n))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, matchingOnEven_adj,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Fin.ext_iff]
      constructor
      · rintro ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨i, hi, Or.inl ⟨hu.symm, hv.symm⟩⟩
        · exact ⟨i, hi, Or.inr ⟨hv.symm, hu.symm⟩⟩
      · rintro ⟨i, hi, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨i, hi, Or.inl ⟨hu.symm, hv.symm⟩⟩
        · exact ⟨i, hi, Or.inr ⟨hv.symm, hu.symm⟩⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Fin.ext_iff] at hij
    exact Subtype.ext (by omega)

/-- Edge count of `starOnEven n q` is `q` when `q + 1 ≤ (n + 1) / 2`. -/
theorem card_edgeFinset_starOnEven {n q : ℕ} (hq : q + 1 ≤ (n + 1) / 2) :
    (starOnEven n q).edgeFinset.card = q := by
  have heq : (starOnEven n q).edgeFinset =
      (Finset.range q).attach.image (fun i ↦
        s((⟨0, by have := Finset.mem_range.mp i.2; omega⟩ : Fin n),
          (⟨2 * (i.1 + 1), by have := Finset.mem_range.mp i.2; omega⟩ : Fin n))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, starOnEven_adj,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Fin.ext_iff]
      constructor
      · rintro (⟨hu, i, hi, hv⟩ | ⟨hv, i, hi, hu⟩)
        · exact ⟨i, hi, Or.inl ⟨hu.symm, hv.symm⟩⟩
        · exact ⟨i, hi, Or.inr ⟨hv.symm, hu.symm⟩⟩
      · rintro ⟨i, hi, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
        · exact Or.inl ⟨hu.symm, i, hi, hv.symm⟩
        · exact Or.inr ⟨hv.symm, i, hi, hu.symm⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Fin.ext_iff] at hij
    exact Subtype.ext (by omega)

/-- Edge count of `Y_{n,2,q}` is `⌊n^2 / 4⌋ + q` when `2 * q ≤ (n + 1) / 2`. -/
theorem card_edgeFinset_matchingTuranGraph {n q : ℕ} (hq : 2 * q ≤ (n + 1) / 2) :
    (matchingTuranGraph n q).edgeFinset.card = n ^ 2 / 4 + q := by
  have hdisj : Disjoint (turanGraph n 2).edgeFinset (matchingOnEven n q).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, turanGraph_adj,
        matchingOnEven_adj] at he1 he2
      rcases he2 with ⟨i, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega
  have hunion : (matchingTuranGraph n q).edgeFinset =
      (turanGraph n 2).edgeFinset ∪ (matchingOnEven n q).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        matchingTuranGraph_adj, turanGraph_adj, matchingOnEven_adj]
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_edgeFinset_turanGraph_two,
    card_edgeFinset_matchingOnEven hq]

/-- Edge count of `T_{n,2,q}` is `⌊n^2 / 4⌋ + q` when `q + 1 ≤ (n + 1) / 2`. -/
theorem card_edgeFinset_starTuranGraph {n q : ℕ} (hq : q + 1 ≤ (n + 1) / 2) :
    (starTuranGraph n q).edgeFinset.card = n ^ 2 / 4 + q := by
  have hdisj : Disjoint (turanGraph n 2).edgeFinset (starOnEven n q).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, turanGraph_adj,
        starOnEven_adj] at he1 he2
      rcases he2 with ⟨hu, i, _, hv⟩ | ⟨hv, i, _, hu⟩ <;> omega
  have hunion : (starTuranGraph n q).edgeFinset =
      (turanGraph n 2).edgeFinset ∪ (starOnEven n q).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        starTuranGraph_adj, turanGraph_adj, starOnEven_adj]
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_edgeFinset_turanGraph_two,
    card_edgeFinset_starOnEven hq]

/-- Triangle count of any graph obtained by adding a triangle-free graph `H` on `evenPart n` to
`turanGraph n 2` equals `e(H) * ⌊n / 2⌋`. -/
theorem triangleCount_turanGraph_sup_of_even {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (hH_even : ∀ u v, H.Adj u v → u.1 % 2 = 0 ∧ v.1 % 2 = 0)
    (hH_tf : H.CliqueFree 3) :
    (turanGraph n 2 ⊔ H).triangleCount = H.edgeFinset.card * (n / 2) := by
  rw [SimpleGraph.triangleCount_def, ← card_oddPart n, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ insert p.2 p.1.toFinset) ?_ ?_ ?_
  · rintro ⟨e, w⟩ hp
    simp only [Finset.mem_product, SimpleGraph.mem_edgeFinset, mem_oddPart] at hp
    rcases hp with ⟨he, hw⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := he
      have hne : u ≠ v := H.ne_of_adj huv
      have hu0 : u.1 % 2 = 0 := (hH_even u v huv).1
      have hv0 : v.1 % 2 = 0 := (hH_even u v huv).2
      have hwu : w ≠ u := fun h ↦ by subst h; omega
      have hwv : w ≠ v := fun h ↦ by subst h; omega
      rw [SimpleGraph.mem_cliqueFinset_iff]
      have hset : insert w (s(u, v).toFinset) = ({w, u, v} : Finset (Fin n)) := by
        ext x
        simp [Sym2.mem_toFinset]
      rw [hset]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        simp only [sup_adj, turanGraph_adj]
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact absurd rfl hxy
        · exact Or.inr huv
        · exact Or.inl (by omega)
        · exact Or.inr huv.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [hwu, hwv]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  · rintro ⟨e₁, w₁⟩ hp₁ ⟨e₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_product, SimpleGraph.mem_edgeFinset, mem_oddPart] at hp₁ hp₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hu1 := (hH_even u₁ v₁ hp₁.1).1
        have hv1 := (hH_even u₁ v₁ hp₁.1).2
        have hu2 := (hH_even u₂ v₂ hp₂.1).1
        have hv2 := (hH_even u₂ v₂ hp₂.1).2
        have hw1 : w₁.1 % 2 = 1 := hp₁.2
        have hw2 : w₂.1 % 2 = 1 := hp₂.2
        have hmem1 : w₁ ∈ insert w₂ s(u₂, v₂).toFinset := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff] at hmem1
        have hw_eq : w₁ = w₂ := by
          rcases hmem1 with rfl | rfl | rfl
          · rfl
          · omega
          · omega
        have he_eq : s(u₁, v₁) = s(u₂, v₂) := by
          have h1 : u₁ ∈ insert w₂ s(u₂, v₂).toFinset := by
            rw [← heq]; simp [Sym2.mem_toFinset]
          have h2 : v₁ ∈ insert w₂ s(u₂, v₂).toFinset := by
            rw [← heq]; simp [Sym2.mem_toFinset]
          simp only [Finset.mem_insert, Sym2.mem_toFinset, Sym2.mem_iff] at h1 h2
          have hne1 : u₁ ≠ v₁ := H.ne_of_adj hp₁.1
          rcases h1 with rfl | rfl | rfl
          · omega
          · rcases h2 with rfl | h2 | rfl
            · omega
            · exact absurd h2.symm hne1
            · rfl
          · rcases h2 with rfl | rfl | h2
            · omega
            · exact Sym2.eq_swap
            · exact absurd h2.symm hne1
        exact Prod.ext he_eq hw_eq
  · intro t ht
    obtain ⟨hcl, hcard⟩ := SimpleGraph.mem_cliqueFinset_iff.mp ht
    rw [Finset.card_eq_three] at hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
    have h1 := hcl (by simp) (by simp) hab
    have h2 := hcl (by simp) (by simp) hac
    have h3 := hcl (by simp) (by simp) hbc
    simp only [sup_adj, turanGraph_adj] at h1 h2 h3
    have h_build : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
        x.1 % 2 = 0 → y.1 % 2 = 0 → z.1 % 2 = 1 → H.Adj x y →
        ({x, y, z} : Finset (Fin n)) = ({a, b, c} : Finset (Fin n)) →
        ∃ p, ∃ (_ : p ∈ H.edgeFinset ×ˢ oddPart n), insert p.2 p.1.toFinset = {a, b, c} := by
      intro x y z _ _ _ _ _ hz hxy hset
      refine ⟨(s(x, y), z),
        Finset.mem_product.mpr ⟨H.mem_edgeFinset.mpr hxy, mem_oddPart.mpr hz⟩, ?_⟩
      rw [← hset]
      ext u
      simp [Sym2.mem_toFinset, or_comm, or_left_comm]
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0 <;> by_cases hc : c.1 % 2 = 0
    · exfalso
      refine hH_tf {a, b, c} ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact h1.resolve_left (by omega)
        · exact h2.resolve_left (by omega)
        · exact (h1.resolve_left (by omega)).symm
        · exact absurd rfl hxy
        · exact h3.resolve_left (by omega)
        · exact (h2.resolve_left (by omega)).symm
        · exact (h3.resolve_left (by omega)).symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    · exact h_build a b c hab hac hbc ha hb (by omega) (h1.resolve_left (by omega)) rfl
    · exact h_build a c b hac hab hbc.symm ha hc (by omega) (h2.resolve_left (by omega))
        (by ext u; simp [or_comm])
    · rcases h3 with h3 | h3
      · omega
      · exact absurd (hH_even b c h3).1 hb
    · exact h_build b c a hbc hab.symm hac.symm hb hc (by omega) (h3.resolve_left (by omega))
        (by ext u; simp [or_comm, or_left_comm])
    · rcases h2 with h2 | h2
      · omega
      · exact absurd (hH_even a c h2).1 ha
    · rcases h1 with h1 | h1
      · omega
      · exact absurd (hH_even a b h1).1 ha
    · rcases h1 with h1 | h1
      · omega
      · exact absurd (hH_even a b h1).1 ha

private lemma cliqueFree_three_of_forall_adj {V : Type*} {H : SimpleGraph V}
    (h : ∀ a b c : V, H.Adj a b → H.Adj a c → H.Adj b c → False) :
    H.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨hcl, hcard⟩ := ht
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  exact h a b c (hcl (by simp) (by simp) hab) (hcl (by simp) (by simp) hac)
    (hcl (by simp) (by simp) hbc)

/-- `matchingOnEven n q` is triangle-free. -/
theorem cliqueFree_three_matchingOnEven (n q : ℕ) : (matchingOnEven n q).CliqueFree 3 := by
  refine cliqueFree_three_of_forall_adj fun a b c h1 h2 h3 ↦ ?_
  simp only [matchingOnEven_adj] at h1 h2 h3
  rcases h1 with ⟨i1, _, ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩⟩ <;>
    rcases h2 with ⟨i2, _, ⟨h2a, h2c⟩ | ⟨h2a, h2c⟩⟩ <;>
    rcases h3 with ⟨i3, _, ⟨h3b, h3c⟩ | ⟨h3b, h3c⟩⟩ <;> omega

/-- `starOnEven n q` is triangle-free. -/
theorem cliqueFree_three_starOnEven (n q : ℕ) : (starOnEven n q).CliqueFree 3 := by
  refine cliqueFree_three_of_forall_adj fun a b c h1 h2 h3 ↦ ?_
  simp only [starOnEven_adj] at h1 h2 h3
  rcases h1 with ⟨h1a, _, _, h1b⟩ | ⟨h1b, _, _, h1a⟩ <;>
    rcases h2 with ⟨h2a, _, _, h2c⟩ | ⟨h2c, _, _, h2a⟩ <;>
    rcases h3 with ⟨h3b, _, _, h3c⟩ | ⟨h3c, _, _, h3b⟩ <;> omega

/-- Triangle count of `Y_{n,2,q}` is `q * ⌊n / 2⌋` when `2 * q ≤ (n + 1) / 2`. -/
theorem triangleCount_matchingTuranGraph {n q : ℕ} (hq : 2 * q ≤ (n + 1) / 2) :
    (matchingTuranGraph n q).triangleCount = q * (n / 2) := by
  have heq : (matchingTuranGraph n q).triangleCount =
      (turanGraph n 2 ⊔ matchingOnEven n q).triangleCount :=
    SimpleGraph.triangleCount_congr ⟨Equiv.refl _, Iff.rfl⟩
  rw [heq, triangleCount_turanGraph_sup_of_even _ ?_ (cliqueFree_three_matchingOnEven n q),
    card_edgeFinset_matchingOnEven hq]
  intro u v h
  simp only [matchingOnEven_adj] at h
  rcases h with ⟨i, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega

/-- Triangle count of `T_{n,2,q}` is `q * ⌊n / 2⌋` when `q + 1 ≤ (n + 1) / 2`. -/
theorem triangleCount_starTuranGraph {n q : ℕ} (hq : q + 1 ≤ (n + 1) / 2) :
    (starTuranGraph n q).triangleCount = q * (n / 2) := by
  have heq : (starTuranGraph n q).triangleCount =
      (turanGraph n 2 ⊔ starOnEven n q).triangleCount :=
    SimpleGraph.triangleCount_congr ⟨Equiv.refl _, Iff.rfl⟩
  rw [heq, triangleCount_turanGraph_sup_of_even _ ?_ (cliqueFree_three_starOnEven n q),
    card_edgeFinset_starOnEven hq]
  intro u v h
  simp only [starOnEven_adj] at h
  rcases h with ⟨hu, i, _, hv⟩ | ⟨hv, i, _, hu⟩ <;> omega

end TuranFamilies

end Papers.arxiv_2408_01709
