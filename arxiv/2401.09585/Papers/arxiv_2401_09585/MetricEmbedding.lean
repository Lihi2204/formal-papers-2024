module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Geodesic
public import Papers.arxiv_2401_09585.MetricGraphGirth
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Tree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuization Embeddings and Diameter-Girth Distortion Bounds

This module formalizes Sections 3.3 and 3.4 of Yu Chen and Zihan Tan, *Lower Bounds on
$0$-Extension with Steiner Nodes* (`arXiv:2401.09585`), using `SimpleGraph.MetricGraph` from
`CslibFrontier` as the continuization `(V^con, ℓ^con)` of a weighted graph.

## Main definitions

* `Papers.arxiv_2401_09585.treeNu`: the tree projection slack `ν(F)` from Lemma 3.14.
* `Papers.arxiv_2401_09585.clusterTermDist`: distance `A_F` from cluster `F` to the nearest
  terminal cluster.
* `Papers.arxiv_2401_09585.girthNu`: the modified slack `ν(F)` from Lemma 3.13.

## Main results

* `Papers.arxiv_2401_09585.embed_tree` (Lemma 3.14, `lem:embed-tree`) and
  `Papers.arxiv_2401_09585.tree_proj_dist_le` (Claim 3.15, `clm:t-proj`): distortion-1
  embedding of any `0EwSN` solution on a tree into its continuization.
* `Papers.arxiv_2401_09585.girth_proj_ball_bound` (Claim 3.16, `clm:g-tree`),
  `Papers.arxiv_2401_09585.girth_proj_terminal_dist` (Claim 3.17, `clm:g-proj`), and
  `Papers.arxiv_2401_09585.girth_proj_close_dist` (Claim 3.18, `clm:g-close`).
* `Papers.arxiv_2401_09585.exists_random_embedding_continuization` and
  `Papers.arxiv_2401_09585.exists_random_embedding_continuization_unweighted` (Lemma 3.13,
  `lem:d-g`): random embedding into `(V^con, ℓ^con)` with expected distortion
  `≤ 120 · diam(G) / girth(G) + 2` (and `≤ 126 · diam(G) / girth(G)` for unweighted graphs).
* `Papers.arxiv_2401_09585.counterexample_lemma_3_13_unconstrained_weights`: shows on weighted
  `K₃` that `O(diam(G) / girth(G))` without the additive `+ 2` or shortest-path-edge assumption
  fails when `diam(G) / girth(G) → 0`.
* `Papers.arxiv_2401_09585.exists_canonical_of_steinerSolution`: rounds a general `0EwSN`
  solution on an unweighted non-tree graph to a canonical solution (Section 3.3).
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph SimpleGraph.MetricGraph
open scoped unitInterval

/-! ### Lemma 3.14 (`lem:embed-tree`) and Claim 3.15 (`clm:t-proj`) -/

section TreeEmbedding

variable {V : Type*} [Fintype V]

/-- The tree slack `ν(F) = min_{t, t' ∈ T} (δ(F, F_t) + δ(F, F_{t'}) - δ(F_t, F_{t'})) / 2`
from the proof of Lemma 3.14 (`main.tex` line 699). -/
noncomputable def treeNu {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) : ℝ := by
  classical
  let hne : (T.product T).Nonempty := Finset.Nonempty.product hTne hTne
  exact (T.product T).inf' hne fun p ↦
    (s.clusterMetric.dist F (s.clusterOf p.1) + s.clusterMetric.dist F (s.clusterOf p.2) -
      s.clusterMetric.dist (s.clusterOf p.1) (s.clusterOf p.2)) / 2

private theorem treeNu_le {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) {t₁ t₂ : V} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) :
    treeNu hTne s F ≤
      (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
        s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂)) / 2 := by
  classical
  have hmem : (t₁, t₂) ∈ T.product T := Finset.mem_product.mpr ⟨ht₁, ht₂⟩
  exact Finset.inf'_le (f := fun p : V × V ↦
    (s.clusterMetric.dist F (s.clusterOf p.1) + s.clusterMetric.dist F (s.clusterOf p.2) -
      s.clusterMetric.dist (s.clusterOf p.1) (s.clusterOf p.2)) / 2) hmem

private theorem exists_treeNu_min {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) :
    ∃ t₁ ∈ T, ∃ t₂ ∈ T,
      treeNu hTne s F =
        (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
          s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂)) / 2 := by
  classical
  let hne : (T.product T).Nonempty := Finset.Nonempty.product hTne hTne
  obtain ⟨⟨t₁, t₂⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne fun p : V × V ↦
    (s.clusterMetric.dist F (s.clusterOf p.1) + s.clusterMetric.dist F (s.clusterOf p.2) -
      s.clusterMetric.dist (s.clusterOf p.1) (s.clusterOf p.2)) / 2
  exact ⟨t₁, (mem_product.mp hmem).1, t₂, (mem_product.mp hmem).2, heq⟩

/-- **Claim 3.15 (`clm:t-proj`)**: For any cluster `F` projected onto the `t₁`–`t₂` tree geodesic
at distances `δ(F, F_{t_i}) - ν(F)`, every terminal `t ∈ T` satisfies
`ℓ^con(φ(F), t) ≤ δ(F, F_t) - ν(F)`. -/
theorem tree_proj_dist_le {W : WeightedGraph V} (hTree : W.graph.IsTree)
    {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) {t₁ t₂ : V} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) {p : MetricGraph W}
    (hp : p ∈ interval (vertex t₁) (vertex t₂))
    (hp1 : dist p (vertex t₁) = s.clusterMetric.dist F (s.clusterOf t₁) - treeNu hTne s F)
    (hp2 : dist p (vertex t₂) = s.clusterMetric.dist F (s.clusterOf t₂) - treeNu hTne s F)
    {t : V} (ht : t ∈ T) :
    dist p (vertex t) ≤ s.clusterMetric.dist F (s.clusterOf t) - treeNu hTne s F := by
  have hmem := SimpleGraph.MetricGraph.interval_subset_union hTree
    (vertex t₁ : MetricGraph W) (vertex t) (vertex t₂) hp
  rcases hmem with h1 | h2
  · rw [mem_interval_iff] at h1
    have hagree : s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t) =
        dist (vertex t₁ : MetricGraph W) (vertex t) := by
      rw [dist_vertex]
      exact s.agree_terminals ⟨t₁, ht₁⟩ ⟨t, ht⟩ _ _ (s.mem_clusterOf t₁) (s.mem_clusterOf t)
    have hnu := treeNu_le hTne s F ht₁ ht
    rw [_root_.dist_comm (vertex t₁) p] at h1
    linarith
  · rw [mem_interval_iff] at h2
    have hagree : s.clusterMetric.dist (s.clusterOf t₂) (s.clusterOf t) =
        dist (vertex t₂ : MetricGraph W) (vertex t) := by
      rw [dist_vertex]
      exact s.agree_terminals ⟨t₂, ht₂⟩ ⟨t, ht⟩ _ _ (s.mem_clusterOf t₂) (s.mem_clusterOf t)
    have hnu := treeNu_le hTne s F ht₂ ht
    rw [_root_.dist_comm (vertex t) p, _root_.dist_comm (vertex t) (vertex t₂)] at h2
    linarith

/-- **Lemma 3.14 (`lem:embed-tree`)**: Any `0EwSN` solution `(ℱ, δ)` on a tree `G` admits a
non-expansive mapping `φ : ℱ → V^con` fixing all terminals. -/
theorem embed_tree {W : WeightedGraph V} (hTree : W.graph.IsTree)
    {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T)) :
    ∃ φ : s.clusters → MetricGraph W,
      (∀ t : T, φ (s.clusterOf t.1) = vertex t.1) ∧
      ∀ F F' : s.clusters, dist (φ F) (φ F') ≤ s.clusterMetric.dist F F' := by
  have hex_pt : ∀ F : s.clusters, ∃ (t₁ : V) (_ : t₁ ∈ T) (t₂ : V) (_ : t₂ ∈ T)
      (p : MetricGraph W),
      p ∈ interval (vertex t₁) (vertex t₂) ∧
      dist p (vertex t₁) = s.clusterMetric.dist F (s.clusterOf t₁) - treeNu hTne s F ∧
      dist p (vertex t₂) = s.clusterMetric.dist F (s.clusterOf t₂) - treeNu hTne s F := by
    intro F
    obtain ⟨t₁, ht₁, t₂, ht₂, hnu⟩ := exists_treeNu_min hTne s F
    have hagree : s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) =
        dist (vertex t₁ : MetricGraph W) (vertex t₂) := by
      rw [dist_vertex]
      exact s.agree_terminals ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ _ _ (s.mem_clusterOf t₁) (s.mem_clusterOf t₂)
    have hr1 : 0 ≤ s.clusterMetric.dist F (s.clusterOf t₁) - treeNu hTne s F := by
      have h := treeNu_le hTne s F ht₁ ht₁
      rw [s.clusterMetric.dist_self] at h; linarith
    have hr2 : 0 ≤ s.clusterMetric.dist F (s.clusterOf t₂) - treeNu hTne s F := by
      have h := treeNu_le hTne s F ht₂ ht₂
      rw [s.clusterMetric.dist_self] at h; linarith
    have hsum : (s.clusterMetric.dist F (s.clusterOf t₁) - treeNu hTne s F) +
        (s.clusterMetric.dist F (s.clusterOf t₂) - treeNu hTne s F) =
        dist (vertex t₁ : MetricGraph W) (vertex t₂) := by linarith
    obtain ⟨p, hp_int, hp1, hp2⟩ := exists_mem_interval_dist_eq
      (vertex t₁ : MetricGraph W) (vertex t₂) ⟨hr1, by linarith⟩
    refine ⟨t₁, ht₁, t₂, ht₂, p, hp_int, by rw [_root_.dist_comm]; exact hp1, by linarith⟩
  choose t₁ ht₁ t₂ ht₂ φ hφ_int hφ1 hφ2 using hex_pt
  have hproj : ∀ (F : s.clusters) {t : V} (ht : t ∈ T),
      dist (φ F) (vertex t) ≤ s.clusterMetric.dist F (s.clusterOf t) - treeNu hTne s F :=
    fun F t ht ↦ tree_proj_dist_le hTree hTne s F (ht₁ F) (ht₂ F) (hφ_int F) (hφ1 F) (hφ2 F) ht
  refine ⟨φ, ?_, ?_⟩
  · intro t
    have hnu_nn : 0 ≤ treeNu hTne s (s.clusterOf t.1) := by
      obtain ⟨a, _, b, _, hEq⟩ := exists_treeNu_min hTne s (s.clusterOf t.1)
      rw [hEq]
      have htri := s.clusterMetric.dist_triangle (s.clusterOf a) (s.clusterOf t.1) (s.clusterOf b)
      rw [s.clusterMetric.dist_comm (s.clusterOf a) (s.clusterOf t.1)] at htri
      linarith
    have h0 := hproj (s.clusterOf t.1) t.2
    rw [s.clusterMetric.dist_self] at h0
    exact dist_le_zero.mp (by linarith)
  · intro F F'
    have hhalf : ∀ X Y : s.clusters,
        dist (φ X) (φ Y) ≤ s.clusterMetric.dist X Y + treeNu hTne s X - treeNu hTne s Y := by
      intro X Y
      have hmem := SimpleGraph.MetricGraph.interval_subset_union hTree
        (vertex (t₁ X) : MetricGraph W) (φ Y) (vertex (t₂ X)) (hφ_int X)
      rcases hmem with h1 | h2
      · rw [mem_interval_iff] at h1
        have hY := hproj Y (ht₁ X)
        have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf (t₁ X))
        rw [s.clusterMetric.dist_comm Y X] at htri
        rw [_root_.dist_comm (vertex (t₁ X)) (φ X),
          _root_.dist_comm (vertex (t₁ X)) (φ Y)] at h1
        linarith [hφ1 X]
      · rw [mem_interval_iff] at h2
        have hY := hproj Y (ht₂ X)
        have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf (t₂ X))
        rw [s.clusterMetric.dist_comm Y X] at htri
        rw [_root_.dist_comm (φ Y) (φ X)] at h2
        linarith [hφ2 X]
    have h1 := hhalf F F'
    have h2 := hhalf F' F
    rw [_root_.dist_comm (φ F') (φ F), s.clusterMetric.dist_comm F' F] at h2
    linarith

end TreeEmbedding

/-! ### Claims 3.16–3.18 and Lemma 3.13 (`lem:d-g`) -/

section GirthEmbedding

variable {V : Type*} [Fintype V]

/-- Distance `A_F = min_{t ∈ T} δ(F, F_t)` from cluster `F` to the nearest terminal cluster
(`main.tex` line 746). -/
noncomputable def clusterTermDist {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) : ℝ :=
  T.inf' hTne fun t ↦ s.clusterMetric.dist F (s.clusterOf t)

private theorem clusterTermDist_le {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) {t : V} (ht : t ∈ T) :
    clusterTermDist hTne s F ≤ s.clusterMetric.dist F (s.clusterOf t) :=
  Finset.inf'_le _ ht

private theorem exists_clusterTermDist_min {W : WeightedGraph V} {c : Sym2 V → ℝ}
    {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) :
    ∃ t ∈ T, s.clusterMetric.dist F (s.clusterOf t) = clusterTermDist hTne s F := by
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' hTne fun t ↦
    s.clusterMetric.dist F (s.clusterOf t)
  exact ⟨t, ht, heq.symm⟩

private theorem clusterTermDist_nonneg {W : WeightedGraph V} {c : Sym2 V → ℝ}
    {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) : 0 ≤ clusterTermDist hTne s F := by
  obtain ⟨t, _, ht⟩ := exists_clusterTermDist_min hTne s F
  rw [← ht]
  exact s.clusterMetric.dist_nonneg F (s.clusterOf t)

private theorem clusterTermDist_terminal {W : WeightedGraph V} {c : Sym2 V → ℝ}
    {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (t : T) : clusterTermDist hTne s (s.clusterOf t.1) = 0 :=
  le_antisymm
    ((clusterTermDist_le hTne s _ t.2).trans_eq (s.clusterMetric.dist_self _))
    (clusterTermDist_nonneg hTne s _)

private theorem clusterTermDist_sub_le {W : WeightedGraph V} {c : Sym2 V → ℝ}
    {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F F' : s.clusters) :
    clusterTermDist hTne s F' - clusterTermDist hTne s F ≤ s.clusterMetric.dist F F' := by
  obtain ⟨t, ht, hEq⟩ := exists_clusterTermDist_min hTne s F
  have h1 := clusterTermDist_le hTne s F' ht
  have h2 := s.clusterMetric.dist_triangle F' F (s.clusterOf t)
  rw [s.clusterMetric.dist_comm F' F] at h2
  linarith

/-- The modified slack `ν(F) = min_{t, t' ∈ T} (δ(F, F_t) + δ(F, F_{t'}) - δ(F_t, F_{t'}) / 2) / 2`
from the proof of Lemma 3.13 (`main.tex` line 752). -/
noncomputable def girthNu {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) : ℝ := by
  classical
  let hne : (T.product T).Nonempty := Finset.Nonempty.product hTne hTne
  exact (T.product T).inf' hne fun p ↦
    (s.clusterMetric.dist F (s.clusterOf p.1) + s.clusterMetric.dist F (s.clusterOf p.2) -
      s.clusterMetric.dist (s.clusterOf p.1) (s.clusterOf p.2) / 2) / 2

private theorem girthNu_le {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) {t₁ t₂ : V} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) :
    girthNu hTne s F ≤
      (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
        s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) / 2) / 2 := by
  classical
  have hmem : (t₁, t₂) ∈ T.product T := Finset.mem_product.mpr ⟨ht₁, ht₂⟩
  exact Finset.inf'_le (f := fun p : V × V ↦
    (s.clusterMetric.dist F (s.clusterOf p.1) + s.clusterMetric.dist F (s.clusterOf p.2) -
      s.clusterMetric.dist (s.clusterOf p.1) (s.clusterOf p.2) / 2) / 2) hmem

private theorem exists_girthNu_min {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) :
    ∃ t₁ ∈ T, ∃ t₂ ∈ T,
      girthNu hTne s F =
        (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
          s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) / 2) / 2 := by
  classical
  let hne : (T.product T).Nonempty := Finset.Nonempty.product hTne hTne
  obtain ⟨⟨t₁, t₂⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne fun p : V × V ↦
    (s.clusterMetric.dist F (s.clusterOf p.1) + s.clusterMetric.dist F (s.clusterOf p.2) -
      s.clusterMetric.dist (s.clusterOf p.1) (s.clusterOf p.2) / 2) / 2
  exact ⟨t₁, (mem_product.mp hmem).1, t₂, (mem_product.mp hmem).2, heq⟩

/-- **Claim 3.16 (`clm:g-tree`)**: If `(t₁, t₂)` minimizes the formula defining `girthNu hTne s F`,
then `δ(F, F_{t₁}) + δ(F, F_{t₂}) ≤ 4 · A_F`. -/
theorem girth_proj_ball_bound {W : WeightedGraph V} {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e}
    {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    (F : s.clusters) {t₁ t₂ : V}
    (hmin : girthNu hTne s F =
      (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
        s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) / 2) / 2) :
    s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) ≤
      4 * clusterTermDist hTne s F := by
  obtain ⟨t, ht, hAt⟩ := exists_clusterTermDist_min hTne s F
  have hupper : girthNu hTne s F ≤ clusterTermDist hTne s F := by
    have h := girthNu_le hTne s F ht ht
    rw [s.clusterMetric.dist_self, hAt] at h
    linarith
  have htri := s.clusterMetric.dist_triangle (s.clusterOf t₁) F (s.clusterOf t₂)
  rw [s.clusterMetric.dist_comm (s.clusterOf t₁) F] at htri
  linarith

/-- **Claim 3.17 (`clm:g-proj`)**: For `F` with `A_F ≤ r ≤ girth(W) / 30` and any terminal `t ∈ T`
with `δ(F, F_t) ≤ 6 r`, the projected point `p` satisfies `ℓ^con(p, t) ≤ 2 (δ(F, F_t) - ν(F))`. -/
theorem girth_proj_terminal_dist {W : WeightedGraph V} (hcyc : ¬ W.graph.IsAcyclic)
    {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    {r : ℝ} (hr : r ≤ weightedGirth W / 30)
    (F : s.clusters) (hAF : clusterTermDist hTne s F ≤ r)
    {t₁ t₂ : V} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hmin : girthNu hTne s F =
      (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
        s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) / 2) / 2)
    {p : MetricGraph W} (hp : p ∈ interval (vertex t₁) (vertex t₂))
    (hp1 : dist p (vertex t₁) = 2 * (s.clusterMetric.dist F (s.clusterOf t₁) - girthNu hTne s F))
    (hp2 : dist p (vertex t₂) = 2 * (s.clusterMetric.dist F (s.clusterOf t₂) - girthNu hTne s F))
    {t : V} (ht : t ∈ T) (hFt : s.clusterMetric.dist F (s.clusterOf t) ≤ 6 * r) :
    dist p (vertex t) ≤ 2 * (s.clusterMetric.dist F (s.clusterOf t) - girthNu hTne s F) := by
  have hg_pos : 0 < weightedGirth W := weightedGirth_pos W hcyc
  have hball := girth_proj_ball_bound hTne s F hmin
  have hagree : ∀ a ∈ T, ∀ b ∈ T,
      dist (vertex a : MetricGraph W) (vertex b) =
        s.clusterMetric.dist (s.clusterOf a) (s.clusterOf b) := fun a ha b hb ↦ by
    rw [dist_vertex]
    exact (s.agree_terminals ⟨a, ha⟩ ⟨b, hb⟩ _ _ (s.mem_clusterOf a) (s.mem_clusterOf b)).symm
  have hperim : dist (vertex t₁ : MetricGraph W) (vertex t₂) +
      dist (vertex t₂ : MetricGraph W) (vertex t) +
      dist (vertex t : MetricGraph W) (vertex t₁) < weightedGirth W := by
    rw [hagree t₁ ht₁ t₂ ht₂, hagree t₂ ht₂ t ht, hagree t ht t₁ ht₁]
    have ht12 := s.clusterMetric.dist_triangle (s.clusterOf t₁) F (s.clusterOf t₂)
    have ht2t := s.clusterMetric.dist_triangle (s.clusterOf t₂) F (s.clusterOf t)
    have htt1 := s.clusterMetric.dist_triangle (s.clusterOf t) F (s.clusterOf t₁)
    rw [s.clusterMetric.dist_comm (s.clusterOf t₁) F] at ht12
    rw [s.clusterMetric.dist_comm (s.clusterOf t₂) F] at ht2t
    rw [s.clusterMetric.dist_comm (s.clusterOf t) F] at htt1
    linarith
  have hmem := interval_subset_union_of_perimeter_lt_girth (Or.inr hperim) hp
  rcases hmem with h1 | h2
  · rw [mem_interval_iff] at h1
    have hnu := girthNu_le hTne s F ht₁ ht
    rw [hagree t₁ ht₁ t ht, _root_.dist_comm (vertex t₁) p] at h1
    linarith
  · rw [mem_interval_iff] at h2
    have hnu := girthNu_le hTne s F ht₂ ht
    rw [hagree t₂ ht₂ t ht, _root_.dist_comm (vertex t₂) p] at h2
    linarith

/-- **Claim 3.18 (`clm:g-close`)**: For any pair `F, F'` with `A_F, A_{F'}, δ(F, F') ≤ r`
(`r ≤ girth(W) / 30`), the projected points satisfy `ℓ^con(φ(F), φ(F')) ≤ 2 · δ(F, F')`. -/
theorem girth_proj_close_dist {W : WeightedGraph V} (hcyc : ¬ W.graph.IsAcyclic)
    {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T))
    {r : ℝ} (hr : r ≤ weightedGirth W / 30)
    (F F' : s.clusters)
    (hAF : clusterTermDist hTne s F ≤ r) (hAF' : clusterTermDist hTne s F' ≤ r)
    (hFF' : s.clusterMetric.dist F F' ≤ r)
    {t₁ t₂ t₁' t₂' : V} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht₁' : t₁' ∈ T) (ht₂' : t₂' ∈ T)
    (hmin : girthNu hTne s F =
      (s.clusterMetric.dist F (s.clusterOf t₁) + s.clusterMetric.dist F (s.clusterOf t₂) -
        s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) / 2) / 2)
    (hmin' : girthNu hTne s F' =
      (s.clusterMetric.dist F' (s.clusterOf t₁') + s.clusterMetric.dist F' (s.clusterOf t₂') -
        s.clusterMetric.dist (s.clusterOf t₁') (s.clusterOf t₂') / 2) / 2)
    {p p' : MetricGraph W}
    (hp : p ∈ interval (vertex t₁) (vertex t₂))
    (hp1 : dist p (vertex t₁) = 2 * (s.clusterMetric.dist F (s.clusterOf t₁) - girthNu hTne s F))
    (hp2 : dist p (vertex t₂) = 2 * (s.clusterMetric.dist F (s.clusterOf t₂) - girthNu hTne s F))
    (hp' : p' ∈ interval (vertex t₁') (vertex t₂'))
    (hp1' : dist p' (vertex t₁') =
      2 * (s.clusterMetric.dist F' (s.clusterOf t₁') - girthNu hTne s F'))
    (hp2' : dist p' (vertex t₂') =
      2 * (s.clusterMetric.dist F' (s.clusterOf t₂') - girthNu hTne s F')) :
    dist p p' ≤ 2 * s.clusterMetric.dist F F' := by
  have hg_pos : 0 < weightedGirth W := weightedGirth_pos W hcyc
  have hr_nn : 0 ≤ r := (clusterTermDist_nonneg hTne s F).trans hAF
  have hnu_nn : ∀ X : s.clusters, 0 ≤ girthNu hTne s X := fun X ↦ by
    obtain ⟨a, _, b, _, hEq⟩ := exists_girthNu_min hTne s X
    rw [hEq]
    have htri := s.clusterMetric.dist_triangle (s.clusterOf a) X (s.clusterOf b)
    rw [s.clusterMetric.dist_comm (s.clusterOf a) X] at htri
    linarith [s.clusterMetric.dist_nonneg (s.clusterOf a) (s.clusterOf b)]
  have hhalf : ∀ (X Y : s.clusters) (_hAX : clusterTermDist hTne s X ≤ r)
      (_hAY : clusterTermDist hTne s Y ≤ r) (_hXY : s.clusterMetric.dist X Y ≤ r)
      {a₁ a₂ b₁ b₂ : V} (ha₁ : a₁ ∈ T) (ha₂ : a₂ ∈ T) (hb₁ : b₁ ∈ T) (hb₂ : b₂ ∈ T)
      (hmX : girthNu hTne s X = (s.clusterMetric.dist X (s.clusterOf a₁) +
        s.clusterMetric.dist X (s.clusterOf a₂) -
        s.clusterMetric.dist (s.clusterOf a₁) (s.clusterOf a₂) / 2) / 2)
      (hmY : girthNu hTne s Y = (s.clusterMetric.dist Y (s.clusterOf b₁) +
        s.clusterMetric.dist Y (s.clusterOf b₂) -
        s.clusterMetric.dist (s.clusterOf b₁) (s.clusterOf b₂) / 2) / 2)
      {qX qY : MetricGraph W}
      (hqX : qX ∈ interval (vertex a₁) (vertex a₂))
      (hqX1 : dist qX (vertex a₁) =
        2 * (s.clusterMetric.dist X (s.clusterOf a₁) - girthNu hTne s X))
      (hqX2 : dist qX (vertex a₂) =
        2 * (s.clusterMetric.dist X (s.clusterOf a₂) - girthNu hTne s X))
      (hqY : qY ∈ interval (vertex b₁) (vertex b₂))
      (hqY1 : dist qY (vertex b₁) =
        2 * (s.clusterMetric.dist Y (s.clusterOf b₁) - girthNu hTne s Y))
      (hqY2 : dist qY (vertex b₂) =
        2 * (s.clusterMetric.dist Y (s.clusterOf b₂) - girthNu hTne s Y)),
      dist qX qY ≤ 2 * (s.clusterMetric.dist X Y + girthNu hTne s X - girthNu hTne s Y) := by
    intro X Y hAX hAY hXY a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hmX hmY qX qY
      hqX hqX1 hqX2 hqY hqY1 hqY2
    have hballX := girth_proj_ball_bound hTne s X hmX
    have hYa1 : s.clusterMetric.dist Y (s.clusterOf a₁) ≤ 6 * r := by
      have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf a₁)
      rw [s.clusterMetric.dist_comm Y X] at htri
      linarith [s.clusterMetric.dist_nonneg X (s.clusterOf a₂)]
    have hYa2 : s.clusterMetric.dist Y (s.clusterOf a₂) ≤ 6 * r := by
      have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf a₂)
      rw [s.clusterMetric.dist_comm Y X] at htri
      linarith [s.clusterMetric.dist_nonneg X (s.clusterOf a₁)]
    have hqYa1 := girth_proj_terminal_dist hcyc hTne s hr Y hAY hb₁ hb₂ hmY hqY hqY1 hqY2 ha₁ hYa1
    have hqYa2 := girth_proj_terminal_dist hcyc hTne s hr Y hAY hb₁ hb₂ hmY hqY hqY1 hqY2 ha₂ hYa2
    have ha12 : dist (vertex a₁ : MetricGraph W) (vertex a₂) ≤ 4 * r := by
      have hagree : vertexDist W.graph W.weight a₁ a₂ =
          s.clusterMetric.dist (s.clusterOf a₁) (s.clusterOf a₂) :=
        (s.agree_terminals ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ _ _
          (s.mem_clusterOf a₁) (s.mem_clusterOf a₂)).symm
      rw [dist_vertex, hagree]
      have htri := s.clusterMetric.dist_triangle (s.clusterOf a₁) X (s.clusterOf a₂)
      rw [s.clusterMetric.dist_comm (s.clusterOf a₁) X] at htri
      linarith
    have hperim : dist (vertex a₁ : MetricGraph W) (vertex a₂) +
        dist (vertex a₂ : MetricGraph W) qY + dist qY (vertex a₁) < weightedGirth W := by
      rw [_root_.dist_comm (vertex a₂) qY]
      have h1 : s.clusterMetric.dist Y (s.clusterOf a₁) ≤ 5 * r := by
        have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf a₁)
        rw [s.clusterMetric.dist_comm Y X] at htri
        linarith [s.clusterMetric.dist_nonneg X (s.clusterOf a₂)]
      have h2 : s.clusterMetric.dist Y (s.clusterOf a₂) ≤ 5 * r := by
        have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf a₂)
        rw [s.clusterMetric.dist_comm Y X] at htri
        linarith [s.clusterMetric.dist_nonneg X (s.clusterOf a₁)]
      linarith [hnu_nn Y]
    have hmem := interval_subset_union_of_perimeter_lt_girth (Or.inr hperim) hqX
    rcases hmem with h1 | h2
    · rw [mem_interval_iff] at h1
      have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf a₁)
      rw [s.clusterMetric.dist_comm Y X] at htri
      rw [_root_.dist_comm (vertex a₁) qX, _root_.dist_comm (vertex a₁) qY] at h1
      linarith
    · rw [mem_interval_iff] at h2
      have htri := s.clusterMetric.dist_triangle Y X (s.clusterOf a₂)
      rw [s.clusterMetric.dist_comm Y X] at htri
      rw [_root_.dist_comm (vertex a₂) qX, _root_.dist_comm (vertex a₂) qY] at h2
      linarith
  have h1 := hhalf F F' hAF hAF' hFF' ht₁ ht₂ ht₁' ht₂' hmin hmin' hp hp1 hp2 hp' hp1' hp2'
  have h2 := hhalf F' F hAF' hAF (by rw [s.clusterMetric.dist_comm]; exact hFF')
    ht₁' ht₂' ht₁ ht₂ hmin' hmin hp' hp1' hp2' hp hp1 hp2
  rw [_root_.dist_comm p' p, s.clusterMetric.dist_comm F' F] at h2
  linarith

/-- Helper: telescoping sum of consecutive differences in a sorted list starting at `a` and ending
at `b` equals `b - a`. -/
private theorem sum_sub_zip_tail_eq (x : ℝ) (xs : List ℝ) :
    (((x :: xs).zip xs).map (fun p ↦ p.2 - p.1)).sum =
      (x :: xs).getLast (List.cons_ne_nil x xs) - x := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getLast_cons_cons]
    linarith [ih y]

/-- Helper: in a strictly increasing list `b` containing `lo ≤ hi`, the sum of interval lengths
whose midpoints satisfy `lo ≤ mid ∧ mid < hi` is at most `hi - lo`. -/
private theorem sum_interval_lt_weights_le (b : List ℝ) (hchain : b.IsChain (· < ·))
    (lo hi : ℝ) (hlo : lo ≤ hi) (hlo_mem : lo ∈ b) (hhi_mem : hi ∈ b) :
    (((b.zip b.tail).filter (fun p ↦ lo ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < hi)).map
      (fun p ↦ p.2 - p.1)).sum ≤ hi - lo := by
  induction b generalizing lo hi with
  | nil => simp at hlo_mem
  | cons x xs ih =>
    cases xs with
    | nil => simp; linarith
    | cons y ys =>
      have hxy : x < y := (List.isChain_cons_cons.mp hchain).1
      have htail : (y :: ys).IsChain (· < ·) := (List.isChain_cons_cons.mp hchain).2
      have htail_ge : ∀ z ∈ y :: ys, y ≤ z := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hys
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp htail)).1 z hys)
      simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
      by_cases hcond : lo ≤ (x + y) / 2 ∧ (x + y) / 2 < hi
      · have hlo_eq : lo = x := by
          rcases List.mem_cons.mp hlo_mem with rfl | hmem
          · rfl
          · linarith [htail_ge lo hmem]
        have hhi_in : hi ∈ y :: ys := by
          rcases List.mem_cons.mp hhi_mem with rfl | hmem
          · linarith
          · exact hmem
        have hih := ih htail y hi (htail_ge hi hhi_in) (List.mem_cons_self ..) hhi_in
        simp only [List.tail_cons] at hih
        have hfeq : ((y :: ys).zip ys).filter
            (fun p ↦ lo ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < hi) =
            ((y :: ys).zip ys).filter (fun p ↦ y ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < hi) := by
          refine List.filter_congr fun p hp ↦ ?_
          have hp1 := htail_ge p.1 (List.of_mem_zip hp).1
          have hp2 := htail_ge p.2 (List.mem_cons_of_mem _ (List.of_mem_zip hp).2)
          simp only [decide_eq_decide]
          constructor <;> intro h <;> constructor <;> linarith
        simp only [decide_eq_true_eq.mpr hcond, ↓reduceIte, List.map_cons, List.sum_cons, hfeq]
        linarith
      · simp only [decide_eq_false_iff_not.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases hlo_eq : lo = x
        · have hhi_eq : hi = x := by
            rcases List.mem_cons.mp hhi_mem with rfl | hmem
            · rfl
            · exfalso; exact hcond ⟨by linarith, by linarith [htail_ge hi hmem]⟩
          have hempty : ((y :: ys).zip ys).filter
              (fun p ↦ lo ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < hi) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            have hp1 := htail_ge p.1 (List.of_mem_zip hp).1
            have hp2 := htail_ge p.2 (List.mem_cons_of_mem _ (List.of_mem_zip hp).2)
            simp only [decide_eq_true_eq, not_and, not_lt]
            intro _; linarith
          rw [hempty]
          simp [hlo_eq, hhi_eq]
        · have hlo_in : lo ∈ y :: ys := (List.mem_cons.mp hlo_mem).resolve_left hlo_eq
          have hhi_in : hi ∈ y :: ys := by
            rcases List.mem_cons.mp hhi_mem with rfl | hmem
            · linarith [htail_ge lo hlo_in]
            · exact hmem
          exact ih htail lo hi hlo hlo_in hhi_in

/-- **Lemma 3.13 (`lem:d-g`, general weighted graphs)**: Let `(W, T, c)` be any `0EwSN` instance
where `W.graph` is not acyclic (`girth(W) < ∞`) and `T` is nonempty, and let `(ℱ, δ)` be any
solution. Then there exists a finite probability distribution `(w, φ)` over mappings
`φ_i : ℱ → V^con` fixing all terminals such that for every `F, F' ∈ ℱ`,
`𝔼[ℓ^con(φ(F), φ(F'))] ≤ (120 · diam(W) / girth(W) + 2) · δ(F, F')`. -/
theorem exists_random_embedding_continuization {W : WeightedGraph V} (hcyc : ¬ W.graph.IsAcyclic)
    {c : Sym2 V → ℝ} {hc : ∀ e, 0 ≤ c e} {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofWeightedGraph W c hc T)) :
    ∃ (M : ℕ) (w : Fin M → ℝ) (φ : Fin M → s.clusters → MetricGraph W),
      (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧
      (∀ i (t : T), φ i (s.clusterOf t.1) = vertex t.1) ∧
      ∀ F F' : s.clusters,
        ∑ i, w i * dist (φ i F) (φ i F') ≤
          (120 * weightedDiam W / weightedGirth W + 2) * s.clusterMetric.dist F F' := by
  classical
  have hg_pos : 0 < weightedGirth W := weightedGirth_pos W hcyc
  have hneV : Nonempty V := let ⟨t, _⟩ := hTne; ⟨t⟩
  have hdiam_nn : 0 ≤ weightedDiam W := weightedDiam_nonneg W
  have ⟨tStar, htStar⟩ := hTne
  have hex_base : ∀ F : s.clusters, ∃ (t₁ : V) (_ : t₁ ∈ T) (t₂ : V) (_ : t₂ ∈ T)
      (p : MetricGraph W),
      girthNu hTne s F = (s.clusterMetric.dist F (s.clusterOf t₁) +
        s.clusterMetric.dist F (s.clusterOf t₂) -
        s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) / 2) / 2 ∧
      p ∈ interval (vertex t₁) (vertex t₂) ∧
      dist p (vertex t₁) = 2 * (s.clusterMetric.dist F (s.clusterOf t₁) - girthNu hTne s F) ∧
      dist p (vertex t₂) = 2 * (s.clusterMetric.dist F (s.clusterOf t₂) - girthNu hTne s F) := by
    intro F
    obtain ⟨t₁, ht₁, t₂, ht₂, hnu⟩ := exists_girthNu_min hTne s F
    have hagree : s.clusterMetric.dist (s.clusterOf t₁) (s.clusterOf t₂) =
        dist (vertex t₁ : MetricGraph W) (vertex t₂) := by
      rw [dist_vertex]
      exact s.agree_terminals ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ _ _ (s.mem_clusterOf t₁) (s.mem_clusterOf t₂)
    have hr1 : 0 ≤ 2 * (s.clusterMetric.dist F (s.clusterOf t₁) - girthNu hTne s F) := by
      have h := girthNu_le hTne s F ht₁ ht₁
      rw [s.clusterMetric.dist_self] at h; linarith
    have hr2 : 0 ≤ 2 * (s.clusterMetric.dist F (s.clusterOf t₂) - girthNu hTne s F) := by
      have h := girthNu_le hTne s F ht₂ ht₂
      rw [s.clusterMetric.dist_self] at h; linarith
    have hsum : 2 * (s.clusterMetric.dist F (s.clusterOf t₁) - girthNu hTne s F) +
        2 * (s.clusterMetric.dist F (s.clusterOf t₂) - girthNu hTne s F) =
        dist (vertex t₁ : MetricGraph W) (vertex t₂) := by linarith
    obtain ⟨p, hp_int, hp1, hp2⟩ := exists_mem_interval_dist_eq
      (vertex t₁ : MetricGraph W) (vertex t₂) ⟨hr1, by linarith⟩
    exact ⟨t₁, ht₁, t₂, ht₂, p, hnu, hp_int, by rw [_root_.dist_comm]; exact hp1, by linarith⟩
  choose t₁ ht₁ t₂ ht₂ basePhi hmin hbase_int hbase1 hbase2 using hex_base
  let phiAt (r : ℝ) (F : s.clusters) : MetricGraph W :=
    if clusterTermDist hTne s F ≤ r then basePhi F else vertex tStar
  have hphi_term : ∀ (r : ℝ), 0 ≤ r → ∀ t : T, phiAt r (s.clusterOf t.1) = vertex t.1 := by
    intro r hr t
    have hAt : clusterTermDist hTne s (s.clusterOf t.1) = 0 := clusterTermDist_terminal hTne s t
    simp only [phiAt, hAt, hr, ↓reduceIte]
    have hball := girth_proj_ball_bound hTne s (s.clusterOf t.1) (hmin _)
    rw [hAt] at hball
    have hnu0 : girthNu hTne s (s.clusterOf t.1) = 0 := by
      apply le_antisymm
      · have h := girthNu_le hTne s (s.clusterOf t.1) t.2 t.2
        rw [s.clusterMetric.dist_self] at h; linarith
      · rw [hmin]
        set F₀ := s.clusterOf t.1
        have htri := s.clusterMetric.dist_triangle
          (s.clusterOf (t₁ F₀)) F₀ (s.clusterOf (t₂ F₀))
        rw [s.clusterMetric.dist_comm (s.clusterOf (t₁ F₀)) F₀] at htri
        linarith [s.clusterMetric.dist_nonneg (s.clusterOf (t₁ F₀)) (s.clusterOf (t₂ F₀))]
    have hnn2 := s.clusterMetric.dist_nonneg (s.clusterOf t.1) (s.clusterOf (t₂ (s.clusterOf t.1)))
    have h01 : s.clusterMetric.dist (s.clusterOf t.1) (s.clusterOf (t₁ (s.clusterOf t.1))) = 0 :=
      le_antisymm (by linarith) (s.clusterMetric.dist_nonneg _ _)
    have ht1_eq : t₁ (s.clusterOf t.1) = t.1 := by
      have hagree := s.agree_terminals t ⟨t₁ (s.clusterOf t.1), ht₁ (s.clusterOf t.1)⟩ _ _
        (s.mem_clusterOf t.1) (s.mem_clusterOf (t₁ (s.clusterOf t.1)))
      have h0 : vertexDist W.graph W.weight t.1 (t₁ (s.clusterOf t.1)) = 0 :=
        hagree.symm.trans h01
      exact ((vertexDist_eq_zero_iff W.weight_pos (W.connected _ _)).mp h0).symm
    have hdp : dist (basePhi (s.clusterOf t.1)) (vertex t.1) = 0 := by
      have hv : (vertex t.1 : MetricGraph W) = vertex (t₁ (s.clusterOf t.1)) :=
        congrArg vertex ht1_eq.symm
      rw [hv, hbase1 (s.clusterOf t.1), h01, hnu0]; ring
    exact dist_eq_zero.mp hdp
  have hphi_diam : ∀ (r : ℝ) (F F' : s.clusters),
      dist (phiAt r F) (phiAt r F') ≤ 2 * weightedDiam W := by
    have hnear : ∀ (r : ℝ) (X : s.clusters), ∃ v : V,
        dist (phiAt r X) (vertex v) ≤ weightedDiam W / 2 := by
      intro r X
      dsimp only [phiAt]
      split_ifs
      · have hint := mem_interval_iff.mp (hbase_int X)
        rw [dist_vertex] at hint
        have hvd := vertexDist_le_weightedDiam W (t₁ X) (t₂ X)
        rcases le_total (dist (vertex (t₁ X) : MetricGraph W) (basePhi X))
            (dist (basePhi X) (vertex (t₂ X))) with hle | hle
        · exact ⟨t₁ X, by rw [_root_.dist_comm]; linarith⟩
        · exact ⟨t₂ X, by linarith⟩
      · exact ⟨tStar, by rw [_root_.dist_self]; linarith⟩
    intro r F F'
    obtain ⟨u, hu⟩ := hnear r F
    obtain ⟨v, hv⟩ := hnear r F'
    have htri1 := dist_triangle (phiAt r F) (vertex u) (phiAt r F')
    have htri2 := dist_triangle (vertex u) (vertex v) (phiAt r F')
    rw [dist_vertex] at htri2
    rw [_root_.dist_comm (vertex v) (phiAt r F')] at htri2
    linarith [vertexDist_le_weightedDiam W u v]
  set g := weightedGirth W
  let lo0 : ℝ := g / 60
  let hi0 : ℝ := g / 30
  let clampG : ℝ → ℝ := fun x ↦ min hi0 (max lo0 x)
  let pts : Finset ℝ := ({lo0, hi0} : Finset ℝ) ∪
    (Finset.univ : Finset s.clusters).image (fun F ↦ clampG (clusterTermDist hTne s F))
  let b : List ℝ := pts.sort (· ≤ ·)
  have hlo_mem : lo0 ∈ b := (Finset.mem_sort _).mpr (mem_union_left _ (by simp))
  have hhi_mem : hi0 ∈ b := (Finset.mem_sort _).mpr (mem_union_left _ (by simp))
  have hpts_bounds : ∀ x ∈ pts, lo0 ≤ x ∧ x ≤ hi0 := by
    intro x hx
    rcases mem_union.mp hx with h12 | himg
    · simp only [mem_insert, mem_singleton] at h12
      rcases h12 with rfl | rfl <;>
        exact ⟨by dsimp [lo0, hi0]; linarith, by dsimp [lo0, hi0]; linarith⟩
    · obtain ⟨F, _, rfl⟩ := mem_image.mp himg
      exact ⟨le_min (by dsimp [lo0, hi0]; linarith) (le_max_left _ _), min_le_left _ _⟩
  have hpw_le : b.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hchain : b.IsChain (· < ·) := by
    rw [List.isChain_iff_pairwise]
    have hnd : b.Pairwise (· ≠ ·) := Finset.sort_nodup pts (· ≤ ·)
    exact (hpw_le.and hnd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  have hb_ne : b ≠ [] := List.ne_nil_of_mem hlo_mem
  have hb_head : b.head hb_ne = lo0 := by
    apply le_antisymm
    · rcases b with _ | ⟨x, xs⟩
      · exact absurd rfl hb_ne
      · rcases List.mem_cons.mp hlo_mem with rfl | hxs
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw_le).1 lo0 hxs
    · exact (hpts_bounds _ ((Finset.mem_sort _).mp (List.head_mem hb_ne))).1
  have hb_last : b.getLast hb_ne = hi0 := by
    apply le_antisymm
    · exact (hpts_bounds _ ((Finset.mem_sort _).mp (List.getLast_mem hb_ne))).2
    · have hmem_last : ∀ L : List ℝ, L.Pairwise (· ≤ ·) → (hL : L ≠ []) →
          ∀ z ∈ L, z ≤ L.getLast hL := by
        intro L; induction L with
        | nil => intro _ hL; exact absurd rfl hL
        | cons x xs ih =>
          intro hpw' _ z hz
          cases xs with
          | nil => simp only [List.mem_singleton] at hz; simp [hz]
          | cons y ys =>
            have hpw'' := List.pairwise_cons.mp hpw'
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact le_trans (hpw''.1 y (List.mem_cons_self ..))
                (ih hpw''.2 (List.cons_ne_nil y ys) y (List.mem_cons_self ..))
            · exact ih hpw''.2 (List.cons_ne_nil y ys) z hmem
      exact hmem_last b hpw_le hb_ne hi0 hhi_mem
  let intervals : List (ℝ × ℝ) := b.zip b.tail
  have hsum_len : (intervals.map (fun p ↦ p.2 - p.1)).sum = g / 60 := by
    cases hb : b with
    | nil => exact absurd hb hb_ne
    | cons x xs =>
      have hhead_eq : x = lo0 := by simpa [hb] using hb_head
      have hlast_eq : (x :: xs).getLast (List.cons_ne_nil x xs) = hi0 := by
        simpa [hb] using hb_last
      have htel := sum_sub_zip_tail_eq x xs
      simp only [intervals, hb, List.tail_cons]
      dsimp only [lo0, hi0] at hhead_eq hlast_eq
      linarith
  have hinterv_bounds : ∀ p ∈ intervals, lo0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi0 := by
    have hlt_zip : ∀ {L : List ℝ}, L.IsChain (· < ·) → ∀ p ∈ L.zip L.tail, p.1 < p.2 := by
      intro L; induction L with
      | nil => intro _ _ hp; simp at hp
      | cons x xs ih =>
        cases xs with
        | nil => intro _ _ hp; simp at hp
        | cons y ys =>
          intro hc p hp
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hm
          · exact (List.isChain_cons_cons.mp hc).1
          · exact ih (List.isChain_cons_cons.mp hc).2 p hm
    intro p hp
    have hlt := hlt_zip hchain p hp
    have h1 : p.1 ∈ pts := (Finset.mem_sort _).mp (List.of_mem_zip hp).1
    have h2 : p.2 ∈ pts := (Finset.mem_sort _).mp (List.mem_of_mem_tail (List.of_mem_zip hp).2)
    exact ⟨(hpts_bounds _ h1).1, hlt, (hpts_bounds _ h2).2⟩
  let M := intervals.length
  let w : Fin M → ℝ := fun i ↦ ((intervals.get i).2 - (intervals.get i).1) / (g / 60)
  let φ : Fin M → s.clusters → MetricGraph W :=
    fun i F ↦ phiAt (((intervals.get i).1 + (intervals.get i).2) / 2) F
  have hsum_fin_aux : ∀ (L : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ),
      ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons a as ih =>
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp
  have hsum_fin : ∀ f : ℝ × ℝ → ℝ, ∑ i : Fin M, f (intervals.get i) = (intervals.map f).sum :=
    fun f ↦ hsum_fin_aux intervals f
  have hlo_nn : 0 ≤ lo0 := by dsimp only [lo0]; positivity
  have hsum_w1 : ∑ i : Fin M, w i = 1 := by
    have h1 : (∑ i : Fin M, w i) =
        (∑ i : Fin M, ((intervals.get i).2 - (intervals.get i).1)) / (g / 60) := by
      simp only [w, div_eq_mul_inv, ← Finset.sum_mul]
    rw [h1, hsum_fin (fun p ↦ p.2 - p.1), hsum_len, div_self (by positivity)]
  refine ⟨M, w, φ, ?_, hsum_w1, ?_, ?_⟩
  · intro i
    have hb := hinterv_bounds (intervals.get i) (List.get_mem ..)
    exact div_pos (by linarith) (by positivity)
  · intro i t
    have hb := hinterv_bounds (intervals.get i) (List.get_mem ..)
    exact hphi_term _ (by linarith) t
  · intro F F'
    have hw_nn : ∀ i : Fin M, 0 ≤ w i := fun i ↦ by
      have hb := hinterv_bounds (intervals.get i) (List.get_mem ..)
      exact div_nonneg (by linarith) (by positivity)
    by_cases hbig : g / 60 < s.clusterMetric.dist F F'
    · calc ∑ i : Fin M, w i * dist (φ i F) (φ i F')
          ≤ ∑ i : Fin M, w i * (2 * weightedDiam W) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hphi_diam _ F F') (hw_nn i)
        _ = 2 * weightedDiam W := by rw [← Finset.sum_mul, hsum_w1, one_mul]
        _ ≤ (120 * weightedDiam W / g) * s.clusterMetric.dist F F' := by
            have hmul : 2 * weightedDiam W = (120 * weightedDiam W / g) * (g / 60) := by
              field_simp [hg_pos.ne']; ring
            rw [hmul]
            exact mul_le_mul_of_nonneg_left hbig.le (by positivity)
        _ ≤ (120 * weightedDiam W / g + 2) * s.clusterMetric.dist F F' := by
            nlinarith [s.clusterMetric.dist_nonneg F F']
    · push Not at hbig
      have hcase_wlog : ∀ X Y : s.clusters,
          clusterTermDist hTne s X ≤ clusterTermDist hTne s Y →
          s.clusterMetric.dist X Y ≤ g / 60 →
          ∑ i : Fin M, w i * dist (φ i X) (φ i Y) ≤
            (120 * weightedDiam W / g + 2) * s.clusterMetric.dist X Y := by
        intro X Y hAXY hXY
        let cX := clampG (clusterTermDist hTne s X)
        let cY := clampG (clusterTermDist hTne s Y)
        have hcXY : cX ≤ cY := min_le_min_left hi0 (max_le_max_left lo0 hAXY)
        have hgap : cY - cX ≤ s.clusterMetric.dist X Y := by
          have hAdiff := clusterTermDist_sub_le hTne s X Y
          dsimp only [cX, cY, clampG]
          have h1 : max lo0 (clusterTermDist hTne s Y) - max lo0 (clusterTermDist hTne s X) ≤
              clusterTermDist hTne s Y - clusterTermDist hTne s X := by
            rcases le_total lo0 (clusterTermDist hTne s X) with hx | hx
            · rw [max_eq_right (le_trans hx hAXY), max_eq_right hx]
            · rw [max_eq_left hx]
              rcases le_total lo0 (clusterTermDist hTne s Y) with hy | hy
              · rw [max_eq_right hy]; linarith
              · rw [max_eq_left hy]; linarith
          have h2 : min hi0 (max lo0 (clusterTermDist hTne s Y)) -
              min hi0 (max lo0 (clusterTermDist hTne s X)) ≤
              max lo0 (clusterTermDist hTne s Y) - max lo0 (clusterTermDist hTne s X) := by
            have hle' : max lo0 (clusterTermDist hTne s X) ≤ max lo0 (clusterTermDist hTne s Y) :=
              max_le_max_left lo0 hAXY
            rcases le_total (max lo0 (clusterTermDist hTne s Y)) hi0 with hy | hy
            · rw [min_eq_right hy, min_eq_right (le_trans hle' hy)]
            · rw [min_eq_left hy]
              rcases le_total (max lo0 (clusterTermDist hTne s X)) hi0 with hx | hx
              · rw [min_eq_right hx]; linarith
              · rw [min_eq_left hx]; linarith
          linarith
        have hpt : ∀ i : Fin M, w i * dist (φ i X) (φ i Y) ≤
            (if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
                ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
              then w i * (2 * weightedDiam W) else 0) +
            w i * (2 * s.clusterMetric.dist X Y) := by
          intro i
          set mid := ((intervals.get i).1 + (intervals.get i).2) / 2
          have hb := hinterv_bounds (intervals.get i) (List.get_mem ..)
          have hmid_lo : lo0 ≤ mid := by dsimp only [mid]; linarith [hb.1, hb.2.1]
          have hmid_hi : mid ≤ hi0 := by dsimp only [mid]; linarith [hb.2.1, hb.2.2]
          have hmid_lt_hi : mid < hi0 := by dsimp only [mid]; linarith [hb.2.1, hb.2.2]
          by_cases hAX : clusterTermDist hTne s X ≤ mid
          · by_cases hAY : clusterTermDist hTne s Y ≤ mid
            · have hclose := girth_proj_close_dist hcyc hTne s hmid_hi X Y hAX hAY
                (hXY.trans hmid_lo) (ht₁ X) (ht₂ X) (ht₁ Y) (ht₂ Y) (hmin X) (hmin Y)
                (hbase_int X) (hbase1 X) (hbase2 X) (hbase_int Y) (hbase1 Y) (hbase2 Y)
              have hphi_eq : dist (φ i X) (φ i Y) = dist (basePhi X) (basePhi Y) := by
                change dist (phiAt mid X) (phiAt mid Y) = dist (basePhi X) (basePhi Y)
                simp only [phiAt, hAX, hAY, ↓reduceIte]
              have hnn_if : (0 : ℝ) ≤
                  if cX ≤ mid ∧ mid < cY then w i * (2 * weightedDiam W) else 0 := by
                split_ifs
                · exact mul_nonneg (hw_nn i) (by linarith)
                · exact le_rfl
              have hmul_le := mul_le_mul_of_nonneg_left (hphi_eq ▸ hclose) (hw_nn i)
              linarith
            · push Not at hAY
              have hcond : cX ≤ mid ∧ mid < cY := by
                constructor
                · exact (min_le_right _ _).trans (max_le hmid_lo hAX)
                · exact lt_min hmid_lt_hi (lt_of_lt_of_le hAY (le_max_right _ _))
              simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
              have h1 := mul_le_mul_of_nonneg_left (hphi_diam mid X Y) (hw_nn i)
              have h2 : 0 ≤ w i * (2 * s.clusterMetric.dist X Y) :=
                mul_nonneg (hw_nn i) (by linarith [s.clusterMetric.dist_nonneg X Y])
              change w i * dist (phiAt mid X) (phiAt mid Y) ≤ _
              linarith
          · push Not at hAX
            have hAY : mid < clusterTermDist hTne s Y := lt_of_lt_of_le hAX hAXY
            have h0 : dist (φ i X) (φ i Y) = 0 := by
              change dist (phiAt mid X) (phiAt mid Y) = 0
              simp only [phiAt, not_le.mpr hAX, not_le.mpr hAY, ↓reduceIte, _root_.dist_self]
            rw [h0, mul_zero]
            have hnn1 : (0 : ℝ) ≤
                if cX ≤ mid ∧ mid < cY then w i * (2 * weightedDiam W) else 0 := by
              split_ifs
              · exact mul_nonneg (hw_nn i) (by linarith)
              · exact le_rfl
            have hnn2 : 0 ≤ w i * (2 * s.clusterMetric.dist X Y) :=
              mul_nonneg (hw_nn i) (by linarith [s.clusterMetric.dist_nonneg X Y])
            linarith
        have hsum_mid : (∑ i : Fin M,
            if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
               ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
            then w i else 0) ≤ (cY - cX) / (g / 60) := by
          have hrew : (∑ i : Fin M,
              if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
                 ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
              then w i else 0) =
              ((intervals.filter (fun p ↦ cX ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < cY)).map
                (fun p ↦ p.2 - p.1)).sum / (g / 60) := by
            rw [show (∑ i : Fin M,
                if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
                   ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
                then w i else 0) =
                (∑ i : Fin M,
                  if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
                     ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
                  then (intervals.get i).2 - (intervals.get i).1 else 0) / (g / 60) by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine sum_congr rfl fun i _ ↦ by dsimp [w]; split_ifs <;> ring]
            congr 1
            rw [hsum_fin
              (fun p ↦ if cX ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < cY then p.2 - p.1 else 0)]
            clear hpt hsum_len hinterv_bounds hsum_w1 hsum_fin hsum_fin_aux
            induction intervals with
            | nil => simp
            | cons p ps ih =>
              rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
              by_cases hc : cX ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < cY
              · simp [hc]
              · simp [hc]
          rw [hrew]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact sum_interval_lt_weights_le b hchain cX cY hcXY
            ((Finset.mem_sort _).mpr (mem_union_right _ (mem_image.mpr ⟨X, mem_univ _, rfl⟩)))
            ((Finset.mem_sort _).mpr (mem_union_right _ (mem_image.mpr ⟨Y, mem_univ _, rfl⟩)))
        calc ∑ i : Fin M, w i * dist (φ i X) (φ i Y)
            ≤ ∑ i : Fin M, ((if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
                  ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
                then w i * (2 * weightedDiam W) else 0) +
                w i * (2 * s.clusterMetric.dist X Y)) := sum_le_sum fun i _ ↦ hpt i
          _ = (∑ i : Fin M, if cX ≤ ((intervals.get i).1 + (intervals.get i).2) / 2 ∧
                  ((intervals.get i).1 + (intervals.get i).2) / 2 < cY
                then w i else 0) * (2 * weightedDiam W) +
              (∑ i : Fin M, w i) * (2 * s.clusterMetric.dist X Y) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
              congr 1
              refine sum_congr rfl fun i _ ↦ by split_ifs <;> ring
          _ ≤ ((cY - cX) / (g / 60)) * (2 * weightedDiam W) +
                1 * (2 * s.clusterMetric.dist X Y) := by
              rw [hsum_w1]; gcongr
          _ ≤ (s.clusterMetric.dist X Y / (g / 60)) * (2 * weightedDiam W) +
                2 * s.clusterMetric.dist X Y := by
              have hmul := div_le_div_of_nonneg_right hgap (by positivity : (0 : ℝ) ≤ g / 60)
              have := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ 2 * weightedDiam W)
              linarith
          _ = (120 * weightedDiam W / g + 2) * s.clusterMetric.dist X Y := by
              field_simp [hg_pos.ne']; ring
      rcases le_total (clusterTermDist hTne s F) (clusterTermDist hTne s F') with hle | hle
      · exact hcase_wlog F F' hle hbig
      · have h' := hcase_wlog F' F hle (by rw [s.clusterMetric.dist_comm]; exact hbig)
        rw [s.clusterMetric.dist_comm F' F] at h'
        refine (le_of_eq ?_).trans h'
        refine sum_congr rfl fun i _ ↦ by rw [_root_.dist_comm]

/-- **Lemma 3.13 (`lem:d-g`, unweighted graphs)**: On any unweighted connected non-acyclic graph
`G`, `girth(G) ≤ 3 · diam(G)`, so the expected distortion is at most `126 · diam(G) / girth(G)`. -/
theorem exists_random_embedding_continuization_unweighted {G : SimpleGraph V}
    (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) {T : Finset V} (hTne : T.Nonempty)
    (s : SteinerSolution (ZeroExtInstance.ofUnweightedGraph G hconn T)) :
    ∃ (M : ℕ) (w : Fin M → ℝ) (φ : Fin M → s.clusters → MetricGraph (unitWeightedGraph G hconn)),
      (∀ i, 0 < w i) ∧
      (∑ i, w i = 1) ∧
      (∀ i (t : T), φ i (s.clusterOf t.1) = vertex t.1) ∧
      ∀ F F' : s.clusters,
        ∑ i, w i * dist (φ i F) (φ i F') ≤
          (126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.clusterMetric.dist F F' := by
  have hneV : Nonempty V := let ⟨t, _⟩ := hTne; ⟨t⟩
  obtain ⟨M, w, φ, hw_pos, hw_sum, hterm, hbound⟩ :=
    exists_random_embedding_continuization (W := unitWeightedGraph G hconn) hcyc hTne s
  refine ⟨M, w, φ, hw_pos, hw_sum, hterm, fun F F' ↦ (hbound F F').trans ?_⟩
  rw [weightedDiam_unit G hconn, weightedGirth_unit G hconn hcyc]
  have hg3 : 3 ≤ G.girth := SimpleGraph.three_le_girth hcyc
  have hg_pos : (0 : ℝ) < (G.girth : ℝ) := by exact_mod_cast (by omega : 0 < G.girth)
  have hediam : G.ediam ≠ ⊤ := by
    classical
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) ?_
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨p⟩ := hconn u v
    calc G.edist u v ≤ (p.bypass.length : ℕ∞) := SimpleGraph.edist_le p.bypass
      _ ≤ (Fintype.card V : ℕ∞) := by exact_mod_cast le_of_lt p.bypass_isPath.length_lt
  have hgd : G.girth ≤ 2 * G.diam + 1 := SimpleGraph.girth_le_two_mul_diam_add_one hediam
  have hdiam1 : 1 ≤ G.diam := by omega
  have hgd3 : (G.girth : ℝ) ≤ 3 * (G.diam : ℝ) := by
    exact_mod_cast (by omega : G.girth ≤ 3 * G.diam)
  have h2le : (2 : ℝ) ≤ 6 * (G.diam : ℝ) / (G.girth : ℝ) := by
    rw [le_div_iff₀ hg_pos]; linarith
  have hcoeff : 120 * (G.diam : ℝ) / (G.girth : ℝ) + 2 ≤ 126 * (G.diam : ℝ) / (G.girth : ℝ) := by
    have : 120 * (G.diam : ℝ) / (G.girth : ℝ) + 6 * (G.diam : ℝ) / (G.girth : ℝ) =
        126 * (G.diam : ℝ) / (G.girth : ℝ) := by ring
    linarith
  exact mul_le_mul_of_nonneg_right hcoeff (s.clusterMetric.dist_nonneg F F')

end GirthEmbedding

/-! ### Case-1 counterexample to Lemma 3.13 without `+ 2` or edge-shortest-path condition -/

/-- **Counterexample to unconstrained weighted Lemma 3.13 (`main.tex` lines 642–651)**:
On the triangle `K₃` (`Fin 3`) with edge lengths `ℓ(0,1) = 1`, `ℓ(1,2) = 1`, `ℓ(0,2) = M`
(`M = max 2 (2 C + 1)`), `diam(W) = 2` and `girth(W) = M + 2`. For `T = Finset.univ` and the
identity `SteinerSolution` `s`, every terminal-preserving finite random mapping `(M, w, φ)`
satisfies `𝔼[ℓ^con(φ(F_0), φ(F_1))] = 1 = δ(F_0, F_1)`, whereas
`C · (diam(W) / girth(W)) · δ(F_0, F_1) < 1`. -/
theorem counterexample_lemma_3_13_unconstrained_weights (C : ℝ) (hC : 0 < C) :
    ∃ (W : WeightedGraph (Fin 3))
      (s : SteinerSolution
        (ZeroExtInstance.ofWeightedGraph W (fun _ ↦ 1) (fun _ ↦ zero_le_one) Finset.univ)),
      ¬ W.graph.IsAcyclic ∧
      weightedDiam W = 2 ∧
      weightedGirth W = max 2 (2 * C + 1) + 2 ∧
      C * (weightedDiam W / weightedGirth W) <
        dist (vertex (0 : Fin 3) : MetricGraph W) (vertex (1 : Fin 3)) ∧
      ∀ (N : ℕ) (w : Fin N → ℝ) (φ : Fin N → s.clusters → MetricGraph W),
        (∀ i, 0 < w i) →
        (∑ i, w i = 1) →
        (∀ i (t : (Finset.univ : Finset (Fin 3))), φ i (s.clusterOf t.1) = vertex t.1) →
        ∃ F F' : s.clusters,
          C * (weightedDiam W / weightedGirth W) * s.clusterMetric.dist F F' <
            ∑ i, w i * dist (φ i F) (φ i F') := by
  let M : ℝ := max 2 (2 * C + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMC : 2 * C + 1 ≤ M := le_max_right _ _
  let w : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s((0 : Fin 3), (2 : Fin 3)) then M else 1
  have hw_pos : ∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v → 0 < w s(u, v) := by
    intro u v _
    dsimp only [w]
    split_ifs <;> linarith
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  let W : WeightedGraph (Fin 3) := ⟨⊤, w, hw_pos, hconn⟩
  have ha01 : W.graph.Adj (0 : Fin 3) 1 := by change (0 : Fin 3) ≠ 1; decide
  have ha12 : W.graph.Adj (1 : Fin 3) 2 := by change (1 : Fin 3) ≠ 2; decide
  have ha20 : W.graph.Adj (2 : Fin 3) 0 := by change (2 : Fin 3) ≠ 0; decide
  have hw01 : W.weight s((0 : Fin 3), (1 : Fin 3)) = 1 := by
    change (if s((0 : Fin 3), (1 : Fin 3)) = s(0, 2) then M else 1) = 1
    exact ite_eq_right fun h ↦ absurd h (by decide)
  have hw12 : W.weight s((1 : Fin 3), (2 : Fin 3)) = 1 := by
    change (if s((1 : Fin 3), (2 : Fin 3)) = s(0, 2) then M else 1) = 1
    exact ite_eq_right fun h ↦ absurd h (by decide)
  have hw02 : W.weight s((0 : Fin 3), (2 : Fin 3)) = M := by
    change (if s((0 : Fin 3), (2 : Fin 3)) = s(0, 2) then M else 1) = M
    simp
  have hw_ge1 : ∀ e : Sym2 (Fin 3), 1 ≤ W.weight e := fun e ↦ by
    change 1 ≤ if e = s((0 : Fin 3), (2 : Fin 3)) then M else 1
    split_ifs <;> linarith
  let c0 : W.graph.Walk (0 : Fin 3) 0 := Walk.cons ha01 (Walk.cons ha12 (Walk.cons ha20 Walk.nil))
  have hc0 : c0.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c0]⟩, ?_⟩
    · change ([s((0 : Fin 3), 1), s(1, 2), s(2, 0)] : List (Sym2 (Fin 3))).Nodup; decide
    · change ([(1 : Fin 3), 2, 0] : List (Fin 3)).Nodup; decide
  have hcyc : ¬ W.graph.IsAcyclic := fun hacyc ↦ hacyc c0 hc0
  have hdist01 : vertexDist W.graph W.weight 0 1 = 1 := by
    apply le_antisymm
    · exact (vertexDist_adj_le W.weight_nonneg ha01).trans_eq hw01
    · obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected 0 1)
      rw [← hp]
      cases p with
      | @cons _ b _ hadj q =>
        rw [walkLength_cons]
        linarith [hw_ge1 s(0, b), walkLength_nonneg W.weight W.weight_nonneg q]
  have hdist12 : vertexDist W.graph W.weight 1 2 = 1 := by
    apply le_antisymm
    · exact (vertexDist_adj_le W.weight_nonneg ha12).trans_eq hw12
    · obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected 1 2)
      rw [← hp]
      cases p with
      | @cons _ b _ hadj q =>
        rw [walkLength_cons]
        linarith [hw_ge1 s(1, b), walkLength_nonneg W.weight W.weight_nonneg q]
  have hdist02 : vertexDist W.graph W.weight 0 2 = 2 := by
    apply le_antisymm
    · calc vertexDist W.graph W.weight 0 2
          ≤ vertexDist W.graph W.weight 0 1 + vertexDist W.graph W.weight 1 2 :=
            vertexDist_triangle W.weight_nonneg (W.connected 0 1) (W.connected 1 2)
        _ = 2 := by linarith
    · obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected 0 2)
      rw [← hp]
      cases p with
      | @cons _ b _ hadj q =>
        match b, hadj, q with
        | (0 : Fin 3), hadj, _ => exact absurd hadj (W.graph.loopless.irrefl 0)
        | (1 : Fin 3), _, q =>
          cases q with
          | @cons _ c _ _ q' =>
            rw [walkLength_cons, walkLength_cons]
            linarith [hw_ge1 s((0 : Fin 3), 1), hw_ge1 s((1 : Fin 3), c),
              walkLength_nonneg W.weight W.weight_nonneg q']
        | (2 : Fin 3), _, q =>
          rw [walkLength_cons, hw02]
          linarith [walkLength_nonneg W.weight W.weight_nonneg q]
  have hdiam : weightedDiam W = 2 := by
    have hdist10 : vertexDist W.graph W.weight 1 0 = 1 := by rw [vertexDist_comm, hdist01]
    have hdist21 : vertexDist W.graph W.weight 2 1 = 1 := by rw [vertexDist_comm, hdist12]
    have hdist20 : vertexDist W.graph W.weight 2 0 = 2 := by rw [vertexDist_comm, hdist02]
    apply le_antisymm
    · rw [weightedDiam_le_iff]
      intro u v
      fin_cases u <;> fin_cases v <;>
        simp [vertexDist_self W.weight_nonneg, hdist01, hdist12, hdist02, hdist10, hdist21, hdist20]
    · rw [← hdist02]; exact vertexDist_le_weightedDiam W 0 2
  have hgirth : weightedGirth W = M + 2 := by
    have hc0_len : walkLength W.weight c0 = M + 2 := by
      simp only [c0, walkLength_cons, walkLength_nil, add_zero]
      rw [hw01, hw12, Sym2.eq_swap, hw02]; ring
    apply le_antisymm
    · exact (weightedGirth_le_walkLength W hc0).trans_eq hc0_len
    · obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_walkLength_eq_weightedGirth W hcyc
      rw [← hlen]
      have hlen3 : c.length = 3 := by
        have h3 : 3 ≤ c.length := hc.three_le_length
        have hle : c.length ≤ 3 := by
          have hnd := hc.support_nodup.length_le_card
          rw [Fintype.card_fin] at hnd
          have hsup := c.length_support
          cases hs : c.support with
          | nil => exact absurd hs c.support_ne_nil
          | cons a as => simp [hs] at hnd hsup; omega
        omega
      have hmem : ∀ e : Sym2 (Fin 3), ¬ e.IsDiag → e ∈ c.edges := by
        intro e he
        let S : Finset (Sym2 (Fin 3)) := Finset.univ.filter (fun x ↦ ¬ x.IsDiag)
        have hScard : S.card = 3 := by decide
        have hsub : c.edges.toFinset ⊆ S := by
          intro x hx
          rw [List.mem_toFinset] at hx
          rw [mem_filter]
          refine ⟨mem_univ x, ?_⟩
          induction x using Sym2.ind with
          | _ a b =>
            have hadj : W.graph.Adj a b := c.edges_subset_edgeSet hx
            exact hadj.ne
        have heq_set : c.edges.toFinset = S := Finset.eq_of_subset_of_card_le hsub (by
          rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges, hlen3, hScard])
        exact List.mem_toFinset.mp (heq_set.symm ▸ mem_filter.mpr ⟨mem_univ e, he⟩)
      unfold walkLength
      rw [← List.sum_toFinset _ hc.edges_nodup]
      have hset : c.edges.toFinset = {s((0 : Fin 3), 1), s(1, 2), s(0, 2)} := by
        ext e
        rw [List.mem_toFinset]
        constructor
        · intro he
          have hadj := c.edges_subset_edgeSet he
          induction e using Sym2.ind with
          | _ a b =>
            fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
        · intro he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> exact hmem _ (by decide)
      rw [hset]
      have h1 : s((0 : Fin 3), (1 : Fin 3)) ∉
          ({s((1 : Fin 3), 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h2 : s((1 : Fin 3), (2 : Fin 3)) ∉
          ({s((0 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, hw01, hw12, hw02]
      linarith
  let instW := ZeroExtInstance.ofWeightedGraph W (fun _ ↦ 1) (fun _ ↦ zero_le_one) Finset.univ
  have hagree : ∀ t₁ t₂ : instW.terminals,
      (SemiMetric.ofVertexDist W).dist (id t₁.1) (id t₂.1) = instW.termMetric.dist t₁ t₂ :=
    fun _ _ ↦ by rfl
  let s : SteinerSolution instW :=
    SteinerSolution.ofAssignment id (fun _ _ _ _ h ↦ h) (SemiMetric.ofVertexDist W) hagree
  have hlt : C * (weightedDiam W / weightedGirth W) <
      dist (vertex (0 : Fin 3) : MetricGraph W) (vertex (1 : Fin 3)) := by
    rw [hdiam, hgirth, dist_vertex, hdist01]
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  refine ⟨W, s, hcyc, hdiam, hgirth, hlt, ?_⟩
  intro N w_prob φ _ hw_sum hterm
  refine ⟨s.clusterOf 0, s.clusterOf 1, ?_⟩
  have hterm0 : (0 : Fin 3) ∈ instW.terminals := mem_univ _
  have hterm1 : (1 : Fin 3) ∈ instW.terminals := mem_univ _
  have hs_dist : s.clusterMetric.dist (s.clusterOf 0) (s.clusterOf 1) = 1 := by
    have ha := s.agree_terminals ⟨0, hterm0⟩ ⟨1, hterm1⟩ (s.clusterOf 0) (s.clusterOf 1)
      (s.mem_clusterOf 0) (s.mem_clusterOf 1)
    change s.clusterMetric.dist (s.clusterOf 0) (s.clusterOf 1) =
      vertexDist W.graph W.weight 0 1 at ha
    rw [ha, hdist01]
  have hsum_eq : ∑ i : Fin N, w_prob i * dist (φ i (s.clusterOf 0)) (φ i (s.clusterOf 1)) =
      dist (vertex (0 : Fin 3) : MetricGraph W) (vertex (1 : Fin 3)) := by
    calc ∑ i : Fin N, w_prob i * dist (φ i (s.clusterOf 0)) (φ i (s.clusterOf 1))
        = ∑ i : Fin N, w_prob i * dist (vertex (0 : Fin 3) : MetricGraph W) (vertex (1 : Fin 3)) :=
          sum_congr rfl fun i _ ↦ by rw [hterm i ⟨0, mem_univ _⟩, hterm i ⟨1, mem_univ _⟩]
      _ = (∑ i : Fin N, w_prob i) *
            dist (vertex (0 : Fin 3) : MetricGraph W) (vertex (1 : Fin 3)) :=
          (Finset.sum_mul ..).symm
      _ = dist (vertex (0 : Fin 3) : MetricGraph W) (vertex (1 : Fin 3)) := by
          rw [hw_sum, one_mul]
  rw [hs_dist, mul_one, hsum_eq]
  exact hlt

/-! ### Rounding a general `0EwSN` solution to a canonical solution (Section 3.3) -/

section RoundingToCanonical

/-- Every point of the continuization of a unit-weight graph is within distance `1/2` of some
vertex. -/
private theorem exists_vertex_dist_le_half {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (p : MetricGraph (unitWeightedGraph G hconn)) :
    ∃ u : V, dist p (vertex u) ≤ 1 / 2 := by
  induction p using ind_simple with
  | vertex v => exact ⟨v, by rw [_root_.dist_self]; norm_num⟩
  | edgePoint d t =>
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine ⟨d.fst, ?_⟩
      rw [dist_edgePoint_vertex]
      refine (min_le_left _ _).trans ?_
      rw [vertexDist_self (unitWeightedGraph G hconn).weight_nonneg, unitWeightedGraph_weight]
      linarith
    · refine ⟨d.snd, ?_⟩
      rw [dist_edgePoint_vertex]
      refine (min_le_right _ _).trans ?_
      rw [vertexDist_self (unitWeightedGraph G hconn).weight_nonneg, unitWeightedGraph_weight]
      linarith

/-- Rounding a point `p` in the continuization of a unit-weight graph to a nearby vertex, fixing
all vertices (`main.tex` line 661). -/
private noncomputable def roundToVertex {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (p : MetricGraph (unitWeightedGraph G hconn)) : V := by
  classical
  exact if h : ∃ v : V, p = vertex v then h.choose else (exists_vertex_dist_le_half hconn p).choose

private theorem roundToVertex_vertex {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) :
    roundToVertex hconn (vertex v) = v := by
  classical
  have hex : ∃ u : V, (vertex v : MetricGraph (unitWeightedGraph G hconn)) = vertex u := ⟨v, rfl⟩
  simp only [roundToVertex, hex, ↓reduceDIte]
  exact (vertex_injective hex.choose_spec).symm

private theorem dist_roundToVertex_le_half {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (p : MetricGraph (unitWeightedGraph G hconn)) :
    dist p (vertex (roundToVertex hconn p)) ≤ 1 / 2 := by
  classical
  dsimp only [roundToVertex]
  split_ifs with h
  · rw [← h.choose_spec, _root_.dist_self]; norm_num
  · exact (exists_vertex_dist_le_half hconn p).choose_spec

/-- **Rounding to a canonical solution (Section 3.3, `main.tex` lines 656–672)**:
Given any `0EwSN` solution `s` on an unweighted connected non-acyclic graph `G` with nonempty
terminal set `T`, there exists a `CanonicalSolution` `cs` with `cs.toSteiner.size ≤ s.size` and
`cs.toSteiner.cost ≤ (126 · diam(G) / girth(G)) · s.cost + 2 · |E(G)|`. -/
theorem exists_canonical_of_steinerSolution {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) {T : Finset V}
    (hTne : T.Nonempty) (s : SteinerSolution (ZeroExtInstance.ofUnweightedGraph G hconn T)) :
    ∃ cs : CanonicalSolution G hconn T,
      cs.toSteiner.size ≤ s.size ∧
      cs.toSteiner.cost ≤
        (126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.cost + 2 * (G.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨M, w, φ, hw_pos, hw_sum, hterm, hbound⟩ :=
    exists_random_embedding_continuization_unweighted hconn hcyc hTne s
  let W := unitWeightedGraph G hconn
  let δG : SemiMetric V := SemiMetric.ofVertexDist W
  let assignOf (i : Fin M) : V → V := fun v ↦ roundToVertex hconn (φ i (s.clusterOf v))
  have hassign_term : ∀ (i : Fin M) (t : T), assignOf i t.1 = t.1 := by
    intro i t
    dsimp only [assignOf]
    rw [hterm i t, roundToVertex_vertex]
  have hexp_cost : ∑ i : Fin M, w i * edgeCost G (fun _ ↦ 1) (δG.pullback (assignOf i)) ≤
      (126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.cost + 2 * (G.edgeFinset.card : ℝ) := by
    have hswap : ∑ i : Fin M, w i * edgeCost G (fun _ ↦ 1) (δG.pullback (assignOf i)) =
        ∑ e ∈ G.edgeFinset, ∑ i : Fin M,
          w i * Sym2.lift ⟨(δG.pullback (assignOf i)).dist,
            (δG.pullback (assignOf i)).dist_comm⟩ e := by
      simp_rw [edgeCost_eq_sum, one_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hcost_s : s.cost = ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨s.toLpMetricSolution.metric.dist, s.toLpMetricSolution.metric.dist_comm⟩ e := by
      rw [SteinerSolution.cost_eq_edgeCost]
      change edgeCost G (fun _ ↦ 1) s.toLpMetricSolution.metric = _
      rw [edgeCost_eq_sum]
      refine sum_congr rfl fun e _ ↦ one_mul _
    rw [hcost_s, Finset.mul_sum,
      show 2 * (G.edgeFinset.card : ℝ) = ∑ _e ∈ G.edgeFinset, (2 : ℝ) by simp [mul_comm],
      ← Finset.sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have hpt : ∀ i : Fin M, (δG.pullback (assignOf i)).dist u v ≤
          dist (φ i (s.clusterOf u)) (φ i (s.clusterOf v)) + 2 := by
        intro i
        change vertexDist W.graph W.weight (assignOf i u) (assignOf i v) ≤ _
        rw [← dist_vertex (W := W)]
        have ht1 := dist_triangle (vertex (assignOf i u) : MetricGraph W)
          (φ i (s.clusterOf u)) (vertex (assignOf i v))
        have ht2 := dist_triangle (φ i (s.clusterOf u))
          (φ i (s.clusterOf v)) (vertex (assignOf i v))
        have hu := dist_roundToVertex_le_half hconn (φ i (s.clusterOf u))
        have hv := dist_roundToVertex_le_half hconn (φ i (s.clusterOf v))
        rw [_root_.dist_comm (vertex (assignOf i u)) (φ i (s.clusterOf u))] at ht1
        linarith
      calc ∑ i : Fin M, w i * (δG.pullback (assignOf i)).dist u v
          ≤ ∑ i : Fin M, w i * (dist (φ i (s.clusterOf u)) (φ i (s.clusterOf v)) + 2) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hw_pos i).le
        _ = (∑ i : Fin M, w i * dist (φ i (s.clusterOf u)) (φ i (s.clusterOf v))) +
              (∑ i : Fin M, w i) * 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ (126 * (G.diam : ℝ) / (G.girth : ℝ)) *
              s.toLpMetricSolution.metric.dist u v + 2 := by
            rw [hw_sum, one_mul, s.toLpMetricSolution_dist]
            linarith [hbound (s.clusterOf u) (s.clusterOf v)]
  have hex_i0 : ∃ i₀ : Fin M,
      edgeCost G (fun _ ↦ 1) (δG.pullback (assignOf i₀)) ≤
        (126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.cost + 2 * (G.edgeFinset.card : ℝ) := by
    by_contra hall
    push Not at hall
    have hM_ne : Nonempty (Fin M) := by
      by_contra hempty
      have h0 : M = 0 := by
        by_contra hne
        exact hempty ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
      subst h0
      simp at hw_sum
    have hstrict : (126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.cost + 2 * (G.edgeFinset.card : ℝ) <
        ∑ i : Fin M, w i * edgeCost G (fun _ ↦ 1) (δG.pullback (assignOf i)) := by
      calc (126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.cost + 2 * (G.edgeFinset.card : ℝ)
          = ∑ i : Fin M, w i * ((126 * (G.diam : ℝ) / (G.girth : ℝ)) * s.cost +
              2 * (G.edgeFinset.card : ℝ)) := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ < ∑ i : Fin M, w i * edgeCost G (fun _ ↦ 1) (δG.pullback (assignOf i)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
              mul_lt_mul_of_pos_left (hall i) (hw_pos i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have hinj_T : ∀ ⦃t₁ t₂ : V⦄,
      t₁ ∈ (ZeroExtInstance.ofUnweightedGraph G hconn T).terminals →
      t₂ ∈ (ZeroExtInstance.ofUnweightedGraph G hconn T).terminals →
      assignOf i₀ t₁ = assignOf i₀ t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    rw [hassign_term i₀ ⟨t₁, ht₁⟩, hassign_term i₀ ⟨t₂, ht₂⟩] at heq
    exact heq
  have hagree_T : ∀ t₁ t₂ : (ZeroExtInstance.ofUnweightedGraph G hconn T).terminals,
      δG.dist (assignOf i₀ t₁.1) (assignOf i₀ t₂.1) =
        (ZeroExtInstance.ofUnweightedGraph G hconn T).termMetric.dist t₁ t₂ := by
    intro t₁ t₂
    rw [hassign_term i₀ t₁, hassign_term i₀ t₂]
    rfl
  let sol : SteinerSolution (ZeroExtInstance.ofUnweightedGraph G hconn T) :=
    SteinerSolution.ofAssignment (assignOf i₀) hinj_T δG hagree_T
  let centerOf : sol.clusters → V := fun F ↦ assignOf i₀ (sol.nonempty_clusters F.1 F.2).choose
  have hsol_clusters : sol.clusters =
      (Finset.univ.image (assignOf i₀)).image
        (fun w ↦ Finset.univ.filter (fun v ↦ assignOf i₀ v = w)) :=
    SteinerSolution.ofAssignment_clusters (assignOf i₀) hinj_T δG hagree_T
  have hcenter_eq : ∀ (F : sol.clusters) (v : V), v ∈ F.1 → assignOf i₀ v = centerOf F := by
    intro F v hv
    have hF2 : F.1 ∈ (Finset.univ.image (assignOf i₀)).image
        (fun w ↦ Finset.univ.filter (fun v ↦ assignOf i₀ v = w)) := by
      rw [← hsol_clusters]; exact F.2
    obtain ⟨w, _, hEq⟩ := mem_image.mp hF2
    set c := (sol.nonempty_clusters F.1 F.2).choose
    have hc_mem : c ∈ F.1 := (sol.nonempty_clusters F.1 F.2).choose_spec
    rw [← hEq] at hv hc_mem
    exact (mem_filter.mp hv).2.trans (mem_filter.mp hc_mem).2.symm
  have hcenter_inj : Function.Injective centerOf := by
    intro F₁ F₂ hEq
    apply Subtype.ext
    have hF1_mem : F₁.1 ∈ (Finset.univ.image (assignOf i₀)).image
        (fun w ↦ Finset.univ.filter (fun v ↦ assignOf i₀ v = w)) := by
      rw [← hsol_clusters]; exact F₁.2
    have hF2_mem : F₂.1 ∈ (Finset.univ.image (assignOf i₀)).image
        (fun w ↦ Finset.univ.filter (fun v ↦ assignOf i₀ v = w)) := by
      rw [← hsol_clusters]; exact F₂.2
    obtain ⟨w₁, _, hF₁⟩ := mem_image.mp hF1_mem
    obtain ⟨w₂, _, hF₂⟩ := mem_image.mp hF2_mem
    have hw₁ : w₁ = centerOf F₁ := by
      set c1 := (sol.nonempty_clusters F₁.1 F₁.2).choose
      have hc1 : c1 ∈ F₁.1 := (sol.nonempty_clusters F₁.1 F₁.2).choose_spec
      rw [← hF₁] at hc1
      exact (mem_filter.mp hc1).2.symm
    have hw₂ : w₂ = centerOf F₂ := by
      set c2 := (sol.nonempty_clusters F₂.1 F₂.2).choose
      have hc2 : c2 ∈ F₂.1 := (sol.nonempty_clusters F₂.1 F₂.2).choose_spec
      rw [← hF₂] at hc2
      exact (mem_filter.mp hc2).2.symm
    rw [← hF₁, ← hF₂, hw₁, hw₂, hEq]
  have hcenter_term : ∀ (t : T) (F : sol.clusters), t.1 ∈ F.1 → centerOf F = t.1 := by
    intro t F htF
    rw [← hcenter_eq F t.1 htF, hassign_term i₀ t]
  have hdist_eq : ∀ F₁ F₂ : sol.clusters,
      sol.clusterMetric.dist F₁ F₂ = (G.dist (centerOf F₁) (centerOf F₂) : ℝ) := by
    intro F₁ F₂
    dsimp only [sol]
    rw [SteinerSolution.ofAssignment_clusterMetric_dist]
    change vertexDist G (fun _ ↦ 1) (centerOf F₁) (centerOf F₂) = _
    exact vertexDist_unit_eq_dist hconn (centerOf F₁) (centerOf F₂)
  refine ⟨⟨sol, centerOf, hcenter_inj, hcenter_term, hdist_eq⟩, ?_, ?_⟩
  · calc sol.size ≤ (Finset.univ.image (assignOf i₀)).card :=
          SteinerSolution.size_ofAssignment_le (assignOf i₀) hinj_T δG hagree_T
      _ = (Finset.univ.image (fun v ↦ roundToVertex hconn (φ i₀ (s.clusterOf v)))).card := rfl
      _ ≤ (Finset.univ.image (fun F : s.clusters ↦ roundToVertex hconn (φ i₀ F))).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          obtain ⟨u, _, rfl⟩ := mem_image.mp hv
          exact mem_image.mpr ⟨s.clusterOf u, mem_univ _, rfl⟩
      _ ≤ Fintype.card s.clusters := Finset.card_image_le.trans (by simp)
      _ = s.size := by rw [Fintype.card_coe, s.size_eq_card]
  · change sol.cost ≤ _
    dsimp only [sol]
    rw [SteinerSolution.cost_ofAssignment]
    exact hi₀

end RoundingToCanonical

end Papers.arxiv_2401_09585
