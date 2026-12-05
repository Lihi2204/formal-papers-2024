module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.DegreePower
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Definitions and Extremal Invariants for $p$-Norm Degenerate Turán Problems

This module formalizes the core paper-specific definitions, extremal invariants, and carrier
bridges from `arXiv:2411.15579` (*Phase transition of degenerate Turán problems in $p$-norms* by
Jun Gao, Xizhi Liu, Jie Ma, and Oleg Pikhurko), stated on canonical `SimpleGraph` and
`TauCeti.UniformHypergraph` carriers inside `namespace Papers.arxiv_2411_15579`.

## Main declarations

- `log2`: base-`2` real logarithm (`\log` convention of Section 2).
- `hypergraphLink`, `partiteSubgraph`, `semibipartiteSubgraph`, `IsBalancedPartition`: vertex link
  $L_{\mathcal{H}}(v)$, $r$-partite subhypergraph $\mathcal{H}[V_1, \dots, V_r]$, semibipartite
  subhypergraph $\mathcal{H}[V_1, V_2]$, and balanced $r$-partitions.
- `IsSBoundedBipartite`, `IsEvenCycleFreeUpTo`, `evenCycleFamily`, `graphFamilyPNormTuran`,
  `singleGraphPNormTuran`, `bipartiteFamilyPNormTuran`: $s$-bounded bipartite graphs,
  $C_{\le 2\ell}$-freeness, and graph $p$-norm Turán and bipartite Turán numbers.
- `codegreePower`, `codegreePNormTuranNumber`, `bookGraphTRP`, `cliqueExtensionDegree`,
  `cliqueExtensionPower`, `cliqueExtensionTuranNumber`: $(t, p)$-norms, $(r, t)$-books with $k$
  pages $B_{t, r, k}$, and $(t, r, p)$-norms from Section 7.
- `HasBipartiteOrderedCopy`, `bipartiteLeftNorm`, `bipartiteRightNorm`, `bipartiteZarankiewicz`,
  `bipartiteZarankiewiczLeft`, `bipartiteZarankiewiczRight`, `bipartiteZarankiewiczBoth`,
  `leftActiveCount`, `rightActiveCount`: ordered bipartite copies and one- and two-sided $p$-norm
  Zarankiewicz numbers from Section 7 and Appendix A.

## Source correspondence

- `arXiv-version.tex`:
  - Section 1 (`lines 189–419`): $p$-norm, $\mathrm{ex}_p(n, \mathcal{F})$, $s$-bounded bipartite
    graphs (`IsSBoundedBipartite`).
  - Section 2 (`lines 420–585`): base-`2` logarithm (`log2`), vertex link $L_{\mathcal{H}}(v)$
    (`hypergraphLink`), $\mathcal{H}[V_1, \dots, V_r]$ (`partiteSubgraph`),
    $\mathcal{H}[V_1, V_2]$ (`semibipartiteSubgraph`), balanced $r$-partitions
    (`IsBalancedPartition`).
  - Section 6 (`lines 1279–1320`): $C_{\le 2\ell}$ (`IsEvenCycleFreeUpTo`, `evenCycleFamily`).
  - Section 7 (`lines 1686–1797`): $(t, p)$-norm (`codegreePower`, `codegreePNormTuranNumber`),
    book graph $B_{t, r, k}$ (`bookGraphTRP`), $(t, r, p)$-norm (`cliqueExtensionDegree`,
    `cliqueExtensionPower`, `cliqueExtensionTuranNumber`), ordered bipartite copies and $p$-norm
    Zarankiewicz numbers (`HasBipartiteOrderedCopy`, `bipartiteLeftNorm`, `bipartiteRightNorm`,
    `bipartiteZarankiewicz`, `bipartiteZarankiewiczLeft`, `bipartiteZarankiewiczRight`,
    `bipartiteZarankiewiczBoth`, `leftActiveCount`, `rightActiveCount`).
-/

public section

namespace Papers.arxiv_2411_15579

open Finset TauCeti
open scoped SimpleGraph

/-! ### Base-2 logarithm -/

/-- Base-`2` real logarithm, matching the paper's convention (`arXiv-version.tex`, line 431). -/
noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

lemma log2_def (x : ℝ) : log2 x = Real.logb 2 x := by rfl

@[simp]
lemma log2_two : log2 2 = 1 := by
  rw [log2_def, Real.logb_self_eq_one (by norm_num)]

@[simp]
lemma log2_one : log2 1 = 0 := by
  rw [log2_def, Real.logb_one]

lemma log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  Real.logb_pos (by norm_num) hx

lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · exact (log2_pos hlt).le

lemma log2_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : log2 (x ^ y) = y * log2 x := by
  rw [log2_def, log2_def, Real.logb, Real.logb, Real.log_rpow hx, mul_div_assoc]

lemma log2_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  simpa [log2_two] using log2_rpow (by norm_num : (0 : ℝ) < 2) (n : ℝ)

/-! ### Hypergraph vertex links, multipartite subhypergraphs, and balanced partitions -/

section HypergraphOps

variable {r : ℕ} {V : Type*}

/-- The **vertex link** $L_{\mathcal{H}}(v)$ of a vertex `v` in an `r`-uniform hypergraph `H`:
the `(r - 1)`-uniform hypergraph on `V` consisting of all `(r - 1)`-element subsets `S` avoiding
`v` such that `insert v S ∈ H.edges`. -/
def hypergraphLink [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    UniformHypergraph (r - 1) V where
  edges := (univ.powersetCard (r - 1)).filter fun S ↦ v ∉ S ∧ insert v S ∈ H.edges
  edge_card _ hS := (mem_powersetCard.mp (mem_filter.mp hS).1).2

lemma hypergraphLink_def [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (v : V) :
    hypergraphLink H v =
      ⟨(univ.powersetCard (r - 1)).filter fun S ↦ v ∉ S ∧ insert v S ∈ H.edges,
        fun _ hS ↦ (mem_powersetCard.mp (mem_filter.mp hS).1).2⟩ := by rfl

@[simp]
lemma mem_edges_hypergraphLink_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {v : V} {S : Finset V} :
    S ∈ (hypergraphLink H v).edges ↔ #S = r - 1 ∧ v ∉ S ∧ insert v S ∈ H.edges := by
  simp [hypergraphLink_def, mem_powersetCard]

/-- The number of hyperedges in `hypergraphLink H v` equals `H.degree v`. -/
theorem card_edges_hypergraphLink_eq_degree [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    #(hypergraphLink H v).edges = H.degree v := by
  rw [UniformHypergraph.degree_def]
  refine card_bij' (fun S _ ↦ insert v S) (fun e _ ↦ e.erase v) ?_ ?_ ?_ ?_
  · intro S hS
    rcases mem_edges_hypergraphLink_iff.mp hS with ⟨_, _, hmem⟩
    exact UniformHypergraph.mem_incEdges_iff.mpr ⟨hmem, mem_insert_self v S⟩
  · intro e he
    rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hve⟩
    refine mem_edges_hypergraphLink_iff.mpr ⟨?_, notMem_erase v e, ?_⟩
    · rw [card_erase_of_mem hve, H.edge_card e heH]
    · rwa [insert_erase hve]
  · intro S hS
    exact erase_insert (mem_edges_hypergraphLink_iff.mp hS).2.1
  · intro e he
    exact insert_erase (UniformHypergraph.mem_incEdges_iff.mp he).2

/-- The **$r$-partite subhypergraph** $\mathcal{H}[P_0, \dots, P_{r-1}]$ consisting of all
hyperedges of `H` that contain `1` vertex from each part `P i`. -/
def partiteSubgraph [DecidableEq V] (H : UniformHypergraph r V) (P : Fin r → Finset V) :
    UniformHypergraph r V where
  edges := H.edges.filter fun e ↦ ∀ i : Fin r, #(e ∩ P i) = 1
  edge_card e he := H.edge_card e (mem_filter.mp he).1

lemma partiteSubgraph_def [DecidableEq V] (H : UniformHypergraph r V) (P : Fin r → Finset V) :
    partiteSubgraph H P =
      ⟨H.edges.filter fun e ↦ ∀ i : Fin r, #(e ∩ P i) = 1,
        fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := by rfl

@[simp]
lemma mem_edges_partiteSubgraph_iff [DecidableEq V] {H : UniformHypergraph r V}
    {P : Fin r → Finset V} {e : Finset V} :
    e ∈ (partiteSubgraph H P).edges ↔ e ∈ H.edges ∧ ∀ i : Fin r, #(e ∩ P i) = 1 := by
  rw [partiteSubgraph_def, mem_filter]

lemma edges_partiteSubgraph_subset [DecidableEq V] (H : UniformHypergraph r V)
    (P : Fin r → Finset V) : (partiteSubgraph H P).edges ⊆ H.edges := by
  rw [partiteSubgraph_def]
  exact filter_subset _ _

/-- If the parts `P` are pairwise disjoint and `1 ≤ r`, then `partiteSubgraph H P` is
`r`-partite. -/
theorem isPartite_partiteSubgraph [DecidableEq V] (H : UniformHypergraph r V) (hr : 1 ≤ r)
    {P : Fin r → Finset V} (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint P) :
    (partiteSubgraph H P).IsPartite := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  let col : V → Fin r := fun v ↦
    if h : ∃ i : Fin r, v ∈ P i then Classical.choose h else i₀
  rw [UniformHypergraph.isPartite_iff]
  refine ⟨col, fun e he ⦃u⦄ hue ⦃v⦄ hve hcol ↦ ?_⟩
  rcases mem_edges_partiteSubgraph_iff.mp he with ⟨heH, hcov⟩
  have hsub : e ⊆ univ.biUnion P := by
    have hcard_union : #(e ∩ univ.biUnion P) = r := by
      rw [inter_biUnion]
      have hdisj' : (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i ↦ e ∩ P i) := by
        intro i _ j _ hij
        exact (hdisj trivial trivial hij).mono inter_subset_right inter_subset_right
      rw [card_biUnion (fun i _ j _ hij ↦ hdisj' trivial trivial hij)]
      simp [hcov]
    have hEq := eq_of_subset_of_card_le (inter_subset_left : e ∩ univ.biUnion P ⊆ e)
      (by rw [hcard_union, H.edge_card e heH])
    intro x hx
    exact (mem_inter.mp (hEq ▸ hx)).2
  rcases mem_biUnion.mp (hsub hue) with ⟨iu, -, hiu⟩
  rcases mem_biUnion.mp (hsub hve) with ⟨iv, -, hiv⟩
  have hcu : col u = iu := by
    have hex : ∃ i : Fin r, u ∈ P i := ⟨iu, hiu⟩
    have hspec : u ∈ P (col u) := by simpa [col, hex] using Classical.choose_spec hex
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj trivial trivial hne) hspec hiu
  have hcv : col v = iv := by
    have hex : ∃ i : Fin r, v ∈ P i := ⟨iv, hiv⟩
    have hspec : v ∈ P (col v) := by simpa [col, hex] using Classical.choose_spec hex
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj trivial trivial hne) hspec hiv
  have hiuv : iu = iv := hcu.symm.trans (hcol.trans hcv)
  subst hiuv
  rcases card_eq_one.mp (hcov iu) with ⟨w, hw⟩
  exact (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hue, hiu⟩)).trans
    (mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hve, hiv⟩)).symm

/-- The **semibipartite subhypergraph** $\mathcal{H}[V_1, V_2]$ consisting of all hyperedges of
`H` contained in `V₁ ∪ V₂` that meet `V₁` in `1` vertex. -/
def semibipartiteSubgraph [DecidableEq V] (H : UniformHypergraph r V) (V₁ V₂ : Finset V) :
    UniformHypergraph r V where
  edges := H.edges.filter fun e ↦ e ⊆ V₁ ∪ V₂ ∧ #(e ∩ V₁) = 1
  edge_card e he := H.edge_card e (mem_filter.mp he).1

lemma semibipartiteSubgraph_def [DecidableEq V] (H : UniformHypergraph r V) (V₁ V₂ : Finset V) :
    semibipartiteSubgraph H V₁ V₂ =
      ⟨H.edges.filter fun e ↦ e ⊆ V₁ ∪ V₂ ∧ #(e ∩ V₁) = 1,
        fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩ := by rfl

@[simp]
lemma mem_edges_semibipartiteSubgraph_iff [DecidableEq V] {H : UniformHypergraph r V}
    {V₁ V₂ e : Finset V} :
    e ∈ (semibipartiteSubgraph H V₁ V₂).edges ↔
      e ∈ H.edges ∧ e ⊆ V₁ ∪ V₂ ∧ #(e ∩ V₁) = 1 := by
  rw [semibipartiteSubgraph_def, mem_filter]

/-- `P : Fin r → Finset V` is a **balanced `r`-partition** of `V` if its parts are pairwise
disjoint, cover `V`, and have sizes differing by at most `1`. -/
def IsBalancedPartition [Fintype V] [DecidableEq V] (P : Fin r → Finset V) : Prop :=
  (Set.univ : Set (Fin r)).PairwiseDisjoint P ∧
    univ.biUnion P = univ ∧ ∀ i j : Fin r, #(P i) ≤ #(P j) + 1

lemma isBalancedPartition_def [Fintype V] [DecidableEq V] (P : Fin r → Finset V) :
    IsBalancedPartition P =
      ((Set.univ : Set (Fin r)).PairwiseDisjoint P ∧
        univ.biUnion P = univ ∧ ∀ i j : Fin r, #(P i) ≤ #(P j) + 1) := by rfl

@[simp]
lemma isBalancedPartition_iff [Fintype V] [DecidableEq V] {P : Fin r → Finset V} :
    IsBalancedPartition P ↔
      (Set.univ : Set (Fin r)).PairwiseDisjoint P ∧
        univ.biUnion P = univ ∧ ∀ i j : Fin r, #(P i) ≤ #(P j) + 1 := by rfl

end HypergraphOps

/-! ### $s$-bounded bipartite graphs, even cycles, and graph $p$-norm Turán numbers -/

section GraphExtremal

/-- A finite simple graph `F` on `W` is **$s$-bounded bipartite** (`arXiv-version.tex`, line 393)
if there is a bipartition `V₁ ⊔ V₂ = W` of `F` such that every vertex in `V₂` has degree at most
`s`. -/
def IsSBoundedBipartite {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (s : ℕ) : Prop :=
  ∃ V₁ V₂ : Finset W,
    Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧
      F.IsBipartiteWith (V₁ : Set W) (V₂ : Set W) ∧ ∀ v ∈ V₂, F.degree v ≤ s

lemma isSBoundedBipartite_def {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (s : ℕ) :
    IsSBoundedBipartite F s =
      ∃ V₁ V₂ : Finset W,
        Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧
          F.IsBipartiteWith (V₁ : Set W) (V₂ : Set W) ∧ ∀ v ∈ V₂, F.degree v ≤ s := by rfl

@[simp]
lemma isSBoundedBipartite_iff {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {s : ℕ} :
    IsSBoundedBipartite F s ↔
      ∃ V₁ V₂ : Finset W,
        Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧
          F.IsBipartiteWith (V₁ : Set W) (V₂ : Set W) ∧ ∀ v ∈ V₂, F.degree v ≤ s := by rfl

/-- A simple graph `G` is **$C_{\le 2\ell}$-free** (`arXiv-version.tex`, line 1282) if it contains
no copy of `cycleGraph (2 * k)` for any `2 ≤ k ≤ ℓ`. -/
def IsEvenCycleFreeUpTo {V : Type*} (ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (SimpleGraph.cycleGraph (2 * k)).Free G

lemma isEvenCycleFreeUpTo_def {V : Type*} (ℓ : ℕ) (G : SimpleGraph V) :
    IsEvenCycleFreeUpTo ℓ G =
      ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (SimpleGraph.cycleGraph (2 * k)).Free G := by rfl

@[simp]
lemma isEvenCycleFreeUpTo_iff {V : Type*} {ℓ : ℕ} {G : SimpleGraph V} :
    IsEvenCycleFreeUpTo ℓ G ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (SimpleGraph.cycleGraph (2 * k)).Free G := by rfl

/-- The forbidden family $C_{\le 2\ell} = \{C_4, C_6, \dots, C_{2\ell}\}$ represented as a set of
finite `SimpleGraph`s. -/
def evenCycleFamily (ℓ : ℕ) : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  {F | ∃ k : ℕ, 2 ≤ k ∧ k ≤ ℓ ∧ F = ⟨2 * k, SimpleGraph.cycleGraph (2 * k)⟩}

lemma mem_evenCycleFamily_iff {ℓ : ℕ} {F : Σ m : ℕ, SimpleGraph (Fin m)} :
    F ∈ evenCycleFamily ℓ ↔
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ ℓ ∧ F = ⟨2 * k, SimpleGraph.cycleGraph (2 * k)⟩ := by rfl

/-- Total degree `p`-power of a `SimpleGraph` on a `Fintype` using classical decidability. -/
noncomputable def graphNorm {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ := by
  classical
  exact G.degreePower p

lemma graphNorm_eq_degreePower {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ) : graphNorm G p = G.degreePower p := by
  rw [graphNorm]
  congr!

/-- The **$p$-norm Turán number** $\mathrm{ex}_p(n, \mathcal{F})$ for a family $\mathcal{F}$ of
simple graphs on `Fin n`. -/
noncomputable def graphFamilyPNormTuran (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (p : ℝ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin n) ↦ graphNorm G p) ''
    {G : SimpleGraph (Fin n) | ∀ F ∈ ℱ, F.2.Free G})

lemma graphFamilyPNormTuran_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (p : ℝ) :
    graphFamilyPNormTuran n ℱ p =
      sSup ((fun G : SimpleGraph (Fin n) ↦ graphNorm G p) ''
        {G : SimpleGraph (Fin n) | ∀ F ∈ ℱ, F.2.Free G}) := by rfl

/-- The **$p$-norm Turán number** $\mathrm{ex}_p(n, F)$ for a single forbidden simple graph `F`. -/
noncomputable def singleGraphPNormTuran (n : ℕ) {W : Type*} (F : SimpleGraph W) (p : ℝ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin n) ↦ graphNorm G p) ''
    {G : SimpleGraph (Fin n) | F.Free G})

lemma singleGraphPNormTuran_def (n : ℕ) {W : Type*} (F : SimpleGraph W) (p : ℝ) :
    singleGraphPNormTuran n F p =
      sSup ((fun G : SimpleGraph (Fin n) ↦ graphNorm G p) ''
        {G : SimpleGraph (Fin n) | F.Free G}) := by rfl

/-- Every `F`-free simple graph `G` on `Fin n` satisfies
`G.degreePower p ≤ singleGraphPNormTuran n F p`. -/
theorem degreePower_le_singleGraphPNormTuran {n : ℕ} {W : Type*} {F : SimpleGraph W}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : F.Free G) (p : ℝ) :
    G.degreePower p ≤ singleGraphPNormTuran n F p := by
  rw [← graphNorm_eq_degreePower G p, singleGraphPNormTuran_def]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨G, hG, rfl⟩

/-- Every `ℱ`-free simple graph `G` on `Fin n` satisfies
`G.degreePower p ≤ graphFamilyPNormTuran n ℱ p`. -/
theorem degreePower_le_graphFamilyPNormTuran {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : ∀ F ∈ ℱ, F.2.Free G) (p : ℝ) :
    G.degreePower p ≤ graphFamilyPNormTuran n ℱ p := by
  rw [← graphNorm_eq_degreePower G p, graphFamilyPNormTuran_def]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨G, hG, rfl⟩

/-- The **bipartite $p$-norm Turán number** $\mathrm{ex}_p(m, n, \mathcal{F})$ for a family
$\mathcal{F}$ of simple graphs on `Fin m ⊕ Fin n`. -/
noncomputable def bipartiteFamilyPNormTuran (m n : ℕ) (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)))
    (p : ℝ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ graphNorm G p) ''
    {G : SimpleGraph (Fin m ⊕ Fin n) |
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ∀ F ∈ ℱ, F.2.Free G})

lemma bipartiteFamilyPNormTuran_def (m n : ℕ) (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)))
    (p : ℝ) :
    bipartiteFamilyPNormTuran m n ℱ p =
      sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ graphNorm G p) ''
        {G : SimpleGraph (Fin m ⊕ Fin n) |
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ∀ F ∈ ℱ, F.2.Free G}) := by
  rfl

private noncomputable def graphToHypergraphPair (F : Σ m : ℕ, SimpleGraph (Fin m)) :
    Σ m : ℕ, UniformHypergraph 2 (Fin m) := by
  classical
  exact ⟨F.1, F.2.toUniformHypergraph⟩

/-- Bridge from `SimpleGraph` families to `2`-uniform hypergraph families via
`SimpleGraph.toUniformHypergraph`. -/
noncomputable def toHypergraphFamily (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) :=
  graphToHypergraphPair '' ℱ

lemma isFree_toHypergraphFamily_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    G.toUniformHypergraph.IsFree (toHypergraphFamily ℱ) ↔ ∀ F ∈ ℱ, F.2.Free G := by
  classical
  rw [UniformHypergraph.isFree_iff]
  constructor
  · intro h F hF ⟨f⟩
    let Hpair : Σ m : ℕ, UniformHypergraph 2 (Fin m) := graphToHypergraphPair F
    have hmem : Hpair ∈ toHypergraphFamily ℱ := ⟨F, hF, rfl⟩
    refine h Hpair hmem ?_
    change F.2.toUniformHypergraph.Embeds G.toUniformHypergraph
    refine UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨f.injective, ?_⟩⟩
    rw [SimpleGraph.isHom_toUniformHypergraph_iff]
    exact fun a b hab ↦ f.toHom.map_adj hab
  · intro h H hH hemb
    rcases hH with ⟨F, hF, rfl⟩
    change F.2.toUniformHypergraph.Embeds G.toUniformHypergraph at hemb
    rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
    rw [SimpleGraph.isHom_toUniformHypergraph_iff] at hf_hom
    exact h F hF ⟨⟨⟨f, fun {a b} hab ↦ hf_hom a b hab⟩, hf_inj⟩⟩

/-- Exact equality `graphFamilyPNormTuran n ℱ p = pNormTuranNumber 2 (toHypergraphFamily ℱ) n p`
connecting the `SimpleGraph` and `UniformHypergraph 2` formulations. -/
theorem graphFamilyPNormTuran_eq_pNormTuranNumber (n : ℕ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (p : ℝ) :
    graphFamilyPNormTuran n ℱ p =
      UniformHypergraph.pNormTuranNumber 2 (toHypergraphFamily ℱ) n p := by
  classical
  rw [graphFamilyPNormTuran_def, UniformHypergraph.pNormTuranNumber_def]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, hG, rfl⟩
    refine ⟨G.toUniformHypergraph, (isFree_toHypergraphFamily_iff G ℱ).mpr hG, ?_⟩
    rw [G.toUniformHypergraph_degreePower_eq p, ← graphNorm_eq_degreePower]
  · rintro ⟨H, hH, rfl⟩
    let G : SimpleGraph (Fin n) :=
      SimpleGraph.fromRel fun u v ↦ ({u, v} : Finset (Fin n)) ∈ H.edges
    have hGH : G.toUniformHypergraph = H := by
      ext e
      constructor
      · intro he
        rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e he) with ⟨u, v, _, rfl⟩
        have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
        rcases hadj with ⟨_, hmem | hmem⟩
        · exact hmem
        · rwa [pair_comm]
      · intro he
        rcases card_eq_two.mp (H.edge_card e he) with ⟨u, v, huv, rfl⟩
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr ⟨huv, Or.inl he⟩
    refine ⟨G, (isFree_toHypergraphFamily_iff G ℱ).mp (hGH.symm ▸ hH), ?_⟩
    rw [graphNorm_eq_degreePower, ← G.toUniformHypergraph_degreePower_eq p, hGH]

end GraphExtremal

/-! ### $(t, p)$-norms, $(r, t)$-books with $k$ pages, and $(t, r, p)$-norms (Section 7) -/

section RemarksDefs

/-- The **$(t, p)$-norm** $\|\mathcal{H}\|_{t, p} = \sum_{T \in \binom{V}{t}} d_{\mathcal{H}}^p(T)$
of a finite `r`-uniform hypergraph (`arXiv-version.tex`, line 1689). -/
noncomputable def codegreePower {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (t : ℕ) (p : ℝ) : ℝ :=
  ∑ T ∈ (univ : Finset V).powersetCard t, (H.codegree T : ℝ) ^ p

lemma codegreePower_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (t : ℕ) (p : ℝ) :
    codegreePower H t p =
      ∑ T ∈ (univ : Finset V).powersetCard t, (H.codegree T : ℝ) ^ p := by rfl

/-- The **$(t, p)$-norm Turán number** $\mathrm{ex}_{t, p}(n, \mathcal{F})$
(`arXiv-version.tex`, line 1695). -/
noncomputable def codegreePNormTuranNumber (r t : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) (p : ℝ) : ℝ :=
  sSup ((fun H : UniformHypergraph r (Fin n) ↦ codegreePower H t p) ''
    {H : UniformHypergraph r (Fin n) | H.IsFree ℱ})

lemma codegreePNormTuranNumber_def (r t : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) (p : ℝ) :
    codegreePNormTuranNumber r t ℱ n p =
      sSup ((fun H : UniformHypergraph r (Fin n) ↦ codegreePower H t p) ''
        {H : UniformHypergraph r (Fin n) | H.IsFree ℱ}) := by rfl

/-- The **$(r, t)$-book with $k$ pages** $B_{t, r, k}$ (`arXiv-version.tex`, lines 1710–1716):
`k` cliques of size `r` pairwise intersecting in a common `t`-vertex spine `Fin t`, on vertex type
`Fin t ⊕ (Fin k × Fin (r - t))`. -/
@[expose] def bookGraphTRP (t r k : ℕ) : SimpleGraph (Fin t ⊕ (Fin k × Fin (r - t))) where
  Adj x y :=
    x ≠ y ∧
      match x, y with
      | .inl _, _ => True
      | _, .inl _ => True
      | .inr (i, _), .inr (j, _) => i = j
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by cases x <;> cases y <;> simp_all⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `bookGraphTRP t r k`. -/
instance instDecidableRelBookGraphTRPAdj (t r k : ℕ) :
    DecidableRel (bookGraphTRP t r k).Adj := fun x y ↦ by
  dsimp only [bookGraphTRP]
  cases x <;> cases y <;> exact inferInstance

@[simp]
lemma bookGraphTRP_adj_inl_inl {t r k : ℕ} {u v : Fin t} :
    (bookGraphTRP t r k).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [bookGraphTRP]

@[simp]
lemma bookGraphTRP_adj_inl_inr {t r k : ℕ} (u : Fin t) (p : Fin k × Fin (r - t)) :
    (bookGraphTRP t r k).Adj (.inl u) (.inr p) := by
  simp [bookGraphTRP]

@[simp]
lemma bookGraphTRP_adj_inr_inl {t r k : ℕ} (p : Fin k × Fin (r - t)) (u : Fin t) :
    (bookGraphTRP t r k).Adj (.inr p) (.inl u) := by
  simp [bookGraphTRP]

@[simp]
lemma bookGraphTRP_adj_inr_inr {t r k : ℕ} {p q : Fin k × Fin (r - t)} :
    (bookGraphTRP t r k).Adj (.inr p) (.inr q) ↔ p ≠ q ∧ p.1 = q.1 := by
  simp [bookGraphTRP]

/-- The **clique-extension degree** $d_{G, r}(S)$ (`arXiv-version.tex`, line 1724): the number of
$r$-cliques in `G` containing `S`. -/
def cliqueExtensionDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (S : Finset V) : ℕ :=
  #((G.cliqueFinset r).filter (S ⊆ ·))

lemma cliqueExtensionDegree_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    cliqueExtensionDegree G r S = #((G.cliqueFinset r).filter (S ⊆ ·)) := by rfl

/-- The **$(t, r, p)$-norm** $\|G\|_{t, r, p} = \sum_{S \in \mathcal{K}_t(G)} d_{G, r}^p(S)$
(`arXiv-version.tex`, line 1728). -/
noncomputable def cliqueExtensionPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t r : ℕ) (p : ℝ) : ℝ :=
  ∑ S ∈ G.cliqueFinset t, (cliqueExtensionDegree G r S : ℝ) ^ p

lemma cliqueExtensionPower_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t r : ℕ) (p : ℝ) :
    cliqueExtensionPower G t r p =
      ∑ S ∈ G.cliqueFinset t, (cliqueExtensionDegree G r S : ℝ) ^ p := by rfl

/-- The **$(t, r, p)$-norm Turán number** $\mathrm{ex}_{t, r, p}(n, F)$
(`arXiv-version.tex`, line 1734). -/
noncomputable def cliqueExtensionTuranNumber (t r n : ℕ) {W : Type*} (F : SimpleGraph W)
    (p : ℝ) : ℝ := by
  classical
  exact sSup ((fun G : SimpleGraph (Fin n) ↦ cliqueExtensionPower G t r p) ''
    {G : SimpleGraph (Fin n) | F.Free G})

theorem cliqueExtensionPower_le_cliqueExtensionTuranNumber {t r n : ℕ} {W : Type*}
    {F : SimpleGraph W} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : F.Free G) (p : ℝ) :
    cliqueExtensionPower G t r p ≤ cliqueExtensionTuranNumber t r n F p := by
  classical
  unfold cliqueExtensionTuranNumber
  refine le_csSup ((Set.toFinite _).bddAbove) ⟨G, hG, ?_⟩
  congr!

theorem cliqueExtensionTuranNumber_nonneg (t r n : ℕ) {W : Type*} (F : SimpleGraph W)
    (p : ℝ) : 0 ≤ cliqueExtensionTuranNumber t r n F p := by
  classical
  by_cases hne : ({G : SimpleGraph (Fin n) | F.Free G} : Set _).Nonempty
  · obtain ⟨G, hG⟩ := hne
    have hpow : 0 ≤ cliqueExtensionPower G t r p :=
      sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact hpow.trans (cliqueExtensionPower_le_cliqueExtensionTuranNumber hG p)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold cliqueExtensionTuranNumber
    rw [hne, Set.image_empty, Real.sSup_empty]

end RemarksDefs

/-! ### Ordered bipartite copies and $p$-norm Zarankiewicz numbers (Section 7 & Appendix A) -/

section ZarankiewiczDefs

variable {W₁ W₂ V₁ V₂ : Type*}

/-- An **ordered bipartite copy** of $F[W_1, W_2]$ in $G[V_1, V_2]$ (`arXiv-version.tex`,
line 1760): injective maps `f₁ : W₁ ↪ V₁` and `f₂ : W₂ ↪ V₂` preserving edges. -/
def HasBipartiteOrderedCopy (F : SimpleGraph (W₁ ⊕ W₂)) (G : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  ∃ (f₁ : W₁ ↪ V₁) (f₂ : W₂ ↪ V₂),
    ∀ x y : W₁ ⊕ W₂, F.Adj x y → G.Adj (Sum.map f₁ f₂ x) (Sum.map f₁ f₂ y)

lemma hasBipartiteOrderedCopy_def (F : SimpleGraph (W₁ ⊕ W₂)) (G : SimpleGraph (V₁ ⊕ V₂)) :
    HasBipartiteOrderedCopy F G =
      ∃ (f₁ : W₁ ↪ V₁) (f₂ : W₂ ↪ V₂),
        ∀ x y : W₁ ⊕ W₂, F.Adj x y → G.Adj (Sum.map f₁ f₂ x) (Sum.map f₁ f₂ y) := by rfl

@[simp]
lemma hasBipartiteOrderedCopy_iff {F : SimpleGraph (W₁ ⊕ W₂)} {G : SimpleGraph (V₁ ⊕ V₂)} :
    HasBipartiteOrderedCopy F G ↔
      ∃ (f₁ : W₁ ↪ V₁) (f₂ : W₂ ↪ V₂),
        ∀ x y : W₁ ⊕ W₂, F.Adj x y → G.Adj (Sum.map f₁ f₂ x) (Sum.map f₁ f₂ y) := by rfl

/-- Every ordered bipartite copy of `F` in `G` yields an ordinary `SimpleGraph.Copy F G`. -/
theorem HasBipartiteOrderedCopy.isContained {F : SimpleGraph (W₁ ⊕ W₂)}
    {G : SimpleGraph (V₁ ⊕ V₂)} (h : HasBipartiteOrderedCopy F G) : F ⊑ G := by
  rcases h with ⟨f₁, f₂, hadj⟩
  refine ⟨⟨⟨Sum.map f₁ f₂, ?_⟩, f₁.injective.sumMap f₂.injective⟩⟩
  intro x y hxy
  exact hadj x y hxy

/-- Left $p$-norm $\|G\|_{p, \mathrm{left}} = \sum_{u \in V_1} d_G^p(u)$ of a graph on
`V₁ ⊕ V₂` (`arXiv-version.tex`, line 1750). -/
noncomputable def bipartiteLeftNorm [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (p : ℝ) : ℝ := by
  classical
  exact ∑ u : V₁, (G.degree (.inl u) : ℝ) ^ p

lemma bipartiteLeftNorm_def [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    [DecidableRel G.Adj] (p : ℝ) :
    bipartiteLeftNorm G p = ∑ u : V₁, (G.degree (.inl u) : ℝ) ^ p := by
  unfold bipartiteLeftNorm
  congr!

/-- Right $p$-norm $\|G\|_{p, \mathrm{right}} = \sum_{v \in V_2} d_G^p(v)$ of a graph on
`V₁ ⊕ V₂` (`arXiv-version.tex`, line 1753). -/
noncomputable def bipartiteRightNorm [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (p : ℝ) : ℝ := by
  classical
  exact ∑ v : V₂, (G.degree (.inr v) : ℝ) ^ p

lemma bipartiteRightNorm_def [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    [DecidableRel G.Adj] (p : ℝ) :
    bipartiteRightNorm G p = ∑ v : V₂, (G.degree (.inr v) : ℝ) ^ p := by
  unfold bipartiteRightNorm
  congr!

/-- Decomposition $\|G\|_p = \|G\|_{p, \mathrm{left}} + \|G\|_{p, \mathrm{right}}$
(`arXiv-version.tex`, line 1757). -/
theorem bipartiteLeftNorm_add_bipartiteRightNorm [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (p : ℝ) :
    bipartiteLeftNorm G p + bipartiteRightNorm G p = G.degreePower p := by
  rw [bipartiteLeftNorm_def, bipartiteRightNorm_def, SimpleGraph.degreePower_def,
    Fintype.sum_sum_type]

/-- The **Zarankiewicz number** $Z(m, n, F[W_1, W_2])$ (`arXiv-version.tex`, line 1761): maximum
edge count of a bipartite graph on `Fin m ⊕ Fin n` avoiding an ordered copy of `F[W₁, W₂]`. -/
noncomputable def bipartiteZarankiewicz (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) : ℕ := by
  classical
  exact sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ #G.edgeFinset) ''
    {G : SimpleGraph (Fin m ⊕ Fin n) |
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ¬ HasBipartiteOrderedCopy F G})

/-- Every ordered-`F`-free bipartite graph `G` on `Fin m ⊕ Fin n` satisfies
`#G.edgeFinset ≤ bipartiteZarankiewicz m n F`. -/
theorem card_edgeFinset_le_bipartiteZarankiewicz {m n : ℕ} {F : SimpleGraph (W₁ ⊕ W₂)}
    {G : SimpleGraph (Fin m ⊕ Fin n)} [Fintype G.edgeSet]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G) :
    #G.edgeFinset ≤ bipartiteZarankiewicz m n F := by
  classical
  unfold bipartiteZarankiewicz
  refine le_csSup ((Set.toFinite _).bddAbove) ⟨G, ⟨hbip, hfree⟩, ?_⟩
  congr!

theorem bipartiteZarankiewicz_le_of_forall {m n : ℕ} {F : SimpleGraph (W₁ ⊕ W₂)} {B : ℕ}
    (h : ∀ G : SimpleGraph (Fin m ⊕ Fin n), [DecidableRel G.Adj] →
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
      ¬ HasBipartiteOrderedCopy F G → #G.edgeFinset ≤ B) :
    bipartiteZarankiewicz m n F ≤ B := by
  classical
  unfold bipartiteZarankiewicz
  by_cases hne : ({G : SimpleGraph (Fin m ⊕ Fin n) |
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        ¬ HasBipartiteOrderedCopy F G} : Set _).Nonempty
  · obtain ⟨G₀, hG₀⟩ := hne
    refine csSup_le ⟨#G₀.edgeFinset, G₀, hG₀, rfl⟩ ?_
    rintro _ ⟨G, ⟨hbip, hfree⟩, rfl⟩
    refine le_trans (le_of_eq ?_) (h G hbip hfree)
    congr!
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, csSup_empty, Nat.bot_eq_zero]
    exact Nat.zero_le B

/-- The **left $p$-norm Zarankiewicz number** $Z_{p, \mathrm{left}}(m, n, F[W_1, W_2])$
(`arXiv-version.tex`, line 1763). -/
noncomputable def bipartiteZarankiewiczLeft (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ bipartiteLeftNorm G p) ''
    {G : SimpleGraph (Fin m ⊕ Fin n) |
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ¬ HasBipartiteOrderedCopy F G})

lemma bipartiteZarankiewiczLeft_def (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) :
    bipartiteZarankiewiczLeft m n F p =
      sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ bipartiteLeftNorm G p) ''
        {G : SimpleGraph (Fin m ⊕ Fin n) |
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
            ¬ HasBipartiteOrderedCopy F G}) := by rfl

/-- Every ordered-`F`-free bipartite graph `G` on `Fin m ⊕ Fin n` satisfies
`bipartiteLeftNorm G p ≤ bipartiteZarankiewiczLeft m n F p`. -/
theorem bipartiteLeftNorm_le_bipartiteZarankiewiczLeft {m n : ℕ} {F : SimpleGraph (W₁ ⊕ W₂)}
    {G : SimpleGraph (Fin m ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G) (p : ℝ) :
    bipartiteLeftNorm G p ≤ bipartiteZarankiewiczLeft m n F p := by
  rw [bipartiteZarankiewiczLeft_def]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨G, ⟨hbip, hfree⟩, rfl⟩

/-- The **right $p$-norm Zarankiewicz number** $Z_{p, \mathrm{right}}(m, n, F[W_1, W_2])$
(`arXiv-version.tex`, line 1763). -/
noncomputable def bipartiteZarankiewiczRight (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ bipartiteRightNorm G p) ''
    {G : SimpleGraph (Fin m ⊕ Fin n) |
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ¬ HasBipartiteOrderedCopy F G})

lemma bipartiteZarankiewiczRight_def (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) :
    bipartiteZarankiewiczRight m n F p =
      sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ bipartiteRightNorm G p) ''
        {G : SimpleGraph (Fin m ⊕ Fin n) |
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
            ¬ HasBipartiteOrderedCopy F G}) := by rfl

/-- Every ordered-`F`-free bipartite graph `G` on `Fin m ⊕ Fin n` satisfies
`bipartiteRightNorm G p ≤ bipartiteZarankiewiczRight m n F p`. -/
theorem bipartiteRightNorm_le_bipartiteZarankiewiczRight {m n : ℕ} {F : SimpleGraph (W₁ ⊕ W₂)}
    {G : SimpleGraph (Fin m ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hfree : ¬ HasBipartiteOrderedCopy F G) (p : ℝ) :
    bipartiteRightNorm G p ≤ bipartiteZarankiewiczRight m n F p := by
  rw [bipartiteZarankiewiczRight_def]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨G, ⟨hbip, hfree⟩, rfl⟩

/-- The **two-sided $p$-norm Zarankiewicz number** $Z_p(m, n, F[W_1, W_2])$
(`arXiv-version.tex`, line 1796). -/
noncomputable def bipartiteZarankiewiczBoth (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) : ℝ :=
  sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ graphNorm G p) ''
    {G : SimpleGraph (Fin m ⊕ Fin n) |
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ ¬ HasBipartiteOrderedCopy F G})

lemma bipartiteZarankiewiczBoth_def (m n : ℕ) (F : SimpleGraph (W₁ ⊕ W₂)) (p : ℝ) :
    bipartiteZarankiewiczBoth m n F p =
      sSup ((fun G : SimpleGraph (Fin m ⊕ Fin n) ↦ graphNorm G p) ''
        {G : SimpleGraph (Fin m ⊕ Fin n) |
          G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
            ¬ HasBipartiteOrderedCopy F G}) := by rfl

/-- Number of non-isolated vertices of `F[W₁, W₂]` in the left part `W₁` (sharp leading
coefficient `leftActiveCount F - 1` for $Z_{p, \mathrm{left}}$ above the threshold; equals `|W₁|`
whenever `F` has no isolated left vertices). -/
noncomputable def leftActiveCount [Fintype W₁] [Fintype W₂] (F : SimpleGraph (W₁ ⊕ W₂)) : ℕ := by
  classical
  exact #(univ.filter fun w₁ : W₁ ↦ 0 < F.degree (.inl w₁))

lemma leftActiveCount_def [Fintype W₁] [Fintype W₂] (F : SimpleGraph (W₁ ⊕ W₂))
    [DecidableRel F.Adj] :
    leftActiveCount F = #(univ.filter fun w₁ : W₁ ↦ 0 < F.degree (.inl w₁)) := by
  unfold leftActiveCount
  congr!

/-- Number of non-isolated vertices of `F[W₁, W₂]` in the right part `W₂` (sharp leading
coefficient `rightActiveCount F - 1` for $Z_{p, \mathrm{right}}$ above the threshold; equals `|W₂|`
whenever `F` has no isolated right vertices). -/
noncomputable def rightActiveCount [Fintype W₁] [Fintype W₂] (F : SimpleGraph (W₁ ⊕ W₂)) : ℕ := by
  classical
  exact #(univ.filter fun w₂ : W₂ ↦ 0 < F.degree (.inr w₂))

lemma rightActiveCount_def [Fintype W₁] [Fintype W₂] (F : SimpleGraph (W₁ ⊕ W₂))
    [DecidableRel F.Adj] :
    rightActiveCount F = #(univ.filter fun w₂ : W₂ ↦ 0 < F.degree (.inr w₂)) := by
  unfold rightActiveCount
  congr!

end ZarankiewiczDefs

end Papers.arxiv_2411_15579
