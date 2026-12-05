module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "The First Zagreb Index Conditions
   for Some Hamiltonian Properties of Graphs", arXiv:2409.02593,
   https://arxiv.org/abs/2409.02593v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteLongCycle
import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_02593.HamiltonianLemmas
import Papers.arxiv_2409_02593.ZagrebBound

/-!
# First Zagreb Index Sufficient Condition for Traceable Graphs

This module formalizes under standard Lean axioms the asymmetric bipartite long-cycle lemma and the
first Zagreb index sufficient condition for traceability of $k$-vertex-connected simple graphs
($k \ge 1$) on $n \ge 9$ vertices:

1. **Jackson's asymmetric bipartite long-cycle lemma**: if `G : SimpleGraph V` is a
   `2`-vertex-connected finite bipartite graph with covering bipartition `(A, B)` satisfying
   `#B ≤ #A`, `∀ x ∈ A, s ≤ G.degree x`, and `∀ y ∈ B, t ≤ G.degree y`, then `G` contains a cycle
   of length at least `2 * min #B (min (s + t - 1) (2 * s - 2))`.
2. **Positive-denominator traceable Zagreb criterion**: if `G : SimpleGraph V` is
   `k`-vertex-connected with `1 ≤ k`, `9 ≤ Fintype.card V`, and `k + 2 < Fintype.card V`, and
   $$M_1(G) \ge (n - k - 2)\,\Delta^2 +
     \frac{(e\,(\delta + n - k - 2))^2}{4\,\delta\,(n - k - 2)\,(k + 2)},$$
   then either `G.HasHamiltonianPath` or `G` is isomorphic to
   `completeBipartiteGraph (Fin k) (Fin (k + 2))`.
3. **Nonzero-denominator and cleared-denominator traceable Zagreb criteria**:
   * Whenever `1 ≤ k`, `G.IsVertexConnected k`, `9 ≤ Fintype.card V`, and `Fintype.card V ≠ k + 2`
     (covering `Fintype.card V = k + 1` as well as `k + 2 < Fintype.card V`), the same Zagreb bound
     implies `G.HasHamiltonianPath` or
     `Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 2)))`.
   * Whenever `1 ≤ k`, `G.IsVertexConnected k`, `9 ≤ Fintype.card V`, and
     `k + 2 ≤ Fintype.card V` (including the boundary `Fintype.card V = k + 2`), the polynomial
     cleared-denominator inequality implies the same dichotomy.

Concrete non-degenerate intended-domain witnesses ($K_{4, 6}$ and $K_{10} - e$ at $k = 4$,
$n = 10 \ge 9$) are provided in `Papers.arxiv_2409_02593.TraceableExamples`.

## Main declarations (`namespace Papers.arxiv_2409_02593`)

* `jackson_bipartite_cycle`: existence of a cycle of length at least
  `2 * min #B (min (s + t - 1) (2 * s - 2))` in a `2`-vertex-connected bipartite graph `(A, B)`
  with `#B ≤ #A`.
* `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_lt_card`: positive-denominator first Zagreb
  index criterion for traceability under `1 ≤ k`, `9 ≤ Fintype.card V`, and
  `k + 2 < Fintype.card V`.
* `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge`: nonzero-denominator
  first Zagreb index criterion for traceability under `1 ≤ k`, `9 ≤ Fintype.card V`, and
  `Fintype.card V ≠ k + 2`.
* `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge`:
  cleared-denominator first Zagreb index criterion for traceability under `1 ≤ k`,
  `9 ≤ Fintype.card V`, and `k + 2 ≤ Fintype.card V`.

## Source correspondence

* `arXiv:2409.02593v1`, Section 2, Lemma 5 (`main.tex`,
  lines 89–91): `jackson_bipartite_cycle`.
* `arXiv:2409.02593v1`, Section 1, Theorem 2 (`main.tex`,
  lines 54–56) and Section 3, Proof of Theorem 2 (`main.tex`,
  lines 143–191):
  * `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_lt_card`
  * `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge`
  * `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge`

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_02593

/-! ### 1. Jackson's Bipartite Long-Cycle Lemma and Connectivity Helpers -/

section Preliminaries

/-- **Jackson's asymmetric bipartite long-cycle theorem**: if `G` is a `2`-vertex-connected finite
bipartite graph with covering bipartition `(A, B)` satisfying `#B ≤ #A`, every vertex in `A` has
degree at least `s`, and every vertex in `B` has degree at least `t`, then `G` contains a cycle of
length at least `2 * min #B (min (s + t - 1) (2 * s - 2))`. -/
theorem jackson_bipartite_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s t : ℕ}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : A ∪ B = Finset.univ)
    (hconn : G.IsVertexConnected 2)
    (hcard : #B ≤ #A)
    (hdegA : ∀ x ∈ A, s ≤ G.degree x)
    (hdegB : ∀ y ∈ B, t ≤ G.degree y) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      2 * min #B (min (s + t - 1) (2 * s - 2)) ≤ c.length :=
  hbip.exists_isCycle_two_mul_min_le_length hcov hconn hcard hdegA hdegB

private lemma add_one_le_card_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.IsVertexConnected k) :
    k + 1 ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using hconn.add_one_le_natCard

private lemma le_minDegree_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : G.IsVertexConnected k) :
    k ≤ G.minDegree := by
  rcases k with _ | k
  · exact Nat.zero_le _
  · have hcard := add_one_le_card_of_isVertexConnected hconn
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact_mod_cast hconn.isEdgeConnected.le_minDegree

private lemma not_card_eq_two_mul_add_four_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} {k : ℕ}
    (hn9 : 9 ≤ Fintype.card V) (hk_δ : k ≤ G.minDegree) (hTr : ¬ G.HasHamiltonianPath)
    (hcardI : #I = k + 2)
    (hBip : G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V))
    (hdeg_sdiff : ∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree)
    (hΔ : k + 2 ≤ G.maxDegree) :
    Fintype.card V ≠ 2 * k + 4 := by
  intro hn_eq
  refine hTr (SimpleGraph.IsHamiltonian.hasHamiltonianPath ?_)
  refine moon_moser_isHamiltonian (n := k + 2) (by omega) hBip
    (Finset.union_sdiff_of_subset (Finset.subset_univ I)) hcardI ?_ fun x _ y hy _ ↦ ?_
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcardI, hn_eq]
    omega
  · have hx_deg : k ≤ G.degree x := hk_δ.trans (G.minDegree_le_degree x)
    have hy_deg : G.degree y = G.maxDegree := hdeg_sdiff y hy
    omega

private lemma not_card_eq_two_mul_add_three_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} {k : ℕ}
    (hconn : G.IsVertexConnected k) (hn9 : 9 ≤ Fintype.card V) (hk_δ : k ≤ G.minDegree)
    (hTr : ¬ G.HasHamiltonianPath) (hcardI : #I = k + 2)
    (hBip : G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V))
    (hdeg_sdiff : ∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree)
    (hΔ : k + 1 ≤ G.maxDegree) :
    Fintype.card V ≠ 2 * k + 3 := by
  intro hn_eq
  have hk3 : 3 ≤ k := by omega
  have hconn2 : G.IsVertexConnected 2 := hconn.anti (by exact_mod_cast (show 2 ≤ k by omega))
  have hGconn : G.Connected := hconn2.connected (by decide)
  have hcardB : #(Finset.univ \ I) = k + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcardI, hn_eq]
    omega
  obtain ⟨u, c, hc, hclen⟩ :=
    jackson_bipartite_cycle (s := k) (t := k + 1) hBip
      (Finset.union_sdiff_of_subset (Finset.subset_univ I)) hconn2
      (by omega)
      (fun x _ ↦ hk_δ.trans (G.minDegree_le_degree x))
      (fun y hy ↦ by rw [hdeg_sdiff y hy]; exact hΔ)
  have hmin : min #(Finset.univ \ I) (min (k + (k + 1) - 1) (2 * k - 2)) = k + 1 := by
    rw [hcardB]
    omega
  rw [hmin] at hclen
  exact hTr (hasHamiltonianPath_of_isConnected_of_cycle_length_ge hGconn hc (by omega))

end Preliminaries

/-! ### 2. First Zagreb Index Sufficient Conditions for Traceability -/

section MainTheorem

/-- **First Zagreb index sufficient condition for traceability (positive-denominator form)**:
if `G` is a `k`-vertex-connected finite simple graph with `1 ≤ k`, `9 ≤ Fintype.card V`, and
`k + 2 < Fintype.card V`, and
$$M_1(G) \ge (n - k - 2)\,\Delta^2 +
  \frac{(e\,(\delta + n - k - 2))^2}{4\,\delta\,(n - k - 2)\,(k + 2)},$$
then `G` has a Hamiltonian path or `G` is isomorphic to
`completeBipartiteGraph (Fin k) (Fin (k + 2))`. -/
theorem hasHamiltonianPath_or_iso_completeBipartiteGraph_of_lt_card
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hconn : G.IsVertexConnected k)
    (hn : 9 ≤ Fintype.card V) (hlt : k + 2 < Fintype.card V)
    (hM : ((Fintype.card V : ℝ) - (k : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
        ((#G.edgeFinset : ℝ) *
          ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 2)) ^ 2 /
        (4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 2) *
          ((k : ℝ) + 2)) ≤ G.firstZagrebIndex) :
    G.HasHamiltonianPath ∨ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 2))) := by
  by_cases hTr : G.HasHamiltonianPath
  · exact Or.inl hTr
  right
  have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
  have hδ1 : 1 ≤ G.minDegree := hk.trans hk_δ
  -- By Chvátal–Erdős for paths, `¬ G.HasHamiltonianPath` forces `k + 2 ≤ G.indepNum`.
  have hk2_β : k + 2 ≤ G.indepNum := by
    by_contra hlt_β
    exact hTr (chvatal_erdos_hasHamiltonianPath hconn (by omega))
  -- By Dirac's path criterion, `2 * G.minDegree < Fintype.card V - 1`, so `2 * k + 2 ≤ n`.
  have hdirac_lt : 2 * G.minDegree < Fintype.card V - 1 := by
    by_contra hge
    exact hTr (hasHamiltonianPath_of_minDegree_ge (by omega) (by omega))
  have hn_ge : 2 * k + 2 ≤ Fintype.card V := by omega
  -- Extract an independent subset `I` of cardinality `k + 2` from a maximum independent set.
  obtain ⟨I₁, hNI₁⟩ := G.exists_isNIndepSet_indepNum
  have hk2_I₁ : k + 2 ≤ #I₁ := hNI₁.card_eq.symm ▸ hk2_β
  obtain ⟨I, hsubI, hcardI⟩ := Finset.exists_subset_card_eq hk2_I₁
  have hInd : G.IsIndepSet (I : Set V) := hNI₁.isIndepSet.mono (Finset.coe_subset.mpr hsubI)
  have hI1 : 1 ≤ #I := by omega
  -- Rewrite the Zagreb hypothesis to match `firstZagrebIndex_eq_of_isIndepSet` at `#I = k + 2`.
  have hsub_cast : ((Fintype.card V - #I : ℕ) : ℝ) = (Fintype.card V : ℝ) - (k : ℝ) - 2 := by
    rw [hcardI, Nat.cast_sub hlt.le]
    push_cast
    ring
  have hI_cast : (#I : ℝ) = (k : ℝ) + 2 := by
    rw [hcardI]
    push_cast
    ring
  have hadd_sub :
      (G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ) =
        (G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 2 := by
    rw [hsub_cast]
    ring
  have hge :
      ((Fintype.card V - #I : ℕ) : ℝ) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ))) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card V - #I : ℕ) : ℝ) * (#I : ℝ)) ≤
        G.firstZagrebIndex := by
    rw [hadd_sub, hsub_cast, hI_cast]
    exact hM
  obtain ⟨hBip, hdeg_sdiff, -, hδ_le, hcase_eq, hcase_lt⟩ :=
    firstZagrebIndex_eq_of_isIndepSet hδ1 hInd hI1 hge
  -- Pick `z ∈ Finset.univ \ I`; bipartiteness gives `G.maxDegree = G.degree z ≤ #I = k + 2`.
  have hsdiff_pos : 0 < #(Finset.univ \ I) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcardI]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
  have hΔ_le : G.maxDegree ≤ k + 2 := by
    rw [← hdeg_sdiff z hz, ← G.card_neighborFinset_eq_degree, ← hcardI]
    exact Finset.card_le_card (isBipartiteWith_neighborFinset_subset' hBip hz)
  rcases hδ_le.eq_or_lt with h_eq | h_lt
  · -- Case 1: `G.minDegree = Fintype.card V - (k + 2)`.
    obtain ⟨-, ⟨e₀⟩⟩ := hcase_eq h_eq
    have hδ_le_Δ : G.minDegree ≤ G.maxDegree :=
      G.minDegree_le_degree z |>.trans_eq (hdeg_sdiff z hz)
    have hn_le : Fintype.card V ≤ 2 * k + 4 := by omega
    have hn_ne4 : Fintype.card V ≠ 2 * k + 4 := fun hn_eq ↦
      not_card_eq_two_mul_add_four_of_bipartite hn hk_δ hTr hcardI hBip hdeg_sdiff (by omega) hn_eq
    have hn_ne3 : Fintype.card V ≠ 2 * k + 3 := fun hn_eq ↦
      not_card_eq_two_mul_add_three_of_bipartite hconn hn hk_δ hTr hcardI hBip hdeg_sdiff
        (by omega) hn_eq
    have hn_eq : Fintype.card V = 2 * k + 2 := by omega
    have hsub_k : Fintype.card V - #I = k := by omega
    exact ⟨(e₀.trans (SimpleGraph.completeBipartiteGraphCongr (finCongr hcardI)
      (finCongr hsub_k))).trans
      (SimpleGraph.completeBipartiteGraphSwapIso (Fin (k + 2)) (Fin k))⟩
  · -- Case 2: `G.minDegree < Fintype.card V - (k + 2)`.
    obtain ⟨-, hP_real, -⟩ := hcase_lt h_lt
    let P := I.filter fun x ↦ G.degree x = Fintype.card V - #I
    have hP_pos_real : (0 : ℝ) < (#P : ℝ) := by
      change (0 : ℝ) < (#(I.filter fun x ↦ G.degree x = Fintype.card V - #I) : ℝ)
      rw [hP_real]
      have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := Nat.cast_pos.mpr hδ1
      have hI_pos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.mpr hI1
      have hM_pos : (0 : ℝ) < ((Fintype.card V - #I : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega : 0 < Fintype.card V - #I)
      exact div_pos (mul_pos hδ_pos hI_pos) (add_pos hδ_pos hM_pos)
    obtain ⟨x, hxP⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hP_pos_real)
    have hdeg_x : G.degree x = Fintype.card V - #I := (Finset.mem_filter.mp hxP).2
    have hsub_le_Δ : Fintype.card V - #I ≤ G.maxDegree := hdeg_x ▸ G.degree_le_maxDegree x
    have hn_le : Fintype.card V ≤ 2 * k + 4 := by omega
    have hn_ne4 : Fintype.card V ≠ 2 * k + 4 := fun hn_eq ↦
      not_card_eq_two_mul_add_four_of_bipartite hn hk_δ hTr hcardI hBip hdeg_sdiff (by omega) hn_eq
    have hn_ne3 : Fintype.card V ≠ 2 * k + 3 := fun hn_eq ↦
      not_card_eq_two_mul_add_three_of_bipartite hconn hn hk_δ hTr hcardI hBip hdeg_sdiff
        (by omega) hn_eq
    omega

/-- **First Zagreb index sufficient condition for traceability (nonzero-denominator form)**:
if `G` is a `k`-vertex-connected finite simple graph with `1 ≤ k`, `9 ≤ Fintype.card V`, and
`Fintype.card V ≠ k + 2`, and
$$M_1(G) \ge (n - k - 2)\,\Delta^2 +
  \frac{(e\,(\delta + n - k - 2))^2}{4\,\delta\,(n - k - 2)\,(k + 2)},$$
then `G` has a Hamiltonian path or `G` is isomorphic to
`completeBipartiteGraph (Fin k) (Fin (k + 2))`. -/
theorem hasHamiltonianPath_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hconn : G.IsVertexConnected k)
    (hn : 9 ≤ Fintype.card V) (hne : Fintype.card V ≠ k + 2)
    (hM : ((Fintype.card V : ℝ) - (k : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
        ((#G.edgeFinset : ℝ) *
          ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 2)) ^ 2 /
        (4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 2) *
          ((k : ℝ) + 2)) ≤ G.firstZagrebIndex) :
    G.HasHamiltonianPath ∨ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 2))) := by
  have hcard_ge : k + 1 ≤ Fintype.card V := add_one_le_card_of_isVertexConnected hconn
  rcases (show Fintype.card V = k + 1 ∨ k + 2 < Fintype.card V by omega) with heq | hlt
  · left
    have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
    exact hasHamiltonianPath_of_minDegree_ge (by omega) (by omega)
  · exact hasHamiltonianPath_or_iso_completeBipartiteGraph_of_lt_card hk hconn hn hlt hM

/-- **First Zagreb index sufficient condition for traceability (cleared-denominator form)**:
for every `k`-vertex-connected finite simple graph `G` with `1 ≤ k`, `9 ≤ Fintype.card V`, and
`k + 2 ≤ Fintype.card V` satisfying
$$4\,\delta\,(n - k - 2)\,(k + 2)\,(n - k - 2)\,\Delta^2 +
  (e\,(\delta + n - k - 2))^2 \le 4\,\delta\,(n - k - 2)\,(k + 2)\,M_1(G),$$
either `G` has a Hamiltonian path or `G` is isomorphic to
`completeBipartiteGraph (Fin k) (Fin (k + 2))`. -/
theorem hasHamiltonianPath_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hconn : G.IsVertexConnected k)
    (hn : 9 ≤ Fintype.card V) (hle : k + 2 ≤ Fintype.card V)
    (hM : 4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 2) * ((k : ℝ) + 2) *
          (((Fintype.card V : ℝ) - (k : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2) +
        ((#G.edgeFinset : ℝ) *
          ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 2)) ^ 2 ≤
        4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 2) * ((k : ℝ) + 2) *
          G.firstZagrebIndex) :
    G.HasHamiltonianPath ∨ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 2))) := by
  rcases hle.eq_or_lt with heq | hlt
  · left
    have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
    exact hasHamiltonianPath_of_minDegree_ge (by omega) (by omega)
  · let D : ℝ := 4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 2) * ((k : ℝ) + 2)
    have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
      have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
      exact Nat.cast_pos.mpr (by omega)
    have hsub_pos : 0 < (Fintype.card V : ℝ) - (k : ℝ) - 2 := by
      have hlt_r : (k : ℝ) + 2 < (Fintype.card V : ℝ) := by exact_mod_cast hlt
      linarith
    have hD_pos : 0 < D := by positivity
    have hM' :
        ((Fintype.card V : ℝ) - (k : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 2)) ^ 2 / D ≤
          G.firstZagrebIndex := by
      have hdiv :
          (D * (((Fintype.card V : ℝ) - (k : ℝ) - 2) * (G.maxDegree : ℝ) ^ 2) +
              ((#G.edgeFinset : ℝ) *
                ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 2)) ^ 2) / D ≤
            (D * G.firstZagrebIndex) / D :=
        div_le_div_of_nonneg_right hM hD_pos.le
      rwa [add_div, mul_div_cancel_left₀ _ hD_pos.ne', mul_div_cancel_left₀ _ hD_pos.ne'] at hdiv
    exact hasHamiltonianPath_or_iso_completeBipartiteGraph_of_lt_card hk hconn hn hlt hM'

end MainTheorem

end Papers.arxiv_2409_02593
