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

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_02593.HamiltonianLemmas
import Papers.arxiv_2409_02593.ZagrebBound

/-!
# First Zagreb Index Sufficient Condition for Hamiltonian Graphs

This module formalizes under standard Lean axioms the first Zagreb index sufficient condition for
Hamiltonicity of $k$-vertex-connected simple graphs ($k \ge 2$), together with concrete
intended-domain witnesses for both conclusions of the dichotomy:

1. **Guarded-denominator Hamiltonian Zagreb criteria**: if `G : SimpleGraph V` is
   `k`-vertex-connected with `2 ≤ k` and `k + 1 < Fintype.card V` (or equivalently
   `3 ≤ Fintype.card V` and `Fintype.card V ≠ k + 1`, so both `0 < G.minDegree` and
   `0 < Fintype.card V - k - 1`, making the denominator strictly positive), and
   $$M_1(G) \ge (n - k - 1)\,\Delta^2 +
     \frac{(e\,(\delta + n - k - 1))^2}{4\,\delta\,(n - k - 1)\,(k + 1)},$$
   then either `G.IsHamiltonian` or `G` is isomorphic to `completeBipartiteGraph (Fin k)
   (Fin (k + 1))`.
2. **Cleared-denominator Hamiltonian Zagreb criterion on `3 ≤ Fintype.card V`**: for every
   `k`-vertex-connected graph with `2 ≤ k` and `3 ≤ Fintype.card V` satisfying the polynomial
   cleared-denominator inequality, either `G` is Hamiltonian (including the boundary order
   `Fintype.card V = k + 1`, where `G` is already Hamiltonian by Dirac's degree bound) or `G` is
   isomorphic to `completeBipartiteGraph (Fin k) (Fin (k + 1))`.
3. **Concrete non-degenerate intended-domain witnesses**:
   * On `Fin 2 ⊕ Fin 3`, the complete bipartite graph $K_{2, 3}$ (`completeBipartiteGraph (Fin 2)
     (Fin 3)`) is $2$-vertex-connected, satisfies the Zagreb lower bound at $k = 2$ with equality
     ($30 = 30$), and is not Hamiltonian, witnessing sharpness of the exceptional branch.
   * On `Fin 5`, the edge-deleted complete graph $K_5 - e$ (`(⊤ : SimpleGraph (Fin 5)) \
     SimpleGraph.edge 0 1`) is $2$-vertex-connected, non-complete, and non-isomorphic to $K_{2, 3}$,
     strictly exceeds the Zagreb threshold at $k = 2$ ($66 > 481 / 8 = 60.125$), and is Hamiltonian.

## Main declarations

* `Papers.arxiv_2409_02593.isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge`:
  guarded-denominator first Zagreb index criterion for Hamiltonicity of $k$-vertex-connected graphs
  with `2 ≤ k` and `k + 1 < Fintype.card V`.
* `Papers.arxiv_2409_02593.isHamiltonian_or_iso_completeBipartiteGraph_of_ne_card`:
  guarded-denominator first Zagreb index criterion for Hamiltonicity of $k$-vertex-connected graphs
  with `2 ≤ k`, `3 ≤ Fintype.card V`, and `Fintype.card V ≠ k + 1`.
* `Papers.arxiv_2409_02593.isHamiltonian_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge`
  — cleared-denominator first Zagreb index criterion for Hamiltonicity of $k$-vertex-connected
  graphs with `2 ≤ k` and `3 ≤ Fintype.card V`.
* `Papers.arxiv_2409_02593.exists_completeBipartiteGraph_two_three_hamiltonianZagreb_witness`:
  extremal non-Hamiltonian $K_{2, 3}$ witness at $k = 2$.
* `Papers.arxiv_2409_02593.completeFiveSubEdge_hamiltonianZagreb_witness`:
  non-complete, non-$K_{2, 3}$ Hamiltonian $K_5 - e$ witness on `Fin 5` at $k = 2$.

## Source correspondence

* `arXiv:2409.02593v1`, Section 1, Theorem 1 (`main.tex`,
  lines 49–52) and Section 3, Proof of Theorem 1 (`main.tex`,
  lines 95–138):
  `Papers.arxiv_2409_02593.isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge`
  `Papers.arxiv_2409_02593.isHamiltonian_or_iso_completeBipartiteGraph_of_ne_card`
  `Papers.arxiv_2409_02593.isHamiltonian_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge`
  `Papers.arxiv_2409_02593.exists_completeBipartiteGraph_two_three_hamiltonianZagreb_witness`
  `Papers.arxiv_2409_02593.completeFiveSubEdge_hamiltonianZagreb_witness`

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_02593

/-! ### 1. Connectivity, Degree, and Balanced Bipartite Helpers -/

section Preliminaries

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

private lemma not_card_eq_two_mul_add_two_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} {k : ℕ}
    (hk : 2 ≤ k) (hk_δ : k ≤ G.minDegree) (hHam : ¬ G.IsHamiltonian)
    (hcardI : #I = k + 1)
    (hBip : G.IsBipartiteWith (I : Set V) ((Finset.univ \ I : Finset V) : Set V))
    (hdeg_sdiff : ∀ v ∈ Finset.univ \ I, G.degree v = G.maxDegree)
    (hΔ : k + 1 ≤ G.maxDegree) :
    Fintype.card V ≠ 2 * k + 2 := by
  intro hn_eq
  refine hHam ?_
  refine moon_moser_isHamiltonian (n := k + 1) (by omega) hBip
    (Finset.union_sdiff_of_subset (Finset.subset_univ I)) hcardI ?_ fun x hx y hy _ ↦ ?_
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcardI, hn_eq]
    omega
  · have hx_deg : k ≤ G.degree x := hk_δ.trans (G.minDegree_le_degree x)
    have hy_deg : G.degree y = G.maxDegree := hdeg_sdiff y hy
    omega

end Preliminaries

/-! ### 2. First Zagreb Index Sufficient Condition for Hamiltonicity -/

section MainTheorem

/-- **First Zagreb index sufficient condition for Hamiltonicity (guarded-denominator form)**:
if `G` is a `k`-vertex-connected finite simple graph with `2 ≤ k` and `k + 1 < Fintype.card V`, and
$$M_1(G) \ge (n - k - 1)\,\Delta^2 +
  \frac{(e\,(\delta + n - k - 1))^2}{4\,\delta\,(n - k - 1)\,(k + 1)},$$
then `G` is Hamiltonian or `G` is isomorphic to `completeBipartiteGraph (Fin k) (Fin (k + 1))`. -/
theorem isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hconn : G.IsVertexConnected k) (hn : k + 1 < Fintype.card V)
    (hM : ((Fintype.card V : ℝ) - (k : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
        ((#G.edgeFinset : ℝ) *
          ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1)) ^ 2 /
        (4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 1) *
          ((k : ℝ) + 1)) ≤ G.firstZagrebIndex) :
    G.IsHamiltonian ∨ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 1))) := by
  by_cases hHam : G.IsHamiltonian
  · exact Or.inl hHam
  right
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
  have hδ1 : 1 ≤ G.minDegree := by omega
  -- By Chvátal–Erdős, `¬ G.IsHamiltonian` forces `k + 1 ≤ G.indepNum`.
  have hk1_β : k + 1 ≤ G.indepNum := by
    by_contra hlt
    exact hHam (chvatal_erdos_isHamiltonian hconn hn3 (by omega))
  -- By Dirac's theorem, `2 * G.minDegree < Fintype.card V`, hence `2 * k + 1 ≤ Fintype.card V`.
  have hdirac_lt : 2 * G.minDegree < Fintype.card V := by
    by_contra hge
    refine hHam (SimpleGraph.isHamiltonian_of_dirac hn3 fun v ↦ ?_)
    have hv := G.minDegree_le_degree v
    omega
  have hn_ge : 2 * k + 1 ≤ Fintype.card V := by omega
  -- Extract an independent subset `I` of cardinality `k + 1` from a maximum independent set.
  obtain ⟨I₁, hNI₁⟩ := G.exists_isNIndepSet_indepNum
  have hk1_I₁ : k + 1 ≤ #I₁ := hNI₁.card_eq.symm ▸ hk1_β
  obtain ⟨I, hsubI, hcardI⟩ := Finset.exists_subset_card_eq hk1_I₁
  have hInd : G.IsIndepSet (I : Set V) := hNI₁.isIndepSet.mono (Finset.coe_subset.mpr hsubI)
  have hI1 : 1 ≤ #I := by omega
  -- Rewrite the Zagreb hypothesis to match `firstZagrebIndex_eq_of_isIndepSet` at `#I = k + 1`.
  have hsub_cast : ((Fintype.card V - #I : ℕ) : ℝ) = (Fintype.card V : ℝ) - (k : ℝ) - 1 := by
    rw [hcardI, Nat.cast_sub hn.le]
    push_cast
    ring
  have hI_cast : (#I : ℝ) = (k : ℝ) + 1 := by
    rw [hcardI]
    push_cast
    ring
  have hadd_sub :
      (G.minDegree : ℝ) + ((Fintype.card V - #I : ℕ) : ℝ) =
        (G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1 := by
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
  -- Pick a vertex `z ∈ Finset.univ \ I`; since `G` is bipartite between `I` and `univ \ I`,
  -- `G.maxDegree = G.degree z ≤ #I = k + 1`.
  have hsdiff_pos : 0 < #(Finset.univ \ I) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hcardI]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
  have hΔ_le : G.maxDegree ≤ k + 1 := by
    rw [← hdeg_sdiff z hz, ← G.card_neighborFinset_eq_degree, ← hcardI]
    exact Finset.card_le_card (isBipartiteWith_neighborFinset_subset' hBip hz)
  rcases hδ_le.eq_or_lt with h_eq | h_lt
  · -- Case 1: `G.minDegree = Fintype.card V - (k + 1)`.
    obtain ⟨-, ⟨e₀⟩⟩ := hcase_eq h_eq
    have hδ_le_Δ : G.minDegree ≤ G.maxDegree :=
      G.minDegree_le_degree z |>.trans_eq (hdeg_sdiff z hz)
    have hn_le : Fintype.card V ≤ 2 * k + 2 := by omega
    have hn_ne : Fintype.card V ≠ 2 * k + 2 := by
      intro hn_eq
      exact not_card_eq_two_mul_add_two_of_bipartite hk hk_δ hHam hcardI hBip hdeg_sdiff
        (by omega) hn_eq
    have hn_eq : Fintype.card V = 2 * k + 1 := by omega
    have hsub_k : Fintype.card V - #I = k := by omega
    exact ⟨(e₀.trans (SimpleGraph.completeBipartiteGraphCongr (finCongr hcardI)
      (finCongr hsub_k))).trans
      (SimpleGraph.completeBipartiteGraphSwapIso (Fin (k + 1)) (Fin k))⟩
  · -- Case 2: `G.minDegree < Fintype.card V - (k + 1)`.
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
    have hn_le : Fintype.card V ≤ 2 * k + 2 := by omega
    have hn_ne : Fintype.card V ≠ 2 * k + 2 := by
      intro hn_eq
      exact not_card_eq_two_mul_add_two_of_bipartite hk hk_δ hHam hcardI hBip hdeg_sdiff
        (by omega) hn_eq
    -- Then `Fintype.card V = 2 * k + 1`, so `Fintype.card V - #I = k ≤ G.minDegree`,
    -- contradicting `G.minDegree < Fintype.card V - #I`.
    omega

/-- **First Zagreb index sufficient condition for Hamiltonicity (cleared-denominator form)**:
for every `k`-vertex-connected finite simple graph `G` with `2 ≤ k` and `3 ≤ Fintype.card V`
satisfying
$$4\,\delta\,(n - k - 1)\,(k + 1)\,(n - k - 1)\,\Delta^2 +
  (e\,(\delta + n - k - 1))^2 \le 4\,\delta\,(n - k - 1)\,(k + 1)\,M_1(G),$$
either `G` is Hamiltonian or `G` is isomorphic to
`completeBipartiteGraph (Fin k) (Fin (k + 1))`. -/
theorem isHamiltonian_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hconn : G.IsVertexConnected k) (hn : 3 ≤ Fintype.card V)
    (hM : 4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 1) * ((k : ℝ) + 1) *
          (((Fintype.card V : ℝ) - (k : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2) +
        ((#G.edgeFinset : ℝ) *
          ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1)) ^ 2 ≤
        4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 1) * ((k : ℝ) + 1) *
          G.firstZagrebIndex) :
    G.IsHamiltonian ∨ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 1))) := by
  have hcard_le : k + 1 ≤ Fintype.card V := add_one_le_card_of_isVertexConnected hconn
  rcases hcard_le.eq_or_lt with heq | hlt
  · left
    refine SimpleGraph.isHamiltonian_of_dirac hn fun v ↦ ?_
    have hv : k ≤ G.degree v :=
      (le_minDegree_of_isVertexConnected hconn).trans (G.minDegree_le_degree v)
    omega
  · let D : ℝ := 4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 1) * ((k : ℝ) + 1)
    have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
      have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
      exact Nat.cast_pos.mpr (by omega)
    have hsub_pos : 0 < (Fintype.card V : ℝ) - (k : ℝ) - 1 := by
      have hlt_r : (k : ℝ) + 1 < (Fintype.card V : ℝ) := by exact_mod_cast hlt
      linarith
    have hD_pos : 0 < D := by positivity
    have hM' :
        ((Fintype.card V : ℝ) - (k : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1)) ^ 2 / D ≤
          G.firstZagrebIndex := by
      have hdiv :
          (D * (((Fintype.card V : ℝ) - (k : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2) +
              ((#G.edgeFinset : ℝ) *
                ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1)) ^ 2) / D ≤
            (D * G.firstZagrebIndex) / D :=
        div_le_div_of_nonneg_right hM hD_pos.le
      rwa [add_div, mul_div_cancel_left₀ _ hD_pos.ne', mul_div_cancel_left₀ _ hD_pos.ne'] at hdiv
    exact isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge hk hconn hlt hM'

/-- **First Zagreb index sufficient condition for Hamiltonicity (`Fintype.card V ≠ k + 1` form)**:
if `G` is a `k`-vertex-connected finite simple graph with `2 ≤ k`, `3 ≤ Fintype.card V`, and
`Fintype.card V ≠ k + 1`, and
$$M_1(G) \ge (n - k - 1)\,\Delta^2 +
  \frac{(e\,(\delta + n - k - 1))^2}{4\,\delta\,(n - k - 1)\,(k + 1)},$$
then `G` is Hamiltonian or `G` is isomorphic to `completeBipartiteGraph (Fin k) (Fin (k + 1))`. -/
theorem isHamiltonian_or_iso_completeBipartiteGraph_of_ne_card
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hconn : G.IsVertexConnected k)
    (hn : 3 ≤ Fintype.card V) (hne : Fintype.card V ≠ k + 1)
    (hM : ((Fintype.card V : ℝ) - (k : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
        ((#G.edgeFinset : ℝ) *
          ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1)) ^ 2 /
        (4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 1) *
          ((k : ℝ) + 1)) ≤ G.firstZagrebIndex) :
    G.IsHamiltonian ∨ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (k + 1))) := by
  have hlt : k + 1 < Fintype.card V :=
    Nat.lt_of_le_of_ne (add_one_le_card_of_isVertexConnected hconn) hne.symm
  let D : ℝ := 4 * (G.minDegree : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ) - 1) * ((k : ℝ) + 1)
  have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    have hk_δ : k ≤ G.minDegree := le_minDegree_of_isVertexConnected hconn
    exact Nat.cast_pos.mpr (by omega)
  have hsub_pos : 0 < (Fintype.card V : ℝ) - (k : ℝ) - 1 := by
    have hlt_r : (k : ℝ) + 1 < (Fintype.card V : ℝ) := by exact_mod_cast hlt
    linarith
  have hD_pos : 0 < D := by positivity
  refine isHamiltonian_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge hk hconn hn ?_
  have hmul :
      D * (((Fintype.card V : ℝ) - (k : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card V : ℝ) - (k : ℝ) - 1)) ^ 2 / D) ≤
        D * G.firstZagrebIndex :=
    mul_le_mul_of_nonneg_left hM hD_pos.le
  rwa [mul_add, mul_div_cancel₀ _ hD_pos.ne'] at hmul

end MainTheorem

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

@[instance_reducible]
private def decidableRelCompleteBipartiteGraph (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) (by simp)

private lemma isVertexConnected_two_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsVertexConnected (2 : ℕ) := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    decide
  · rw [isVertexReachable_iff_exists_walk]
    intro s hs hu hv
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    rcases eq_or_ne u v with rfl | hne
    · exact ⟨.nil, by simp [hu]⟩
    · cases u with
      | inl i =>
        cases v with
        | inr j =>
          exact ⟨(show G.Adj (.inl i) (.inr j) by simp [G]).toWalk, by simp [hu, hv]⟩
        | inl i' =>
          by_cases h0 : (Sum.inr 0 : Fin 2 ⊕ Fin 3) ∈ s
          · have h1 : (Sum.inr 1 : Fin 2 ⊕ Fin 3) ∉ s := fun h1s ↦
              absurd (hsub h0 h1s) (by decide)
            let p : G.Walk (.inl i) (.inl i') :=
              Walk.cons (show G.Adj (.inl i) (.inr 1) by simp [G])
                (Walk.cons (show G.Adj (.inr 1) (.inl i') by simp [G]) .nil)
            refine ⟨p, fun x hx ↦ ?_⟩
            simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · let p : G.Walk (.inl i) (.inl i') :=
              Walk.cons (show G.Adj (.inl i) (.inr 0) by simp [G])
                (Walk.cons (show G.Adj (.inr 0) (.inl i') by simp [G]) .nil)
            refine ⟨p, fun x hx ↦ ?_⟩
            simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
      | inr j =>
        cases v with
        | inl i =>
          exact ⟨(show G.Adj (.inr j) (.inl i) by simp [G]).toWalk, by simp [hu, hv]⟩
        | inr j' =>
          by_cases h0 : (Sum.inl 0 : Fin 2 ⊕ Fin 3) ∈ s
          · have h1 : (Sum.inl 1 : Fin 2 ⊕ Fin 3) ∉ s := fun h1s ↦
              absurd (hsub h0 h1s) (by decide)
            let p : G.Walk (.inr j) (.inr j') :=
              Walk.cons (show G.Adj (.inr j) (.inl 1) by simp [G])
                (Walk.cons (show G.Adj (.inl 1) (.inr j') by simp [G]) .nil)
            refine ⟨p, fun x hx ↦ ?_⟩
            simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · let p : G.Walk (.inr j) (.inr j') :=
              Walk.cons (show G.Adj (.inr j) (.inl 0) by simp [G])
                (Walk.cons (show G.Adj (.inl 0) (.inr j') by simp [G]) .nil)
            refine ⟨p, fun x hx ↦ ?_⟩
            simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption

private lemma not_isHamiltonian_completeBipartiteGraph_two_three :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsHamiltonian := by
  have hcard3 : 3 ≤ Fintype.card (Fin 2 ⊕ Fin 3) := by decide
  refine SimpleGraph.not_isHamiltonian_of_neighbor_subset hcard3
    (S := Finset.univ.image Sum.inr) (T := Finset.univ.image Sum.inl)
    ⟨Sum.inr 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ ?_ ?_
  · intro u hu v huv
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
    cases v with
    | inl j => exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    | inr _ => simp at huv
  · left
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega

private lemma completeBipartiteGraph_two_three_hamiltonianZagreb_witness
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    G.IsVertexConnected (2 : ℕ) ∧
      2 + 1 < Fintype.card (Fin 2 ⊕ Fin 3) ∧
      G.minDegree = 2 ∧
      G.maxDegree = 3 ∧
      #G.edgeFinset = 6 ∧
      G.firstZagrebIndex = 30 ∧
      ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) *
            ((2 : ℝ) + 1)) = G.firstZagrebIndex ∧
      ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) *
            ((2 : ℝ) + 1)) ≤ G.firstZagrebIndex ∧
      ¬ G.IsHamiltonian := by
  dsimp only
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  obtain ⟨hcard, hedges, hmin, hmax, hβ⟩ :=
    invariants_of_iso_completeBipartiteGraph (G := G) (by omega : 0 < 2) (by omega : 0 < 3)
      ⟨SimpleGraph.Iso.refl⟩
  have hmin2 : G.minDegree = 2 := by rw [hmin]; omega
  have hmax3 : G.maxDegree = 3 := by rw [hmax]; omega
  have hedges6 : #G.edgeFinset = 6 := by rw [hedges]
  have hβ3 : G.indepNum = 3 := by rw [hβ]; omega
  have hδ : 1 ≤ G.minDegree := by omega
  have hiso :
      Nonempty
        (G ≃g completeBipartiteGraph (Fin G.indepNum)
          (Fin (Fintype.card (Fin 2 ⊕ Fin 3) - G.indepNum))) :=
    ⟨(SimpleGraph.completeBipartiteGraphSwapIso (Fin 2) (Fin 3)).trans
      (SimpleGraph.completeBipartiteGraphCongr (finCongr hβ3.symm)
        (finCongr (by rw [hcard, hβ3])))⟩
  have heq_bound := (firstZagrebIndex_eq_bound_iff hδ).mpr (Or.inl hiso)
  have hM1 : G.firstZagrebIndex = 30 := by
    rw [heq_bound, hcard, hβ3, hmin2, hmax3, hedges6]
    norm_num
  have hM_eq :
      ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) *
            ((2 : ℝ) + 1)) = G.firstZagrebIndex := by
    rw [hM1, hcard, hmin2, hmax3, hedges6]
    norm_num
  exact ⟨isVertexConnected_two_completeBipartiteGraph_two_three, by omega, hmin2, hmax3, hedges6,
    hM1, hM_eq, hM_eq.le, not_isHamiltonian_completeBipartiteGraph_two_three⟩

/-- **Extremal non-Hamiltonian witness on `completeBipartiteGraph (Fin 2) (Fin 3)` ($K_{2, 3}$) at
`k = 2`**: equipping $K_{2, 3}$ with its canonical decidable adjacency relation, $K_{2, 3}$ is
$2$-vertex-connected on $5 > 2 + 1$ vertices (`δ = 2`, `Δ = 3`, `e = 6`), satisfies the Zagreb
lower bound of `isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge` with equality
(`30 = 30`), and is not Hamiltonian. -/
theorem exists_completeBipartiteGraph_two_three_hamiltonianZagreb_witness :
    ∃ _ : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj,
      let G := completeBipartiteGraph (Fin 2) (Fin 3)
      G.IsVertexConnected (2 : ℕ) ∧
        2 + 1 < Fintype.card (Fin 2 ⊕ Fin 3) ∧
        G.minDegree = 2 ∧
        G.maxDegree = 3 ∧
        #G.edgeFinset = 6 ∧
        G.firstZagrebIndex = 30 ∧
        ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) *
              ((2 : ℝ) + 1)) = G.firstZagrebIndex ∧
        ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
            ((#G.edgeFinset : ℝ) *
              ((G.minDegree : ℝ) + (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
            (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) - (2 : ℝ) - 1) *
              ((2 : ℝ) + 1)) ≤ G.firstZagrebIndex ∧
        ¬ G.IsHamiltonian := by
  let inst : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj :=
    decidableRelCompleteBipartiteGraph (Fin 2) (Fin 3)
  exact ⟨inst, @completeBipartiteGraph_two_three_hamiltonianZagreb_witness inst⟩

private lemma completeFiveSubEdge_adj (u v : Fin 5) :
    ((⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1).Adj u v ↔
      u ≠ v ∧ ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) := by
  rw [sdiff_adj, top_adj, edge_adj]
  tauto

private lemma card_edgeFinset_congr {V : Type*} (G : SimpleGraph V)
    (inst₁ inst₂ : Fintype G.edgeSet) :
    #(@SimpleGraph.edgeFinset V G inst₁) = #(@SimpleGraph.edgeFinset V G inst₂) := by
  congr 2
  exact Subsingleton.elim inst₁ inst₂

private lemma isVertexConnected_two_completeFiveSubEdge :
    ((⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1).IsVertexConnected (2 : ℕ) := by
  let G : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  · rw [isVertexReachable_iff_exists_walk]
    intro s hs hu hv
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    rcases eq_or_ne u v with rfl | hne
    · exact ⟨.nil, by simp [hu]⟩
    · by_cases hadj : G.Adj u v
      · exact ⟨hadj.toWalk, by simp [hu, hv]⟩
      · have hpair : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
          rw [completeFiveSubEdge_adj] at hadj
          tauto
        have hu2 : G.Adj u 2 := by
          rw [completeFiveSubEdge_adj]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have h2v : G.Adj 2 v := by
          rw [completeFiveSubEdge_adj]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hu3 : G.Adj u 3 := by
          rw [completeFiveSubEdge_adj]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have h3v : G.Adj 3 v := by
          rw [completeFiveSubEdge_adj]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        by_cases h2s : (2 : Fin 5) ∈ s
        · have h3s : (3 : Fin 5) ∉ s := fun h3 ↦ absurd (hsub h2s h3) (by decide)
          let p : G.Walk u v := Walk.cons hu3 (Walk.cons h3v .nil)
          refine ⟨p, fun x hx ↦ ?_⟩
          simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · let p : G.Walk u v := Walk.cons hu2 (Walk.cons h2v .nil)
          refine ⟨p, fun x hx ↦ ?_⟩
          simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption

private lemma degree_completeFiveSubEdge :
    let G : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1
    G.degree 0 = 3 ∧ G.degree 1 = 3 ∧ G.degree 2 = 4 ∧ G.degree 3 = 4 ∧ G.degree 4 = 4 := by
  dsimp only
  let G : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1
  have hdeg : ∀ (u : Fin 5) (S : Finset (Fin 5)),
      (∀ x : Fin 5, (u ≠ x ∧ ¬ ((u = 0 ∧ x = 1) ∨ (u = 1 ∧ x = 0))) ↔ x ∈ S) →
      G.degree u = #S := by
    intro u S hS
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [G.mem_neighborFinset, completeFiveSubEdge_adj]
    exact hS x
  refine ⟨(hdeg 0 {2, 3, 4} (by decide)).trans (by decide),
    (hdeg 1 {2, 3, 4} (by decide)).trans (by decide),
    (hdeg 2 {0, 1, 3, 4} (by decide)).trans (by decide),
    (hdeg 3 {0, 1, 2, 4} (by decide)).trans (by decide),
    (hdeg 4 {0, 1, 2, 3} (by decide)).trans (by decide)⟩

private lemma firstZagrebIndex_completeFiveSubEdge :
    ((⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1).firstZagrebIndex = 66 := by
  let G : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_completeFiveSubEdge
  rw [G.firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_five]
  change (G.degree 0 : ℝ) ^ 2 + (G.degree 1 : ℝ) ^ 2 + (G.degree 2 : ℝ) ^ 2 +
    (G.degree 3 : ℝ) ^ 2 + (G.degree 4 : ℝ) ^ 2 = 66
  rw [hd0, hd1, hd2, hd3, hd4]
  norm_num

/-- **Non-complete, non-$K_{2, 3}$ Hamiltonian witness on `Fin 5` ($K_5 - e$) at `k = 2`**:
the graph `G := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1` (`n = 5`, `e = 9`, `δ = 3`,
`Δ = 4`, `M_1 = 66 > 481 / 8 = 60.125`) satisfies every hypothesis of
`isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge` at `k = 2`, is neither
complete nor isomorphic to `completeBipartiteGraph (Fin 2) (Fin 3)`, and is Hamiltonian. -/
theorem completeFiveSubEdge_hamiltonianZagreb_witness :
    let G : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1
    G.IsVertexConnected (2 : ℕ) ∧
      2 + 1 < Fintype.card (Fin 5) ∧
      G.minDegree = 3 ∧
      G.maxDegree = 4 ∧
      #G.edgeFinset = 9 ∧
      G.firstZagrebIndex = 66 ∧
      ((Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1) *
            ((2 : ℝ) + 1)) < G.firstZagrebIndex ∧
      ((Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1) *
            ((2 : ℝ) + 1)) ≤ G.firstZagrebIndex ∧
      G ≠ ⊤ ∧
      IsEmpty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) ∧
      G.IsHamiltonian := by
  dsimp only
  let G : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.edge 0 1
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := degree_completeFiveSubEdge
  have hconn : G.IsVertexConnected (2 : ℕ) := isVertexConnected_two_completeFiveSubEdge
  have hn : 2 + 1 < Fintype.card (Fin 5) := by decide
  have hmin : G.minDegree = 3 := by
    refine le_antisymm (by rw [← hd0]; exact G.minDegree_le_degree 0)
      (G.le_minDegree_of_forall_le_degree 3 fun v ↦ ?_)
    fin_cases v
    · exact hd0.ge
    · change 3 ≤ G.degree 1; rw [hd1]
    · change 3 ≤ G.degree 2; rw [hd2]; omega
    · change 3 ≤ G.degree 3; rw [hd3]; omega
    · change 3 ≤ G.degree 4; rw [hd4]; omega
  have hmax : G.maxDegree = 4 := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le 4 fun v ↦ ?_)
      (hd2.symm.le.trans (G.degree_le_maxDegree 2))
    fin_cases v
    · change G.degree 0 ≤ 4; rw [hd0]; omega
    · change G.degree 1 ≤ 4; rw [hd1]; omega
    · exact hd2.le
    · exact hd3.le
    · exact hd4.le
  have hedges_std : #(@SimpleGraph.edgeFinset (Fin 5) G G.fintypeEdgeSet) = 9 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_five] at hsum
    change G.degree 0 + G.degree 1 + G.degree 2 + G.degree 3 + G.degree 4 =
      2 * #(@SimpleGraph.edgeFinset (Fin 5) G G.fintypeEdgeSet) at hsum
    rw [hd0, hd1, hd2, hd3, hd4] at hsum
    omega
  have hedges : #G.edgeFinset = 9 :=
    (card_edgeFinset_congr G _ G.fintypeEdgeSet).trans hedges_std
  have hM1 : G.firstZagrebIndex = 66 := firstZagrebIndex_completeFiveSubEdge
  have hM_lt :
      ((Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#G.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 5) : ℝ) - (2 : ℝ) - 1) *
            ((2 : ℝ) + 1)) < G.firstZagrebIndex := by
    rw [hM1, hmin, hmax, hedges, Fintype.card_fin]
    norm_num
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hadj : G.Adj 0 1 := by rw [htop]; decide
    rw [completeFiveSubEdge_adj] at hadj
    exact absurd hadj (by decide)
  have hempty : IsEmpty (G ≃g completeBipartiteGraph (Fin 2) (Fin 3)) := by
    refine ⟨fun e ↦ ?_⟩
    obtain ⟨-, hedges_bip, -, -, -⟩ :=
      invariants_of_iso_completeBipartiteGraph (G := G) (by omega : 0 < 2) (by omega : 0 < 3) ⟨e⟩
    rw [hedges_std] at hedges_bip
    omega
  have hM_std_le :
      ((Fintype.card (Fin 5) : ℝ) - ((2 : ℕ) : ℝ) - 1) * (G.maxDegree : ℝ) ^ 2 +
          ((#(@SimpleGraph.edgeFinset (Fin 5) G G.fintypeEdgeSet) : ℝ) *
            ((G.minDegree : ℝ) + (Fintype.card (Fin 5) : ℝ) - ((2 : ℕ) : ℝ) - 1)) ^ 2 /
          (4 * (G.minDegree : ℝ) * ((Fintype.card (Fin 5) : ℝ) - ((2 : ℕ) : ℝ) - 1) *
            (((2 : ℕ) : ℝ) + 1)) ≤ G.firstZagrebIndex := by
    rw [hM1, hmin, hmax, hedges_std, Fintype.card_fin]
    norm_num
  have hHam : G.IsHamiltonian :=
    (isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge (by omega : 2 ≤ 2)
      hconn hn hM_std_le).resolve_right (not_nonempty_iff.mpr hempty)
  exact ⟨hconn, hn, hmin, hmax, hedges, hM1, hM_lt, hM_lt.le, hne_top, hempty, hHam⟩

end Witnesses

end Papers.arxiv_2409_02593

end
