module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.Trees
public import Papers.arxiv_2404_10996.AuxTrees
public import Papers.arxiv_2404_10996.HostFamilies34
public import Papers.arxiv_2404_10996.HostFamily1Base
public import Papers.arxiv_2404_10996.HostFamily2
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Papers.arxiv_2404_10996.CubicGirth
import Papers.arxiv_2404_10996.HostFamily1
import Papers.arxiv_2404_10996.TreeSqueeze

/-!
# Necessity Direction of the Classification for $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$

This module formalizes the necessity theorem of Yoshimi Egawa and
Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree three
and large girth* (`arXiv:2404.10996`), on `SimpleGraph` carriers under standard Lean axioms:

- **Finiteness-forced embeddings into host families**: from `IsG3TildeFinite H`, extracts an
  induced embedding of `H` into a connected $3$-regular graph of girth at least $5$ (yielding
  `H.maxDegree ≤ 3`), and into sufficiently large members of $H^{(1)}_s$ ($s \ge 5$), $H^{(2)}_s$
  ($s \ge 3$), $H^{(3)}_s$ ($s \ge 4$), and $H^{(4)}_s$ ($s \ge 3$).
- **Negative non-vacuity witnesses**: shows `IsG3TildeFinite` fails for `pathGraph 10`,
  `treeS8_0001`, `treeT8Star0`, `treeS7_101`, and `treeS82`.
- **Necessity Theorem (`thm_nec_1`, `thm_nec_1_ind`)**: every finite non-caterpillar tree `T`
  with `7 ≤ T.diam` satisfying `IsG3TildeFinite T` satisfies
  `T ⊑ treeT81 ∨ T ⊑ treeT82 ∨ T ⊑ treeT9` (equivalently `⊴`).

## Main declarations

- `exists_isIndContained_cubic_girth_five_of_isG3TildeFinite`,
  `maxDegree_le_three_of_isG3TildeFinite`.
- `exists_isIndContained_hostH1_of_isG3TildeFinite`,
  `exists_isIndContained_hostH2_of_isG3TildeFinite`,
  `exists_isIndContained_hostH3_of_isG3TildeFinite`,
  `exists_isIndContained_hostH4_of_isG3TildeFinite`.
- `not_isG3TildeFinite_pathGraph_ten`, `not_isG3TildeFinite_treeS8_0001`,
  `not_isG3TildeFinite_treeT8Star0`, `not_isG3TildeFinite_treeS7_101`,
  `not_isG3TildeFinite_treeS82`.
- `thm_nec_1`, `thm_nec_1_ind`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`):
  - Section 1 (`\label{thm-nec-1}`, lines 526–530) and Section 2 (`main.tex` lines 3398–3443):
    full necessity proof assembling Kochol's cubic girth-$5$ family (`lem_nec_1`) and host families
    $H^{(1)}_s$–$H^{(4)}_s$ (`lem_nec_H1_1`–`lem_nec_H4_1`) with tree squeezes (`TreeSqueeze`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Embedding Extraction from `IsG3TildeFinite` into Infinite Host Families -/

section HostEmbeddings

/-- If `IsG3TildeFinite H`, then `H` embeds as an induced subgraph into a finite connected
`3`-vertex-connected `3`-regular `{C_3, C_4}`-free simple graph of girth at least `5`. -/
theorem exists_isIndContained_cubic_girth_five_of_isG3TildeFinite {W : Type*}
    {H : SimpleGraph W} (hfin : IsG3TildeFinite H) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsRegularOfDegree 3 ∧
        IsC3C4Free G ∧ 5 ≤ G.girth ∧ H ⊴ G := by
  classical
  by_contra! hno
  refine not_isG3TildeFinite_of_forall_exists_natCard_gt (H := H) (fun B ↦ ?_) hfin
  obtain ⟨n, G, instDec, hBn, hconn, hvc3, hreg, _, hgirth, hegirth⟩ :=
    exists_cubic_three_vertexConnected_girth_ge 5 (by decide) (B + 1)
  have hc34 : IsC3C4Free G := isC3C4Free_iff_five_le_egirth.mpr (by simpa using hegirth)
  have hfree : ¬ (H ⊴ G) := hno n G instDec hconn hvc3 hreg hc34 hgirth
  have hmin : 3 ≤ G.minDegree :=
    have _ : Nonempty (Fin n) := hconn.nonempty
    three_le_minDegree_iff.mpr fun v ↦ by rw [hreg v]
  exact ⟨Fin n, G, isInG3Tilde_iff_minDegree.mpr ⟨hconn, hc34, hfree, hmin⟩, by
    simpa [Nat.card_fin] using Nat.lt_of_succ_le hBn⟩

/-- If `IsG3TildeFinite H`, then every finite-carrier graph `H` with decidable adjacency has
maximum degree at most `3`. -/
theorem maxDegree_le_three_of_isG3TildeFinite {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hfin : IsG3TildeFinite H) :
    H.maxDegree ≤ 3 := by
  obtain ⟨n, G, instDec, _, _, hreg, _, _, ⟨f⟩⟩ :=
    exists_isIndContained_cubic_girth_five_of_isG3TildeFinite hfin
  refine H.maxDegree_le_of_forall_degree_le 3 fun w ↦ ?_
  have hle : H.degree w ≤ G.degree (f w) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn (fun x ↦ f x)
      (fun x hx ↦ (G.mem_neighborFinset (f w) (f x)).mpr
        (f.map_rel_iff.mpr ((H.mem_neighborFinset w x).mp hx)))
      (fun x _ y _ hxy ↦ f.injective hxy)
  exact hle.trans_eq (hreg (f w))

/-- If `IsG3TildeFinite H`, then there exists `s ≥ 5` such that `H ⊴ hostH1 s`. -/
theorem exists_isIndContained_hostH1_of_isG3TildeFinite {W : Type*} {H : SimpleGraph W}
    (hfin : IsG3TildeFinite H) :
    ∃ s : ℕ, 5 ≤ s ∧ H ⊴ hostH1 s := by
  by_contra! hno
  refine not_isG3TildeFinite_of_forall_exists_natCard_gt (H := H) (fun B ↦ ?_) hfin
  let s : ℕ := max 5 B
  have hs5 : 5 ≤ s := le_max_left 5 B
  have hfree : ¬ (H ⊴ hostH1 s) := hno s hs5
  have hmem : IsInG3Tilde (hostH1 s) H :=
    isInG3Tilde_hostH1_of_not_isIndContained (by omega) hfree
  have hcard : B < Nat.card (HostH1Vert s) := by
    rw [Nat.card_eq_fintype_card, card_hostH1Vert]
    have hsB : B ≤ s := le_max_right 5 B
    omega
  exact ⟨HostH1Vert s, hostH1 s, hmem, hcard⟩

/-- If `IsG3TildeFinite H`, then there exists `s ≥ 3` such that `H ⊴ hostH2 s`. -/
theorem exists_isIndContained_hostH2_of_isG3TildeFinite {W : Type*} {H : SimpleGraph W}
    (hfin : IsG3TildeFinite H) :
    ∃ s : ℕ, 3 ≤ s ∧ H ⊴ hostH2 s := by
  by_contra! hno
  refine not_isG3TildeFinite_of_forall_exists_natCard_gt (H := H) (fun B ↦ ?_) hfin
  let s : ℕ := max 3 B
  have hs3 : 3 ≤ s := le_max_left 3 B
  have hfree : ¬ (H ⊴ hostH2 s) := hno s hs3
  have hmem : IsInG3Tilde (hostH2 s) H :=
    isInG3Tilde_hostH2_of_not_isIndContained (by omega) hfree
  have hcard : B < Nat.card (HostH2Vert s) := by
    rw [Nat.card_eq_fintype_card, card_hostH2Vert]
    have hsB : B ≤ s := le_max_right 3 B
    omega
  exact ⟨HostH2Vert s, hostH2 s, hmem, hcard⟩

/-- If `IsG3TildeFinite H`, then there exists `s ≥ 4` such that `H ⊴ hostH3 s`. -/
theorem exists_isIndContained_hostH3_of_isG3TildeFinite {W : Type*} {H : SimpleGraph W}
    (hfin : IsG3TildeFinite H) :
    ∃ s : ℕ, 4 ≤ s ∧ H ⊴ hostH3 s := by
  by_contra! hno
  refine not_isG3TildeFinite_of_forall_exists_natCard_gt (H := H) (fun B ↦ ?_) hfin
  let s : ℕ := max 4 B
  have hs4 : 4 ≤ s := le_max_left 4 B
  have hfree : ¬ (H ⊴ hostH3 s) := hno s hs4
  have hmem : IsInG3Tilde (hostH3 s) H :=
    isInG3Tilde_hostH3_of_not_isIndContained (by omega) hfree
  have hcard : B < Nat.card (HostH3Vert s) := by
    rw [Nat.card_eq_fintype_card, card_hostH3Vert]
    have hsB : B ≤ s := le_max_right 4 B
    omega
  exact ⟨HostH3Vert s, hostH3 s, hmem, hcard⟩

/-- If `IsG3TildeFinite H`, then there exists `s ≥ 3` such that `H ⊴ hostH4 s`. -/
theorem exists_isIndContained_hostH4_of_isG3TildeFinite {W : Type*} {H : SimpleGraph W}
    (hfin : IsG3TildeFinite H) :
    ∃ s : ℕ, 3 ≤ s ∧ H ⊴ hostH4 s := by
  by_contra! hno
  refine not_isG3TildeFinite_of_forall_exists_natCard_gt (H := H) (fun B ↦ ?_) hfin
  let s : ℕ := max 3 B
  have hs3 : 3 ≤ s := le_max_left 3 B
  have hfree : ¬ (H ⊴ hostH4 s) := hno s hs3
  have hmem : IsInG3Tilde (hostH4 s) H :=
    isInG3Tilde_hostH4_of_not_isIndContained (by omega) hfree
  have hcard : B < Nat.card (HostH4Vert s) := by
    rw [Nat.card_eq_fintype_card, card_hostH4Vert]
    have hsB : B ≤ s := le_max_right 3 B
    omega
  exact ⟨HostH4Vert s, hostH4 s, hmem, hcard⟩

end HostEmbeddings

/-! ### 2. Negative Non-Vacuity Witnesses (`¬ IsG3TildeFinite`) -/

section NegativeNonVacuity

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, P_{10}\})$ is infinite. -/
theorem not_isG3TildeFinite_pathGraph_ten : ¬ IsG3TildeFinite (pathGraph 10) := fun hfin ↦ by
  obtain ⟨s, -, hsub⟩ := exists_isIndContained_hostH1_of_isG3TildeFinite hfin
  exact not_isIndContained_pathGraph_ten_hostH1 s hsub

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, S_8(0,0,0,1)\})$ is infinite. -/
theorem not_isG3TildeFinite_treeS8_0001 : ¬ IsG3TildeFinite treeS8_0001 := fun hfin ↦ by
  obtain ⟨s, -, hsub⟩ := exists_isIndContained_hostH2_of_isG3TildeFinite hfin
  exact (lem_nec_H2_1 s).1 hsub

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, T_8^*\})$ is infinite. -/
theorem not_isG3TildeFinite_treeT8Star0 : ¬ IsG3TildeFinite treeT8Star0 := fun hfin ↦ by
  obtain ⟨s, -, hsub⟩ := exists_isIndContained_hostH2_of_isG3TildeFinite hfin
  exact (lem_nec_H2_1 s).2 hsub

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, S_7(1,0,1)\})$ is infinite. -/
theorem not_isG3TildeFinite_treeS7_101 : ¬ IsG3TildeFinite treeS7_101 := fun hfin ↦ by
  obtain ⟨s, -, hsub⟩ := exists_isIndContained_hostH3_of_isG3TildeFinite hfin
  exact lem_nec_H3_1 s hsub

/-- The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, S_8^{(2)}\})$ is infinite. -/
theorem not_isG3TildeFinite_treeS82 : ¬ IsG3TildeFinite treeS82 := fun hfin ↦ by
  obtain ⟨s, -, hsub⟩ := exists_isIndContained_hostH4_of_isG3TildeFinite hfin
  exact lem_nec_H4_1 s hsub

end NegativeNonVacuity

/-! ### 3. Necessity Theorem (`thm_nec_1`) -/

section NecessityTheorem

/-- Necessity direction of the main classification theorem: if `T` is a finite non-caterpillar
tree with `7 ≤ T.diam` and $\tilde{\mathcal{G}}_3(\{C_3, C_4, T\})$ is finite up to isomorphism,
then `T` is contained as a subgraph in `treeT81`, `treeT82`, or `treeT9`. -/
theorem thm_nec_1 {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hdiam : 7 ≤ T.diam) (hncat : ¬ T.IsCaterpillar)
    (hfin : IsG3TildeFinite T) :
    T ⊑ treeT81 ∨ T ⊑ treeT82 ∨ T ⊑ treeT9 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hΔ : T.maxDegree ≤ 3 := maxDegree_le_three_of_isG3TildeFinite hfin
  obtain ⟨s₁, _, hsub1⟩ := exists_isIndContained_hostH1_of_isG3TildeFinite hfin
  obtain ⟨⟨_, hdiam8⟩, h8, h7⟩ := lem_nec_H1_1 hT hΔ hncat hsub1
  obtain ⟨s₂, _, hsub2⟩ := exists_isIndContained_hostH2_of_isG3TildeFinite hfin
  have hno1 : ¬ (treeS8_0001 ⊴ T) := fun h ↦ (lem_nec_H2_1 s₂).1 (h.trans hsub2)
  have hno2 : ¬ (treeT8Star0 ⊴ T) := fun h ↦ (lem_nec_H2_1 s₂).2 (h.trans hsub2)
  obtain ⟨s₃, _, hsub3⟩ := exists_isIndContained_hostH3_of_isG3TildeFinite hfin
  have hno3 : ¬ (treeS7_101 ⊴ T) := fun h ↦ lem_nec_H3_1 s₃ (h.trans hsub3)
  obtain ⟨s₄, _, hsub4⟩ := exists_isIndContained_hostH4_of_isG3TildeFinite hfin
  have hno4 : ¬ (treeS82 ⊴ T) := fun h ↦ lem_nec_H4_1 s₄ (h.trans hsub4)
  exact isContained_main_trees_of_squeezes hT hncat hdiam hdiam8 h8 h7 hno1 hno2 hno3 hno4

/-- Induced-subgraph containment variant of `thm_nec_1`. -/
theorem thm_nec_1_ind {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hdiam : 7 ≤ T.diam) (hncat : ¬ T.IsCaterpillar)
    (hfin : IsG3TildeFinite T) :
    T ⊴ treeT81 ∨ T ⊴ treeT82 ∨ T ⊴ treeT9 := by
  rcases thm_nec_1 hT hdiam hncat hfin with h | h | h
  · exact Or.inl
      (isIndContained_of_isContained_of_isAcyclic hT.connected isTree_treeT81.isAcyclic h)
  · exact Or.inr (Or.inl
      (isIndContained_of_isContained_of_isAcyclic hT.connected isTree_treeT82.isAcyclic h))
  · exact Or.inr (Or.inr
      (isIndContained_of_isContained_of_isAcyclic hT.connected isTree_treeT9.isAcyclic h))

end NecessityTheorem

end Papers.arxiv_2404_10996
