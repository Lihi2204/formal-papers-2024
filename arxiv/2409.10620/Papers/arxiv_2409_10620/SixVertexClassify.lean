module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.SixVertexGraphs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Six-Vertex Induced Subgraphs and Equations (1)--(2)

This module classifies all 6-vertex induced subgraphs of a graph satisfying Conditions I--II
(`IsUpperTriQuad`) and establishes Equations (1) and (2) of Reimbay Reimbayev, *"The Lower Bound
for Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$"*
(`arXiv:2409.10620v1`).

## Main declarations

- `IsUpperTriQuad.det_add_cover_eq_sum_fig6`: for every 6-vertex graph `H` satisfying
  `IsUpperTriQuad H`, $\det A(H) + \mathrm{cov}(H)$ vanishes unless $H$ is isomorphic to one of
  the 14 Figure 6 graphs (`fig6Graph 0 .. 13`), establishing the cancellation in Tables 1 and 2.
- `charpoly_coeff_eq_sum_det`: Equation (1) for general $i \le |V|$,
  $c_i = (-1)^i \sum_{|S|=i} \det A(G[S])$.
- `charpoly_coeff_six_eq_sum_det`: Equation (1) specialized to $i = 6$,
  $c_6 = (-1)^6 \sum_{|S|=6} \det A(G[S])$.
- `choose_card_edges_three_eq`: decomposition of $\binom{|E(G)|}{3}$ into
  $e_4 + e_5 + \sum_{|S|=6} \mathrm{cov}(G[S])$.
- `IsUpperTriQuad.coeff_charpoly_six_add_choose_edges_three`: Equation (2),
  $c_6 + \binom{|E(G)|}{3} = 4n_1 - 2n_2 + 2n_3 + 2n_4 + 4n_5 + 2n_6 + 2n_7 - 2n_8 + 2n_9 +
  2n_{10} + 2n_{11} - 2n_{12} + 2n_{13} + 4n_{14} + e_4 + e_5$.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Equation (1) (`\label{eq1}`, line 201): `charpoly_coeff_eq_sum_det`,
    `charpoly_coeff_six_eq_sum_det`.
  - Tables 1--2 cancellation (lines 241--286): `IsUpperTriQuad.det_add_cover_eq_sum_fig6`.
  - Equation (2) (`\label{eq2}`, lines 287--291):
    `IsUpperTriQuad.coeff_charpoly_six_add_choose_edges_three`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph Matrix

section MaskClassification

private structure Edges6 where
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b04 : Bool
  b05 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  b23 : Bool
  b24 : Bool
  b25 : Bool
  b34 : Bool
  b35 : Bool
  b45 : Bool
  deriving DecidableEq

private def Edges6.adj (e : Edges6) (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => e.b01 | 0, 2 | 2, 0 => e.b02 | 0, 3 | 3, 0 => e.b03
  | 0, 4 | 4, 0 => e.b04 | 0, 5 | 5, 0 => e.b05 | 1, 2 | 2, 1 => e.b12
  | 1, 3 | 3, 1 => e.b13 | 1, 4 | 4, 1 => e.b14 | 1, 5 | 5, 1 => e.b15
  | 2, 3 | 3, 2 => e.b23 | 2, 4 | 4, 2 => e.b24 | 2, 5 | 5, 2 => e.b25
  | 3, 4 | 4, 3 => e.b34 | 3, 5 | 5, 3 => e.b35 | 4, 5 | 5, 4 => e.b45
  | _, _ => false

private lemma Edges6.adj_symm (e : Edges6) (i j : Fin 6) : e.adj i j = e.adj j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma Edges6.adj_self (e : Edges6) (i : Fin 6) : e.adj i i = false := by
  fin_cases i <;> rfl

private def Edges6.toGraph (e : Edges6) : SimpleGraph (Fin 6) where
  Adj i j := e.adj i j = true
  symm := ⟨fun i j h ↦ (e.adj_symm i j).symm.trans h⟩
  loopless := ⟨fun i h ↦ by rw [e.adj_self] at h; exact Bool.false_ne_true h⟩

@[simp]
private lemma Edges6.toGraph_adj (e : Edges6) (i j : Fin 6) :
    e.toGraph.Adj i j ↔ e.adj i j = true :=
  Iff.rfl

private instance instDecidableRelEdges6Adj (e : Edges6) : DecidableRel e.toGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (e.adj i j = true))

private def Edges6.ofGraph (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : Edges6 :=
  ⟨decide (H.Adj 0 1), decide (H.Adj 0 2), decide (H.Adj 0 3),
   decide (H.Adj 0 4), decide (H.Adj 0 5), decide (H.Adj 1 2),
   decide (H.Adj 1 3), decide (H.Adj 1 4), decide (H.Adj 1 5),
   decide (H.Adj 2 3), decide (H.Adj 2 4), decide (H.Adj 2 5),
   decide (H.Adj 3 4), decide (H.Adj 3 5), decide (H.Adj 4 5)⟩

private lemma Edges6.adj_ofGraph (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (i j : Fin 6) : (Edges6.ofGraph H).adj i j = decide (H.Adj i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (decide_eq_false (H.loopless.irrefl _)).symm
    | exact decide_eq_decide.mpr (H.adj_comm _ _)

private lemma Edges6.toGraph_ofGraph (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] :
    (Edges6.ofGraph H).toGraph = H := by
  ext i j
  change (Edges6.ofGraph H).adj i j = true ↔ H.Adj i j
  rw [Edges6.adj_ofGraph, decide_eq_true_eq]

private def pairOk4 (eab c0 c1 c2 c3 : Bool) : Bool :=
  if eab then
    !(c0 && c1) && !(c0 && c2) && !(c0 && c3) && !(c1 && c2) && !(c1 && c3) && !(c2 && c3)
  else
    !(c0 && c1 && c2) && !(c0 && c1 && c3) && !(c0 && c2 && c3) && !(c1 && c2 && c3)

private def b2i (b : Bool) : Int := if b then 1 else 0
private def b2n (b : Bool) : Nat := if b then 1 else 0

private lemma pairOk4_of_b2n (eab c0 c1 c2 c3 : Bool)
    (h : b2n c0 + b2n c1 + b2n c2 + b2n c3 ≤ if eab then 1 else 2) :
    pairOk4 eab c0 c1 c2 c3 = true := by
  cases eab <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp_all [pairOk4, b2n]

private def isUpperTriQuadE (e : Edges6) : Bool :=
  pairOk4 e.b01 (e.b02 && e.b12) (e.b03 && e.b13) (e.b04 && e.b14) (e.b05 && e.b15) &&
  pairOk4 e.b02 (e.b01 && e.b12) (e.b03 && e.b23) (e.b04 && e.b24) (e.b05 && e.b25) &&
  pairOk4 e.b03 (e.b01 && e.b13) (e.b02 && e.b23) (e.b04 && e.b34) (e.b05 && e.b35) &&
  pairOk4 e.b04 (e.b01 && e.b14) (e.b02 && e.b24) (e.b03 && e.b34) (e.b05 && e.b45) &&
  pairOk4 e.b05 (e.b01 && e.b15) (e.b02 && e.b25) (e.b03 && e.b35) (e.b04 && e.b45) &&
  pairOk4 e.b12 (e.b01 && e.b02) (e.b13 && e.b23) (e.b14 && e.b24) (e.b15 && e.b25) &&
  pairOk4 e.b13 (e.b01 && e.b03) (e.b12 && e.b23) (e.b14 && e.b34) (e.b15 && e.b35) &&
  pairOk4 e.b14 (e.b01 && e.b04) (e.b12 && e.b24) (e.b13 && e.b34) (e.b15 && e.b45) &&
  pairOk4 e.b15 (e.b01 && e.b05) (e.b12 && e.b25) (e.b13 && e.b35) (e.b14 && e.b45) &&
  pairOk4 e.b23 (e.b02 && e.b03) (e.b12 && e.b13) (e.b24 && e.b34) (e.b25 && e.b35) &&
  pairOk4 e.b24 (e.b02 && e.b04) (e.b12 && e.b14) (e.b23 && e.b34) (e.b25 && e.b45) &&
  pairOk4 e.b25 (e.b02 && e.b05) (e.b12 && e.b15) (e.b23 && e.b35) (e.b24 && e.b45) &&
  pairOk4 e.b34 (e.b03 && e.b04) (e.b13 && e.b14) (e.b23 && e.b24) (e.b35 && e.b45) &&
  pairOk4 e.b35 (e.b03 && e.b05) (e.b13 && e.b15) (e.b23 && e.b25) (e.b34 && e.b45) &&
  pairOk4 e.b45 (e.b04 && e.b05) (e.b14 && e.b15) (e.b24 && e.b25) (e.b34 && e.b35)

private lemma card_commonNeighbors_toGraph (e : Edges6) (i j : Fin 6) :
    Fintype.card (e.toGraph.commonNeighbors i j) =
      ∑ l : Fin 6, b2n (e.adj i l && e.adj j l) := by
  rw [Fintype.card_of_subtype
    (Finset.univ.filter fun l : Fin 6 ↦ e.toGraph.Adj i l ∧ e.toGraph.Adj j l)
    (fun l ↦ by simp [SimpleGraph.mem_commonNeighbors])]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h1 : e.adj i l = true <;> by_cases h2 : e.adj j l = true <;>
    simp [Edges6.toGraph_adj, h1, h2, b2n]

private lemma isUpperTriQuad_imp_isUpperTriQuadE {e : Edges6} (h : IsUpperTriQuad e.toGraph) :
    isUpperTriQuadE e = true := by
  rw [isUpperTriQuad_iff] at h
  obtain ⟨hadj, hnonadj⟩ := h
  have hpair : ∀ (i j : Fin 6), i < j →
      (∑ l : Fin 6, b2n (e.adj i l && e.adj j l)) ≤
        if e.adj i j then 1 else 2 := by
    intro i j hij
    rw [← card_commonNeighbors_toGraph]
    cases he : e.adj i j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hnonadj (ne_of_lt hij) (by simp [he])
    · simp only [↓reduceIte]
      exact hadj he
  have h00 : e.adj 0 0 = false := rfl; have h01 : e.adj 0 1 = e.b01 := rfl
  have h02 : e.adj 0 2 = e.b02 := rfl; have h03 : e.adj 0 3 = e.b03 := rfl
  have h04 : e.adj 0 4 = e.b04 := rfl; have h05 : e.adj 0 5 = e.b05 := rfl
  have h10 : e.adj 1 0 = e.b01 := rfl; have h11 : e.adj 1 1 = false := rfl
  have h12 : e.adj 1 2 = e.b12 := rfl; have h13 : e.adj 1 3 = e.b13 := rfl
  have h14 : e.adj 1 4 = e.b14 := rfl; have h15 : e.adj 1 5 = e.b15 := rfl
  have h20 : e.adj 2 0 = e.b02 := rfl; have h21 : e.adj 2 1 = e.b12 := rfl
  have h22 : e.adj 2 2 = false := rfl; have h23 : e.adj 2 3 = e.b23 := rfl
  have h24 : e.adj 2 4 = e.b24 := rfl; have h25 : e.adj 2 5 = e.b25 := rfl
  have h30 : e.adj 3 0 = e.b03 := rfl; have h31 : e.adj 3 1 = e.b13 := rfl
  have h32 : e.adj 3 2 = e.b23 := rfl; have h33 : e.adj 3 3 = false := rfl
  have h34 : e.adj 3 4 = e.b34 := rfl; have h35 : e.adj 3 5 = e.b35 := rfl
  have h40 : e.adj 4 0 = e.b04 := rfl; have h41 : e.adj 4 1 = e.b14 := rfl
  have h42 : e.adj 4 2 = e.b24 := rfl; have h43 : e.adj 4 3 = e.b34 := rfl
  have h44 : e.adj 4 4 = false := rfl; have h45 : e.adj 4 5 = e.b45 := rfl
  have h50 : e.adj 5 0 = e.b05 := rfl; have h51 : e.adj 5 1 = e.b15 := rfl
  have h52 : e.adj 5 2 = e.b25 := rfl; have h53 : e.adj 5 3 = e.b35 := rfl
  have h54 : e.adj 5 4 = e.b45 := rfl; have h55 : e.adj 5 5 = false := rfl
  have hb2n : b2n false = 0 := rfl
  have hp0 :
      pairOk4 e.b01 (e.b02 && e.b12) (e.b03 && e.b13) (e.b04 && e.b14) (e.b05 && e.b15) = true := by
    have h := hpair 0 1 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h00, h01, h02, h03, h04, h05,
      h10, h11, h12, h13, h14, h15, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp1 :
      pairOk4 e.b02 (e.b01 && e.b12) (e.b03 && e.b23) (e.b04 && e.b24) (e.b05 && e.b25) = true := by
    have h := hpair 0 2 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h00, h01, h02, h03, h04, h05,
      h20, h21, h22, h23, h24, h25, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp2 :
      pairOk4 e.b03 (e.b01 && e.b13) (e.b02 && e.b23) (e.b04 && e.b34) (e.b05 && e.b35) = true := by
    have h := hpair 0 3 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h00, h01, h02, h03, h04, h05,
      h30, h31, h32, h33, h34, h35, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp3 :
      pairOk4 e.b04 (e.b01 && e.b14) (e.b02 && e.b24) (e.b03 && e.b34) (e.b05 && e.b45) = true := by
    have h := hpair 0 4 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h00, h01, h02, h03, h04, h05,
      h40, h41, h42, h43, h44, h45, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp4 :
      pairOk4 e.b05 (e.b01 && e.b15) (e.b02 && e.b25) (e.b03 && e.b35) (e.b04 && e.b45) = true := by
    have h := hpair 0 5 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h00, h01, h02, h03, h04, h05,
      h50, h51, h52, h53, h54, h55, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp5 :
      pairOk4 e.b12 (e.b01 && e.b02) (e.b13 && e.b23) (e.b14 && e.b24) (e.b15 && e.b25) = true := by
    have h := hpair 1 2 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h10, h11, h12, h13, h14, h15,
      h20, h21, h22, h23, h24, h25, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp6 :
      pairOk4 e.b13 (e.b01 && e.b03) (e.b12 && e.b23) (e.b14 && e.b34) (e.b15 && e.b35) = true := by
    have h := hpair 1 3 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h10, h11, h12, h13, h14, h15,
      h30, h31, h32, h33, h34, h35, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp7 :
      pairOk4 e.b14 (e.b01 && e.b04) (e.b12 && e.b24) (e.b13 && e.b34) (e.b15 && e.b45) = true := by
    have h := hpair 1 4 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h10, h11, h12, h13, h14, h15,
      h40, h41, h42, h43, h44, h45, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp8 :
      pairOk4 e.b15 (e.b01 && e.b05) (e.b12 && e.b25) (e.b13 && e.b35) (e.b14 && e.b45) = true := by
    have h := hpair 1 5 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h10, h11, h12, h13, h14, h15,
      h50, h51, h52, h53, h54, h55, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp9 :
      pairOk4 e.b23 (e.b02 && e.b03) (e.b12 && e.b13) (e.b24 && e.b34) (e.b25 && e.b35) = true := by
    have h := hpair 2 3 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h20, h21, h22, h23, h24, h25,
      h30, h31, h32, h33, h34, h35, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp10 :
      pairOk4 e.b24 (e.b02 && e.b04) (e.b12 && e.b14) (e.b23 && e.b34) (e.b25 && e.b45) = true := by
    have h := hpair 2 4 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h20, h21, h22, h23, h24, h25,
      h40, h41, h42, h43, h44, h45, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp11 :
      pairOk4 e.b25 (e.b02 && e.b05) (e.b12 && e.b15) (e.b23 && e.b35) (e.b24 && e.b45) = true := by
    have h := hpair 2 5 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h20, h21, h22, h23, h24, h25,
      h50, h51, h52, h53, h54, h55, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp12 :
      pairOk4 e.b34 (e.b03 && e.b04) (e.b13 && e.b14) (e.b23 && e.b24) (e.b35 && e.b45) = true := by
    have h := hpair 3 4 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h30, h31, h32, h33, h34, h35,
      h40, h41, h42, h43, h44, h45, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp13 :
      pairOk4 e.b35 (e.b03 && e.b05) (e.b13 && e.b15) (e.b23 && e.b25) (e.b34 && e.b45) = true := by
    have h := hpair 3 5 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h30, h31, h32, h33, h34, h35,
      h50, h51, h52, h53, h54, h55, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  have hp14 :
      pairOk4 e.b45 (e.b04 && e.b05) (e.b14 && e.b15) (e.b24 && e.b25) (e.b34 && e.b35) = true := by
    have h := hpair 4 5 (by decide)
    rw [Fin.sum_univ_six] at h
    simp only [h40, h41, h42, h43, h44, h45,
      h50, h51, h52, h53, h54, h55, Bool.false_and, Bool.and_false, hb2n] at h
    exact pairOk4_of_b2n _ _ _ _ _ (by dsimp only [b2n] at h ⊢; omega)
  unfold isUpperTriQuadE
  simp only [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
    hp8, hp9, hp10, hp11, hp12, hp13, hp14, Bool.true_and]

private lemma b2i_and (a b : Bool) : b2i (a && b) = b2i a * b2i b := by
  cases a <;> cases b <;> rfl

private lemma cond_eq_b2i_mul (b : Bool) (x : Int) :
    (if b then x else 0) = b2i b * x := by
  cases b <;> simp [b2i]

private def det3B (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) : Int :=
  (if a00 then b2i (a11 && a22) - b2i (a12 && a21) else 0) -
  (if a01 then b2i (a10 && a22) - b2i (a12 && a20) else 0) +
  (if a02 then b2i (a10 && a21) - b2i (a11 && a20) else 0)

private def det3Z (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private def det4Z
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Int) : Int :=
  a00 * det3Z a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3Z a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3Z a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3Z a10 a11 a12 a20 a21 a22 a30 a31 a32

private def det5Z
    (a00 a01 a02 a03 a04
     a10 a11 a12 a13 a14
     a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34
     a40 a41 a42 a43 a44 : Int) : Int :=
  a00 * det4Z a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 -
  a01 * det4Z a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44 +
  a02 * det4Z a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44 -
  a03 * det4Z a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44 +
  a04 * det4Z a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43

private def det6Z (M : Matrix (Fin 6) (Fin 6) Int) : Int :=
  let a00 := M 0 0; let a01 := M 0 1; let a02 := M 0 2
  let a03 := M 0 3; let a04 := M 0 4; let a05 := M 0 5
  let a10 := M 1 0; let a11 := M 1 1; let a12 := M 1 2
  let a13 := M 1 3; let a14 := M 1 4; let a15 := M 1 5
  let a20 := M 2 0; let a21 := M 2 1; let a22 := M 2 2
  let a23 := M 2 3; let a24 := M 2 4; let a25 := M 2 5
  let a30 := M 3 0; let a31 := M 3 1; let a32 := M 3 2
  let a33 := M 3 3; let a34 := M 3 4; let a35 := M 3 5
  let a40 := M 4 0; let a41 := M 4 1; let a42 := M 4 2
  let a43 := M 4 3; let a44 := M 4 4; let a45 := M 4 5
  let a50 := M 5 0; let a51 := M 5 1; let a52 := M 5 2
  let a53 := M 5 3; let a54 := M 5 4; let a55 := M 5 5
  a00 * det5Z a11 a12 a13 a14 a15 a21 a22 a23 a24 a25 a31 a32 a33 a34 a35
          a41 a42 a43 a44 a45 a51 a52 a53 a54 a55 -
  a01 * det5Z a10 a12 a13 a14 a15 a20 a22 a23 a24 a25 a30 a32 a33 a34 a35
          a40 a42 a43 a44 a45 a50 a52 a53 a54 a55 +
  a02 * det5Z a10 a11 a13 a14 a15 a20 a21 a23 a24 a25 a30 a31 a33 a34 a35
          a40 a41 a43 a44 a45 a50 a51 a53 a54 a55 -
  a03 * det5Z a10 a11 a12 a14 a15 a20 a21 a22 a24 a25 a30 a31 a32 a34 a35
          a40 a41 a42 a44 a45 a50 a51 a52 a54 a55 +
  a04 * det5Z a10 a11 a12 a13 a15 a20 a21 a22 a23 a25 a30 a31 a32 a33 a35
          a40 a41 a42 a43 a45 a50 a51 a52 a53 a55 -
  a05 * det5Z a10 a11 a12 a13 a14 a20 a21 a22 a23 a24 a30 a31 a32 a33 a34
          a40 a41 a42 a43 a44 a50 a51 a52 a53 a54

private lemma det3_eq_det3Z (M : Matrix (Fin 3) (Fin 3) Int) :
    M.det = det3Z (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2)
      (M 2 0) (M 2 1) (M 2 2) := by
  rw [Matrix.det_fin_three, det3Z]
  ring

private lemma det4_eq_det4Z (M : Matrix (Fin 4) (Fin 4) Int) :
    M.det = det4Z
      (M 0 0) (M 0 1) (M 0 2) (M 0 3)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [det3_eq_det3Z, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  dsimp only [det4Z]
  norm_num
  ring

private lemma det5_eq_det5Z (M : Matrix (Fin 5) (Fin 5) Int) :
    M.det = det5Z
      (M 0 0) (M 0 1) (M 0 2) (M 0 3) (M 0 4)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 1 4)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3) (M 2 4)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) (M 3 4)
      (M 4 0) (M 4 1) (M 4 2) (M 4 3) (M 4 4) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [det4_eq_det4Z, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  dsimp only [det5Z]
  norm_num
  ring

private lemma det6_eq_det6Z (M : Matrix (Fin 6) (Fin 6) Int) :
    M.det = det6Z M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [det5_eq_det5Z, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  dsimp only [det6Z]
  norm_num
  ring

private lemma det3B_eq (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool) :
    det3B a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      det3Z (b2i a00) (b2i a01) (b2i a02)
        (b2i a10) (b2i a11) (b2i a12) (b2i a20) (b2i a21) (b2i a22) := by
  dsimp only [det3B, det3Z]
  simp only [cond_eq_b2i_mul, b2i_and]

private def det4B
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Bool) : Int :=
  (if a00 then det3B a11 a12 a13 a21 a22 a23 a31 a32 a33 else 0) -
  (if a01 then det3B a10 a12 a13 a20 a22 a23 a30 a32 a33 else 0) +
  (if a02 then det3B a10 a11 a13 a20 a21 a23 a30 a31 a33 else 0) -
  (if a03 then det3B a10 a11 a12 a20 a21 a22 a30 a31 a32 else 0)

private lemma det4B_eq
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Bool) :
    det4B a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 =
      det4Z (b2i a00) (b2i a01) (b2i a02) (b2i a03)
        (b2i a10) (b2i a11) (b2i a12) (b2i a13)
        (b2i a20) (b2i a21) (b2i a22) (b2i a23)
        (b2i a30) (b2i a31) (b2i a32) (b2i a33) := by
  dsimp only [det4B, det4Z]
  simp only [cond_eq_b2i_mul, det3B_eq]

private def det5B
    (a00 a01 a02 a03 a04
     a10 a11 a12 a13 a14
     a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34
     a40 a41 a42 a43 a44 : Bool) : Int :=
  (if a00 then det4B a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 else 0) -
  (if a01 then det4B a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44 else 0) +
  (if a02 then det4B a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44 else 0) -
  (if a03 then det4B a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44 else 0) +
  (if a04 then det4B a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43 else 0)

private lemma det5B_eq
    (a00 a01 a02 a03 a04
     a10 a11 a12 a13 a14
     a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34
     a40 a41 a42 a43 a44 : Bool) :
    det5B a00 a01 a02 a03 a04 a10 a11 a12 a13 a14 a20 a21 a22 a23 a24
        a30 a31 a32 a33 a34 a40 a41 a42 a43 a44 =
      det5Z (b2i a00) (b2i a01) (b2i a02) (b2i a03) (b2i a04)
        (b2i a10) (b2i a11) (b2i a12) (b2i a13) (b2i a14)
        (b2i a20) (b2i a21) (b2i a22) (b2i a23) (b2i a24)
        (b2i a30) (b2i a31) (b2i a32) (b2i a33) (b2i a34)
        (b2i a40) (b2i a41) (b2i a42) (b2i a43) (b2i a44) := by
  dsimp only [det5B, det5Z]
  simp only [cond_eq_b2i_mul, det4B_eq]

private def det6B (e : Edges6) : Int :=
  0 - (if e.b01 then det5B
      e.b01 e.b12 e.b13 e.b14 e.b15
      e.b02 false e.b23 e.b24 e.b25
      e.b03 e.b23 false e.b34 e.b35
      e.b04 e.b24 e.b34 false e.b45
      e.b05 e.b25 e.b35 e.b45 false else 0)
   + (if e.b02 then det5B
      e.b01 false e.b13 e.b14 e.b15
      e.b02 e.b12 e.b23 e.b24 e.b25
      e.b03 e.b13 false e.b34 e.b35
      e.b04 e.b14 e.b34 false e.b45
      e.b05 e.b15 e.b35 e.b45 false else 0)
   - (if e.b03 then det5B
      e.b01 false e.b12 e.b14 e.b15
      e.b02 e.b12 false e.b24 e.b25
      e.b03 e.b13 e.b23 e.b34 e.b35
      e.b04 e.b14 e.b24 false e.b45
      e.b05 e.b15 e.b25 e.b45 false else 0)
   + (if e.b04 then det5B
      e.b01 false e.b12 e.b13 e.b15
      e.b02 e.b12 false e.b23 e.b25
      e.b03 e.b13 e.b23 false e.b35
      e.b04 e.b14 e.b24 e.b34 e.b45
      e.b05 e.b15 e.b25 e.b35 false else 0)
   - (if e.b05 then det5B
      e.b01 false e.b12 e.b13 e.b14
      e.b02 e.b12 false e.b23 e.b24
      e.b03 e.b13 e.b23 false e.b34
      e.b04 e.b14 e.b24 e.b34 false
      e.b05 e.b15 e.b25 e.b35 e.b45 else 0)

private lemma det6B_eq (e : Edges6) :
    det6B e = det6Z (Matrix.of fun i j ↦ b2i (e.adj i j)) := by
  dsimp only [det6B, det6Z]
  have h00 : e.adj 0 0 = false := rfl; have h01 : e.adj 0 1 = e.b01 := rfl
  have h02 : e.adj 0 2 = e.b02 := rfl; have h03 : e.adj 0 3 = e.b03 := rfl
  have h04 : e.adj 0 4 = e.b04 := rfl; have h05 : e.adj 0 5 = e.b05 := rfl
  have h10 : e.adj 1 0 = e.b01 := rfl; have h11 : e.adj 1 1 = false := rfl
  have h12 : e.adj 1 2 = e.b12 := rfl; have h13 : e.adj 1 3 = e.b13 := rfl
  have h14 : e.adj 1 4 = e.b14 := rfl; have h15 : e.adj 1 5 = e.b15 := rfl
  have h20 : e.adj 2 0 = e.b02 := rfl; have h21 : e.adj 2 1 = e.b12 := rfl
  have h22 : e.adj 2 2 = false := rfl; have h23 : e.adj 2 3 = e.b23 := rfl
  have h24 : e.adj 2 4 = e.b24 := rfl; have h25 : e.adj 2 5 = e.b25 := rfl
  have h30 : e.adj 3 0 = e.b03 := rfl; have h31 : e.adj 3 1 = e.b13 := rfl
  have h32 : e.adj 3 2 = e.b23 := rfl; have h33 : e.adj 3 3 = false := rfl
  have h34 : e.adj 3 4 = e.b34 := rfl; have h35 : e.adj 3 5 = e.b35 := rfl
  have h40 : e.adj 4 0 = e.b04 := rfl; have h41 : e.adj 4 1 = e.b14 := rfl
  have h42 : e.adj 4 2 = e.b24 := rfl; have h43 : e.adj 4 3 = e.b34 := rfl
  have h44 : e.adj 4 4 = false := rfl; have h45 : e.adj 4 5 = e.b45 := rfl
  have h50 : e.adj 5 0 = e.b05 := rfl; have h51 : e.adj 5 1 = e.b15 := rfl
  have h52 : e.adj 5 2 = e.b25 := rfl; have h53 : e.adj 5 3 = e.b35 := rfl
  have h54 : e.adj 5 4 = e.b45 := rfl; have h55 : e.adj 5 5 = false := rfl
  simp only [Matrix.of_apply, h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15,
    h20, h21, h22, h23, h24, h25, h30, h31, h32, h33, h34, h35,
    h40, h41, h42, h43, h44, h45, h50, h51, h52, h53, h54, h55,
    cond_eq_b2i_mul, det5B_eq, show b2i false = 0 from rfl, zero_mul, zero_sub]

private lemma det6_eq_det6B (e : Edges6) :
    (Matrix.of fun i j ↦ b2i (e.adj i j)).det = det6B e :=
  (det6_eq_det6Z _).trans (det6B_eq e).symm

private def matchings15 : List ((Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
  [((0,1),(2,3),(4,5)), ((0,1),(2,4),(3,5)), ((0,1),(2,5),(3,4)),
   ((0,2),(1,3),(4,5)), ((0,2),(1,4),(3,5)), ((0,2),(1,5),(3,4)),
   ((0,3),(1,2),(4,5)), ((0,3),(1,4),(2,5)), ((0,3),(1,5),(2,4)),
   ((0,4),(1,2),(3,5)), ((0,4),(1,3),(2,5)), ((0,4),(1,5),(2,3)),
   ((0,5),(1,2),(3,4)), ((0,5),(1,3),(2,4)), ((0,5),(1,4),(2,3))]

private def covInt (e : Edges6) : Int :=
  b2i (e.b01 && e.b23 && e.b45) +
  b2i (e.b01 && e.b24 && e.b35) +
  b2i (e.b01 && e.b25 && e.b34) +
  b2i (e.b02 && e.b13 && e.b45) +
  b2i (e.b02 && e.b14 && e.b35) +
  b2i (e.b02 && e.b15 && e.b34) +
  b2i (e.b03 && e.b12 && e.b45) +
  b2i (e.b03 && e.b14 && e.b25) +
  b2i (e.b03 && e.b15 && e.b24) +
  b2i (e.b04 && e.b12 && e.b35) +
  b2i (e.b04 && e.b13 && e.b25) +
  b2i (e.b04 && e.b15 && e.b23) +
  b2i (e.b05 && e.b12 && e.b34) +
  b2i (e.b05 && e.b13 && e.b24) +
  b2i (e.b05 && e.b14 && e.b23)

private def matchingToEdgeSet
    (t : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) : Finset (Sym2 (Fin 6)) :=
  {s(t.1.1, t.1.2), s(t.2.1.1, t.2.1.2), s(t.2.2.1, t.2.2.2)}

private def allMatchings6 : Finset (Finset (Sym2 (Fin 6))) :=
  (matchings15.map matchingToEdgeSet).toFinset

private lemma k6_covers_eq_allMatchings6 :
    (((⊤ : SimpleGraph (Fin 6)).edgeFinset.powersetCard 3).filter fun T ↦
      T.biUnion Sym2.toFinset = Finset.univ) = allMatchings6 := by
  decide

private lemma sixVertexCoverCount_toGraph (e : Edges6) :
    (sixVertexCoverCount e.toGraph : Int) = covInt e := by
  have hfilter : (e.toGraph.edgeFinset.powersetCard 3).filter
      (fun T ↦ T.biUnion Sym2.toFinset = Finset.univ) =
      allMatchings6.filter fun T ↦ decide (T ⊆ e.toGraph.edgeFinset) = true := by
    rw [← k6_covers_eq_allMatchings6]
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hsub, hc3⟩, huniv⟩
      refine ⟨⟨⟨fun edge hedge ↦ ?_, hc3⟩, huniv⟩, hsub⟩
      have heE := hsub hedge
      induction edge using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at heE ⊢
      exact heE.ne
    · rintro ⟨⟨⟨_, hc3⟩, huniv⟩, hsub⟩
      exact ⟨⟨hsub, hc3⟩, huniv⟩
  rw [sixVertexCoverCount_def, hfilter]
  have hnodup : (matchings15.map matchingToEdgeSet).Nodup := by decide
  rw [allMatchings6, ← List.toFinset_filter, List.toFinset_card_of_nodup (hnodup.filter _),
    ← List.countP_eq_length_filter, List.countP_map]
  have hcp :
      List.countP ((fun T ↦ decide (T ⊆ e.toGraph.edgeFinset)) ∘ matchingToEdgeSet) matchings15 =
      List.countP (fun t ↦ e.adj t.1.1 t.1.2 && e.adj t.2.1.1 t.2.1.2 && e.adj t.2.2.1 t.2.2.2)
        matchings15 := by
    refine List.countP_congr fun t ht ↦ ?_
    fin_cases ht <;> simp [matchingToEdgeSet, Finset.insert_subset_iff, Bool.and_assoc]
  rw [hcp]
  change (List.countP (fun t ↦
      e.adj t.1.1 t.1.2 && e.adj t.2.1.1 t.2.1.2 && e.adj t.2.2.1 t.2.2.2)
      matchings15 : Int) = covInt e
  simp only [matchings15, List.countP_cons, List.countP_nil]
  have h01 : e.adj 0 1 = e.b01 := rfl; have h02 : e.adj 0 2 = e.b02 := rfl
  have h03 : e.adj 0 3 = e.b03 := rfl; have h04 : e.adj 0 4 = e.b04 := rfl
  have h05 : e.adj 0 5 = e.b05 := rfl; have h12 : e.adj 1 2 = e.b12 := rfl
  have h13 : e.adj 1 3 = e.b13 := rfl; have h14 : e.adj 1 4 = e.b14 := rfl
  have h15 : e.adj 1 5 = e.b15 := rfl; have h23 : e.adj 2 3 = e.b23 := rfl
  have h24 : e.adj 2 4 = e.b24 := rfl; have h25 : e.adj 2 5 = e.b25 := rfl
  have h34 : e.adj 3 4 = e.b34 := rfl; have h35 : e.adj 3 5 = e.b35 := rfl
  have h45 : e.adj 4 5 = e.b45 := rfl
  simp only [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
    covInt, b2i]
  push_cast
  ring

private lemma toGraph_det_eq (e : Edges6) :
    (e.toGraph.adjMatrix ℝ).det = (det6B e : ℝ) := by
  have hmap : e.toGraph.adjMatrix ℝ =
      (Int.castRingHom ℝ).mapMatrix (e.toGraph.adjMatrix ℤ) := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  have hmat : e.toGraph.adjMatrix ℤ = Matrix.of fun i j : Fin 6 ↦ b2i (e.adj i j) := by
    ext i j; rw [SimpleGraph.adjMatrix_apply]; rfl
  have hint : (e.toGraph.adjMatrix ℤ).det = det6B e := by
    rw [hmat, det6_eq_det6B]
  rw [hmap, ← RingHom.map_det, Int.coe_castRingHom, hint]

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def Edges6.deg (e : Edges6) (i : Fin 6) : Nat :=
  b2n (e.adj i 0) + b2n (e.adj i 1) + b2n (e.adj i 2) +
  b2n (e.adj i 3) + b2n (e.adj i 4) + b2n (e.adj i 5)

private def degHist (d0 d1 d2 d3 d4 d5 : Nat) (k : Nat) : Nat :=
  b2n (d0 == k) + b2n (d1 == k) + b2n (d2 == k) +
  b2n (d3 == k) + b2n (d4 == k) + b2n (d5 == k)

private structure TargetSpec where
  idx : Fin 14
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  e0 : Edges6
  deriving DecidableEq

private def targets14 : List TargetSpec :=
[
  ⟨0, 0, 0, 6, 0, 3, 3, 3, 3, 3, 3,
   ⟨true, true, true, false, false, true, false, true,
    false, false, false, true, true, true, true⟩⟩,
  ⟨1, 0, 3, 2, 1, 3, 4, 3, 2, 2, 2,
   ⟨true, false, true, true, false, true, false, true,
    true, true, false, true, false, false, false⟩⟩,
  ⟨2, 0, 2, 4, 0, 3, 3, 3, 3, 2, 2,
   ⟨true, false, true, true, false, true, false, true,
    false, true, false, true, false, true, false⟩⟩,
  ⟨3, 0, 2, 4, 0, 3, 3, 3, 2, 3, 2,
   ⟨true, true, false, true, false, true, false, false,
    true, true, false, false, true, false, true⟩⟩,
  ⟨4, 0, 4, 2, 0, 2, 2, 3, 3, 2, 2,
   ⟨true, true, false, false, false, true, false, false,
    false, true, false, false, true, true, true⟩⟩,
  ⟨5, 1, 2, 3, 0, 2, 2, 3, 3, 3, 1,
   ⟨true, false, true, false, false, true, false, false,
    false, true, true, false, true, false, true⟩⟩,
  ⟨6, 0, 5, 0, 1, 2, 2, 4, 2, 2, 2,
   ⟨true, false, true, false, false, true, false, false,
    false, true, true, true, false, false, true⟩⟩,
  ⟨7, 0, 4, 2, 0, 3, 3, 2, 2, 2, 2,
   ⟨true, false, false, true, true, true, false, false,
    true, true, false, false, true, false, false⟩⟩,
  ⟨8, 0, 4, 2, 0, 2, 2, 3, 3, 2, 2,
   ⟨true, false, true, false, false, true, false, false,
    false, true, true, false, false, true, true⟩⟩,
  ⟨9, 0, 4, 2, 0, 3, 2, 3, 2, 2, 2,
   ⟨true, false, true, true, false, true, false, false,
    false, true, false, true, false, false, true⟩⟩,
  ⟨10, 1, 4, 1, 0, 2, 2, 3, 2, 2, 1,
   ⟨true, false, true, false, false, true, false, false,
    false, true, true, false, false, false, true⟩⟩,
  ⟨11, 0, 6, 0, 0, 2, 2, 2, 2, 2, 2,
   ⟨true, false, false, false, true, true, false, false,
    false, true, false, false, true, false, true⟩⟩,
  ⟨12, 2, 4, 0, 0, 1, 1, 2, 2, 2, 2,
   ⟨true, false, false, false, false, false, false, false,
    false, true, false, true, true, false, true⟩⟩,
  ⟨13, 0, 6, 0, 0, 2, 2, 2, 2, 2, 2,
   ⟨true, true, false, false, false, true, false, false,
    false, false, false, false, true, true, true⟩⟩
]

private lemma targets14_e0_eq :
    targets14.map (fun s ↦ (s.idx, s.e0)) =
      (List.finRange 14).map (fun idx ↦ (idx, Edges6.ofGraph (fig6Graph idx))) := by
  decide

private def hasIsoSpec (s : TargetSpec) (e : Edges6) (d0 d1 d2 d3 d4 d5 : Nat) : Bool :=
  s.h1 == degHist d0 d1 d2 d3 d4 d5 1 &&
  s.h2 == degHist d0 d1 d2 d3 d4 d5 2 &&
  s.h3 == degHist d0 d1 d2 d3 d4 d5 3 &&
  s.h4 == degHist d0 d1 d2 d3 d4 d5 4 &&
  let e0 := s.e0
  let dv : Fin 6 → Nat := fun i ↦ match i.val with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | _ => d5
  fin6List.any fun p0 ↦
    dv p0 == s.t0 &&
    fin6List.any fun p1 ↦
      p1 != p0 && dv p1 == s.t1 && e0.adj 0 1 == e.adj p0 p1 &&
      fin6List.any fun p2 ↦
        p2 != p0 && p2 != p1 && dv p2 == s.t2 &&
        e0.adj 0 2 == e.adj p0 p2 && e0.adj 1 2 == e.adj p1 p2 &&
        fin6List.any fun p3 ↦
          p3 != p0 && p3 != p1 && p3 != p2 && dv p3 == s.t3 &&
          e0.adj 0 3 == e.adj p0 p3 && e0.adj 1 3 == e.adj p1 p3 &&
          e0.adj 2 3 == e.adj p2 p3 &&
          fin6List.any fun p4 ↦
            p4 != p0 && p4 != p1 && p4 != p2 && p4 != p3 && dv p4 == s.t4 &&
            e0.adj 0 4 == e.adj p0 p4 && e0.adj 1 4 == e.adj p1 p4 &&
            e0.adj 2 4 == e.adj p2 p4 && e0.adj 3 4 == e.adj p3 p4 &&
            fin6List.any fun p5 ↦
              p5 != p0 && p5 != p1 && p5 != p2 && p5 != p3 && p5 != p4 &&
              e0.adj 0 5 == e.adj p0 p5 && e0.adj 1 5 == e.adj p1 p5 &&
              e0.adj 2 5 == e.adj p2 p5 && e0.adj 3 5 == e.adj p3 p5 &&
              e0.adj 4 5 == e.adj p4 p5

private def isoFoundE (e : Edges6) : Bool :=
  let d0 := e.deg 0; let d1 := e.deg 1; let d2 := e.deg 2
  let d3 := e.deg 3; let d4 := e.deg 4; let d5 := e.deg 5
  targets14.any fun s ↦ hasIsoSpec s e d0 d1 d2 d3 d4 d5

private def validEdges (e : Edges6) : Bool :=
  if !isUpperTriQuadE e then true
  else if det6B e + covInt e == 0 then true
  else isoFoundE e

private def forAllB (f : Bool → Bool) : Bool := f false && f true

private lemma forAllB_true {f : Bool → Bool} (h : forAllB f = true) (b : Bool) : f b = true := by
  rw [forAllB, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def checkSubcube (b01 b02 b03 b04 b05 : Bool) : Bool :=
  forAllB fun b12 ↦ forAllB fun b13 ↦ forAllB fun b14 ↦ forAllB fun b15 ↦
    if !pairOk4 b01 (b02 && b12) (b03 && b13) (b04 && b14) (b05 && b15) then true else
    forAllB fun b23 ↦ forAllB fun b24 ↦ forAllB fun b25 ↦
      if !pairOk4 b02 (b01 && b12) (b03 && b23) (b04 && b24) (b05 && b25) then true else
      if !pairOk4 b12 (b01 && b02) (b13 && b23) (b14 && b24) (b15 && b25) then true else
      forAllB fun b34 ↦ forAllB fun b35 ↦
        if !pairOk4 b03 (b01 && b13) (b02 && b23) (b04 && b34) (b05 && b35) then true else
        if !pairOk4 b13 (b01 && b03) (b12 && b23) (b14 && b34) (b15 && b35) then true else
        if !pairOk4 b23 (b02 && b03) (b12 && b13) (b24 && b34) (b25 && b35) then true else
        forAllB fun b45 ↦
          validEdges ⟨b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25, b34, b35, b45⟩

private lemma checkSubcube_imp_validEdges {b01 b02 b03 b04 b05 : Bool}
    (hsub : checkSubcube b01 b02 b03 b04 b05 = true)
    (b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) :
    validEdges ⟨b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25, b34, b35, b45⟩ =
      true := by
  have h1 := forAllB_true (forAllB_true (forAllB_true (forAllB_true hsub b12) b13) b14) b15
  by_cases hp01 : pairOk4 b01 (b02 && b12) (b03 && b13) (b04 && b14) (b05 && b15) = true
  · rw [hp01] at h1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := forAllB_true (forAllB_true (forAllB_true h1 b23) b24) b25
    by_cases hp02 : pairOk4 b02 (b01 && b12) (b03 && b23) (b04 && b24) (b05 && b25) = true
    · rw [hp02] at h2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hp12 : pairOk4 b12 (b01 && b02) (b13 && b23) (b14 && b24) (b15 && b25) = true
      · rw [hp12] at h2
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
        have h3 := forAllB_true (forAllB_true h2 b34) b35
        by_cases hp03 : pairOk4 b03 (b01 && b13) (b02 && b23) (b04 && b34) (b05 && b35) = true
        · rw [hp03] at h3
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
          by_cases hp13 : pairOk4 b13 (b01 && b03) (b12 && b23) (b14 && b34) (b15 && b35) = true
          · rw [hp13] at h3
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
            by_cases hp23 :
                pairOk4 b23 (b02 && b03) (b12 && b13) (b24 && b34) (b25 && b35) = true
            · rw [hp23] at h3
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
              exact forAllB_true h3 b45
            · simp [validEdges, isUpperTriQuadE, Bool.eq_false_iff.mpr hp23]
          · simp [validEdges, isUpperTriQuadE, Bool.eq_false_iff.mpr hp13]
        · simp [validEdges, isUpperTriQuadE, Bool.eq_false_iff.mpr hp03]
      · simp [validEdges, isUpperTriQuadE, Bool.eq_false_iff.mpr hp12]
    · simp [validEdges, isUpperTriQuadE, Bool.eq_false_iff.mpr hp02]
  · simp [validEdges, isUpperTriQuadE, Bool.eq_false_iff.mpr hp01]

private lemma validChunk_d1 : checkSubcube true false false false false = true := by decide
private lemma validChunk_d2 : checkSubcube true true false false false = true := by decide
private lemma validChunk_d3 : checkSubcube true true true false false = true := by decide
private lemma validChunk_d4 : checkSubcube true true true true false = true := by decide
private lemma validChunk_d5 : checkSubcube true true true true true = true := by decide

private def swapStep (f : Fin 6 → Bool) (i j : Fin 6) (p : Equiv.Perm (Fin 6)) :
    Equiv.Perm (Fin 6) :=
  if !f (p i) && f (p j) then (Equiv.swap i j).trans p else p

private def sortRow0Perm (b1 b2 b3 b4 b5 : Bool) : Equiv.Perm (Fin 6) :=
  let f : Fin 6 → Bool := fun k ↦ match k.val with
    | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false
  let pass (p : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 6) :=
    swapStep f 4 5 (swapStep f 3 4 (swapStep f 2 3 (swapStep f 1 2 p)))
  pass (pass (pass (pass (Equiv.refl (Fin 6)))))

private lemma sortRow0Perm_zero (b1 b2 b3 b4 b5 : Bool) :
    sortRow0Perm b1 b2 b3 b4 b5 0 = 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma sortRow0Perm_sorted (b1 b2 b3 b4 b5 : Bool) :
    let p := sortRow0Perm b1 b2 b3 b4 b5
    let f : Fin 6 → Bool := fun k ↦ match k.val with
      | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false
    (f (p 2) = true → f (p 1) = true) ∧
    (f (p 3) = true → f (p 2) = true) ∧
    (f (p 4) = true → f (p 3) = true) ∧
    (f (p 5) = true → f (p 4) = true) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma exists_sortRow0Perm (b1 b2 b3 b4 b5 : Bool) :
    ∃ p : Equiv.Perm (Fin 6), p 0 = 0 ∧
      let f : Fin 6 → Bool := fun k ↦ match k.val with
        | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false
      (f (p 2) = true → f (p 1) = true) ∧
      (f (p 3) = true → f (p 2) = true) ∧
      (f (p 4) = true → f (p 3) = true) ∧
      (f (p 5) = true → f (p 4) = true) :=
  ⟨sortRow0Perm b1 b2 b3 b4 b5, sortRow0Perm_zero b1 b2 b3 b4 b5,
    sortRow0Perm_sorted b1 b2 b3 b4 b5⟩

private lemma validEdges_sorted (e : Edges6)
    (h12 : e.b02 = true → e.b01 = true) (h23 : e.b03 = true → e.b02 = true)
    (h34 : e.b04 = true → e.b03 = true) (h45 : e.b05 = true → e.b04 = true) :
    validEdges e = true := by
  rcases e with ⟨b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25, b34, b35, b45⟩
  cases b01 <;> cases b02 <;> cases b03 <;> cases b04 <;> cases b05
  · simp [validEdges, det6B, covInt, b2i]
  all_goals try (exfalso; simp_all; done)
  · exact checkSubcube_imp_validEdges validChunk_d1 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
  · exact checkSubcube_imp_validEdges validChunk_d2 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
  · exact checkSubcube_imp_validEdges validChunk_d3 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
  · exact checkSubcube_imp_validEdges validChunk_d4 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
  · exact checkSubcube_imp_validEdges validChunk_d5 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45

private lemma isoFoundE_imp_exists_iso {e : Edges6} (h : isoFoundE e = true) :
    ∃ idx : Fin 14, Nonempty (fig6Graph idx ≃g e.toGraph) := by
  unfold isoFoundE at h
  rw [List.any_eq_true] at h
  obtain ⟨s, hs_mem, hiso⟩ := h
  have hmap_mem : (s.idx, s.e0) ∈
      (List.finRange 14).map (fun idx ↦ (idx, Edges6.ofGraph (fig6Graph idx))) := by
    rw [← targets14_e0_eq]
    exact List.mem_map_of_mem hs_mem
  rw [List.mem_map] at hmap_mem
  obtain ⟨idx, _, hpair⟩ := hmap_mem
  obtain ⟨hidx, he0⟩ := Prod.mk.inj hpair
  unfold hasIsoSpec at hiso
  simp only [Bool.and_eq_true] at hiso
  obtain ⟨_, hp0_any⟩ := hiso
  rw [List.any_eq_true] at hp0_any; obtain ⟨p0, _, h0⟩ := hp0_any
  rw [Bool.and_eq_true] at h0; obtain ⟨_, h0'⟩ := h0
  rw [List.any_eq_true] at h0'; obtain ⟨p1, _, h1⟩ := h0'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
  obtain ⟨⟨⟨hp10, _⟩, ha01⟩, h1'⟩ := h1
  rw [List.any_eq_true] at h1'; obtain ⟨p2, _, h2⟩ := h1'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨⟨hp20, hp21⟩, _⟩, ha02⟩, ha12⟩, h2'⟩ := h2
  rw [List.any_eq_true] at h2'; obtain ⟨p3, _, h3⟩ := h2'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h3
  obtain ⟨⟨⟨⟨⟨⟨⟨hp30, hp31⟩, hp32⟩, _⟩, ha03⟩, ha13⟩, ha23⟩, h3'⟩ := h3
  rw [List.any_eq_true] at h3'; obtain ⟨p4, _, h4⟩ := h3'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp40, hp41⟩, hp42⟩, hp43⟩, _⟩, ha04⟩, ha14⟩, ha24⟩, ha34⟩, h4'⟩ := h4
  rw [List.any_eq_true] at h4'; obtain ⟨p5, _, h5⟩ := h4'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp50, hp51⟩, hp52⟩, hp53⟩, hp54⟩, ha05⟩, ha15⟩, ha25⟩, ha35⟩, ha45⟩ := h5
  rw [← he0] at ha01 ha02 ha03 ha04 ha05 ha12 ha13 ha14 ha15 ha23 ha24 ha25 ha34 ha35 ha45
  let f : Fin 6 → Fin 6 := fun i ↦ match i.val with
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => p5
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact absurd hij hp10.symm | exact absurd hij hp20.symm |
        exact absurd hij hp21.symm | exact absurd hij hp30.symm | exact absurd hij hp31.symm |
        exact absurd hij hp32.symm | exact absurd hij hp40.symm | exact absurd hij hp41.symm |
        exact absurd hij hp42.symm | exact absurd hij hp43.symm | exact absurd hij hp50.symm |
        exact absurd hij hp51.symm | exact absurd hij hp52.symm | exact absurd hij hp53.symm |
        exact absurd hij hp54.symm | exact absurd hij hp10 | exact absurd hij hp20 |
        exact absurd hij hp21 | exact absurd hij hp30 | exact absurd hij hp31 |
        exact absurd hij hp32 | exact absurd hij hp40 | exact absurd hij hp41 |
        exact absurd hij hp42 | exact absurd hij hp43 | exact absurd hij hp50 |
        exact absurd hij hp51 | exact absurd hij hp52 | exact absurd hij hp53 |
        exact absurd hij hp54
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have hm0 : (Edges6.ofGraph (fig6Graph idx)).toGraph = fig6Graph idx :=
    Edges6.toGraph_ofGraph (fig6Graph idx)
  refine ⟨idx, ⟨{ toEquiv := eqv, map_rel_iff' := fun {i j} ↦ ?_ }⟩⟩
  change e.adj (f i) (f j) = true ↔ (fig6Graph idx).Adj i j
  rw [← hm0]
  change e.adj (f i) (f j) = true ↔ (Edges6.ofGraph (fig6Graph idx)).adj i j = true
  fin_cases i <;> fin_cases j <;> dsimp [f] <;>
    first
    | (rw [Edges6.adj_self, Edges6.adj_self])
    | (rw [ha01]; rfl) | (rw [ha02]; rfl) | (rw [ha03]; rfl) | (rw [ha04]; rfl) | (rw [ha05]; rfl)
    | (rw [ha12]; rfl) | (rw [ha13]; rfl) | (rw [ha14]; rfl) | (rw [ha15]; rfl)
    | (rw [ha23]; rfl) | (rw [ha24]; rfl) | (rw [ha25]; rfl)
    | (rw [ha34]; rfl) | (rw [ha35]; rfl) | (rw [ha45]; rfl)
    | (rw [Edges6.adj_symm e, Edges6.adj_symm (Edges6.ofGraph (fig6Graph idx))]
       first
       | (rw [ha01]; rfl) | (rw [ha02]; rfl) | (rw [ha03]; rfl)
       | (rw [ha04]; rfl) | (rw [ha05]; rfl)
       | (rw [ha12]; rfl) | (rw [ha13]; rfl) | (rw [ha14]; rfl) | (rw [ha15]; rfl)
       | (rw [ha23]; rfl) | (rw [ha24]; rfl) | (rw [ha25]; rfl)
       | (rw [ha34]; rfl) | (rw [ha35]; rfl) | (rw [ha45]; rfl))

/-- For any 6-vertex graph `H` satisfying `IsUpperTriQuad H`, the sum of the adjacency determinant
and the 3-edge cover count vanishes unless `H` is isomorphic to one of the 14 canonical
six-vertex graphs `fig6Graph`. -/
theorem IsUpperTriQuad.det_add_cover_eq_sum_fig6
    (H : SimpleGraph (Fin 6)) [inst : DecidableRel H.Adj]
    [DecidablePred fun idx : Fin 14 ↦ Nonempty (fig6Graph idx ≃g H)] (hH : IsUpperTriQuad H) :
    (H.adjMatrix ℝ).det + (sixVertexCoverCount H : ℝ) =
      ∑ idx : Fin 14, if Nonempty (fig6Graph idx ≃g H)
        then ((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)
        else 0 := by
  classical
  have hsum_single : ∀ idx₀ : Fin 14, Nonempty (fig6Graph idx₀ ≃g H) →
      (∑ idx : Fin 14, if Nonempty (fig6Graph idx ≃g H)
        then ((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)
        else 0) =
      ((fig6Graph idx₀).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx₀) : ℝ) := by
    intro idx₀ h0
    rw [Finset.sum_eq_single idx₀]
    · simp [h0]
    · intro idx₁ _ hne
      refine ite_eq_right_iff.mpr fun h1 ↦ False.elim ?_
      obtain ⟨φ₀⟩ := h0
      obtain ⟨φ₁⟩ := h1
      exact (fig6Graph_not_iso hne).false (φ₁.trans φ₀.symm)
    · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
  by_cases hex : ∃ idx : Fin 14, Nonempty (fig6Graph idx ≃g H)
  · obtain ⟨idx₀, ⟨φ⟩⟩ := hex
    rw [hsum_single idx₀ ⟨φ⟩]
    have hdet : (H.adjMatrix ℝ).det = ((fig6Graph idx₀).adjMatrix ℝ).det := by
      have hperm : (fig6Graph idx₀).adjMatrix ℝ =
          (H.adjMatrix ℝ).submatrix φ.toEquiv φ.toEquiv := by
        ext u v; simp [SimpleGraph.adjMatrix_apply, φ.map_rel_iff]
      rw [hperm, Matrix.det_submatrix_equiv_self]
    have hcov : sixVertexCoverCount H = sixVertexCoverCount (fig6Graph idx₀) :=
      (Iso.sixVertexCoverCount_eq φ).symm
    rw [hdet, hcov]
  · push Not at hex
    have hsum0 : (∑ idx : Fin 14, if Nonempty (fig6Graph idx ≃g H)
        then ((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun idx _ ↦ ite_eq_right_iff.mpr fun ⟨φ⟩ ↦ ?_
      exact False.elim ((hex idx).false φ)
    rw [hsum0]
    obtain ⟨p, hp0, h12', h23', h34', h45'⟩ :=
      exists_sortRow0Perm (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3))
        (decide (H.Adj 0 4)) (decide (H.Adj 0 5))
    let H' : SimpleGraph (Fin 6) := H.comap p
    let inst' : DecidableRel H'.Adj := fun u v ↦ inst (p u) (p v)
    have hrow : ∀ k : Fin 6, @decide (H'.Adj 0 k) (inst' 0 k) =
        (match (p k).val with
          | 1 => decide (H.Adj 0 1) | 2 => decide (H.Adj 0 2) | 3 => decide (H.Adj 0 3)
          | 4 => decide (H.Adj 0 4) | 5 => decide (H.Adj 0 5) | _ => false) := by
      intro k
      change decide (H.Adj (p 0) (p k)) = _
      rw [hp0]
      generalize p k = q
      fin_cases q <;> simp
    set e : Edges6 := @Edges6.ofGraph H' inst'
    have h12 : e.b02 = true → e.b01 = true := by simpa [e, Edges6.ofGraph, hrow] using h12'
    have h23 : e.b03 = true → e.b02 = true := by simpa [e, Edges6.ofGraph, hrow] using h23'
    have h34 : e.b04 = true → e.b03 = true := by simpa [e, Edges6.ofGraph, hrow] using h34'
    have h45 : e.b05 = true → e.b04 = true := by simpa [e, Edges6.ofGraph, hrow] using h45'
    have hGe : e.toGraph = H' := @Edges6.toGraph_ofGraph H' inst'
    let ψ : e.toGraph ≃g H :=
      ⟨p, fun {u v} ↦ by change H.Adj (p u) (p v) ↔ e.toGraph.Adj u v; rw [hGe]; rfl⟩
    have hdet' : (H.adjMatrix ℝ).det = (e.toGraph.adjMatrix ℝ).det := by
      have hperm : e.toGraph.adjMatrix ℝ = (H.adjMatrix ℝ).submatrix ψ.toEquiv ψ.toEquiv := by
        ext u v; simp [SimpleGraph.adjMatrix_apply, ψ.map_rel_iff]
      rw [hperm, Matrix.det_submatrix_equiv_self]
    have hcov' : sixVertexCoverCount H = sixVertexCoverCount e.toGraph :=
      (Iso.sixVertexCoverCount_eq ψ).symm
    have hH' : IsUpperTriQuad e.toGraph := (Iso.isUpperTriQuad_iff ψ).mpr hH
    have hex' : ∀ idx : Fin 14, IsEmpty (fig6Graph idx ≃g e.toGraph) := fun idx ↦
      ⟨fun φ ↦ (hex idx).false (φ.trans ψ)⟩
    rw [hdet', hcov']
    have hvalid := validEdges_sorted e h12 h23 h34 h45
    have hupE : isUpperTriQuadE e = true := isUpperTriQuad_imp_isUpperTriQuadE hH'
    unfold validEdges at hvalid
    rw [hupE] at hvalid
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvalid
    split_ifs at hvalid with hzero
    · rw [beq_iff_eq] at hzero
      have hcov_e : (sixVertexCoverCount e.toGraph : ℝ) = (covInt e : ℝ) := by
        exact_mod_cast sixVertexCoverCount_toGraph e
      rw [toGraph_det_eq, hcov_e]
      exact_mod_cast hzero
    · obtain ⟨idx₀, ⟨φ⟩⟩ := isoFoundE_imp_exists_iso hvalid
      exact False.elim ((hex' idx₀).false φ)

end MaskClassification

section Equations1And2

variable {V : Type*}

/-- **Equation (1)** (`\label{eq1}`, line 201): for any `i ≤ |V|`, the coefficient of
$x^{|V| - i}$ in the adjacency characteristic polynomial of `G` equals
$(-1)^i \sum_{|S| = i} \det A(G[S])$. -/
theorem charpoly_coeff_eq_sum_det [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (hi : i ≤ Fintype.card V) :
    (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - i) =
      (-1 : ℝ) ^ i * ∑ S ∈ (Finset.univ : Finset V).powersetCard i,
        ((G.induce (S : Set V)).adjMatrix ℝ).det := by
  rw [Matrix.charpoly_coeff_eq_sum_minors _ i hi]
  rfl

/-- When `6 ≤ |V|`, the coefficient of $x^{|V| - 6}$ in the adjacency characteristic polynomial of
`G` equals the sum of the determinants of the adjacency matrices of all 6-vertex induced subgraphs
of `G`. -/
theorem charpoly_coeff_six_eq_sum_det [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h6 : 6 ≤ Fintype.card V) :
    (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - 6) =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
        ((G.induce (S : Set V)).adjMatrix ℝ).det := by
  rw [charpoly_coeff_eq_sum_det G 6 h6]
  have hneg : (-1 : ℝ) ^ 6 = 1 := by norm_num
  rw [hneg, one_mul]

private noncomputable def inducedSixGraph (G : SimpleGraph V) (S : Finset V)
    (hS : S.card = 6) : SimpleGraph (Fin 6) :=
  (G.induce (S : Set V)).comap (Fintype.equivFinOfCardEq (by simp [hS])).symm

private noncomputable def inducedSixGraphIso (G : SimpleGraph V) (S : Finset V)
    (hS : S.card = 6) : inducedSixGraph G S hS ≃g G.induce (S : Set V) where
  toEquiv := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  map_rel_iff' := Iff.rfl

private lemma card_edgeTriples_on_six_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.card = 6) [DecidableRel (inducedSixGraph G S hS).Adj] :
    ((G.edgeFinset.powersetCard 3).filter fun T ↦ T.biUnion Sym2.toFinset = S).card =
      sixVertexCoverCount (inducedSixGraph G S hS) := by
  classical
  let e : Fin 6 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let g : Sym2 (Fin 6) → Sym2 V := fun edge₀ ↦ edge₀.map fun i ↦ (e i).1
  have hinj_e : Function.Injective g :=
    Sym2.map.injective (Subtype.val_injective.comp e.injective)
  rw [sixVertexCoverCount_def]
  refine (Finset.card_bij
    (fun (T : Finset (Sym2 (Fin 6))) _ ↦ T.image g)
    ?_ (fun _ _ _ _ hEq ↦ Finset.image_injective hinj_e hEq) ?_).symm
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hsub, hc3⟩, huniv⟩ := hT
    refine ⟨⟨fun edge hedge ↦ ?_, by rw [Finset.card_image_of_injective _ hinj_e, hc3]⟩, ?_⟩
    · simp only [Finset.mem_image] at hedge
      obtain ⟨edge₀, hedge₀, rfl⟩ := hedge
      have hedge₀E := hsub hedge₀
      induction edge₀ using Sym2.ind with | _ i j =>
      rw [mem_edgeFinset, mem_edgeSet] at hedge₀E
      change s((e i).1, (e j).1) ∈ G.edgeFinset
      rw [mem_edgeFinset, mem_edgeSet]
      exact hedge₀E
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨edge₀, _, rfl⟩, hx⟩
        induction edge₀ using Sym2.ind with | _ i j =>
        change x ∈ (s((e i).1, (e j).1)).toFinset at hx
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact (e i).2
        · exact (e j).2
      · intro hxS
        have hmem_u : e.symm ⟨x, hxS⟩ ∈ T.biUnion Sym2.toFinset := by
          rw [huniv]; exact Finset.mem_univ _
        rw [Finset.mem_biUnion] at hmem_u
        obtain ⟨edge₀, hedge₀, hi_in⟩ := hmem_u
        refine ⟨g edge₀, ⟨edge₀, hedge₀, rfl⟩, ?_⟩
        induction edge₀ using Sym2.ind with | _ i j =>
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hi_in
        change x ∈ (s((e i).1, (e j).1)).toFinset
        simp only [Sym2.mem_toFinset, Sym2.mem_iff]
        rcases hi_in with hi | hj
        · left
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩ ▸ congrArg e hi.symm)).symm
        · right
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩ ▸ congrArg e hj.symm)).symm
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hsub, hc3⟩, hsuppS⟩ := hT
    have hmem_S : ∀ edge ∈ T, ∀ x ∈ edge, x ∈ S := by
      intro edge hedge x hx
      rw [← hsuppS]
      exact Finset.mem_biUnion.mpr ⟨edge, hedge, Sym2.mem_toFinset.mpr hx⟩
    let T₀ : Finset (Sym2 (Fin 6)) := Finset.univ.filter fun edge₀ ↦ g edge₀ ∈ T
    have hT_img : T₀.image g = T := by
      ext edge
      simp only [T₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨edge₀, hedge₀, rfl⟩; exact hedge₀
      · intro hedge
        have h := hmem_S edge hedge
        induction edge using Sym2.ind with | _ a b =>
        have ha : a ∈ S := h a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := h b (Sym2.mem_mk_right a b)
        have hg : g s(e.symm ⟨a, ha⟩, e.symm ⟨b, hb⟩) = s(a, b) := by
          change s((e (e.symm ⟨a, ha⟩)).1, (e (e.symm ⟨b, hb⟩)).1) = s(a, b)
          simp
        exact ⟨s(e.symm ⟨a, ha⟩, e.symm ⟨b, hb⟩), hg.symm ▸ hedge, hg⟩
    refine ⟨T₀, ?_, hT_img⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    have hT₀_sub : T₀ ⊆ (inducedSixGraph G S hS).edgeFinset := by
      intro edge₀ hedge₀
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hedge₀
      have hedgeE := hsub hedge₀
      induction edge₀ using Sym2.ind with | _ i j =>
      change s((e i).1, (e j).1) ∈ G.edgeFinset at hedgeE
      rw [mem_edgeFinset, mem_edgeSet] at hedgeE ⊢
      exact hedgeE
    have hT₀_card : T₀.card = 3 := by
      rw [← Finset.card_image_of_injective T₀ hinj_e, hT_img, hc3]
    refine ⟨⟨hT₀_sub, hT₀_card⟩, ?_⟩
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hei_bi : (e i).1 ∈ T.biUnion Sym2.toFinset := hsuppS.symm ▸ (e i).2
    rw [Finset.mem_biUnion] at hei_bi
    obtain ⟨edge, hedge, hei_in⟩ := hei_bi
    have hedge_img : edge ∈ T₀.image g := hT_img.symm ▸ hedge
    obtain ⟨edge₀, hedge₀, rfl⟩ := Finset.mem_image.mp hedge_img
    refine ⟨edge₀, hedge₀, ?_⟩
    induction edge₀ using Sym2.ind with | _ j₁ j₂ =>
    change (e i).1 ∈ (s((e j₁).1, (e j₂).1)).toFinset at hei_in
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hei_in ⊢
    rcases hei_in with h1 | h2
    · left; exact e.injective (Subtype.ext h1)
    · right; exact e.injective (Subtype.ext h2)

private lemma card_sym2_toFinset_le {α : Type*} [DecidableEq α] (e : Sym2 α) :
    e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with | _ a b =>
  have heq : s(a, b).toFinset = {a, b} := by
    ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
  rw [heq]
  exact Finset.card_le_two

/-- Decomposition of all edge triples of `G` by vertex-support cardinality (at most `4`, equal to
`5`, or equal to `6`). -/
theorem choose_card_edges_three_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Nat.choose G.edgeFinset.card 3 : ℝ) =
      ((edgeTriplesOnLeFour G).card : ℝ) + ((edgeTriplesOnFive G).card : ℝ) +
        ∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
          (((G.edgeFinset.powersetCard 3).filter fun T ↦
            T.biUnion Sym2.toFinset = S).card : ℝ) := by
  classical
  let T6 := (G.edgeFinset.powersetCard 3).filter fun T ↦ (T.biUnion Sym2.toFinset).card = 6
  have hpart : Nat.choose G.edgeFinset.card 3 =
      (edgeTriplesOnLeFour G).card + (edgeTriplesOnFive G).card + T6.card := by
    rw [← Finset.card_powersetCard 3 G.edgeFinset]
    have hunion : edgeTriplesOnLeFour G ∪ edgeTriplesOnFive G ∪ T6 =
        G.edgeFinset.powersetCard 3 := by
      ext T
      simp only [edgeTriplesOnLeFour_def, edgeTriplesOnFive_def, T6, Finset.mem_union,
        Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · rintro ⟨hsub, hc3⟩
        have hle6 : (T.biUnion Sym2.toFinset).card ≤ 6 := by
          have hb : (T.biUnion Sym2.toFinset).card ≤ ∑ e ∈ T, e.toFinset.card :=
            Finset.card_biUnion_le
          have hb2 : ∑ e ∈ T, e.toFinset.card ≤ ∑ _e ∈ T, 2 :=
            Finset.sum_le_sum fun e _ ↦ card_sym2_toFinset_le e
          rw [Finset.sum_const, hc3, smul_eq_mul] at hb2
          omega
        by_cases h4 : (T.biUnion Sym2.toFinset).card ≤ 4
        · exact Or.inl (Or.inl ⟨⟨hsub, hc3⟩, h4⟩)
        · by_cases h5 : (T.biUnion Sym2.toFinset).card = 5
          · exact Or.inl (Or.inr ⟨⟨hsub, hc3⟩, h5⟩)
          · exact Or.inr ⟨⟨hsub, hc3⟩, by omega⟩
    have hd1 : Disjoint (edgeTriplesOnLeFour G) (edgeTriplesOnFive G) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [edgeTriplesOnLeFour_def, edgeTriplesOnFive_def, Finset.mem_filter] at h1 h2
      omega
    have hd2 : Disjoint (edgeTriplesOnLeFour G ∪ edgeTriplesOnFive G) T6 := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [edgeTriplesOnLeFour_def, edgeTriplesOnFive_def, T6, Finset.mem_union,
        Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hT6_fib : T6.card = ∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
      ((G.edgeFinset.powersetCard 3).filter fun T ↦ T.biUnion Sym2.toFinset = S).card := by
    have hfib : T6 = ((Finset.univ : Finset V).powersetCard 6).biUnion fun S ↦
        (G.edgeFinset.powersetCard 3).filter fun T ↦ T.biUnion Sym2.toFinset = S := by
      ext T
      simp only [T6, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨T.biUnion Sym2.toFinset, hc, h, rfl⟩,
        fun ⟨S, hc, h, hEq⟩ ↦ ⟨h, hEq ▸ hc⟩⟩
    rw [hfib, Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2))]
  have hnat := hpart.trans (congrArg _ hT6_fib)
  exact_mod_cast hnat

/-- For any finite graph `G` with `6 ≤ |V|` satisfying `IsUpperTriQuad G`, adding the degree-`(n-6)`
characteristic polynomial coefficient and $\binom{|E(G)|}{3}$ yields the exact linear combination
of the fourteen 6-vertex induced subgraph counts plus the small-span edge-triple counts. -/
theorem IsUpperTriQuad.coeff_charpoly_six_add_choose_edges_three [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsUpperTriQuad G) (h6 : 6 ≤ Fintype.card V) :
    (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - 6) +
        (Nat.choose G.edgeFinset.card 3 : ℝ) =
      4 * (fig6Count G 0 : ℝ) - 2 * (fig6Count G 1 : ℝ) + 2 * (fig6Count G 2 : ℝ) +
      2 * (fig6Count G 3 : ℝ) + 4 * (fig6Count G 4 : ℝ) + 2 * (fig6Count G 5 : ℝ) +
      2 * (fig6Count G 6 : ℝ) - 2 * (fig6Count G 7 : ℝ) + 2 * (fig6Count G 8 : ℝ) +
      2 * (fig6Count G 9 : ℝ) + 2 * (fig6Count G 10 : ℝ) - 2 * (fig6Count G 11 : ℝ) +
      2 * (fig6Count G 12 : ℝ) + 4 * (fig6Count G 13 : ℝ) +
      ((edgeTriplesOnLeFour G).card : ℝ) + ((edgeTriplesOnFive G).card : ℝ) := by
  rw [charpoly_coeff_six_eq_sum_det G h6, choose_card_edges_three_eq G]
  classical
  have hsum6 : (∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
      (((G.induce (S : Set V)).adjMatrix ℝ).det +
        (((G.edgeFinset.powersetCard 3).filter fun T ↦
          T.biUnion Sym2.toFinset = S).card : ℝ))) =
      ∑ idx : Fin 14, (fig6Count G idx : ℝ) *
        (((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)) := by
    have heach_S : ∀ S ∈ (Finset.univ : Finset V).powersetCard 6,
        (((G.induce (S : Set V)).adjMatrix ℝ).det +
          (((G.edgeFinset.powersetCard 3).filter fun T ↦
            T.biUnion Sym2.toFinset = S).card : ℝ)) =
        ∑ idx : Fin 14, if Nonempty (fig6Graph idx ≃g G.induce (S : Set V))
          then ((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)
          else 0 := by
      intro S hS
      have hSc : S.card = 6 := (Finset.mem_powersetCard.mp hS).2
      let H := inducedSixGraph G S hSc
      let hiso : H ≃g G.induce (S : Set V) := inducedSixGraphIso G S hSc
      have hH_up : IsUpperTriQuad H :=
        (Iso.isUpperTriQuad_iff hiso).mpr (hG.induce (S : Set V))
      have hdet_eq : ((G.induce (S : Set V)).adjMatrix ℝ).det = (H.adjMatrix ℝ).det := by
        have hperm : (H.adjMatrix ℝ) =
            ((G.induce (S : Set V)).adjMatrix ℝ).submatrix hiso.toEquiv hiso.toEquiv := by
          ext u v
          simp only [SimpleGraph.adjMatrix_apply, Matrix.submatrix_apply]
          exact if_congr hiso.map_rel_iff.symm rfl rfl
        rw [hperm, Matrix.det_submatrix_equiv_self]
      rw [card_edgeTriples_on_six_eq G S hSc, hdet_eq, hH_up.det_add_cover_eq_sum_fig6 H]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hiff : Nonempty (fig6Graph idx ≃g H) ↔
          Nonempty (fig6Graph idx ≃g G.induce (S : Set V)) :=
        ⟨fun ⟨φ⟩ ↦ ⟨φ.trans hiso⟩, fun ⟨φ⟩ ↦ ⟨φ.trans hiso.symm⟩⟩
      by_cases h : Nonempty (fig6Graph idx ≃g H)
      · have h' := hiff.mp h; simp [h, h']
      · have h' := mt hiff.mpr h; simp [h, h']
    rw [Finset.sum_congr rfl heach_S, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hite : ∀ S : Finset V,
        (if Nonempty (fig6Graph idx ≃g G.induce (S : Set V))
          then ((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)
          else 0) =
        (if Nonempty (fig6Graph idx ≃g G.induce (S : Set V)) then (1 : ℝ) else 0) *
          (((fig6Graph idx).adjMatrix ℝ).det + (sixVertexCoverCount (fig6Graph idx) : ℝ)) := by
      intro S; split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_mul, Finset.sum_boole]
    congr 1
    rw [fig6Count_def, inducedSubgraphCount_def, Fintype.card_fin]
  have hcombine : (∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
      ((G.induce (S : Set V)).adjMatrix ℝ).det) +
      (((edgeTriplesOnLeFour G).card : ℝ) + ((edgeTriplesOnFive G).card : ℝ) +
        ∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
          (((G.edgeFinset.powersetCard 3).filter fun T ↦
            T.biUnion Sym2.toFinset = S).card : ℝ)) =
      (∑ S ∈ (Finset.univ : Finset V).powersetCard 6,
        (((G.induce (S : Set V)).adjMatrix ℝ).det +
          (((G.edgeFinset.powersetCard 3).filter fun T ↦
            T.biUnion Sym2.toFinset = S).card : ℝ))) +
      ((edgeTriplesOnLeFour G).card : ℝ) + ((edgeTriplesOnFive G).card : ℝ) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hcombine, hsum6]
  simp only [fig6Graph_det_add_cover, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num
  ring

end Equations1And2

end Papers.arxiv_2409_10620
