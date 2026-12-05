module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.ColorRankLogSpace
public import Papers.arxiv_2408_10338.TreePolyFormulaLogSpaceBase

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# Deterministic Logarithmic-Space Streaming of Tree Polynomial Formulas (§3–§4)

This module builds the pointwise node accessors on top of `TreePolyFormulaLogSpaceBase` and proves
`treePolyFormula_guarded_computableInLogSpace`: for every colored graph `(G, cs)`, root index
`r < G.vertices.length`, and evaluation point `a ≤ G.vertices.length`, the Euler-tour preorder
arithmetic formula `treePolyFormula G cs r a` is streamed onto the write-only output tape in
`O(log |(G, cs)|)` work space.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

private theorem budget_and {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

private theorem budget_or {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2) (budget_prod ha hb)

/-! ### Part 1: Pointwise Node Accessors for Streaming Formula Emission -/

private def powFormulaNode (a s off k : ℕ) : FormulaNode :=
  if k = 2 * s - 2 ∨ k % 2 = 1 then constNode a
  else ⟨3, 2 * s - 1 - k, off + k + 2, 0⟩

private theorem powFormula_eq_map_range (a s off : ℕ) (hs : 1 ≤ s) :
    powFormula a s off = (List.range (2 * s - 1)).map (powFormulaNode a s off) := by
  have hget : ∀ (s : ℕ) (hs : 1 ≤ s) (off k : ℕ) (hk : k < 2 * s - 1),
      (powFormula a s off)[k]'(by rw [length_powFormula a s off hs]; exact hk) =
        powFormulaNode a s off k := by
    intro s
    induction s with
    | zero => intro hs; omega
    | succ s ih =>
      cases s with
      | zero =>
        intro _ off k hk
        obtain rfl : k = 0 := by omega
        simp [powFormula_one, powFormulaNode]
      | succ s =>
        intro _ off k hk
        rcases k with _ | _ | j
        · have hne : (0 : ℕ) ≠ 2 * (s + 1 + 1) - 2 := by omega
          simp [powFormula_add_two, powFormulaNode, hne]
        · simp [powFormula_add_two, powFormulaNode]
        · simp only [powFormula_add_two, List.getElem_cons_succ]
          rw [ih (by omega) (off + 2) j (by omega)]
          unfold powFormulaNode
          have h1 : (j + 2 = 2 * (s + 2) - 2 ∨ (j + 2) % 2 = 1) ↔
              (j = 2 * (s + 1) - 2 ∨ j % 2 = 1) := by omega
          by_cases hc : j = 2 * (s + 1) - 2 ∨ j % 2 = 1
          · have hc' : j + 2 = 2 * (s + 2) - 2 ∨ (j + 2) % 2 = 1 := h1.mpr hc
            simp [hc, hc']
          · have hc' : ¬(j + 2 = 2 * (s + 2) - 2 ∨ (j + 2) % 2 = 1) := fun h => hc (h1.mp h)
            simp only [hc, hc', ↓reduceIte]
            congr 1 <;> omega
  refine List.ext_getElem (by rw [length_powFormula a s off hs, List.length_map, List.length_range])
    fun k hk1 hk2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hget s hs off k (by simp only [List.length_map, List.length_range] at hk2; exact hk2)

private def leafTreeFormulaNode (a p off k : ℕ) : FormulaNode :=
  if k = 0 then ⟨1, 3, off + 2, 0⟩ else if k = 1 then constNode a else constNode p

private theorem leafTreeFormula_eq_map_range (a p off : ℕ) :
    leafTreeFormula a p off = (List.range 3).map (leafTreeFormulaNode a p off) := by
  simp [leafTreeFormula_eq, leafTreeFormulaNode, List.range_succ]

private def internalPrefixNode (a p s totalSize off k : ℕ) : FormulaNode :=
  if k = 0 then ⟨1, totalSize, off + 2 * s + 2, 0⟩
  else if k = 1 then ⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩
  else if k < 2 * s + 1 then powFormulaNode a s (off + 2) (k - 2)
  else if k = 2 * s + 1 then constNode p
  else if k = 2 * s + 2 then ⟨3, totalSize - (2 * s + 2), off + 2 * s + 6, 0⟩
  else if k = 2 * s + 3 then ⟨3, 3, off + 2 * s + 5, 0⟩
  else if k = 2 * s + 4 then constNode p
  else constNode a

private theorem internalPrefixFormula_eq_map_range (a p s totalSize off : ℕ) (hs : 2 ≤ s) :
    internalPrefixFormula a p s totalSize off =
      (List.range (2 * s + 6)).map (internalPrefixNode a p s totalSize off) := by
  let tail : List FormulaNode :=
    [constNode p, ⟨3, totalSize - (2 * s + 2), off + 2 * s + 6, 0⟩,
     ⟨3, 3, off + 2 * s + 5, 0⟩, constNode p, constNode a]
  have hdef : internalPrefixFormula a p s totalSize off =
      ⟨1, totalSize, off + 2 * s + 2, 0⟩ :: ⟨1, 2 * s + 1, off + 2 * s + 1, 0⟩ ::
        (powFormula a s (off + 2) ++ tail) := rfl
  have hpowlen := length_powFormula a s (off + 2) (by omega)
  rw [hdef]
  refine List.ext_getElem (by simp [tail, hpowlen]; omega) fun k hk1 hk2 => ?_
  simp only [List.length_map, List.length_range] at hk2
  simp only [List.getElem_map, List.getElem_range]
  rcases k with _ | _ | j
  · simp [internalPrefixNode]
  · simp [internalPrefixNode]
  · simp only [List.getElem_cons_succ]
    by_cases hlt : j < 2 * s - 1
    · rw [List.getElem_append_left (by omega)]
      have heq := powFormula_eq_map_range a s (off + 2) (by omega)
      have hget : (powFormula a s (off + 2))[j]'(by omega) = powFormulaNode a s (off + 2) j := by
        simp only [heq, List.getElem_map, List.getElem_range]
      rw [hget]
      unfold internalPrefixNode
      have hlt' : j + 2 < 2 * s + 1 := by omega
      simp [hlt']
    · rw [List.getElem_append_right (by omega)]
      have hrem : j - (2 * s - 1) < 5 := by omega
      have hcases : j = 2 * s - 1 ∨ j = 2 * s ∨ j = 2 * s + 1 ∨
          j = 2 * s + 2 ∨ j = 2 * s + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · conv_rhs => arg 6; rw [show 2 * s - 1 + 2 = 2 * s + 1 by omega]
        simp only [hpowlen, Nat.sub_self, tail, List.getElem_cons_zero, internalPrefixNode,
          show 2 * s + 1 ≠ 0 by omega, show 2 * s + 1 ≠ 1 by omega,
          show ¬(2 * s + 1 < 2 * s + 1) by omega, ↓reduceIte]
      · simp only [hpowlen, show 2 * s - (2 * s - 1) = 1 by omega, tail,
          List.getElem_cons_succ, List.getElem_cons_zero, internalPrefixNode,
          show 2 * s + 2 ≠ 0 by omega, show 2 * s + 2 ≠ 1 by omega,
          show ¬(2 * s + 2 < 2 * s + 1) by omega, show 2 * s + 2 ≠ 2 * s + 1 by omega, ↓reduceIte]
      · conv_rhs => arg 6; rw [show 2 * s + 1 + 2 = 2 * s + 3 by omega]
        simp only [hpowlen, show 2 * s + 1 - (2 * s - 1) = 2 by omega, tail,
          List.getElem_cons_succ, List.getElem_cons_zero, internalPrefixNode,
          show 2 * s + 3 ≠ 0 by omega, show 2 * s + 3 ≠ 1 by omega,
          show ¬(2 * s + 3 < 2 * s + 1) by omega, show 2 * s + 3 ≠ 2 * s + 1 by omega,
          show 2 * s + 3 ≠ 2 * s + 2 by omega, ↓reduceIte]
      · conv_rhs => arg 6; rw [show 2 * s + 2 + 2 = 2 * s + 4 by omega]
        simp only [hpowlen, show 2 * s + 2 - (2 * s - 1) = 3 by omega, tail,
          List.getElem_cons_succ, List.getElem_cons_zero, internalPrefixNode,
          show 2 * s + 4 ≠ 0 by omega, show 2 * s + 4 ≠ 1 by omega,
          show ¬(2 * s + 4 < 2 * s + 1) by omega, show 2 * s + 4 ≠ 2 * s + 1 by omega,
          show 2 * s + 4 ≠ 2 * s + 2 by omega, show 2 * s + 4 ≠ 2 * s + 3 by omega, ↓reduceIte]
      · conv_rhs => arg 6; rw [show 2 * s + 3 + 2 = 2 * s + 5 by omega]
        simp only [hpowlen, show 2 * s + 3 - (2 * s - 1) = 4 by omega, tail,
          List.getElem_cons_succ, List.getElem_cons_zero, internalPrefixNode,
          show 2 * s + 5 ≠ 0 by omega, show 2 * s + 5 ≠ 1 by omega,
          show ¬(2 * s + 5 < 2 * s + 1) by omega, show 2 * s + 5 ≠ 2 * s + 1 by omega,
          show 2 * s + 5 ≠ 2 * s + 2 by omega, show 2 * s + 5 ≠ 2 * s + 3 by omega,
          show 2 * s + 5 ≠ 2 * s + 4 by omega, ↓reduceIte]

private def emitVertexNode (G : Graph) (cs : List ℕ) (r a v off k : ℕ) : FormulaNode :=
  let s := treeSubtreeCardIdx G r v
  let p := nthPrimeSmall (colorRankIdx G cs v)
  let fv := subtreeFormulaSize G r v
  let hasSib := vertexHasNextSibling G r v
  if hasSib then
    if k = 0 then ⟨3, remSiblingsFormulaSize G r (treeParentIdx G r v) v, off + 1 + fv, 0⟩
    else if s ≤ 1 then leafTreeFormulaNode a p (off + 1) (k - 1)
    else internalPrefixNode a p s fv (off + 1) (k - 1)
  else
    if s ≤ 1 then leafTreeFormulaNode a p off k
    else internalPrefixNode a p s fv off k

private theorem emitVertexFormulaNodes_eq_map_range (G : Graph) (cs : List ℕ) (r a v off : ℕ) :
    emitVertexFormulaNodes G cs r a v off =
      (List.range (vertexEmitCount G r v)).map (emitVertexNode G cs r a v off) := by
  rw [emitVertexFormulaNodes_eq, vertexEmitCount_eq]
  dsimp only
  cases hns : vertexHasNextSibling G r v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs : treeSubtreeCardIdx G r v ≤ 1
    · simp only [hs, ↓reduceIte, leafTreeFormula_eq_map_range]
      refine List.map_congr_left fun k _ => ?_
      simp [emitVertexNode, hns, hs]
    · have hge2 : 2 ≤ treeSubtreeCardIdx G r v := by omega
      simp only [hs, ↓reduceIte, internalPrefixFormula_eq_map_range _ _ _ _ _ hge2]
      refine List.map_congr_left fun k _ => ?_
      simp [emitVertexNode, hns, hs]
  · simp only [↓reduceIte]
    by_cases hs : treeSubtreeCardIdx G r v ≤ 1
    · simp only [hs, ↓reduceIte, leafTreeFormula_eq_map_range]
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.length_map, List.length_range] at hk2
      cases k with
      | zero => simp [emitVertexNode, hns]
      | succ j => simp [emitVertexNode, hns, hs]
    · have hge2 : 2 ≤ treeSubtreeCardIdx G r v := by omega
      simp only [hs, ↓reduceIte, internalPrefixFormula_eq_map_range _ _ _ _ _ hge2]
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.length_map, List.length_range] at hk2
      cases k with
      | zero => simp [emitVertexNode, hns]
      | succ j => simp [emitVertexNode, hns, hs]

private def treePolyFormulaStepLen (G : Graph) (r t : ℕ) : ℕ :=
  let s := treeSubtreeCardIdx G r r
  if s ≤ 1 then
    if t = 0 then 3 else 0
  else if t = 0 then 2 * s + 6
  else if t ≤ 2 * (s - 1) then
    let c₀ := graphNextCyclicNeighbor G r r
    let st := eulerTourOffsetCap G r (r, c₀) (2 * s + 6) (t - 1)
    tourEmitLenAtEdge G r st.1
  else 0

private def treePolyFormulaStepNode (G : Graph) (cs : List ℕ) (r a t k : ℕ) : FormulaNode :=
  let s := treeSubtreeCardIdx G r r
  if s ≤ 1 then
    leafTreeFormulaNode a (nthPrimeSmall (colorRankIdx G cs r)) 0 k
  else if t = 0 then
    internalPrefixNode a (nthPrimeSmall (colorRankIdx G cs r)) s (subtreeFormulaSize G r r) 0 k
  else if t ≤ 2 * (s - 1) then
    let c₀ := graphNextCyclicNeighbor G r r
    let st := eulerTourOffsetCap G r (r, c₀) (2 * s + 6) (t - 1)
    emitVertexNode G cs r a st.1.2 st.2 k
  else constNode 0

private theorem treePolyFormulaStep_eq_map_range (G : Graph) (cs : List ℕ) (r a t : ℕ) :
    treePolyFormulaStep G cs r a t =
      (List.range (treePolyFormulaStepLen G r t)).map (treePolyFormulaStepNode G cs r a t) := by
  rw [treePolyFormulaStep_eq]; unfold treePolyFormulaStepLen
  dsimp only
  by_cases hs : treeSubtreeCardIdx G r r ≤ 1
  · simp only [hs, ↓reduceIte]
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, leafTreeFormula_eq_map_range]
      refine List.map_congr_left fun k _ => by simp [treePolyFormulaStepNode, hs]
    · simp [ht0]
  · have hge2 : 2 ≤ treeSubtreeCardIdx G r r := by omega
    simp only [hs, ↓reduceIte]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte, internalPrefixFormula_eq_map_range _ _ _ _ _ hge2]
      refine List.map_congr_left fun k _ => by simp [treePolyFormulaStepNode, hs]
    · simp only [ht0, ↓reduceIte]
      by_cases htle : t ≤ 2 * (treeSubtreeCardIdx G r r - 1)
      · simp only [htle, ↓reduceIte]
        have hsle : treeSubtreeCardIdx G r r ≤ G.vertices.length := treeSubtreeCardIdx_le G r r
        have hmin : min (t - 1) (2 * G.vertices.length) = t - 1 := Nat.min_eq_left (by omega)
        simp only [eulerTourOffsetCap_eq, hmin]
        rw [tourEmitAtEdge_eq, tourEmitLenAtEdge_eq]
        split_ifs with hdown
        · rw [emitVertexFormulaNodes_eq_map_range]
          refine List.map_congr_left fun k _ => ?_
          simp [treePolyFormulaStepNode, hs, ht0, htle, eulerTourOffsetCap_eq, hmin]
        · simp
      · simp [htle]

/-! ### Part 2: LogSpace Compilation of `treePolyFormula` -/

private theorem treePolyFormulaStepLen_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph => treePolyFormulaStepLen p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair (encPair encNat encNat) encGraph
  let S : (ℕ × ℕ) × Graph → ℕ :=
    fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : (ℕ × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by
      have := log2_encPair_le (encPair encNat encNat) encGraph p
      dsimp only [encP, S] at *; omega⟩
  have hr : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.1) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [S]; simp only [length_encPair]; omega⟩
  have ht : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [S]; simp only [length_encPair]; omega⟩
  have hs : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => treeSubtreeCardIdx p.2 p.1.1 p.1.1)
      encP encNat S :=
    (treeSubtreeCardIdx_inSpace.comp_logSpace_context
      (f := fun p : (ℕ × ℕ) × Graph => ((p.1.1, p.1.1), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩
  have hc0 : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => graphNextCyclicNeighbor p.2 p.1.1 p.1.1)
      encP encNat S :=
    (graphNextCyclicNeighbor_inSpace.comp_logSpace_context
      (f := fun p : (ℕ × ℕ) × Graph => ((p.1.1, p.1.1), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩
  have h2s6 := budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 6)
  have hst : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph =>
        eulerTourOffsetCap p.2 p.1.1 (p.1.1, graphNextCyclicNeighbor p.2 p.1.1 p.1.1)
          (2 * treeSubtreeCardIdx p.2 p.1.1 p.1.1 + 6) (p.1.2 - 1))
      encP (encPair (encPair encNat encNat) encNat) S :=
    (ComputableInSpace.bindWith (Sg := S)
      (budget_prod (budget_prod hr (budget_prod hr hc0)) (budget_prod h2s6 (budget_natPred ht)))
      ((eulerTourOffsetCap_inSpace.comp_logSpace_context
        (f := fun q : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by
          have := log2_encPair_le (encPair encNat encNat) encGraph p
          dsimp only [encP, S] at *; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by
        have := log2_encPair_le (encPair encNat encNat) encGraph p
        dsimp only [encP, S] at *; omega⟩
  have hlenEdge : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph =>
        tourEmitLenAtEdge p.2 p.1.1
          (eulerTourOffsetCap p.2 p.1.1 (p.1.1, graphNextCyclicNeighbor p.2 p.1.1 p.1.1)
            (2 * treeSubtreeCardIdx p.2 p.1.1 p.1.1 + 6) (p.1.2 - 1)).1)
      encP encNat S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod hr (fst' hst))
      ((tourEmitLenAtEdge_inSpace.comp_logSpace_context
        (f := fun q : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by
          have := log2_encPair_le (encPair encNat encNat) encGraph p
          dsimp only [encP, S] at *; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by
        have := log2_encPair_le (encPair encNat encNat) encGraph p
        dsimp only [encP, S] at *; omega⟩
  have hbound := budget_natSucc (budget_natMul (budget_const 2) (budget_natPred hs))
  refine (budget_ite (budget_natLt hs (budget_const 2))
    (budget_ite (budget_natEq ht (budget_const 0)) (budget_const 3) (budget_const 0))
    (budget_ite (budget_natEq ht (budget_const 0)) h2s6
      (budget_ite (budget_natLt ht hbound) hlenEdge (budget_const 0)))).of_enc_eq fun p => ?_
  unfold treePolyFormulaStepLen
  dsimp only
  have hs1 : (treeSubtreeCardIdx p.2 p.1.1 p.1.1 < 2) ↔ (treeSubtreeCardIdx p.2 p.1.1 p.1.1 ≤ 1) :=
    by omega
  have htbd : (p.1.2 < 2 * (treeSubtreeCardIdx p.2 p.1.1 p.1.1 - 1) + 1) ↔
      (p.1.2 ≤ 2 * (treeSubtreeCardIdx p.2 p.1.1 p.1.1 - 1)) := by omega
  by_cases h1 : treeSubtreeCardIdx p.2 p.1.1 p.1.1 ≤ 1 <;>
    by_cases h2 : p.1.2 = 0 <;>
    by_cases h3 : p.1.2 ≤ 2 * (treeSubtreeCardIdx p.2 p.1.1 p.1.1 - 1) <;>
    simp [h1, h2, h3, hs1, htbd]

private theorem powFormulaNode_inSpace {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
    {a s off k : α → ℕ}
    (ha : ComputableInSpace a encA encNat Bs) (hs : ComputableInSpace s encA encNat Bs)
    (hoff : ComputableInSpace off encA encNat Bs) (hk : ComputableInSpace k encA encNat Bs) :
    ComputableInSpace (fun x => powFormulaNode (a x) (s x) (off x) (k x))
      encA encFormulaNode Bs := by
  have hconstA := encFormulaNode_mk_budget (budget_const 0) (budget_const 1) (budget_const 0) ha
  have h2s := budget_natMul (budget_const 2) hs
  have hcond := budget_or
    (budget_natEq hk (budget_natSub h2s (budget_const 2)))
    (budget_natEq (budget_natMod hk (budget_const 2)) (budget_const 1))
  have hmulNode := encFormulaNode_mk_budget (budget_const 3)
    (budget_natSub (budget_natPred h2s) hk)
    (budget_natAdd (budget_natAdd hoff hk) (budget_const 2))
    (budget_const 0)
  refine (budget_ite hcond hconstA hmulNode).of_enc_eq fun x => ?_
  unfold powFormulaNode; rw [constNode_eq]
  by_cases h : k x = 2 * s x - 2 ∨ k x % 2 = 1
  · rcases h with h | h <;> simp [h]
  · have h1 : k x ≠ 2 * s x - 2 := fun e => h (Or.inl e)
    have h2 : k x % 2 ≠ 1 := fun e => h (Or.inr e)
    simp [h1, h2]

private theorem leafTreeFormulaNode_inSpace {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
    {a p off k : α → ℕ}
    (ha : ComputableInSpace a encA encNat Bs) (hp : ComputableInSpace p encA encNat Bs)
    (hoff : ComputableInSpace off encA encNat Bs) (hk : ComputableInSpace k encA encNat Bs) :
    ComputableInSpace (fun x => leafTreeFormulaNode (a x) (p x) (off x) (k x))
      encA encFormulaNode Bs := by
  have h0 := encFormulaNode_mk_budget (budget_const 1) (budget_const 3)
    (budget_natAdd hoff (budget_const 2)) (budget_const 0)
  have h1 := encFormulaNode_mk_budget (budget_const 0) (budget_const 1) (budget_const 0) ha
  have h2 := encFormulaNode_mk_budget (budget_const 0) (budget_const 1) (budget_const 0) hp
  refine (budget_ite (budget_natEq hk (budget_const 0)) h0
    (budget_ite (budget_natEq hk (budget_const 1)) h1 h2)).of_enc_eq fun x => ?_
  unfold leafTreeFormulaNode
  simp only [constNode_eq]
  by_cases hc0 : k x = 0 <;> by_cases hc1 : k x = 1 <;> simp [hc0, hc1]

private theorem internalPrefixNode_inSpace {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
    {a p s tot off k : α → ℕ}
    (ha : ComputableInSpace a encA encNat Bs) (hp : ComputableInSpace p encA encNat Bs)
    (hs : ComputableInSpace s encA encNat Bs) (htot : ComputableInSpace tot encA encNat Bs)
    (hoff : ComputableInSpace off encA encNat Bs) (hk : ComputableInSpace k encA encNat Bs) :
    ComputableInSpace (fun x => internalPrefixNode (a x) (p x) (s x) (tot x) (off x) (k x))
      encA encFormulaNode Bs := by
  have h2s := budget_natMul (budget_const 2) hs
  have h2s1 := budget_natAdd h2s (budget_const 1)
  have h2s2 := budget_natAdd h2s (budget_const 2)
  have h2s3 := budget_natAdd h2s (budget_const 3)
  have h2s4 := budget_natAdd h2s (budget_const 4)
  have ho2s := budget_natAdd hoff h2s
  have hn0 := encFormulaNode_mk_budget (budget_const 1) htot
    (budget_natAdd ho2s (budget_const 2)) (budget_const 0)
  have hn1 := encFormulaNode_mk_budget (budget_const 1) h2s1
    (budget_natAdd ho2s (budget_const 1)) (budget_const 0)
  have hnpow := powFormulaNode_inSpace ha hs (budget_natAdd hoff (budget_const 2))
    (budget_natSub hk (budget_const 2))
  have hnp := encFormulaNode_mk_budget (budget_const 0) (budget_const 1) (budget_const 0) hp
  have hna := encFormulaNode_mk_budget (budget_const 0) (budget_const 1) (budget_const 0) ha
  have hn2 := encFormulaNode_mk_budget (budget_const 3) (budget_natSub htot h2s2)
    (budget_natAdd ho2s (budget_const 6)) (budget_const 0)
  have hn3 := encFormulaNode_mk_budget (budget_const 3) (budget_const 3)
    (budget_natAdd ho2s (budget_const 5)) (budget_const 0)
  refine (budget_ite (budget_natEq hk (budget_const 0)) hn0
    (budget_ite (budget_natEq hk (budget_const 1)) hn1
      (budget_ite (budget_natLt hk h2s1) hnpow
        (budget_ite (budget_natEq hk h2s1) hnp
          (budget_ite (budget_natEq hk h2s2) hn2
            (budget_ite (budget_natEq hk h2s3) hn3
              (budget_ite (budget_natEq hk h2s4) hnp hna))))))).of_enc_eq fun x => ?_
  unfold internalPrefixNode
  simp only [constNode_eq]
  by_cases c0 : k x = 0
  · simp [c0]
  · simp only [c0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : k x = 1
    · simp [c1]
    · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : k x < 2 * s x + 1
      · simp [c2]
      · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : k x = 2 * s x + 1
        · simp [c3]
        · simp only [c3, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases c4 : k x = 2 * s x + 2
          · simp [c4]
          · simp only [c4, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases c5 : k x = 2 * s x + 3
            · simp [c5]
            · simp only [c5, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases c6 : k x = 2 * s x + 4 <;> simp [c6]

private theorem treePolyFormulaStepNode_inSpace :
    ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) =>
        treePolyFormulaStepNode q.2.1 q.2.2 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) encColoredGraph)
      encFormulaNode
      fun q => (encPair (encPair encNat encNat) (encPair encNat encNat) q.1).length +
        Nat.log2 (encColoredGraph q.2).length := by
  let encT := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encP := encPair encT encColoredGraph
  let S : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) → ℕ :=
    fun q => (encT q.1).length + Nat.log2 (encColoredGraph q.2).length
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hlogP : (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) => Nat.log2 (encP q).length) ≼ S :=
    ⟨4, fun q => by
      have := log2_encPair_le encT encColoredGraph q; dsimp only [encP, S] at *; omega⟩
  have hargs : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) => q.1)
      encP encT S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hr := fst' (fst' hargs)
  have ha := snd' (fst' hargs)
  have ht := fst' (snd' hargs)
  have hk := snd' (snd' hargs)
  have hctxGraph : ∀ {γ : Type} {encC : γ ↪ List Bool}
      {f : (ℕ × ℕ) × Graph → γ}
      (_hf : ComputableInSpace f (encPair (encPair encNat encNat) encGraph) encC
        fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length)
      {u v : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) → ℕ},
      ComputableInSpace u encP encNat S → ComputableInSpace v encP encNat S →
      ComputableInSpace (fun q => f ((u q, v q), q.2.1)) encP encC S := by
    intro γ encC f hf u v hu hv
    exact (ComputableInSpace.bindWith (Sg := S) (budget_prod hu hv)
      ((hf.comp_logSpace_context
        (f := fun z : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ)) => (z.1, z.2.2.1))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
            ((ComputableInLogSpace.snd encT encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _))))
        ⟨1, fun z => by have := hlogG z.2.2; dsimp only [S]; omega⟩
        (fun q => by
          have := log2_encPair_le encT encColoredGraph q
          dsimp only [encP, S] at *; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have := log2_encPair_le encT encColoredGraph q
        dsimp only [encP, S] at *; omega⟩
  have hprimeOf : ∀ {u : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) → ℕ},
      ComputableInSpace u encP encNat S →
      ComputableInSpace (fun q => nthPrimeSmall (colorRankIdx q.2.1 q.2.2 (u q)))
        encP encNat S := by
    intro u hu
    exact budget_comp_linear nthPrimeSmall_inSpace
      ((ComputableInSpace.bindWith (Sg := S) hu
        ((colorRankIdx_inSpace.comp_logSpace_context
          (f := fun z : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ)) => (z.1, z.2.2))
          (S := fun q => 2 * S q + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encT encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _)))
          ⟨1, fun _ => by dsimp only [S]; omega⟩
          (fun q => by
            have := log2_encPair_le encT encColoredGraph q
            dsimp only [encP, S] at *; omega)).weaken ⟨4,
              fun _ => by dsimp only [S]; omega⟩)).weaken
        ⟨10, fun q => by
          have := log2_encPair_le encT encColoredGraph q
          dsimp only [encP, S] at *; omega⟩)
  have hs := hctxGraph treeSubtreeCardIdx_inSpace hr hr
  have hc0 := hctxGraph graphNextCyclicNeighbor_inSpace hr hr
  have hpr := hprimeOf hr
  have hfvr := hctxGraph subtreeFormulaSize_inSpace hr hr
  have h2s6 := budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 6)
  have hst : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) =>
        eulerTourOffsetCap q.2.1 q.1.1.1 (q.1.1.1, graphNextCyclicNeighbor q.2.1 q.1.1.1 q.1.1.1)
          (2 * treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 + 6) (q.1.2.1 - 1))
      encP (encPair (encPair encNat encNat) encNat) S :=
    (ComputableInSpace.bindWith (Sg := S)
      (budget_prod (budget_prod hr (budget_prod hr hc0)) (budget_prod h2s6 (budget_natPred ht)))
      ((eulerTourOffsetCap_inSpace.comp_logSpace_context
        (f := fun z : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ)) =>
          (z.1, z.2.2.1))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
            ((ComputableInLogSpace.snd encT encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _))))
        ⟨1, fun z => by have := hlogG z.2.2; dsimp only [S]; omega⟩
        (fun q => by
          have := log2_encPair_le encT encColoredGraph q
          dsimp only [encP, S] at *; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have := log2_encPair_le encT encColoredGraph q
        dsimp only [encP, S] at *; omega⟩
  have hv := snd' (fst' hst)
  have hoff := snd' hst
  have hsv := hctxGraph treeSubtreeCardIdx_inSpace hr hv
  have hpv := hprimeOf hv
  have hfvv := hctxGraph subtreeFormulaSize_inSpace hr hv
  have hhasSib := hctxGraph vertexHasNextSibling_inSpace hr hv
  have hparv := hctxGraph treeParentIdx_inSpace hr hv
  have hremSib : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ) =>
        remSiblingsFormulaSize q.2.1 q.1.1.1
          (treeParentIdx q.2.1 q.1.1.1
            (eulerTourOffsetCap q.2.1 q.1.1.1
              (q.1.1.1, graphNextCyclicNeighbor q.2.1 q.1.1.1 q.1.1.1)
              (2 * treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 + 6) (q.1.2.1 - 1)).1.2)
          (eulerTourOffsetCap q.2.1 q.1.1.1
            (q.1.1.1, graphNextCyclicNeighbor q.2.1 q.1.1.1 q.1.1.1)
            (2 * treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 + 6) (q.1.2.1 - 1)).1.2)
      encP encNat S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod (budget_prod hr hparv) hv)
      ((remSiblingsFormulaSize_inSpace.comp_logSpace_context
        (f := fun z : ((ℕ × ℕ) × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × List ℕ)) => (z.1, z.2.2.1))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
            ((ComputableInLogSpace.snd encT encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _))))
        ⟨1, fun z => by have := hlogG z.2.2; dsimp only [S]; omega⟩
        (fun q => by
          have := log2_encPair_le encT encColoredGraph q
          dsimp only [encP, S] at *; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have := log2_encPair_le encT encColoredGraph q
        dsimp only [encP, S] at *; omega⟩
  have hleafR := leafTreeFormulaNode_inSpace ha hpr (budget_const 0) hk
  have hintR := internalPrefixNode_inSpace ha hpr hs hfvr (budget_const 0) hk
  have hmulSib := encFormulaNode_mk_budget (budget_const 3) hremSib
    (budget_natAdd (budget_natSucc hoff) hfvv) (budget_const 0)
  have hemitSib := budget_ite (budget_natEq hk (budget_const 0)) hmulSib
    (budget_ite (budget_natLt hsv (budget_const 2))
      (leafTreeFormulaNode_inSpace ha hpv (budget_natSucc hoff) (budget_natPred hk))
      (internalPrefixNode_inSpace ha hpv hsv hfvv (budget_natSucc hoff) (budget_natPred hk)))
  have hemitNoSib := budget_ite (budget_natLt hsv (budget_const 2))
    (leafTreeFormulaNode_inSpace ha hpv hoff hk)
    (internalPrefixNode_inSpace ha hpv hsv hfvv hoff hk)
  have hemitV := budget_ite hhasSib hemitSib hemitNoSib
  have hbound := budget_natSucc (budget_natMul (budget_const 2) (budget_natPred hs))
  refine (budget_ite (budget_natLt hs (budget_const 2)) hleafR
    (budget_ite (budget_natEq ht (budget_const 0)) hintR
      (budget_ite (budget_natLt ht hbound) hemitV
        (budget_const (encB := encFormulaNode) (constNode 0))))).of_enc_eq fun q => ?_
  unfold treePolyFormulaStepNode emitVertexNode
  dsimp only
  have hs1 : (treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 < 2) ↔
      (treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 ≤ 1) := by omega
  have htbd : (q.1.2.1 < 2 * (treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 - 1) + 1) ↔
      (q.1.2.1 ≤ 2 * (treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 - 1)) := by omega
  by_cases h1 : treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 ≤ 1
  · simp [h1, hs1]
  · simp only [h1, hs1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : q.1.2.1 = 0
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : q.1.2.1 ≤ 2 * (treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 - 1)
      · simp only [h3, htbd, decide_true, ↓reduceIte]
        set v' := (eulerTourOffsetCap q.2.1 q.1.1.1
          (q.1.1.1, graphNextCyclicNeighbor q.2.1 q.1.1.1 q.1.1.1)
          (2 * treeSubtreeCardIdx q.2.1 q.1.1.1 q.1.1.1 + 6) (q.1.2.1 - 1)).1.2
        have hsv1 : (treeSubtreeCardIdx q.2.1 q.1.1.1 v' < 2) ↔
            (treeSubtreeCardIdx q.2.1 q.1.1.1 v' ≤ 1) := by omega
        cases vertexHasNextSibling q.2.1 q.1.1.1 v' <;>
          by_cases hk0 : q.1.2.2 = 0 <;>
          by_cases hvs : treeSubtreeCardIdx q.2.1 q.1.1.1 v' ≤ 1 <;>
          simp [hk0, hvs, hsv1]
      · simp [h3, htbd]

/-- **Streaming Euler-tour tree polynomial formula in deterministic logarithmic space**:
for every colored graph `(G, cs)`, root index `r < G.vertices.length`, and evaluation point
`a ≤ G.vertices.length`, the preorder arithmetic formula `treePolyFormula G cs r a` is computable
in deterministic logarithmic space (`ComputableInLogSpace`). -/
theorem treePolyFormula_guarded_computableInLogSpace :
    ComputableInLogSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) =>
        if p.1.1 < p.2.1.vertices.length ∧ p.1.2 ≤ p.2.1.vertices.length then
          treePolyFormula p.2.1 p.2.2 p.1.1 p.1.2
        else [])
      (encPair (encPair encNat encNat) encColoredGraph)
      (encList encFormulaNode) := by
  let encRA := encPair encNat encNat
  let encP := encPair encRA encColoredGraph
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hnC : ComputableInSpace (fun c : Graph × List ℕ => c.1.vertices.length)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.fst encGraph (encList encNat))).inSpace_of_length_log
      ⟨cv, fun c => by have := hcv c.1; have := hlogG c; nlinarith⟩
  have hn1C : ComputableInSpace (fun c : Graph × List ℕ => c.1.vertices.length + 1)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length :=
    budget_natSucc hnC
  have hPr : ComputableInLogSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) => decide (p.1.1 < p.2.1.vertices.length))
      encP encBool :=
    (natLt_bound_computableInLogSpace hnC).comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
  have hPa : ComputableInLogSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) => decide (p.1.2 < p.2.1.vertices.length + 1))
      encP encBool :=
    (natLt_bound_computableInLogSpace hn1C).comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
  let P : (ℕ × ℕ) × (Graph × List ℕ) → Bool := fun p =>
    decide (p.1.1 < p.2.1.vertices.length) && decide (p.1.2 < p.2.1.vertices.length + 1)
  have hP : ComputableInLogSpace P encP encBool :=
    (budget_and
      (hPr.inSpace_of_length_log ⟨1, fun _ => by simp⟩)
      (hPa.inSpace_of_length_log ⟨1, fun _ => by simp⟩)).computableInLogSpace
  let SubP := {p : (ℕ × ℕ) × (Graph × List ℕ) // P p = true}
  let encSubP : SubP ↪ List Bool := (Function.Embedding.subtype (fun p => P p = true)).trans encP
  have hlogG_subP (x : SubP) : Nat.log2 (encGraph x.1.2.1).length ≤ Nat.log2 (encSubP x).length :=
    (hlogG x.1.2).trans (nat_log2_mono (by
      change (encColoredGraph x.1.2).length ≤ (encP x.1).length
      simp only [encP, length_encPair]; omega))
  have hSubP_ra : ∀ x : SubP, (encRA x.1.1).length ≤
    (4 * cv + 8) * (Nat.log2 (encSubP x).length + 1) := by
    intro ⟨⟨⟨r, a⟩, ⟨G, cs⟩⟩, hx⟩
    have hx' : r < G.vertices.length ∧ a ≤ G.vertices.length := by
      simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨hx.1, by omega⟩
    have hr_len := (length_encNat_mono hx'.1.le).trans (hcv G)
    have ha_len := (length_encNat_mono hx'.2).trans (hcv G)
    have hlog1 := hlogG_subP ⟨⟨⟨r, a⟩, ⟨G, cs⟩⟩, hx⟩
    dsimp only [encRA]
    simp only [length_encPair]
    nlinarith
  have hmSub : ComputableInSpace (fun x : SubP => 2 * x.1.2.1.vertices.length + 1)
      encSubP encNat fun x => Nat.log2 (encSubP x).length := by
    have hnSub : ComputableInSpace (fun x : SubP => x.1.2.1.vertices.length)
        encSubP encNat fun x => Nat.log2 (encSubP x).length :=
      (hnC.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encRA encColoredGraph).restrict _)).inSpace_of_length_log
        ⟨cv, fun x => by
          have h1 := hcv x.1.2.1
          have h2 := hlogG_subP x
          dsimp only [encSubP, encP, Function.comp_apply] at h2 ⊢
          nlinarith⟩
    exact budget_natSucc (budget_natMul (budget_const 2) hnSub)
  let Q : ℕ × SubP → Bool := fun q => decide (q.1 < 2 * q.2.1.2.1.vertices.length + 1)
  have hQ : ComputableInLogSpace Q (encPair encNat encSubP) encBool :=
    natLt_bound_computableInLogSpace hmSub
  let SubQ := {q : ℕ × SubP // Q q = true}
  let encSubQ : SubQ ↪ List Bool :=
    (Function.Embedding.subtype (fun q => Q q = true)).trans (encPair encNat encSubP)
  have hstepLenSub : ComputableInSpace
      (fun y : SubQ => treePolyFormulaStepLen y.1.2.1.2.1 y.1.2.1.1.1 y.1.1)
      encSubQ encNat fun y => Nat.log2 (encSubQ y).length := by
    have hctx : ComputableInSpace
        (fun q : ℕ × SubP => treePolyFormulaStepLen q.2.1.2.1 q.2.1.1.1 q.1)
        (encPair encNat encSubP) encNat
        fun q => (encNat q.1).length + Nat.log2 (encSubP q.2).length :=
      (treePolyFormulaStepLen_inSpace.comp_logSpace_context
        (f := fun q : ℕ × SubP => ((q.2.1.1.1, q.1), q.2.1.2.1))
        (S := fun x => Nat.log2 (encSubP x).length)
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair
            ((ComputableInLogSpace.fst encNat encNat).comp'
              ((ComputableInLogSpace.fst encRA encColoredGraph).restrict _ |>.comp'
                (ComputableInLogSpace.snd _ _)))
            (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
            ((ComputableInLogSpace.snd encRA encColoredGraph).restrict _ |>.comp'
              (ComputableInLogSpace.snd _ _))))
        ⟨4 * cv + 12, fun q => by
          have hra := hSubP_ra q.2
          have hlog1 := hlogG_subP q.2
          dsimp only [encRA] at hra
          simp only [length_encPair] at hra ⊢
          nlinarith⟩
        (fun _ => le_rfl)).weaken ⟨4 * cv + 16, fun _ => by dsimp only; nlinarith⟩
    exact inSpace_restrict_of_encNat_le hmSub hctx (pred := fun q => Q q = true)
      fun q hq => length_encNat_mono (of_decide_eq_true hq).le
  have hstepSub : ComputableInLogSpace
      (fun y : SubQ =>
        treePolyFormulaStep y.1.2.1.2.1 y.1.2.1.2.2 y.1.2.1.1.1 y.1.2.1.1.2 y.1.1)
      encSubQ (encList encFormulaNode) := by
    let R : ℕ × SubQ → Bool :=
      fun z => decide (z.1 < treePolyFormulaStepLen z.2.1.2.1.2.1 z.2.1.2.1.1.1 z.2.1.1)
    have hR : ComputableInLogSpace R (encPair encNat encSubQ) encBool :=
      natLt_bound_computableInLogSpace hstepLenSub
    have hnodeCtx : ComputableInSpace
        (fun z : ℕ × SubQ =>
          treePolyFormulaStepNode z.2.1.2.1.2.1 z.2.1.2.1.2.2
            z.2.1.2.1.1.1 z.2.1.2.1.1.2 z.2.1.1 z.1)
        (encPair encNat encSubQ) encFormulaNode
        fun z => (encNat z.1).length + Nat.log2 (encSubQ z.2).length := by
      obtain ⟨cm, hcm⟩ := hmSub.length_le
      exact (treePolyFormulaStepNode_inSpace.comp_logSpace_context
        (f := fun z : ℕ × SubQ => ((z.2.1.2.1.1, (z.2.1.1, z.1)), z.2.1.2.1.2))
        (S := fun y => Nat.log2 (encSubQ y).length)
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair
            ((ComputableInLogSpace.fst encRA encColoredGraph).restrict _ |>.comp'
              ((ComputableInLogSpace.snd encNat encSubP).restrict _ |>.comp'
                (ComputableInLogSpace.snd _ _)))
            (ComputableInLogSpace.pair
              ((ComputableInLogSpace.fst encNat encSubP).restrict _ |>.comp'
                (ComputableInLogSpace.snd _ _))
              (ComputableInLogSpace.fst _ _)))
          ((ComputableInLogSpace.snd encRA encColoredGraph).restrict _ |>.comp'
            ((ComputableInLogSpace.snd encNat encSubP).restrict _ |>.comp'
              (ComputableInLogSpace.snd _ _))))
        ⟨8 * cv + 2 * cm + 24, fun z => by
          have hra := hSubP_ra z.2.1.2
          have ht_le : (encNat z.2.1.1).length ≤ cm * (Nat.log2 (encSubP z.2.1.2).length + 1) :=
            (length_encNat_mono (of_decide_eq_true z.2.2).le).trans (hcm z.2.1.2)
          have hlogSub : Nat.log2 (encSubP z.2.1.2).length ≤ Nat.log2 (encSubQ z.2).length :=
            nat_log2_mono (by
              change (encSubP z.2.1.2).length ≤ (encPair encNat encSubP z.2.1).length
              simp only [length_encPair]; omega)
          have hlogCol : Nat.log2 (encColoredGraph z.2.1.2.1.2).length ≤
              Nat.log2 (encSubP z.2.1.2).length :=
            nat_log2_mono (by
              change (encColoredGraph z.2.1.2.1.2).length ≤ (encP z.2.1.2.1).length
              simp only [encP, length_encPair]; omega)
          dsimp only [encRA] at hra
          simp only [length_encPair] at hra hlogCol ⊢
          nlinarith⟩
        (fun _ => le_rfl)).weaken ⟨8 * cv + 2 * cm + 28, fun _ => by dsimp only; nlinarith⟩
    have hnodeTrue : ComputableInLogSpace
        ((fun z : ℕ × SubQ =>
          treePolyFormulaStepNode z.2.1.2.1.2.1 z.2.1.2.1.2.2
            z.2.1.2.1.1.1 z.2.1.2.1.1.2 z.2.1.1 z.1) ∘ Subtype.val)
        ((Function.Embedding.subtype (fun z => R z = true)).trans (encPair encNat encSubQ))
        encFormulaNode :=
      (inSpace_restrict_of_encNat_le hstepLenSub hnodeCtx (pred := fun z => R z = true)
        fun z hz => length_encNat_mono (of_decide_eq_true hz).le).computableInLogSpace
    have hnode : ComputableInLogSpace
        (fun z : ℕ × SubQ =>
          if R z then
            treePolyFormulaStepNode z.2.1.2.1.2.1 z.2.1.2.1.2.2
              z.2.1.2.1.1.1 z.2.1.2.1.1.2 z.2.1.1 z.1
          else constNode 0)
        (encPair encNat encSubQ) encFormulaNode :=
      ComputableInLogSpace.ite_subtype hR hnodeTrue
        ((ComputableInLogSpace.const (constNode 0)).restrict _)
    refine (mapRange_computableInLogSpace hstepLenSub hnode).congr_fun fun y => ?_
    rw [treePolyFormulaStep_eq_map_range]
    refine List.map_congr_left fun k hk => ?_
    have hRt : R (k, y) = true := decide_eq_true (List.mem_range.mp hk)
    simp [hRt]
  have hstepGuarded : ComputableInLogSpace
      (fun q : ℕ × SubP =>
        if Q q then treePolyFormulaStep q.2.1.2.1 q.2.1.2.2 q.2.1.1.1 q.2.1.1.2 q.1 else [])
      (encPair encNat encSubP) (encList encFormulaNode) :=
    ComputableInLogSpace.ite_subtype hQ hstepSub ((ComputableInLogSpace.const []).restrict _)
  have htrue : ComputableInLogSpace
      ((fun p : (ℕ × ℕ) × (Graph × List ℕ) => treePolyFormula p.2.1 p.2.2 p.1.1 p.1.2) ∘
        Subtype.val) encSubP (encList encFormulaNode) := by
    refine (flatMapRange_list_computableInLogSpace hmSub hstepGuarded).congr_fun fun x => ?_
    dsimp only [Function.comp_apply]
    rw [treePolyFormula_eq]
    refine List.flatMap_congr fun t ht => ?_
    have hQt : Q (t, x) = true := decide_eq_true (List.mem_range.mp ht)
    simp [hQt]
  refine (ComputableInLogSpace.ite_subtype hP htrue
    ((ComputableInLogSpace.const []).restrict _)).congr_fun fun p => ?_
  by_cases h : p.1.1 < p.2.1.vertices.length ∧ p.1.2 ≤ p.2.1.vertices.length
  · have hPtrue : P p = true := by
      simp only [P, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h.1, by omega⟩
    simp [h, hPtrue]
  · have hPfalse : P p = false := by
      simp only [P, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : p.1.1 < p.2.1.vertices.length
      · right; omega
      · left; exact h1
    simp [h, hPfalse]

end Papers.arxiv_2408_10338
