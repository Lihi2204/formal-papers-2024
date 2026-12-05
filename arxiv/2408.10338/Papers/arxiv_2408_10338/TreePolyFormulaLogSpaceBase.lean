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

public import Papers.arxiv_2408_10338.TreeEulerLogSpace
public import Papers.arxiv_2408_10338.TreePolyFormulaDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# LogSpace Subroutines for Tree Polynomial Formula Sizes and Euler-Tour Offsets (§3–§4)

This module proves deterministic logarithmic-space (`O(|args| + log |G|)`) bounds for the
combinatorial size and offset subroutines of `TreePolyFormulaDefs`:
`vertexHasNextSibling_inSpace`, `vertexEmitCount_inSpace`, `subtreeFormulaSize_inSpace`,
`remSiblingsFormulaSize_inSpace`, `tourEmitLenAtEdge_inSpace`, and `eulerTourOffsetCap_inSpace`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

private theorem budget_and {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

private theorem treeEdgeTourLen_go_le (G : Graph) (i j : ℕ) :
    ∀ fuel acc e, treeEdgeTourLen.go G i j fuel acc e ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro acc e; simp [treeEdgeTourLen_go_zero]
  | succ fuel ih =>
    intro acc e
    simp only [treeEdgeTourLen_go_succ]
    split_ifs
    · omega
    · have := ih (acc + 1) (eulerStep G e); omega

/-- The Euler-tour subtree cardinality index is bounded by `G.vertices.length`. -/
theorem treeSubtreeCardIdx_le (G : Graph) (r v : ℕ) :
    treeSubtreeCardIdx G r v ≤ G.vertices.length := by
  rw [treeSubtreeCardIdx_eq]
  split_ifs
  · exact List.countP_le_length.trans (by simp)
  · have h := treeEdgeTourLen_go_le G (treeParentIdx G r v) v (2 * G.vertices.length) 0
      (treeParentIdx G r v, v)
    change (treeEdgeTourLen.go G _ _ _ _ _ + 1) / 2 ≤ _
    omega

private theorem vertexEmitCount_le (G : Graph) (r v : ℕ) :
    vertexEmitCount G r v ≤ 2 * G.vertices.length + 7 := by
  rw [vertexEmitCount_eq]
  have h := treeSubtreeCardIdx_le G r v
  dsimp only
  split_ifs <;> omega

private theorem subtreeFormulaSize_le (G : Graph) (r v : ℕ) :
    subtreeFormulaSize G r v ≤ G.vertices.length * (2 * G.vertices.length + 7) := by
  rw [subtreeFormulaSize_eq]
  have hsum : ∀ l : List ℕ,
      (l.map fun w => if treeIsInSubtreeIdx G r v w then vertexEmitCount G r w else 0).sum ≤
        l.length * (2 * G.vertices.length + 7) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 : (if treeIsInSubtreeIdx G r v x then vertexEmitCount G r x else 0) ≤
          2 * G.vertices.length + 7 := by
        split_ifs
        · exact vertexEmitCount_le G r x
        · omega
      omega
  have h1 := hsum (List.range G.vertices.length)
  simp only [List.length_range] at h1
  dsimp only
  split_ifs <;> omega

private theorem graphNextCyclicNeighbor_le (G : Graph) (prev cur : ℕ) :
    graphNextCyclicNeighbor G prev cur ≤ G.vertices.length := by
  rw [graphNextCyclicNeighbor_eq]
  dsimp only
  split_ifs with hn
  · omega
  · have hpos : 0 < G.vertices.length := Nat.pos_of_ne_zero hn
    cases (List.range G.vertices.length).find? _ with
    | none => exact (Nat.mod_lt _ hpos).le
    | some _ => exact (Nat.mod_lt _ hpos).le

private theorem treeNextChildIdx_le {G : Graph} {r v c nxt : ℕ}
    (h : treeNextChildIdx G r v c = some nxt) : nxt ≤ G.vertices.length := by
  rw [treeNextChildIdx_eq] at h
  dsimp only at h
  split_ifs at h
  · injection h with h'; subst h'; exact graphNextCyclicNeighbor_le G c v
  · injection h with h'; subst h'; exact graphNextCyclicNeighbor_le G c v

private theorem encNat_len_mul_poly {x n : ℕ} (hx : x ≤ (n + 1) * (2 * n + 8) * (n + 1)) :
    (encNat x).length ≤ 3 * (encNat n).length + 12 := by
  have hn_lt : n < 2 ^ n.size := Nat.lt_size_self n
  have h1 : n + 1 < 2 ^ (n.size + 1) := by
    have : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have h2 : 2 * n + 8 < 2 ^ (n.size + 4) := by
    have : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    have h16 : 2 ^ (n.size + 4) = 16 * 2 ^ n.size := by
      rw [Nat.add_comm, pow_add]; norm_num
    omega
  have h12 : (n + 1) * (2 * n + 8) < 2 ^ (2 * n.size + 5) := by
    have hmul := Nat.mul_lt_mul'' h1 h2
    have hexp : 2 ^ (n.size + 1) * 2 ^ (n.size + 4) = 2 ^ (2 * n.size + 5) := by
      rw [← pow_add]; congr 1; omega
    omega
  have h123 : (n + 1) * (2 * n + 8) * (n + 1) < 2 ^ (3 * n.size + 12) := by
    have hmul := Nat.mul_lt_mul'' h12 h1
    have hexp : 2 ^ (2 * n.size + 5) * 2 ^ (n.size + 1) = 2 ^ (3 * n.size + 6) := by
      rw [← pow_add]; congr 1; omega
    have hle : 2 ^ (3 * n.size + 6) ≤ 2 ^ (3 * n.size + 12) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hxlt : x < 2 ^ (3 * n.size + 12) := lt_of_le_of_lt hx h123
  simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hxlt

/-- Testing `vertexHasNextSibling G r v` uses space `O(|(r, v)| + log |G|)`. -/
theorem vertexHasNextSibling_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => vertexHasNextSibling p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encBool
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
  have hv : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [S]; simp only [length_encPair]; omega⟩
  have hne : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => decide (p.1.2 ≠ p.1.1))
      encP encBool S :=
    (budget_finite (encC := encBool) Bool.not (budget_natEq hv hr)).of_enc_eq fun p => by
      by_cases h : p.1.2 = p.1.1 <;> simp [h]
  have hnxt : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph => treeNextChildIdx p.2 p.1.1 (treeParentIdx p.2 p.1.1 p.1.2) p.1.2)
      encP (encOption encNat) S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod (budget_prod hr treeParentIdx_inSpace) hv)
      ((treeNextChildIdx_inSpace.comp_logSpace_context
        (f := fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × Graph) => (q.1, q.2.2))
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
  exact budget_and hne (budget_optionIsSome hnxt)

/-- Computing `vertexEmitCount G r v` uses space `O(|(r, v)| + log |G|)`. -/
theorem vertexEmitCount_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => vertexEmitCount p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  have hs := treeSubtreeCardIdx_inSpace
  have hown := budget_ite (budget_natLt hs (budget_const 2)) (budget_const 3)
    (budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 6))
  refine (budget_ite vertexHasNextSibling_inSpace (budget_natSucc hown) hown).of_enc_eq fun p => ?_
  rw [vertexEmitCount_eq]
  dsimp only
  have hle : (treeSubtreeCardIdx p.2 p.1.1 p.1.2 < 2) ↔
      (treeSubtreeCardIdx p.2 p.1.1 p.1.2 ≤ 1) := by omega
  by_cases hs1 : treeSubtreeCardIdx p.2 p.1.1 p.1.2 ≤ 1 <;>
    cases vertexHasNextSibling p.2 p.1.1 p.1.2 <;> simp [hs1, hle]

private def subtreeSizeLoopStep (q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph)) : Option (ℕ × ℕ) :=
  if q.1.1 < q.2.2.vertices.length then
    let add := if treeIsInSubtreeIdx q.2.2 q.2.1.1 q.2.1.2 q.1.1 then
      vertexEmitCount q.2.2 q.2.1.1 q.1.1 else 0
    some (q.1.1 + 1, q.1.2 + add)
  else none

private theorem subtreeSizeLoopStep_inSpace :
    ComputableInSpace subtreeSizeLoopStep
      (encPair (encPair encNat encNat) (encPair (encPair encNat encNat) encGraph))
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length +
        ((encPair encNat encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) := by
  let encP := encPair (encPair encNat encNat) encGraph
  let encR := encPair encNat encNat
  let S : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) → ℕ :=
    fun q => (encR q.1).length + ((encR q.2.1).length + Nat.log2 (encGraph q.2.2).length)
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogQ : (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => Nat.log2 (encPair encR encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encR encP q
      have h2 := log2_encPair_le encR encGraph q.2
      dsimp only [encP, encR, S] at h1 h2 ⊢; omega⟩
  have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => q.1)
      (encPair encR encP) encR S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hj := fst' hreg
  have hacc := snd' hreg
  have hn : ComputableInSpace (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => q.2.2.vertices.length)
      (encPair encR encP) encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S]; nlinarith⟩
  have hinSub : ComputableInSpace
      (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => treeIsInSubtreeIdx q.2.2 q.2.1.1 q.2.1.2 q.1.1)
      (encPair encR encP) encBool S :=
    (treeIsInSubtreeIdx_inSpace.comp_logSpace_context
      (f := fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => ((q.2.1, q.1.1), q.2.2))
      (S := fun p => 2 * ((encR p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encR encGraph).comp' (ComputableInLogSpace.snd _ _))
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _)))
        ((ComputableInLogSpace.snd encR encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encR]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encR encGraph p; dsimp only [encP, encR] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encR, S]; omega⟩
  have hemit : ComputableInSpace
      (fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => vertexEmitCount q.2.2 q.2.1.1 q.1.1)
      (encPair encR encP) encNat S :=
    (vertexEmitCount_inSpace.comp_logSpace_context
      (f := fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => ((q.2.1.1, q.1.1), q.2.2))
      (S := fun p => 2 * ((encR p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp'
            ((ComputableInLogSpace.fst encR encGraph).comp' (ComputableInLogSpace.snd _ _)))
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _)))
        ((ComputableInLogSpace.snd encR encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encR]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encR encGraph p; dsimp only [encP, encR] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encR, S]; omega⟩
  refine (budget_ite (budget_natLt hj hn)
    (budget_optionSome
      (budget_prod (budget_natSucc hj)
        (budget_natAdd hacc (budget_ite hinSub hemit (budget_const 0)))))
    (budget_const (encB := encOption encR) none)).of_enc_eq fun q => ?_
  unfold subtreeSizeLoopStep
  by_cases h : q.1.1 < q.2.2.vertices.length <;> simp [h]

/-- Computing `subtreeFormulaSize G r v` uses space `O(|(r, v)| + log |G|)`. -/
theorem subtreeFormulaSize_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => subtreeFormulaSize p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair (encPair encNat encNat) encGraph
  let encR := encPair encNat encNat
  let S : (ℕ × ℕ) × Graph → ℕ := fun p => (encR p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let tr (p : (ℕ × ℕ) × Graph) (j : ℕ) : ℕ × ℕ :=
    (j, ((List.range j).map fun w =>
      if treeIsInSubtreeIdx p.2 p.1.1 p.1.2 w then vertexEmitCount p.2 p.1.1 w else 0).sum)
  have hinit : ComputableInSpace (fun _ : (ℕ × ℕ) × Graph => ((0, 0) : ℕ × ℕ)) encP encR S :=
    budget_const (encB := encR) (0, 0)
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encR) (S := S)
    tr (fun p => p.2.vertices.length) hinit subtreeSizeLoopStep_inSpace
    (fun _ => rfl)
    (fun p j hj => by
      dsimp only [tr]
      unfold subtreeSizeLoopStep
      simp only [hj, ↓reduceIte, List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero])
    (fun p => by dsimp only [tr]; unfold subtreeSizeLoopStep; simp)
    (B := fun p => (12 * cv + 40) * (S p + 1))
    (fun p j hj => by
      dsimp only [tr]
      have hacc_le : ((List.range j).map fun w =>
          if treeIsInSubtreeIdx p.2 p.1.1 p.1.2 w then vertexEmitCount p.2 p.1.1 w else 0).sum ≤
          (p.2.vertices.length + 1) * (2 * p.2.vertices.length + 8) *
            (p.2.vertices.length + 1) := by
        have hstep : ∀ k, ((List.range k).map fun w =>
            if treeIsInSubtreeIdx p.2 p.1.1 p.1.2 w then vertexEmitCount p.2 p.1.1 w else 0).sum ≤
            k * (2 * p.2.vertices.length + 7) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_mul, Nat.one_mul]
            have h1 : (if treeIsInSubtreeIdx p.2 p.1.1 p.1.2 k then
                vertexEmitCount p.2 p.1.1 k else 0) ≤ 2 * p.2.vertices.length + 7 := by
              split_ifs
              · exact vertexEmitCount_le p.2 p.1.1 k
              · omega
            omega
        have hk := (hstep j).trans (Nat.mul_le_mul_right _ hj)
        have h1 : p.2.vertices.length * (2 * p.2.vertices.length + 7) ≤
            (p.2.vertices.length + 1) * (2 * p.2.vertices.length + 8) := by nlinarith
        exact hk.trans (h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      have h1 := (length_encNat_mono hj).trans (hcv p.2)
      have h2 := encNat_len_mul_poly hacc_le
      have h3 := hcv p.2
      dsimp only [encR, S]
      simp only [length_encPair]
      nlinarith)
  have htot : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph =>
        ((List.range p.2.vertices.length).map fun w =>
          if treeIsInSubtreeIdx p.2 p.1.1 p.1.2 w then vertexEmitCount p.2 p.1.1 w else 0).sum)
      encP encNat S :=
    (snd' hloop).weaken ⟨12 * cv + 46, fun p => by
      have hlog := log2_encPair_le encR encGraph p
      dsimp only [encP, encR, S] at hlog ⊢; nlinarith⟩
  exact (budget_ite vertexHasNextSibling_inSpace (budget_natPred htot) htot).of_enc_eq fun p => by
    rw [subtreeFormulaSize_eq]

private def remSibLoopStep (q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph)) :
    Option ((ℕ × ℕ) × (ℕ × Bool)) :=
  if q.1.2.2 then none
  else if 0 < q.1.1.1 then
    let sz := subtreeFormulaSize q.2.2 q.2.1.1.1 q.1.2.1
    match treeNextChildIdx q.2.2 q.2.1.1.1 q.2.1.1.2 q.1.2.1 with
    | none => some ((0, q.1.1.2 + sz), (q.1.2.1, true))
    | some nxt => some ((q.1.1.1 - 1, q.1.1.2 + 1 + sz), (nxt, false))
  else none

private theorem remSibLoopStep_inSpace :
    ComputableInSpace remSibLoopStep
      (encPair (encPair (encPair encNat encNat) (encPair encNat encBool))
        (encPair (encPair (encPair encNat encNat) encNat) encGraph))
      (encOption (encPair (encPair encNat encNat) (encPair encNat encBool)))
      fun q => (encPair (encPair encNat encNat) (encPair encNat encBool) q.1).length +
        ((encPair (encPair encNat encNat) encNat q.2.1).length +
          Nat.log2 (encGraph q.2.2).length) := by
  let encT := encPair (encPair encNat encNat) encNat
  let encP := encPair encT encGraph
  let encSt := encPair (encPair encNat encNat) (encPair encNat encBool)
  let S : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) → ℕ :=
    fun q => (encSt q.1).length + ((encT q.2.1).length + Nat.log2 (encGraph q.2.2).length)
  have hlogQ : (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) =>
      Nat.log2 (encPair encSt encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encSt encP q
      have h2 := log2_encPair_le encT encGraph q.2
      dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hreg : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) => q.1)
      (encPair encSt encP) encSt S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hfuel := fst' (fst' hreg)
  have hacc := snd' (fst' hreg)
  have hcur := fst' (snd' hreg)
  have hdone := snd' (snd' hreg)
  have hsz : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) =>
        subtreeFormulaSize q.2.2 q.2.1.1.1 q.1.2.1)
      (encPair encSt encP) encNat S :=
    (subtreeFormulaSize_inSpace.comp_logSpace_context
      (f := fun q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) =>
        ((q.2.1.1.1, q.1.2.1), q.2.2))
      (S := fun p => 2 * ((encT p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp'
              ((ComputableInLogSpace.fst encT encGraph).comp' (ComputableInLogSpace.snd _ _))))
          ((ComputableInLogSpace.fst encNat encBool).comp'
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))))
        ((ComputableInLogSpace.snd encT encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encSt, encT]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encSt, S]; omega⟩
  have hnxtOpt : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) =>
        treeNextChildIdx q.2.2 q.2.1.1.1 q.2.1.1.2 q.1.2.1)
      (encPair encSt encP) (encOption encNat) S :=
    (treeNextChildIdx_inSpace.comp_logSpace_context
      (f := fun q : ((ℕ × ℕ) × (ℕ × Bool)) × (((ℕ × ℕ) × ℕ) × Graph) =>
        ((q.2.1.1, q.1.2.1), q.2.2))
      (S := fun p => 2 * ((encT p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst _ encNat).comp'
            ((ComputableInLogSpace.fst encT encGraph).comp' (ComputableInLogSpace.snd _ _)))
          ((ComputableInLogSpace.fst encNat encBool).comp'
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))))
        ((ComputableInLogSpace.snd encT encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encSt, encT]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encSt, S]; omega⟩
  refine (budget_ite hdone (budget_const (encB := encOption encSt) none)
    (budget_ite (budget_natLt (budget_const 0) hfuel)
      (budget_ite (budget_optionIsSome hnxtOpt)
        (budget_optionSome
          (budget_prod
            (budget_prod (budget_natPred hfuel) (budget_natAdd (budget_natSucc hacc) hsz))
            (budget_prod (budget_optionGetD 0 hnxtOpt) (budget_const (encB := encBool) false))))
        (budget_optionSome
          (budget_prod
            (budget_prod (budget_const 0) (budget_natAdd hacc hsz))
            (budget_prod hcur (budget_const (encB := encBool) true)))))
      (budget_const (encB := encOption encSt) none))).of_enc_eq fun q => ?_
  unfold remSibLoopStep
  cases q.1.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hf : 0 < q.1.1.1
    · simp only [hf, decide_true, ↓reduceIte]
      cases treeNextChildIdx q.2.2 q.2.1.1.1 q.2.1.1.2 q.1.2.1 <;> simp [encSt]
    · simp [hf]
  · simp

/-- Computing `remSiblingsFormulaSize G r par v` uses space `O(|(r, par, v)| + log |G|)`. -/
theorem remSiblingsFormulaSize_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => remSiblingsFormulaSize p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encNat
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat encNat) encNat
  let encP := encPair encT encGraph
  let encSt := encPair (encPair encNat encNat) (encPair encNat encBool)
  let S : ((ℕ × ℕ) × ℕ) × Graph → ℕ := fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP : (fun p : ((ℕ × ℕ) × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S] at *; omega⟩
  have hn : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.2.vertices.length)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩
  have hv : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.2) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hinit : ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => ((p.2.vertices.length, 0), (p.1.2, false)))
      encP encSt S :=
    budget_prod (budget_prod hn (budget_const 0)) (budget_prod hv (budget_const (encB :=
      encBool) false))
  have htraj : ∀ p : ((ℕ × ℕ) × ℕ) × Graph,
      ∃ (N : ℕ) (tr : ℕ → (ℕ × ℕ) × (ℕ × Bool)),
        tr 0 = ((p.2.vertices.length, 0), (p.1.2, false)) ∧
        (∀ j < N, remSibLoopStep (tr j, p) = some (tr (j + 1))) ∧
        remSibLoopStep (tr N, p) = none ∧
        (tr N).1.2 = remSiblingsFormulaSize p.2 p.1.1.1 p.1.1.2 p.1.2 ∧
        (∀ j ≤ N, (encSt (tr j)).length + S p ≤ (24 * cv + 80) * (S p + 1)) := by
    intro ⟨⟨⟨r, par⟩, v⟩, G⟩
    set M := G.vertices.length * (2 * G.vertices.length + 7) + 1
    have hgo : ∀ fuel acc cur,
        fuel ≤ G.vertices.length →
        acc ≤ (G.vertices.length - fuel) * M →
        cur ≤ max v G.vertices.length →
        ∃ (N : ℕ) (tr : ℕ → (ℕ × ℕ) × (ℕ × Bool)),
          tr 0 = ((fuel, acc), (cur, false)) ∧
          (∀ j < N, remSibLoopStep (tr j, (((r, par), v), G)) = some (tr (j + 1))) ∧
          remSibLoopStep (tr N, (((r, par), v), G)) = none ∧
          (tr N).1.2 = remSiblingsFormulaSize.go G r par fuel acc cur ∧
          (∀ j ≤ N, (tr j).1.1 ≤ G.vertices.length ∧
            (tr j).1.2 ≤ (G.vertices.length + 1) * M ∧
            (tr j).2.1 ≤ max v G.vertices.length) := by
      intro fuel
      induction fuel with
      | zero =>
        intro acc cur hf ha hc
        refine ⟨0, fun _ => ((0, acc), (cur, false)), rfl, fun _ h => by omega,
          by simp [remSibLoopStep], by simp [remSiblingsFormulaSize_go_zero],
          fun _ _ => ⟨by dsimp only; omega,
            by dsimp only; exact ha.trans (Nat.mul_le_mul_right M (by omega)), hc⟩⟩
      | succ fuel ih =>
        intro acc cur hf ha hc
        rw [remSiblingsFormulaSize_go_succ]
        have hsz_le : subtreeFormulaSize G r cur ≤ M - 1 := by
          have := subtreeFormulaSize_le G r cur; omega
        cases hnx : treeNextChildIdx G r par cur with
        | none =>
          let tr (j : ℕ) := if j = 0 then ((fuel + 1, acc), (cur, false))
            else ((0, acc + subtreeFormulaSize G r cur), (cur, true))
          refine ⟨1, tr, rfl, ?_, by simp [tr, remSibLoopStep], by simp [tr], ?_⟩
          · intro j hj
            obtain rfl : j = 0 := by omega
            simp [tr, remSibLoopStep, hnx]
          · intro j hj
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
            · simp only [tr, ↓reduceIte]
              exact ⟨hf, ha.trans (Nat.mul_le_mul_right M (by omega)), hc⟩
            · simp only [tr, Nat.one_ne_zero, ↓reduceIte]
              refine ⟨by omega, ?_, hc⟩
              have hmul : (G.vertices.length - (fuel + 1)) * M + M ≤
                  (G.vertices.length + 1) * M := by
                calc (G.vertices.length - (fuel + 1)) * M + M
                    = (G.vertices.length - (fuel + 1) + 1) * M := (Nat.succ_mul _ _).symm
                  _ ≤ (G.vertices.length + 1) * M := Nat.mul_le_mul_right M (by omega)
              omega
        | some nxt =>
          have hnxt_le : nxt ≤ max v G.vertices.length :=
            (treeNextChildIdx_le hnx).trans (le_max_right _ _)
          have ha' : acc + 1 + subtreeFormulaSize G r cur ≤ (G.vertices.length - fuel) * M := by
            have hsub : G.vertices.length - fuel = G.vertices.length - (fuel + 1) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            omega
          obtain ⟨N', tr', h0', hst', hstop', hval', hbd'⟩ :=
            ih (acc + 1 + subtreeFormulaSize G r cur) nxt (by omega) ha' hnxt_le
          let tr (j : ℕ) := if j = 0 then ((fuel + 1, acc), (cur, false)) else tr' (j - 1)
          refine ⟨N' + 1, tr, rfl, ?_, ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · simp [tr, remSibLoopStep, hnx, h0']
            · simp only [tr, hjpos.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hj1 : j - 1 + 1 = j := by omega
              exact hj1 ▸ hst' (j - 1) (by omega)
          · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hstop'
          · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hval'
          · intro j hj
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · simp only [tr, ↓reduceIte]
              exact ⟨hf, ha.trans (Nat.mul_le_mul_right M (by omega)), hc⟩
            · simp only [tr, hjpos.ne', ↓reduceIte]; exact hbd' (j - 1) (by omega)
    obtain ⟨N, tr, h0, hst, hstop, hval, hbd⟩ :=
      hgo G.vertices.length 0 v le_rfl (by simp) (le_max_left _ _)
    refine ⟨N, tr, h0, hst, hstop, hval, fun j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hbd j hj
    have hacc_poly : (tr j).1.2 ≤ (G.vertices.length + 1) * (2 * G.vertices.length + 8) *
        (G.vertices.length + 1) := by
      have hM : M ≤ (2 * G.vertices.length + 8) * (G.vertices.length + 1) := by
        dsimp only [M]; nlinarith
      exact h2.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hM)
    have hb1 := (length_encNat_mono h1).trans (hcv G)
    have hb2 := encNat_len_mul_poly hacc_poly
    have hb3 : (encNat (tr j).2.1).length ≤
      (encNat v).length + (encNat G.vertices.length).length := by
      rcases le_total v G.vertices.length with hle | hge
      · rw [max_eq_right hle] at h3; exact (length_encNat_mono h3).trans (by omega)
      · rw [max_eq_left hge] at h3; exact (length_encNat_mono h3).trans (by omega)
    have hgv := hcv G
    have hbool : (encBool (tr j).2.2).length = 1 := by simp
    dsimp only [encSt, S, encT]
    simp only [length_encPair, hbool]
    nlinarith
  choose N tr h0 hst hstop hval hbd using htraj
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encSt) (S := S)
    tr N hinit remSibLoopStep_inSpace h0 hst hstop
    (B := fun p => (24 * cv + 80) * (S p + 1)) hbd
  exact ((snd' (fst' hloop)).of_enc_eq fun p => congrArg encNat (hval p).symm).weaken
    ⟨24 * cv + 90, fun p => by
      have := log2_encPair_le encT encGraph p; dsimp only [encP, S] at *; nlinarith⟩

/-- Computing `tourEmitLenAtEdge G r e` uses space `O(|(r, e)| + log |G|)`. -/
theorem tourEmitLenAtEdge_inSpace :
    ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × Graph => tourEmitLenAtEdge p.2 p.1.1 p.1.2)
      (encPair (encPair encNat (encPair encNat encNat)) encGraph) encNat
      fun p => (encPair encNat (encPair encNat encNat) p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair encNat (encPair encNat encNat)
  let encP := encPair encT encGraph
  let S : (ℕ × (ℕ × ℕ)) × Graph → ℕ := fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : (ℕ × (ℕ × ℕ)) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S] at *; omega⟩
  have hr : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × Graph => p.1.1) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat _).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have he1 : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × Graph => p.1.2.1) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.snd encNat _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have he2 : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × Graph => p.1.2.2) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.snd encNat _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hpar : ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × Graph => treeParentIdx p.2 p.1.1 p.1.2.2) encP encNat S :=
    (treeParentIdx_inSpace.comp_logSpace_context
      (f := fun p : (ℕ × (ℕ × ℕ)) × Graph => ((p.1.1, p.1.2.2), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat _).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.snd encNat _).comp' (ComputableInLogSpace.fst _ _))))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT, S]; omega⟩
  have hemit : ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × Graph => vertexEmitCount p.2 p.1.1 p.1.2.2) encP encNat S :=
    (vertexEmitCount_inSpace.comp_logSpace_context
      (f := fun p : (ℕ × (ℕ × ℕ)) × Graph => ((p.1.1, p.1.2.2), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat _).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.snd encNat _).comp' (ComputableInLogSpace.fst _ _))))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT, S]; omega⟩
  have hne : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × Graph => decide (p.1.2.2 ≠ p.1.1))
      encP encBool S :=
    (budget_finite (encC := encBool) Bool.not (budget_natEq he2 hr)).of_enc_eq fun p => by
      by_cases h : p.1.2.2 = p.1.1 <;> simp [h]
  refine (budget_ite (budget_and hne (budget_natEq he1 hpar)) hemit (budget_const 0)).of_enc_eq
    fun p => ?_
  rw [tourEmitLenAtEdge_eq]
  by_cases h1 : p.1.2.2 ≠ p.1.1 <;> by_cases h2 : p.1.2.1 = treeParentIdx p.2 p.1.1 p.1.2.2 <;>
    simp [h1, h2]

/-- Capped Euler-tour offset computation (`k` capped at `2 * G.vertices.length`). -/
@[expose]
def eulerTourOffsetCap (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ k : ℕ) : (ℕ × ℕ) × ℕ :=
  eulerTourOffset G r e₀ off₀ (min k (2 * G.vertices.length))

/-- Expansion of `eulerTourOffsetCap G r e₀ off₀ k`. -/
theorem eulerTourOffsetCap_eq (G : Graph) (r : ℕ) (e₀ : ℕ × ℕ) (off₀ k : ℕ) :
    eulerTourOffsetCap G r e₀ off₀ k =
      eulerTourOffset G r e₀ off₀ (min k (2 * G.vertices.length)) := by
  rfl

private def eulerOffStep (q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph)) :
    Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if 0 < q.1.1.1 then
    some ((q.1.1.1 - 1, q.1.1.2 + tourEmitLenAtEdge q.2.2 q.2.1 q.1.2), eulerStep q.2.2 q.1.2)
  else none

private theorem eulerOffStep_inSpace :
    ComputableInSpace eulerOffStep
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encPair encNat encGraph))
      (encOption (encPair (encPair encNat encNat) (encPair encNat encNat)))
      fun q => (encPair (encPair encNat encNat) (encPair encNat encNat) q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) := by
  let encSt := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encP := encPair encNat encGraph
  let S : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) → ℕ :=
    fun q => (encSt q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length)
  have hlogQ : (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) =>
      Nat.log2 (encPair encSt encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encSt encP q
      have h2 := log2_encPair_le encNat encGraph q.2
      dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hreg : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) => q.1)
      (encPair encSt encP) encSt S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hrem := fst' (fst' hreg)
  have hoff := snd' (fst' hreg)
  have hadd : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) => tourEmitLenAtEdge q.2.2 q.2.1 q.1.2)
      (encPair encSt encP) encNat S :=
    (tourEmitLenAtEdge_inSpace.comp_logSpace_context
      (f := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) => ((q.2.1, q.1.2), q.2.2))
      (S := fun p => 2 * ((encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _))
          ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _)))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encSt]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encSt, S]; omega⟩
  have hnxt : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) => eulerStep q.2.2 q.1.2)
      (encPair encSt encP) (encPair encNat encNat) S :=
    (eulerStep_inSpace.comp_logSpace_context
      (f := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Graph) => (q.1.2, q.2.2))
      (S := fun p => 2 * ((encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encSt]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encSt, S]; omega⟩
  refine (budget_ite (budget_natLt (budget_const 0) hrem)
    (budget_optionSome
      (budget_prod (budget_prod (budget_natPred hrem) (budget_natAdd hoff hadd)) hnxt))
    (budget_const (encB := encOption encSt) none)).of_enc_eq fun q => ?_
  unfold eulerOffStep
  by_cases h : 0 < q.1.1.1 <;> simp [h]

/-- Computing `eulerTourOffsetCap G r e₀ off₀ k` uses space `O(|(r, e₀, off₀, k)| + log |G|)`. -/
theorem eulerTourOffsetCap_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph =>
        eulerTourOffsetCap p.2 p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2)
      (encPair (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat)) encGraph)
      (encPair (encPair encNat encNat) encNat)
      fun p => (encPair (encPair encNat (encPair encNat encNat))
        (encPair encNat encNat) p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat)
  let encP := encPair encT encGraph
  let encSt := encPair (encPair encNat encNat) (encPair encNat encNat)
  let S : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph → ℕ :=
    fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP : (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S] at *; omega⟩
  have h2n : ComputableInSpace
      (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph => 2 * p.2.vertices.length) encP encNat S :=
    budget_natMul (budget_const 2) (computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩)
  have hk : ComputableInSpace (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph => p.1.2.2)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hoff0 : ComputableInSpace (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph => p.1.2.1)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have he0 : ComputableInSpace (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph => p.1.1.2)
      encP (encPair encNat encNat) S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat _).comp'
        ((ComputableInLogSpace.fst _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hmin : ComputableInSpace
      (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph => min p.1.2.2 (2 * p.2.vertices.length))
      encP encNat S :=
    (budget_ite (budget_natLt hk h2n) hk h2n).of_enc_eq fun p => by
      by_cases h : p.1.2.2 < 2 * p.2.vertices.length
      · simp [h, Nat.min_eq_left h.le]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
  have hinit : ComputableInSpace
      (fun p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph =>
        ((min p.1.2.2 (2 * p.2.vertices.length), p.1.2.1), p.1.1.2)) encP encSt S :=
    budget_prod (budget_prod hmin hoff0) he0
  have hstepP : ComputableInSpace
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph) =>
        eulerOffStep (q.1, (q.2.1.1.1, q.2.2)))
      (encPair encSt encP) (encOption encSt) fun q => (encSt q.1).length + S q.2 :=
    (eulerOffStep_inSpace.comp_logSpace_context
      (f := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph) =>
        (q.1, (q.2.1.1.1, q.2.2)))
      (S := fun p => 2 * S p + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat _).comp'
            ((ComputableInLogSpace.fst _ _).comp'
              ((ComputableInLogSpace.fst encT encGraph).comp' (ComputableInLogSpace.snd _ _))))
          ((ComputableInLogSpace.snd encT encGraph).comp' (ComputableInLogSpace.snd _ _))))
      ⟨2, fun q => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S] at *; omega)
    ).weaken ⟨6, fun _ => by dsimp only [encSt, S]; omega⟩
  let nsteps (p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph) : ℕ := min p.1.2.2 (2 * p.2.vertices.length)
  let tr (p : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × Graph) (j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
    let st := eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 j
    ((nsteps p - j, st.2), st.1)
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encSt) (S := S)
    tr nsteps hinit hstepP
    (fun p => by simp [tr, nsteps, eulerTourOffset_zero])
    (fun p j hj => by
      dsimp only [tr, eulerOffStep]
      have hpos : 0 < nsteps p - j := by omega
      have hsub : nsteps p - (j + 1) = nsteps p - j - 1 := by omega
      simp [hpos, hsub, eulerTourOffset_succ])
    (fun p => by simp [tr, eulerOffStep])
    (B := fun p => (20 * cv + 80) * (S p + 1))
    (fun p j hj => by
      dsimp only [tr]
      have hj2n : j ≤ 2 * p.2.vertices.length := hj.trans (Nat.min_le_right _ _)
      have hbd : ∀ k,
          (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 k).2 ≤
            p.1.2.1 + k * (2 * p.2.vertices.length + 7) ∧
          (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 k).1.1 ≤
            max p.1.1.2.1 (max p.1.1.2.2 p.2.vertices.length) ∧
          (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 k).1.2 ≤
            max p.1.1.2.1 (max p.1.1.2.2 p.2.vertices.length) := by
        intro k
        induction k with
        | zero => simp only [eulerTourOffset_zero]; exact ⟨by omega, le_max_left _ _, by omega⟩
        | succ k ih =>
          obtain ⟨ho, he1, he2⟩ := ih
          simp only [eulerTourOffset_succ]
          have ht : tourEmitLenAtEdge p.2 p.1.1.1
              (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 k).1 ≤ 2 * p.2.vertices.length + 7 := by
            rw [tourEmitLenAtEdge_eq]
            split_ifs
            · exact vertexEmitCount_le p.2 p.1.1.1 _
            · omega
          refine ⟨by nlinarith, he2, (graphNextCyclicNeighbor_le p.2 _ _).trans (by omega)⟩
      obtain ⟨ho, he1, he2⟩ := hbd j
      have hrem_le : nsteps p - j ≤ 2 * p.2.vertices.length :=
        (Nat.sub_le _ _).trans (Nat.min_le_right _ _)
      have hrem_len : (encNat (nsteps p - j)).length ≤ (encNat p.2.vertices.length).length + 1 := by
        have h2n_lt : 2 * p.2.vertices.length < 2 ^ (p.2.vertices.length.size + 1) := by
          have := Nat.lt_size_self p.2.vertices.length; rw [pow_succ']; omega
        have hlen2n : (encNat (2 * p.2.vertices.length)).length ≤
            (encNat p.2.vertices.length).length + 1 := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr h2n_lt
        exact (length_encNat_mono hrem_le).trans hlen2n
      have hoff_len : (encNat (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 j).2).length ≤
          (encNat p.1.2.1).length + 3 * (encNat p.2.vertices.length).length + 13 := by
        have hpoly_part : j * (2 * p.2.vertices.length + 7) ≤
            (p.2.vertices.length + 1) * (2 * p.2.vertices.length + 8) *
              (p.2.vertices.length + 1) := by
          have h1 : j * (2 * p.2.vertices.length + 7) ≤
              (2 * p.2.vertices.length) * (2 * p.2.vertices.length + 7) :=
            Nat.mul_le_mul_right _ hj2n
          have h2 : 2 * p.2.vertices.length ≤
              (p.2.vertices.length + 1) * (p.2.vertices.length + 1) := by nlinarith
          have h3 : (2 * p.2.vertices.length) * (2 * p.2.vertices.length + 7) ≤
              ((p.2.vertices.length + 1) * (p.2.vertices.length + 1)) *
                (2 * p.2.vertices.length + 8) :=
            Nat.mul_le_mul h2 (by omega)
          have h4 : ((p.2.vertices.length + 1) * (p.2.vertices.length + 1)) *
              (2 * p.2.vertices.length + 8) =
              (p.2.vertices.length + 1) * (2 * p.2.vertices.length + 8) *
                (p.2.vertices.length + 1) :=
            Nat.mul_right_comm (p.2.vertices.length + 1) (p.2.vertices.length + 1)
              (2 * p.2.vertices.length + 8)
          exact h1.trans (h3.trans h4.le)
        have hplen := encNat_len_mul_poly hpoly_part
        have hsum_le : (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 j).2 <
            2 ^ (max (encNat p.1.2.1).length (3 * (encNat p.2.vertices.length).length + 12) +
              1) := by
          have ha : p.1.2.1 < 2 ^ (encNat p.1.2.1).length := by
            simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.lt_size_self p.1.2.1
          have hb : j * (2 * p.2.vertices.length + 7) <
              2 ^ (3 * (encNat p.2.vertices.length).length + 12) := by
            have hlt := Nat.lt_size_self (j * (2 * p.2.vertices.length + 7))
            have hle : (j * (2 * p.2.vertices.length + 7)).size ≤
                3 * (encNat p.2.vertices.length).length + 12 := by
              simpa [encNat_apply, Nat.size_eq_bits_len] using hplen
            exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle)
          have hma : 2 ^ (encNat p.1.2.1).length ≤
              2 ^ max (encNat p.1.2.1).length (3 * (encNat p.2.vertices.length).length + 12) :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have hmb : 2 ^ (3 * (encNat p.2.vertices.length).length + 12) ≤
              2 ^ max (encNat p.1.2.1).length (3 * (encNat p.2.vertices.length).length + 12) :=
            Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          rw [pow_succ]; omega
        have hsz : (encNat (eulerTourOffset p.2 p.1.1.1 p.1.1.2 p.1.2.1 j).2).length ≤
            max (encNat p.1.2.1).length (3 * (encNat p.2.vertices.length).length + 12) + 1 := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hsum_le
        omega
      have hmax_len : (encNat (max p.1.1.2.1 (max p.1.1.2.2 p.2.vertices.length))).length ≤
          (encNat p.1.1.2.1).length + (encNat p.1.1.2.2).length +
            (encNat p.2.vertices.length).length := by
        rcases le_total p.1.1.2.2 p.2.vertices.length with h1 | h1 <;>
        rcases le_total p.1.1.2.1 (max p.1.1.2.2 p.2.vertices.length) with h2 | h2
        · rw [max_eq_right h2, max_eq_right h1]; omega
        · rw [max_eq_left h2]; omega
        · rw [max_eq_right h2, max_eq_left h1]; omega
        · rw [max_eq_left h2]; omega
      have hb1 := (length_encNat_mono he1).trans hmax_len
      have hb2 := (length_encNat_mono he2).trans hmax_len
      have hgv := hcv p.2
      dsimp only [encSt, S, encT]
      simp only [length_encPair]
      nlinarith)
  exact (budget_prod (snd' hloop) (snd' (fst' hloop))).weaken ⟨20 * cv + 90, fun p => by
    have := log2_encPair_le encT encGraph p; dsimp only [encP, S] at *; nlinarith⟩

end Papers.arxiv_2408_10338
