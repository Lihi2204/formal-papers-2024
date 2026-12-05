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

public import Papers.arxiv_2408_10338.TreeEulerCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# LogSpace Certificates for Euler-Tour Tree Navigation Primitives

This module certifies deterministic logarithmic-space computability (`ComputableInSpace` in work
space `O(log |G|)`) for all Euler-tour tree navigation primitives defined and specified in
`TreeEulerCore`: `graphNextCyclicNeighbor`, `eulerStep`, `treeEdgeTourContains`,
`treeEdgeTourLen`, `treeParentIdx`, `treeIsInSubtreeIdx`, `treeSubtreeCardIdx`, `treeIsChildIdx`,
and `treeNextChildIdx`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

private theorem budget_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

private theorem budget_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2) (budget_prod ha hb)

/-! ### Part 5: Deterministic Logarithmic-Space Complexity of Euler-Tour Primitives -/

private def nextCyclicNeighborStep (q : ℕ × ((ℕ × ℕ) × Graph)) : Option ℕ :=
  let n := q.2.2.vertices.length
  if q.1 < n then
    let c := (q.2.1.1 + q.1 + 1) % n
    if graphIsFirstVert q.2.2 c && graphAdjIdx q.2.2 q.2.1.2 c then none
    else some (q.1 + 1)
  else none

private theorem nextCyclicNeighborStep_inSpace :
    ComputableInSpace nextCyclicNeighborStep
      (encPair encNat (encPair (encPair encNat encNat) encGraph)) (encOption encNat)
      fun q => (encNat q.1).length +
        ((encPair encNat encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) := by
  let encP := encPair (encPair encNat encNat) encGraph
  let S : ℕ × ((ℕ × ℕ) × Graph) → ℕ :=
    fun q => (encNat q.1).length + ((encPair encNat encNat q.2.1).length +
      Nat.log2 (encGraph q.2.2).length)
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogQ : (fun q : ℕ × ((ℕ × ℕ) × Graph) => Nat.log2 (encPair encNat encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP q
      have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
      dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hk : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.1) (encPair encNat encP)
      encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hprev : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.1.1) (encPair encNat encP)
      encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
      ⟨1, fun q => by dsimp only [S]; simp only [length_encPair]; omega⟩
  have hcur : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.1.2) (encPair encNat encP)
      encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
      ⟨1, fun q => by dsimp only [S]; simp only [length_encPair]; omega⟩
  have hn : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.2.vertices.length)
      (encPair encNat encP) encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S]; nlinarith⟩
  have hc := budget_natMod (budget_natSucc (budget_natAdd hprev hk)) hn
  have hfirst : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) =>
        graphIsFirstVert q.2.2 ((q.2.1.1 + q.1 + 1) % q.2.2.vertices.length))
      (encPair encNat encP) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) hc
      ((graphIsFirstVert_inSpace.comp_logSpace_context
        (f := fun r : ℕ × (ℕ × ((ℕ × ℕ) × Graph)) => (r.1, r.2.2.2))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp'
            ((ComputableInLogSpace.snd encNat encP).comp' (ComputableInLogSpace.snd _ _))))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun q => by
          have h1 := log2_encPair_le encNat encP q
          have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
          dsimp only [encP, S] at h1 h2 ⊢; omega)).weaken ⟨4,
            fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have h1 := log2_encPair_le encNat encP q
        have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hadj : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) =>
        graphAdjIdx q.2.2 q.2.1.2 ((q.2.1.1 + q.1 + 1) % q.2.2.vertices.length))
      (encPair encNat encP) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod hcur hc)
      ((graphAdjIdx_inSpace.comp_logSpace_context
        (f := fun r : (ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × Graph)) => (r.1, r.2.2.2))
        (S := fun q => 2 * S q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp'
            ((ComputableInLogSpace.snd encNat encP).comp' (ComputableInLogSpace.snd _ _))))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun q => by
          have h1 := log2_encPair_le encNat encP q
          have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
          dsimp only [encP, S] at h1 h2 ⊢; omega)).weaken ⟨4,
            fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun q => by
        have h1 := log2_encPair_le encNat encP q
        have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  refine (budget_ite (budget_natLt hk hn)
    (budget_ite (budget_boolAnd hfirst hadj) (budget_const none)
      (budget_optionSome (budget_natSucc hk)))
    (budget_const none)).of_enc_eq fun q => ?_
  unfold nextCyclicNeighborStep
  by_cases h : q.1 < q.2.2.vertices.length <;> simp [h]

private theorem natPairGraph_log2_le :
    (fun p : (ℕ × ℕ) × Graph => Nat.log2 (encPair (encPair encNat encNat) encGraph p).length) ≼
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  ⟨4, fun p => by
    have := log2_encPair_le (encPair encNat encNat) encGraph p; dsimp only; omega⟩

private theorem natPairGraph_fst1_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.1)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  computableInLogSpace_to_inSpace
    ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
    natPairGraph_log2_le ⟨1, fun p => by dsimp only; simp only [length_encPair]; omega⟩

private theorem natPairGraph_snd1_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  computableInLogSpace_to_inSpace
    ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _))
    natPairGraph_log2_le ⟨1, fun p => by dsimp only; simp only [length_encPair]; omega⟩

private theorem natPairGraph_vertsLen_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  exact computableInLogSpace_to_inSpace
    (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _))
    natPairGraph_log2_le ⟨cv, fun p => by have := hcv p.2; dsimp only; nlinarith⟩

/-- Computing `graphNextCyclicNeighbor G prev cur` uses space `O(|(prev, cur)| + log |G|)`. -/
theorem graphNextCyclicNeighbor_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => graphNextCyclicNeighbor p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair (encPair encNat encNat) encGraph
  let S : (ℕ × ℕ) × Graph → ℕ :=
    fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hprev : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.1) encP encNat S :=
    natPairGraph_fst1_inSpace
  have hn : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length) encP encNat S :=
    natPairGraph_vertsLen_inSpace
  let nsteps (p : (ℕ × ℕ) × Graph) : ℕ :=
    ((List.range p.2.vertices.length).find? (fun k =>
      let c := (p.1.1 + k + 1) % p.2.vertices.length
      graphIsFirstVert p.2 c && graphAdjIdx p.2 p.1.2 c)).getD p.2.vertices.length
  have hinit : ComputableInSpace (fun _ : (ℕ × ℕ) × Graph => (0 : ℕ)) encP encNat S :=
    budget_const 0
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encNat) (S := S)
    (fun (_ : (ℕ × ℕ) × Graph) j => j) nsteps hinit nextCyclicNeighborStep_inSpace
    (fun _ => rfl)
    (fun p j hj => by
      dsimp only [nsteps] at hj
      unfold nextCyclicNeighborStep
      cases hfind : (List.range p.2.vertices.length).find? (fun k =>
          let c := (p.1.1 + k + 1) % p.2.vertices.length
          graphIsFirstVert p.2 c && graphAdjIdx p.2 p.1.2 c) with
      | none =>
        rw [hfind, Option.getD_none] at hj
        have hfalse := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
        simp only [hj, ↓reduceIte, Bool.eq_false_iff.mpr hfalse, Bool.false_eq_true]
      | some k =>
        rw [hfind, Option.getD_some] at hj
        obtain ⟨_, idx, hidx, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_range, List.getElem_range] at hidx hget hmin
        subst hget
        have hlt : j < p.2.vertices.length := lt_trans hj hidx
        have hfalse : (graphIsFirstVert p.2 ((p.1.1 + j + 1) % p.2.vertices.length) &&
            graphAdjIdx p.2 p.1.2 ((p.1.1 + j + 1) % p.2.vertices.length)) = false := by
          have hm := hmin j hj
          cases hb : (graphIsFirstVert p.2 ((p.1.1 + j + 1) % p.2.vertices.length) &&
              graphAdjIdx p.2 p.1.2 ((p.1.1 + j + 1) % p.2.vertices.length)) <;> simp_all
        simp only [hlt, ↓reduceIte, hfalse, Bool.false_eq_true])
    (fun p => by
      dsimp only [nsteps]
      unfold nextCyclicNeighborStep
      cases hfind : (List.range p.2.vertices.length).find? (fun k =>
          let c := (p.1.1 + k + 1) % p.2.vertices.length
          graphIsFirstVert p.2 c && graphAdjIdx p.2 p.1.2 c) with
      | none => simp
      | some k =>
        obtain ⟨hpred, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_range, List.getElem_range] at hidx hget
        subst hget
        simp [hidx, hpred])
    (B := fun p => (cv + 4) * (S p + 1))
    (fun p j hj => by
      have hle : j ≤ p.2.vertices.length := by
        dsimp only [nsteps] at hj
        cases hfind : (List.range p.2.vertices.length).find? (fun k =>
            let c := (p.1.1 + k + 1) % p.2.vertices.length
            graphIsFirstVert p.2 c && graphAdjIdx p.2 p.1.2 c) with
        | none => rw [hfind, Option.getD_none] at hj; exact hj
        | some k =>
          rw [hfind, Option.getD_some] at hj
          obtain ⟨_, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
          simp only [List.length_range, List.getElem_range] at hidx hget
          omega
      have h1 := (length_encNat_mono hle).trans (hcv p.2)
      dsimp only [S]; nlinarith)
  have hk : ComputableInSpace nsteps encP encNat S := hloop.weaken ⟨cv + 10, fun p => by
    have hlog := log2_encPair_le (encPair encNat encNat) encGraph p
    dsimp only [encP, S] at hlog ⊢; nlinarith⟩
  refine (budget_ite (budget_natEq hn (budget_const 0)) (budget_const 0)
    (budget_ite (budget_natLt hk hn)
      (budget_natMod (budget_natSucc (budget_natAdd hprev hk)) hn)
      (budget_natMod hprev hn))).of_enc_eq fun p => ?_
  rw [graphNextCyclicNeighbor_eq]
  by_cases hn0 : p.2.vertices.length = 0
  · simp [hn0]
  · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [nsteps]
    by_cases hex : ∃ k, (List.range p.2.vertices.length).find? (fun x =>
        graphIsFirstVert p.2 ((p.1.1 + x + 1) % p.2.vertices.length) &&
          graphAdjIdx p.2 p.1.2 ((p.1.1 + x + 1) % p.2.vertices.length)) = some k
    · obtain ⟨k, hfind⟩ := hex
      obtain ⟨_, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
      simp only [List.length_range, List.getElem_range] at hidx hget
      subst hget
      simp [hfind, hidx]
    · have hnone : (List.range p.2.vertices.length).find? (fun x =>
          graphIsFirstVert p.2 ((p.1.1 + x + 1) % p.2.vertices.length) &&
            graphAdjIdx p.2 p.1.2 ((p.1.1 + x + 1) % p.2.vertices.length)) = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun k hk => hex ⟨k, hk⟩
      simp [hnone]

/-- Computing `eulerStep G e` uses space `O(|e| + log |G|)`. -/
theorem eulerStep_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => eulerStep p.2 p.1)
      (encPair (encPair encNat encNat) encGraph) (encPair encNat encNat)
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  have hlogP : (fun p : (ℕ × ℕ) × Graph =>
      Nat.log2 (encPair (encPair encNat encNat) encGraph p).length) ≼
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le (encPair encNat encNat) encGraph p; dsimp only; omega⟩
  have he2 : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only; simp only [length_encPair]; omega⟩
  exact budget_prod he2 graphNextCyclicNeighbor_inSpace

private theorem graphNextCyclicNeighbor_lt (G : Graph) (prev cur : ℕ) :
    graphNextCyclicNeighbor G prev cur ≤ G.vertices.length := by
  rw [graphNextCyclicNeighbor_eq]
  by_cases hn : G.vertices.length = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hpos : 0 < G.vertices.length := Nat.pos_of_ne_zero hn
    cases (List.range G.vertices.length).find? _ with
    | none => exact (Nat.mod_lt _ hpos).le
    | some k => exact (Nat.mod_lt _ hpos).le

/-- Computing `treeEdgeTourContains G i j target` uses space `O(|(i, j, target)| + log |G|)`. -/
theorem treeEdgeTourContains_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => treeEdgeTourContains p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encBool
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat encNat) encNat
  let encP := encPair encT encGraph
  let encSt' := encPair (encPair encNat encBool) (encPair encNat encNat)
  let S : ((ℕ × ℕ) × ℕ) × Graph → ℕ :=
    fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let step : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) → Option ((ℕ × Bool) × (ℕ × ℕ)) :=
    fun q =>
      if q.1.1.2 then none
      else if q.1.2 = (q.2.1.1.2, q.2.1.1.1) then none
      else if q.1.2.2 = q.2.1.2 then some ((0, true), q.1.2)
      else if 0 < q.1.1.1 then some ((q.1.1.1 - 1, false), eulerStep q.2.2 q.1.2)
      else none
  have hstep : ComputableInSpace step (encPair encSt' encP) (encOption encSt')
      fun q => (encSt' q.1).length + S q.2 := by
    have hlogQ : (fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) =>
        Nat.log2 (encPair encSt' encP q).length) ≼ fun q => (encSt' q.1).length + S q.2 :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le encSt' encP q
        have h2 := log2_encPair_le encT encGraph q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
    have hreg : ComputableInSpace
        (fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) => q.1)
        (encPair encSt' encP) encSt' fun q => (encSt' q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hfuel := fst' (fst' hreg)
    have hfound := snd' (fst' hreg)
    have hedge := snd' hreg
    have he1 := fst' hedge
    have he2 := snd' hedge
    have hi : ComputableInSpace
        (fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) => q.2.1.1.1)
        (encPair encSt' encP) encNat fun q => (encSt' q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.fst encNat encNat).comp'
          ((ComputableInLogSpace.fst _ encNat).comp'
            ((ComputableInLogSpace.fst encT encGraph).comp' (ComputableInLogSpace.snd _ _)))) hlogQ
        ⟨1, fun q => by dsimp only [S, encT]; simp only [length_encPair]; omega⟩
    have hj : ComputableInSpace
        (fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) => q.2.1.1.2)
        (encPair encSt' encP) encNat fun q => (encSt' q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.snd encNat encNat).comp'
          ((ComputableInLogSpace.fst _ encNat).comp'
            ((ComputableInLogSpace.fst encT encGraph).comp' (ComputableInLogSpace.snd _ _)))) hlogQ
        ⟨1, fun q => by dsimp only [S, encT]; simp only [length_encPair]; omega⟩
    have htgt : ComputableInSpace
        (fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) => q.2.1.2)
        (encPair encSt' encP) encNat fun q => (encSt' q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.snd _ encNat).comp'
          ((ComputableInLogSpace.fst encT encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
        ⟨1, fun q => by dsimp only [S, encT]; simp only [length_encPair]; omega⟩
    have hnxt : ComputableInSpace
        (fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) => eulerStep q.2.2 q.1.2)
        (encPair encSt' encP) (encPair encNat encNat) fun q => (encSt' q.1).length + S q.2 :=
      (eulerStep_inSpace.comp_logSpace_context
        (f := fun q : ((ℕ × Bool) × (ℕ × ℕ)) × (((ℕ × ℕ) × ℕ) × Graph) => (q.1.2, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.snd encT encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun q => by dsimp only [encSt', S]; simp only [length_encPair]; omega⟩
        (fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [encSt']; omega⟩
    have heqRev := budget_boolAnd (budget_natEq he1 hj) (budget_natEq he2 hi)
    refine (budget_ite hfound (budget_const (encB := encOption encSt') none)
      (budget_ite heqRev (budget_const (encB := encOption encSt') none)
        (budget_ite (budget_natEq he2 htgt)
          (budget_optionSome
            (budget_prod (budget_const (encB := encPair encNat encBool) (0, true)) hedge))
          (budget_ite (budget_natLt (budget_const 0) hfuel)
            (budget_optionSome
              (budget_prod (budget_prod (budget_natPred hfuel)
                (budget_const (encB := encBool) false)) hnxt))
            (budget_const (encB := encOption encSt') none))))).of_enc_eq fun q => ?_
    simp only [step]
    by_cases hf : q.1.1.2 = true
    · simp [hf]
    · have hf' : q.1.1.2 = false := Bool.eq_false_iff.mpr hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      by_cases hr : q.1.2 = (q.2.1.1.2, q.2.1.1.1)
      · simp [hr]
      · have hrb : (decide (q.1.2.1 = q.2.1.1.2) && decide (q.1.2.2 = q.2.1.1.1)) = false := by
          by_contra h
          have h' := Bool.eq_true_of_not_eq_false h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          exact hr (Prod.ext h'.1 h'.2)
        simp only [hr, hrb, Bool.false_eq_true, ↓reduceIte]
        by_cases ht : q.1.2.2 = q.2.1.2
        · simp [ht]
        · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h0 : 0 < q.1.1.1 <;> simp [h0]
  have hlogP : (fun p : ((ℕ × ℕ) × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S]; omega⟩
  have h2n : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => 2 * p.2.vertices.length)
      encP encNat S :=
    budget_natMul (budget_const 2) (computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩)
  have hij : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.1)
      encP (encPair encNat encNat) S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [S, encT]; simp only [length_encPair]; omega⟩
  have hinit : ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => ((2 * p.2.vertices.length, false), p.1.1))
      encP encSt' S :=
    budget_prod (budget_prod h2n (budget_const false)) hij
  -- Note: `loopWith_of_invariant` needs unique final state; let's define `finalEdge` directly via
  -- `loopWith` with explicit `go` trajectory!
  have htraj : ∀ p : ((ℕ × ℕ) × ℕ) × Graph,
      ∃ (N : ℕ) (tr : ℕ → (ℕ × Bool) × (ℕ × ℕ)),
        tr 0 = ((2 * p.2.vertices.length, false), p.1.1) ∧
        (∀ k < N, step (tr k, p) = some (tr (k + 1))) ∧
        step (tr N, p) = none ∧
        (tr N).1.2 = treeEdgeTourContains p.2 p.1.1.1 p.1.1.2 p.1.2 ∧
        (∀ k ≤ N, (encSt' (tr k)).length + S p ≤ (12 * cv + 25) * (S p + 1)) := by
    intro ⟨⟨⟨i, j⟩, tgt⟩, G⟩
    have hgo : ∀ fuel e,
        e.1 ≤ max i (max j G.vertices.length) → e.2 ≤ max i (max j G.vertices.length) →
        fuel ≤ 2 * G.vertices.length →
        ∃ (N : ℕ) (tr : ℕ → (ℕ × Bool) × (ℕ × ℕ)),
          tr 0 = ((fuel, false), e) ∧
          (∀ k < N, step (tr k, (((i, j), tgt), G)) = some (tr (k + 1))) ∧
          step (tr N, (((i, j), tgt), G)) = none ∧
          (tr N).1.2 = treeEdgeTourContains.go G i j tgt fuel e ∧
          (∀ k ≤ N, (tr k).1.1 ≤ 2 * G.vertices.length ∧
            (tr k).2.1 ≤ max i (max j G.vertices.length) ∧
            (tr k).2.2 ≤ max i (max j G.vertices.length)) := by
      intro fuel
      induction fuel with
      | zero =>
        intro e he1 he2 hfl
        rw [treeEdgeTourContains_go_eq]
        by_cases hrev : e = (j, i)
        · refine ⟨0, fun _ => ((0, false), e), rfl, fun _ h => by omega, ?_, ?_,
          fun _ _ => ⟨by omega, he1, he2⟩⟩
          · simp [step, hrev]
          · simp [hrev]
        · by_cases ht : e.2 = tgt
          · refine ⟨1, fun k => if k =
            0 then ((0, false), e) else ((0, true), e), rfl, ?_, ?_, ?_, ?_⟩
            · intro k hk
              obtain rfl : k = 0 := by omega
              simp [step, hrev, ht]
            · simp [step]
            · simp [hrev, ht]
            · intro k hk; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
                simp [he1, he2]
          · refine ⟨0, fun _ => ((0, false), e), rfl, fun _ h => by omega, ?_, ?_,
            fun _ _ => ⟨by omega, he1, he2⟩⟩
            · simp [step, hrev, ht]
            · simp [hrev, ht]
      | succ fuel ih =>
        intro e he1 he2 hfl
        rw [treeEdgeTourContains_go_eq]
        by_cases hrev : e = (j, i)
        · refine ⟨0, fun _ => ((fuel + 1, false), e), rfl, fun _ h => by omega, ?_, ?_,
            fun _ _ => ⟨hfl, he1, he2⟩⟩
          · simp [step, hrev]
          · simp [hrev]
        · by_cases ht : e.2 = tgt
          · refine ⟨1, fun k => if k =
            0 then ((fuel + 1, false), e) else ((0, true), e), rfl, ?_, ?_, ?_, ?_⟩
            · intro k hk
              obtain rfl : k = 0 := by omega
              simp [step, hrev, ht]
            · simp [step]
            · simp [hrev, ht]
            · intro k hk; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
                simp [hfl, he1, he2]
          · have hnxt_bd1 : (eulerStep G e).1 ≤ max i (max j G.vertices.length) := he2
            have hnxt_bd2 : (eulerStep G e).2 ≤ max i (max j G.vertices.length) :=
              (graphNextCyclicNeighbor_lt G e.1 e.2).trans (by omega)
            obtain ⟨N', tr', h0', hst', hstop', hval', hbd'⟩ :=
              ih (eulerStep G e) hnxt_bd1 hnxt_bd2 (by omega)
            let tr (k : ℕ) := if k = 0 then ((fuel + 1, false), e) else tr' (k - 1)
            refine ⟨N' + 1, tr, rfl, ?_, ?_, ?_, ?_⟩
            · intro k hk
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · simp [tr, step, hrev, ht, h0']
              · simp only [tr, hkpos.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                have hk1 : k - 1 + 1 = k := by omega
                exact hk1 ▸ hst' (k - 1) (by omega)
            · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hstop'
            · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hrev, ht, ↓reduceIte]
              exact hval'
            · intro k hk
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · simp [tr, hfl, he1, he2]
              · simp only [tr, hkpos.ne', ↓reduceIte]; exact hbd' (k - 1) (by omega)
    obtain ⟨N, tr, h0, hst, hstop, hval, hbd⟩ :=
      hgo (2 * G.vertices.length) (i, j) (by omega) (by omega) le_rfl
    refine ⟨N, tr, h0, hst, hstop, hval, fun k hk => ?_⟩
    obtain ⟨hf, he1, he2⟩ := hbd k hk
    have h2n_len : (encNat (2 * G.vertices.length)).length ≤
      (encNat G.vertices.length).length + 1 := by
      have hpow : 2 * G.vertices.length < 2 ^ (G.vertices.length.size + 1) := by
        have := Nat.lt_size_self G.vertices.length; rw [pow_succ']; omega
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hpow
    have hmax_len : (encNat (max i (max j G.vertices.length))).length ≤
        (encNat i).length + (encNat j).length + (encNat G.vertices.length).length := by
      rcases le_total j G.vertices.length with h1 | h1 <;>
      rcases le_total i (max j G.vertices.length) with h2 | h2
      · rw [max_eq_right h2, max_eq_right h1]; omega
      · rw [max_eq_left h2]; omega
      · rw [max_eq_right h2, max_eq_left h1]; omega
      · rw [max_eq_left h2]; omega
    have h1 := (length_encNat_mono hf).trans h2n_len
    have h2 := (length_encNat_mono he1).trans hmax_len
    have h3 := (length_encNat_mono he2).trans hmax_len
    have hgv := hcv G
    have hb : (encBool (tr k).1.2).length = 1 := by simp
    dsimp only [encSt', S, encT]
    simp only [length_encPair, hb]
    nlinarith
  choose N tr h0 hst hstop hval hbd using htraj
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encSt') (S := S)
    tr N hinit hstep h0 hst hstop (B := fun p => (12 * cv + 25) * (S p + 1)) hbd
  exact ((snd' (fst' hloop)).of_enc_eq fun p => congrArg encBool (hval p).symm).weaken
    ⟨12 * cv + 37, fun p => by
      have := log2_encPair_le encT encGraph p; dsimp only [encP, S]; nlinarith⟩

/-- Computing `treeEdgeTourLen G i j` uses space `O(|(i, j)| + log |G|)`. -/
theorem treeEdgeTourLen_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => treeEdgeTourLen p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair (encPair encNat encNat) encGraph
  let encSt := encPair (encPair encNat encNat) (encPair encNat encNat)
  let S : (ℕ × ℕ) × Graph → ℕ :=
    fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let step : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) → Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun q =>
      if q.1.2 = (q.2.1.2, q.2.1.1) then none
      else if 0 < q.1.1.1 then some ((q.1.1.1 - 1, q.1.1.2 + 1), eulerStep q.2.2 q.1.2)
      else none
  have hstep : ComputableInSpace step (encPair encSt encP) (encOption encSt)
      fun q => (encSt q.1).length + S q.2 := by
    have hlogQ : (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) =>
        Nat.log2 (encPair encSt encP q).length) ≼ fun q => (encSt q.1).length + S q.2 :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le encSt encP q
        have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
        dsimp only [encP, S] at h1 h2 ⊢; omega⟩
    have hreg : ComputableInSpace
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => q.1)
        (encPair encSt encP) encSt fun q => (encSt q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hfuel := fst' (fst' hreg)
    have hacc := snd' (fst' hreg)
    have hedge := snd' hreg
    have he1 := fst' hedge
    have he2 := snd' hedge
    have hi : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => q.2.1.1)
        (encPair encSt encP) encNat fun q => (encSt q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.fst encNat encNat).comp'
          ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
        ⟨1, fun q => by dsimp only [S]; simp only [length_encPair]; omega⟩
    have hj : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => q.2.1.2)
        (encPair encSt encP) encNat fun q => (encSt q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.snd encNat encNat).comp'
          ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
        ⟨1, fun q => by dsimp only [S]; simp only [length_encPair]; omega⟩
    have hnxt : ComputableInSpace
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => eulerStep q.2.2 q.1.2)
        (encPair encSt encP) (encPair encNat encNat) fun q => (encSt q.1).length + S q.2 :=
      (eulerStep_inSpace.comp_logSpace_context
        (f := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Graph) => (q.1.2, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun q => by dsimp only [encSt, S]; simp only [length_encPair]; omega⟩
        (fun p => by
          have := log2_encPair_le (encPair encNat encNat) encGraph p
          dsimp only [encP, S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [encSt]; omega⟩
    have heqRev := budget_boolAnd (budget_natEq he1 hj) (budget_natEq he2 hi)
    refine (budget_ite heqRev (budget_const (encB := encOption encSt) none)
      (budget_ite (budget_natLt (budget_const 0) hfuel)
        (budget_optionSome
          (budget_prod (budget_prod (budget_natPred hfuel) (budget_natSucc hacc)) hnxt))
        (budget_const (encB := encOption encSt) none))).of_enc_eq fun q => ?_
    simp only [step]
    by_cases hr : q.1.2 = (q.2.1.2, q.2.1.1)
    · simp [hr]
    · have hrb : (decide (q.1.2.1 = q.2.1.2) && decide (q.1.2.2 = q.2.1.1)) = false := by
        by_contra h
        have h' := Bool.eq_true_of_not_eq_false h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact hr (Prod.ext h'.1 h'.2)
      simp only [hr, hrb, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : 0 < q.1.1.1 <;> simp [h0, encSt]
  have hlogP : (fun p : (ℕ × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have :=
      log2_encPair_le (encPair encNat encNat) encGraph p; dsimp only [encP, S]; omega⟩
  have h2n : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => 2 * p.2.vertices.length) encP encNat S :=
    budget_natMul (budget_const 2) (computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩)
  have hij : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1) encP (encPair encNat encNat) S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hinit : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph => ((2 * p.2.vertices.length, 0), p.1)) encP encSt S :=
    budget_prod (budget_prod h2n (budget_const 0)) hij
  have htraj : ∀ p : (ℕ × ℕ) × Graph,
      ∃ (N : ℕ) (tr : ℕ → (ℕ × ℕ) × (ℕ × ℕ)),
        tr 0 = ((2 * p.2.vertices.length, 0), p.1) ∧
        (∀ k < N, step (tr k, p) = some (tr (k + 1))) ∧
        step (tr N, p) = none ∧
        (tr N).1.2 = treeEdgeTourLen p.2 p.1.1 p.1.2 ∧
        (∀ k ≤ N, (encSt (tr k)).length + S p ≤ (16 * cv + 25) * (S p + 1)) := by
    intro ⟨⟨i, j⟩, G⟩
    have hgo : ∀ fuel acc e,
        e.1 ≤ max i (max j G.vertices.length) → e.2 ≤ max i (max j G.vertices.length) →
        fuel + acc ≤ 2 * G.vertices.length →
        ∃ (N : ℕ) (tr : ℕ → (ℕ × ℕ) × (ℕ × ℕ)),
          tr 0 = ((fuel, acc), e) ∧
          (∀ k < N, step (tr k, ((i, j), G)) = some (tr (k + 1))) ∧
          step (tr N, ((i, j), G)) = none ∧
          (tr N).1.2 = treeEdgeTourLen.go G i j fuel acc e ∧
          (∀ k ≤ N, (tr k).1.1 ≤ 2 * G.vertices.length ∧ (tr k).1.2 ≤ 2 * G.vertices.length ∧
            (tr k).2.1 ≤ max i (max j G.vertices.length) ∧
            (tr k).2.2 ≤ max i (max j G.vertices.length)) := by
      intro fuel
      induction fuel with
      | zero =>
        intro acc e he1 he2 hfl
        refine ⟨0, fun _ => ((0, acc), e), rfl, fun _ h => by omega, ?_, ?_,
          fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega, he1, he2⟩⟩
        · by_cases hr : e = (j, i) <;> simp [step, hr]
        · rw [treeEdgeTourLen_go_zero]
      | succ fuel ih =>
        intro acc e he1 he2 hfl
        rw [treeEdgeTourLen_go_succ]
        by_cases hrev : e = (j, i)
        · refine ⟨0, fun _ => ((fuel + 1, acc), e), rfl, fun _ h => by omega, ?_, ?_,
            fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega, he1, he2⟩⟩
          · simp [step, hrev]
          · simp [hrev]
        · have hnxt_bd1 : (eulerStep G e).1 ≤ max i (max j G.vertices.length) := he2
          have hnxt_bd2 : (eulerStep G e).2 ≤ max i (max j G.vertices.length) :=
            (graphNextCyclicNeighbor_lt G e.1 e.2).trans (by omega)
          obtain ⟨N', tr', h0', hst', hstop', hval', hbd'⟩ :=
            ih (acc + 1) (eulerStep G e) hnxt_bd1 hnxt_bd2 (by omega)
          let tr (k : ℕ) := if k = 0 then ((fuel + 1, acc), e) else tr' (k - 1)
          refine ⟨N' + 1, tr, rfl, ?_, ?_, ?_, ?_⟩
          · intro k hk
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp [tr, step, hrev, h0']
            · simp only [tr, hkpos.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hk1 : k - 1 + 1 = k := by omega
              exact hk1 ▸ hst' (k - 1) (by omega)
          · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hstop'
          · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hrev, ↓reduceIte]
            exact hval'
          · intro k hk
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp [tr, he1, he2]; omega
            · simp only [tr, hkpos.ne', ↓reduceIte]; exact hbd' (k - 1) (by omega)
    obtain ⟨N, tr, h0, hst, hstop, hval, hbd⟩ :=
      hgo (2 * G.vertices.length) 0 (i, j) (by omega) (by omega) (by omega)
    refine ⟨N, tr, h0, hst, hstop, hval, fun k hk => ?_⟩
    obtain ⟨hf, ha, he1, he2⟩ := hbd k hk
    have h2n_len : (encNat (2 * G.vertices.length)).length ≤
      (encNat G.vertices.length).length + 1 := by
      have hpow : 2 * G.vertices.length < 2 ^ (G.vertices.length.size + 1) := by
        have := Nat.lt_size_self G.vertices.length; rw [pow_succ']; omega
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hpow
    have hmax_len : (encNat (max i (max j G.vertices.length))).length ≤
        (encNat i).length + (encNat j).length + (encNat G.vertices.length).length := by
      rcases le_total j G.vertices.length with h1 | h1 <;>
      rcases le_total i (max j G.vertices.length) with h2 | h2
      · rw [max_eq_right h2, max_eq_right h1]; omega
      · rw [max_eq_left h2]; omega
      · rw [max_eq_right h2, max_eq_left h1]; omega
      · rw [max_eq_left h2]; omega
    have h1 := (length_encNat_mono hf).trans h2n_len
    have h2 := (length_encNat_mono ha).trans h2n_len
    have h3 := (length_encNat_mono he1).trans hmax_len
    have h4 := (length_encNat_mono he2).trans hmax_len
    have hgv := hcv G
    dsimp only [encSt, S]
    simp only [length_encPair]
    nlinarith
  choose N tr h0 hst hstop hval hbd using htraj
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encSt) (S := S)
    tr N hinit hstep h0 hst hstop (B := fun p => (16 * cv + 25) * (S p + 1)) hbd
  exact ((snd' (fst' hloop)).of_enc_eq fun p => congrArg encNat (hval p).symm).weaken
    ⟨16 * cv + 37, fun p => by
      have := log2_encPair_le (encPair encNat encNat) encGraph p; dsimp only [encP, S]; nlinarith⟩

private def treeParentIdxStep (q : ℕ × ((ℕ × ℕ) × Graph)) : Option ℕ :=
  if q.1 < q.2.2.vertices.length then
    if graphIsFirstVert q.2.2 q.1 && graphAdjIdx q.2.2 q.2.1.2 q.1 &&
        treeEdgeTourContains q.2.2 q.2.1.2 q.1 q.2.1.1 then
      none
    else some (q.1 + 1)
  else none

private theorem treeParentIdxStep_inSpace :
    ComputableInSpace treeParentIdxStep
      (encPair encNat (encPair (encPair encNat encNat) encGraph)) (encOption encNat)
      fun q => (encNat q.1).length +
        ((encPair encNat encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) := by
  let encP := encPair (encPair encNat encNat) encGraph
  let S : ℕ × ((ℕ × ℕ) × Graph) → ℕ :=
    fun q => (encNat q.1).length + ((encPair encNat encNat q.2.1).length +
      Nat.log2 (encGraph q.2.2).length)
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogQ : (fun q : ℕ × ((ℕ × ℕ) × Graph) => Nat.log2 (encPair encNat encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP q
      have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
      dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hp : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.1) (encPair encNat encP)
      encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hn : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.2.vertices.length)
      (encPair encNat encP) encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogQ
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S]; nlinarith⟩
  have hfirst : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => graphIsFirstVert q.2.2 q.1)
      (encPair encNat encP) encBool S :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun q : ℕ × ((ℕ × ℕ) × Graph) => (q.1, q.2.2))
      (S := fun p => 2 * ((encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only; omega⟩
      (fun p => by
        have := log2_encPair_le (encPair encNat encNat) encGraph p; omega)).weaken
      ⟨4, fun _ => by dsimp only [S]; omega⟩
  have hadj : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => graphAdjIdx q.2.2 q.2.1.2 q.1)
      (encPair encNat encP) encBool S :=
    (graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × ((ℕ × ℕ) × Graph) => ((q.2.1.2, q.1), q.2.2))
      (S := fun p => 2 * ((encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
          (ComputableInLogSpace.fst _ _))
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by simp only [length_encPair]; omega⟩
      (fun p => by
        have := log2_encPair_le (encPair encNat encNat) encGraph p; omega)).weaken
      ⟨6, fun _ => by dsimp only [S]; omega⟩
  have hcont : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => treeEdgeTourContains q.2.2 q.2.1.2 q.1 q.2.1.1)
      (encPair encNat encP) encBool S :=
    (treeEdgeTourContains_inSpace.comp_logSpace_context
      (f := fun q : ℕ × ((ℕ × ℕ) × Graph) => (((q.2.1.2, q.1), q.2.1.1), q.2.2))
      (S := fun p => 2 * ((encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair
            ((ComputableInLogSpace.snd encNat encNat).comp'
              ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
            (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.fst encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _))))
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨6, fun q => by simp only [length_encPair]; omega⟩
      (fun p => by
        have := log2_encPair_le (encPair encNat encNat) encGraph p; omega)).weaken
      ⟨8, fun _ => by dsimp only [S]; omega⟩
  refine (budget_ite (budget_natLt hp hn)
    (budget_ite (budget_boolAnd (budget_boolAnd hfirst hadj) hcont)
      (budget_const none) (budget_optionSome (budget_natSucc hp)))
    (budget_const none)).of_enc_eq fun q => ?_
  unfold treeParentIdxStep
  by_cases h : q.1 < q.2.2.vertices.length <;> simp [h]

/-- Computing `treeParentIdx G r v` uses space `O(|(r, v)| + log |G|)`. -/
theorem treeParentIdx_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => treeParentIdx p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair (encPair encNat encNat) encGraph
  let S : (ℕ × ℕ) × Graph → ℕ :=
    fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hr : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.1) encP encNat S :=
    natPairGraph_fst1_inSpace
  have hv : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2) encP encNat S :=
    natPairGraph_snd1_inSpace
  have hn : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length) encP encNat S :=
    natPairGraph_vertsLen_inSpace
  let nsteps (p : (ℕ × ℕ) × Graph) : ℕ :=
    ((List.range p.2.vertices.length).find? fun q =>
      graphIsFirstVert p.2 q && graphAdjIdx p.2 p.1.2 q &&
        treeEdgeTourContains p.2 p.1.2 q p.1.1).getD p.2.vertices.length
  have hinit : ComputableInSpace (fun _ : (ℕ × ℕ) × Graph => (0 : ℕ)) encP encNat S :=
    budget_const 0
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encNat) (S := S)
    (fun (_ : (ℕ × ℕ) × Graph) j => j) nsteps hinit treeParentIdxStep_inSpace (fun _ => rfl)
    (fun p j hj => by
      dsimp only [nsteps] at hj
      unfold treeParentIdxStep
      cases hfind : (List.range p.2.vertices.length).find? (fun q =>
          graphIsFirstVert p.2 q && graphAdjIdx p.2 p.1.2 q &&
            treeEdgeTourContains p.2 p.1.2 q p.1.1) with
      | none =>
        rw [hfind, Option.getD_none] at hj
        have hfalse := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
        simp only [hj, ↓reduceIte, Bool.eq_false_iff.mpr hfalse, Bool.false_eq_true]
      | some k =>
        rw [hfind, Option.getD_some] at hj
        obtain ⟨_, idx, hidx, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_range, List.getElem_range] at hidx hget hmin
        subst hget
        have hlt : j < p.2.vertices.length := lt_trans hj hidx
        have hfalse : (graphIsFirstVert p.2 j && graphAdjIdx p.2 p.1.2 j &&
            treeEdgeTourContains p.2 p.1.2 j p.1.1) = false := by
          have hm := hmin j hj
          cases hb : (graphIsFirstVert p.2 j && graphAdjIdx p.2 p.1.2 j &&
              treeEdgeTourContains p.2 p.1.2 j p.1.1) <;> simp_all
        simp only [hlt, ↓reduceIte, hfalse, Bool.false_eq_true])
    (fun p => by
      dsimp only [nsteps]
      unfold treeParentIdxStep
      cases hfind : (List.range p.2.vertices.length).find? (fun q =>
          graphIsFirstVert p.2 q && graphAdjIdx p.2 p.1.2 q &&
            treeEdgeTourContains p.2 p.1.2 q p.1.1) with
      | none => simp
      | some k =>
        obtain ⟨hpred, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_range, List.getElem_range] at hidx hget
        subst hget
        simp [hidx, hpred])
    (B := fun p => (cv + 4) * (S p + 1))
    (fun p j hj => by
      have hle : j ≤ p.2.vertices.length := by
        dsimp only [nsteps] at hj
        cases hfind : (List.range p.2.vertices.length).find? (fun q =>
            graphIsFirstVert p.2 q && graphAdjIdx p.2 p.1.2 q &&
              treeEdgeTourContains p.2 p.1.2 q p.1.1) with
        | none => rw [hfind, Option.getD_none] at hj; exact hj
        | some k =>
          rw [hfind, Option.getD_some] at hj
          obtain ⟨_, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
          simp only [List.length_range, List.getElem_range] at hidx hget
          omega
      have h1 := (length_encNat_mono hle).trans (hcv p.2)
      dsimp only [S]; nlinarith)
  have hk : ComputableInSpace nsteps encP encNat S := hloop.weaken ⟨cv + 10, fun p => by
    have hlog := log2_encPair_le (encPair encNat encNat) encGraph p
    dsimp only [encP, S] at hlog ⊢; nlinarith⟩
  refine (budget_ite (budget_natEq hv hr) hr (budget_ite (budget_natLt hk hn) hk hr)).of_enc_eq
    fun p => ?_
  rw [treeParentIdx_eq]
  by_cases hvr : p.1.2 = p.1.1
  · simp [hvr]
  · simp only [hvr, decide_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [nsteps]
    by_cases hex : ∃ k, (List.range p.2.vertices.length).find? (fun q =>
        graphIsFirstVert p.2 q && graphAdjIdx p.2 p.1.2 q &&
          treeEdgeTourContains p.2 p.1.2 q p.1.1) = some k
    · obtain ⟨k, hfind⟩ := hex
      obtain ⟨_, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
      simp only [List.length_range, List.getElem_range] at hidx hget
      subst hget
      simp [hfind, hidx]
    · have hnone : (List.range p.2.vertices.length).find? (fun q =>
          graphIsFirstVert p.2 q && graphAdjIdx p.2 p.1.2 q &&
            treeEdgeTourContains p.2 p.1.2 q p.1.1) = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun k hk => hex ⟨k, hk⟩
      simp [hnone]

private theorem natTripleGraph_log2_le :
    (fun p : ((ℕ × ℕ) × ℕ) × Graph =>
      Nat.log2 (encPair (encPair (encPair encNat encNat) encNat) encGraph p).length) ≼
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length :=
  ⟨4, fun p => by
    have := log2_encPair_le (encPair (encPair encNat encNat) encNat) encGraph p
    dsimp only; omega⟩

private theorem natTripleGraph_fst11_inSpace :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.1.1)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encNat
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length :=
  computableInLogSpace_to_inSpace
    ((ComputableInLogSpace.fst encNat encNat).comp'
      ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)))
    natTripleGraph_log2_le
    ⟨1, fun _ => by dsimp only; simp only [length_encPair]; omega⟩

private theorem natTripleGraph_fst12_inSpace :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encNat
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length :=
  computableInLogSpace_to_inSpace
    ((ComputableInLogSpace.snd encNat encNat).comp'
      ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)))
    natTripleGraph_log2_le
    ⟨1, fun _ => by dsimp only; simp only [length_encPair]; omega⟩

private theorem natTripleGraph_snd1_inSpace :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encNat
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length :=
  computableInLogSpace_to_inSpace
    ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _))
    natTripleGraph_log2_le
    ⟨1, fun _ => by dsimp only; simp only [length_encPair]; omega⟩

private theorem natTripleGraph_firstVert_inSpace :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphIsFirstVert p.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encBool
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length :=
  (graphIsFirstVert_inSpace.comp_logSpace_context
    (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => (p.1.2, p.2))
    (S := fun G => Nat.log2 (encGraph G).length)
    (ComputableInLogSpace.pair
      ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _))
      (ComputableInLogSpace.snd _ _))
    ⟨1, fun _ => by dsimp only; simp only [length_encPair]; omega⟩
    (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩

private theorem natTripleGraph_treeParent_inSpace :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => treeParentIdx p.2 p.1.1.1 p.1.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encNat
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length :=
  (treeParentIdx_inSpace.comp_logSpace_context
    (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => (p.1.1, p.2))
    (S := fun G => Nat.log2 (encGraph G).length)
    (ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _))
      (ComputableInLogSpace.snd _ _))
    ⟨1, fun _ => by dsimp only; simp only [length_encPair]; omega⟩
    (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩

/-- Computing `treeIsInSubtreeIdx G r v w` uses space `O(|(r, v, w)| + log |G|)`. -/
theorem treeIsInSubtreeIdx_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => treeIsInSubtreeIdx p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encBool
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat encNat) encNat
  let S : ((ℕ × ℕ) × ℕ) × Graph → ℕ := fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  have hcont : ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph =>
        treeEdgeTourContains p.2 (treeParentIdx p.2 p.1.1.1 p.1.1.2) p.1.1.2 p.1.2)
      (encPair encT encGraph) encBool S :=
    (ComputableInSpace.bindWith (Sg := S)
      (budget_prod (budget_prod natTripleGraph_treeParent_inSpace natTripleGraph_fst12_inSpace)
        natTripleGraph_snd1_inSpace)
      ((treeEdgeTourContains_inSpace.comp_logSpace_context
        (f := fun q : ((ℕ × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encT encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by
          have := log2_encPair_le encT encGraph p; dsimp only [encT, S] at this ⊢; omega)).weaken
        ⟨4, fun _ => by dsimp only [encT, S]; omega⟩)).weaken
      ⟨10, fun p => by
        have := log2_encPair_le encT encGraph p; dsimp only [encT, S] at this ⊢; omega⟩
  refine (budget_ite (budget_natEq natTripleGraph_fst12_inSpace natTripleGraph_fst11_inSpace)
    natTripleGraph_firstVert_inSpace hcont).of_enc_eq fun p => ?_
  rw [treeIsInSubtreeIdx_eq]
  by_cases h : p.1.1.2 = p.1.1.1 <;> simp [h]

/-- Computing `treeSubtreeCardIdx G r v` uses space `O(|(r, v)| + log |G|)`. -/
theorem treeSubtreeCardIdx_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => treeSubtreeCardIdx p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair (encPair encNat encNat) encGraph
  let S : (ℕ × ℕ) × Graph → ℕ :=
    fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : (ℕ × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S := natPairGraph_log2_le
  have hr : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.1) encP encNat S :=
    natPairGraph_fst1_inSpace
  have hv : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2) encP encNat S :=
    natPairGraph_snd1_inSpace
  have htotal : ComputableInSpace
      (fun G : Graph => (List.range G.vertices.length).countP (graphIsFirstVert G))
      encGraph encNat fun G => Nat.log2 (encGraph G).length :=
    (ComputableInSpace.countWith graphVertsLen_inSpace graphIsFirstVert_inSpace).weaken
      ⟨2, fun _ => by dsimp only; omega⟩
  obtain ⟨ct, hct⟩ := htotal.length_le
  have htotP : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph => (List.range p.2.vertices.length).countP (graphIsFirstVert p.2))
      encP encNat S :=
    computableInLogSpace_to_inSpace
      (htotal.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨ct, fun p => by have := hct p.2; dsimp only [S]; nlinarith⟩
  have htourLen : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph => treeEdgeTourLen p.2 (treeParentIdx p.2 p.1.1 p.1.2) p.1.2)
      encP encNat S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod treeParentIdx_inSpace hv)
      ((treeEdgeTourLen_inSpace.comp_logSpace_context
        (f := fun q : (ℕ × ℕ) × ((ℕ × ℕ) × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by
          have := log2_encPair_le (encPair encNat encNat) encGraph p
          dsimp only [encP, S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by
        have := log2_encPair_le (encPair encNat encNat) encGraph p; dsimp only [encP, S]; omega⟩
  refine (budget_ite (budget_natEq hv hr) htotP
    (budget_natDiv (budget_natSucc htourLen) (budget_const 2))).of_enc_eq fun p => ?_
  rw [treeSubtreeCardIdx_eq]
  by_cases h : p.1.2 = p.1.1 <;> simp [h]

/-- Computing `treeIsChildIdx G r v c` uses space `O(|(r, v, c)| + log |G|)`. -/
theorem treeIsChildIdx_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => treeIsChildIdx p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encBool
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat encNat) encNat
  have hadj : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphAdjIdx p.2 p.1.1.2 p.1.2)
      (encPair encT encGraph) encBool
      fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length :=
    (graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => ((p.1.1.2, p.1.2), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)))
          ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT]; omega⟩
  have hnePar := budget_finite (encC := encBool) Bool.not
    (budget_natEq natTripleGraph_snd1_inSpace natTripleGraph_treeParent_inSpace)
  refine (budget_boolAnd (budget_boolAnd natTripleGraph_firstVert_inSpace hadj)
    (budget_boolOr (budget_natEq natTripleGraph_fst12_inSpace natTripleGraph_fst11_inSpace)
      hnePar)).of_enc_eq fun p => ?_
  by_cases h : p.1.2 = treeParentIdx p.2 p.1.1.1 p.1.1.2 <;> simp [treeIsChildIdx_eq, h]

/-- Computing `treeNextChildIdx G r v c` uses space `O(|(r, v, c)| + log |G|)`. -/
theorem treeNextChildIdx_inSpace :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => treeNextChildIdx p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) (encOption encNat)
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat encNat) encNat
  let S : ((ℕ × ℕ) × ℕ) × Graph → ℕ := fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  have hnxt : ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphNextCyclicNeighbor p.2 p.1.2 p.1.1.2)
      (encPair encT encGraph) encNat S :=
    (graphNextCyclicNeighbor_inSpace.comp_logSpace_context
      (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => ((p.1.2, p.1.1.2), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _))))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT, S]; omega⟩
  have hfirstR : ComputableInSpace
      (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphNextCyclicNeighbor p.2 p.1.1.1 p.1.1.1)
      (encPair encT encGraph) encNat S :=
    (graphNextCyclicNeighbor_inSpace.comp_logSpace_context
      (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => ((p.1.1.1, p.1.1.1), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)))
          ((ComputableInLogSpace.fst encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _))))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT, S]; omega⟩
  refine (budget_ite (budget_natEq natTripleGraph_fst12_inSpace natTripleGraph_fst11_inSpace)
    (budget_ite (budget_natEq hnxt hfirstR) (budget_const none) (budget_optionSome hnxt))
    (budget_ite (budget_natEq hnxt natTripleGraph_treeParent_inSpace) (budget_const none)
      (budget_optionSome hnxt))).of_enc_eq
    fun p => ?_
  rw [treeNextChildIdx_eq]
  by_cases hvr : p.1.1.2 = p.1.1.1
  · simp only [hvr, decide_true, ↓reduceIte]
    by_cases h : graphNextCyclicNeighbor p.2 p.1.2 p.1.1.1 =
        graphNextCyclicNeighbor p.2 p.1.1.1 p.1.1.1 <;> simp [h]
  · simp only [hvr, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h : graphNextCyclicNeighbor p.2 p.1.2 p.1.1.2 =
        treeParentIdx p.2 p.1.1.1 p.1.1.2 <;> simp [h]

end Papers.arxiv_2408_10338
