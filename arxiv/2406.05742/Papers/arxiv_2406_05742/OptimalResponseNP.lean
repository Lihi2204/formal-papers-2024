module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.OptimalResponseDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# NP Membership of Optimal Response Variants

This module proves that `OptimalResponse`, `BipartiteOptimalResponse`, and
`ConnectedEqualBudgetBipartiteOptimalResponse` all belong to `NP` by certifying polynomial-time
computability of the bitmask, 2-coloring, and shortest-path-tree verifiers from
`OptimalResponseDefs`.

## Main results

* `Papers.arxiv_2406_05742.optimalResponse_mem_NP`: `OptimalResponse ∈ NP`.
* `Papers.arxiv_2406_05742.bipartiteOptimalResponse_mem_NP`: `BipartiteOptimalResponse ∈ NP`.
* `Papers.arxiv_2406_05742.connectedEqualBudgetBipartiteOptimalResponse_mem_NP`:
  `ConnectedEqualBudgetBipartiteOptimalResponse ∈ NP`.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem decide_eq_of_le (a b : ℕ) :
    decide (a = b) = (decide (a ≤ b) && decide (b ≤ a)) := by
  by_cases h : a = b
  · subst h; simp
  · by_cases h1 : a ≤ b
    · by_cases h2 : b ≤ a
      · omega
      · simp [h, h1, h2]
    · simp [h, h1]

private theorem binary_eq' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool := by
  have heq : (fun x => decide (f x = g x)) =
      fun x => decide (f x ≤ g x) && decide (g x ≤ f x) := funext fun x => decide_eq_of_le _ _
  rw [heq]
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' hf hg) (ComputableInPolyTime.binary_le' hg hf)

private theorem unary_eq' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool := by
  have heq : (fun x => decide (f x = g x)) = fun x => f x == g x := by
    funext x; by_cases h : f x = g x <;> simp [h]
  rw [heq]
  exact ComputableInPolyTime.unary_beq hf hg

private theorem computableInPolyTime_lookupTroops :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupTroops p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  let encIn := encPair (encList (encPair encNat encNat)) encNat
  have hpred : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.2)
      (encPair encIn (encPair encNat encNat)) encBool := by
    have heq : (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.2) =
        fun q => decide (q.2.1 = q.1.2) := by
      funext q; by_cases h : q.2.1 = q.1.2 <;> simp [h]
    rw [heq]
    exact binary_eq' (by fun_prop) (by fun_prop)
  have hfilt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.filter fun e => e.1 == p.2)
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.filterWith hpred ComputableInPolyTime.id'
      (ComputableInPolyTime.fst (encList (encPair encNat encNat)) encNat)
  have hmap : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => (p.1.filter fun e => e.1 == p.2).map Prod.snd)
      encIn (encList encNat) :=
    (ComputableInPolyTime.map (encA := encPair encNat encNat) (encB := encNat)
      (ComputableInPolyTime.snd encNat encNat)).comp hfilt
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_lookupTroops' {α : Type} {enc : α ↪ List Bool}
    {l : α → List (ℕ × ℕ)} {v : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList (encPair encNat encNat)))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => lookupTroops (l x) (v x)) enc encNat := by
  have hprod := hl.prod hv
  have hcomp := computableInPolyTime_lookupTroops.comp hprod
  have heq : ((fun p : List (ℕ × ℕ) × ℕ => lookupTroops p.1 p.2) ∘ fun x => (l x, v x)) =
      fun x => lookupTroops (l x) (v x) := rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_clearBit :
    ComputableInPolyTime (fun p : List Bool × ℕ => clearBit p.1 p.2)
      (encPair (encList encBool) encUnary) (encList encBool) := by
  let encIn := encPair (encList encBool) encUnary
  have hbody : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => if q.2 == q.1.2 then false else q.1.1.getD q.2 false)
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.const false)
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) false)
  have hlen : ComputableInPolyTime (fun p : List Bool × ℕ => List.range p.1.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hlen

private theorem computableInPolyTime_clearBit' {α : Type} {enc : α ↪ List Bool}
    {b : α → List Bool} {idx : α → ℕ}
    (hb : ComputableInPolyTime b enc (encList encBool))
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun x => clearBit (b x) (idx x)) enc (encList encBool) := by
  have hprod := hb.prod hidx
  have hcomp := computableInPolyTime_clearBit.comp hprod
  have heq : ((fun p : List Bool × ℕ => clearBit p.1 p.2) ∘ fun x => (b x, idx x)) =
      fun x => clearBit (b x) (idx x) := rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_maskNeighborSum :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ =>
        maskNeighborSum p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList (encPair encNat encNat))) (encList encBool))
        encUnary)
      encNat := by
  let encIn :=
    encPair (encPair (encPair encGraph (encList (encPair encNat encNat))) (encList encBool))
      encUnary
  let encQ := encPair encIn encUnary
  have hgQ : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ => q.1.1.1.1)
      encQ encGraph := by fun_prop
  have hiQ : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have hjQ : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have htrQ : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ => q.1.1.1.2)
      encQ (encList (encPair encNat encNat)) := by fun_prop
  have halQ : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ => q.1.1.2)
      encQ (encList encBool) := by fun_prop
  have hvsQ := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgQ
  have hviQ := ComputableInPolyTime.listGetDWithInput hvsQ hiQ 0
  have hvjQ := ComputableInPolyTime.listGetDWithInput hvsQ hjQ 0
  have hadjQ := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hgQ hviQ hvjQ
  have haliveQ := ComputableInPolyTime.listGetDWithInput halQ hjQ false
  have hlookQ := computableInPolyTime_lookupTroops' htrQ hvjQ
  have hterm : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ) × ℕ =>
        if q.1.1.1.1.adjBool (q.1.1.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.1.1.distinctVertices.getD q.2 0) && q.1.1.2.getD q.2 false then
          lookupTroops q.1.1.1.2 (q.1.1.1.1.distinctVertices.getD q.2 0)
        else 0) encQ encNat :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and' hadjQ haliveQ) hlookQ
      (ComputableInPolyTime.const 0)
  have hrng : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ =>
        List.range p.1.1.1.distinctVertices.length) encIn (encList encUnary) := by fun_prop
  have hmap := ComputableInPolyTime.mapWith hterm ComputableInPolyTime.id' hrng
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_maskNeighborSum' {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {tr : α → List (ℕ × ℕ)} {al : α → List Bool} {i : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (htr : ComputableInPolyTime tr enc (encList (encPair encNat encNat)))
    (hal : ComputableInPolyTime al enc (encList encBool))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => maskNeighborSum (g x) (tr x) (al x) (i x)) enc encNat := by
  have hp1 := hg.prod htr
  have hp2 := hp1.prod hal
  have hp3 := hp2.prod hi
  have hcomp := computableInPolyTime_maskNeighborSum.comp hp3
  have heq : ((fun p : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ =>
      maskNeighborSum p.1.1.1 p.1.1.2 p.1.2 p.2) ∘ fun x => (((g x, tr x), al x), i x)) =
      fun x => maskNeighborSum (g x) (tr x) (al x) (i x) := rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_maskTotalTroops :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool =>
        maskTotalTroops p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList (encPair encNat encNat))) (encList encBool))
      encNat := by
  let encIn := encPair (encPair encGraph (encList (encPair encNat encNat))) (encList encBool)
  let encQ := encPair encIn encUnary
  have hgQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.1.1.1)
      encQ encGraph := by fun_prop
  have htrQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.1.1.2)
      encQ (encList (encPair encNat encNat)) := by fun_prop
  have halQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.1.2)
      encQ (encList encBool) := by fun_prop
  have hiQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have hvsQ := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgQ
  have hviQ := ComputableInPolyTime.listGetDWithInput hvsQ hiQ 0
  have hterm : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ =>
        if q.1.2.getD q.2 false then
          lookupTroops q.1.1.2 (q.1.1.1.distinctVertices.getD q.2 0)
        else 0) encQ encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.listGetDWithInput halQ hiQ false)
      (computableInPolyTime_lookupTroops' htrQ hviQ)
      (ComputableInPolyTime.const 0)
  have hrng : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool =>
        List.range p.1.1.distinctVertices.length) encIn (encList encUnary) := by fun_prop
  have hmap := ComputableInPolyTime.mapWith hterm ComputableInPolyTime.id' hrng
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_maskTotalTroops' {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {tr : α → List (ℕ × ℕ)} {al : α → List Bool}
    (hg : ComputableInPolyTime g enc encGraph)
    (htr : ComputableInPolyTime tr enc (encList (encPair encNat encNat)))
    (hal : ComputableInPolyTime al enc (encList encBool)) :
    ComputableInPolyTime (fun x => maskTotalTroops (g x) (tr x) (al x)) enc encNat := by
  have hp1 := hg.prod htr
  have hp2 := hp1.prod hal
  have hcomp := computableInPolyTime_maskTotalTroops.comp hp2
  have heq : ((fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool =>
      maskTotalTroops p.1.1 p.1.2 p.2) ∘ fun x => ((g x, tr x), al x)) =
      fun x => maskTotalTroops (g x) (tr x) (al x) := rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_maskTerritories :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool =>
        maskTerritories p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList (encPair encNat encNat))) (encList encBool))
      encUnary := by
  let encIn := encPair (encPair encGraph (encList (encPair encNat encNat))) (encList encBool)
  let encQ := encPair encIn encUnary
  have hgQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.1.1.1)
      encQ encGraph := by fun_prop
  have htrQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.1.1.2)
      encQ (encList (encPair encNat encNat)) := by fun_prop
  have halQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.1.2)
      encQ (encList encBool) := by fun_prop
  have hiQ : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have hvsQ := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgQ
  have hviQ := ComputableInPolyTime.listGetDWithInput hvsQ hiQ 0
  have htest : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool) × ℕ =>
        q.1.2.getD q.2 false &&
          decide (0 < lookupTroops q.1.1.2 (q.1.1.1.distinctVertices.getD q.2 0)))
      encQ encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.listGetDWithInput halQ hiQ false)
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
        (computableInPolyTime_lookupTroops' htrQ hviQ))
  have hrng : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool =>
        List.range p.1.1.distinctVertices.length) encIn (encList encUnary) := by fun_prop
  exact ComputableInPolyTime.countPWith htest ComputableInPolyTime.id' hrng

private theorem computableInPolyTime_maskTerritories' {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {tr : α → List (ℕ × ℕ)} {al : α → List Bool}
    (hg : ComputableInPolyTime g enc encGraph)
    (htr : ComputableInPolyTime tr enc (encList (encPair encNat encNat)))
    (hal : ComputableInPolyTime al enc (encList encBool)) :
    ComputableInPolyTime (fun x => maskTerritories (g x) (tr x) (al x)) enc encUnary := by
  have hp1 := hg.prod htr
  have hp2 := hp1.prod hal
  have hcomp := computableInPolyTime_maskTerritories.comp hp2
  have heq : ((fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × List Bool =>
      maskTerritories p.1.1 p.1.2 p.2) ∘ fun x => ((g x, tr x), al x)) =
      fun x => maskTerritories (g x) (tr x) (al x) := rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_isVulnLataBool' {α : Type} {enc : α ↪ List Bool}
    {fx : α → OptimalResponseInstance} {al ar : α → List Bool} {fi : α → ℕ}
    (hfx : ComputableInPolyTime fx enc encOptimalResponseInstance)
    (hal : ComputableInPolyTime al enc (encList encBool))
    (har : ComputableInPolyTime ar enc (encList encBool))
    (hfi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun a => isVulnLataBool (fx a) (al a) (ar a) (fi a)) enc encBool := by
  have hg := encOptimalResponseInstance_graph_polyTime hfx
  have hlt := encOptimalResponseInstance_lataTroops_polyTime hfx
  have hrt := encOptimalResponseInstance_rajTroops_polyTime hfx
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg
  have hn := (ComputableInPolyTime.length encNat).comp hvs
  have hvi := ComputableInPolyTime.listGetDWithInput hvs hfi 0
  have ht : ComputableInPolyTime
      (fun a => if (ar a).getD (fi a) false then
        lookupTroops (fx a).rajTroops ((fx a).graph.distinctVertices.getD (fi a) 0) else 0)
      enc encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.listGetDWithInput har hfi false)
      (computableInPolyTime_lookupTroops' hrt hvi)
      (ComputableInPolyTime.const 0)
  have hns := computableInPolyTime_maskNeighborSum' hg hlt hal hfi
  have h1 := ComputableInPolyTime.unary_lt' hfi hn
  have h2 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) ht
  have h3 := ComputableInPolyTime.binary_lt' ht hns
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

private theorem computableInPolyTime_isVulnRajBool' {α : Type} {enc : α ↪ List Bool}
    {fx : α → OptimalResponseInstance} {al ar : α → List Bool} {fi : α → ℕ}
    (hfx : ComputableInPolyTime fx enc encOptimalResponseInstance)
    (hal : ComputableInPolyTime al enc (encList encBool))
    (har : ComputableInPolyTime ar enc (encList encBool))
    (hfi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun a => isVulnRajBool (fx a) (al a) (ar a) (fi a)) enc encBool := by
  have hg := encOptimalResponseInstance_graph_polyTime hfx
  have hlt := encOptimalResponseInstance_lataTroops_polyTime hfx
  have hrt := encOptimalResponseInstance_rajTroops_polyTime hfx
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg
  have hn := (ComputableInPolyTime.length encNat).comp hvs
  have hvi := ComputableInPolyTime.listGetDWithInput hvs hfi 0
  have ht : ComputableInPolyTime
      (fun a => if (al a).getD (fi a) false then
        lookupTroops (fx a).lataTroops ((fx a).graph.distinctVertices.getD (fi a) 0) else 0)
      enc encNat :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.listGetDWithInput hal hfi false)
      (computableInPolyTime_lookupTroops' hlt hvi)
      (ComputableInPolyTime.const 0)
  have hns := computableInPolyTime_maskNeighborSum' hg hrt har hfi
  have h1 := ComputableInPolyTime.unary_lt' hfi hn
  have h2 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) ht
  have h3 := ComputableInPolyTime.binary_lt' ht hns
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

private theorem encSimState_len_eq (a₁ a₂ b₁ b₂ : List Bool) (o₁ o₂ : Bool)
    (h₁ : a₁.length = a₂.length) (h₂ : b₁.length = b₂.length) :
    (encPair (encPair (encList encBool) (encList encBool)) encBool ((a₁, b₁), o₁)).length =
      (encPair (encPair (encList encBool) (encList encBool)) encBool ((a₂, b₂), o₂)).length := by
  simp only [encPair_apply, List.length_append, length_frame, encList_encBool_length,
    encBool_apply, List.length_singleton, h₁, h₂]

private theorem computableInPolyTime_validPlacementBool :
    ComputableInPolyTime validPlacementBool encOptimalResponseInstance encBool := by
  have hg := encOptimalResponseInstance_graph_polyTime
    (ComputableInPolyTime.id' (encIn := encOptimalResponseInstance))
  have hbl := encOptimalResponseInstance_budgetLata_polyTime
    (ComputableInPolyTime.id' (encIn := encOptimalResponseInstance))
  have hbr := encOptimalResponseInstance_budgetRaj_polyTime
    (ComputableInPolyTime.id' (encIn := encOptimalResponseInstance))
  have hlt := encOptimalResponseInstance_lataTroops_polyTime
    (ComputableInPolyTime.id' (encIn := encOptimalResponseInstance))
  have hrt := encOptimalResponseInstance_rajTroops_polyTime
    (ComputableInPolyTime.id' (encIn := encOptimalResponseInstance))
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg
  have hn := (ComputableInPolyTime.length encNat).comp hvs
  have hallT := ComputableInPolyTime.replicate hn
    (ComputableInPolyTime.const (encIn := encOptimalResponseInstance) (encOut := encBool) true)
  have htl := ComputableInPolyTime.binary_le'
    (computableInPolyTime_maskTotalTroops' hg hlt hallT) hbl
  have htr := ComputableInPolyTime.binary_le'
    (computableInPolyTime_maskTotalTroops' hg hrt hallT) hbr
  have hdisjBody : ComputableInPolyTime
      (fun q : OptimalResponseInstance × ℕ =>
        let v := q.1.graph.distinctVertices.getD q.2 0
        decide (lookupTroops q.1.lataTroops v = 0) ||
          decide (lookupTroops q.1.rajTroops v = 0))
      (encPair encOptimalResponseInstance encUnary) encBool := by
    have hq1 : ComputableInPolyTime (fun q : OptimalResponseInstance × ℕ => q.1)
        (encPair encOptimalResponseInstance encUnary) encOptimalResponseInstance :=
      ComputableInPolyTime.fst _ _
    have hq2 : ComputableInPolyTime (fun q : OptimalResponseInstance × ℕ => q.2)
        (encPair encOptimalResponseInstance encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hv := ComputableInPolyTime.listGetDWithInput
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        (encOptimalResponseInstance_graph_polyTime hq1)) hq2 0
    exact ComputableInPolyTime.bool_or'
      (binary_eq'
        (computableInPolyTime_lookupTroops' (encOptimalResponseInstance_lataTroops_polyTime hq1) hv)
        (ComputableInPolyTime.const 0))
      (binary_eq'
        (computableInPolyTime_lookupTroops' (encOptimalResponseInstance_rajTroops_polyTime hq1) hv)
        (ComputableInPolyTime.const 0))
  have hdisj := ComputableInPolyTime.allWith hdisjBody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hn)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' htl htr) hdisj

private theorem computableInPolyTime_orCheck :
    ComputableInPolyTime orCheck
      (encPair encOptimalResponseInstance (encList encUnary)) encBool := by
  let encP := encPair encOptimalResponseInstance (encList encUnary)
  let encSt := encPair (encPair (encList encBool) (encList encBool)) encBool
  have hxP : ComputableInPolyTime (fun p : OptimalResponseInstance × List ℕ => p.1)
      encP encOptimalResponseInstance := ComputableInPolyTime.fst _ _
  have hwP : ComputableInPolyTime (fun p : OptimalResponseInstance × List ℕ => p.2)
      encP (encList encUnary) := ComputableInPolyTime.snd _ _
  have hgP := encOptimalResponseInstance_graph_polyTime hxP
  have hltP := encOptimalResponseInstance_lataTroops_polyTime hxP
  have hrtP := encOptimalResponseInstance_rajTroops_polyTime hxP
  have hrpP := encOptimalResponseInstance_rajPlan_polyTime hxP
  have hvsP := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgP
  have hnP := (ComputableInPolyTime.length encNat).comp hvsP
  have hwlenP := (ComputableInPolyTime.length encUnary).comp hwP
  have hinitSt : ComputableInPolyTime
      (fun p : OptimalResponseInstance × List ℕ =>
        ((List.replicate p.1.graph.distinctVertices.length true,
          List.replicate p.1.graph.distinctVertices.length true), true))
      encP encSt :=
    ((ComputableInPolyTime.replicate hnP (ComputableInPolyTime.const true)).prod
      (ComputableInPolyTime.replicate hnP (ComputableInPolyTime.const true))).prod
      (ComputableInPolyTime.const true)
  have hstep1 : ComputableInPolyTime
      (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
        simStep1 q.1.1 q.1.2 q.2)
      (encPair (encPair encP encSt) encUnary) encSt := by
    let encQ := encPair (encPair encP encSt) encUnary
    have hfx : ComputableInPolyTime
        (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
          q.1.1.1) encQ encOptimalResponseInstance := by fun_prop
    have hfw : ComputableInPolyTime
        (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
          q.1.1.2) encQ (encList encUnary) := by fun_prop
    have hal : ComputableInPolyTime
        (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
          q.1.2.1.1) encQ (encList encBool) := by fun_prop
    have har : ComputableInPolyTime
        (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
          q.1.2.1.2) encQ (encList encBool) := by fun_prop
    have hok : ComputableInPolyTime
        (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
          q.1.2.2) encQ encBool := by fun_prop
    have hr : ComputableInPolyTime
        (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
          q.2) encQ encUnary := by fun_prop
    have hidxL := ComputableInPolyTime.listGetDWithInput hfw hr 0
    have hvalL := computableInPolyTime_isVulnLataBool' hfx hal har hidxL
    have har1 := ComputableInPolyTime.ite' hvalL (computableInPolyTime_clearBit' har hidxL) har
    have hok1 := ComputableInPolyTime.bool_and' hok hvalL
    have hvsQ := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (encOptimalResponseInstance_graph_polyTime hfx)
    have hrpQ := encOptimalResponseInstance_rajPlan_polyTime hfx
    have hvR := ComputableInPolyTime.listGetDWithInput hrpQ hr 0
    have hidxR := ComputableInPolyTime.idxOfWithInput hvsQ hvR
    have hvalR := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hr ((ComputableInPolyTime.length encNat).comp hrpQ))
      (computableInPolyTime_isVulnRajBool' hfx hal har1 hidxR)
    have hal1 := ComputableInPolyTime.ite' hvalR (computableInPolyTime_clearBit' hal hidxR) hal
    exact (hal1.prod har1).prod hok1
  have hst1 : ComputableInPolyTime
      (fun p : OptimalResponseInstance × List ℕ =>
        (List.range p.2.length).foldl (simStep1 p)
          ((List.replicate p.1.graph.distinctVertices.length true,
            List.replicate p.1.graph.distinctVertices.length true), true))
      encP encSt :=
    ComputableInPolyTime.foldlWith_of_bounded_growth ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hwlenP) hinitSt hstep1 (PolyBounded.const 0)
      (fun p st r _ => by
        have hlen := simStep1_lengths p st r
        rw [Nat.add_zero]
        exact le_of_eq (encSimState_len_eq _ _ _ _ _ _ hlen.1 hlen.2))
  have hstep2 : ComputableInPolyTime
      (fun q : (OptimalResponseInstance × ((List Bool × List Bool) × Bool)) × ℕ =>
        simStep2 q.1.1 q.1.2 q.2)
      (encPair (encPair encOptimalResponseInstance encSt) encNat) encSt := by
    let encQ := encPair (encPair encOptimalResponseInstance encSt) encNat
    have hfx : ComputableInPolyTime
        (fun q : (OptimalResponseInstance × ((List Bool × List Bool) × Bool)) × ℕ => q.1.1)
        encQ encOptimalResponseInstance := by fun_prop
    have hal : ComputableInPolyTime
        (fun q : (OptimalResponseInstance × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2.1.1)
        encQ (encList encBool) := by fun_prop
    have har : ComputableInPolyTime
        (fun q : (OptimalResponseInstance × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2.1.2)
        encQ (encList encBool) := by fun_prop
    have hok : ComputableInPolyTime
        (fun q : (OptimalResponseInstance × ((List Bool × List Bool) × Bool)) × ℕ => q.1.2.2)
        encQ encBool := by fun_prop
    have hvR : ComputableInPolyTime
        (fun q : (OptimalResponseInstance × ((List Bool × List Bool) × Bool)) × ℕ => q.2)
        encQ encNat := by fun_prop
    have hvsQ := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (encOptimalResponseInstance_graph_polyTime hfx)
    have hidxR := ComputableInPolyTime.idxOfWithInput hvsQ hvR
    have hvalR := computableInPolyTime_isVulnRajBool' hfx hal har hidxR
    have hal1 := ComputableInPolyTime.ite' hvalR (computableInPolyTime_clearBit' hal hidxR) hal
    exact (hal1.prod har).prod hok
  have hst2 : ComputableInPolyTime
      (fun p : OptimalResponseInstance × List ℕ =>
        (p.1.rajPlan.drop p.2.length).foldl (simStep2 p.1)
          ((List.range p.2.length).foldl (simStep1 p)
            ((List.replicate p.1.graph.distinctVertices.length true,
              List.replicate p.1.graph.distinctVertices.length true), true)))
      encP encSt :=
    ComputableInPolyTime.foldlWith_of_bounded_growth hxP
      (ComputableInPolyTime.listDropWithInput hrpP hwlenP) hst1 hstep2 (PolyBounded.const 0)
      (fun p st vR _ => by
        have hlen := simStep2_lengths p.1 st vR
        rw [Nat.add_zero]
        exact le_of_eq (encSimState_len_eq _ _ _ _ _ _ hlen.1 hlen.2))
  have hnoVulnBody : ComputableInPolyTime
      (fun q : ((OptimalResponseInstance × List ℕ) × ((List Bool × List Bool) × Bool)) × ℕ =>
        !(isVulnLataBool q.1.1.1 q.1.2.1.1 q.1.2.1.2 q.2))
      (encPair (encPair encP encSt) encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_isVulnLataBool' (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop))
  have hnoVuln := ComputableInPolyTime.allWith hnoVulnBody (ComputableInPolyTime.id'.prod hst1)
    (ComputableInPolyTime.range.comp hnP)
  have hwltBody : ComputableInPolyTime
      (fun q : (OptimalResponseInstance × List ℕ) × ℕ =>
        decide (q.2 < q.1.1.graph.distinctVertices.length))
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (by fun_prop)
      ((ComputableInPolyTime.length encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
          (encOptimalResponseInstance_graph_polyTime (by fun_prop))))
  have hwlt := ComputableInPolyTime.allWith hwltBody ComputableInPolyTime.id' hwP
  have hvp := computableInPolyTime_validPlacementBool.comp hxP
  have hst2L := hst2.fst'.fst'
  have hst2R := hst2.fst'.snd'
  have hst2Ok := hst2.snd'
  have hterrL := computableInPolyTime_maskTerritories' hgP hltP hst2L
  have hterrR := computableInPolyTime_maskTerritories' hgP hrtP hst2R
  have htrL := computableInPolyTime_maskTotalTroops' hgP hltP hst2L
  have htrR := computableInPolyTime_maskTotalTroops' hgP hrtP hst2R
  have hwin := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_lt' hterrR hterrL)
    (ComputableInPolyTime.bool_and' (unary_eq' hterrL hterrR)
      (ComputableInPolyTime.binary_lt' htrR htrL))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hvp hwlt) hst2Ok) hnoVuln) hwin

private theorem computableInPolyTime_bipartiteCheck :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List Bool => bipartiteCheck p.1 p.2)
      (encPair encGraph (encList encBool)) encBool := by
  let encP := encPair encGraph (encList encBool)
  let encQ1 := encPair encP encUnary
  let encQ2 := encPair encQ1 encUnary
  have hgP : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List Bool => p.1)
      encP encGraph := ComputableInPolyTime.fst _ _
  have hnP := (ComputableInPolyTime.length encNat).comp
    (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgP)
  have hgQ1 : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List Bool) × ℕ => q.1.1)
      encQ1 encGraph := (ComputableInPolyTime.fst _ _).fst'
  have hnQ1 := (ComputableInPolyTime.length encNat).comp
    (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgQ1)
  have hinner2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ =>
        !(q.1.1.1.adjBool (q.1.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.1.distinctVertices.getD q.2 0)) ||
          decide (q.1.1.2.getD q.1.2 false ≠ q.1.1.2.getD q.2 false))
      encQ2 encBool := by
    have hg : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => q.1.1.1)
        encQ2 encGraph := by fun_prop
    have hcol : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => q.1.1.2)
        encQ2 (encList encBool) := by fun_prop
    have hi : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => q.1.2)
        encQ2 encUnary := by fun_prop
    have hj : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => q.2)
        encQ2 encUnary := by fun_prop
    have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hg
    have hvi := ComputableInPolyTime.listGetDWithInput hvs hi 0
    have hvj := ComputableInPolyTime.listGetDWithInput hvs hj 0
    have hadj := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hg hvi hvj
    have hci := ComputableInPolyTime.listGetDWithInput hcol hi false
    have hcj := ComputableInPolyTime.listGetDWithInput hcol hj false
    have hne : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ =>
          decide (q.1.1.2.getD q.1.2 false ≠ q.1.1.2.getD q.2 false)) encQ2 encBool := by
      have heq : (fun q : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ =>
          decide (q.1.1.2.getD q.1.2 false ≠ q.1.1.2.getD q.2 false)) =
          fun q => (q.1.1.2.getD q.1.2 false && !(q.1.1.2.getD q.2 false)) ||
            (!(q.1.1.2.getD q.1.2 false) && q.1.1.2.getD q.2 false) := by
        funext q
        cases q.1.1.2.getD q.1.2 false <;> cases q.1.1.2.getD q.2 false <;> decide
      rw [heq]
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and' hci (ComputableInPolyTime.bool_not.comp hcj))
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hci) hcj)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj) hne
  have hinner1 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List Bool) × ℕ =>
        (List.range q.1.1.distinctVertices.length).all fun j =>
          !(q.1.1.adjBool (q.1.1.distinctVertices.getD q.2 0)
              (q.1.1.distinctVertices.getD j 0)) ||
            decide (q.1.2.getD q.2 false ≠ q.1.2.getD j false))
      encQ1 encBool :=
    ComputableInPolyTime.allWith hinner2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hnQ1)
  have hall := ComputableInPolyTime.allWith hinner1 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hnP)
  have hlen := unary_eq'
    ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.snd _ _)) hnP
  exact ComputableInPolyTime.bool_and' hlen hall

private theorem computableInPolyTime_connectedCheck :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (List ℕ × List ℕ) => connectedCheck p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair (encList encUnary) (encList encUnary))) encBool := by
  let encP := encPair encGraph (encPair (encList encUnary) (encList encUnary))
  let encQ := encPair encP encUnary
  have hgP : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (List ℕ × List ℕ) => p.1)
      encP encGraph := ComputableInPolyTime.fst _ _
  have hpP : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (List ℕ × List ℕ) => p.2.1)
      encP (encList encUnary) := (ComputableInPolyTime.snd _ _).fst'
  have hdP : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (List ℕ × List ℕ) => p.2.2)
      encP (encList encUnary) := (ComputableInPolyTime.snd _ _).snd'
  have hnP := (ComputableInPolyTime.length encNat).comp
    (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgP)
  have h1 := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hnP
  have h2 := unary_eq' ((ComputableInPolyTime.length encUnary).comp hpP) hnP
  have h3 := unary_eq' ((ComputableInPolyTime.length encUnary).comp hdP) hnP
  have h4 := unary_eq'
    (ComputableInPolyTime.listGetDWithInput hdP (ComputableInPolyTime.const 0) 0)
    (ComputableInPolyTime.const 0)
  have hbody : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × (List ℕ × List ℕ)) × ℕ =>
        decide (q.2 = 0) ||
          let p := q.1.2.1.getD q.2 0
          decide (p < q.1.1.distinctVertices.length) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.2 0)
              (q.1.1.distinctVertices.getD p 0) &&
            decide (q.1.2.2.getD q.2 0 = q.1.2.2.getD p 0 + 1))
      encQ encBool := by
    have hgQ : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × (List ℕ × List ℕ)) × ℕ => q.1.1)
        encQ encGraph := by fun_prop
    have hpQ : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × (List ℕ × List ℕ)) × ℕ => q.1.2.1)
        encQ (encList encUnary) := by fun_prop
    have hdQ : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × (List ℕ × List ℕ)) × ℕ => q.1.2.2)
        encQ (encList encUnary) := by fun_prop
    have hiQ : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × (List ℕ × List ℕ)) × ℕ => q.2)
        encQ encUnary := by fun_prop
    have hvsQ := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hgQ
    have hnQ := (ComputableInPolyTime.length encNat).comp hvsQ
    have hpVal := ComputableInPolyTime.listGetDWithInput hpQ hiQ 0
    have hvi := ComputableInPolyTime.listGetDWithInput hvsQ hiQ 0
    have hvp := ComputableInPolyTime.listGetDWithInput hvsQ hpVal 0
    have hadj := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hgQ hvi hvp
    have hdi := ComputableInPolyTime.listGetDWithInput hdQ hiQ 0
    have hdp := ComputableInPolyTime.listGetDWithInput hdQ hpVal 0
    have hdp1 := ComputableInPolyTime.unary_add' hdp (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.bool_or'
      (unary_eq' hiQ (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt' hpVal hnQ) hadj)
        (unary_eq' hdi hdp1))
  have hall := ComputableInPolyTime.allWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hnP)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' h1 h2) h3) h4) hall

/-! ### NP membership theorems -/

/-- **Optimal Response** belongs to `NP` (`arXiv:2406.05742`, Section 3). -/
theorem optimalResponse_mem_NP :
    OptimalResponse ∈ NP encOptimalResponseInstance :=
  mem_NP_of_check (Decoder.list Decoder.unary) computableInPolyTime_orCheck
    orCheck_sound orCheck_complete

/-- **Bipartite Optimal Response** belongs to `NP` (`arXiv:2406.05742`, Theorem `thm:or`). -/
theorem bipartiteOptimalResponse_mem_NP :
    BipartiteOptimalResponse ∈ NP encOptimalResponseInstance := by
  let D := Decoder.pair (Decoder.list Decoder.unary) (Decoder.list Decoder.bool)
  have hpoly : ComputableInPolyTime bipOrCheck
      (encPair encOptimalResponseInstance (encPair (encList encUnary) (encList encBool)))
      encBool := by
    let encIn := encPair encOptimalResponseInstance (encPair (encList encUnary) (encList encBool))
    have hx : ComputableInPolyTime
        (fun p : OptimalResponseInstance × (List ℕ × List Bool) => p.1)
        encIn encOptimalResponseInstance := ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime
        (fun p : OptimalResponseInstance × (List ℕ × List Bool) => p.2.1)
        encIn (encList encUnary) := (ComputableInPolyTime.snd _ _).fst'
    have hcol : ComputableInPolyTime
        (fun p : OptimalResponseInstance × (List ℕ × List Bool) => p.2.2)
        encIn (encList encBool) := (ComputableInPolyTime.snd _ _).snd'
    have hg := encOptimalResponseInstance_graph_polyTime hx
    have hbip := computableInPolyTime_bipartiteCheck.comp (hg.prod hcol)
    have hor := computableInPolyTime_orCheck.comp (hx.prod hw)
    exact ComputableInPolyTime.bool_and' hbip hor
  refine mem_NP_of_check
    (p := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + 12) D hpoly ?_ ?_
  · intro x ⟨w, col⟩ h
    simp only [bipOrCheck_eq, Bool.and_eq_true] at h
    exact ⟨bipartiteCheck_sound x.graph col h.1, orCheck_sound x w h.2⟩
  · intro x ⟨hbip, hor⟩
    obtain ⟨w, hwok, hwlen, hwlt⟩ := orCheck_complete_witness x hor
    obtain ⟨col, hcolok, hcollen⟩ := bipartiteCheck_complete x.graph hbip
    refine ⟨(w, col), by simp [bipOrCheck_eq, hcolok, hwok], ?_⟩
    set L := (encOptimalResponseInstance x).length
    have hn_le : x.graph.distinctVertices.length ≤ L := length_distinctVertices_le_encOR x
    have h1 := encList_encUnary_length_le w L fun i hi => (Nat.le_of_lt (hwlt i hi)).trans hn_le
    have h2 : w.length * (2 * L + 1) ≤ L * (2 * L + 1) :=
      Nat.mul_le_mul_right _ (hwlen.trans hn_le)
    have h3 : (encList encBool col).length = 3 * x.graph.distinctVertices.length := by
      rw [encList_encBool_length, hcollen]
    simp only [encPair_apply, List.length_append, length_frame, h3, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith

/-- **Connected Equal-Budget Bipartite Optimal Response** belongs to `NP`
(`arXiv:2406.05742`, Section 3 Remark). -/
theorem connectedEqualBudgetBipartiteOptimalResponse_mem_NP :
    ConnectedEqualBudgetBipartiteOptimalResponse ∈ NP encOptimalResponseInstance := by
  let D := Decoder.pair
    (Decoder.pair (Decoder.list Decoder.unary) (Decoder.list Decoder.bool))
    (Decoder.pair (Decoder.list Decoder.unary) (Decoder.list Decoder.unary))
  let encW := encPair (encPair (encList encUnary) (encList encBool))
    (encPair (encList encUnary) (encList encUnary))
  have hpoly : ComputableInPolyTime connEqBipOrCheck
      (encPair encOptimalResponseInstance encW) encBool := by
    let encIn := encPair encOptimalResponseInstance encW
    have hx : ComputableInPolyTime
        (fun p : OptimalResponseInstance × ((List ℕ × List Bool) × (List ℕ × List ℕ)) => p.1)
        encIn encOptimalResponseInstance := ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime
        (fun p : OptimalResponseInstance × ((List ℕ × List Bool) × (List ℕ × List ℕ)) => p.2.1.1)
        encIn (encList encUnary) := (ComputableInPolyTime.snd _ _).fst'.fst'
    have hcol : ComputableInPolyTime
        (fun p : OptimalResponseInstance × ((List ℕ × List Bool) × (List ℕ × List ℕ)) => p.2.1.2)
        encIn (encList encBool) := (ComputableInPolyTime.snd _ _).fst'.snd'
    have htree : ComputableInPolyTime
        (fun p : OptimalResponseInstance × ((List ℕ × List Bool) × (List ℕ × List ℕ)) => p.2.2)
        encIn (encPair (encList encUnary) (encList encUnary)) :=
      (ComputableInPolyTime.snd _ _).snd'
    have hg := encOptimalResponseInstance_graph_polyTime hx
    have hconn := computableInPolyTime_connectedCheck.comp (hg.prod htree)
    have hbud := binary_eq'
      (encOptimalResponseInstance_budgetLata_polyTime hx)
      (encOptimalResponseInstance_budgetRaj_polyTime hx)
    have hbip := computableInPolyTime_bipartiteCheck.comp (hg.prod hcol)
    have hor := computableInPolyTime_orCheck.comp (hx.prod hw)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hconn hbud) hbip) hor
  refine mem_NP_of_check
    (p := Polynomial.C 40 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + 40) D hpoly ?_ ?_
  · intro x ⟨⟨w, col⟩, ⟨par, dist⟩⟩ h
    simp only [connEqBipOrCheck_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨connectedCheck_sound x.graph par dist h.1.1.1, h.1.1.2,
      bipartiteCheck_sound x.graph col h.1.2, orCheck_sound x w h.2⟩
  · intro x ⟨hconn, hbud, hbip, hor⟩
    obtain ⟨w, hwok, hwlen, hwlt⟩ := orCheck_complete_witness x hor
    obtain ⟨col, hcolok, hcollen⟩ := bipartiteCheck_complete x.graph hbip
    obtain ⟨par, dist, htreeok, hplen, hdlen, hplt, hdlt⟩ := connectedCheck_complete x.graph hconn
    refine ⟨((w, col), (par, dist)),
      by simp [connEqBipOrCheck_eq, htreeok, hbud, hcolok, hwok], ?_⟩
    set L := (encOptimalResponseInstance x).length
    have hn_le : x.graph.distinctVertices.length ≤ L := length_distinctVertices_le_encOR x
    have hw_b := (encList_encUnary_length_le w L
      fun i hi => (Nat.le_of_lt (hwlt i hi)).trans hn_le).trans
      (Nat.mul_le_mul_right _ (hwlen.trans hn_le))
    have hp_b := (encList_encUnary_length_le par L
      fun i hi => (Nat.le_of_lt (hplt i hi)).trans hn_le).trans
      (Nat.mul_le_mul_right _ (hplen.trans_le hn_le))
    have hd_b := (encList_encUnary_length_le dist L
      fun i hi => (Nat.le_of_lt (hdlt i hi)).trans hn_le).trans
      (Nat.mul_le_mul_right _ (hdlen.trans_le hn_le))
    have hcol_b : (encList encBool col).length = 3 * x.graph.distinctVertices.length := by
      rw [encList_encBool_length, hcollen]
    simp only [encPair_apply, List.length_append, length_frame, hcol_b,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    nlinarith

end Papers.arxiv_2406_05742
