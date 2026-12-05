module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.HypercubeDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.Bits.Halving
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Polynomial-Time Computability of the Hypercube Reduction (Theorem 12)

This module proves `computableInPolyTime_hypercubeReduction`, establishing that
`hypercubeReduction μ` is polynomial-time computable in `Turing.MultiTapeTM.ComputableInPolyTime`
using explicit machine combinators on `encPair` and `encList`.

## Main results

* `Papers.arxiv_2401_13359.computableInPolyTime_hypercubeReduction`: polynomial-time
  computability of `hypercubeReduction μ`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

private theorem hc_div3_pt :
    ComputableInPolyTime (fun m : ℕ => m / 3) encUnary encUnary := by
  have hf : ComputableInPolyTime
      (fun m : ℕ => ((List.range m).filter fun i => decide (3 * i + 3 ≤ m)).length)
      encUnary encUnary :=
    (length_list encUnary).comp'
      (filterWithInput (range.comp' id')
        (unary_le' (unary_add' (unary_mul' (const 3) (snd' id')) (const 3)) (fst' id')))
  have heq : (fun m : ℕ => ((List.range m).filter fun i => decide (3 * i + 3 ≤ m)).length) =
      (fun m : ℕ => m / 3) := funext fun m => by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hfs : ((List.range m).filter fun i => decide (3 * i + 3 ≤ m)).toFinset =
        Finset.range (m / 3) := by
      ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Finset.mem_range]; omega
    rw [hfs, Finset.card_range]
  exact heq ▸ hf

private theorem hc_div2_pt :
    ComputableInPolyTime (fun m : ℕ => m / 2) encUnary encUnary := by
  have hf : ComputableInPolyTime
      (fun m : ℕ => ((List.range m).filter fun i => decide (2 * i + 2 ≤ m)).length)
      encUnary encUnary :=
    (length_list encUnary).comp'
      (filterWithInput (range.comp' id')
        (unary_le' (unary_add' (unary_mul' (const 2) (snd' id')) (const 2)) (fst' id')))
  have heq : (fun m : ℕ => ((List.range m).filter fun i => decide (2 * i + 2 ≤ m)).length) =
      (fun m : ℕ => m / 2) := funext fun m => by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hfs : ((List.range m).filter fun i => decide (2 * i + 2 ≤ m)).toFinset =
        Finset.range (m / 2) := by
      ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Finset.mem_range]; omega
    rw [hfs, Finset.card_range]
  exact heq ▸ hf

private theorem hc_bits_getD_eq_testBit (n k : ℕ) : n.bits.getD k false = n.testBit k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => rw [Nat.bits_eq_nil_iff.mpr rfl]; simp
    | succ m =>
      rw [Nat.bits_of_pos (by omega), List.getD_cons_zero, Nat.testBit_zero]
  | succ k ih =>
    cases n with
    | zero => rw [Nat.bits_eq_nil_iff.mpr rfl]; simp
    | succ m =>
      rw [Nat.bits_of_pos (by omega), List.getD_cons_succ, ih, Nat.testBit_succ]

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hc_testBit_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2) (encPair encNat encUnary) encBool :=
  (bitsGetDWithInput (natBits.comp' (fst' id')) (snd' id') false).of_enc_eq fun p =>
    congrArg encBool (hc_bits_getD_eq_testBit p.1 p.2).symm

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcDist_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcDist p.1 p.2) (encPair encUnary encNat) encUnary := by
  refine (length_list encUnary).comp' (filterWithInput
    (range.comp' (unary_mul' (const 8) (fst' id'))) ?_)
  exact bool_not.comp' (hc_testBit_pt.comp' ((snd' (fst' id')).prod (snd' id')))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcComp_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcComp p.1 p.2) (encPair encUnary encNat) encNat :=
  binary_xor' (snd' id')
    (binary_sub' (binary_two_pow.comp' (unary_mul' (const 8) (fst' id'))) (const 1))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcPair_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcPair p.1 p.2) (encPair encUnary encNat) encNat := by
  have h2m := binary_two_pow.comp' (fst' (id' (encIn := encPair encUnary encNat)))
  exact binary_add' (binary_mul' (snd' id') h2m)
    (binary_xor' (snd' id') (binary_sub' h2m (const 1)))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcPort_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcPort p.1 p.2) (encPair encUnary encNat) encNat := by
  have h26m := binary_two_pow.comp'
    (unary_mul' (const 6) (fst' (id' (encIn := encPair encUnary encNat))))
  exact binary_add' (binary_mul' hcPair_pt h26m) (binary_sub' h26m (const 1))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcClause_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcClause p.1 p.2) (encPair encUnary encNat) encNat := by
  have hb := hcPair_pt
  have hs := binary_two_pow.comp'
    (unary_mul' (const 2) (fst' (id' (encIn := encPair encUnary encNat))))
  exact binary_add' (binary_mul' (binary_add' (binary_mul' (binary_add' (binary_mul' hb hs) hb)
    hs) hb) hs) (binary_sub' hs (const 1))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcElem_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcElem p.1 p.2) (encPair encUnary encNat) encNat := by
  have hb := hcPair_pt
  have hs := binary_two_pow.comp'
    (unary_mul' (const 2) (fst' (id' (encIn := encPair encUnary encNat))))
  exact binary_add' (binary_mul' (binary_add' (binary_mul' (binary_add' (binary_mul' hb hs) hb)
    hs) hb) hs) hb

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcPairUp_pt :
    ComputableInPolyTime hcPairUp (encList encNat) (encList (encPair encNat encNat)) :=
  mapWithInput (range.comp' (hc_div2_pt.comp' (length_list encNat)))
    ((listGetDWithInput (fst' id') (unary_mul' (const 2) (snd' id')) 0).prod
      (listGetDWithInput (fst' id')
        (unary_add' (unary_mul' (const 2) (snd' id')) (const 1)) 0))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcPortList_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcPortList p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) :=
  mapWithInput (range.comp' (snd' id'))
    (hcPort_pt.comp' ((fst' (fst' id')).prod (unary_to_binary.comp' (snd' id'))))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcElemAssocList_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcElemAssocList p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  refine flatMapWithInput (range.comp' (unary_mul' (const 3) (snd' id'))) ?_
  have he := hcElem_pt.comp'
    ((fst' (fst' (id' (encIn := encPair (encPair encUnary encUnary) encUnary)))).prod
      (unary_to_binary.comp' (snd' id')))
  exact cons' he (cons' (binary_xor' he (const 1)) (cons' (binary_xor' he (const 2)) (const [])))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcWEven_pt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => hcWEven p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encNat) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hfilt : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => hcWEven p.1.1 p.1.2 p.2)
      encIn (encList encUnary) := by
    refine filterWithInput (range.comp' (fst' (fst' (id' (encIn := encIn))))) ?_
    have hm := snd' (fst' (fst' (id' (encIn := encPair encIn encUnary))))
    have hn := snd' (fst' (id' (encIn := encPair encIn encUnary)))
    have hv := unary_to_binary.comp' (snd' (id' (encIn := encPair encIn encUnary)))
    have hd := hcDist_pt.comp' (hm.prod hv)
    have hex := hcElemAssocList_pt.comp' (hm.prod hn)
    have hc1 := unary_le' (unary_sub' (unary_mul' (const 4) hm) (const 3)) hd
    have hc2 := unary_le' hd (unary_add' (unary_mul' (const 4) hm) (const 3))
    have hc3 := decide_eq' (binary_mod.comp' ((unary_to_binary.comp' hd).prod (const 2))) (const 0)
    have h123 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        decide (4 * q.1.1.2 - 3 ≤ hcDist q.1.1.2 q.2 ∧ hcDist q.1.1.2 q.2 ≤ 4 * q.1.1.2 + 3 ∧
          hcDist q.1.1.2 q.2 % 2 = 0)) (encPair encIn encUnary) encBool :=
      (bool_and' hc1 (bool_and' hc2 hc3)).of_enc_eq fun q =>
        congrArg encBool (by simp)
    exact bool_and' h123 (ComputableInPolyTime.decide_not (decide_mem hex hv))
  exact ((map unary_to_binary).comp' hfilt).of_enc_eq fun p => by simp

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcWOdd_pt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => hcWOdd p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encNat) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hfilt : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => hcWOdd p.1.1 p.1.2 p.2)
      encIn (encList encUnary) := by
    refine filterWithInput (range.comp' (fst' (fst' (id' (encIn := encIn))))) ?_
    have hm := snd' (fst' (fst' (id' (encIn := encPair encIn encUnary))))
    have hn := snd' (fst' (id' (encIn := encPair encIn encUnary)))
    have hv := unary_to_binary.comp' (snd' (id' (encIn := encPair encIn encUnary)))
    have hd := hcDist_pt.comp' (hm.prod hv)
    have hex := hcElemAssocList_pt.comp' (hm.prod hn)
    have hc1 := unary_le' (unary_sub' (unary_mul' (const 4) hm) (const 3)) hd
    have hc2 := unary_le' hd (unary_add' (unary_mul' (const 4) hm) (const 3))
    have hc3 := decide_eq' (binary_mod.comp' ((unary_to_binary.comp' hd).prod (const 2))) (const 1)
    have h123 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        decide (4 * q.1.1.2 - 3 ≤ hcDist q.1.1.2 q.2 ∧ hcDist q.1.1.2 q.2 ≤ 4 * q.1.1.2 + 3 ∧
          hcDist q.1.1.2 q.2 % 2 = 1)) (encPair encIn encUnary) encBool :=
      (bool_and' hc1 (bool_and' hc2 hc3)).of_enc_eq fun q =>
        congrArg encBool (by simp)
    exact bool_and' h123 (ComputableInPolyTime.decide_not (decide_mem hex hv))
  exact ((map unary_to_binary).comp' hfilt).of_enc_eq fun p => by simp

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcEAlpha_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℚ => hcEAlpha p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encRat) (encList encDemand) := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encRat
  have hN := fst' (fst' (fst' (id' (encIn := encP))))
  have hm := snd' (fst' (fst' (id' (encIn := encP))))
  have hn := snd' (fst' (id' (encIn := encP)))
  have hα := snd' (id' (encIn := encP))
  have hP : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℚ => hcEAlphaP p.1.1.1 p.1.1.2 p.1.2 p.2)
      encP (encList encDemand) := by
    have hfilt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℚ =>
        (List.range p.1.1.1).filter fun z =>
          decide (hcDist p.1.1.2 z ≤ p.1.1.2 + 5) && decide (z ∉ hcPortList p.1.1.2 p.1.2))
        encP (encList encUnary) := by
      refine filterWithInput (range.comp' hN) ?_
      have hm' := hm.comp' (fst' (id' (encIn := encPair encP encUnary)))
      have hn' := hn.comp' (fst' (id' (encIn := encPair encP encUnary)))
      have hz' := unary_to_binary.comp' (snd' (id' (encIn := encPair encP encUnary)))
      have h1 := unary_le' (hcDist_pt.comp' (hm'.prod hz')) (unary_add' hm' (const 5))
      have h2 := ComputableInPolyTime.decide_not
        (decide_mem (hcPortList_pt.comp' (hm'.prod hn')) hz')
      exact bool_and' h1 h2
    exact mapWithInput hfilt (encDemand_mk_polyTime (unary_to_binary.comp' (snd' id'))
      (hcComp_pt.comp' ((hm.comp' (fst' id')).prod (unary_to_binary.comp' (snd' id'))))
      (hα.comp' (fst' id')))
  have hW : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℚ => hcEAlphaW p.1.1.1 p.1.1.2 p.1.2 p.2)
      encP (encList encDemand) := by
    have hmatch := listAppend' (hcPairUp_pt.comp' (hcWEven_pt.comp' (fst' (id' (encIn := encP)))))
      (hcPairUp_pt.comp' (hcWOdd_pt.comp' (fst' (id' (encIn := encP)))))
    exact mapWithInput hmatch (encDemand_mk_polyTime (fst' (snd' id')) (snd' (snd' id'))
      (hα.comp' (fst' id')))
  exact listAppend' hP hW

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcEBeta_pt :
    ComputableInPolyTime (fun p : ((RXC3Instance × ℕ) × ℕ) × ℚ => hcEBeta p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRXC3 encUnary) encUnary) encRat) (encList encDemand) := by
  let encP := encPair (encPair (encPair encRXC3 encUnary) encUnary) encRat
  let encIn := encPair encP encUnary
  refine flatMapWithInput (range.comp' (unary_mul' (const 3) (snd' (fst' id')))) ?_
  have hx := fst' (fst' (fst' (fst' (id' (encIn := encIn)))))
  have hm := snd' (fst' (fst' (fst' (id' (encIn := encIn)))))
  have hβ := snd' (fst' (id' (encIn := encIn)))
  have hj := unary_to_binary.comp' (snd' (id' (encIn := encIn)))
  have hcl := listGetDWithInput (encRXC3_clauses_polyTime hx) (snd' id') []
  have hc0 := binary_xor' (hcClause_pt.comp' (hm.prod hj)) (const 1)
  have hc1 := binary_xor' (hcClause_pt.comp' (hm.prod hj)) (const 2)
  have hc2 := binary_xor' (hcClause_pt.comp' (hm.prod hj)) (const 4)
  have he0 := hcElem_pt.comp' (hm.prod (listGetDWithInput hcl (const 0) 0))
  have he1 := hcElem_pt.comp' (hm.prod (listGetDWithInput hcl (const 1) 0))
  have he2 := hcElem_pt.comp' (hm.prod (listGetDWithInput hcl (const 2) 0))
  exact cons' (encDemand_mk_polyTime hc0 he0 hβ)
    (cons' (encDemand_mk_polyTime hc1 he1 hβ)
      (cons' (encDemand_mk_polyTime hc2 he2 hβ) (const [])))

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcRoot_pt :
    ComputableInPolyTime hcRoot encUnary encNat :=
  binary_sub' (binary_two_pow.comp' (unary_mul' (const 8) id')) (const 1)

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList
  hcRoot hcElem in
private theorem hcEOneBody_pt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℚ) × ℕ => (⟨hcRoot q.1.1.1, hcElem q.1.1.1 q.2, q.1.2⟩ : Demand))
      (encPair (encPair (encPair encUnary encUnary) encRat) encUnary) encDemand := by
  let encP := encPair (encPair encUnary encUnary) encRat
  let encIn := encPair encP encUnary
  have hm : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℚ) × ℕ => q.1.1.1) encIn encUnary :=
    fst' (fst' (fst' (id' (encIn := encIn))))
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℚ) × ℕ => q.2) encIn encNat :=
    unary_to_binary.comp' (snd' (id' (encIn := encIn)))
  have hw : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℚ) × ℕ => q.1.2) encIn encRat :=
    snd' (fst' (id' (encIn := encIn)))
  exact encDemand_mk_polyTime (hcRoot_pt.comp' hm) (hcElem_pt.comp' (hm.prod hi)) hw

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList
  hcRoot hcElem in
private theorem hcEOneAux_pt :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℚ =>
        (List.range (3 * p.1.2)).map fun i => (⟨hcRoot p.1.1, hcElem p.1.1 i, p.2⟩ : Demand))
      (encPair (encPair encUnary encUnary) encRat) (encList encDemand) := by
  let encP := encPair (encPair encUnary encUnary) encRat
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => List.range (3 * p.1.2))
      encP (encList encUnary) :=
    range.comp' (unary_mul' (const 3) (snd' (fst' (id' (encIn := encP)))))
  exact mapWithInput (f := fun p i => (⟨hcRoot p.1.1, hcElem p.1.1 i, p.2⟩ : Demand))
    hrange hcEOneBody_pt

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
private theorem hcEOne_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => hcEOne p.1 p.2)
      (encPair encUnary encUnary) (encList encDemand) :=
  (hcEOneAux_pt.comp' ((id' (encIn := encPair encUnary encUnary)).prod (const 1))).of_enc_eq
    fun _ => rfl

attribute [local irreducible] encRXC3 encRRPInstance encHybridNetwork
  encDemand encStaticLink encGraph encNat encUnary encRat encPair encList in
/-- `hypercubeReduction μ` is computable in polynomial time. -/
theorem computableInPolyTime_hypercubeReduction (μ : ℚ) :
    ComputableInPolyTime (hypercubeReduction μ) encRXC3 encRRPInstance := by
  have hfirst := hypercubeFamily.computableInPolyTime_firstGraphGe
  have hssh := computableInPolyTime_singleSwitchHybrid 1
  have hwf := RXC3.computableInPolyTime_wellFormedBool
  have hn_b := encRXC3_n_polyTime (id' (encIn := encRXC3))
  have hvalid : ComputableInPolyTime isValidHcRXC3 encRXC3 encBool :=
    bool_and' (bool_and' hwf (beq (binary_mod.comp' (hn_b.prod (const 2))) (const 0)))
      (binary_le' (const 12) hn_b)
  have hcond := bool_not.comp' hvalid
  have hn_u : ComputableInPolyTime (fun x : RXC3Instance => x.clauses.length / 3)
      encRXC3 encUnary :=
    hc_div3_pt.comp' ((length_list (encList encNat)).comp' (encRXC3_clauses_polyTime id'))
  have hn_ub : ComputableInPolyTime (fun x : RXC3Instance => x.clauses.length / 3)
      encRXC3 encNat := unary_to_binary.comp' hn_u
  have hm_u : ComputableInPolyTime
      (fun x : RXC3Instance => (3 * (x.clauses.length / 3) - 1).bits.length)
      encRXC3 encUnary :=
    (length_bits.comp' natBits).comp' (binary_sub' (binary_mul' (const 3) hn_ub) (const 1))
  have hm_b : ComputableInPolyTime
      (fun x : RXC3Instance => (3 * (x.clauses.length / 3) - 1).bits.length)
      encRXC3 encNat := unary_to_binary.comp' hm_u
  have hM : ComputableInPolyTime (fun _ : RXC3Instance => μ.den + 1) encRXC3 encNat :=
    const (μ.den + 1)
  have hβn := binary_mul' (binary_mul' (binary_mul' (const 3) hn_ub)
    (binary_add' hm_b (const 3))) hM
  have hαn := binary_mul' hM (binary_add' (binary_add' (binary_add'
    (binary_mul' (binary_mul' (const 15) hn_ub) hβn)
    (binary_mul' (binary_mul' (const 9) hn_ub) hn_ub))
    (binary_mul' (const 9) hn_ub)) (const 1))
  have hs1 := unary_mul' (const 6) hn_u
  have hs2 := unary_mul' hs1 hs1
  have hs4 := unary_mul' hs2 hs2
  have hcap := unary_mul' hs4 hs4
  have hN_u := binary_min_unary' hcap (binary_two_pow.comp' (unary_mul' (const 8) hm_u))
  have hnet := hssh.comp' (hfirst.comp' hN_u)
  have hαq := rat_natCast.comp' hαn
  have hβq := rat_natCast.comp' hβn
  have hnq := rat_natCast.comp' hn_ub
  have hmq := rat_natCast.comp' hm_b
  have heα := hcEAlpha_pt.comp' (((hN_u.prod hm_u).prod hn_u).prod hαq)
  have heβ := hcEBeta_pt.comp' ((((id'.prod hm_u).prod hn_u)).prod hβq)
  have he1 := hcEOne_pt.comp' (hm_u.prod hn_u)
  have hdem := listAppend' (listAppend' heα heβ) he1
  have heα_len_q := rat_natCast.comp' (unary_to_binary.comp' ((length_list encDemand).comp' heα))
  have hκ1 := rat_add' (rat_mul' (rat_mul' (rat_mul' (const 3) hnq) (const μ)) hβq)
    (rat_mul' (rat_mul' (rat_mul' (const 6) hnq) (const (μ + 1))) hβq)
  have hκ2 := rat_mul' (rat_mul' heα_len_q (const μ)) hαq
  have hκ3 := rat_mul' (rat_mul' (const 3) hnq) (rat_add' (rat_add' hmq (const 1)) (const (2 * μ)))
  have hκ := rat_add' (rat_add' hκ1 hκ2) hκ3
  exact ComputableInPolyTime.ite hcond (const (hypercubeNo μ))
    (encRRPInstance_mk_polyTime hnet (const μ) hdem hκ)

end Papers.arxiv_2401_13359
