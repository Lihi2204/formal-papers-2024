module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEEKernelCase2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates and Theorem `\ref{UCEE}` (`arXiv:2404.10023`, §4)

This module certifies polynomial-time computability of `uceeKernelRaw` and establishes
Theorem `\ref{UCEE}` (`ucee_quadratic_vertex_kernel` and `ucee_hasPolyKernel`): `UCEE`
parameterized by solution size `k` admits a polynomial-time kernelization producing an equivalent
instance on at most `45k^2 + 10k` vertices (for every `k ≥ 1`) with `k' ≤ k`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Product encoding of a graph and a vertex list `(G, S)`. -/
abbrev encGS : (Graph × List ℕ) ↪ List Bool := encPair encGraph (encList encNat)

/-- Product encoding of a graph-list pair and a vertex label `((G, S), v)`. -/
abbrev encGSV : ((Graph × List ℕ) × ℕ) ↪ List Bool := encPair encGS encNat

/-- Product encoding of a graph-list pair and a budget parameter `((G, S), k)`. -/
abbrev encGSK : ((Graph × List ℕ) × ℕ) ↪ List Bool := encPair encGS encNat

@[fun_prop]
theorem computableInPolyTime_cliqueOf :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => cliqueOf p.1.1 p.1.2 p.2)
      encGSV (encList encNat) := by
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encGSV encGraph :=
    (fst encGraph (encList encNat)).comp (fst encGS encNat)
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encGSV (encList encNat) :=
    (snd encGraph (encList encNat)).comp (fst encGS encNat)
  have hv : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encGSV encNat :=
    snd encGS encNat
  have hnbr : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => neighborsList p.1.1 p.2)
      encGSV (encList encNat) :=
    computableInPolyTime_neighborsList.comp (hG.prod hv)
  have hfilt : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => (neighborsList p.1.1 p.2).filter fun u => !p.1.2.contains u)
      encGSV (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hnbr ?_
    have hSin := hS.comp (fst encGSV encNat)
    have hu := snd encGSV encNat
    exact bool_not.comp (ComputableInPolyTime.contains hSin hu)
  exact (ComputableInPolyTime.cons encNat).comp (hv.prod hfilt)

@[fun_prop]
theorem computableInPolyTime_isHeavyInto :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => isHeavyInto p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair encGSK (encPair encNat encNat)) encBool := by
  let encP := encPair encGSK (encPair encNat encNat)
  have hGSK : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1)
      encP encGSK := fst encGSK (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.1)
      encP encGraph := (fst encGraph (encList encNat)).comp ((fst encGS encNat).comp hGSK)
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.2)
      encP (encList encNat) := (snd encGraph (encList encNat)).comp ((fst encGS encNat).comp hGSK)
  have hk : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.2)
      encP encNat := (snd encGS encNat).comp hGSK
  have hs : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.1)
      encP encNat := (fst encNat encNat).comp (snd encGSK (encPair encNat encNat))
  have hv : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.2)
      encP encNat := (snd encNat encNat).comp (snd encGSK (encPair encNat encNat))
  have hcl : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => cliqueOf p.1.1.1 p.1.1.2 p.2.2)
      encP (encList encNat) :=
    computableInPolyTime_cliqueOf.comp ((hG.prod hS).prod hv)
  have hfilt : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        (cliqueOf p.1.1.1 p.1.1.2 p.2.2).filter fun u => p.1.1.1.adjBool p.2.1 u)
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hcl ?_
    have hGq := hG.comp (fst encP encNat)
    have hsq := hs.comp (fst encP encNat)
    have huq := snd encP encNat
    exact Graph.computableInPolyTime_adjBool_comp hGq hsq huq
  have hlen : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        ((cliqueOf p.1.1.1 p.1.1.2 p.2.2).filter fun u => p.1.1.1.adjBool p.2.1 u).length)
      encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp hfilt)
  have hk1 : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.2 + 1)
      encP encNat :=
    (ComputableInPolyTime.binary_add' hk (const 1)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.binary_le' hk1 hlen

@[fun_prop]
theorem computableInPolyTime_isCliqueRep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => isCliqueRep p.1.1 p.1.2 p.2)
      encGSV encBool := by
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encGSV (encList encNat) :=
    (snd encGraph (encList encNat)).comp (fst encGS encNat)
  have hv : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encGSV encNat :=
    snd encGS encNat
  have hnotS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => !p.1.2.contains p.2)
      encGSV encBool :=
    bool_not.comp (ComputableInPolyTime.contains hS hv)
  have hall : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => (cliqueOf p.1.1 p.1.2 p.2).all fun u => decide (p.2 ≤ u))
      encGSV encBool := by
    refine allWithInput computableInPolyTime_cliqueOf ?_
    have hvq := hv.comp (fst encGSV encNat)
    have huq := snd encGSV encNat
    exact ComputableInPolyTime.binary_le' hvq huq
  exact bool_and.comp (hnotS.prod hall)

@[fun_prop]
theorem computableInPolyTime_uceeCase1Adj :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => uceeCase1Adj p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair encGSK (encPair encNat encNat)) encBool := by
  let encP := encPair encGSK (encPair encNat encNat)
  have hGSK : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1)
      encP encGSK := fst encGSK (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.1)
      encP encGraph := (fst encGraph (encList encNat)).comp ((fst encGS encNat).comp hGSK)
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.1.2)
      encP (encList encNat) := (snd encGraph (encList encNat)).comp ((fst encGS encNat).comp hGSK)
  have ha : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.1)
      encP encNat := (fst encNat encNat).comp (snd encGSK (encPair encNat encNat))
  have hb : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.2)
      encP encNat := (snd encNat encNat).comp (snd encGSK (encPair encNat encNat))
  have heq : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.1 == p.2.2)
      encP encBool :=
    ComputableInPolyTime.beq ha hb
  have haS := ComputableInPolyTime.contains hS ha
  have hbS := ComputableInPolyTime.contains hS hb
  have hnaS := bool_not.comp haS
  have hnbS := bool_not.comp hbS
  have hadj := Graph.computableInPolyTime_adjBool_comp hG ha hb
  have hHab := computableInPolyTime_isHeavyInto
  have hHba := computableInPolyTime_isHeavyInto.comp (hGSK.prod (hb.prod ha))
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hVs := hGv.comp hG
  have hany : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        p.1.1.1.vertices.any fun v =>
          !p.1.1.2.contains v && isHeavyInto p.1.1.1 p.1.1.2 p.1.2 p.2.1 v &&
            isHeavyInto p.1.1.1 p.1.1.2 p.1.2 p.2.2 v)
      encP encBool := by
    refine ComputableInPolyTime.anyWithInput hVs ?_
    have hGSKq := hGSK.comp (fst encP encNat)
    have hSq := hS.comp (fst encP encNat)
    have haq := ha.comp (fst encP encNat)
    have hbq := hb.comp (fst encP encNat)
    have hvq := snd encP encNat
    have hnvS := bool_not.comp (ComputableInPolyTime.contains hSq hvq)
    have hHav := computableInPolyTime_isHeavyInto.comp (hGSKq.prod (haq.prod hvq))
    have hHbv := computableInPolyTime_isHeavyInto.comp (hGSKq.prod (hbq.prod hvq))
    exact bool_and.comp ((bool_and.comp (hnvS.prod hHav)).prod hHbv)
  exact heq.ite (const false)
    ((bool_and.comp (hnaS.prod hnbS)).ite hadj
      ((bool_and.comp (haS.prod hnbS)).ite hHab
        ((bool_and.comp (hnaS.prod hbS)).ite hHba hany)))

private theorem computableInPolyTime_gskRange :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => List.range p.1.1.vertices.length)
      encGSK (encList encNat) := by
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1.vertices)
      encGSK (encList encNat) :=
    hGv.comp ((fst encGraph (encList encNat)).comp (fst encGS encNat))
  have hn : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1.vertices.length)
      encGSK encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hr := ComputableInPolyTime.range.comp hn
  have hc : ComputableInPolyTime (List.map (id : ℕ → ℕ))
      (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
  exact (hc.comp hr).of_enc_eq fun p => by simp

@[fun_prop]
theorem computableInPolyTime_uceeCase1Target :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => uceeCase1Target p.1.1 p.1.2 p.2)
      encGSK encGraph := by
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1.vertices)
      encGSK (encList encNat) :=
    hGv.comp ((fst encGraph (encList encNat)).comp (fst encGS encNat))
  have hrange := computableInPolyTime_gskRange
  have hinner : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        ((List.range q.1.1.1.vertices.length).filter fun j =>
          decide (q.2 < j) && uceeCase1Adj q.1.1.1 q.1.1.2 q.1.2 q.2 j).map fun j => (q.2, j))
      (encPair encGSK encNat) (encList (encPair encNat encNat)) := by
    have hlist := hrange.comp (fst encGSK encNat)
    have hfilt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
          (List.range q.1.1.1.vertices.length).filter fun j =>
            decide (q.2 < j) && uceeCase1Adj q.1.1.1 q.1.1.2 q.1.2 q.2 j)
        (encPair encGSK encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hlist ?_
      have hGSKr := (fst encGSK encNat).comp (fst (encPair encGSK encNat) encNat)
      have hi := (snd encGSK encNat).comp (fst (encPair encGSK encNat) encNat)
      have hj := snd (encPair encGSK encNat) encNat
      have hlt := ComputableInPolyTime.binary_lt' hi hj
      have hadj := computableInPolyTime_uceeCase1Adj.comp (hGSKr.prod (hi.prod hj))
      exact bool_and.comp (hlt.prod hadj)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ((snd encGSK encNat).comp (fst (encPair encGSK encNat) encNat)).prod
      (snd (encPair encGSK encNat) encNat)
  have hes := ComputableInPolyTime.flatMapWithInput
    (f := fun p i => ((List.range p.1.1.vertices.length).filter fun j =>
      decide (i < j) && uceeCase1Adj p.1.1 p.1.2 p.2 i j).map fun j => (i, j))
    hrange hinner
  exact encGraph_mk_polyTime hV hes

/-- Helper row predicate for counting edge edits in `uceeCase1EditCount`. -/
@[expose] def uceeCase1EditRow (p : (Graph × List ℕ) × ℕ) (i : ℕ) : List ℕ :=
  (List.range p.1.1.vertices.length).filter fun j =>
    decide (i < j) && (p.1.1.adjBool i j != uceeCase1Adj p.1.1 p.1.2 p.2 i j)

theorem computableInPolyTime_uceeCase1EditInner :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => uceeCase1EditRow q.1 q.2)
      (encPair encGSK encNat) (encList encNat) := by
  unfold uceeCase1EditRow
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encGSK encGraph :=
    (fst encGraph (encList encNat)).comp (fst encGS encNat)
  refine ComputableInPolyTime.filterWithInput
    (computableInPolyTime_gskRange.comp (fst encGSK encNat)) ?_
  have hGSKr : ComputableInPolyTime (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1)
      (encPair (encPair encGSK encNat) encNat) encGSK :=
    (fst encGSK encNat).comp (fst (encPair encGSK encNat) encNat)
  have hGr : ComputableInPolyTime (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1)
      (encPair (encPair encGSK encNat) encNat) encGraph := hG.comp hGSKr
  have hi : ComputableInPolyTime (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair encGSK encNat) encNat) encNat :=
    (snd encGSK encNat).comp (fst (encPair encGSK encNat) encNat)
  have hj : ComputableInPolyTime (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => r.2)
      (encPair (encPair encGSK encNat) encNat) encNat :=
    snd (encPair encGSK encNat) encNat
  have hlt : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.2 < r.2))
      (encPair (encPair encGSK encNat) encNat) encBool :=
    ComputableInPolyTime.binary_lt' hi hj
  have hadj0 : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.adjBool r.1.2 r.2)
      (encPair (encPair encGSK encNat) encNat) encBool :=
    Graph.computableInPolyTime_adjBool_comp hGr hi hj
  have hadj1 : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        uceeCase1Adj r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (encPair (encPair encGSK encNat) encNat) encBool :=
    computableInPolyTime_uceeCase1Adj.comp (hGSKr.prod (hi.prod hj))
  have hbne : ComputableInPolyTime (fun b : Bool × Bool => b.1 != b.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.bool_xor.of_enc_eq fun ⟨a, b⟩ => by
      cases a <;> cases b <;> rfl
  have hne : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        r.1.1.1.1.adjBool r.1.2 r.2 != uceeCase1Adj r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (encPair (encPair encGSK encNat) encNat) encBool :=
    hbne.comp (hadj0.prod hadj1)
  exact bool_and.comp (hlt.prod hne)

theorem computableInPolyTime_uceeCase1EditFlat :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (List.range p.1.1.vertices.length).flatMap (uceeCase1EditRow p))
      encGSK (encList encNat) := by
  exact ComputableInPolyTime.flatMapWithInput
    (f := uceeCase1EditRow) computableInPolyTime_gskRange computableInPolyTime_uceeCase1EditInner

theorem computableInPolyTime_uceeCase1EditCount :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => uceeCase1EditCount p.1.1 p.1.2 p.2)
      encGSK encNat := by
  exact (ComputableInPolyTime.length_list_binary' computableInPolyTime_uceeCase1EditFlat).of_enc_eq
    fun p => rfl

@[fun_prop]
theorem computableInPolyTime_isInC0 :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => isInC0 p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encGS encUnary) encNat) encBool := by
  let encP := encPair (encPair encGS encUnary) encNat
  have hGS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1) encP encGS :=
    (fst encGS encUnary).comp (fst (encPair encGS encUnary) encNat)
  have hG : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.1) encP encGraph :=
    (fst encGraph (encList encNat)).comp hGS
  have hS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encP (encList encNat) := (snd encGraph (encList encNat)).comp hGS
  have hd : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.2)
      encP encUnary := (snd encGS encUnary).comp (fst (encPair encGS encUnary) encNat)
  have hv : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.2) encP encNat :=
    snd (encPair encGS encUnary) encNat
  have hnotS := bool_not.comp (ComputableInPolyTime.contains hS hv)
  have hcl := computableInPolyTime_cliqueOf.comp (hGS.prod hv)
  have hlen : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => (cliqueOf p.1.1.1 p.1.1.2 p.2).length)
      encP encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hcl
  have hd1 : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.2 + 1)
      encP encUnary :=
    ComputableInPolyTime.unary_add.comp (hd.prod (const 1))
  have heq : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => decide ((cliqueOf p.1.1.1 p.1.1.2 p.2).length =
        p.1.2 + 1))
      encP encBool :=
    (ComputableInPolyTime.unary_beq hlen hd1).of_enc_eq fun p => by
      apply congrArg encBool
      by_cases h : (cliqueOf p.1.1.1 p.1.1.2 p.2).length = p.1.2 + 1 <;> simp [h]
  have hall : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        (cliqueOf p.1.1.1 p.1.1.2 p.2).all fun u =>
          (neighborsList p.1.1.1 u).all fun w => !p.1.1.2.contains w)
      encP encBool := by
    refine allWithInput hcl ?_
    have hGq := hG.comp (fst encP encNat)
    have huq := snd encP encNat
    have hnbrq := computableInPolyTime_neighborsList.comp (hGq.prod huq)
    refine allWithInput hnbrq ?_
    have hSr := hS.comp ((fst encP encNat).comp (fst (encPair encP encNat) encNat))
    have hwr := snd (encPair encP encNat) encNat
    exact bool_not.comp (ComputableInPolyTime.contains hSr hwr)
  exact bool_and.comp ((bool_and.comp (hnotS.prod heq)).prod hall)

private def uceePost (r : (Graph × List ℕ) × (ℕ × ℕ)) : Graph × ℕ :=
  let G₀ := r.1.1
  let S := r.1.2
  let k := r.2.1
  let d := r.2.2
  if G₀.vertices.any fun v =>
      decide (degreeNat G₀ v + k < d) || decide (d + k < degreeNat G₀ v) then
    (graphP3, 0)
  else if decide (2 * k < nonDegCount G₀ d) then
    (graphP3, 0)
  else if decide (6 * k ≤ d) then
    let reps := G₀.vertices.filter fun u => isCliqueRep G₀ S u
    let okHeavy := S.all fun s =>
      decide ((reps.filter fun u => isHeavyInto G₀ S k s u).length = 1)
    if !okHeavy then (graphP3, 0)
    else
      let w := uceeCase1EditCount G₀ S k
      if decide (k < w) then (graphP3, 0)
      else
        let Gt := uceeCase1Target G₀ S k
        if Gt.vertices.all fun v => decide (degreeNat Gt v = d) then (graphK2, 0)
        else (graphP3, 0)
  else
    let c0Reps := G₀.vertices.filter fun u =>
      isCliqueRep G₀ S u && isInC0 G₀ S d u
    let keptReps := c0Reps.take (2 * k + 1)
    let keptVerts := G₀.vertices.filter fun v =>
      !isInC0 G₀ S d v || keptReps.any fun u => (cliqueOf G₀ S u).contains v
    (inducedSubgraphList G₀ keptVerts, k)

private theorem computableInPolyTime_uceePost :
    ComputableInPolyTime uceePost (encPair encGS (encPair encNat encUnary)) encGraphParam := by
  let encPost := encPair encGS (encPair encNat encUnary)
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hGSr : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => r.1)
      encPost encGS := fst encGS (encPair encNat encUnary)
  have hGr : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => r.1.1)
      encPost encGraph := (fst encGraph (encList encNat)).comp hGSr
  have hSr : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => r.1.2)
      encPost (encList encNat) := (snd encGraph (encList encNat)).comp hGSr
  have hkr : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => r.2.1)
      encPost encNat := (fst encNat encUnary).comp (snd encGS (encPair encNat encUnary))
  have hdrU : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => r.2.2)
      encPost encUnary := (snd encNat encUnary).comp (snd encGS (encPair encNat encUnary))
  have hdrB : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => r.2.2)
      encPost encNat := ComputableInPolyTime.unary_to_binary.comp hdrU
  have hVr := hGv.comp hGr
  have hP3 : ComputableInPolyTime (fun _ : (Graph × List ℕ) × (ℕ × ℕ) => (graphP3, 0))
      encPost encGraphParam := const (graphP3, 0)
  have hK2 : ComputableInPolyTime (fun _ : (Graph × List ℕ) × (ℕ × ℕ) => (graphK2, 0))
      encPost encGraphParam := const (graphK2, 0)
  have hbadDeg : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        r.1.1.vertices.any fun v =>
          decide (degreeNat r.1.1 v + r.2.1 < r.2.2) ||
            decide (r.2.2 + r.2.1 < degreeNat r.1.1 v))
      encPost encBool := by
    refine ComputableInPolyTime.anyWithInput hVr ?_
    have hGq := hGr.comp (fst encPost encNat)
    have hvq := snd encPost encNat
    have hkq := hkr.comp (fst encPost encNat)
    have hdq := hdrB.comp (fst encPost encNat)
    have hdv := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_degreeNat.comp (hGq.prod hvq))
    have hdvK := ComputableInPolyTime.binary_add' hdv hkq
    have hdK := ComputableInPolyTime.binary_add' hdq hkq
    have h1 := ComputableInPolyTime.binary_lt' hdvK hdq
    have h2 := ComputableInPolyTime.binary_lt' hdK hdv
    exact (bool_or.comp (h1.prod h2)).of_enc_eq fun _ => by
      apply congrArg encBool; dsimp only [Function.comp_apply]
  have hnd := ComputableInPolyTime.unary_to_binary.comp
    (computableInPolyTime_nonDegCount.comp (hGr.prod hdrU))
  have h2k : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => 2 * r.2.1)
      encPost encNat :=
    (ComputableInPolyTime.binary_add' hkr hkr).of_enc_eq fun _ => by congr 1; omega
  have h2klt := ComputableInPolyTime.binary_lt' h2k hnd
  have h6k : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => 6 * r.2.1)
      encPost encNat := by polytime
  have h6kle := ComputableInPolyTime.binary_le' h6k hdrB
  -- Case 1 branch
  have hreps : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        r.1.1.vertices.filter fun u => isCliqueRep r.1.1 r.1.2 u)
      encPost (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hVr ?_
    exact computableInPolyTime_isCliqueRep.comp ((hGSr.comp (fst encPost encNat)).prod
      (snd encPost encNat))
  have hokH : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        r.1.2.all fun s =>
          decide (((r.1.1.vertices.filter fun u => isCliqueRep r.1.1 r.1.2 u).filter fun u =>
            isHeavyInto r.1.1 r.1.2 r.2.1 s u).length = 1))
      encPost encBool := by
    refine allWithInput hSr ?_
    have hrepsq := hreps.comp (fst encPost encNat)
    have hfilt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × (ℕ × ℕ)) × ℕ =>
          (q.1.1.1.vertices.filter fun u => isCliqueRep q.1.1.1 q.1.1.2 u).filter fun u =>
            isHeavyInto q.1.1.1 q.1.1.2 q.1.2.1 q.2 u)
        (encPair encPost encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hrepsq ?_
      have hFstPost := (fst encPost encNat).comp (fst (encPair encPost encNat) encNat)
      have hGSKr := (hGSr.comp hFstPost).prod (hkr.comp hFstPost)
      have hsz := (snd encPost encNat).comp (fst (encPair encPost encNat) encNat)
      have huz := snd (encPair encPost encNat) encNat
      exact computableInPolyTime_isHeavyInto.comp (hGSKr.prod (hsz.prod huz))
    have hlen := (ComputableInPolyTime.length (enc := encNat)).comp hfilt
    have h1u : ComputableInPolyTime (fun _ : ((Graph × List ℕ) × (ℕ × ℕ)) × ℕ => 1)
        (encPair encPost encNat) encUnary := const 1
    exact (ComputableInPolyTime.unary_beq hlen h1u).of_enc_eq fun _ => by
      apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
  have hw := computableInPolyTime_uceeCase1EditCount.comp (hGSr.prod hkr)
  have hkltw := ComputableInPolyTime.binary_lt' hkr hw
  have hGt := computableInPolyTime_uceeCase1Target.comp (hGSr.prod hkr)
  have hGtV := hGv.comp hGt
  have hGtAll : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        (uceeCase1Target r.1.1 r.1.2 r.2.1).vertices.all fun v =>
          decide (degreeNat (uceeCase1Target r.1.1 r.1.2 r.2.1) v = r.2.2))
      encPost encBool := by
    refine allWithInput hGtV ?_
    have hGtq := hGt.comp (fst encPost encNat)
    have hvq := snd encPost encNat
    have hdq := hdrU.comp (fst encPost encNat)
    have hdv := computableInPolyTime_degreeNat.comp (hGtq.prod hvq)
    exact (ComputableInPolyTime.unary_beq hdv hdq).of_enc_eq fun _ => by
      apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
  have hcase1 := (bool_not.comp hokH).ite hP3 (hkltw.ite hP3 (hGtAll.ite hK2 hP3))
  -- Case 2 branch
  have hc0Reps : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        r.1.1.vertices.filter fun u =>
          isCliqueRep r.1.1 r.1.2 u && isInC0 r.1.1 r.1.2 r.2.2 u)
      encPost (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hVr ?_
    have hGSq := hGSr.comp (fst encPost encNat)
    have hdq := hdrU.comp (fst encPost encNat)
    have huq := snd encPost encNat
    have hrep := computableInPolyTime_isCliqueRep.comp (hGSq.prod huq)
    have hc0 := computableInPolyTime_isInC0.comp ((hGSq.prod hdq).prod huq)
    exact (bool_and.comp (hrep.prod hc0)).of_enc_eq fun _ => by
      apply congrArg encBool; dsimp only [Function.comp_apply]
  have h2k1 : ComputableInPolyTime (fun r : (Graph × List ℕ) × (ℕ × ℕ) => 2 * r.2.1 + 1)
      encPost encNat :=
    (ComputableInPolyTime.binary_add' h2k (const 1)).of_enc_eq fun _ => by congr 1
  have hc0Len := (ComputableInPolyTime.length (enc := encNat)).comp hc0Reps
  have hmin : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        min (2 * r.2.1 + 1)
          (r.1.1.vertices.filter fun u =>
            isCliqueRep r.1.1 r.1.2 u && isInC0 r.1.1 r.1.2 r.2.2 u).length)
      encPost encUnary :=
    (ComputableInPolyTime.binary_min_unary' hc0Len h2k1).of_enc_eq fun _ => by
      congr 1; exact Nat.min_comm _ _
  have hkeptReps : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        (r.1.1.vertices.filter fun u =>
          isCliqueRep r.1.1 r.1.2 u && isInC0 r.1.1 r.1.2 r.2.2 u).take (2 * r.2.1 + 1))
      encPost (encList encNat) := by
    refine (ComputableInPolyTime.listTakeWithInput hc0Reps hmin).of_enc_eq fun r => ?_
    congr 1
    set l := r.1.1.vertices.filter fun u =>
      isCliqueRep r.1.1 r.1.2 u && isInC0 r.1.1 r.1.2 r.2.2 u
    set m := 2 * r.2.1 + 1
    by_cases h : m ≤ l.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h), List.take_length,
        List.take_of_length_le (Nat.le_of_not_ge h)]
  have hkeptVerts : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × (ℕ × ℕ) =>
        r.1.1.vertices.filter fun v =>
          !isInC0 r.1.1 r.1.2 r.2.2 v ||
            ((r.1.1.vertices.filter fun u =>
              isCliqueRep r.1.1 r.1.2 u && isInC0 r.1.1 r.1.2 r.2.2 u).take
                (2 * r.2.1 + 1)).any fun u => (cliqueOf r.1.1 r.1.2 u).contains v)
      encPost (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hVr ?_
    have hGSq := hGSr.comp (fst encPost encNat)
    have hdq := hdrU.comp (fst encPost encNat)
    have hvq := snd encPost encNat
    have hnc0 := bool_not.comp (computableInPolyTime_isInC0.comp ((hGSq.prod hdq).prod hvq))
    have hany : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × (ℕ × ℕ)) × ℕ =>
          ((q.1.1.1.vertices.filter fun u =>
            isCliqueRep q.1.1.1 q.1.1.2 u && isInC0 q.1.1.1 q.1.1.2 q.1.2.2 u).take
              (2 * q.1.2.1 + 1)).any fun u => (cliqueOf q.1.1.1 q.1.1.2 u).contains q.2)
        (encPair encPost encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (hkeptReps.comp (fst encPost encNat)) ?_
      have hGSz := hGSq.comp (fst (encPair encPost encNat) encNat)
      have hvz := hvq.comp (fst (encPair encPost encNat) encNat)
      have huz := snd (encPair encPost encNat) encNat
      have hclz := computableInPolyTime_cliqueOf.comp (hGSz.prod huz)
      exact (ComputableInPolyTime.contains hclz hvz).of_enc_eq fun _ => by
        apply congrArg encBool; dsimp only [Function.comp_apply]
    exact (bool_or.comp (hnc0.prod hany)).of_enc_eq fun _ => by
      apply congrArg encBool; dsimp only [Function.comp_apply]
  have hcase2 := (computableInPolyTime_inducedSubgraphList.comp (hGr.prod hkeptVerts)).prod hkr
  refine (hbadDeg.ite hP3 (h2klt.ite hP3 (h6kle.ite hcase1 hcase2))).of_enc_eq fun r => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply, uceePost]

private def uceeSomeMv (q : (Graph × ℕ) × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph q.1.1
  let S := p3Vertices (greedyMaximalP3 G₀)
  uceePost ((G₀, S), (q.1.2, degreeNat G₀ q.2))

private theorem computableInPolyTime_uceeSomeMv :
    ComputableInPolyTime uceeSomeMv (encPair encGraphParam encNat) encGraphParam := by
  have hG0q := computableInPolyTime_normalizeGraph.comp
    ((fst encGraph encNat).comp (fst encGraphParam encNat))
  have hkq := (snd encGraph encNat).comp (fst encGraphParam encNat)
  have hSq := computableInPolyTime_p3Vertices.comp (computableInPolyTime_greedyMaximalP3.comp hG0q)
  have hdq := computableInPolyTime_degreeNat.comp (hG0q.prod (snd encGraphParam encNat))
  refine (computableInPolyTime_uceePost.comp ((hG0q.prod hSq).prod (hkq.prod hdq))).of_enc_eq
    fun q => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply, uceeSomeMv]

theorem computableInPolyTime_uceeKernelRaw :
    ComputableInPolyTime uceeKernelRaw encGraphParam encGraphParam := by
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hG0 : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat :=
    snd encGraph encNat
  have hk0 : ComputableInPolyTime (fun x : Graph × ℕ => x.2 == 0) encGraphParam encBool := by
    polytime
  have hK0 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphK0, 0))
      encGraphParam encGraphParam := const (graphK0, 0)
  have hP3 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphP3, 0))
      encGraphParam encGraphParam := const (graphP3, 0)
  have hb0 := (computableInPolyTime_isUniformClusterBool.comp hG0).ite hK0 hP3
  have hnBin := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encNat)).comp (hGv.comp hG0))
  have h4k : ComputableInPolyTime (fun x : Graph × ℕ => 4 * x.2) encGraphParam encNat := by
    polytime
  have hnle := ComputableInPolyTime.binary_le' hnBin h4k
  have hP := computableInPolyTime_greedyMaximalP3.comp hG0
  have hPlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat (encPair encNat encNat))).comp hP)
  have hkltP := ComputableInPolyTime.binary_lt' hk hPlen
  have hmv := computableInPolyTime_findMajorityVertex.comp (hG0.prod hk)
  have hmatch_mv := ComputableInPolyTime.optionElimWithInput
    (body := fun x v => uceeSomeMv (x, v)) hmv hP3 computableInPolyTime_uceeSomeMv
  have hG0k := hG0.prod hk
  have hraw := hk0.ite hb0 (hnle.ite hG0k (hkltP.ite hP3 hmatch_mv))
  refine hraw.of_enc_eq fun x => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply]
  rw [uceeKernelRaw_def]
  dsimp only
  by_cases h0 : (x.2 == 0) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : decide ((normalizeGraph x.1).vertices.length ≤ 4 * x.2) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : decide (x.2 < (greedyMaximalP3 (normalizeGraph x.1)).length) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases findMajorityVertex (normalizeGraph x.1) x.2 with
        | none => rfl
        | some v₀ =>
          dsimp only [Option.elim, uceeSomeMv, uceePost]

/-- **Theorem `\ref{UCEE}`**: Uniform Cluster Edge Editing (`UCEE`) parameterized by solution
size `k` admits a polynomial-time kernelization returning an equivalent instance with at most
`45k^2 + 10k` vertices (for every `k ≥ 1`) and parameter `k' ≤ k`, together with a polynomial-size
`IsKernelization` certificate. -/
theorem ucee_quadratic_vertex_kernel :
    IsKernelization encGraphParam Prod.snd UCEE uceeKernel
      (fun k => 32 * (45 * k ^ 2 + 10 * k + 4) ^ 3 + k + 2) ∧
    (∀ x, (uceeKernel x).2 ≤ x.2) ∧
    (∀ x, 1 ≤ x.2 → (uceeKernel x).1.distinctVertices.length ≤ 45 * x.2 ^ 2 + 10 * x.2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk := isKernelization_of_vertex_kernel (A := UCEE) (K := uceeKernelRaw)
      (vbound := fun k => 45 * k ^ 2 + 10 * k + 3)
      UCEE_iso_invariant computableInPolyTime_uceeKernelRaw
      (fun x => (uceeKernelRaw_spec x).1)
      (fun x => (uceeKernelRaw_spec x).2.1)
      (fun x => (uceeKernelRaw_spec x).2.2.2)
    have hfn : (fun k => 32 * (45 * k ^ 2 + 10 * k + 3 + 1) ^ 3 + k + 2) =
        (fun k => 32 * (45 * k ^ 2 + 10 * k + 4) ^ 3 + k + 2) := by
      ext k; ring
    rw [hfn] at hk
    exact hk
  · intro x; exact (uceeKernelRaw_spec x).2.1
  · intro x hx
    change (normalizeGraph (uceeKernelRaw x).1).distinctVertices.length ≤ 45 * x.2 ^ 2 + 10 * x.2
    rw [normalizeGraph_distinctVertices_length]
    exact (uceeKernelRaw_spec x).2.2.1 hx

/-- Corollary: `UCEE` parameterized by solution size admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem ucee_hasPolyKernel : HasPolyKernel encGraphParam Prod.snd UCEE := by
  refine ⟨uceeKernel, fun k => 32 * (45 * k ^ 2 + 10 * k + 4) ^ 3 + k + 2, ?_,
    ucee_quadratic_vertex_kernel.1⟩
  refine ⟨7, Filter.eventually_atTop.mpr ⟨10000000, fun k hk => ?_⟩⟩
  have h1 : 45 * k ^ 2 + 10 * k + 4 ≤ 46 * k ^ 2 := by nlinarith
  have h2 : (45 * k ^ 2 + 10 * k + 4) ^ 3 ≤ (46 * k ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (46 * k ^ 2) ^ 3 = 46 ^ 3 * k ^ 6 := by ring
  have h4 : k + 2 ≤ 3 * k ^ 6 := by
    have hk5 : 1 ≤ k ^ 5 := Nat.one_le_pow 5 k (by omega)
    have hpow : k ^ 6 = k * k ^ 5 := by ring
    nlinarith
  have h5 : k ^ 7 = k * k ^ 6 := by ring
  nlinarith

end Papers.arxiv_2404_10023
