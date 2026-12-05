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

public import Papers.arxiv_2404_10023.UCVDKernelExec
public import Papers.arxiv_2404_10023.UCEEKernelMain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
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
# Polynomial-Time Certificates and Theorem `\ref{UCVD}` (`arXiv:2404.10023`, §2.1)

This module certifies polynomial-time computability of `ucvdStep` and `ucvdKernelRaw`, proving
Theorem `\ref{UCVD}` (`ucvd_cubic_vertex_kernel` and `ucvd_hasPolyKernel`): `UCVD` parameterized
by solution size `k` admits a polynomial-time kernelization returning an equivalent instance on
at most `154 k^3` vertices (for every `k ≥ 1`) with `k' ≤ k`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Product encoding of a graph and a vertex list `(G, L)`. -/
abbrev encGSL : (Graph × List ℕ) ↪ List Bool := encPair encGraph (encList encNat)

@[fun_prop]
theorem computableInPolyTime_delVertsNorm :
    ComputableInPolyTime (fun p : Graph × List ℕ => delVertsNorm p.1 p.2)
      encGSL encGraph := by
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ => p.1) encGSL encGraph :=
    fst encGraph (encList encNat)
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hV := hGv.comp hG
  have hfilt : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.1.vertices.filter fun v => !p.2.contains v)
      encGSL (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    have hD := (snd encGraph (encList encNat)).comp (fst encGSL encNat)
    have hv := snd encGSL encNat
    exact bool_not.comp (ComputableInPolyTime.contains hD hv)
  exact computableInPolyTime_normalizeGraph.comp
    (computableInPolyTime_inducedSubgraphList.comp (hG.prod hfilt))

@[fun_prop]
theorem computableInPolyTime_isIsoCliqueRep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => isIsoCliqueRep p.1.1 p.1.2 p.2)
      (encPair encGSL encNat) encBool := by
  refine allWithInput computableInPolyTime_cliqueOf ?_
  have hGq := (fst encGraph (encList encNat)).comp
    ((fst encGSL encNat).comp (fst (encPair encGSL encNat) encNat))
  have huq := snd (encPair encGSL encNat) encNat
  have hnbr := computableInPolyTime_neighborsList.comp (hGq.prod huq)
  refine allWithInput hnbr ?_
  have hSr := (snd encGraph (encList encNat)).comp
    ((fst encGSL encNat).comp ((fst (encPair encGSL encNat) encNat).comp
      (fst (encPair (encPair encGSL encNat) encNat) encNat)))
  have hwr := snd (encPair (encPair encGSL encNat) encNat) encNat
  exact bool_not.comp (ComputableInPolyTime.contains hSr hwr)

@[fun_prop]
theorem computableInPolyTime_isHeavyRep :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => isHeavyRep p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGSL encNat) (encPair encNat encNat)) encBool := by
  let encP := encPair (encPair encGSL encNat) (encPair encNat encNat)
  have hGS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.1)
      encP encGSL := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.2)
      encP encNat := by fun_prop
  have hr : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.2)
      encP encNat := by fun_prop
  have hC := computableInPolyTime_cliqueOf.comp (hGS.prod hr)
  have hClen : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => (cliqueOf p.1.1.1 p.1.1.2 p.2.2).length)
      encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length (enc :=
      encNat)).comp hC)
  have hfilt : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        (cliqueOf p.1.1.1 p.1.1.2 p.2.2).filter fun u => p.1.1.1.adjBool p.2.1 u)
      encP (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hC ?_
    have hGq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.1)
        (encPair encP encNat) encGraph := by fun_prop
    have hsq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1)
        (encPair encP encNat) encNat := by fun_prop
    have huq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => q.2)
        (encPair encP encNat) encNat := by fun_prop
    exact Graph.computableInPolyTime_adjBool_comp hGq hsq huq
  have hdeg : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        ((cliqueOf p.1.1.1 p.1.1.2 p.2.2).filter fun u => p.1.1.1.adjBool p.2.1 u).length)
      encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp hfilt)
  have h4k : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => 4 * p.1.2)
      encP encNat := by polytime
  have hsub := ComputableInPolyTime.binary_sub.comp (hClen.prod h4k)
  have hk1 : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.2 + 1)
      encP encNat := by polytime
  have h1 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        decide ((cliqueOf p.1.1.1 p.1.1.2 p.2.2).length - 4 * p.1.2 ≤
          ((cliqueOf p.1.1.1 p.1.1.2 p.2.2).filter fun u => p.1.1.1.adjBool p.2.1 u).length))
      encP encBool :=
    ComputableInPolyTime.binary_le' hsub hdeg
  have h2 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) =>
        decide (p.1.2 + 1 ≤
          ((cliqueOf p.1.1.1 p.1.1.2 p.2.2).filter fun u => p.1.1.1.adjBool p.2.1 u).length))
      encP encBool :=
    ComputableInPolyTime.binary_le' hk1 hdeg
  exact bool_and.comp (h1.prod h2)

@[fun_prop]
theorem computableInPolyTime_cleanOf :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => cleanOf p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encGSL encNat) encNat) (encList encNat) := by
  let encP := encPair (encPair encGSL encNat) encNat
  have hGS : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.1.1) encP encGSL := by
    fun_prop
  have hr : ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ => p.2) encP encNat := by
    fun_prop
  have hC := computableInPolyTime_cliqueOf.comp (hGS.prod hr)
  refine ComputableInPolyTime.filterWithInput hC ?_
  have hSq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
      (encPair encP encNat) (encList encNat) := by fun_prop
  refine allWithInput hSq ?_
  have hGSKz : ComputableInPolyTime (fun z : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1)
      (encPair (encPair encP encNat) encNat) (encPair encGSL encNat) := by fun_prop
  have hGz : ComputableInPolyTime (fun z : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1)
      (encPair (encPair encP encNat) encNat) encGraph := by fun_prop
  have hrz : ComputableInPolyTime (fun z : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2)
      (encPair (encPair encP encNat) encNat) encNat := by fun_prop
  have huz : ComputableInPolyTime (fun z : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.2)
      (encPair (encPair encP encNat) encNat) encNat := by fun_prop
  have hsz : ComputableInPolyTime (fun z : ((((Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
      (encPair (encPair encP encNat) encNat) encNat := by fun_prop
  have hH := computableInPolyTime_isHeavyRep.comp (hGSKz.prod (hsz.prod hrz))
  have hadj := Graph.computableInPolyTime_adjBool_comp hGz hsz huz
  exact hH.ite hadj (bool_not.comp hadj)

@[fun_prop]
theorem computableInPolyTime_isRed1Vert :
    ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        isRed1Vert p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGSL (encList encNat)) encNat) encNat) encBool := by
  let encP := encPair (encPair (encPair encGSL (encList encNat)) encNat) encNat
  have hreps : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => p.1.1.2) encP (encList encNat) := by
    fun_prop
  have hk : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => p.1.2) encP encNat := by fun_prop
  have hhit : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        (p.1.1.2.filter fun r =>
          (cliqueOf p.1.1.1.1 p.1.1.1.2 r).any fun u => p.1.1.1.1.adjBool p.2 u).length)
      encP encNat := by
    have hfilt : ComputableInPolyTime
        (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          p.1.1.2.filter fun r =>
            (cliqueOf p.1.1.1.1 p.1.1.1.2 r).any fun u => p.1.1.1.1.adjBool p.2 u)
        encP (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hreps ?_
      have hGSq : ComputableInPolyTime
          (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
          (encPair encP encNat) encGSL := by fun_prop
      have hrq : ComputableInPolyTime
          (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.2)
          (encPair encP encNat) encNat := by fun_prop
      have hCq := computableInPolyTime_cliqueOf.comp (hGSq.prod hrq)
      refine ComputableInPolyTime.anyWithInput hCq ?_
      have hGz : ComputableInPolyTime
          (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1.1)
          (encPair (encPair encP encNat) encNat) encGraph := by fun_prop
      have hsz : ComputableInPolyTime
          (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2)
          (encPair (encPair encP encNat) encNat) encNat := by fun_prop
      have huz : ComputableInPolyTime
          (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
          (encPair (encPair encP encNat) encNat) encNat := by fun_prop
      exact Graph.computableInPolyTime_adjBool_comp hGz hsz huz
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp hfilt)
  have hk2 : ComputableInPolyTime (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => p.1.2 + 2)
      encP encNat := by polytime
  have h1 : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        decide (p.1.2 + 2 ≤
          (p.1.1.2.filter fun r => (cliqueOf p.1.1.1.1 p.1.1.1.2 r).any fun u =>
            p.1.1.1.1.adjBool p.2 u).length))
      encP encBool :=
    ComputableInPolyTime.binary_le' hk2 hhit
  have h2 : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        p.1.1.2.any fun r =>
          decide (p.1.2 + 1 ≤ ((cliqueOf p.1.1.1.1 p.1.1.1.2 r).filter fun u =>
            p.1.1.1.1.adjBool p.2 u).length) &&
          decide (p.1.2 + 1 ≤ (p.1.1.1.1.vertices.filter fun u =>
            !p.1.1.1.2.contains u && !(cliqueOf p.1.1.1.1 p.1.1.1.2 r).contains u &&
              p.1.1.1.1.adjBool p.2 u).length))
      encP encBool := by
    refine ComputableInPolyTime.anyWithInput hreps ?_
    let encQ := encPair encP encNat
    have hGSq : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
        encQ encGSL := by fun_prop
    have hrq : ComputableInPolyTime (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.2)
        encQ encNat := by fun_prop
    have hCq := computableInPolyTime_cliqueOf.comp (hGSq.prod hrq)
    have hVq : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1.vertices)
        encQ (encList encNat) := by fun_prop
    have hk1q : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 + 1) encQ encNat := by
      polytime
    have hfin : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          ((cliqueOf q.1.1.1.1.1 q.1.1.1.1.2 q.2).filter fun u =>
            q.1.1.1.1.1.adjBool q.1.2 u).length)
        encQ encNat := by
      have hf : ComputableInPolyTime
          (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            (cliqueOf q.1.1.1.1.1 q.1.1.1.1.2 q.2).filter fun u => q.1.1.1.1.1.adjBool q.1.2 u)
          encQ (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput hCq ?_
        have hGz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1.1)
            (encPair encQ encNat) encGraph := by fun_prop
        have hsz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2)
            (encPair encQ encNat) encNat := by fun_prop
        have huz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
            (encPair encQ encNat) encNat := by fun_prop
        exact Graph.computableInPolyTime_adjBool_comp hGz hsz huz
      exact ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp hf)
    have hfout : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.1.1.vertices.filter fun u =>
            !q.1.1.1.1.2.contains u && !(cliqueOf q.1.1.1.1.1 q.1.1.1.1.2 q.2).contains u &&
              q.1.1.1.1.1.adjBool q.1.2 u).length)
        encQ encNat := by
      have hf : ComputableInPolyTime
          (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            q.1.1.1.1.1.vertices.filter fun u =>
              !q.1.1.1.1.2.contains u && !(cliqueOf q.1.1.1.1.1 q.1.1.1.1.2 q.2).contains u &&
                q.1.1.1.1.1.adjBool q.1.2 u)
          encQ (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput hVq ?_
        have hGz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1.1)
            (encPair encQ encNat) encGraph := by fun_prop
        have hSz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1.2)
            (encPair encQ encNat) (encList encNat) := by fun_prop
        have hCz := hCq.comp (fst encQ encNat)
        have hsz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2)
            (encPair encQ encNat) encNat := by fun_prop
        have huz : ComputableInPolyTime
            (fun z : (((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
            (encPair encQ encNat) encNat := by fun_prop
        have hnS := bool_not.comp (ComputableInPolyTime.contains hSz huz)
        have hnC := bool_not.comp (ComputableInPolyTime.contains hCz huz)
        have hadj := Graph.computableInPolyTime_adjBool_comp hGz hsz huz
        exact bool_and.comp ((bool_and.comp (hnS.prod hnC)).prod hadj)
      exact ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp hf)
    have ha : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          decide (q.1.1.2 + 1 ≤
            ((cliqueOf q.1.1.1.1.1 q.1.1.1.1.2 q.2).filter fun u =>
              q.1.1.1.1.1.adjBool q.1.2 u).length))
        encQ encBool :=
      ComputableInPolyTime.binary_le' hk1q hfin
    have hb : ComputableInPolyTime
        (fun q : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          decide (q.1.1.2 + 1 ≤
            (q.1.1.1.1.1.vertices.filter fun u =>
              !q.1.1.1.1.2.contains u && !(cliqueOf q.1.1.1.1.1 q.1.1.1.1.2 q.2).contains u &&
                q.1.1.1.1.1.adjBool q.1.2 u).length))
        encQ encBool :=
      ComputableInPolyTime.binary_le' hk1q hfout
    exact bool_and.comp (ha.prod hb)
  exact bool_or.comp (h1.prod h2)

/-- Helper: `l.drop n` is polynomial-time when `n` is encoded in unary (`n ≤ l.length`). -/
private theorem computableInPolyTime_listDrop_binary
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℕ} {g : α → List β}
    (hf : ComputableInPolyTime f encA encNat)
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a => (g a).drop (f a)) encA (encList encB) := by
  have hlen := (ComputableInPolyTime.length (enc := encB)).comp hg
  have hmin := ComputableInPolyTime.binary_min_unary.comp (hlen.prod hf)
  exact ((ComputableInPolyTime.dropUnary (encA := encB)).comp (hg.prod hmin)).of_enc_eq
    fun a => by
      congr 1; simp only [Function.comp_apply]
      by_cases h : (g a).length ≤ f a
      · rw [Nat.min_eq_left h, List.drop_of_length_le h, List.drop_of_length_le le_rfl]
      · rw [Nat.min_eq_right (by omega)]

/-- Helper: `l.headD d` is polynomial-time. -/
private theorem computableInPolyTime_listHeadD
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {fl : α → List β} {fd : α → β}
    (hfl : ComputableInPolyTime fl encA (encList encB))
    (hfd : ComputableInPolyTime fd encA encB) :
    ComputableInPolyTime (fun a => (fl a).headD (fd a)) encA encB := by
  have hhd : ComputableInPolyTime (fun a => (fl a).head?) encA (encOption encB) :=
    (ComputableInPolyTime.findWithInput (test := fun _ _ => true) hfl (const true)).of_enc_eq
      fun a => by cases fl a <;> rfl
  have hm := ComputableInPolyTime.optionElimWithInput (body := fun _ x => x) hhd hfd (snd encA encB)
  exact hm.of_enc_eq fun a => by
    cases fl a <;> rfl

private def ucvdSome8 (q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) (r8 : ℕ) : Graph × ℕ :=
  let NC := q.1.1.1.2.filter fun s =>
    (cliqueOf q.1.1.1.1 q.1.1.1.2 r8).any fun w => q.1.1.1.1.adjBool s w
  if decide (q.1.2 < NC.length) then (graphP3, 0)
  else (delVertsNorm q.1.1.1.1 NC, q.1.2 - NC.length)

private def ucvdSome7 (q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) (v : ℕ) : Graph × ℕ :=
  (delVertsNorm q.1.1.1.1 [v], q.1.2 - 1)

private def ucvdSome3a (r : ((Graph × List ℕ) × List ℕ) × ℕ) (u : ℕ) : Graph × ℕ :=
  let C2 := cliqueOf r.1.1.1 r.1.1.2 u
  if decide (r.2 < C2.length) then (graphP3, 0)
  else (delVertsNorm r.1.1.1 C2, r.2 - C2.length)

private def ucvdSome2 (r : ((Graph × List ℕ) × List ℕ) × ℕ) (u : ℕ) : Graph × ℕ :=
  let c0Reps := r.1.2.filter fun u' => isIsoCliqueRep r.1.1.1 r.1.1.2 u'
  let sz := (cliqueOf r.1.1.1 r.1.1.2 u).length
  let szReps := c0Reps.filter fun u' => decide ((cliqueOf r.1.1.1 r.1.1.2 u').length = sz)
  let dropVerts := (szReps.drop (r.2 + 1)).flatMap fun u' => cliqueOf r.1.1.1 r.1.1.2 u'
  (delVertsNorm r.1.1.1 dropVerts, r.2)

private def ucvdSomeMaj (r : ((Graph × List ℕ) × List ℕ) × ℕ) (rMaj : ℕ) : Graph × ℕ :=
  let G := r.1.1.1
  let S := r.1.1.2
  let reps := r.1.2
  let k := r.2
  let lPrime := reps.filter fun u =>
    !S.any (fun s => isHeavyRep G S k s u) && decide (k + 1 ≤ (cleanOf G S k u).length)
  let c := (cliqueOf G S rMaj).length
  match G.vertices.find? fun v => decide (degreeNat G v + 1 < c) with
  | some v => (delVertsNorm G [v], k - 1)
  | none =>
    match lPrime.find? fun u =>
        decide ((cliqueOf G S u).length = c) &&
          S.any fun s => (cliqueOf G S u).any fun w => G.adjBool s w with
    | some r8 =>
      let NC := S.filter fun s => (cliqueOf G S r8).any fun w => G.adjBool s w
      if decide (k < NC.length) then (graphP3, 0)
      else (delVertsNorm G NC, k - NC.length)
    | none =>
      if decide (k < (lPrime.filter fun u =>
          decide (c < (cliqueOf G S u).length)).length) then
        (graphP3, 0)
      else (G, k)

private def ucvdBranch6 (r : ((Graph × List ℕ) × List ℕ) × ℕ) : Graph × ℕ :=
  let G := r.1.1.1
  let S := r.1.1.2
  let reps := r.1.2
  let k := r.2
  if reps.all fun u => decide (k + 2 ≤ (cleanOf G S k u).length) then
    let dropW := reps.map fun u => (cleanOf G S k u).headD u
    (delVertsNorm G dropW, k)
  else
    let lPrime := reps.filter fun u =>
      !S.any (fun s => isHeavyRep G S k s u) &&
        decide (k + 1 ≤ (cleanOf G S k u).length)
    if decide (lPrime.length < 2 * k + 1) then (G, k)
    else
      match lPrime.find? fun u =>
          decide (k + 1 ≤ (lPrime.filter fun u' =>
            decide ((cliqueOf G S u').length =
              (cliqueOf G S u).length)).length) with
      | none => (graphP3, 0)
      | some rMaj => ucvdSomeMaj r rMaj

/-- Helper: `ucvdStep` inner branch (`Red6` / `lPrime` / `rMaj`). -/
private theorem computableInPolyTime_ucvdBranch6 :
    ComputableInPolyTime ucvdBranch6
      (encPair (encPair encGSL (encList encNat)) encNat) encGraphParam := by
  let encR := encPair (encPair encGSL (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1.1)
      encR encGraph := by fun_prop
  have hS : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1.2)
      encR (encList encNat) := by fun_prop
  have hGS : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1)
      encR encGSL := by fun_prop
  have hreps : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.2)
      encR (encList encNat) := by fun_prop
  have hk : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.2)
      encR encNat := by fun_prop
  have hGSK : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => (r.1.1, r.2))
      encR (encPair encGSL encNat) := hGS.prod hk
  have hdel1 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => (delVertsNorm q.1.1.1.1 [q.2], q.1.2 - 1))
      (encPair encR encNat) encGraphParam := by
    have hGq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
        (encPair encR encNat) encGraph := by fun_prop
    have hkq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        (encPair encR encNat) encNat := by fun_prop
    have hsing : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => [q.2])
        (encPair encR encNat) (encList encNat) :=
      (ComputableInPolyTime.cons (enc := encNat)).comp
        ((snd encR encNat).prod (const []))
    have hsub : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 - 1)
        (encPair encR encNat) encNat := by polytime
    exact (computableInPolyTime_delVertsNorm.comp (hGq.prod hsing)).prod hsub
  -- `lPrime`
  have hlPrime : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.filter fun u =>
          !r.1.1.2.any (fun s => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u) &&
            decide (r.2 + 1 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u).length))
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hreps ?_
    have hSq := hS.comp (fst encR encNat)
    have hGSKq := hGSK.comp (fst encR encNat)
    have huq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.2)
        (encPair encR encNat) encNat := by fun_prop
    have hany : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          q.1.1.1.2.any fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s q.2)
        (encPair encR encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput hSq ?_
      have hGSKz := hGSKq.comp (fst (encPair encR encNat) encNat)
      have huz := huq.comp (fst (encPair encR encNat) encNat)
      have hsz : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => z.2)
          (encPair (encPair encR encNat) encNat) encNat := by fun_prop
      exact computableInPolyTime_isHeavyRep.comp (hGSKz.prod (hsz.prod huz))
    have hclen : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 q.2).length)
        (encPair encR encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp
          (computableInPolyTime_cleanOf.comp (hGSKq.prod huq)))
    have hk1q : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 + 1)
        (encPair encR encNat) encNat := by polytime
    have hge : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 q.2).length))
        (encPair encR encNat) encBool :=
      ComputableInPolyTime.binary_le' hk1q hclen
    exact bool_and.comp ((bool_not.comp hany).prod hge)
  -- Branch 10..7 inside `some rMaj`
  have hsome_maj : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => ucvdSomeMaj q.1 q.2)
      (encPair encR encNat) encGraphParam := by
    let encQ := encPair encR encNat
    have hGq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
        encQ encGraph := by fun_prop
    have hGSq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1)
        encQ encGSL := by fun_prop
    have hVq : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1.vertices)
        encQ (encList encNat) := by fun_prop
    have hkq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        encQ encNat := by fun_prop
    have hlPq := hlPrime.comp (fst encR encNat)
    have hc : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length)
        encQ encUnary :=
      (ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp (hGSq.prod (snd encR encNat)))
    have hfind7 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.vertices.find? fun v =>
            decide (degreeNat q.1.1.1.1 v + 1 < (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length))
        encQ (encOption encNat) := by
      refine ComputableInPolyTime.findWithInput hVq ?_
      have hdv := computableInPolyTime_degreeNat.comp
        ((hGq.comp (fst encQ encNat)).prod (snd encQ encNat))
      have hdv1 := ComputableInPolyTime.unary_add.comp (hdv.prod (const 1))
      have hcz := hc.comp (fst encQ encNat)
      exact ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hdv1)
        (ComputableInPolyTime.unary_to_binary.comp hcz)
    have hsome7 : ComputableInPolyTime
        (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => ucvdSome7 z.1 z.2)
        (encPair encQ encNat) encGraphParam :=
      (hdel1.comp (((fst encR encNat).comp (fst encQ encNat)).prod (snd encQ encNat))).of_enc_eq
        fun _ => rfl
    have hfind8 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          (q.1.1.2.filter fun u =>
            !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u) &&
              decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u).length)).find? fun u =>
            decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u).length =
              (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length) &&
            q.1.1.1.2.any fun s => (cliqueOf q.1.1.1.1 q.1.1.1.2 u).any fun w =>
              q.1.1.1.1.adjBool s w)
        encQ (encOption encNat) := by
      refine ComputableInPolyTime.findWithInput hlPq ?_
      have hGSz := hGSq.comp (fst encQ encNat)
      have huz : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => z.2)
          (encPair encQ encNat) encNat := by fun_prop
      have hCu := computableInPolyTime_cliqueOf.comp (hGSz.prod huz)
      have hCulen := (ComputableInPolyTime.length (enc := encNat)).comp hCu
      have heq : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            decide ((cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.2).length =
              (cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.1.2).length))
          (encPair encQ encNat) encBool :=
        (ComputableInPolyTime.unary_beq hCulen (hc.comp (fst encQ encNat))).of_enc_eq fun z => by
          congr 1
      have hSz : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.2)
          (encPair encQ encNat) (encList encNat) := by fun_prop
      have hany : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            z.1.1.1.1.2.any fun s => (cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.2).any fun w =>
              z.1.1.1.1.1.adjBool s w)
          (encPair encQ encNat) encBool := by
        refine ComputableInPolyTime.anyWithInput hSz ?_
        refine ComputableInPolyTime.anyWithInput (hCu.comp (fst _ _)) ?_
        have hGw : ComputableInPolyTime
            (fun w : ((((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
              w.1.1.1.1.1.1.1)
            (encPair (encPair (encPair encQ encNat) encNat) encNat) encGraph := by fun_prop
        have hsw : ComputableInPolyTime
            (fun w : ((((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.1.2)
            (encPair (encPair (encPair encQ encNat) encNat) encNat) encNat := by fun_prop
        have hww : ComputableInPolyTime
            (fun w : ((((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.2)
            (encPair (encPair (encPair encQ encNat) encNat) encNat) encNat := by fun_prop
        exact Graph.computableInPolyTime_adjBool_comp hGw hsw hww
      exact bool_and.comp (heq.prod hany)
    have hsome8 : ComputableInPolyTime
        (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => ucvdSome8 z.1 z.2)
        (encPair encQ encNat) encGraphParam := by
      unfold ucvdSome8
      have hGz : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1)
          (encPair encQ encNat) encGraph := by fun_prop
      have hSz : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.2)
          (encPair encQ encNat) (encList encNat) := by fun_prop
      have hkz : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2)
          (encPair encQ encNat) encNat := by fun_prop
      have hC8 := computableInPolyTime_cliqueOf.comp
        ((hGSq.comp (fst encQ encNat)).prod (snd encQ encNat))
      have hNC : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            z.1.1.1.1.2.filter fun s =>
              (cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.2).any fun w => z.1.1.1.1.1.adjBool s w)
          (encPair encQ encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput hSz ?_
        refine ComputableInPolyTime.anyWithInput (hC8.comp (fst _ _)) ?_
        have hGw : ComputableInPolyTime
            (fun w : ((((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.1.1.1.1.1.1.1)
            (encPair (encPair (encPair encQ encNat) encNat) encNat) encGraph := by fun_prop
        have hsw : ComputableInPolyTime
            (fun w : ((((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.1.2)
            (encPair (encPair (encPair encQ encNat) encNat) encNat) encNat := by fun_prop
        have hww : ComputableInPolyTime
            (fun w : ((((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => w.2)
            (encPair (encPair (encPair encQ encNat) encNat) encNat) encNat := by fun_prop
        exact Graph.computableInPolyTime_adjBool_comp hGw hsw hww
      have hNClen := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp hNC)
      have hlt : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            decide (z.1.1.2 < (z.1.1.1.1.2.filter fun s =>
              (cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.2).any fun w => z.1.1.1.1.1.adjBool s w).length))
          (encPair encQ encNat) encBool :=
        ComputableInPolyTime.binary_lt' hkz hNClen
      have hsub := ComputableInPolyTime.binary_sub.comp (hkz.prod hNClen)
      exact hlt.ite (const (graphP3, 0))
        ((computableInPolyTime_delVertsNorm.comp (hGz.prod hNC)).prod hsub)
    have hnone8 : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          if decide (q.1.2 < ((q.1.1.2.filter fun u =>
              !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u) &&
                decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u).length)).filter fun u =>
              decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length <
                (cliqueOf q.1.1.1.1 q.1.1.1.2 u).length)).length) then
            (graphP3, 0)
          else (q.1.1.1.1, q.1.2))
        encQ encGraphParam := by
      have hbig : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
            ((q.1.1.2.filter fun u =>
              !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u) &&
                decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u).length)).filter fun u =>
              decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length <
                (cliqueOf q.1.1.1.1 q.1.1.1.2 u).length)).length)
          encQ encNat := by
        have hf : ComputableInPolyTime
            (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
              (q.1.1.2.filter fun u =>
                !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u) &&
                  decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u).length)).filter fun u =>
                decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length <
                  (cliqueOf q.1.1.1.1 q.1.1.1.2 u).length))
            encQ (encList encNat) := by
          refine ComputableInPolyTime.filterWithInput hlPq ?_
          have hCu := (ComputableInPolyTime.length (enc := encNat)).comp
            (computableInPolyTime_cliqueOf.comp ((hGSq.comp (fst _ _)).prod (snd _ _)))
          exact ComputableInPolyTime.binary_lt'
            (ComputableInPolyTime.unary_to_binary.comp (hc.comp (fst _ _)))
            (ComputableInPolyTime.unary_to_binary.comp hCu)
        exact ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length (enc := encNat)).comp hf)
      have hlt : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
            decide (q.1.2 < ((q.1.1.2.filter fun u =>
              !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u) &&
                decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u).length)).filter fun u =>
              decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length <
                (cliqueOf q.1.1.1.1 q.1.1.1.2 u).length)).length))
          encQ encBool :=
        ComputableInPolyTime.binary_lt' hkq hbig
      exact hlt.ite (const (graphP3, 0)) (hGq.prod hkq)
    have hmatch8 := ComputableInPolyTime.optionElimWithInput
      (body := ucvdSome8) hfind8 hnone8 hsome8
    exact (ComputableInPolyTime.optionElimWithInput
      (body := ucvdSome7) hfind7 hmatch8 hsome7).of_enc_eq fun q => by
        congr 1; unfold ucvdSomeMaj ucvdSome8 ucvdSome7; dsimp only
        cases q.1.1.1.1.vertices.find? (fun v =>
          decide (degreeNat q.1.1.1.1 v + 1 < (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length)) with
        | some v => rfl
        | none =>
          cases (q.1.1.2.filter fun u =>
            !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u) &&
              decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u).length)).find?
            (fun u => decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u).length =
              (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length) &&
              q.1.1.1.2.any fun s => (cliqueOf q.1.1.1.1 q.1.1.1.2 u).any fun w =>
                q.1.1.1.1.adjBool s w) <;> rfl
  -- `findMaj` on `lPrime`
  have hfindMaj : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        (r.1.2.filter fun u =>
          !r.1.1.2.any (fun s => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u) &&
            decide (r.2 + 1 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u).length)).find? fun u =>
          decide (r.2 + 1 ≤ ((r.1.2.filter fun u' =>
            !r.1.1.2.any (fun s => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u') &&
              decide (r.2 + 1 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u').length)).filter fun u' =>
            decide ((cliqueOf r.1.1.1 r.1.1.2 u').length =
              (cliqueOf r.1.1.1 r.1.1.2 u).length)).length))
      encR (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hlPrime ?_
    have hcnt : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.2.filter fun u' =>
            !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u') &&
              decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u').length)).filter fun u' =>
            decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u').length =
              (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length)).length)
        (encPair encR encNat) encNat := by
      have hf : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
            (q.1.1.2.filter fun u' =>
              !q.1.1.1.2.any (fun s => isHeavyRep q.1.1.1.1 q.1.1.1.2 q.1.2 s u') &&
                decide (q.1.2 + 1 ≤ (cleanOf q.1.1.1.1 q.1.1.1.2 q.1.2 u').length)).filter fun u' =>
              decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u').length =
                (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length))
          (encPair encR encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput (hlPrime.comp (fst encR encNat)) ?_
        have hGSz := hGS.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))
        have hlen1 := (ComputableInPolyTime.length (enc := encNat)).comp
          (computableInPolyTime_cliqueOf.comp (hGSz.prod (snd (encPair encR encNat) encNat)))
        have hlen2 := (ComputableInPolyTime.length (enc := encNat)).comp
          (computableInPolyTime_cliqueOf.comp
            (hGSz.prod ((snd encR encNat).comp (fst (encPair encR encNat) encNat))))
        exact (ComputableInPolyTime.unary_beq hlen1 hlen2).of_enc_eq fun z => by congr 1
      exact ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp hf)
    have hk1q : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 + 1)
        (encPair encR encNat) encNat := by polytime
    exact ComputableInPolyTime.binary_le' hk1q hcnt
  have hmatchMaj :=
    ComputableInPolyTime.optionElimWithInput (body := ucvdSomeMaj)
      hfindMaj (const (graphP3, 0)) hsome_maj
  -- `lPrime.length < 2 * k + 1`
  have hlPlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encNat)).comp hlPrime)
  have h2k1 : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => 2 * r.2 + 1)
      encR encNat := by polytime
  have hLlt : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        decide ((r.1.2.filter fun u =>
          !r.1.1.2.any (fun s => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u) &&
            decide (r.2 + 1 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u).length)).length < 2 * r.2 + 1))
      encR encBool :=
    ComputableInPolyTime.binary_lt' hlPlen h2k1
  have hbranchL := hLlt.ite (hG.prod hk) hmatchMaj
  -- Branch 7 (`Red6`)
  have hRed6_cond : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.all fun u => decide (r.2 + 2 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u).length))
      encR encBool := by
    refine allWithInput hreps ?_
    have hk2q : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 + 2)
        (encPair encR encNat) encNat := by polytime
    have hclen := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cleanOf.comp ((hGSK.comp (fst encR encNat)).prod (snd encR encNat))))
    exact ComputableInPolyTime.binary_le' hk2q hclen
  have hdropW : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.map fun u => (cleanOf r.1.1.1 r.1.1.2 r.2 u).headD u)
      encR (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hreps ?_
    exact computableInPolyTime_listHeadD
      (computableInPolyTime_cleanOf.comp ((hGSK.comp (fst encR encNat)).prod (snd encR encNat)))
      (snd encR encNat)
  have hbranch6 :=
    hRed6_cond.ite ((computableInPolyTime_delVertsNorm.comp (hG.prod hdropW)).prod hk) hbranchL
  exact hbranch6.of_enc_eq fun r => by
    congr 1; unfold ucvdBranch6; dsimp only
    split_ifs <;> try rfl
    cases (r.1.2.filter fun u =>
      !r.1.1.2.any (fun s => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u) &&
        decide (r.2 + 1 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u).length)).find? (fun u =>
      decide (r.2 + 1 ≤ ((r.1.2.filter fun u' =>
        !r.1.1.2.any (fun s => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u') &&
          decide (r.2 + 1 ≤ (cleanOf r.1.1.1 r.1.1.2 r.2 u').length)).filter
        fun u' => decide ((cliqueOf r.1.1.1 r.1.1.2 u').length =
          (cliqueOf r.1.1.1 r.1.1.2 u).length)).length)) <;> rfl

private def ucvdDel1 (r : ((Graph × List ℕ) × List ℕ) × ℕ) (u : ℕ) : Graph × ℕ :=
  (delVertsNorm r.1.1.1 [u], r.2 - 1)

private theorem computableInPolyTime_ucvdDel1 :
    ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => ucvdDel1 q.1 q.2)
      (encPair (encPair (encPair encGSL (encList encNat)) encNat) encNat) encGraphParam := by
  let encR := encPair (encPair encGSL (encList encNat)) encNat
  unfold ucvdDel1
  have hGq : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
      (encPair encR encNat) encGraph := by fun_prop
  have hsing : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => [q.2])
      (encPair encR encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((snd encR encNat).prod (const []))
  have hkm1 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 - 1)
      (encPair encR encNat) encNat := by polytime
  exact (computableInPolyTime_delVertsNorm.comp (hGq.prod hsing)).prod hkm1

private def ucvdBranch5 (r : ((Graph × List ℕ) × List ℕ) × ℕ) : Graph × ℕ :=
  let G := r.1.1.1
  let S := r.1.1.2
  let reps := r.1.2
  let k := r.2
  match S.find? fun s => !reps.any fun u => isHeavyRep G S k s u with
  | some s => ucvdDel1 r s
  | none => ucvdBranch6 r

private theorem computableInPolyTime_encR_GS :
    ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1)
      (encPair (encPair encGSL (encList encNat)) encNat) encGSL := by fun_prop

private theorem computableInPolyTime_encR_reps :
    ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.2)
      (encPair (encPair encGSL (encList encNat)) encNat) (encList encNat) := by fun_prop

private theorem computableInPolyTime_encR_k :
    ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.2)
      (encPair (encPair encGSL (encList encNat)) encNat) encNat := by fun_prop

private theorem computableInPolyTime_ucvdBranch5 :
    ComputableInPolyTime ucvdBranch5
      (encPair (encPair encGSL (encList encNat)) encNat) encGraphParam := by
  let encR := encPair (encPair encGSL (encList encNat)) encNat
  have hS : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1.2)
      encR (encList encNat) := by fun_prop
  have hGSK : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => (r.1.1, r.2))
      encR (encPair encGSL encNat) := computableInPolyTime_encR_GS.prod computableInPolyTime_encR_k
  have hfind4 : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.1.2.find? fun s => !r.1.2.any fun u => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u)
      encR (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hS ?_
    refine bool_not.comp
      (ComputableInPolyTime.anyWithInput (computableInPolyTime_encR_reps.comp (fst encR encNat)) ?_)
    have hGSKz := hGSK.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))
    have hsz := (snd encR encNat).comp (fst (encPair encR encNat) encNat)
    have huz := snd (encPair encR encNat) encNat
    exact computableInPolyTime_isHeavyRep.comp (hGSKz.prod (hsz.prod huz))
  exact (ComputableInPolyTime.optionElimWithInput (body := ucvdDel1)
    hfind4 computableInPolyTime_ucvdBranch6 computableInPolyTime_ucvdDel1).of_enc_eq fun r => by
    congr 1; unfold ucvdBranch5; dsimp only
    cases r.1.1.2.find? (fun s => !r.1.2.any fun u => isHeavyRep r.1.1.1 r.1.1.2 r.2 s u) <;> rfl

private def ucvdBranch4 (r : ((Graph × List ℕ) × List ℕ) × ℕ) : Graph × ℕ :=
  let G := r.1.1.1
  let S := r.1.1.2
  let reps := r.1.2
  let k := r.2
  if !reps.any fun u => decide (8 * k ≤ (cliqueOf G S u).length) then
    (G, k)
  else
    match reps.find? fun r2 =>
        reps.any fun r1 =>
          decide ((cliqueOf G S r2).length + 4 * k < (cliqueOf G S r1).length) with
    | some r2 => ucvdSome3a r r2
    | none => ucvdBranch5 r

/-- Helper: `ucvdStep` inner branch (`8k ≤ |C|`, `Red3a`, `Red4`, `ucvdBranch6`). -/
private theorem computableInPolyTime_ucvdBranch4 :
    ComputableInPolyTime ucvdBranch4
      (encPair (encPair encGSL (encList encNat)) encNat) encGraphParam := by
  let encR := encPair (encPair encGSL (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1.1)
      encR encGraph := by fun_prop
  have hGS := computableInPolyTime_encR_GS
  have hreps := computableInPolyTime_encR_reps
  have hk := computableInPolyTime_encR_k
  have hfind3a : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.find? fun r2 => r.1.2.any fun r1 =>
          decide ((cliqueOf r.1.1.1 r.1.1.2 r2).length + 4 * r.2 <
            (cliqueOf r.1.1.1 r.1.1.2 r1).length))
      encR (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hreps ?_
    refine ComputableInPolyTime.anyWithInput (hreps.comp (fst encR encNat)) ?_
    have hGSz := hGS.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))
    have hlen2 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp
            (hGSz.prod ((snd encR encNat).comp (fst (encPair encR encNat) encNat)))))
    have hlen1 := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp (hGSz.prod (snd (encPair encR encNat) encNat))))
    have h4kz : ComputableInPolyTime
        (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => 4 * z.1.1.2)
        (encPair (encPair encR encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mul.comp
        ((const 4).prod (hk.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))))
    have hsum := ComputableInPolyTime.binary_add.comp (hlen2.prod h4kz)
    exact ComputableInPolyTime.binary_lt' hsum hlen1
  have hsome3a : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => ucvdSome3a q.1 q.2)
      (encPair encR encNat) encGraphParam := by
    unfold ucvdSome3a
    have hGq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
        (encPair encR encNat) encGraph := by fun_prop
    have hkq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        (encPair encR encNat) encNat := by fun_prop
    have hC2 := computableInPolyTime_cliqueOf.comp
      ((hGS.comp (fst encR encNat)).prod (snd encR encNat))
    have hC2len := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp hC2)
    have hlt : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          decide (q.1.2 < (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length))
        (encPair encR encNat) encBool :=
      ComputableInPolyTime.binary_lt' hkq hC2len
    have hsub := ComputableInPolyTime.binary_sub.comp (hkq.prod hC2len)
    exact hlt.ite (const (graphP3, 0))
      ((computableInPolyTime_delVertsNorm.comp (hGq.prod hC2)).prod hsub)
  have hmatch3a := ComputableInPolyTime.optionElimWithInput
    (body := ucvdSome3a) hfind3a computableInPolyTime_ucvdBranch5 hsome3a
  have hhasBig : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.any fun u => decide (8 * r.2 ≤ (cliqueOf r.1.1.1 r.1.1.2 u).length))
      encR encBool := by
    refine ComputableInPolyTime.anyWithInput hreps ?_
    have h8kq : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => 8 * q.1.2)
        (encPair encR encNat) encNat := by polytime
    have hlen := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp ((hGS.comp (fst encR encNat)).prod (snd encR encNat))))
    exact ComputableInPolyTime.binary_le' h8kq hlen
  exact ((bool_not.comp hhasBig).ite (hG.prod hk) hmatch3a).of_enc_eq fun r => by
    congr 1; unfold ucvdBranch4; dsimp only [Function.comp_apply]
    by_cases h4 : (!r.1.2.any fun u =>
        decide (8 * r.2 ≤ (cliqueOf r.1.1.1 r.1.1.2 u).length)) = true
    · simp only [h4, ↓reduceIte]
    · simp only [h4, Bool.false_eq_true, ↓reduceIte]
      cases r.1.2.find? (fun r2 =>
        r.1.2.any fun r1 =>
          decide ((cliqueOf r.1.1.1 r.1.1.2 r2).length + 4 * r.2 <
            (cliqueOf r.1.1.1 r.1.1.2 r1).length)) <;> rfl

private def ucvdBranch2 (r : ((Graph × List ℕ) × List ℕ) × ℕ) : Graph × ℕ :=
  let G := r.1.1.1
  let S := r.1.1.2
  let reps := r.1.2
  let k := r.2
  let c0Reps := reps.filter fun u => isIsoCliqueRep G S u
  match c0Reps.find? fun u =>
      decide (k + 1 < (c0Reps.filter fun u' =>
        decide ((cliqueOf G S u').length = (cliqueOf G S u).length)).length) with
  | some r0 => ucvdSome2 r r0
  | none =>
    let c0SizeCount := (c0Reps.filter fun u =>
      c0Reps.all fun u' =>
        decide ((cliqueOf G S u').length ≠ (cliqueOf G S u).length) || decide (u ≤ u')).length
    if decide (k + 1 < c0SizeCount) then (graphP3, 0)
    else ucvdBranch4 r

private theorem computableInPolyTime_ucvdBranch2 :
    ComputableInPolyTime ucvdBranch2
      (encPair (encPair encGSL (encList encNat)) encNat) encGraphParam := by
  let encR := encPair (encPair encGSL (encList encNat)) encNat
  have hGS : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1)
      encR encGSL := by fun_prop
  have hreps : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.2)
      encR (encList encNat) := by fun_prop
  have hc0Reps : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.filter fun u => isIsoCliqueRep r.1.1.1 r.1.1.2 u)
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hreps ?_
    exact computableInPolyTime_isIsoCliqueRep.comp
      ((hGS.comp (fst encR encNat)).prod (snd encR encNat))
  have hc0SzCnt : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        ((r.1.2.filter fun u => isIsoCliqueRep r.1.1.1 r.1.1.2 u).filter fun u =>
          (r.1.2.filter fun u' => isIsoCliqueRep r.1.1.1 r.1.1.2 u').all fun u' =>
            decide ((cliqueOf r.1.1.1 r.1.1.2 u').length ≠ (cliqueOf r.1.1.1 r.1.1.2 u).length) ||
              decide (u ≤ u')).length)
      encR encNat := by
    have hf : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
          (r.1.2.filter fun u => isIsoCliqueRep r.1.1.1 r.1.1.2 u).filter fun u =>
            (r.1.2.filter fun u' => isIsoCliqueRep r.1.1.1 r.1.1.2 u').all fun u' =>
              decide ((cliqueOf r.1.1.1 r.1.1.2 u').length ≠ (cliqueOf r.1.1.1 r.1.1.2 u).length) ||
                decide (u ≤ u'))
        encR (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hc0Reps ?_
      refine allWithInput (hc0Reps.comp (fst encR encNat)) ?_
      have hGSz := hGS.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))
      have hlen1 := (ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp (hGSz.prod (snd (encPair encR encNat) encNat)))
      have hlen2 := (ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp
            (hGSz.prod ((snd encR encNat).comp (fst (encPair encR encNat) encNat))))
      have hne : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
            decide ((cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.2).length ≠
              (cliqueOf z.1.1.1.1.1 z.1.1.1.1.2 z.1.2).length))
          (encPair (encPair encR encNat) encNat) encBool :=
        (bool_not.comp (ComputableInPolyTime.unary_beq hlen1 hlen2)).of_enc_eq fun z => by
          congr 1
      have hle : ComputableInPolyTime
          (fun z : ((((Graph × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => decide (z.1.2 ≤ z.2))
          (encPair (encPair encR encNat) encNat) encBool :=
        ComputableInPolyTime.binary_le'
          ((snd encR encNat).comp (fst (encPair encR encNat) encNat))
          (snd (encPair encR encNat) encNat)
      exact bool_or.comp (hne.prod hle)
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp hf)
  have hk1 : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.2 + 1)
      encR encNat := by polytime
  have hRed3_lt : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        decide (r.2 + 1 < ((r.1.2.filter fun u => isIsoCliqueRep r.1.1.1 r.1.1.2 u).filter fun u =>
          (r.1.2.filter fun u' => isIsoCliqueRep r.1.1.1 r.1.1.2 u').all fun u' =>
            decide ((cliqueOf r.1.1.1 r.1.1.2 u').length ≠ (cliqueOf r.1.1.1 r.1.1.2 u).length) ||
              decide (u ≤ u')).length))
      encR encBool :=
    ComputableInPolyTime.binary_lt' hk1 hc0SzCnt
  have hbranch3 := hRed3_lt.ite (const (graphP3, 0)) computableInPolyTime_ucvdBranch4
  have hfind2 : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        (r.1.2.filter fun u => isIsoCliqueRep r.1.1.1 r.1.1.2 u).find? fun u =>
          decide (r.2 + 1 < ((r.1.2.filter fun u' =>
            isIsoCliqueRep r.1.1.1 r.1.1.2 u').filter fun u' =>
            decide ((cliqueOf r.1.1.1 r.1.1.2 u').length =
              (cliqueOf r.1.1.1 r.1.1.2 u).length)).length))
      encR (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hc0Reps ?_
    have hk1q : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 + 1)
        (encPair encR encNat) encNat := by polytime
    have hcnt : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.2.filter fun u' => isIsoCliqueRep q.1.1.1.1 q.1.1.1.2 u').filter fun u' =>
            decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u').length =
              (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length)).length)
        (encPair encR encNat) encNat := by
      have hf : ComputableInPolyTime
          (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
            (q.1.1.2.filter fun u' => isIsoCliqueRep q.1.1.1.1 q.1.1.1.2 u').filter fun u' =>
              decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u').length =
                (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length))
          (encPair encR encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput (hc0Reps.comp (fst encR encNat)) ?_
        have hGSz := hGS.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))
        have hlen1 := (ComputableInPolyTime.length (enc := encNat)).comp
          (computableInPolyTime_cliqueOf.comp (hGSz.prod (snd (encPair encR encNat) encNat)))
        have hlen2 := (ComputableInPolyTime.length (enc := encNat)).comp
          (computableInPolyTime_cliqueOf.comp
            (hGSz.prod ((snd encR encNat).comp (fst (encPair encR encNat) encNat))))
        exact (ComputableInPolyTime.unary_beq hlen1 hlen2).of_enc_eq fun z => by congr 1
      exact ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp hf)
    exact ComputableInPolyTime.binary_lt' hk1q hcnt
  have hsome2 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => ucvdSome2 q.1 q.2)
      (encPair encR encNat) encGraphParam := by
    unfold ucvdSome2
    have hGq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
        (encPair encR encNat) encGraph := by fun_prop
    have hkq : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
        (encPair encR encNat) encNat := by fun_prop
    have hszReps : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          (q.1.1.2.filter fun u => isIsoCliqueRep q.1.1.1.1 q.1.1.1.2 u).filter fun u' =>
            decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u').length =
              (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length))
        (encPair encR encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hc0Reps.comp (fst encR encNat)) ?_
      have hGSz := hGS.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))
      have hlen1 := (ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp (hGSz.prod (snd (encPair encR encNat) encNat)))
      have hlen2 := (ComputableInPolyTime.length (enc := encNat)).comp
        (computableInPolyTime_cliqueOf.comp
            (hGSz.prod ((snd encR encNat).comp (fst (encPair encR encNat) encNat))))
      exact (ComputableInPolyTime.unary_beq hlen1 hlen2).of_enc_eq fun z => by congr 1
    have hk1q : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 + 1)
        (encPair encR encNat) encNat := by polytime
    have hdrop := computableInPolyTime_listDrop_binary hk1q hszReps
    have hflat : ComputableInPolyTime
        (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
          (((q.1.1.2.filter fun u => isIsoCliqueRep q.1.1.1.1 q.1.1.1.2 u).filter fun u' =>
            decide ((cliqueOf q.1.1.1.1 q.1.1.1.2 u').length =
              (cliqueOf q.1.1.1.1 q.1.1.1.2 q.2).length)).drop (q.1.2 + 1)).flatMap fun u' =>
            cliqueOf q.1.1.1.1 q.1.1.1.2 u')
        (encPair encR encNat) (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput hdrop ?_
      exact computableInPolyTime_cliqueOf.comp
        ((hGS.comp ((fst encR encNat).comp (fst (encPair encR encNat) encNat))).prod
          (snd (encPair encR encNat) encNat))
    exact (computableInPolyTime_delVertsNorm.comp (hGq.prod hflat)).prod hkq
  exact (ComputableInPolyTime.optionElimWithInput
    (body := ucvdSome2) hfind2 hbranch3 hsome2).of_enc_eq fun r => by
    congr 1; unfold ucvdBranch2; dsimp only
    cases (r.1.2.filter fun u => isIsoCliqueRep r.1.1.1 r.1.1.2 u).find? (fun u =>
      decide (r.2 + 1 < ((r.1.2.filter fun u' => isIsoCliqueRep r.1.1.1 r.1.1.2 u').filter
        fun u' => decide ((cliqueOf r.1.1.1 r.1.1.2 u').length =
          (cliqueOf r.1.1.1 r.1.1.2 u).length)).length)) <;> rfl

private def ucvdPost (r : ((Graph × List ℕ) × List ℕ) × ℕ) : Graph × ℕ :=
  match r.1.1.2.find? fun s => isRed1Vert r.1.1.1 r.1.1.2 r.1.2 r.2 s with
  | some s => ucvdDel1 r s
  | none => ucvdBranch2 r

/-- Helper: `ucvdStep` post-branch given `(((G, S), reps), k)`. -/
private theorem computableInPolyTime_ucvdPost :
    ComputableInPolyTime ucvdPost
      (encPair (encPair encGSL (encList encNat)) encNat) encGraphParam := by
  let encR := encPair (encPair encGSL (encList encNat)) encNat
  have hS : ComputableInPolyTime (fun r : ((Graph × List ℕ) × List ℕ) × ℕ => r.1.1.2)
      encR (encList encNat) := by fun_prop
  have hfind1 : ComputableInPolyTime
      (fun r : ((Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.1.2.find? fun s => isRed1Vert r.1.1.1 r.1.1.2 r.1.2 r.2 s)
      encR (encOption encNat) :=
    ComputableInPolyTime.findWithInput hS computableInPolyTime_isRed1Vert
  exact (ComputableInPolyTime.optionElimWithInput
    (body := ucvdDel1) hfind1 computableInPolyTime_ucvdBranch2
    computableInPolyTime_ucvdDel1).of_enc_eq fun r => by
    congr 1; unfold ucvdPost
    cases r.1.1.2.find? (fun s => isRed1Vert r.1.1.1 r.1.1.2 r.1.2 r.2 s) <;> rfl

@[fun_prop]
theorem computableInPolyTime_ucvdStep :
    ComputableInPolyTime ucvdStep encGraphParam encGraphParam := by
  have hG : ComputableInPolyTime (fun x : Graph × ℕ => x.1) encGraphParam encGraph :=
    fst encGraph encNat
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat :=
    snd encGraph encNat
  have hk0 : ComputableInPolyTime (fun x : Graph × ℕ => x.2 == 0) encGraphParam encBool := by
    polytime
  have hb0 : ComputableInPolyTime
      (fun x : Graph × ℕ => if isUniformClusterBool x.1 then (graphK0, 0) else (graphP3, 0))
      encGraphParam encGraphParam :=
    (computableInPolyTime_isUniformClusterBool.comp hG).ite
      (const (graphK0, 0)) (const (graphP3, 0))
  have hV : ComputableInPolyTime (fun x : Graph × ℕ => x.1.vertices)
      encGraphParam (encList encNat) := by fun_prop
  have hnBin : ComputableInPolyTime (fun x : Graph × ℕ => x.1.vertices.length)
      encGraphParam encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length (enc :=
      encNat)).comp hV)
  have h154k3 : ComputableInPolyTime (fun x : Graph × ℕ => 154 * x.2 ^ 3)
      encGraphParam encNat := by polytime
  have hnle : ComputableInPolyTime
      (fun x : Graph × ℕ => decide (x.1.vertices.length ≤ 154 * x.2 ^ 3))
      encGraphParam encBool :=
    ComputableInPolyTime.binary_le' hnBin h154k3
  have hP := computableInPolyTime_greedyMaximalP3.comp hG
  have hPlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat (encPair encNat encNat))).comp hP)
  have hkltP : ComputableInPolyTime
      (fun x : Graph × ℕ => decide (x.2 < (greedyMaximalP3 x.1).length))
      encGraphParam encBool :=
    ComputableInPolyTime.binary_lt' hk hPlen
  have hS := computableInPolyTime_p3Vertices.comp hP
  have hGS := hG.prod hS
  have hreps : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        x.1.vertices.filter fun r => isCliqueRep x.1 (p3Vertices (greedyMaximalP3 x.1)) r)
      encGraphParam (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    exact computableInPolyTime_isCliqueRep.comp
      ((hGS.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
  exact (hk0.ite hb0 (hnle.ite (id' (encIn := encGraphParam))
    (hkltP.ite (const (graphP3, 0))
      (computableInPolyTime_ucvdPost.comp ((hGS.prod hreps).prod hk))))).of_enc_eq fun x => by
    congr 1

/-- Cubic encoding length bound for any canonical graph `G`. -/
private theorem length_encGraph_le_of_canonical {G : Graph} (hcan : IsCanonicalGraph G) :
    (encGraph G).length ≤ 16 * (G.vertices.length + 1) ^ 3 := by
  set n := G.vertices.length
  have hv : (encList encNat G.vertices).length ≤ n * (2 * n + 1) := by
    rw [hcan.1, length_encList]
    have hle : ∀ x ∈ (List.range n).map (fun a => 2 * (encNat a).length + 1), x ≤ 2 * n + 1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have ha' := List.mem_range.mp ha
      have := length_encNat_le_self a
      omega
    simpa [List.length_map, List.length_range] using List.sum_le_length_nsmul _ (2 * n + 1) hle
  have he_len : G.edges.length ≤ n * n := by
    rw [← List.toFinset_card_of_nodup hcan.2.1]
    have hsub : G.edges.toFinset ⊆ (Finset.range n).product (Finset.range n) := by
      intro p hp
      have hp' := hcan.2.2 p (List.mem_toFinset.mp hp)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    calc G.edges.toFinset.card ≤ ((Finset.range n).product (Finset.range n)).card :=
          Finset.card_le_card hsub
      _ = n * n := by simp
  have he : (encList (encPair encNat encNat) G.edges).length ≤ n * n * (6 * n + 3) := by
    rw [length_encList]
    have hle : ∀ x ∈ G.edges.map (fun p => 2 * (encPair encNat encNat p).length + 1), x ≤
      6 * n + 3 := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp' := hcan.2.2 p hp
      rw [length_encPair]
      have ha := length_encNat_le_self p.1
      have hb := length_encNat_le_self p.2
      omega
    have hsum := List.sum_le_length_nsmul _ (6 * n + 3) hle
    simp only [List.length_map, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ he_len)
  have henc : (encGraph G).length =
      2 * (encList encNat G.vertices).length + 1 +
        (encList (encPair encNat encNat) G.edges).length := by
    rw [encGraph_apply, length_encPair]
  rw [henc]; nlinarith

@[fun_prop]
theorem computableInPolyTime_ucvdKernelRaw :
    ComputableInPolyTime ucvdKernelRaw encGraphParam encGraphParam := by
  have hG0 : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat :=
    snd encGraph encNat
  have hcnt : ComputableInPolyTime
      (fun x : Graph × ℕ => (normalizeGraph x.1).vertices.length + 1)
      encGraphParam encUnary := by
    have hV : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices)
        encGraphParam (encList encNat) :=
      (by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG0
    exact ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.length (enc := encNat)).comp hV).prod (const 1))
  have hinit : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1, x.2))
      encGraphParam encGraphParam := hG0.prod hk
  -- Use `iterateWith_spec` with dummy constant parameter `()`
  have hstep : ComputableInPolyTime (fun p : Unit × (Graph × ℕ) => ucvdStep p.2)
      (encPair encUnit encGraphParam) encGraphParam :=
    computableInPolyTime_ucvdStep.comp (snd encUnit encGraphParam)
  -- Polynomial bound on state encoding length: `≤ 32 * (|enc x| + 4)^3 + |enc x| + 2`
  have hpoly : ∃ c e, ∀ x : Graph × ℕ,
      32 * (max (normalizeGraph x.1).vertices.length 3 + 1) ^ 3 + (encNat x.2).length + 2 ≤
        c * ((encGraphParam x).length + 1) ^ e := by
    refine ⟨32 * 5 ^ 3 + 3, 3, fun x => ?_⟩
    have hn : (normalizeGraph x.1).vertices.length ≤ (encGraphParam x).length := by
      rw [normalizeGraph_vertices, List.length_range]
      have h1 : x.1.distinctVertices.length ≤ x.1.vertices.length := by
        rw [Graph.length_distinctVertices]; exact List.toFinset_card_le x.1.vertices
      have h2 : x.1.vertices.length ≤ (encList encNat x.1.vertices).length :=
        length_le_length_encList encNat x.1.vertices
      have h3 : (encList encNat x.1.vertices).length ≤ (encGraph x.1).length := by
        rw [encGraph_apply, length_encPair]; dsimp only; omega
      have h4 : (encGraph x.1).length ≤ (encGraphParam x).length := by
        rw [encGraphParam_def, length_encPair]; omega
      omega
    have hklen : (encNat x.2).length ≤ (encGraphParam x).length := by
      rw [encGraphParam_def, length_encPair]; omega
    have hmax : max (normalizeGraph x.1).vertices.length 3 + 1 ≤
        5 * ((encGraphParam x).length + 1) := by omega
    have hpow : (max (normalizeGraph x.1).vertices.length 3 + 1) ^ 3 ≤
        (5 * ((encGraphParam x).length + 1)) ^ 3 := Nat.pow_le_pow_left hmax 3
    have h53 : (5 * ((encGraphParam x).length + 1)) ^ 3 =
        5 ^ 3 * ((encGraphParam x).length + 1) ^ 3 := by ring
    have hlin : (encGraphParam x).length + 2 ≤ 3 * ((encGraphParam x).length + 1) ^ 3 := by
      have h1 : 1 ≤ ((encGraphParam x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have hp : ((encGraphParam x).length + 1) ^ 3 =
          ((encGraphParam x).length + 1) * ((encGraphParam x).length + 1) ^ 2 := by ring
      nlinarith
    nlinarith
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (step := fun (_ : Unit) => ucvdStep)
    (const (encIn := encGraphParam) (encOut := encUnit) ())
    hcnt hinit hstep
    (fun x _ st => IsCanonicalGraph st.1 ∧ st.2 ≤ x.2 ∧
      st.1.vertices.length ≤ max (normalizeGraph x.1).vertices.length 3)
    (fun x => ⟨isCanonicalGraph_normalizeGraph x.1, le_rfl, le_max_left _ _⟩)
    (fun x _ st _ ⟨hcan, hk_le, hlen_le⟩ => by
      have hs := ucvdStep_spec (k := st.2) hcan
      exact ⟨hs.1, hs.2.2.1.trans hk_le, hs.2.2.2.1.trans (max_le hlen_le (le_max_right _ _))⟩)
    (size := fun x =>
      32 * (max (normalizeGraph x.1).vertices.length 3 + 1) ^ 3 + (encNat x.2).length + 2)
    (by
      obtain ⟨c, e, hce⟩ := hpoly
      exact Turing.MultiTapeTM.PolyBounded.of_forall_le c e hce)
    (fun x _ st _ ⟨hcan, hk_le, hlen_le⟩ => by
      have hg := length_encGraph_le_of_canonical hcan
      have hpow : (st.1.vertices.length + 1) ^ 3 ≤
          (max (normalizeGraph x.1).vertices.length 3 + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hklen : (encNat st.2).length ≤ (encNat x.2).length + 1 := by
        have h := length_encNat_mono hk_le; omega
      change (encPair encGraph encNat st).length ≤ _
      rw [length_encPair]
      omega)).1
  exact hiter

/-- **Theorem `\ref{UCVD}`**: Uniform Cluster Vertex Deletion (`UCVD`) parameterized by solution
size `k` admits a polynomial-time kernelization returning an equivalent instance with at most
`154 k^3` vertices (for every `k ≥ 1`) and parameter `k' ≤ k`, together with a polynomial-size
`IsKernelization` certificate. -/
theorem ucvd_cubic_vertex_kernel :
    IsKernelization encGraphParam Prod.snd UCVD ucvdKernel
      (fun k => 32 * (154 * k ^ 3 + 4) ^ 3 + k + 2) ∧
    (∀ x, (ucvdKernel x).2 ≤ x.2) ∧
    (∀ x, 1 ≤ x.2 → (ucvdKernel x).1.distinctVertices.length ≤ 154 * x.2 ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk := isKernelization_of_vertex_kernel (A := UCVD) (K := ucvdKernelRaw)
      (vbound := fun k => 154 * k ^ 3 + 3)
      (fun G₁ G₂ k ⟨e⟩ => UCVD_iso_invariant G₁ G₂ k e) computableInPolyTime_ucvdKernelRaw
      (fun x => (ucvdKernelRaw_spec x).1.symm)
      (fun x => (ucvdKernelRaw_spec x).2.1)
      (fun x => (ucvdKernelRaw_spec x).2.2.2)
    have hbf : (fun k => 32 * (154 * k ^ 3 + 3 + 1) ^ 3 + k + 2) =
        (fun k => 32 * (154 * k ^ 3 + 4) ^ 3 + k + 2) := by funext k; ring
    rw [hbf] at hk
    exact hk
  · intro x; exact (ucvdKernelRaw_spec x).2.1
  · intro x hx
    change (normalizeGraph (ucvdKernelRaw x).1).distinctVertices.length ≤ 154 * x.2 ^ 3
    rw [normalizeGraph_distinctVertices_length]
    exact (ucvdKernelRaw_spec x).2.2.1 hx

/-- Corollary: `UCVD` parameterized by solution size admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem ucvd_hasPolyKernel : HasPolyKernel encGraphParam Prod.snd UCVD := by
  refine ⟨ucvdKernel, fun k => 32 * (154 * k ^ 3 + 4) ^ 3 + k + 2, ?_,
    ucvd_cubic_vertex_kernel.1⟩
  refine ⟨10, Filter.eventually_atTop.mpr ⟨200000000, fun k hk => ?_⟩⟩
  have h1 : 154 * k ^ 3 + 4 ≤ 155 * k ^ 3 := by
    have : 4 ≤ k ^ 3 := by
      calc 4 ≤ 200000000 := by omega
        _ ≤ k := hk
        _ ≤ k * k * k := by nlinarith
        _ = k ^ 3 := by ring
    nlinarith
  have h2 : (154 * k ^ 3 + 4) ^ 3 ≤ (155 * k ^ 3) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (155 * k ^ 3) ^ 3 = 155 ^ 3 * k ^ 9 := by ring
  have h4 : k + 2 ≤ 3 * k ^ 9 := by
    have hk8 : 1 ≤ k ^ 8 := Nat.one_le_pow 8 k (by omega)
    have hpow : k ^ 9 = k * k ^ 8 := by ring
    nlinarith
  have h5 : k ^ 10 = k * k ^ 9 := by ring
  nlinarith

end Papers.arxiv_2404_10023
