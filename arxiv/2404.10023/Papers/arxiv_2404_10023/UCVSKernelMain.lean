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

public import Papers.arxiv_2404_10023.UCVSKernelSound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates and Vertex Kernels for `UCEVS`/`UCIVS` (`arXiv:2404.10023`, §3)

This file certifies polynomial-time computability of the executable kernelizers `ucevsKernelRaw`
and `ucivsKernelRaw`, and exports:
- **Theorem `\ref{UCEVSkernel}`** (`ucevs_linear_vertex_kernel`, `ucevs_hasPolyKernel`): a
  polynomial-time linear vertex kernel for `UCEVS` with at most `3k ≤ 4k` vertices for `k ≥ 1`.
- **Repaired quadratic kernel for `UCIVS`** (`ucivs_quadratic_vertex_kernel`,
  `ucivs_hasPolyKernel`): a polynomial-time quadratic vertex kernel for `UCIVS` with at most
  `2k² + k` vertices for `k ≥ 1` (replacing the refuted Case 2 peeling rule of Theorem
  `\ref{UCIVSkernel}`; see `SourceNotes.lean`).
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Polynomial-Time Certificates for `UCVS` Helpers -/

private theorem length_flatMap_range (l : List ℕ) : (l.flatMap List.range).length = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.length_append, List.length_range, ih]

@[fun_prop]
theorem computableInPolyTime_listSum_unary :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hid : ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encUnary) := by
    fun_prop
  have hfm : ComputableInPolyTime (fun l : List ℕ => l.flatMap List.range)
      (encList encUnary) (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hid (ComputableInPolyTime.range.comp (snd _ _))
  have h : ComputableInPolyTime (fun l : List ℕ => (l.flatMap List.range).length)
      (encList encUnary) encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp hfm
  exact h.of_enc_eq fun l => congrArg encUnary (length_flatMap_range l).symm

@[fun_prop]
theorem computableInPolyTime_degreeNat_bin :
    ComputableInPolyTime (fun p : Graph × ℕ => degreeNat p.1 p.2)
      (encPair encGraph encNat) encNat :=
  unary_to_binary.comp computableInPolyTime_degreeNat

@[fun_prop]
theorem computableInPolyTime_hasIsolatedBool :
    ComputableInPolyTime hasIsolatedBool encGraph encBool := by
  have hV : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  refine ComputableInPolyTime.anyWithInput hV ?_
  exact unary_eq' computableInPolyTime_degreeNat (const 0)

@[fun_prop]
theorem computableInPolyTime_isEdgelessBool :
    ComputableInPolyTime isEdgelessBool encGraph encBool := by
  have hV : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  refine allWithInput hV ?_
  exact unary_eq' computableInPolyTime_degreeNat (const 0)

@[fun_prop]
theorem computableInPolyTime_minDegNat_unary :
    ComputableInPolyTime minDegNat encGraph encUnary := by
  have hV : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hrange : ComputableInPolyTime (fun G : Graph => List.range G.vertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  have hpred : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.any fun v => decide (degreeNat p.1 v = p.2))
      (encPair encGraph encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (hV.comp (fst encGraph encUnary)) ?_
    have hdeg : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => degreeNat q.1.1 q.2)
        (encPair (encPair encGraph encUnary) encNat) encUnary :=
      computableInPolyTime_degreeNat.comp
        (((fst encGraph encUnary).comp (fst _ _)).prod (snd _ _))
    have hd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encNat) encUnary :=
      (snd encGraph encUnary).comp (fst _ _)
    exact unary_eq' hdeg hd
  have hfind : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.vertices.length).find? fun d =>
          G.vertices.any fun v => decide (degreeNat G v = d))
      encGraph (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (test := fun G d =>
      G.vertices.any fun v => decide (degreeNat G v = d)) hrange hpred
  exact (ComputableInPolyTime.optionGetDWithInput hfind (const 0)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_minDegNat :
    ComputableInPolyTime minDegNat encGraph encNat :=
  unary_to_binary.comp computableInPolyTime_minDegNat_unary

private theorem bin_eq_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool :=
  (ComputableInPolyTime.beq (fst encNat encNat) (snd encNat encNat)).of_enc_eq fun p => by
    by_cases h : p.1 = p.2 <;> simp [h]

private theorem bin_le_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encNat encNat) encBool := by
  polytime

private theorem bin_lt_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool := by
  polytime

private theorem bin_add_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encPair encNat encNat) encNat := by
  polytime

@[fun_prop]
theorem computableInPolyTime_closedNbhdList :
    ComputableInPolyTime (fun p : Graph × ℕ => closedNbhdList p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  refine ComputableInPolyTime.filterWithInput hV ?_
  have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
  have heq := bin_eq_pt.comp ((snd (encPair encGraph encNat) encNat).prod hv)
  have hadj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
  exact bool_or.comp (heq.prod hadj)

@[fun_prop]
theorem computableInPolyTime_isClosedNbhdCliqueBool :
    ComputableInPolyTime (fun p : Graph × ℕ => isClosedNbhdCliqueBool p.1 p.2)
      (encPair encGraph encNat) encBool := by
  exact computableInPolyTime_isCliqueList.comp
    ((fst encGraph encNat).prod computableInPolyTime_closedNbhdList)

@[fun_prop]
theorem computableInPolyTime_isForcedRep :
    ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => isForcedRep q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph := by fun_prop
  have hd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
  have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
  have hdegEq : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => decide (degreeNat q.1.1 q.2 = q.1.2))
      (encPair (encPair encGraph encNat) encNat) encBool :=
    bin_eq_pt.comp ((computableInPolyTime_degreeNat_bin.comp (hG.prod hv)).prod hd)
  have hnbhd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => closedNbhdList q.1.1 q.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    computableInPolyTime_closedNbhdList.comp (hG.prod hv)
  have hall : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (closedNbhdList q.1.1 q.2).all fun w =>
          decide (degreeNat q.1.1 w ≠ q.1.2) || decide (q.2 ≤ w))
      (encPair (encPair encGraph encNat) encNat) encBool := by
    refine allWithInput hnbhd ?_
    let encR := encPair (encPair (encPair encGraph encNat) encNat) encNat
    have hG' : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1)
        encR encGraph := by fun_prop
    have hd' : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.2)
        encR encNat := by fun_prop
    have hv' : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.2)
        encR encNat := by fun_prop
    have hw' : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.2)
        encR encNat := by fun_prop
    have hdegw := computableInPolyTime_degreeNat_bin.comp (hG'.prod hw')
    have heq' := bin_eq_pt.comp (hdegw.prod hd')
    have hne : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ => decide (degreeNat r.1.1.1 r.2 ≠ r.1.1.2))
        encR encBool :=
      (bool_not.comp heq').of_enc_eq fun r => by
        by_cases h : degreeNat r.1.1.1 r.2 = r.1.1.2 <;> simp [h]
    have hle := bin_le_pt.comp (hv'.prod hw')
    exact bool_or.comp (hne.prod hle)
  exact bool_and.comp (hdegEq.prod hall)

@[fun_prop]
theorem computableInPolyTime_forcedReps :
    ComputableInPolyTime (fun p : Graph × ℕ => forcedReps p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  exact ComputableInPolyTime.filterWithInput hV computableInPolyTime_isForcedRep

@[fun_prop]
theorem computableInPolyTime_forcedFreq_unary :
    ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => forcedFreq q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encUnary := by
  have hreps : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => forcedReps q.1.1 q.1.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    computableInPolyTime_forcedReps.comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (forcedReps q.1.1 q.1.2).filter fun r => decide (q.2 = r) || q.1.1.adjBool r q.2)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hreps ?_
    have heq : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => decide (s.1.2 = s.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool :=
      bin_eq_pt.comp ((by fun_prop : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.2)
        _ encNat).prod (snd _ _))
    have hadj : ComputableInPolyTime
        (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.1.1.adjBool s.2 s.1.2)
        (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool :=
      Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
    exact bool_or.comp (heq.prod hadj)
  exact (ComputableInPolyTime.length (enc := encNat)).comp hfilt

@[fun_prop]
theorem computableInPolyTime_forcedCost_unary :
    ComputableInPolyTime (fun p : Graph × ℕ => forcedCost p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  have hmap : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.vertices.map fun u => forcedFreq p.1 p.2 u - 1)
      (encPair encGraph encNat) (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hV ?_
    exact unary_sub' computableInPolyTime_forcedFreq_unary (const 1)
  exact computableInPolyTime_listSum_unary.comp hmap

@[fun_prop]
theorem computableInPolyTime_forcedEdgeDisjBool :
    ComputableInPolyTime (fun p : Graph × ℕ => forcedEdgeDisjBool p.1 p.2)
      (encPair encGraph encNat) encBool := by
  have hreps := computableInPolyTime_forcedReps
  refine allWithInput hreps ?_
  refine allWithInput (hreps.comp (fst _ encNat)) ?_
  let encS := encPair (encPair (encPair encGraph encNat) encNat) encNat
  have hG : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.1.1)
      encS encGraph := by fun_prop
  have hr1 : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.2)
      encS encNat := by fun_prop
  have hr2 : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.2)
      encS encNat := by fun_prop
  have heq := bin_eq_pt.comp (hr1.prod hr2)
  have hN1 := computableInPolyTime_closedNbhdList.comp (hG.prod hr1)
  have hN2 := computableInPolyTime_closedNbhdList.comp (hG.prod hr2)
  have hinter : ComputableInPolyTime
      (fun s : ((Graph × ℕ) × ℕ) × ℕ =>
        (closedNbhdList s.1.1.1 s.1.2).filter fun u => (closedNbhdList s.1.1.1 s.2).contains u)
      encS (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hN1 ?_
    exact ComputableInPolyTime.contains (hN2.comp (fst encS encNat)) (snd encS encNat)
  have hle1 : ComputableInPolyTime
      (fun s : ((Graph × ℕ) × ℕ) × ℕ =>
        decide (((closedNbhdList s.1.1.1 s.1.2).filter
          fun u => (closedNbhdList s.1.1.1 s.2).contains u).length ≤ 1))
      encS encBool :=
    unary_le' ((ComputableInPolyTime.length (enc := encNat)).comp hinter) (const 1)
  exact bool_or.comp (heq.prod hle1)

@[fun_prop]
theorem computableInPolyTime_forcedCoversAllEdgesBool :
    ComputableInPolyTime (fun p : Graph × ℕ => forcedCoversAllEdgesBool p.1 p.2)
      (encPair encGraph encNat) encBool := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  refine allWithInput hV ?_
  refine allWithInput (hV.comp (fst _ _)) ?_
  have hG : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.1.1)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encGraph := by fun_prop
  have hu : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hv : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hnadj := bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hu hv)
  have hreps : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => forcedReps s.1.1.1 s.1.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) (encList encNat) :=
    computableInPolyTime_forcedReps.comp ((fst _ _).comp (fst _ _))
  have hany : ComputableInPolyTime
      (fun s : ((Graph × ℕ) × ℕ) × ℕ =>
        (forcedReps s.1.1.1 s.1.1.2).any fun r =>
          (decide (s.1.2 = r) || s.1.1.1.adjBool r s.1.2) &&
          (decide (s.2 = r) || s.1.1.1.adjBool r s.2))
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput hreps ?_
    let encT := encPair (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat
    have hGT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.1.1)
        encT encGraph := by fun_prop
    have huT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.2)
        encT encNat := by fun_prop
    have hvT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.1.2)
        encT encNat := by fun_prop
    have hrT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.2)
        encT encNat := by fun_prop
    have heq1 := bin_eq_pt.comp (huT.prod hrT)
    have hadj1 := Graph.computableInPolyTime_adjBool_comp hGT hrT huT
    have heq2 := bin_eq_pt.comp (hvT.prod hrT)
    have hadj2 := Graph.computableInPolyTime_adjBool_comp hGT hrT hvT
    exact bool_and.comp ((bool_or.comp (heq1.prod hadj1)).prod (bool_or.comp (heq2.prod hadj2)))
  exact bool_or.comp (hnadj.prod hany)

@[fun_prop]
theorem computableInPolyTime_remAdjBool :
    ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => remAdjBool s.1.1.1 s.1.1.2 s.1.2 s.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool := by
  have hG : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.1.1)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encGraph := by fun_prop
  have hu : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hw : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat := by fun_prop
  have hadj := Graph.computableInPolyTime_adjBool_comp hG hu hw
  have hreps : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => forcedReps s.1.1.1 s.1.1.2)
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) (encList encNat) :=
    computableInPolyTime_forcedReps.comp ((fst _ _).comp (fst _ _))
  have hany : ComputableInPolyTime
      (fun s : ((Graph × ℕ) × ℕ) × ℕ =>
        (forcedReps s.1.1.1 s.1.1.2).any fun r =>
          (decide (s.1.2 = r) || s.1.1.1.adjBool r s.1.2) &&
          (decide (s.2 = r) || s.1.1.1.adjBool r s.2))
      (encPair (encPair (encPair encGraph encNat) encNat) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput hreps ?_
    let encT := encPair (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat
    have hGT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.1.1)
        encT encGraph := by fun_prop
    have huT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.1.1.2)
        encT encNat := by fun_prop
    have hwT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.1.2)
        encT encNat := by fun_prop
    have hrT : ComputableInPolyTime (fun t : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => t.2)
        encT encNat := by fun_prop
    have heq1 := bin_eq_pt.comp (huT.prod hrT)
    have hadj1 := Graph.computableInPolyTime_adjBool_comp hGT hrT huT
    have heq2 := bin_eq_pt.comp (hwT.prod hrT)
    have hadj2 := Graph.computableInPolyTime_adjBool_comp hGT hrT hwT
    exact bool_and.comp ((bool_or.comp (heq1.prod hadj1)).prod (bool_or.comp (heq2.prod hadj2)))
  exact bool_and.comp (hadj.prod (bool_not.comp hany))

@[fun_prop]
theorem computableInPolyTime_activeHighVerts :
    ComputableInPolyTime (fun p : Graph × ℕ => activeHighVerts p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  refine ComputableInPolyTime.filterWithInput hV ?_
  exact ComputableInPolyTime.anyWithInput (hV.comp (fst _ _)) computableInPolyTime_remAdjBool

@[fun_prop]
theorem computableInPolyTime_ucevsForcedBaseCost_unary :
    ComputableInPolyTime (fun p : Graph × ℕ => ucevsForcedBaseCost p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  have hUact := computableInPolyTime_activeHighVerts
  have hfilt1 : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        p.1.vertices.filter fun u => !(activeHighVerts p.1 p.2).contains u &&
          decide (p.2 < degreeNat p.1 u))
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    let encQ := encPair (encPair encGraph encNat) encNat
    have hUact' := hUact.comp (fst (encPair encGraph encNat) encNat)
    have hnotc := bool_not.comp (ComputableInPolyTime.contains hUact' (snd _ _))
    have hd' : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encNat := by fun_prop
    have hdeg := computableInPolyTime_degreeNat_bin.comp
      (((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod (snd _ _))
    exact bool_and.comp (hnotc.prod (bin_lt_pt.comp (hd'.prod hdeg)))
  have hpart1 : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((p.1.vertices.filter fun u => !(activeHighVerts p.1 p.2).contains u &&
          decide (p.2 < degreeNat p.1 u)).map fun u => forcedFreq p.1 p.2 u - 1).sum)
      (encPair encGraph encNat) encUnary := by
    refine computableInPolyTime_listSum_unary.comp (ComputableInPolyTime.mapWithInput hfilt1 ?_)
    exact unary_sub' computableInPolyTime_forcedFreq_unary (const 1)
  have hpart2 : ComputableInPolyTime
      (fun p : Graph × ℕ => ((activeHighVerts p.1 p.2).map fun u => forcedFreq p.1 p.2 u).sum)
      (encPair encGraph encNat) encUnary :=
    computableInPolyTime_listSum_unary.comp
      (ComputableInPolyTime.mapWithInput hUact computableInPolyTime_forcedFreq_unary)
  exact unary_add.comp (hpart1.prod hpart2)

@[fun_prop]
theorem computableInPolyTime_ucevsRemGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => ucevsRemGraph p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  have hUact := computableInPolyTime_activeHighVerts
  have hes : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (activeHighVerts p.1 p.2).flatMap fun u =>
          ((activeHighVerts p.1 p.2).filter fun w =>
            decide (u < w) && remAdjBool p.1 p.2 u w).map fun w => (u, w))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hUact ?_
    have hfilt : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          (activeHighVerts q.1.1 q.1.2).filter fun w =>
            decide (q.2 < w) && remAdjBool q.1.1 q.1.2 q.2 w)
        (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hUact.comp (fst _ encNat)) ?_
      let encS := encPair (encPair (encPair encGraph encNat) encNat) encNat
      have hu : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.2)
          encS encNat := by fun_prop
      have hlt := bin_lt_pt.comp (hu.prod (snd _ _))
      exact bool_and.comp (hlt.prod computableInPolyTime_remAdjBool)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
  exact encGraph_mk_polyTime hUact hes

@[fun_prop]
theorem computableInPolyTime_ucivsCoreVerts :
    ComputableInPolyTime (fun p : Graph × ℕ => ucivsCoreVerts p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  refine ComputableInPolyTime.filterWithInput hV ?_
  let encQ := encPair (encPair encGraph encNat) encNat
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph := by fun_prop
  have hd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encNat := by fun_prop
  have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encNat := by fun_prop
  have hlt1 := bin_lt_pt.comp (hd.prod (computableInPolyTime_degreeNat_bin.comp (hG.prod hv)))
  have hnbhd := computableInPolyTime_closedNbhdList.comp (hG.prod hv)
  have hany : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (closedNbhdList q.1.1 q.2).any fun u => decide (q.1.2 < degreeNat q.1.1 u))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hnbhd ?_
    let encS := encPair encQ encNat
    have hG' : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.1.1)
        encS encGraph := by fun_prop
    have hd' : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.1.1.2)
        encS encNat := by fun_prop
    have hu' : ComputableInPolyTime (fun s : ((Graph × ℕ) × ℕ) × ℕ => s.2)
        encS encNat := by fun_prop
    exact bin_lt_pt.comp (hd'.prod (computableInPolyTime_degreeNat_bin.comp (hG'.prod hu')))
  exact bool_or.comp (hlt1.prod hany)

/-- `disjointUnionCliquesGraph H t s` is polynomial-time computable when `t` and `s` are
encoded in unary (`encUnary`). -/
@[fun_prop]
theorem computableInPolyTime_disjointUnionCliquesGraph :
    ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => disjointUnionCliquesGraph p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair encUnary encUnary)) encGraph := by
  let encIn := encPair encGraph (encPair encUnary encUnary)
  have hH₀ : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => normalizeGraph p.1)
      encIn encGraph := computableInPolyTime_normalizeGraph.comp (fst _ _)
  have hH₀V : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => (normalizeGraph p.1).vertices)
      encIn (encList encNat) := by fun_prop
  have hnU : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => (normalizeGraph p.1).vertices.length)
      encIn encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hH₀V
  have htU : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1) encIn encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hsU : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2) encIn encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have htotalU : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => (normalizeGraph p.1).vertices.length + p.2.1 * p.2.2)
      encIn encUnary :=
    unary_add.comp (hnU.prod (unary_mul' htU hsU))
  have hmapBin : ComputableInPolyTime (List.map (id : ℕ → ℕ))
      (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map unary_to_binary
  have hvs : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        List.range ((normalizeGraph p.1).vertices.length + p.2.1 * p.2.2))
      encIn (encList encNat) :=
    (hmapBin.comp (ComputableInPolyTime.range.comp htotalU)).of_enc_eq fun _ => by simp
  have hrangeT : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => List.range p.2.1)
      encIn (encList encNat) :=
    (hmapBin.comp (ComputableInPolyTime.range.comp htU)).of_enc_eq fun _ => by simp
  have hrangeS : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => List.range p.2.2)
      encIn (encList encNat) :=
    (hmapBin.comp (ComputableInPolyTime.range.comp hsU)).of_enc_eq fun _ => by simp
  have hgEdges : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        (List.range p.2.1).flatMap fun i =>
          (List.range p.2.2).flatMap fun a =>
            ((List.range p.2.2).filter fun b => decide (a < b)).map fun b =>
              ((normalizeGraph p.1).vertices.length + i * p.2.2 + a,
               (normalizeGraph p.1).vertices.length + i * p.2.2 + b))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrangeT ?_
    refine ComputableInPolyTime.flatMapWithInput (hrangeS.comp (fst encIn encNat)) ?_
    have hfilt : ComputableInPolyTime
        (fun q : ((Graph × (ℕ × ℕ)) × ℕ) × ℕ =>
          (List.range q.1.1.2.2).filter fun b => decide (q.2 < b))
        (encPair (encPair encIn encNat) encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        ((hrangeS.comp (fst encIn encNat)).comp (fst (encPair encIn encNat) encNat)) ?_
      let encR := encPair (encPair (encPair encIn encNat) encNat) encNat
      have ha : ComputableInPolyTime (fun r : (((Graph × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.2)
          encR encNat := by fun_prop
      exact bin_lt_pt.comp (ha.prod (snd _ _))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encR := encPair (encPair (encPair encIn encNat) encNat) encNat
    have hnB : ComputableInPolyTime
        (fun r : (((Graph × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => (normalizeGraph r.1.1.1.1).vertices.length)
        encR encNat :=
      unary_to_binary.comp (hnU.comp (((fst _ _).comp (fst _ _)).comp (fst _ _)))
    have hiB : ComputableInPolyTime (fun r : (((Graph × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.2)
        encR encNat := by fun_prop
    have hsB : ComputableInPolyTime (fun r : (((Graph × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.2)
        encR encNat :=
      unary_to_binary.comp (hsU.comp (((fst _ _).comp (fst _ _)).comp (fst _ _)))
    have haB : ComputableInPolyTime (fun r : (((Graph × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.2)
        encR encNat := by fun_prop
    have hbB : ComputableInPolyTime (fun r : (((Graph × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.2)
        encR encNat := by fun_prop
    have hbase := bin_add_pt.comp (hnB.prod (binary_mul.comp (hiB.prod hsB)))
    exact (bin_add_pt.comp (hbase.prod haB)).prod (bin_add_pt.comp (hbase.prod hbB))
  have hH₀E : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => (normalizeGraph p.1).edges)
      encIn (encList (encPair encNat encNat)) := by fun_prop
  have hes := ComputableInPolyTime.listAppend' hH₀E hgEdges
  exact encGraph_mk_polyTime hvs hes

/-! ### Section 2: Polynomial-Time Certificates for `ucevsKernelRaw` and `ucivsKernelRaw` -/

@[fun_prop]
theorem computableInPolyTime_ucevsKernelRaw :
    ComputableInPolyTime ucevsKernelRaw encGraphParam encGraphParam := by
  have hG : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph := computableInPolyTime_normalizeGraph.comp (fst _ _)
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat := snd _ _
  have hV : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices)
      encGraphParam (encList encNat) := by fun_prop
  have hnU : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices.length)
      encGraphParam encUnary := (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hnB : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices.length)
      encGraphParam encNat := unary_to_binary.comp hnU
  have hK2 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphK2, 0))
      encGraphParam encGraphParam := const (graphK2, 0)
  have hP3 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphP3, 0))
      encGraphParam encGraphParam := const (graphP3, 0)
  have hiso := computableInPolyTime_hasIsolatedBool.comp hG
  have hedg := computableInPolyTime_isEdgelessBool.comp hG
  have hlen : ComputableInPolyTime
      (fun x : Graph × ℕ => decide ((normalizeGraph x.1).vertices.length ≤ 2 * x.2))
      encGraphParam encBool := by polytime
  have hk0 : ComputableInPolyTime (fun x : Graph × ℕ => decide (x.2 = 0))
      encGraphParam encBool := bin_eq_pt.comp (hk.prod (const 0))
  have hucl := computableInPolyTime_isUniformClusterBool.comp hG
  have hdU := computableInPolyTime_minDegNat_unary.comp hG
  have hdB := computableInPolyTime_minDegNat.comp hG
  have hGd := hG.prod hdB
  have hhighLen : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        ((normalizeGraph x.1).vertices.filter
          fun v =>
            decide (minDegNat (normalizeGraph x.1) < degreeNat (normalizeGraph x.1) v)).length)
      encGraphParam encNat := by
    have hfilt : ComputableInPolyTime
        (fun x : Graph × ℕ =>
          (normalizeGraph x.1).vertices.filter
            fun v => decide (minDegNat (normalizeGraph x.1) < degreeNat (normalizeGraph x.1) v))
        encGraphParam (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hV ?_
      have hd' := hdB.comp (fst encGraphParam encNat)
      have hdeg := computableInPolyTime_degreeNat_bin.comp
        ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
      exact bin_lt_pt.comp (hd'.prod hdeg)
    exact unary_to_binary.comp ((ComputableInPolyTime.length (enc := encNat)).comp hfilt)
  have hallL : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (normalizeGraph x.1).vertices.all fun v =>
          decide (degreeNat (normalizeGraph x.1) v ≠ minDegNat (normalizeGraph x.1)) ||
          isClosedNbhdCliqueBool (normalizeGraph x.1) v)
      encGraphParam encBool := by
    refine allWithInput hV ?_
    have hdegv := computableInPolyTime_degreeNat_bin.comp
      ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
    have hd' := hdB.comp (fst encGraphParam encNat)
    have heqv := bin_eq_pt.comp (hdegv.prod hd')
    have hne : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          decide (degreeNat (normalizeGraph q.1.1) q.2 ≠ minDegNat (normalizeGraph q.1.1)))
        (encPair encGraphParam encNat) encBool :=
      (bool_not.comp heqv).of_enc_eq fun q => by
        by_cases h : degreeNat (normalizeGraph q.1.1) q.2 = minDegNat (normalizeGraph q.1.1) <;>
          simp [h]
    have hcl := computableInPolyTime_isClosedNbhdCliqueBool.comp
      ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
    exact bool_or.comp (hne.prod hcl)
  have hbad := bool_or.comp ((bin_lt_pt.comp (hk.prod hhighLen)).prod (bool_not.comp hallL))
  have hdk := bin_le_pt.comp (hk.prod hdB)
  have hdisj := computableInPolyTime_forcedEdgeDisjBool.comp hGd
  have hcov := computableInPolyTime_forcedCoversAllEdgesBool.comp hGd
  have hfcB := unary_to_binary.comp (computableInPolyTime_forcedCost_unary.comp hGd)
  have hcase1 :=
    bool_and.comp ((bool_and.comp (hdisj.prod hcov)).prod (bin_le_pt.comp (hfcB.prod hk)))
  have hUact := computableInPolyTime_activeHighVerts.comp hGd
  have hc0U := computableInPolyTime_ucevsForcedBaseCost_unary.comp hGd
  have hc0B := unary_to_binary.comp hc0U
  have hnonAct : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (normalizeGraph x.1).vertices.all fun u =>
          decide (degreeNat (normalizeGraph x.1) u ≤ minDegNat (normalizeGraph x.1)) ||
          (activeHighVerts (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))).contains u ||
          decide (1 ≤ forcedFreq (normalizeGraph x.1) (minDegNat (normalizeGraph x.1)) u))
      encGraphParam encBool := by
    refine allWithInput hV ?_
    have hdegu := computableInPolyTime_degreeNat_bin.comp
      ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
    have hd' := hdB.comp (fst encGraphParam encNat)
    have hUact' := hUact.comp (fst encGraphParam encNat)
    have hfreq := computableInPolyTime_forcedFreq_unary.comp
      ((hGd.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
    exact bool_or.comp ((bool_or.comp ((bin_le_pt.comp (hdegu.prod hd')).prod
      (ComputableInPolyTime.contains hUact' (snd encGraphParam encNat)))).prod
      (unary_le' (const 1) hfreq))
  have hfail := bool_or.comp
    ((bool_or.comp ((bool_not.comp hdisj).prod (bool_not.comp hnonAct))).prod
      (bin_lt_pt.comp (hk.prod hc0B)))
  have hemp : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (activeHighVerts (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))).isEmpty)
      encGraphParam encBool := by polytime
  -- In Case 2 we have `¬ (n ≤ 2 * k)`, so `k ≤ n`, hence `min n k = k` in `encUnary`.
  have hk_min_U : ComputableInPolyTime
      (fun x : Graph × ℕ => min (normalizeGraph x.1).vertices.length x.2)
      encGraphParam encUnary := binary_min_unary' hnU hk
  have hkrem_U : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        min (normalizeGraph x.1).vertices.length x.2 -
          ucevsForcedBaseCost (normalizeGraph x.1) (minDegNat (normalizeGraph x.1)))
      encGraphParam encUnary := unary_sub' hk_min_U hc0U
  have hd1U : ComputableInPolyTime
      (fun x : Graph × ℕ => minDegNat (normalizeGraph x.1) + 1)
      encGraphParam encUnary := unary_add.comp (hdU.prod (const 1))
  have ht_U : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (min (normalizeGraph x.1).vertices.length x.2 -
          ucevsForcedBaseCost (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))) /
          (minDegNat (normalizeGraph x.1) + 1) + 1)
      encGraphParam encUnary :=
    unary_add.comp ((unary_div' hkrem_U hd1U).prod (const 1))
  have hremG := computableInPolyTime_ucevsRemGraph.comp hGd
  have hsubk : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        x.2 - ucevsForcedBaseCost (normalizeGraph x.1) (minDegNat (normalizeGraph x.1)))
      encGraphParam encNat := by polytime
  have hcase2 : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (disjointUnionCliquesGraph
          (ucevsRemGraph (normalizeGraph x.1) (minDegNat (normalizeGraph x.1)))
          ((min (normalizeGraph x.1).vertices.length x.2 -
            ucevsForcedBaseCost (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))) /
            (minDegNat (normalizeGraph x.1) + 1) + 1)
          (minDegNat (normalizeGraph x.1) + 1),
         x.2 - ucevsForcedBaseCost (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))))
      encGraphParam encGraphParam :=
    (computableInPolyTime_disjointUnionCliquesGraph.comp (hremG.prod (ht_U.prod hd1U))).prod hsubk
  have hraw := hiso.ite (hedg.ite hK2 hP3)
    (hlen.ite (hG.prod hk)
      (hk0.ite (hucl.ite hK2 hP3)
        (hbad.ite hP3
          (hdk.ite (hcase1.ite hK2 hP3)
            (hfail.ite hP3 (hemp.ite hK2 hcase2))))))
  refine hraw.of_enc_eq fun x => ?_
  apply congrArg encGraphParam
  rw [ucevsKernelRaw_def]
  dsimp only [Function.comp_apply]
  by_cases h1 : hasIsolatedBool (normalizeGraph x.1) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (normalizeGraph x.1).vertices.length ≤ 2 * x.2
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hminEq : min (normalizeGraph x.1).vertices.length x.2 = x.2 :=
        Nat.min_eq_right (by omega)
      by_cases h3 : x.2 = 0
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (decide (x.2 < ((normalizeGraph x.1).vertices.filter
              fun v =>
                decide (minDegNat (normalizeGraph x.1) < degreeNat (normalizeGraph x.1) v)).length)
            || !((normalizeGraph x.1).vertices.all fun v =>
              decide (degreeNat (normalizeGraph x.1) v ≠ minDegNat (normalizeGraph x.1)) ||
              isClosedNbhdCliqueBool (normalizeGraph x.1) v)) = true
        · simp only [h4, ↓reduceIte]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : x.2 ≤ minDegNat (normalizeGraph x.1)
          · simp only [h5, decide_true, ↓reduceIte]
          · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!forcedEdgeDisjBool (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))
                || !((normalizeGraph x.1).vertices.all fun u =>
                    decide (degreeNat (normalizeGraph x.1) u ≤ minDegNat (normalizeGraph x.1)) ||
                    (activeHighVerts (normalizeGraph x.1)
                      (minDegNat (normalizeGraph x.1))).contains u ||
                    decide (1 ≤ forcedFreq (normalizeGraph x.1) (minDegNat (normalizeGraph x.1)) u))
                || decide (x.2 < ucevsForcedBaseCost (normalizeGraph x.1)
                    (minDegNat (normalizeGraph x.1)))) = true
            · simp only [h6, ↓reduceIte]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (activeHighVerts (normalizeGraph x.1)
                  (minDegNat (normalizeGraph x.1))).isEmpty = true
              · simp only [h7, ↓reduceIte]
              · simp only [h7, Bool.false_eq_true, ↓reduceIte, hminEq]

@[fun_prop]
theorem computableInPolyTime_ucivsKernelRaw :
    ComputableInPolyTime ucivsKernelRaw encGraphParam encGraphParam := by
  have hG : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph := computableInPolyTime_normalizeGraph.comp (fst _ _)
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat := snd _ _
  have hV : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices)
      encGraphParam (encList encNat) := by fun_prop
  have hnU : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices.length)
      encGraphParam encUnary := (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hnB : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices.length)
      encGraphParam encNat := unary_to_binary.comp hnU
  have hK2 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphK2, 0))
      encGraphParam encGraphParam := const (graphK2, 0)
  have hP3 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphP3, 0))
      encGraphParam encGraphParam := const (graphP3, 0)
  have hiso := computableInPolyTime_hasIsolatedBool.comp hG
  have hedg := computableInPolyTime_isEdgelessBool.comp hG
  have hlen : ComputableInPolyTime
      (fun x : Graph × ℕ => decide ((normalizeGraph x.1).vertices.length ≤ 2 * x.2))
      encGraphParam encBool := by polytime
  have hk0 : ComputableInPolyTime (fun x : Graph × ℕ => decide (x.2 = 0))
      encGraphParam encBool := bin_eq_pt.comp (hk.prod (const 0))
  have hucl := computableInPolyTime_isUniformClusterBool.comp hG
  have hdU := computableInPolyTime_minDegNat_unary.comp hG
  have hdB := computableInPolyTime_minDegNat.comp hG
  have hGd := hG.prod hdB
  have hhighLen : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        ((normalizeGraph x.1).vertices.filter
          fun v =>
            decide (minDegNat (normalizeGraph x.1) < degreeNat (normalizeGraph x.1) v)).length)
      encGraphParam encNat := by
    have hfilt : ComputableInPolyTime
        (fun x : Graph × ℕ =>
          (normalizeGraph x.1).vertices.filter
            fun v => decide (minDegNat (normalizeGraph x.1) < degreeNat (normalizeGraph x.1) v))
        encGraphParam (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hV ?_
      have hd' := hdB.comp (fst encGraphParam encNat)
      have hdeg := computableInPolyTime_degreeNat_bin.comp
        ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
      exact bin_lt_pt.comp (hd'.prod hdeg)
    exact unary_to_binary.comp ((ComputableInPolyTime.length (enc := encNat)).comp hfilt)
  have hallL : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (normalizeGraph x.1).vertices.all fun v =>
          decide (degreeNat (normalizeGraph x.1) v ≠ minDegNat (normalizeGraph x.1)) ||
          isClosedNbhdCliqueBool (normalizeGraph x.1) v)
      encGraphParam encBool := by
    refine allWithInput hV ?_
    have hdegv := computableInPolyTime_degreeNat_bin.comp
      ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
    have hd' := hdB.comp (fst encGraphParam encNat)
    have heqv := bin_eq_pt.comp (hdegv.prod hd')
    have hne : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          decide (degreeNat (normalizeGraph q.1.1) q.2 ≠ minDegNat (normalizeGraph q.1.1)))
        (encPair encGraphParam encNat) encBool :=
      (bool_not.comp heqv).of_enc_eq fun q => by
        by_cases h : degreeNat (normalizeGraph q.1.1) q.2 = minDegNat (normalizeGraph q.1.1) <;>
          simp [h]
    have hcl := computableInPolyTime_isClosedNbhdCliqueBool.comp
      ((hG.comp (fst encGraphParam encNat)).prod (snd encGraphParam encNat))
    exact bool_or.comp (hne.prod hcl)
  have hbad := bool_or.comp ((bin_lt_pt.comp (hk.prod hhighLen)).prod (bool_not.comp hallL))
  have hdk := bin_le_pt.comp (hk.prod hdB)
  have hcov := computableInPolyTime_forcedCoversAllEdgesBool.comp hGd
  have hfcB := unary_to_binary.comp (computableInPolyTime_forcedCost_unary.comp hGd)
  have hcase1 := bool_and.comp (hcov.prod (bin_le_pt.comp (hfcB.prod hk)))
  have hltfc := bin_lt_pt.comp (hk.prod hfcB)
  have hVcore := computableInPolyTime_ucivsCoreVerts.comp hGd
  have hemp : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (ucivsCoreVerts (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))).isEmpty)
      encGraphParam encBool := by polytime
  have hk_min_U : ComputableInPolyTime
      (fun x : Graph × ℕ => min (normalizeGraph x.1).vertices.length x.2)
      encGraphParam encUnary := binary_min_unary' hnU hk
  have hd1U : ComputableInPolyTime
      (fun x : Graph × ℕ => minDegNat (normalizeGraph x.1) + 1)
      encGraphParam encUnary := unary_add.comp (hdU.prod (const 1))
  have ht_U : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        min (normalizeGraph x.1).vertices.length x.2 / (minDegNat (normalizeGraph x.1) + 1) + 1)
      encGraphParam encUnary :=
    unary_add.comp ((unary_div' hk_min_U hd1U).prod (const 1))
  have hsubG := computableInPolyTime_inducedSubgraphList.comp (hG.prod hVcore)
  have hcase2 : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        (disjointUnionCliquesGraph
          (inducedSubgraphList (normalizeGraph x.1)
            (ucivsCoreVerts (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))))
          (min (normalizeGraph x.1).vertices.length x.2 / (minDegNat (normalizeGraph x.1) + 1) + 1)
          (minDegNat (normalizeGraph x.1) + 1), x.2))
      encGraphParam encGraphParam :=
    (computableInPolyTime_disjointUnionCliquesGraph.comp (hsubG.prod (ht_U.prod hd1U))).prod hk
  have hraw := hiso.ite (hedg.ite hK2 hP3)
    (hlen.ite (hG.prod hk)
      (hk0.ite (hucl.ite hK2 hP3)
        (hbad.ite hP3
          (hdk.ite (hcase1.ite hK2 hP3)
            (hltfc.ite hP3 (hemp.ite hK2 hcase2))))))
  refine hraw.of_enc_eq fun x => ?_
  apply congrArg encGraphParam
  rw [ucivsKernelRaw_def]
  dsimp only [Function.comp_apply]
  by_cases h1 : hasIsolatedBool (normalizeGraph x.1) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (normalizeGraph x.1).vertices.length ≤ 2 * x.2
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hminEq : min (normalizeGraph x.1).vertices.length x.2 = x.2 :=
        Nat.min_eq_right (by omega)
      by_cases h3 : x.2 = 0
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (decide (x.2 < ((normalizeGraph x.1).vertices.filter
              fun v =>
                decide (minDegNat (normalizeGraph x.1) < degreeNat (normalizeGraph x.1) v)).length)
            || !((normalizeGraph x.1).vertices.all fun v =>
              decide (degreeNat (normalizeGraph x.1) v ≠ minDegNat (normalizeGraph x.1)) ||
              isClosedNbhdCliqueBool (normalizeGraph x.1) v)) = true
        · simp only [h4, ↓reduceIte]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : x.2 ≤ minDegNat (normalizeGraph x.1)
          · simp only [h5, decide_true, ↓reduceIte]
          · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : x.2 < forcedCost (normalizeGraph x.1) (minDegNat (normalizeGraph x.1))
            · simp only [h6, decide_true, ↓reduceIte]
            · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (ucivsCoreVerts (normalizeGraph x.1)
                  (minDegNat (normalizeGraph x.1))).isEmpty = true
              · simp only [h7, ↓reduceIte]
              · simp only [h7, Bool.false_eq_true, ↓reduceIte, hminEq]

/-! ### Section 3: Main Kernelization Theorems for `UCEVS` and `UCIVS` -/

/-- Normalized linear vertex kernelizer for `UCEVS`. -/
@[expose] def ucevsKernel (x : Graph × ℕ) : Graph × ℕ :=
  (normalizeGraph (ucevsKernelRaw x).1, (ucevsKernelRaw x).2)

/-- Normalized quadratic vertex kernelizer for `UCIVS`. -/
@[expose] def ucivsKernel (x : Graph × ℕ) : Graph × ℕ :=
  (normalizeGraph (ucivsKernelRaw x).1, (ucivsKernelRaw x).2)

/-- **Theorem `\ref{UCEVSkernel}`**: Uniform Cluster Exclusive Vertex Splitting (`UCEVS`)
parameterized by solution size `k` admits a polynomial-time linear vertex kernel with at most
`3k` (hence `≤ 4k`) vertices for every `k ≥ 1` and parameter `k' ≤ k`, together with a
polynomial-size `IsKernelization` certificate. -/
theorem ucevs_linear_vertex_kernel :
    IsKernelization encGraphParam Prod.snd UCEVS ucevsKernel
      (fun k => 32 * (3 * k + 4) ^ 3 + k + 2) ∧
    (∀ x, (ucevsKernel x).2 ≤ x.2) ∧
    (∀ x, 1 ≤ x.2 → (ucevsKernel x).1.distinctVertices.length ≤ 3 * x.2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk := isKernelization_of_vertex_kernel (A := UCEVS) (K := ucevsKernelRaw)
      (vbound := fun k => 3 * k + 3)
      UCEVS_iso_invariant computableInPolyTime_ucevsKernelRaw
      ucevsKernelRaw_sound ucevsKernelRaw_param_le
      (fun x => le_trans (ucevsKernelRaw_verts_le x) (by omega))
    have hfn : (fun k => 32 * (3 * k + 3 + 1) ^ 3 + k + 2) =
        (fun k => 32 * (3 * k + 4) ^ 3 + k + 2) := by ext k; ring
    rw [hfn] at hk
    exact hk
  · intro x; exact ucevsKernelRaw_param_le x
  · intro x hx
    change (normalizeGraph (ucevsKernelRaw x).1).distinctVertices.length ≤ 3 * x.2
    rw [normalizeGraph_distinctVertices_length]
    have h := ucevsKernelRaw_verts_le x
    omega

/-- Corollary: `UCEVS` parameterized by solution size admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem ucevs_hasPolyKernel : HasPolyKernel encGraphParam Prod.snd UCEVS := by
  refine ⟨ucevsKernel, fun k => 32 * (3 * k + 4) ^ 3 + k + 2, ?_, ucevs_linear_vertex_kernel.1⟩
  refine ⟨4, Filter.eventually_atTop.mpr ⟨3000, fun k hk => ?_⟩⟩
  have h1 : 3 * k + 4 ≤ 4 * k := by omega
  have h2 : (3 * k + 4) ^ 3 ≤ (4 * k) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (4 * k) ^ 3 = 64 * k ^ 3 := by ring
  have h4 : k + 2 ≤ 8 * k ^ 3 := by nlinarith
  have h5 : k ^ 4 = k * k ^ 3 := by ring
  nlinarith

/-- **Repaired polynomial kernel for `UCIVS`** (replacing the refuted Case 2 peeling rule of
Theorem `\ref{UCIVSkernel}`; see `SourceNotes.lean`): Uniform Cluster Inclusive Vertex Splitting
(`UCIVS`) parameterized by solution size `k` admits a polynomial-time quadratic vertex kernel with
at most `2k² + k` vertices for every `k ≥ 1` and parameter `k' ≤ k`. -/
theorem ucivs_quadratic_vertex_kernel :
    IsKernelization encGraphParam Prod.snd UCIVS ucivsKernel
      (fun k => 32 * (2 * k * k + k + 4) ^ 3 + k + 2) ∧
    (∀ x, (ucivsKernel x).2 ≤ x.2) ∧
    (∀ x, 1 ≤ x.2 → (ucivsKernel x).1.distinctVertices.length ≤ 2 * x.2 * x.2 + x.2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk := isKernelization_of_vertex_kernel (A := UCIVS) (K := ucivsKernelRaw)
      (vbound := fun k => 2 * k * k + k + 3)
      UCIVS_iso_invariant computableInPolyTime_ucivsKernelRaw
      ucivsKernelRaw_sound ucivsKernelRaw_param_le
      (fun x => le_trans (ucivsKernelRaw_verts_le x) (by omega))
    have hfn : (fun k => 32 * (2 * k * k + k + 3 + 1) ^ 3 + k + 2) =
        (fun k => 32 * (2 * k * k + k + 4) ^ 3 + k + 2) := by ext k; ring
    rw [hfn] at hk
    exact hk
  · intro x; exact ucivsKernelRaw_param_le x
  · intro x hx
    change (normalizeGraph (ucivsKernelRaw x).1).distinctVertices.length ≤ 2 * x.2 * x.2 + x.2
    rw [normalizeGraph_distinctVertices_length]
    have h := ucivsKernelRaw_verts_le x
    have hk3 : 3 ≤ 2 * x.2 * x.2 + x.2 := by nlinarith
    omega

/-- Corollary: `UCIVS` parameterized by solution size admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem ucivs_hasPolyKernel : HasPolyKernel encGraphParam Prod.snd UCIVS := by
  refine ⟨ucivsKernel, fun k => 32 * (2 * k * k + k + 4) ^ 3 + k + 2, ?_,
    ucivs_quadratic_vertex_kernel.1⟩
  refine ⟨7, Filter.eventually_atTop.mpr ⟨3000, fun k hk => ?_⟩⟩
  have h1 : 2 * k * k + k + 4 ≤ 3 * k ^ 2 := by nlinarith
  have h2 : (2 * k * k + k + 4) ^ 3 ≤ (3 * k ^ 2) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (3 * k ^ 2) ^ 3 = 27 * k ^ 6 := by ring
  have hk2 : k ^ 2 ≤ k ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : k + 2 ≤ k ^ 6 := by nlinarith
  have h5 : k ^ 7 = k * k ^ 6 := by ring
  nlinarith

end Papers.arxiv_2404_10023
