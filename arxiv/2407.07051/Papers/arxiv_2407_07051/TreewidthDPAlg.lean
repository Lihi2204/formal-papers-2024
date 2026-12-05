module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.TreewidthDPPatterns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.Bitwise

/-!
# Vertex-Cover Algorithm for `#ParIndSub(Φ)` (Theorem 3.8 and Section 5.1 Corollary)

This module completes the proof of Theorem 3.8 (`thm:algorithm-alternating-enumerator-vc`) and
its Section 5.1 corollary for the all-even property:

* `activePatterns_vc_le`: every pattern in `activePatterns Φ k` has vertex count `≤ k`, nodup
  vertex cover `C` of size `≤ maxActiveVertexCoverNum Φ k`, and entries `< m`.
* `evalIndSubVC_eq_indSubCount`: exact identity
  `evalIndSubVC Φ k G = (Φ.slice k).indSubCount G.induced`.
* `isComputable_activePatterns`: for every computable rational graph invariant `Φ`,
  `activePatterns Φ` is multi-tape Turing computable (`IsComputable`).
* `algorithm_alternating_enumerator_vc`: **Theorem 3.8
  (`thm:algorithm-alternating-enumerator-vc`)**: native multi-tape Turing machine complexity
  `O(f k · (n + 1)^{t k} · (|encGraph G| + 1)^d)` time and `O(f k · (|encGraph G| + 1)^d)` space
  plus exact vertex-cover operation count `≤ f k · (n + 1)^{t k + 1}` for computable `f : ℕ → ℕ`.
* `algorithm_allEven`: **Section 5.1 Corollary**: specialization to `Φ_even` with `t k ≤ ⌊k / 2⌋`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

section PatternComputability

private theorem primrec_getD {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) (d : β) :
    Primrec fun a => ((fl a)[fi a]?).getD d :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) (Primrec.const d)
    (show Primrec₂ (fun (_ : α) (x : β) => x) from Primrec.snd)).of_eq
    fun a => by cases (fl a)[fi a]? <;> rfl

private theorem primrec_pairList : Primrec pairList := by
  have hinner : Primrec₂ fun (i : ℕ) (j : ℕ) => if i < j then [(i, j)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair Primrec.fst Primrec.snd) (Primrec.const []))
      (Primrec.const [])
  have hrow : Primrec₂ fun (k : ℕ) (i : ℕ) =>
      (List.range k).flatMap fun j => if i < j then [(i, j)] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
      (hinner.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_flatMap Primrec.list_range hrow

private theorem primrec_edgesOfMask : Primrec₂ edgesOfMask := by
  have hps : Primrec fun p : ℕ × ℕ => pairList p.1 := primrec_pairList.comp Primrec.fst
  have hbody : Primrec₂ fun (p : ℕ × ℕ) (idx : ℕ) =>
      if p.2.testBit idx then [((pairList p.1)[idx]?).getD (0, 0)] else [] :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const true))
      (Primrec.list_cons.comp
        (primrec_getD (primrec_pairList.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd (0, 0))
        (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hps))
    hbody).of_eq fun _ => rfl

private theorem primrec_popCount : Primrec₂ popCount := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      if p.2.testBit q.2 then q.1 + 1 else q.1 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const 0) hstep).of_eq
    fun _ => rfl

private theorem primrec_altEnumFromTable :
    Primrec fun p : List SRat × (ℕ × ℕ) => altEnumFromTable p.1 p.2.1 p.2.2 := by
  have hmLen : Primrec fun p : List SRat × (ℕ × ℕ) => (pairList p.2.1).length :=
    Primrec.list_length.comp (primrec_pairList.comp (Primrec.fst.comp Primrec.snd))
  have heH : Primrec fun p : List SRat × (ℕ × ℕ) => popCount (pairList p.2.1).length p.2.2 :=
    primrec_popCount.comp hmLen (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ fun (p : List SRat × (ℕ × ℕ)) (q : SRat × ℕ) =>
      if q.2 &&& p.2.2 == q.2 then
        let v := (p.1[q.2]?).getD ((false, 0), 1)
        let eS := popCount (pairList p.2.1).length q.2
        let term := if (popCount (pairList p.2.1).length p.2.2 + eS) % 2 == 1 then sRatNeg v else v
        sRatAdd q.1 term
      else q.1 := by
    have hcond : PrimrecPred fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        (pq.2.2 &&& pq.1.2.2 == pq.2.2) = true :=
      Primrec.eq.comp
        (Primrec.beq.comp
          (Primrec.nat_land.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const true)
    have hv : Primrec fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        (pq.1.1[pq.2.2]?).getD ((false, 0), 1) :=
      primrec_getD (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd) ((false, 0), 1)
    have heS : Primrec fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        popCount (pairList pq.1.2.1).length pq.2.2 :=
      primrec_popCount.comp (hmLen.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have hpar : PrimrecPred fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        (((popCount (pairList pq.1.2.1).length pq.1.2.2 +
            popCount (pairList pq.1.2.1).length pq.2.2) % 2 == 1) = true) :=
      Primrec.eq.comp
        (Primrec.beq.comp
          (Primrec.nat_mod.comp
            (Primrec.nat_add.comp (heH.comp Primrec.fst) heS) (Primrec.const 2))
          (Primrec.const 1))
        (Primrec.const true)
    have hterm := Primrec.ite hpar (primrec_sRatNeg.comp hv) hv
    exact Primrec.ite hcond (primrec_sRatAdd.comp (Primrec.fst.comp Primrec.snd) hterm)
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hmLen))
    (Primrec.const ((false, 0), 1)) hstep).of_eq fun _ => rfl

private theorem primrec_decodeDigits :
    Primrec fun p : (ℕ × ℕ) × ℕ => decodeDigits p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (p : (ℕ × ℕ) × ℕ) (i : ℕ) => (p.2 / p.1.1 ^ i) % p.1.1 :=
    Primrec.nat_mod.comp
      (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_pow.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hstep).of_eq
    fun _ => rfl

private theorem primrec_isPermList : Primrec₂ isPermList := by
  have hhit : Primrec₂ fun (p : (ℕ × List ℕ) × ℕ) (q : Bool × ℕ) =>
      q.1 || decide (q.2 = p.2) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).decide)
  have hmem : Primrec₂ fun (p : ℕ × List ℕ) (u : ℕ) =>
      p.2.foldl (fun hit x => hit || decide (x = u)) false :=
    Primrec.list_foldl (Primrec.snd.comp Primrec.fst) (Primrec.const false) hhit
  have hallStep : Primrec₂ fun (p : ℕ × List ℕ) (q : Bool × ℕ) =>
      q.1 && p.2.foldl (fun hit x => hit || decide (x = q.2)) false :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hmem.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have hall : Primrec fun p : ℕ × List ℕ =>
      (List.range p.1).foldl (fun acc u =>
        acc && p.2.foldl (fun hit x => hit || decide (x = u)) false) true :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const true) hallStep
  exact (Primrec.and.comp
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst).decide) hall).of_eq
    fun _ => rfl

private theorem primrec_invCount : Primrec₂ invCount := by
  have hinner : Primrec₂ fun (p : (ℕ × List ℕ) × ℕ) (j : ℕ) =>
      if p.2 < j ∧ (p.1.2[j]?).getD 0 < (p.1.2[p.2]?).getD 0 then [1] else [] :=
    Primrec.ite
      (PrimrecPred.and
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.nat_lt.comp
          (primrec_getD (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd 0)
          (primrec_getD (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst) 0)))
      (Primrec.const [1]) (Primrec.const [])
  have hrow : Primrec₂ fun (p : ℕ × List ℕ) (i : ℕ) =>
      (List.range p.1).flatMap fun j =>
        if i < j ∧ (p.2[j]?).getD 0 < (p.2[i]?).getD 0 then [1] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hinner
  exact (Primrec.list_length.comp
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hrow)).of_eq fun _ => rfl

private theorem primrec_iterPerm :
    Primrec fun p : (List ℕ × ℕ) × ℕ => iterPerm p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (p : (List ℕ × ℕ) × ℕ) (q : ℕ × ℕ) => (p.1.1[q.1]?).getD 0 :=
    primrec_getD (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd) 0
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    hstep).of_eq fun _ => rfl

private theorem primrec_orbitMin :
    Primrec fun p : (ℕ × List ℕ) × ℕ => orbitMin p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (p : (ℕ × List ℕ) × ℕ) (q : ℕ × ℕ) =>
      min q.1 (iterPerm p.1.2 q.2 p.2) :=
    Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd)
      (primrec_iterPerm.comp
        (Primrec.pair
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)))
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    hstep).of_eq fun _ => rfl

private theorem primrec_orbitsIndep :
    Primrec fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => orbitsIndep p.1.1 p.1.2 p.2 := by
  have hne : PrimrecPred fun pq : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (Bool × (ℕ × ℕ)) =>
      orbitMin pq.1.1.1 pq.1.2 pq.2.2.1 ≠ orbitMin pq.1.1.1 pq.1.2 pq.2.2.2 :=
    PrimrecPred.not (Primrec.eq.comp
      (primrec_orbitMin.comp
        (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (primrec_orbitMin.comp
        (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hstep : Primrec₂ fun (p : (ℕ × List (ℕ × ℕ)) × List ℕ) (q : Bool × (ℕ × ℕ)) =>
      q.1 && decide (orbitMin p.1.1 p.2 q.2.1 ≠ orbitMin p.1.1 p.2 q.2.2) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) hne.decide
  exact (Primrec.list_foldl (Primrec.snd.comp Primrec.fst) (Primrec.const true) hstep).of_eq
    fun _ => rfl

private theorem primrec_orbitReps : Primrec₂ orbitReps := by
  have hstep : Primrec₂ fun (p : ℕ × List ℕ) (u : ℕ) =>
      if orbitMin p.1 p.2 u = u then [u] else [] :=
    Primrec.ite
      (Primrec.eq.comp (primrec_orbitMin.comp (Primrec.pair Primrec.fst Primrec.snd)) Primrec.snd)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) hstep).of_eq fun _ => rfl

private theorem primrec_idxInList : Primrec₂ idxInList := by
  have hstep : Primrec₂ fun (p : List ℕ × ℕ) (q : (Bool × ℕ) × ℕ) =>
      if q.1.1 then q.1 else if q.2 = p.2 then (true, q.1.2) else (false, q.1.2 + 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.const true) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.pair (Primrec.const false)
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
  exact (Primrec.snd.comp
    (Primrec.list_foldl Primrec.fst (Primrec.const (false, 0)) hstep)).of_eq fun _ => rfl

private theorem primrec_quotEdges :
    Primrec fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => quotEdges p.1.1 p.1.2 p.2 := by
  have hreps : Primrec fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => orbitReps p.1.1 p.2 :=
    primrec_orbitReps.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hmap : Primrec₂ fun (p : (ℕ × List (ℕ × ℕ)) × List ℕ) (e : ℕ × ℕ) =>
      (idxInList (orbitReps p.1.1 p.2) (orbitMin p.1.1 p.2 e.1),
       idxInList (orbitReps p.1.1 p.2) (orbitMin p.1.1 p.2 e.2)) :=
    Primrec.pair
      (primrec_idxInList.comp (hreps.comp Primrec.fst)
        (primrec_orbitMin.comp
          (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))))
      (primrec_idxInList.comp (hreps.comp Primrec.fst)
        (primrec_orbitMin.comp
          (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.list_map (Primrec.snd.comp Primrec.fst) hmap).of_eq fun _ => rfl

private theorem primrec_isVCList : Primrec₂ isVCList := by
  have hhit1 : Primrec₂ fun (p : (List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) (q : Bool × ℕ) =>
      q.1 || decide (q.2 = p.2.1) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).decide)
  have hhit2 : Primrec₂ fun (p : (List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ)) (q : Bool × ℕ) =>
      q.1 || decide (q.2 = p.2.2) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).decide)
  have hmem1 : Primrec₂ fun (p : List (ℕ × ℕ) × List ℕ) (e : ℕ × ℕ) =>
      p.2.foldl (fun h x => h || decide (x = e.1)) false :=
    Primrec.list_foldl (Primrec.snd.comp Primrec.fst) (Primrec.const false) hhit1
  have hmem2 : Primrec₂ fun (p : List (ℕ × ℕ) × List ℕ) (e : ℕ × ℕ) =>
      p.2.foldl (fun h x => h || decide (x = e.2)) false :=
    Primrec.list_foldl (Primrec.snd.comp Primrec.fst) (Primrec.const false) hhit2
  have hstep : Primrec₂ fun (p : List (ℕ × ℕ) × List ℕ) (q : Bool × (ℕ × ℕ)) =>
      q.1 && (p.2.foldl (fun h x => h || decide (x = q.2.1)) false ||
              p.2.foldl (fun h x => h || decide (x = q.2.2)) false) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.or.comp (hmem1.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (hmem2.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.list_foldl Primrec.fst (Primrec.const true) hstep).of_eq fun _ => rfl

private theorem primrec_minVertexCover : Primrec₂ minVertexCover := by
  have hcand : Primrec fun pq : (ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) =>
      (List.range pq.1.1).flatMap fun i => if pq.2.2.testBit i then [i] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.ite
        (Primrec.eq.comp
          (Primrec.nat_testBit.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
          (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.const []))
  have hstep : Primrec₂ fun (p : ℕ × List (ℕ × ℕ)) (q : List ℕ × ℕ) =>
      let cand := (List.range p.1).flatMap fun i => if q.2.testBit i then [i] else []
      if isVCList p.2 cand && decide (cand.length < q.1.length) then cand else q.1 :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.and.comp
          (primrec_isVCList.comp (Primrec.snd.comp Primrec.fst) hcand)
          ((Primrec.nat_lt.comp (Primrec.list_length.comp hcand)
            (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).decide))
        (Primrec.const true))
      hcand (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst))
    (Primrec.list_range.comp Primrec.fst) hstep).of_eq fun _ => rfl

private theorem primrec_factList : Primrec factList := by
  have hstep : Primrec₂ fun (_ : ℕ) (q : ℕ × ℕ) => q.1 * (q.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl Primrec.list_range (Primrec.const 1) hstep).of_eq fun _ => rfl

private theorem primrec_activePatternsRawFromTable : Primrec₂ activePatternsRawFromTable := by
  have hmLen : Primrec fun p : ℕ × List SRat => (pairList p.1).length :=
    Primrec.list_length.comp (primrec_pairList.comp Primrec.fst)
  have hinner : Primrec₂ fun (p : (ℕ × List SRat) × ℕ) (code : ℕ) =>
      let k := p.1.1
      let a := altEnumFromTable p.1.2 k p.2
      let edgesH := edgesOfMask k p.2
      let L := decodeDigits k k code
      if isPermList k L && orbitsIndep k edgesH L then
        let reps := orbitReps k L
        let m := reps.length
        let qes := quotEdges k edgesH L
        let C := minVertexCover m qes
        let coeff0 := sRatDivNat a (factList k)
        let coeff := if invCount k L % 2 = 1 then sRatNeg coeff0 else coeff0
        [((m, qes), (C, coeff))]
      else [] := by
    have hk := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst : Primrec
      (Prod.fst : ((ℕ × List SRat) × ℕ) × ℕ → (ℕ × List SRat) × ℕ)))
    have htab := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst : Primrec
      (Prod.fst : ((ℕ × List SRat) × ℕ) × ℕ → (ℕ × List SRat) × ℕ)))
    have hmask := Primrec.snd.comp (Primrec.fst : Primrec
      (Prod.fst : ((ℕ × List SRat) × ℕ) × ℕ → (ℕ × List SRat) × ℕ))
    have ha := primrec_altEnumFromTable.comp (Primrec.pair htab (Primrec.pair hk hmask))
    have hedges := primrec_edgesOfMask.comp hk hmask
    have hL := primrec_decodeDigits.comp (Primrec.pair (Primrec.pair hk hk) Primrec.snd)
    have hcond := Primrec.eq.comp
      (Primrec.and.comp (primrec_isPermList.comp hk hL)
        (primrec_orbitsIndep.comp (Primrec.pair (Primrec.pair hk hedges) hL)))
      (Primrec.const true)
    have hreps := primrec_orbitReps.comp hk hL
    have hm := Primrec.list_length.comp hreps
    have hqes := primrec_quotEdges.comp (Primrec.pair (Primrec.pair hk hedges) hL)
    have hC := primrec_minVertexCover.comp hm hqes
    have hcoeff0 := primrec_sRatDivNat.comp ha (primrec_factList.comp hk)
    have hpar := Primrec.eq.comp
      (Primrec.nat_mod.comp (primrec_invCount.comp hk hL) (Primrec.const 2))
      (Primrec.const 1)
    have hcoeff := Primrec.ite hpar (primrec_sRatNeg.comp hcoeff0) hcoeff0
    have hbody := Primrec.ite hcond
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pair hm hqes) (Primrec.pair hC hcoeff))
        (Primrec.const []))
      (Primrec.const [])
    exact hbody.of_eq fun _ => rfl
  have houter : Primrec₂ fun (p : ℕ × List SRat) (maskH : ℕ) =>
      let a := altEnumFromTable p.2 p.1 maskH
      if a.1.2 = 0 then []
      else
        let edgesH := edgesOfMask p.1 maskH
        (List.range (p.1 ^ p.1)).flatMap fun code =>
          let L := decodeDigits p.1 p.1 code
          if isPermList p.1 L && orbitsIndep p.1 edgesH L then
            let reps := orbitReps p.1 L
            let m := reps.length
            let qes := quotEdges p.1 edgesH L
            let C := minVertexCover m qes
            let coeff0 := sRatDivNat a (factList p.1)
            let coeff := if invCount p.1 L % 2 = 1 then sRatNeg coeff0 else coeff0
            [((m, qes), (C, coeff))]
          else [] := by
    have hcond0 := Primrec.eq.comp
      (Primrec.snd.comp (Primrec.fst.comp
        (primrec_altEnumFromTable.comp
          (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)))))
      (Primrec.const 0)
    have hfm := Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.nat_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)))
      hinner
    exact (Primrec.ite hcond0 (Primrec.const []) hfm).of_eq fun _ => rfl
  exact (Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hmLen)) houter).of_eq
    fun _ => rfl

private theorem computable_evalTable {Φ : GraphInvariant ℚ} (hΦ : ComputableGraphInvariantRat Φ) :
    Computable (evalTable Φ) := by
  have hrat := computable_eval_ratParts hΦ
  have hneg : Primrec fun z : ℤ => decide (z < 0) := by
    have hpar : Primrec fun n : ℕ => decide (n % 2 = 1) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)).decide
    exact (hpar.comp Primrec.encode).of_eq fun z => by
      cases z with
      | ofNat n =>
        change decide ((2 * n) % 2 = 1) = _
        have h1 : (2 * n) % 2 = 0 := by omega
        simp [h1]
      | negSucc n =>
        change decide ((2 * n + 1) % 2 = 1) = _
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        simp [h1, h2]
  have habs : Primrec fun z : ℤ => z.natAbs := by
    have hdiv : Primrec fun n : ℕ => (n + 1) / 2 :=
      Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)
    exact (hdiv.comp Primrec.encode).of_eq fun z => by
      cases z with
      | ofNat n => change (2 * n + 1) / 2 = n; omega
      | negSucc n => change (2 * n + 1 + 1) / 2 = n + 1; omega
  have htoSRat : Primrec fun p : ℤ × ℕ => ((decide (p.1 < 0), p.1.natAbs), p.2) :=
    Primrec.pair (Primrec.pair (hneg.comp Primrec.fst) (habs.comp Primrec.fst)) Primrec.snd
  have heval : Computable (evalRatPartsOf Φ) := (htoSRat.to_comp.comp hrat).of_eq fun _ => rfl
  exact Computable.list_map
    (Primrec.list_range.comp
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.list_length.comp primrec_pairList))).to_comp
    (heval.comp (Primrec.pair (Primrec.list_range.comp Primrec.fst) primrec_edgesOfMask).to_comp)

/-- For every computable rational graph invariant `Φ`, the precomputation `activePatterns Φ` is
computable by a total binary multi-tape Turing machine. -/
theorem isComputable_activePatterns {Φ : GraphInvariant ℚ} (hΦ : ComputableGraphInvariantRat Φ) :
    IsComputable (activePatterns Φ) encNat (encList encVCPattern) := by
  have hraw_comp : Computable (fun k => activePatternsRawFromTable k (evalTable Φ k)) :=
    primrec_activePatternsRawFromTable.to_comp.comp Computable.id (computable_evalTable hΦ)
  have henc_raw : Primrec (encList encRawVCPattern) :=
    primrec_encList (primrec_encPair
      (primrec_encPair primrec_encUnary (primrec_encList (primrec_encPair primrec_encUnary
        primrec_encUnary)))
      (primrec_encPair (primrec_encList primrec_encUnary) primrec_encSRat))
  have hraw_tm : IsComputable (fun k => activePatternsRawFromTable k (evalTable Φ k))
      encNat (encList encRawVCPattern) :=
    isComputable_of_computable_enc (henc_raw.to_comp.comp hraw_comp)
  have hmap_pt : ComputableInPolyTime (List.map rawToVCPattern)
      (encList encRawVCPattern) (encList encVCPattern) := by
    have hpat : ComputableInPolyTime rawToVCPattern encRawVCPattern encVCPattern := by
      have hf1 := ComputableInPolyTime.fst
        (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encList encUnary) encSRat)
      have hs1 := ComputableInPolyTime.snd
        (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encList encUnary) encSRat)
      have hC := (ComputableInPolyTime.fst (encList encUnary) encSRat).comp hs1
      have hsr := (ComputableInPolyTime.snd (encList encUnary) encSRat).comp hs1
      have hq := computableInPolyTime_sRatToRat.comp hsr
      exact (hf1.prod (hC.prod hq)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.map hpat
  exact hmap_pt.isComputable.comp hraw_tm

end PatternComputability

section PatternEvaluationCorrectness

private theorem quotient_pattern_props {k maskH : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true})
    (hindep : orbitsIndep k (edgesOfMask k maskH) (decodeDigits k k c.1.1) = true) :
    let H := graphOfMask k maskH
    let σ := permOfCode k c
    let L := decodeDigits k k c.1.1
    let reps := orbitReps k L
    let m := reps.length
    let qes := quotEdges k (edgesOfMask k maskH) L
    let C := minVertexCover m qes
    m ≤ k ∧ C.Nodup ∧ (∀ u ∈ C, u < m) ∧ C.length ≤ H.vertexCoverNum.toNat ∧
      ∀ G : Cslib.Complexity.Graph,
        homCountVC m qes C G = Nat.card (quotientGraph H (orbitSetoid σ) →g G.induced) := by
  classical
  intro H σ L reps m qes C
  have hσ_indep : ∀ u v : Fin k, H.Adj u v → ¬(orbitSetoid σ).r u v :=
    (orbitsIndep_iff c).mp hindep
  have hrep_mem (u : Fin k) : orbitMin k L u.1 ∈ reps := by
    obtain ⟨⟨hlt, _⟩, _⟩ := orbitMin_props c u
    exact (mem_orbitReps_iff L).mpr ⟨hlt, orbitMin_idem c u⟩
  let eQ : Quotient (orbitSetoid σ) ≃ Fin m :=
    { toFun := Quotient.lift (fun u : Fin k =>
          ⟨idxInList reps (orbitMin k L u.1), by
            rw [idxInList_eq_idxOf]
            exact List.idxOf_lt_length_of_mem (hrep_mem u)⟩)
        (fun u v huv => Fin.ext (by
          dsimp only
          rw [idxInList_eq_idxOf, idxInList_eq_idxOf, (orbitMin_eq_iff c u v).mpr huv]))
      invFun := fun i =>
        ⟦⟨reps[i.1], ((mem_orbitReps_iff L).mp (List.getElem_mem i.2)).1⟩⟧
      left_inv := fun q => Quotient.inductionOn q fun u => Quotient.sound (by
        have hidx : idxInList reps (orbitMin k L u.1) < reps.length := by
          rw [idxInList_eq_idxOf]; exact List.idxOf_lt_length_of_mem (hrep_mem u)
        have hget : reps[idxInList reps (orbitMin k L u.1)] = orbitMin k L u.1 := by
          simp only [idxInList_eq_idxOf]
          exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hrep_mem u))
        obtain ⟨⟨hlt, hrel⟩, _⟩ := orbitMin_props c u
        have hfin : (⟨reps[idxInList reps (orbitMin k L u.1)],
            ((mem_orbitReps_iff L).mp (List.getElem_mem hidx)).1⟩ : Fin k) =
            ⟨orbitMin k L u.1, hlt⟩ := Fin.ext hget
        change (orbitSetoid σ).r (⟨reps[idxInList reps (orbitMin k L u.1)],
            ((mem_orbitReps_iff L).mp (List.getElem_mem hidx)).1⟩ : Fin k) u
        rw [hfin]
        exact (orbitSetoid σ).symm hrel)
      right_inv := fun i => Fin.ext (by
        have hmem := (mem_orbitReps_iff L).mp (List.getElem_mem i.2)
        change idxInList reps (orbitMin k L reps[i.1]) = i.1
        rw [hmem.2, idxInList_eq_idxOf]
        exact List.Nodup.idxOf_getElem (orbitReps_nodup k L) i.1 i.2) }
  let F : SimpleGraph (Fin m) := (quotientGraph H (orbitSetoid σ)).map eQ.toEmbedding
  have hFiso : quotientGraph H (orbitSetoid σ) ≃g F := SimpleGraph.Iso.map eQ _
  have hqes_lt : ∀ e ∈ qes, e.1 < m ∧ e.2 < m := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    obtain ⟨idx, hidx, _, hp⟩ := mem_edgesOfMask_iff.mp he₀
    have hmem := mem_pairList_iff.mp (hp ▸ List.getElem_mem hidx)
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [idxInList_eq_idxOf]
      exact List.idxOf_lt_length_of_mem (hrep_mem ⟨e₀.1, by omega⟩)
    · dsimp only
      rw [idxInList_eq_idxOf]
      exact List.idxOf_lt_length_of_mem (hrep_mem ⟨e₀.2, hmem.2⟩)
  have hqes_ne : ∀ e ∈ qes, e.1 ≠ e.2 := by
    intro e he hEq
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    obtain ⟨idx, hidx, hb, hp⟩ := mem_edgesOfMask_iff.mp he₀
    have hmem := mem_pairList_iff.mp (hp ▸ List.getElem_mem hidx)
    let u : Fin k := ⟨e₀.1, by omega⟩
    let v : Fin k := ⟨e₀.2, hmem.2⟩
    have huv : H.Adj u v := (graphOfMask_adj_iff_testBit hidx u v hp).mpr hb
    have hidx_eq : reps.idxOf (orbitMin k L u.1) = reps.idxOf (orbitMin k L v.1) := by
      simpa only [idxInList_eq_idxOf] using hEq
    have hmin_eq : orbitMin k L u.1 = orbitMin k L v.1 := by
      have hu_lt := List.idxOf_lt_length_of_mem (hrep_mem u)
      have hv_lt := List.idxOf_lt_length_of_mem (hrep_mem v)
      have h1 := List.getElem_idxOf hu_lt
      have h2 := List.getElem_idxOf hv_lt
      rw [← h1, ← h2]
      exact congrArg (fun j => reps.getD j 0) hidx_eq |> fun h => by
        simpa [List.getD_eq_getElem?_getD, hu_lt, hv_lt] using h
    exact hσ_indep u v huv ((orbitMin_eq_iff c u v).mp hmin_eq)
  have hqes_iff : ∀ a b : Fin m, memEdgeListU qes a.1 b.1 = true ↔ F.Adj a b := by
    intro a b
    have hFadj : F.Adj a b ↔ (quotientGraph H (orbitSetoid σ)).Adj (eQ.symm a) (eQ.symm b) := by
      change (a ≠ b ∧ ∃ u v, (quotientGraph H (orbitSetoid σ)).Adj u v ∧
        eQ u = a ∧ eQ v = b) ↔ _
      constructor
      · rintro ⟨_, u, v, huv, rfl, rfl⟩
        simpa using huv
      · intro huv
        exact ⟨fun h => huv.ne (congrArg eQ.symm h),
          eQ.symm a, eQ.symm b, huv, eQ.apply_symm_apply a, eQ.apply_symm_apply b⟩
    rw [hFadj, memEdgeListU_eq_true_iff, quotientGraph_adj_iff]
    simp only [qes, mem_quotEdges_iff]
    constructor
    · rintro ⟨hne, (⟨⟨u0, v0⟩, he₀, hxy⟩ | ⟨⟨u0, v0⟩, he₀, hxy⟩)⟩
      · rcases Prod.mk.inj hxy with ⟨hx, hy⟩
        obtain ⟨idx, hidx, hb, hp⟩ := mem_edgesOfMask_iff.mp he₀
        have hmem := mem_pairList_iff.mp (hp ▸ List.getElem_mem hidx)
        let u : Fin k := ⟨u0, by omega⟩
        let v : Fin k := ⟨v0, hmem.2⟩
        have huv : H.Adj u v := (graphOfMask_adj_iff_testBit hidx u v hp).mpr hb
        have hua : eQ ⟦u⟧ = a := Fin.ext hx
        have hvb : eQ ⟦v⟧ = b := Fin.ext hy
        refine ⟨fun h => hne (congrArg Fin.val (eQ.symm.injective h)),
          u, v, ?_, ?_, huv⟩
        · rw [← hua, eQ.symm_apply_apply]
        · rw [← hvb, eQ.symm_apply_apply]
      · rcases Prod.mk.inj hxy with ⟨hx, hy⟩
        obtain ⟨idx, hidx, hb, hp⟩ := mem_edgesOfMask_iff.mp he₀
        have hmem := mem_pairList_iff.mp (hp ▸ List.getElem_mem hidx)
        let u : Fin k := ⟨u0, by omega⟩
        let v : Fin k := ⟨v0, hmem.2⟩
        have huv : H.Adj u v := (graphOfMask_adj_iff_testBit hidx u v hp).mpr hb
        have hub : eQ ⟦u⟧ = b := Fin.ext hx
        have hva : eQ ⟦v⟧ = a := Fin.ext hy
        refine ⟨fun h => hne (congrArg Fin.val (eQ.symm.injective h)),
          v, u, ?_, ?_, huv.symm⟩
        · rw [← hva, eQ.symm_apply_apply]
        · rw [← hub, eQ.symm_apply_apply]
    · rintro ⟨hne, u, v, hu, hv, huv⟩
      have hne_ab : a.1 ≠ b.1 := fun h => hne (congrArg eQ.symm (Fin.ext h))
      have ha_eq : idxInList reps (orbitMin k L u.1) = a.1 := by
        have := congrArg eQ hu
        rw [eQ.apply_symm_apply] at this
        exact congrArg Fin.val this
      have hb_eq : idxInList reps (orbitMin k L v.1) = b.1 := by
        have := congrArg eQ hv
        rw [eQ.apply_symm_apply] at this
        exact congrArg Fin.val this
      refine ⟨hne_ab, ?_⟩
      have hne_uv : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.ne
      rcases lt_or_gt_of_ne hne_uv with hlt | hgt
      · have hmem : (u.1, v.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hlt, v.2⟩
        obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
        have hb := (graphOfMask_adj_iff_testBit hidx u v hp).mp huv
        have he₀ : (u.1, v.1) ∈ edgesOfMask k maskH := mem_edgesOfMask_iff.mpr ⟨idx, hidx, hb, hp⟩
        exact Or.inl ⟨(u.1, v.1), he₀, Prod.ext ha_eq hb_eq⟩
      · have hmem : (v.1, u.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hgt, u.2⟩
        obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
        have hb := (graphOfMask_adj_iff_testBit hidx v u hp).mp huv.symm
        have he₀ : (v.1, u.1) ∈ edgesOfMask k maskH := mem_edgesOfMask_iff.mpr ⟨idx, hidx, hb, hp⟩
        exact Or.inr ⟨(v.1, u.1), he₀, Prod.ext hb_eq ha_eq⟩
  obtain ⟨hCnd, hClt, hCvc, hCmin⟩ := minVertexCover_props F qes hqes_lt hqes_ne hqes_iff
  have hquot : IsQuotient F H :=
    ⟨orbitSetoid σ, fun {u v} hrel hadj => hσ_indep u v hadj hrel, ⟨hFiso.symm⟩⟩
  have hvc_le : F.vertexCoverNum.toNat ≤ H.vertexCoverNum.toNat :=
    ENat.toNat_le_toNat (treewidth_le_vertexCoverNum_of_isQuotient hquot).2
      SimpleGraph.vertexCoverNum_ne_top_of_finite
  refine ⟨orbitReps_length_le k L, hCnd, hClt, hCmin.trans hvc_le, fun G => ?_⟩
  rw [homCountVC_congr_edges (es₂ := encEdgesOfFin F) hClt (fun u hu v hv => by
    apply Bool.eq_iff_iff.mpr
    rw [hqes_iff ⟨u, hu⟩ ⟨v, hv⟩, memEdgeListU_encEdgesOfFin_iff F ⟨u, hu⟩ ⟨v, hv⟩]) G]
  rw [homCountVC_eq_card_hom F C hCnd hClt hCvc G]
  exact Nat.card_congr
    { toFun := fun φ => φ.comp hFiso.toHom
      invFun := fun ψ => ψ.comp hFiso.symm.toHom
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp }

/-- Every active pattern in `activePatterns Φ k` has vertex count `≤ k`, vertex cover size
`≤ k`, and vertex cover size at most `maxActiveVertexCoverNum Φ k`. -/
theorem activePatterns_vc_le (Φ : GraphInvariant ℚ) (k : ℕ) :
    ∀ pat ∈ activePatterns Φ k,
      pat.1.1 ≤ k ∧ pat.2.1.length ≤ maxActiveVertexCoverNum Φ k ∧ pat.2.1.length ≤ k := by
  intro pat hpat
  rcases List.mem_map.mp hpat with ⟨raw, hraw, rfl⟩
  rw [activePatternsRawFromTable_eq] at hraw
  simp only [List.mem_flatMap, List.mem_range] at hraw
  rcases hraw with ⟨maskH, _, hinner⟩
  split_ifs at hinner with ha0
  · simp at hinner
  · simp only [List.mem_flatMap, List.mem_range] at hinner
    rcases hinner with ⟨code, hcode, hcode_mem⟩
    by_cases hpc : (isPermList k (decodeDigits k k code) &&
        orbitsIndep k (edgesOfMask k maskH) (decodeDigits k k code)) = true
    · simp only [hpc, ↓reduceIte, List.mem_singleton] at hcode_mem
      subst hcode_mem
      simp only [Bool.and_eq_true] at hpc
      obtain ⟨ha_val, ha_den⟩ := altEnumFromTable_correct Φ k maskH
      have hHne : Φ.altEnum (graphOfMask k maskH) ≠ 0 := by
        rw [← ha_val]
        intro hzero
        exact ha0 ((sRatToRat_eq_zero_iff ha_den).mp hzero)
      let c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true} :=
        ⟨⟨code, hcode⟩, hpc.1⟩
      obtain ⟨hm_le, hCnd, hClt, hvc_le, _⟩ := quotient_pattern_props (maskH := maskH) c hpc.2
      have hClen_le : (minVertexCover (orbitReps k (decodeDigits k k code)).length
          (quotEdges k (edgesOfMask k maskH) (decodeDigits k k code))).length ≤ k := by
        have hsub : (minVertexCover (orbitReps k (decodeDigits k k code)).length
            (quotEdges k (edgesOfMask k maskH) (decodeDigits k k code))).toFinset ⊆
            Finset.range k := fun u hu =>
          Finset.mem_range.mpr ((hClt u (List.mem_toFinset.mp hu)).trans_le hm_le)
        rw [← List.toFinset_card_of_nodup hCnd]
        exact (Finset.card_le_card hsub).trans (by simp)
      exact ⟨hm_le, hvc_le.trans (vertexCoverNum_le_maxActiveVertexCoverNum hHne), hClen_le⟩
    · simp [hpc] at hcode_mem

/-- Exact algebraic correctness of `evalIndSubVC`:
`evalIndSubVC Φ k G = (Φ.slice k).indSubCount G.induced`. -/
theorem evalIndSubVC_eq_indSubCount (Φ : GraphInvariant ℚ) (k : ℕ)
    (G : Cslib.Complexity.Graph) :
    evalIndSubVC Φ k G = (Φ.slice k).indSubCount G.induced := by
  classical
  have hfold_sum {α : Type} (l : List α) (f : α → ℚ) :
      l.foldl (fun acc x => acc + f x) 0 = (l.map f).sum := by
    suffices h : ∀ (init : ℚ), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum by
      simpa using h 0
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  have hsum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
      ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hsum_range (N : ℕ) (f : ℕ → ℚ) :
      ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  have hfold_eval : evalIndSubVC Φ k G =
      ((activePatterns Φ k).map fun pat =>
        pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 G : ℚ)).sum :=
    hfold_sum (activePatterns Φ k) fun pat => pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 G : ℚ)
  rw [hfold_eval, activePatterns_eq, List.map_map, activePatternsRawFromTable_eq]
  rw [hsum_flatMap, hsum_range, ← Fin.sum_univ_eq_sum_range]
  have hfact_pos : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hfact_pos
  rw [factorial_mul_indSubCount_eq_sum_altEnum_injHom Φ G.induced, Finset.mul_sum]
  refine Fintype.sum_equiv (graphOfMaskEquiv k) _ _ fun maskH => ?_
  obtain ⟨ha_val, ha_den⟩ := altEnumFromTable_correct Φ k maskH.1
  change (k.factorial : ℚ) * ((if (altEnumFromTable (evalTable Φ k) k maskH.1).1.2 = 0 then []
    else _).map _).sum = _
  by_cases ha0 : (altEnumFromTable (evalTable Φ k) k maskH.1).1.2 = 0
  · have hzero : Φ.altEnum (graphOfMask k maskH.1) = 0 := by
      rw [← ha_val]
      exact (sRatToRat_eq_zero_iff ha_den).mpr ha0
    simp [ha0, hzero, graphOfMaskEquiv_apply]
  · simp only [ha0, ↓reduceIte, hsum_flatMap, hsum_range, ← Fin.sum_univ_eq_sum_range]
    have hH : graphOfMaskEquiv k maskH = graphOfMask k maskH.1 := graphOfMaskEquiv_apply k maskH
    have hcard_q :
        (Nat.card {φ : graphOfMask k maskH.1 →g G.induced // Function.Injective φ} : ℚ) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
              IsIndepPartition (graphOfMask k maskH.1) (orbitSetoid σ)),
            ((Equiv.Perm.sign σ : ℤ) : ℚ) *
              (Nat.card (quotientGraph (graphOfMask k maskH.1) (orbitSetoid σ) →g
                G.induced) : ℚ) := by
      have hZ := card_injHom_eq_sum_perm_hom (graphOfMask k maskH.1) G.induced
        (Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
          IsIndepPartition (graphOfMask k maskH.1) (orbitSetoid σ)) (fun _ => by simp)
      exact_mod_cast hZ
    rw [hH, hcard_q, Finset.mul_sum, Finset.mul_sum]
    have hfilt :
        ∑ code : Fin (k ^ k), (k.factorial : ℚ) *
          (((if isPermList k (decodeDigits k k code.1) &&
                orbitsIndep k (edgesOfMask k maskH.1) (decodeDigits k k code.1) then
              let reps := orbitReps k (decodeDigits k k code.1)
              let m := reps.length
              let qes := quotEdges k (edgesOfMask k maskH.1) (decodeDigits k k code.1)
              let C := minVertexCover m qes
              let coeff0 := sRatDivNat (altEnumFromTable (evalTable Φ k) k maskH.1) (factList k)
              let coeff := if invCount k (decodeDigits k k code.1) % 2 = 1 then sRatNeg coeff0
                else coeff0
              [((m, qes), (C, coeff))]
            else []).map fun x : RawVCPattern =>
              (rawToVCPattern x).2.2 *
                (homCountVC (rawToVCPattern x).1.1 (rawToVCPattern x).1.2
                  (rawToVCPattern x).2.1 G : ℚ)).sum) =
        ∑ c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true},
          if orbitsIndep k (edgesOfMask k maskH.1) (decodeDigits k k c.1.1) = true then
            Φ.altEnum (graphOfMask k maskH.1) *
              (((Equiv.Perm.sign (permOfCode k c) : ℤ) : ℚ) *
                (Nat.card (quotientGraph (graphOfMask k maskH.1)
                  (orbitSetoid (permOfCode k c)) →g G.induced) : ℚ))
          else 0 := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun code : Fin (k ^ k) => isPermList k (decodeDigits k k code.1) = true) Finset.univ)]
      · refine Finset.sum_bij (fun code hcode => ⟨code, (Finset.mem_filter.mp hcode).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
          (fun code hcode => ?_)
        have hperm : isPermList k (decodeDigits k k code.1) = true := (Finset.mem_filter.mp hcode).2
        simp only [hperm, Bool.true_and]
        by_cases hindep : orbitsIndep k (edgesOfMask k maskH.1) (decodeDigits k k code.1) = true
        · simp only [hindep, ↓reduceIte, List.map_singleton, List.sum_singleton, rawToVCPattern_eq]
          let c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true} :=
            ⟨code, hperm⟩
          obtain ⟨_, _, _, _, hhom⟩ := quotient_pattern_props (maskH := maskH.1) c hindep
          rw [hhom G]
          have hsign := invCount_sign_eq c
          have hcoeff_eq :
              sRatToRat (if invCount k (decodeDigits k k code.1) % 2 = 1 then
                sRatNeg (sRatDivNat (altEnumFromTable (evalTable Φ k) k maskH.1) (factList k))
              else sRatDivNat (altEnumFromTable (evalTable Φ k) k maskH.1) (factList k)) =
                (Φ.altEnum (graphOfMask k maskH.1) / (k.factorial : ℚ)) *
                  ((Equiv.Perm.sign (permOfCode k c) : ℤ) : ℚ) := by
            rw [← hsign]
            split_ifs
            · rw [sRatToRat_neg, sRatToRat_divNat, ha_val, factList_eq_factorial]; ring
            · rw [sRatToRat_divNat, ha_val, factList_eq_factorial]; ring
          rw [hcoeff_eq]
          dsimp only [c]
          field_simp [hfact_pos]
        · simp [hindep]
      · intro code _ hnot
        have hf : isPermList k (decodeDigits k k code.1) = false := by simpa using hnot
        simp [hf]
    refine hfilt.trans ?_
    rw [Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.ofBijective (permOfCode k) (permOfCode_bijective k))
      _ _ fun c => ?_
    simp only [Equiv.ofBijective_apply]
    by_cases hindep : orbitsIndep k (edgesOfMask k maskH.1) (decodeDigits k k c.1.1) = true
    · have h1 : IsIndepPartition (graphOfMask k maskH.1) (orbitSetoid (permOfCode k c)) :=
        fun u v hrel hadj => (orbitsIndep_iff (maskH := maskH.1) c).mp hindep u v hadj hrel
      simp only [hindep, h1, ↓reduceIte]
    · have h1 : ¬IsIndepPartition (graphOfMask k maskH.1) (orbitSetoid (permOfCode k c)) :=
        fun h => hindep ((orbitsIndep_iff (maskH := maskH.1) c).mpr
          fun _ _ hadj hrel => h hrel hadj)
      have hf : orbitsIndep k (edgesOfMask k maskH.1) (decodeDigits k k c.1.1) = false :=
        Bool.eq_false_iff.mpr hindep
      simp only [hf, h1, Bool.false_eq_true, ↓reduceIte]

end PatternEvaluationCorrectness

section Theorem38AndAllEven

private theorem length_encNat_le_add_one (n : ℕ) : (encNat n).length ≤ n + 1 := by
  have hsize : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simpa [encNat_apply, Nat.size_eq_bits_len] using hsize.trans (Nat.le_succ n)

private theorem length_encRat_natCast_le (n : ℕ) : (encRat (n : ℚ)).length ≤
    2 * (encNat n).length + 4 := by
  rw [length_encRat]
  have h1 : ((n : ℚ).num).natAbs = n := by simp
  have h2 : (n : ℚ).den = 1 := by simp
  rw [h1, h2]
  simp only [Nat.size_one, encNat_apply, Nat.size_eq_bits_len]
  omega

private theorem length_encNat_pow_le (a b : ℕ) :
    (encNat (a ^ b)).length ≤ b * ((encNat a).length + 1) + 1 := by
  induction b with
  | zero => simp [encNat_apply]
  | succ b ih =>
    rw [pow_succ]
    have hm := length_encNat_mul_le (a ^ b) a
    have : (b + 1) * ((encNat a).length + 1) + 1 =
        b * ((encNat a).length + 1) + 1 + ((encNat a).length + 1) := by ring
    omega

private abbrev VCStepIn : Type := (Cslib.Complexity.Graph × ℚ) × VCPattern

private abbrev encVCStepIn : VCStepIn ↪ List Bool :=
  encPair (encPair encGraph encRat) encVCPattern

private def vcStepFn (G : Cslib.Complexity.Graph) (acc : ℚ) (pat : VCPattern) : ℚ :=
  acc + pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 G : ℚ)

private theorem vcStep_parts (q : VCStepIn) :
    (encGraph q.1.1).length ≤ (encVCStepIn q).length ∧
    (encRat q.1.2).length ≤ (encVCStepIn q).length ∧
    (encPair encUnary (encList (encPair encUnary encUnary)) q.2.1).length ≤
      (encVCStepIn q).length ∧
    (encList encUnary q.2.2.1).length ≤ (encVCStepIn q).length ∧
    (encRat q.2.2.2).length ≤ (encVCStepIn q).length ∧
    q.2.1.1 ≤ (encVCStepIn q).length := by
  rcases q with ⟨⟨G, acc⟩, ⟨⟨m, es⟩, ⟨C, coeff⟩⟩⟩
  have hL : (encVCStepIn ((G, acc), ((m, es), (C, coeff)))).length =
    2 * (2 * (encGraph G).length + 1 + (encRat acc).length) + 1 +
      (2 * (2 * (encUnary m).length + 1 + (encList (encPair encUnary encUnary) es).length) + 1 +
        (2 * (encList encUnary C).length + 1 + (encRat coeff).length)) := by
    simp only [encVCStepIn, length_encPair]
  have hP : (encPair encUnary (encList (encPair encUnary encUnary)) (m, es)).length =
      2 * (encUnary m).length + 1 + (encList (encPair encUnary encUnary) es).length :=
    length_encPair (m, es)
  have hU : (encUnary m).length = m := by simp [encUnary_apply]
  dsimp only
  omega

private theorem vcStep_homLen (q : VCStepIn) :
    (encHomVCIn ((q.2.1, q.2.2.1), q.1.1)).length ≤ 12 * ((encVCStepIn q).length + 1) := by
  obtain ⟨hG, _, hmF, hC, _, _⟩ := vcStep_parts q
  rw [encHomVCIn_apply, length_encPair, length_encPair]
  dsimp only
  omega

private theorem vcStep_homOutLen (q : VCStepIn) :
    (encNat (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1)).length ≤
      8 * ((encVCStepIn q).length + 1) ^ 2 := by
  obtain ⟨hG, _, _, hC, _, hm_le⟩ := vcStep_parts q
  have hc_le : q.2.2.1.length ≤ (encVCStepIn q).length :=
    (length_le_length_encList encUnary q.2.2.1).trans hC
  have hn_le : q.1.1.distinctVertices.length ≤ (encVCStepIn q).length :=
    (Cslib.Complexity.Graph.length_distinctVertices_le q.1.1).trans hG
  have hna : (encNat (q.1.1.distinctVertices.length + 1)).length ≤ (encVCStepIn q).length + 2 := by
    have h1 := length_encNat_le_add_one (q.1.1.distinctVertices.length + 1)
    omega
  have h1 := (length_encNat_mono (homCountVC_le q.2.1.1 q.2.1.2 q.2.2.1 q.1.1)).trans
    (length_encNat_pow_le _ _)
  have h2 : (q.2.2.1.length + q.2.1.1) * ((encNat (q.1.1.distinctVertices.length + 1)).length + 1) ≤
      2 * (encVCStepIn q).length * ((encVCStepIn q).length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [h1, h2]

private theorem mono_add2_le {a b c K : ℕ} (ha : a ≤ c) (hb : b ≤ K * c) :
    a + b ≤ (K + 2) * (c + 1) := by
  have : (K + 2) * (c + 1) = K * c + K + 2 * c + 2 := by ring
  omega

private theorem mono_add3_le {a b d c K : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hd : d ≤ K * c) :
    a + b + d ≤ (K + 3) * (c + 1) := by
  have : (K + 3) * (c + 1) = K * c + K + 3 * c + 3 := by ring
  omega

private theorem vcStep_toHomIn_o :
    ComputableInO (fun q : VCStepIn => ((q.2.1, q.2.2.1), q.1.1))
      encVCStepIn encHomVCIn
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) := by
  have hG_o : ComputableInO (fun q : VCStepIn => q.1.1) encVCStepIn encGraph
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    (ComputableInO.fst encGraph encRat).comp_linear
      (ComputableInO.fst (encPair encGraph encRat) encVCPattern)
  have hpat_o : ComputableInO (fun q : VCStepIn => q.2) encVCStepIn encVCPattern
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    ComputableInO.snd (encPair encGraph encRat) encVCPattern
  have hmF_o : ComputableInO (fun q : VCStepIn => q.2.1) encVCStepIn
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    (ComputableInO.fst _ _).comp_linear hpat_o
  have hC_o : ComputableInO (fun q : VCStepIn => q.2.2.1) encVCStepIn (encList encUnary)
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    (ComputableInO.fst (encList encUnary) encRat).comp_linear
      ((ComputableInO.snd _ _).comp_linear hpat_o)
  have hraw : ComputableInO (fun q : VCStepIn => ((q.2.1, q.2.2.1), q.1.1))
      encVCStepIn
      (encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encList encUnary)) encGraph)
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    ((hmF_o.prod hC_o).prod hG_o).mono 4 (fun q => by omega) (fun q => by omega)
  exact hraw.of_enc_eq fun q => encHomVCIn_apply ((q.2.1, q.2.2.1), q.1.1)

private theorem vcStep_cast_o {dStep dVC dC : ℕ} (hd1 : 1 ≤ dStep) (hdVC : dVC ≤ dStep)
    (hdC : 2 * dC ≤ dStep)
    (hvcO : ComputableInO (fun p : HomVCIn => homCountVC p.1.1.1 p.1.1.2 p.1.2 p.2)
      encHomVCIn encNat
      (fun p => (p.2.distinctVertices.length + 1) ^ p.1.2.length * ((encHomVCIn p).length +
        1) ^ dVC)
      (fun p => ((encHomVCIn p).length + 1) ^ dVC))
    (hcast : ComputableInO (fun n : ℕ => (n : ℚ)) encNat encRat
      (fun n => ((encNat n).length + 1) ^ dC) (fun n => ((encNat n).length + 1) ^ dC)) :
    ComputableInO (fun q : VCStepIn => (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))
      encVCStepIn encRat
      (fun q => (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
        ((encVCStepIn q).length + 1) ^ dStep)
      (fun q => ((encVCStepIn q).length + 1) ^ dStep) := by
  have hL_pow (q : VCStepIn) : (encVCStepIn q).length ≤ ((encVCStepIn q).length + 1) ^ dStep :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega : dStep ≠ 0) _)
  have hhom_o : ComputableInO (fun q : VCStepIn => homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1)
      encVCStepIn encNat
      (fun q => (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
        ((encVCStepIn q).length + 1) ^ dStep)
      (fun q => ((encVCStepIn q).length + 1) ^ dStep) := by
    have hh_t (q : VCStepIn) : ((encHomVCIn ((q.2.1, q.2.2.1), q.1.1)).length + 1) ^ dVC ≤
        13 ^ dVC * ((encVCStepIn q).length + 1) ^ dStep := by
      have hlen := vcStep_homLen q
      calc _ ≤ (13 * ((encVCStepIn q).length + 1)) ^ dVC := Nat.pow_le_pow_left (by omega) dVC
        _ = 13 ^ dVC * ((encVCStepIn q).length + 1) ^ dVC := Nat.mul_pow _ _ _
        _ ≤ 13 ^ dVC * ((encVCStepIn q).length + 1) ^ dStep :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdVC)
    refine ((hvcO.comp vcStep_toHomIn_o).mono (13 ^ dVC + 2) (fun q => ?_) (fun q => ?_)).of_enc_eq
      fun _ => rfl
    · have hposC : 1 ≤ (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hmul := Nat.mul_le_mul_left
        ((q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length) (hh_t q)
      rw [Nat.mul_left_comm] at hmul
      exact mono_add2_le ((hL_pow q).trans (Nat.le_mul_of_pos_left _ hposC)) hmul
    · exact mono_add2_le (hL_pow q) (hh_t q)
  have hc_t (q : VCStepIn) : ((encNat (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1)).length + 1) ^
      dC ≤ 9 ^ dC * ((encVCStepIn q).length + 1) ^ dStep := by
    have hlen := vcStep_homOutLen q
    have hsq : 1 ≤ ((encVCStepIn q).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc _ ≤ (9 * ((encVCStepIn q).length + 1) ^ 2) ^ dC := Nat.pow_le_pow_left (by omega) dC
      _ = 9 ^ dC * ((encVCStepIn q).length + 1) ^ (2 * dC) := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ 9 ^ dC * ((encVCStepIn q).length + 1) ^ dStep :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdC)
  refine ((hcast.comp hhom_o).mono (9 ^ dC + 2) (fun q => ?_) (fun q => ?_)).of_enc_eq fun _ => rfl
  · have hposC : 1 ≤ (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact mono_add2_le le_rfl
      ((hc_t q).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hposC)))
  · exact mono_add2_le le_rfl (hc_t q)

private theorem vcStep_mulAdd_o {dStep dM dA : ℕ} (hd1 : 1 ≤ dStep) (hdM : 2 * dM ≤ dStep)
    (hdA : 2 * dA ≤ dStep)
    (hcast_o : ComputableInO (fun q : VCStepIn => (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))
      encVCStepIn encRat
      (fun q => (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
        ((encVCStepIn q).length + 1) ^ dStep)
      (fun q => ((encVCStepIn q).length + 1) ^ dStep))
    (hmul : ComputableInO (fun p : ℚ × ℚ => p.1 * p.2) (encPair encRat encRat) encRat
      (fun p => ((encPair encRat encRat p).length + 1) ^ dM)
      (fun p => ((encPair encRat encRat p).length + 1) ^ dM))
    (hadd : ComputableInO (fun p : ℚ × ℚ => p.1 + p.2) (encPair encRat encRat) encRat
      (fun p => ((encPair encRat encRat p).length + 1) ^ dA)
      (fun p => ((encPair encRat encRat p).length + 1) ^ dA)) :
    ComputableInO (fun q : VCStepIn => vcStepFn q.1.1 q.1.2 q.2)
      encVCStepIn encRat
      (fun q => (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
        ((encVCStepIn q).length + 1) ^ dStep)
      (fun q => ((encVCStepIn q).length + 1) ^ dStep) := by
  have hacc_o : ComputableInO (fun q : VCStepIn => q.1.2) encVCStepIn encRat
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    (ComputableInO.snd encGraph encRat).comp_linear
      (ComputableInO.fst (encPair encGraph encRat) encVCPattern)
  have hcoeff_o : ComputableInO (fun q : VCStepIn => q.2.2.2) encVCStepIn encRat
      (fun q => (encVCStepIn q).length) (fun q => (encVCStepIn q).length) :=
    (ComputableInO.snd (encList encUnary) encRat).comp_linear
      ((ComputableInO.snd _ _).comp_linear
        (ComputableInO.snd (encPair encGraph encRat) encVCPattern))
  have hL_pow (q : VCStepIn) : (encVCStepIn q).length ≤ ((encVCStepIn q).length + 1) ^ dStep :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega : dStep ≠ 0) _)
  have hmul_o : ComputableInO
      (fun q : VCStepIn => q.2.2.2 * (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))
      encVCStepIn encRat
      (fun q => (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
        ((encVCStepIn q).length + 1) ^ dStep)
      (fun q => ((encVCStepIn q).length + 1) ^ dStep) := by
    have hm_t (q : VCStepIn) : ((encPair encRat encRat
        (q.2.2.2, (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))).length + 1) ^ dM ≤
        25 ^ dM * ((encVCStepIn q).length + 1) ^ dStep := by
      have h1 := length_encRat_natCast_le (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1)
      have h2 := vcStep_homOutLen q; have h3 := (vcStep_parts q).2.2.2.2.1
      have hsq : (encVCStepIn q).length + 1 ≤ ((encVCStepIn q).length + 1) ^ 2 :=
        Nat.le_self_pow two_ne_zero _
      have hin : (encPair encRat encRat
          (q.2.2.2, (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))).length + 1 ≤
          25 * ((encVCStepIn q).length + 1) ^ 2 := by rw [length_encPair]; dsimp only; omega
      calc _ ≤ (25 * ((encVCStepIn q).length + 1) ^ 2) ^ dM := Nat.pow_le_pow_left hin dM
        _ = 25 ^ dM * ((encVCStepIn q).length + 1) ^ (2 * dM) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ 25 ^ dM * ((encVCStepIn q).length + 1) ^ dStep :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdM)
    refine ((hmul.comp (hcoeff_o.prod hcast_o)).mono (25 ^ dM + 3) (fun q => ?_)
      (fun q => ?_)).of_enc_eq fun _ => rfl
    · have hsc : ((encVCStepIn q).length + 1) ^ dStep ≤
          (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
            ((encVCStepIn q).length + 1) ^ dStep :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
      exact mono_add3_le ((hL_pow q).trans hsc) le_rfl ((hm_t q).trans (Nat.mul_le_mul_left _ hsc))
    · exact mono_add3_le (hL_pow q) le_rfl (hm_t q)
  have ha_t (q : VCStepIn) : ((encPair encRat encRat
      (q.1.2, q.2.2.2 * (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))).length + 1) ^ dA ≤
      26 ^ dA * ((encVCStepIn q).length + 1) ^ dStep := by
    have h1 := length_encRat_natCast_le (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1)
    have h2 := vcStep_homOutLen q; have h3 := (vcStep_parts q).2.2.2.2.1
    have hacc := (vcStep_parts q).2.1
    have hmul_out := length_encRat_mul_le q.2.2.2 (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ)
    have hsq : (encVCStepIn q).length + 1 ≤ ((encVCStepIn q).length + 1) ^ 2 :=
      Nat.le_self_pow two_ne_zero _
    have hin : (encPair encRat encRat
        (q.1.2, q.2.2.2 * (homCountVC q.2.1.1 q.2.1.2 q.2.2.1 q.1.1 : ℚ))).length + 1 ≤
        26 * ((encVCStepIn q).length + 1) ^ 2 := by rw [length_encPair]; dsimp only; omega
    calc _ ≤ (26 * ((encVCStepIn q).length + 1) ^ 2) ^ dA := Nat.pow_le_pow_left hin dA
      _ = 26 ^ dA * ((encVCStepIn q).length + 1) ^ (2 * dA) := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ 26 ^ dA * ((encVCStepIn q).length + 1) ^ dStep :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdA)
  refine ((hadd.comp (hacc_o.prod hmul_o)).mono (26 ^ dA + 3) (fun q => ?_)
    (fun q => ?_)).of_enc_eq fun _ => rfl
  · have hsc : ((encVCStepIn q).length + 1) ^ dStep ≤
        (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
          ((encVCStepIn q).length + 1) ^ dStep :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    exact mono_add3_le ((hL_pow q).trans hsc) le_rfl ((ha_t q).trans (Nat.mul_le_mul_left _ hsc))
  · exact mono_add3_le (hL_pow q) le_rfl (ha_t q)

private theorem exists_computableInO_vcStep :
    ∃ dStep : ℕ, 1 ≤ dStep ∧
      ComputableInO (fun q : VCStepIn => vcStepFn q.1.1 q.1.2 q.2)
        (encPair (encPair encGraph encRat) encVCPattern) encRat
        (fun q => (q.1.1.distinctVertices.length + 1) ^ q.2.2.1.length *
          ((encPair (encPair encGraph encRat) encVCPattern q).length + 1) ^ dStep)
        (fun q => ((encPair (encPair encGraph encRat) encVCPattern q).length + 1) ^ dStep) := by
  obtain ⟨dVC, hvcO⟩ := exists_computableInO_homCountVC
  obtain ⟨dC, _, hcast⟩ := ComputableInPolyTime.rat_natCast.exists_degree
  obtain ⟨dM, _, hmul⟩ := ComputableInPolyTime.rat_mul.exists_degree
  obtain ⟨dA, _, hadd⟩ := ComputableInPolyTime.rat_add.exists_degree
  have hd_ex : ∃ dStep : ℕ, 1 ≤ dStep ∧ dVC ≤ dStep ∧ 2 * dC ≤ dStep ∧
      2 * dM ≤ dStep ∧ 2 * dA ≤ dStep :=
    ⟨max 1 (max dVC (max (2 * dC) (max (2 * dM) (2 * dA)))), by omega, by omega, by omega,
      by omega, by omega⟩
  obtain ⟨dStep, hd1, hdVC, hdC, hdM, hdA⟩ := hd_ex
  have hcast_o := vcStep_cast_o hd1 hdVC hdC hvcO hcast.inO
  exact ⟨dStep, hd1, vcStep_mulAdd_o hd1 hdM hdA hcast_o hmul.inO hadd.inO⟩

private def vcOuterEcap (c_pre : ℕ) (T : ℕ → ℕ) (k : ℕ) : ℕ :=
  c_pre * (T k + 1)

private def vcOuterBpref (c_pre : ℕ) (T : ℕ → ℕ) (k : ℕ) : ℕ :=
  let e := vcOuterEcap c_pre T k
  3 ^ e * (4 + e * (18 * (e + 1)))

private def vcOuterStPref (c_pre : ℕ) (T : ℕ → ℕ) (k : ℕ) : ℕ :=
  2 * vcOuterBpref c_pre T k + vcOuterEcap c_pre T k + 10

private def vcOuterF (c_pre dStep : ℕ) (T : ℕ → ℕ) (k : ℕ) : ℕ :=
  let e := vcOuterEcap c_pre T k
  (k + 1) + T k + (e + 1) * (vcOuterStPref c_pre T k ^ dStep + vcOuterBpref c_pre T k + e + 4) +
    e * (2 * k * k + k + 2) + 8

private theorem isComputable_vcOuterF (c_pre dStep : ℕ) {T : ℕ → ℕ}
    (hT : IsComputable T encNat encNat) :
    IsComputable (vcOuterF c_pre dStep T) encNat encNat := by
  have hT_comp : Computable T :=
    hT.computable computable_encNat primrec_bitsToNat.to_comp bitsToNat_bits
  have hE_p : Primrec fun t : ℕ => c_pre * (t + 1) :=
    Primrec.nat_mul.comp (Primrec.const c_pre) (Primrec.succ.comp Primrec.id)
  have hB_p : Primrec fun t : ℕ => 3 ^ (c_pre * (t + 1)) *
      (4 + (c_pre * (t + 1)) * (18 * (c_pre * (t + 1) + 1))) :=
    Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.const 3) hE_p)
      (Primrec.nat_add.comp (Primrec.const 4)
        (Primrec.nat_mul.comp hE_p
          (Primrec.nat_mul.comp (Primrec.const 18) (Primrec.succ.comp hE_p))))
  have hSt_p := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hB_p) hE_p)
    (Primrec.const 10)
  have h1 := Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst : Primrec
    (Prod.fst : ℕ × ℕ → ℕ))) Primrec.snd
  have h2 := Primrec.nat_mul.comp (Primrec.succ.comp (hE_p.comp (Primrec.snd : Primrec
    (Prod.snd : ℕ × ℕ → ℕ))))
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_pow.comp (hSt_p.comp Primrec.snd) (Primrec.const dStep))
          (hB_p.comp Primrec.snd))
        (hE_p.comp Primrec.snd))
      (Primrec.const 4))
  have h3 := Primrec.nat_mul.comp (hE_p.comp (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)))
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.fst)
        Primrec.fst)
      (Primrec.const 2))
  have hf_pair := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) h3)
    (Primrec.const 8)
  have hf_c : Computable (vcOuterF c_pre dStep T) :=
    (hf_pair.to_comp.comp (Computable.pair Computable.id hT_comp)).of_eq fun _ => rfl
  exact isComputable_of_computable_enc (computable_encNat.comp hf_c)

private theorem vc_acc_bound {Φ : GraphInvariant ℚ} {c_pre : ℕ} {T_pre : ℕ → ℕ}
    (hE_le : ∀ k, (encList encVCPattern (activePatterns Φ k)).length ≤ vcOuterEcap c_pre T_pre k)
    (p : ℕ × Cslib.Complexity.Graph) (i : ℕ) (hi : i ≤ (activePatterns Φ p.1).length) :
    (encRat (((activePatterns Φ p.1).take i).foldl (vcStepFn p.2) 0)).length ≤
      vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) := by
  set E := vcOuterEcap c_pre T_pre p.1
  have hP_le : (activePatterns Φ p.1).length ≤ E :=
    (length_le_length_encList encVCPattern (activePatterns Φ p.1)).trans (hE_le p.1)
  set Bterm : ℕ := 18 * (E + 1) * ((encGraph p.2).length + 1)
  suffices h : ∀ j ≤ (activePatterns Φ p.1).length,
      (encRat (((activePatterns Φ p.1).take j).foldl (vcStepFn p.2) 0)).length ≤
        3 ^ j * (4 + j * Bterm) by
    refine (h i hi).trans ?_
    have hiE : i ≤ E := hi.trans hP_le
    have h1 : 3 ^ i ≤ 3 ^ E := Nat.pow_le_pow_right (by decide) hiE
    have h2 : 4 + i * Bterm ≤ (4 + E * (18 * (E + 1))) * ((encGraph p.2).length + 1) := by
      have hmul : i * Bterm ≤ E * (18 * (E + 1) * ((encGraph p.2).length + 1)) :=
        Nat.mul_le_mul_right _ hiE
      have h4 : 4 ≤ 4 * ((encGraph p.2).length + 1) := by omega
      calc 4 + i * Bterm ≤ 4 * ((encGraph p.2).length + 1) +
            E * (18 * (E + 1)) * ((encGraph p.2).length + 1) := by rw [Nat.mul_assoc]; omega
        _ = _ := (Nat.add_mul _ _ _).symm
    calc 3 ^ i * (4 + i * Bterm)
        ≤ 3 ^ E * ((4 + E * (18 * (E + 1))) * ((encGraph p.2).length + 1)) := Nat.mul_le_mul h1 h2
      _ = vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) := by
          unfold vcOuterBpref; dsimp only [E]; rw [Nat.mul_assoc]
  intro j hj
  induction j with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, pow_zero, one_mul, zero_mul, add_zero, length_encRat]
    change 2 * (0 : ℕ).size + (1 : ℕ).size + 3 ≤ 4; decide
  | succ j ih =>
    have hjlt : j < (activePatterns Φ p.1).length := by omega
    rw [List.take_succ_eq_append_getElem hjlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set pat := (activePatterns Φ p.1)[j]
    have hpat_len : (encVCPattern pat).length ≤ E :=
      (length_le_encList_of_mem encVCPattern (List.getElem_mem hjlt)).trans (hE_le p.1)
    have hpat_parts : (encRat pat.2.2).length ≤ (encVCPattern pat).length ∧
        pat.1.1 ≤ (encVCPattern pat).length ∧
        (encList encUnary pat.2.1).length ≤ (encVCPattern pat).length := by
      have hL := length_encVCPattern pat
      have hU : (encUnary pat.1.1).length = pat.1.1 := by simp [encUnary_apply]
      omega
    have hcoeff_le : (encRat pat.2.2).length ≤ E := hpat_parts.1.trans hpat_len
    have hm_le : pat.1.1 ≤ E := hpat_parts.2.1.trans hpat_len
    have hc_le : pat.2.1.length ≤ E :=
      (length_le_length_encList encUnary pat.2.1).trans (hpat_parts.2.2.trans hpat_len)
    have hn_le : p.2.distinctVertices.length ≤ (encGraph p.2).length :=
      Cslib.Complexity.Graph.length_distinctVertices_le p.2
    have hna : (encNat (p.2.distinctVertices.length + 1)).length + 1 ≤
        (encGraph p.2).length + 3 := by
      have := length_encNat_le_add_one (p.2.distinctVertices.length + 1); omega
    have hhom_len1 : (encNat (homCountVC pat.1.1 pat.1.2 pat.2.1 p.2)).length ≤
        2 * E * ((encGraph p.2).length + 3) + 1 :=
      (length_encNat_mono (homCountVC_le pat.1.1 pat.1.2 pat.2.1 p.2)).trans
        ((length_encNat_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hna) 1))
    have hrat_hom : (encRat (homCountVC pat.1.1 pat.1.2 pat.2.1 p.2 : ℚ)).length ≤
        16 * (E + 1) * ((encGraph p.2).length + 1) := by
      have h1 := length_encRat_natCast_le (homCountVC pat.1.1 pat.1.2 pat.2.1 p.2)
      nlinarith only [h1, hhom_len1]
    have hterm_len : (encRat (pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 p.2 : ℚ))).length ≤
        Bterm := by
      have h1 := length_encRat_mul_le pat.2.2 (homCountVC pat.1.1 pat.1.2 pat.2.1 p.2 : ℚ)
      dsimp only [Bterm]; nlinarith only [h1, hcoeff_le, hrat_hom]
    have hadd_le : (encRat (vcStepFn p.2 (((activePatterns Φ p.1).take j).foldl (vcStepFn p.2) 0)
        pat)).length ≤
        3 * ((encRat (((activePatterns Φ p.1).take j).foldl (vcStepFn p.2) 0)).length +
          (encRat (pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 p.2 : ℚ))).length) :=
      length_encRat_add_le _ _
    have hih := ih (by omega)
    have hpow_ge : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
    calc _ ≤ 3 * (3 ^ j * (4 + j * Bterm) + Bterm) := by omega
      _ ≤ 3 * (3 ^ j * (4 + j * Bterm) + 3 ^ j * Bterm) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add_left (Nat.le_mul_of_pos_left Bterm hpow_ge) _)
      _ = 3 ^ (j + 1) * (4 + (j + 1) * Bterm) := by rw [pow_succ']; ring

private theorem vcOuter_time_mono {Φ : GraphInvariant ℚ} {c_pre dStep : ℕ} {T_pre : ℕ → ℕ}
    (hdStep_pos : 1 ≤ dStep)
    (hE_le : ∀ k, (encList encVCPattern (activePatterns Φ k)).length ≤ vcOuterEcap c_pre T_pre k)
    (p : ℕ × Cslib.Complexity.Graph) :
    (encPair encNat encGraph p).length + ((encPair encNat encGraph p).length + T_pre p.1) +
      (encPair encNat encGraph p).length +
      ((activePatterns Φ p.1).length + 1) *
        ((p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
            (vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep) +
          vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) + (encGraph p.2).length +
          (encList encVCPattern (activePatterns Φ p.1)).length) ≤
      8 * (vcOuterF c_pre dStep T_pre p.1 *
        (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
        ((encGraph p.2).length + 1) ^ dStep + 1) := by
  have hLpair : (encPair encNat encGraph p).length =
      2 * (encNat p.1).length + 1 + (encGraph p.2).length := length_encPair p
  have hk_len : (encNat p.1).length ≤ p.1 + 1 := length_encNat_le_add_one p.1
  have hG1 : (encGraph p.2).length + 1 ≤ ((encGraph p.2).length + 1) ^ dStep :=
    Nat.le_self_pow (by omega : dStep ≠ 0) _
  have hpos_C : 1 ≤ (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpos_G : 1 ≤ ((encGraph p.2).length + 1) ^ dStep := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hE := hE_le p.1
  have hP : (activePatterns Φ p.1).length ≤ vcOuterEcap c_pre T_pre p.1 :=
    (length_le_length_encList encVCPattern (activePatterns Φ p.1)).trans hE
  set M := (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
    ((encGraph p.2).length + 1) ^ dStep
  have hpos_M : 1 ≤ M := Nat.mul_pos hpos_C hpos_G
  have hGM : (encGraph p.2).length + 1 ≤ M := hG1.trans (Nat.le_mul_of_pos_left _ hpos_C)
  have hmul1 : ((activePatterns Φ p.1).length + 1) *
      ((p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
          (vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep) +
        vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) + (encGraph p.2).length +
        (encList encVCPattern (activePatterns Φ p.1)).length) ≤
      (vcOuterEcap c_pre T_pre p.1 + 1) *
        (vcOuterStPref c_pre T_pre p.1 ^ dStep + vcOuterBpref c_pre T_pre p.1 +
          vcOuterEcap c_pre T_pre p.1 + 4) * M := by
    have hinner :
        (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
          (vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep) +
        vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) + (encGraph p.2).length +
        (encList encVCPattern (activePatterns Φ p.1)).length ≤
        (vcOuterStPref c_pre T_pre p.1 ^ dStep + vcOuterBpref c_pre T_pre p.1 +
          vcOuterEcap c_pre T_pre p.1 + 4) * M := by
      have hS0 : (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
          (vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep) =
            vcOuterStPref c_pre T_pre p.1 ^ dStep * M := by
        dsimp only [M]; rw [Nat.mul_left_comm]
      have hA : vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) ≤
          vcOuterBpref c_pre T_pre p.1 * M := Nat.mul_le_mul_left _ hGM
      have hB : (encGraph p.2).length ≤ M := (Nat.le_succ _).trans hGM
      have hC : (encList encVCPattern (activePatterns Φ p.1)).length ≤
          vcOuterEcap c_pre T_pre p.1 * M := hE.trans (Nat.le_mul_of_pos_right _ hpos_M)
      simp only [Nat.add_mul]; omega
    exact (Nat.mul_le_mul (by omega) hinner).trans_eq (Nat.mul_assoc _ _ _).symm
  rw [hLpair]
  have h1 : (p.1 + 1) ≤ (p.1 + 1) * M := Nat.le_mul_of_pos_right _ hpos_M
  have h2 : T_pre p.1 ≤ T_pre p.1 * M := Nat.le_mul_of_pos_right _ hpos_M
  have h3 : (encGraph p.2).length ≤ M := (Nat.le_succ _).trans hGM
  have h4 : 1 ≤ M := hpos_M
  have hMulAssoc : vcOuterF c_pre dStep T_pre p.1 *
        (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
        ((encGraph p.2).length + 1) ^ dStep =
      vcOuterF c_pre dStep T_pre p.1 * M := by dsimp only [M]; rw [Nat.mul_assoc]
  rw [hMulAssoc]
  unfold vcOuterF; dsimp only
  simp only [Nat.add_mul, one_mul] at h1 hmul1 ⊢
  omega

private theorem vcOuter_space_mono {Φ : GraphInvariant ℚ} {c_pre dStep : ℕ} {T_pre : ℕ → ℕ}
    (hdStep_pos : 1 ≤ dStep)
    (hE_le : ∀ k, (encList encVCPattern (activePatterns Φ k)).length ≤ vcOuterEcap c_pre T_pre k)
    (p : ℕ × Cslib.Complexity.Graph) :
    (encPair encNat encGraph p).length + ((encPair encNat encGraph p).length + T_pre p.1) +
      (encPair encNat encGraph p).length +
      vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep +
      vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) + (encGraph p.2).length +
      (encList encVCPattern (activePatterns Φ p.1)).length ≤
      8 * (vcOuterF c_pre dStep T_pre p.1 * ((encGraph p.2).length + 1) ^ dStep + 1) := by
  have hLpair : (encPair encNat encGraph p).length =
      2 * (encNat p.1).length + 1 + (encGraph p.2).length := length_encPair p
  have hk_len : (encNat p.1).length ≤ p.1 + 1 := length_encNat_le_add_one p.1
  set Gp := ((encGraph p.2).length + 1) ^ dStep
  have hG1 : (encGraph p.2).length + 1 ≤ Gp := Nat.le_self_pow (by omega : dStep ≠ 0) _
  have hpos_G : 1 ≤ Gp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hE := hE_le p.1
  rw [hLpair]
  have h1 : (p.1 + 1) ≤ (p.1 + 1) * Gp := Nat.le_mul_of_pos_right _ hpos_G
  have h2 : T_pre p.1 ≤ T_pre p.1 * Gp := Nat.le_mul_of_pos_right _ hpos_G
  have h3 : vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1) ≤
      vcOuterBpref c_pre T_pre p.1 * Gp := Nat.mul_le_mul_left _ hG1
  have h4 : (encList encVCPattern (activePatterns Φ p.1)).length ≤
      vcOuterEcap c_pre T_pre p.1 * Gp := hE.trans (Nat.le_mul_of_pos_right _ hpos_G)
  have h5 : (vcOuterStPref c_pre T_pre p.1 ^ dStep + vcOuterBpref c_pre T_pre p.1 +
        vcOuterEcap c_pre T_pre p.1 + 4) * Gp ≤
      (vcOuterEcap c_pre T_pre p.1 + 1) *
        (vcOuterStPref c_pre T_pre p.1 ^ dStep + vcOuterBpref c_pre T_pre p.1 +
          vcOuterEcap c_pre T_pre p.1 + 4) * Gp :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold vcOuterF; dsimp only
  simp only [Nat.add_mul, one_mul] at h1 h5 ⊢
  omega

private theorem evalIndSubVCOpCount_bound {Φ : GraphInvariant ℚ} {c_pre dStep : ℕ} {T_pre : ℕ → ℕ}
    (hE_le : ∀ k, (encList encVCPattern (activePatterns Φ k)).length ≤ vcOuterEcap c_pre T_pre k)
    (k n : ℕ) :
    evalIndSubVCOpCount Φ k n ≤
      vcOuterF c_pre dStep T_pre k * (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1) := by
  rw [evalIndSubVCOpCount_eq_foldl]
  have hfold_op : ∀ l : List VCPattern,
      (∀ pat ∈ l, pat.1.1 ≤ k ∧ pat.2.1.length ≤ maxActiveVertexCoverNum Φ k ∧
        pat.2.1.length ≤ k) →
      l.foldl (fun acc pat => acc + homCountVCOpCount pat.1.1 pat.2.1.length n) 0 ≤
        l.length * ((2 * k * k + k + 2) * (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1)) := by
    intro l
    suffices h : ∀ init,
        (∀ pat ∈ l, pat.1.1 ≤ k ∧ pat.2.1.length ≤ maxActiveVertexCoverNum Φ k ∧
          pat.2.1.length ≤ k) →
        l.foldl (fun acc pat => acc + homCountVCOpCount pat.1.1 pat.2.1.length n) init ≤
          init + l.length * ((2 * k * k + k + 2) * (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1)) by
      intro hl; simpa using h 0 hl
    induction l with
    | nil => intro init _; simp
    | cons pat rest ih =>
      intro init hl
      simp only [List.foldl_cons, List.length_cons]
      have hpat := hl pat List.mem_cons_self
      have hop_le : homCountVCOpCount pat.1.1 pat.2.1.length n ≤
          (2 * k * k + k + 2) * (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1) :=
        homCountVCOpCount_le_of_le hpat.1 hpat.2.1 hpat.2.2
      have hrec := ih (init + homCountVCOpCount pat.1.1 pat.2.1.length n)
        (fun p hp => hl p (List.mem_cons_of_mem pat hp))
      rw [Nat.add_mul, one_mul]; omega
  have h1 := hfold_op (activePatterns Φ k) (activePatterns_vc_le Φ k)
  have h2 : (activePatterns Φ k).length * (2 * k * k + k + 2) ≤ vcOuterF c_pre dStep T_pre k := by
    have hP : (activePatterns Φ k).length ≤ vcOuterEcap c_pre T_pre k :=
      (length_le_length_encList encVCPattern (activePatterns Φ k)).trans (hE_le k)
    have hmul : (activePatterns Φ k).length * (2 * k * k + k + 2) ≤
        vcOuterEcap c_pre T_pre k * (2 * k * k + k + 2) := Nat.mul_le_mul_right _ hP
    unfold vcOuterF; dsimp only; omega
  calc _ ≤ ((activePatterns Φ k).length * (2 * k * k + k + 2)) *
        (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1) := by simpa only [Nat.mul_assoc] using h1
    _ ≤ vcOuterF c_pre dStep T_pre k * (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1) :=
      Nat.mul_le_mul_right _ h2

private theorem foldl_vcStepFn_eq_indSubCount (Φ : GraphInvariant ℚ) (k : ℕ)
    (G : Cslib.Complexity.Graph) :
    (activePatterns Φ k).foldl (vcStepFn G) 0 = (Φ.slice k).indSubCount G.induced := by
  rw [← evalIndSubVC_eq_indSubCount Φ k G, evalIndSubVC_eq_foldl]
  have hfn : vcStepFn G = fun acc pat =>
      acc + pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 G : ℚ) := by
    funext acc pat; unfold vcStepFn; ring
  rw [hfn]

/-- **Theorem 3.8 (`thm:algorithm-alternating-enumerator-vc`)**:
Let `Φ : GraphInvariant ℚ` be a computable graph invariant and `t(k) = maxActiveVertexCoverNum Φ k`
be the maximum vertex cover number of a `k`-vertex graph `H` with `Φ↓(H) ≠ 0`. Then there exist a
universal polynomial-overhead degree `d : ℕ` and a computable function `f : ℕ → ℕ`
(`IsComputable f encNat encNat`) such that:
1. `#IndSub(Φ^{(k)} → G)` is computed by a native multi-tape Turing machine in time
   `O(f(k) · (n + 1)^{t(k)} · (|encGraph G| + 1)^d)` and space
   `O(f(k) · (|encGraph G| + 1)^d)`, where `n = G.distinctVertices.length`; and
2. The total vertex-cover homomorphism operation count `evalIndSubVCOpCount Φ k n` is bounded by
   `f(k) · (n + 1)^{t(k) + 1}` (matching the word-RAM bound `f(k) · n^{t(k) + 1}`). -/
theorem algorithm_alternating_enumerator_vc {Φ : GraphInvariant ℚ}
    (hΦ : ComputableGraphInvariantRat Φ) :
    ∃ (d : ℕ) (f : ℕ → ℕ),
      IsComputable f encNat encNat ∧
      ComputableInO (fun p : ℕ × Cslib.Complexity.Graph => (Φ.slice p.1).indSubCount p.2.induced)
        (encPair encNat encGraph) encRat
        (fun p => f p.1 * (p.2.distinctVertices.length + 1) ^ (maxActiveVertexCoverNum Φ p.1) *
          ((encGraph p.2).length + 1) ^ d)
        (fun p => f p.1 * ((encGraph p.2).length + 1) ^ d) ∧
      ∀ k n : ℕ, evalIndSubVCOpCount Φ k n ≤ f k * (n + 1) ^ (maxActiveVertexCoverNum Φ k + 1) := by
  obtain ⟨T_pre, hT_pre_comp, hpreO⟩ :=
    IsComputable.exists_computable_bound (isComputable_activePatterns hΦ)
  obtain ⟨c_pre, hlen_pre⟩ := hpreO.length_le
  obtain ⟨dStep, hdStep_pos, hstep_o⟩ := exists_computableInO_vcStep
  have hE_le (k : ℕ) : (encList encVCPattern (activePatterns Φ k)).length ≤
      vcOuterEcap c_pre T_pre k := hlen_pre k
  have hstep_input_le (p : ℕ × Cslib.Complexity.Graph) (i : ℕ)
      (hi : i < (activePatterns Φ p.1).length) :
      (encPair (encPair encGraph encRat) encVCPattern
        ((p.2, ((activePatterns Φ p.1).take i).foldl (vcStepFn p.2) 0),
          (activePatterns Φ p.1)[i])).length + 1 ≤
        vcOuterStPref c_pre T_pre p.1 * ((encGraph p.2).length + 1) := by
    have hacc := vc_acc_bound hE_le p i hi.le
    have hpat : (encVCPattern (activePatterns Φ p.1)[i]).length ≤ vcOuterEcap c_pre T_pre p.1 :=
      (length_le_encList_of_mem encVCPattern (List.getElem_mem hi)).trans (hE_le p.1)
    rw [length_encPair, length_encPair]
    unfold vcOuterStPref
    nlinarith only [hacc, hpat]
  have hfold := ComputableInO.foldlWith
    (encIn := encPair encNat encGraph) (encP := encGraph) (encB := encRat)
    (encA := encVCPattern) (encL := encList encVCPattern) (step := vcStepFn)
    (ComputableInO.snd encNat encGraph)
    (hpreO.comp (ComputableInO.fst encNat encGraph))
    (ComputableInO.const (0 : ℚ))
    hstep_o
    (R := fun p => (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 *
      (vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep))
    (Q := fun p => vcOuterStPref c_pre T_pre p.1 ^ dStep * ((encGraph p.2).length + 1) ^ dStep)
    (B := fun p => vcOuterBpref c_pre T_pre p.1 * ((encGraph p.2).length + 1))
    (fun p i hi => by
      have hvc := (activePatterns_vc_le Φ p.1 _ (List.getElem_mem hi)).2.1
      have hpow1 : (p.2.distinctVertices.length + 1) ^ (activePatterns Φ p.1)[i].2.1.length ≤
          (p.2.distinctVertices.length + 1) ^ maxActiveVertexCoverNum Φ p.1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hvc
      have hpow2 :=
        (Nat.pow_le_pow_left (hstep_input_le p i hi) dStep).trans_eq (Nat.mul_pow _ _ _)
      exact Nat.mul_le_mul hpow1 hpow2)
    (fun p i hi =>
      (Nat.pow_le_pow_left (hstep_input_le p i hi) dStep).trans_eq (Nat.mul_pow _ _ _))
    (fun p i hi => vc_acc_bound hE_le p i hi)
  refine ⟨dStep, vcOuterF c_pre dStep T_pre, isComputable_vcOuterF c_pre dStep hT_pre_comp, ?_,
    fun k n => evalIndSubVCOpCount_bound hE_le k n⟩
  exact (hfold.mono 8 (fun p => by
      dsimp only [Function.comp_apply]
      exact vcOuter_time_mono hdStep_pos hE_le p)
    (fun p => by
      dsimp only [Function.comp_apply]
      exact vcOuter_space_mono hdStep_pos hE_le p)).of_enc_eq fun p =>
    congrArg encRat (foldl_vcStepFn_eq_indSubCount Φ p.1 p.2).symm

/-- **Section 5.1 Corollary (`algorithm_allEven`)**:
The parameterized problem `#ParIndSub(Φ_even)` can be solved in time `f(k) · n^{⌊k/2⌋ + 1}`
(and on a native multi-tape Turing machine in time
`O(f(k) · (n + 1)^{⌊k/2⌋} · (|encGraph G| + 1)^d)`) for a computable function `f : ℕ → ℕ`. -/
theorem algorithm_allEven :
    ∃ (d : ℕ) (f : ℕ → ℕ),
      IsComputable f encNat encNat ∧
      ComputableInO
        (fun p : ℕ × Cslib.Complexity.Graph =>
          ((GraphInvariant.allEvenProp ℚ).slice p.1).indSubCount p.2.induced)
        (encPair encNat encGraph) encRat
        (fun p => f p.1 * (p.2.distinctVertices.length + 1) ^ (p.1 / 2) *
          ((encGraph p.2).length + 1) ^ d)
        (fun p => f p.1 * ((encGraph p.2).length + 1) ^ d) ∧
      ∀ k n : ℕ, evalIndSubVCOpCount (GraphInvariant.allEvenProp ℚ) k n ≤
        f k * (n + 1) ^ (k / 2 + 1) := by
  obtain ⟨d, f, hf, htm, hop⟩ :=
    algorithm_alternating_enumerator_vc computableGraphInvariantRat_allEvenProp
  refine ⟨d, f, hf, htm.mono 1 (fun p => ?_) (fun p => by omega), fun k n => ?_⟩
  · have hvc := maxActiveVertexCoverNum_allEven p.1
    have hpow : (p.2.distinctVertices.length + 1) ^
        maxActiveVertexCoverNum (GraphInvariant.allEvenProp ℚ) p.1 ≤
        (p.2.distinctVertices.length + 1) ^ (p.1 / 2) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hvc
    have hmul : f p.1 * (p.2.distinctVertices.length + 1) ^
          maxActiveVertexCoverNum (GraphInvariant.allEvenProp ℚ) p.1 *
          ((encGraph p.2).length + 1) ^ d ≤
        f p.1 * (p.2.distinctVertices.length + 1) ^ (p.1 / 2) *
          ((encGraph p.2).length + 1) ^ d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    omega
  · exact (hop k n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos n)
        (Nat.add_le_add_right (maxActiveVertexCoverNum_allEven k) 1)))

end Theorem38AndAllEven

end Papers.arxiv_2407_07051
