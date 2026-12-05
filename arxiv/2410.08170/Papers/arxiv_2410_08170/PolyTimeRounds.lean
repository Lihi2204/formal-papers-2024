module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.PolyTimeBFCorrect
public import Papers.arxiv_2410_08170.Diameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape PTM Single-Run Realization of Algorithm 1 and Distributional Bridge

This module implements the deterministic coin-seeded evaluator for Algorithm 1
(`algStarsRoundsDet`, `algStarsRunDet`), packages it as genuine `ProbComp` programs
(`algStarsRunPPT`, `algStarsPPT`), proves strict polynomial-time computability (`IsPPTOn`),
and establishes exact distributional equivalence with `algStarsWithPMF` at dyadic sampling
probability `2 ^ (-b)`.

## Main definitions

* `Papers.arxiv_2410_08170.initBoolMat`: initial `n × n` all-`false` Boolean adjacency matrix.
* `Papers.arxiv_2410_08170.algStarsRoundsDet`, `algStarsRunDet`: deterministic multi-round
  evaluators consuming a fair coin tape.
* `Papers.arxiv_2410_08170.algStarsRunPPT`, `algStarsPPT`: genuine `ProbComp` single-run
  realizations of Algorithm 1.

## Main results

* `isPPTOn_algStarsRunPPT`, `isPPTOn_algStarsPPT`: strict Multi-Tape PTM (`IsPPTOn`) certificates.
* `eval_algStarsPPT_map_decode`: exact distributional equivalence between `algStarsPPT` and
  `algStarsWithPMF`.
* `algStarsRunPPT_support_feasible`: every deactivated supported run yields a spanning tree of
  diameter at most `2 * algRoundCount inst * inst.hopBound`.
* `prob_algStarsRunPPT_not_deactivated_le`: deactivation failure probability bound against
  `algStarsRoundsWithPMF`.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph Turing.MultiTapeTM Cslib Cslib.Probability
open scoped NNReal ENNReal

/-! ### Deterministic Algorithm 1 Round Step and Certificates -/

/-- Initial `n × n` all-`false` adjacency matrix (empty graph `⊥`). -/
def initBoolMat (n : ℕ) : List (List Bool) :=
  (List.range n).map fun _ => (List.range n).map fun _ => false

/-- Initial length-`n` all-`true` active-vertex mask (`Finset.univ`). -/
def initActiveBits (n : ℕ) : List Bool :=
  (List.range n).map fun _ => true

/-- Sample active vertices for one round from `n * b` fair coin bits (root `r` always kept). -/
def sampleActiveDet (n r b : ℕ) (activeBits rTape : List Bool) : List Bool :=
  let vCoins := BitString.listRows n b rTape
  (List.range n).map fun v =>
    activeBits.getD v false && ((v == r) || (vCoins.getD v []).all id)

/-- Collect all directed edges added during one round for deactivated vertices `u ∈ S_{i-1}\S_i`. -/
def roundNewEdgesDet (tables : List (List (List (Option (ℕ × ℕ))))) (n r : ℕ)
    (activeBits sampledBits : List Bool) : List (ℕ × ℕ) :=
  ((List.range n).map fun u =>
    if activeBits.getD u false && !(sampledBits.getD u false) then
      bfReconstructEdges (tables.getD u []) (detNearestRaw tables sampledBits r u)
    else []).flatten

/-- Symmetrically insert undirected edges `edges` into an `n × n` Boolean adjacency matrix. -/
def addEdgesToMat (n : ℕ) (mat : List (List Bool)) (edges : List (ℕ × ℕ)) : List (List Bool) :=
  (List.range n).map fun x =>
    (List.range n).map fun y =>
      (mat.getD x []).getD y false ||
        ((x != y) && edges.any fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))

/-- One deterministic round of Algorithm 1 consuming a round coin tape `rTape`. -/
def algStarsRoundStepDet
    (par : List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ)))
    (st : List (List Bool) × List Bool) (rTape : List Bool) :
    List (List Bool) × List Bool :=
  let tables := par.1
  let n := par.2.1
  let r := par.2.2.1
  let b := par.2.2.2
  let sampled := sampleActiveDet n r b st.2 rTape
  let edges := roundNewEdgesDet tables n r st.2 sampled
  (addEdgesToMat n st.1 edges, sampled)

/-- Execute all `R` rounds of Algorithm 1 deterministically from a coin tape of length `R*(n*b)`. -/
def algStarsRoundsDet (inst : LCMSTInstance) (tape : List Bool) :
    List (List Bool) × List Bool :=
  let n := inst.adj.length
  let R := algRoundCount inst
  let b := algCoinBits inst
  let tables := allBfLayers inst.adj inst.hopBound
  let roundTapes := BitString.listRows R (n * b) tape
  roundTapes.foldl (algStarsRoundStepDet (tables, (n, (inst.root, b))))
    (initBoolMat n, initActiveBits n)

/-- Test whether every active vertex in `bits` equals `r`. -/
def allDeactivatedDet (r : ℕ) (bits : List Bool) : Bool :=
  !((List.range bits.length).any fun v => bits.getD v false && (v != r))

/-- Full single-run deterministic evaluator returning `(bfsTreeMat, allDeactivated)`. -/
def algStarsRunDet (inst : LCMSTInstance) (tape : List Bool) : List (List Bool) × Bool :=
  let st := algStarsRoundsDet inst tape
  (bfsTreeMat st.1 inst.root, allDeactivatedDet inst.root st.2)

/-- Total number of fair coin bits consumed by one run of Algorithm 1. -/
def algStarsCoinBudget (inst : LCMSTInstance) : ℕ :=
  algRoundCount inst * (inst.adj.length * algCoinBits inst)

/-- Genuine `ProbComp` single run of Algorithm 1 returning `(treeMat, allDeactivated)`. -/
noncomputable def algStarsRunPPT (inst : LCMSTInstance) : ProbComp (List (List Bool) × Bool) :=
  (fun tape => algStarsRunDet inst tape) <$> BitString.sampleList (algStarsCoinBudget inst)

/-- Genuine `ProbComp` realization of Algorithm 1 (Theorem 3.1) returning an `n × n` tree matrix. -/
noncomputable def algStarsPPT (inst : LCMSTInstance) : ProbComp (List (List Bool)) :=
  Prod.fst <$> algStarsRunPPT inst

lemma algStarsPPT_eq_map_fst (inst : LCMSTInstance) :
    algStarsPPT inst = Prod.fst <$> algStarsRunPPT inst := by rfl

private abbrev encRoundPar :
    (List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encPair (encList encBfLayers) (encPair encUnary (encPair encUnary encUnary))

private abbrev encDetState : (List (List Bool) × List Bool) ↪ List Bool :=
  encPair encBoolMat (encList encBool)

/-- Polynomial-time certificate for `initBoolMat`. -/
theorem computableInPolyTime_initBoolMat :
    ComputableInPolyTime initBoolMat encUnary encBoolMat := by
  unfold initBoolMat
  have hr : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  refine ComputableInPolyTime.mapWithInput hr ?_
  have hr2 : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.mapWithInput hr2 (ComputableInPolyTime.const false)

private lemma computableInPolyTime_initActiveBits :
    ComputableInPolyTime initActiveBits encUnary (encList encBool) := by
  unfold initActiveBits
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.unary_range' ComputableInPolyTime.id')
    (ComputableInPolyTime.const true)

private lemma computableInPolyTime_sampleActiveDet :
    ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool =>
        sampleActiveDet p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encBool)) encBits)
      (encList encBool) := by
  unfold sampleActiveDet
  let encIn := encPair (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encBool))
    encBits
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool => p.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hr : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool => p.1.1.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hb : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool => p.1.1.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hrows : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool =>
        BitString.listRows p.1.1.1 p.1.1.2.2 p.2) encIn (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hn hb (ComputableInPolyTime.snd _ _)
  let encPar := encPair (encPair encIn (encList encBits)) encUnary
  have hwith : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ)) × List Bool) × List Bool =>
        (p, BitString.listRows p.1.1.1 p.1.1.2.2 p.2))
      encIn (encPair encIn (encList encBits)) :=
    ComputableInPolyTime.id'.prod hrows
  have hmap : ComputableInPolyTime
      (fun q : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × List (List Bool) =>
        (List.range q.1.1.1.1).map fun v =>
          q.1.1.2.getD v false && ((v == q.1.1.1.2.1) || (q.2.getD v []).all id))
      (encPair encIn (encList encBits)) (encList encBool) := by
    have hrange : ComputableInPolyTime
        (fun q : (((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × List (List Bool) =>
          List.range q.1.1.1.1) (encPair encIn (encList encBits)) (encList encUnary) :=
      ComputableInPolyTime.unary_range' (hn.comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hact : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × List (List Bool)) × ℕ =>
          s.1.1.1.2.getD s.2 false) encPar encBool :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
        (ComputableInPolyTime.snd _ _) false
    have hvr : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × List (List Bool)) × ℕ =>
          s.2 == s.1.1.1.1.2.1) encPar encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
        (hr.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hrow : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × List (List Bool)) × ℕ =>
          s.1.2.getD s.2 []) encPar encBits :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    have hall : ComputableInPolyTime
        (fun s : ((((ℕ × (ℕ × ℕ)) × List Bool) × List Bool) × List (List Bool)) × ℕ =>
          (s.1.2.getD s.2 []).all id) encPar encBool :=
      ComputableInPolyTime.bitsAllWithInput hrow (ComputableInPolyTime.snd encPar encBool)
    exact ComputableInPolyTime.bool_and.comp
      (hact.prod (ComputableInPolyTime.bool_or.comp (hvr.prod hall)))
  exact hmap.comp hwith

private lemma computableInPolyTime_roundNewEdgesDet :
    ComputableInPolyTime
      (fun p : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool =>
        roundNewEdgesDet p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encBfLayers) (encPair encUnary encUnary))
        (encList encBool)) (encList encBool))
      (encList (encPair encUnary encUnary)) := by
  unfold roundNewEdgesDet
  let encIn := encPair (encPair (encPair (encList encBfLayers) (encPair encUnary encUnary))
    (encList encBool)) (encList encBool)
  refine (ComputableInPolyTime.flatten (encPair encUnary encUnary)).comp ?_
  have hrange : ComputableInPolyTime
      (fun p : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool =>
        List.range p.1.1.2.1) encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  refine ComputableInPolyTime.mapWithInput hrange ?_
  let encQ := encPair encIn encUnary
  have hact : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        q.1.1.2.getD q.2 false) encQ encBool :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _) false
  have hsamp : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        q.1.2.getD q.2 false) encQ encBool :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) false
  have hcond : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        q.1.1.2.getD q.2 false && !(q.1.2.getD q.2 false)) encQ encBool :=
    ComputableInPolyTime.bool_and.comp (hact.prod (ComputableInPolyTime.bool_not.comp hsamp))
  have htab : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        q.1.1.1.1) encQ (encList encBfLayers) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have htabU : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        q.1.1.1.1.getD q.2 []) encQ encBfLayers :=
    ComputableInPolyTime.listGetDWithInput htab (ComputableInPolyTime.snd _ _) []
  have hnear : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        detNearestRaw q.1.1.1.1 q.1.2 q.1.1.1.2.2 q.2) encQ encUnary := by
    have hbits : ComputableInPolyTime
        (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
          q.1.2) encQ (encList encBool) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime
        (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
          q.1.1.1.2.2) encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact computableInPolyTime_detNearestRaw.comp
      (((htab.prod hbits).prod hr).prod (ComputableInPolyTime.snd _ _))
  have hrec : ComputableInPolyTime
      (fun q : (((List (List (List (Option (ℕ × ℕ)))) × (ℕ × ℕ)) × List Bool) × List Bool) × ℕ =>
        bfReconstructEdges (q.1.1.1.1.getD q.2 []) (detNearestRaw q.1.1.1.1 q.1.2 q.1.1.1.2.2 q.2))
      encQ (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_bfReconstructEdges.comp (htabU.prod hnear)
  exact ComputableInPolyTime.ite' hcond hrec (ComputableInPolyTime.const [])

private lemma computableInPolyTime_addEdgesToMat :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List (ℕ × ℕ) => addEdgesToMat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBoolMat) (encList (encPair encUnary encUnary))) encBoolMat := by
  unfold addEdgesToMat
  let encIn := encPair (encPair encUnary encBoolMat) (encList (encPair encUnary encUnary))
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List (ℕ × ℕ) => List.range p.1.1)
      encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.mapWithInput hrange ?_
  have hrange2 : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ => List.range q.1.1.1)
      (encPair encIn encUnary) (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  refine ComputableInPolyTime.mapWithInput hrange2 ?_
  let encXY := encPair (encPair encIn encUnary) encUnary
  have hx : ComputableInPolyTime
      (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.2) encXY encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hy : ComputableInPolyTime
      (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ => s.2) encXY encUnary :=
    ComputableInPolyTime.snd _ _
  have hold : ComputableInPolyTime
      (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        (s.1.1.1.2.getD s.1.2 []).getD s.2 false) encXY encBool := by
    have hmat : ComputableInPolyTime
        (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.1.1.2)
        encXY encBoolMat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hmat hx []) hy false
  have hne : ComputableInPolyTime
      (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.2 != s.2)
      encXY encBool := by
    have h := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hx hy)
    convert h using 1
    funext s; rfl
  have hedges : ComputableInPolyTime
      (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.1.2)
      encXY (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hany : ComputableInPolyTime
      (fun s : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ =>
        s.1.1.2.any fun e => (e.1 == s.1.2 && e.2 == s.2) || (e.1 == s.2 && e.2 == s.1.2))
      encXY encBool := by
    refine ComputableInPolyTime.anyWithInput hedges ?_
    let encE := encPair encXY (encPair encUnary encUnary)
    have he1 : ComputableInPolyTime
        (fun t : ((((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => t.2.1)
        encE encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have he2 : ComputableInPolyTime
        (fun t : ((((ℕ × List (List Bool)) × List (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) => t.2.2)
        encE encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hx' := hx.comp (ComputableInPolyTime.fst encXY (encPair encUnary encUnary))
    have hy' := hy.comp (ComputableInPolyTime.fst encXY (encPair encUnary encUnary))
    have hc1 := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_beq he1 hx').prod (ComputableInPolyTime.unary_beq he2 hy'))
    have hc2 := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_beq he1 hy').prod (ComputableInPolyTime.unary_beq he2 hx'))
    exact ComputableInPolyTime.bool_or.comp (hc1.prod hc2)
  exact ComputableInPolyTime.bool_or.comp
    (hold.prod (ComputableInPolyTime.bool_and.comp (hne.prod hany)))

private lemma computableInPolyTime_algStarsRoundStepDet :
    ComputableInPolyTime
      (fun q : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ))) ×
          (List (List Bool) × List Bool)) × List Bool =>
        algStarsRoundStepDet q.1.1 q.1.2 q.2)
      (encPair (encPair encRoundPar encDetState) encBits) encDetState := by
  unfold algStarsRoundStepDet
  let encQ := encPair (encPair encRoundPar encDetState) encBits
  have hpar : ComputableInPolyTime
      (fun q : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ))) ×
          (List (List Bool) × List Bool)) × List Bool => q.1.1) encQ encRoundPar :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hst : ComputableInPolyTime
      (fun q : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ))) ×
          (List (List Bool) × List Bool)) × List Bool => q.1.2) encQ encDetState :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have htabs := (ComputableInPolyTime.fst _ _).comp hpar
  have hnrb := (ComputableInPolyTime.snd _ _).comp hpar
  have hn := (ComputableInPolyTime.fst _ _).comp hnrb
  have hr := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hnrb)
  have hmat := (ComputableInPolyTime.fst _ _).comp hst
  have hact := (ComputableInPolyTime.snd _ _).comp hst
  have hsamp : ComputableInPolyTime
      (fun q : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ))) ×
          (List (List Bool) × List Bool)) × List Bool =>
        sampleActiveDet q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2.2 q.2) encQ (encList encBool) :=
    computableInPolyTime_sampleActiveDet.comp
      ((hnrb.prod hact).prod (ComputableInPolyTime.snd _ _))
  have hedges : ComputableInPolyTime
      (fun q : ((List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ))) ×
          (List (List Bool) × List Bool)) × List Bool =>
        roundNewEdgesDet q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.2.2
          (sampleActiveDet q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2.2 q.2))
      encQ (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_roundNewEdgesDet.comp
      (((htabs.prod (hn.prod hr)).prod hact).prod hsamp)
  have hnewMat := computableInPolyTime_addEdgesToMat.comp ((hn.prod hmat).prod hedges)
  exact hnewMat.prod hsamp

private lemma length_encBoolMat_of_sq (mat : List (List Bool)) (n : ℕ)
    (hlen : mat.length = n) (hsq : ∀ row ∈ mat, row.length = n) :
    (encBoolMat mat).length ≤ n * (6 * n + 1) := by
  refine (length_encList_le (encList encBool) mat (b := 3 * n) ?_).trans ?_
  · intro row hrow
    have h1 := length_encList_le encBool row (b := 1) (fun b _ => by change [b].length ≤ 1; simp)
    rw [hsq row hrow] at h1
    omega
  · rw [hlen]
    have : 2 * (3 * n) + 1 = 6 * n + 1 := by omega
    rw [this]

private lemma algStarsRoundStepDet_shape
    (par : List (List (List (Option (ℕ × ℕ)))) × (ℕ × (ℕ × ℕ)))
    (st : List (List Bool) × List Bool) (rTape : List Bool) :
    let st' := algStarsRoundStepDet par st rTape
    st'.1.length = par.2.1 ∧ (∀ row ∈ st'.1, row.length = par.2.1) ∧ st'.2.length = par.2.1 := by
  refine ⟨by simp [algStarsRoundStepDet, addEdgesToMat], ?_,
    by simp [algStarsRoundStepDet, sampleActiveDet]⟩
  intro row hrow
  simp only [algStarsRoundStepDet, addEdgesToMat, List.mem_map, List.mem_range] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

private lemma algStarsRoundsDet_shape (inst : LCMSTInstance) (tape : List Bool) :
    let st := algStarsRoundsDet inst tape
    st.1.length = inst.adj.length ∧ st.2.length = inst.adj.length := by
  unfold algStarsRoundsDet
  set n := inst.adj.length
  set par := (allBfLayers inst.adj inst.hopBound, (n, (inst.root, algCoinBits inst)))
  suffices ∀ (xs : List (List Bool)) (acc : List (List Bool) × List Bool),
      acc.1.length = n → acc.2.length = n →
      let res := xs.foldl (algStarsRoundStepDet par) acc
      res.1.length = n ∧ res.2.length = n by
    exact this _ (initBoolMat n, initActiveBits n) (by simp [initBoolMat])
      (by simp [initActiveBits])
  intro xs
  induction xs with
  | nil => intro acc h1 h2; exact ⟨h1, h2⟩
  | cons rt rest ih =>
    intro acc _ _
    simp only [List.foldl_cons]
    have hs := algStarsRoundStepDet_shape par acc rt
    exact ih _ hs.1 hs.2.2

private lemma computableInPolyTime_algStarsRoundsDet :
    ComputableInPolyTime (fun p : LCMSTInstance × List Bool => algStarsRoundsDet p.1 p.2)
      (encPair encLCMSTInstance encBits) encDetState := by
  unfold algStarsRoundsDet
  let encIn := encPair encLCMSTInstance encBits
  have hinst : ComputableInPolyTime (fun p : LCMSTInstance × List Bool => p.1)
      encIn encLCMSTInstance := ComputableInPolyTime.fst _ _
  have hadj := computableInPolyTime_lcmst_adj.comp hinst
  have hh := computableInPolyTime_lcmst_hopBound.comp hinst
  have hr := computableInPolyTime_lcmst_root.comp hinst
  have hlenA : ComputableInPolyTime (List.length (α := List (Option ℕ)))
      encWeightMat encUnary := by fun_prop
  have hn := hlenA.comp hadj
  have hR := computableInPolyTime_algRoundCount.comp hinst
  have hb := computableInPolyTime_algCoinBits.comp hinst
  have htabs := computableInPolyTime_allBfLayers.comp (hadj.prod hh)
  have hpar := htabs.prod (hn.prod (hr.prod hb))
  have hwidth := ComputableInPolyTime.unary_mul' hn hb
  have hlist : ComputableInPolyTime
      (fun p : LCMSTInstance × List Bool =>
        BitString.listRows (algRoundCount p.1) (p.1.adj.length * algCoinBits p.1) p.2)
      encIn (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hR hwidth (ComputableInPolyTime.snd _ _)
  have hinit : ComputableInPolyTime
      (fun p : LCMSTInstance × List Bool =>
        (initBoolMat p.1.adj.length, initActiveBits p.1.adj.length))
      encIn encDetState :=
    (computableInPolyTime_initBoolMat.comp hn).prod (computableInPolyTime_initActiveBits.comp hn)
  let B : (LCMSTInstance × List Bool) → ℕ :=
    fun p => 2 * ((encIn p).length * (6 * (encIn p).length + 1)) + 1 + 3 * (encIn p).length
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact (((PolyBounded.const 2).mul
      (PolyBounded.self.mul (((PolyBounded.const 6).mul .self).add (.const 1)))).add (.const 1)).add
      ((PolyBounded.const 3).mul .self)
  refine ComputableInPolyTime.foldlWith (step := algStarsRoundStepDet)
    hpar hlist hinit computableInPolyTime_algStarsRoundStepDet hB ?_
  intro p i _
  have hn_le : p.1.adj.length ≤ (encIn p).length :=
    (length_le_length_encList _ _).trans
      ((length_encWeightMat_le_encLCMSTInstance p.1).trans (length_le_encPair_left _ _ _))
  set par := (allBfLayers p.1.adj p.1.hopBound, (p.1.adj.length, (p.1.root, algCoinBits p.1)))
  have hshape : ∀ (xs : List (List Bool)) (acc : List (List Bool) × List Bool),
      acc.1.length = p.1.adj.length →
      (∀ row ∈ acc.1, row.length = p.1.adj.length) →
      acc.2.length = p.1.adj.length →
      let res := xs.foldl (algStarsRoundStepDet par) acc
      res.1.length = p.1.adj.length ∧ (∀ row ∈ res.1, row.length = p.1.adj.length) ∧
        res.2.length = p.1.adj.length := by
    intro xs
    induction xs with
    | nil => intro acc h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons rt rest ih =>
      intro acc _ _ _
      simp only [List.foldl_cons]
      have hs := algStarsRoundStepDet_shape par acc rt
      exact ih _ hs.1 hs.2.1 hs.2.2
  have hinit_sq : ∀ row ∈ initBoolMat p.1.adj.length, row.length = p.1.adj.length := by
    intro row hrow
    simp only [initBoolMat, List.mem_map, List.mem_range] at hrow
    obtain ⟨_, _, rfl⟩ := hrow; simp
  obtain ⟨h1, h2, h3⟩ := hshape
    ((BitString.listRows (algRoundCount p.1) (p.1.adj.length * algCoinBits p.1) p.2).take i)
    (initBoolMat p.1.adj.length, initActiveBits p.1.adj.length)
    (by simp [initBoolMat]) hinit_sq (by simp [initActiveBits])
  have hm_le := (length_encBoolMat_of_sq _ _ h1 h2).trans
    (Nat.mul_le_mul hn_le (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hn_le) 1))
  have ha_le : (encList encBool (((BitString.listRows (algRoundCount p.1)
      (p.1.adj.length * algCoinBits p.1) p.2).take i).foldl (algStarsRoundStepDet par)
      (initBoolMat p.1.adj.length, initActiveBits p.1.adj.length)).2).length ≤
      3 * (encIn p).length := by
    have h0 := length_encList_le encBool
      (((BitString.listRows (algRoundCount p.1)
        (p.1.adj.length * algCoinBits p.1) p.2).take i).foldl
        (algStarsRoundStepDet par)
        (initBoolMat p.1.adj.length, initActiveBits p.1.adj.length)).2
      (b := 1) (fun b _ => by change [b].length ≤ 1; simp)
    rw [h3] at h0
    omega
  simp only [encDetState, length_encPair, B]
  omega

private lemma computableInPolyTime_allDeactivatedDet :
    ComputableInPolyTime (fun p : ℕ × List Bool => allDeactivatedDet p.1 p.2)
      (encPair encUnary (encList encBool)) encBool := by
  unfold allDeactivatedDet
  have hlenB : ComputableInPolyTime (List.length (α := Bool)) (encList encBool) encUnary := by
    fun_prop
  have hrange := ComputableInPolyTime.unary_range'
    (hlenB.comp (ComputableInPolyTime.snd encUnary (encList encBool)))
  refine ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hrange ?_)
  let encP := encPair encUnary (encList encBool)
  have hbit := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.snd encUnary (encList encBool)).comp
      (ComputableInPolyTime.fst encP encUnary))
    (ComputableInPolyTime.snd encP encUnary) false
  have hne : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2 != q.1.1)
      (encPair encP encUnary) encBool := by
    have h := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encP encUnary)
        ((ComputableInPolyTime.fst encUnary (encList encBool)).comp
          (ComputableInPolyTime.fst encP encUnary)))
    convert h using 1
    funext q; rfl
  exact ComputableInPolyTime.bool_and.comp (hbit.prod hne)

private lemma computableInPolyTime_algStarsCoinBudget :
    ComputableInPolyTime algStarsCoinBudget encLCMSTInstance encUnary := by
  unfold algStarsCoinBudget
  have hlenA : ComputableInPolyTime (List.length (α := List (Option ℕ)))
      encWeightMat encUnary := by fun_prop
  exact ComputableInPolyTime.unary_mul' computableInPolyTime_algRoundCount
    (ComputableInPolyTime.unary_mul' (hlenA.comp computableInPolyTime_lcmst_adj)
      computableInPolyTime_algCoinBits)

/-- Strict Multi-Tape PTM certificate for `algStarsRunPPT`. -/
theorem isPPTOn_algStarsRunPPT :
    IsPPTOn encLCMSTInstance (encPair encBoolMat encBool) algStarsRunPPT := by
  unfold algStarsRunPPT
  have hdet : ComputableInPolyTime (fun p : LCMSTInstance × List Bool => algStarsRunDet p.1 p.2)
      (encPair encLCMSTInstance encBits) (encPair encBoolMat encBool) := by
    unfold algStarsRunDet
    have hr := computableInPolyTime_lcmst_root.comp
      (ComputableInPolyTime.fst encLCMSTInstance encBits)
    have hmat := (ComputableInPolyTime.fst encBoolMat (encList encBool)).comp
      computableInPolyTime_algStarsRoundsDet
    have hact := (ComputableInPolyTime.snd encBoolMat (encList encBool)).comp
      computableInPolyTime_algStarsRoundsDet
    exact (computableInPolyTime_bfsTreeMat.comp (hmat.prod hr)).prod
      (computableInPolyTime_allDeactivatedDet.comp (hr.prod hact))
  exact IsPPTOn.of_seeded computableInPolyTime_algStarsCoinBudget hdet

/-- Strict Multi-Tape PTM certificate for `algStarsPPT` (Theorem 3.1). -/
theorem isPPTOn_algStarsPPT :
    IsPPTOn encLCMSTInstance encBoolMat algStarsPPT :=
  isPPTOn_algStarsRunPPT.map (ComputableInPolyTime.fst encBoolMat encBool)

/-! ### Exact Distributional Equivalence with `algStarsWithPMF` -/

private lemma eval_all_id_uniformList (b : ℕ) :
    (BitString.uniformList b).map (fun w => w.all id) =
      bernoulliPMF (dyadicProb b) (dyadicProb_le_one b) := by
  ext x
  have htrue : ((BitString.uniformList b).map (fun w => w.all id)) true =
      (dyadicProb b : ℝ≥0∞) := by
    rw [BitString.uniformList, PMF.map_comp, PMF.map_apply]
    have huniq : ∀ v : BitString b, (List.ofFn v).all id = true ↔ v = fun _ => true := by
      intro v
      simp only [List.all_eq_true, id_eq, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      constructor
      · intro h; funext i; exact h i
      · rintro rfl i; rfl
    rw [tsum_eq_single (fun _ : Fin b => true)]
    · rw [ite_eq_left (by simp only [Function.comp_def, (huniq _).mpr rfl]),
        PMF.uniformOfFintype_apply]
      have hdp : ((dyadicProb b : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
        have hcoe : (dyadicProb b : ℝ) = ((2 : ℝ) ^ b)⁻¹ := by
          rw [dyadicProb_coe, one_div, inv_pow]
        have hnn : dyadicProb b = ((2 : ℝ≥0) ^ b)⁻¹ := by
          apply NNReal.coe_injective
          simpa using hcoe
        rw [hnn, ENNReal.coe_inv (by positivity)]
        simp
      rw [hdp]
      simp [Fintype.card_bool, Fintype.card_fin]
    · intro v hv
      rw [ite_eq_right]
      intro heq
      exact hv ((huniq v).mp heq.symm)
  cases x with
  | true =>
    rw [htrue, bernoulliPMF_true]
  | false =>
    have h1 := PMF.tsum_coe ((BitString.uniformList b).map (fun w => w.all id))
    have h2 := PMF.tsum_coe (bernoulliPMF (dyadicProb b) (dyadicProb_le_one b))
    rw [tsum_bool] at h1 h2
    rw [htrue] at h1
    rw [bernoulliPMF_true] at h2
    exact (ENNReal.add_left_inj ENNReal.coe_ne_top).mp (h1.trans h2.symm)

private lemma eval_sampleActiveDet {n b : ℕ} (r : Fin n) (activeBits : List Bool)
    (hr_act : activeBits.getD r.val false = true) :
    (BitString.uniformList (n * b)).map
        (fun rTape => decodeActive n (sampleActiveDet n r.val b activeBits rTape)) =
      sampleActivePMF r (dyadicProb b) (dyadicProb_le_one b) (decodeActive n activeBits) := by
  have h1 : (BitString.uniformList (n * b)).map
        (fun rTape => decodeActive n (sampleActiveDet n r.val b activeBits rTape)) =
      ((BitString.uniformList (n * b)).map (BitString.listRows n b)).map
        (fun rows => Finset.univ.filter fun v : Fin n =>
          (activeBits.getD v.val false && ((v.val == r.val) || (rows.getD v.val []).all id)) =
            true) := by
    rw [PMF.map_comp]
    congr 1 with rTape : 1
    ext v
    simp only [Function.comp_def, mem_decodeActive_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, sampleActiveDet, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.isLt, Option.map_some, Option.getD_some]
  rw [h1, BitString.uniformList_listRows, PMF.map_comp, ← Cslib.Probability.PMF.pi_uniformOfFintype]
  have h2 : ((fun rows : List (List Bool) =>
        Finset.univ.filter fun v : Fin n =>
          (activeBits.getD v.val false && ((v.val == r.val) || (rows.getD v.val []).all id)) =
            true) ∘
        fun rows : Fin n → BitString b => List.ofFn fun i : Fin n => List.ofFn (rows i)) =
      (fun coins : Fin n → Bool =>
          insert r ((decodeActive n activeBits).filter fun v => coins v = true)) ∘
        (fun rows : Fin n → BitString b => fun v : Fin n => (List.ofFn (rows v)).all id) := by
    funext rows
    ext v
    simp only [Function.comp_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_decodeActive_iff, List.getD_eq_getElem?_getD, List.getElem?_ofFn, v.isLt, ↓reduceDIte,
      Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hact, heq | hall⟩
      · left; exact Fin.ext heq
      · right; exact ⟨hact, hall⟩
    · rintro (rfl | ⟨hact, hall⟩)
      · exact ⟨hr_act, Or.inl rfl⟩
      · exact ⟨hact, Or.inr hall⟩
  rw [h2, ← PMF.map_comp,
    ← Cslib.Probability.PMF.pi_map (f := fun (_ : Fin n) (row : BitString b) =>
      (List.ofFn row).all id),
    sampleActivePMF_eq_map]
  congr 1
  congr 1
  funext v
  have := eval_all_id_uniformList b
  simpa [BitString.uniformList, PMF.map_comp, Function.comp_def] using this

private lemma decodeRoundState_algStarsRoundStepDet {inst : LCMSTInstance} (hv : inst.Valid)
    (st : List (List Bool) × List Bool)
    (hmat_symm : ∀ x y : Fin inst.adj.length,
      (st.1.getD x.val []).getD y.val false = (st.1.getD y.val []).getD x.val false)
    (hr_act : st.2.getD inst.root false = true)
    (rTape : List Bool) :
    let par :=
      (allBfLayers inst.adj inst.hopBound, (inst.adj.length, (inst.root, algCoinBits inst)))
    let sampled := sampleActiveDet inst.adj.length inst.root (algCoinBits inst) st.2 rTape
    decodeRoundState inst.adj.length (algStarsRoundStepDet par st rTape) =
      ⟨mergeStepWith (detPathGraph inst) (detNearest inst)
          (decodeAdjGraph inst.adj.length st.1)
          (decodeActive inst.adj.length st.2)
          (decodeActive inst.adj.length sampled),
        decodeActive inst.adj.length sampled⟩ := by
  intro par sampled
  set n := inst.adj.length
  set r : Fin n := ⟨inst.root, hv.root_lt⟩
  set tables := allBfLayers inst.adj inst.hopBound
  have hsamp_len : sampled.length = n := by simp [sampled, sampleActiveDet, n]
  have hr_samp : r ∈ decodeActive n sampled := by
    rw [mem_decodeActive_iff]
    simp only [sampled, sampleActiveDet, r]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv.root_lt]
    simpa using hr_act
  have hsamp_ne : (decodeActive n sampled).Nonempty := ⟨r, hr_samp⟩
  have htab_u : ∀ u : Fin n, tables.getD u.val [] = bfLayers inst.adj inst.hopBound u.val := by
    intro u
    rw [show tables = (List.range n).map (bfLayers inst.adj inst.hopBound) from allBfLayers_eq _ _]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt,
      Option.map_some, Option.getD_some]
  cases hst : algStarsRoundStepDet par st rTape with
  | mk mat' bits' =>
    have hbits' : bits' = sampled := by
      have := congrArg Prod.snd hst
      simpa [algStarsRoundStepDet, par, sampled] using this.symm
    have hmat' : mat' =
        addEdgesToMat n st.1 (roundNewEdgesDet tables n inst.root st.2 sampled) := by
      have := congrArg Prod.fst hst
      simpa [algStarsRoundStepDet, par, sampled, tables, n] using this.symm
    ext : 1
    · rw [decodeRoundState_subgraph, hmat']
      ext x y
      rw [decodeAdjGraph_adj_iff, mergeStepWith_adj_iff]
      have hget : ∀ a b : Fin n,
          ((addEdgesToMat n st.1 (roundNewEdgesDet tables n inst.root st.2 sampled)).getD a.val
            []).getD b.val false =
          ((st.1.getD a.val []).getD b.val false ||
            ((a.val != b.val) && (roundNewEdgesDet tables n inst.root st.2 sampled).any fun e =>
              (e.1 == a.val && e.2 == b.val) || (e.1 == b.val && e.2 == a.val))) := by
        intro a b
        simp only [addEdgesToMat, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range a.isLt, List.getElem?_range b.isLt, Option.map_some, Option.getD_some]
      rw [hget x y, hget y x]
      have hsym_e :
          ((roundNewEdgesDet tables n inst.root st.2 sampled).any fun e =>
            (e.1 == x.val && e.2 == y.val) || (e.1 == y.val && e.2 == x.val)) =
          ((roundNewEdgesDet tables n inst.root st.2 sampled).any fun e =>
            (e.1 == y.val && e.2 == x.val) || (e.1 == x.val && e.2 == y.val)) := by
        congr 1; funext e; exact Bool.or_comm _ _
      rw [← hsym_e, hmat_symm y x]
      have hmem_any :
          ((roundNewEdgesDet tables n inst.root st.2 sampled).any fun e =>
            (e.1 == x.val && e.2 == y.val) || (e.1 == y.val && e.2 == x.val)) = true ↔
          ∃ u ∈ decodeActive n st.2 \ decodeActive n sampled,
            (x.val, y.val) ∈
                bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val)
                  (detNearest inst (decodeActive n sampled) u).val ∨
              (y.val, x.val) ∈
                bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val)
                  (detNearest inst (decodeActive n sampled) u).val := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨e, he_mem, he_ok⟩
          simp only [roundNewEdgesDet, List.mem_flatten, List.mem_map, List.mem_range] at he_mem
          obtain ⟨l, ⟨u, hu_lt, rfl⟩, he_in⟩ := he_mem
          let uF : Fin n := ⟨u, hu_lt⟩
          by_cases hcond : (st.2.getD u false && !(sampled.getD u false)) = true
          · rw [ite_eq_left hcond] at he_in
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            have hu_diff : uF ∈ decodeActive n st.2 \ decodeActive n sampled := by
              rw [Finset.mem_sdiff, mem_decodeActive_iff, mem_decodeActive_iff]
              exact ⟨hcond.1, by rw [show uF.val = u from rfl, hcond.2]; decide⟩
            rw [htab_u uF, detNearestRaw_eq_detNearest hv sampled hsamp_len uF hsamp_ne] at he_in
            refine ⟨uF, hu_diff, ?_⟩
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_ok
            rcases he_ok with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rwa [← h1, ← h2]
            · right; rwa [← h1, ← h2]
          · rw [ite_eq_right hcond] at he_in; cases he_in
        · rintro ⟨uF, hu_diff, hor⟩
          rw [Finset.mem_sdiff, mem_decodeActive_iff, mem_decodeActive_iff] at hu_diff
          have hcond : (st.2.getD uF.val false && !(sampled.getD uF.val false)) = true := by
            simp only [Bool.and_eq_true, Bool.not_eq_true']
            refine ⟨hu_diff.1, ?_⟩
            cases h : sampled.getD uF.val false with
            | false => rfl
            | true => exact (hu_diff.2 h).elim
          have hnear_eq := detNearestRaw_eq_detNearest hv sampled hsamp_len uF hsamp_ne
          rcases hor with h1 | h2
          · refine ⟨(x.val, y.val), ?_, by simp⟩
            simp only [roundNewEdgesDet, List.mem_flatten, List.mem_map, List.mem_range]
            refine ⟨_, ⟨uF.val, uF.isLt, rfl⟩, ?_⟩
            rwa [ite_eq_left hcond, htab_u uF, hnear_eq]
          · refine ⟨(y.val, x.val), ?_, by simp⟩
            simp only [roundNewEdgesDet, List.mem_flatten, List.mem_map, List.mem_range]
            refine ⟨_, ⟨uF.val, uF.isLt, rfl⟩, ?_⟩
            rwa [ite_eq_left hcond, htab_u uF, hnear_eq]
      constructor
      · rintro ⟨hne, h1, _⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        rcases h1 with hold | ⟨_, hany⟩
        · left
          exact (decodeAdjGraph_adj_iff n st.1 x y).mpr ⟨hne, hold, hmat_symm x y ▸ hold⟩
        · right
          obtain ⟨uF, hu_diff, hor⟩ := hmem_any.mp hany
          refine ⟨uF, hu_diff, ?_⟩
          rw [detPathGraph_eq, edgeListGraph_adj_iff]
          exact ⟨hne, hor⟩
      · intro h
        rcases h with hold | ⟨uF, hu_diff, hadj⟩
        · rw [decodeAdjGraph_adj_iff] at hold
          refine ⟨hold.1, ?_, ?_⟩ <;> (rw [hold.2.1]; rfl)
        · rw [detPathGraph_eq, edgeListGraph_adj_iff] at hadj
          have hany := hmem_any.mpr ⟨uF, hu_diff, hadj.2⟩
          refine ⟨hadj.1, ?_, ?_⟩ <;>
            simp [hany, Fin.val_ne_of_ne hadj.1, Fin.val_ne_of_ne hadj.1.symm]
    · rw [decodeRoundState_active, hbits']

private lemma addEdgesToMat_symm (n : ℕ) (mat : List (List Bool)) (edges : List (ℕ × ℕ))
    (hsym : ∀ x y : Fin n, (mat.getD x.val []).getD y.val false =
      (mat.getD y.val []).getD x.val false) :
    ∀ x y : Fin n,
      ((addEdgesToMat n mat edges).getD x.val []).getD y.val false =
        ((addEdgesToMat n mat edges).getD y.val []).getD x.val false := by
  intro x y
  have hs := hsym x y
  simp only [List.getD_eq_getElem?_getD] at hs
  simp only [addEdgesToMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range x.isLt, List.getElem?_range y.isLt, Option.map_some, Option.getD_some]
  rw [hs]
  have hne : (x.val != y.val) = (y.val != x.val) :=
    Bool.eq_iff_iff.mpr (by simp [ne_comm])
  rw [hne]
  congr 2
  congr 1; funext e; exact Bool.or_comm _ _

/-- Exact distributional equivalence of the multi-round deterministic evaluator with
`algStarsRoundsWithPMF`. -/
lemma eval_algStarsRoundsDet_map_decode {inst : LCMSTInstance} (hv : inst.Valid) :
    ((BitString.uniformList (algStarsCoinBudget inst)).map (algStarsRoundsDet inst)).map
        (decodeRoundState inst.adj.length) =
      algStarsRoundsWithPMF (detPathGraph inst) (detNearest inst) ⟨inst.root, hv.root_lt⟩
        (dyadicProb (algCoinBits inst)) (dyadicProb_le_one (algCoinBits inst))
        (algRoundCount inst) := by
  set n := inst.adj.length
  set b := algCoinBits inst
  set r : Fin n := ⟨inst.root, hv.root_lt⟩
  set par := (allBfLayers inst.adj inst.hopBound, (n, (inst.root, b)))
  set st0 := (initBoolMat n, initActiveBits n)
  have hinv_init :
      (∀ x y : Fin n, (st0.1.getD x.val []).getD y.val false =
        (st0.1.getD y.val []).getD x.val false) ∧
      st0.2.getD r.val false = true := by
    refine ⟨fun x y => ?_, ?_⟩
    · simp only [st0, initBoolMat, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, List.getElem?_range y.isLt, Option.map_some, Option.getD_some]
    · simp only [st0, initActiveBits, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range r.isLt, Option.map_some, Option.getD_some]
  have hinv_step : ∀ st rTape,
      (∀ x y : Fin n, (st.1.getD x.val []).getD y.val false =
        (st.1.getD y.val []).getD x.val false) ∧ st.2.getD r.val false = true →
      let st' := algStarsRoundStepDet par st rTape
      (∀ x y : Fin n, (st'.1.getD x.val []).getD y.val false =
        (st'.1.getD y.val []).getD x.val false) ∧ st'.2.getD r.val false = true := by
    intro st rTape ⟨hsym, hract⟩
    refine ⟨addEdgesToMat_symm n st.1 _ hsym, ?_⟩
    simp only [algStarsRoundStepDet, sampleActiveDet, par, r]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv.root_lt]
    simpa [r] using hract
  have hfold_inv : ∀ (rts : List (List Bool)),
      let res := rts.foldl (algStarsRoundStepDet par) st0
      (∀ x y : Fin n, (res.1.getD x.val []).getD y.val false =
        (res.1.getD y.val []).getD x.val false) ∧ res.2.getD r.val false = true := by
    suffices ∀ (rts : List (List Bool)) (acc : List (List Bool) × List Bool),
        ((∀ x y : Fin n, (acc.1.getD x.val []).getD y.val false =
          (acc.1.getD y.val []).getD x.val false) ∧ acc.2.getD r.val false = true) →
        let res := rts.foldl (algStarsRoundStepDet par) acc
        (∀ x y : Fin n, (res.1.getD x.val []).getD y.val false =
          (res.1.getD y.val []).getD x.val false) ∧ res.2.getD r.val false = true by
      intro rts; exact this rts st0 hinv_init
    intro rts
    induction rts with
    | nil => intro acc h; exact h
    | cons rt rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (hinv_step acc rt h)
  suffices ∀ k : ℕ,
      ((BitString.uniformList (k * (n * b))).map (fun tape =>
        (BitString.listRows k (n * b) tape).foldl (algStarsRoundStepDet par) st0)).map
          (decodeRoundState n) =
        algStarsRoundsWithPMF (detPathGraph inst) (detNearest inst) r
          (dyadicProb b) (dyadicProb_le_one b) k by
    exact this (algRoundCount inst)
  intro k
  induction k with
  | zero =>
    rw [PMF.map_comp]
    simp only [Nat.zero_mul, BitString.listRows, List.range_zero, List.map_nil, List.foldl_nil,
      Function.comp_def, algStarsRoundsWithPMF_zero]
    change (BitString.uniformList 0).map (Function.const _ (decodeRoundState n st0)) = _
    rw [PMF.map_const]
    congr 1
    ext : 1
    · rw [decodeRoundState_subgraph]
      ext x y
      simp only [decodeAdjGraph_adj_iff, SimpleGraph.bot_adj, iff_false, not_and, st0, initBoolMat,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.isLt,
        List.getElem?_range y.isLt, Option.map_some, Option.getD_some]
      intro _ h1 _
      cases h1
    · rw [decodeRoundState_active]
      ext v
      simp only [mem_decodeActive_iff, Finset.mem_univ, st0, initActiveBits,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt,
        Option.map_some, Option.getD_some]
  | succ k ih =>
    have hmul : (k + 1) * (n * b) = k * (n * b) + n * b := by ring
    rw [hmul, BitString.uniformList_add, PMF.map_bind, PMF.map_bind, algStarsRoundsWithPMF_succ,
      ← ih, PMF.bind_map, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun front hfront_supp => ?_
    have hfront : front.length = k * (n * b) :=
      BitString.length_of_mem_support_uniformList hfront_supp
    rw [PMF.map_comp, PMF.map_comp]
    have hcongr : (BitString.uniformList (n * b)).map
          ((decodeRoundState n ∘ fun tape =>
              (BitString.listRows (k + 1) (n * b) tape).foldl (algStarsRoundStepDet par) st0) ∘
            (front ++ ·)) =
        (BitString.uniformList (n * b)).map (fun back =>
          let prevSt := (BitString.listRows k (n * b) front).foldl (algStarsRoundStepDet par) st0
          let sampled := sampleActiveDet n r.val b prevSt.2 back
          ⟨mergeStepWith (detPathGraph inst) (detNearest inst)
              (decodeAdjGraph n prevSt.1) (decodeActive n prevSt.2) (decodeActive n sampled),
            decodeActive n sampled⟩) := by
      apply Cslib.Probability.PMF.map_congr_on_support
      intro back hback
      have hbl := BitString.length_of_mem_support_uniformList hback
      have hrows : BitString.listRows (k + 1) (n * b) (front ++ back) =
          BitString.listRows k (n * b) front ++ [back] := by
        apply List.ext_getElem (by simp [BitString.length_listRows])
        intro i hi _
        rw [BitString.length_listRows] at hi
        simp only [BitString.listRows, List.getElem_map, List.getElem_range]
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik])]
          simp only [BitString.listRow, List.getElem_map, List.getElem_range]
          have hle_drop : n * b ≤ (front.drop (i * (n * b))).length := by
            rw [List.length_drop, hfront]
            have h1 : (i + 1) * (n * b) ≤ k * (n * b) := Nat.mul_le_mul_right _ hik
            rw [Nat.add_mul, one_mul] at h1
            omega
          have hdrop : (front ++ back).drop (i * (n * b)) =
              front.drop (i * (n * b)) ++ back :=
            List.drop_append_of_le_length (by rw [hfront]; exact Nat.mul_le_mul_right _ hik.le)
          rw [hdrop, List.append_assoc, List.take_append_of_le_length hle_drop,
            List.take_append_of_le_length hle_drop]
        · have hik_eq : i = k := by omega
          subst hik_eq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero,
            BitString.listRow]
          rw [List.drop_append_of_le_length (by omega),
            List.drop_eq_nil_of_le (by omega), List.nil_append,
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp only [Function.comp_def, hrows, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prevSt := (BitString.listRows k (n * b) front).foldl (algStarsRoundStepDet par) st0
      obtain ⟨hsym, hract⟩ := hfold_inv (BitString.listRows k (n * b) front)
      exact decodeRoundState_algStarsRoundStepDet hv prevSt hsym hract back
    rw [hcongr]
    set prevSt := (BitString.listRows k (n * b) front).foldl (algStarsRoundStepDet par) st0
    obtain ⟨_, hract⟩ := hfold_inv (BitString.listRows k (n * b) front)
    simp only [Function.comp_def, algStarsRoundWithPMF_eq_map, decodeRoundState_subgraph,
      decodeRoundState_active]
    rw [← eval_sampleActiveDet r prevSt.2 hract, PMF.map_comp]
    rfl

/-! ### Deterministic BFS Bridge and Single-Run Support Invariants -/

private noncomputable def encodeAdjGraph (n : ℕ) (H : SimpleGraph (Fin n)) : List (List Bool) := by
  classical
  exact (List.range n).map fun u =>
    (List.range n).map fun v =>
      if hu : u < n then if hv : v < n then decide (H.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false else false

private lemma decodeAdjGraph_encodeAdjGraph (n : ℕ) (H : SimpleGraph (Fin n)) :
    decodeAdjGraph n (encodeAdjGraph n H) = H := by
  classical
  ext u v
  rw [decodeAdjGraph_adj_iff]
  have hget : ∀ a b : Fin n,
      ((encodeAdjGraph n H).getD a.val []).getD b.val false = decide (H.Adj a b) := by
    intro a b
    simp only [encodeAdjGraph, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range a.isLt, List.getElem?_range b.isLt, Option.map_some, Option.getD_some,
      a.isLt, b.isLt, ↓reduceDIte]
  rw [hget u v, hget v u]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.2.1, fun h => ⟨h.ne, h, h.symm⟩⟩

/-- Canonical graph-level BFS tree operator matching `bfsTreeMat` after adjacency decoding. -/
noncomputable def detBfsTree (n : ℕ) (r : Fin n) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) :=
  decodeAdjGraph n (bfsTreeMat (encodeAdjGraph n H) r.val)

lemma detBfsTree_le (n : ℕ) (r : Fin n) (H : SimpleGraph (Fin n)) :
    detBfsTree n r H ≤ H := by
  have hlen : (encodeAdjGraph n H).length = n := by simp [encodeAdjGraph]
  have h1 := bfsTreeMat_le (encodeAdjGraph n H) ⟨r.val, hlen.symm ▸ r.isLt⟩
  rw [detBfsTree]
  intro u v huv
  have hdec := decodeAdjGraph_encodeAdjGraph n H
  rw [← hdec]
  have hcast : ∀ m : List (List Bool),
      (decodeAdjGraph n m).Adj u v ↔
        (decodeAdjGraph (encodeAdjGraph n H).length m).Adj
          ⟨u.val, hlen.symm ▸ u.isLt⟩ ⟨v.val, hlen.symm ▸ v.isLt⟩ := by
    intro m; simp [decodeAdjGraph_adj_iff, Fin.ext_iff]
  exact (hcast _).mpr (h1 ((hcast _).mp huv))

lemma isBFSTree_detBfsTree (n : ℕ) (r : Fin n) (H : SimpleGraph (Fin n))
    (hconn : H.Connected) : H.IsBFSTree (detBfsTree n r H) r := by
  have hlen : (encodeAdjGraph n H).length = n := by simp [encodeAdjGraph]
  have hdec := decodeAdjGraph_encodeAdjGraph n H
  have h1 := isBFSTree_bfsTreeMat (encodeAdjGraph n H) ⟨r.val, hlen.symm ▸ r.isLt⟩
  unfold detBfsTree
  revert h1 hdec
  generalize encodeAdjGraph n H = mat at hlen ⊢
  subst hlen
  intro hdec h1
  simpa [hdec] using h1 (hdec.symm ▸ hconn)

/-- Exact distributional equivalence between `algStarsPPT` (decoded) and `algStarsWithPMF`. -/
lemma eval_algStarsPPT_map_decode {inst : LCMSTInstance} (hv : inst.Valid) :
    (ProbComp.eval (algStarsPPT inst)).map (decodeAdjGraph inst.adj.length) =
      algStarsWithPMF (detPathGraph inst) (detNearest inst)
        (detBfsTree inst.adj.length ⟨inst.root, hv.root_lt⟩)
        ⟨inst.root, hv.root_lt⟩ (dyadicProb (algCoinBits inst))
        (dyadicProb_le_one (algCoinBits inst)) (algRoundCount inst) := by
  set n := inst.adj.length
  rw [algStarsPPT, algStarsRunPPT, ProbComp.eval_map, ProbComp.eval_map, BitString.eval_sampleList,
    PMF.map_comp, PMF.map_comp, algStarsWithPMF_eq_map, ← eval_algStarsRoundsDet_map_decode hv,
    PMF.map_comp, PMF.map_comp]
  congr 1 with tape : 1
  simp only [Function.comp_def, algStarsRunDet, decodeRoundState_subgraph, detBfsTree]
  congr 1
  exact bfsTreeMat_congr_decode n (algStarsRoundsDet inst tape).1
    (encodeAdjGraph n (decodeAdjGraph n (algStarsRoundsDet inst tape).1)) inst.root
    (algStarsRoundsDet_shape inst tape).1 (by simp [encodeAdjGraph])
    (decodeAdjGraph_encodeAdjGraph n _).symm

/-- Every supported run of `algStarsRunPPT` whose deactivation flag is `true` decodes to a
spanning tree of `inst.graph` with diameter at most `2 * algRoundCount inst * inst.hopBound`. -/
lemma algStarsRunPPT_support_feasible {inst : LCMSTInstance} (hv : inst.Valid)
    {run : List (List Bool) × Bool}
    (hrun : run ∈ (ProbComp.eval (algStarsRunPPT inst)).support) (hflag : run.2 = true) :
    inst.graph.IsSpanningTree (decodeAdjGraph inst.adj.length run.1) ∧
      (decodeAdjGraph inst.adj.length run.1).diam ≤ 2 * algRoundCount inst * inst.hopBound := by
  set n := inst.adj.length
  set r : Fin n := ⟨inst.root, hv.root_lt⟩
  set p := dyadicProb (algCoinBits inst)
  set R := algRoundCount inst
  rw [algStarsRunPPT, ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff]
    at hrun
  obtain ⟨tape, htape, rfl⟩ := hrun
  set st := algStarsRoundsDet inst tape
  have hst_supp : decodeRoundState n st ∈
      (algStarsRoundsWithPMF (detPathGraph inst) (detNearest inst) r p
        (dyadicProb_le_one _) R).support := by
    rw [← eval_algStarsRoundsDet_map_decode hv, PMF.mem_support_map_iff]
    exact ⟨st, (PMF.mem_support_map_iff (p := BitString.uniformList (algStarsCoinBudget inst))
      (f := algStarsRoundsDet inst) (b := st)).mpr ⟨tape, htape, rfl⟩, rfl⟩
  obtain ⟨hr_in, hsub_G, hdist⟩ := roundState_invariant_with
    (detPathGraph_le hv) (detPathGraph_edist_le hv) (detNearest_mem hv)
    r p (dyadicProb_le_one _) R (decodeRoundState n st) hst_supp
  obtain ⟨hmat_len, hst_len⟩ := algStarsRoundsDet_shape inst tape
  have hact_eq : (decodeRoundState n st).active = {r} := by
    ext v
    simp only [Finset.mem_singleton, decodeRoundState_active, mem_decodeActive_iff]
    constructor
    · intro hv_bit
      simp only [algStarsRunDet, allDeactivatedDet, Bool.not_eq_true', List.any_eq_false,
        List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at hflag
      have hnot := hflag v.val (by omega) hv_bit
      exact Fin.ext (not_not.mp hnot)
    · rintro rfl
      rw [decodeRoundState_active] at hr_in
      exact (mem_decodeActive_iff n st.2 r).mp hr_in
  have hconn : (decodeAdjGraph n st.1).Connected := by
    have : Nonempty (Fin n) := ⟨r⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hru : ∀ w : Fin n, (decodeAdjGraph n st.1).Reachable r w := by
      intro w
      obtain ⟨s, hs, hdw⟩ := hdist w
      rw [hact_eq, Finset.mem_singleton] at hs
      subst hs
      rw [decodeRoundState_subgraph, SimpleGraph.edist_comm] at hdw
      exact SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdw)
    exact (hru u).symm.trans (hru v)
  have hbfs : (decodeRoundState n st).subgraph.IsBFSTree
      (decodeAdjGraph n (bfsTreeMat st.1 inst.root)) r := by
    rw [decodeRoundState_subgraph]
    have h1 := isBFSTree_detBfsTree n r (decodeAdjGraph n st.1) hconn
    unfold detBfsTree at h1
    have hcongr := bfsTreeMat_congr_decode n st.1
      (encodeAdjGraph n (decodeAdjGraph n st.1)) inst.root hmat_len (by simp [encodeAdjGraph])
      (decodeAdjGraph_encodeAdjGraph n _).symm
    change (decodeAdjGraph n st.1).IsBFSTree
      (decodeAdjGraph n (bfsTreeMat (encodeAdjGraph n (decodeAdjGraph n st.1)) inst.root)) r at h1
    rwa [← hcongr] at h1
  have hok := isSpanningTree_and_ediam_of_active_eq_singleton hsub_G hdist hact_eq hbfs
  exact ⟨hok.1, hok.2.2⟩

/-- Deactivation failure probability of `algStarsRunPPT` is bounded by `algStarsRoundsWithPMF`. -/
lemma prob_algStarsRunPPT_not_deactivated_le {inst : LCMSTInstance} (hv : inst.Valid) :
    (ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure {run | run.2 = false} ≤
      (algStarsRoundsWithPMF (detPathGraph inst) (detNearest inst) ⟨inst.root, hv.root_lt⟩
        (dyadicProb (algCoinBits inst)) (dyadicProb_le_one (algCoinBits inst))
        (algRoundCount inst)).toOuterMeasure {st | st.active ≠ {⟨inst.root, hv.root_lt⟩}} := by
  set n := inst.adj.length
  set r : Fin n := ⟨inst.root, hv.root_lt⟩
  rw [← eval_algStarsRoundsDet_map_decode hv, algStarsRunPPT, ProbComp.eval_map,
    BitString.eval_sampleList, PMF.toOuterMeasure_map_apply, PMF.map_comp,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun tape => ?_
  by_cases hmem : tape ∈ (fun tape => algStarsRunDet inst tape) ⁻¹' {run | run.2 = false}
  · have hne : tape ∈ (decodeRoundState n ∘ algStarsRoundsDet inst) ⁻¹' {st | st.active ≠ {r}} := by
      intro heq
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, algStarsRunDet] at hmem
      have hlen := (algStarsRoundsDet_shape inst tape).2
      have hall : allDeactivatedDet inst.root (algStarsRoundsDet inst tape).2 = true := by
        unfold allDeactivatedDet
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
          bne_iff_ne, ne_eq, not_and]
        intro v hv_lt hbit hne_v
        have hv_mem : (⟨v, by omega⟩ : Fin n) ∈
            (decodeRoundState n (algStarsRoundsDet inst tape)).active := by
          rw [decodeRoundState_active, mem_decodeActive_iff]; exact hbit
        dsimp only [Function.comp_def] at heq
        rw [heq, Finset.mem_singleton] at hv_mem
        exact hne_v (congrArg Fin.val hv_mem)
      rw [hall] at hmem; cases hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hne]
  · rw [Set.indicator_of_notMem hmem]; exact zero_le

end Papers.arxiv_2410_08170
