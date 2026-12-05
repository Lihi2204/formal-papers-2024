module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.SabanSethuraman
public import Papers.arxiv_2405_14316.Section3Reduction
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Unconditional `#P`-Hardness of Expected Social Welfare and Cost of RSD

This module completes the formalization of Section 3 (`sec:hardness`, `main.tex:225-264`) of
Caragiannis and Homrighausen, *"Estimating the Expected Social Welfare and Cost of Random Serial
Dictatorship"* (`arXiv:2405.14316`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `countingTuringReducible_zeroOnePermanent_rsdLotteryEntry` and
  `rsdLotteryEntry_countingTuringHard`: unconditional Saban–Sethuraman (2015) `#P`-hardness of
  computing RSD lottery entries via `Cslib.Complexity.zeroOnePermanent_sharpPMetricComplete`.
* `ssQueriesSC_isBipartiteMetric`: every metric-cost query emitted by the reduction defines a
  genuine bipartite metric space whose entries lie strictly in `(M, 2 M)` (`main.tex:233`).
* `expectedSW_countingTuringHard`, `expectedSC_countingTuringHard`, and
  `expectedSW_and_expectedSC_sharpP_hard`: Theorem 1 (`main.tex:262-264`), proving unconditionally
  that computing expected RSD social welfare (value setting) and computing expected RSD social
  cost (metric cost setting) are both `#P`-hard under polynomial-time counting Turing reductions.
* `expectedSW_polyTime_implies_sharpP_eq_FP` and `expectedSC_polyTime_implies_sharpP_eq_FP`:
  explicit `FP`-collapse corollaries.
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Part 1: Polynomial-Time Saban–Sethuraman Graph and Gadget Constructions -/

private lemma computableInPolyTime_lineGraphVerts :
    ComputableInPolyTime lineGraphVerts encBoolTable (encList (encPair encUnary encUnary)) := by
  have hn : ComputableInPolyTime (fun A : List (List Bool) ↦ A.length) encBoolTable encUnary :=
    ComputableInPolyTime.length_list (encList encBool)
  have hfilt : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).filter fun c ↦ (p.1.getD p.2 []).getD c false)
      (encPair encBoolTable encUnary) (encList encUnary) := by
    have hrow : ComputableInPolyTime
        (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.1.1.getD q.1.2 [])
        (encPair (encPair encBoolTable encUnary) encUnary) (encList encBool) :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.fst encBoolTable encUnary).comp'
          (ComputableInPolyTime.fst _ encUnary))
        ((ComputableInPolyTime.snd encBoolTable encUnary).comp'
          (ComputableInPolyTime.fst _ encUnary)) []
    have htest : ComputableInPolyTime
        (fun q : (List (List Bool) × ℕ) × ℕ ↦ (q.1.1.getD q.1.2 []).getD q.2 false)
        (encPair (encPair encBoolTable encUnary) encUnary) encBool :=
      ComputableInPolyTime.listGetDWithInput hrow (ComputableInPolyTime.snd _ encUnary) false
    exact ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.unary_range'
        (hn.comp' (ComputableInPolyTime.fst encBoolTable encUnary)))
      htest
  have hinner : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        ((List.range p.1.length).filter fun c ↦ (p.1.getD p.2 []).getD c false).map
          fun c ↦ (p.2, c))
      (encPair encBoolTable encUnary) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput hfilt
      (((ComputableInPolyTime.snd encBoolTable encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary)).prod
        (ComputableInPolyTime.snd _ encUnary))
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) hinner

private lemma computableInPolyTime_lineGraphEdges :
    ComputableInPolyTime lineGraphEdges
      (encList (encPair encUnary encUnary)) (encList (encPair encUnary encUnary)) := by
  have hm : ComputableInPolyTime (fun V : List (ℕ × ℕ) ↦ V.length)
      (encList (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.length_list (encPair encUnary encUnary)
  have hfilt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ ↦
        (List.range p.1.length).filter fun v ↦
          decide (p.2 < v) &&
            ((p.1.getD p.2 (0, 0)).1 == (p.1.getD v (0, 0)).1 ||
             (p.1.getD p.2 (0, 0)).2 == (p.1.getD v (0, 0)).2))
      (encPair (encList (encPair encUnary encUnary)) encUnary) (encList encUnary) := by
    have hV : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary)
        (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.fst _ encUnary).comp' (ComputableInPolyTime.fst _ encUnary)
    have hu : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ encUnary).comp' (ComputableInPolyTime.fst _ encUnary)
    have hv : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ encUnary
    have hgu : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.getD q.1.2 (0, 0))
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary)
        (encPair encUnary encUnary) :=
      ComputableInPolyTime.listGetDWithInput hV hu (0, 0)
    have hgv : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.getD q.2 (0, 0))
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary)
        (encPair encUnary encUnary) :=
      ComputableInPolyTime.listGetDWithInput hV hv (0, 0)
    have hlt : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_lt.comp' (hu.prod hv)
    have heq1 : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦
          (q.1.1.getD q.1.2 (0, 0)).1 == (q.1.1.getD q.2 (0, 0)).1)
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.fst' hgu) (ComputableInPolyTime.fst' hgv)
    have heq2 : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × ℕ) × ℕ ↦
          (q.1.1.getD q.1.2 (0, 0)).2 == (q.1.1.getD q.2 (0, 0)).2)
        (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd' hgu) (ComputableInPolyTime.snd' hgv)
    have htest := ComputableInPolyTime.bool_and' hlt (ComputableInPolyTime.bool_or' heq1 heq2)
    exact ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.unary_range' (hm.comp' (ComputableInPolyTime.fst _ encUnary))) htest
  have hinner : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ ↦
        ((List.range p.1.length).filter fun v ↦
          decide (p.2 < v) &&
            ((p.1.getD p.2 (0, 0)).1 == (p.1.getD v (0, 0)).1 ||
             (p.1.getD p.2 (0, 0)).2 == (p.1.getD v (0, 0)).2)).map fun v ↦ (p.2, v))
      (encPair (encList (encPair encUnary encUnary)) encUnary)
      (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput hfilt
      (((ComputableInPolyTime.snd _ encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary)).prod
        (ComputableInPolyTime.snd _ encUnary))
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hm) hinner

private lemma computableInPolyTime_vertexDeg :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ vertexDeg p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary := by
  have he1 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.2.1)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary)
        (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd _ (encPair encUnary encUnary))
  have he2 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.2.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary)
        (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd _ (encPair encUnary encUnary))
  have hv : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary)
        (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.snd _ encUnary).comp' (ComputableInPolyTime.fst _ _)
  have htest : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ q.2.1 == q.1.2 || q.2.2 == q.1.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary)
        (encPair encUnary encUnary)) encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq he1 hv) (ComputableInPolyTime.unary_beq he2 hv)
  have hfilt : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ ↦ p.1.filter fun e ↦ e.1 == p.2 || e.2 == p.2)
      (encPair (encList (encPair encUnary encUnary)) encUnary)
      (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ encUnary) htest
  exact (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp' hfilt

private lemma computableInPolyTime_lineGraph_E :
    ComputableInPolyTime (fun A : List (List Bool) ↦ lineGraphEdges (lineGraphVerts A))
      encBoolTable (encList (encPair encUnary encUnary)) :=
  computableInPolyTime_lineGraphEdges.comp' computableInPolyTime_lineGraphVerts

private lemma computableInPolyTime_lineGraph_m :
    ComputableInPolyTime (fun A : List (List Bool) ↦ (lineGraphVerts A).length)
      encBoolTable encUnary :=
  (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
    computableInPolyTime_lineGraphVerts

private lemma computableInPolyTime_lineGraph_d :
    ComputableInPolyTime (fun A : List (List Bool) ↦ 2 * (A.length - 1))
      encBoolTable encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.length_list (encList encBool)) (ComputableInPolyTime.const 1))

private lemma computableInPolyTime_lineGraph_padOwners :
    ComputableInPolyTime
      (fun A : List (List Bool) ↦
        padOwners (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
          (2 * (A.length - 1)))
      encBoolTable (encList encUnary) := by
  have hdeg : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ vertexDeg (lineGraphEdges (lineGraphVerts p.1)) p.2)
      (encPair encBoolTable encUnary) encUnary :=
    computableInPolyTime_vertexDeg.comp'
      ((computableInPolyTime_lineGraph_E.comp'
        (ComputableInPolyTime.fst encBoolTable encUnary)).prod
        (ComputableInPolyTime.snd encBoolTable encUnary))
  have hcnt : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        2 * (p.1.length - 1) - vertexDeg (lineGraphEdges (lineGraphVerts p.1)) p.2)
      (encPair encBoolTable encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (computableInPolyTime_lineGraph_d.comp' (ComputableInPolyTime.fst encBoolTable encUnary)) hdeg
  have hinner : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range (2 * (p.1.length - 1) -
          vertexDeg (lineGraphEdges (lineGraphVerts p.1)) p.2)).map fun _ ↦ p.2)
      (encPair encBoolTable encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range' hcnt)
      ((ComputableInPolyTime.snd encBoolTable encUnary).comp'
        (ComputableInPolyTime.fst _ encUnary))
  exact ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range' computableInPolyTime_lineGraph_m) hinner

private lemma computableInPolyTime_lineGraph_activeCount :
    ComputableInPolyTime
      (fun A : List (List Bool) ↦
        ssActiveCount (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
          (2 * (A.length - 1)))
      encBoolTable encUnary := by
  have heLen : ComputableInPolyTime (fun A : List (List Bool) ↦
      (lineGraphEdges (lineGraphVerts A)).length) encBoolTable encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
      computableInPolyTime_lineGraph_E
  have hpLen : ComputableInPolyTime (fun A : List (List Bool) ↦
      (padOwners (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
        (2 * (A.length - 1))).length) encBoolTable encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp' computableInPolyTime_lineGraph_padOwners
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        computableInPolyTime_lineGraph_m)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) heLen))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hpLen)

private lemma computableInPolyTime_lineGraph_baseDummy :
    ComputableInPolyTime
      (fun A : List (List Bool) ↦ ssBaseDummy (lineGraphEdges (lineGraphVerts A)) A.length)
      encBoolTable encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.length_list (encList encBool))
    ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
      computableInPolyTime_lineGraph_E)

private lemma computableInPolyTime_lineGraph_minPrefix :
    ComputableInPolyTime
      (fun A : List (List Bool) ↦ ssMinPrefix (2 * (A.length - 1)) A.length)
      encBoolTable encUnary :=
  ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.length_list (encList encBool))
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        computableInPolyTime_lineGraph_d)
      (ComputableInPolyTime.const 1))

private lemma computableInPolyTime_lineGraph_D :
    ComputableInPolyTime
      (fun A : List (List Bool) ↦
        ssActiveCount (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
          (2 * (A.length - 1)) - 1 - ssMinPrefix (2 * (A.length - 1)) A.length)
      encBoolTable encUnary :=
  ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' computableInPolyTime_lineGraph_activeCount
      (ComputableInPolyTime.const 1))
    computableInPolyTime_lineGraph_minPrefix

private lemma computableInPolyTime_lineGraph_totalSize :
    ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        ssTotalSize (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1)) p.1.length p.2)
      (encPair encBoolTable encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (computableInPolyTime_lineGraph_activeCount.comp'
        (ComputableInPolyTime.fst encBoolTable encUnary))
      (computableInPolyTime_lineGraph_baseDummy.comp'
        (ComputableInPolyTime.fst encBoolTable encUnary)))
    (ComputableInPolyTime.snd encBoolTable encUnary)

private lemma computableInPolyTime_lineGraph_vertexHalfEdges :
    ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        vertexHalfEdges (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1)) p.1.length p.2)
      (encPair encBoolTable encUnary) (encList encUnary) := by
  have hA : ComputableInPolyTime (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encBoolTable encUnary) encUnary) encBoolTable :=
    (ComputableInPolyTime.fst encBoolTable encUnary).comp'
      (ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary)
  have hv : ComputableInPolyTime (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encBoolTable encUnary).comp'
      (ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary)
  have hi : ComputableInPolyTime (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair encBoolTable encUnary) encUnary
  have hE : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ lineGraphEdges (lineGraphVerts q.1.1))
      (encPair (encPair encBoolTable encUnary) encUnary) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_lineGraph_E.comp' hA
  have hPO : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        padOwners (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
          (2 * (q.1.1.length - 1)))
      (encPair (encPair encBoolTable encUnary) encUnary) (encList encUnary) :=
    computableInPolyTime_lineGraph_padOwners.comp' hA
  have hk : ComputableInPolyTime (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.1.1.length)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.length_list (encList encBool)).comp' hA
  have hgetE : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        (lineGraphEdges (lineGraphVerts q.1.1)).getD q.2 (0, 0))
      (encPair (encPair encBoolTable encUnary) encUnary) (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hE hi (0, 0)
  have heq1 : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        ((lineGraphEdges (lineGraphVerts q.1.1)).getD q.2 (0, 0)).1 == q.1.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.fst' hgetE) hv
  have heq2 : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        ((lineGraphEdges (lineGraphVerts q.1.1)).getD q.2 (0, 0)).2 == q.1.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd' hgetE) hv
  have hrealTest : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        ((lineGraphEdges (lineGraphVerts q.1.1)).getD q.2 (0, 0)).1 == q.1.2 ||
          ((lineGraphEdges (lineGraphVerts q.1.1)).getD q.2 (0, 0)).2 == q.1.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encBool :=
    ComputableInPolyTime.bool_or' heq1 heq2
  have hrealFilt : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range (lineGraphEdges (lineGraphVerts p.1)).length).filter fun e ↦
          ((lineGraphEdges (lineGraphVerts p.1)).getD e (0, 0)).1 == p.2 ||
            ((lineGraphEdges (lineGraphVerts p.1)).getD e (0, 0)).2 == p.2)
      (encPair encBoolTable encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.unary_range'
        (((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
          computableInPolyTime_lineGraph_E).comp'
          (ComputableInPolyTime.fst encBoolTable encUnary)))
      hrealTest
  have hrealVal0 : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ itemRealHalf q.1.1.length q.2 0)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hk)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  have hrealVal1 : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ itemRealHalf q.1.1.length q.2 1)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hk)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hi))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 1)
  have hrealH : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        ((List.range (lineGraphEdges (lineGraphVerts p.1)).length).filter fun e ↦
          ((lineGraphEdges (lineGraphVerts p.1)).getD e (0, 0)).1 == p.2 ||
            ((lineGraphEdges (lineGraphVerts p.1)).getD e (0, 0)).2 == p.2).map fun e ↦
          if ((lineGraphEdges (lineGraphVerts p.1)).getD e (0, 0)).1 == p.2 then
            itemRealHalf p.1.length e 0
          else itemRealHalf p.1.length e 1)
      (encPair encBoolTable encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : List (List Bool) × ℕ) (e : ℕ) ↦
        if ((lineGraphEdges (lineGraphVerts p.1)).getD e (0, 0)).1 == p.2 then
          itemRealHalf p.1.length e 0
        else itemRealHalf p.1.length e 1)
      hrealFilt (ComputableInPolyTime.ite' heq1 hrealVal0 hrealVal1)
  have hgetPO : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        (padOwners (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
          (2 * (q.1.1.length - 1))).getD q.2 0)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput hPO hi 0
  have hpadTest : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        (padOwners (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
          (2 * (q.1.1.length - 1))).getD q.2 0 == q.1.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_beq hgetPO hv
  have hpadFilt : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range (padOwners (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1))).length).filter fun r ↦
            (padOwners (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
              (2 * (p.1.length - 1))).getD r 0 == p.2)
      (encPair encBoolTable encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.unary_range'
        (((ComputableInPolyTime.length_list encUnary).comp'
          computableInPolyTime_lineGraph_padOwners).comp'
          (ComputableInPolyTime.fst encBoolTable encUnary)))
      hpadTest
  have heLen : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ (lineGraphEdges (lineGraphVerts q.1.1)).length)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp' hE
  have hpadVal : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        itemPadHalf q.1.1.length (lineGraphEdges (lineGraphVerts q.1.1)).length q.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hk)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) heLen))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hi))
      (ComputableInPolyTime.const 1)
  have hpadH := ComputableInPolyTime.mapWithInput
    (f := fun (p : List (List Bool) × ℕ) (r : ℕ) ↦
      itemPadHalf p.1.length (lineGraphEdges (lineGraphVerts p.1)).length r)
    hpadFilt hpadVal
  exact ComputableInPolyTime.listAppend' hrealH hpadH

private lemma computableInPolyTime_activePrefix_realBranch :
    ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        let off := p.2 - (1 + (lineGraphVerts p.1).length)
        [itemRealTop p.1.length (off / 2), itemRealHalf p.1.length (off / 2) (off % 2), 0])
      (encPair encBoolTable encUnary) (encList encUnary) := by
  have hA := ComputableInPolyTime.fst encBoolTable encUnary
  have ha := ComputableInPolyTime.snd encBoolTable encUnary
  have hk := (ComputableInPolyTime.length_list (encList encBool)).comp' hA
  have hm := computableInPolyTime_lineGraph_m.comp' hA
  have hoff := ComputableInPolyTime.unary_sub' ha
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hm)
  have he := ComputableInPolyTime.unary_div' hoff (ComputableInPolyTime.const 2)
  have hs := ComputableInPolyTime.unary_mod' hoff (ComputableInPolyTime.const 2)
  have ht : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        itemRealTop p.1.length ((p.2 - (1 + (lineGraphVerts p.1).length)) / 2))
      (encPair encBoolTable encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hk)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) he)
  have hh : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        itemRealHalf p.1.length ((p.2 - (1 + (lineGraphVerts p.1).length)) / 2)
          ((p.2 - (1 + (lineGraphVerts p.1).length)) % 2))
      (encPair encBoolTable encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)) hs
  exact ComputableInPolyTime.cons' ht
    (ComputableInPolyTime.cons' hh (ComputableInPolyTime.const ([0] : List ℕ)))

private lemma computableInPolyTime_activePrefix_padBranch :
    ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        let eLen := (lineGraphEdges (lineGraphVerts p.1)).length
        let off := p.2 - (1 + (lineGraphVerts p.1).length + 2 * eLen)
        if off % 2 = 0 then [itemPadTop p.1.length eLen (off / 2), 0]
        else [itemPadTop p.1.length eLen (off / 2), itemPadHalf p.1.length eLen (off / 2), 0])
      (encPair encBoolTable encUnary) (encList encUnary) := by
  have hA := ComputableInPolyTime.fst encBoolTable encUnary
  have ha := ComputableInPolyTime.snd encBoolTable encUnary
  have hk := (ComputableInPolyTime.length_list (encList encBool)).comp' hA
  have hm := computableInPolyTime_lineGraph_m.comp' hA
  have heLen := ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
    computableInPolyTime_lineGraph_E).comp' hA
  have h1m2e := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hm)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) heLen)
  have hoff := ComputableInPolyTime.unary_sub' ha h1m2e
  have hp := ComputableInPolyTime.unary_div' hoff (ComputableInPolyTime.const 2)
  have hs := ComputableInPolyTime.unary_mod' hoff (ComputableInPolyTime.const 2)
  have ht : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        itemPadTop p.1.length (lineGraphEdges (lineGraphVerts p.1)).length
          ((p.2 - (1 + (lineGraphVerts p.1).length +
            2 * (lineGraphEdges (lineGraphVerts p.1)).length)) / 2))
      (encPair encBoolTable encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hk)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) heLen))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hp)
  have hh : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        itemPadHalf p.1.length (lineGraphEdges (lineGraphVerts p.1)).length
          ((p.2 - (1 + (lineGraphVerts p.1).length +
            2 * (lineGraphEdges (lineGraphVerts p.1)).length)) / 2))
      (encPair encBoolTable encUnary) encUnary :=
    ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
  have hzero : ComputableInPolyTime (fun _ : List (List Bool) × ℕ ↦ ([0] : List ℕ))
      (encPair encBoolTable encUnary) (encList encUnary) := ComputableInPolyTime.const [0]
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_eq' hs (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.cons' ht hzero)
    (ComputableInPolyTime.cons' ht (ComputableInPolyTime.cons' hh hzero))

private lemma computableInPolyTime_lineGraph_activePrefix :
    ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        ssActivePrefix (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1)) p.1.length p.2)
      (encPair encBoolTable encUnary) (encList encUnary) := by
  have hA := ComputableInPolyTime.fst encBoolTable encUnary
  have ha := ComputableInPolyTime.snd encBoolTable encUnary
  have hk := (ComputableInPolyTime.length_list (encList encBool)).comp' hA
  have hm := computableInPolyTime_lineGraph_m.comp' hA
  have heLen := ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
    computableInPolyTime_lineGraph_E).comp' hA
  have hpLen := ((ComputableInPolyTime.length_list encUnary).comp'
    computableInPolyTime_lineGraph_padOwners).comp' hA
  have hqList : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ (List.range p.1.length).map (1 + ·))
      (encPair encBoolTable encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hk)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.snd (encPair encBoolTable encUnary) encUnary))
  have hzero : ComputableInPolyTime (fun _ : List (List Bool) × ℕ ↦ ([0] : List ℕ))
      (encPair encBoolTable encUnary) (encList encUnary) := ComputableInPolyTime.const [0]
  have hbr0 := ComputableInPolyTime.listAppend' hqList hzero
  have hvh := computableInPolyTime_lineGraph_vertexHalfEdges.comp'
    (hA.prod (ComputableInPolyTime.unary_sub' ha (ComputableInPolyTime.const 1)))
  have hbr1 := ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hvh hqList) hzero
  have h1m := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hm
  have h1m2e := ComputableInPolyTime.unary_add' h1m
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) heLen)
  have h1m2e2p := ComputableInPolyTime.unary_add' h1m2e
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hpLen)
  have hc0 := ComputableInPolyTime.unary_eq' ha (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.unary_lt.comp' (ha.prod h1m)
  have hc2 := ComputableInPolyTime.unary_lt.comp' (ha.prod h1m2e)
  have hc3 := ComputableInPolyTime.unary_lt.comp' (ha.prod h1m2e2p)
  exact ComputableInPolyTime.ite_decide hc0 hbr0
    (ComputableInPolyTime.ite_decide hc1 hbr1
      (ComputableInPolyTime.ite_decide hc2 computableInPolyTime_activePrefix_realBranch
        (ComputableInPolyTime.ite_decide hc3 computableInPolyTime_activePrefix_padBranch hzero)))

private lemma computableInPolyTime_completeRow :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ completeRow p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  have hnotMem : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ ↦ !(q.1.2.contains q.2))
      (encPair (encPair encUnary (encList encUnary)) encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp'
      (ComputableInPolyTime.contains
        ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp'
          (ComputableInPolyTime.fst (encPair encUnary (encList encUnary)) encUnary))
        (ComputableInPolyTime.snd (encPair encUnary (encList encUnary)) encUnary))
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List ℕ ↦ (List.range p.1).filter fun x ↦ !(p.2.contains x))
      (encPair encUnary (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary (encList encUnary)))
      hnotMem
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.snd encUnary (encList encUnary)) hfilt

private lemma computableInPolyTime_lineGraph_isRsdProfileTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        isRsdProfileTable (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1)) p.1.length p.2)
      (encPair encBoolTable encUnary) encProfileTable := by
  have hrowU : ComputableInPolyTime
      (fun q : (List (List Bool) × ℕ) × ℕ ↦
        completeRow
          (ssTotalSize (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
            (2 * (q.1.1.length - 1)) q.1.1.length q.1.2)
          (ssActivePrefix (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
            (2 * (q.1.1.length - 1)) q.1.1.length q.2))
      (encPair (encPair encBoolTable encUnary) encUnary) (encList encUnary) :=
    computableInPolyTime_completeRow.comp'
      ((computableInPolyTime_lineGraph_totalSize.comp'
        (ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary)).prod
        (computableInPolyTime_lineGraph_activePrefix.comp'
          (((ComputableInPolyTime.fst encBoolTable encUnary).comp'
            (ComputableInPolyTime.fst (encPair encBoolTable encUnary) encUnary)).prod
            (ComputableInPolyTime.snd (encPair encBoolTable encUnary) encUnary))))
  have htableU : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        isRsdProfileTable (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1)) p.1.length p.2)
      (encPair encBoolTable encUnary) (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range' computableInPolyTime_lineGraph_totalSize) hrowU
  have hconv : ComputableInPolyTime
      (fun T : List (List ℕ) ↦ T.map (List.map fun x : ℕ ↦ x))
      (encList (encList encUnary)) encProfileTable :=
    ComputableInPolyTime.map (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary)
  have hres := hconv.comp' htableU
  convert hres using 1
  funext p
  simp

/-! ### Part 2: Batch Queries, Post-Processor, and Metric-Space Certification -/

/-- Maximum profile dimension across all `D + 1` Saban–Sethuraman RSD queries for `A`. -/
@[expose] def ssMaxSize (A : List (List Bool)) : ℕ :=
  ssTotalSize (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
    (2 * (A.length - 1)) A.length
    (ssActiveCount (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
      (2 * (A.length - 1)) - 1 - ssMinPrefix (2 * (A.length - 1)) A.length)

private lemma computableInPolyTime_ssMaxSize :
    ComputableInPolyTime ssMaxSize encBoolTable encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      computableInPolyTime_lineGraph_activeCount
      computableInPolyTime_lineGraph_baseDummy)
    computableInPolyTime_lineGraph_D

/-- Batch of `D + 1` Saban–Sethuraman RSD queries `(isRsdProfileTable ... j, 0, 0)` for `A`. -/
@[expose] def ssQueriesRsd (A : List (List Bool)) : List RsdQuery :=
  let n := A.length
  let V := lineGraphVerts A
  let E := lineGraphEdges V
  let d := 2 * (n - 1)
  let A_cnt := ssActiveCount V.length E d
  let s_min := ssMinPrefix d n
  let D := A_cnt - 1 - s_min
  if s_min < A_cnt then
    (List.range (D + 1)).map fun j ↦ (isRsdProfileTable V.length E d n j, 0, 0)
  else []

/-- Batch of Section 3 value-setting queries obtained by mapping `section3ValueTable` over
`ssQueriesRsd A`. -/
@[expose] def ssQueriesSW (A : List (List Bool)) : List ValueTable :=
  (ssQueriesRsd A).map fun q ↦ section3ValueTable q.1

/-- Batch of Section 3 metric-cost queries obtained by mapping `section3MetricCostTable` over
`ssQueriesRsd A`. -/
@[expose] def ssQueriesSC (A : List (List Bool)) : List MetricCostTable :=
  (ssQueriesRsd A).map fun q ↦ section3MetricCostTable q.1

/-- Every query emitted by `ssQueriesSC A` defines a genuine bipartite metric space whose entries
lie strictly in `(M, 2 M)` (`main.tex:233`). -/
theorem ssQueriesSC_isBipartiteMetric (A : List (List Bool)) :
    ∀ C ∈ ssQueriesSC A, ∃ P : ProfileTable,
      isValidProfileTable P = true ∧ C = section3MetricCostTable P ∧
      ∀ i g : Fin C.length,
        2 ^ (P.length * P.length * bitBlockWidth P.length) < C[i.val].getD g.val 0 ∧
        C[i.val].getD g.val 0 < 2 * 2 ^ (P.length * P.length * bitBlockWidth P.length) := by
  intro C hC
  unfold ssQueriesSC ssQueriesRsd at hC
  dsimp only at hC
  split_ifs at hC with hlt
  · simp only [List.mem_map, List.mem_range] at hC
    rcases hC with ⟨q, ⟨j, _, rfl⟩, rfl⟩
    have hP := isRsdProfileTable_valid (lineGraphVerts A).length
      (lineGraphEdges (lineGraphVerts A)) (2 * (A.length - 1)) A.length j
    exact ⟨_, hP, rfl, section3MetricCostTable_isBipartiteMetric hP⟩
  · simp at hC

/-- Pure-natural-number post-processor recovering `ZeroOnePermanent A` from the batch answers to
`ssQueriesRsd A`. -/
@[expose] def ssCombineRsd (x : List (List Bool) × List ℕ) : ℕ :=
  let A := x.1
  let ans := x.2
  let n := A.length
  let V := lineGraphVerts A
  let E := lineGraphEdges V
  let d := 2 * (n - 1)
  let A_cnt := ssActiveCount V.length E d
  let s_min := ssMinPrefix d n
  let D := A_cnt - 1 - s_min
  let M₀ := ssBaseDummy E n
  if s_min < A_cnt then
    let pos := (((List.range (D + 1)).filter fun j ↦ decide ((D - j) % 2 = 0)).map fun j ↦
      D.choose j * (ans.getD j 0 / Nat.factorial (M₀ + j))).sum
    let neg := (((List.range (D + 1)).filter fun j ↦ decide ((D - j) % 2 = 1)).map fun j ↦
      D.choose j * (ans.getD j 0 / Nat.factorial (M₀ + j))).sum
    ((pos - neg) * ((2 * d + 1) * 2 ^ d) ^ n) / (Nat.factorial D * Nat.factorial s_min)
  else 0

private lemma computableInPolyTime_ssQueriesRsd :
    ComputableInPolyTime ssQueriesRsd encBoolTable (encList encRsdQuery) := by
  have hcond : ComputableInPolyTime
      (fun A : List (List Bool) ↦
        decide (ssMinPrefix (2 * (A.length - 1)) A.length <
          ssActiveCount (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)))) encBoolTable encBool :=
    ComputableInPolyTime.unary_lt.comp'
      (computableInPolyTime_lineGraph_minPrefix.prod computableInPolyTime_lineGraph_activeCount)
  have hrange : ComputableInPolyTime
      (fun A : List (List Bool) ↦
        List.range (ssActiveCount (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
          (2 * (A.length - 1)) - 1 - ssMinPrefix (2 * (A.length - 1)) A.length + 1))
      encBoolTable (encList encUnary) :=
    ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_succ.comp' computableInPolyTime_lineGraph_D)
  have hitem : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (isRsdProfileTable (lineGraphVerts p.1).length (lineGraphEdges (lineGraphVerts p.1))
          (2 * (p.1.length - 1)) p.1.length p.2, (0 : ℕ), (0 : ℕ)))
      (encPair encBoolTable encUnary) encRsdQuery :=
    computableInPolyTime_lineGraph_isRsdProfileTable.prod
      ((ComputableInPolyTime.const (encOut := encNat) (0 : ℕ)).prod
        (ComputableInPolyTime.const (encOut := encNat) (0 : ℕ)))
  have hmap : ComputableInPolyTime
      (fun A : List (List Bool) ↦
        (List.range (ssActiveCount (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
          (2 * (A.length - 1)) - 1 - ssMinPrefix (2 * (A.length - 1)) A.length + 1)).map fun j ↦
            (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
              (2 * (A.length - 1)) A.length j, (0 : ℕ), (0 : ℕ)))
      encBoolTable (encList encRsdQuery) :=
    ComputableInPolyTime.mapWithInput hrange hitem
  exact ComputableInPolyTime.ite_decide hcond hmap (ComputableInPolyTime.const [])

private lemma computableInPolyTime_ssCombineRsd :
    ComputableInPolyTime ssCombineRsd (encPair encBoolTable (encList encNat)) encNat := by
  have hA : ComputableInPolyTime (fun x : List (List Bool) × List ℕ ↦ x.1)
      (encPair encBoolTable (encList encNat)) encBoolTable :=
    ComputableInPolyTime.fst encBoolTable (encList encNat)
  have hans : ComputableInPolyTime (fun x : List (List Bool) × List ℕ ↦ x.2)
      (encPair encBoolTable (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd encBoolTable (encList encNat)
  have hn : ComputableInPolyTime (fun x : List (List Bool) × List ℕ ↦ x.1.length)
      (encPair encBoolTable (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list (encList encBool)).comp' hA
  have hd : ComputableInPolyTime (fun x : List (List Bool) × List ℕ ↦ 2 * (x.1.length - 1))
      (encPair encBoolTable (encList encNat)) encUnary :=
    computableInPolyTime_lineGraph_d.comp' hA
  have hAcnt : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        ssActiveCount (lineGraphVerts x.1).length (lineGraphEdges (lineGraphVerts x.1))
          (2 * (x.1.length - 1))) (encPair encBoolTable (encList encNat)) encUnary :=
    computableInPolyTime_lineGraph_activeCount.comp' hA
  have hsmin : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦ ssMinPrefix (2 * (x.1.length - 1)) x.1.length)
      (encPair encBoolTable (encList encNat)) encUnary :=
    computableInPolyTime_lineGraph_minPrefix.comp' hA
  have hD : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        ssActiveCount (lineGraphVerts x.1).length (lineGraphEdges (lineGraphVerts x.1))
          (2 * (x.1.length - 1)) - 1 - ssMinPrefix (2 * (x.1.length - 1)) x.1.length)
      (encPair encBoolTable (encList encNat)) encUnary :=
    computableInPolyTime_lineGraph_D.comp' hA
  have hM0 : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        ssBaseDummy (lineGraphEdges (lineGraphVerts x.1)) x.1.length)
      (encPair encBoolTable (encList encNat)) encUnary :=
    computableInPolyTime_lineGraph_baseDummy.comp' hA
  have hrange : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        List.range (ssActiveCount (lineGraphVerts x.1).length (lineGraphEdges (lineGraphVerts x.1))
          (2 * (x.1.length - 1)) - 1 - ssMinPrefix (2 * (x.1.length - 1)) x.1.length + 1))
      (encPair encBoolTable (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_succ.comp' hD)
  have hDq : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ ↦
        ssActiveCount (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
          (2 * (q.1.1.length - 1)) - 1 - ssMinPrefix (2 * (q.1.1.length - 1)) q.1.1.length)
      (encPair (encPair encBoolTable (encList encNat)) encUnary) encUnary :=
    hD.comp' (ComputableInPolyTime.fst (encPair encBoolTable (encList encNat)) encUnary)
  have hjq : ComputableInPolyTime (fun q : (List (List Bool) × List ℕ) × ℕ ↦ q.2)
      (encPair (encPair encBoolTable (encList encNat)) encUnary) encUnary :=
    ComputableInPolyTime.snd (encPair encBoolTable (encList encNat)) encUnary
  have hmod2 : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ ↦
        (ssActiveCount (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
          (2 * (q.1.1.length - 1)) - 1 - ssMinPrefix (2 * (q.1.1.length - 1)) q.1.1.length - q.2) %
          2) (encPair (encPair encBoolTable (encList encNat)) encUnary) encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_sub' hDq hjq)
      (ComputableInPolyTime.const 2)
  have hterm : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ ↦
        (ssActiveCount (lineGraphVerts q.1.1).length (lineGraphEdges (lineGraphVerts q.1.1))
          (2 * (q.1.1.length - 1)) - 1 - ssMinPrefix (2 * (q.1.1.length - 1)) q.1.1.length).choose
            q.2 *
          (q.1.2.getD q.2 0 /
            Nat.factorial (ssBaseDummy (lineGraphEdges (lineGraphVerts q.1.1)) q.1.1.length +
              q.2)))
      (encPair (encPair encBoolTable (encList encNat)) encUnary) encNat := by
    have hch := computableInPolyTime_choose.comp' (hDq.prod hjq)
    have hget := ComputableInPolyTime.listGetDWithInput
      (hans.comp' (ComputableInPolyTime.fst (encPair encBoolTable (encList encNat)) encUnary))
      hjq 0
    have hfac := computableInPolyTime_factorial.comp'
      (ComputableInPolyTime.unary_add'
        (hM0.comp' (ComputableInPolyTime.fst (encPair encBoolTable (encList encNat)) encUnary))
        hjq)
    exact ComputableInPolyTime.binary_mul.comp'
      (hch.prod (ComputableInPolyTime.binary_div' hget hfac))
  have hposFilt : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        (List.range (ssActiveCount (lineGraphVerts x.1).length (lineGraphEdges (lineGraphVerts x.1))
          (2 * (x.1.length - 1)) - 1 - ssMinPrefix (2 * (x.1.length - 1)) x.1.length + 1)).filter
          fun j ↦ decide ((ssActiveCount (lineGraphVerts x.1).length
            (lineGraphEdges (lineGraphVerts x.1)) (2 * (x.1.length - 1)) - 1 -
            ssMinPrefix (2 * (x.1.length - 1)) x.1.length - j) % 2 = 0))
      (encPair encBoolTable (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange
      (ComputableInPolyTime.unary_eq' hmod2 (ComputableInPolyTime.const 0))
  have hnegFilt : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        (List.range (ssActiveCount (lineGraphVerts x.1).length (lineGraphEdges (lineGraphVerts x.1))
          (2 * (x.1.length - 1)) - 1 - ssMinPrefix (2 * (x.1.length - 1)) x.1.length + 1)).filter
          fun j ↦ decide ((ssActiveCount (lineGraphVerts x.1).length
            (lineGraphEdges (lineGraphVerts x.1)) (2 * (x.1.length - 1)) - 1 -
            ssMinPrefix (2 * (x.1.length - 1)) x.1.length - j) % 2 = 1))
      (encPair encBoolTable (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange
      (ComputableInPolyTime.unary_eq' hmod2 (ComputableInPolyTime.const 1))
  let termFn : (List (List Bool) × List ℕ) → ℕ → ℕ := fun x j ↦
    (ssActiveCount (lineGraphVerts x.1).length (lineGraphEdges (lineGraphVerts x.1))
      (2 * (x.1.length - 1)) - 1 - ssMinPrefix (2 * (x.1.length - 1)) x.1.length).choose j *
      (x.2.getD j 0 /
        Nat.factorial (ssBaseDummy (lineGraphEdges (lineGraphVerts x.1)) x.1.length + j))
  have hpos := ComputableInPolyTime.binary_sum.comp'
    (ComputableInPolyTime.mapWithInput (f := termFn) hposFilt hterm)
  have hneg := ComputableInPolyTime.binary_sum.comp'
    (ComputableInPolyTime.mapWithInput (f := termFn) hnegFilt hterm)
  have hbase : ComputableInPolyTime
      (fun x : List (List Bool) × List ℕ ↦
        (2 * (2 * (x.1.length - 1)) + 1) * 2 ^ (2 * (x.1.length - 1)))
      (encPair encBoolTable (encList encNat)) encNat :=
    ComputableInPolyTime.binary_mul.comp'
      ((ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hd)
          (ComputableInPolyTime.const 1))).prod
        (ComputableInPolyTime.binary_two_pow.comp' hd))
  have hpow := ComputableInPolyTime.binary_pow' hbase hn
  have hnum := ComputableInPolyTime.binary_mul.comp'
    ((ComputableInPolyTime.binary_sub' hpos hneg).prod hpow)
  have hden := ComputableInPolyTime.binary_mul.comp'
    ((computableInPolyTime_factorial.comp' hD).prod
      (computableInPolyTime_factorial.comp' hsmin))
  have hcond := ComputableInPolyTime.unary_lt.comp' (hsmin.prod hAcnt)
  exact ComputableInPolyTime.ite_decide hcond
    (ComputableInPolyTime.binary_div' hnum hden) (ComputableInPolyTime.const 0)

private lemma list_sum_map_filter_range (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range n).filter p).map f).sum =
      ∑ j ∈ (Finset.range n).filter (fun j ↦ p j = true), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    cases hp : p n
    · simp [hp]
    · simp [hp, Finset.sum_insert, add_comm]

private lemma ssCombineRsd_spec (A : List (List Bool)) :
    ssCombineRsd (A, (ssQueriesRsd A).map rsdLotteryEntry) = ZeroOnePermanent A := by
  have hrec := sabanSethuraman_recover_zeroOnePermanent A
  dsimp only at hrec
  rw [← hrec]
  unfold ssCombineRsd ssQueriesRsd
  dsimp only
  split_ifs with hlt
  · set n := A.length
    set V := lineGraphVerts A
    set E := lineGraphEdges V
    set d := 2 * (n - 1)
    set A_cnt := ssActiveCount V.length E d
    set s_min := ssMinPrefix d n
    set D := A_cnt - 1 - s_min
    set M₀ := ssBaseDummy E n
    have hget : ∀ j ∈ Finset.range (D + 1),
        (((List.range (D + 1)).map fun j ↦
          (isRsdProfileTable V.length E d n j, 0, 0)).map rsdLotteryEntry).getD j 0 =
          rsdLotteryEntry (isRsdProfileTable V.length E d n j, 0, 0) := by
      intro j hj
      have hj_lt : j < D + 1 := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hj_lt]
    rw [list_sum_map_filter_range, list_sum_map_filter_range]
    have hpos_eq :
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ decide ((D - j) % 2 = 0) = true),
          D.choose j *
            ((((List.range (D + 1)).map fun j ↦
              (isRsdProfileTable V.length E d n j, 0, 0)).map rsdLotteryEntry).getD j 0 /
              Nat.factorial (M₀ + j)) =
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 0),
          D.choose j *
            (rsdLotteryEntry (isRsdProfileTable V.length E d n j, 0, 0) /
              Nat.factorial (M₀ + j)) := by
      refine Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_
      rw [hget j (Finset.mem_filter.mp hj).1]
    have hneg_eq :
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ decide ((D - j) % 2 = 1) = true),
          D.choose j *
            ((((List.range (D + 1)).map fun j ↦
              (isRsdProfileTable V.length E d n j, 0, 0)).map rsdLotteryEntry).getD j 0 /
              Nat.factorial (M₀ + j)) =
        ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1),
          D.choose j *
            (rsdLotteryEntry (isRsdProfileTable V.length E d n j, 0, 0) /
              Nat.factorial (M₀ + j)) := by
      refine Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_
      rw [hget j (Finset.mem_filter.mp hj).1]
    rw [hpos_eq, hneg_eq]
  · rfl

/-! ### Part 3: Bit-Length Bounds and Unconditional `#P`-Hardness Theorems -/

private lemma scaledExpectedSW_section3_size_le {P : ProfileTable}
    (hP : isValidProfileTable P = true) :
    (scaledExpectedSW (section3ValueTable P)).size ≤
      P.length * P.length * bitBlockWidth P.length + bitBlockWidth P.length + P.length := by
  let n := P.length
  let B := bitBlockWidth n
  let V := section3ValueTable P
  have hlen : V.length = n := section3ValueTable_length hP
  have hentry : ∀ (i g : Fin V.length), V[i.val].getD g.val 0 ≤ 2 ^ (n * n * B) := by
    intro i g
    let i' : Fin n := ⟨i.val, hlen ▸ i.isLt⟩
    let g' : Fin n := ⟨g.val, hlen ▸ g.isLt⟩
    have hget := section3ValueTable_getD hP i' g'
    change V[i'.val].getD g'.val 0 ≤ 2 ^ (n * n * B)
    rw [hget]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : i'.val + 1 ≤ n := i'.isLt
    have h2 : n - 1 - ((profileOfTable P i').symm g').val < n := by
      have : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i'.isLt
      omega
    have hidx : i'.val * n + (n - 1 - ((profileOfTable P i').symm g').val) ≤ n * n := by nlinarith
    exact Nat.mul_le_mul_right B hidx
  have hsum_le : scaledExpectedSW V ≤ Nat.factorial n * n * 2 ^ (n * n * B) := by
    simpa [hlen] using scaledExpectedSW_le_of_entry_le V hentry
  rw [Nat.size_le]
  have hfact : Nat.factorial n < 2 ^ B := factorial_lt_two_pow_bitBlockWidth n
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  have hmul_lt : Nat.factorial n * n < 2 ^ B * 2 ^ n :=
    Nat.mul_lt_mul_of_lt_of_lt hfact hn_lt
  calc scaledExpectedSW V
      ≤ Nat.factorial n * n * 2 ^ (n * n * B) := hsum_le
    _ < (2 ^ B * 2 ^ n) * 2 ^ (n * n * B) :=
        Nat.mul_lt_mul_of_pos_right hmul_lt (Nat.two_pow_pos _)
    _ = 2 ^ (n * n * B + B + n) := by rw [pow_add, pow_add]; ring

private lemma scaledExpectedSC_section3_size_le {P : ProfileTable}
    (hP : isValidProfileTable P = true) :
    (scaledExpectedSC (section3MetricCostTable P)).size ≤
      P.length * P.length * bitBlockWidth P.length + bitBlockWidth P.length + P.length + 1 := by
  let n := P.length
  let B := bitBlockWidth n
  let C := section3MetricCostTable P
  have hlen : C.length = n := section3MetricCostTable_length hP
  have hmet := section3MetricCostTable_isBipartiteMetric hP
  have hsum_le : scaledExpectedSC C ≤ Nat.factorial n * n * (2 * 2 ^ (n * n * B)) := by
    simpa [hlen] using scaledExpectedSC_le_of_entry_le C (fun i g ↦ le_of_lt (hmet i g).2)
  rw [Nat.size_le]
  have hfact : Nat.factorial n < 2 ^ B := factorial_lt_two_pow_bitBlockWidth n
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  have hmul_lt : Nat.factorial n * n < 2 ^ B * 2 ^ n :=
    Nat.mul_lt_mul_of_lt_of_lt hfact hn_lt
  calc scaledExpectedSC C
      ≤ Nat.factorial n * n * (2 * 2 ^ (n * n * B)) := hsum_le
    _ < (2 ^ B * 2 ^ n) * (2 * 2 ^ (n * n * B)) :=
        Nat.mul_lt_mul_of_pos_right hmul_lt (by positivity)
    _ = 2 ^ (n * n * B + B + n + 1) := by rw [pow_add, pow_add, pow_add, pow_one]; ring

private lemma isRsdProfileTable_length_le_ssMaxSize {A : List (List Bool)} {j : ℕ}
    (hj : j < ssActiveCount (lineGraphVerts A).length
      (lineGraphEdges (lineGraphVerts A)) (2 * (A.length - 1)) - 1 -
      ssMinPrefix (2 * (A.length - 1)) A.length + 1) :
    (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
      (2 * (A.length - 1)) A.length j).length ≤ ssMaxSize A := by
  dsimp only [ssMaxSize]
  rw [isRsdProfileTable_length, ssTotalSize_eq, ssTotalSize_eq]
  omega

/-- **Saban–Sethuraman (2015) counting Turing reduction**:
`ZeroOnePermanent ≤_T^#P rsdLotteryEntry`, unconditionally under standard Lean axioms. -/
theorem countingTuringReducible_zeroOnePermanent_rsdLotteryEntry :
    CountingTuringReducible encBoolTable encRsdQuery ZeroOnePermanent rsdLotteryEntry := by
  let bound : List (List Bool) → ℕ := fun A ↦ bitBlockWidth (ssMaxSize A)
  have hbound : ComputableInPolyTime bound encBoolTable encUnary :=
    computableInPolyTime_bitBlockWidth.comp' computableInPolyTime_ssMaxSize
  refine PolyTimeOracleProgram.of_batchNatBits ssQueriesRsd bound ssCombineRsd
    computableInPolyTime_ssQueriesRsd hbound computableInPolyTime_ssCombineRsd ?_ ssCombineRsd_spec
  intro A q hq
  unfold ssQueriesRsd at hq
  dsimp only at hq
  split_ifs at hq with hlt
  · simp only [List.mem_map, List.mem_range] at hq
    rcases hq with ⟨j, hj, rfl⟩
    have hle_fact := rsdLotteryEntry_le_factorial
      (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
        (2 * (A.length - 1)) A.length j, 0, 0)
    have hlen_le := isRsdProfileTable_length_le_ssMaxSize hj
    exact (Nat.size_le_size hle_fact).trans (Nat.size_le_size (Nat.factorial_le hlen_le))
  · simp at hq

/-- **Saban–Sethuraman (2015) `#P`-hardness**:
computing an RSD lottery entry is `#P`-hard under polynomial-time counting Turing reductions,
unconditionally under standard Lean axioms (`main.tex:226`). -/
theorem rsdLotteryEntry_countingTuringHard :
    CountingTuringHard encRsdQuery rsdLotteryEntry :=
  sharpPMetricHard_trans_countingTuring
    zeroOnePermanent_sharpPMetricComplete.2
    countingTuringReducible_zeroOnePermanent_rsdLotteryEntry

/-- **Section 3 counting Turing reduction (value setting)**:
`ZeroOnePermanent ≤_T^#P scaledExpectedSW`, unconditionally under standard Lean axioms. -/
theorem countingTuringReducible_zeroOnePermanent_scaledExpectedSW :
    CountingTuringReducible encBoolTable encValueTable ZeroOnePermanent scaledExpectedSW := by
  let bound : List (List Bool) → ℕ := fun A ↦
    ssMaxSize A * ssMaxSize A * bitBlockWidth (ssMaxSize A) +
      bitBlockWidth (ssMaxSize A) + ssMaxSize A
  let combine : List (List Bool) × List ℕ → ℕ := fun x ↦
    ssCombineRsd (x.1, ((ssQueriesRsd x.1).zip x.2).map section3ExtractSW)
  have hBMax : ComputableInPolyTime (fun A ↦ bitBlockWidth (ssMaxSize A)) encBoolTable encUnary :=
    computableInPolyTime_bitBlockWidth.comp' computableInPolyTime_ssMaxSize
  have hbound : ComputableInPolyTime bound encBoolTable encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' computableInPolyTime_ssMaxSize
            computableInPolyTime_ssMaxSize) hBMax)
        hBMax)
      computableInPolyTime_ssMaxSize
  have hqueries : ComputableInPolyTime ssQueriesSW encBoolTable (encList encValueTable) :=
    (ComputableInPolyTime.map
      (computableInPolyTime_section3ValueTable.comp'
        (ComputableInPolyTime.fst encProfileTable (encPair encNat encNat)))).comp'
      computableInPolyTime_ssQueriesRsd
  have hcombine : ComputableInPolyTime combine
      (encPair encBoolTable (encList encNat)) encNat := by
    have hzip := (ComputableInPolyTime.zip encRsdQuery encNat).comp'
      ((computableInPolyTime_ssQueriesRsd.comp'
        (ComputableInPolyTime.fst encBoolTable (encList encNat))).prod
        (ComputableInPolyTime.snd encBoolTable (encList encNat)))
    have hmapped := (ComputableInPolyTime.map computableInPolyTime_section3ExtractSW).comp' hzip
    exact computableInPolyTime_ssCombineRsd.comp'
      ((ComputableInPolyTime.fst encBoolTable (encList encNat)).prod hmapped)
  refine PolyTimeOracleProgram.of_batchNatBits ssQueriesSW bound combine
    hqueries hbound hcombine ?_ ?_
  · intro A V hV
    unfold ssQueriesSW ssQueriesRsd at hV
    dsimp only at hV
    split_ifs at hV with hlt
    · simp only [List.mem_map, List.mem_range] at hV
      rcases hV with ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hP := isRsdProfileTable_valid (lineGraphVerts A).length
        (lineGraphEdges (lineGraphVerts A)) (2 * (A.length - 1)) A.length j
      have hlen_le := isRsdProfileTable_length_le_ssMaxSize hj
      have hB_le : bitBlockWidth
          (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)) A.length j).length ≤ bitBlockWidth (ssMaxSize A) :=
        Nat.size_le_size (Nat.factorial_le hlen_le)
      have hsz := scaledExpectedSW_section3_size_le hP
      have hmul_le :
          (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)) A.length j).length *
          (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)) A.length j).length *
          bitBlockWidth
            (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
              (2 * (A.length - 1)) A.length j).length ≤
          ssMaxSize A * ssMaxSize A * bitBlockWidth (ssMaxSize A) :=
        Nat.mul_le_mul (Nat.mul_le_mul hlen_le hlen_le) hB_le
      dsimp only [bound]
      omega
    · simp at hV
  · intro A
    dsimp only [combine, ssQueriesSW]
    have hzip : ((ssQueriesRsd A).zip
        (((ssQueriesRsd A).map fun q ↦ section3ValueTable q.1).map scaledExpectedSW)).map
          section3ExtractSW = (ssQueriesRsd A).map rsdLotteryEntry := by
      rw [List.map_map]
      have hgen : ∀ (l : List RsdQuery),
          (l.zip (l.map fun q ↦ scaledExpectedSW (section3ValueTable q.1))).map section3ExtractSW =
            l.map rsdLotteryEntry := by
        intro l
        induction l with
        | nil => rfl
        | cons q qs ih =>
          simp only [List.map_cons, List.zip_cons_cons, section3ExtractSW_spec, ih]
      exact hgen (ssQueriesRsd A)
    rw [hzip, ssCombineRsd_spec]

/-- **Section 3 counting Turing reduction (metric cost setting)**:
`ZeroOnePermanent ≤_T^#P scaledExpectedSC`, unconditionally under standard Lean axioms. -/
theorem countingTuringReducible_zeroOnePermanent_scaledExpectedSC :
    CountingTuringReducible encBoolTable encMetricCostTable ZeroOnePermanent scaledExpectedSC := by
  let bound : List (List Bool) → ℕ := fun A ↦
    ssMaxSize A * ssMaxSize A * bitBlockWidth (ssMaxSize A) +
      bitBlockWidth (ssMaxSize A) + ssMaxSize A + 1
  let combine : List (List Bool) × List ℕ → ℕ := fun x ↦
    ssCombineRsd (x.1, ((ssQueriesRsd x.1).zip x.2).map section3ExtractSC)
  have hBMax : ComputableInPolyTime (fun A ↦ bitBlockWidth (ssMaxSize A)) encBoolTable encUnary :=
    computableInPolyTime_bitBlockWidth.comp' computableInPolyTime_ssMaxSize
  have hbound : ComputableInPolyTime bound encBoolTable encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_mul' computableInPolyTime_ssMaxSize
              computableInPolyTime_ssMaxSize) hBMax)
          hBMax)
        computableInPolyTime_ssMaxSize)
      (ComputableInPolyTime.const 1)
  have hqueries : ComputableInPolyTime ssQueriesSC encBoolTable (encList encMetricCostTable) :=
    (ComputableInPolyTime.map
      (computableInPolyTime_section3MetricCostTable.comp'
        (ComputableInPolyTime.fst encProfileTable (encPair encNat encNat)))).comp'
      computableInPolyTime_ssQueriesRsd
  have hcombine : ComputableInPolyTime combine
      (encPair encBoolTable (encList encNat)) encNat := by
    have hzip := (ComputableInPolyTime.zip encRsdQuery encNat).comp'
      ((computableInPolyTime_ssQueriesRsd.comp'
        (ComputableInPolyTime.fst encBoolTable (encList encNat))).prod
        (ComputableInPolyTime.snd encBoolTable (encList encNat)))
    have hmapped := (ComputableInPolyTime.map computableInPolyTime_section3ExtractSC).comp' hzip
    exact computableInPolyTime_ssCombineRsd.comp'
      ((ComputableInPolyTime.fst encBoolTable (encList encNat)).prod hmapped)
  refine PolyTimeOracleProgram.of_batchNatBits ssQueriesSC bound combine
    hqueries hbound hcombine ?_ ?_
  · intro A C hC
    unfold ssQueriesSC ssQueriesRsd at hC
    dsimp only at hC
    split_ifs at hC with hlt
    · simp only [List.mem_map, List.mem_range] at hC
      rcases hC with ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hP := isRsdProfileTable_valid (lineGraphVerts A).length
        (lineGraphEdges (lineGraphVerts A)) (2 * (A.length - 1)) A.length j
      have hlen_le := isRsdProfileTable_length_le_ssMaxSize hj
      have hB_le : bitBlockWidth
          (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)) A.length j).length ≤ bitBlockWidth (ssMaxSize A) :=
        Nat.size_le_size (Nat.factorial_le hlen_le)
      have hsz := scaledExpectedSC_section3_size_le hP
      have hmul_le :
          (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)) A.length j).length *
          (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
            (2 * (A.length - 1)) A.length j).length *
          bitBlockWidth
            (isRsdProfileTable (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
              (2 * (A.length - 1)) A.length j).length ≤
          ssMaxSize A * ssMaxSize A * bitBlockWidth (ssMaxSize A) :=
        Nat.mul_le_mul (Nat.mul_le_mul hlen_le hlen_le) hB_le
      dsimp only [bound]
      omega
    · simp at hC
  · intro A
    dsimp only [combine, ssQueriesSC]
    have hzip : ((ssQueriesRsd A).zip
        (((ssQueriesRsd A).map fun q ↦ section3MetricCostTable q.1).map scaledExpectedSC)).map
          section3ExtractSC = (ssQueriesRsd A).map rsdLotteryEntry := by
      rw [List.map_map]
      have hgen : ∀ (l : List RsdQuery),
          (l.zip (l.map fun q ↦ scaledExpectedSC (section3MetricCostTable q.1))).map
            section3ExtractSC = l.map rsdLotteryEntry := by
        intro l
        induction l with
        | nil => rfl
        | cons q qs ih =>
          simp only [List.map_cons, List.zip_cons_cons, section3ExtractSC_spec, ih]
      exact hgen (ssQueriesRsd A)
    rw [hzip, ssCombineRsd_spec]

/-- **Theorem 1, value setting (`main.tex:262-264`)**:
computing the expected social welfare of RSD (`n! · E[SW(RSD)]`, linked to `rsdSW` via
`scaledExpectedSW_cast_eq`) is `#P`-hard under polynomial-time counting Turing reductions. -/
theorem expectedSW_countingTuringHard :
    CountingTuringHard encValueTable scaledExpectedSW :=
  sharpPMetricHard_trans_countingTuring
    zeroOnePermanent_sharpPMetricComplete.2
    countingTuringReducible_zeroOnePermanent_scaledExpectedSW

/-- **Theorem 1, metric cost setting (`main.tex:262-264`)**:
computing the expected social cost of RSD (`n! · E[SC(RSD)]`, linked to `rsdSC` on bipartite
metric spaces via `scaledExpectedSC_cast_eq` and `ssQueriesSC_isBipartiteMetric`) is `#P`-hard
under polynomial-time counting Turing reductions. -/
theorem expectedSC_countingTuringHard :
    CountingTuringHard encMetricCostTable scaledExpectedSC :=
  sharpPMetricHard_trans_countingTuring
    zeroOnePermanent_sharpPMetricComplete.2
    countingTuringReducible_zeroOnePermanent_scaledExpectedSC

/-- **Theorem 1 (`main.tex:262-264`)**:
computing the expected social welfare in the value setting and computing the expected social cost
in the metric cost setting are both `#P`-hard under polynomial-time counting Turing reductions. -/
theorem expectedSW_and_expectedSC_sharpP_hard :
    CountingTuringHard encValueTable scaledExpectedSW ∧
      CountingTuringHard encMetricCostTable scaledExpectedSC :=
  ⟨expectedSW_countingTuringHard, expectedSC_countingTuringHard⟩

/-- Collapse corollary (value setting): if `scaledExpectedSW` is computable in polynomial time,
then every `#P` counting problem is computable in polynomial time (`FP`). -/
theorem expectedSW_polyTime_implies_sharpP_eq_FP
    (hpoly : ComputableInPolyTime scaledExpectedSW encValueTable encNat)
    {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (hf : f ∈ SharpP enc) :
    ComputableInPolyTime f enc encNat :=
  (expectedSW_countingTuringHard enc f hf).computableInPolyTime_of_decoder
    decoderValueTable hpoly

/-- Collapse corollary (metric cost setting): if `scaledExpectedSC` is computable in polynomial
time, then every `#P` counting problem is computable in polynomial time (`FP`). -/
theorem expectedSC_polyTime_implies_sharpP_eq_FP
    (hpoly : ComputableInPolyTime scaledExpectedSC encMetricCostTable encNat)
    {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} (hf : f ∈ SharpP enc) :
    ComputableInPolyTime f enc encNat :=
  (expectedSC_countingTuringHard enc f hf).computableInPolyTime_of_decoder
    decoderMetricCostTable hpoly

end Papers.arxiv_2405_14316
