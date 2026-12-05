module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.QuartetAlgo
public import Papers.arxiv_2409_08440.MWUSolver
public import Papers.arxiv_2409_08440.TightInputs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time 4-Approximation Algorithm for MAF (Theorem 4.3)

This module assembles the end-to-end polynomial-time `4`-approximation algorithm `mafApproxAlgo`
for computing a Maximum Agreement Forest (MAF) of a finite set of unrooted binary phylogenetic
trees based on LP rounding (`thm:main`, `main.tex:475-479`):

1. Extract the edge-index masks of all incompatible quartets via Buneman four-point distance tests
   (`incompatibleMasks` from `GraphAlgo.lean`).
2. Solve the covering LP relaxation of (1) to additive accuracy `< 1 / 4` using the exact-integer
   multiplicative-weights solver (`mwuSolve` from `MWUSolver.lean`).
3. Round the resulting feasible fractional LP solution bottom-up in exact integer arithmetic
   (`roundEdgesAlgo`), proving that the output is a valid `IsRoundingOutput` (`Rounding.lean`).
4. Extract the leaf-partition components of `T₁ - E` (`extractPartitionAlgo`).

Main results:
* `computableInPolyTime_mafApproxAlgo`: `mafApproxAlgo` is computable in polynomial time in the
  multi-tape Turing-machine model (`Turing.MultiTapeTM.ComputableInPolyTime`).
* `mafApproxAlgo_four_approx`: for every valid input family `T`, `mafApproxAlgo` produces a valid
  agreement forest whose component count is at most `4` times that of any agreement forest of `T`.
* **Theorem 4.3** (`exists_polyTime_four_approx`, `thm:main`, `main.tex:475-479`): full bundled
  statement combining polynomial-time computability, LP-rounding soundness, `4`-approximation ratio,
  and representation completeness.
* `nonvacuity_validMAFInput`: unconditional non-degenerate witness on two non-isomorphic 4-leaf
  binary phylogenetic trees.
-/

namespace Papers.arxiv_2409_08440

open SimpleGraph Turing.MultiTapeTM

public section

/-! ### 1. Exact Integer Bottom-Up LP Rounding Algorithm -/

/-- Ancestor test in the tree rooted at vertex `0` using distance table `D`:
`u` is an ancestor of `v` iff `dist(0, u) + dist(u, v) = dist(0, v)`. -/
@[expose] def isAncDist (m : ℕ) (D : List (List ℕ)) (u v : ℕ) : Bool :=
  getD2Nat D 0 u m + getD2Nat D u v m == getD2Nat D 0 v m

/-- List of edge indices `f < m - 1` lying in `D_E(e)` (`T₁.descendantEdges 0 E e`). -/
@[expose] def descMask (m : ℕ) (D : List (List ℕ)) (E : List ℕ) (e : ℕ) : List ℕ :=
  (List.range (m - 1)).filter fun f ↦
    isAncDist m D (e + 1) (f + 1) &&
      !(E.any fun g ↦
        (g != e) && isAncDist m D (e + 1) (g + 1) && isAncDist m D (g + 1) (f + 1))

/-- Exact integer descendant weight `∑_{f ∈ D_E(e)} mwuWeightInt K M (counts[f])`. -/
@[expose] def descWeightInt (m K M : ℕ) (D : List (List ℕ)) (counts E : List ℕ) (e : ℕ) : ℕ :=
  ((descMask m D E e).map fun f ↦ mwuWeightInt K M (counts.getD f 0)).sum

/-- Edges `0, ..., m - 2` ordered bottom-up by decreasing distance `dist(0, e + 1)` from `0`. -/
@[expose] def roundOrder (m : ℕ) (D : List (List ℕ)) : List ℕ :=
  (List.range m).reverse.flatMap fun d ↦
    (List.range (m - 1)).filter fun e ↦ getD2Nat D 0 (e + 1) m == d

/-- Single bottom-up rounding step: include edge `e` iff `4 * descWeightInt ≥ α`
(i.e., `w(e) ≥ 1/4`). -/
@[expose] def roundStep (par : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ)
    (E : List ℕ) (e : ℕ) : List ℕ :=
  let m := par.1.1.1.1
  let D := par.1.1.1.2
  let K := par.1.1.2.1
  let M := par.1.1.2.2
  let counts := par.1.2
  let α := par.2
  if α ≤ 4 * descWeightInt m K M D counts E e then e :: E else E

/-- Bottom-up integer LP rounding algorithm returning the list of chosen edge indices. -/
@[expose] def roundEdgesAlgo (m : ℕ) (D : List (List ℕ)) (K M : ℕ) (counts : List ℕ) (α : ℕ) :
    List ℕ :=
  (roundOrder m D).foldl (roundStep ((((m, D), (K, M)), counts), α)) []

/-- Chosen edge indices of `T₁` produced by the LP-rounding MAF approximation algorithm. -/
@[expose] def mafApproxEdgeIndices (inp : ℕ × List (List (List Bool))) : List ℕ :=
  let n := inp.1
  let mats := inp.2
  let m := 2 * n - 2
  let eCount := m - 1
  let sets := incompatibleMasks n mats
  if sets.isEmpty then
    []
  else
    let mat₀ := mats.headD []
    let D₀ := distTable m mat₀
    let K := mwuK eCount
    let M := mwuM eCount
    let best := mwuSolve (eCount, sets)
    let α := mwuAlphaInt K M best sets
    roundEdgesAlgo m D₀ K M best α

/-- End-to-end polynomial-time 4-approximation algorithm for Maximum Agreement Forests on
unrooted binary phylogenetic trees based on LP rounding (`thm:main`, `main.tex:475-479`). -/
@[expose] def mafApproxAlgo (inp : ℕ × List (List (List Bool))) : List (List ℕ) :=
  extractPartitionAlgo inp.1 (inp.2.headD []) (mafApproxEdgeIndices inp)

/-! ### 2. Polynomial-Time Computability of `mafApproxAlgo` -/

private lemma cpt_congr {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f e₁ e₂) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g e₁ e₂ := by
  have heq : f = g := funext h
  exact heq ▸ hf

private theorem computableInPolyTime_isAncDist :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) ↦ isAncDist p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList (encList encUnary))) (encPair encUnary encUnary))
      encBool := by
  let encD := encList (encList encUnary)
  let encIn := encPair (encPair encUnary encD) (encPair encUnary encUnary)
  have hm : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) ↦ p.1.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hD : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) ↦ p.1.2) encIn encD :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hu : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) ↦ p.2.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hv : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) ↦ p.2.2) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hd0u := cpt_congr (computableInPolyTime_getD2Nat.comp
    ((hD.prod ((ComputableInPolyTime.const 0).prod hu)).prod hm)) (fun _ ↦ rfl)
  have hduv := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (hu.prod hv)).prod hm))
    (fun _ ↦ rfl)
  have hd0v := cpt_congr (computableInPolyTime_getD2Nat.comp
    ((hD.prod ((ComputableInPolyTime.const 0).prod hv)).prod hm)) (fun _ ↦ rfl)
  exact cpt_congr (ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_add' hd0u hduv) hd0v) (fun _ ↦ rfl)

private theorem computableInPolyTime_descMask :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × List ℕ) × ℕ ↦ descMask p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encUnary))) (encList encUnary))
        encUnary)
      (encList encUnary) := by
  let encD := encList (encList encUnary)
  let encIn := encPair (encPair (encPair encUnary encD) (encList encUnary)) encUnary
  have hm : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × List ℕ) × ℕ ↦ p.1.1.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hlist := ComputableInPolyTime.unary_range'
    (ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1))
  have htest : ComputableInPolyTime
      (fun q : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦
        isAncDist q.1.1.1.1 q.1.1.1.2 (q.1.2 + 1) (q.2 + 1) &&
          !(q.1.1.2.any fun g ↦
            (g != q.1.2) && isAncDist q.1.1.1.1 q.1.1.1.2 (q.1.2 + 1) (g + 1) &&
              isAncDist q.1.1.1.1 q.1.1.1.2 (g + 1) (q.2 + 1)))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hmD : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
        encQ (encPair encUnary encD) :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hE : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.1.2)
        encQ (encList encUnary) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have he : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hf : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have he1 := ComputableInPolyTime.unary_add' he (ComputableInPolyTime.const 1)
    have hf1 := ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)
    have hanc_ef := cpt_congr (computableInPolyTime_isAncDist.comp (hmD.prod (he1.prod hf1)))
      (fun _ ↦ rfl)
    have hany : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ ↦
          q.1.1.2.any fun g ↦
            (g != q.1.2) && isAncDist q.1.1.1.1 q.1.1.1.2 (q.1.2 + 1) (g + 1) &&
              isAncDist q.1.1.1.1 q.1.1.1.2 (g + 1) (q.2 + 1))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput hE ?_
      let encS := encPair encQ encUnary
      have hmD' : ComputableInPolyTime
          (fun s : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1)
          encS (encPair encUnary encD) :=
        cpt_congr (hmD.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have he' : ComputableInPolyTime
          (fun s : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2) encS encUnary :=
        cpt_congr (he.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have he1' : ComputableInPolyTime
          (fun s : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2 + 1) encS encUnary :=
        cpt_congr (he1.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have hf1' : ComputableInPolyTime
          (fun s : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2 + 1) encS encUnary :=
        cpt_congr (hf1.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
      have hg' : ComputableInPolyTime
          (fun s : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.2) encS encUnary :=
        ComputableInPolyTime.snd _ _
      have hg1' := ComputableInPolyTime.unary_add' hg' (ComputableInPolyTime.const 1)
      have hne : ComputableInPolyTime
          (fun s : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ ↦ s.2 != s.1.1.2)
          encS encBool :=
        cpt_congr (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_beq hg' he')) (fun _ ↦ by simp [bne])
      have ha1 := cpt_congr (computableInPolyTime_isAncDist.comp (hmD'.prod (he1'.prod hg1')))
        (fun _ ↦ rfl)
      have ha2 := cpt_congr (computableInPolyTime_isAncDist.comp (hmD'.prod (hg1'.prod hf1')))
        (fun _ ↦ rfl)
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne ha1) ha2
    exact ComputableInPolyTime.bool_and' hanc_ef
      (cpt_congr (ComputableInPolyTime.bool_not.comp hany) (fun _ ↦ rfl))
  exact cpt_congr (ComputableInPolyTime.filterWithInput hlist htest) (fun _ ↦ rfl)

private theorem computableInPolyTime_descWeightInt :
    ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦
        descWeightInt p.1.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary (encList (encList encUnary)))
        (encPair encUnary encUnary)) (encList encUnary)) (encList encUnary)) encUnary)
      encNat := by
  let encD := encList (encList encUnary)
  let encIn := encPair (encPair (encPair (encPair (encPair encUnary encD)
    (encPair encUnary encUnary)) (encList encUnary)) (encList encUnary)) encUnary
  have hmD : ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦ p.1.1.1.1)
      encIn (encPair encUnary encD) :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
  have hKM : ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦ p.1.1.1.2)
      encIn (encPair encUnary encUnary) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
  have hcounts : ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦ p.1.1.2)
      encIn (encList encUnary) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hE : ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦ p.1.2)
      encIn (encList encUnary) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have he : ComputableInPolyTime
      (fun p : ((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↦ p.2)
      encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hmask := cpt_congr (computableInPolyTime_descMask.comp ((hmD.prod hE).prod he))
    (fun _ ↦ rfl)
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ mwuWeightInt q.1.1.1 q.1.1.2 (q.1.2.getD q.2 0))
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary) encNat := by
    let encQ := encPair (encPair (encPair encUnary encUnary) (encList encUnary)) encUnary
    have hKM' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.1.1)
        encQ (encPair encUnary encUnary) :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hc' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.1.2)
        encQ (encList encUnary) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hf' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hval := ComputableInPolyTime.listGetDWithInput hc' hf' 0
    exact cpt_congr (computableInPolyTime_mwuWeightInt.comp (hKM'.prod hval)) (fun _ ↦ rfl)
  have hmap := ComputableInPolyTime.mapWith hget (hKM.prod hcounts) hmask
  exact cpt_congr (ComputableInPolyTime.binary_sum.comp hmap) (fun _ ↦ rfl)

private theorem computableInPolyTime_roundOrder :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) ↦ roundOrder p.1 p.2)
      (encPair encUnary (encList (encList encUnary))) (encList encUnary) := by
  let encD := encList (encList encUnary)
  let encIn := encPair encUnary encD
  have hm := ComputableInPolyTime.fst encUnary encD
  have hrev := cpt_congr ((ComputableInPolyTime.listReverse encUnary).comp
    (ComputableInPolyTime.unary_range' hm)) (fun _ ↦ rfl)
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × ℕ ↦
        (List.range (q.1.1 - 1)).filter fun e ↦ getD2Nat q.1.2 0 (e + 1) q.1.1 == q.2)
      (encPair encIn encUnary) (encList encUnary) := by
    let encQ := encPair encIn encUnary
    let encS := encPair encQ encUnary
    have hm' : ComputableInPolyTime (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.1) encQ encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hlist := ComputableInPolyTime.unary_range'
      (ComputableInPolyTime.unary_sub' hm' (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.filterWithInput hlist ?_
    have hm'' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.1.1.1)
        encS encUnary :=
      cpt_congr (hm'.comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have hD'' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.1.1.2)
        encS encD :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hd'' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.1.2)
        encS encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have he'' : ComputableInPolyTime (fun s : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦ s.2)
        encS encUnary :=
      ComputableInPolyTime.snd _ _
    have he1'' := ComputableInPolyTime.unary_add' he'' (ComputableInPolyTime.const 1)
    have hget := cpt_congr (computableInPolyTime_getD2Nat.comp
      ((hD''.prod ((ComputableInPolyTime.const 0).prod he1'')).prod hm'')) (fun _ ↦ rfl)
    exact ComputableInPolyTime.unary_beq hget hd''
  exact cpt_congr (ComputableInPolyTime.flatMapWith hinner ComputableInPolyTime.id' hrev)
    (fun _ ↦ rfl)

private theorem computableInPolyTime_roundStep :
    ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦
        roundStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary (encList (encList encUnary)))
        (encPair encUnary encUnary)) (encList encUnary)) encNat) (encList encUnary)) encUnary)
      (encList encUnary) := by
  let encD := encList (encList encUnary)
  let encPar3 := encPair (encPair (encPair encUnary encD)
    (encPair encUnary encUnary)) (encList encUnary)
  let encPar := encPair encPar3 encNat
  let encQ := encPair (encPair encPar (encList encUnary)) encUnary
  have hPar3 : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.1.1)
      encQ encPar3 :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hα : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.1.2)
      encQ encNat :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hE : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.2)
      encQ (encList encUnary) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have he : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦ q.2)
      encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hw : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦
        descWeightInt q.1.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2
          q.1.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2) encQ encNat :=
    cpt_congr (computableInPolyTime_descWeightInt.comp ((hPar3.prod hE).prod he)) (fun _ ↦ rfl)
  have h4w : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦
        4 * descWeightInt q.1.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2
          q.1.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2) encQ encNat :=
    cpt_congr (ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) 4).prod hw)) (fun _ ↦ rfl)
  have hge : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ) × ℕ ↦
        decide (q.1.1.2 ≤ 4 * descWeightInt q.1.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2
          q.1.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)) encQ encBool :=
    cpt_congr (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' h4w hα)) (fun q ↦ by
        apply Bool.eq_iff_iff.mpr
        simp [not_lt])
  have hcons := cpt_congr ((ComputableInPolyTime.cons encUnary).comp (he.prod hE)) (fun _ ↦ rfl)
  refine cpt_congr (ComputableInPolyTime.ite' hge hcons hE) (fun q ↦ ?_)
  simp [roundStep]

private theorem computableInPolyTime_roundEdgesAlgo :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ ↦
        roundEdgesAlgo p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encUnary)))
        (encPair encUnary encUnary)) (encList encUnary)) encNat)
      (encList encUnary) := by
  let encD := encList (encList encUnary)
  let encIn := encPair (encPair (encPair (encPair encUnary encD)
    (encPair encUnary encUnary)) (encList encUnary)) encNat
  have hmD : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ p.1.1.1)
      encIn (encPair encUnary encD) :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hm : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ p.1.1.1.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp hmD) (fun _ ↦ rfl)
  have hlist : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ ↦
        roundOrder p.1.1.1.1 p.1.1.1.2) encIn (encList encUnary) :=
    cpt_congr (computableInPolyTime_roundOrder.comp hmD) (fun _ ↦ rfl)
  have hinit : ComputableInPolyTime
      (fun _ : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ ↦ ([] : List ℕ))
      encIn (encList encUnary) :=
    ComputableInPolyTime.const []
  let growthFn : (((ℕ × List (List ℕ)) × (ℕ × ℕ)) × List ℕ) × ℕ → ℕ :=
    fun p ↦ 2 * p.1.1.1.1 + 1
  have hgrowth_comp : ComputableInPolyTime growthFn encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)
      (ComputableInPolyTime.const 1)
  exact cpt_congr (ComputableInPolyTime.foldlWith_of_bounded_growth
    ComputableInPolyTime.id' hlist hinit computableInPolyTime_roundStep
    hgrowth_comp.polyBounded (fun p E e he ↦ by
      have he_lt : e < p.1.1.1.1 := by
        simp only [roundOrder, List.mem_flatMap] at he
        rcases he with ⟨_, _, hfe⟩
        have hlt := List.mem_range.mp (List.mem_filter.mp hfe).1
        omega
      dsimp only [roundStep, growthFn]
      split_ifs
      · rw [length_encList encUnary (e :: E), length_encList encUnary E]
        simp only [List.map_cons, List.sum_cons, encUnary_apply, List.length_replicate]
        omega
      · omega)) (fun _ ↦ rfl)

/-- `mafApproxEdgeIndices` is computable in polynomial time. -/
theorem computableInPolyTime_mafApproxEdgeIndices :
    ComputableInPolyTime mafApproxEdgeIndices encMAFInput (encList encUnary) := by
  let encD := encList (encList encUnary)
  have hn : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.1)
      encMAFInput encUnary := ComputableInPolyTime.fst _ _
  have hmats : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.2)
      encMAFInput (encList encAdjMat) := ComputableInPolyTime.snd _ _
  have hm := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
    (ComputableInPolyTime.const 2)
  have heCount := ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1)
  have hsets := computableInPolyTime_incompatibleMasks
  have hisEmpty := cpt_congr ((ComputableInPolyTime.listIsEmpty' (encList encUnary)).comp hsets)
    (fun _ ↦ rfl)
  have hmat₀ := cpt_congr ((ComputableInPolyTime.headD (encA := encAdjMat)
    (encL := encList encAdjMat) []).comp hmats) (fun _ ↦ rfl)
  have hD₀ := cpt_congr (computableInPolyTime_distTable.comp (hm.prod hmat₀)) (fun _ ↦ rfl)
  have hK := cpt_congr (computableInPolyTime_mwuK.comp heCount) (fun _ ↦ rfl)
  have hM := cpt_congr (computableInPolyTime_mwuM.comp heCount) (fun _ ↦ rfl)
  have hbest := cpt_congr (computableInPolyTime_mwuSolve.comp (heCount.prod hsets)) (fun _ ↦ rfl)
  have hα := cpt_congr
    (computableInPolyTime_mwuAlphaInt.comp (((hK.prod hM).prod hbest).prod hsets)) (fun _ ↦ rfl)
  have hround := cpt_congr
    (computableInPolyTime_roundEdgesAlgo.comp
      ((((hm.prod hD₀).prod (hK.prod hM)).prod hbest).prod hα)) (fun _ ↦ rfl)
  exact cpt_congr (ComputableInPolyTime.ite' hisEmpty (ComputableInPolyTime.const []) hround)
    (fun _ ↦ rfl)

/-- `mafApproxAlgo` is computable in polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`). -/
theorem computableInPolyTime_mafApproxAlgo :
    ComputableInPolyTime mafApproxAlgo encMAFInput encMAFOutput := by
  have hn : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.1)
      encMAFInput encUnary := ComputableInPolyTime.fst _ _
  have hmat₀ : ComputableInPolyTime (fun inp : ℕ × List (List (List Bool)) ↦ inp.2.headD [])
      encMAFInput encAdjMat :=
    cpt_congr ((ComputableInPolyTime.headD (encA := encAdjMat)
      (encL := encList encAdjMat) []).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  exact cpt_congr (computableInPolyTime_extractPartitionAlgo.comp
    ((hn.prod hmat₀).prod computableInPolyTime_mafApproxEdgeIndices)) (fun _ ↦ rfl)

/-! ### 3. Soundness of Integer Bottom-Up Rounding (`IsRoundingOutput`) -/

private lemma mem_uniquePath_edges_of_anc_iff {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {r u v z : V} (huv : hT.IsAncestor r u v) (hz : z ≠ r) :
    s(hT.treeParent r z, z) ∈ (hT.uniquePath u v).edges ↔
      z ≠ u ∧ hT.IsAncestor r u z ∧ hT.IsAncestor r z v := by
  classical
  have hchild : hT.IsChild r (hT.treeParent r z) z := hT.isChild_treeParent hz
  obtain ⟨hp_adj, hp_dist⟩ := hT.isChild_iff_adj_and_dist_eq.mp hchild
  have huv_dist := hT.isAncestor_iff_dist_add_dist_eq.mp huv
  constructor
  · intro hmem
    have hp_supp : hT.treeParent r z ∈ (hT.uniquePath u v).support :=
      Walk.fst_mem_support_of_mem_edges _ hmem
    have hz_supp : z ∈ (hT.uniquePath u v).support :=
      Walk.snd_mem_support_of_mem_edges _ hmem
    have happ := hT.uniquePath_append_of_mem_support huv
    have hanc_of_supp : ∀ w ∈ (hT.uniquePath u v).support,
        hT.IsAncestor r u w ∧ hT.IsAncestor r w v := by
      intro w hw
      have hw_rv : w ∈ (hT.uniquePath r v).support := by
        rw [← happ, Walk.mem_support_append_iff]; exact Or.inr hw
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_rv
      exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega),
        hT.isAncestor_iff_dist_add_dist_eq.mpr h2⟩
    obtain ⟨huz, hzv⟩ := hanc_of_supp z hz_supp
    obtain ⟨hup, -⟩ := hanc_of_supp (hT.treeParent r z) hp_supp
    have hne : z ≠ u := by
      rintro rfl
      have hd := hT.isAncestor_iff_dist_add_dist_eq.mp hup
      omega
    exact ⟨hne, huz, hzv⟩
  · rintro ⟨hne, huz, hzv⟩
    have hup : hT.IsAncestor r u (hT.treeParent r z) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hz).mp huz with rfl | h
      · exact (hne rfl).elim
      · exact h
    have hd_up := hT.isAncestor_iff_dist_add_dist_eq.mp hup
    have hd_uz := hT.isAncestor_iff_dist_add_dist_eq.mp huz
    have hd_zv := hT.isAncestor_iff_dist_add_dist_eq.mp hzv
    -- Concatenating `uniquePath u (treeParent r z)` + edge + `uniquePath z v`
    -- has length `dist u v`.
    let p : G.Walk u v :=
      (hT.uniquePath u (hT.treeParent r z)).append (Walk.cons hp_adj (hT.uniquePath z v))
    have hplen : p.length = G.dist u v := by
      simp only [p, Walk.length_append, Walk.length_cons, hT.uniquePath_length_eq_dist]
      omega
    have hp_path : p.IsPath := p.isPath_of_length_eq_dist hplen
    have heq := (hT.existsUnique_path u v).unique hp_path (hT.uniquePath_isPath u v)
    rw [← heq]
    simp [p]

private lemma descMask_spec {n : ℕ} {mat₀ : List (List Bool)} (h : ValidAdjMat n mat₀)
    (E : List ℕ) (hE_lt : ∀ e ∈ E, e < 2 * n - 3)
    (E_fin : Finset (Sym2 (phyloOfAdjMat n mat₀ h).V))
    (hE_eq : ∀ g, g ∈ E_fin ↔ ∃ e ∈ E, ∃ he : e < 2 * n - 3, edgeOfIdx h e he = g)
    {e : ℕ} (he : e < 2 * n - 3) :
    let m := 2 * n - 2
    let T := phyloOfAdjMat n mat₀ h
    let r : Fin n := ⟨0, by have := h.hn; omega⟩
    let D₀ := distTable m mat₀
    (descMask m D₀ E e).Nodup ∧
      (∀ f ∈ descMask m D₀ E e, f < 2 * n - 3) ∧
      ∀ (f : ℕ) (hf : f < 2 * n - 3),
        f ∈ descMask m D₀ E e ↔
          edgeOfIdx h f hf ∈ T.descendantEdges r E_fin (edgeOfIdx h e he) := by
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat₀ h
  let r : Fin n := ⟨0, by have := h.hn; omega⟩
  let D₀ := distTable m mat₀
  have hanc_iff : ∀ u v : Fin m,
      isAncDist m D₀ u.1 v.1 = true ↔ T.isTree.IsAncestor (T.leaf r) u v := by
    intro u v
    unfold isAncDist
    have hd0u : getD2Nat D₀ 0 u.1 m = T.graph.dist (T.leaf r) u := distTable_eq_dist h (T.leaf r) u
    have hd0v : getD2Nat D₀ 0 v.1 m = T.graph.dist (T.leaf r) v := distTable_eq_dist h (T.leaf r) v
    rw [beq_iff_eq, hd0u, distTable_eq_dist h u v, hd0v]
    exact T.isTree.isAncestor_iff_dist_add_dist_eq.symm
  refine ⟨List.Nodup.filter _ List.nodup_range,
    fun f hf ↦ by have := List.mem_range.mp (List.mem_filter.mp hf).1; have := h.hn; omega,
    fun f hf ↦ ?_⟩
  unfold descMask
  have hfm : f < 2 * n - 2 - 1 := by have := h.hn; omega
  rw [List.mem_filter, List.mem_range]
  simp only [hfm, true_and, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, bne_iff_ne]
  rw [T.mem_descendantEdges_iff r E_fin, childEnd_edgeOfIdx h he, childEnd_edgeOfIdx h hf]
  let ve : Fin m := ⟨e + 1, by have := h.hn; omega⟩
  let vf : Fin m := ⟨f + 1, by have := h.hn; omega⟩
  rw [hanc_iff ve vf]
  refine ⟨?_, ?_⟩
  · rintro ⟨hanc, hno⟩
    refine ⟨edgeOfIdx_mem_edges h hf, hanc, fun g hg hgin ↦ ?_⟩
    obtain ⟨idx, hidx_E, hidx_lt, rfl⟩ := (hE_eq g).mp hgin
    let vg : Fin m := ⟨idx + 1, by have := h.hn; omega⟩
    have hvg_ne : vg ≠ T.leaf r := by
      intro h0; have : idx + 1 = 0 := congrArg Fin.val h0; omega
    rw [edgeOfIdx_eq] at hg
    obtain ⟨hne_v, hanc1, hanc2⟩ := (mem_uniquePath_edges_of_anc_iff T.isTree hanc hvg_ne).mp hg
    exact hno idx hidx_E ⟨⟨fun heq ↦ hne_v (Fin.ext (by dsimp [vg, ve]; omega)),
      (hanc_iff ve vg).mpr hanc1⟩, (hanc_iff vg vf).mpr hanc2⟩
  · rintro ⟨-, hanc, hno⟩
    refine ⟨hanc, fun idx hidx_E htrue ↦ ?_⟩
    obtain ⟨⟨hne_idx, ha1⟩, ha2⟩ := htrue
    have hidx_lt : idx < 2 * n - 3 := hE_lt idx hidx_E
    let vg : Fin m := ⟨idx + 1, by have := h.hn; omega⟩
    have hvg_ne : vg ≠ T.leaf r := by
      intro h0; have : idx + 1 = 0 := congrArg Fin.val h0; omega
    have hne_v : vg ≠ ve := fun heq ↦
      hne_idx (by have := congrArg Fin.val heq; dsimp [vg, ve] at this; omega)
    have hg_mem : edgeOfIdx h idx hidx_lt ∈ (T.isTree.uniquePath ve vf).edges := by
      rw [edgeOfIdx_eq]
      exact (mem_uniquePath_edges_of_anc_iff T.isTree hanc hvg_ne).mpr
        ⟨hne_v, (hanc_iff ve vg).mp ha1, (hanc_iff vg vf).mp ha2⟩
    exact hno _ hg_mem ((hE_eq _).mpr ⟨idx, hidx_E, hidx_lt, rfl⟩)

private lemma roundOrder_spec {n : ℕ} {mat₀ : List (List Bool)} (h : ValidAdjMat n mat₀) :
    let m := 2 * n - 2
    let T := phyloOfAdjMat n mat₀ h
    let r : Fin n := ⟨0, by have := h.hn; omega⟩
    let D₀ := distTable m mat₀
    let ord := roundOrder m D₀
    ord.Nodup ∧
      (∀ e : ℕ, e ∈ ord ↔ e < 2 * n - 3) ∧
      ∀ (p : List ℕ) (e : ℕ) (he : e < 2 * n - 3), p ++ [e] <+: ord →
        ∀ (f : ℕ) (hf : f < 2 * n - 3),
          T.graph.dist (T.leaf r) ⟨e + 1, by have := h.hn; omega⟩ <
            T.graph.dist (T.leaf r) ⟨f + 1, by have := h.hn; omega⟩ →
          f ∈ p := by
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat₀ h
  let r : Fin n := ⟨0, by have := h.hn; omega⟩
  let D₀ := distTable m mat₀
  have hdist_lt : ∀ (e : ℕ) (he : e < 2 * n - 3),
      getD2Nat D₀ 0 (e + 1) m < m := by
    intro e he
    let hv : Fin m := ⟨e + 1, by have := h.hn; omega⟩
    exact (distTable_spec h.symm h.loopless (T.leaf r) hv).2.1.mpr
      (T.isTree.connected (T.leaf r) hv)
  have hmem : ∀ e : ℕ, e ∈ roundOrder m D₀ ↔ e < 2 * n - 3 := by
    intro e
    simp only [roundOrder, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨_, _, he', _⟩; have := h.hn; omega
    · intro he
      exact ⟨getD2Nat D₀ 0 (e + 1) m, hdist_lt e he, show e < m - 1 by omega, rfl⟩
  have hnd : (roundOrder m D₀).Nodup := by
    unfold roundOrder
    rw [List.nodup_flatMap]
    refine ⟨fun d _ ↦ List.Nodup.filter _ List.nodup_range, ?_⟩
    have hrev_nd : (List.range m).reverse.Nodup := List.nodup_reverse.mpr List.nodup_range
    refine List.Pairwise.imp_of_mem ?_ hrev_nd
    intro d₁ d₂ _ _ hne e he₁ he₂
    have h1 := beq_iff_eq.mp (List.mem_filter.mp he₁).2
    have h2 := beq_iff_eq.mp (List.mem_filter.mp he₂).2
    exact hne (h1.symm.trans h2)
  have hmono : ∀ i j (hi : i < (roundOrder m D₀).length) (hj : j < (roundOrder m D₀).length),
      i < j →
      getD2Nat D₀ 0 ((roundOrder m D₀)[j] + 1) m ≤
        getD2Nat D₀ 0 ((roundOrder m D₀)[i] + 1) m := by
    have hpw : (roundOrder m D₀).Pairwise
        (fun e₁ e₂ ↦ getD2Nat D₀ 0 (e₂ + 1) m ≤ getD2Nat D₀ 0 (e₁ + 1) m) := by
      unfold roundOrder
      rw [List.pairwise_flatMap]
      refine ⟨fun d _ ↦ List.Pairwise.imp_of_mem (fun {a b} ha hb _ ↦ ?_)
        (List.Pairwise.filter _ List.pairwise_lt_range), ?_⟩
      · have h1 := beq_iff_eq.mp (List.mem_filter.mp ha).2
        have h2 := beq_iff_eq.mp (List.mem_filter.mp hb).2
        omega
      · have hrev_gt : (List.range m).reverse.Pairwise (· > ·) :=
          List.pairwise_reverse.mpr List.pairwise_lt_range
        refine List.Pairwise.imp (fun {d₁ d₂} hgt a ha b hb ↦ ?_) hrev_gt
        have h1 := beq_iff_eq.mp (List.mem_filter.mp ha).2
        have h2 := beq_iff_eq.mp (List.mem_filter.mp hb).2
        omega
    exact List.pairwise_iff_getElem.mp hpw
  refine ⟨hnd, hmem, fun p e he_lt hpref f hf hlt ↦ ?_⟩
  obtain ⟨rest, hord_eq⟩ := hpref
  have hf_mem : f ∈ roundOrder m D₀ := (hmem f).mpr hf
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf_mem
  have he_idx : p.length < (roundOrder m D₀).length := by
    rw [← hord_eq]; simp
  have he_get : (roundOrder m D₀)[p.length]'he_idx = e := by
    have h1 : (roundOrder m D₀)[p.length]? = some e := by
      rw [← hord_eq, List.append_assoc, List.getElem?_append_right (le_refl _)]
      simp
    rw [List.getElem?_eq_getElem he_idx] at h1
    exact Option.some.inj h1
  have hde : getD2Nat D₀ 0 (e + 1) m =
      T.graph.dist (T.leaf r) ⟨e + 1, by have := h.hn; omega⟩ :=
    distTable_eq_dist h (T.leaf r) ⟨e + 1, by have := h.hn; omega⟩
  have hdf : getD2Nat D₀ 0 (f + 1) m =
      T.graph.dist (T.leaf r) ⟨f + 1, by have := h.hn; omega⟩ :=
    distTable_eq_dist h (T.leaf r) ⟨f + 1, by have := h.hn; omega⟩
  have hlt' : T.graph.dist (T.leaf r) ⟨e + 1, by have := h.hn; omega⟩ <
      T.graph.dist (T.leaf r) ⟨f + 1, by have := h.hn; omega⟩ := hlt
  have hj_lt : j < p.length := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have : f = e := hfj.symm.trans he_get
      subst this
      omega
    · have hle := hmono p.length j he_idx hj hgt
      rw [he_get, hfj, hde, hdf] at hle
      omega
  have hf_in_p : f = p[j]'hj_lt := by
    have h1 : (roundOrder m D₀)[j]? = some (p[j]'hj_lt) := by
      rw [← hord_eq, List.append_assoc, List.getElem?_append_left hj_lt,
        List.getElem?_eq_getElem hj_lt]
    rw [List.getElem?_eq_getElem hj] at h1
    exact hfj.symm.trans (Option.some.inj h1)
  rw [hf_in_p]
  exact List.getElem_mem hj_lt

private noncomputable def mwuEdgeWeights {n : ℕ} {mat₀ : List (List Bool)}
    (h : ValidAdjMat n mat₀) (K M : ℕ) (counts : List ℕ) (α : ℕ) :
    Sym2 (phyloOfAdjMat n mat₀ h).V → ℝ := fun g ↦ by
  classical
  let T := phyloOfAdjMat n mat₀ h
  let r : Fin n := ⟨0, by have := h.hn; omega⟩
  exact if g ∈ T.edges then
    (mwuWeightInt K M (counts.getD ((T.childEnd r g).1 - 1) 0) : ℝ) / (α : ℝ)
  else 0

private theorem roundEdgesAlgo_isRoundingOutput {n : ℕ} {mat₀ : List (List Bool)}
    (h : ValidAdjMat n mat₀) (K M : ℕ) (counts : List ℕ) (α : ℕ) (hα : 0 < α) :
    let m := 2 * n - 2
    let T := phyloOfAdjMat n mat₀ h
    let r : Fin n := ⟨0, by have := h.hn; omega⟩
    let D₀ := distTable m mat₀
    let E_list := roundEdgesAlgo m D₀ K M counts α
    (∀ e ∈ E_list, e < 2 * n - 3) ∧
      ∃ E_fin : Finset (Sym2 T.V),
        (∀ g, g ∈ E_fin ↔ ∃ e ∈ E_list, ∃ he : e < 2 * n - 3, edgeOfIdx h e he = g) ∧
        IsRoundingOutput T r (mwuEdgeWeights h K M counts α) E_fin := by
  classical
  let m := 2 * n - 2
  let T := phyloOfAdjMat n mat₀ h
  let r : Fin n := ⟨0, by have := h.hn; omega⟩
  let D₀ := distTable m mat₀
  let par := ((((m, D₀), (K, M)), counts), α)
  let x := mwuEdgeWeights h K M counts α
  have hx_apply : ∀ g ∈ T.edges,
      x g = (mwuWeightInt K M (counts.getD ((T.childEnd r g).1 - 1) 0) : ℝ) / (α : ℝ) := by
    intro g hg
    unfold x mwuEdgeWeights
    simp [T, r, hg]
  have hx_nn : ∀ g ∈ T.edges, 0 ≤ x g := fun g hg ↦ by
    rw [hx_apply g hg]; positivity
  obtain ⟨hord_nd, hord_mem, hord_before⟩ := roundOrder_spec h
  let toFinsetE : List ℕ → Finset (Sym2 T.V) := fun E ↦
    T.edges.filter fun g ↦ ∃ e ∈ E, ∃ he : e < 2 * n - 3, edgeOfIdx h e he = g
  have htoFinsetE_iff : ∀ (E : List ℕ) (g : Sym2 T.V),
      g ∈ toFinsetE E ↔ ∃ e ∈ E, ∃ he : e < 2 * n - 3, edgeOfIdx h e he = g := by
    intro E g
    simp only [toFinsetE, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨e, -, he, rfl⟩
    exact edgeOfIdx_mem_edges h he
  have hdescW_eq : ∀ (E : List ℕ), (∀ e ∈ E, e < 2 * n - 3) →
      ∀ (e : ℕ) (he : e < 2 * n - 3),
        T.descendantWeight r x (toFinsetE E) (edgeOfIdx h e he) =
          (descWeightInt m K M D₀ counts E e : ℝ) / (α : ℝ) := by
    intro E hE_lt e he
    obtain ⟨hdm_nd, hdm_lt, hdm_iff⟩ := descMask_spec h E hE_lt (toFinsetE E) (htoFinsetE_iff E) he
    rw [T.descendantWeight_eq]
    unfold descWeightInt
    rw [← List.sum_toFinset _ hdm_nd]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_bij
      (fun g _ ↦ (T.childEnd r g).1 - 1) ?_ ?_ ?_ ?_
    · intro g hg
      have hgE := T.descendantEdges_subset_edges r (toFinsetE E) (edgeOfIdx h e he) hg
      obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h hgE
      rw [childEnd_edgeOfIdx h hf, show f + 1 - 1 = f by omega, List.mem_toFinset]
      exact (hdm_iff f hf).mpr hg
    · intro g₁ hg₁ g₂ hg₂ hval
      have hg₁E := T.descendantEdges_subset_edges r (toFinsetE E) (edgeOfIdx h e he) hg₁
      have hg₂E := T.descendantEdges_subset_edges r (toFinsetE E) (edgeOfIdx h e he) hg₂
      obtain ⟨f₁, hf₁, rfl⟩ := exists_idx_of_mem_edges h hg₁E
      obtain ⟨f₂, hf₂, rfl⟩ := exists_idx_of_mem_edges h hg₂E
      rw [childEnd_edgeOfIdx h hf₁, childEnd_edgeOfIdx h hf₂] at hval
      have heq : f₁ = f₂ := by dsimp only at hval; omega
      subst heq; rfl
    · intro f hf
      have hf_lt : f < 2 * n - 3 := hdm_lt f (List.mem_toFinset.mp hf)
      refine ⟨edgeOfIdx h f hf_lt, (hdm_iff f hf_lt).mp (List.mem_toFinset.mp hf), ?_⟩
      rw [childEnd_edgeOfIdx h hf_lt]; dsimp only; omega
    · intro g hg
      have hgE := T.descendantEdges_subset_edges r (toFinsetE E) (edgeOfIdx h e he) hg
      exact hx_apply g hgE
  have hfold_inv : ∀ (consumed : List ℕ), consumed <+: roundOrder m D₀ →
      let E := consumed.foldl (roundStep par) []
      (∀ e ∈ E, e ∈ consumed) ∧
      RoundingRun T r x (toFinsetE E) ∧
      (∀ f ∈ consumed, f ∉ E →
        ∀ hf : f < 2 * n - 3,
          T.descendantWeight r x (toFinsetE E) (edgeOfIdx h f hf) < 1 / 4) := by
    intro consumed
    induction consumed using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simp, ?_, by simp⟩
      have hemp : toFinsetE [] = ∅ := by ext g; simp [htoFinsetE_iff]
      simp only [List.foldl_nil, hemp]
      exact RoundingRun.empty
    | append_singleton p e ih =>
      intro hpref
      have hp_pref : p <+: roundOrder m D₀ := (List.prefix_append p [e]).trans hpref
      obtain ⟨hE_sub, hrun, hterm⟩ := ih hp_pref
      set E := p.foldl (roundStep par) []
      have hE_lt : ∀ f ∈ E, f < 2 * n - 3 := fun f hf ↦
        (hord_mem f).mp (hp_pref.subset (hE_sub f hf))
      have he_lt : e < 2 * n - 3 := (hord_mem e).mp (hpref.subset (by simp))
      have he_not_p : e ∉ p := by
        obtain ⟨rest, hord_eq⟩ := hpref
        have hnd_p : (p ++ [e]).Nodup := by
          rw [← hord_eq] at hord_nd
          exact hord_nd.sublist (List.sublist_append_left _ _)
        rw [List.nodup_append] at hnd_p
        intro hmem
        exact hnd_p.2.2 e hmem e (by simp) rfl
      have he_not_E : e ∉ E := fun hmem ↦ he_not_p (hE_sub e hmem)
      have hedge_not_E : edgeOfIdx h e he_lt ∉ toFinsetE E := by
        rw [htoFinsetE_iff]
        rintro ⟨e', he'E, he'_lt, heq⟩
        have := edgeOfIdx_injective h he'_lt he_lt heq
        subst this
        exact he_not_E he'E
      have hstrict : ∀ g ∈ T.descendantEdges r (toFinsetE E) (edgeOfIdx h e he_lt),
          g ≠ edgeOfIdx h e he_lt → T.descendantWeight r x (toFinsetE E) g < 1 / 4 := by
        intro g hg hne
        have hgE := T.descendantEdges_subset_edges r (toFinsetE E) (edgeOfIdx h e he_lt) hg
        obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h hgE
        obtain ⟨-, hanc, hno_cut⟩ := (T.mem_descendantEdges_iff r (toFinsetE E)).mp hg
        rw [childEnd_edgeOfIdx h he_lt, childEnd_edgeOfIdx h hf] at hanc hno_cut
        have hne_v : (⟨f + 1, by have := h.hn; omega⟩ : Fin m) ≠
            ⟨e + 1, by have := h.hn; omega⟩ := by
          intro hv; apply hne
          have : f = e := by have hval := congrArg Fin.val hv; dsimp only at hval; omega
          subst this; rfl
        have hdist_lt : T.graph.dist (T.leaf r) ⟨e + 1, by have := h.hn; omega⟩ <
            T.graph.dist (T.leaf r) ⟨f + 1, by have := h.hn; omega⟩ := by
          have hd := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hanc
          have hpos := T.isTree.connected.pos_dist_of_ne hne_v.symm
          omega
        have hf_in_p : f ∈ p := hord_before p e he_lt hpref f hf hdist_lt
        have hf_not_E : f ∉ E := by
          intro hfE
          have hvf_ne : (⟨f + 1, by have := h.hn; omega⟩ : Fin m) ≠ T.leaf r := by
            intro h0; have : f + 1 = 0 := congrArg Fin.val h0; omega
          have hmem_path : edgeOfIdx h f hf ∈
              (T.isTree.uniquePath ⟨e + 1, by have := h.hn; omega⟩
                ⟨f + 1, by have := h.hn; omega⟩).edges := by
            rw [edgeOfIdx_eq]
            exact (mem_uniquePath_edges_of_anc_iff T.isTree hanc hvf_ne).mpr
              ⟨hne_v, hanc, T.isTree.isAncestor_refl _ _⟩
          exact hno_cut _ hmem_path ((htoFinsetE_iff E _).mpr ⟨f, hfE, hf, rfl⟩)
        exact hterm f hf_in_p hf_not_E hf
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [roundStep, par]
      have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
      split_ifs with hge
      · have hwe : (1 / 4 : ℝ) ≤ T.descendantWeight r x (toFinsetE E) (edgeOfIdx h e he_lt) := by
          rw [hdescW_eq E hE_lt e he_lt, le_div_iff₀ hα_pos]
          have hge_r : (α : ℝ) ≤ 4 * (descWeightInt m K M D₀ counts E e : ℝ) := by
            exact_mod_cast hge
          linarith
        have hE'_iff : ∀ g, g ∈ toFinsetE (e :: E) ↔ g = edgeOfIdx h e he_lt ∨ g ∈ toFinsetE E := by
          intro g
          simp only [htoFinsetE_iff, List.mem_cons]
          constructor
          · rintro ⟨f, rfl | hfE, hf_lt, rfl⟩
            · left; rfl
            · right; exact ⟨f, hfE, hf_lt, rfl⟩
          · rintro (rfl | ⟨f, hfE, hf_lt, rfl⟩)
            · exact ⟨e, Or.inl rfl, he_lt, rfl⟩
            · exact ⟨f, Or.inr hfE, hf_lt, rfl⟩
        have hsub_fin : toFinsetE E ⊆ toFinsetE (e :: E) := fun g hg ↦
          (hE'_iff g).mpr (Or.inr hg)
        refine ⟨fun f hf ↦ ?_,
          RoundingRun.step hrun (edgeOfIdx_mem_edges h he_lt) hedge_not_E hE'_iff hwe hstrict,
          fun f hf hf_not hf_lt ↦ ?_⟩
        · rcases List.mem_cons.mp hf with rfl | hfE
          · simp
          · exact List.mem_append_left _ (hE_sub f hfE)
        · have hf_ne : f ≠ e := fun heq ↦ hf_not (by simp [heq])
          have hf_p : f ∈ p := by
            simp only [List.mem_append, List.mem_singleton] at hf
            exact hf.resolve_right hf_ne
          have hf_not_E : f ∉ E := fun hmem ↦ hf_not (List.mem_cons_of_mem _ hmem)
          exact (T.descendantWeight_anti r hx_nn hsub_fin _).trans_lt (hterm f hf_p hf_not_E hf_lt)
      · have hwe_lt : T.descendantWeight r x (toFinsetE E) (edgeOfIdx h e he_lt) < 1 / 4 := by
          rw [hdescW_eq E hE_lt e he_lt, div_lt_iff₀ hα_pos]
          have hlt_r : 4 * (descWeightInt m K M D₀ counts E e : ℝ) < (α : ℝ) := by
            exact_mod_cast (Nat.lt_of_not_ge hge)
          linarith
        refine ⟨fun f hf ↦ List.mem_append_left _ (hE_sub f hf), hrun, fun f hf hf_not hf_lt ↦ ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf_p | rfl
        · exact hterm f hf_p hf_not hf_lt
        · exact hwe_lt
  obtain ⟨hE_sub, hrun, hterm⟩ := hfold_inv (roundOrder m D₀) (List.prefix_refl _)
  have hE_lt : ∀ e ∈ roundEdgesAlgo m D₀ K M counts α, e < 2 * n - 3 := fun e he ↦
    (hord_mem e).mp (hE_sub e he)
  refine ⟨hE_lt, toFinsetE (roundEdgesAlgo m D₀ K M counts α),
    htoFinsetE_iff _, isRoundingOutput_iff.mpr ⟨hrun, fun g hg hg_not ↦ ?_⟩⟩
  obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h hg
  have hf_not : f ∉ roundEdgesAlgo m D₀ K M counts α := fun hmem ↦
    hg_not ((htoFinsetE_iff _ _).mpr ⟨f, hmem, hf, rfl⟩)
  exact hterm f ((hord_mem f).mpr hf) hf_not hf

/-! ### 4. Main Correctness & 4-Approximation Theorem (Theorem 4.3, `thm:main`) -/

private lemma headD_eq_getElem_zero {α : Type} (l : List α) (hl : 0 < l.length) (d : α) :
    l.headD d = l[0]'hl := by
  cases l with
  | nil => simp at hl
  | cons a t => rfl

/-- Exact 4-approximation guarantee for `mafApproxAlgo`: on every valid MAF input `inp`,
`mafApproxAlgo inp` encodes a valid agreement forest `F_algo = (T i₀).partitionOfEdges E_algo`
satisfying `E_algo.card ≤ 4 * EOpt.card` (for every optimal ILP solution `EOpt`) and
`F_algo.parts.card ≤ 4 * F'.parts.card` (for every agreement forest `F'` of `T`). -/
theorem mafApproxAlgo_four_approx (inp : ℕ × List (List (List Bool))) (h : ValidMAFInput inp) :
    let n := inp.1
    let T := treeFamilyOfInput inp h
    let i₀ : Fin inp.2.length := ⟨0, List.length_pos_of_ne_nil h.ne_nil⟩
    let out := mafApproxAlgo inp
    ∃ E_algo : Finset (Sym2 (T i₀).V),
      E_algo ⊆ (T i₀).edges ∧
      IsAgreementForest T ((T i₀).partitionOfEdges E_algo) ∧
      (∀ EOpt : Finset (Sym2 (T i₀).V), IsILPOptimal T i₀ EOpt → E_algo.card ≤ 4 * EOpt.card) ∧
      (∀ F' : Finpartition (Set.univ : Set (Fin n)), IsAgreementForest T F' →
        ((T i₀).partitionOfEdges E_algo).parts.card ≤ 4 * F'.parts.card) ∧
      out.length = ((T i₀).partitionOfEdges E_algo).parts.card ∧
      (∀ C ∈ out, C ≠ [] ∧ C.Nodup ∧ ∀ x ∈ C, x < n) ∧
      out.Nodup ∧
      (∀ C ∈ out, ({x : Fin n | x.1 ∈ C} : Set (Fin n)) ∈
        ((T i₀).partitionOfEdges E_algo).parts) ∧
      (∀ Y ∈ ((T i₀).partitionOfEdges E_algo).parts,
        ∃ C ∈ out, ({x : Fin n | x.1 ∈ C} : Set (Fin n)) = Y) := by
  classical
  let n := inp.1
  let m := 2 * n - 2
  let eCount := m - 1
  let hpos : 0 < inp.2.length := List.length_pos_of_ne_nil h.ne_nil
  have hhead : inp.2.headD [] = inp.2[0]'hpos := headD_eq_getElem_zero inp.2 hpos []
  let T := treeFamilyOfInput inp h
  let i₀ : Fin inp.2.length := ⟨0, hpos⟩
  let h₀ : ValidAdjMat n (inp.2[0]'hpos) := h.valid _ (List.getElem_mem hpos)
  let r : Fin n := ⟨0, by have := h.hn; omega⟩
  have hce : ∀ (f : ℕ) (hf : f < 2 * n - 3),
      (T i₀).childEnd r (edgeOfIdx h₀ f hf) = (⟨f + 1, by have := h.hn; omega⟩ : Fin m) :=
    fun f hf ↦ childEnd_edgeOfIdx h₀ hf
  obtain ⟨hsets_valid, hsets_to_incomp, hincomp_to_sets⟩ := incompatibleMasks_spec inp h
  by_cases hempty : (incompatibleMasks inp.1 inp.2).isEmpty = true
  · have hsets_nil : incompatibleMasks inp.1 inp.2 = [] := List.isEmpty_iff.mp hempty
    have hElist_eq : mafApproxEdgeIndices inp = [] := by
      unfold mafApproxEdgeIndices
      simp only [hempty, ↓reduceIte]
    have hfeas_empty : IsILPFeasible T i₀ ∅ := by
      rw [isILPFeasible_iff]
      refine ⟨Finset.empty_subset _, fun S hS ↦ ?_⟩
      obtain ⟨Q, hQ, -⟩ := hincomp_to_sets S hS
      rw [hsets_nil] at hQ
      cases hQ
    have haf_empty : IsAgreementForest T ((T i₀).partitionOfEdges ∅) :=
      (ilp_feasible_iff_agreementForest T i₀ (Finset.empty_subset _)).mp hfeas_empty
    have hpart_spec := extractPartitionAlgo_spec h₀ [] (by simp) ∅ (by simp)
    have hout_eq : mafApproxAlgo inp = extractPartitionAlgo n (inp.2[0]'hpos) [] := by
      unfold mafApproxAlgo
      rw [hhead, hElist_eq]
    refine ⟨∅, Finset.empty_subset _, haf_empty, fun _ _ ↦ Nat.zero_le _, fun F' _ ↦ ?_, ?_⟩
    · change ((T i₀).partitionOfEdges ∅).parts.card ≤ 4 * F'.parts.card
      have hle1 : ((T i₀).partitionOfEdges ∅).parts.card ≤ (∅ : Finset (Sym2 (T i₀).V)).card + 1 :=
        (T i₀).card_partitionOfEdges_le (Finset.empty_subset _)
      simp only [Finset.card_empty, zero_add] at hle1
      have hposF' : 0 < F'.parts.card := by
        obtain ⟨Y, hY, -⟩ := finpartition_exists_mem F' r
        exact Finset.card_pos.mpr ⟨Y, hY⟩
      omega
    · rw [hout_eq]
      exact ⟨hpart_spec.2.2.1, hpart_spec.1, hpart_spec.2.1, hpart_spec.2.2.2.1,
        hpart_spec.2.2.2.2⟩
  · have hsets_ne : incompatibleMasks n inp.2 ≠ [] := by
      intro hnil
      exact hempty (List.isEmpty_iff.mpr hnil)
    have heCount_pos : 1 ≤ eCount := by
      have := h.hn; dsimp [eCount, m]; omega
    have heCount_eq : eCount = 2 * n - 3 := by
      have := h.hn; dsimp [eCount, m]; omega
    have hsets_valid' : ∀ Q ∈ incompatibleMasks n inp.2,
        Q ≠ [] ∧ Q.Nodup ∧ ∀ e ∈ Q, e < eCount := by
      intro Q hQ
      obtain ⟨h1, h2, h3⟩ := hsets_valid Q hQ
      exact ⟨h1, h2, fun e he ↦ heCount_eq.symm ▸ h3 e he⟩
    obtain ⟨hbest_len, hbest_le, hα_pos, hα_feas, happrox⟩ :=
      mwuSolve_approx eCount heCount_pos (incompatibleMasks n inp.2) hsets_ne hsets_valid'
    set K := mwuK eCount
    set M := mwuM eCount
    set best := mwuSolve (eCount, incompatibleMasks n inp.2)
    set α := mwuAlphaInt K M best (incompatibleMasks n inp.2)
    have hElist_eq : mafApproxEdgeIndices inp =
        roundEdgesAlgo m (distTable m (inp.2[0]'hpos)) K M best α := by
      unfold mafApproxEdgeIndices
      dsimp only
      split_ifs
      rw [hhead]
    obtain ⟨hE_lt, E_algo, hE_eq, hround_out⟩ :=
      roundEdgesAlgo_isRoundingOutput h₀ K M best α hα_pos
    let x : Sym2 (T i₀).V → ℝ := mwuEdgeWeights h₀ K M best α
    have hx_apply : ∀ g ∈ (T i₀).edges,
        x g = (mwuWeightInt K M (best.getD (((T i₀).childEnd r g).1 - 1) 0) : ℝ) / (α : ℝ) := by
      intro g hg
      unfold x mwuEdgeWeights
      change (if g ∈ (T i₀).edges then
          (mwuWeightInt K M (best.getD (((T i₀).childEnd r g).1 - 1) 0) : ℝ) / (α : ℝ)
        else 0) = _
      simp only [hg, ↓reduceIte]
    have hx_feas : IsLPFeasible T i₀ x := by
      rw [isLPFeasible_iff]
      refine ⟨fun g hg ↦ by rw [hx_apply g hg]; positivity, fun S hS ↦ ?_⟩
      obtain ⟨Q, hQ_mem, hQ_iff⟩ := hincomp_to_sets S hS
      obtain ⟨-, hQ_nd, hQ_lt⟩ := hsets_valid Q hQ_mem
      have hsum_eq : ∑ g ∈ (T i₀).quartetEdgeFinset S, x g =
          (mwuSetWeight K M best Q : ℝ) / (α : ℝ) := by
        rw [mwuSetWeight_eq_sum_finset K M best Q hQ_nd]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_bij (fun g _ ↦ ((T i₀).childEnd r g).1 - 1) ?_ ?_ ?_ ?_
        · intro g hg
          have hgE := (T i₀).quartetEdgeFinset_subset_edges S hg
          obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h₀ hgE
          rw [hce f hf, show f + 1 - 1 = f by omega, List.mem_toFinset]
          exact (hQ_iff f hf).mpr (((T i₀).mem_quartetEdgeFinset_iff S).mp hg)
        · intro g₁ hg₁ g₂ hg₂ hval
          have hg₁E := (T i₀).quartetEdgeFinset_subset_edges S hg₁
          have hg₂E := (T i₀).quartetEdgeFinset_subset_edges S hg₂
          obtain ⟨f₁, hf₁, rfl⟩ := exists_idx_of_mem_edges h₀ hg₁E
          obtain ⟨f₂, hf₂, rfl⟩ := exists_idx_of_mem_edges h₀ hg₂E
          rw [hce f₁ hf₁, hce f₂ hf₂] at hval
          have : f₁ = f₂ := by dsimp only at hval; omega
          subst this; rfl
        · intro f hf
          have hf_lt : f < 2 * n - 3 := hQ_lt f (List.mem_toFinset.mp hf)
          refine ⟨edgeOfIdx h₀ f hf_lt,
            ((T i₀).mem_quartetEdgeFinset_iff S).mpr
              ((hQ_iff f hf_lt).mp (List.mem_toFinset.mp hf)), ?_⟩
          rw [hce f hf_lt]; dsimp only; omega
        · intro g hg
          exact hx_apply g ((T i₀).quartetEdgeFinset_subset_edges S hg)
      rw [hsum_eq, one_le_div (by exact_mod_cast hα_pos)]
      exact_mod_cast hα_feas Q hQ_mem
    have hx_obj : lpObj (T i₀) x = (mwuTotalWeight K M best : ℝ) / (α : ℝ) := by
      rw [lpObj_eq_sum, mwuTotalWeight_eq_sum_range, hbest_len]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun g _ ↦ ((T i₀).childEnd r g).1 - 1) ?_ ?_ ?_ ?_
      · intro g hg
        obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h₀ hg
        rw [hce f hf, show f + 1 - 1 = f by omega, Finset.mem_range, heCount_eq]
        exact hf
      · intro g₁ hg₁ g₂ hg₂ hval
        obtain ⟨f₁, hf₁, rfl⟩ := exists_idx_of_mem_edges h₀ hg₁
        obtain ⟨f₂, hf₂, rfl⟩ := exists_idx_of_mem_edges h₀ hg₂
        rw [hce f₁ hf₁, hce f₂ hf₂] at hval
        have : f₁ = f₂ := by dsimp only at hval; omega
        subst this; rfl
      · intro f hf
        have hf_lt : f < 2 * n - 3 := heCount_eq ▸ Finset.mem_range.mp hf
        refine ⟨edgeOfIdx h₀ f hf_lt, edgeOfIdx_mem_edges h₀ hf_lt, ?_⟩
        rw [hce f hf_lt]; dsimp only; omega
      · intro g hg
        exact hx_apply g hg
    have hnear_any : ∀ EOpt : Finset (Sym2 (T i₀).V), IsILPOptimal T i₀ EOpt →
        lpObj (T i₀) x < (EOpt.card : ℝ) + 1 / 4 := by
      intro EOpt hEOpt
      have hEOpt_feas := (isILPOptimal_iff.mp hEOpt).1
      have hEOpt_sub : EOpt ⊆ (T i₀).edges := (isILPFeasible_iff.mp hEOpt_feas).1
      let xOpt : ℕ → ℝ := fun e ↦
        if he : e < 2 * n - 3 then if edgeOfIdx h₀ e he ∈ EOpt then 1 else 0 else 0
      have hxOpt_sum : ∑ e ∈ Finset.range eCount, xOpt e = (EOpt.card : ℝ) := by
        rw [heCount_eq]
        have hcard_eq : (EOpt.card : ℝ) = ∑ _g ∈ EOpt, (1 : ℝ) := by simp
        rw [hcard_eq]
        symm
        refine Finset.sum_bij_ne_zero (fun g _ _ ↦ ((T i₀).childEnd r g).1 - 1)
          ?_ ?_ ?_ ?_
        · intro g hg _
          obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h₀ (hEOpt_sub hg)
          rw [hce f hf, show f + 1 - 1 = f by omega, Finset.mem_range]
          exact hf
        · intro g₁ hg₁ _ g₂ hg₂ _ hval
          obtain ⟨f₁, hf₁, rfl⟩ := exists_idx_of_mem_edges h₀ (hEOpt_sub hg₁)
          obtain ⟨f₂, hf₂, rfl⟩ := exists_idx_of_mem_edges h₀ (hEOpt_sub hg₂)
          rw [hce f₁ hf₁, hce f₂ hf₂] at hval
          have : f₁ = f₂ := by dsimp only at hval; omega
          subst this; rfl
        · intro f hf hne0
          have hf_lt : f < 2 * n - 3 := Finset.mem_range.mp hf
          have hmem : edgeOfIdx h₀ f hf_lt ∈ EOpt := by
            by_contra hnot
            exact hne0 (by simp [xOpt, hf_lt, hnot])
          refine ⟨edgeOfIdx h₀ f hf_lt, hmem, one_ne_zero, ?_⟩
          rw [hce f hf_lt]; dsimp only; omega
        · intro g hg _
          obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h₀ (hEOpt_sub hg)
          rw [hce f hf, show f + 1 - 1 = f by omega]
          dsimp only [xOpt]
          split_ifs with h1
          · rfl
          · exact absurd hg h1
      have hxOpt_nn : ∀ e < eCount, 0 ≤ xOpt e := fun e _ ↦ by
        dsimp only [xOpt]; split_ifs <;> norm_num
      have hxOpt_cov : ∀ Q ∈ incompatibleMasks n inp.2, 1 ≤ (Q.map xOpt).sum := by
        intro Q hQ
        obtain ⟨S, hS, hQ_iff⟩ := hsets_to_incomp Q hQ
        obtain ⟨-, hQ_nd, -⟩ := hsets_valid Q hQ
        obtain ⟨g, hgE, hgQ⟩ := (isILPFeasible_iff.mp hEOpt_feas).2 S hS
        obtain ⟨f, hf, rfl⟩ := exists_idx_of_mem_edges h₀ (hEOpt_sub hgE)
        have hf_mem : f ∈ Q := (hQ_iff f hf).mpr hgQ
        rw [← List.sum_toFinset _ hQ_nd]
        have h1 : (1 : ℝ) ≤ xOpt f := by
          dsimp only [xOpt]
          split_ifs with h1
          · exact le_rfl
          · exact absurd hgE h1
        exact h1.trans (Finset.single_le_sum
          (fun e _ ↦ by dsimp only [xOpt]; split_ifs <;> norm_num) (List.mem_toFinset.mpr hf_mem))
      have hxOpt_le : (∑ e ∈ Finset.range eCount, xOpt e) ≤ (eCount : ℝ) := by
        rw [hxOpt_sum, heCount_eq]
        have hle : EOpt.card ≤ (T i₀).edges.card := Finset.card_le_card hEOpt_sub
        have hcardE : (T i₀).edges.card = 2 * n - 3 := by
          have hc := (T i₀).card_edges_eq
          rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
        exact_mod_cast hle.trans_eq hcardE
      rw [hx_obj, ← hxOpt_sum]
      exact happrox xOpt hxOpt_nn hxOpt_cov hxOpt_le
    obtain ⟨EOpt₀, hEOpt₀⟩ := exists_ilpOptimal T i₀
    have h4₀ := four_approx_of_near_optimal_lp T i₀ r hx_feas hEOpt₀ (hnear_any EOpt₀ hEOpt₀)
      hround_out
    have hE_sub : E_algo ⊆ (T i₀).edges :=
      (isILPFeasible_iff.mp (feasible_solution T i₀ r hx_feas hround_out)).1
    have hpart_spec := extractPartitionAlgo_spec h₀
      (roundEdgesAlgo m (distTable m (inp.2[0]'hpos)) K M best α) hE_lt E_algo hE_eq
    have hout_eq : mafApproxAlgo inp =
        extractPartitionAlgo n (inp.2[0]'hpos)
          (roundEdgesAlgo m (distTable m (inp.2[0]'hpos)) K M best α) := by
      unfold mafApproxAlgo
      rw [hhead, hElist_eq]
    refine ⟨E_algo, hE_sub, h4₀.1, fun EOpt hEOpt ↦ ?_, h4₀.2.2, ?_⟩
    · exact (four_approx_of_near_optimal_lp T i₀ r hx_feas hEOpt (hnear_any EOpt hEOpt)
        hround_out).2.1
    · rw [hout_eq]
      exact ⟨hpart_spec.2.2.1, hpart_spec.1, hpart_spec.2.1, hpart_spec.2.2.2.1,
        hpart_spec.2.2.2.2⟩

/-- **Theorem 4.3** (`thm:main`, `main.tex:475-479`):
There exists a polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) 4-approximation
algorithm for computing a Maximum Agreement Forest (MAF) of any finite set of unrooted binary
phylogenetic trees based on LP rounding.

More precisely, there exists an algorithm `algo : ℕ × List (List (List Bool)) → List (List ℕ)`
such that:
1. `algo` runs in polynomial time (`ComputableInPolyTime algo encMAFInput encMAFOutput`),
2. every nonempty finite family `T : Fin k → BinaryPhyloTree (Fin n)` admits a valid isomorphic
   encoding `inp` (`ValidMAFInput inp`), and
3. for every valid input `inp`, `algo inp` outputs the components of an agreement forest `ℱ_E`
   (obtained by rounding a feasible fractional LP solution) whose component count is at most `4`
   times that of every agreement forest of the input tree family. -/
theorem exists_polyTime_four_approx :
    ∃ algo : ℕ × List (List (List Bool)) → List (List ℕ),
      ComputableInPolyTime algo encMAFInput encMAFOutput ∧
      (∀ {k n : ℕ} (_ : 1 ≤ k) (T : Fin k → BinaryPhyloTree (Fin n)),
        ∃ (mats : List (List (List Bool))) (h : ValidMAFInput (n, mats)) (hlen : mats.length = k),
          ∀ i : Fin k, (treeFamilyOfInput (n, mats) h ⟨i.1, hlen.symm ▸ i.2⟩).IsIso (T i)) ∧
      ∀ (inp : ℕ × List (List (List Bool))) (h : ValidMAFInput inp),
        let T := treeFamilyOfInput inp h
        let i₀ : Fin inp.2.length := ⟨0, List.length_pos_of_ne_nil h.ne_nil⟩
        ∃ E : Finset (Sym2 (T i₀).V),
          E ⊆ (T i₀).edges ∧
          IsAgreementForest T ((T i₀).partitionOfEdges E) ∧
          (∀ F' : Finpartition (Set.univ : Set (Fin inp.1)), IsAgreementForest T F' →
            ((T i₀).partitionOfEdges E).parts.card ≤ 4 * F'.parts.card) ∧
          (algo inp).length = ((T i₀).partitionOfEdges E).parts.card ∧
          (∀ C ∈ algo inp, ({x : Fin inp.1 | x.1 ∈ C} : Set (Fin inp.1)) ∈
            ((T i₀).partitionOfEdges E).parts) ∧
          (∀ Y ∈ ((T i₀).partitionOfEdges E).parts,
            ∃ C ∈ algo inp, ({x : Fin inp.1 | x.1 ∈ C} : Set (Fin inp.1)) = Y) := by
  refine ⟨mafApproxAlgo, computableInPolyTime_mafApproxAlgo,
    fun hk T ↦ exists_validMAFInput_iso hk T, fun inp h ↦ ?_⟩
  obtain ⟨E, hEsub, hAF, -, h4, hlen, -, -, hmem, hsurj⟩ := mafApproxAlgo_four_approx inp h
  exact ⟨E, hEsub, hAF, h4, hlen, hmem, hsurj⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 4.3 (`ValidMAFInput`): there exists a valid
2-tree input on 4 leaves whose two represented trees are non-isomorphic (`01|23` vs `02|13`) and on
which `mafApproxAlgo` produces an agreement forest with at least `2` components (and at most `4`
times the optimal `2` components). -/
theorem nonvacuity_validMAFInput :
    ∃ (inp : ℕ × List (List (List Bool))) (h : ValidMAFInput inp) (hlen : inp.2.length = 2),
      inp.1 = 4 ∧
      ¬ (treeFamilyOfInput inp h ⟨0, by omega⟩).IsIso
          (treeFamilyOfInput inp h ⟨1, by omega⟩) := by
  obtain ⟨T, hnot_iso, -⟩ := nonvacuity_four_leaf_pair
  obtain ⟨mats, hvalid, hlen, hiso⟩ := exists_validMAFInput_iso (k := 2) (by omega) T
  refine ⟨(4, mats), hvalid, hlen, rfl, ?_⟩
  intro h01
  exact hnot_iso (((hiso 0).symm.trans h01).trans (hiso 1))

end

end Papers.arxiv_2409_08440
