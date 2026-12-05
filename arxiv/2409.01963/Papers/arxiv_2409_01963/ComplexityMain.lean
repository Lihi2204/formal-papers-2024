module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ComplexityAlg2
public import Papers.arxiv_2409_01963.ComplexityEnvyCyclePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time and Pseudo-Polynomial-Time Main Theorems

This module certifies `ComputableInPolyTime` for executable Algorithm 2 (`approxMMSandEFXIterRaw`
from `Papers.arxiv_2409_01963.ComplexityAlg2Step`) in both the pseudo-polynomial (unary input)
and polynomial (binary input) regimes, composes it with polynomial-time envy-cycle elimination
(`ComplexityEnvyCyclePoly`), and proves all four main algorithmic complexity theorems of
Hannaneh Akrami and Nidhi Rathi, *Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously*
(`arXiv:2409.01963`):

* **Theorem `thm:pseudo-poly`** (`main.tex:671-673`): `exists_pseudoPoly_efx_approxMMS` — for every
  constant `ε > 0`, a partial `EFX` and `(2/3 - ε)`-`MMS` allocation is computable in
  pseudo-polynomial time (`encInstanceUnary → encPartialAlloc`).
* **Theorem `thm:poly`** (`main.tex:677-679`): `exists_poly_approxEFX_approxMMS` — for every
  constants `ε > 0, δ > 0`, a partial `(1 - δ)`-`EFX` and `(2/3 - ε)`-`MMS` allocation is
  computable in polynomial time (`encInstanceBin → encPartialAlloc`).
* **Theorem `thm:polyEF1`** (`main.tex:776-778`): `exists_pseudoPoly_ef1_approxMMS` and
  `exists_poly_approxEF1_approxMMS` — for every constants `ε > 0, δ > 0`, a complete `EF1` and
  `(2/3 - ε)`-`MMS` allocation is computable in pseudo-polynomial time, and a complete
  `(1 - δ)`-`EF1` and `(2/3 - ε)`-`MMS` allocation is computable in polynomial time.

## Main results

* `Papers.arxiv_2409_01963.exists_pseudoPoly_efx_approxMMS` (Theorem `thm:pseudo-poly`).
* `Papers.arxiv_2409_01963.exists_poly_approxEFX_approxMMS` (Theorem `thm:poly`).
* `Papers.arxiv_2409_01963.exists_pseudoPoly_ef1_approxMMS` (Theorem `thm:polyEF1`, part 1).
* `Papers.arxiv_2409_01963.exists_poly_approxEF1_approxMMS` (Theorem `thm:polyEF1`, part 2).
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime

section PolyTimeSubroutines

private theorem length_le_encList_len {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_cons, List.length_append, length_frame]
    omega

private theorem length_encList_mono_sublist {α : Type} (enc : α ↪ List Bool) {a b : List α}
    (h : List.Sublist a b) :
    (encList enc a).length ≤ (encList enc b).length := by
  induction h with
  | slnil => exact le_rfl
  | cons x _ ih =>
    simp only [encList_cons, List.length_append, length_frame]
    omega
  | cons_cons x _ ih =>
    simp only [encList_cons, List.length_append, length_frame]
    omega

private theorem headD_length_le_encList {α : Type} (enc : α ↪ List Bool) (V : List (List α)) :
    (V.headD []).length ≤ (encList (encList enc) V).length := by
  cases V with
  | nil => simp
  | cons row rs =>
    simp only [List.headD_cons, encList_cons, List.length_append, length_frame]
    have h1 := length_le_encList_len enc row
    omega

private theorem sum_le_encList_unary (l : List ℕ) :
    l.sum ≤ (encList encUnary l).length := by
  have heq : (l.map fun a => (encUnary a).length) = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, ih]
      simp only [encUnary_apply, List.length_replicate]
  have h := sum_length_le_length_encList (enc := encUnary) l
  rwa [heq] at h

private theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  let encL := encList encUnary
  let sz : List ℕ → ℕ := fun l => (encL l).length
  have hB : PolyBounded sz sz := PolyBounded.self
  have hstep : ComputableInPolyTime
      (fun q : (Unit × ℕ) × ℕ => q.1.2 + q.2)
      (encPair (encPair encUnit encUnary) encUnary) encUnary :=
    unary_add' ((snd encUnit encUnary).comp (fst (encPair encUnit encUnary) encUnary))
      (snd (encPair encUnit encUnary) encUnary)
  have hfold : ComputableInPolyTime
      (fun l : List ℕ => l.foldl (fun acc x => acc + x) 0) encL encUnary := by
    refine foldlWith (encP := encUnit) (encA := encUnary) (encL := encL) (encB := encUnary)
      (par := fun _ => ()) (list := id) (init := fun _ => 0)
      (step := fun _ acc x => acc + x)
      (const ()) id' (const 0) hstep hB fun l i _ => ?_
    have hfold_eq : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.sum_cons, ih]
        omega
    have htake_le : (l.take i).sum ≤ l.sum := by
      have hgen : ∀ (xs : List ℕ) (k : ℕ), (xs.take k).sum ≤ xs.sum := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x xs ih =>
          intro k; cases k with
          | zero => simp
          | succ k => simp only [List.take_succ_cons, List.sum_cons]; have := ih k; omega
      exact hgen l i
    rw [hfold_eq, Nat.zero_add]
    change (List.replicate (l.take i).sum true).length ≤ sz l
    rw [List.length_replicate]
    exact htake_le.trans (sum_le_encList_unary l)
  exact hfold.of_enc_eq fun l => congrArg encUnary (by
    have hgen : ∀ (xs : List ℕ) (acc : ℕ), acc + xs.sum = xs.foldl (· + ·) acc := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.sum_cons, ← ih]
        omega
    simpa using hgen l 0)

-- Shared 1-level encodings for Algorithm 2 subroutines.
private abbrev encPre : List (List ℕ × ℕ) ↪ List Bool :=
  encList (encPair (encList encNat) encNat)

private abbrev encAlg2Par : RawInstance × List (List ℕ × ℕ) ↪ List Bool :=
  encPair encInstanceBin encPre

private abbrev encAlg2St : List (Option ℕ) × List Bool ↪ List Bool :=
  encPair encPartialAllocU encBits

private abbrev encAlg2StepIn :
    (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool) ↪ List Bool :=
  encPair encAlg2Par encAlg2St

private abbrev encShrinkPar : (RawInstance × List (List ℕ × ℕ)) × List ℕ ↪ List Bool :=
  encPair encAlg2Par (encList encUnary)

private abbrev encShrinkIn : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ ↪ List Bool :=
  encPair encShrinkPar (encList encUnary)

private abbrev encShrinkG :
    (((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ ↪ List Bool :=
  encPair encShrinkIn encUnary

private abbrev encShrinkGJ :
    ((((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair encShrinkG encUnary

private theorem computableInPolyTime_precomputeMMS (k_mms : ℕ) :
    ComputableInPolyTime (precomputeMMS k_mms) encInstanceBin encPre := by
  have hV := fst encInstanceBin (encList encNat)
  have hrow := snd encInstanceBin (encList encNat)
  have hnBin := unary_to_binary.comp ((length_list (encList encNat)).comp hV)
  have hhatC := (computableInPolyTime_ptasMMSPartition k_mms).comp (hnBin.prod hrow)
  have hmin := computableInPolyTime_minBinLoad.comp ((hnBin.prod hrow).prod hhatC)
  have hpair : ComputableInPolyTime
      (fun p : RawInstance × List ℕ =>
        let hatC := ptasMMSPartition k_mms (p.1.length, p.2)
        (hatC, minBinLoad p.1.length p.2 hatC))
      (encPair encInstanceBin (encList encNat)) (encPair (encList encNat) encNat) :=
    hhatC.prod hmin
  have hmap := mapWithInput (list := id)
    (f := fun V row =>
      let hatC := ptasMMSPartition k_mms (V.length, row)
      (hatC, minBinLoad V.length row hatC))
    id' hpair
  exact hmap.of_enc_eq fun _ => rfl

private def shrinkCellTest (x : ((((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ) :
    Bool :=
  decide (2 * (x.1.1.1.1.2.getD x.2 ([], 0)).2 ≤
    3 * rawBundleVal (x.1.1.1.1.1.getD x.2 []) (x.1.1.2.filter fun y => !(y == x.1.2)))

private theorem computableInPolyTime_shrinkCellTest :
    ComputableInPolyTime shrinkCellTest encShrinkGJ encBool := by
  have h1 := fst encShrinkG encUnary
  have h2 := (fst encShrinkIn encUnary).comp h1
  have h3 := (fst encShrinkPar (encList encUnary)).comp h2
  have h4 := (fst encAlg2Par (encList encUnary)).comp h3
  have hV := (fst encInstanceBin encPre).comp h4
  have hpre := (snd encInstanceBin encPre).comp h4
  have hB := (snd encShrinkPar (encList encUnary)).comp h2
  have hg := (snd encShrinkIn encUnary).comp h1
  have hj := snd encShrinkG encUnary
  have hfilt : ComputableInPolyTime
      (fun x : ((((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ =>
        x.1.1.2.filter fun y => !(y == x.1.2))
      encShrinkGJ (encList encUnary) :=
    filterWithInput hB
      (bool_not.comp ((snd encShrinkGJ encUnary).beq (hg.comp (fst encShrinkGJ encUnary))))
  have hrow := listGetDWithInput hV hj []
  have hpr := listGetDWithInput hpre hj ([], 0)
  have hhatM := (snd (encList encNat) encNat).comp hpr
  have hval := computableInPolyTime_rawBundleVal.comp (hrow.prod hfilt)
  exact (binary_le' (binary_mul' (const 2) hhatM) (binary_mul' (const 3) hval)).of_enc_eq
    fun _ => congrArg encBool (by unfold shrinkCellTest; rfl)

private theorem computableInPolyTime_shrinkBundleStep :
    ComputableInPolyTime
      (fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ =>
        shrinkBundleStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      encShrinkIn (encList encUnary) := by
  have hB := snd encShrinkPar (encList encUnary)
  have hremA := (snd encAlg2Par (encList encUnary)).comp (fst encShrinkPar (encList encUnary))
  have htest : ComputableInPolyTime
      (fun q : (((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ =>
        q.1.1.2.any fun j => shrinkCellTest (q, j))
      encShrinkG encBool :=
    anyWithInput (list := fun q => q.1.1.2) (test := fun q j => shrinkCellTest (q, j))
      (hremA.comp (fst encShrinkIn encUnary)) computableInPolyTime_shrinkCellTest
  have hfind := findWithInput
    (list := fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ => x.2)
    (test := fun x g => x.1.2.any fun j => shrinkCellTest ((x, g), j)) hB htest
  have hbody : ComputableInPolyTime
      (fun q : (((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ) × ℕ =>
        q.1.2.filter fun y => !(y == q.2))
      encShrinkG (encList encUnary) :=
    filterWithInput (hB.comp (fst encShrinkIn encUnary))
      (bool_not.comp ((snd encShrinkG encUnary).beq
        ((snd encShrinkIn encUnary).comp (fst encShrinkG encUnary))))
  have helim := optionElimWithInput
    (value := fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ =>
      x.2.find? fun g => x.1.2.any fun j => shrinkCellTest ((x, g), j))
    (fallback := fun x => x.2)
    (body := fun x g => x.2.filter fun y => !(y == g))
    hfind hB hbody
  exact helim.of_enc_eq fun x => congrArg (encList encUnary) (by
    rw [shrinkBundleStep_eq_match]
    unfold shrinkCellTest
    cases x.2.find? _ <;> rfl)

private theorem computableInPolyTime_shrinkBundle :
    ComputableInPolyTime
      (fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ =>
        shrinkBundle x.1.1.1 x.1.1.2 x.1.2 x.2)
      encShrinkIn (encList encUnary) := by
  let sz : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ → ℕ :=
    fun x => (encShrinkIn x).length
  have hB : PolyBounded sz sz := PolyBounded.self
  have hpar := fst encShrinkPar (encList encUnary)
  have hinit := snd encShrinkPar (encList encUnary)
  have hcount := (length_list encUnary).comp hinit
  have hiter : ComputableInPolyTime
      (fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List ℕ =>
        (shrinkBundleStep x.1.1.1 x.1.1.2 x.1.2)^[x.2.length] x.2)
      encShrinkIn (encList encUnary) := by
    refine iterateWith (encIn := encShrinkIn) (encState := encList encUnary)
      (encPar := encShrinkPar)
      (par := Prod.fst) (count := fun x => x.2.length) (init := Prod.snd)
      (step := fun p => shrinkBundleStep p.1.1 p.1.2 p.2)
      hpar hcount hinit computableInPolyTime_shrinkBundleStep hB fun x i _ => ?_
    have hsub : ∀ t, List.Sublist ((shrinkBundleStep x.1.1.1 x.1.1.2 x.1.2)^[t] x.2) x.2 := by
      intro t; induction t with
      | zero => exact List.Sublist.refl _
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (shrinkBundleStep_sublist x.1.1.1 x.1.1.2 x.1.2 _).trans ih
    have h1 := length_encList_mono_sublist encUnary (hsub i)
    have h2 : (encList encUnary x.2).length ≤ sz x :=
      length_le_encPair_right encShrinkPar (encList encUnary) x
    exact h1.trans h2
  exact hiter.of_enc_eq fun _ => rfl

private abbrev encReassignIn : (List (Option ℕ) × ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair encPartialAllocU encUnary) (encList encUnary)

private theorem computableInPolyTime_reassignCase1Raw :
    ComputableInPolyTime
      (fun x : (List (Option ℕ) × ℕ) × List ℕ => reassignCase1Raw x.1.1 x.1.2 x.2)
      encReassignIn encPartialAllocU := by
  have hpa0 := (fst encPartialAllocU encUnary).comp
    (fst (encPair encPartialAllocU encUnary) (encList encUnary))
  have hrng := range.comp ((length_list (encOption encUnary)).comp hpa0)
  have h1 := fst encReassignIn encUnary
  have hpa := hpa0.comp h1
  have haStar := ((snd encPartialAllocU encUnary).comp
    (fst (encPair encPartialAllocU encUnary) (encList encUnary))).comp h1
  have hZ := (snd (encPair encPartialAllocU encUnary) (encList encUnary)).comp h1
  have hg := snd encReassignIn encUnary
  have hZany : ComputableInPolyTime
      (fun q : ((List (Option ℕ) × ℕ) × List ℕ) × ℕ => q.1.2.any fun y => y == q.2)
      (encPair encReassignIn encUnary) encBool :=
    anyWithInput hZ
      ((snd (encPair encReassignIn encUnary) encUnary).beq
        ((snd encReassignIn encUnary).comp (fst (encPair encReassignIn encUnary) encUnary)))
  have hpaG := listGetDWithInput hpa hg none
  have hsomeA := (optionSome encUnary).comp haStar
  have hpaEq := hpaG.beq hsomeA
  exact (mapWithInput hrng (hZany.ite hsomeA (hpaEq.ite (const none) hpaG))).of_enc_eq
    fun _ => rfl

private abbrev encThreshIn :
    ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair encShrinkPar (encList (encList encUnary))

private abbrev encThreshU :
    (((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ)) × ℕ ↪ List Bool :=
  encPair encThreshIn encUnary

private abbrev encThreshUV :
    ((((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ)) × ℕ) × ℕ ↪ List Bool :=
  encPair encThreshU encUnary

private theorem computableInPolyTime_buildThresholdBits :
    ComputableInPolyTime
      (fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ) =>
        buildThresholdBits x.1.1.1 x.1.1.2 x.1.2 x.2)
      encThreshIn encBits := by
  have hremA0 := (snd encAlg2Par (encList encUnary)).comp
    (fst encShrinkPar (encList (encList encUnary)))
  have hrng0 := range.comp ((length_list encUnary).comp hremA0)
  have hcell : ComputableInPolyTime
      (fun r : ((((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ)) × ℕ) × ℕ =>
        let a := r.1.1.1.2.getD r.2 0
        decide (2 * (r.1.1.1.1.2.getD a ([], 0)).2 ≤
          3 * rawBundleVal (r.1.1.1.1.1.getD a []) (r.1.1.2.getD r.1.2 [])))
      encThreshUV encBool := by
    have h1 := fst encThreshU encUnary
    have h2 := (fst encThreshIn encUnary).comp h1
    have h3 := (fst encShrinkPar (encList (encList encUnary))).comp h2
    have h4 := (fst encAlg2Par (encList encUnary)).comp h3
    have hV := (fst encInstanceBin encPre).comp h4
    have hpre := (snd encInstanceBin encPre).comp h4
    have hremA := (snd encAlg2Par (encList encUnary)).comp h3
    have hbs' := (snd encShrinkPar (encList (encList encUnary))).comp h2
    have hu := (snd encThreshIn encUnary).comp h1
    have hv := snd encThreshU encUnary
    have ha := listGetDWithInput hremA hv 0
    have hrow := listGetDWithInput hV ha []
    have hhatM := (snd (encList encNat) encNat).comp (listGetDWithInput hpre ha ([], 0))
    have hB := listGetDWithInput hbs' hu []
    have hval := computableInPolyTime_rawBundleVal.comp (hrow.prod hB)
    exact binary_le' (binary_mul' (const 2) hhatM) (binary_mul' (const 3) hval)
  have hrowMap : ComputableInPolyTime
      (fun q : (((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ)) × ℕ =>
        (List.range q.1.1.2.length).map fun v =>
          let a := q.1.1.2.getD v 0
          decide (2 * (q.1.1.1.2.getD a ([], 0)).2 ≤
            3 * rawBundleVal (q.1.1.1.1.getD a []) (q.1.2.getD q.2 [])))
      encThreshU (encList encBool) :=
    mapWithInput (hrng0.comp (fst encThreshIn encUnary)) hcell
  have hmat := mapWithInput
    (list := fun x : ((RawInstance × List (List ℕ × ℕ)) × List ℕ) × List (List ℕ) =>
      List.range x.1.2.length)
    (f := fun x u =>
      (List.range x.1.2.length).map fun v =>
        let a := x.1.2.getD v 0
        decide (2 * (x.1.1.2.getD a ([], 0)).2 ≤
          3 * rawBundleVal (x.1.1.1.getD a []) (x.2.getD u [])))
    hrng0 hrowMap
  exact ((bits_encList_polyTime encBool).2.comp ((flatten encBool).comp hmat)).of_enc_eq
    fun _ => rfl

private abbrev encAssign3 :
    (List (Option ℕ) × List Bool) × List ℕ ↪ List Bool :=
  encPair encAlg2St (encList encUnary)

private abbrev encAssign4 :
    ((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair encAssign3 (encList (encList encUnary))

private abbrev encAssignIn :
    (((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ) ↪ List Bool :=
  encPair encAssign4 BipartitePerfectMatching.encUnaryEdges

private abbrev encAssignG :
    ((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ ↪ List Bool :=
  encPair encAssignIn encUnary

private abbrev encAssignGE :
    (((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ) ×
      (ℕ × ℕ) ↪ List Bool :=
  encPair encAssignG (encPair encUnary encUnary)

private theorem computableInPolyTime_assignMatchingRaw :
    ComputableInPolyTime
      (fun x : (((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ) =>
        assignMatchingRaw x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      encAssignIn encAlg2St := by
  have h4_0 := fst encAssign4 BipartitePerfectMatching.encUnaryEdges
  have h3_0 := (fst encAssign3 (encList (encList encUnary))).comp h4_0
  have hst0 := (fst encAlg2St (encList encUnary)).comp h3_0
  have hpa0 := (fst encPartialAllocU encBits).comp hst0
  have halloc0 := (snd encPartialAllocU encBits).comp hst0
  have hremA0 := (snd encAlg2St (encList encUnary)).comp h3_0
  have hbs'0 := (snd encAssign3 (encList (encList encUnary))).comp h4_0
  have hM'0 := snd encAssign4 BipartitePerfectMatching.encUnaryEdges
  -- First component: `pa'`.
  have hfindTest : ComputableInPolyTime
      (fun r : (((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ) ×
          (ℕ × ℕ) =>
        (r.1.1.1.2.getD r.2.1 []).any fun x => x == r.1.2)
      encAssignGE encBool := by
    have hq := fst encAssignG (encPair encUnary encUnary)
    have he := snd encAssignG (encPair encUnary encUnary)
    have hbs' := hbs'0.comp ((fst encAssignIn encUnary).comp hq)
    have hg := (snd encAssignIn encUnary).comp hq
    have hB := listGetDWithInput hbs' ((fst encUnary encUnary).comp he) []
    exact anyWithInput hB
      ((snd encAssignGE encUnary).beq (hg.comp (fst encAssignGE encUnary)))
  have hfindE : ComputableInPolyTime
      (fun q : ((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ =>
        q.1.2.find? fun e => (q.1.1.2.getD e.1 []).any fun x => x == q.2)
      encAssignG (encOption (encPair encUnary encUnary)) :=
    findWithInput (hM'0.comp (fst encAssignIn encUnary)) hfindTest
  have hpaBody : ComputableInPolyTime
      (fun q : ((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ =>
        match q.1.2.find? fun e => (q.1.1.2.getD e.1 []).any fun x => x == q.2 with
        | none => q.1.1.1.1.1.getD q.2 none
        | some e => some (q.1.1.1.2.getD e.2 0))
      encAssignG (encOption encUnary) := by
    have hfallback := listGetDWithInput (hpa0.comp (fst encAssignIn encUnary))
      (snd encAssignIn encUnary) none
    have hsomeBody : ComputableInPolyTime
        (fun r : (((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ) ×
            (ℕ × ℕ) =>
          some (r.1.1.1.1.2.getD r.2.2 0))
        encAssignGE (encOption encUnary) := by
      have hremA := hremA0.comp ((fst encAssignIn encUnary).comp
        (fst encAssignG (encPair encUnary encUnary)))
      have he2 := (snd encUnary encUnary).comp (snd encAssignG (encPair encUnary encUnary))
      exact (optionSome encUnary).comp (listGetDWithInput hremA he2 0)
    have helim := optionElimWithInput
      (value := fun q : ((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) ×
          List (ℕ × ℕ)) × ℕ =>
        q.1.2.find? fun e => (q.1.1.2.getD e.1 []).any fun x => x == q.2)
      (fallback := fun q => q.1.1.1.1.1.getD q.2 none)
      (body := fun q e => some (q.1.1.1.2.getD e.2 0))
      hfindE hfallback hsomeBody
    exact helim.of_enc_eq fun q => congrArg (encOption encUnary) (by
      cases q.1.2.find? _ <;> rfl)
  have hpa' := mapWithInput
    (list := fun x : (((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ) =>
      List.range x.1.1.1.1.length)
    (f := fun x g =>
      match x.2.find? fun e => (x.1.2.getD e.1 []).any fun y => y == g with
      | none => x.1.1.1.1.getD g none
      | some e => some (x.1.1.2.getD e.2 0))
    (range.comp ((length_list (encOption encUnary)).comp hpa0)) hpaBody
  -- Second component: `alloc'`.
  have hallocAny : ComputableInPolyTime
      (fun q : ((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ =>
        q.1.2.any fun e => q.1.1.1.2.getD e.2 0 == q.2)
      encAssignG encBool := by
    apply anyWithInput (hM'0.comp (fst encAssignIn encUnary))
    have hq := fst encAssignG (encPair encUnary encUnary)
    have he := snd encAssignG (encPair encUnary encUnary)
    have hremA := hremA0.comp ((fst encAssignIn encUnary).comp hq)
    have hi := (snd encAssignIn encUnary).comp hq
    exact (listGetDWithInput hremA ((snd encUnary encUnary).comp he) 0).beq hi
  have hallocCell : ComputableInPolyTime
      (fun q : ((((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ)) × ℕ =>
        q.1.1.1.1.2.getD q.2 false || q.1.2.any fun e => q.1.1.1.2.getD e.2 0 == q.2)
      encAssignG encBool :=
    bool_or'
      (bitsGetDWithInput (halloc0.comp (fst encAssignIn encUnary)) (snd encAssignIn encUnary) false)
      hallocAny
  have hallocLen := (length_list encBool).comp ((bits_encList_polyTime encBool).1.comp halloc0)
  have halloc' := (bits_encList_polyTime encBool).2.comp
    (mapWithInput
      (list := fun x : (((List (Option ℕ) × List Bool) × List ℕ) × List (List ℕ)) × List (ℕ × ℕ) =>
        List.range x.1.1.1.2.length)
      (f := fun x i => x.1.1.1.2.getD i false || x.2.any fun e => x.1.1.2.getD e.2 0 == i)
      (range.comp hallocLen) hallocCell)
  exact (hpa'.prod halloc').of_enc_eq fun _ => rfl

private theorem computableInPolyTime_initAlg2State :
    ComputableInPolyTime (fun p : RawInstance × List (List ℕ × ℕ) => initAlg2State p.1 p.2)
      encAlg2Par encAlg2St := by
  have hV := fst encInstanceBin encPre
  have hpre := snd encInstanceBin encPre
  have hhead := (headD (encA := encList encNat) (encL := encInstanceBin) []).comp hV
  have hpa0 := replicate ((length_list encNat).comp hhead) (const (encOut :=
    encOption encUnary) none)
  have hn := (length_list (encList encNat)).comp hV
  have hcell : ComputableInPolyTime
      (fun q : (RawInstance × List (List ℕ × ℕ)) × ℕ => (q.1.2.getD q.2 ([], 0)).2 == 0)
      (encPair encAlg2Par encUnary) encBool :=
    ((snd (encList encNat) encNat).comp
      (listGetDWithInput (hpre.comp (fst encAlg2Par encUnary))
        (snd encAlg2Par encUnary) ([], 0))).beq (const 0)
  have halloc0 := (bits_encList_polyTime encBool).2.comp
    (mapWithInput
      (list := fun p : RawInstance × List (List ℕ × ℕ) => List.range p.1.length)
      (f := fun p i => (p.2.getD i ([], 0)).2 == 0)
      (range.comp hn) hcell)
  exact (hpa0.prod halloc0).of_enc_eq fun _ => rfl

-- Factor Case 1 / Case 2 step assembly for `approxMMSandEFXStepRaw`.
private def alg2RemA (x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) :
    List ℕ :=
  (List.range x.1.1.length).filter fun i => !(x.2.2.getD i false)

private def alg2AllocA (x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) :
    List ℕ :=
  (List.range x.1.1.length).filter fun i => x.2.2.getD i false

private def alg2Bs' (x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) :
    List (List ℕ) :=
  let remA := alg2RemA x
  let i0 := remA.headD 0
  let remMask := x.2.1.map Option.isNone
  let pre0 := x.1.2.getD i0 ([], 0)
  let bs := reductionPartitionFromC 3 x.1.1.length (x.1.1.getD i0 []) pre0.1 pre0.2 remMask
    remA.length
  bs.map fun B => shrinkBundle x.1.1 x.1.2 remA B

private theorem computableInPolyTime_alg2RemA :
    ComputableInPolyTime alg2RemA encAlg2StepIn (encList encUnary) := by
  unfold alg2RemA
  have hV := (fst encInstanceBin encPre).comp (fst encAlg2Par encAlg2St)
  have halloc := (snd encPartialAllocU encBits).comp (snd encAlg2Par encAlg2St)
  exact filterWithInput (range.comp ((length_list (encList encNat)).comp hV))
    (bool_not.comp (bitsGetDWithInput (halloc.comp (fst encAlg2StepIn encUnary))
      (snd encAlg2StepIn encUnary) false))

private theorem computableInPolyTime_alg2AllocA :
    ComputableInPolyTime alg2AllocA encAlg2StepIn (encList encUnary) := by
  unfold alg2AllocA
  have hV := (fst encInstanceBin encPre).comp (fst encAlg2Par encAlg2St)
  have halloc := (snd encPartialAllocU encBits).comp (snd encAlg2Par encAlg2St)
  exact filterWithInput (range.comp ((length_list (encList encNat)).comp hV))
    (bitsGetDWithInput (halloc.comp (fst encAlg2StepIn encUnary))
      (snd encAlg2StepIn encUnary) false)

private theorem computableInPolyTime_alg2Bs' :
    ComputableInPolyTime alg2Bs' encAlg2StepIn (encList (encList encUnary)) := by
  unfold alg2Bs'
  have hpar := fst encAlg2Par encAlg2St
  have hV := (fst encInstanceBin encPre).comp hpar
  have hpre := (snd encInstanceBin encPre).comp hpar
  have hpa := (fst encPartialAllocU encBits).comp (snd encAlg2Par encAlg2St)
  have hremA := computableInPolyTime_alg2RemA
  have hi0 := (headD (encA := encUnary) (encL := encList encUnary) 0).comp hremA
  have hisNone : ComputableInPolyTime
      (fun q : ((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × Option ℕ =>
        q.2.isNone)
      (encPair encAlg2StepIn (encOption encUnary)) encBool :=
    ((snd encAlg2StepIn (encOption encUnary)).beq (const (encOut := encOption encUnary) none))
      |>.of_enc_eq fun q => congrArg encBool (by cases q.2 <;> rfl)
  have hremMask := (bits_encList_polyTime encBool).2.comp
    (mapWithInput
      (list := fun x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool) => x.2.1)
      (f := fun _ o => o.isNone)
      hpa hisNone)
  have hn := (length_list (encList encNat)).comp hV
  have hrow0 := listGetDWithInput hV hi0 []
  have hpre0 := listGetDWithInput hpre hi0 ([], 0)
  have hhatC0 := (fst (encList encNat) encNat).comp hpre0
  have hhatM0 := (snd (encList encNat) encNat).comp hpre0
  have hn' := (length_list encUnary).comp hremA
  have hbs := (computableInPolyTime_reductionPartitionFromC 3).comp
    (((((hn.prod hrow0).prod hhatC0).prod hhatM0).prod hremMask).prod hn')
  have hshrinkPar := hpar.prod hremA
  exact mapWithInput hbs
    (computableInPolyTime_shrinkBundle.comp
      ((hshrinkPar.comp (fst encAlg2StepIn (encList encUnary))).prod
        (snd encAlg2StepIn (encList encUnary))))

private abbrev encAlg2StepB :
    ((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × List ℕ ↪ List Bool :=
  encPair encAlg2StepIn (encList encUnary)

private abbrev encAlg2StepBPair :
    (((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × List ℕ) ×
      (ℕ × List ℕ) ↪ List Bool :=
  encPair encAlg2StepB (encPair encUnary (encList encUnary))

private def alg2FindME (p q : ℕ)
    (r : ((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × List ℕ) :
    Option (ℕ × List ℕ) :=
  findMostEnviousRaw p q r.1.1.1 r.1.2.1 (alg2AllocA r.1) r.2

private def alg2Case1 (p q : ℕ)
    (r : ((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × List ℕ) :
    List (Option ℕ) × List Bool :=
  match alg2FindME p q r with
  | none => r.1.2
  | some (aStar, Z) => (reassignCase1Raw r.1.2.1 aStar Z, r.1.2.2)

private def alg2Case2
    (x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) :
    List (Option ℕ) × List Bool :=
  let remA := alg2RemA x
  let bs' := alg2Bs' x
  let w := buildThresholdBits x.1.1 x.1.2 remA bs'
  let M' := findThresholdMatchingRaw w remA.length
  assignMatchingRaw x.2.1 x.2.2 remA bs' M'

private theorem computableInPolyTime_alg2FindME (p q : ℕ) :
    ComputableInPolyTime (alg2FindME p q) encAlg2StepB
      (encOption (encPair encUnary (encList encUnary))) := by
  unfold alg2FindME
  have hx := fst encAlg2StepIn (encList encUnary)
  have hB := snd encAlg2StepIn (encList encUnary)
  have hV := ((fst encInstanceBin encPre).comp (fst encAlg2Par encAlg2St)).comp hx
  have hpa := ((fst encPartialAllocU encBits).comp (snd encAlg2Par encAlg2St)).comp hx
  exact (computableInPolyTime_findMostEnviousRaw p q).comp
    (((hV.prod hpa).prod (computableInPolyTime_alg2AllocA.comp hx)).prod hB)

private theorem computableInPolyTime_alg2Case1 (p q : ℕ) :
    ComputableInPolyTime (alg2Case1 p q) encAlg2StepB encAlg2St := by
  have hx := fst encAlg2StepIn (encList encUnary)
  have hst := (snd encAlg2Par encAlg2St).comp hx
  have hbodyPair : ComputableInPolyTime
      (fun s : (((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × List ℕ) ×
          (ℕ × List ℕ) =>
        (reassignCase1Raw s.1.1.2.1 s.2.1 s.2.2, s.1.1.2.2))
      encAlg2StepBPair encAlg2St := by
    have hr := fst encAlg2StepB (encPair encUnary (encList encUnary))
    have hpair := snd encAlg2StepB (encPair encUnary (encList encUnary))
    have hst' := hst.comp hr
    have hpa' := (fst encPartialAllocU encBits).comp hst'
    have halloc' := (snd encPartialAllocU encBits).comp hst'
    have haStar := (fst encUnary (encList encUnary)).comp hpair
    have hZ := (snd encUnary (encList encUnary)).comp hpair
    exact (computableInPolyTime_reassignCase1Raw.comp ((hpa'.prod haStar).prod hZ)).prod halloc'
  have helim := optionElimWithInput
    (value := alg2FindME p q)
    (fallback := fun r => r.1.2)
    (body := fun r pair => (reassignCase1Raw r.1.2.1 pair.1 pair.2, r.1.2.2))
    (computableInPolyTime_alg2FindME p q) hst hbodyPair
  exact helim.of_enc_eq fun r => congrArg encAlg2St (by
    unfold alg2Case1
    cases alg2FindME p q r with
    | none => rfl
    | some pair => rfl)

private def alg2ThreshW
    (x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) : List Bool :=
  buildThresholdBits x.1.1 x.1.2 (alg2RemA x) (alg2Bs' x)

private def alg2MatchM'
    (x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) : List (ℕ × ℕ) :=
  findThresholdMatchingRaw (alg2ThreshW x) (alg2RemA x).length

private theorem computableInPolyTime_alg2ThreshW :
    ComputableInPolyTime alg2ThreshW encAlg2StepIn encBits := by
  have h := computableInPolyTime_buildThresholdBits.comp
    (((fst encAlg2Par encAlg2St).prod computableInPolyTime_alg2RemA).prod
      computableInPolyTime_alg2Bs')
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_alg2MatchM' :
    ComputableInPolyTime alg2MatchM' encAlg2StepIn BipartitePerfectMatching.encUnaryEdges := by
  have h := computableInPolyTime_findThresholdMatchingRaw.comp
    (computableInPolyTime_alg2ThreshW.prod
      ((length_list encUnary).comp computableInPolyTime_alg2RemA))
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_alg2Case2 :
    ComputableInPolyTime alg2Case2 encAlg2StepIn encAlg2St := by
  have h1 : ComputableInPolyTime
      (fun x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool) =>
        (x.2, alg2RemA x))
      encAlg2StepIn encAssign3 :=
    (snd encAlg2Par encAlg2St).prod computableInPolyTime_alg2RemA
  have h2 : ComputableInPolyTime
      (fun x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool) =>
        ((x.2, alg2RemA x), alg2Bs' x))
      encAlg2StepIn encAssign4 :=
    h1.prod computableInPolyTime_alg2Bs'
  have h3 : ComputableInPolyTime
      (fun x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool) =>
        (((x.2, alg2RemA x), alg2Bs' x), alg2MatchM' x))
      encAlg2StepIn encAssignIn :=
    h2.prod computableInPolyTime_alg2MatchM'
  have hres := computableInPolyTime_assignMatchingRaw.comp h3
  exact hres.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_approxMMSandEFXStepRaw (p q : ℕ) :
    ComputableInPolyTime
      (fun x : (RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool) =>
        approxMMSandEFXStepRaw p q x.1.1 x.1.2 x.2)
      encAlg2StepIn encAlg2St := by
  have hst := snd encAlg2Par encAlg2St
  have hremA := computableInPolyTime_alg2RemA
  have hbs' := computableInPolyTime_alg2Bs'
  have hmeIsSome : ComputableInPolyTime
      (fun r : ((RawInstance × List (List ℕ × ℕ)) × (List (Option ℕ) × List Bool)) × List ℕ =>
        (alg2FindME p q r).isSome)
      encAlg2StepB encBool :=
    (bool_not.comp ((computableInPolyTime_alg2FindME p q).beq
      (const (encOut := encOption (encPair encUnary (encList encUnary))) none))).of_enc_eq
      fun r => congrArg encBool (by
        dsimp only [Function.comp_apply]
        cases alg2FindME p q r <;> rfl)
  have hfindB := findWithInput
    (list := alg2Bs')
    (test := fun x B => (alg2FindME p q (x, B)).isSome)
    hbs' hmeIsSome
  have hnonEmpty := optionElimWithInput
    (value := fun x => (alg2Bs' x).find? fun B => (alg2FindME p q (x, B)).isSome)
    (fallback := alg2Case2)
    (body := fun x B => alg2Case1 p q (x, B))
    hfindB computableInPolyTime_alg2Case2 (computableInPolyTime_alg2Case1 p q)
  have hfull := ((listIsEmpty' encUnary).comp hremA).ite hst hnonEmpty
  exact hfull.of_enc_eq fun x => congrArg encAlg2St (by
    rcases x with ⟨⟨V, pre⟩, ⟨pa, alloc⟩⟩
    rw [approxMMSandEFXStepRaw_eq_match]
    dsimp only [Function.comp_apply]
    have hrem_def : ((List.range V.length).filter fun i => !(alloc.getD i false)) =
        alg2RemA ((V, pre), (pa, alloc)) := rfl
    rw [hrem_def]
    have hcases : alg2RemA ((V, pre), (pa, alloc)) = [] ∨
        ∃ i0 remTail, alg2RemA ((V, pre), (pa, alloc)) = i0 :: remTail := by
      cases alg2RemA ((V, pre), (pa, alloc)) with
      | nil => exact Or.inl rfl
      | cons i0 remTail => exact Or.inr ⟨i0, remTail, rfl⟩
    rcases hcases with hrem | ⟨i0, remTail, hrem⟩
    · simp only [hrem, List.isEmpty_nil, ↓reduceIte]
    · have hbs'_eq : alg2Bs' ((V, pre), (pa, alloc)) =
          (reductionPartitionFromC 3 V.length (V.getD i0 []) (pre.getD i0 ([], 0)).1
            (pre.getD i0 ([], 0)).2 (pa.map Option.isNone) (i0 :: remTail).length).map
              fun B => shrinkBundle V pre (i0 :: remTail) B := by
        unfold alg2Bs'
        rw [hrem]
        rfl
      simp only [hrem, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [hbs'_eq]
      have hfind_eq :
          (fun B => (findMostEnviousRaw p q V pa
            ((List.range V.length).filter fun i => alloc.getD i false) B).isSome) =
          (fun B => (alg2FindME p q (((V, pre), (pa, alloc)), B)).isSome) := rfl
      rw [hfind_eq]
      cases ((reductionPartitionFromC 3 V.length (V.getD i0 []) (pre.getD i0 ([], 0)).1
          (pre.getD i0 ([], 0)).2 (pa.map Option.isNone) (i0 :: remTail).length).map
            fun B => shrinkBundle V pre (i0 :: remTail) B).find?
          (fun B => (alg2FindME p q (((V, pre), (pa, alloc)), B)).isSome) with
      | none =>
        dsimp only [Option.elim, alg2Case2]
        rw [hbs'_eq, hrem]
      | some B =>
        dsimp only [Option.elim, alg2Case1, alg2FindME, alg2AllocA]
        rfl)

-- Unconditional state-size invariant for `iterateWith` on `approxMMSandEFXStepRaw`.
private theorem approxMMSandEFXStepRaw_size_inv (p q : ℕ) (V : RawInstance)
    (pre : List (List ℕ × ℕ)) (st : List (Option ℕ) × List Bool)
    (hpa_len : st.1.length = (V.headD []).length)
    (hpa_bd : ∀ a, some a ∈ st.1 → a ≤ V.length)
    (halloc_len : st.2.length = V.length) :
    let st' := approxMMSandEFXStepRaw p q V pre st
    st'.1.length = (V.headD []).length ∧
      (∀ a, some a ∈ st'.1 → a ≤ V.length) ∧
      st'.2.length = V.length := by
  rcases st with ⟨pa, alloc⟩
  dsimp only at hpa_len hpa_bd halloc_len ⊢
  rw [approxMMSandEFXStepRaw_eq_match]
  dsimp only
  set remA := (List.range V.length).filter fun i => !(alloc.getD i false)
  cases hrem : remA with
  | nil => exact ⟨hpa_len, hpa_bd, halloc_len⟩
  | cons i0 remTail =>
    dsimp only
    rw [← hrem]
    set allocA := (List.range V.length).filter fun i => alloc.getD i false
    set bs' := (reductionPartitionFromC 3 V.length (V.getD i0 []) (pre.getD i0 ([], 0)).1
      (pre.getD i0 ([], 0)).2 (pa.map Option.isNone) remA.length).map
        fun B => shrinkBundle V pre remA B
    cases bs'.find? (fun B => (findMostEnviousRaw p q V pa allocA B).isSome) with
    | some B =>
      dsimp only
      cases hres : findMostEnviousRaw p q V pa allocA B with
      | none => exact ⟨hpa_len, hpa_bd, halloc_len⟩
      | some pair =>
        rcases pair with ⟨aStar, Z⟩
        have haStar_le : aStar ≤ V.length :=
          le_of_lt (List.mem_range.1
            (List.mem_filter.1 (findMostEnviousRaw_mem_allocAgents hres)).1)
        obtain ⟨hrc_len, hrc_mem⟩ := reassignCase1Raw_size_props pa aStar Z
        refine ⟨hrc_len.trans hpa_len, fun a ha => ?_, halloc_len⟩
        rcases hrc_mem a ha with rfl | hpa_in
        · exact haStar_le
        · exact hpa_bd a hpa_in
    | none =>
      dsimp only
      set M' := findThresholdMatchingRaw (buildThresholdBits V pre remA bs') remA.length
      obtain ⟨h1, h2, h3⟩ := assignMatchingRaw_size_props pa alloc remA bs' M'
      refine ⟨h1.trans hpa_len, fun a ha => ?_, h2.trans halloc_len⟩
      rcases h3 a ha with hpa_in | rfl | hrem_in
      · exact hpa_bd a hpa_in
      · exact Nat.zero_le _
      · exact le_of_lt (List.mem_range.1 (List.mem_filter.1 hrem_in).1)

private theorem approxMMSandEFXIterRaw_state_length (p q : ℕ) (V : RawInstance)
    (pre : List (List ℕ × ℕ)) (i : ℕ) :
    (encAlg2St ((approxMMSandEFXStepRaw p q V pre)^[i] (initAlg2State V pre))).length ≤
      2 * ((V.headD []).length * (2 * (V.length + 1) + 1)) + 1 + V.length := by
  have hinv : ∀ t,
      let st := (approxMMSandEFXStepRaw p q V pre)^[t] (initAlg2State V pre)
      st.1.length = (V.headD []).length ∧
        (∀ a, some a ∈ st.1 → a ≤ V.length) ∧
        st.2.length = V.length := by
    intro t; induction t with
    | zero => exact initAlg2State_size_props V pre
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact approxMMSandEFXStepRaw_size_inv p q V pre _ ih.1 ih.2.1 ih.2.2
  obtain ⟨hpa_len, hpa_bd, halloc_len⟩ := hinv i
  set st := (approxMMSandEFXStepRaw p q V pre)^[i] (initAlg2State V pre)
  have hpa_enc : (encPartialAllocU st.1).length ≤
      (V.headD []).length * (2 * (V.length + 1) + 1) := by
    have hElem : ∀ o ∈ st.1, (encOption encUnary o).length ≤ V.length + 1 := by
      intro o ho
      cases o with
      | none => simp [encOption_none]
      | some a =>
        simp only [encOption_some, List.length_cons]
        have hlen_a : (encUnary a).length = a := List.length_replicate
        have := hpa_bd a ho
        omega
    have hlist := length_encList_le (encOption encUnary) st.1 (b := V.length + 1) hElem
    rwa [hpa_len] at hlist
  change (encPair encPartialAllocU encBits st).length ≤ _
  rw [length_encPair]
  have hbits : (encBits st.2).length = V.length := by
    simp only [encBits_apply, halloc_len]
  omega

private theorem computableInPolyTime_fuelPseudo :
    ComputableInPolyTime fuelPseudo encInstanceUnary encUnary := by
  have hn := length_list (encList encUnary)
  have hrowSums := mapWithInput (list := id) (f := fun _ (r : List ℕ) => r.sum)
    id' (computableInPolyTime_unary_sum.comp (snd encInstanceUnary (encList encUnary)))
  have htotal := computableInPolyTime_unary_sum.comp hrowSums
  exact (unary_add' hn htotal).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fuelPoly (q : ℕ) :
    ComputableInPolyTime (fuelPoly q) encInstanceBin encUnary := by
  have hn := length_list (encList encNat)
  have hrowSums := mapWithInput (list := id) (f := fun _ (r : List ℕ) => r.sum)
    id' (binary_sum.comp (snd encInstanceBin (encList encNat)))
  have htotal := binary_sum.comp hrowSums
  have hlog := binary_log_two.comp (binary_add' htotal (const 1))
  have hinner := unary_add' (const 1) (unary_mul' (const q) (unary_add' hlog (const 1)))
  exact (unary_add' hn (unary_mul' hn hinner)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_approxMMSandEFXIterRaw_pseudoU (k_mms : ℕ) :
    ComputableInPolyTime (approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo)
      encInstanceUnary encPartialAllocU := by
  have hbin := computableInPolyTime_encInstanceUnary_to_bin
  have hpre := (computableInPolyTime_precomputeMMS k_mms).comp hbin
  have hpar := hbin.prod hpre
  have hinit := computableInPolyTime_initAlg2State.comp hpar
  let sz : RawInstance → ℕ := fun V => (encInstanceUnary V).length
  have hself : PolyBounded sz sz := PolyBounded.self
  have hB : PolyBounded sz (fun V => 2 * (sz V * (2 * (sz V + 1) + 1)) + 1 + sz V) :=
    (((PolyBounded.const 2).mul
      (hself.mul (((PolyBounded.const 2).mul (hself.add (.const 1))).add (.const 1)))).add
      (.const 1)).add hself
  have hiter := iterateWith (encIn := encInstanceUnary) (encState := encAlg2St)
    (encPar := encAlg2Par)
    (par := fun V => (V, precomputeMMS k_mms V))
    (count := fuelPseudo)
    (init := fun V => initAlg2State V (precomputeMMS k_mms V))
    (step := fun p => approxMMSandEFXStepRaw 1 1 p.1 p.2)
    hpar computableInPolyTime_fuelPseudo hinit (computableInPolyTime_approxMMSandEFXStepRaw 1 1)
    hB fun V i _ => by
      dsimp only
      have h1 := approxMMSandEFXIterRaw_state_length 1 1 V (precomputeMMS k_mms V) i
      have hn_le : V.length ≤ sz V := length_le_encList_len (encList encUnary) V
      have hm_le : (V.headD []).length ≤ sz V := headD_length_le_encList encUnary V
      have hmul : (V.headD []).length * (2 * (V.length + 1) + 1) ≤
          sz V * (2 * (sz V + 1) + 1) :=
        Nat.mul_le_mul hm_le (by omega)
      omega
  exact ((fst encPartialAllocU encBits).comp hiter).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_approxMMSandEFXIterRaw_polyU (k_mms q : ℕ) :
    ComputableInPolyTime (approxMMSandEFXIterRaw k_mms (q - 1) q (fuelPoly q))
      encInstanceBin encPartialAllocU := by
  have hpre := computableInPolyTime_precomputeMMS k_mms
  have hpar := id'.prod hpre
  have hinit := computableInPolyTime_initAlg2State.comp hpar
  let sz : RawInstance → ℕ := fun V => (encInstanceBin V).length
  have hself : PolyBounded sz sz := PolyBounded.self
  have hB : PolyBounded sz (fun V => 2 * (sz V * (2 * (sz V + 1) + 1)) + 1 + sz V) :=
    (((PolyBounded.const 2).mul
      (hself.mul (((PolyBounded.const 2).mul (hself.add (.const 1))).add (.const 1)))).add
      (.const 1)).add hself
  have hiter := iterateWith (encIn := encInstanceBin) (encState := encAlg2St)
    (encPar := encAlg2Par)
    (par := fun V => (V, precomputeMMS k_mms V))
    (count := fuelPoly q)
    (init := fun V => initAlg2State V (precomputeMMS k_mms V))
    (step := fun p => approxMMSandEFXStepRaw (q - 1) q p.1 p.2)
    hpar (computableInPolyTime_fuelPoly q) hinit
    (computableInPolyTime_approxMMSandEFXStepRaw (q - 1) q)
    hB fun V i _ => by
      dsimp only
      have h1 := approxMMSandEFXIterRaw_state_length (q - 1) q V (precomputeMMS k_mms V) i
      have hn_le : V.length ≤ sz V := length_le_encList_len (encList encNat) V
      have hm_le : (V.headD []).length ≤ sz V := headD_length_le_encList encNat V
      have hmul : (V.headD []).length * (2 * (V.length + 1) + 1) ≤
          sz V * (2 * (sz V + 1) + 1) :=
        Nat.mul_le_mul hm_le (by omega)
      omega
  exact ((fst encPartialAllocU encBits).comp hiter).of_enc_eq fun _ => rfl

end PolyTimeSubroutines

section MainComplexityTheorems

private theorem exists_k_mms_for_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ k_mms : ℕ, 0 < k_mms ∧ 2 / 3 - ε ≤ 2 / 3 * (1 - 1 / (k_mms : ℝ)) := by
  let k_mms := max 2 (Nat.ceil (2 / (3 * ε)) + 1)
  have hk_pos : 0 < k_mms := by omega
  have hk_ge : 2 / (3 * ε) ≤ (k_mms : ℝ) := by
    have h1 : 2 / (3 * ε) ≤ (Nat.ceil (2 / (3 * ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / (3 * ε)) : ℝ) ≤ (k_mms : ℝ) := by exact_mod_cast (by omega :
      Nat.ceil (2 / (3 * ε)) ≤ k_mms)
    linarith
  have hk_real_pos : (0 : ℝ) < (k_mms : ℝ) := by exact_mod_cast hk_pos
  have hmul : 2 / 3 ≤ ε * (k_mms : ℝ) := by
    have h3ε : (0 : ℝ) < 3 * ε := by positivity
    have h1 := (div_le_iff₀ h3ε).1 hk_ge
    linarith
  have hdiv : 2 / 3 * (1 / (k_mms : ℝ)) ≤ ε := by
    rw [mul_one_div, div_le_iff₀ hk_real_pos]
    exact hmul
  refine ⟨k_mms, hk_pos, by linarith⟩

private theorem exists_q_for_delta {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 2 ≤ q ∧ 1 - δ ≤ 1 - 1 / (q : ℝ) := by
  let q := max 2 (Nat.ceil (1 / δ) + 1)
  have hq2 : 2 ≤ q := le_max_left ..
  have hq_ge : 1 / δ ≤ (q : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega :
      Nat.ceil (1 / δ) ≤ q)
    linarith
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdiv : 1 / (q : ℝ) ≤ δ := by
    rw [div_le_iff₀ hq_real_pos]
    have h1 := (div_le_iff₀ hδ).1 hq_ge
    linarith
  refine ⟨q, hq2, by linarith⟩

/-- **Theorem `thm:pseudo-poly` (`main.tex:671-673`)**: for additive fair division instances and
any constant `ε > 0`, a partial allocation that is both `EFX` and `(2/3 - ε)`-`MMS` can be
computed in pseudo-polynomial time (polynomial time in unary encoding `encInstanceUnary`). -/
theorem exists_pseudoPoly_efx_approxMMS {ε : ℝ} (hε : 0 < ε) :
    ∃ f : RawInstance → List (Option ℕ),
      ComputableInPolyTime f encInstanceUnary encPartialAlloc ∧
      ∀ {n m : ℕ} (hn : 0 < n) (V : RawInstance) (hV : IsValidInstance n m V),
        ∃ hpa : IsValidPartialAlloc n m (f V),
          IsEFX (toAdditiveValuation V hV) (toBundleAllocation (f V) hpa) ∧
          IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 - ε)
            (toBundleAllocation (f V) hpa) := by
  obtain ⟨k_mms, hk_pos, hcoef⟩ := exists_k_mms_for_eps hε
  refine ⟨approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo,
    computableInPolyTime_encPartialAllocU_to_bin.comp
      (computableInPolyTime_approxMMSandEFXIterRaw_pseudoU k_mms),
    fun hn V hV => ?_⟩
  obtain ⟨hpa, hefx, hmms⟩ := approxMMSandEFXIterRaw_pseudo_spec hn hk_pos V hV
  exact ⟨hpa, hefx, hmms.mono hcoef⟩

/-- **Theorem `thm:poly` (`main.tex:677-679`)**: for additive fair division instances and any
constants `ε > 0` and `δ > 0`, a partial allocation that is both `(1 - δ)`-`EFX` and
`(2/3 - ε)`-`MMS` can be computed in polynomial time (in standard binary encoding
`encInstanceBin`). -/
theorem exists_poly_approxEFX_approxMMS {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ f : RawInstance → List (Option ℕ),
      ComputableInPolyTime f encInstanceBin encPartialAlloc ∧
      ∀ {n m : ℕ} (hn : 0 < n) (V : RawInstance) (hV : IsValidInstance n m V),
        ∃ hpa : IsValidPartialAlloc n m (f V),
          IsApproxEFX (toAdditiveValuation V hV) (1 - δ) (toBundleAllocation (f V) hpa) ∧
          IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 - ε)
            (toBundleAllocation (f V) hpa) := by
  obtain ⟨k_mms, hk_pos, hcoef_mms⟩ := exists_k_mms_for_eps hε
  obtain ⟨q, hq2, hcoef_efx⟩ := exists_q_for_delta hδ
  refine ⟨approxMMSandEFXIterRaw k_mms (q - 1) q (fuelPoly q),
    computableInPolyTime_encPartialAllocU_to_bin.comp
      (computableInPolyTime_approxMMSandEFXIterRaw_polyU k_mms q),
    fun hn V hV => ?_⟩
  obtain ⟨hpa, hefx, hmms⟩ := approxMMSandEFXIterRaw_poly_spec hn hk_pos hq2 V hV
  exact ⟨hpa, hefx.mono hcoef_efx, hmms.mono hcoef_mms⟩

/-- **Theorem `thm:polyEF1` (`main.tex:776-778`, part 1 — pseudo-polynomial `EF1` + `MMS`)**: for
additive fair division instances and any constant `ε > 0`, a complete allocation that is both `EF1`
and `(2/3 - ε)`-`MMS` can be computed in pseudo-polynomial time. -/
theorem exists_pseudoPoly_ef1_approxMMS {ε : ℝ} (hε : 0 < ε) :
    ∃ f : RawInstance → List (Option ℕ),
      ComputableInPolyTime f encInstanceUnary encPartialAlloc ∧
      ∀ {n m : ℕ} (hn : 0 < n) (V : RawInstance) (hV : IsValidInstance n m V),
        ∃ hpa : IsValidPartialAlloc n m (f V),
          (toBundleAllocation (f V) hpa).IsComplete ∧
          IsEF1 (toAdditiveValuation V hV) (toBundleAllocation (f V) hpa) ∧
          IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 - ε)
            (toBundleAllocation (f V) hpa) := by
  obtain ⟨k_mms, hk_pos, hcoef⟩ := exists_k_mms_for_eps hε
  let f : RawInstance → List (Option ℕ) := fun V =>
    envyCycleEliminationRaw V (approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo V)
  have hf_poly : ComputableInPolyTime f encInstanceUnary encPartialAlloc :=
    computableInPolyTime_encPartialAllocU_to_bin.comp
      (computableInPolyTime_envyCycleEliminationRaw.comp
        (computableInPolyTime_encInstanceUnary_to_bin.prod
          (computableInPolyTime_approxMMSandEFXIterRaw_pseudoU k_mms)))
  refine ⟨f, hf_poly, fun hn V hV => ?_⟩
  obtain ⟨hpa0, hefx0, hmms0⟩ := approxMMSandEFXIterRaw_pseudo_spec hn hk_pos V hV
  have hef1_0 : IsApproxEF1 (toAdditiveValuation V hV) 1
      (toBundleAllocation (approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo V) hpa0) :=
    ((isApproxEFX_one_iff ..).2 hefx0).isApproxEF1
  obtain ⟨hpa1, hcomp1, hef1_1, hmono1⟩ :=
    envyCycleEliminationRaw_spec hn V hV _ hpa0 (le_refl (1 : ℝ)) hef1_0
  refine ⟨hpa1, hcomp1, (isApproxEF1_one_iff ..).1 hef1_1, ?_⟩
  have hmms1 : IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
      (toBundleAllocation (f V) hpa1) := by
    rw [isApproxMMS_iff]
    intro i
    have h0 := (isApproxMMS_iff ..).1 hmms0 i
    rw [bundleVal_toBundleAllocation_eq_rawAllocVal V hV _ hpa0 i i] at h0
    rw [bundleVal_toBundleAllocation_eq_rawAllocVal V hV _ hpa1 i i]
    have hm : (rawAllocVal (V.getD i.val [])
        (approxMMSandEFXIterRaw k_mms 1 1 fuelPseudo V) i.val : ℝ) ≤
        (rawAllocVal (V.getD i.val []) (f V) i.val : ℝ) := by
      exact_mod_cast hmono1 i.val i.isLt
    exact h0.trans hm
  exact hmms1.mono hcoef

/-- **Theorem `thm:polyEF1` (`main.tex:776-778`, part 2 — polynomial `(1 - δ)`-`EF1` + `MMS`)**:
for additive fair division instances and any constants `ε > 0` and `δ > 0`, a complete allocation
that is both `(1 - δ)`-`EF1` and `(2/3 - ε)`-`MMS` can be computed in polynomial time. -/
theorem exists_poly_approxEF1_approxMMS {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ f : RawInstance → List (Option ℕ),
      ComputableInPolyTime f encInstanceBin encPartialAlloc ∧
      ∀ {n m : ℕ} (hn : 0 < n) (V : RawInstance) (hV : IsValidInstance n m V),
        ∃ hpa : IsValidPartialAlloc n m (f V),
          (toBundleAllocation (f V) hpa).IsComplete ∧
          IsApproxEF1 (toAdditiveValuation V hV) (1 - δ) (toBundleAllocation (f V) hpa) ∧
          IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 - ε)
            (toBundleAllocation (f V) hpa) := by
  obtain ⟨k_mms, hk_pos, hcoef_mms⟩ := exists_k_mms_for_eps hε
  obtain ⟨q, hq2, hcoef_efx⟩ := exists_q_for_delta hδ
  let f : RawInstance → List (Option ℕ) := fun V =>
    envyCycleEliminationRaw V (approxMMSandEFXIterRaw k_mms (q - 1) q (fuelPoly q) V)
  have hf_poly : ComputableInPolyTime f encInstanceBin encPartialAlloc :=
    computableInPolyTime_encPartialAllocU_to_bin.comp
      (computableInPolyTime_envyCycleEliminationRaw.comp
        (id'.prod (computableInPolyTime_approxMMSandEFXIterRaw_polyU k_mms q)))
  refine ⟨f, hf_poly, fun hn V hV => ?_⟩
  obtain ⟨hpa0, hefx0, hmms0⟩ := approxMMSandEFXIterRaw_poly_spec hn hk_pos hq2 V hV
  have hle1 : (1 - 1 / (q : ℝ)) ≤ 1 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  obtain ⟨hpa1, hcomp1, hef1_1, hmono1⟩ :=
    envyCycleEliminationRaw_spec hn V hV _ hpa0 hle1 hefx0.isApproxEF1
  refine ⟨hpa1, hcomp1, hef1_1.mono hcoef_efx, ?_⟩
  have hmms1 : IsApproxMMS (toAdditiveValuation V hV) hn (2 / 3 * (1 - 1 / (k_mms : ℝ)))
      (toBundleAllocation (f V) hpa1) := by
    rw [isApproxMMS_iff]
    intro i
    have h0 := (isApproxMMS_iff ..).1 hmms0 i
    rw [bundleVal_toBundleAllocation_eq_rawAllocVal V hV _ hpa0 i i] at h0
    rw [bundleVal_toBundleAllocation_eq_rawAllocVal V hV _ hpa1 i i]
    have hm : (rawAllocVal (V.getD i.val [])
        (approxMMSandEFXIterRaw k_mms (q - 1) q (fuelPoly q) V) i.val : ℝ) ≤
        (rawAllocVal (V.getD i.val []) (f V) i.val : ℝ) := by
      exact_mod_cast hmono1 i.val i.isLt
    exact h0.trans hm
  exact hmms1.mono hcoef_mms

end MainComplexityTheorems

end Papers.arxiv_2409_01963
