module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.MainCore
public import CslibFrontier.Computability.WordRAM.OfTuring.Space
import Papers.arxiv_2409_03681.EllipsoidLPPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Efficient Algorithm for Integer Programming with Few Constraints (Theorem 1)

This module proves **Theorem 1 (`thm:main`, `main.tex:554-564`, proof `main.tex:801-810`)**:
given an equality-form integer linear program
$$\min \{ c^\top x : A x = b,\; x \in \mathbb{Z}_{\ge 0}^n \}$$
with $A \in \mathbb{Z}^{m \times n}$, $b \in \mathbb{Z}^m$, $c \in \mathbb{Z}^n$, and
$\|A\|_\infty \le \Delta$ ($\Delta > 1$), `solveEqILP` computes an optimal solution (or concludes
that none exists, i.e., the program is infeasible or unbounded below) in time
$$(m \Delta)^{O(m (\log m + \log \log \Delta))} \cdot \mathrm{poly}(I)$$
and polynomial space, unconditionally under standard Lean axioms.

The complexity certificate combines:
1. Polynomial-time unboundedness detection via `lpHasNegRay_poly` (`EllipsoidLPPoly.lean`);
2. Streaming candidate support enumeration (`streamCandidates_factorTimePolySpace`, Lemma 7,
   `Candidates.lean`);
3. Lenstra–Kannan `k ^ O(k) * poly(I)`-time, polynomial-space integer programming on each
   candidate support of size `k ≤ Γ` (`lenstraOptCertificate`, Theorem 4, `LenstraKannanPoly.lean`).

We also derive a logarithmic-word-size WordRAM decision corollary (`thm_main_wordRAM_decision`)
via `Cslib.WordRAM.uniformDecidableInTimeLogWord_of_decidableInTimeAndSpace` matching
`main.tex:576-580`, and prove an unconditional non-degenerate joint non-vacuity witness
(`thm_main_nonvacuity_witness`).

## Main definitions

* `Papers.arxiv_2409_03681.EqILPHasOptimal`, `Papers.arxiv_2409_03681.EqILPFeasible`

## Main results

* `Papers.arxiv_2409_03681.effDelta_poly`: polynomial-time computation of `effDelta`.
* `Papers.arxiv_2409_03681.solveEqILP_factorTimePolySpace`: native multi-tape Turing-machine
  certificate for `solveEqILP`.
* `Papers.arxiv_2409_03681.thm_main`: full statement of **Theorem 1 (`thm:main`)**.
* `Papers.arxiv_2409_03681.thm_main_wordRAM_decision`: WordRAM decision corollary.
* `Papers.arxiv_2409_03681.thm_main_nonvacuity_witness`: concrete non-degenerate witness.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

section MainComplexity

private lemma length_encNat_eq_size_main (n : ℕ) : (encNat n).length = n.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

private lemma numCols_le_eqILP_enc (P : EqILPInput) :
    P.numCols ≤ (EqILPInput.enc P).length := by
  have h1 : (encUnary P.numCols).length = P.numCols := by simp [encUnary_apply]
  have h2 : (encUnary P.numCols).length ≤ (EqILPInput.enc P).length := by
    simp only [EqILPInput.enc, Function.Embedding.trans_apply, length_encPair]
    change (encUnary P.numCols).length ≤
      2 * (encUnary P.numRows).length + 1 +
        (2 * (encUnary P.numCols).length + 1 +
          (2 * (encList (encList encIntBin) P.rows).length + 1 +
            (2 * (encList encIntBin P.rhs).length + 1 +
              (encList encIntBin P.obj).length)))
    omega
  omega

private lemma rows_le_eqILP_enc (P : EqILPInput) :
    (encIntMat P.rows).length ≤ (EqILPInput.enc P).length := by
  simp only [EqILPInput.enc, Function.Embedding.trans_apply, length_encPair]
  change (encList (encList encIntBin) P.rows).length ≤
    2 * (encUnary P.numRows).length + 1 +
      (2 * (encUnary P.numCols).length + 1 +
        (2 * (encList (encList encIntBin) P.rows).length + 1 +
          (2 * (encList encIntBin P.rhs).length + 1 +
            (encList encIntBin P.obj).length)))
  omega

attribute [local irreducible] encRat encIntBin encNat encUnary encBool
  IntLPIneq.enc EqILPInput.enc

private theorem binary_max_main_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2) (encPair encNat encNat) encNat :=
  (ite (binary_le.comp ((fst encNat encNat).prod (snd encNat encNat)))
    (snd encNat encNat) (fst encNat encNat)).of_enc_eq fun p ↦ congrArg encNat (by simp [max_def])

private theorem intBin_toNat_main_poly :
    ComputableInPolyTime Int.toNat encIntBin encNat :=
  ((intBin_le' (const (0 : ℤ)) (id' (encIn := encIntBin))).ite'
    intBin_natAbs (const (0 : ℕ))).of_enc_eq fun z ↦ congrArg encNat (by
      by_cases h : (0 : ℤ) ≤ z <;> simp [h] <;> omega)

private theorem rowMaxAbs_poly :
    ComputableInPolyTime
      (fun p : ℕ × List ℤ ↦ p.2.foldl (fun a z ↦ max a z.natAbs) p.1)
      (encPair encNat encIntRow) encNat := by
  let encP := encPair encNat encIntRow
  exact (foldlWith_spec
    (encP := encBool) (encA := encIntBin) (encB := encNat)
    (par := fun _ : ℕ × List ℤ ↦ false) (list := fun p ↦ p.2) (init := fun p ↦ p.1)
    (step := fun _ acc z ↦ max acc z.natAbs)
    (const false) (snd encNat encIntRow) (fst encNat encIntRow)
    (binary_max_main_poly.comp
      (((snd encBool encNat).comp (fst _ encIntBin)).prod (intBin_natAbs.comp (snd _ encIntBin))))
    (fun p _ acc ↦ (encNat acc).length ≤ (encP p).length)
    (fun p ↦ length_le_encPair_left encNat encIntRow p)
    (fun p _ acc z hpre hacc ↦ by
      have hz_mem : z ∈ p.2 := hpre.subset (by simp)
      have hz_len : (encNat z.natAbs).length ≤ (encP p).length := by
        have h1 : (encNat z.natAbs).length ≤ (encIntBin z).length := by
          rw [length_encNat_eq_size_main, length_encIntBin]; omega
        exact h1.trans ((length_le_encList_of_mem encIntBin hz_mem).trans
          (length_le_encPair_right encNat encIntRow p))
      rcases le_total acc z.natAbs with hle | hle
      · simpa [max_eq_right hle] using hz_len
      · simpa [max_eq_left hle] using hacc)
    (size := fun p ↦ (encP p).length)
    PolyBounded.self
    (fun _ _ _ _ h ↦ h)).1

/-- `effDelta` is computable in polynomial time. -/
theorem effDelta_poly : ComputableInPolyTime effDelta EqILPInput.enc encNat := by
  have hmaxA : ComputableInPolyTime EqILPInput.maxAbsA EqILPInput.enc encNat := by
    have hid := id' (encIn := EqILPInput.enc)
    have hm := EqILPInput.enc_numRows_polyTime hid
    have hn := EqILPInput.enc_numCols_polyTime hid
    have hrows := EqILPInput.enc_rows_polyTime hid
    have htakeRows := listTakeWithInput hrows hm
    have hstep : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List ℤ ↦ (q.2.take q.1.1).foldl (fun a z ↦ max a z.natAbs) q.1.2)
        (encPair (encPair encUnary encNat) encIntRow) encNat :=
      rowMaxAbs_poly.comp (((snd encUnary encNat).comp (fst _ encIntRow)).prod
        (listTakeWithInput (snd _ encIntRow) ((fst encUnary encNat).comp (fst _ encIntRow))))
    exact (foldlWith_spec
      (encP := encUnary) (encA := encIntRow) (encB := encNat)
      (par := fun P : EqILPInput ↦ P.numCols)
      (list := fun P ↦ P.rows.take P.numRows)
      (init := fun _ ↦ (0 : ℕ))
      (step := fun n acc row ↦ (row.take n).foldl (fun a z ↦ max a z.natAbs) acc)
      hn htakeRows (const (0 : ℕ)) hstep
      (fun P _ acc ↦ (encNat acc).length ≤ (EqILPInput.enc P).length)
      (fun _ ↦ by rw [length_encNat_eq_size_main]; simp)
      (fun P _ acc row hpre hacc ↦ by
        have hrow_mem : row ∈ P.rows := List.mem_of_mem_take (hpre.subset (by simp))
        have hrow_len : (encIntRow row).length ≤ (EqILPInput.enc P).length :=
          (length_le_encList_of_mem encIntRow hrow_mem).trans (rows_le_eqILP_enc P)
        have hacc_lt : acc < 2 ^ (EqILPInput.enc P).length := by
          have hlt : acc < 2 ^ acc.size := Nat.size_le.mp le_rfl
          rw [length_encNat_eq_size_main] at hacc
          exact hlt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hacc)
        have hz_lt : ∀ z ∈ row.take P.numCols, z.natAbs < 2 ^ (EqILPInput.enc P).length := by
          intro z hz
          have hz_r : z ∈ row := List.mem_of_mem_take hz
          have h1 : z.natAbs.size ≤ (encIntBin z).length := by
            have := length_encIntBin z; omega
          have h2 : z.natAbs.size ≤ (EqILPInput.enc P).length :=
            h1.trans ((length_le_encList_of_mem encIntBin hz_r).trans hrow_len)
          exact (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h2)
        have hfinal_lt : (row.take P.numCols).foldl (fun a z ↦ max a z.natAbs) acc <
            2 ^ (EqILPInput.enc P).length := by
          have haux : ∀ (l : List ℤ) (init : ℕ), init < 2 ^ (EqILPInput.enc P).length →
              (∀ z ∈ l, z.natAbs < 2 ^ (EqILPInput.enc P).length) →
              l.foldl (fun a z ↦ max a z.natAbs) init < 2 ^ (EqILPInput.enc P).length := by
            intro l; induction l with
            | nil => intro _ hi _; exact hi
            | cons z tl ihl =>
              intro init hi hall
              exact ihl _ (max_lt hi (hall z List.mem_cons_self))
                fun w hw ↦ hall w (List.mem_cons_of_mem z hw)
          exact haux _ _ hacc_lt hz_lt
        rw [length_encNat_eq_size_main]
        exact Nat.size_le.mpr hfinal_lt)
      (size := fun P ↦ (EqILPInput.enc P).length)
      PolyBounded.self
      (fun _ _ _ _ h ↦ h)).1
  exact binary_max_main_poly.comp ((const (2 : ℕ)).prod hmaxA)

private theorem supportIndices_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ supportIndices p.1 p.2)
      (encPair encUnary (encList encNat)) (encList encUnary) := by
  let encP := encPair encUnary (encList encNat)
  have hn := fst encUnary (encList encNat)
  have hxs := snd encUnary (encList encNat)
  refine filterWithInput (unary_range' hn) ?_
  have hget := listGetDWithInput (hxs.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℕ)
  exact (bool_not.comp (binary_le' hget (const (0 : ℕ)))).of_enc_eq fun q ↦ congrArg encBool (by
    by_cases h : q.1.2.getD q.2 0 = 0 <;> simp)

private theorem restrictEqToIneq_poly :
    ComputableInPolyTime (fun p : EqILPInput × List ℕ ↦ restrictEqToIneq p.1 p.2)
      (encPair EqILPInput.enc (encList encUnary)) (encPair IntLPIneq.enc encIntRow) := by
  let encP := encPair EqILPInput.enc (encList encUnary)
  have hP := fst EqILPInput.enc (encList encUnary)
  have hsupp := snd EqILPInput.enc (encList encUnary)
  have hm := EqILPInput.enc_numRows_polyTime hP
  have hrowsP := EqILPInput.enc_rows_polyTime hP
  have hrhsP := EqILPInput.enc_rhs_polyTime hP
  have hobjP := EqILPInput.enc_obj_polyTime hP
  have hk := (ComputableInPolyTime.length_list encUnary).comp hsupp
  have hrowsPos : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦ (List.range p.1.numRows).map fun i ↦
        (List.range p.2.length).map fun r ↦ (p.1.rows.getD i []).getD (p.2.getD r 0) 0)
      encP encIntMat := by
    refine mapWithInput (unary_range' hm) ?_
    refine mapWithInput (unary_range' (hk.comp (fst encP encUnary))) ?_
    have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqi := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqr := snd (encPair encP encUnary) encUnary
    have hAi := listGetDWithInput (hrowsP.comp hqP) hqi ([] : List ℤ)
    have hsr := listGetDWithInput (hsupp.comp hqP) hqr (0 : ℕ)
    exact listGetDWithInput hAi hsr (0 : ℤ)
  have hrowsNeg : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦ (List.range p.1.numRows).map fun i ↦
        (List.range p.2.length).map fun r ↦ -((p.1.rows.getD i []).getD (p.2.getD r 0) 0))
      encP encIntMat := by
    refine mapWithInput (unary_range' hm) ?_
    refine mapWithInput (unary_range' (hk.comp (fst encP encUnary))) ?_
    have hqP := (fst encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqi := (snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)
    have hqr := snd (encPair encP encUnary) encUnary
    have hAi := listGetDWithInput (hrowsP.comp hqP) hqi ([] : List ℤ)
    have hsr := listGetDWithInput (hsupp.comp hqP) hqr (0 : ℕ)
    exact intBin_neg.comp (listGetDWithInput hAi hsr (0 : ℤ))
  have hrowsNN : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦ (List.range p.2.length).map fun r ↦
        (List.range p.2.length).map fun t ↦ if decide (t = r) then (-1 : ℤ) else 0)
      encP encIntMat := by
    refine mapWithInput (unary_range' hk) ?_
    refine mapWithInput (unary_range' (hk.comp (fst encP encUnary))) ?_
    have hcond := unary_beq (snd (encPair encP encUnary) encUnary)
      ((snd encP encUnary).comp (fst (encPair encP encUnary) encUnary))
    exact (hcond.ite' (const (-1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun q ↦ congrArg encIntBin (by
      by_cases h : q.2 = q.1.2 <;> simp [h])
  have hrhsPos : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦ (List.range p.1.numRows).map fun i ↦ p.1.rhs.getD i 0)
      encP encIntRow :=
    mapWithInput (unary_range' hm)
      (listGetDWithInput (hrhsP.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
  have hrhsNeg : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦ (List.range p.1.numRows).map fun i ↦ -(p.1.rhs.getD i 0))
      encP encIntRow :=
    mapWithInput (unary_range' hm)
      (intBin_neg.comp
        (listGetDWithInput (hrhsP.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ)))
  have hrhsNN : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦ List.replicate p.2.length (0 : ℤ)) encP encIntRow :=
    ComputableInPolyTime.replicate hk (const (encOut := encIntBin) (0 : ℤ))
  have hlp := IntLPIneq.enc_mk_polyTime (unary_add' (unary_add' hm hm) hk) hk
    (listAppend' (listAppend' hrowsPos hrowsNeg) hrowsNN)
    (listAppend' (listAppend' hrhsPos hrhsNeg) hrhsNN)
  have hnegObj : ComputableInPolyTime
      (fun p : EqILPInput × List ℕ ↦
        (List.range p.2.length).map fun r ↦ -(p.1.obj.getD (p.2.getD r 0) 0))
      encP encIntRow :=
    mapWithInput (unary_range' hk)
      (intBin_neg.comp (listGetDWithInput (hobjP.comp (fst encP encUnary))
        (listGetDWithInput (hsupp.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℕ)) (0 : ℤ)))
  exact hlp.prod hnegObj

private theorem liftSupportSol_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℤ ↦ liftSupportSol p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encUnary) encIntRow)) (encList encNat) := by
  let encP := encPair encUnary (encPair (encList encUnary) encIntRow)
  have hn : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℤ ↦ p.1) encP encUnary := fst _ _
  have hsupp : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℤ ↦ p.2.1) encP (encList encUnary) :=
    (fst _ _).comp (snd _ _)
  have hyZ : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℤ ↦ p.2.2) encP encIntRow :=
    (snd _ _).comp (snd _ _)
  have hidx := (ComputableInPolyTime.zipIdx encUnary).comp hsupp
  refine mapWithInput (unary_range' hn) ?_
  let encQ := encPair encP encUnary
  have hqP := fst encP encUnary
  have hqj := snd encP encUnary
  have htest : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ × List ℤ) × ℕ) × (ℕ × ℕ) ↦ decide (r.2.1 = r.1.2))
      (encPair encQ (encPair encUnary encUnary)) encBool :=
    (unary_beq ((fst encUnary encUnary).comp (snd encQ _)) (hqj.comp (fst encQ _))).of_enc_eq
      fun r ↦ congrArg encBool (by by_cases h : r.2.1 = r.1.2 <;> simp [h])
  have hfind := findWithInput (test := fun (q : (ℕ × List ℕ × List ℤ) × ℕ) (x : ℕ × ℕ) ↦
    decide (x.1 = q.2)) (hidx.comp hqP) htest
  have hbody : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ × List ℤ) × ℕ) × (ℕ × ℕ) ↦ (r.1.1.2.2.getD r.2.2 0).toNat)
      (encPair encQ (encPair encUnary encUnary)) encNat :=
    intBin_toNat_main_poly.comp
      (listGetDWithInput (hyZ.comp (hqP.comp (fst encQ _)))
        ((snd encUnary encUnary).comp (snd encQ _)) (0 : ℤ))
  exact optionElimWithInput hfind (const (0 : ℕ)) hbody

private theorem intDotList_main_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ intDotList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encIntRow encIntRow)) encIntBin := by
  let encP := encPair encUnary (encPair encIntRow encIntRow)
  have hm : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.1) encP encUnary := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.1) encP encIntRow :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.2) encP encIntRow :=
    (snd _ _).comp (snd _ _)
  exact intBin_sum.comp (mapWithInput (unary_range' hm)
    (intBin_mul'
      (listGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
      (listGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))))

private abbrev CandStepIn := ((EqILPInput × ℕ) × EqSolOutput) × EqSolOutput

private abbrev encCandStepIn : CandStepIn ↪ List Bool :=
  encPair (encPair (encPair EqILPInput.enc encNat) encEqSolOutput) encEqSolOutput

private abbrev CandStepSomeIn := CandStepIn × List ℕ

private abbrev encCandStepSomeIn : CandStepSomeIn ↪ List Bool :=
  encPair encCandStepIn (encList encNat)

private theorem candStep_test_poly :
    ComputableInPolyTime
      (fun r : CandStepSomeIn ↦
        decide ((supportIndices r.1.1.1.1.numCols r.2).length ≤
          gammaUpper r.1.1.1.1.numRows r.1.1.1.2))
      encCandStepSomeIn encBool := by
  have hP := ((fst EqILPInput.enc encNat).comp (fst _ encEqSolOutput)).comp
    ((fst _ encEqSolOutput).comp (fst encCandStepIn (encList encNat)))
  have hΔ := ((snd EqILPInput.enc encNat).comp (fst _ encEqSolOutput)).comp
    ((fst _ encEqSolOutput).comp (fst encCandStepIn (encList encNat)))
  have hxs := snd encCandStepIn (encList encNat)
  have hsupp := supportIndices_poly.comp ((EqILPInput.enc_numCols_polyTime hP).prod hxs)
  have hlen := (ComputableInPolyTime.length_list encUnary).comp hsupp
  have hΓ := gammaUpper_poly_unary.comp ((EqILPInput.enc_numRows_polyTime hP).prod hΔ)
  exact unary_le' hlen hΓ

private theorem candStep_sub_poly :
    ComputableInPolyTime
      (fun r : CandStepSomeIn ↦
        restrictEqToIneq r.1.1.1.1 (supportIndices r.1.1.1.1.numCols r.2))
      encCandStepSomeIn (encPair IntLPIneq.enc encIntRow) := by
  have hP := ((fst EqILPInput.enc encNat).comp (fst _ encEqSolOutput)).comp
    ((fst _ encEqSolOutput).comp (fst encCandStepIn (encList encNat)))
  have hxs := snd encCandStepIn (encList encNat)
  have hsupp := supportIndices_poly.comp ((EqILPInput.enc_numCols_polyTime hP).prod hxs)
  exact restrictEqToIneq_poly.comp (hP.prod hsupp)

private theorem candStep_acc_poly :
    ComputableInPolyTime (fun r : CandStepSomeIn ↦ r.1.1.2) encCandStepSomeIn encEqSolOutput :=
  (snd (encPair EqILPInput.enc encNat) encEqSolOutput).comp
    ((fst _ encEqSolOutput).comp (fst encCandStepIn (encList encNat)))

private theorem candStep_merge_poly :
    ComputableInPolyTime
      (fun s : CandStepSomeIn × List ℤ ↦
        let P := s.1.1.1.1.1
        let acc := s.1.1.1.2
        let supp := supportIndices P.numCols s.1.2
        let xCand := liftSupportSol P.numCols supp s.2
        acc.elim (some xCand) fun best ↦
          if decide (intDotList P.numCols P.obj (xCand.map Int.ofNat) <
              intDotList P.numCols P.obj (best.map Int.ofNat)) then
            some xCand
          else some best)
      (encPair encCandStepSomeIn encIntRow) encEqSolOutput := by
  let encS := encPair encCandStepSomeIn encIntRow
  have hr := fst encCandStepSomeIn encIntRow
  have hyZ := snd encCandStepSomeIn encIntRow
  have hP := (((fst EqILPInput.enc encNat).comp (fst _ encEqSolOutput)).comp
    (fst _ encEqSolOutput)).comp ((fst encCandStepIn (encList encNat)).comp hr)
  have hacc := candStep_acc_poly.comp hr
  have hn := EqILPInput.enc_numCols_polyTime hP
  have hobj := EqILPInput.enc_obj_polyTime hP
  have hxs := (snd encCandStepIn (encList encNat)).comp hr
  have hsupp := supportIndices_poly.comp (hn.prod hxs)
  have hxCand := liftSupportSol_poly.comp (hn.prod (hsupp.prod hyZ))
  have hnone := (optionSome (encList encNat)).comp hxCand
  let mergeSome : (CandStepSomeIn × List ℤ) → List ℕ → EqSolOutput := fun s best ↦
    let P := s.1.1.1.1.1
    let supp := supportIndices P.numCols s.1.2
    let xCand := liftSupportSol P.numCols supp s.2
    if decide (intDotList P.numCols P.obj (xCand.map Int.ofNat) <
        intDotList P.numCols P.obj (best.map Int.ofNat)) then
      some xCand
    else some best
  have hsome : ComputableInPolyTime (fun u ↦ mergeSome u.1 u.2)
      (encPair encS (encList encNat)) encEqSolOutput := by
    have hus := fst encS (encList encNat)
    have hbest := snd encS (encList encNat)
    have hxc := hxCand.comp hus
    have hxcZ := (ComputableInPolyTime.map intBin_natCast).comp hxc
    have hbestZ := (ComputableInPolyTime.map intBin_natCast).comp hbest
    have hdot1 := intDotList_main_poly.comp ((hn.comp hus).prod ((hobj.comp hus).prod hxcZ))
    have hdot2 := intDotList_main_poly.comp ((hn.comp hus).prod ((hobj.comp hus).prod hbestZ))
    exact ((intBin_lt' hdot1 hdot2).ite'
      ((optionSome (encList encNat)).comp hxc)
      ((optionSome (encList encNat)).comp hbest)).of_enc_eq fun _ ↦ congrArg encEqSolOutput rfl
  exact (optionElimWithInput hacc hnone hsome).of_enc_eq fun _ ↦ congrArg encEqSolOutput rfl

private theorem candStep_acc0_poly :
    ComputableInPolyTime (fun q : CandStepIn ↦ q.1.2) encCandStepIn encEqSolOutput :=
  (snd (encPair EqILPInput.enc encNat) encEqSolOutput).comp (fst _ encEqSolOutput)

private noncomputable def solveCandStepCertificate :
    NativeCertificate solveCandStep encCandStepIn encEqSolOutput :=
  let cSolveOpt := NativeCertificate.option
    (lenstraOptCertificate.comp (NativeCertificate.ofPolyTime candStep_sub_poly))
    (NativeCertificate.ofPolyTime candStep_acc_poly)
    (NativeCertificate.ofPolyTime candStep_merge_poly)
  let cSome := NativeCertificate.branch
    (NativeCertificate.ofPolyTime candStep_test_poly)
    cSolveOpt
    (NativeCertificate.ofPolyTime candStep_acc_poly)
  (NativeCertificate.option
    (NativeCertificate.ofPolyTime (snd _ encEqSolOutput))
    (NativeCertificate.ofPolyTime candStep_acc0_poly)
    cSome).congr fun q ↦ by
      rcases q with ⟨q1, (_ | xs)⟩ <;> rfl

private theorem solveCandStepCertificate_factorTimePolySpace :
    solveCandStepCertificate.FactorTimePolySpace
      (fun q : CandStepIn ↦ lkTimeFactor (gammaUpper q.1.1.1.numRows q.1.1.2)) := by
  unfold solveCandStepCertificate
  have hK1 : ∀ q : CandStepIn, 1 ≤ lkTimeFactor (gammaUpper q.1.1.1.numRows q.1.1.2) :=
    fun _ ↦ one_le_lkTimeFactor _
  have hK1_r : ∀ r : CandStepSomeIn, 1 ≤ lkTimeFactor (gammaUpper r.1.1.1.1.numRows r.1.1.1.2) :=
    fun _ ↦ one_le_lkTimeFactor _
  have hlenstra_r : (lenstraOptCertificate.comp
      (NativeCertificate.ofPolyTime candStep_sub_poly)).FactorTimePolySpace
      (fun r : CandStepSomeIn ↦ lkTimeFactor (supportIndices r.1.1.1.1.numCols r.2).length) :=
    (lenstraOptCertificate_factorTimePolySpace.comp_polyPre candStep_sub_poly
      (fun _ ↦ one_le_lkTimeFactor _)).mono fun _ ↦ le_rfl
  have hcSolve : (NativeCertificate.option
      (lenstraOptCertificate.comp (NativeCertificate.ofPolyTime candStep_sub_poly))
      (NativeCertificate.ofPolyTime candStep_acc_poly)
      (NativeCertificate.ofPolyTime candStep_merge_poly)).FactorTimePolySpace
      (fun r : CandStepSomeIn ↦ lkTimeFactor (supportIndices r.1.1.1.1.numCols r.2).length) :=
    NativeCertificate.FactorTimePolySpace.option
      (fun _ ↦ one_le_lkTimeFactor _)
      hlenstra_r
      ((NativeCertificate.FactorTimePolySpace.ofPolyTime candStep_acc_poly).mono
        fun _ ↦ one_le_lkTimeFactor _)
      (NativeCertificate.FactorTimePolySpace.ofPolyTime candStep_merge_poly)
      (fun _ _ _ ↦ one_le_lkTimeFactor _)
  have hcSome : (NativeCertificate.branch
      (NativeCertificate.ofPolyTime candStep_test_poly) _
      (NativeCertificate.ofPolyTime candStep_acc_poly)).FactorTimePolySpace
      (fun r : CandStepSomeIn ↦ lkTimeFactor (gammaUpper r.1.1.1.1.numRows r.1.1.1.2)) :=
    NativeCertificate.FactorTimePolySpace.branch
      ((NativeCertificate.FactorTimePolySpace.ofPolyTime candStep_test_poly).mono hK1_r)
      hcSolve
      (fun r hr ↦ by
        simp only [decide_eq_true_eq] at hr
        exact lkTimeFactor_mono hr)
      ((NativeCertificate.FactorTimePolySpace.ofPolyTime candStep_acc_poly).mono hK1_r)
  have houter := NativeCertificate.FactorTimePolySpace.option hK1
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime (snd _ encEqSolOutput)).mono hK1)
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime candStep_acc0_poly).mono hK1)
    hcSome
    (fun _ _ _ ↦ le_rfl)
  exact houter.congr _

private lemma length_encList_le_of_forall_main {α : Type} (encA : α ↪ List Bool)
    (l : List α) (B : ℕ) (hB : ∀ x ∈ l, (encA x).length ≤ B) :
    (encList encA l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons hd tl ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hhd := hB hd (List.mem_cons_self ..)
    have htl := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    have : (tl.length + 1) * (2 * B + 1) = (2 * B + 1) + tl.length * (2 * B + 1) := by ring
    omega

/-- **Native multi-tape Turing-machine certificate for `solveEqILP`**:
runs in factored time `O(mainTimeFactor P.numRows (effDelta P) * poly(I))` and polynomial space. -/
theorem solveEqILP_factorTimePolySpace :
    ∃ cert : NativeCertificate solveEqILP EqILPInput.enc encEqSolOutput,
      cert.FactorTimePolySpace (fun P ↦ mainTimeFactor P.numRows (effDelta P)) := by
  let encP := encPair EqILPInput.enc encNat
  -- Polynomial accumulator length bound across the entire candidate stream.
  obtain ⟨C_sub, d_sub, hC_sub⟩ := restrictEqToIneq_poly.polyBounded_length.exists_le
  obtain ⟨C_lsp, d_lsp, hC_lsp⟩ :=
    lenstraOptCertificate_factorTimePolySpace.space_polyBounded.exists_le
  obtain ⟨C_lout, hC_lout⟩ := lenstraOptCertificate.computes.length_le
  obtain ⟨C_lift, d_lift, hC_lift⟩ := liftSupportSol_poly.polyBounded_length.exists_le
  let S_supp : EqILPInput × ℕ → ℕ := fun p ↦
    ((encP p).length + 1) * (2 * (encP p).length + 1)
  have hS_supp_poly : PolyBounded (fun p ↦ (encP p).length) S_supp :=
    (PolyBounded.self.add (.const 1)).mul (((PolyBounded.const 2).mul .self).add (.const 1))
  let S_sub : EqILPInput × ℕ → ℕ := fun p ↦
    C_sub * (2 * (encP p).length + S_supp p + 4) ^ d_sub
  have hS_sub_poly : PolyBounded (fun p ↦ (encP p).length) S_sub :=
    (PolyBounded.const C_sub).mul
      (((((PolyBounded.const 2).mul .self).add hS_supp_poly).add (.const 4)).pow d_sub)
  let S_yZ : EqILPInput × ℕ → ℕ := fun p ↦
    C_lout * (C_lsp * (S_sub p + 1) ^ d_lsp + 1)
  have hS_yZ_poly : PolyBounded (fun p ↦ (encP p).length) S_yZ :=
    (PolyBounded.const C_lout).mul
      (((PolyBounded.const C_lsp).mul ((hS_sub_poly.add (.const 1)).pow d_lsp)).add (.const 1))
  let B_acc : EqILPInput × ℕ → ℕ := fun p ↦
    C_lift * (2 * (encP p).length + 2 * S_supp p + S_yZ p + 8) ^ d_lift + 2
  have hB_acc_poly : PolyBounded (fun p ↦ (encP p).length) B_acc :=
    ((PolyBounded.const C_lift).mul
      ((((((PolyBounded.const 2).mul .self).add ((PolyBounded.const 2).mul hS_supp_poly)).add
        hS_yZ_poly).add (.const 8)).pow d_lift)).add (.const 2)
  have hcand_enc_le : ∀ (p : EqILPInput × ℕ) (supp : List ℕ) (yZ : List ℤ),
      supp.length ≤ p.1.numCols → (∀ j ∈ supp, j < p.1.numCols) →
      lenstraOpt (restrictEqToIneq p.1 supp).1 (restrictEqToIneq p.1 supp).2 = some yZ →
      (encEqSolOutput (some (liftSupportSol p.1.numCols supp yZ))).length ≤ B_acc p := by
    intro p supp yZ hslen hslt hyZ
    have hP_le : (EqILPInput.enc p.1).length ≤ (encP p).length :=
      length_le_encPair_left EqILPInput.enc encNat p
    have hn_le : p.1.numCols ≤ (encP p).length := (numCols_le_eqILP_enc p.1).trans hP_le
    have hsupp_enc : (encList encUnary supp).length ≤ S_supp p := by
      have h1 := length_encList_le_of_forall_main encUnary supp (encP p).length (fun j hj ↦ by
        have : j < p.1.numCols := hslt j hj
        have hlen : (encUnary j).length = j := by simp [encUnary_apply]
        omega)
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    have hsub_in : (encPair EqILPInput.enc (encList encUnary) (p.1, supp)).length ≤
        2 * (encP p).length + S_supp p + 2 := by
      rw [length_encPair]; dsimp only; omega
    have hsub_enc : (encPair IntLPIneq.enc encIntRow (restrictEqToIneq p.1 supp)).length ≤
        S_sub p :=
      (hC_sub (p.1, supp)).trans
        (Nat.mul_le_mul_left C_sub (Nat.pow_le_pow_left (by omega) d_sub))
    have hyZ_enc : (encIntRow yZ).length ≤ S_yZ p := by
      have hout := hC_lout (restrictEqToIneq p.1 supp)
      rw [hyZ, encOption_some, List.length_cons] at hout
      have hsp : lenstraOptCertificate.space (restrictEqToIneq p.1 supp) ≤
          C_lsp * (S_sub p + 1) ^ d_lsp :=
        (hC_lsp (restrictEqToIneq p.1 supp)).trans
          (Nat.mul_le_mul_left C_lsp (Nat.pow_le_pow_left (by omega) d_lsp))
      have h1 : (encIntRow yZ).length ≤ C_lout * (C_lsp * (S_sub p + 1) ^ d_lsp + 1) :=
        (by omega : (encIntRow yZ).length ≤ (encIntRow yZ).length + 1).trans
          (hout.trans (Nat.mul_le_mul_left C_lout (by omega)))
      exact h1
    have hlift_in :
        (encPair encUnary (encPair (encList encUnary) encIntRow) (p.1.numCols, supp, yZ)).length ≤
          2 * (encP p).length + 2 * S_supp p + S_yZ p + 4 := by
      have h1 : (encPair encUnary (encPair (encList encUnary) encIntRow)
          (p.1.numCols, supp, yZ)).length =
          2 * (encUnary p.1.numCols).length + 1 +
            (2 * (encList encUnary supp).length + 1 + (encIntRow yZ).length) := by
        rw [length_encPair, length_encPair]
      have hu : (encUnary p.1.numCols).length = p.1.numCols := by simp [encUnary_apply]
      omega
    have hlift_enc : (encList encNat (liftSupportSol p.1.numCols supp yZ)).length ≤
        C_lift * (2 * (encP p).length + 2 * S_supp p + S_yZ p + 8) ^ d_lift :=
      (hC_lift (p.1.numCols, supp, yZ)).trans
        (Nat.mul_le_mul_left C_lift (Nat.pow_le_pow_left (by omega) d_lift))
    have hopt_len : (encEqSolOutput (some (liftSupportSol p.1.numCols supp yZ))).length =
        (encList encNat (liftSupportSol p.1.numCols supp yZ)).length + 1 := by
      change (encOption (encList encNat) (some (liftSupportSol p.1.numCols supp yZ))).length = _
      rw [encOption_some, List.length_cons]
    dsimp only [B_acc]; omega
  have hB_inv : ∀ (p : EqILPInput × ℕ) (j : ℕ), j ≤ candidateBoxCount p.1.numRows p.2 →
      (encEqSolOutput ((List.range j).foldl
        (fun acc idx ↦ solveCandStep ((p, acc), candidateFromIdxList p.1 p.2 idx)) none)).length ≤
        B_acc p := by
    intro p j _
    suffices ∀ m : ℕ, (encEqSolOutput ((List.range m).foldl
        (fun acc idx ↦ solveCandStep ((p, acc), candidateFromIdxList p.1 p.2 idx)) none)).length ≤
        B_acc p from this j
    intro m
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have h0 : (encEqSolOutput none).length = 0 := by
        change (encOption (encList encNat) none).length = 0
        simp [encOption]
      rw [h0]; exact Nat.zero_le _
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl
        (fun acc idx ↦ solveCandStep ((p, acc), candidateFromIdxList p.1 p.2 idx)) none
      cases hcand_k : candidateFromIdxList p.1 p.2 k with
      | none =>
        have : solveCandStep ((p, acc), none) = acc := rfl
        rwa [this]
      | some xs =>
        by_cases hle : (supportIndices p.1.numCols xs).length ≤ gammaUpper p.1.numRows p.2
        · rcases hopt : lenstraOpt (restrictEqToIneq p.1 (supportIndices p.1.numCols xs)).1
              (restrictEqToIneq p.1 (supportIndices p.1.numCols xs)).2 with _ | yZ
          · have : solveCandStep ((p, acc), some xs) = acc := by
              change (if decide ((supportIndices p.1.numCols xs).length ≤
                  gammaUpper p.1.numRows p.2) then _ else acc) = acc
              simp [hle, hopt]
            rwa [this]
          · have hcand := hcand_enc_le p (supportIndices p.1.numCols xs) yZ
              (supportIndices_length_le_n p.1.numCols xs)
              (fun j hj ↦ (mem_supportIndices_iff.mp hj).1) hopt
            cases hacc : acc with
            | none =>
              have : solveCandStep ((p, none), some xs) =
                  some (liftSupportSol p.1.numCols (supportIndices p.1.numCols xs) yZ) := by
                change (if decide ((supportIndices p.1.numCols xs).length ≤
                    gammaUpper p.1.numRows p.2) then _ else none) = _
                simp [hle, hopt]
              rw [this]; exact hcand
            | some best =>
              by_cases hlt :
                  intDotList p.1.numCols p.1.obj
                    ((liftSupportSol p.1.numCols (supportIndices p.1.numCols xs) yZ).map
                      Int.ofNat) <
                  intDotList p.1.numCols p.1.obj (best.map Int.ofNat)
              · have h1 : solveCandStep ((p, some best), some xs) =
                    some (liftSupportSol p.1.numCols (supportIndices p.1.numCols xs) yZ) := by
                  change (if decide ((supportIndices p.1.numCols xs).length ≤
                      gammaUpper p.1.numRows p.2) then _ else some best) = _
                  simp only [hle, decide_true, ↓reduceIte, hopt, Option.elim_some, hlt]
                rw [h1]; exact hcand
              · have h2 : solveCandStep ((p, some best), some xs) = some best := by
                  change (if decide ((supportIndices p.1.numCols xs).length ≤
                      gammaUpper p.1.numRows p.2) then _ else some best) = _
                  simp only [hle, decide_true, ↓reduceIte, hopt, Option.elim_some, hlt,
                    decide_false, Bool.false_eq_true]
                rw [h2]; rwa [hacc] at ih
        · have : solveCandStep ((p, acc), some xs) = acc := by
            change (if decide ((supportIndices p.1.numCols xs).length ≤
                gammaUpper p.1.numRows p.2) then _ else acc) = acc
            simp [hle]
          rwa [this]
  obtain ⟨cStream, hcStream⟩ := streamCandidates_factorTimePolySpace
    (encA := encEqSolOutput) (init := fun _ ↦ none) (const none)
    solveCandStepCertificate solveCandStepCertificate_factorTimePolySpace
    (Ksub := fun p ↦ lkTimeFactor (gammaUpper p.1.numRows p.2))
    (B := B_acc) hB_acc_poly (fun _ _ _ _ _ _ ↦ le_rfl) hB_inv
  let hpair : ComputableInPolyTime (fun P : EqILPInput ↦ (P, effDelta P)) EqILPInput.enc encP :=
    (id' (encIn := EqILPInput.enc)).prod effDelta_poly
  let cMain : NativeCertificate solveEqILP EqILPInput.enc encEqSolOutput :=
    (NativeCertificate.branch
      (NativeCertificate.ofPolyTime lpHasNegRay_poly)
      (NativeCertificate.const none)
      (cStream.comp (NativeCertificate.ofPolyTime hpair))).congr fun _ ↦ rfl
  refine ⟨cMain, ?_⟩
  have hK1 : ∀ P : EqILPInput, 1 ≤ mainTimeFactor P.numRows (effDelta P) :=
    fun P ↦ one_le_mainTimeFactor P.numRows (effDelta P)
  have hno := hcStream.comp_polyPre hpair hK1
  have htest := (NativeCertificate.FactorTimePolySpace.ofPolyTime lpHasNegRay_poly).mono hK1
  have hyes := (NativeCertificate.FactorTimePolySpace.ofIsPolynomial
    (NativeCertificate.const_isPolynomial (ei := EqILPInput.enc) (eb := encEqSolOutput)
      (none : EqSolOutput))).mono hK1
  exact (NativeCertificate.FactorTimePolySpace.branch htest hyes (fun _ _ ↦ le_rfl) hno).congr _

/-- **Theorem 1 (`thm:main`, `main.tex:554-564`)**:
There exists an algorithm solving equality-form integer linear programming
`min { cᵀ x : A x = b, x ∈ ℤ_{≥ 0}^n }` (Equation `(1)`) returning an optimal solution iff one
exists (and `none` otherwise), running in time
`(m * Δ) ^ (O(m * (log m + log log Δ))) * poly(I)` (explicitly bounded for every `Δ > 1` with
`‖A‖_∞ ≤ Δ` and `1 ≤ m` by
`C * (m * Δ) ^ (5100 * m * (log₂ m + log₂ (log₂ Δ + 1) + 1)) * (I + 1) ^ d`)
and polynomial space `O((I + 1) ^ d)`, unconditionally under standard Lean axioms. -/
theorem thm_main :
    ∃ (solver : EqILPInput → EqSolOutput)
      (cert : NativeCertificate solver EqILPInput.enc encEqSolOutput)
      (C d : ℕ),
      (∀ P : EqILPInput,
        (∀ x, solver P = some x →
          x.length = P.numCols ∧
          IsOptimal P.toMatrix P.toRhs P.toObj (fun j ↦ x.getD j.val 0)) ∧
        (solver P = none ↔
          ¬ ((∃ x : Fin P.numCols → ℕ, IsFeasible P.toMatrix P.toRhs x) ∧
             IsBounded P.toMatrix P.toRhs P.toObj))) ∧
      (∀ (P : EqILPInput) (Δ : ℕ), 1 ≤ P.numRows → 1 < Δ → InfNormLe P.toMatrix Δ →
        cert.time P ≤
          C * (P.numRows * Δ) ^
              (5100 * P.numRows * (Nat.log 2 P.numRows + Nat.log 2 (Nat.log 2 Δ + 1) + 1)) *
            ((EqILPInput.enc P).length + 1) ^ d) ∧
      (∀ P : EqILPInput, cert.space P ≤ C * ((EqILPInput.enc P).length + 1) ^ d) ∧
      ComputableInPolySpace solver EqILPInput.enc encEqSolOutput := by
  obtain ⟨cert, hftps⟩ := solveEqILP_factorTimePolySpace
  have hps : ComputableInPolySpace solveEqILP EqILPInput.enc encEqSolOutput :=
    hftps.computableInPolySpace
  obtain ⟨C, d, hCd⟩ := hftps
  refine ⟨solveEqILP, cert, C, d, solveEqILP_spec, ?_, fun P ↦ (hCd P).2, hps⟩
  intro P Δ hm hΔ hA
  have hΔ2 : 2 ≤ Δ := by omega
  have heff : effDelta P ≤ Δ := effDelta_le_of_infNormLe P hΔ2 hA
  have hfac : mainTimeFactor P.numRows (effDelta P) ≤
      (P.numRows * Δ) ^
        (5100 * P.numRows * (Nat.log 2 P.numRows + Nat.log 2 (Nat.log 2 Δ + 1) + 1)) :=
    (mainTimeFactor_mono_delta heff).trans (mainTimeFactor_le_pow hm hΔ2)
  exact (hCd P).1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hfac))

end MainComplexity

section WordRAMCorollary

/-- Decision language of equality-form ILPs admitting an optimal solution (feasible & bounded). -/
@[expose] def EqILPHasOptimal : Set EqILPInput :=
  { P | ∃ x : Fin P.numCols → ℕ, IsOptimal P.toMatrix P.toRhs P.toObj x }

/-- Decision language of feasible equality-form ILPs `∃ x ∈ ℕ^n, A x = b`. -/
@[expose] def EqILPFeasible : Set EqILPInput :=
  { P | ∃ x : Fin P.numCols → ℕ, IsFeasible P.toMatrix P.toRhs x }

/-- **WordRAM Decision Corollary (`main.tex:576-580`)**:
Both `EqILPHasOptimal` and `EqILPFeasible` are uniformly decidable on the logarithmic-word-size
WordRAM (`Cslib.WordRAM.UniformDecidableInTimeLogWord .additive`) in
`O(mainTimeFactor P.numRows (effDelta P) * poly(I))` instructions. -/
theorem thm_main_wordRAM_decision :
    (∃ C e : ℕ,
      Cslib.WordRAM.UniformDecidableInTimeLogWord .additive EqILPHasOptimal
        (fun _ P ↦ (EqILPInput.enc P).map Bool.toNat)
        (fun P ↦ (EqILPInput.enc P).length)
        (fun P _ ↦ C * (mainTimeFactor P.numRows (effDelta P) *
          ((EqILPInput.enc P).length + 1) ^ e) + C)) ∧
    (∃ C e : ℕ,
      Cslib.WordRAM.UniformDecidableInTimeLogWord .additive EqILPFeasible
        (fun _ P ↦ (EqILPInput.enc P).map Bool.toNat)
        (fun P ↦ (EqILPInput.enc P).length)
        (fun P _ ↦ C * (mainTimeFactor P.numRows (effDelta P) *
          ((EqILPInput.enc P).length + 1) ^ e) + C)) := by
  obtain ⟨cMain, hcMain⟩ := solveEqILP_factorTimePolySpace
  have hisSome_poly : ComputableInPolyTime (fun o : EqSolOutput ↦ o.isSome)
      encEqSolOutput encBool :=
    (optionElimWithInput (body := fun (_ : EqSolOutput) (_ : List ℕ) ↦ true)
      (id' (encIn := encEqSolOutput)) (const false) (const true)).of_enc_eq
      fun o ↦ congrArg encBool (by cases o <;> rfl)
  -- Part 1: `EqILPHasOptimal`.
  have hdec1_ftps : ((NativeCertificate.ofPolyTime hisSome_poly).comp cMain).FactorTimePolySpace
      (fun P ↦ mainTimeFactor P.numRows (effDelta P)) :=
    hcMain.comp_ofPolyTime (fun P ↦ one_le_mainTimeFactor P.numRows (effDelta P)) hisSome_poly
  obtain ⟨e1, ho1⟩ := hdec1_ftps.computableInO
  obtain ⟨k1, htm1, _⟩ := ho1
  have hmem1 : ∀ P : EqILPInput, P ∈ EqILPHasOptimal ↔ (solveEqILP P).isSome = true := by
    intro P
    rw [Option.isSome_iff_ne_none, ne_eq, (solveEqILP_spec P).2, not_not]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, hx.1⟩, ⟨objVal P.toObj x, hx.2⟩⟩
    · rintro ⟨hfeas, hbdd⟩
      obtain ⟨x, hx, _⟩ := exists_unique_isLexMinOptimal hfeas hbdd
      exact ⟨x, hx.1⟩
  have hdts1 : DecidableInTimeAndSpace EqILPHasOptimal EqILPInput.enc
      (fun P ↦ k1 * (mainTimeFactor P.numRows (effDelta P) *
        ((EqILPInput.enc P).length + 1) ^ e1 + 1))
      (fun P ↦ k1 * (((EqILPInput.enc P).length + 1) ^ e1 + 1)) :=
    decidableInTimeAndSpace_iff.mpr ⟨fun P ↦ (solveEqILP P).isSome, htm1, hmem1⟩
  obtain ⟨C1, kw1, hkw1, hram1⟩ :=
    Cslib.WordRAM.uniformDecidableInTimeLogWord_of_decidableInTimeAndSpace
      hdts1 (D := 2 * k1) (e := e1) fun P ↦ by
        have h1 : 1 ≤ ((EqILPInput.enc P).length + 1) ^ e1 := Nat.one_le_pow _ _ (by omega)
        nlinarith
  -- Part 2: `EqILPFeasible` via zero objective `P0 := { P with obj := [] }`.
  have hzeroObj_poly : ComputableInPolyTime
      (fun P : EqILPInput ↦ EqILPInput.mk P.numRows P.numCols P.rows P.rhs [])
      EqILPInput.enc EqILPInput.enc := by
    have hid := id' (encIn := EqILPInput.enc)
    exact EqILPInput.enc_mk_polyTime (EqILPInput.enc_numRows_polyTime hid)
      (EqILPInput.enc_numCols_polyTime hid) (EqILPInput.enc_rows_polyTime hid)
      (EqILPInput.enc_rhs_polyTime hid) (const [])
  have hdec2_ftps : (((NativeCertificate.ofPolyTime hisSome_poly).comp cMain).comp
      (NativeCertificate.ofPolyTime hzeroObj_poly)).FactorTimePolySpace
      (fun P ↦ mainTimeFactor P.numRows (effDelta P)) :=
    hdec1_ftps.comp_polyPre hzeroObj_poly (fun P ↦ one_le_mainTimeFactor P.numRows (effDelta P))
  obtain ⟨e2, ho2⟩ := hdec2_ftps.computableInO
  obtain ⟨k2, htm2, _⟩ := ho2
  have hmem2 : ∀ P : EqILPInput, P ∈ EqILPFeasible ↔
      (solveEqILP (EqILPInput.mk P.numRows P.numCols P.rows P.rhs [])).isSome = true := by
    intro P
    set P0 := EqILPInput.mk P.numRows P.numCols P.rows P.rhs []
    rw [Option.isSome_iff_ne_none, ne_eq, (solveEqILP_spec P0).2, not_not]
    have hbdd0 : IsBounded P0.toMatrix P0.toRhs P0.toObj := by
      refine ⟨0, fun x _ ↦ ?_⟩
      change (0 : ℤ) ≤ ∑ j : Fin P0.numCols, (P0.obj.getD j.val 0) * toIntVec x j
      simp [P0]
    exact ⟨fun h ↦ ⟨h, hbdd0⟩, fun h ↦ h.1⟩
  have hdts2 : DecidableInTimeAndSpace EqILPFeasible EqILPInput.enc
      (fun P ↦ k2 * (mainTimeFactor P.numRows (effDelta P) *
        ((EqILPInput.enc P).length + 1) ^ e2 + 1))
      (fun P ↦ k2 * (((EqILPInput.enc P).length + 1) ^ e2 + 1)) :=
    decidableInTimeAndSpace_iff.mpr
      ⟨fun P ↦ (solveEqILP (EqILPInput.mk P.numRows P.numCols P.rows P.rhs [])).isSome, htm2, hmem2⟩
  obtain ⟨C2, kw2, hkw2, hram2⟩ :=
    Cslib.WordRAM.uniformDecidableInTimeLogWord_of_decidableInTimeAndSpace
      hdts2 (D := 2 * k2) (e := e2) fun P ↦ by
        have h1 : 1 ≤ ((EqILPInput.enc P).length + 1) ^ e2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
  refine ⟨⟨C1 * (k1 + 1) + C1, e1, kw1, hkw1,
      hram1.mono (fun P _ ↦ ?_) (fun _ _ h ↦ h) hram1.inputAdmissible⟩,
    ⟨C2 * (k2 + 1) + C2, e2, kw2, hkw2,
      hram2.mono (fun P _ ↦ ?_) (fun _ _ h ↦ h) hram2.inputAdmissible⟩⟩
  · have h1 : 1 ≤ mainTimeFactor P.numRows (effDelta P) * ((EqILPInput.enc P).length + 1) ^ e1 :=
      Nat.mul_pos (one_le_mainTimeFactor _ _) (Nat.one_le_pow _ _ (by omega))
    nlinarith
  · have h1 : 1 ≤ mainTimeFactor P.numRows (effDelta P) * ((EqILPInput.enc P).length + 1) ^ e2 :=
      Nat.mul_pos (one_le_mainTimeFactor _ _) (Nat.one_le_pow _ _ (by omega))
    nlinarith

end WordRAMCorollary

section NonVacuityWitness

/-- **Unconditional non-degenerate joint non-vacuity witness for Theorem 1 (`thm_main`)**:
On the concrete `2 × 3` equality-form ILP with `A = [[2, 1, 1], [1, 2, 1]]`, `b = [4, 5]`,
`c = [2, 1, 5]`, and `Δ = 2 > 1`:
- `m = 2 ≥ 1`, `n = 3`, `1 < Δ`, and `InfNormLe P.toMatrix 2`;
- There are two distinct feasible integer solutions `(1, 2, 0)` (cost `4`) and `(0, 1, 3)`
  (cost `16`);
- `solveEqILP P = some [1, 2, 0]`, achieving the strict unique optimum `4`. -/
theorem thm_main_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 3) ℤ := ![![2, 1, 1], ![1, 2, 1]]
    let b : Fin 2 → ℤ := ![4, 5]
    let c : Fin 3 → ℤ := ![2, 1, 5]
    let P : EqILPInput := EqILPInput.ofMatrix A b c
    1 ≤ P.numRows ∧ 1 < (2 : ℕ) ∧ InfNormLe P.toMatrix 2 ∧
    IsFeasible P.toMatrix P.toRhs ![1, 2, 0] ∧
    IsFeasible P.toMatrix P.toRhs ![0, 1, 3] ∧
    objVal P.toObj ![1, 2, 0] < objVal P.toObj ![0, 1, 3] ∧
    solveEqILP P = some [1, 2, 0] := by
  intro A b c P
  have hM : P.toMatrix = A := EqILPInput.ofMatrix_toMatrix A b c
  have hB : P.toRhs = b := EqILPInput.ofMatrix_toRhs A b c
  have hC : P.toObj = c := EqILPInput.ofMatrix_toObj A b c
  have hA2 : InfNormLe P.toMatrix 2 := by
    rw [hM]; intro i j; fin_cases i <;> fin_cases j <;> decide
  have hfeas1 : IsFeasible P.toMatrix P.toRhs ![1, 2, 0] := by
    rw [hM, hB]; change A *ᵥ toIntVec ![1, 2, 0] = b; ext i; fin_cases i <;> decide
  have hfeas2 : IsFeasible P.toMatrix P.toRhs ![0, 1, 3] := by
    rw [hM, hB]; change A *ᵥ toIntVec ![0, 1, 3] = b; ext i; fin_cases i <;> decide
  have hlt : objVal P.toObj ![1, 2, 0] < objVal P.toObj ![0, 1, 3] := by
    rw [hC]; change c ⬝ᵥ toIntVec ![1, 2, 0] < c ⬝ᵥ toIntVec ![0, 1, 3]; decide
  have huniq_opt : ∀ y : Fin 3 → ℕ, IsFeasible A b y →
      objVal c ![1, 2, 0] ≤ objVal c y ∧ (objVal c y = objVal c ![1, 2, 0] → y = ![1, 2, 0]) := by
    intro y hy
    have h0 : 2 * (y 0 : ℤ) + (y 1 : ℤ) + (y 2 : ℤ) = 4 := by
      have := congrFun hy 0
      simpa [mulVec, dotProduct, Fin.sum_univ_three, A, b, toIntVec_apply] using this
    have h1 : (y 0 : ℤ) + 2 * (y 1 : ℤ) + (y 2 : ℤ) = 5 := by
      have := congrFun hy 1
      simpa [mulVec, dotProduct, Fin.sum_univ_three, A, b, toIntVec_apply] using this
    have hobj_y : objVal c y = 2 * (y 0 : ℤ) + (y 1 : ℤ) + 5 * (y 2 : ℤ) := by
      change ∑ j : Fin 3, c j * toIntVec y j = _
      simp [Fin.sum_univ_three, c, toIntVec_apply]
    have hobj_1 : objVal c ![1, 2, 0] = 4 := by change c ⬝ᵥ toIntVec ![1, 2, 0] = 4; decide
    rw [hobj_y, hobj_1]
    refine ⟨by omega, fun heq ↦ ?_⟩
    have hy0 : y 0 = 1 := by omega
    have hy1 : y 1 = 2 := by omega
    have hy2 : y 2 = 0 := by omega
    ext j; fin_cases j <;> simp [hy0, hy1, hy2]
  have hbdd : IsBounded P.toMatrix P.toRhs P.toObj := by
    refine ⟨4, fun y hy ↦ ?_⟩
    have hy' : IsFeasible A b y := by rwa [hM, hB] at hy
    rw [hC]
    have hle : objVal c ![1, 2, 0] ≤ objVal c y := (huniq_opt y hy').1
    have h4 : objVal c ![1, 2, 0] = 4 := by change c ⬝ᵥ toIntVec ![1, 2, 0] = 4; decide
    rw [h4] at hle
    exact hle
  have hspec := solveEqILP_spec P
  rcases hres : solveEqILP P with _ | x
  · exact absurd ⟨⟨![1, 2, 0], hfeas1⟩, hbdd⟩ (hspec.2.mp hres)
  · obtain ⟨hxlen, hxopt⟩ := hspec.1 x hres
    have hx_feasA : IsFeasible A b (fun j : Fin 3 ↦ x.getD j.val 0) := by
      have h := hxopt.1
      rw [hM, hB] at h
      exact h
    have hx_le : objVal c (fun j : Fin 3 ↦ x.getD j.val 0) ≤ objVal c ![1, 2, 0] := by
      have h := hxopt.2 ![1, 2, 0] hfeas1
      rw [hC] at h
      exact h
    obtain ⟨hx_ge, hx_eq⟩ := huniq_opt (fun j ↦ x.getD j.val 0) hx_feasA
    have hfn : (fun j : Fin 3 ↦ x.getD j.val 0) = ![1, 2, 0] := hx_eq (le_antisymm hx_le hx_ge)
    have hx_list : x = [1, 2, 0] := by
      have hlen3 : x.length = 3 := hxlen
      match x, hlen3 with
      | [a, b0, c0], _ =>
        have h0 := congrFun hfn 0
        have h1 := congrFun hfn 1
        have h2 := congrFun hfn 2
        simp at h0 h1 h2
        simp [h0, h1, h2]
    refine ⟨by decide, by decide, hA2, hfeas1, hfeas2, hlt, ?_⟩
    rw [hx_list]

end NonVacuityWitness

end Papers.arxiv_2409_03681
