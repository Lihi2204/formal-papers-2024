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

public import Papers.arxiv_2409_03681.KannanHKZ
public import Papers.arxiv_2409_03681.KannanHKZEnumPoly
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `n ^ O(n)`-Time, Polynomial-Space Complexity Certificate for Kannan's HKZ Reduction

This module compiles `hkzScheme` and `hkzReduce` (`KannanHKZ.lean`) into a native multi-tape
Turing-machine certificate `hkzReduceCertificate` via `StackRecursion.Scheme.certificate`, proving
that for every linearly independent `n × m` integer basis `B`, `hkzReduce n m B` runs in:

* **Time**: `O((16 * (n + 1)) ^ (2 * n + 2) * poly(I))` (`= n ^ O(n) * poly(I)`)
* **Space**: `O(poly(I))` (polynomial space, storing at most `n` depth-independent stack frames).

## Main definitions

* `Papers.arxiv_2409_03681.HKZNode.enc`, `Papers.arxiv_2409_03681.HKZAcc.enc`: canonical
  encodings for Kannan HKZ recursion nodes and stack frames.
* `Papers.arxiv_2409_03681.encHKZIn`: canonical input encoding `(n, m, B)` for `hkzReduce`.
* `Papers.arxiv_2409_03681.hkzLeafCertificate`, `Papers.arxiv_2409_03681.hkzReduceCertificate`:
  native certificates for the HKZ leaf and clocked HKZ reduction.

## Main results

* `Papers.arxiv_2409_03681.hkzScheme_polyTime`: all non-leaf components of `hkzScheme` run in
  polynomial time.
* `Papers.arxiv_2409_03681.hkzReduceCertificate_bounds`: `n ^ O(n) * poly(I)` time and `poly(I)`
  space on every linearly independent integer basis.
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.Algorithms.LatticeReduction Cslib.Algorithms.StackRecursion Cslib.GenericRAM
  InnerProductSpace Turing.MultiTapeTM ComputableInPolyTime

namespace HKZNode

/-- Canonical binary/unary encoding of `HKZNode`. -/
enc_structure enc : HKZNode where
  isEnumLeaf : encBool, numRows : encUnary, numCols : encUnary,
  basis : (encList (encList encIntBin)), start : encUnary

end HKZNode

private lemma length_hkzNode_enc (x : HKZNode) :
    (HKZNode.enc x).length =
      2 * x.numRows + 1 +
        (2 * x.numCols + 1 + (2 * (encList (encList encIntBin) x.basis).length + 1 + x.start)) +
        3 := by
  have hb : (encBool x.isEnumLeaf).length = 1 := by cases x.isEnumLeaf <;> rfl
  simp only [HKZNode.enc, Function.Embedding.trans_apply, length_encPair, encUnary_apply,
    List.length_replicate]
  change 2 * (encBool x.isEnumLeaf).length + 1 +
      (2 * x.numRows + 1 +
        (2 * x.numCols + 1 + (2 * (encList (encList encIntBin) x.basis).length + 1 + x.start))) = _
  rw [hb]; omega

namespace HKZAcc

/-- Canonical binary/unary encoding of `HKZAcc`. -/
enc_structure enc : HKZAcc where
  phase : encUnary, iter : encUnary, curBasis : (encList (encList encIntBin))

end HKZAcc

private lemma length_hkzAcc_enc (a : HKZAcc) :
    (HKZAcc.enc a).length =
      2 * a.phase + 1 + (2 * a.iter + 1 + (encList (encList encIntBin) a.curBasis).length) := by
  simp only [HKZAcc.enc, Function.Embedding.trans_apply, length_encPair, encUnary_apply,
    List.length_replicate]
  rfl

/-- Canonical input encoding `(n, m, B)` for `hkzReduce`. -/
abbrev encHKZIn : (ℕ × ℕ × List (List ℤ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList (encList encIntBin)))

section HKZSchemePolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- `swapRows` is computable in polynomial time. -/
theorem swapRows_poly :
    ComputableInPolyTime (fun p : List (List ℤ) × ℕ × ℕ ↦ swapRows p.1 p.2.1 p.2.2)
      (encPair encIntMat (encPair encUnary encUnary)) encIntMat := by
  let encP := encPair encIntMat (encPair encUnary encUnary)
  have hB : ComputableInPolyTime (fun p : List (List ℤ) × ℕ × ℕ ↦ p.1) encP encIntMat := fst _ _
  have hi : ComputableInPolyTime (fun p : List (List ℤ) × ℕ × ℕ ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hj : ComputableInPolyTime (fun p : List (List ℤ) × ℕ × ℕ ↦ p.2.2) encP encUnary :=
    (snd _ _).comp (snd _ _)
  have hri := listGetDWithInput hB hi ([] : List ℤ)
  have hrj := listGetDWithInput hB hj ([] : List ℤ)
  exact listSetWithInput encIntRow (listSetWithInput encIntRow hB hi hrj) hj hri

private lemma factorial_eq_foldl (k : ℕ) :
    Nat.factorial k = (List.range k).foldl (fun acc i ↦ acc * (i + 1)) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
      Nat.factorial_succ, mul_comm]

/-- `hkzFuel` (`6 * (n + 1)! + 1`) is computable in polynomial time from unary `n` to binary `ℕ`. -/
theorem hkzFuel_poly : ComputableInPolyTime hkzFuel encUnary encNat := by
  have hstep : ComputableInPolyTime (fun q : (Bool × ℕ) × ℕ ↦ q.1.2 * (q.2 + 1))
      (encPair (encPair encBool encNat) encUnary) encNat :=
    binary_mul' ((snd encBool encNat).comp (fst _ _))
      (binary_add' (unary_to_binary.comp (snd _ _)) (const (1 : ℕ)))
  have hrange : ComputableInPolyTime (fun n : ℕ ↦ List.range (n + 1)) encUnary (encList encUnary) :=
    unary_range' (unary_add' id' (const 1))
  have hfac_fold := (foldlWith_spec
    (encIn := encUnary) (encP := encBool) (encA := encUnary) (encB := encNat)
    (par := fun _ : ℕ ↦ false) (list := fun n : ℕ ↦ List.range (n + 1))
    (init := fun _ : ℕ ↦ (1 : ℕ)) (step := fun _ acc i ↦ acc * (i + 1))
    (const false) hrange (const (1 : ℕ)) hstep
    (fun n consumed acc ↦ acc < 2 ^ (consumed.length * (n + 1) + 1))
    (fun _ ↦ by simp)
    (fun n consumed acc i hpre hinv ↦ by
      have hi_mem : i ∈ List.range (n + 1) := by obtain ⟨rest, hcat⟩ := hpre; rw [← hcat]; simp
      have hi_le : i + 1 ≤ n + 1 := by have := List.mem_range.mp hi_mem; omega
      have hi_pow : i + 1 ≤ 2 ^ (n + 1) := hi_le.trans (le_of_lt Nat.lt_two_pow_self)
      simp only [List.length_append, List.length_singleton]
      have hmul : acc * (i + 1) < 2 ^ (consumed.length * (n + 1) + 1) * 2 ^ (n + 1) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hinv (by omega))
          (Nat.mul_le_mul_left _ hi_pow)
      rw [← pow_add] at hmul
      have hexp : consumed.length * (n + 1) + 1 + (n + 1) =
          (consumed.length + 1) * (n + 1) + 1 := by ring
      rwa [hexp] at hmul)
    (size := fun n : ℕ ↦ 2 * ((encUnary n).length + 1) ^ 2)
    (PolyBounded.of_forall_le 2 2 fun _ ↦ le_rfl)
    (fun n consumed acc hpre hinv ↦ by
      have hlen_c : consumed.length ≤ n + 1 := by
        obtain ⟨rest, hcat⟩ := hpre
        have := congrArg List.length hcat
        simp only [List.length_append, List.length_range] at this; omega
      have hlt : acc < 2 ^ ((n + 1) * (n + 1) + 1) :=
        hinv.trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add_right (Nat.mul_le_mul_right (n + 1) hlen_c) 1))
      have hsz : (encNat acc).length ≤ (n + 1) * (n + 1) + 1 := by
        have h1 : (encNat acc).length = acc.size := by simp [encNat_apply, Nat.size_eq_bits_len]
        rw [h1]; exact Nat.size_le.mpr hlt
      have hu : (encUnary n).length = n := by simp [encUnary_apply]
      rw [hu]; nlinarith)).1
  have hfac : ComputableInPolyTime (fun n : ℕ ↦ Nat.factorial (n + 1)) encUnary encNat :=
    hfac_fold.of_enc_eq fun n ↦ congrArg encNat (factorial_eq_foldl (n + 1))
  exact binary_add' (binary_mul' (const (6 : ℕ)) hfac) (const (1 : ℕ))

/-- `hkzRoot` is computable in polynomial time. -/
theorem hkzRoot_poly : ComputableInPolyTime hkzRoot encHKZIn HKZNode.enc := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.1) encHKZIn encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.1) encHKZIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.2) encHKZIn encIntMat :=
    (snd _ _).comp (snd _ _)
  exact HKZNode.enc_mk_polyTime (const false) hn hm (normIntMat_poly.comp (hn.prod (hm.prod hB)))
    (const 0)

/-- All non-leaf operations of `hkzScheme` run in polynomial time. -/
theorem hkzScheme_polyTime : hkzScheme.PolyTime HKZNode.enc HKZAcc.enc encIntMat := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `isLeaf`
    have hid := ComputableInPolyTime.id' (encIn := HKZNode.enc)
    exact bool_or' (HKZNode.enc_isEnumLeaf_polyTime hid)
      (unary_le' (HKZNode.enc_numRows_polyTime hid) (HKZNode.enc_start_polyTime hid))
  · -- `start`
    have hid := ComputableInPolyTime.id' (encIn := HKZNode.enc)
    have hn := HKZNode.enc_numRows_polyTime hid
    have hm := HKZNode.enc_numCols_polyTime hid
    have hB := HKZNode.enc_basis_polyTime hid
    have hst := HKZNode.enc_start_polyTime hid
    exact HKZAcc.enc_mk_polyTime (const 0) (const 0)
      (lllListFrom_poly.comp (hn.prod (hm.prod (hB.prod hst))))
  · -- `next`
    let encXA := encPair HKZNode.enc HKZAcc.enc
    have hx := fst HKZNode.enc HKZAcc.enc
    have ha := snd HKZNode.enc HKZAcc.enc
    have hn := HKZNode.enc_numRows_polyTime hx
    have hm := HKZNode.enc_numCols_polyTime hx
    have hst := HKZNode.enc_start_polyTime hx
    have hph := HKZAcc.enc_phase_polyTime ha
    have hcur := HKZAcc.enc_curBasis_polyTime ha
    have hc0 := (optionSome HKZNode.enc).comp
      (HKZNode.enc_mk_polyTime (const false) hn hm hcur (unary_add' hst (const 1)))
    have hc1 := (optionSome HKZNode.enc).comp
      (HKZNode.enc_mk_polyTime (const true) hn hm hcur hst)
    exact (unary_beq hph (const 0)).ite' hc0
      ((unary_beq hph (const 1)).ite' hc1
        ((unary_beq hph (const 2)).ite' hc0 (const none)))
  · -- `absorb`
    let encXAY := encPair (encPair HKZNode.enc HKZAcc.enc) encIntMat
    have hx := (fst HKZNode.enc HKZAcc.enc).comp (fst _ encIntMat)
    have ha := (snd HKZNode.enc HKZAcc.enc).comp (fst _ encIntMat)
    have hy := snd (encPair HKZNode.enc HKZAcc.enc) encIntMat
    have hn := HKZNode.enc_numRows_polyTime hx
    have hm := HKZNode.enc_numCols_polyTime hx
    have hst := HKZNode.enc_start_polyTime hx
    have hph := HKZAcc.enc_phase_polyTime ha
    have hit := HKZAcc.enc_iter_polyTime ha
    have hG := gsList_poly.comp (hn.prod (hm.prod hy))
    have hlam := gsNormSqList_poly.comp (hn.prod (hm.prod hG))
    have hst1 := unary_add' hst (const 1)
    have hit1 := unary_add' hit (const 1)
    have hc1 := unary_lt' hst1 hn
    have hc2 := unary_lt' hit1 (unary_sub' hn hst)
    have hc3 := rat_lt'
      (rat_mul' (const (4 : ℚ)) (listGetDWithInput hlam hst1 (0 : ℚ)))
      (listGetDWithInput hlam hst (0 : ℚ))
    have hsw := HKZAcc.enc_mk_polyTime (const 0) hit1 (swapRows_poly.comp (hy.prod (hst.prod hst1)))
    have hto1 := HKZAcc.enc_mk_polyTime (const 1) hit hy
    have hto2 := HKZAcc.enc_mk_polyTime (const 2) hit hy
    have hto3 := HKZAcc.enc_mk_polyTime (const 3) hit hy
    exact (unary_beq hph (const 0)).ite'
      ((bool_and' (bool_and' hc1 hc2) hc3).ite' hsw hto1)
      ((unary_beq hph (const 1)).ite' hto2 hto3)
  · -- `finish`
    exact HKZAcc.enc_curBasis_polyTime (snd HKZNode.enc HKZAcc.enc)

end HKZSchemePolyTime

section HKZCertificates

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

private def nodeToSphereIn (x : HKZNode) : ℕ × ℕ × ℕ × List (List ℤ) :=
  (x.numRows, x.numCols, x.start, x.basis)

private theorem nodeToSphereIn_poly :
    ComputableInPolyTime nodeToSphereIn HKZNode.enc encSphereEnumIn := by
  unfold nodeToSphereIn
  have hid := ComputableInPolyTime.id' (encIn := HKZNode.enc)
  exact (HKZNode.enc_numRows_polyTime hid).prod
    ((HKZNode.enc_numCols_polyTime hid).prod
      ((HKZNode.enc_start_polyTime hid).prod (HKZNode.enc_basis_polyTime hid)))

/-- Native certificate for the combined leaf `sphereEnumInsertReduce` on `HKZNode`. -/
noncomputable def sphereEnumInsertReduceCertificate :
    NativeCertificate
      (fun x : HKZNode ↦ sphereEnumInsertReduce x.numRows x.numCols x.start x.basis)
      HKZNode.enc (encList (encList encIntBin)) :=
  let cAlpha : NativeCertificate
      (fun x : HKZNode ↦ sphereEnumShortest x.numRows x.numCols x.start x.basis)
      HKZNode.enc (encList encIntBin) :=
    sphereEnumShortestCertificate.comp (NativeCertificate.ofPolyTime nodeToSphereIn_poly)
  have hpost : ComputableInPolyTime
      (fun q : HKZNode × List ℤ ↦
        let B1 := insertPrimitiveVec q.1.numRows q.1.numCols q.1.start q.1.basis q.2
        let r0 := babaiResidualList q.1.start q.1.numCols (B1.take q.1.start) (B1.getD q.1.start [])
        let B2 := B1.set q.1.start r0
        lllListFrom q.1.numRows q.1.numCols B2 (q.1.start + 1))
      (encPair HKZNode.enc (encList encIntBin)) (encList (encList encIntBin)) := by
    have hx := fst HKZNode.enc (encList encIntBin)
    have hα := snd HKZNode.enc (encList encIntBin)
    have hn := HKZNode.enc_numRows_polyTime hx
    have hm := HKZNode.enc_numCols_polyTime hx
    have hst := HKZNode.enc_start_polyTime hx
    have hB := HKZNode.enc_basis_polyTime hx
    have hB1 := insertPrimitiveVec_poly.comp (hn.prod (hm.prod (hst.prod (hB.prod hα))))
    have hr0 := babaiResidualList_poly.comp
      (hst.prod (hm.prod ((listTakeWithInput hB1 hst).prod
        (listGetDWithInput hB1 hst ([] : List ℤ)))))
    have hB2 := listSetWithInput (encList encIntBin) hB1 hst hr0
    exact lllListFrom_poly.comp (hn.prod (hm.prod (hB2.prod (unary_add' hst (const 1)))))
  ((NativeCertificate.ofPolyTime hpost).comp
    ((NativeCertificate.ofPolyTime (id' (encIn := HKZNode.enc))).prod cAlpha)).congr fun _ ↦ rfl

/-- Native certificate for `hkzScheme.leaf`. -/
noncomputable def hkzLeafCertificate :
    NativeCertificate hkzScheme.leaf HKZNode.enc (encList (encList encIntBin)) :=
  have htest : ComputableInPolyTime (fun x : HKZNode ↦ x.isEnumLeaf) HKZNode.enc encBool :=
    HKZNode.enc_isEnumLeaf_polyTime (id' (encIn := HKZNode.enc))
  have hno : ComputableInPolyTime (fun x : HKZNode ↦ normIntMat x.numRows x.numCols x.basis)
      HKZNode.enc (encList (encList encIntBin)) := by
    have hid := id' (encIn := HKZNode.enc)
    exact normIntMat_poly.comp ((HKZNode.enc_numRows_polyTime hid).prod
      ((HKZNode.enc_numCols_polyTime hid).prod (HKZNode.enc_basis_polyTime hid)))
  (NativeCertificate.branch (NativeCertificate.ofPolyTime htest)
    sphereEnumInsertReduceCertificate (NativeCertificate.ofPolyTime hno)).congr fun _ ↦ rfl

private theorem hkzLeafCertificate_factorTimePolySpace :
    hkzLeafCertificate.FactorTimePolySpace
      (fun x : HKZNode ↦
        if x.isEnumLeaf then sphereEnumCountOf (nodeToSphereIn x) + 1 else 1) := by
  have hcAlpha : (sphereEnumShortestCertificate.comp
      (NativeCertificate.ofPolyTime nodeToSphereIn_poly)).FactorTimePolySpace
      (fun x : HKZNode ↦ sphereEnumCountOf (nodeToSphereIn x) + 1) :=
    sphereEnumShortestCertificate_factorTimePolySpace.comp_polyPre nodeToSphereIn_poly
      (fun _ ↦ by omega)
  have hprod : ((NativeCertificate.ofPolyTime (id' (encIn := HKZNode.enc))).prod
      (sphereEnumShortestCertificate.comp
        (NativeCertificate.ofPolyTime nodeToSphereIn_poly))).FactorTimePolySpace
      (fun x : HKZNode ↦ sphereEnumCountOf (nodeToSphereIn x) + 1) :=
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime (id' (encIn := HKZNode.enc))).prod
      hcAlpha).mono_const 2 fun _ ↦ by omega
  have hyes : sphereEnumInsertReduceCertificate.FactorTimePolySpace
      (fun x : HKZNode ↦ sphereEnumCountOf (nodeToSphereIn x) + 1) := by
    unfold sphereEnumInsertReduceCertificate
    exact (hprod.comp_ofPolyTime (fun _ ↦ by omega) _).congr _
  have htest_ftp : (NativeCertificate.ofPolyTime
      (HKZNode.enc_isEnumLeaf_polyTime (id' (encIn := HKZNode.enc)))).FactorTimePolySpace
      (fun x : HKZNode ↦
        if x.isEnumLeaf then sphereEnumCountOf (nodeToSphereIn x) + 1 else 1) :=
    (NativeCertificate.FactorTimePolySpace.ofPolyTime _).mono fun x ↦ by split_ifs <;> omega
  have hno_ftp : (NativeCertificate.ofPolyTime (normIntMat_poly.comp
      ((HKZNode.enc_numRows_polyTime (id' (encIn := HKZNode.enc))).prod
        ((HKZNode.enc_numCols_polyTime (id' (encIn := HKZNode.enc))).prod
          (HKZNode.enc_basis_polyTime (id' (encIn := HKZNode.enc))))))).FactorTimePolySpace
      (fun x : HKZNode ↦
        if x.isEnumLeaf then sphereEnumCountOf (nodeToSphereIn x) + 1 else 1) :=
    (NativeCertificate.FactorTimePolySpace.ofPolyTime _).mono fun x ↦ by split_ifs <;> omega
  unfold hkzLeafCertificate
  exact (NativeCertificate.FactorTimePolySpace.branch htest_ftp hyes
    (fun x hx ↦ by simp [hx]) hno_ftp).congr _

/-- Native multi-tape Turing-machine certificate for `hkzReduce`. -/
noncomputable def hkzReduceCertificate :
    NativeCertificate (fun p : ℕ × ℕ × List (List ℤ) ↦ hkzReduce p.1 p.2.1 p.2.2)
      encHKZIn (encList (encList encIntBin)) :=
  let cRun := hkzScheme.certificate hkzScheme_polyTime hkzLeafCertificate
    (NativeCertificate.ofPolyTime (hkzFuel_poly.comp (fst encUnary _)))
    (NativeCertificate.ofPolyTime hkzRoot_poly)
  have hfallback : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) ↦ normIntMat p.1 p.2.1 p.2.2)
      encHKZIn (encList (encList encIntBin)) :=
    normIntMat_poly.comp ((fst encUnary _).prod
      (((fst encUnary _).comp (snd encUnary _)).prod ((snd encUnary _).comp (snd encUnary _))))
  ((NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).comp
    (cRun.prod (NativeCertificate.ofPolyTime hfallback))).congr fun ⟨_, _, _⟩ ↦ rfl

private lemma gramPrefixDet_le_prod_norm_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) :
    gramPrefixDet b n ≤ ∏ r : Fin n, ‖b r‖ ^ 2 := by
  have hsplit : ∀ k : ℕ, k ≤ n →
      gramPrefixDet b k = ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < k),
        ‖gramSchmidt ℝ b r‖ ^ 2 := by
    intro k hk
    induction k with
    | zero => simp [gramPrefixDet]
    | succ k ih =>
      have hklt : k < n := by omega
      rw [gramPrefixDet_succ b ⟨k, hklt⟩, ih (by omega)]
      have hset : Finset.univ.filter (fun r : Fin n ↦ r.val < k + 1) =
          insert ⟨k, hklt⟩ (Finset.univ.filter (fun r : Fin n ↦ r.val < k)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.prod_insert (by simp), mul_comm]
  rw [hsplit n le_rfl, show Finset.univ.filter (fun r : Fin n ↦ r.val < n) = Finset.univ by
    ext r; simp]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun r _ ↦ ?_
  conv_rhs => rw [norm_sq_eq_sum_gramSchmidtCoeff]
  have hnn : 0 ≤ ∑ j ∈ Finset.Iio r, gramSchmidtCoeff ℝ b r j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

private lemma length_encList_le_of_forall_hp {α : Type} (encA : α ↪ List Bool)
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

private lemma hasIntegralGram_realRowsOfList_hp (n m : ℕ) (B : List (List ℤ)) :
    HasIntegralGram (realRowsOfList n m B) := fun i j ↦
  ⟨intRowsOfList n m B i ⬝ᵥ intRowsOfList n m B j, by
    simp only [realRowsOfList_apply, inner_intToEuclidean_eq]⟩

/-- **Main complexity theorem for Kannan's HKZ reduction (`hkzReduceCertificate_bounds`)**:
for every linearly independent `n × m` integer lattice basis `B`, `hkzReduceCertificate` computes
`hkzReduce n m B` in time `O((16 * (n + 1)) ^ (2 * n + 2) * poly(I))` and space `O(poly(I))`. -/
theorem hkzReduceCertificate_bounds :
    ∃ C d : ℕ, ∀ (n m : ℕ) (B : List (List ℤ)),
      LinearIndependent ℝ (realRowsOfList n m B) →
      hkzReduceCertificate.time (n, m, B) ≤
        C * (16 * (n + 1)) ^ (2 * n + 2) * ((encHKZIn (n, m, B)).length + 1) ^ d ∧
      hkzReduceCertificate.space (n, m, B) ≤
        C * ((encHKZIn (n, m, B)).length + 1) ^ d := by
  -- Gather polynomial bounds for the scheme, leaf, fuel, root, fallback, and optionGetD.
  obtain ⟨K_sch, hK_sch⟩ :=
    Scheme.certificate_le hkzScheme_polyTime hkzLeafCertificate
  obtain ⟨CL, dL, hL_bd⟩ := hkzLeafCertificate_factorTimePolySpace
  have hfuel_poly_in : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) ↦ hkzFuel p.1) encHKZIn encNat :=
    hkzFuel_poly.comp (fst encUnary _)
  have hfb_poly : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) ↦ normIntMat p.1 p.2.1 p.2.2)
      encHKZIn (encList (encList encIntBin)) :=
    normIntMat_poly.comp ((fst encUnary _).prod
      (((fst encUnary _).comp (snd encUnary _)).prod ((snd encUnary _).comp (snd encUnary _))))
  obtain ⟨Cf, df, hCf⟩ : ∃ C d, ∀ p,
      (NativeCertificate.ofPolyTime hfuel_poly_in).time p ≤ C * ((encHKZIn p).length + 1) ^ d ∧
      (NativeCertificate.ofPolyTime hfuel_poly_in).space p ≤ C * ((encHKZIn p).length + 1) ^ d := by
    have h := NativeCertificate.ofPolyTime_isPolynomial hfuel_poly_in
    obtain ⟨c1, d1, h1⟩ := h.1.exists_le; obtain ⟨c2, d2, h2⟩ := h.2.exists_le
    refine ⟨c1 + c2, d1 + d2, fun p ↦ ⟨(h1 p).trans ?_, (h2 p).trans ?_⟩⟩
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨Cr, dr, hCr⟩ : ∃ C d, ∀ p,
      (NativeCertificate.ofPolyTime hkzRoot_poly).time p ≤ C * ((encHKZIn p).length + 1) ^ d ∧
      (NativeCertificate.ofPolyTime hkzRoot_poly).space p ≤ C * ((encHKZIn p).length + 1) ^ d := by
    have h := NativeCertificate.ofPolyTime_isPolynomial hkzRoot_poly
    obtain ⟨c1, d1, h1⟩ := h.1.exists_le; obtain ⟨c2, d2, h2⟩ := h.2.exists_le
    refine ⟨c1 + c2, d1 + d2, fun p ↦ ⟨(h1 p).trans ?_, (h2 p).trans ?_⟩⟩
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨Cb, db, hCb⟩ : ∃ C d, ∀ p,
      (NativeCertificate.ofPolyTime hfb_poly).time p ≤ C * ((encHKZIn p).length + 1) ^ d ∧
      (NativeCertificate.ofPolyTime hfb_poly).space p ≤ C * ((encHKZIn p).length + 1) ^ d := by
    have h := NativeCertificate.ofPolyTime_isPolynomial hfb_poly
    obtain ⟨c1, d1, h1⟩ := h.1.exists_le; obtain ⟨c2, d2, h2⟩ := h.2.exists_le
    refine ⟨c1 + c2, d1 + d2, fun p ↦ ⟨(h1 p).trans ?_, (h2 p).trans ?_⟩⟩
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨Cg, dg, hCg⟩ : ∃ C d, ∀ q,
      (NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).time q ≤
        C * ((encPair (encOption (encList (encList encIntBin)))
          (encList (encList encIntBin)) q).length + 1) ^ d ∧
      (NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).space q ≤
        C * ((encPair (encOption (encList (encList encIntBin)))
          (encList (encList encIntBin)) q).length + 1) ^ d := by
    have h := NativeCertificate.ofPolyTime_isPolynomial (optionGetD (encList (encList encIntBin)))
    obtain ⟨c1, d1, h1⟩ := h.1.exists_le; obtain ⟨c2, d2, h2⟩ := h.2.exists_le
    refine ⟨c1 + c2, d1 + d2, fun q ↦ ⟨(h1 q).trans ?_, (h2 q).trans ?_⟩⟩
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  -- Choose uniform global constants `C_all` and `d_all`.
  let d_all : ℕ := max (max df (max dr db)) (max (5 * K_sch) (max (4 * dL) (4 * dg + 4))) + 4
  let C_base : ℕ := (Cf + Cr + Cb + 10) + K_sch * 301 ^ K_sch + CL * 301 ^ dL +
    Cg * 2000 ^ dg + 100
  refine ⟨100 * C_base, d_all, fun n m B hli ↦ ?_⟩
  set p : ℕ × ℕ × List (List ℤ) := (n, m, B)
  set L : ℕ := (encHKZIn p).length
  have hn_le : n ≤ L := by
    have := length_le_encPair_left encUnary (encPair encUnary (encList (encList encIntBin))) p
    simpa [L, p, encHKZIn, encUnary_apply] using this
  have hm_le : m ≤ L := by
    have h1 := length_le_encPair_left encUnary (encList (encList encIntBin)) p.2
    have h2 := length_le_encPair_right encUnary (encPair encUnary (encList (encList encIntBin))) p
    have h3 : m = (encUnary m).length := by simp [encUnary_apply]
    dsimp only [L, p, encHKZIn] at *; omega
  -- Bound `Bcap` via Hadamard's inequality in terms of `L`.
  set Bcap : ℝ :=
    ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) +
      ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2
  have hentry_B : ∀ (s : Fin n) (k : Fin m), (intRowsOfList n m B s k).natAbs < 2 ^ L := by
    intro s k
    rw [intRowsOfList_apply]
    by_cases hs : s.val < B.length
    · rw [List.getD_eq_getElem B [] hs]
      by_cases hk : k.val < B[s.val].length
      · rw [List.getD_eq_getElem B[s.val] 0 hk]
        have h1 := length_le_encList_of_mem encIntBin (List.getElem_mem hk)
        have h2 := length_le_encList_of_mem (encList encIntBin) (List.getElem_mem hs)
        have h3 : (encList (encList encIntBin) B).length ≤ L := by
          have := length_le_encPair_right encUnary (encList (encList encIntBin)) p.2
          have :=
            length_le_encPair_right encUnary (encPair encUnary (encList (encList encIntBin))) p
          dsimp only [L, p, encHKZIn] at *; omega
        have hlt : B[s.val][k.val].natAbs < 2 ^ B[s.val][k.val].natAbs.size :=
          Nat.size_le.mp le_rfl
        have hlen := length_encIntBin B[s.val][k.val]
        exact hlt.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      · rw [List.getD_eq_default B[s.val] 0 (Nat.le_of_not_lt hk)]; positivity
    · rw [List.getD_eq_default B [] (Nat.le_of_not_lt hs)]; positivity
  have hrow_B : ∀ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 ≤ ((2 ^ (3 * L + 1) : ℕ) : ℝ) := by
    intro s
    rw [realRowsOfList_apply, norm_sq_intToEuclidean, dotProduct]
    have hsumZ : ∑ k : Fin m, intRowsOfList n m B s k * intRowsOfList n m B s k ≤
        ((2 ^ (3 * L + 1) : ℕ) : ℤ) := by
      have hterm : ∀ k : Fin m,
          intRowsOfList n m B s k * intRowsOfList n m B s k ≤ ((2 ^ (2 * L) : ℕ) : ℤ) := by
        intro k
        have hk := hentry_B s k
        have h1 : (intRowsOfList n m B s k).natAbs * (intRowsOfList n m B s k).natAbs ≤
            2 ^ L * 2 ^ L := Nat.mul_le_mul (le_of_lt hk) (le_of_lt hk)
        rw [← pow_add, ← two_mul] at h1
        have hsq : intRowsOfList n m B s k * intRowsOfList n m B s k =
            (((intRowsOfList n m B s k).natAbs * (intRowsOfList n m B s k).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.natAbs_mul_self']
        rw [hsq]; exact_mod_cast h1
      calc ∑ k : Fin m, intRowsOfList n m B s k * intRowsOfList n m B s k
          ≤ ∑ _k : Fin m, ((2 ^ (2 * L) : ℕ) : ℤ) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ((m * 2 ^ (2 * L) : ℕ) : ℤ) := by simp
        _ ≤ ((2 ^ (3 * L + 1) : ℕ) : ℤ) := by
          have hm2 : m ≤ 2 ^ (L + 1) := hm_le.trans (le_of_lt (Nat.lt_two_pow_self.trans
            (Nat.pow_lt_pow_right (by omega) (by omega))))
          have hnat : m * 2 ^ (2 * L) ≤ 2 ^ (3 * L + 1) := by
            calc m * 2 ^ (2 * L) ≤ 2 ^ (L + 1) * 2 ^ (2 * L) := Nat.mul_le_mul_right _ hm2
              _ = 2 ^ (3 * L + 1) := by rw [← pow_add]; congr 1; omega
          exact_mod_cast hnat
    exact_mod_cast hsumZ
  have hBcap_le : Bcap ≤ ((2 ^ (5 * (L + 1) ^ 2) : ℕ) : ℝ) := by
    have hD_le : gramPrefixDet (realRowsOfList n m B) n ≤
        ((2 ^ ((3 * L + 1) * n) : ℕ) : ℝ) := by
      have h1 := gramPrefixDet_le_prod_norm_sq (realRowsOfList n m B)
      have h2 : ∏ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 ≤
          ∏ _s : Fin n, ((2 ^ (3 * L + 1) : ℕ) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun s _ ↦ hrow_B s
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      have h3 : (((2 ^ (3 * L + 1) : ℕ) : ℝ)) ^ n = ((2 ^ ((3 * L + 1) * n) : ℕ) : ℝ) := by
        push_cast; rw [← pow_mul]
      exact h1.trans (h2.trans_eq h3)
    have hsum_le : ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 ≤
        ((n * 2 ^ (3 * L + 1) : ℕ) : ℝ) := by
      calc ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2
          ≤ ∑ _s : Fin n, ((2 ^ (3 * L + 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ hrow_B s
        _ = ((n * 2 ^ (3 * L + 1) : ℕ) : ℝ) := by simp
    have hnat_bd : (n + 1) * (2 ^ (n * n) * 2 ^ ((3 * L + 1) * n)) + n * 2 ^ (3 * L + 1) ≤
        2 ^ (5 * (L + 1) ^ 2) := by
      have h1 : n + 1 ≤ 2 ^ (L + 1) := (by omega : n + 1 ≤ L + 1).trans
        (le_of_lt Nat.lt_two_pow_self)
      have h2 : (n + 1) * (2 ^ (n * n) * 2 ^ ((3 * L + 1) * n)) ≤
          2 ^ ((L + 1) + L * L + (3 * L + 1) * L) := by
        have hnn : n * n ≤ L * L := Nat.mul_le_mul hn_le hn_le
        have h3n : (3 * L + 1) * n ≤ (3 * L + 1) * L := Nat.mul_le_mul_left _ hn_le
        have ha := Nat.mul_le_mul h1 (Nat.mul_le_mul
          (Nat.pow_le_pow_right Nat.zero_lt_two hnn)
          (Nat.pow_le_pow_right Nat.zero_lt_two h3n))
        calc (n + 1) * (2 ^ (n * n) * 2 ^ ((3 * L + 1) * n))
            ≤ 2 ^ (L + 1) * (2 ^ (L * L) * 2 ^ ((3 * L + 1) * L)) := ha
          _ = 2 ^ ((L + 1) + L * L + (3 * L + 1) * L) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
      have h3 : n * 2 ^ (3 * L + 1) ≤ 2 ^ ((L + 1) + (3 * L + 1)) := by
        have := Nat.mul_le_mul_right (2 ^ (3 * L + 1))
          (le_trans (by omega : n ≤ n + 1) h1)
        rwa [← pow_add] at this
      have he1 : (L + 1) + L * L + (3 * L + 1) * L + 1 ≤ 5 * (L + 1) ^ 2 := by nlinarith
      have he2 : (L + 1) + (3 * L + 1) + 1 ≤ 5 * (L + 1) ^ 2 := by nlinarith
      have hp1 : 2 ^ ((L + 1) + L * L + (3 * L + 1) * L) ≤ 2 ^ (5 * (L + 1) ^ 2 - 1) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hp2 : 2 ^ ((L + 1) + (3 * L + 1)) ≤ 2 ^ (5 * (L + 1) ^ 2 - 1) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have htwo : 2 ^ (5 * (L + 1) ^ 2 - 1) + 2 ^ (5 * (L + 1) ^ 2 - 1) =
          2 ^ (5 * (L + 1) ^ 2) := by
        have hge1 : 1 ≤ 5 * (L + 1) ^ 2 := by
          have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
        have : 5 * (L + 1) ^ 2 = (5 * (L + 1) ^ 2 - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        omega
      omega
    have hnat_R : ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * ((2 ^ ((3 * L + 1) * n) : ℕ) : ℝ)) +
        ((n * 2 ^ (3 * L + 1) : ℕ) : ℝ) ≤ ((2 ^ (5 * (L + 1) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bd
    have hmul : ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) ≤
        ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n * n) * ((2 ^ ((3 * L + 1) * n) : ℕ) : ℝ)) := by
      gcongr
    dsimp only [Bcap]; linarith
  -- Encoding length bound `F = 300 * (L + 1) ^ 4` for any matrix / node / frame in `hkzInvariant`.
  have hmat_len : ∀ M : List (List ℤ),
      M.length = n → (∀ r ∈ M, r.length = m) →
      (∀ r : Fin n, ‖realRowsOfList n m M r‖ ^ 2 ≤ Bcap) →
      (encList (encList encIntBin) M).length ≤ 30 * (L + 1) ^ 4 := by
    intro M hMlen hMrlen hMnorm
    have hent : ∀ r ∈ M, ∀ z ∈ r, (encIntBin z).length ≤ 5 * (L + 1) ^ 2 + 1 := by
      intro r hr z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have hi_n : i < n := by omega
      have hk_m : k < m := by have := hMrlen M[i] (List.getElem_mem hi); omega
      have hsq : ((M[i][k] : ℤ) : ℝ) ^ 2 ≤ ‖realRowsOfList n m M ⟨i, hi_n⟩‖ ^ 2 := by
        rw [realRowsOfList_apply, norm_sq_intToEuclidean, dotProduct]
        have h1 := Finset.single_le_sum
          (f := fun c : Fin m ↦ intRowsOfList n m M ⟨i, hi_n⟩ c * intRowsOfList n m M ⟨i, hi_n⟩ c)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ ⟨k, hk_m⟩)
        have hget : intRowsOfList n m M ⟨i, hi_n⟩ ⟨k, hk_m⟩ = M[i][k] := by
          rw [intRowsOfList_apply, List.getD_eq_getElem M [] hi, List.getD_eq_getElem M[i] 0 hk]
        rw [hget] at h1
        rw [sq]; exact_mod_cast h1
      have hle_B : ((M[i][k] : ℤ) : ℝ) ^ 2 ≤ ((2 ^ (5 * (L + 1) ^ 2) : ℕ) : ℝ) :=
        hsq.trans ((hMnorm ⟨i, hi_n⟩).trans hBcap_le)
      have hnat_sq : M[i][k].natAbs * M[i][k].natAbs ≤ 2 ^ (5 * (L + 1) ^ 2) := by
        have hZ : (((M[i][k].natAbs * M[i][k].natAbs : ℕ) : ℤ)) = M[i][k] * M[i][k] := by
          rw [Nat.cast_mul, Int.natAbs_mul_self']
        have hcast : ((M[i][k].natAbs * M[i][k].natAbs : ℕ) : ℝ) = ((M[i][k] : ℤ) : ℝ) ^ 2 := by
          rw [sq, ← Int.cast_mul, ← hZ, Int.cast_natCast]
        rw [← hcast] at hle_B; exact_mod_cast hle_B
      have hnat_lt : M[i][k].natAbs < 2 ^ (5 * (L + 1) ^ 2) := by
        by_contra hge; push Not at hge
        have hpow_ge2 : 2 ≤ 2 ^ (5 * (L + 1) ^ 2) :=
          Nat.le_self_pow (by have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega) 2
        nlinarith
      have hsz : M[i][k].natAbs.size ≤ 5 * (L + 1) ^ 2 := Nat.size_le.mpr hnat_lt
      rw [length_encIntBin]; omega
    have hrow_enc : ∀ r ∈ M, (encList encIntBin r).length ≤ 13 * (L + 1) ^ 3 := fun r hr ↦ by
      have h1 := length_encList_le_of_forall_hp encIntBin r (5 * (L + 1) ^ 2 + 1) (hent r hr)
      rw [hMrlen r hr] at h1
      have h2 : m * (2 * (5 * (L + 1) ^ 2 + 1) + 1) ≤ (L + 1) * (10 * (L + 1) ^ 2 + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) (L + 1)
      have h4 : (L + 1) * (10 * (L + 1) ^ 2 + 3) = 10 * (L + 1) ^ 3 + 3 * (L + 1) := by ring
      omega
    have h2 := length_encList_le_of_forall_hp (encList encIntBin) M (13 * (L + 1) ^ 3) hrow_enc
    rw [hMlen] at h2
    have h3 : n * (2 * (13 * (L + 1) ^ 3) + 1) ≤ (L + 1) * (26 * (L + 1) ^ 3 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h4 : (L + 1) * (26 * (L + 1) ^ 3 + 1) ≤ 30 * (L + 1) ^ 4 := by
      have : (L + 1) * (26 * (L + 1) ^ 3 + 1) = 26 * (L + 1) ^ 4 + (L + 1) := by ring
      have : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) (L + 1)
      omega
    exact h2.trans (h3.trans h4)
  set F : ℕ := 300 * (L + 1) ^ 4
  set Inv := hkzInvariant n m B Bcap
  -- Evaluate the root derivation from `hkzScheme_eval`.
  have hBcap_ge : ((n + 1 : ℕ) : ℝ) *
      ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) ≤ Bcap := by
    dsimp only [Bcap]
    have : 0 ≤ ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hroot_node : Inv.node (hkzRoot p) := by
    rw [hkzRoot_eq]
    obtain ⟨hnd1, hnd2⟩ := normIntMat_dims n m B
    refine ⟨rfl, rfl, Nat.zero_le n, hnd1, hnd2, ?_, ?_,
      fun r hr ↦ by dsimp only at hr; omega, fun r ↦ ?_, fun h ↦ by cases h⟩
    · simpa [p, realRowsOfList_normIntMat] using hli
    · simp [p, intRowsOfList_normIntMat]
    · simp only [p, realRowsOfList_normIntMat]
      have h1 : ‖realRowsOfList n m B r‖ ^ 2 ≤ ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 :=
        Finset.single_le_sum (f := fun s : Fin n ↦ ‖realRowsOfList n m B s‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
      have h2 : (1 : ℝ) ≤ gramPrefixDet (realRowsOfList n m B) n :=
        one_le_gramPrefixDet hli (hasIntegralGram_realRowsOfList_hp n m B) le_rfl
      have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) := by positivity
      dsimp only [Bcap]; linarith
  obtain ⟨y, N, H, heval, hN_le, hH_le, hylen, hyrlen, _, _, _, _, hyrow⟩ :=
    hkzScheme_eval hBcap_ge n (hkzRoot p) rfl rfl rfl (by rw [hkzRoot_eq]; simp) hroot_node
  -- Bound `HKZNode.enc`, `encPair HKZNode.enc HKZAcc.enc`, and `encList (encList encIntBin)`.
  have hnode_enc : ∀ x : HKZNode,
      x.numRows = n → x.numCols = m → x.start ≤ n →
      x.basis.length = n → (∀ r ∈ x.basis, r.length = m) →
      (∀ r : Fin n, ‖realRowsOfList n m x.basis r‖ ^ 2 ≤ Bcap) →
      (HKZNode.enc x).length ≤ 100 * (L + 1) ^ 4 := by
    intro x hnr hnc hst hblen hbrlen hbrow
    have hm_x := hmat_len x.basis hblen hbrlen hbrow
    have hlen_x := length_hkzNode_enc x
    have hL4 : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) (L + 1)
    rw [hlen_x, hnr, hnc]
    omega
  set TL : ℕ := CL * ((16 * (n + 1)) ^ n + 1) * (F + 1) ^ dL
  set SL : ℕ := CL * (F + 1) ^ dL
  have hnode_inv : ∀ x, Inv.node x → (HKZNode.enc x).length ≤ F ∧
      (hkzScheme.isLeaf x = true →
        hkzLeafCertificate.time x ≤ TL ∧ hkzLeafCertificate.space x ≤ SL) := by
    intro x hx
    obtain ⟨hnr, hnc, hst, hblen, hbrlen, _, _, _, hbrow, hleaf_info⟩ := hx
    have hx_len : (HKZNode.enc x).length ≤ F :=
      (hnode_enc x hnr hnc hst hblen hbrlen hbrow).trans (by dsimp only [F]; omega)
    refine ⟨hx_len, fun _ ↦ ?_⟩
    obtain ⟨htL, hsL⟩ := hL_bd x
    have hpowL : ((HKZNode.enc x).length + 1) ^ dL ≤ (F + 1) ^ dL :=
      Nat.pow_le_pow_left (by omega) dL
    have hfac_le : (if x.isEnumLeaf then sphereEnumCountOf (nodeToSphereIn x) + 1 else 1) ≤
        (16 * (n + 1)) ^ n + 1 := by
      by_cases hE : x.isEnumLeaf = true
      · simp only [hE, ↓reduceIte]
        obtain ⟨hstart, hhkz_next, _, hcond⟩ := hleaf_info hE
        have hbox := sphereBoxCount_hkz_step_le hstart x.basis hhkz_next hcond
        have hcnt_eq : sphereEnumCountOf (nodeToSphereIn x) =
            let B₀ := normIntMat n m x.basis
            let lamSq := gsNormSqList n m (gsList n m B₀)
            sphereBoxCount (sphereRadList n x.start lamSq (lamSq.getD x.start 0)) := by
          rw [sphereEnumCountOf_eq]; unfold nodeToSphereIn
          rw [hnr, hnc]
        rw [hcnt_eq]
        have h1 : (16 * n) ^ (n - x.start) ≤ (16 * (n + 1)) ^ n :=
          (Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.add_le_add_right (hbox.trans h1) 1
      · simp only [hE, Bool.false_eq_true, ↓reduceIte]; omega
    refine ⟨htL.trans ?_, hsL.trans (Nat.mul_le_mul_left CL hpowL)⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul_left CL hfac_le) hpowL
  have hframe_inv : ∀ x a, Inv.frame x a → (encPair HKZNode.enc HKZAcc.enc (x, a)).length ≤ F := by
    intro x a ⟨hnr, hnc, hst, hblen, hbrlen, hbrow, hph, hit, hclen, hcrlen, hcrow⟩
    have hx_len := hnode_enc x hnr hnc hst hblen hbrlen hbrow
    have hc_len := hmat_len a.curBasis hclen hcrlen hcrow
    have ha_len := length_hkzAcc_enc a
    have hL4 : L + 1 ≤ (L + 1) ^ 4 := Nat.le_self_pow (by decide) (L + 1)
    rw [length_encPair, ha_len]
    dsimp only [F]; omega
  have hval_inv : ∀ v, Inv.value v → (encList (encList encIntBin) v).length ≤ F := by
    intro v ⟨hvlen, hvrlen, hvrow⟩
    exact (hmat_len v hvlen hvrlen hvrow).trans (by dsimp only [F]; omega)
  -- Invoke `StackRecursion.Scheme.certificate_le`.
  have hcert := hK_sch
    (NativeCertificate.ofPolyTime hfuel_poly_in)
    (NativeCertificate.ofPolyTime hkzRoot_poly)
    Inv F TL SL hnode_inv hframe_inv hval_inv p y N H heval
  -- Relate `hkzReduceCertificate` time & space to `cRun` + `hfallback` + `optionGetD`.
  set cRun := hkzScheme.certificate hkzScheme_polyTime hkzLeafCertificate
    (NativeCertificate.ofPolyTime hfuel_poly_in)
    (NativeCertificate.ofPolyTime hkzRoot_poly)
  have hrun_eq : hkzScheme.run (fun q : ℕ × ℕ × List (List ℤ) ↦ hkzFuel q.1) hkzRoot p = some y :=
    Scheme.run_eq_some heval (by rw [hkzFuel_eq]; dsimp only [p]; omega)
  have hpair_len : (encPair (encOption (encList (encList encIntBin)))
      (encList (encList encIntBin))
      (hkzScheme.run (fun q : ℕ × ℕ × List (List ℤ) ↦ hkzFuel q.1) hkzRoot p,
        normIntMat n m B)).length ≤ 1000 * (L + 1) ^ 4 := by
    rw [hrun_eq, length_encPair, encOption_some, List.length_cons]
    have hy_enc := hval_inv y ⟨hylen, hyrlen, hyrow⟩
    have hB0_enc : (encList (encList encIntBin) (normIntMat n m B)).length ≤ 30 * (L + 1) ^ 4 :=
      hmat_len (normIntMat n m B) (normIntMat_dims n m B).1 (normIntMat_dims n m B).2
        (fun r ↦ by
          rw [realRowsOfList_normIntMat]
          have h1 : ‖realRowsOfList n m B r‖ ^ 2 ≤ ∑ s : Fin n, ‖realRowsOfList n m B s‖ ^ 2 :=
            Finset.single_le_sum (f := fun s : Fin n ↦ ‖realRowsOfList n m B s‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
          have h2 : (1 : ℝ) ≤ gramPrefixDet (realRowsOfList n m B) n :=
            one_le_gramPrefixDet hli (hasIntegralGram_realRowsOfList_hp n m B) le_rfl
          have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) *
              ((2 : ℝ) ^ (n * n) * gramPrefixDet (realRowsOfList n m B) n) := by positivity
          dsimp only [Bcap]; linarith)
    dsimp only [F] at hy_enc
    dsimp only
    have hL4 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  -- Bound `hkzFuel n` and `(encNat (hkzFuel n)).length`.
  have hfac_pow : Nat.factorial (n + 1) ≤ (n + 1) ^ (n + 1) := Nat.factorial_le_pow (n + 1)
  have hfuel_le : hkzFuel n ≤ 6 * (n + 1) ^ (n + 1) + 1 := by
    rw [hkzFuel_eq]; omega
  have hfuel_bits : (encNat (hkzFuel n)).length ≤ (L + 1) ^ 2 + 4 := by
    have hlt : hkzFuel n < 2 ^ ((L + 1) ^ 2 + 4) := by
      have h1 : n + 1 ≤ 2 ^ (L + 1) := (by omega : n + 1 ≤ L + 1).trans
        (le_of_lt Nat.lt_two_pow_self)
      have h2 : (n + 1) ^ (n + 1) ≤ 2 ^ ((L + 1) ^ 2) := by
        calc (n + 1) ^ (n + 1) ≤ (2 ^ (L + 1)) ^ (n + 1) := Nat.pow_le_pow_left h1 _
          _ = 2 ^ ((L + 1) * (n + 1)) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ ((L + 1) ^ 2) := Nat.pow_le_pow_right (by omega)
            (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))
      have h3 : 6 * (n + 1) ^ (n + 1) + 1 < 16 * 2 ^ ((L + 1) ^ 2) := by
        have : 1 ≤ 2 ^ ((L + 1) ^ 2) := Nat.one_le_two_pow
        omega
      have h4 : 16 * 2 ^ ((L + 1) ^ 2) = 2 ^ ((L + 1) ^ 2 + 4) := by
        rw [pow_add]; norm_num; ring
      omega
    have h1 : (encNat (hkzFuel n)).length = (hkzFuel n).size := by
      simp [encNat_apply, Nat.size_eq_bits_len]
    rw [h1]; exact Nat.size_le.mpr hlt
  -- Monotone degree-lifting helper: `((L + 1) ^ a) ≤ (L + 1) ^ d_all` for `a ≤ d_all`.
  have hpow_lift : ∀ a : ℕ, a ≤ d_all → (L + 1) ^ a ≤ (L + 1) ^ d_all :=
    fun a ha ↦ Nat.pow_le_pow_right (by omega) ha
  have hHF_pow : ((H + 1) * (F + 1)) ^ K_sch ≤ 301 ^ K_sch * (L + 1) ^ d_all := by
    have h1 : (H + 1) * (F + 1) ≤ 301 * (L + 1) ^ 5 := by
      have hH1 : H + 1 ≤ L + 1 := by omega
      have hL4 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      have hF1 : F + 1 ≤ 301 * (L + 1) ^ 4 := by dsimp only [F]; omega
      calc (H + 1) * (F + 1) ≤ (L + 1) * (301 * (L + 1) ^ 4) := Nat.mul_le_mul hH1 hF1
        _ = 301 * (L + 1) ^ 5 := by ring
    calc ((H + 1) * (F + 1)) ^ K_sch ≤ (301 * (L + 1) ^ 5) ^ K_sch :=
          Nat.pow_le_pow_left h1 K_sch
      _ = 301 ^ K_sch * (L + 1) ^ (5 * K_sch) := by rw [mul_pow, ← pow_mul]
      _ ≤ 301 ^ K_sch * (L + 1) ^ d_all := Nat.mul_le_mul_left _
          (hpow_lift (5 * K_sch) (by dsimp only [d_all]; omega))
  have hF_powL : (F + 1) ^ dL ≤ 301 ^ dL * (L + 1) ^ d_all := by
    have hL4 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hF1 : F + 1 ≤ 301 * (L + 1) ^ 4 := by dsimp only [F]; omega
    calc (F + 1) ^ dL ≤ (301 * (L + 1) ^ 4) ^ dL := Nat.pow_le_pow_left hF1 dL
      _ = 301 ^ dL * (L + 1) ^ (4 * dL) := by rw [mul_pow, ← pow_mul]
      _ ≤ 301 ^ dL * (L + 1) ^ d_all := Nat.mul_le_mul_left _
          (hpow_lift (4 * dL) (by dsimp only [d_all]; omega))
  have hpair_pow : (1000 * (L + 1) ^ 4 + 1) ^ dg ≤ 2000 ^ dg * (L + 1) ^ d_all := by
    have hL4 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h1 : 1000 * (L + 1) ^ 4 + 1 ≤ 2000 * (L + 1) ^ 4 := by omega
    calc (1000 * (L + 1) ^ 4 + 1) ^ dg ≤ (2000 * (L + 1) ^ 4) ^ dg := Nat.pow_le_pow_left h1 dg
      _ = 2000 ^ dg * (L + 1) ^ (4 * dg) := by rw [mul_pow, ← pow_mul]
      _ ≤ 2000 ^ dg * (L + 1) ^ d_all := Nat.mul_le_mul_left _
          (hpow_lift (4 * dg) (by dsimp only [d_all]; omega))
  have hbits_sq : ((encNat (hkzFuel n)).length + 1) ^ 2 ≤ 36 * (L + 1) ^ d_all := by
    have hL2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h1 : (encNat (hkzFuel n)).length + 1 ≤ 6 * (L + 1) ^ 2 := by omega
    have h2 : ((encNat (hkzFuel n)).length + 1) ^ 2 ≤ 36 * (L + 1) ^ 4 := by
      calc ((encNat (hkzFuel n)).length + 1) ^ 2 ≤ (6 * (L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 36 * (L + 1) ^ 4 := by ring
    exact h2.trans (Nat.mul_le_mul_left 36 (hpow_lift 4 (by dsimp only [d_all]; omega)))
  have hpre_T : (NativeCertificate.ofPolyTime hfuel_poly_in).time p +
      (NativeCertificate.ofPolyTime hkzRoot_poly).time p +
      (NativeCertificate.ofPolyTime hfb_poly).time p + 2 * L ≤
      (Cf + Cr + Cb + 2) * (L + 1) ^ d_all := by
    have h1 := (hCf p).1.trans
      (Nat.mul_le_mul_left Cf (hpow_lift df (by dsimp only [d_all]; omega)))
    have h2 := (hCr p).1.trans
      (Nat.mul_le_mul_left Cr (hpow_lift dr (by dsimp only [d_all]; omega)))
    have h3 := (hCb p).1.trans
      (Nat.mul_le_mul_left Cb (hpow_lift db (by dsimp only [d_all]; omega)))
    have h4 : 2 * L ≤ 2 * (L + 1) ^ d_all := by
      have : L + 1 ≤ (L + 1) ^ d_all := Nat.le_self_pow (by dsimp only [d_all]; omega) (L + 1)
      omega
    have hsum : (Cf + Cr + Cb + 2) * (L + 1) ^ d_all =
        Cf * (L + 1) ^ d_all + Cr * (L + 1) ^ d_all + Cb * (L + 1) ^ d_all +
          2 * (L + 1) ^ d_all := by ring
    omega
  have hpre_S : (NativeCertificate.ofPolyTime hfuel_poly_in).space p +
      (NativeCertificate.ofPolyTime hkzRoot_poly).space p +
      (NativeCertificate.ofPolyTime hfb_poly).space p + 2 * L ≤
      (Cf + Cr + Cb + 2) * (L + 1) ^ d_all := by
    have h1 := (hCf p).2.trans
      (Nat.mul_le_mul_left Cf (hpow_lift df (by dsimp only [d_all]; omega)))
    have h2 := (hCr p).2.trans
      (Nat.mul_le_mul_left Cr (hpow_lift dr (by dsimp only [d_all]; omega)))
    have h3 := (hCb p).2.trans
      (Nat.mul_le_mul_left Cb (hpow_lift db (by dsimp only [d_all]; omega)))
    have h4 : 2 * L ≤ 2 * (L + 1) ^ d_all := by
      have : L + 1 ≤ (L + 1) ^ d_all := Nat.le_self_pow (by dsimp only [d_all]; omega) (L + 1)
      omega
    have hsum : (Cf + Cr + Cb + 2) * (L + 1) ^ d_all =
        Cf * (L + 1) ^ d_all + Cr * (L + 1) ^ d_all + Cb * (L + 1) ^ d_all +
          2 * (L + 1) ^ d_all := by ring
    omega
  set qPair := (hkzScheme.run (fun q : ℕ × ℕ × List (List ℤ) ↦ hkzFuel q.1) hkzRoot p,
    normIntMat n m B)
  have hget_bd := hCg qPair
  have hget_T : (NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).time
        qPair ≤ Cg * 2000 ^ dg * (L + 1) ^ d_all := by
    refine hget_bd.1.trans ((Nat.mul_le_mul_left Cg
      ((Nat.pow_le_pow_left (by exact Nat.add_le_add_right hpair_len 1) dg).trans
        hpair_pow)).trans_eq (by ring))
  have hget_S : (NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).space
        qPair ≤ Cg * 2000 ^ dg * (L + 1) ^ d_all := by
    refine hget_bd.2.trans ((Nat.mul_le_mul_left Cg
      ((Nat.pow_le_pow_left (by exact Nat.add_le_add_right hpair_len 1) dg).trans
        hpair_pow)).trans_eq (by ring))
  -- Combine time and space bounds.
  have htime_eq : hkzReduceCertificate.time p =
      (cRun.time p + (NativeCertificate.ofPolyTime hfb_poly).time p) +
        (NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).time qPair := by
    unfold hkzReduceCertificate
    change (((NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).comp
      (cRun.prod (NativeCertificate.ofPolyTime hfb_poly))).time p) = _
    rw [NativeCertificate.comp_time, NativeCertificate.prod_time]
  have hspace_eq : hkzReduceCertificate.space p =
      (cRun.space p + (NativeCertificate.ofPolyTime hfb_poly).space p) +
        (NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).space qPair := by
    unfold hkzReduceCertificate
    change (((NativeCertificate.ofPolyTime (optionGetD (encList (encList encIntBin)))).comp
      (cRun.prod (NativeCertificate.ofPolyTime hfb_poly))).space p) = _
    rw [NativeCertificate.comp_space, NativeCertificate.prod_space]
  rw [htime_eq, hspace_eq]
  have hstep_T : K_sch * ((H + 1) * (F + 1)) ^ K_sch + TL + ((encNat (hkzFuel n)).length + 1) ^ 2 ≤
      C_base * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all := by
    have hK1 : K_sch * ((H + 1) * (F + 1)) ^ K_sch ≤
        K_sch * 301 ^ K_sch * (L + 1) ^ d_all :=
      (Nat.mul_le_mul_left K_sch hHF_pow).trans_eq (by ring)
    have hTL1 : TL ≤ CL * 301 ^ dL * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all := by
      dsimp only [TL]
      calc CL * ((16 * (n + 1)) ^ n + 1) * (F + 1) ^ dL
          ≤ CL * ((16 * (n + 1)) ^ n + 1) * (301 ^ dL * (L + 1) ^ d_all) :=
            Nat.mul_le_mul_left _ hF_powL
        _ = CL * 301 ^ dL * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all := by ring
    have hfac_ge1 : 1 ≤ (16 * (n + 1)) ^ n + 1 := by omega
    have h1 : K_sch * 301 ^ K_sch * (L + 1) ^ d_all ≤
        K_sch * 301 ^ K_sch * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all := by
      calc K_sch * 301 ^ K_sch * (L + 1) ^ d_all
          = K_sch * 301 ^ K_sch * 1 * (L + 1) ^ d_all := by ring
        _ ≤ K_sch * 301 ^ K_sch * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all :=
            Nat.mul_le_mul_right ((L + 1) ^ d_all)
              (Nat.mul_le_mul_left (K_sch * 301 ^ K_sch) hfac_ge1)
    have h2 : 36 * (L + 1) ^ d_all ≤ 36 * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all := by
      calc 36 * (L + 1) ^ d_all = 36 * 1 * (L + 1) ^ d_all := by ring
        _ ≤ 36 * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all :=
            Nat.mul_le_mul_right ((L + 1) ^ d_all) (Nat.mul_le_mul_left 36 hfac_ge1)
    have hC_sum : (K_sch * 301 ^ K_sch + CL * 301 ^ dL + 36) ≤ C_base := by
      dsimp only [C_base]; omega
    have h3 : (K_sch * 301 ^ K_sch + CL * 301 ^ dL + 36) *
          ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all ≤
        C_base * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_sum)
    have hexpand : (K_sch * 301 ^ K_sch + CL * 301 ^ dL + 36) *
          ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all =
        K_sch * 301 ^ K_sch * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all +
        CL * 301 ^ dL * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all +
        36 * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all := by ring
    omega
  have hprod_factor : (hkzFuel n + 1) * ((16 * (n + 1)) ^ n + 1) ≤
      16 * (16 * (n + 1)) ^ (2 * n + 2) := by
    have hpow_ge1 : 1 ≤ (n + 1) ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    have hf1 : hkzFuel n + 1 ≤ 8 * (n + 1) ^ (n + 1) := by omega
    have h16_ge1 : 1 ≤ (16 * (n + 1)) ^ n := Nat.one_le_pow _ _ (by omega)
    have hf2 : (16 * (n + 1)) ^ n + 1 ≤ 2 * (16 * (n + 1)) ^ n := by omega
    have hbase : (n + 1) ^ (n + 1) ≤ (16 * (n + 1)) ^ (n + 2) :=
      (Nat.pow_le_pow_left (by omega) (n + 1)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    calc (hkzFuel n + 1) * ((16 * (n + 1)) ^ n + 1)
        ≤ (8 * (n + 1) ^ (n + 1)) * (2 * (16 * (n + 1)) ^ n) := Nat.mul_le_mul hf1 hf2
      _ = 16 * ((n + 1) ^ (n + 1) * (16 * (n + 1)) ^ n) := by ring
      _ ≤ 16 * ((16 * (n + 1)) ^ (n + 2) * (16 * (n + 1)) ^ n) :=
          Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hbase)
      _ = 16 * (16 * (n + 1)) ^ (2 * n + 2) := by rw [← pow_add]; congr 2; omega
  constructor
  · have hrun_T := hcert.1
    have hp1 : p.1 = n := rfl
    rw [hp1] at hrun_T
    have hbig : (hkzFuel n + 1) * (K_sch * ((H + 1) * (F + 1)) ^ K_sch + TL +
          ((encNat (hkzFuel n)).length + 1) ^ 2) ≤
        16 * C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all := by
      calc (hkzFuel n + 1) * _
          ≤ (hkzFuel n + 1) * (C_base * ((16 * (n + 1)) ^ n + 1) * (L + 1) ^ d_all) :=
            Nat.mul_le_mul_left _ hstep_T
        _ = C_base * ((hkzFuel n + 1) * ((16 * (n + 1)) ^ n + 1)) * (L + 1) ^ d_all := by ring
        _ ≤ C_base * (16 * (16 * (n + 1)) ^ (2 * n + 2)) * (L + 1) ^ d_all :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_base hprod_factor)
        _ = 16 * C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all := by ring
    have hpow_ge1 : 1 ≤ (16 * (n + 1)) ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
    have hpre_big : (Cf + Cr + Cb + 2) * (L + 1) ^ d_all + Cg * 2000 ^ dg * (L + 1) ^ d_all ≤
        C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all := by
      have hC : Cf + Cr + Cb + 2 + Cg * 2000 ^ dg ≤ C_base := by dsimp only [C_base]; omega
      have h1 : (Cf + Cr + Cb + 2 + Cg * 2000 ^ dg) * (L + 1) ^ d_all ≤
          C_base * (L + 1) ^ d_all := Nat.mul_le_mul_right _ hC
      have h2 : C_base * (L + 1) ^ d_all ≤
          C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all := by
        calc C_base * (L + 1) ^ d_all = C_base * 1 * (L + 1) ^ d_all := by ring
          _ ≤ C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all :=
              Nat.mul_le_mul_right ((L + 1) ^ d_all) (Nat.mul_le_mul_left C_base hpow_ge1)
      have hsum : (Cf + Cr + Cb + 2) * (L + 1) ^ d_all + Cg * 2000 ^ dg * (L + 1) ^ d_all =
          (Cf + Cr + Cb + 2 + Cg * 2000 ^ dg) * (L + 1) ^ d_all := by ring
      rw [hsum]; exact h1.trans h2
    have h100 : 16 * C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all +
          C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all ≤
        100 * C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all := by
      set M := C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all
      have h16 : 16 * C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all = 16 * M := by
        dsimp only [M]; ring
      have h100M : 100 * C_base * (16 * (n + 1)) ^ (2 * n + 2) * (L + 1) ^ d_all = 100 * M := by
        dsimp only [M]; ring
      rw [h16, h100M]; omega
    omega
  · have hrun_S := hcert.2
    have hp1 : p.1 = n := rfl
    rw [hp1] at hrun_S
    have hK1 : K_sch * ((H + 1) * (F + 1)) ^ K_sch ≤ K_sch * 301 ^ K_sch * (L + 1) ^ d_all :=
      (Nat.mul_le_mul_left K_sch hHF_pow).trans_eq (by ring)
    have hSL1 : SL ≤ CL * 301 ^ dL * (L + 1) ^ d_all := by
      dsimp only [SL]; exact (Nat.mul_le_mul_left CL hF_powL).trans_eq (by ring)
    have hbits1 : (encNat (hkzFuel n)).length ≤ 5 * (L + 1) ^ d_all := by
      have hL2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h1 : (L + 1) ^ 2 + 4 ≤ 5 * (L + 1) ^ 2 := by omega
      exact (hfuel_bits.trans h1).trans
        (Nat.mul_le_mul_left 5 (hpow_lift 2 (by dsimp only [d_all]; omega)))
    have hC_sum : (Cf + Cr + Cb + 2) + K_sch * 301 ^ K_sch + CL * 301 ^ dL + 5 +
        Cg * 2000 ^ dg ≤ 100 * C_base := by dsimp only [C_base]; omega
    have hmul := Nat.mul_le_mul_right ((L + 1) ^ d_all) hC_sum
    have hexpand : ((Cf + Cr + Cb + 2) + K_sch * 301 ^ K_sch + CL * 301 ^ dL + 5 +
          Cg * 2000 ^ dg) * (L + 1) ^ d_all =
        (Cf + Cr + Cb + 2) * (L + 1) ^ d_all + K_sch * 301 ^ K_sch * (L + 1) ^ d_all +
        CL * 301 ^ dL * (L + 1) ^ d_all + 5 * (L + 1) ^ d_all +
        Cg * 2000 ^ dg * (L + 1) ^ d_all := by ring
    omega

end HKZCertificates

end Papers.arxiv_2409_03681
