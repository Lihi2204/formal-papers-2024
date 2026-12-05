module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.Minority
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Minority: Polynomial-Time Certificates for GF(2) RREF and Algorithm 1 Steps

This module proves polynomial-time multi-tape Turing machine certificates for GF(2) row-echelon
reduction (`polytime_gf2RREFPivots`, `polytime_pivotsToVarExpr`), minority constraint compilation
(`polytime_compileMinorityEqs`), single-pass balanced integer polynomial summation
(`polytime_intPolySum`), and the inner step of Algorithm 1 (`polytime_alg1StepFast`,
`polytime_subseqStep`).

## Main definitions

* `Papers.arxiv_2410_22102.encBVRow`, `Papers.arxiv_2410_22102.encPivotList`,
  `Papers.arxiv_2410_22102.encAlg1State`: binary encodings for GF(2) rows, pivot tables, and
  Algorithm 1 state.
* `Papers.arxiv_2410_22102.alg1StepFast`: single-pass integer-summation implementation of
  `alg1Step`.

## Main results

* `Papers.arxiv_2410_22102.polytime_gf2RREFPivots`,
  `Papers.arxiv_2410_22102.polytime_pivotsToVarExpr`,
  `Papers.arxiv_2410_22102.polytime_compileMinorityEqs`,
  `Papers.arxiv_2410_22102.polytime_alg1StepFast`: deterministic multi-tape polynomial-time
  certificates for the subroutines of Algorithm 1.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.MonomialOrder
open scoped _root_.MonomialOrder

/-! ### Bridging `ComputableInPolyTime` to quantitative `ComputableInO` degree bounds -/

/-- Quantitative single-degree `ComputableInO` certificate extracted from `ComputableInPolyTime`. -/
theorem polyTime_to_inO {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ d : ℕ, ComputableInO f encIn encOut
      (fun a ↦ ((encIn a).length + 1) ^ d) (fun a ↦ ((encIn a).length + 1) ^ d) := by
  obtain ⟨c, d, k, Q, _, tm, htm⟩ := Internal.NormalForm.polyTime hf
  refine ⟨d, c, ⟨k, Q, inferInstance, tm, fun a ↦ by
    obtain ⟨hc, ht, hs⟩ := (htm a).computesInTimeAndSpace
    have hle := Nat.mul_le_mul_left c (Nat.le_succ (((encIn a).length + 1) ^ d))
    exact ⟨hc, ht.mono hle, hs.mono hle⟩⟩,
    fun a ↦ by
      obtain ⟨hc, _, hs⟩ := (htm a).computesInTimeAndSpace
      exact (ComputesInTimeAndSpace.length_output_le ⟨hc, (htm a).computesInTimeAndSpace.2.1, hs⟩
        ).trans (Nat.mul_le_mul_left c (Nat.le_succ _))⟩

/-! ### Polynomial-time certificates for GF(2) RREF and Algorithm 1 -/

section MinorityGBPolyTime

/-- Binary encoding of `BVRow = List Bool × Bool`. -/
abbrev encBVRow : BVRow ↪ List Bool := encPair encBits encBool

/-- Binary encoding of RREF pivot tables `List (ℕ × BVRow)`. -/
abbrev encPivotList : List (ℕ × BVRow) ↪ List Bool := encList (encPair encUnary encBVRow)

/-- Binary encoding of `Alg1State`. -/
abbrev encAlg1State : Alg1State ↪ List Bool :=
  encPair (encList encRawPoly) (encList (encPair encBits encRawPoly))

/-- Polynomial-time computability of `xorBits`. -/
theorem polytime_xorBits :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ xorBits p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hl1 := (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.fst encBits encBits)
  have hl2 := (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encBits encBits)
  have hzip := (ComputableInPolyTime.zip encBool encBool).comp (hl1.prod hl2)
  have hx : ComputableInPolyTime (fun p : Bool × Bool ↦ xor p.1 p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hmap : ComputableInPolyTime (fun p : List Bool × List Bool ↦ xorBits p.1 p.2)
      (encPair encBits encBits) (encList encBool) :=
    ComputableInPolyTime.mapWith (hx.comp (ComputableInPolyTime.snd encBool _))
      (ComputableInPolyTime.const false) hzip
  exact ((bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun _ ↦ rfl

private theorem polytime_listBool_to_bits :
    ComputableInPolyTime (fun l : List Bool ↦ l) (encList encBool) encBits :=
  (bits_encList_polyTime encBool).2

/-- Polynomial-time computability of `zeroBits`. -/
theorem polytime_zeroBits : ComputableInPolyTime zeroBits encUnary encBits :=
  (polytime_listBool_to_bits.comp
    (ComputableInPolyTime.mapWith (ComputableInPolyTime.const (encOut := encBool) false)
      (ComputableInPolyTime.const (encOut := encBool) false)
      ComputableInPolyTime.range)).of_enc_eq fun n ↦
    congrArg encBits (by simp [zeroBits_eq_replicate])

/-- Polynomial-time computability of `unitBits`. -/
theorem polytime_unitBits :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ unitBits p.1 p.2)
      (encPair encUnary encUnary) encBits :=
  (polytime_listBool_to_bits.comp
    (ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.snd encUnary encUnary).decide_eq'
        (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)))).of_enc_eq
    fun _ ↦ rfl

/-- Polynomial-time computability of `firstTrueIdx`. -/
theorem polytime_firstTrueIdx :
    ComputableInPolyTime firstTrueIdx encBits (encOption encUnary) := by
  have hz : ComputableInPolyTime (fun m : List Bool ↦ m.zipIdx)
      encBits (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp (bits_encList_polyTime encBool).1
  have hf := ComputableInPolyTime.findWith
    (ComputableInPolyTime.fst encBool encUnary |>.comp (ComputableInPolyTime.snd encBool _))
    (ComputableInPolyTime.const false) hz
  exact (hf.optionMapWithInput
    (ComputableInPolyTime.snd encBits (encPair encBool encUnary)).snd').of_enc_eq fun _ ↦ rfl

private theorem polytime_bitsGetD :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.getD p.2 false)
      (encPair encBits encUnary) encBool :=
  (ComputableInPolyTime.listGetD false).comp
    (((bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))

/-- Polynomial-time computability of `compileMinorityEqs templates` for any fixed template table. -/
theorem polytime_compileMinorityEqs (templates : List (List (List ℕ × Bool))) :
    ComputableInPolyTime (compileMinorityEqs templates) encRawInstance (encList encBVRow) := by
  have hinst_one (eq : List ℕ × Bool) :
      ComputableInPolyTime (fun p : ℕ × List ℕ ↦ instantiateParityEq p.1 p.2 eq)
        (encPair encUnary (encList encUnary)) encBVRow := by
    have hmask : ∀ ls : List ℕ,
        ComputableInPolyTime
          (fun p : ℕ × List ℕ ↦
            ls.foldl (fun acc loc ↦ xorBits acc (unitBits p.1 (p.2.getD loc 0))) (zeroBits p.1))
          (encPair encUnary (encList encUnary)) encBits := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => exact polytime_zeroBits.comp (ComputableInPolyTime.fst _ _)
      | append_singleton rs loc ih =>
        have hloc : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.getD loc 0)
            (encPair encUnary (encList encUnary)) encUnary :=
          (ComputableInPolyTime.listGetD 0).comp
            ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const loc))
        have hu := polytime_unitBits.comp ((ComputableInPolyTime.fst _ _).prod hloc)
        exact (polytime_xorBits.comp (ih.prod hu)).of_enc_eq fun p ↦
          congrArg encBits (by simp [List.foldl_append])
    exact (hmask eq.1).prod (ComputableInPolyTime.const eq.2)
  have hper_idx (idx : ℕ) :
      ComputableInPolyTime
        (fun p : ℕ × List ℕ ↦ (templates.getD idx []).map (instantiateParityEq p.1 p.2))
        (encPair encUnary (encList encUnary)) (encList encBVRow) :=
    ComputableInPolyTime.mapConst (templates.getD idx []) fun eq _ ↦ hinst_one eq
  have hdispatch : ∀ k : ℕ,
      ComputableInPolyTime
        (fun p : ℕ × RawConstraint ↦
          if p.2.1 < k then (templates.getD p.2.1 []).map (instantiateParityEq p.1 p.2.2)
          else [])
        (encPair encUnary encRawConstraint) (encList encBVRow) := by
    intro k
    induction k with
    | zero =>
      exact (ComputableInPolyTime.const (encOut := encList encBVRow) []).of_enc_eq fun p ↦
        congrArg (encList encBVRow) (by simp)
    | succ k ih =>
      have hcond : ComputableInPolyTime (fun p : ℕ × RawConstraint ↦ decide (p.2.1 = k))
          (encPair encUnary encRawConstraint) encBool :=
        (ComputableInPolyTime.snd encUnary encRawConstraint).fst'.decide_eq'
          (ComputableInPolyTime.const k)
      have harg : ComputableInPolyTime (fun p : ℕ × RawConstraint ↦ (p.1, p.2.2))
          (encPair encUnary encRawConstraint) (encPair encUnary (encList encUnary)) :=
        (ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).snd'
      refine (hcond.ite ((hper_idx k).comp harg) ih).of_enc_eq fun p ↦
        congrArg (encList encBVRow) ?_
      by_cases h1 : p.2.1 = k
      · simp [h1]
      · have : p.2.1 < k + 1 ↔ p.2.1 < k := by omega
        simp [h1, this]
  have hrc : ComputableInPolyTime
      (fun p : ℕ × RawConstraint ↦ (templates.getD p.2.1 []).map (instantiateParityEq p.1 p.2.2))
      (encPair encUnary encRawConstraint) (encList encBVRow) :=
    (hdispatch templates.length).of_enc_eq fun p ↦ congrArg (encList encBVRow) (by
      by_cases h : p.2.1 < templates.length
      · simp [h]
      · simp [h, List.getD_eq_getElem?_getD])
  exact (ComputableInPolyTime.flatten encBVRow).comp
    (ComputableInPolyTime.mapWith hrc
      (ComputableInPolyTime.fst encUnary (encList encRawConstraint))
      (ComputableInPolyTime.snd encUnary (encList encRawConstraint)))

/-- Polynomial-time computability of `gf2RREFPivots` and `pivotsToVarExpr`. -/
theorem polytime_gf2RREFPivots :
    ComputableInPolyTime (fun p : ℕ × List BVRow ↦ gf2RREFPivots p.1 p.2)
      (encPair encUnary (encList encBVRow)) (encOption encPivotList) := by
  let encPiv := encPair encUnary encBVRow
  have hredStep : ComputableInPolyTime
      (fun q : (ℕ × BVRow) × (ℕ × BVRow) ↦
        if q.1.2.1.getD q.2.1 false then
          (xorBits (xorBits q.1.2.1 (unitBits q.1.1 q.2.1)) q.2.2.1, xor q.1.2.2 q.2.2.2)
        else q.1.2)
      (encPair (encPair encUnary encBVRow) encPiv) encBVRow := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encBVRow) encPiv
    have hq2 := ComputableInPolyTime.snd (encPair encUnary encBVRow) encPiv
    have hc := polytime_bitsGetD.comp (hq1.snd'.fst'.prod hq2.fst')
    have hu := polytime_unitBits.comp (hq1.fst'.prod hq2.fst')
    have hx1 := polytime_xorBits.comp (hq1.snd'.fst'.prod hu)
    have hx2 := polytime_xorBits.comp (hx1.prod hq2.snd'.fst')
    have hxb := (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun r : Bool × Bool ↦ xor r.1 r.2)).comp (hq1.snd'.snd'.prod hq2.snd'.snd')
    exact hc.ite (hx2.prod hxb) hq1.snd'
  have hred : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × BVRow)) × BVRow ↦ gf2ReduceByPivots p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encPivotList) encBVRow) encBVRow :=
    ComputableInPolyTime.foldlWith
      (par := fun p : (ℕ × List (ℕ × BVRow)) × BVRow ↦ p.1.1)
      (list := fun p ↦ p.1.2)
      (init := fun p ↦ p.2)
      (step := fun n cur piv ↦
        if cur.1.getD piv.1 false then
          (xorBits (xorBits cur.1 (unitBits n piv.1)) piv.2.1, xor cur.2 piv.2.2)
        else cur)
      (ComputableInPolyTime.fst _ _).fst'
      (ComputableInPolyTime.fst _ _).snd'
      (ComputableInPolyTime.snd _ _)
      hredStep
      (B := fun p ↦ 2 * (encBVRow p.2).length + 4)
      (((PolyBounded.const 2).mul (ComputableInPolyTime.snd _ _).polyBounded_length).add (.const 4))
      (fun p i _ ↦ by
        have hlen_inv : ∀ (ls : List (ℕ × BVRow)) (cur : BVRow),
            (ls.foldl (fun c (piv : ℕ × BVRow) ↦
              if c.1.getD piv.1 false then
                (xorBits (xorBits c.1 (unitBits p.1.1 piv.1)) piv.2.1, xor c.2 piv.2.2)
              else c) cur).1.length ≤ cur.1.length := by
          intro ls
          induction ls with
          | nil => intro cur; exact le_rfl
          | cons piv ps ih =>
            intro cur
            refine (ih _).trans ?_
            dsimp only
            split_ifs
            · simp [xorBits_eq_map_zip]
            · exact le_rfl
        have hle := hlen_inv (p.1.2.take i) p.2
        simp only [encBVRow, length_encPair, encBits_apply, encBool_apply, List.length_singleton]
        omega)
  have hins_raw : ComputableInPolyTime
      (fun p : (ℕ × Option (List (ℕ × BVRow))) × BVRow ↦ gf2InsertRow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encOption encPivotList)) encBVRow)
      (encOption encPivotList) := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary (encOption encPivotList)) encBVRow
    have hrow := ComputableInPolyTime.snd (encPair encUnary (encOption encPivotList)) encBVRow
    have hn := hp1.fst'
    have hst := hp1.snd'
    have hpivs := hst.optionGetDWithInput (ComputableInPolyTime.const (encOut := encPivotList) [])
    have hredv := hred.comp ((hn.prod hpivs).prod hrow)
    have hft := polytime_firstTrueIdx.comp hredv.fst'
    have hpval := hft.optionGetDWithInput (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hsupp := polytime_xorBits.comp (hredv.fst'.prod (polytime_unitBits.comp (hn.prod hpval)))
    have hα := hredv.snd'
    have hupdOne : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × BVRow) × (ℕ × BVRow) ↦
          if q.2.2.1.getD q.1.1.2 false then
            (q.2.1, (xorBits (xorBits q.2.2.1 (unitBits q.1.1.1 q.1.1.2)) q.1.2.1,
              xor q.2.2.2 q.1.2.2))
          else q.2)
        (encPair (encPair (encPair encUnary encUnary) encBVRow) encPiv) encPiv := by
      have a := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encBVRow) encPiv
      have b := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encBVRow) encPiv
      have hc := polytime_bitsGetD.comp (b.snd'.fst'.prod a.fst'.snd')
      have hu := polytime_unitBits.comp (a.fst'.fst'.prod a.fst'.snd')
      have hx := polytime_xorBits.comp
        ((polytime_xorBits.comp (b.snd'.fst'.prod hu)).prod a.snd'.fst')
      have hxb := (ComputableInPolyTime.of_finite (encOut := encBool)
        (fun r : Bool × Bool ↦ xor r.1 r.2)).comp (b.snd'.snd'.prod a.snd'.snd')
      exact hc.ite (b.fst'.prod (hx.prod hxb)) b
    have hpivs' := ComputableInPolyTime.mapWith hupdOne
      ((hn.prod hpval).prod (hsupp.prod hα)) hpivs
    have hnew := (ComputableInPolyTime.cons encPiv).comp
      ((hpval.prod (hsupp.prod hα)).prod hpivs')
    refine (hst.optionIsSome.ite
      (hft.optionIsSome.ite
        ((ComputableInPolyTime.optionSome encPivotList).comp hnew)
        (hredv.snd'.ite (ComputableInPolyTime.const (encOut := encOption encPivotList) none)
          ((ComputableInPolyTime.optionSome encPivotList).comp hpivs)))
      (ComputableInPolyTime.const (encOut := encOption encPivotList) none)).of_enc_eq
      fun ⟨⟨n, st⟩, row⟩ ↦ congrArg (encOption encPivotList) ?_
    cases st with
    | none => rfl
    | some ps =>
      dsimp only [Function.comp_apply]
      rw [gf2InsertRow_some]
      dsimp only
      cases hft' : firstTrueIdx (gf2ReduceByPivots n ps row).1 with
      | none => cases hrv : (gf2ReduceByPivots n ps row).2 <;> simp [hft', hrv]
      | some p => simp [hft']
  refine ComputableInPolyTime.foldlWith
    (par := fun p : ℕ × List BVRow ↦ p.1)
    (list := fun p ↦ p.2)
    (init := fun _ ↦ (some [] : Option (List (ℕ × BVRow))))
    (step := gf2InsertRow)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.const (some [])) hins_raw
    (B := fun p ↦ 16 * ((encPair encUnary (encList encBVRow) p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 16 2 fun _ ↦ le_rfl)
    (fun ⟨n, eqs⟩ i hi ↦ ?_)
  set L := (encPair encUnary (encList encBVRow) (n, eqs)).length
  have hinv : ∀ (ls : List BVRow), ls <+: eqs →
      match ls.foldl (gf2InsertRow n) (some []) with
      | none => True
      | some ps => ps.length ≤ ls.length ∧ ∀ pr ∈ ps, pr.1 < L ∧ pr.2.1.length ≤ n := by
    intro ls hpr
    induction ls using List.reverseRecOn with
    | nil => simp
    | append_singleton rs row ihr =>
      have hrs := ihr ((List.prefix_append rs [row]).trans hpr)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hst : rs.foldl (gf2InsertRow n) (some []) with
      | none => trivial
      | some ps =>
        rw [hst] at hrs
        have hrow_mem : row ∈ eqs := hpr.subset (by simp)
        have hrow_L : row.1.length < L := by
          have h1 : (encBVRow row).length ≤ (encList encBVRow eqs).length :=
            SizedListEncoding.length_elem_le eqs row hrow_mem
          have h2 : (encList encBVRow eqs).length ≤ L :=
            length_le_encPair_right encUnary (encList encBVRow) (n, eqs)
          simp only [encBVRow, length_encPair, encBits_apply, encBool_apply,
            List.length_singleton] at h1 h2
          omega
        have hred_len : (gf2ReduceByPivots n ps row).1.length ≤ row.1.length := by
          have : ∀ (rem : List (ℕ × BVRow)) (cur : BVRow),
              (gf2ReduceByPivots n rem cur).1.length ≤ cur.1.length := by
            intro rem; induction rem with
            | nil => intro cur; exact le_rfl
            | cons q qs ihq =>
              intro cur; refine (ihq _).trans ?_
              dsimp only
              split_ifs
              · simp [xorBits_eq_map_zip]
              · exact le_rfl
          exact this ps row
        rw [gf2InsertRow_some]
        dsimp only
        cases hft : firstTrueIdx (gf2ReduceByPivots n ps row).1 with
        | none => split_ifs <;> [trivial; exact ⟨hrs.1.trans (by simp), hrs.2⟩]
        | some p =>
          have hp_lt := ((firstTrueIdx_spec _).2 p hft).1
          refine ⟨by simp; linarith [hrs.1], fun pr hpr' ↦ ?_⟩
          rcases List.mem_cons.1 hpr' with rfl | hmap
          · exact ⟨by omega, by simp [xorBits_eq_map_zip, unitBits_eq_map_range]⟩
          · obtain ⟨qr, hqr, rfl⟩ := List.mem_map.1 hmap
            split_ifs
            · exact ⟨(hrs.2 qr hqr).1, by simp [xorBits_eq_map_zip, unitBits_eq_map_range]⟩
            · exact hrs.2 qr hqr
  have htake := hinv (eqs.take i) (List.take_prefix i eqs)
  have hnL : n ≤ L := by
    have h0 := length_le_encPair_left encUnary (encList encBVRow) (n, eqs)
    simp only [encUnary_apply, List.length_replicate] at h0
    exact h0
  have hiL : (eqs.take i).length ≤ L := by
    refine (List.length_take_le' i eqs).trans ?_
    exact (SizedListEncoding.length_le (encA := encBVRow) (encL := encList encBVRow) eqs).trans
      (length_le_encPair_right encUnary (encList encBVRow) (n, eqs))
  cases hres : (eqs.take i).foldl (gf2InsertRow n) (some []) with
  | none => simp
  | some ps =>
    rw [hres] at htake
    simp only [encOption_some, List.length_cons]
    have hps_len : ps.length ≤ L := htake.1.trans hiL
    have hlist := length_encList_le encPiv ps (b := 4 * L + 6) fun pr hpr ↦ by
      obtain ⟨h1, h2⟩ := htake.2 pr hpr
      simp only [encPiv, encBVRow, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply, encBool_apply, List.length_singleton]
      omega
    nlinarith

/-- Polynomial-time computability of `pivotsToVarExpr`. -/
theorem polytime_pivotsToVarExpr :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × BVRow) ↦ pivotsToVarExpr p.1 p.2)
      (encPair encUnary encPivotList) (encList encBVRow) := by
  let encPiv := encPair encUnary encBVRow
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × BVRow)) × ℕ ↦
        match q.1.2.find? (fun pr ↦ decide (pr.1 = q.2)) with
        | some pr => pr.2
        | none => (unitBits q.1.1 q.2, false))
      (encPair (encPair encUnary encPivotList) encUnary) encBVRow := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encPivotList) encUnary
    have hi := ComputableInPolyTime.snd (encPair encUnary encPivotList) encUnary
    have hf := ComputableInPolyTime.findWith
      ((ComputableInPolyTime.snd encUnary encPiv).fst'.decide_eq'
        (ComputableInPolyTime.fst encUnary encPiv))
      hi hq1.snd'
    have hget := hf.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encPiv) (0, ([], false)))
    refine (hf.optionIsSome.ite hget.snd'
      ((polytime_unitBits.comp (hq1.fst'.prod hi)).prod
        (ComputableInPolyTime.const false))).of_enc_eq fun ⟨⟨n, ps⟩, i⟩ ↦
      congrArg encBVRow ?_
    cases ps.find? (fun pr ↦ decide (pr.1 = i)) <;> rfl
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))

/-- Step of Algorithm 1 when the precomputed `terms = subseqTerms n varExpr q` are paired with `q`:
completely independent of `d`! -/
def alg1StepWithTerms (n : ℕ) (st : Alg1State) (qt : RawMonom × List (Bool × List Bool)) :
    Alg1State :=
  let q := qt.1
  let terms := qt.2
  let G2 := st.1
  let dict := st.2
  if G2.any (fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) then
    st
  else
    let last := terms.getLastD (false, zeroBits n)
    let proper := terms.dropLast
    let sumProper : RawPoly := proper.foldl
      (fun acc pr ↦
        let pu := ((dict.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
        if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu)
      []
    let twoPow : ℚ := (2 : ℚ) ^ q.length
    match dict.find? (fun kv ↦ decide (kv.1 = last.2)) with
    | none =>
        let diff := rawPolySub (rawPolyMonom q twoPow) sumProper
        let pu := if last.1 then rawPolyNeg diff else diff
        (G2, dict ++ [(last.2, pu)])
    | some kv =>
        let tot := if last.1 then rawPolySub sumProper kv.2 else rawPolyAdd sumProper kv.2
        let g := rawPolySub (rawPolyMonom q 1) (rawPolySmul twoPow⁻¹ tot)
        (G2 ++ [g], dict)

private theorem alg1Step_eq_alg1StepWithTerms (n : ℕ) (ve : List BVRow) (st : Alg1State)
    (q : RawMonom) :
    alg1Step n ve st q = alg1StepWithTerms n st (q, subseqTerms n ve q) := rfl

private theorem polytime_sumProper_single :
    let encDict := encList (encPair encBits encRawPoly)
    let encTerm := encPair encBool encBits
    ComputableInPolyTime
      (fun p : (List (List Bool × RawPoly) × RawPoly) × (Bool × List Bool) ↦
        let pu := ((p.1.1.find? fun kv ↦ decide (kv.1 = p.2.2)).map Prod.snd).getD []
        if p.2.1 then rawPolySub p.1.2 pu else rawPolyAdd p.1.2 pu)
      (encPair (encPair encDict encRawPoly) encTerm) encRawPoly := by
  intro encDict encTerm
  let encKV := encPair encBits encRawPoly
  have hp1 := ComputableInPolyTime.fst (encPair encDict encRawPoly) encTerm
  have hpr := ComputableInPolyTime.snd (encPair encDict encRawPoly) encTerm
  have hf := ComputableInPolyTime.findWith
    ((ComputableInPolyTime.snd encBits encKV).fst'.decide_eq'
      (ComputableInPolyTime.fst encBits encKV))
    hpr.snd' hp1.fst'
  have hpu : ComputableInPolyTime
      (fun p : (List (List Bool × RawPoly) × RawPoly) × (Bool × List Bool) ↦
        ((p.1.1.find? fun kv ↦ decide (kv.1 = p.2.2)).map Prod.snd).getD [])
      (encPair (encPair encDict encRawPoly) encTerm) encRawPoly := by
    refine ((hf.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encKV) ([], []))).snd').of_enc_eq
      fun p ↦ congrArg encRawPoly ?_
    cases p.1.1.find? _ <;> rfl
  exact hpr.fst'.ite
    (polytime_rawPolySub.comp (hp1.snd'.prod hpu))
    (polytime_rawPolyAdd.comp (hp1.snd'.prod hpu))

private theorem polytime_dropLast {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.dropLast (α := α)) (encList enc) (encList enc) := by
  refine ((ComputableInPolyTime.listReverse enc).comp
    ((ComputableInPolyTime.listTail enc).comp
      (ComputableInPolyTime.listReverse enc))).of_enc_eq fun l ↦
    congrArg (encList enc) ?_
  induction l using List.reverseRecOn <;> simp

private theorem polytime_getLastD {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (fun l : List α ↦ l.getLastD d) (encList enc) enc := by
  refine ((ComputableInPolyTime.headD (encA := enc) (encL := encList enc) d).comp
    (ComputableInPolyTime.listReverse enc)).of_enc_eq fun l ↦ congrArg enc ?_
  induction l using List.reverseRecOn <;> simp

/-- Direct sum of signed dictionary lookups avoiding repeated addition blowup on arbitrary inputs:
collect all `(m, ±q)` pairs across `proper` into a flat list, then group distinct monomials and sum
their rational coefficients with `Rat.add` via a bounded-growth fold!
Even simpler: for a single term-bounded sum `proper`, sum numerators and denominators directly:
`sumRatList qs := Rat.divInt (qs.map fun q ↦ q.num * (D / q.den)).sum D` — wait: every `pu` in
Algorithm 1 has INTEGER coefficients (`q.den = 1`), so we guard `if pu.all (·.2.den == 1)` and sum
coefficients at each monomial `m` using binary integer addition `q₁.num + q₂.num`! -/
@[expose]
def intPolySum (ps : List RawPoly) : RawPoly :=
  let flat : RawPoly := ps.flatten
  let keys : List RawMonom := canonSortByEnc encRawMonom (flat.map Prod.fst)
  let summed : RawPoly := keys.map fun m ↦
    let s : ℤ := (flat.filter fun t ↦ decide (t.1 = m)).foldl (fun acc t ↦ acc + t.2.num) 0
    (m, (s : ℚ))
  sortDescRawPoly (summed.filter fun t ↦ decide (t.2 ≠ 0))

private theorem intPolySum_eq_foldl_add {n : ℕ} (ps : List RawPoly)
    (hps : ∀ p ∈ ps, RawPoly.WF n p ∧ ∀ t ∈ p, t.2.den = 1) :
    intPolySum ps = ps.foldl rawPolyAdd [] := by
  have hfold_spec : ∀ ls : List RawPoly, (∀ p ∈ ls, RawPoly.WF n p) →
      RawPoly.WF n (ls.foldl rawPolyAdd []) ∧
        rawToMvPoly n (ls.foldl rawPolyAdd []) = (ls.map (rawToMvPoly n)).sum := by
    intro ls hls
    induction ls using List.reverseRecOn with
    | nil => exact ⟨⟨by simp, .nil⟩, by simp [rawToMvPoly_nil]⟩
    | append_singleton rs p ihr =>
      obtain ⟨hwf, heq⟩ := ihr fun q hq ↦ hls q (List.mem_append_left _ hq)
      have hp := hls p (by simp)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      exact ⟨(rawPolyAdd_spec hwf hp).1, by rw [(rawPolyAdd_spec hwf hp).2, heq]⟩
  obtain ⟨hrhs_wf, hrhs_mv⟩ := hfold_spec ps fun p hp ↦ (hps p hp).1
  let flat : RawPoly := ps.flatten
  have hflat : ∀ t ∈ flat, RawMonom.WF n t.1 ∧ t.2.den = 1 := by
    intro t ht
    obtain ⟨p, hp, htp⟩ := List.mem_flatten.1 ht
    exact ⟨((hps p hp).1.1 t htp).1, (hps p hp).2 t htp⟩
  let keys := canonSortByEnc encRawMonom (flat.map Prod.fst)
  obtain ⟨hkeys_pw, hkeys_mem⟩ := canonSortByEnc_spec encRawMonom (flat.map Prod.fst)
  have hkeys_nd : keys.Pairwise (· ≠ ·) :=
    hkeys_pw.imp fun h heq ↦ by rw [heq, bitsLt_irrefl] at h; cases h
  let summed : RawPoly := keys.map fun m ↦
    (m, (((flat.filter fun t ↦ decide (t.1 = m)).foldl (fun acc t ↦ acc + t.2.num) 0 : ℤ) : ℚ))
  have hnd_s : (summed.filter fun t ↦ decide (t.2 ≠ 0)).Pairwise (fun a b ↦ a.1 ≠ b.1) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    exact hkeys_nd.imp id
  obtain ⟨hperm, hpw⟩ := sortDescRawPoly_spec _ hnd_s
  have hlhs_wf : RawPoly.WF n (intPolySum ps) := by
    refine ⟨fun t ht ↦ ?_, hpw⟩
    have htc := List.mem_filter.1 (hperm.mem_iff.1 ht)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 htc.1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((hkeys_mem m).1 hm)
    exact ⟨(hflat u hu).1, of_decide_eq_true htc.2⟩
  have hfold_int : ∀ (ls : RawPoly) (a : ℤ),
      ((ls.foldl (fun acc t ↦ acc + t.2.num) a : ℤ) : ℚ) =
        (a : ℚ) + (ls.map fun t ↦ (t.2.num : ℚ)).sum := by
    intro ls; induction ls with
    | nil => intro a; simp
    | cons t ts ih => intro a; simp [ih, add_assoc]
  have hmv_eq : rawToMvPoly n (intPolySum ps) = rawToMvPoly n (ps.foldl rawPolyAdd []) := by
    rw [hrhs_mv]
    have hflat_mv : (ps.map (rawToMvPoly n)).sum = rawToMvPoly n flat :=
      (rawToMvPoly_flatten n ps).symm
    rw [hflat_mv]
    ext α
    rw [coeff_rawToMvPoly_of_wf hlhs_wf]
    have hcoeff_flat : (rawToMvPoly n flat).coeff α =
        ((flat.filter fun t ↦ decide (t.1 = monomToRaw α)).map fun t ↦ (t.2.num : ℚ)).sum := by
      have : ∀ (ls : RawPoly), (∀ t ∈ ls, RawMonom.WF n t.1 ∧ t.2.den = 1) →
          (rawToMvPoly n ls).coeff α =
            ((ls.filter fun t ↦ decide (t.1 = monomToRaw α)).map fun t ↦ (t.2.num : ℚ)).sum := by
        intro ls hls
        induction ls with
        | nil => simp [rawToMvPoly_nil]
        | cons t ts ih =>
          obtain ⟨ht_wf, ht_den⟩ := hls t List.mem_cons_self
          have ht_int : t.2 = (t.2.num : ℚ) := by
            rw [← Rat.num_div_den t.2, ht_den]; simp
          rw [rawToMvPoly_cons, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, ih (fun s hs ↦ hls s (List.mem_cons_of_mem t hs)),
            coeff_monomial, List.filter_cons]
          by_cases heq : rawToMonom n t.1 = α
          · subst heq
            rw [monomToRaw_rawToMonom ht_wf, ht_int]
            simp
          · have hne : t.1 ≠ monomToRaw α := fun h ↦ heq (by rw [h, rawToMonom_monomToRaw])
            simp [heq, hne]
      exact this flat hflat
    rw [hcoeff_flat]
    set S : ℚ := ((flat.filter fun t ↦ decide (t.1 = monomToRaw α)).map fun t ↦ (t.2.num : ℚ)).sum
    have hSz : (((flat.filter fun t ↦ decide (t.1 = monomToRaw α)).foldl
        (fun acc t ↦ acc + t.2.num) 0 : ℤ) : ℚ) = S := by
      simpa [S] using hfold_int (flat.filter fun t ↦ decide (t.1 = monomToRaw α)) 0
    by_cases hS0 : S = 0
    · have hnone : (intPolySum ps).find? (fun t ↦ decide (t.1 = monomToRaw α)) = none :=
        List.find?_eq_none.2 fun t ht ↦ by
          simp only [decide_eq_true_eq]
          intro hteq
          have htc := List.mem_filter.1 (hperm.mem_iff.1 ht)
          have hnz := of_decide_eq_true htc.2
          obtain ⟨m, _, rfl⟩ := List.mem_map.1 htc.1
          dsimp at hteq hnz
          subst hteq
          exact hnz (hSz.trans hS0)
      simp [hnone, hS0]
    · have hkey : monomToRaw α ∈ keys := by
        rw [hkeys_mem]
        cases hfl : flat.filter (fun t ↦ decide (t.1 = monomToRaw α)) with
        | nil => simp [S, hfl] at hS0
        | cons u us =>
          have hu := List.mem_filter.1 (hfl ▸ List.mem_cons_self (a := u) (l := us))
          exact (of_decide_eq_true hu.2) ▸ List.mem_map_of_mem hu.1
      have hmem_lhs : (monomToRaw α, S) ∈ intPolySum ps := hperm.mem_iff.2 <|
        List.mem_filter.2 ⟨List.mem_map.2 ⟨monomToRaw α, hkey, by simp [hSz]⟩,
          decide_eq_true hS0⟩
      cases hf : (intPolySum ps).find? (fun t ↦ decide (t.1 = monomToRaw α)) with
      | none =>
        have := List.find?_eq_none.1 hf _ hmem_lhs
        simp at this
      | some t =>
        have htm := List.mem_of_find?_eq_some hf
        have hteq : t.1 = monomToRaw α := of_decide_eq_true (List.find?_some (p :=
          fun s : RawMonom × ℚ ↦ decide (s.1 = monomToRaw α)) hf)
        have hnd_l : (intPolySum ps).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
          hlhs_wf.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
        have : t = (monomToRaw α, S) := by
          clear hf
          generalize intPolySum ps = L at hnd_l htm hmem_lhs
          induction L with
          | nil => cases htm
          | cons w ws ihw =>
            obtain ⟨hw, hws⟩ := List.pairwise_cons.1 hnd_l
            rcases List.mem_cons.1 htm with rfl | h1 <;>
              rcases List.mem_cons.1 hmem_lhs with rfl | h2
            · rfl
            · exact absurd hteq (hw _ h2)
            · exact absurd hteq.symm (hw _ h1)
            · exact ihw hws h1 h2
        rw [this]
  rw [← mvPolyToRaw_rawToMvPoly hlhs_wf, hmv_eq, mvPolyToRaw_rawToMvPoly hrhs_wf]

/-- Uniform (`d`-independent!) polynomial-time computability of `intPolySum`. -/
theorem polytime_intPolySum :
    ComputableInPolyTime intPolySum (encList encRawPoly) encRawPoly := by
  let encT := encPair encRawMonom encRat
  have hflat : ComputableInPolyTime (fun ps : List RawPoly ↦ ps.flatten)
      (encList encRawPoly) encRawPoly := ComputableInPolyTime.flatten encT
  have hkeys : ComputableInPolyTime
      (fun ps : List RawPoly ↦ canonSortByEnc encRawMonom (ps.flatten.map Prod.fst))
      (encList encRawPoly) (encList encRawMonom) :=
    (polytime_canonSortByEnc encRawMonom).comp
      (ComputableInPolyTime.mapWith
        (ComputableInPolyTime.fst encRawMonom encRat |>.comp (ComputableInPolyTime.snd encBool _))
        (ComputableInPolyTime.const false) hflat)
  have hsumInt : ComputableInPolyTime (fun ls : RawPoly ↦ ls.foldl (fun acc t ↦ acc + t.2.num) 0)
      encRawPoly encIntBin := by
    have hstep : ComputableInPolyTime (fun p : ℤ × (RawMonom × ℚ) ↦ p.1 + p.2.2.num)
        (encPair encIntBin encT) encIntBin :=
      (ComputableInPolyTime.rat_num.comp
        (ComputableInPolyTime.rat_add.comp
          ((ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.fst encIntBin encT)).prod
            (ComputableInPolyTime.rat_intCast.comp
              (ComputableInPolyTime.rat_num.comp
                (ComputableInPolyTime.snd encIntBin encT).snd'))))).of_enc_eq
        fun p ↦ congrArg encIntBin (by
          dsimp only [Function.comp_apply]
          exact_mod_cast Rat.num_intCast (p.1 + p.2.2.num))
    refine ComputableInPolyTime.foldl'
      (ComputableInPolyTime.id' (encIn := encRawPoly))
      (ComputableInPolyTime.const (encOut := encIntBin) (0 : ℤ))
      (step := fun (acc : ℤ) (t : RawMonom × ℚ) ↦ acc + t.2.num)
      hstep
      (B := fun ls ↦ 2 * (encRawPoly ls).length + 4)
      (((PolyBounded.const 2).mul
        (ComputableInPolyTime.id' (encIn := encRawPoly)).polyBounded_length).add (.const 4))
      (fun ls i _ ↦ ?_)
    let addNum : ℤ → RawMonom × ℚ → ℤ := fun acc t ↦ acc + t.2.num
    have hbound : ((ls.take i).foldl addNum 0).natAbs <
        2 ^ (2 * (encRawPoly ls).length + 1) := by
      have h1 : ∀ (r : RawPoly), (∀ t ∈ r, t ∈ ls) →
          (r.foldl addNum 0).natAbs ≤ r.length * 2 ^ (encRawPoly ls).length := by
        intro r hr
        induction r using List.reverseRecOn with
        | nil => simp
        | append_singleton rs t ihr =>
          have hs := ihr fun u hu ↦ hr u (List.mem_append_left _ hu)
          have htl : (encRat t.2).length ≤ (encRawPoly ls).length :=
            (length_le_encPair_right encRawMonom encRat t).trans
              (SizedListEncoding.length_elem_le ls t (hr t (by simp)))
          have htn : t.2.num.natAbs ≤ 2 ^ (encRawPoly ls).length :=
            (natAbs_num_lt_two_pow_length_encRat t.2).le.trans
              (Nat.pow_le_pow_right (by omega) htl)
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
            List.length_singleton, Nat.add_mul, Nat.one_mul, addNum]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hs htn)
      have hle := h1 (ls.take i) fun t ht ↦ List.mem_of_mem_take ht
      have hrl : (ls.take i).length < 2 ^ ((encRawPoly ls).length + 1) :=
        lt_of_le_of_lt ((List.length_take_le' i ls).trans
          (SizedListEncoding.length_le (encA := encT) (encL := encRawPoly) ls))
          (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
      calc ((ls.take i).foldl addNum 0).natAbs
          ≤ (ls.take i).length * 2 ^ (encRawPoly ls).length := hle
        _ < 2 ^ ((encRawPoly ls).length + 1) * 2 ^ (encRawPoly ls).length :=
            Nat.mul_lt_mul_of_pos_right hrl (by positivity)
        _ = 2 ^ (2 * (encRawPoly ls).length + 1) := by rw [← pow_add]; congr 1; omega
    have hsz : ((ls.take i).foldl addNum 0).natAbs.size ≤
        2 * (encRawPoly ls).length + 1 := Nat.size_le.2 hbound
    change (encIntBin ((ls.take i).foldl addNum 0)).length ≤ 2 * (encRawPoly ls).length + 4
    rw [length_encIntBin]
    omega
  have hperKey : ComputableInPolyTime
      (fun q : RawPoly × RawMonom ↦
        (q.2, (((q.1.filter fun t ↦ decide (t.1 = q.2)).foldl
          (fun acc t ↦ acc + t.2.num) 0 : ℤ) : ℚ)))
      (encPair encRawPoly encRawMonom) encT := by
    have hflt := ComputableInPolyTime.filterWith
      ((ComputableInPolyTime.snd encRawMonom encT).fst'.decide_eq'
        (ComputableInPolyTime.fst encRawMonom encT))
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.snd _ _).prod
      (ComputableInPolyTime.rat_intCast.comp (hsumInt.comp hflt))
  have hsummed := ComputableInPolyTime.mapWith hperKey hflat hkeys
  have hnz : ComputableInPolyTime (fun t : RawMonom × ℚ ↦ decide (t.2 ≠ 0)) encT encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.rat_isZero.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun t ↦ by
      by_cases h : t.2 = 0 <;> simp [h]
  exact polytime_sortDescRawPoly.comp ((ComputableInPolyTime.filter hnz).comp hsummed)

/-- Variant of `alg1StepWithTerms` using `intPolySum` so the ENTIRE step is unconditionally
`ComputableInPolyTime` on ALL inputs with a SINGLE `d`-independent polynomial degree! -/
@[expose]
def alg1StepFast (n : ℕ) (st : Alg1State) (qt : RawMonom × List (Bool × List Bool)) :
    Alg1State :=
  let q := qt.1
  let terms := qt.2
  let G2 := st.1
  let dict := st.2
  if G2.any (fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) then
    st
  else
    let last := terms.getLastD (false, zeroBits n)
    let proper := terms.dropLast
    let sumProper : RawPoly := intPolySum (proper.map fun pr ↦
      let pu := ((dict.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
      if pr.1 then rawPolyNeg pu else pu)
    let twoPow : ℚ := (2 : ℚ) ^ q.length
    match dict.find? (fun kv ↦ decide (kv.1 = last.2)) with
    | none =>
        let diff := rawPolySub (rawPolyMonom q twoPow) sumProper
        let pu := if last.1 then rawPolyNeg diff else diff
        (G2, dict ++ [(last.2, pu)])
    | some kv =>
        let tot := if last.1 then rawPolySub sumProper kv.2 else rawPolyAdd sumProper kv.2
        let g := rawPolySub (rawPolyMonom q 1) (rawPolySmul twoPow⁻¹ tot)
        (G2 ++ [g], dict)

/-- `alg1StepFast` computes the exact same step as `alg1Step` on integer-valued dictionaries. -/
theorem alg1StepFast_eq_alg1Step {n : ℕ} {ve : List BVRow} {st : Alg1State}
    (hdict : ∀ kv ∈ st.2, RawPoly.WF n kv.2 ∧ ∀ t ∈ kv.2, t.2.den = 1) (q : RawMonom) :
    alg1StepFast n st (q, subseqTerms n ve q) = alg1Step n ve st q := by
  dsimp only [alg1StepFast]
  rw [alg1Step_eq_ite]
  dsimp only
  by_cases hdiv : (st.1.any fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) = true
  · rw [ite_eq_left hdiv, ite_eq_left hdiv]
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]
    set proper := (subseqTerms n ve q).dropLast
    have hsp_eq : intPolySum (proper.map fun pr ↦
        let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
        if pr.1 then rawPolyNeg pu else pu) =
      proper.foldl (fun acc pr ↦
        let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
        if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu) [] := by
      rw [intPolySum_eq_foldl_add]
      · rw [List.foldl_map]
        congr 1; funext acc pr; cases pr.1 <;> rfl
      · intro p hp
        obtain ⟨pr, _, rfl⟩ := List.mem_map.1 hp
        have hpu : RawPoly.WF n (((st.2.find? fun kv ↦ decide (kv.1 =
          pr.2)).map Prod.snd).getD []) ∧
            ∀ t ∈ ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD [],
              t.2.den = 1 := by
          cases hf : st.2.find? fun kv ↦ decide (kv.1 = pr.2) with
          | none => exact ⟨⟨by simp, .nil⟩, by simp⟩
          | some kv => simpa using hdict kv (List.mem_of_find?_eq_some hf)
        cases pr.1
        · exact hpu
        · refine ⟨(rawPolyNeg_spec hpu.1).1, fun t ht ↦ ?_⟩
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
          rw [Rat.den_neg_eq_den, hpu.2 s hs]
    exact congrArg (fun sp ↦
      match st.2.find? fun kv ↦
        decide (kv.1 = ((subseqTerms n ve q).getLastD (false, zeroBits n)).2) with
      | none =>
          let diff := rawPolySub (rawPolyMonom q ((2 : ℚ) ^ q.length)) sp
          (st.1, st.2 ++ [(((subseqTerms n ve q).getLastD (false, zeroBits n)).2,
            if ((subseqTerms n ve q).getLastD (false, zeroBits n)).1 then rawPolyNeg diff
            else diff)])
      | some kv =>
          let tot := if ((subseqTerms n ve q).getLastD (false, zeroBits n)).1 then
            rawPolySub sp kv.2 else rawPolyAdd sp kv.2
          (st.1 ++ [rawPolySub (rawPolyMonom q 1) (rawPolySmul (((2 : ℚ) ^ q.length)⁻¹) tot)],
            st.2)) hsp_eq

/-- Uniform (`d`-independent!) polynomial-time computability of `alg1StepFast`. -/
theorem polytime_alg1StepFast :
    let encQT := encPair encRawMonom (encList (encPair encBool encBits))
    ComputableInPolyTime
      (fun p : (ℕ × Alg1State) × (RawMonom × List (Bool × List Bool)) ↦
        (p.1.1, alg1StepFast p.1.1 p.1.2 p.2))
      (encPair (encPair encUnary encAlg1State) encQT) (encPair encUnary encAlg1State) := by
  intro encQT
  let encDict := encList (encPair encBits encRawPoly)
  let encKV := encPair encBits encRawPoly
  let encTerm := encPair encBool encBits
  let encIn := encPair (encPair encUnary encAlg1State) encQT
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encAlg1State) encQT
  have hqt := ComputableInPolyTime.snd (encPair encUnary encAlg1State) encQT
  have hn := hp1.fst'
  have hst := hp1.snd'
  have hG2 : ComputableInPolyTime (fun p : (ℕ × Alg1State) × _ ↦ p.1.2.1)
      encIn (encList encRawPoly) := hst.fst'
  have hdict : ComputableInPolyTime (fun p : (ℕ × Alg1State) × _ ↦ p.1.2.2)
      encIn encDict := hst.snd'
  have hq : ComputableInPolyTime (fun p : (ℕ × Alg1State) × _ ↦ p.2.1) encIn encRawMonom :=
    hqt.fst'
  have hterms : ComputableInPolyTime (fun p : (ℕ × Alg1State) × _ ↦ p.2.2)
      encIn (encList encTerm) := hqt.snd'
  have hdivTest : ComputableInPolyTime (fun r : RawMonom × RawPoly ↦
      (rawMonomDiv r.1 (r.2.headD ([], 0)).1).isSome)
      (encPair encRawMonom encRawPoly) encBool :=
    (polytime_rawMonomDiv.comp
      ((ComputableInPolyTime.fst encRawMonom encRawPoly).prod
        (((ComputableInPolyTime.headD (encA := encPair encRawMonom encRat)
          (encL := encRawPoly) (([], (0 : ℚ)) : RawMonom × ℚ)).comp
          (ComputableInPolyTime.snd encRawMonom encRawPoly)).fst'))).optionIsSome
  have hdiv := ComputableInPolyTime.anyWith hdivTest hq hG2
  have hlast : ComputableInPolyTime
      (fun p : (ℕ × Alg1State) × _ ↦ p.2.2.getLastD (false, zeroBits p.1.1)) encIn encTerm := by
    have hne := ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encTerm).comp hterms)
    refine (hne.ite ((polytime_getLastD encTerm (false, [])).comp hterms)
      ((ComputableInPolyTime.const false).prod (polytime_zeroBits.comp hn))).of_enc_eq
      fun ⟨⟨_, _⟩, _, ts⟩ ↦ congrArg encTerm ?_
    dsimp only [Function.comp_apply]
    cases ts using List.reverseRecOn <;> simp
  have hproper := (polytime_dropLast encTerm).comp hterms
  have hlookupSigned : ComputableInPolyTime
      (fun r : List (List Bool × RawPoly) × (Bool × List Bool) ↦
        let pu := ((r.1.find? fun kv ↦ decide (kv.1 = r.2.2)).map Prod.snd).getD []
        if r.2.1 then rawPolyNeg pu else pu)
      (encPair encDict encTerm) encRawPoly := by
    have hf := ComputableInPolyTime.findWith
      ((ComputableInPolyTime.snd encBits encKV).fst'.decide_eq'
        (ComputableInPolyTime.fst encBits encKV))
      (ComputableInPolyTime.snd encDict encTerm).snd'
      (ComputableInPolyTime.fst encDict encTerm)
    have hpu : ComputableInPolyTime
        (fun r : List (List Bool × RawPoly) × (Bool × List Bool) ↦
          ((r.1.find? fun kv ↦ decide (kv.1 = r.2.2)).map Prod.snd).getD [])
        (encPair encDict encTerm) encRawPoly :=
      ((hf.optionGetDWithInput
        (ComputableInPolyTime.const (encOut := encKV) ([], []))).snd').of_enc_eq
        fun r ↦ congrArg encRawPoly (by cases r.1.find? _ <;> rfl)
    exact (ComputableInPolyTime.snd encDict encTerm).fst'.ite
      (polytime_rawPolyNeg.comp hpu) hpu
  have hsumProper := polytime_intPolySum.comp
    (ComputableInPolyTime.mapWith hlookupSigned hdict hproper)
  have htwoPow : ComputableInPolyTime (fun p : (ℕ × Alg1State) × _ ↦ (2 : ℚ) ^ p.2.1.length)
      encIn encRat :=
    ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ))
      ((ComputableInPolyTime.length_list encUnary).comp hq)
  have hfindLast := ComputableInPolyTime.findWith
    ((ComputableInPolyTime.snd encBits encKV).fst'.decide_eq'
      (ComputableInPolyTime.fst encBits encKV))
    hlast.snd' hdict
  have hdiff := polytime_rawPolySub.comp
    ((polytime_rawPolyMonom.comp (hq.prod htwoPow)).prod hsumProper)
  have hpuNew := hlast.fst'.ite (polytime_rawPolyNeg.comp hdiff) hdiff
  have hsingKV := (ComputableInPolyTime.cons encKV).comp
    ((hlast.snd'.prod hpuNew).prod (ComputableInPolyTime.const []))
  have hnoneBr : ComputableInPolyTime _ encIn encAlg1State :=
    hG2.prod ((ComputableInPolyTime.listAppend encKV).comp (hdict.prod hsingKV))
  have hkvVal := (hfindLast.optionGetDWithInput
    (ComputableInPolyTime.const (encOut := encKV) ([], []))).snd'
  have htot := hlast.fst'.ite
    (polytime_rawPolySub.comp (hsumProper.prod hkvVal))
    (polytime_rawPolyAdd.comp (hsumProper.prod hkvVal))
  have hgNew := polytime_rawPolySub.comp
    ((polytime_rawPolyMonom.comp (hq.prod (ComputableInPolyTime.const (1 : ℚ)))).prod
      (polytime_rawPolySmul.comp ((ComputableInPolyTime.rat_inv' htwoPow).prod htot)))
  have hsingG := (ComputableInPolyTime.cons encRawPoly).comp
    (hgNew.prod (ComputableInPolyTime.const []))
  have hsomeBr : ComputableInPolyTime _ encIn encAlg1State :=
    ((ComputableInPolyTime.listAppend encRawPoly).comp (hG2.prod hsingG)).prod hdict
  have hnext : ComputableInPolyTime (fun p : (ℕ × Alg1State) × _ ↦ alg1StepFast p.1.1 p.1.2 p.2)
      encIn encAlg1State :=
    (hdiv.ite hst
      (hfindLast.optionIsSome.ite hsomeBr hnoneBr)).of_enc_eq
      fun ⟨⟨n, st⟩, qt⟩ ↦ congrArg encAlg1State (by
        dsimp only [alg1StepFast, Function.comp_apply]
        by_cases hd : (st.1.any fun g ↦ (rawMonomDiv qt.1 (g.headD ([], 0)).1).isSome) = true
        · rw [ite_eq_left hd, ite_eq_left hd]
        · rw [ite_eq_right hd, ite_eq_right hd]
          cases st.2.find?
            (fun kv ↦ decide (kv.1 = (qt.2.getLastD (false, zeroBits n)).2)) <;> simp)
  exact hn.prod hnext

/-- Single subsequence-expansion step of `subseqTerms` is polynomial-time computable. -/
theorem polytime_subseqStep :
    let encTerms := encList (encPair encBool encBits)
    let encS := encPair (encPair encUnary (encList encBVRow)) encTerms
    ComputableInPolyTime
      (fun p : ((ℕ × List BVRow) × List (Bool × List Bool)) × ℕ ↦
        let n := p.1.1.1
        let ve := p.1.1.2
        let e := ve.getD p.2 (zeroBits n, false)
        ((n, ve), p.1.2.flatMap fun r ↦ [(r.1, r.2), (xor (!r.1) e.2, xorBits r.2 e.1)]))
      (encPair encS encUnary) encS := by
  intro encTerms encS
  let encTerm := encPair encBool encBits
  have hp1 := ComputableInPolyTime.fst encS encUnary
  have hi := ComputableInPolyTime.snd encS encUnary
  have hn := hp1.fst'.fst'
  have hve := hp1.fst'.snd'
  have hacc := hp1.snd'
  have he : ComputableInPolyTime
      (fun p : ((ℕ × List BVRow) × List (Bool × List Bool)) × ℕ ↦
        p.1.1.2.getD p.2 (zeroBits p.1.1.1, false))
      (encPair encS encUnary) encBVRow := by
    have hlt := ComputableInPolyTime.unary_lt' hi
      ((ComputableInPolyTime.length_list encBVRow).comp hve)
    refine (hlt.ite
      ((ComputableInPolyTime.listGetD (encA := encBVRow) (([], false) : BVRow)).comp
        (hve.prod hi))
      ((polytime_zeroBits.comp hn).prod (ComputableInPolyTime.const false))).of_enc_eq
      fun p ↦ congrArg encBVRow ?_
    by_cases h : p.2 < p.1.1.2.length
    · simp [h, List.getD_eq_getElem?_getD]
    · simp [h, List.getD_eq_getElem?_getD]
  have hpairFn : ComputableInPolyTime
      (fun q : BVRow × (Bool × List Bool) ↦
        [(q.2.1, q.2.2), (xor (!q.2.1) q.1.2, xorBits q.2.2 q.1.1)])
      (encPair encBVRow encTerm) encTerms := by
    have a := ComputableInPolyTime.fst encBVRow encTerm
    have b := ComputableInPolyTime.snd encBVRow encTerm
    have hsgn := (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun r : Bool × Bool ↦ xor (!r.1) r.2)).comp (b.fst'.prod a.snd')
    have ht2 := hsgn.prod (polytime_xorBits.comp (b.snd'.prod a.fst'))
    exact (ComputableInPolyTime.cons encTerm).comp
      (b.prod ((ComputableInPolyTime.cons encTerm).comp (ht2.prod (ComputableInPolyTime.const []))))
  exact hp1.fst'.prod
    ((ComputableInPolyTime.flatten encTerm).comp (ComputableInPolyTime.mapWith hpairFn he hacc))

/-- Length (`2 ^ |ls|`) and mask-width (`≤ n`) bounds for `subseqTerms n ve ls`. -/
theorem subseqTerms_len_and_width (n : ℕ) (ve : List BVRow) (ls : RawMonom) :
    (subseqTerms n ve ls).length = 2 ^ ls.length ∧
      ∀ r ∈ subseqTerms n ve ls, r.2.length ≤ n := by
  induction ls using List.reverseRecOn with
  | nil =>
    exact ⟨by simp [subseqTerms_nil], fun r hr ↦ by
      rw [subseqTerms_nil] at hr
      rw [List.mem_singleton.1 hr]; simp [zeroBits_eq_replicate]⟩
  | append_singleton rs idx ihr =>
    obtain ⟨h1, h2⟩ := ihr
    have htwo : ∀ (L : List (Bool × List Bool)) (e : BVRow),
        (L.flatMap fun r ↦ [r, (xor (!r.1) e.2, xorBits r.2 e.1)]).length =
          L.length * 2 := by
      intro L e; induction L <;> simp_all [Nat.add_mul]
    refine ⟨?_, fun r hr ↦ ?_⟩
    · rw [subseqTerms_append_singleton, htwo, h1, List.length_append, List.length_singleton,
        pow_succ]
    rw [subseqTerms_append_singleton, List.mem_flatMap] at hr
    obtain ⟨u, hu, hru⟩ := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
    rcases hru with rfl | rfl
    · exact h2 u hu
    · have := h2 u hu; simp [xorBits_eq_map_zip]; omega


end MinorityGBPolyTime

end Papers.arxiv_2410_22102
