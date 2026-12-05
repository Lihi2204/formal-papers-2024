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

public import Papers.arxiv_2409_03681.EllipsoidFeas
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import Mathlib.Tactic.Linarith

/-!
# Multi-Tape Polynomial-Time Certification of Fixed-Point Khachiyan LP Feasibility

This module certifies that the fixed-point `2^p`-scaled Khachiyan ellipsoid LP feasibility solver
`lpFeasible` runs in polynomial time on a multi-tape Turing machine (`ComputableInPolyTime`).

## Main results

* `Papers.arxiv_2409_03681.twoPowUnary_poly`:
  `ComputableInPolyTime twoPowUnary encUnary encNat`.
* `Papers.arxiv_2409_03681.lpFeasible_poly`:
  `ComputableInPolyTime lpFeasible IntLPIneq.enc encBool`.
-/

public section

namespace Papers.arxiv_2409_03681

open Turing.MultiTapeTM ComputableInPolyTime

section PolyTimeCertification

private theorem boolOr_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) encIn encBool :=
  (ite hf (const true) hg).of_enc_eq fun x ↦ congrArg encBool (by cases f x <;> rfl)

private theorem boolAnd_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) encIn encBool :=
  (ite hf hg (const false)).of_enc_eq fun x ↦ congrArg encBool (by cases f x <;> rfl)

private theorem intBin_eq_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool :=
  (boolAnd_poly (intBin_le.comp (hf.prod hg)) (intBin_le.comp (hg.prod hf))).of_enc_eq
    fun x ↦ congrArg encBool <| by
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      omega

private theorem unary_eq_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool :=
  (boolAnd_poly (unary_le.comp (hf.prod hg)) (unary_le.comp (hg.prod hf))).of_enc_eq
    fun x ↦ congrArg encBool <| by
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      omega

private theorem binary_max_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2) (encPair encNat encNat) encNat :=
  (ite (binary_le.comp ((fst encNat encNat).prod (snd encNat encNat)))
    (snd encNat encNat) (fst encNat encNat)).of_enc_eq fun p ↦ congrArg encNat <| by
      simp [max_def]

private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [← Nat.size_eq_bits_len]; rfl

/-- Poly-time certificate for `twoPowUnary` from unary exponent to binary natural. -/
theorem twoPowUnary_poly :
    ComputableInPolyTime twoPowUnary encUnary encNat := by
  have hspec := iterate_spec (encIn := encUnary) (encState := encNat)
    (count := fun k : ℕ ↦ k) (init := fun _ ↦ (1 : ℕ)) (step := fun x ↦ x * 2)
    (ComputableInPolyTime.id' (encIn := encUnary))
    (const (1 : ℕ))
    (binary_mul.comp ((ComputableInPolyTime.id' (encIn := encNat)).prod (const 2)))
    (invariant := fun _ i x ↦ x = 2 ^ i)
    (hbase := fun _ ↦ rfl)
    (hpreserve := fun _ i x _ hx ↦ by rw [hx, pow_succ])
    (size := fun k ↦ k + 2)
    (hsize := PolyBounded.add
      (PolyBounded.self.mono fun k ↦ by change k ≤ (List.replicate k true).length; simp)
      (PolyBounded.const 2))
    (hbound := fun k i x hi hx ↦ by
      rw [hx, length_encNat_eq_size]
      have hlt : 2 ^ i < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact Nat.size_le.mpr hlt)
  exact hspec.1.of_enc_eq fun k ↦ congrArg encNat (by rw [twoPowUnary_eq, ← hspec.2 k])

private theorem maxAbsList_poly :
    ComputableInPolyTime IntLPIneq.maxAbsList (encList encIntBin) encNat := by
  refine (foldl_spec (encIn := encList encIntBin) (encA := encIntBin) (encB := encNat)
    (encL := encList encIntBin)
    (ComputableInPolyTime.id' (encIn := encList encIntBin))
    (const (0 : ℕ))
    (binary_max_poly.comp ((fst encNat encIntBin).prod (intBin_natAbs.comp (snd encNat encIntBin))))
    (invariant := fun l _ acc ↦ (encNat acc).length ≤ (encList encIntBin l).length)
    (hbase := fun l ↦ by simp)
    (hpreserve := fun l consumed acc z hpref hacc ↦ by
      have hz_mem : z ∈ l := hpref.subset (by simp)
      have hz_len : (encNat z.natAbs).length ≤ (encList encIntBin l).length := by
        have h1 : (encNat z.natAbs).length ≤ (encIntBin z).length := by
          rw [length_encNat_eq_size, length_encIntBin]; omega
        exact le_trans h1 (length_le_encList_of_mem encIntBin hz_mem)
      rcases le_total acc z.natAbs with hle | hle
      · simpa [max_eq_right hle] using hz_len
      · simpa [max_eq_left hle] using hacc)
    (size := fun l ↦ (encList encIntBin l).length)
    (hsize := PolyBounded.self)
    (hbound := fun _ _ _ _ h ↦ h)).1

private theorem maxAbsRows_poly :
    ComputableInPolyTime IntLPIneq.maxAbsRows (encList (encList encIntBin)) encNat := by
  refine (foldl_spec (encIn := encList (encList encIntBin))
    (encA := encList encIntBin) (encB := encNat) (encL := encList (encList encIntBin))
    (ComputableInPolyTime.id' (encIn := encList (encList encIntBin)))
    (const (0 : ℕ))
    (binary_max_poly.comp ((fst encNat (encList encIntBin)).prod
      (maxAbsList_poly.comp (snd encNat (encList encIntBin)))))
    (invariant := fun rows _ acc ↦ (encNat acc).length ≤ (encList (encList encIntBin) rows).length)
    (hbase := fun rows ↦ by simp)
    (hpreserve := fun rows consumed acc row hpref hacc ↦ by
      have hrow_mem : row ∈ rows := hpref.subset (by simp)
      have hrow_len : (encNat (IntLPIneq.maxAbsList row)).length ≤
          (encList (encList encIntBin) rows).length := by
        have h1 : (encNat (IntLPIneq.maxAbsList row)).length ≤ (encList encIntBin row).length := by
          have hlt : IntLPIneq.maxAbsList row < 2 ^ (encList encIntBin row).length := by
            have hstep : ∀ (xs : List ℤ) (init : ℕ), init < 2 ^ (encList encIntBin row).length →
                (∀ z ∈ xs, z.natAbs < 2 ^ (encList encIntBin row).length) →
                xs.foldl (fun a z ↦ max a z.natAbs) init < 2 ^ (encList encIntBin row).length := by
              intro xs
              induction xs with
              | nil => intro init h _; exact h
              | cons z tl ih =>
                intro init hinit hall
                exact ih _ (max_lt hinit (hall z List.mem_cons_self))
                  fun w hw ↦ hall w (List.mem_cons_of_mem z hw)
            refine hstep row 0 Nat.one_le_two_pow fun z hz ↦ ?_
            have hsz : z.natAbs.size ≤ (encList encIntBin row).length := by
              have h1 : z.natAbs.size ≤ (encIntBin z).length := by
                rw [length_encIntBin]; omega
              exact le_trans h1 (length_le_encList_of_mem encIntBin hz)
            exact Nat.size_le.mp hsz
          rw [length_encNat_eq_size]
          exact Nat.size_le.mpr hlt
        exact le_trans h1 (length_le_encList_of_mem (encList encIntBin) hrow_mem)
      rcases le_total acc (IntLPIneq.maxAbsList row) with hle | hle
      · simpa [max_eq_right hle] using hrow_len
      · simpa [max_eq_left hle] using hacc)
    (size := fun rows ↦ (encList (encList encIntBin) rows).length)
    (hsize := PolyBounded.self)
    (hbound := fun _ _ _ _ h ↦ h)).1

private theorem maxAbs_poly :
    ComputableInPolyTime IntLPIneq.maxAbs IntLPIneq.enc encNat := by
  exact binary_max_poly.comp
    ((maxAbsRows_poly.comp (IntLPIneq.enc_rows_polyTime (id' (encIn := IntLPIneq.enc)))).prod
      (maxAbsList_poly.comp (IntLPIneq.enc_rhs_polyTime (id' (encIn := IntLPIneq.enc)))))

private theorem mkEllipParams_kBit_poly :
    ComputableInPolyTime (fun P : IntLPIneq ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).kBit)
      IntLPIneq.enc encUnary := by
  have hm := IntLPIneq.enc_numRows_polyTime (id' (encIn := IntLPIneq.enc))
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have hlB : ComputableInPolyTime (fun P : IntLPIneq ↦ (P.maxAbs + 2).size)
      IntLPIneq.enc encUnary :=
    binary_size.comp (binary_add.comp (maxAbs_poly.prod (const 2)))
  have hk : ComputableInPolyTime (fun P : IntLPIneq ↦ 2 * P.numCols + P.numRows)
      IntLPIneq.enc encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod hm)
  have hsK : ComputableInPolyTime (fun P : IntLPIneq ↦ (2 * P.numCols + P.numRows + 2).size)
      IntLPIneq.enc encUnary :=
    binary_size.comp (unary_to_binary.comp (unary_add.comp (hk.prod (const 2))))
  have h1 := unary_add.comp (hk.prod (const 1))
  have h2 := unary_add.comp
    ((unary_add.comp ((unary_mul.comp ((const 2).prod hlB)).prod
      (unary_mul.comp ((const 2).prod hsK)))).prod (const 4))
  exact (unary_add.comp ((unary_mul.comp (h1.prod h2)).prod (const 8))).of_enc_eq fun _ ↦ rfl

private theorem mkEllipParams_epsBit_poly :
    ComputableInPolyTime (fun P : IntLPIneq ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).epsBit)
      IntLPIneq.enc encUnary := by
  have hm := IntLPIneq.enc_numRows_polyTime (id' (encIn := IntLPIneq.enc))
  have hmBit : ComputableInPolyTime (fun P : IntLPIneq ↦ (P.numRows + 1).size + 1)
      IntLPIneq.enc encUnary :=
    unary_add.comp
      ((binary_size.comp (unary_to_binary.comp (unary_add.comp (hm.prod (const 1))))).prod
        (const 1))
  exact (unary_add.comp (hmBit.prod mkEllipParams_kBit_poly)).of_enc_eq fun _ ↦ rfl

private theorem mkEllipParams_rOutBit_poly :
    ComputableInPolyTime (fun P : IntLPIneq ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).rOutBit)
      IntLPIneq.enc encUnary := by
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have hnSz : ComputableInPolyTime (fun P : IntLPIneq ↦ (P.numCols + 1).size)
      IntLPIneq.enc encUnary :=
    binary_size.comp (unary_to_binary.comp (unary_add.comp (hn.prod (const 1))))
  exact (unary_add.comp ((unary_add.comp (hnSz.prod mkEllipParams_kBit_poly)).prod
    (const 2))).of_enc_eq fun _ ↦ rfl

private theorem mkEllipParams_rInBit_poly :
    ComputableInPolyTime (fun P : IntLPIneq ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).rInBit)
      IntLPIneq.enc encUnary := by
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have hnSz : ComputableInPolyTime (fun P : IntLPIneq ↦ (P.numCols + 1).size)
      IntLPIneq.enc encUnary :=
    binary_size.comp (unary_to_binary.comp (unary_add.comp (hn.prod (const 1))))
  have hlB : ComputableInPolyTime (fun P : IntLPIneq ↦ (P.maxAbs + 2).size)
      IntLPIneq.enc encUnary :=
    binary_size.comp (binary_add.comp (maxAbs_poly.prod (const 2)))
  exact (unary_add.comp ((unary_add.comp ((unary_add.comp
    (mkEllipParams_epsBit_poly.prod hnSz)).prod hlB)).prod (const 2))).of_enc_eq fun _ ↦ rfl

private theorem mkEllipParams_numIters_poly :
    ComputableInPolyTime (fun P : IntLPIneq ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).numIters)
      IntLPIneq.enc encUnary := by
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have hn1 := unary_add.comp (hn.prod (const 1))
  have hsum := unary_add.comp (mkEllipParams_rOutBit_poly.prod mkEllipParams_rInBit_poly)
  have ht1 := unary_mul.comp ((unary_mul.comp ((unary_mul.comp ((const 4).prod hn1)).prod hn)).prod
    hsum)
  have ht2 := unary_mul.comp ((const 16).prod hn1)
  exact (unary_add.comp (ht1.prod ht2)).of_enc_eq fun _ ↦ rfl

private theorem mkEllipParams_precBit_poly :
    ComputableInPolyTime (fun P : IntLPIneq ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).precBit)
      IntLPIneq.enc encUnary := by
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have h1 := unary_mul.comp ((const 5).prod mkEllipParams_numIters_poly)
  have h2 := unary_mul.comp ((const 6).prod mkEllipParams_rOutBit_poly)
  have h3 := unary_mul.comp ((const 6).prod hn)
  have h4 := unary_add.comp ((unary_add.comp ((unary_add.comp ((unary_add.comp
    (h1.prod h2)).prod h3)).prod (const 40))).prod mkEllipParams_epsBit_poly)
  exact h4.of_enc_eq fun _ ↦ rfl

private theorem mkKhachiyanCtx_poly :
    ComputableInPolyTime mkKhachiyanCtx IntLPIneq.enc KhachiyanCtx.enc := by
  have hQ := twoPowUnary_poly.comp mkEllipParams_precBit_poly
  have hQeps := twoPowUnary_poly.comp
    (unary_sub.comp (mkEllipParams_precBit_poly.prod mkEllipParams_epsBit_poly))
  have hD := twoPowUnary_poly.comp mkEllipParams_kBit_poly
  have hR := twoPowUnary_poly.comp mkEllipParams_rOutBit_poly
  have hbox := binary_mul.comp (hQ.prod (binary_add.comp (hD.prod (const 1))))
  have hdiag := binary_mul.comp ((binary_mul.comp (hR.prod hR)).prod hQ)
  exact (KhachiyanCtx.enc_mk_polyTime (id' (encIn := IntLPIneq.enc))
    hQ hQeps hbox hdiag).of_enc_eq fun _ ↦ rfl

private theorem intDotList_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ intDotList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encIntBin := by
  let encP := encPair encUnary (encPair (encList encIntBin) (encList encIntBin))
  let encQ := encPair encP encUnary
  have hu : ComputableInPolyTime (fun q : (ℕ × List ℤ × List ℤ) × ℕ ↦ q.1.2.1.getD q.2 0)
      encQ encIntBin :=
    listGetDWithInput (((fst _ _).comp (snd _ _)).comp (fst encP encUnary)) (snd encP encUnary) 0
  have hv : ComputableInPolyTime (fun q : (ℕ × List ℤ × List ℤ) × ℕ ↦ q.1.2.2.getD q.2 0)
      encQ encIntBin :=
    listGetDWithInput (((snd _ _).comp (snd _ _)).comp (fst encP encUnary)) (snd encP encUnary) 0
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℤ × List ℤ ↦
        (List.range p.1).map fun j ↦ p.2.1.getD j 0 * p.2.2.getD j 0)
      encP (encList encIntBin) :=
    mapWithInput (unary_range' (fst _ _)) (intBin_mul.comp (hu.prod hv))
  exact intBin_sum.comp hmap

private theorem intMatVecList_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ ↦ intMatVecList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin)))
      (encList encIntBin) := by
  let encP := encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin))
  let encQ := encPair encP encUnary
  have hn : ComputableInPolyTime (fun q : (ℕ × List (List ℤ) × List ℤ) × ℕ ↦ q.1.1)
      encQ encUnary := (fst _ _).comp (fst encP encUnary)
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ) × List ℤ) × ℕ ↦ q.1.2.1.getD q.2 [])
      encQ (encList encIntBin) :=
    listGetDWithInput (((fst _ _).comp (snd _ _)).comp (fst encP encUnary)) (snd encP encUnary) []
  have hv : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ) × List ℤ) × ℕ ↦ q.1.2.2)
      encQ (encList encIntBin) := ((snd _ _).comp (snd _ _)).comp (fst encP encUnary)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (List ℤ) × List ℤ) × ℕ ↦ intDotList q.1.1 (q.1.2.1.getD q.2 []) q.1.2.2)
      encQ encIntBin :=
    (intDotList_poly.comp (hn.prod (hrow.prod hv))).of_enc_eq fun _ ↦ rfl
  exact (mapWithInput (unary_range' (fst _ _)) hbody).of_enc_eq fun _ ↦ rfl

private theorem intSeparate_poly :
    ComputableInPolyTime (fun p : KhachiyanCtx × List ℤ ↦ intSeparate p.1 p.2)
      (encPair KhachiyanCtx.enc (encList encIntBin)) (encOption (encList encIntBin)) := by
  let encP := encPair KhachiyanCtx.enc (encList encIntBin)
  let encQ := encPair encP encUnary
  have hctxP := fst KhachiyanCtx.enc (encList encIntBin)
  have hcP := snd KhachiyanCtx.enc (encList encIntBin)
  have hprogP := KhachiyanCtx.enc_prog_polyTime hctxP
  have hmP := IntLPIneq.enc_numRows_polyTime hprogP
  have hnP := IntLPIneq.enc_numCols_polyTime hprogP
  have hQP := intBin_natCast.comp (KhachiyanCtx.enc_scaleQ_polyTime hctxP)
  have hQepsP := intBin_natCast.comp (KhachiyanCtx.enc_scaleEps_polyTime hctxP)
  have hBboxP := intBin_natCast.comp (KhachiyanCtx.enc_boxBound_polyTime hctxP)
  have hfind1 : ComputableInPolyTime
      (fun p : KhachiyanCtx × List ℤ ↦
        (List.range p.1.prog.numRows).find? fun i ↦
          decide ((p.1.scaleQ : ℤ) * p.1.prog.rhs.getD i 0 + (p.1.scaleEps : ℤ) <
            intDotList p.1.prog.numCols (p.1.prog.rows.getD i []) p.2))
      encP (encOption encUnary) := by
    refine findWithInput (unary_range' hmP) ?_
    have hp := fst encP encUnary
    have hi := snd encP encUnary
    have hbi := listGetDWithInput ((IntLPIneq.enc_rhs_polyTime hprogP).comp hp) hi 0
    have hri := listGetDWithInput ((IntLPIneq.enc_rows_polyTime hprogP).comp hp) hi []
    have hlhs := intBin_add.comp ((intBin_mul.comp ((hQP.comp hp).prod hbi)).prod (hQepsP.comp hp))
    have hrhs := intDotList_poly.comp ((hnP.comp hp).prod (hri.prod (hcP.comp hp)))
    exact intBin_lt.comp (hlhs.prod hrhs)
  have hfind2 : ComputableInPolyTime
      (fun p : KhachiyanCtx × List ℤ ↦
        (List.range p.1.prog.numCols).find? fun j ↦
          decide ((p.1.boxBound : ℤ) < p.2.getD j 0))
      encP (encOption encUnary) := by
    refine findWithInput (unary_range' hnP) ?_
    have hp := fst encP encUnary
    have hj := snd encP encUnary
    exact intBin_lt.comp ((hBboxP.comp hp).prod (listGetDWithInput (hcP.comp hp) hj 0))
  have hfind3 : ComputableInPolyTime
      (fun p : KhachiyanCtx × List ℤ ↦
        (List.range p.1.prog.numCols).find? fun j ↦
          decide (p.2.getD j 0 < -(p.1.boxBound : ℤ)))
      encP (encOption encUnary) := by
    refine findWithInput (unary_range' hnP) ?_
    have hp := fst encP encUnary
    have hj := snd encP encUnary
    exact intBin_lt.comp ((listGetDWithInput (hcP.comp hp) hj 0).prod
      (intBin_neg.comp (hBboxP.comp hp)))
  have hvec3 : ComputableInPolyTime
      (fun q : (KhachiyanCtx × List ℤ) × ℕ ↦
        some ((List.range q.1.1.prog.numCols).map fun k ↦ if k = q.2 then (-1 : ℤ) else 0))
      encQ (encOption (encList encIntBin)) := by
    refine (optionSome (encList encIntBin)).comp (mapWithInput
      (unary_range' (hnP.comp (fst encP encUnary))) ?_)
    have heq := unary_eq_poly (snd encQ encUnary) ((snd encP encUnary).comp (fst encQ encUnary))
    exact (ite heq (const (-1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun r ↦ congrArg encIntBin <| by
      by_cases h : r.2 = r.1.2 <;> simp [h]
  have hbranch3 : ComputableInPolyTime
      (fun p : KhachiyanCtx × List ℤ ↦
        ((List.range p.1.prog.numCols).find? fun j ↦
          decide (p.2.getD j 0 < -(p.1.boxBound : ℤ))).elim none
          fun j ↦ some ((List.range p.1.prog.numCols).map fun k ↦ if k = j then (-1 : ℤ) else 0))
      encP (encOption (encList encIntBin)) :=
    optionElimWithInput hfind3 (const none) hvec3
  have hvec2 : ComputableInPolyTime
      (fun q : (KhachiyanCtx × List ℤ) × ℕ ↦
        some ((List.range q.1.1.prog.numCols).map fun k ↦ if k = q.2 then (1 : ℤ) else 0))
      encQ (encOption (encList encIntBin)) := by
    refine (optionSome (encList encIntBin)).comp (mapWithInput
      (unary_range' (hnP.comp (fst encP encUnary))) ?_)
    have heq := unary_eq_poly (snd encQ encUnary) ((snd encP encUnary).comp (fst encQ encUnary))
    exact (ite heq (const (1 : ℤ)) (const (0 : ℤ))).of_enc_eq fun r ↦ congrArg encIntBin <| by
      by_cases h : r.2 = r.1.2 <;> simp [h]
  have hbranch2 : ComputableInPolyTime
      (fun p : KhachiyanCtx × List ℤ ↦
        ((List.range p.1.prog.numCols).find? fun j ↦
          decide ((p.1.boxBound : ℤ) < p.2.getD j 0)).elim
          (((List.range p.1.prog.numCols).find? fun j ↦
            decide (p.2.getD j 0 < -(p.1.boxBound : ℤ))).elim none
            fun j ↦ some ((List.range p.1.prog.numCols).map fun k ↦
              if k = j then (-1 : ℤ) else 0))
          fun j ↦ some ((List.range p.1.prog.numCols).map fun k ↦ if k = j then (1 : ℤ) else 0))
      encP (encOption (encList encIntBin)) :=
    optionElimWithInput hfind2 hbranch3 hvec2
  have hrow : ComputableInPolyTime
      (fun q : (KhachiyanCtx × List ℤ) × ℕ ↦
        (List.range q.1.1.prog.numCols).map fun j ↦ (q.1.1.prog.rows.getD q.2 []).getD j 0)
      encQ (encList encIntBin) := by
    refine mapWithInput (unary_range' (hnP.comp (fst encP encUnary))) ?_
    have hq := fst encQ encUnary
    have hj := snd encQ encUnary
    have hri := listGetDWithInput
      ((IntLPIneq.enc_rows_polyTime hprogP).comp ((fst encP encUnary).comp hq))
      ((snd encP encUnary).comp hq) []
    exact listGetDWithInput hri hj 0
  have hall : ComputableInPolyTime
      (fun q : (KhachiyanCtx × List ℤ) × ℕ ↦
        ((List.range q.1.1.prog.numCols).map fun j ↦
          (q.1.1.prog.rows.getD q.2 []).getD j 0).all fun z ↦ decide (z = 0))
      encQ encBool :=
    allWithInput hrow (intBin_eq_poly (snd encQ encIntBin) (const (0 : ℤ)))
  have hvec1 : ComputableInPolyTime
      (fun q : (KhachiyanCtx × List ℤ) × ℕ ↦
        let row := (List.range q.1.1.prog.numCols).map fun j ↦
          (q.1.1.prog.rows.getD q.2 []).getD j 0
        if row.all fun z ↦ decide (z = 0) then some ([] : List ℤ) else some row)
      encQ (encOption (encList encIntBin)) :=
    ite hall (const (some ([] : List ℤ))) ((optionSome (encList encIntBin)).comp hrow)
  have hbranch1 : ComputableInPolyTime
      (fun p : KhachiyanCtx × List ℤ ↦
        ((List.range p.1.prog.numRows).find? fun i ↦
          decide ((p.1.scaleQ : ℤ) * p.1.prog.rhs.getD i 0 + (p.1.scaleEps : ℤ) <
            intDotList p.1.prog.numCols (p.1.prog.rows.getD i []) p.2)).elim
          (((List.range p.1.prog.numCols).find? fun j ↦
            decide ((p.1.boxBound : ℤ) < p.2.getD j 0)).elim
            (((List.range p.1.prog.numCols).find? fun j ↦
              decide (p.2.getD j 0 < -(p.1.boxBound : ℤ))).elim none
              fun j ↦ some ((List.range p.1.prog.numCols).map fun k ↦
                if k = j then (-1 : ℤ) else 0))
            fun j ↦ some ((List.range p.1.prog.numCols).map fun k ↦
              if k = j then (1 : ℤ) else 0))
          fun i ↦
            let row := (List.range p.1.prog.numCols).map fun j ↦
              (p.1.prog.rows.getD i []).getD j 0
            if row.all fun z ↦ decide (z = 0) then some ([] : List ℤ) else some row)
      encP (encOption (encList encIntBin)) :=
    optionElimWithInput hfind1 hbranch2 hvec1
  refine hbranch1.of_enc_eq fun p ↦ congrArg (encOption (encList encIntBin)) <| by
      change (match (List.range p.1.prog.numRows).find? fun i ↦
            decide ((p.1.scaleQ : ℤ) * p.1.prog.rhs.getD i 0 + (p.1.scaleEps : ℤ) <
              intDotList p.1.prog.numCols (p.1.prog.rows.getD i []) p.2) with
        | some i =>
          let row := (List.range p.1.prog.numCols).map fun j ↦ (p.1.prog.rows.getD i []).getD j 0
          if row.all fun z ↦ decide (z = 0) then some [] else some row
        | none =>
          match (List.range p.1.prog.numCols).find? fun j ↦
              decide ((p.1.boxBound : ℤ) < p.2.getD j 0) with
          | some j => some ((List.range p.1.prog.numCols).map fun k ↦ if k = j then (1 : ℤ) else 0)
          | none =>
            match (List.range p.1.prog.numCols).find? fun j ↦
                decide (p.2.getD j 0 < -(p.1.boxBound : ℤ)) with
            | some j =>
              some ((List.range p.1.prog.numCols).map fun k ↦ if k = j then (-1 : ℤ) else 0)
            | none => none) = Option.elim ((List.range p.1.prog.numRows).find? _) _ _
      cases (List.range p.1.prog.numRows).find? _ with
      | some i => rfl
      | none =>
        cases (List.range p.1.prog.numCols).find? fun j ↦
            decide ((p.1.boxBound : ℤ) < p.2.getD j 0) with
        | some j => rfl
        | none =>
          cases (List.range p.1.prog.numCols).find? fun j ↦
              decide (p.2.getD j 0 < -(p.1.boxBound : ℤ)) with
          | some j => rfl
          | none => rfl

private theorem khachiyanInit_poly :
    ComputableInPolyTime khachiyanInit KhachiyanCtx.enc EllipIntState.enc := by
  have hprog := KhachiyanCtx.enc_prog_polyTime (id' (encIn := KhachiyanCtx.enc))
  have hn := IntLPIneq.enc_numCols_polyTime hprog
  have hdiag := intBin_natCast.comp (KhachiyanCtx.enc_initDiag_polyTime
    (id' (encIn := KhachiyanCtx.enc)))
  have hmat : ComputableInPolyTime
      (fun ctx : KhachiyanCtx ↦
        (List.range ctx.prog.numCols).map fun i ↦
          (List.range ctx.prog.numCols).map fun j ↦ if i = j then (ctx.initDiag : ℤ) else 0)
      KhachiyanCtx.enc (encList (encList encIntBin)) := by
    refine mapWithInput (unary_range' hn) ?_
    let encQ := encPair KhachiyanCtx.enc encUnary
    refine mapWithInput (unary_range' (hn.comp (fst KhachiyanCtx.enc encUnary))) ?_
    have hq := fst encQ encUnary
    have heq := unary_eq_poly ((snd KhachiyanCtx.enc encUnary).comp hq) (snd encQ encUnary)
    exact (ite heq (hdiag.comp ((fst KhachiyanCtx.enc encUnary).comp hq)) (const (0 : ℤ))).of_enc_eq
      fun r ↦ congrArg encIntBin <| by by_cases h : r.1.2 = r.2 <;> simp [h]
  have hcenter : ComputableInPolyTime
      (fun ctx : KhachiyanCtx ↦ List.replicate ctx.prog.numCols (0 : ℤ))
      KhachiyanCtx.enc (encList encIntBin) :=
    ComputableInPolyTime.replicate hn (const (0 : ℤ))
  exact (EllipIntState.enc_mk_polyTime hmat hcenter (const false)).of_enc_eq fun _ ↦ rfl

/-- Helper computing the updated center vector in `khachiyanStep` given cut vector `a`. -/
private def stepCenterNext (ctx : KhachiyanCtx) (st : EllipIntState) (a : List ℤ) : List ℤ :=
  let n := ctx.prog.numCols
  let gInt := intMatVecList n st.mat a
  let sInt := intDotList n a gInt
  let rInt : ℤ := ((sInt.toNat * ctx.scaleQ).sqrt : ℤ)
  let Q : ℤ := (ctx.scaleQ : ℤ)
  let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * rInt
  (List.range n).map fun j ↦ st.center.getD j 0 - (Q * gInt.getD j 0) / cDen

/-- Helper computing the updated shape matrix in `khachiyanStep` given cut vector `a`. -/
private def stepMatNext (ctx : KhachiyanCtx) (st : EllipIntState) (a : List ℤ) : List (List ℤ) :=
  let n := ctx.prog.numCols
  let gInt := intMatVecList n st.mat a
  let sInt := intDotList n a gInt
  if n = 1 then
    [[(9 * (st.mat.getD 0 []).getD 0 0) / 32]]
  else
    let nZ : ℤ := (n : ℤ)
    let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
    let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
    (List.range n).map fun i ↦
      (List.range n).map fun j ↦
        let entry := (st.mat.getD i []).getD j 0
        let numer := cNum * ((nZ + 1) * sInt * entry - 2 * gInt.getD i 0 * gInt.getD j 0)
        numer / den

private theorem stepCenterNext_poly :
    ComputableInPolyTime
      (fun q : (KhachiyanCtx × EllipIntState) × List ℤ ↦ stepCenterNext q.1.1 q.1.2 q.2)
      (encPair (encPair KhachiyanCtx.enc EllipIntState.enc) (encList encIntBin))
      (encList encIntBin) := by
  let encP := encPair KhachiyanCtx.enc EllipIntState.enc
  let encQ := encPair encP (encList encIntBin)
  have hctxQ := (fst KhachiyanCtx.enc EllipIntState.enc).comp (fst encP (encList encIntBin))
  have hstQ := (snd KhachiyanCtx.enc EllipIntState.enc).comp (fst encP (encList encIntBin))
  have haQ := snd encP (encList encIntBin)
  have hmatQ := EllipIntState.enc_mat_polyTime hstQ
  have hcQ := EllipIntState.enc_center_polyTime hstQ
  have hnQ := IntLPIneq.enc_numCols_polyTime (KhachiyanCtx.enc_prog_polyTime hctxQ)
  have hQnat := KhachiyanCtx.enc_scaleQ_polyTime hctxQ
  have hQint := intBin_natCast.comp hQnat
  have hgInt := intMatVecList_poly.comp (hnQ.prod (hmatQ.prod haQ))
  have hsInt := intDotList_poly.comp (hnQ.prod (haQ.prod hgInt))
  have hrInt := intBin_natCast.comp
    (binary_sqrt' (binary_mul.comp ((intBin_toNat.comp hsInt).prod hQnat)))
  have hcDen := intBin_mul.comp ((intBin_natCast.comp
    (unary_to_binary.comp (unary_add.comp (hnQ.prod (const 1))))).prod hrInt)
  refine (mapWithInput (unary_range' hnQ) ?_).of_enc_eq fun _ ↦ rfl
  have hq := fst encQ encUnary
  have hj := snd encQ encUnary
  have hcj := listGetDWithInput (hcQ.comp hq) hj 0
  have hgj := listGetDWithInput (hgInt.comp hq) hj 0
  have hnum := intBin_mul.comp ((hQint.comp hq).prod hgj)
  exact intBin_sub.comp (hcj.prod (intBin_div' hnum (hcDen.comp hq)))

private theorem stepMatNext_poly :
    ComputableInPolyTime
      (fun q : (KhachiyanCtx × EllipIntState) × List ℤ ↦ stepMatNext q.1.1 q.1.2 q.2)
      (encPair (encPair KhachiyanCtx.enc EllipIntState.enc) (encList encIntBin))
      (encList (encList encIntBin)) := by
  let encP := encPair KhachiyanCtx.enc EllipIntState.enc
  let encQ := encPair encP (encList encIntBin)
  have hctxQ := (fst KhachiyanCtx.enc EllipIntState.enc).comp (fst encP (encList encIntBin))
  have hstQ := (snd KhachiyanCtx.enc EllipIntState.enc).comp (fst encP (encList encIntBin))
  have haQ := snd encP (encList encIntBin)
  have hmatQ := EllipIntState.enc_mat_polyTime hstQ
  have hnQ := IntLPIneq.enc_numCols_polyTime (KhachiyanCtx.enc_prog_polyTime hctxQ)
  have hnZ := intBin_natCast.comp (unary_to_binary.comp hnQ)
  have hgInt := intMatVecList_poly.comp (hnQ.prod (hmatQ.prod haQ))
  have hsInt := intDotList_poly.comp (hnQ.prod (haQ.prod hgInt))
  have hm00 := intBin_div'
    (intBin_mul.comp ((const (9 : ℤ)).prod
      (listGetDWithInput (listGetDWithInput hmatQ (const 0) []) (const 0) 0)))
    (const (32 : ℤ))
  have hm1 := (ComputableInPolyTime.cons (encList encIntBin)).comp
    (((ComputableInPolyTime.cons encIntBin).comp (hm00.prod (const []))).prod (const []))
  have hn1Z := intBin_add.comp (hnZ.prod (const (1 : ℤ)))
  have hcNum := intBin_mul.comp
    ((intBin_add.comp ((intBin_mul.comp
      ((intBin_mul.comp ((const (4 : ℤ)).prod hnZ)).prod hn1Z)).prod (const (1 : ℤ)))).prod hnZ)
  have hnSqSub := intBin_sub.comp ((intBin_mul.comp (hnZ.prod hnZ)).prod (const (1 : ℤ)))
  have hden := intBin_mul.comp
    ((intBin_mul.comp ((intBin_mul.comp
      ((intBin_mul.comp ((const (4 : ℤ)).prod hn1Z)).prod hnSqSub)).prod hn1Z)).prod hsInt)
  have hm2 : ComputableInPolyTime
      (fun q : (KhachiyanCtx × EllipIntState) × List ℤ ↦
        let n := q.1.1.prog.numCols
        let gInt := intMatVecList n q.1.2.mat q.2
        let sInt := intDotList n q.2 gInt
        let nZ : ℤ := (n : ℤ)
        let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
        let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
        (List.range n).map fun i ↦
          (List.range n).map fun j ↦
            let entry := (q.1.2.mat.getD i []).getD j 0
            let numer := cNum * ((nZ + 1) * sInt * entry - 2 * gInt.getD i 0 * gInt.getD j 0)
            numer / den)
      encQ (encList (encList encIntBin)) := by
    refine mapWithInput (unary_range' hnQ) ?_
    let encR := encPair encQ encUnary
    refine mapWithInput (unary_range' (hnQ.comp (fst encQ encUnary))) ?_
    have hr := fst encR encUnary
    have hq := (fst encQ encUnary).comp hr
    have hi := (snd encQ encUnary).comp hr
    have hj := snd encR encUnary
    have hentry := listGetDWithInput (listGetDWithInput (hmatQ.comp hq) hi []) hj 0
    have hgi := listGetDWithInput (hgInt.comp hq) hi 0
    have hgj := listGetDWithInput (hgInt.comp hq) hj 0
    have ht1 := intBin_mul.comp ((intBin_mul.comp ((hn1Z.comp hq).prod (hsInt.comp hq))).prod
      hentry)
    have ht2 := intBin_mul.comp ((intBin_mul.comp ((const (2 : ℤ)).prod hgi)).prod hgj)
    have hnumer := intBin_mul.comp ((hcNum.comp hq).prod (intBin_sub.comp (ht1.prod ht2)))
    exact intBin_div' hnumer (hden.comp hq)
  exact (ite (unary_eq_poly hnQ (const 1)) hm1 hm2).of_enc_eq fun q ↦
    congrArg (encList (encList encIntBin)) <| by
      unfold stepMatNext
      by_cases h1 : q.1.1.prog.numCols = 1 <;> simp [h1]

private def stepCut (ctx : KhachiyanCtx) (st : EllipIntState) (a : List ℤ) : EllipIntState :=
  if a.isEmpty then st
  else
    let n := ctx.prog.numCols
    let gInt := intMatVecList n st.mat a
    let sInt := intDotList n a gInt
    if sInt ≤ 0 then st
    else
      let rInt : ℤ := ((sInt.toNat * ctx.scaleQ).sqrt : ℤ)
      if rInt ≤ 0 then st
      else ⟨stepMatNext ctx st a, stepCenterNext ctx st a, false⟩

private theorem khachiyanStep_poly :
    ComputableInPolyTime (fun p : KhachiyanCtx × EllipIntState ↦ khachiyanStep p.1 p.2)
      (encPair KhachiyanCtx.enc EllipIntState.enc) EllipIntState.enc := by
  let encP := encPair KhachiyanCtx.enc EllipIntState.enc
  let encQ := encPair encP (encList encIntBin)
  have hctxP := fst KhachiyanCtx.enc EllipIntState.enc
  have hstP := snd KhachiyanCtx.enc EllipIntState.enc
  have hfoundP := EllipIntState.enc_found_polyTime hstP
  have hmatP := EllipIntState.enc_mat_polyTime hstP
  have hcP := EllipIntState.enc_center_polyTime hstP
  have hsepP := intSeparate_poly.comp (hctxP.prod hcP)
  have hnone := EllipIntState.enc_mk_polyTime hmatP hcP (const true)
  have hctxQ := hctxP.comp (fst encP (encList encIntBin))
  have hstQ := hstP.comp (fst encP (encList encIntBin))
  have haQ := snd encP (encList encIntBin)
  have hmatQ := hmatP.comp (fst encP (encList encIntBin))
  have hnQ := IntLPIneq.enc_numCols_polyTime (KhachiyanCtx.enc_prog_polyTime hctxQ)
  have hQnat := KhachiyanCtx.enc_scaleQ_polyTime hctxQ
  have haEmpty : ComputableInPolyTime
      (fun q : (KhachiyanCtx × EllipIntState) × List ℤ ↦ q.2.isEmpty) encQ encBool :=
    (ComputableInPolyTime.listIsEmpty' encIntBin).comp haQ
  have hgInt := intMatVecList_poly.comp (hnQ.prod (hmatQ.prod haQ))
  have hsInt := intDotList_poly.comp (hnQ.prod (haQ.prod hgInt))
  have hsLe0 := intBin_le.comp (hsInt.prod (const (0 : ℤ)))
  have hrInt := intBin_natCast.comp
    (binary_sqrt' (binary_mul.comp ((intBin_toNat.comp hsInt).prod hQnat)))
  have hrLe0 := intBin_le.comp (hrInt.prod (const (0 : ℤ)))
  have hupd := EllipIntState.enc_mk_polyTime stepMatNext_poly stepCenterNext_poly (const false)
  have hcut : ComputableInPolyTime
      (fun q : (KhachiyanCtx × EllipIntState) × List ℤ ↦ stepCut q.1.1 q.1.2 q.2)
      encQ EllipIntState.enc :=
    (ite haEmpty hstQ (ite hsLe0 hstQ (ite hrLe0 hstQ hupd))).of_enc_eq fun q ↦
      congrArg EllipIntState.enc <| by
        unfold stepCut
        cases ha : q.2.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
          by_cases hs : intDotList q.1.1.prog.numCols q.2
              (intMatVecList q.1.1.prog.numCols q.1.2.mat q.2) ≤ 0
          · simp [hs]
          · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hr : (((intDotList q.1.1.prog.numCols q.2
                (intMatVecList q.1.1.prog.numCols q.1.2.mat q.2)).toNat *
                q.1.1.scaleQ).sqrt : ℤ) ≤ 0 <;> simp
        · simp
  have hmain : ComputableInPolyTime
      (fun p : KhachiyanCtx × EllipIntState ↦
        (intSeparate p.1 p.2.center).elim ⟨p.2.mat, p.2.center, true⟩ (stepCut p.1 p.2))
      encP EllipIntState.enc :=
    optionElimWithInput hsepP hnone hcut
  exact (ite hfoundP hstP hmain).of_enc_eq fun p ↦ congrArg EllipIntState.enc <| by
    cases hf : p.2.found
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsep : intSeparate p.1 p.2.center with
      | none => rw [khachiyanStep_of_sep_none hf hsep]; rfl
      | some a =>
        rw [khachiyanStep_of_sep_some hf hsep]
        simp only [Option.elim_some, stepCut, stepMatNext, stepCenterNext]
    · rw [khachiyanStep_of_found_true hf]; simp

private lemma length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool)
    (l : List α) (B : ℕ) (h : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hmul : (tl.length + 1) * (2 * B + 1) = (2 * B + 1) + tl.length * (2 * B + 1) := by ring
    linarith

private lemma ellipIntState_enc_length (st : EllipIntState) :
    (EllipIntState.enc st).length =
      2 * (encList (encList encIntBin) st.mat).length + 1 +
        (2 * (encList encIntBin st.center).length + 1 + 1) := by
  have hb : (encBool st.found).length = 1 := by cases st.found <;> rfl
  change (encPair (encList (encList encIntBin)) (encPair (encList encIntBin) encBool)
    (st.mat, st.center, st.found)).length = _
  rw [length_encPair, length_encPair, hb]

/-- **Multi-tape Turing machine polynomial-time certificate for `lpFeasible`**. -/
theorem lpFeasible_poly :
    ComputableInPolyTime lpFeasible IntLPIneq.enc encBool := by
  have hm := IntLPIneq.enc_numRows_polyTime (id' (encIn := IntLPIneq.enc))
  have hn := IntLPIneq.enc_numCols_polyTime (id' (encIn := IntLPIneq.enc))
  have hrhs := IntLPIneq.enc_rhs_polyTime (id' (encIn := IntLPIneq.enc))
  have hzeroBranch : ComputableInPolyTime
      (fun P : IntLPIneq ↦ (List.range P.numRows).all fun i ↦ decide (0 ≤ P.rhs.getD i 0))
      IntLPIneq.enc encBool := by
    refine allWithInput (unary_range' hm) ?_
    exact intBin_le.comp ((const (0 : ℤ)).prod
      (listGetDWithInput (hrhs.comp (fst IntLPIneq.enc encUnary)) (snd IntLPIneq.enc encUnary) 0))
  set szBound : IntLPIneq → ℕ := fun P ↦
    let ep := mkEllipParams P.numRows P.numCols P.maxAbs
    let B := ep.precBit + 2 * ep.rOutBit + 2 * ep.numIters + 10
    16 * (P.numCols + 1) * (P.numCols + 1) * (B + 1) + 64
  have hsz_poly : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length) szBound := by
    have hn_pb := ComputableInPolyTime.polyBounded hn
    have hp_pb := ComputableInPolyTime.polyBounded mkEllipParams_precBit_poly
    have hr_pb := ComputableInPolyTime.polyBounded mkEllipParams_rOutBit_poly
    have hi_pb := ComputableInPolyTime.polyBounded mkEllipParams_numIters_poly
    have hB_pb : PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
        (fun P ↦ let ep := mkEllipParams P.numRows P.numCols P.maxAbs
          ep.precBit + 2 * ep.rOutBit + 2 * ep.numIters + 10) :=
      (((hp_pb.add ((PolyBounded.const 2).mul hr_pb)).add
        ((PolyBounded.const 2).mul hi_pb)).add (PolyBounded.const 10))
    have hn1_pb := hn_pb.add (PolyBounded.const 1)
    exact ((((PolyBounded.const 16).mul hn1_pb).mul hn1_pb).mul
      (hB_pb.add (PolyBounded.const 1))).add (PolyBounded.const 64)
  have hstep_guard : ComputableInPolyTime
      (fun p : KhachiyanCtx × EllipIntState ↦
        if p.1.prog.numCols = 0 then p.2 else khachiyanStep p.1 p.2)
      (encPair KhachiyanCtx.enc EllipIntState.enc) EllipIntState.enc := by
    have hn0 := unary_eq_poly
      (IntLPIneq.enc_numCols_polyTime
        (KhachiyanCtx.enc_prog_polyTime (fst KhachiyanCtx.enc EllipIntState.enc)))
      (const 0)
    exact (ite hn0 (snd KhachiyanCtx.enc EllipIntState.enc) khachiyanStep_poly).of_enc_eq
      fun p ↦ congrArg EllipIntState.enc <| by
        by_cases h0 : p.1.prog.numCols = 0 <;> simp [h0]
  have hiter_poly : ComputableInPolyTime
      (fun P : IntLPIneq ↦
        (fun st ↦ if (mkKhachiyanCtx P).prog.numCols = 0 then st else
          khachiyanStep (mkKhachiyanCtx P) st)^[
            (mkEllipParams P.numRows P.numCols P.maxAbs).numIters]
            (khachiyanInit (mkKhachiyanCtx P)))
      IntLPIneq.enc EllipIntState.enc := by
    refine (iterateWith_spec (encIn := IntLPIneq.enc) (encState := EllipIntState.enc)
      (encPar := KhachiyanCtx.enc)
      (par := mkKhachiyanCtx)
      (count := fun P ↦ (mkEllipParams P.numRows P.numCols P.maxAbs).numIters)
      (init := fun P ↦ khachiyanInit (mkKhachiyanCtx P))
      (step := fun ctx st ↦ if ctx.prog.numCols = 0 then st else khachiyanStep ctx st)
      mkKhachiyanCtx_poly
      mkEllipParams_numIters_poly
      (khachiyanInit_poly.comp mkKhachiyanCtx_poly)
      hstep_guard
      (invariant := fun P t st ↦
        if P.numCols = 0 then st = khachiyanInit (mkKhachiyanCtx P)
        else KhachiyanInv P t st)
      (hbase := fun P ↦ by
        by_cases h0 : P.numCols = 0
        · simp [h0]
        · simp [h0, khachiyanInv_init P])
      (hpreserve := fun P t st ht hinv ↦ by
        have hctx_n : (mkKhachiyanCtx P).prog.numCols = P.numCols := rfl
        by_cases h0 : P.numCols = 0
        · simp only [h0, ↓reduceIte, hctx_n] at hinv ⊢
          exact hinv
        · simp only [h0, ↓reduceIte, hctx_n] at hinv ⊢
          exact khachiyanInv_step P (Nat.pos_of_ne_zero h0) t ht st hinv)
      (size := szBound)
      (hsize := hsz_poly)
      (hbound := fun P t st ht hinv ↦ by
        set ep := mkEllipParams P.numRows P.numCols P.maxAbs
        set B := ep.precBit + 2 * ep.rOutBit + 2 * ep.numIters + 10
        have hst_len := ellipIntState_enc_length st
        by_cases h0 : P.numCols = 0
        · simp only [h0, ↓reduceIte] at hinv
          subst hinv
          have hm0 : (khachiyanInit (mkKhachiyanCtx P)).mat = [] :=
            khachiyanInit_mat_of_numCols_zero (by rw [mkKhachiyanCtx_prog]; exact h0)
          have hc0 : (khachiyanInit (mkKhachiyanCtx P)).center = [] :=
            khachiyanInit_center_of_numCols_zero (by rw [mkKhachiyanCtx_prog]; exact h0)
          rw [hst_len, hm0, hc0]
          have hnil1 : (encList (encList encIntBin) []).length = 0 := by simp
          have hnil2 : (encList encIntBin []).length = 0 := by simp
          rw [hnil1, hnil2]
          dsimp only [szBound]
          omega
        · simp only [h0, ↓reduceIte] at hinv
          rcases hinv with ⟨hlen_m, hlen_r, hlen_c, _, hm_bd, hc_bd, _, _⟩
          have hm_entry : ∀ row ∈ st.mat, ∀ z ∈ row, (encIntBin z).length ≤ B := by
            intro row hrow z hz
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
            have hi' : i < P.numCols := hlen_m ▸ hi
            have hj' : j < P.numCols := hlen_r _ (List.getElem_mem hi) ▸ hj
            have hget : (st.mat.getD i []).getD j 0 = st.mat[i][j] := by
              simp [List.getD_eq_getElem?_getD, hi, hj]
            have hbd := hm_bd ⟨i, hi'⟩ ⟨j, hj'⟩
            rw [hget] at hbd
            rw [length_encIntBin]
            have hlt_exp : ep.precBit + 2 * ep.rOutBit + 2 * t < B - 1 := by
              dsimp only [B, ep] at ht ⊢; omega
            have hsz : st.mat[i][j].natAbs.size ≤ B - 1 :=
              Nat.size_le.mpr (lt_of_le_of_lt hbd (Nat.pow_lt_pow_right (by norm_num) hlt_exp))
            dsimp only [B] at hsz ⊢; omega
          have hrow_len_bd : ∀ row ∈ st.mat,
              (encList encIntBin row).length ≤ P.numCols * (2 * B + 1) := by
            intro row hrow
            rw [← hlen_r row hrow]
            exact length_encList_le_of_forall encIntBin row B (hm_entry row hrow)
          have hmat_len_bd : (encList (encList encIntBin) st.mat).length ≤
              P.numCols * (2 * (P.numCols * (2 * B + 1)) + 1) := by
            have h := length_encList_le_of_forall (encList encIntBin) st.mat
              (P.numCols * (2 * B + 1)) hrow_len_bd
            rwa [hlen_m] at h
          have hc_entry : ∀ z ∈ st.center, (encIntBin z).length ≤ B := by
            intro z hz
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
            have hj' : j < P.numCols := hlen_c ▸ hj
            have hget : st.center.getD j 0 = st.center[j] := by
              simp [List.getD_eq_getElem?_getD, hj]
            have hbd := hc_bd ⟨j, hj'⟩
            rw [hget] at hbd
            rw [length_encIntBin]
            have hlt_exp : ep.precBit + ep.rOutBit + t + 3 < B - 1 := by
              dsimp only [B, ep] at ht ⊢; omega
            have hsz : st.center[j].natAbs.size ≤ B - 1 :=
              Nat.size_le.mpr (lt_of_le_of_lt hbd (Nat.pow_lt_pow_right (by norm_num) hlt_exp))
            dsimp only [B] at hsz ⊢; omega
          have hc_len_bd : (encList encIntBin st.center).length ≤ P.numCols * (2 * B + 1) := by
            have h := length_encList_le_of_forall encIntBin st.center B hc_entry
            rwa [hlen_c] at h
          rw [hst_len]
          change _ ≤ 16 * (P.numCols + 1) * (P.numCols + 1) * (B + 1) + 64
          nlinarith)).1
  have hfound_poly := EllipIntState.enc_found_polyTime hiter_poly
  have hn0 := unary_eq_poly hn (const 0)
  exact (ite hn0 hzeroBranch hfound_poly).of_enc_eq fun P ↦ congrArg encBool <| by
    by_cases h0 : P.numCols = 0
    · rw [lpFeasible_of_numCols_eq_zero h0]; simp [h0]
    · rw [lpFeasible_of_numCols_ne_zero h0]
      have hctx_n : (mkKhachiyanCtx P).prog.numCols ≠ 0 := by rw [mkKhachiyanCtx_prog]; exact h0
      simp [h0, hctx_n]

end PolyTimeCertification

end Papers.arxiv_2409_03681
