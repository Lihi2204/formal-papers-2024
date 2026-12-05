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

public import Papers.arxiv_2409_03681.KannanHKZEnum
public import Papers.arxiv_2409_03681.KannanLLLPoly
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import Papers.arxiv_2409_03681.EllipsoidPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time and Streaming `IndexFold` Certificates for HKZ Enumeration Primitives

This module certifies `ComputableInPolyTime` for all primitive operations from `KannanHKZCore`,
`KannanHKZInsert`, and `KannanHKZEnum`, and constructs a streaming `IndexFold` native certificate
for `sphereEnumShortest` running in factored time `(sphereBoxCount + 1) * poly(I)` and polynomial
space.

## Main definitions

* `Papers.arxiv_2409_03681.sphereEnumShortestCertificate`: native `IndexFold` Turing-machine
  certificate for `sphereEnumShortest`.

## Main results

* `Papers.arxiv_2409_03681.ratFloorNat_poly`, `Papers.arxiv_2409_03681.sphereRadius_poly`
* `Papers.arxiv_2409_03681.intBezout_poly`, `Papers.arxiv_2409_03681.insertPrimitiveVec_poly`
* `Papers.arxiv_2409_03681.gsNormSqList_poly`, `Papers.arxiv_2409_03681.gsMuList_poly`
* `Papers.arxiv_2409_03681.sphereRadList_poly`, `Papers.arxiv_2409_03681.sphereBoxCount_poly`
* `Papers.arxiv_2409_03681.decodeMixedRadix_poly`, `Papers.arxiv_2409_03681.projNormSqList_poly`
* `Papers.arxiv_2409_03681.isSuffixNonzero_poly`, `Papers.arxiv_2409_03681.singleOneList_poly`
* `Papers.arxiv_2409_03681.sphereEnumStep_poly`
* `Papers.arxiv_2409_03681.sphereEnumShortestCertificate_factorTimePolySpace`
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

section EncodingHelpers

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- Binary encoding for an integer row vector. -/
abbrev encIntRow : List ℤ ↪ List Bool := encList encIntBin

/-- Binary encoding for an integer matrix. -/
abbrev encIntMat : List (List ℤ) ↪ List Bool := encList (encList encIntBin)

/-- Binary encoding for a rational row vector. -/
abbrev encRatRow : List ℚ ↪ List Bool := encList encRat

/-- Binary encoding for a rational matrix. -/
abbrev encRatMat : List (List ℚ) ↪ List Bool := encList (encList encRat)

private lemma length_encList_le_of_forall_ep {α : Type} (encA : α ↪ List Bool)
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

private lemma nat_lt_two_pow_encNat (k : ℕ) : k < 2 ^ (encNat k).length := by
  have h1 : (encNat k).length = k.size := by simp [encNat_apply, Nat.size_eq_bits_len]
  rw [h1]; exact Nat.size_le.mp le_rfl

private lemma natAbs_lt_two_pow_encIntBin (z : ℤ) : z.natAbs < 2 ^ (encIntBin z).length := by
  have h1 : (encIntBin z).length = z.natAbs.size + 1 := length_encIntBin z
  have h2 : z.natAbs < 2 ^ z.natAbs.size := Nat.size_le.mp le_rfl
  have h3 : 2 ^ z.natAbs.size ≤ 2 ^ (z.natAbs.size + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [h1]; exact h2.trans_le h3

private lemma length_encIntBin_le_of_natAbs_lt {z : ℤ} {k : ℕ} (h : z.natAbs < 2 ^ k) :
    (encIntBin z).length ≤ k + 1 := by
  have hsz : z.natAbs.size ≤ k := Nat.size_le.mpr h
  rw [length_encIntBin]; omega

private lemma length_encNat_le_of_lt {n k : ℕ} (h : n < 2 ^ k) : (encNat n).length ≤ k := by
  have h1 : (encNat n).length = n.size := by simp [encNat_apply, Nat.size_eq_bits_len]
  rw [h1]; exact Nat.size_le.mpr h

private lemma mem_of_mem_set_ep {α : Type*} {l : List α} {i : ℕ} {v x : α}
    (hx : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hti : t = i
  · right; subst hti; exact List.getElem_set_self _
  · left; rw [List.getElem_set_ne (Ne.symm hti)]; exact List.getElem_mem _

private lemma rat_abs_le_two_pow_encRat (q : ℚ) : |q| ≤ ((2 ^ (encRat q).length : ℕ) : ℚ) := by
  have hnum_len : (encIntBin q.num).length ≤ (encRat q).length := length_encRat_num_le q
  have hnat : q.num.natAbs < 2 ^ (encRat q).length :=
    (natAbs_lt_two_pow_encIntBin q.num).trans_le (Nat.pow_le_pow_right (by omega) hnum_len)
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum_abs : |(q.num : ℚ)| ≤ ((2 ^ (encRat q).length : ℕ) : ℚ) := by
    have hZ : |q.num| ≤ ((2 ^ (encRat q).length : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast le_of_lt hnat
    exact_mod_cast hZ
  have hq : |q| = |(q.num : ℚ)| / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_pos (show (0 : ℚ) < (q.den : ℚ) by exact_mod_cast q.den_pos)]
  rw [hq]
  exact (div_le_self (abs_nonneg _) hden1).trans hnum_abs

private lemma abs_ratRound_le (q : ℚ) : |(ratRound q : ℚ)| ≤ |q| + 1 := by
  have hR := abs_sub_ratRound_le q
  have h1 : |((ratRound q : ℚ) : ℝ)| ≤ |(q : ℝ)| + 1 := by
    have htri := abs_sub_le ((ratRound q : ℚ) : ℝ) (q : ℝ) 0
    simp only [sub_zero, Rat.cast_intCast] at htri ⊢
    rw [abs_sub_comm] at htri
    linarith
  exact_mod_cast h1

/-- `normIntMat` is computable in polynomial time. -/
theorem normIntMat_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ normIntMat p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encIntMat)) encIntMat := by
  let encP := encPair encUnary (encPair encUnary encIntMat)
  let encPi := encPair encP encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.1) encP encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.2) encP encIntMat :=
    (snd _ _).comp (snd _ _)
  refine mapWithInput (unary_range' hn) ?_
  refine mapWithInput (unary_range' (hm.comp (fst encP encUnary))) ?_
  have hrow := listGetDWithInput
    ((hB.comp (fst encP encUnary)).comp (fst encPi encUnary))
    ((snd encP encUnary).comp (fst encPi encUnary)) ([] : List ℤ)
  exact listGetDWithInput hrow (snd encPi encUnary) (0 : ℤ)

end EncodingHelpers

section PrimitivePolyCerts

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- `ratFloorNat` is computable in polynomial time. -/
theorem ratFloorNat_poly : ComputableInPolyTime ratFloorNat encRat encNat := by
  have hle : ComputableInPolyTime (fun q : ℚ ↦ decide (q ≤ 0)) encRat encBool :=
    rat_le' id' (const (0 : ℚ))
  have hdiv : ComputableInPolyTime (fun q : ℚ ↦ q.num.toNat / q.den) encRat encNat :=
    binary_div' (intBin_toNat.comp rat_num) rat_den
  exact hle.ite' (const (0 : ℕ)) hdiv

/-- `sphereRadius` is computable in polynomial time. -/
theorem sphereRadius_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ ↦ sphereRadius p.1 p.2)
      (encPair encRat encRat) encNat := by
  let encP := encPair encRat encRat
  have hR : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1) encP encRat := fst _ _
  have hL : ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.2) encP encRat := snd _ _
  have hc1 := rat_le' hL (const (0 : ℚ))
  have hc2 := rat_lt' (rat_mul' (const (4 : ℚ)) hR) hL
  have hcond := bool_or' hc1 hc2
  have hval := binary_add' (binary_sqrt' (ratFloorNat_poly.comp (rat_div' hR hL))) (const (1 : ℕ))
  exact hcond.ite' (const (0 : ℕ)) hval

/-- `intBezout` is computable in polynomial time. -/
theorem intBezout_poly :
    ComputableInPolyTime (fun p : ℤ × ℤ ↦ intBezout p.1 p.2)
      (encPair encIntBin encIntBin)
      (encPair encIntBin (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))))
        := by
  let encP := encPair encIntBin encIntBin
  have hx : ComputableInPolyTime (fun p : ℤ × ℤ ↦ p.1) encP encIntBin := fst _ _
  have hy : ComputableInPolyTime (fun p : ℤ × ℤ ↦ p.2) encP encIntBin := snd _ _
  have hgN := binary_gcd' (intBin_natAbs.comp hx) (intBin_natAbs.comp hy)
  have hg : ComputableInPolyTime (fun p : ℤ × ℤ ↦ (Nat.gcd p.1.natAbs p.2.natAbs : ℤ))
      encP encIntBin := intBin_natCast.comp hgN
  have hp := intBin_ediv' hx hg
  have hq := intBin_ediv' hy hg
  have ha := intBin_natAbs.comp hp
  have hb := intBin_natAbs.comp hq
  have hu0 := binary_modInv' ha hb
  have hv0 := binary_div' (binary_sub' (binary_mul' ha hu0) (const (1 : ℕ))) hb
  have hu := (intBin_lt' hp (const (0 : ℤ))).ite'
    (intBin_neg.comp (intBin_natCast.comp hu0)) (intBin_natCast.comp hu0)
  have hv := (intBin_lt' hq (const (0 : ℤ))).ite'
    (intBin_natCast.comp hv0) (intBin_neg.comp (intBin_natCast.comp hv0))
  let encOut := encPair encIntBin (encPair encIntBin
    (encPair encIntBin (encPair encIntBin encIntBin)))
  have hmain : ComputableInPolyTime _ encP encOut := hg.prod (hp.prod (hq.prod (hu.prod hv)))
  have hb1 : ComputableInPolyTime _ encP encOut :=
    hg.prod (hp.prod (hq.prod ((const (encOut := encIntBin) (0 : ℤ)).prod hq)))
  have hb0 : ComputableInPolyTime _ encP encOut :=
    hg.prod (hp.prod ((const (encOut := encIntBin) (0 : ℤ)).prod
      (hp.prod (const (encOut := encIntBin) (0 : ℤ)))))
  have h0 : ComputableInPolyTime (fun _ : ℤ × ℤ ↦ ((0 : ℤ), (1 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)))
      encP encOut := const _
  have hge0 : ComputableInPolyTime (fun p : ℤ × ℤ ↦ decide (Nat.gcd p.1.natAbs p.2.natAbs = 0))
      encP encBool :=
    (binary_le' hgN (const (0 : ℕ))).of_enc_eq fun p ↦ congrArg encBool (by simp)
  have hb_eq0 : ComputableInPolyTime
      (fun p : ℤ × ℤ ↦ decide ((p.2 / (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs = 0))
      encP encBool :=
    (binary_le' hb (const (0 : ℕ))).of_enc_eq fun p ↦ congrArg encBool <| by
      change decide ((p.2.ediv (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs = 0) =
        decide ((p.2.ediv (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs ≤ 0)
      simp
  have hb_eq1 : ComputableInPolyTime
      (fun p : ℤ × ℤ ↦ decide ((p.2 / (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs = 1))
      encP encBool :=
    (bool_and' (binary_le' hb (const (1 : ℕ))) (binary_le' (const (1 : ℕ)) hb)).of_enc_eq fun p ↦
      congrArg encBool <| by
        change decide ((p.2.ediv (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs = 1) =
          (decide ((p.2.ediv (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs ≤ 1) &&
            decide (1 ≤ (p.2.ediv (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs))
        set k := (p.2.ediv (Nat.gcd p.1.natAbs p.2.natAbs : ℤ)).natAbs
        by_cases h : k = 1 <;> simp [h]
        omega
  exact hge0.ite' h0 (hb_eq0.ite' hb0 (hb_eq1.ite' hb1 hmain))

/-- `insertPrimitiveStep` is computable in polynomial time. -/
theorem insertPrimitiveStep_poly :
    ComputableInPolyTime
      (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦ insertPrimitiveStep p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encPair encIntMat encIntRow) encUnary))
      (encPair encIntMat encIntRow) := by
  let encP := encPair encUnary (encPair (encPair encIntMat encIntRow) encUnary)
  have hm : ComputableInPolyTime (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦ p.1)
      encP encUnary := fst _ _
  have hB : ComputableInPolyTime (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦ p.2.1.1)
      encP encIntMat := (fst _ _).comp ((fst _ _).comp (snd _ _))
  have ha : ComputableInPolyTime (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦ p.2.1.2)
      encP encIntRow := (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hs : ComputableInPolyTime (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦ p.2.2)
      encP encUnary := (snd _ _).comp (snd _ _)
  have hs1 := unary_sub' hs (const (1 : ℕ))
  have hx := listGetDWithInput ha hs1 (0 : ℤ)
  have hy := listGetDWithInput ha hs (0 : ℤ)
  have hbez := intBezout_poly.comp (hx.prod hy)
  have hg := (fst _ _).comp hbez
  have hp := (fst _ _).comp ((snd _ _).comp hbez)
  have hq := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hbez))
  have hu := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hbez)))
  have hv := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hbez)))
  have hb1 := listGetDWithInput hB hs1 ([] : List ℤ)
  have hb2 := listGetDWithInput hB hs ([] : List ℤ)
  have hrange := unary_range' hm
  have hb1' : ComputableInPolyTime
      (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦
        let r := intBezout (p.2.1.2.getD (p.2.2 - 1) 0) (p.2.1.2.getD p.2.2 0)
        (List.range p.1).map fun k ↦
          r.2.1 * (p.2.1.1.getD (p.2.2 - 1) []).getD k 0 +
            r.2.2.1 * (p.2.1.1.getD p.2.2 []).getD k 0)
      encP encIntRow :=
    mapWithInput hrange
      (intBin_add'
        (intBin_mul' (hp.comp (fst encP encUnary))
          (listGetDWithInput (hb1.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ)))
        (intBin_mul' (hq.comp (fst encP encUnary))
          (listGetDWithInput (hb2.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))))
  have hb2' : ComputableInPolyTime
      (fun p : ℕ × (List (List ℤ) × List ℤ) × ℕ ↦
        let r := intBezout (p.2.1.2.getD (p.2.2 - 1) 0) (p.2.1.2.getD p.2.2 0)
        (List.range p.1).map fun k ↦
          -r.2.2.2.2 * (p.2.1.1.getD (p.2.2 - 1) []).getD k 0 +
            r.2.2.2.1 * (p.2.1.1.getD p.2.2 []).getD k 0)
      encP encIntRow :=
    mapWithInput hrange
      (intBin_add'
        (intBin_mul' (intBin_neg.comp (hv.comp (fst encP encUnary)))
          (listGetDWithInput (hb1.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ)))
        (intBin_mul' (hu.comp (fst encP encUnary))
          (listGetDWithInput (hb2.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))))
  have hB' := listSetWithInput encIntRow (listSetWithInput encIntRow hB hs1 hb1') hs hb2'
  have ha' := listSetWithInput encIntBin (listSetWithInput encIntBin ha hs1 hg) hs (const (0 : ℤ))
  exact hB'.prod ha'

/-- `insertPrimitiveVec` is computable in polynomial time. -/
theorem insertPrimitiveVec_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦
        insertPrimitiveVec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))))
      encIntMat := by
  let encIn := encPair encUnary (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow)))
  let encSt := encPair encIntMat encIntRow
  let encPar := encPair encUnary encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.1)
      encIn encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.1)
      encIn encUnary := (fst _ _).comp (snd _ _)
  have hst : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.1)
      encIn encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.2.1)
      encIn encIntMat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hα : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.2.2)
      encIn encIntRow := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hB₀ := normIntMat_poly.comp (hn.prod (hm.prod hB))
  have hα₀ : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦
        (List.range p.1).map fun i ↦ if decide (p.2.2.1 ≤ i) then p.2.2.2.2.getD i 0 else 0)
      encIn encIntRow :=
    mapWithInput (unary_range' hn)
      ((unary_le' (hst.comp (fst encIn encUnary)) (snd encIn encUnary)).ite'
        (listGetDWithInput (hα.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))
        (const (0 : ℤ)))
  have hinit : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦
        (normIntMat p.1 p.2.1 p.2.2.2.1,
         (List.range p.1).map fun i ↦ if decide (p.2.2.1 ≤ i) then p.2.2.2.2.getD i 0 else 0))
      encIn encSt := hB₀.prod hα₀
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ List.range (p.1 - 1 - p.2.2.1))
      encIn (encList encUnary) := unary_range' (unary_sub' (unary_sub' hn (const 1)) hst)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List (List ℤ) × List ℤ)) × ℕ ↦
        insertPrimitiveStep q.1.1.2 q.1.2 (q.1.1.1 - 1 - q.2))
      (encPair (encPair encPar encSt) encUnary) encSt := by
    have hqp := (fst encPar encSt).comp (fst _ encUnary)
    have hqst := (snd encPar encSt).comp (fst _ encUnary)
    have hqt := snd (encPair encPar encSt) encUnary
    exact insertPrimitiveStep_poly.comp
      (((snd encUnary encUnary).comp hqp).prod
        (hqst.prod (unary_sub' (unary_sub' ((fst encUnary encUnary).comp hqp) (const 1)) hqt)))
  let Inv (p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ) (consumed : List ℕ)
      (st : List (List ℤ) × List ℤ) : Prop :=
    let L := (encIn p).length
    st.1.length = p.1 ∧ (∀ r ∈ st.1, r.length = p.2.1) ∧ st.2.length = p.1 ∧
    (∀ a ∈ st.2, a.natAbs ≤ 2 ^ L) ∧
    (∀ r ∈ st.1, ∀ z ∈ r, z.natAbs ≤ (2 * (2 ^ L + 1)) ^ consumed.length * 2 ^ L)
  have hfold := (foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encSt)
    (par := fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ (p.1, p.2.1))
    (list := fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ List.range (p.1 - 1 - p.2.2.1))
    (init := fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦
      (normIntMat p.1 p.2.1 p.2.2.2.1,
       (List.range p.1).map fun i ↦ if decide (p.2.2.1 ≤ i) then p.2.2.2.2.getD i 0 else 0))
    (step := fun par st t ↦ insertPrimitiveStep par.2 st (par.1 - 1 - t))
    (hn.prod hm) hrange hinit hstep Inv
    (fun p ↦ by
      set L := (encIn p).length
      have hα_bd : ∀ z ∈ p.2.2.2.2, z.natAbs ≤ 2 ^ L := fun z hz ↦ by
        have h1 : (encIntBin z).length ≤ (encIntRow p.2.2.2.2).length :=
          length_le_encList_of_mem encIntBin hz
        have h2 : (encIntRow p.2.2.2.2).length ≤ L := by
          have := length_le_encPair_right encIntMat encIntRow p.2.2.2
          have := length_le_encPair_right encUnary (encPair encIntMat encIntRow) p.2.2
          have := length_le_encPair_right encUnary
            (encPair encUnary (encPair encIntMat encIntRow)) p.2
          have := length_le_encPair_right encUnary
            (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))) p
          dsimp only [L, encIn] at *; omega
        exact le_of_lt ((natAbs_lt_two_pow_encIntBin z).trans_le
          (Nat.pow_le_pow_right (by omega) (h1.trans h2)))
      have hB_bd : ∀ r ∈ p.2.2.2.1, ∀ z ∈ r, z.natAbs ≤ 2 ^ L := fun r hr z hz ↦ by
        have h1 : (encIntBin z).length ≤ (encIntRow r).length :=
          length_le_encList_of_mem encIntBin hz
        have h2 : (encIntRow r).length ≤ (encIntMat p.2.2.2.1).length :=
          length_le_encList_of_mem encIntRow hr
        have h3 : (encIntMat p.2.2.2.1).length ≤ L := by
          have := length_le_encPair_left encIntMat encIntRow p.2.2.2
          have := length_le_encPair_right encUnary (encPair encIntMat encIntRow) p.2.2
          have := length_le_encPair_right encUnary
            (encPair encUnary (encPair encIntMat encIntRow)) p.2
          have := length_le_encPair_right encUnary
            (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))) p
          dsimp only [L, encIn] at *; omega
        exact le_of_lt ((natAbs_lt_two_pow_encIntBin z).trans_le
          (Nat.pow_le_pow_right (by omega) (h1.trans (h2.trans h3))))
      obtain ⟨hnd1, hnd2⟩ := normIntMat_dims p.1 p.2.1 p.2.2.2.1
      refine ⟨hnd1, hnd2, by simp, fun a ha ↦ ?_, fun r hr z hz ↦ ?_⟩
      · simp only [List.mem_map] at ha; obtain ⟨i, _, rfl⟩ := ha
        by_cases hle : p.2.2.1 ≤ i
        · simp only [hle, decide_true, ↓reduceIte]
          by_cases hi : i < p.2.2.2.2.length
          · rw [List.getD_eq_getElem _ _ hi]; exact hα_bd _ (List.getElem_mem hi)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
        · simp [hle]
      · simp only [List.length_nil, pow_zero, one_mul]
        rcases normIntMat_mem_entry p.1 p.2.1 p.2.2.2.1 hr hz with rfl | ⟨row, hrow, hzr⟩
        · simp
        · exact hB_bd row hrow z hzr)
    (fun p consumed st t _ hinv ↦ by
      set L := (encIn p).length
      obtain ⟨hBlen, hBrlen, halen, ha_bd, hB_bd⟩ := hinv
      rw [insertPrimitiveStep_eq]; dsimp only
      set s := p.1 - 1 - t
      set x := st.2.getD (s - 1) 0
      set y := st.2.getD s 0
      have hx_bd : x.natAbs ≤ 2 ^ L := by
        by_cases h : s - 1 < st.2.length
        · dsimp only [x]; rw [List.getD_eq_getElem _ _ h]; exact ha_bd _ (List.getElem_mem h)
        · dsimp only [x]; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; simp
      have hy_bd : y.natAbs ≤ 2 ^ L := by
        by_cases h : s < st.2.length
        · dsimp only [y]; rw [List.getD_eq_getElem _ _ h]; exact ha_bd _ (List.getElem_mem h)
        · dsimp only [y]; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; simp
      have hbez := intBezout_spec x y
      set r := intBezout x y
      obtain ⟨hg_eq, _, _, _, hp_le, hq_le, hu_le, hv_le⟩ := hbez
      have hget_bd : ∀ idx c : ℕ, ((st.1.getD idx []).getD c 0).natAbs ≤
          (2 * (2 ^ L + 1)) ^ consumed.length * 2 ^ L := fun idx c ↦ by
        by_cases h1 : idx < st.1.length
        · rw [List.getD_eq_getElem _ _ h1]
          by_cases h2 : c < st.1[idx].length
          · rw [List.getD_eq_getElem _ _ h2]
            exact hB_bd _ (List.getElem_mem h1) _ (List.getElem_mem h2)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h2)]; simp
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1)]; simp
      have hcomb : ∀ (c1 c2 : ℤ), |c1| ≤ (2 ^ L + 1 : ℤ) → |c2| ≤ (2 ^ L + 1 : ℤ) →
          ∀ k : ℕ, (c1 * (st.1.getD (s - 1) []).getD k 0 +
            c2 * (st.1.getD s []).getD k 0).natAbs ≤
            (2 * (2 ^ L + 1)) ^ (consumed.length + 1) * 2 ^ L := by
        intro c1 c2 hc1 hc2 k
        set M := (2 * (2 ^ L + 1)) ^ consumed.length * 2 ^ L
        have h1 : |(st.1.getD (s - 1) []).getD k 0| ≤ (M : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hget_bd (s - 1) k
        have h2 : |(st.1.getD s []).getD k 0| ≤ (M : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hget_bd s k
        have habs : |c1 * (st.1.getD (s - 1) []).getD k 0 + c2 * (st.1.getD s []).getD k 0| ≤
            ((2 * (2 ^ L + 1) * M : ℕ) : ℤ) := by
          have ht := abs_add_le (c1 * (st.1.getD (s - 1) []).getD k 0)
            (c2 * (st.1.getD s []).getD k 0)
          rw [abs_mul, abs_mul] at ht
          have hm1 : |c1| * |(st.1.getD (s - 1) []).getD k 0| ≤ (2 ^ L + 1 : ℤ) * (M : ℤ) :=
            mul_le_mul hc1 h1 (abs_nonneg _) (by positivity)
          have hm2 : |c2| * |(st.1.getD s []).getD k 0| ≤ (2 ^ L + 1 : ℤ) * (M : ℤ) :=
            mul_le_mul hc2 h2 (abs_nonneg _) (by positivity)
          push_cast; linarith
        have hnat : (c1 * (st.1.getD (s - 1) []).getD k 0 +
            c2 * (st.1.getD s []).getD k 0).natAbs ≤ 2 * (2 ^ L + 1) * M := by
          rw [← Int.natCast_natAbs] at habs; exact_mod_cast habs
        calc _ ≤ 2 * (2 ^ L + 1) * M := hnat
          _ = (2 * (2 ^ L + 1)) ^ (consumed.length + 1) * 2 ^ L := by
            dsimp only [M]; rw [pow_succ']; ring
      have hxZ : |x| ≤ (2 ^ L : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hx_bd
      have hyZ : |y| ≤ (2 ^ L : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hy_bd
      refine ⟨by simp [hBlen], fun row hrow ↦ ?_, by simp [halen], fun a ha ↦ ?_,
        fun row hrow z hz ↦ ?_⟩
      · rcases mem_of_mem_set_ep hrow with h1 | rfl
        · rcases mem_of_mem_set_ep h1 with h2 | rfl
          · exact hBrlen row h2
          · simp
        · simp
      · rcases mem_of_mem_set_ep ha with h1 | rfl
        · rcases mem_of_mem_set_ep h1 with h2 | rfl
          · exact ha_bd a h2
          · rw [hg_eq, Int.natAbs_natCast]
            by_cases hx0 : x.natAbs = 0
            · rw [hx0, Nat.gcd_zero_left]; exact hy_bd
            · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hx0)).trans hx_bd
        · simp
      · simp only [List.length_append, List.length_singleton]
        rcases mem_of_mem_set_ep hrow with h1 | rfl
        · rcases mem_of_mem_set_ep h1 with h2 | rfl
          · have hprev := hB_bd row h2 z hz
            have hfac : 1 ≤ 2 * (2 ^ L + 1) := by omega
            calc z.natAbs ≤ (2 * (2 ^ L + 1)) ^ consumed.length * 2 ^ L := hprev
              _ ≤ (2 * (2 ^ L + 1)) ^ (consumed.length + 1) * 2 ^ L := by
                rw [pow_succ', mul_assoc]
                exact Nat.le_mul_of_pos_left _ (by positivity)
          · simp only [List.mem_map] at hz; obtain ⟨k, _, rfl⟩ := hz
            exact hcomb r.2.1 r.2.2.1 (by linarith) (by linarith) k
        · simp only [List.mem_map] at hz; obtain ⟨k, _, rfl⟩ := hz
          exact hcomb (-r.2.2.2.2) r.2.2.2.1 (by rw [abs_neg]; linarith) (by linarith) k)
    (size := fun p : ℕ × ℕ × ℕ × List (List ℤ) × List ℤ ↦ 60 * ((encIn p).length + 1) ^ 4)
    (PolyBounded.of_forall_le 60 4 fun _ ↦ le_rfl)
    (fun p consumed st hpre hinv ↦ by
      set L := (encIn p).length
      obtain ⟨hBlen, hBrlen, halen, ha_bd, hB_bd⟩ := hinv
      have hn_le : p.1 ≤ L := by
        have := length_le_encPair_left encUnary
          (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))) p
        simpa [L, encIn, encUnary_apply] using this
      have hm_le : p.2.1 ≤ L := by
        have h1 := length_le_encPair_left encUnary
          (encPair encUnary (encPair encIntMat encIntRow)) p.2
        have h2 := length_le_encPair_right encUnary
          (encPair encUnary (encPair encUnary (encPair encIntMat encIntRow))) p
        have h3 : p.2.1 = (encUnary p.2.1).length := by simp [encUnary_apply]
        dsimp only [L, encIn] at *; omega
      have hk_le : consumed.length ≤ L := by
        obtain ⟨rest, hcat⟩ := hpre
        have hlen := congrArg List.length hcat
        simp only [List.length_append, List.length_range] at hlen; omega
      have hα_enc : (encIntRow st.2).length ≤ L * (2 * (L + 2) + 1) := by
        refine (length_encList_le_of_forall_ep encIntBin st.2 (L + 2) fun a ha ↦ ?_).trans ?_
        · exact length_encIntBin_le_of_natAbs_lt ((ha_bd a ha).trans_lt
            (Nat.pow_lt_pow_right (by omega) (by omega)))
        · rw [halen]; exact Nat.mul_le_mul_right _ hn_le
      have hB_entry : ∀ r ∈ st.1, ∀ z ∈ r, (encIntBin z).length ≤ 3 * (L + 1) ^ 2 :=
        fun r hr z hz ↦ by
        have h1 := hB_bd r hr z hz
        have hbase : 2 * (2 ^ L + 1) ≤ 2 ^ (L + 2) := by
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          rw [pow_add]; norm_num; omega
        have hpow : (2 * (2 ^ L + 1)) ^ consumed.length * 2 ^ L < 2 ^ ((L + 2) * L + L + 1) := by
          have hpow1 : (2 * (2 ^ L + 1)) ^ consumed.length ≤ (2 ^ (L + 2)) ^ L :=
            (Nat.pow_le_pow_left hbase _).trans
              (Nat.pow_le_pow_right Nat.one_le_two_pow hk_le)
          rw [← pow_mul] at hpow1
          have hmul : (2 * (2 ^ L + 1)) ^ consumed.length * 2 ^ L ≤ 2 ^ ((L + 2) * L + L) := by
            rw [pow_add]; exact Nat.mul_le_mul_right _ hpow1
          exact hmul.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
        have hlen_z := length_encIntBin_le_of_natAbs_lt (h1.trans_lt hpow)
        nlinarith
      have hB_enc : (encIntMat st.1).length ≤ L * (2 * (L * (2 * (3 * (L + 1) ^ 2) + 1)) + 1) := by
        refine (length_encList_le_of_forall_ep encIntRow st.1 (L * (2 * (3 * (L + 1) ^ 2) + 1))
          fun r hr ↦ ?_).trans ?_
        · refine (length_encList_le_of_forall_ep encIntBin r (3 * (L + 1) ^ 2)
            (hB_entry r hr)).trans ?_
          rw [hBrlen r hr]; exact Nat.mul_le_mul_right _ hm_le
        · rw [hBlen]; exact Nat.mul_le_mul_right _ hn_le
      rw [length_encPair]
      have hL1 : L ≤ L + 1 := by omega
      have hB_bound : (encIntMat st.1).length ≤ 20 * (L + 1) ^ 4 := by nlinarith
      have hα_bound : (encIntRow st.2).length ≤ 10 * (L + 1) ^ 4 := by nlinarith
      nlinarith)).1
  exact (fst encIntMat encIntRow).comp hfold

end PrimitivePolyCerts

section EnumPolyCerts

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- `gsNormSqList` is computable in polynomial time. -/
theorem gsNormSqList_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) ↦ gsNormSqList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encRatMat)) encRatRow := by
  let encP := encPair encUnary (encPair encUnary encRatMat)
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) ↦ p.1) encP encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hG : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) ↦ p.2.2) encP encRatMat :=
    (snd _ _).comp (snd _ _)
  have hg := listGetDWithInput (hG.comp (fst encP encUnary)) (snd encP encUnary) ([] : List ℚ)
  exact mapWithInput (unary_range' hn)
    (ratDotList_poly.comp ((hm.comp (fst encP encUnary)).prod (hg.prod hg)))

/-- `gsMuList` is computable in polynomial time. -/
theorem gsMuList_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List (List ℚ) ↦ gsMuList p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encIntMat encRatMat))) encRatMat := by
  let encP := encPair encUnary (encPair encUnary (encPair encIntMat encRatMat))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List (List ℚ) ↦ p.1)
      encP encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List (List ℚ) ↦ p.2.1)
      encP encUnary := (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List (List ℚ) ↦ p.2.2.1)
      encP encIntMat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hG : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List (List ℚ) ↦ p.2.2.2)
      encP encRatMat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  let encPS := encPair encP encUnary
  let encPSR := encPair encPS encUnary
  have hp_ps : ComputableInPolyTime (fun q : _ × ℕ ↦ q.1) encPS encP := fst _ _
  have hs_ps : ComputableInPolyTime (fun q : _ × ℕ ↦ q.2) encPS encUnary := snd _ _
  have hps_psr := fst encPS encUnary
  have hr_psr := snd encPS encUnary
  have hp_psr := hp_ps.comp hps_psr
  have hs_psr := hs_ps.comp hps_psr
  have hgr := listGetDWithInput (hG.comp hp_psr) hr_psr ([] : List ℚ)
  have hd := ratDotList_poly.comp ((hm.comp hp_psr).prod (hgr.prod hgr))
  have hbs := (ComputableInPolyTime.map rat_intCast).comp
    (listGetDWithInput (hB.comp hp_psr) hs_psr ([] : List ℤ))
  have hnum := ratDotList_poly.comp ((hm.comp hp_psr).prod (hbs.prod hgr))
  have hentry := (rat_eq' hd (const (0 : ℚ))).ite' (const (0 : ℚ)) (rat_div' hnum hd)
  exact mapWithInput (unary_range' hn)
    (mapWithInput (unary_range' (hn.comp hp_ps)) hentry)

/-- `sphereRadList` is computable in polynomial time. -/
theorem sphereRadList_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℚ × ℚ ↦ sphereRadList p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encRatRow encRat))) (encList encNat) := by
  let encP := encPair encUnary (encPair encUnary (encPair encRatRow encRat))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × ℚ ↦ p.1) encP encUnary := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × ℚ ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hlam : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × ℚ ↦ p.2.2.1) encP encRatRow :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hR : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × ℚ ↦ p.2.2.2) encP encRat :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  refine mapWithInput (unary_range' (unary_sub' hn hst)) ?_
  exact (sphereRadius_poly.comp
    ((hR.comp (fst encP encUnary)).prod
      (listGetDWithInput (hlam.comp (fst encP encUnary))
        (unary_add' (hst.comp (fst encP encUnary)) (snd encP encUnary)) (0 : ℚ)))).of_enc_eq
    fun _ ↦ congrArg encNat rfl

/-- `sphereBoxCount` is computable in polynomial time (producing a binary `ℕ`). -/
theorem sphereBoxCount_poly :
    ComputableInPolyTime sphereBoxCount (encList encNat) encNat := by
  have hstep : ComputableInPolyTime (fun q : (Bool × ℕ) × ℕ ↦ q.1.2 * (2 * q.2 + 1))
      (encPair (encPair encBool encNat) encNat) encNat :=
    binary_mul' ((snd encBool encNat).comp (fst _ _))
      (binary_add' (binary_mul' (const (2 : ℕ)) (snd _ _)) (const (1 : ℕ)))
  exact (foldlWith_spec
    (encIn := encList encNat) (encP := encBool) (encA := encNat) (encB := encNat)
    (par := fun _ : List ℕ ↦ false) (list := fun r : List ℕ ↦ r) (init := fun _ : List ℕ ↦ (1 : ℕ))
    (step := fun _ acc r ↦ acc * (2 * r + 1))
    (const false) id' (const (1 : ℕ)) hstep
    (fun _ consumed acc ↦ acc < 2 ^ (2 * (encList encNat consumed).length + 1))
    (fun _ ↦ by simp [encList_nil])
    (fun _ consumed acc r _ hinv ↦ by
      rw [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
        length_frame]
      have hr : r < 2 ^ (encNat r).length := nat_lt_two_pow_encNat r
      have h2r : 2 * r + 1 ≤ 2 ^ ((encNat r).length + 1) := by rw [pow_succ']; omega
      have hmul : acc * (2 * r + 1) <
          2 ^ (2 * (encList encNat consumed).length + 1) * 2 ^ ((encNat r).length + 1) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hinv (by omega))
          (Nat.mul_le_mul_left _ h2r)
      rw [← pow_add] at hmul
      exact hmul.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    (size := fun rad : List ℕ ↦ 2 * ((encList encNat rad).length + 1) ^ 1)
    (PolyBounded.of_forall_le 2 1 fun _ ↦ le_rfl)
    (fun rad consumed acc hpre hinv ↦ by
      obtain ⟨rest, rfl⟩ := hpre
      have hle : (encList encNat consumed).length ≤ (encList encNat (consumed ++ rest)).length := by
        rw [encList_append, List.length_append]; omega
      have hlt : acc < 2 ^ (2 * (encList encNat (consumed ++ rest)).length + 1) :=
        hinv.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hlen := length_encNat_le_of_lt hlt
      simp only [pow_one]; omega)).1

/-- `decodeMixedRadixStep` is computable in polynomial time. -/
theorem decodeMixedRadixStep_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ) × (ℕ × List ℤ) × ℕ ↦
        decodeMixedRadixStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encRatMat
        (encPair encRatRow (encList encNat)))))
        (encPair (encPair encNat encIntRow) encUnary))
      (encPair encNat encIntRow) := by
  let encPar := encPair encUnary (encPair encUnary (encPair encRatMat
    (encPair encRatRow (encList encNat))))
  let encP := encPair encPar (encPair (encPair encNat encIntRow) encUnary)
  have hpar := fst encPar (encPair (encPair encNat encIntRow) encUnary)
  have hst := (fst (encPair encNat encIntRow) encUnary).comp (snd encPar _)
  have hstep := (snd (encPair encNat encIntRow) encUnary).comp (snd encPar _)
  have hn := (fst encUnary _).comp hpar
  have hstart := ((fst encUnary _).comp (snd encUnary _)).comp hpar
  have hmu := ((fst encRatMat _).comp ((snd encUnary _).comp (snd encUnary _))).comp hpar
  have htC := ((fst encRatRow _).comp ((snd encRatMat _).comp
    ((snd encUnary _).comp (snd encUnary _)))).comp hpar
  have hrad := ((snd encRatRow _).comp ((snd encRatMat _).comp
    ((snd encUnary _).comp (snd encUnary _)))).comp hpar
  have hrem := (fst encNat encIntRow).comp hst
  have hz := (snd encNat encIntRow).comp hst
  have hs := unary_sub' (unary_sub' hn (const 1)) hstep
  have hj := unary_sub' hs hstart
  have hrj := listGetDWithInput hrad hj (0 : ℕ)
  have hbase := binary_add' (binary_mul' (const (2 : ℕ)) hrj) (const (1 : ℕ))
  have hdig := binary_mod' hrem hbase
  have hrem' := binary_div' hrem hbase
  have hshiftBody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ) × (ℕ × List ℤ) × ℕ) × ℕ ↦
        if decide (q.1.1.1 - 1 - q.1.2.2 < q.2) then
          (q.1.1.2.2.1.getD q.2 []).getD (q.1.1.1 - 1 - q.1.2.2) 0 *
            ((q.1.2.1.2.getD q.2 0 : ℤ) : ℚ)
        else 0)
      (encPair encP encUnary) encRat :=
    (unary_lt' (hs.comp (fst encP encUnary)) (snd encP encUnary)).ite'
      (rat_mul'
        (listGetDWithInput
          (listGetDWithInput (hmu.comp (fst encP encUnary)) (snd encP encUnary) ([] : List ℚ))
          (hs.comp (fst encP encUnary)) (0 : ℚ))
        (rat_intCast.comp
          (listGetDWithInput (hz.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))))
      (const (0 : ℚ))
  have hshiftList : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ) × (ℕ × List ℤ) × ℕ ↦
        (List.range p.1.1).map fun u ↦
          if decide (p.1.1 - 1 - p.2.2 < u) then
            (p.1.2.2.1.getD u []).getD (p.1.1 - 1 - p.2.2) 0 * ((p.2.1.2.getD u 0 : ℤ) : ℚ)
          else 0)
      encP encRatRow :=
    mapWithInput (unary_range' hn) hshiftBody
  have hshift := ratListSum_poly.comp hshiftList
  have hcenter := rat_sub' (listGetDWithInput htC hs (0 : ℚ)) hshift
  have hzs := intBin_sub' (intBin_add' (ratRound_poly.comp hcenter) (intBin_natCast.comp hdig))
    (intBin_natCast.comp hrj)
  exact hrem'.prod (listSetWithInput encIntBin hz hs hzs)

/-- `decodeMixedRadix` is computable in polynomial time. -/
theorem decodeMixedRadix_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦
        decodeMixedRadix p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encRatMat
        (encPair encRatRow (encPair (encList encNat) encNat)))))
      encIntRow := by
  let encIn := encPair encUnary (encPair encUnary (encPair encRatMat
    (encPair encRatRow (encPair (encList encNat) encNat))))
  let encPar := encPair encUnary (encPair encUnary (encPair encRatMat
    (encPair encRatRow (encList encNat))))
  let encSt := encPair encNat encIntRow
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ p.1)
      encIn encUnary := fst _ _
  have hstart : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ p.2.1)
      encIn encUnary := (fst _ _).comp (snd _ _)
  have hmu : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ p.2.2.1) encIn encRatMat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have htC : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ p.2.2.2.1) encIn encRatRow :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hrad : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ p.2.2.2.2.1) encIn (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hidx : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ p.2.2.2.2.2) encIn encNat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hpar := hn.prod (hstart.prod (hmu.prod (htC.prod hrad)))
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ List.range (p.1 - p.2.1))
      encIn (encList encUnary) := unary_range' (unary_sub' hn hstart)
  have hinit : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ (p.2.2.2.2.2, List.replicate p.1 0))
      encIn encSt := hidx.prod (ComputableInPolyTime.replicate hn (const (0 : ℤ)))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ) × (ℕ × List ℤ)) × ℕ ↦
        decodeMixedRadixStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2)
      (encPair (encPair encPar encSt) encUnary) encSt := by
    have hqp := (fst encPar encSt).comp (fst _ encUnary)
    have hqst := (snd encPar encSt).comp (fst _ encUnary)
    have hqt := snd (encPair encPar encSt) encUnary
    exact decodeMixedRadixStep_poly.comp (hqp.prod (hqst.prod hqt))
  let Inv (p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ) (consumed : List ℕ)
      (st : ℕ × List ℤ) : Prop :=
    let L := (encIn p).length
    st.1 ≤ p.2.2.2.2.2 ∧ st.2.length = p.1 ∧
    ∀ v ∈ st.2, v.natAbs ≤ (2 ^ (2 * L + 4)) ^ consumed.length
  have hfold := (foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encSt)
    (par := fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1))
    (list := fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦ List.range (p.1 - p.2.1))
    (init := fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦
      (p.2.2.2.2.2, List.replicate p.1 0))
    (step := fun par st step ↦
      decodeMixedRadixStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 st step)
    hpar hrange hinit hstep Inv
    (fun p ↦ ⟨le_rfl, List.length_replicate, fun v hv ↦ by
      have hv0 := List.eq_of_mem_replicate hv; subst hv0; simp⟩)
    (fun p consumed st step _ hinv ↦ by
      set L := (encIn p).length
      obtain ⟨hrem_le, hlen, hv_bd⟩ := hinv
      rw [decodeMixedRadixStep_eq]; dsimp only
      have hn_le : p.1 ≤ L := by
        have := length_le_encPair_left encUnary
          (encPair encUnary (encPair encRatMat
            (encPair encRatRow (encPair (encList encNat) encNat)))) p
        simpa [L, encIn, encUnary_apply] using this
      have hmu_bd : ∀ u s : ℕ, |((p.2.2.1.getD u []).getD s 0)| ≤ ((2 ^ L : ℕ) : ℚ) := by
        intro u s
        by_cases hu : u < p.2.2.1.length
        · rw [List.getD_eq_getElem _ _ hu]
          by_cases hs : s < p.2.2.1[u].length
          · rw [List.getD_eq_getElem _ _ hs]
            have h1 := length_le_encList_of_mem encRat (List.getElem_mem hs)
            have h2 := length_le_encList_of_mem encRatRow (List.getElem_mem hu)
            have h3 : (encRatMat p.2.2.1).length ≤ L := by
              have := length_le_encPair_left encRatMat
                (encPair encRatRow (encPair (encList encNat) encNat)) p.2.2
              have := length_le_encPair_right encUnary
                (encPair encRatMat (encPair encRatRow (encPair (encList encNat) encNat))) p.2
              have := length_le_encPair_right encUnary
                (encPair encUnary (encPair encRatMat
                  (encPair encRatRow (encPair (encList encNat) encNat)))) p
              dsimp only [L, encIn] at *; omega
            exact (rat_abs_le_two_pow_encRat _).trans
              (by exact_mod_cast Nat.pow_le_pow_right (by omega) (h1.trans (h2.trans h3)))
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hs)]; simp
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]; simp
      have ht_bd : ∀ s : ℕ, |p.2.2.2.1.getD s 0| ≤ ((2 ^ L : ℕ) : ℚ) := by
        intro s
        by_cases hs : s < p.2.2.2.1.length
        · rw [List.getD_eq_getElem _ _ hs]
          have h1 := length_le_encList_of_mem encRat (List.getElem_mem hs)
          have h2 : (encRatRow p.2.2.2.1).length ≤ L := by
            have := length_le_encPair_left encRatRow (encPair (encList encNat) encNat) p.2.2.2
            have := length_le_encPair_right encRatMat
              (encPair encRatRow (encPair (encList encNat) encNat)) p.2.2
            have := length_le_encPair_right encUnary
              (encPair encRatMat (encPair encRatRow (encPair (encList encNat) encNat))) p.2
            have := length_le_encPair_right encUnary
              (encPair encUnary (encPair encRatMat
                (encPair encRatRow (encPair (encList encNat) encNat)))) p
            dsimp only [L, encIn] at *; omega
          exact (rat_abs_le_two_pow_encRat _).trans
            (by exact_mod_cast Nat.pow_le_pow_right (by omega) (h1.trans h2))
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hs)]; simp
      have hrad_bd : ∀ j : ℕ, p.2.2.2.2.1.getD j 0 ≤ 2 ^ L := by
        intro j
        by_cases hj : j < p.2.2.2.2.1.length
        · rw [List.getD_eq_getElem _ _ hj]
          have h1 := length_le_encList_of_mem encNat (List.getElem_mem hj)
          have h2 : (encList encNat p.2.2.2.2.1).length ≤ L := by
            have := length_le_encPair_left (encList encNat) encNat p.2.2.2.2
            have := length_le_encPair_right encRatRow (encPair (encList encNat) encNat) p.2.2.2
            have := length_le_encPair_right encRatMat
              (encPair encRatRow (encPair (encList encNat) encNat)) p.2.2
            have := length_le_encPair_right encUnary
              (encPair encRatMat (encPair encRatRow (encPair (encList encNat) encNat))) p.2
            have := length_le_encPair_right encUnary
              (encPair encUnary (encPair encRatMat
                (encPair encRatRow (encPair (encList encNat) encNat)))) p
            dsimp only [L, encIn] at *; omega
          exact le_of_lt ((nat_lt_two_pow_encNat _).trans_le
            (Nat.pow_le_pow_right (by omega) (h1.trans h2)))
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp
      set s := p.1 - 1 - step
      set rj := p.2.2.2.2.1.getD (s - p.2.1) 0
      set M := (2 ^ (2 * L + 4)) ^ consumed.length
      have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by positivity)
      have hrem'_le : st.1 / (2 * rj + 1) ≤ p.2.2.2.2.2 :=
        (Nat.div_le_self _ _).trans hrem_le
      refine ⟨hrem'_le, by simp [hlen], fun v hv ↦ ?_⟩
      simp only [List.length_append, List.length_singleton]
      rcases mem_of_mem_set_ep hv with hv_old | rfl
      · have h1 := hv_bd v hv_old
        have hpow : M ≤ (2 ^ (2 * L + 4)) ^ (consumed.length + 1) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
        exact h1.trans hpow
      · -- Bound `|zs|`.
        set shift := ratListSum ((List.range p.1).map fun u ↦
          if decide (s < u) then
            (p.2.2.1.getD u []).getD s 0 * ((st.2.getD u 0 : ℤ) : ℚ)
          else 0)
        have hshift_le : |shift| ≤ ((p.1 * 2 ^ L * M : ℕ) : ℚ) := by
          dsimp only [shift]
          rw [ratListSum_eq_sum]
          have hsum_abs : |(((List.range p.1).map fun u ↦
                if decide (s < u) then
                  (p.2.2.1.getD u []).getD s 0 * ((st.2.getD u 0 : ℤ) : ℚ)
                else 0).sum)| ≤
              ((p.1 : ℕ) : ℚ) * (((2 ^ L : ℕ) : ℚ) * (M : ℚ)) := by
            have hgen : ∀ l : List ℕ,
                |(l.map fun u ↦
                  if decide (s < u) then
                    (p.2.2.1.getD u []).getD s 0 * ((st.2.getD u 0 : ℤ) : ℚ)
                  else 0).sum| ≤ (l.length : ℚ) * (((2 ^ L : ℕ) : ℚ) * (M : ℚ)) := by
              intro l
              induction l with
              | nil => simp
              | cons u tl ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                  Nat.cast_one]
                have hterm : |if decide (s < u) then
                    (p.2.2.1.getD u []).getD s 0 * ((st.2.getD u 0 : ℤ) : ℚ)
                    else 0| ≤ ((2 ^ L : ℕ) : ℚ) * (M : ℚ) := by
                  split_ifs
                  · rw [abs_mul]
                    have hz_u : |((st.2.getD u 0 : ℤ) : ℚ)| ≤ (M : ℚ) := by
                      have hnat : (st.2.getD u 0).natAbs ≤ M := by
                        by_cases hu : u < st.2.length
                        · rw [List.getD_eq_getElem _ _ hu]; exact hv_bd _ (List.getElem_mem hu)
                        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hu)]; simp
                      have hZ : |st.2.getD u 0| ≤ (M : ℤ) := by
                        rw [← Int.natCast_natAbs]; exact_mod_cast hnat
                      exact_mod_cast hZ
                    exact mul_le_mul (hmu_bd u s) hz_u (abs_nonneg _) (by positivity)
                  · rw [abs_zero]; positivity
                have htri := abs_add_le
                  (if decide (s < u) then
                    (p.2.2.1.getD u []).getD s 0 * ((st.2.getD u 0 : ℤ) : ℚ) else 0)
                  ((tl.map fun u' ↦
                    if decide (s < u') then
                      (p.2.2.1.getD u' []).getD s 0 * ((st.2.getD u' 0 : ℤ) : ℚ) else 0).sum)
                linarith
            simpa [List.length_range] using hgen (List.range p.1)
          push_cast at hsum_abs ⊢; linarith
        have hround := abs_ratRound_le (p.2.2.2.1.getD s 0 - shift)
        have hdig_lt : st.1 % (2 * rj + 1) < 2 * rj + 1 := Nat.mod_lt _ (by omega)
        have hrj_le : rj ≤ 2 ^ L := hrad_bd (s - p.2.1)
        have hdiff_dr : |((st.1 % (2 * rj + 1) : ℕ) : ℚ) - (rj : ℚ)| ≤ ((2 ^ L : ℕ) : ℚ) := by
          rw [abs_le]
          have h1 : ((st.1 % (2 * rj + 1) : ℕ) : ℚ) ≤ 2 * (rj : ℚ) := by
            exact_mod_cast (by omega : st.1 % (2 * rj + 1) ≤ 2 * rj)
          have h2 : (rj : ℚ) ≤ ((2 ^ L : ℕ) : ℚ) := by exact_mod_cast hrj_le
          constructor <;> linarith
        have hcenter_le : |p.2.2.2.1.getD s 0 - shift| ≤
            ((2 ^ L : ℕ) : ℚ) + ((p.1 * 2 ^ L * M : ℕ) : ℚ) := by
          have := abs_sub (p.2.2.2.1.getD s 0) shift
          linarith [ht_bd s, hshift_le]
        have hzs_Q : |((ratRound (p.2.2.2.1.getD s 0 - shift) +
              ((st.1 % (2 * rj + 1) : ℕ) : ℤ) - (rj : ℤ) : ℤ) : ℚ)| ≤
            ((2 ^ (2 * L + 4) * M : ℕ) : ℚ) := by
          have heq : ((ratRound (p.2.2.2.1.getD s 0 - shift) +
                ((st.1 % (2 * rj + 1) : ℕ) : ℤ) - (rj : ℤ) : ℤ) : ℚ) =
              (ratRound (p.2.2.2.1.getD s 0 - shift) : ℚ) +
                (((st.1 % (2 * rj + 1) : ℕ) : ℚ) - (rj : ℚ)) := by
            simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]; ring
          rw [heq]
          have htri := abs_add_le (ratRound (p.2.2.2.1.getD s 0 - shift) : ℚ)
            (((st.1 % (2 * rj + 1) : ℕ) : ℚ) - (rj : ℚ))
          have hnat_bd : 2 ^ L + 1 + 2 ^ L + p.1 * 2 ^ L * M ≤ 2 ^ (2 * L + 4) * M := by
            have hn2 : p.1 ≤ 2 ^ L := hn_le.trans (le_of_lt (Nat.lt_two_pow_self))
            have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
            have h1 : p.1 * 2 ^ L ≤ 2 ^ (2 * L) := by
              calc p.1 * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hn2
                _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
            have h2 : 2 ^ L + 1 + 2 ^ L ≤ 3 * 2 ^ (2 * L) := by
              have : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have h3 : 2 ^ (2 * L + 4) = 16 * 2 ^ (2 * L) := by
              rw [pow_add]; norm_num; ring
            rw [h3]
            have h4 : 3 * 2 ^ (2 * L) ≤ 3 * 2 ^ (2 * L) * M := Nat.le_mul_of_pos_right _ hM_pos
            have h5 : p.1 * 2 ^ L * M ≤ 2 ^ (2 * L) * M := Nat.mul_le_mul_right M h1
            nlinarith
          have hnat_Q : ((2 ^ L : ℕ) : ℚ) + 1 + ((2 ^ L : ℕ) : ℚ) + ((p.1 * 2 ^ L * M : ℕ) : ℚ) ≤
              ((2 ^ (2 * L + 4) * M : ℕ) : ℚ) := by exact_mod_cast hnat_bd
          linarith
        have hzs_nat : (ratRound (p.2.2.2.1.getD s 0 - shift) +
            ((st.1 % (2 * rj + 1) : ℕ) : ℤ) - (rj : ℤ)).natAbs ≤ 2 ^ (2 * L + 4) * M := by
          have hZ : |ratRound (p.2.2.2.1.getD s 0 - shift) +
              ((st.1 % (2 * rj + 1) : ℕ) : ℤ) - (rj : ℤ)| ≤ ((2 ^ (2 * L + 4) * M : ℕ) : ℤ) := by
            exact_mod_cast hzs_Q
          rw [← Int.natCast_natAbs] at hZ; exact_mod_cast hZ
        exact hzs_nat.trans_eq (by dsimp only [M]; rw [← pow_succ']) )
    (size := fun p : ℕ × ℕ × List (List ℚ) × List ℚ × List ℕ × ℕ ↦
      30 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 30 3 fun _ ↦ le_rfl)
    (fun p consumed st hpre hinv ↦ by
      set L := (encIn p).length
      obtain ⟨hrem_le, hlen, hv_bd⟩ := hinv
      have hn_le : p.1 ≤ L := by
        have := length_le_encPair_left encUnary
          (encPair encUnary (encPair encRatMat
            (encPair encRatRow (encPair (encList encNat) encNat)))) p
        simpa [L, encIn, encUnary_apply] using this
      have hk_le : consumed.length ≤ L := by
        obtain ⟨rest, hcat⟩ := hpre
        have hlen' := congrArg List.length hcat
        simp only [List.length_append, List.length_range] at hlen'; omega
      have hrem_enc : (encNat st.1).length ≤ L := by
        have h1 : (encNat st.1).length ≤ (encNat p.2.2.2.2.2).length := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hrem_le
        have h2 : (encNat p.2.2.2.2.2).length ≤ L := by
          have := length_le_encPair_right (encList encNat) encNat p.2.2.2.2
          have := length_le_encPair_right encRatRow (encPair (encList encNat) encNat) p.2.2.2
          have := length_le_encPair_right encRatMat
            (encPair encRatRow (encPair (encList encNat) encNat)) p.2.2
          have := length_le_encPair_right encUnary
            (encPair encRatMat (encPair encRatRow (encPair (encList encNat) encNat))) p.2
          have := length_le_encPair_right encUnary
            (encPair encUnary (encPair encRatMat
              (encPair encRatRow (encPair (encList encNat) encNat)))) p
          dsimp only [L, encIn] at *; omega
        exact h1.trans h2
      have hz_enc : (encIntRow st.2).length ≤ L * (2 * ((2 * L + 4) * L + 2) + 1) := by
        refine (length_encList_le_of_forall_ep encIntBin st.2 ((2 * L + 4) * L + 2)
          fun v hv ↦ ?_).trans ?_
        · have h1 := hv_bd v hv
          have hpow : (2 ^ (2 * L + 4)) ^ consumed.length < 2 ^ ((2 * L + 4) * L + 1) := by
            rw [← pow_mul]
            exact Nat.pow_lt_pow_right (by omega)
              (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hk_le))
          exact length_encIntBin_le_of_natAbs_lt (h1.trans_lt hpow)
        · rw [hlen]; exact Nat.mul_le_mul_right _ hn_le
      rw [length_encPair]
      nlinarith)).1
  exact (snd encNat encIntRow).comp hfold

/-- `projNormSqList` is computable in polynomial time. -/
theorem projNormSqList_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ ↦
        projNormSqList p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encRatRow (encPair encRatMat encIntRow))))
      encRat := by
  let encP := encPair encUnary (encPair encUnary (encPair encRatRow (encPair encRatMat encIntRow)))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ ↦ p.1)
      encP encUnary := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ ↦ p.2.1)
      encP encUnary := (fst _ _).comp (snd _ _)
  have hlam : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ ↦ p.2.2.1)
      encP encRatRow := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hmu : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ ↦ p.2.2.2.1)
      encP encRatMat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hz : ComputableInPolyTime (fun p : ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ ↦ p.2.2.2.2)
      encP encIntRow := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  let encPJ := encPair encP encUnary
  have hp_j := fst encP encUnary
  have hj := snd encP encUnary
  have hr := unary_add' (hst.comp hp_j) hj
  have hinnerBody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ) × ℕ) × ℕ ↦
        if decide (q.1.1.2.1 + q.1.2 < q.2) then
          (q.1.1.2.2.2.1.getD q.2 []).getD (q.1.1.2.1 + q.1.2) 0 *
            ((q.1.1.2.2.2.2.getD q.2 0 : ℤ) : ℚ)
        else 0)
      (encPair encPJ encUnary) encRat :=
    (unary_lt' (hr.comp (fst encPJ encUnary)) (snd encPJ encUnary)).ite'
      (rat_mul'
        (listGetDWithInput
          (listGetDWithInput (hmu.comp (hp_j.comp (fst encPJ encUnary)))
            (snd encPJ encUnary) ([] : List ℚ))
          (hr.comp (fst encPJ encUnary)) (0 : ℚ))
        (rat_intCast.comp
          (listGetDWithInput (hz.comp (hp_j.comp (fst encPJ encUnary)))
            (snd encPJ encUnary) (0 : ℤ))))
      (const (0 : ℚ))
  have hinner : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℚ × List (List ℚ) × List ℤ) × ℕ ↦
        (List.range p.1.1).map fun u ↦
          if decide (p.1.2.1 + p.2 < u) then
            (p.1.2.2.2.1.getD u []).getD (p.1.2.1 + p.2) 0 * ((p.1.2.2.2.2.getD u 0 : ℤ) : ℚ)
          else 0)
      encPJ encRatRow :=
    mapWithInput (unary_range' (hn.comp hp_j)) hinnerBody
  have hc := rat_add'
    (rat_intCast.comp (listGetDWithInput (hz.comp hp_j) hr (0 : ℤ)))
    (ratListSum_poly.comp hinner)
  have hterm := rat_mul' (rat_mul' hc hc) (listGetDWithInput (hlam.comp hp_j) hr (0 : ℚ))
  exact ratListSum_poly.comp (mapWithInput (unary_range' (unary_sub' hn hst)) hterm)

/-- `isSuffixNonzero` is computable in polynomial time. -/
theorem isSuffixNonzero_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ ↦ isSuffixNonzero p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encIntRow)) encBool := by
  let encP := encPair encUnary (encPair encUnary encIntRow)
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ ↦ p.1) encP encUnary := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hz : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ ↦ p.2.2) encP encIntRow :=
    (snd _ _).comp (snd _ _)
  have hidx := unary_add' (hst.comp (fst encP encUnary)) (snd encP encUnary)
  have hval := listGetDWithInput (hz.comp (fst encP encUnary)) hidx (0 : ℤ)
  have hne : ComputableInPolyTime (fun q : (ℕ × ℕ × List ℤ) × ℕ ↦
      decide ((q.1.2.2.getD (q.1.2.1 + q.2) 0) ≠ 0)) (encPair encP encUnary) encBool :=
    (bool_or' (intBin_lt' hval (const (0 : ℤ))) (intBin_lt' (const (0 : ℤ)) hval)).of_enc_eq
      fun q ↦ congrArg encBool <| by
        change decide (q.1.2.2.getD (q.1.2.1 + q.2) 0 ≠ 0) =
          (decide (q.1.2.2.getD (q.1.2.1 + q.2) 0 < 0) ||
            decide (0 < q.1.2.2.getD (q.1.2.1 + q.2) 0))
        set z := q.1.2.2.getD (q.1.2.1 + q.2) 0
        rcases lt_trichotomy z 0 with h | h | h
        · simp [h, ne_of_lt h]
        · simp [h]
        · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
  exact anyWithInput (unary_range' (unary_sub' hn hst)) hne

/-- `singleOneList` is computable in polynomial time. -/
theorem singleOneList_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ singleOneList p.1 p.2)
      (encPair encUnary encUnary) encIntRow := by
  let encP := encPair encUnary encUnary
  exact mapWithInput (unary_range' (fst encUnary encUnary))
    ((unary_beq (snd encP encUnary) ((snd encUnary encUnary).comp (fst encP encUnary))).ite'
      (const (1 : ℤ)) (const (0 : ℤ)))

/-- `sphereEnumStep` is computable in polynomial time. -/
theorem sphereEnumStep_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℚ × List (List ℚ) × List ℕ) × (ℕ × (ℚ × List ℤ)) ↦
        sphereEnumStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encRatRow
        (encPair encRatMat (encList encNat)))))
        (encPair encNat (encPair encRat encIntRow)))
      (encPair encRat encIntRow) := by
  let encPar := encPair encUnary (encPair encUnary (encPair encRatRow
    (encPair encRatMat (encList encNat))))
  let encP := encPair encPar (encPair encNat (encPair encRat encIntRow))
  have hpar := fst encPar (encPair encNat (encPair encRat encIntRow))
  have hstep := snd encPar (encPair encNat (encPair encRat encIntRow))
  have hn := (fst encUnary _).comp hpar
  have hst := ((fst encUnary _).comp (snd encUnary _)).comp hpar
  have hlam := ((fst encRatRow _).comp ((snd encUnary _).comp (snd encUnary _))).comp hpar
  have hmu := ((fst encRatMat _).comp ((snd encRatRow _).comp
    ((snd encUnary _).comp (snd encUnary _)))).comp hpar
  have hrad := ((snd encRatMat _).comp ((snd encRatRow _).comp
    ((snd encUnary _).comp (snd encUnary _)))).comp hpar
  have hidx := (fst encNat (encPair encRat encIntRow)).comp hstep
  have hacc := (snd encNat (encPair encRat encIntRow)).comp hstep
  have hzeros := ComputableInPolyTime.replicate (encA := encRat) hn
    (const (encOut := encRat) (0 : ℚ))
  have hz := decodeMixedRadix_poly.comp
    (hn.prod (hst.prod (hmu.prod (hzeros.prod (hrad.prod hidx)))))
  have hnz := isSuffixNonzero_poly.comp (hn.prod (hst.prod hz))
  have hv := projNormSqList_poly.comp (hn.prod (hst.prod (hlam.prod (hmu.prod hz))))
  have hlt := rat_lt' hv ((fst encRat encIntRow).comp hacc)
  exact hnz.ite' (hlt.ite' (hv.prod hz) hacc) hacc

end EnumPolyCerts

section SphereEnumIndexFold

attribute [local irreducible] encRat encIntBin encNat encUnary encBool

/-- Input encoding `(n, m, start, B)` for `sphereEnumShortest`. -/
abbrev encSphereEnumIn : (ℕ × ℕ × ℕ × List (List ℤ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encIntMat))

/-- Read-only enumeration parameters carried through `IndexFold`. -/
private abbrev SphereEnumParams := ℕ × ℕ × List ℚ × List (List ℚ) × List ℕ

private abbrev encSphereEnumParams : SphereEnumParams ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encRatRow (encPair encRatMat (encList encNat))))

private abbrev SphereEnumFoldState := SphereEnumParams × (ℚ × List ℤ)

private abbrev encSphereEnumFoldState : SphereEnumFoldState ↪ List Bool :=
  encPair encSphereEnumParams (encPair encRat encIntRow)

private def sphereEnumFoldBody (q : ℕ × SphereEnumFoldState) : SphereEnumFoldState :=
  (q.2.1, sphereEnumStep q.2.1.1 q.2.1.2.1 q.2.1.2.2.1 q.2.1.2.2.2.1 q.2.1.2.2.2.2 (q.1, q.2.2))

private def sphereEnumParamsOf (p : ℕ × ℕ × ℕ × List (List ℤ)) : SphereEnumParams :=
  let B₀ := normIntMat p.1 p.2.1 p.2.2.2
  let G := gsList p.1 p.2.1 B₀
  let lamSq := gsNormSqList p.1 p.2.1 G
  let mu := gsMuList p.1 p.2.1 B₀ G
  let Rsq := lamSq.getD p.2.2.1 0
  (p.1, p.2.2.1, lamSq, mu, sphereRadList p.1 p.2.2.1 lamSq Rsq)

/-- Enumeration box cardinality `sphereBoxCount` for input `(n, m, start, B)`. -/
@[expose] def sphereEnumCountOf (p : ℕ × ℕ × ℕ × List (List ℤ)) : ℕ :=
  let B₀ := normIntMat p.1 p.2.1 p.2.2.2
  let lamSq := gsNormSqList p.1 p.2.1 (gsList p.1 p.2.1 B₀)
  sphereBoxCount (sphereRadList p.1 p.2.2.1 lamSq (lamSq.getD p.2.2.1 0))

/-- Formula for `sphereEnumCountOf` in terms of `sphereBoxCount` and `sphereRadList`. -/
theorem sphereEnumCountOf_eq (p : ℕ × ℕ × ℕ × List (List ℤ)) :
    let B₀ := normIntMat p.1 p.2.1 p.2.2.2
    let lamSq := gsNormSqList p.1 p.2.1 (gsList p.1 p.2.1 B₀)
    sphereEnumCountOf p =
      sphereBoxCount (sphereRadList p.1 p.2.2.1 lamSq (lamSq.getD p.2.2.1 0)) := rfl

private def sphereEnumInitOf (p : ℕ × ℕ × ℕ × List (List ℤ)) : SphereEnumFoldState :=
  let par := sphereEnumParamsOf p
  (par, (par.2.2.1.getD p.2.2.1 0, singleOneList p.1 p.2.2.1))

private theorem sphereEnumParamsOf_poly :
    ComputableInPolyTime sphereEnumParamsOf encSphereEnumIn encSphereEnumParams := by
  unfold sphereEnumParamsOf
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ p.1)
      encSphereEnumIn encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ p.2.1)
      encSphereEnumIn encUnary := (fst _ _).comp (snd _ _)
  have hst : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ p.2.2.1)
      encSphereEnumIn encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ p.2.2.2)
      encSphereEnumIn encIntMat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hB₀ := normIntMat_poly.comp (hn.prod (hm.prod hB))
  have hG := gsList_poly.comp (hn.prod (hm.prod hB₀))
  have hlam := gsNormSqList_poly.comp (hn.prod (hm.prod hG))
  have hmu := gsMuList_poly.comp (hn.prod (hm.prod (hB₀.prod hG)))
  have hR := listGetDWithInput hlam hst (0 : ℚ)
  have hrad := sphereRadList_poly.comp (hn.prod (hst.prod (hlam.prod hR)))
  exact hn.prod (hst.prod (hlam.prod (hmu.prod hrad)))

private theorem sphereEnumCountOf_poly :
    ComputableInPolyTime sphereEnumCountOf encSphereEnumIn encNat :=
  sphereBoxCount_poly.comp
    ((snd encRatMat _).comp ((snd encRatRow _).comp ((snd encUnary _).comp
      ((snd encUnary _).comp sphereEnumParamsOf_poly))))

private theorem sphereEnumInitOf_poly :
    ComputableInPolyTime sphereEnumInitOf encSphereEnumIn encSphereEnumFoldState := by
  unfold sphereEnumInitOf
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ p.1)
      encSphereEnumIn encUnary := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ p.2.2.1)
      encSphereEnumIn encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hlam := (fst encRatRow _).comp ((snd encUnary _).comp
    ((snd encUnary _).comp sphereEnumParamsOf_poly))
  have hR := listGetDWithInput hlam hst (0 : ℚ)
  have hs1 := singleOneList_poly.comp (hn.prod hst)
  exact sphereEnumParamsOf_poly.prod (hR.prod hs1)

private theorem sphereEnumFoldBody_poly :
    ComputableInPolyTime sphereEnumFoldBody
      (encPair encNat encSphereEnumFoldState) encSphereEnumFoldState := by
  unfold sphereEnumFoldBody
  let encQ := encPair encNat encSphereEnumFoldState
  have hidx : ComputableInPolyTime (fun q : ℕ × SphereEnumFoldState ↦ q.1) encQ encNat := fst _ _
  have hpar : ComputableInPolyTime (fun q : ℕ × SphereEnumFoldState ↦ q.2.1)
      encQ encSphereEnumParams := (fst _ _).comp (snd _ _)
  have hacc : ComputableInPolyTime (fun q : ℕ × SphereEnumFoldState ↦ q.2.2)
      encQ (encPair encRat encIntRow) := (snd _ _).comp (snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : ℕ × SphereEnumFoldState ↦
        sphereEnumStep q.2.1.1 q.2.1.2.1 q.2.1.2.2.1 q.2.1.2.2.2.1 q.2.1.2.2.2.2 (q.1, q.2.2))
      encQ (encPair encRat encIntRow) :=
    (sphereEnumStep_poly.comp (hpar.prod (hidx.prod hacc))).of_enc_eq
      fun _ ↦ congrArg (encPair encRat encIntRow) rfl
  exact (hpar.prod hstep).of_enc_eq fun _ ↦ congrArg encSphereEnumFoldState rfl

private lemma indexFold_sphereEnumFoldBody (par : SphereEnumParams) (init : ℚ × List ℤ) (j : ℕ) :
    (IndexFold.run sphereEnumFoldBody j (par, init)).2 =
      (par, (IndexFold.run (sphereEnumStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2)
        j init).2) := by
  induction j with
  | zero => simp [IndexFold.run_zero]
  | succ j ih =>
    rw [IndexFold.run_succ, IndexFold.run_succ]
    set r1 := IndexFold.run sphereEnumFoldBody j (par, init)
    set r2 := IndexFold.run (sphereEnumStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2)
      j init
    have h1 : r1.1 = j := IndexFold.run_index _ _ _
    have h2 : r2.1 = j := IndexFold.run_index _ _ _
    change sphereEnumFoldBody r1 =
      (par, sphereEnumStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 r2)
    rcases r1 with ⟨i1, p1, a1⟩
    rcases r2 with ⟨i2, a2⟩
    dsimp only at h1 h2 ih
    subst h1; subst h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ih
    rfl

/-- Streaming `IndexFold` native Turing-machine certificate for `sphereEnumShortest`. -/
noncomputable def sphereEnumShortestCertificate :
    NativeCertificate
      (fun p : ℕ × ℕ × ℕ × List (List ℤ) ↦ sphereEnumShortest p.1 p.2.1 p.2.2.1 p.2.2.2)
      encSphereEnumIn encIntRow :=
  let cFold := IndexFold.certificate
    (NativeCertificate.ofPolyTime sphereEnumCountOf_poly)
    (NativeCertificate.ofPolyTime sphereEnumInitOf_poly)
    (NativeCertificate.ofPolyTime sphereEnumFoldBody_poly)
  ((NativeCertificate.ofPolyTime
      ((snd encRat encIntRow).comp ((snd encSphereEnumParams _).comp
        (snd encNat encSphereEnumFoldState)))).comp cFold).congr fun p ↦ by
    change ((IndexFold.run sphereEnumFoldBody (sphereEnumCountOf p) (sphereEnumInitOf p)).2.2.2) = _
    rw [sphereEnumShortest_eq]
    unfold sphereEnumInitOf sphereEnumCountOf sphereEnumParamsOf
    rw [indexFold_sphereEnumFoldBody]

/-- **Factored-time and polynomial-space bound for `sphereEnumShortestCertificate`**: runs in
time `(sphereEnumCountOf p + 1) * poly(I)` and space `poly(I)`. -/
theorem sphereEnumShortestCertificate_factorTimePolySpace :
    sphereEnumShortestCertificate.FactorTimePolySpace (fun p ↦ sphereEnumCountOf p + 1) := by
  -- Bound intermediate accumulator bit-size: at step `j ≤ count p`, the accumulator is either the
  -- initial `(Rsq, singleOneList)` or `(projNormSqList ... z, z)` for some `idx < j ≤ count p`.
  have hcand_poly : ComputableInPolyTime
      (fun q : SphereEnumParams × ℕ ↦
        let z := decodeMixedRadix q.1.1 q.1.2.1 q.1.2.2.2.1 (List.replicate q.1.1 0)
          q.1.2.2.2.2 q.2
        (projNormSqList q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 z, z))
      (encPair encSphereEnumParams encNat) (encPair encRat encIntRow) := by
    have hpar := fst encSphereEnumParams encNat
    have hidx := snd encSphereEnumParams encNat
    have hn := (fst encUnary _).comp hpar
    have hst := ((fst encUnary _).comp (snd encUnary _)).comp hpar
    have hlam := ((fst encRatRow _).comp ((snd encUnary _).comp (snd encUnary _))).comp hpar
    have hmu := ((fst encRatMat _).comp ((snd encRatRow _).comp
      ((snd encUnary _).comp (snd encUnary _)))).comp hpar
    have hrad := ((snd encRatMat _).comp ((snd encRatRow _).comp
      ((snd encUnary _).comp (snd encUnary _)))).comp hpar
    have hzeros := ComputableInPolyTime.replicate (encA := encRat) hn
      (const (encOut := encRat) (0 : ℚ))
    have hz := decodeMixedRadix_poly.comp
      (hn.prod (hst.prod (hmu.prod (hzeros.prod (hrad.prod hidx)))))
    have hv := projNormSqList_poly.comp (hn.prod (hst.prod (hlam.prod (hmu.prod hz))))
    exact hv.prod hz
  obtain ⟨Cc, dc, hcand_len⟩ :=
    (NativeCertificate.polyBounded_length_of_space
      (NativeCertificate.ofPolyTime_isPolynomial hcand_poly).2).exists_le
  have hBpar_pb : PolyBounded (fun p ↦ (encSphereEnumIn p).length)
      (fun p ↦ (encSphereEnumParams (sphereEnumParamsOf p)).length) :=
    NativeCertificate.polyBounded_length_of_space
      (NativeCertificate.ofPolyTime_isPolynomial sphereEnumParamsOf_poly).2
  have hBcnt_pb : PolyBounded (fun p ↦ (encSphereEnumIn p).length)
      (fun p ↦ (encNat (sphereEnumCountOf p)).length) :=
    NativeCertificate.polyBounded_length_of_space
      (NativeCertificate.ofPolyTime_isPolynomial sphereEnumCountOf_poly).2
  have hBinit_pb : PolyBounded (fun p ↦ (encSphereEnumIn p).length)
      (fun p ↦ (encSphereEnumFoldState (sphereEnumInitOf p)).length) :=
    NativeCertificate.polyBounded_length_of_space
      (NativeCertificate.ofPolyTime_isPolynomial sphereEnumInitOf_poly).2
  let Bbound (p : ℕ × ℕ × ℕ × List (List ℤ)) : ℕ :=
    (encSphereEnumFoldState (sphereEnumInitOf p)).length +
      2 * (encSphereEnumParams (sphereEnumParamsOf p)).length + 1 +
      Cc * (2 * (encSphereEnumParams (sphereEnumParamsOf p)).length + 1 +
        (encNat (sphereEnumCountOf p)).length + 1) ^ dc
  have hBbound_pb : PolyBounded (fun p ↦ (encSphereEnumIn p).length) Bbound := by
    refine hBinit_pb.add (((PolyBounded.const 2).mul hBpar_pb).add (.const 1)) |>.add ?_
    exact (PolyBounded.const Cc).mul
      (((((PolyBounded.const 2).mul hBpar_pb).add (.const 1)).add hBcnt_pb).add (.const 1)
        |>.pow dc)
  have hb_all : ∀ p j, j ≤ sphereEnumCountOf p →
      (encSphereEnumFoldState
        (IndexFold.run sphereEnumFoldBody j (sphereEnumInitOf p)).2).length ≤ Bbound p := by
    intro p j hj
    induction j with
    | zero =>
      rw [IndexFold.run_zero]
      dsimp only [Bbound]; omega
    | succ j ih =>
      rw [IndexFold.run_succ]
      change (encSphereEnumFoldState
        (sphereEnumFoldBody ((IndexFold.run sphereEnumFoldBody j (sphereEnumInitOf p)).1,
          (IndexFold.run sphereEnumFoldBody j (sphereEnumInitOf p)).2))).length ≤ Bbound p
      rw [IndexFold.run_index]
      set st := (IndexFold.run sphereEnumFoldBody j (sphereEnumInitOf p)).2
      have hfst : st.1 = sphereEnumParamsOf p := by
        dsimp only [st]; unfold sphereEnumInitOf; rw [indexFold_sphereEnumFoldBody]
      unfold sphereEnumFoldBody
      dsimp only
      rcases sphereEnumStep_eq_or_cand st.1.1 st.1.2.1 st.1.2.2.1 st.1.2.2.2.1 st.1.2.2.2.2
          (j, st.2) with hkeep | hupd
      · rw [hkeep]; exact ih (by omega)
      · rw [hupd, hfst, length_encPair]
        have hlen_j : (encNat j).length ≤ (encNat (sphereEnumCountOf p)).length := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (by omega)
        have hcand := hcand_len (sphereEnumParamsOf p, j)
        rw [length_encPair (enc₁ := encSphereEnumParams)] at hcand
        dsimp only at hcand
        have hpow : (2 * (encSphereEnumParams (sphereEnumParamsOf p)).length + 1 +
            (encNat j).length + 1) ^ dc ≤
            (2 * (encSphereEnumParams (sphereEnumParamsOf p)).length + 1 +
              (encNat (sphereEnumCountOf p)).length + 1) ^ dc :=
          Nat.pow_le_pow_left (by omega) dc
        have hmul := Nat.mul_le_mul_left Cc hpow
        dsimp only [Bbound]
        omega
  have hfold_ftp := IndexFold.certificate_factorTimePolySpace
    (cn := NativeCertificate.ofPolyTime sphereEnumCountOf_poly)
    (ci := NativeCertificate.ofPolyTime sphereEnumInitOf_poly)
    (cb := NativeCertificate.ofPolyTime sphereEnumFoldBody_poly)
    (Kbody := fun _ ↦ 1) (K := fun _ ↦ 1) (B := Bbound)
    (NativeCertificate.ofPolyTime_isPolynomial sphereEnumCountOf_poly)
    (NativeCertificate.ofPolyTime_isPolynomial sphereEnumInitOf_poly)
    (NativeCertificate.FactorTimePolySpace.ofPolyTime sphereEnumFoldBody_poly)
    (fun _ ↦ le_rfl) hBbound_pb (fun _ _ _ ↦ le_rfl) hb_all
  have hfold_clean :
      (IndexFold.certificate (NativeCertificate.ofPolyTime sphereEnumCountOf_poly)
        (NativeCertificate.ofPolyTime sphereEnumInitOf_poly)
        (NativeCertificate.ofPolyTime sphereEnumFoldBody_poly)).FactorTimePolySpace
        (fun p ↦ sphereEnumCountOf p + 1) :=
    hfold_ftp.mono fun p ↦ by simp
  unfold sphereEnumShortestCertificate
  exact (hfold_clean.comp_ofPolyTime (fun _ ↦ by omega)
    ((snd encRat encIntRow).comp ((snd encSphereEnumParams _).comp
      (snd encNat encSphereEnumFoldState)))).congr _

end SphereEnumIndexFold

end Papers.arxiv_2409_03681
