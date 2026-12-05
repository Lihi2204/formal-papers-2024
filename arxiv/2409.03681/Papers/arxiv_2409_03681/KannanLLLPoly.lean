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

public import Papers.arxiv_2409_03681.KannanLLLCore
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Papers.arxiv_2409_03681.EllipsoidPoly
import Papers.arxiv_2409_03681.IntEqAffineHull
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Tape Turing Machine Certificates for LLL, Babai, and Sublattice
Normalization

Certifies `ComputableInPolyTime` for all list-level lattice basis reduction primitives defined in
`KannanLLLCore.lean`:

* `ratRound_poly`, `ratDotList_poly`, `normIntMat_poly`, `listMaxEntryBits_poly`
* `gsList_poly`
* `lllListFrom_poly`
* `babaiResidualList_poly`
* `normalizeSubLattice_poly` (with unary ambient dimension `n` and binary box bound `B_box`)

## Main results

* `Papers.arxiv_2409_03681.ratRound_poly`
* `Papers.arxiv_2409_03681.ratDotList_poly`
* `Papers.arxiv_2409_03681.gsList_poly`
* `Papers.arxiv_2409_03681.lllListFrom_poly`
* `Papers.arxiv_2409_03681.babaiResidualList_poly`
* `Papers.arxiv_2409_03681.normalizeSubLattice_poly`
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

section KannanLLLPolyCerts

attribute [local irreducible] encRat encIntBin encNat encUnary
  Cslib.LinearAlgebra.RatTable.enc
  Cslib.LinearAlgebra.LinearSystemInput.enc
  Cslib.LinearAlgebra.LinearSolveResult.enc

open scoped Cslib.LinearAlgebra.RatTable
  Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

/-! ### Encoding-size helpers for bit-guarded integer rows and matrices -/

private lemma length_encList_le_of_forall_kl {α : Type} (encA : α ↪ List Bool)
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

private lemma list_length_le_encList_kl {α : Type} (encA : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList encA l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons hd tl ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private lemma map_intCast_rat_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℤ}
    (hf : ComputableInPolyTime f encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x ↦ (f x).map (Int.cast : ℤ → ℚ)) encIn (encList encRat) :=
  (ComputableInPolyTime.map rat_intCast).comp hf

private lemma length_encIntBin_le_of_rowWithinBits {cap : ℕ} {row : List ℤ}
    (h : rowWithinBits cap row = true) {z : ℤ} (hz : z ∈ row) :
    (encIntBin z).length ≤ cap + 1 := by
  have hall := List.all_eq_true.mp h z hz
  have hsz : z.natAbs.size ≤ cap := of_decide_eq_true hall
  rw [length_encIntBin]
  omega

private lemma length_encList_intBin_of_rowWithinBits {cap : ℕ} {row : List ℤ}
    (h : rowWithinBits cap row = true) :
    (encList encIntBin row).length ≤ row.length * (2 * cap + 3) := by
  have h1 := length_encList_le_of_forall_kl encIntBin row (cap + 1)
    (fun z hz ↦ length_encIntBin_le_of_rowWithinBits h hz)
  simpa [show 2 * (cap + 1) + 1 = 2 * cap + 3 by omega] using h1

private lemma length_encList_intRows_le {B : List (List ℤ)} {M : ℕ}
    (hM : ∀ r ∈ B, (encList encIntBin r).length ≤ M) :
    (encList (encList encIntBin) B).length ≤ B.length * (2 * M + 1) :=
  length_encList_le_of_forall_kl (encList encIntBin) B M hM

private lemma flatten_eq_foldl_kl {α : Type*} (ls : List (List α)) :
    ls.flatten = ls.foldl (· ++ ·) [] := by
  suffices ∀ acc : List α, acc ++ ls.flatten = ls.foldl (· ++ ·) acc by
    simpa using this []
  induction ls with
  | nil => intro acc; simp
  | cons hd tl ih => intro acc; simp [List.foldl_cons, ← ih, List.append_assoc]

private lemma listFlatten_intBin_kl_poly :
    ComputableInPolyTime (List.flatten : List (List ℤ) → List ℤ)
      (encList (encList encIntBin)) (encList encIntBin) := by
  have hfold := (foldlWith_spec
    (encP := encBool) (encA := encList encIntBin) (encB := encList encIntBin)
    (par := fun _ : List (List ℤ) ↦ false) (list := fun l ↦ l) (init := fun _ ↦ ([] : List ℤ))
    (step := fun _ acc r ↦ acc ++ r)
    (const false) id' (const [])
    (listAppend' ((snd encBool (encList encIntBin)).comp (fst _ _)) (snd _ _))
    (fun _ consumed acc ↦
      (encList encIntBin acc).length ≤ (encList (encList encIntBin) consumed).length)
    (fun _ ↦ by simp [encList_nil])
    (fun _ consumed state value _ hinv ↦ by
      rw [encList_append, List.length_append, encList_append, List.length_append,
        encList_cons, encList_nil, List.append_nil, length_frame]
      omega)
    (size := fun l ↦ (encList (encList encIntBin) l).length)
    PolyBounded.self
    (fun l consumed state hpre hinv ↦ by
      obtain ⟨rest, rfl⟩ := hpre
      have hle : (encList (encList encIntBin) consumed).length ≤
          (encList (encList encIntBin) (consumed ++ rest)).length := by
        rw [encList_append, List.length_append]; omega
      exact hinv.trans hle)).1
  exact hfold.of_enc_eq fun ls ↦ congrArg (encList encIntBin) (flatten_eq_foldl_kl ls)

private lemma intBin_natAbs_size_kl_poly :
    ComputableInPolyTime (fun z : ℤ ↦ z.natAbs.size) encIntBin encUnary :=
  ((encoding_length encNat).comp intBin_natAbs).of_enc_eq fun z ↦
    congrArg encUnary (by simp [encNat_apply, Nat.size_eq_bits_len])

private lemma foldl_max_unary_kl_poly :
    ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max 1) (encList encUnary) encUnary :=
  (foldlWith_spec
    (encP := encBool) (encA := encUnary) (encB := encUnary)
    (par := fun _ : List ℕ ↦ false) (list := fun l ↦ l) (init := fun _ ↦ 1)
    (step := fun _ acc x ↦ max acc x)
    (const false) id' (const 1)
    (unary_max' ((snd encBool encUnary).comp (fst _ _)) (snd _ _))
    (fun l _ acc ↦ acc ≤ (encList encUnary l).length + 1)
    (fun _ ↦ by omega)
    (fun l consumed state value hpre hinv ↦ by
      have hmem : value ∈ l := by
        obtain ⟨rest, rfl⟩ := hpre; simp
      have hval : value ≤ (encList encUnary l).length := by
        have h := length_le_encList_of_mem encUnary hmem
        simpa [encUnary_apply] using h
      exact max_le hinv (by omega))
    (size := fun l ↦ (encList encUnary l).length + 1)
    (PolyBounded.self.add (PolyBounded.const 1))
    (fun l _ state _ hinv ↦ by simpa [encUnary_apply] using hinv)).1

private lemma intDotList_kl_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ intDotList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encIntBin := by
  let encP := encPair encUnary (encPair (encList encIntBin) (encList encIntBin))
  have hm : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.1) encP encUnary := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.1) encP (encList encIntBin) :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ p.2.2) encP (encList encIntBin) :=
    (snd _ _).comp (snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℤ × List ℤ ↦
        (List.range p.1).map fun k ↦ p.2.1.getD k 0 * p.2.2.getD k 0)
      encP (encList encIntBin) :=
    mapWithInput (unary_range' hm)
      (intBin_mul'
        (listGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ))
        (listGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℤ)))
  exact intBin_sum.comp hmap

/-! ### Certificates for `ratRound`, `ratDotList`, `normIntMat`, `listMaxEntryBits`, and guards -/

/-- `ratRound` is computable in polynomial time. -/
theorem ratRound_poly : ComputableInPolyTime ratRound encRat encIntBin := by
  have hnum : ComputableInPolyTime (fun q : ℚ ↦ q.num) encRat encIntBin := rat_num
  have hden : ComputableInPolyTime (fun q : ℚ ↦ (q.den : ℤ)) encRat encIntBin :=
    intBin_natCast.comp rat_den
  exact intBin_ediv'
    (intBin_add' (intBin_mul' (const (2 : ℤ)) hnum) hden)
    (intBin_mul' (const (2 : ℤ)) hden)

/-- `ratDotList` is computable in polynomial time. -/
theorem ratDotList_poly :
    ComputableInPolyTime (fun p : ℕ × List ℚ × List ℚ ↦ ratDotList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encRat) (encList encRat))) encRat := by
  let encP := encPair encUnary (encPair (encList encRat) (encList encRat))
  have hm : ComputableInPolyTime (fun p : ℕ × List ℚ × List ℚ ↦ p.1) encP encUnary := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List ℚ × List ℚ ↦ p.2.1) encP (encList encRat) :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : ℕ × List ℚ × List ℚ ↦ p.2.2) encP (encList encRat) :=
    (snd _ _).comp (snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℚ × List ℚ ↦
        (List.range p.1).map fun k ↦ p.2.1.getD k 0 * p.2.2.getD k 0)
      encP (encList encRat) :=
    mapWithInput (unary_range' hm)
      (rat_mul'
        (listGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℚ))
        (listGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) (0 : ℚ)))
  exact ratListSum_poly.comp hmap

private lemma normIntMat_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ normIntMat p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList (encList encIntBin))))
      (encList (encList encIntBin)) := by
  let encP := encPair encUnary (encPair encUnary (encList (encList encIntBin)))
  let encPi := encPair encP encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.1) encP encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.2) encP
      (encList (encList encIntBin)) := (snd _ _).comp (snd _ _)
  refine mapWithInput (unary_range' hn) ?_
  refine mapWithInput (unary_range' (hm.comp (fst encP encUnary))) ?_
  have hrow := listGetDWithInput
    ((hB.comp (fst encP encUnary)).comp (fst encPi encUnary))
    ((snd encP encUnary).comp (fst encPi encUnary)) ([] : List ℤ)
  exact listGetDWithInput hrow (snd encPi encUnary) (0 : ℤ)

private lemma listMaxEntryBits_poly :
    ComputableInPolyTime listMaxEntryBits (encList (encList encIntBin)) encUnary := by
  exact foldl_max_unary_kl_poly.comp
    (mapWithInput listFlatten_intBin_kl_poly (intBin_natAbs_size_kl_poly.comp (snd _ _)))

private lemma rowWithinBits_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ ↦ rowWithinBits p.1 p.2)
      (encPair encUnary (encList encIntBin)) encBool := by
  let encP := encPair encUnary (encList encIntBin)
  exact allWithInput (snd encUnary (encList encIntBin))
    (unary_le' (intBin_natAbs_size_kl_poly.comp (snd encP encIntBin))
      ((fst encUnary (encList encIntBin)).comp (fst encP encIntBin)))

private lemma matWithinBits_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) ↦ matWithinBits p.1 p.2)
      (encPair encUnary (encList (encList encIntBin))) encBool := by
  let encP := encPair encUnary (encList (encList encIntBin))
  exact allWithInput (snd encUnary (encList (encList encIntBin)))
    (rowWithinBits_poly.comp
      (((fst encUnary (encList (encList encIntBin))).comp (fst encP (encList encIntBin))).prod
        (snd encP (encList encIntBin))))

/-! ### Certificates for `gsRowList` and `gsList` -/

private lemma replicate_zero_rat_kl_poly :
    ComputableInPolyTime (fun n : ℕ ↦ List.replicate n (0 : ℚ)) encUnary (encList encRat) := by
  have hmap : ComputableInPolyTime (fun n : ℕ ↦ (List.range n).map fun _ ↦ (0 : ℚ))
      encUnary (encList encRat) :=
    mapWithInput (unary_range' id') (const (0 : ℚ))
  exact hmap.of_enc_eq fun n ↦ congrArg (encList encRat) (by simp [List.map_const'])

private lemma gsRowList_poly :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ gsRowList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encIntBin))) encUnary) (encList encRat) := by
  let encMB := encPair encUnary (encList (encList encIntBin))
  let encP := encPair encMB encUnary
  have hm : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hB : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ p.1.2) encP
      (encList (encList encIntBin)) := (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ ↦ p.2) encP encUnary :=
    snd _ _
  -- Build the `j × j` Gram `RatTable` and RHS `r`.
  have hGrows : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × ℕ ↦
        (List.range p.2).map fun a ↦
          (List.range p.2).map fun b ↦
            (intDotList p.1.1 (p.1.2.getD a []) (p.1.2.getD b []) : ℚ))
      encP (encList (encList encRat)) := by
    refine mapWithInput (unary_range' hj) ?_
    let encPa := encPair encP encUnary
    refine mapWithInput (unary_range' (hj.comp (fst encP encUnary))) ?_
    have hm' := (hm.comp (fst encP encUnary)).comp (fst encPa encUnary)
    have hB' := (hB.comp (fst encP encUnary)).comp (fst encPa encUnary)
    have ha' := (snd encP encUnary).comp (fst encPa encUnary)
    have hb' := snd encPa encUnary
    have hdot := intDotList_kl_poly.comp
      (hm'.prod ((listGetDWithInput hB' ha' ([] : List ℤ)).prod
        (listGetDWithInput hB' hb' ([] : List ℤ))))
    exact rat_intCast.comp hdot
  have hG : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × ℕ ↦
        (⟨p.2, p.2, (List.range p.2).map fun a ↦
          (List.range p.2).map fun b ↦
            (intDotList p.1.1 (p.1.2.getD a []) (p.1.2.getD b []) : ℚ)⟩ : RatTable))
      encP RatTable.enc :=
    RatTable.enc_mk_polyTime hj hj hGrows
  have hr : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × ℕ ↦
        (List.range p.2).map fun a ↦
          (intDotList p.1.1 (p.1.2.getD a []) (p.1.2.getD p.2 []) : ℚ))
      encP (encList encRat) := by
    refine mapWithInput (unary_range' hj) ?_
    have hm' := hm.comp (fst encP encUnary)
    have hB' := hB.comp (fst encP encUnary)
    have hj' := hj.comp (fst encP encUnary)
    have ha' := snd encP encUnary
    have hdot := intDotList_kl_poly.comp
      (hm'.prod ((listGetDWithInput hB' ha' ([] : List ℤ)).prod
        (listGetDWithInput hB' hj' ([] : List ℤ))))
    exact rat_intCast.comp hdot
  have hc : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × ℕ ↦
        (ratSolve ⟨⟨p.2, p.2, (List.range p.2).map fun a ↦
            (List.range p.2).map fun b ↦
              (intDotList p.1.1 (p.1.2.getD a []) (p.1.2.getD b []) : ℚ)⟩,
          (List.range p.2).map fun a ↦
            (intDotList p.1.1 (p.1.2.getD a []) (p.1.2.getD p.2 []) : ℚ)⟩).solution.getD
          (List.replicate p.2 (0 : ℚ)))
      encP (encList encRat) :=
    optionGetDWithInput
      (LinearSolveResult.enc_solution_polyTime
        (ratSolve_computableInPolyTime.comp (LinearSystemInput.enc_mk_polyTime hG hr)))
      (replicate_zero_rat_kl_poly.comp hj)
  refine mapWithInput (unary_range' hm) ?_
  let encPk := encPair encP encUnary
  have hB' := hB.comp (fst encP encUnary)
  have hj' := hj.comp (fst encP encUnary)
  have hc' := hc.comp (fst encP encUnary)
  have hk' := snd encP encUnary
  have hbj : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℤ)) × ℕ) × ℕ ↦ ((q.1.1.2.getD q.1.2 []).getD q.2 0 : ℚ))
      encPk encRat :=
    rat_intCast.comp (listGetDWithInput (listGetDWithInput hB' hj' ([] : List ℤ)) hk' (0 : ℤ))
  have hterms : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℤ)) × ℕ) × ℕ ↦
        (List.range q.1.2).map fun a ↦
          ((ratSolve ⟨⟨q.1.2, q.1.2, (List.range q.1.2).map fun a' ↦
              (List.range q.1.2).map fun b' ↦
                (intDotList q.1.1.1 (q.1.1.2.getD a' []) (q.1.1.2.getD b' []) : ℚ)⟩,
            (List.range q.1.2).map fun a' ↦
              (intDotList q.1.1.1 (q.1.1.2.getD a' []) (q.1.1.2.getD q.1.2 []) : ℚ)⟩).solution.getD
            (List.replicate q.1.2 (0 : ℚ))).getD a 0 * ((q.1.1.2.getD a []).getD q.2 0 : ℚ))
      encPk (encList encRat) := by
    refine mapWithInput (unary_range' hj') ?_
    have hca := listGetDWithInput (hc'.comp (fst encPk encUnary)) (snd encPk encUnary) (0 : ℚ)
    have hba := rat_intCast.comp
      (listGetDWithInput
        (listGetDWithInput (hB'.comp (fst encPk encUnary)) (snd encPk encUnary) ([] : List ℤ))
        (hk'.comp (fst encPk encUnary)) (0 : ℤ))
    exact rat_mul' hca hba
  exact rat_sub' hbj (ratListSum_poly.comp hterms)

/-- `gsList` is computable in polynomial time. -/
theorem gsList_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ gsList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList (encList encIntBin))))
      (encList (encList encRat)) := by
  let encP := encPair encUnary (encPair encUnary (encList (encList encIntBin)))
  exact mapWith gsRowList_poly
    (snd encUnary (encPair encUnary (encList (encList encIntBin))))
    (unary_range' (fst _ _))

/-! ### Certificates for `reduceRowStep` and `reduceRowList` -/

private lemma reduceRowStep_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ) × ℕ ↦
        reduceRowStep p.1.1 p.1.2.1 p.1.2.2.1 p.2.1 p.1.2.2.2 p.2.2)
      (encPair (encPair encUnary (encPair encUnary (encPair (encList (encList encRat)) encUnary)))
        (encPair (encList (encList encIntBin)) encUnary))
      (encList (encList encIntBin)) := by
  let encPar := encPair encUnary (encPair encUnary (encPair (encList (encList encRat)) encUnary))
  let encSt := encPair (encList (encList encIntBin)) encUnary
  let encIn := encPair encPar encSt
  have hm := (fst encUnary _).comp (fst encPar encSt)
  have hcap := ((fst encUnary _).comp (snd encUnary _)).comp (fst encPar encSt)
  have hG := ((fst (encList (encList encRat)) _).comp ((snd encUnary _).comp (snd encUnary _))).comp
    (fst encPar encSt)
  have hk := ((snd (encList (encList encRat)) _).comp ((snd encUnary _).comp (snd encUnary _))).comp
    (fst encPar encSt)
  have hB := (fst (encList (encList encIntBin)) encUnary).comp (snd encPar encSt)
  have hj := (snd (encList (encList encIntBin)) encUnary).comp (snd encPar encSt)
  have hgj := listGetDWithInput hG hj ([] : List ℚ)
  have hbk := listGetDWithInput hB hk ([] : List ℤ)
  have hbj := listGetDWithInput hB hj ([] : List ℤ)
  have hdenom := ratDotList_poly.comp (hm.prod (hgj.prod hgj))
  have hbkQ := map_intCast_rat_poly hbk
  have hnum := ratDotList_poly.comp (hm.prod (hgj.prod hbkQ))
  have hμ := (rat_eq' hdenom (const (0 : ℚ))).ite' (const (0 : ℚ)) (rat_div' hnum hdenom)
  have hr := ratRound_poly.comp hμ
  have hbk' : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ) × ℕ ↦
        (List.range p.1.1).map fun c ↦
          (p.2.1.getD p.1.2.2.2 []).getD c 0 -
            ratRound (if decide (ratDotList p.1.1 (p.1.2.2.1.getD p.2.2 [])
                (p.1.2.2.1.getD p.2.2 []) = 0)
              then 0
              else ratDotList p.1.1 (p.1.2.2.1.getD p.2.2 [])
                ((p.2.1.getD p.1.2.2.2 []).map (Int.cast : ℤ → ℚ)) /
                ratDotList p.1.1 (p.1.2.2.1.getD p.2.2 []) (p.1.2.2.1.getD p.2.2 [])) *
            (p.2.1.getD p.2.2 []).getD c 0)
      encIn (encList encIntBin) :=
    mapWithInput (unary_range' hm)
      (intBin_sub'
        (listGetDWithInput (hbk.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))
        (intBin_mul' (hr.comp (fst encIn encUnary))
          (listGetDWithInput (hbj.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))))
  exact (rowWithinBits_poly.comp (hcap.prod hbk')).ite'
    (listSetWithInput (encList encIntBin) hB hk hbk') hB

private lemma reduceRowStep_size_inv (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (k j M : ℕ) (hM : m * (2 * cap + 3) ≤ M)
    (hrows : ∀ r ∈ B, (encList encIntBin r).length ≤ M) :
    (reduceRowStep m cap G B k j).length = B.length ∧
    ∀ r ∈ reduceRowStep m cap G B k j, (encList encIntBin r).length ≤ M := by
  obtain ⟨hlen, hmem⟩ := reduceRowStep_shape_and_guard m cap G B k j
  refine ⟨hlen, fun r hr ↦ (hmem r hr).elim (hrows r) fun ⟨hrlen, hguard⟩ ↦ ?_⟩
  have hbd := length_encList_intBin_of_rowWithinBits hguard
  rw [hrlen] at hbd; exact hbd.trans hM

private lemma reduceRowList_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦
        reduceRowList p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList (encList encRat))
        (encPair (encList (encList encIntBin)) encUnary))))
      (encList (encList encIntBin)) := by
  let encIn := encPair encUnary (encPair encUnary (encPair (encList (encList encRat))
    (encPair (encList (encList encIntBin)) encUnary)))
  let encPar := encPair encUnary (encPair encUnary (encPair (encList (encList encRat)) encUnary))
  let encMat := encList (encList encIntBin)
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ p.1)
      encIn encUnary := fst _ _
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ p.2.1)
      encIn encUnary := (fst _ _).comp (snd _ _)
  have hG : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ p.2.2.1)
      encIn (encList (encList encRat)) := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ p.2.2.2.1)
      encIn encMat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ p.2.2.2.2)
      encIn encUnary := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hpar : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2.2))
      encIn encPar := hm.prod (hcap.prod (hG.prod hk))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ)) × ℕ ↦
        reduceRowStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.2 q.1.1.2.2.2 (q.1.1.2.2.2 - 1 - q.2))
      (encPair (encPair encPar encMat) encUnary) encMat := by
    let encQ := encPair (encPair encPar encMat) encUnary
    have hqpar : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ)) × ℕ ↦ q.1.1) encQ encPar :=
      (fst encPar encMat).comp (fst _ encUnary)
    have hqacc : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ)) × ℕ ↦ q.1.2) encQ encMat :=
      (snd encPar encMat).comp (fst _ encUnary)
    have hqk : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ)) × ℕ ↦ q.1.1.2.2.2) encQ encUnary :=
      ((snd (encList (encList encRat)) encUnary).comp
        ((snd encUnary _).comp (snd encUnary _))).comp hqpar
    have hqt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × List (List ℚ) × ℕ) × List (List ℤ)) × ℕ ↦ q.2) encQ encUnary :=
      snd (encPair encPar encMat) encUnary
    have hj := unary_sub' (unary_sub' hqk (const 1)) hqt
    exact (reduceRowStep_poly.comp (hqpar.prod (hqacc.prod hj))).of_enc_eq fun _ ↦
      congrArg encMat rfl
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℚ) × List (List ℤ) × ℕ ↦ List.range p.2.2.2.2)
      encIn (encList encUnary) := unary_range' hk
  have hfold := (foldlWith_spec
    (encP := encPar) (encA := encUnary) (encB := encMat)
    (par := fun p ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2.2))
    (list := fun p ↦ List.range p.2.2.2.2)
    (init := fun p ↦ p.2.2.2.1)
    (step := fun par acc t ↦
      reduceRowStep par.1 par.2.1 par.2.2.1 acc par.2.2.2 (par.2.2.2 - 1 - t))
    hpar hrange hB hstep
    (fun p _ acc ↦
      acc.length = p.2.2.2.1.length ∧
      ∀ r ∈ acc, (encList encIntBin r).length ≤
        max (encMat p.2.2.2.1).length (p.1 * (2 * p.2.1 + 3)))
    (fun p ↦ ⟨rfl, fun r hr ↦ (length_le_encList_of_mem (encList encIntBin) hr).trans
      (le_max_left _ _)⟩)
    (fun p _ acc t _ ⟨hlen, hrows⟩ ↦ by
      obtain ⟨h1, h2⟩ := reduceRowStep_size_inv p.1 p.2.1 p.2.2.1 acc p.2.2.2.2 (p.2.2.2.2 - 1 - t)
        (max (encMat p.2.2.2.1).length (p.1 * (2 * p.2.1 + 3))) (le_max_right _ _) hrows
      exact ⟨h1.trans hlen, h2⟩)
    (size := fun p ↦
      let L := (encIn p).length
      L * (2 * (L + L * (2 * L + 3)) + 1))
    (by
      have hs : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) :=
        PolyBounded.self
      exact hs.mul ((PolyBounded.const 2).mul
        (hs.add (hs.mul ((PolyBounded.const 2).mul hs |>.add (PolyBounded.const 3)))) |>.add
        (PolyBounded.const 1)))
    (fun p _ acc _ ⟨hlen, hrows⟩ ↦ by
      have hL_B : (encMat p.2.2.2.1).length ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encMat encUnary p.2.2.2
        have h2 := length_le_encPair_right (encList (encList encRat)) (encPair encMat encUnary)
          p.2.2
        have h3 := length_le_encPair_right encUnary
          (encPair (encList (encList encRat)) (encPair encMat encUnary)) p.2
        have h4 := length_le_encPair_right encUnary
          (encPair encUnary (encPair (encList (encList encRat)) (encPair encMat encUnary))) p
        dsimp only [encIn, encMat] at *; omega
      have hL_m : p.1 ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encUnary
          (encPair encUnary (encPair (encList (encList encRat)) (encPair encMat encUnary))) p
        dsimp only [encIn, encMat] at *; simpa [encUnary_apply] using h1
      have hL_cap : p.2.1 ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encUnary
          (encPair (encList (encList encRat)) (encPair encMat encUnary)) p.2
        have h2 := length_le_encPair_right encUnary
          (encPair encUnary (encPair (encList (encList encRat)) (encPair encMat encUnary))) p
        have h1' : p.2.1 ≤ (encPair encUnary
            (encPair (encList (encList encRat)) (encPair encMat encUnary)) p.2).length := by
          simpa [encUnary_apply] using h1
        dsimp only [encIn, encMat] at *; omega
      have hBlen : p.2.2.2.1.length ≤ (encIn p).length :=
        (list_length_le_encList_kl (encList encIntBin) p.2.2.2.1).trans hL_B
      have hmax_le : max (encMat p.2.2.2.1).length (p.1 * (2 * p.2.1 + 3)) ≤
          (encIn p).length + (encIn p).length * (2 * (encIn p).length + 3) :=
        max_le (by omega) (Nat.mul_le_mul hL_m (by omega) |>.trans (Nat.le_add_left _ _))
      have hacc_le := length_encList_intRows_le (B := acc)
        (M := (encIn p).length + (encIn p).length * (2 * (encIn p).length + 3))
        (fun r hr ↦ (hrows r hr).trans hmax_le)
      rw [hlen] at hacc_le
      exact hacc_le.trans (Nat.mul_le_mul_right _ hBlen))).1
  exact hfold.of_enc_eq fun _ ↦ congrArg encMat rfl

/-! ### Certificates for `lllStepFrom`, caps, budget, and `lllListFrom` -/

private lemma lllStepFrom_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × List (List ℤ) × ℕ ↦
        lllStepFrom p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        (encPair (encList (encList encIntBin)) encUnary))
      (encPair (encList (encList encIntBin)) encUnary) := by
  let encPar := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  let encMat := encList (encList encIntBin)
  let encSt := encPair encMat encUnary
  let encIn := encPair encPar encSt
  have hn := (fst encUnary _).comp (fst encPar encSt)
  have hm := ((fst encUnary _).comp (snd encUnary _)).comp (fst encPar encSt)
  have hstart := ((fst encUnary _).comp ((snd encUnary _).comp (snd encUnary _))).comp
    (fst encPar encSt)
  have houtCap := ((fst encUnary encUnary).comp
    ((snd encUnary _).comp ((snd encUnary _).comp (snd encUnary _)))).comp (fst encPar encSt)
  have hinCap := ((snd encUnary encUnary).comp
    ((snd encUnary _).comp ((snd encUnary _).comp (snd encUnary _)))).comp (fst encPar encSt)
  have hst := snd encPar encSt
  have hB := (fst encMat encUnary).comp hst
  have hk := (snd encMat encUnary).comp hst
  have hG := gsList_poly.comp (hn.prod (hm.prod hB))
  have hB₁ := reduceRowList_poly.comp (hm.prod (hinCap.prod (hG.prod (hB.prod hk))))
  have hkm1 := unary_sub' hk (const 1)
  have hgkm1 := listGetDWithInput hG hkm1 ([] : List ℚ)
  have hgk := listGetDWithInput hG hk ([] : List ℚ)
  have hnkm1 := ratDotList_poly.comp (hm.prod (hgkm1.prod hgkm1))
  have hnk := ratDotList_poly.comp (hm.prod (hgk.prod hgk))
  have hb1k := listGetDWithInput hB₁ hk ([] : List ℤ)
  have hb1kQ := map_intCast_rat_poly hb1k
  have hnum := ratDotList_poly.comp (hm.prod (hgkm1.prod hb1kQ))
  have hμ := (rat_eq' hnkm1 (const (0 : ℚ))).ite' (const (0 : ℚ)) (rat_div' hnum hnkm1)
  have hlov := rat_le' (rat_mul' (const ((3 : ℚ) / 4)) hnkm1)
    (rat_add' hnk (rat_mul' (rat_mul' hμ hμ) hnkm1))
  have hB₂ := listSetWithInput (encList encIntBin)
    (listSetWithInput (encList encIntBin) hB₁ hkm1 hb1k) hk
    (listGetDWithInput hB₁ hkm1 ([] : List ℤ))
  have hcand := (unary_lt' hstart hk).ite'
    (hlov.ite' (hB₁.prod (unary_add' hk (const 1))) (hB₂.prod hkm1))
    (hB₁.prod (unary_add' hk (const 1)))
  have hcand1 := (fst encMat encUnary).comp hcand
  have hguard := matWithinBits_poly.comp (houtCap.prod hcand1)
  exact (unary_lt' hk hn).ite' (hguard.ite' hcand hst) hst

private lemma lllOutCap_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ lllOutCap p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList (encList encIntBin)))) encUnary := by
  let encMat := encList (encList encIntBin)
  let encP := encPair encUnary (encPair encUnary encMat)
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.1) encP encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.2) encP encMat :=
    (snd _ _).comp (snd _ _)
  have hL := listMaxEntryBits_poly.comp hB
  exact unary_add'
    (unary_add' (unary_add' hn (const 1))
      (unary_mul' (unary_add' (unary_mul' hn hn) hn)
        (unary_add' (unary_add' hm (unary_mul' (const 2) hL)) (const 1))))
    (const 2)

private lemma lllInCap_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ lllInCap p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList (encList encIntBin)))) encUnary := by
  let encP := encPair encUnary (encPair encUnary (encList (encList encIntBin)))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.1) encP encUnary := fst _ _
  exact unary_add'
    (unary_mul' (unary_add' (unary_mul' (const 2) hn) (const 2))
      (unary_add' lllOutCap_poly (const 2)))
    (const 2)

private lemma lllBudget_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ lllBudget p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList (encList encIntBin)))) encUnary := by
  let encMat := encList (encList encIntBin)
  let encP := encPair encUnary (encPair encUnary encMat)
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.1) encP encUnary := fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.1) encP encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) ↦ p.2.2) encP encMat :=
    (snd _ _).comp (snd _ _)
  have hL := listMaxEntryBits_poly.comp hB
  have hlogM := unary_add' (unary_add' hm (unary_mul' (const 2) hL)) (const 1)
  exact unary_add' hn
    (unary_mul' (const 2)
      (unary_add' (unary_mul' (unary_mul' (unary_mul' (const 3) hlogM) hn) hn) (const 2)))

private lemma lllStepFrom_size_inv (n m start outCap inCap : ℕ) (st : List (List ℤ) × ℕ)
    (hlen : st.1.length = n) (hrlen : ∀ r ∈ st.1, r.length = m)
    (hrows : ∀ r ∈ st.1, (encList encIntBin r).length ≤ m * (2 * outCap + 3))
    (hk_le : st.2 ≤ max start n) :
    let st' := lllStepFrom n m start outCap inCap st
    st'.1.length = n ∧ (∀ r ∈ st'.1, r.length = m) ∧
    (∀ r ∈ st'.1, (encList encIntBin r).length ≤ m * (2 * outCap + 3)) ∧
    st'.2 ≤ max start n := by
  obtain ⟨h1, h2, h3, h4⟩ := lllStepFrom_shape_and_guard n m start outCap inCap st hlen hrlen hk_le
  refine ⟨h1, h2, fun r hr ↦ ?_, h4⟩
  rcases h3 with heq | hguard
  · rw [heq] at hr; exact hrows r hr
  · have hwb := List.all_eq_true.mp hguard r hr
    have hbd := length_encList_intBin_of_rowWithinBits hwb
    rwa [h2 r hr] at hbd

private lemma listMaxEntryBits_normIntMat_le (n m : ℕ) (B : List (List ℤ)) :
    listMaxEntryBits (normIntMat n m B) ≤ (encList (encList encIntBin) B).length + 1 := by
  refine listMaxEntryBits_le_of_forall (by omega) fun r hr z hz ↦ ?_
  rcases normIntMat_mem_entry n m B hr hz with rfl | ⟨row, hrow, hzr⟩
  · simp
  · have h1 : z.natAbs.size ≤ (encIntBin z).length := by rw [length_encIntBin]; omega
    have h2 := length_le_encList_of_mem encIntBin hzr
    have h3 := length_le_encList_of_mem (encList encIntBin) hrow
    omega

private lemma listMaxEntryBits_padRow_le (m : ℕ) (t : List ℤ) :
    listMaxEntryBits [(List.range m).map fun k ↦ t.getD k 0] ≤
      (encList encIntBin t).length + 1 := by
  refine listMaxEntryBits_le_of_forall (by omega) fun row hrow z hzr ↦ ?_
  simp only [List.mem_singleton] at hrow; subst hrow
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hzr
  by_cases hk : k < t.length
  · rw [List.getD_eq_getElem _ _ hk]
    have h1 : t[k].natAbs.size ≤ (encIntBin t[k]).length := by
      rw [length_encIntBin]; omega
    have h2 := length_le_encList_of_mem encIntBin (List.getElem_mem hk)
    omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp

private lemma lllListFrom_init_inv (n m start : ℕ) (B : List (List ℤ)) :
    let B₀ := normIntMat n m B
    B₀.length = n ∧ (∀ r ∈ B₀, r.length = m) ∧
    (∀ r ∈ B₀, (encList encIntBin r).length ≤ m * (2 * lllOutCap n m B₀ + 3)) ∧
    start ≤ max start n := by
  obtain ⟨h0len, h0rlen⟩ := normIntMat_dims n m B
  refine ⟨h0len, h0rlen, fun r hr ↦ ?_, le_max_left _ _⟩
  have hwb : rowWithinBits (lllOutCap n m (normIntMat n m B)) r = true := by
    rw [rowWithinBits_iff]
    intro z hz
    have hle_bits : z.natAbs.size ≤ listMaxEntryBits (normIntMat n m B) :=
      size_le_listMaxEntryBits hr hz
    rcases eq_or_ne n 0 with hn0 | hn0
    · subst hn0; exact absurd (List.length_pos_of_mem hr) (by omega)
    · rw [lllOutCap_eq]
      have hpos : 1 ≤ n * n + n := by omega
      have hmul := Nat.mul_le_mul_right (m + 2 * listMaxEntryBits (normIntMat n m B) + 1) hpos
      omega
  have hbd := length_encList_intBin_of_rowWithinBits hwb
  rwa [h0rlen r hr] at hbd

private lemma lllListFrom_size_bound (n m start L : ℕ) (B : List (List ℤ))
    (st : List (List ℤ) × ℕ)
    (hLn : n ≤ L) (hLm : m ≤ L) (hLstart : start ≤ L)
    (hLB : (encList (encList encIntBin) B).length ≤ L)
    (hlen : st.1.length = n)
    (hrows : ∀ r ∈ st.1, (encList encIntBin r).length ≤
      m * (2 * lllOutCap n m (normIntMat n m B) + 3))
    (hk_le : st.2 ≤ max start n) :
    (encPair (encList (encList encIntBin)) encUnary st).length ≤ 113 * (L + 1) ^ 5 := by
  have hb := (listMaxEntryBits_normIntMat_le n m B).trans (by omega : _ ≤ L + 1)
  set M := L + 1
  have hM1 : 1 ≤ M := by omega
  have hnM : n ≤ M := by omega
  have hcap_le : lllOutCap n m (normIntMat n m B) ≤ 12 * M ^ 3 := by
    rw [lllOutCap_eq]
    have h1 : n * n + n ≤ 2 * M ^ 2 := by nlinarith
    have h2 : m + 2 * listMaxEntryBits (normIntMat n m B) + 1 ≤ 4 * M := by omega
    have h3 : (n * n + n) * (m + 2 * listMaxEntryBits (normIntMat n m B) + 1) ≤
        (2 * M ^ 2) * (4 * M) := Nat.mul_le_mul h1 h2
    have hM3 : M ≤ M ^ 3 := Nat.le_self_pow (by omega) M
    have h13 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
    nlinarith
  have hrow_le : m * (2 * lllOutCap n m (normIntMat n m B) + 3) ≤ 27 * M ^ 4 := by
    have h1 : 2 * lllOutCap n m (normIntMat n m B) + 3 ≤ 27 * M ^ 3 := by
      have h13 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    calc m * (2 * lllOutCap n m (normIntMat n m B) + 3)
        ≤ M * (27 * M ^ 3) := Nat.mul_le_mul (by omega) h1
      _ = 27 * M ^ 4 := by ring
  have hmat_le := length_encList_intRows_le (B := st.1) (M := 27 * M ^ 4)
    (fun r hr ↦ (hrows r hr).trans hrow_le)
  rw [hlen] at hmat_le
  have hmat_le' : (encList (encList encIntBin) st.1).length ≤ 55 * M ^ 5 := by
    have h14 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
    have h2 : 2 * (27 * M ^ 4) + 1 ≤ 55 * M ^ 4 := by omega
    calc (encList (encList encIntBin) st.1).length
        ≤ n * (2 * (27 * M ^ 4) + 1) := hmat_le
      _ ≤ M * (55 * M ^ 4) := Nat.mul_le_mul (by omega) h2
      _ = 55 * M ^ 5 := by ring
  rw [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
  have hk' : st.2 ≤ 2 * M := hk_le.trans (max_le (by omega) (by omega))
  have hM5 : M ≤ M ^ 5 := Nat.le_self_pow (by omega) M
  have h15 : 1 ≤ M ^ 5 := Nat.one_le_pow 5 M (by omega)
  omega

private lemma lllListFrom_eq_foldl (n m : ℕ) (B : List (List ℤ)) (start : ℕ) :
    ((List.range (lllBudget n m (normIntMat n m B))).foldl
      (fun st _ ↦ lllStepFrom n m start (lllOutCap n m (normIntMat n m B))
        (lllInCap n m (normIntMat n m B)) st)
      (normIntMat n m B, start)).1 = lllListFrom n m B start := rfl

/-- `lllListFrom` is computable in polynomial time. -/
theorem lllListFrom_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ lllListFrom p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList (encList encIntBin)) encUnary)))
      (encList (encList encIntBin)) := by
  let encMat := encList (encList encIntBin)
  let encIn := encPair encUnary (encPair encUnary (encPair encMat encUnary))
  let encPar := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  let encSt := encPair encMat encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ p.1) encIn encUnary :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ p.2.1) encIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ p.2.2.1) encIn encMat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hstart : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ p.2.2.2) encIn encUnary :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hB₀ : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ normIntMat p.1 p.2.1 p.2.2.1)
      encIn encMat := normIntMat_poly.comp (hn.prod (hm.prod hB))
  have houtCap := lllOutCap_poly.comp (hn.prod (hm.prod hB₀))
  have hinCap := lllInCap_poly.comp (hn.prod (hm.prod hB₀))
  have hfuel := lllBudget_poly.comp (hn.prod (hm.prod hB₀))
  have hpar : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦
        (p.1, p.2.1, p.2.2.2, lllOutCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1),
          lllInCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1)))
      encIn encPar :=
    hn.prod (hm.prod (hstart.prod (houtCap.prod hinCap)))
  have hinit : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ (normIntMat p.1 p.2.1 p.2.2.1, p.2.2.2))
      encIn encSt := hB₀.prod hstart
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ × ℕ × ℕ) × List (List ℤ) × ℕ) × ℕ ↦
        lllStepFrom q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2)
      (encPair (encPair encPar encSt) encUnary) encSt :=
    (lllStepFrom_poly.comp (fst (encPair encPar encSt) encUnary)).of_enc_eq fun _ ↦
      congrArg encSt rfl
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦
        List.range (lllBudget p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1)))
      encIn (encList encUnary) := unary_range' hfuel
  have hfold := (foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encSt)
    (par := fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦
      (p.1, p.2.1, p.2.2.2, lllOutCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1),
        lllInCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1)))
    (list := fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦
      List.range (lllBudget p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1)))
    (init := fun p : ℕ × ℕ × List (List ℤ) × ℕ ↦ (normIntMat p.1 p.2.1 p.2.2.1, p.2.2.2))
    (step := fun par st _ ↦ lllStepFrom par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 st)
    hpar hrange hinit hstep
    (fun p _ st ↦
      st.1.length = p.1 ∧
      (∀ r ∈ st.1, r.length = p.2.1) ∧
      (∀ r ∈ st.1, (encList encIntBin r).length ≤
        p.2.1 * (2 * lllOutCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1) + 3)) ∧
      st.2 ≤ max p.2.2.2 p.1)
    (fun p ↦ lllListFrom_init_inv p.1 p.2.1 p.2.2.2 p.2.2.1)
    (fun p _ st _ _ ⟨hlen, hrlen, hrows, hk_le⟩ ↦
      lllStepFrom_size_inv p.1 p.2.1 p.2.2.2
        (lllOutCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1))
        (lllInCap p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1))
        st hlen hrlen hrows hk_le)
    (size := fun p ↦ 113 * ((encIn p).length + 1) ^ 5)
    (PolyBounded.of_forall_le 113 5 fun _ ↦ le_rfl)
    (fun p _ st _ ⟨hlen, _, hrows, hk_le⟩ ↦ by
      have hLn : p.1 ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encUnary (encPair encUnary (encPair encMat encUnary)) p
        dsimp only [encIn] at *; simpa [encUnary_apply] using h1
      have hLm : p.2.1 ≤ (encIn p).length := by
        have h1 : p.2.1 ≤ (encPair encUnary (encPair encMat encUnary) p.2).length := by
          simpa [encUnary_apply] using length_le_encPair_left encUnary (encPair encMat encUnary) p.2
        have h2 := length_le_encPair_right encUnary (encPair encUnary (encPair encMat encUnary)) p
        dsimp only [encIn] at *; omega
      have hLstart : p.2.2.2 ≤ (encIn p).length := by
        have h1 : p.2.2.2 ≤ (encPair encMat encUnary p.2.2).length := by
          simp [encUnary_apply]
        have h2 := length_le_encPair_right encUnary (encPair encMat encUnary) p.2
        have h3 := length_le_encPair_right encUnary (encPair encUnary (encPair encMat encUnary)) p
        dsimp only [encIn] at *; omega
      have hLB : (encList (encList encIntBin) p.2.2.1).length ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encMat encUnary p.2.2
        have h2 := length_le_encPair_right encUnary (encPair encMat encUnary) p.2
        have h3 := length_le_encPair_right encUnary (encPair encUnary (encPair encMat encUnary)) p
        dsimp only [encIn, encMat] at *; omega
      exact lllListFrom_size_bound p.1 p.2.1 p.2.2.2 (encIn p).length p.2.2.1 st
        hLn hLm hLstart hLB hlen hrows hk_le)).1
  exact ((fst encMat encUnary).comp hfold).of_enc_eq fun p ↦
    congrArg encMat (lllListFrom_eq_foldl p.1 p.2.1 p.2.2.1 p.2.2.2)

/-! ### Certificates for `babaiResidualList` and `normalizeSubLattice` -/

private lemma babaiStep_size_inv (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (r : List ℤ) (j M : ℕ) (hM : m * (2 * cap + 3) ≤ M)
    (hr : (encList encIntBin r).length ≤ M) :
    (encList encIntBin (babaiStep m cap G B r j)).length ≤ M := by
  rcases babaiStep_eq_or_guard m cap G B r j with heq | ⟨hlen, hguard⟩
  · rw [heq]; exact hr
  · have hbd := length_encList_intBin_of_rowWithinBits hguard
    rw [hlen] at hbd; exact hbd.trans hM

private lemma babaiStep_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ × ℕ ↦
        babaiStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encUnary
          (encPair (encList (encList encRat)) (encList (encList encIntBin)))))
        (encPair (encList encIntBin) encUnary))
      (encList encIntBin) := by
  let encPar := encPair encUnary (encPair encUnary
    (encPair (encList (encList encRat)) (encList (encList encIntBin))))
  let encSt := encPair (encList encIntBin) encUnary
  let encIn := encPair encPar encSt
  have hm := (fst encUnary _).comp (fst encPar encSt)
  have hcap := ((fst encUnary _).comp (snd encUnary _)).comp (fst encPar encSt)
  have hG := ((fst (encList (encList encRat)) _).comp ((snd encUnary _).comp (snd encUnary _))).comp
    (fst encPar encSt)
  have hB := ((snd (encList (encList encRat)) _).comp ((snd encUnary _).comp (snd encUnary _))).comp
    (fst encPar encSt)
  have hr := (fst (encList encIntBin) encUnary).comp (snd encPar encSt)
  have hj := (snd (encList encIntBin) encUnary).comp (snd encPar encSt)
  have hgj := listGetDWithInput hG hj ([] : List ℚ)
  have hbj := listGetDWithInput hB hj ([] : List ℤ)
  have hdenom := ratDotList_poly.comp (hm.prod (hgj.prod hgj))
  have hrQ := map_intCast_rat_poly hr
  have hnum := ratDotList_poly.comp (hm.prod (hgj.prod hrQ))
  have hμ := (rat_eq' hdenom (const (0 : ℚ))).ite' (const (0 : ℚ)) (rat_div' hnum hdenom)
  have hc := ratRound_poly.comp hμ
  have hr' : ComputableInPolyTime
      (fun p : (ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ × ℕ ↦
        (List.range p.1.1).map fun k ↦
          p.2.1.getD k 0 -
            ratRound (if decide (ratDotList p.1.1 (p.1.2.2.1.getD p.2.2 [])
                (p.1.2.2.1.getD p.2.2 []) = 0)
              then 0
              else ratDotList p.1.1 (p.1.2.2.1.getD p.2.2 [])
                (p.2.1.map (Int.cast : ℤ → ℚ)) /
                ratDotList p.1.1 (p.1.2.2.1.getD p.2.2 []) (p.1.2.2.1.getD p.2.2 [])) *
            (p.1.2.2.2.getD p.2.2 []).getD k 0)
      encIn (encList encIntBin) :=
    mapWithInput (unary_range' hm)
      (intBin_sub'
        (listGetDWithInput (hr.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))
        (intBin_mul' (hc.comp (fst encIn encUnary))
          (listGetDWithInput (hbj.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))))
  exact (rowWithinBits_poly.comp (hcap.prod hr')).ite' hr' hr

private lemma babaiCap_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ babaiCap p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary
        (encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin))))
      encUnary := by
  let encMat := encList (encList encIntBin)
  let encRow := encList encIntBin
  let encIn := encPair encUnary (encPair encUnary (encPair encMat encRow))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.1) encIn encUnary :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.1) encIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.1) encIn encMat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.2) encIn encRow :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hB₀ := normIntMat_poly.comp (hn.prod (hm.prod hB))
  have ht₀ : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ (List.range p.2.1).map fun k ↦ p.2.2.2.getD k 0)
      encIn encRow :=
    mapWithInput (unary_range' hm)
      (listGetDWithInput (ht.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))
  have hE := unary_max' (lllOutCap_poly.comp (hn.prod (hm.prod hB₀)))
    (unary_add' (unary_add' (listMaxEntryBits_poly.comp (cons' ht₀ (const ([] : List (List ℤ)))))
      hm) (const 2))
  exact unary_add'
    (unary_mul' (unary_add' (unary_mul' (const 2) hn) (const 2)) (unary_add' hE (const 2)))
    (const 2)

private lemma babaiResidualList_size_bound (n m L : ℕ) (B : List (List ℤ)) (t acc : List ℤ)
    (hLn : n ≤ L) (hLm : m ≤ L)
    (hLB : (encList (encList encIntBin) B).length ≤ L)
    (hLt : (encList encIntBin t).length ≤ L)
    (hinv : (encList encIntBin acc).length ≤
      max (encList encIntBin ((List.range m).map fun k ↦ t.getD k 0)).length
        (m * (2 * babaiCap n m B t + 3))) :
    (encList encIntBin acc).length ≤ 80 * (L + 1) ^ 5 := by
  have hb1 := (listMaxEntryBits_normIntMat_le n m B).trans (by omega : _ ≤ L + 1)
  have hb2 := (listMaxEntryBits_padRow_le m t).trans (by omega : _ ≤ L + 1)
  set M := L + 1
  have hM1 : 1 ≤ M := by omega
  have hnM : n ≤ M := by omega
  have ht0_le : (encList encIntBin ((List.range m).map fun k ↦ t.getD k 0)).length ≤ 5 * M ^ 2 := by
    have hwb : rowWithinBits M ((List.range m).map fun k ↦ t.getD k 0) = true := by
      rw [rowWithinBits_iff]
      intro z hz
      have hsz_le : z.natAbs.size ≤
          listMaxEntryBits [(List.range m).map fun k ↦ t.getD k 0] :=
        size_le_listMaxEntryBits (List.mem_singleton_self _) hz
      omega
    have h1 := length_encList_intBin_of_rowWithinBits hwb
    rw [List.length_map, List.length_range] at h1
    calc (encList encIntBin ((List.range m).map fun k ↦ t.getD k 0)).length
        ≤ m * (2 * M + 3) := h1
      _ ≤ M * (5 * M) := Nat.mul_le_mul (by omega) (by omega)
      _ = 5 * M ^ 2 := by ring
  have hcap_le : babaiCap n m B t ≤ 36 * M ^ 4 := by
    rw [babaiCap_eq, lllOutCap_eq]
    have h1 : n * n + n ≤ 2 * M ^ 2 := by nlinarith
    have h2 : m + 2 * listMaxEntryBits (normIntMat n m B) + 1 ≤ 4 * M := by omega
    have h3 : (n * n + n) * (m + 2 * listMaxEntryBits (normIntMat n m B) + 1) ≤
        (2 * M ^ 2) * (4 * M) := Nat.mul_le_mul h1 h2
    have hM3 : M ≤ M ^ 3 := Nat.le_self_pow (by omega) M
    have h13 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
    have hE : max (n + 1 + (n * n + n) *
          (m + 2 * listMaxEntryBits (normIntMat n m B) + 1) + 2)
        (listMaxEntryBits [(List.range m).map fun k ↦ t.getD k 0] + m + 2) ≤ 15 * M ^ 3 :=
      max_le (by nlinarith) (by omega)
    have hmul : (2 * n + 2) * (max (n + 1 + (n * n + n) *
          (m + 2 * listMaxEntryBits (normIntMat n m B) + 1) + 2)
        (listMaxEntryBits [(List.range m).map fun k ↦ t.getD k 0] + m + 2) + 2) ≤
        (2 * M) * (17 * M ^ 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h14 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
    nlinarith
  have hterm2 : m * (2 * babaiCap n m B t + 3) ≤ 75 * M ^ 5 := by
    have h14 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
    calc m * (2 * babaiCap n m B t + 3)
        ≤ M * (75 * M ^ 4) := Nat.mul_le_mul (by omega) (by omega)
      _ = 75 * M ^ 5 := by ring
  have hM25 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by omega)
  exact hinv.trans (max_le (by omega) (by omega))

private lemma babaiResidualList_eq_foldl (n m : ℕ) (B : List (List ℤ)) (t : List ℤ) :
    (List.range n).foldl
      (fun acc s ↦ babaiStep m (babaiCap n m B t) (gsList n m (normIntMat n m B))
        (normIntMat n m B) acc (n - 1 - s))
      ((List.range m).map fun k ↦ t.getD k 0) = babaiResidualList n m B t := rfl

/-- `babaiResidualList` is computable in polynomial time. -/
theorem babaiResidualList_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ babaiResidualList p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary
        (encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin))))
      (encList encIntBin) := by
  let encMat := encList (encList encIntBin)
  let encRow := encList encIntBin
  let encIn := encPair encUnary (encPair encUnary (encPair encMat encRow))
  let encPar := encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList (encList encRat)) encMat)))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.1) encIn encUnary :=
    fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.1) encIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.1) encIn encMat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ p.2.2.2) encIn encRow :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hB₀ := normIntMat_poly.comp (hn.prod (hm.prod hB))
  have ht₀ : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ (List.range p.2.1).map fun k ↦ p.2.2.2.getD k 0)
      encIn encRow :=
    mapWithInput (unary_range' hm)
      (listGetDWithInput (ht.comp (fst encIn encUnary)) (snd encIn encUnary) (0 : ℤ))
  have hG := gsList_poly.comp (hn.prod (hm.prod hB₀))
  have hpar : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦
        (p.1, p.2.1, babaiCap p.1 p.2.1 p.2.2.1 p.2.2.2,
          gsList p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1), normIntMat p.1 p.2.1 p.2.2.1))
      encIn encPar :=
    hn.prod (hm.prod (babaiCap_poly.prod (hG.prod hB₀)))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ) × ℕ ↦
        babaiStep q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2 (q.1.1.1 - 1 - q.2))
      (encPair (encPair encPar encRow) encUnary) encRow := by
    let encQ := encPair (encPair encPar encRow) encUnary
    have hqpar : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ) × ℕ ↦ q.1.1) encQ encPar :=
      (fst encPar encRow).comp (fst _ encUnary)
    have hqacc : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ) × ℕ ↦ q.1.2) encQ encRow :=
      (snd encPar encRow).comp (fst _ encUnary)
    have hqn : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ) × ℕ ↦ q.1.1.1)
        encQ encUnary := (fst encUnary _).comp hqpar
    have hqrest := (snd encUnary _).comp hqpar
    have hqs : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ × List (List ℚ) × List (List ℤ)) × List ℤ) × ℕ ↦ q.2) encQ encUnary :=
      snd (encPair encPar encRow) encUnary
    have hj := unary_sub' (unary_sub' hqn (const 1)) hqs
    exact (babaiStep_poly.comp (hqrest.prod (hqacc.prod hj))).of_enc_eq fun _ ↦
      congrArg encRow rfl
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ List.range p.1)
      encIn (encList encUnary) := unary_range' hn
  have hfold := (foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encRow)
    (par := fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦
      (p.1, p.2.1, babaiCap p.1 p.2.1 p.2.2.1 p.2.2.2,
        gsList p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1), normIntMat p.1 p.2.1 p.2.2.1))
    (list := fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦ List.range p.1)
    (init := fun p : ℕ × ℕ × List (List ℤ) × List ℤ ↦
      (List.range p.2.1).map fun k ↦ p.2.2.2.getD k 0)
    (step := fun par acc s ↦ babaiStep par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 acc (par.1 - 1 -
      s))
    hpar hrange ht₀ hstep
    (fun p _ acc ↦
      (encRow acc).length ≤
        max (encRow ((List.range p.2.1).map fun k ↦ p.2.2.2.getD k 0)).length
          (p.2.1 * (2 * babaiCap p.1 p.2.1 p.2.2.1 p.2.2.2 + 3)))
    (fun _ ↦ le_max_left _ _)
    (fun p _ acc s _ hinv ↦
      babaiStep_size_inv p.2.1 (babaiCap p.1 p.2.1 p.2.2.1 p.2.2.2)
        (gsList p.1 p.2.1 (normIntMat p.1 p.2.1 p.2.2.1)) (normIntMat p.1 p.2.1 p.2.2.1)
        acc (p.1 - 1 - s) _ (le_max_right _ _) hinv)
    (size := fun p ↦ 80 * ((encIn p).length + 1) ^ 5)
    (PolyBounded.of_forall_le 80 5 fun _ ↦ le_rfl)
    (fun p _ acc _ hinv ↦ by
      have hLn : p.1 ≤ (encIn p).length := by
        have h1 := length_le_encPair_left encUnary (encPair encUnary (encPair encMat encRow)) p
        dsimp only [encIn] at *; simpa [encUnary_apply] using h1
      have hLm : p.2.1 ≤ (encIn p).length := by
        have h1 : p.2.1 ≤ (encPair encUnary (encPair encMat encRow) p.2).length := by
          simpa [encUnary_apply] using length_le_encPair_left encUnary (encPair encMat encRow) p.2
        have h2 := length_le_encPair_right encUnary (encPair encUnary (encPair encMat encRow)) p
        dsimp only [encIn] at *; omega
      have hLB : (encList (encList encIntBin) p.2.2.1).length ≤ (encIn p).length := by
        have ha := length_le_encPair_left encMat encRow p.2.2
        have hb := length_le_encPair_right encUnary (encPair encMat encRow) p.2
        have hc := length_le_encPair_right encUnary (encPair encUnary (encPair encMat encRow)) p
        dsimp only [encIn, encMat] at *; omega
      have hLt : (encList encIntBin p.2.2.2).length ≤ (encIn p).length := by
        have ha := length_le_encPair_right encMat encRow p.2.2
        have hb := length_le_encPair_right encUnary (encPair encMat encRow) p.2
        have hc := length_le_encPair_right encUnary (encPair encUnary (encPair encMat encRow)) p
        dsimp only [encIn, encRow] at *; omega
      exact babaiResidualList_size_bound p.1 p.2.1 (encIn p).length p.2.2.1 p.2.2.2 acc
        hLn hLm hLB hLt hinv)).1
  exact hfold.of_enc_eq fun p ↦
    congrArg encRow (babaiResidualList_eq_foldl p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- `normalizeSubLattice` is computable in polynomial time (unary ambient dimension `n`,
binary box bound `B_box`, binary integer vector `x₀`, and binary integer basis matrix `B`). -/
theorem normalizeSubLattice_poly :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ normalizeSubLattice p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary
        (encPair encNat (encPair (encList encIntBin) (encList (encList encIntBin)))))
      (encOption (encPair (encList encIntBin) (encList (encList encIntBin)))) := by
  let encRow := encList encIntBin
  let encMat := encList (encList encIntBin)
  let encIn := encPair encUnary (encPair encNat (encPair encRow encMat))
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ p.1) encIn encUnary :=
    fst _ _
  have hBbox : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ p.2.1) encIn encNat :=
    (fst _ _).comp (snd _ _)
  have hx₀ : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ p.2.2.1) encIn encRow :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ p.2.2.2) encIn encMat :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ p.2.2.2.length)
      encIn encUnary := (ComputableInPolyTime.length encRow).comp hB
  have hB₁ := lllListFrom_poly.comp (hd.prod (hn.prod (hB.prod (const 0))))
  have hG₁ := gsList_poly.comp (hd.prod (hn.prod hB₁))
  have hx₀' := babaiResidualList_poly.comp (hd.prod (hn.prod (hB₁.prod hx₀)))
  have hnBin := unary_to_binary.comp hn
  have h4nBB : ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ 4 * p.1 * p.2.1 * p.2.1) encIn encNat :=
    binary_mul' (binary_mul' (binary_mul' (const 4) hnBin) hBbox) hBbox
  have hthresh : ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ ((4 * p.1 * p.2.1 * p.2.1 : ℕ) : ℚ)) encIn encRat :=
    rat_natCast.comp h4nBB
  -- Certify the `kept` fold with `encPar = (n, d, G₁, thresh)` and state `k ≤ d`.
  let encPar := encPair encUnary (encPair encUnary (encPair (encList (encList encRat)) encRat))
  have hpar := hn.prod (hd.prod (hG₁.prod hthresh))
  have hkeptStep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List (List ℚ) × ℚ) × ℕ) × ℕ ↦
        let idx := q.1.1.2.1 - 1 - q.2
        if decide (q.1.2 = idx + 1) &&
            decide (q.1.1.2.2.2 < ratDotList q.1.1.1 (q.1.1.2.2.1.getD idx [])
              (q.1.1.2.2.1.getD idx []))
        then idx else q.1.2)
      (encPair (encPair encPar encUnary) encUnary) encUnary := by
    let encQ := encPair (encPair encPar encUnary) encUnary
    have hqp := (fst encPar encUnary).comp (fst _ encUnary)
    have hqk := (snd encPar encUnary).comp (fst _ encUnary)
    have hqt := snd (encPair encPar encUnary) encUnary
    have hqn := (fst encUnary _).comp hqp
    have hqd := ((fst encUnary _).comp (snd encUnary _)).comp hqp
    have hqG := ((fst (encList (encList encRat)) encRat).comp
      ((snd encUnary _).comp (snd encUnary _))).comp hqp
    have hqth := ((snd (encList (encList encRat)) encRat).comp
      ((snd encUnary _).comp (snd encUnary _))).comp hqp
    have hidx := unary_sub' (unary_sub' hqd (const 1)) hqt
    have hg := listGetDWithInput hqG hidx ([] : List ℚ)
    have hdot := ratDotList_poly.comp (hqn.prod (hg.prod hg))
    have hc1 := unary_beq hqk (unary_add' hidx (const 1))
    have hc2 := rat_lt' hqth hdot
    exact (bool_and' hc1 hc2).ite' hidx hqk
  have hrange : ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦ List.range p.2.2.2.length)
      encIn (encList encUnary) := unary_range' hd
  have hkept := (foldlWith_spec
    (encP := encPar) (encA := encUnary) (encB := encUnary)
    (par := fun p ↦ (p.1, p.2.2.2.length,
      gsList p.2.2.2.length p.1 (lllListFrom p.2.2.2.length p.1 p.2.2.2 0),
      ((4 * p.1 * p.2.1 * p.2.1 : ℕ) : ℚ)))
    (list := fun p ↦ List.range p.2.2.2.length)
    (init := fun p ↦ p.2.2.2.length)
    (step := fun par k t ↦
      let idx := par.2.1 - 1 - t
      if decide (k = idx + 1) &&
          decide (par.2.2.2 < ratDotList par.1 (par.2.2.1.getD idx []) (par.2.2.1.getD idx []))
      then idx else k)
    hpar hrange hd hkeptStep
    (fun p _ k ↦ k ≤ p.2.2.2.length)
    (fun _ ↦ le_rfl)
    (fun p _ k t _ hinv ↦ by dsimp only; split_ifs <;> omega)
    (size := fun p ↦ (encIn p).length)
    PolyBounded.self
    (fun p _ k _ hinv ↦ by
      have hd_le : p.2.2.2.length ≤ (encIn p).length := by
        have h1 := list_length_le_encList_kl encRow p.2.2.2
        have h2 := length_le_encPair_right encRow encMat p.2.2
        have h3 := length_le_encPair_right encNat (encPair encRow encMat) p.2
        have h4 := length_le_encPair_right encUnary (encPair encNat (encPair encRow encMat)) p
        dsimp only [encIn, encMat, encRow] at *; omega
      simpa [encUnary_apply] using hinv.trans hd_le)).1
  have hB₂ := listTakeWithInput hB₁ hkept
  have hxBound : ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℤ × List (List ℤ) ↦
        ((twoPowUnary p.1 * (p.1 * p.2.1 * p.2.1) : ℕ) : ℤ))
      encIn encIntBin :=
    intBin_natCast.comp
      (binary_mul' (twoPowUnary_poly.comp hn) (binary_mul' (binary_mul' hnBin hBbox) hBbox))
  have hdot := intDotList_kl_poly.comp (hn.prod (hx₀'.prod hx₀'))
  have hcond := intBin_le' hdot hxBound
  exact hcond.ite' ((optionSome (encPair encRow encMat)).comp (hx₀'.prod hB₂)) (const none)

end KannanLLLPolyCerts

end Papers.arxiv_2409_03681
