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

public import Papers.arxiv_2409_03681.SimplexRoundingCore
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Papers.arxiv_2409_03681.EllipsoidLPPoly
import Papers.arxiv_2409_03681.IntEqAffineHull
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Tape Turing Machine Certificate for Lenstra Simplex Rounding

Certifies `ComputableInPolyTime` for Lenstra's (1983) simplex rounding algorithm
`simplexRound : IntLPIneq → SimplexRoundResult` defined in `SimplexRoundingCore.lean`.

The key uniform intermediate bit-size invariant uses `initSimplex_uncond_bounds` and
`swapStep_uncond_bounds` (`VertsBounded P verts`): every vertex throughout both `initSimplex` and
`roundedSimplex` has length `P.numCols` and rational entries bounded in numerator and denominator by
`vertexEntryBound P`, whose binary size is bounded by a degree-3 polynomial in
`(IntLPIneq.enc P).length`.

## Main results

* `Papers.arxiv_2409_03681.intLPMaxBits_poly`
* `Papers.arxiv_2409_03681.maxSwaps_poly`
* `Papers.arxiv_2409_03681.optClean_poly`
* `Papers.arxiv_2409_03681.simplexRound_poly`
-/

public section

namespace Papers.arxiv_2409_03681

open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

section SimplexRoundingPolyCerts

attribute [local irreducible] encRat encIntBin encNat encUnary IntLPIneq.enc
  SimplexRoundResult.enc Cslib.LinearAlgebra.RatTable.enc
  Cslib.LinearAlgebra.LinearSystemInput.enc Cslib.LinearAlgebra.LinearSolveResult.enc

open scoped IntLPIneq SimplexRoundResult Cslib.LinearAlgebra.RatTable
  Cslib.LinearAlgebra.LinearSystemInput Cslib.LinearAlgebra.LinearSolveResult

/-! ### Auxiliary list, bit-size, and denominator-clearing certificates -/

private lemma flatten_eq_foldl {α : Type*} (ls : List (List α)) :
    ls.flatten = ls.foldl (· ++ ·) [] := by
  suffices ∀ acc : List α, acc ++ ls.flatten = ls.foldl (· ++ ·) acc by
    simpa using this []
  induction ls with
  | nil => intro acc; simp
  | cons hd tl ih => intro acc; simp [List.foldl_cons, ← ih, List.append_assoc]

private lemma listFlatten_intBin_poly :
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
  exact hfold.of_enc_eq fun ls ↦ congrArg (encList encIntBin) (flatten_eq_foldl ls)

private lemma intBin_natAbs_size_poly :
    ComputableInPolyTime (fun z : ℤ ↦ z.natAbs.size) encIntBin encUnary :=
  ((encoding_length encNat).comp intBin_natAbs).of_enc_eq fun z ↦
    congrArg encUnary (by simp [encNat_apply, Nat.size_eq_bits_len])

private lemma foldl_max_unary_poly :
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

/-- `intLPMaxBits` is computable in polynomial time (unary output). -/
theorem intLPMaxBits_poly :
    ComputableInPolyTime intLPMaxBits IntLPIneq.enc encUnary := by
  have hall : ComputableInPolyTime (fun P : IntLPIneq ↦ P.rows.flatten ++ P.rhs)
      IntLPIneq.enc (encList encIntBin) :=
    listAppend' (listFlatten_intBin_poly.comp (IntLPIneq.enc_rows_polyTime id'))
      (IntLPIneq.enc_rhs_polyTime id')
  have hsizes : ComputableInPolyTime
      (fun P : IntLPIneq ↦ (P.rows.flatten ++ P.rhs).map fun z : ℤ ↦ z.natAbs.size)
      IntLPIneq.enc (encList encUnary) :=
    mapWithInput hall (intBin_natAbs_size_poly.comp (snd IntLPIneq.enc encIntBin))
  exact foldl_max_unary_poly.comp hsizes

/-- `maxSwaps` is computable in polynomial time (unary output). -/
theorem maxSwaps_poly :
    ComputableInPolyTime maxSwaps IntLPIneq.enc encUnary := by
  have hd : ComputableInPolyTime (fun P : IntLPIneq ↦ P.numCols) IntLPIneq.enc encUnary :=
    IntLPIneq.enc_numCols_polyTime id'
  have hb : ComputableInPolyTime intLPMaxBits IntLPIneq.enc encUnary := intLPMaxBits_poly
  have hd2 : ComputableInPolyTime (fun P : IntLPIneq ↦ P.numCols + 2) IntLPIneq.enc encUnary :=
    unary_add' hd (const 2)
  have hsBV : ComputableInPolyTime
      (fun P : IntLPIneq ↦
        (P.numCols + 2) * ((P.numCols + 2) + ((P.numCols + 2) * intLPMaxBits P + 2)) + 2)
      IntLPIneq.enc encUnary :=
    unary_add'
      (unary_mul' hd2
        (unary_add' hd2 (unary_add' (unary_mul' hd2 hb) (const 2))))
      (const 2)
  have hterm1 : ComputableInPolyTime
      (fun P : IntLPIneq ↦ P.numCols * (P.numCols + 1)) IntLPIneq.enc encUnary :=
    unary_mul' hd (unary_add' hd (const 1))
  have hterm2 : ComputableInPolyTime
      (fun P : IntLPIneq ↦ 2 * P.numCols * P.numCols + P.numCols) IntLPIneq.enc encUnary :=
    unary_add' (unary_mul' (unary_mul' (const 2) hd) hd) hd
  exact unary_add'
    (unary_mul' (const 2) (unary_add' hterm1 (unary_mul' hterm2 hsBV)))
    (const 1)

private lemma rowDenomProd_sr_poly :
    ComputableInPolyTime Cslib.LinearAlgebra.rowDenomProd (encList encRat) encNat := by
  unfold Cslib.LinearAlgebra.rowDenomProd
  refine (foldlWith_spec
    (encP := encBool) (encA := encRat) (encB := encNat)
    (par := fun _ ↦ false) (list := fun row ↦ row) (init := fun _ ↦ 1)
    (step := fun _ acc q ↦ acc * q.den)
    (const false) id' (const 1)
    (binary_mul' ((snd _ _).comp (fst _ _)) (rat_den.comp (snd _ _)))
    (fun _ consumed acc ↦ acc ≤ 2 ^ (encList encRat consumed).length)
    (fun _ ↦ Nat.one_le_two_pow)
    (fun _ consumed state value _ hinv ↦ by
      have hval : value.den ≤ 2 ^ (encRat value).length :=
        (den_lt_two_pow_length_encRat value).le
      have hlen : (encList encRat (consumed ++ [value])).length =
          (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      rw [hlen]
      have hpow : 2 ^ ((encList encRat consumed).length + (encRat value).length) ≤
          2 ^ ((encList encRat consumed).length + (2 * (encRat value).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow))
    (size := fun row ↦ (encList encRat row).length + 1)
    (PolyBounded.self.add (PolyBounded.const 1))
    (fun row consumed state hpre hinv ↦ by
      have hpre_len : (encList encRat consumed).length ≤ (encList encRat row).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      have hlt : state < 2 ^ ((encList encRat row).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsize : state.size ≤ (encList encRat row).length + 1 := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize)).1

private lemma clearRow_sr_poly :
    ComputableInPolyTime Cslib.LinearAlgebra.clearRow (encList encRat) (encList encIntBin) := by
  unfold Cslib.LinearAlgebra.clearRow
  have hdiv : ComputableInPolyTime
      (fun p : List ℚ × ℚ ↦ Cslib.LinearAlgebra.rowDenomProd p.1 / p.2.den)
      (encPair (encList encRat) encRat) encNat :=
    binary_div' (rowDenomProd_sr_poly.comp (fst (encList encRat) encRat)) (rat_den.comp (snd _ _))
  have hmul : ComputableInPolyTime
      (fun p : List ℚ × ℚ ↦ p.2.num * Int.ofNat (Cslib.LinearAlgebra.rowDenomProd p.1 / p.2.den))
      (encPair (encList encRat) encRat) encIntBin :=
    intBin_mul' (rat_num.comp (snd _ _)) (intBin_natCast.comp hdiv)
  exact mapWithInput id' hmul

private lemma replicate_zero_rat_poly :
    ComputableInPolyTime (fun n : ℕ ↦ List.replicate n (0 : ℚ)) encUnary (encList encRat) := by
  have hmap : ComputableInPolyTime (fun n : ℕ ↦ (List.range n).map fun _ ↦ (0 : ℚ))
      encUnary (encList encRat) :=
    mapWithInput (unary_range' id') (const (0 : ℚ))
  exact hmap.of_enc_eq fun n ↦ congrArg (encList encRat) (by simp [List.map_const'])

/-! ### Polynomial-time certificates for `activeRows`, `cleanOptVertex`, and `optClean` -/

private lemma intLPNormRow_sr_poly :
    ComputableInPolyTime (fun p : IntLPIneq × ℕ ↦ intLPNormRow p.1 p.2)
      (encPair IntLPIneq.enc encUnary) (encList encIntBin) := by
  let encPN := encPair IntLPIneq.enc encUnary
  refine mapWithInput
    (unary_range' (IntLPIneq.enc_numCols_polyTime (fst IntLPIneq.enc encUnary))) ?_
  have hrow := listGetDWithInput
    (IntLPIneq.enc_rows_polyTime ((fst IntLPIneq.enc encUnary).comp (fst encPN encUnary)))
    ((snd IntLPIneq.enc encUnary).comp (fst encPN encUnary)) ([] : List ℤ)
  exact listGetDWithInput hrow (snd encPN encUnary) (0 : ℤ)

private lemma tightenedLP_sr_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℕ ↦ tightenedLP p.1 p.2)
      (encPair IntLPIneq.enc (encList encUnary)) IntLPIneq.enc := by
  let encPL := encPair IntLPIneq.enc (encList encUnary)
  have hP := fst IntLPIneq.enc (encList encUnary)
  have hT := snd IntLPIneq.enc (encList encUnary)
  have hm := IntLPIneq.enc_numRows_polyTime hP
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hPrhs := IntLPIneq.enc_rhs_polyTime hP
  have hrows1 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ (List.range p.1.numRows).map (intLPNormRow p.1))
      encPL (encList (encList encIntBin)) :=
    mapWith intLPNormRow_sr_poly hP (unary_range' hm)
  have hnegRow : ComputableInPolyTime
      (fun p : IntLPIneq × ℕ ↦ (intLPNormRow p.1 p.2).map (-·))
      (encPair IntLPIneq.enc encUnary) (encList encIntBin) :=
    mapWithInput intLPNormRow_sr_poly (intBin_neg.comp (snd _ encIntBin))
  have hrows2 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ p.2.map fun k ↦ (intLPNormRow p.1 k).map (-·))
      encPL (encList (encList encIntBin)) :=
    mapWith hnegRow hP hT
  have hrhs1 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ (List.range p.1.numRows).map fun i ↦ p.1.rhs.getD i 0)
      encPL (encList encIntBin) :=
    mapWithInput (unary_range' hm)
      (listGetDWithInput (hPrhs.comp (fst encPL encUnary)) (snd encPL encUnary) (0 : ℤ))
  have hrhs2 : ComputableInPolyTime
      (fun p : IntLPIneq × List ℕ ↦ p.2.map fun k ↦ -p.1.rhs.getD k 0)
      encPL (encList encIntBin) :=
    mapWithInput hT
      (intBin_neg.comp
        (listGetDWithInput (hPrhs.comp (fst encPL encUnary)) (snd encPL encUnary) (0 : ℤ)))
  exact IntLPIneq.enc_mk_polyTime
    (unary_add' hm ((length_list encUnary).comp hT))
    hn (listAppend' hrows1 hrows2) (listAppend' hrhs1 hrhs2)

private lemma activeRows_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℚ ↦ activeRows p.1 p.2)
      (encPair IntLPIneq.enc (encList encRat)) (encList encUnary) := by
  let encPV := encPair IntLPIneq.enc (encList encRat)
  let encPVI := encPair encPV encUnary
  have hP := fst IntLPIneq.enc (encList encRat)
  have hV := snd IntLPIneq.enc (encList encRat)
  have hm := IntLPIneq.enc_numRows_polyTime hP
  have hn := IntLPIneq.enc_numCols_polyTime hP
  have hProws := IntLPIneq.enc_rows_polyTime hP
  have hPrhs := IntLPIneq.enc_rhs_polyTime hP
  refine filterWithInput (unary_range' hm) ?_
  have hdot : ComputableInPolyTime
      (fun q : (IntLPIneq × List ℚ) × ℕ ↦
        ratListSum ((List.range q.1.1.numCols).map fun j ↦
          ((q.1.1.rows.getD q.2 []).getD j 0 : ℚ) * q.1.2.getD j 0))
      encPVI encRat := by
    refine ratListSum_poly.comp (mapWithInput (unary_range' (hn.comp (fst encPV encUnary))) ?_)
    have hrow := listGetDWithInput (hProws.comp (fst encPVI encUnary).fst')
      (fst encPVI encUnary).snd' ([] : List ℤ)
    have haij := rat_intCast.comp (listGetDWithInput hrow (snd encPVI encUnary) (0 : ℤ))
    have hvj := listGetDWithInput (hV.comp (fst encPVI encUnary).fst')
      (snd encPVI encUnary) (0 : ℚ)
    exact rat_mul' haij hvj
  have hrhs := rat_intCast.comp
    (listGetDWithInput (hPrhs.comp (fst encPV encUnary)) (snd encPV encUnary) (0 : ℤ))
  exact rat_eq.comp (hdot.prod hrhs)

private lemma cleanOptVertex_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℚ ↦ cleanOptVertex p.1 p.2)
      (encPair IntLPIneq.enc (encList encRat)) (encList encRat) := by
  let encPV := encPair IntLPIneq.enc (encList encRat)
  have hP := fst IntLPIneq.enc (encList encRat)
  have hsol : ComputableInPolyTime
      (fun p : IntLPIneq × List ℚ ↦ lpFindSolution (tightenedLP p.1 (activeRows p.1 p.2)))
      encPV (encOption (encList encRat)) :=
    lpFindSolution_poly.comp (tightenedLP_sr_poly.comp (hP.prod activeRows_poly))
  have hfb : ComputableInPolyTime (fun p : IntLPIneq × List ℚ ↦ List.replicate p.1.numCols (0 : ℚ))
      encPV (encList encRat) :=
    replicate_zero_rat_poly.comp (IntLPIneq.enc_numCols_polyTime hP)
  have helim := optionElimWithInput hsol hfb (body := fun _ v ↦ v) (snd encPV (encList encRat))
  exact helim.of_enc_eq fun p ↦ congrArg (encList encRat) <| by
    rw [cleanOptVertex_eq_getD]
    cases lpFindSolution (tightenedLP p.1 (activeRows p.1 (p.2))) <;> rfl

/-- `optClean` is computable in polynomial time. -/
theorem optClean_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List ℤ ↦ optClean p.1 p.2)
      (encPair IntLPIneq.enc (encList encIntBin)) (encList encRat) := by
  let encPC := encPair IntLPIneq.enc (encList encIntBin)
  have hP := fst IntLPIneq.enc (encList encIntBin)
  have hfb : ComputableInPolyTime (fun p : IntLPIneq × List ℤ ↦ List.replicate p.1.numCols (0 : ℚ))
      encPC (encList encRat) :=
    replicate_zero_rat_poly.comp (IntLPIneq.enc_numCols_polyTime hP)
  have hbody : ComputableInPolyTime
      (fun q : (IntLPIneq × List ℤ) × List ℚ ↦ cleanOptVertex q.1.1 q.2)
      (encPair encPC (encList encRat)) (encList encRat) :=
    cleanOptVertex_poly.comp ((hP.comp (fst encPC (encList encRat))).prod
      (snd encPC (encList encRat)))
  have helim := optionElimWithInput lpOptimize_poly hfb
    (body := fun p v ↦ cleanOptVertex p.1 v) hbody
  have hfun : (fun p : IntLPIneq × List ℤ ↦ optClean p.1 p.2) =
      fun p ↦ Option.elim (lpOptimize p.1 p.2) (List.replicate p.1.numCols 0)
        (cleanOptVertex p.1) := by
    funext p; rfl
  rwa [hfun]

/-! ### Uniform encoding-length bound for `VertsBounded` vertex lists -/

private lemma foldl_max_le_of_all {l : List ℕ} {init B : ℕ}
    (hinit : init ≤ B) (hall : ∀ x ∈ l, x ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    exact ih (max_le hinit (hall hd List.mem_cons_self))
      fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)

private lemma intLP_numCols_le_enc (P : IntLPIneq) :
    P.numCols ≤ (IntLPIneq.enc P).length := by
  rw [IntLPIneq.enc_apply]
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

private lemma intLPMaxBits_le_enc (P : IntLPIneq) :
    intLPMaxBits P ≤ (IntLPIneq.enc P).length + 1 := by
  have hrows_le : (encList (encList encIntBin) P.rows).length ≤ (IntLPIneq.enc P).length := by
    rw [IntLPIneq.enc_apply]
    simp only [length_encPair]
    omega
  have hrhs_le : (encList encIntBin P.rhs).length ≤ (IntLPIneq.enc P).length := by
    rw [IntLPIneq.enc_apply]
    simp only [length_encPair]
    omega
  refine intLPMaxBits_le_of_forall P (by omega) (fun row hrow z hzrow ↦ ?_) (fun z hrhs ↦ ?_)
  · have hz_enc : z.natAbs.size ≤ (encIntBin z).length := by rw [length_encIntBin]; omega
    have h1 : (encIntBin z).length ≤ (encList encIntBin row).length :=
      length_le_encList_of_mem encIntBin hzrow
    have h2 : (encList encIntBin row).length ≤ (encList (encList encIntBin) P.rows).length :=
      length_le_encList_of_mem (encList encIntBin) hrow
    omega
  · have hz_enc : z.natAbs.size ≤ (encIntBin z).length := by rw [length_encIntBin]; omega
    have h1 : (encIntBin z).length ≤ (encList encIntBin P.rhs).length :=
      length_le_encList_of_mem encIntBin hrhs
    omega

private def vertsEncPoly (L : ℕ) : ℕ :=
  let S := (L + 2) * ((L + 2) + ((L + 2) * (L + 1) + 2)) + 2
  (L + 1) * (2 * (L * (6 * S + 7)) + 1)

private lemma vertsEncPoly_polyBounded_of {α : Type} (s : α → ℕ) :
    PolyBounded s (fun x ↦ vertsEncPoly (s x)) := by
  have hL : PolyBounded s s := PolyBounded.self
  have hS : PolyBounded s (fun x ↦
      (s x + 2) * ((s x + 2) + ((s x + 2) * (s x + 1) + 2)) + 2) :=
    ((hL.add (PolyBounded.const 2)).mul ((hL.add (PolyBounded.const 2)).add
      (((hL.add (PolyBounded.const 2)).mul (hL.add (PolyBounded.const 1))).add
        (PolyBounded.const 2)))).add (PolyBounded.const 2)
  exact (hL.add (PolyBounded.const 1)).mul
    (((PolyBounded.const 2).mul
      (hL.mul (((PolyBounded.const 6).mul hS).add (PolyBounded.const 7)))).add
      (PolyBounded.const 1))

private lemma vertsEncPoly_polyBounded :
    PolyBounded (fun P : IntLPIneq ↦ (IntLPIneq.enc P).length)
      (fun P ↦ vertsEncPoly (IntLPIneq.enc P).length) :=
  vertsEncPoly_polyBounded_of _

private lemma verts_enc_length_le (P : IntLPIneq) {verts : List (List ℚ)}
    (hlen : verts.length ≤ P.numCols + 1) (hb : VertsBounded P verts) :
    (encList (encList encRat) verts).length ≤ vertsEncPoly (IntLPIneq.enc P).length := by
  set L := (IntLPIneq.enc P).length
  set d := P.numCols
  set b := intLPMaxBits P
  have hd_le : d ≤ L := intLP_numCols_le_enc P
  have hb_le : b ≤ L + 1 := intLPMaxBits_le_enc P
  set sBV := (d + 2) * ((d + 2) + ((d + 2) * b + 2)) + 2
  set S := (L + 2) * ((L + 2) + ((L + 2) * (L + 1) + 2)) + 2
  have hBV_size : (vertexEntryBound P).size ≤ sBV := by
    have h1 := size_stageEntryBound_le (d + 1) (d + 1) (2 ^ ((d + 2) * b))
    have hmin : min (d + 1) (d + 1) = d + 1 := min_self _
    rw [hmin] at h1
    have hs1 : (d + 2).size ≤ d + 2 := Nat.size_le_self _
    have hs2 : (2 ^ ((d + 2) * b) + 1).size ≤ (d + 2) * b + 2 := by
      refine Nat.size_le.mpr ?_
      have hpow1 : 1 ≤ 2 ^ ((d + 2) * b) := Nat.one_le_two_pow
      rw [pow_succ, pow_succ]; omega
    have hmul : (d + 2) * ((d + 2).size + (2 ^ ((d + 2) * b) + 1).size) ≤
        (d + 2) * ((d + 2) + ((d + 2) * b + 2)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hs1 hs2)
    have h1' : (vertexEntryBound P).size ≤
        (d + 2) * ((d + 2).size + (2 ^ ((d + 2) * b) + 1).size) + 2 := by
      simpa only [vertexEntryBound_eq, d, b, Nat.add_assoc] using h1
    dsimp only [sBV]; omega
  have hsBV_le : sBV ≤ S := by
    have h1 : (d + 2) * b ≤ (L + 2) * (L + 1) := Nat.mul_le_mul (by omega) hb_le
    have h2 : (d + 2) + ((d + 2) * b + 2) ≤ (L + 2) + ((L + 2) * (L + 1) + 2) := by omega
    have h3 := Nat.mul_le_mul (show d + 2 ≤ L + 2 by omega) h2
    dsimp only [sBV, S]; omega
  have hv_enc : ∀ v ∈ verts, (encList encRat v).length ≤ L * (6 * S + 7) := by
    intro v hv
    obtain ⟨hvlen, hvbd⟩ := hb v hv
    rw [length_encList]
    calc (v.map fun q ↦ 2 * (encRat q).length + 1).sum
        ≤ (v.map fun q ↦ 2 * (encRat q).length + 1).length • (6 * S + 7) :=
          List.sum_le_length_nsmul _ _ fun n hn ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
            obtain ⟨hqn, hqd⟩ := hvbd q hq
            have hqlen := length_encRat_le q hqn hqd
            omega
      _ = v.length * (6 * S + 7) := by simp [smul_eq_mul]
      _ ≤ L * (6 * S + 7) := Nat.mul_le_mul_right _ (by omega)
  rw [length_encList]
  calc (verts.map fun v ↦ 2 * (encList encRat v).length + 1).sum
      ≤ (verts.map fun v ↦ 2 * (encList encRat v).length + 1).length •
          (2 * (L * (6 * S + 7)) + 1) :=
        List.sum_le_length_nsmul _ _ fun n hn ↦ by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
          have := hv_enc v hv; omega
    _ = verts.length * (2 * (L * (6 * S + 7)) + 1) := by simp [smul_eq_mul]
    _ ≤ (L + 1) * (2 * (L * (6 * S + 7)) + 1) := Nat.mul_le_mul_right _ (by omega)

/-! ### Polynomial-time certificates for `initSimplex` -/

private def initSimplexDir (p : IntLPIneq × List (List ℚ)) : List ℤ :=
  let d := p.1.numCols
  let v0 := p.2.getD 0 (List.replicate d 0)
  let rest := p.2.drop 1
  let D : RatTable :=
    ⟨rest.length, d, rest.map fun v ↦ (List.range d).map fun j ↦ v.getD j 0 - v0.getD j 0⟩
  clearRow ((ratKernelBasis D).headD [])

private def initSimplexAppend (q : (IntLPIneq × List (List ℚ)) × List ℤ) : List (List ℚ) :=
  let P := q.1.1
  let verts := q.1.2
  let d := P.numCols
  let v0 := verts.getD 0 (List.replicate d 0)
  let uZ := q.2
  let vP := optClean P uZ
  let vM := optClean P (uZ.map (-·))
  let dot0 := ratListSum ((List.range d).map fun j ↦ (uZ.getD j 0 : ℚ) * v0.getD j 0)
  let dotP := ratListSum ((List.range d).map fun j ↦ (uZ.getD j 0 : ℚ) * vP.getD j 0)
  let vNext := if decide (dotP ≠ dot0) then vP else vM
  verts ++ [vNext]

private lemma initSimplexDir_poly :
    ComputableInPolyTime initSimplexDir
      (encPair IntLPIneq.enc (encList (encList encRat))) (encList encIntBin) := by
  let encA := encPair IntLPIneq.enc (encList (encList encRat))
  have hP := fst IntLPIneq.enc (encList (encList encRat))
  have hVs := snd IntLPIneq.enc (encList (encList encRat))
  have hd := IntLPIneq.enc_numCols_polyTime hP
  have hv0 : ComputableInPolyTime
      (fun p : IntLPIneq × List (List ℚ) ↦ p.2.getD 0 (List.replicate p.1.numCols (0 : ℚ)))
      encA (encList encRat) := by
    have hfb := replicate_zero_rat_poly.comp hd
    have helim := optionElimWithInput (listHead?WithInput hVs) hfb
      (body := fun _ v ↦ v) (snd encA (encList encRat))
    exact helim.of_enc_eq fun p ↦ congrArg (encList encRat) <| by
      cases p.2 <;> rfl
  have hrest : ComputableInPolyTime (fun p : IntLPIneq × List (List ℚ) ↦ p.2.drop 1)
      encA (encList (encList encRat)) :=
    listDropWithInput hVs (const 1)
  have hDrows : ComputableInPolyTime
      (fun p : IntLPIneq × List (List ℚ) ↦
        (p.2.drop 1).map fun v ↦ (List.range p.1.numCols).map fun j ↦
          v.getD j 0 - (p.2.getD 0 (List.replicate p.1.numCols 0)).getD j 0)
      encA (encList (encList encRat)) := by
    refine mapWithInput hrest ?_
    let encAV := encPair encA (encList encRat)
    refine mapWithInput (unary_range' (hd.comp (fst encA (encList encRat)))) ?_
    have hvj := listGetDWithInput ((snd encA (encList encRat)).comp (fst encAV encUnary))
      (snd encAV encUnary) (0 : ℚ)
    have hv0j := listGetDWithInput (hv0.comp (fst encAV encUnary).fst')
      (snd encAV encUnary) (0 : ℚ)
    exact rat_sub' hvj hv0j
  have hD := RatTable.enc_mk_polyTime ((length_list (encList encRat)).comp hrest) hd hDrows
  have huQ := listHeadDWithInput (ratKernelBasis_computableInPolyTime.comp hD) (const ([] : List ℚ))
  exact clearRow_sr_poly.comp huQ

private lemma initSimplexAppend_poly :
    ComputableInPolyTime initSimplexAppend
      (encPair (encPair IntLPIneq.enc (encList (encList encRat))) (encList encIntBin))
      (encList (encList encRat)) := by
  let encA := encPair IntLPIneq.enc (encList (encList encRat))
  let encQ := encPair encA (encList encIntBin)
  have hP := (fst IntLPIneq.enc (encList (encList encRat))).comp (fst encA (encList encIntBin))
  have hVs := (snd IntLPIneq.enc (encList (encList encRat))).comp (fst encA (encList encIntBin))
  have huZ := snd encA (encList encIntBin)
  have hd := IntLPIneq.enc_numCols_polyTime hP
  have hv0 : ComputableInPolyTime
      (fun q : (IntLPIneq × List (List ℚ)) × List ℤ ↦
        q.1.2.getD 0 (List.replicate q.1.1.numCols (0 : ℚ)))
      encQ (encList encRat) := by
    have helim := optionElimWithInput (listHead?WithInput hVs) (replicate_zero_rat_poly.comp hd)
      (body := fun _ v ↦ v) (snd encQ (encList encRat))
    exact helim.of_enc_eq fun q ↦ congrArg (encList encRat) <| by
      dsimp only [Function.comp_apply]; cases q.1.2 <;> rfl
  have hvP := optClean_poly.comp (hP.prod huZ)
  have hnegU : ComputableInPolyTime
      (fun q : (IntLPIneq × List (List ℚ)) × List ℤ ↦ q.2.map (-·)) encQ (encList encIntBin) :=
    mapWithInput huZ (intBin_neg.comp (snd encQ encIntBin))
  have hvM := optClean_poly.comp (hP.prod hnegU)
  have hdot : ∀ (v : ((IntLPIneq × List (List ℚ)) × List ℤ) → List ℚ),
      ComputableInPolyTime v encQ (encList encRat) →
      ComputableInPolyTime
        (fun q ↦ ratListSum ((List.range q.1.1.numCols).map fun j ↦
          (q.2.getD j 0 : ℚ) * (v q).getD j 0))
        encQ encRat := fun v hv ↦ by
    refine ratListSum_poly.comp (mapWithInput (unary_range' hd) ?_)
    have huj := rat_intCast.comp
      (listGetDWithInput (huZ.comp (fst encQ encUnary)) (snd encQ encUnary) (0 : ℤ))
    have hvj := listGetDWithInput (hv.comp (fst encQ encUnary)) (snd encQ encUnary) (0 : ℚ)
    exact rat_mul' huj hvj
  have hdot0 := hdot _ hv0
  have hdotP := hdot _ hvP
  have hcond : ComputableInPolyTime
      (fun q : (IntLPIneq × List (List ℚ)) × List ℤ ↦
        decide (ratListSum ((List.range q.1.1.numCols).map fun j ↦
          (q.2.getD j 0 : ℚ) * (optClean q.1.1 q.2).getD j 0) ≠
          ratListSum ((List.range q.1.1.numCols).map fun j ↦
            (q.2.getD j 0 : ℚ) * (q.1.2.getD 0 (List.replicate q.1.1.numCols 0)).getD j 0)))
      encQ encBool :=
    (bool_not.comp (rat_eq.comp (hdotP.prod hdot0))).of_enc_eq fun q ↦
      congrArg encBool (by simp [ne_eq])
  have hvNext := hcond.ite hvP hvM
  have hsing : ComputableInPolyTime
      (fun q : (IntLPIneq × List (List ℚ)) × List ℤ ↦
        [if decide (ratListSum ((List.range q.1.1.numCols).map fun j ↦
            (q.2.getD j 0 : ℚ) * (optClean q.1.1 q.2).getD j 0) ≠
          ratListSum ((List.range q.1.1.numCols).map fun j ↦
            (q.2.getD j 0 : ℚ) * (q.1.2.getD 0 (List.replicate q.1.1.numCols 0)).getD j 0))
         then optClean q.1.1 q.2 else optClean q.1.1 (q.2.map (-·))])
      encQ (encList (encList encRat)) :=
    (ComputableInPolyTime.cons (encList encRat)).comp (hvNext.prod (const []))
  exact listAppend' hVs hsing

private lemma initSimplexStep_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List (List ℚ) ↦ initSimplexStep p.1 p.2)
      (encPair IntLPIneq.enc (encList (encList encRat))) (encList (encList encRat)) := by
  have hcomp := initSimplexAppend_poly.comp (id'.prod initSimplexDir_poly)
  have hfun : (fun p : IntLPIneq × List (List ℚ) ↦ initSimplexStep p.1 p.2) =
      fun p ↦ initSimplexAppend (p, initSimplexDir p) := rfl
  rwa [hfun]

private lemma initSimplex_poly :
    ComputableInPolyTime initSimplex IntLPIneq.enc (encList (encList encRat)) := by
  have hd := IntLPIneq.enc_numCols_polyTime id'
  have he0 : ComputableInPolyTime
      (fun P : IntLPIneq ↦ (List.range P.numCols).map fun j ↦ if j == 0 then (1 : ℤ) else 0)
      IntLPIneq.enc (encList encIntBin) := by
    refine mapWithInput (unary_range' hd) ?_
    exact (unary_beq (snd IntLPIneq.enc encUnary) (const 0)).ite (const (1 : ℤ))
      (const (0 : ℤ))
  have hinit : ComputableInPolyTime
      (fun P : IntLPIneq ↦
        [optClean P ((List.range P.numCols).map fun j ↦ if j == 0 then 1 else 0)])
      IntLPIneq.enc (encList (encList encRat)) :=
    (ComputableInPolyTime.cons (encList encRat)).comp ((optClean_poly.comp (id'.prod he0)).prod
      (const []))
  have hstep : ComputableInPolyTime
      (fun q : (IntLPIneq × List (List ℚ)) × ℕ ↦ initSimplexStep q.1.1 q.1.2)
      (encPair (encPair IntLPIneq.enc (encList (encList encRat))) encUnary)
      (encList (encList encRat)) :=
    initSimplexStep_poly.comp (fst (encPair IntLPIneq.enc (encList (encList encRat))) encUnary)
  exact (foldlWith_spec
    (encP := IntLPIneq.enc) (encA := encUnary) (encB := encList (encList encRat))
    (par := fun P ↦ P) (list := fun P ↦ List.range P.numCols)
    (init := fun P ↦ [optClean P ((List.range P.numCols).map fun j ↦ if j == 0 then 1 else 0)])
    (step := fun P verts _ ↦ initSimplexStep P verts)
    id' (unary_range' hd) hinit hstep
    (fun P consumed verts ↦ verts.length = consumed.length + 1 ∧ VertsBounded P verts)
    (fun P ↦ ⟨rfl, fun v hv ↦ by
      simp only [List.mem_singleton] at hv; subst hv; exact optClean_uncond_bounds P _⟩)
    (fun P consumed state value _ ⟨hlen, hbd⟩ ↦
      ⟨by rw [initSimplexStep_length, hlen]; simp, initSimplexStep_preserves_bounded P hbd⟩)
    (size := fun P ↦ vertsEncPoly (IntLPIneq.enc P).length)
    vertsEncPoly_polyBounded
    (fun P consumed state hpre ⟨hlen, hbd⟩ ↦ by
      have hle : consumed.length ≤ P.numCols := by
        obtain ⟨rest, hrest⟩ := hpre
        have := congrArg List.length hrest
        simp only [List.length_append, List.length_range] at this; omega
      exact verts_enc_length_le P (by omega) hbd)).1

/-! ### Polynomial-time certificates for `invertRatMat`, `swapStep`, and `simplexRound` -/

private lemma invertRatMat_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ invertRatMat p.1 p.2)
      (encPair encUnary (encList (encList encRat))) (encList (encList encRat)) := by
  let encDM := encPair encUnary (encList (encList encRat))
  let encDMJ := encPair encDM encUnary
  have hd := fst encUnary (encList (encList encRat))
  have hM := snd encUnary (encList (encList encRat))
  have hcols : ComputableInPolyTime
      (fun p : ℕ × List (List ℚ) ↦ (List.range p.1).map fun j ↦
        (ratSolve ⟨⟨p.1, p.1, p.2⟩,
          (List.range p.1).map fun i ↦ if i == j then (1 : ℚ) else 0⟩).solution.getD
          (List.replicate p.1 0))
      encDM (encList (encList encRat)) := by
    refine mapWithInput (unary_range' hd) ?_
    have hd' := hd.comp (fst encDM encUnary)
    have hM' := hM.comp (fst encDM encUnary)
    have htab := RatTable.enc_mk_polyTime hd' hd' hM'
    have hej : ComputableInPolyTime
        (fun q : (ℕ × List (List ℚ)) × ℕ ↦
          (List.range q.1.1).map fun i ↦ if i == q.2 then (1 : ℚ) else 0)
        encDMJ (encList encRat) := by
      refine mapWithInput (unary_range' hd') ?_
      exact (unary_beq (snd encDMJ encUnary) (fst encDMJ encUnary).snd').ite
        (const (1 : ℚ)) (const (0 : ℚ))
    have hsol := LinearSolveResult.enc_solution_polyTime
      (ratSolve_computableInPolyTime.comp (LinearSystemInput.enc_mk_polyTime htab hej))
    have hfb := replicate_zero_rat_poly.comp hd'
    have helim := optionElimWithInput hsol hfb (body := fun _ v ↦ v) (snd encDMJ (encList encRat))
    exact helim.of_enc_eq fun q ↦ congrArg (encList encRat) <| by
      dsimp only [Function.comp_apply]
      cases (ratSolve _).solution <;> rfl
  let encDMC := encPair encDM (encList (encList encRat))
  have htrans : ComputableInPolyTime
      (fun q : (ℕ × List (List ℚ)) × List (List ℚ) ↦
        (List.range q.1.1).map fun i ↦ (List.range q.1.1).map fun j ↦ (q.2.getD j []).getD i 0)
      encDMC (encList (encList encRat)) := by
    have hd1 := hd.comp (fst encDM (encList (encList encRat)))
    refine mapWithInput (unary_range' hd1) ?_
    let encDMCI := encPair encDMC encUnary
    refine mapWithInput (unary_range' (hd1.comp (fst encDMC encUnary))) ?_
    have hcol := listGetDWithInput
      ((snd encDM (encList (encList encRat))).comp (fst encDMCI encUnary).fst')
      (snd encDMCI encUnary) ([] : List ℚ)
    exact listGetDWithInput hcol (fst encDMCI encUnary).snd' (0 : ℚ)
  exact htrans.comp (id'.prod hcols)

private lemma simplexEdgeMatList_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) ↦ simplexEdgeMatList p.1 p.2)
      (encPair encUnary (encList (encList encRat))) (encList (encList encRat)) := by
  let encDV := encPair encUnary (encList (encList encRat))
  let encDVR := encPair encDV encUnary
  have hd := fst encUnary (encList (encList encRat))
  have hVs := snd encUnary (encList (encList encRat))
  have hv0 := listGetDWithInput hVs (const 0) ([] : List ℚ)
  refine mapWithInput (unary_range' hd) ?_
  refine mapWithInput (unary_range' (hd.comp (fst encDV encUnary))) ?_
  have hvc := listGetDWithInput (hVs.comp (fst encDVR encUnary).fst')
    (unary_add' (snd encDVR encUnary) (const 1)) ([] : List ℚ)
  have hvcr := listGetDWithInput hvc (fst encDVR encUnary).snd' (0 : ℚ)
  have hv0r := listGetDWithInput (hv0.comp (fst encDVR encUnary).fst')
    (fst encDVR encUnary).snd' (0 : ℚ)
  exact rat_sub' hvcr hv0r

private lemma baryFunc_poly :
    ComputableInPolyTime (fun p : (ℕ × List (List ℚ)) × ℕ ↦ baryFunc p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encRat))) encUnary) (encList encRat) := by
  let encDM := encPair encUnary (encList (encList encRat))
  let encDMI := encPair encDM encUnary
  have hd := (fst encUnary (encList (encList encRat))).comp (fst encDM encUnary)
  have hM := (snd encUnary (encList (encList encRat))).comp (fst encDM encUnary)
  have hi := snd encDM encUnary
  have hcond := unary_beq hi (const 0)
  have hzero : ComputableInPolyTime
      (fun p : (ℕ × List (List ℚ)) × ℕ ↦
        (List.range p.1.1).map fun r ↦
          -ratListSum ((List.range p.1.1).map fun k ↦ (p.1.2.getD k []).getD r 0))
      encDMI (encList encRat) := by
    refine mapWithInput (unary_range' hd) ?_
    let encDMIR := encPair encDMI encUnary
    refine rat_neg.comp (ratListSum_poly.comp
      (mapWithInput (unary_range' (hd.comp (fst encDMI encUnary))) ?_))
    have hrow := listGetDWithInput (hM.comp (fst encDMIR encUnary).fst')
      (snd encDMIR encUnary) ([] : List ℚ)
    exact listGetDWithInput hrow (fst encDMIR encUnary).snd' (0 : ℚ)
  have hpos : ComputableInPolyTime
      (fun p : (ℕ × List (List ℚ)) × ℕ ↦
        (List.range p.1.1).map fun r ↦ (p.1.2.getD (p.2 - 1) []).getD r 0)
      encDMI (encList encRat) := by
    refine mapWithInput (unary_range' hd) ?_
    have hrow := listGetDWithInput (hM.comp (fst encDMI encUnary))
      (unary_sub.comp ((hi.comp (fst encDMI encUnary)).prod (const 1))) ([] : List ℚ)
    exact listGetDWithInput hrow (snd encDMI encUnary) (0 : ℚ)
  exact hcond.ite hzero hpos

private lemma evalBary_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦
        evalBary p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary (encList encRat))
        (encPair (encList encRat) (encList encRat))) encUnary)
      encRat := by
  let encB := encPair (encPair (encPair encUnary (encList encRat))
    (encPair (encList encRat) (encList encRat))) encUnary
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦ p.1.1.1) encB encUnary :=
    ((fst _ _).fst').fst'
  have hv0 : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦ p.1.1.2) encB (encList encRat) :=
    ((fst _ _).fst').snd'
  have hφ : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦ p.1.2.1) encB (encList encRat) :=
    ((fst _ _).snd').fst'
  have hv : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦ p.1.2.2) encB (encList encRat) :=
    ((fst _ _).snd').snd'
  have hi : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦ p.2) encB encUnary :=
    snd _ encUnary
  have hbase : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦
        if p.2 == 0 then (1 : ℚ) else 0) encB encRat :=
    (unary_beq hi (const 0)).ite (const (1 : ℚ)) (const (0 : ℚ))
  have hsum : ComputableInPolyTime
      (fun p : ((ℕ × List ℚ) × (List ℚ × List ℚ)) × ℕ ↦
        ratListSum ((List.range p.1.1.1).map fun r ↦
          p.1.2.1.getD r 0 * (p.1.2.2.getD r 0 - p.1.1.2.getD r 0)))
      encB encRat := by
    refine ratListSum_poly.comp (mapWithInput (unary_range' hd) ?_)
    have hφr := listGetDWithInput (hφ.comp (fst encB encUnary)) (snd encB encUnary) (0 : ℚ)
    have hvr := listGetDWithInput (hv.comp (fst encB encUnary)) (snd encB encUnary) (0 : ℚ)
    have hv0r := listGetDWithInput (hv0.comp (fst encB encUnary)) (snd encB encUnary) (0 : ℚ)
    exact rat_mul' hφr (rat_sub' hvr hv0r)
  exact rat_add' hbase hsum

private def findSwapStage1 (p : (IntLPIneq × List ℚ × List (List ℚ)) × ℕ) :
    ((IntLPIneq × List ℚ × List (List ℚ)) × ℕ) × (List ℚ × List ℤ) :=
  let φi := baryFunc p.1.1.numCols p.1.2.2 p.2
  (p, (φi, clearRow φi))

private def findSwapStage2
    (q : ((IntLPIneq × List ℚ × List (List ℚ)) × ℕ) × (List ℚ × List ℤ)) : Option (List ℚ) :=
  let P := q.1.1.1
  let v0 := q.1.1.2.1
  let i := q.1.2
  let φi := q.2.1
  let cZ := q.2.2
  let vP := optClean P cZ
  let vM := optClean P (cZ.map (-·))
  let aP := evalBary P.numCols v0 φi vP i
  let aM := evalBary P.numCols v0 φi vM i
  let absP := if decide (aP < 0) then -aP else aP
  let absM := if decide (aM < 0) then -aM else aM
  if decide ((3 : ℚ) / 2 < absP) then some vP
  else if decide ((3 : ℚ) / 2 < absM) then some vM
  else none

private lemma findSwapForIdx_poly :
    ComputableInPolyTime
      (fun p : (IntLPIneq × List ℚ × List (List ℚ)) × ℕ ↦
        findSwapForIdx p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair IntLPIneq.enc (encPair (encList encRat) (encList (encList encRat))))
        encUnary)
      (encOption (encList encRat)) := by
  let encA := encPair IntLPIneq.enc (encPair (encList encRat) (encList (encList encRat)))
  let encP := encPair encA encUnary
  let encQ := encPair encP (encPair (encList encRat) (encList encIntBin))
  have hs1 : ComputableInPolyTime findSwapStage1 encP encQ := by
    have hP := (fst IntLPIneq.enc _).comp (fst encA encUnary)
    have hM := (snd (encList encRat) (encList (encList encRat))).comp
      ((snd IntLPIneq.enc _).comp (fst encA encUnary))
    have hi := snd encA encUnary
    have hφ := baryFunc_poly.comp (((IntLPIneq.enc_numCols_polyTime hP).prod hM).prod hi)
    exact id'.prod (hφ.prod (clearRow_sr_poly.comp hφ))
  have hs2 : ComputableInPolyTime findSwapStage2 encQ (encOption (encList encRat)) := by
    have hp := fst encP (encPair (encList encRat) (encList encIntBin))
    have hP := (fst IntLPIneq.enc _).comp ((fst encA encUnary).comp hp)
    have hv0 := (fst (encList encRat) (encList (encList encRat))).comp
      ((snd IntLPIneq.enc _).comp ((fst encA encUnary).comp hp))
    have hi := (snd encA encUnary).comp hp
    have hφ := (fst (encList encRat) (encList encIntBin)).comp (snd encP _)
    have hcZ : ComputableInPolyTime
        (fun q : ((IntLPIneq × List ℚ × List (List ℚ)) × ℕ) × (List ℚ × List ℤ) ↦ q.2.2)
        encQ (encList encIntBin) :=
      (snd (encList encRat) (encList encIntBin)).comp (snd encP _)
    have hd := IntLPIneq.enc_numCols_polyTime hP
    have hvP := optClean_poly.comp (hP.prod hcZ)
    have hnegList : ComputableInPolyTime (fun l : List ℤ ↦ l.map (-·))
        (encList encIntBin) (encList encIntBin) :=
      mapWithInput id' (intBin_neg.comp (snd (encList encIntBin) encIntBin))
    have hnegC := hnegList.comp hcZ
    have hvM := optClean_poly.comp (hP.prod hnegC)
    have haP := evalBary_poly.comp (((hd.prod hv0).prod (hφ.prod hvP)).prod hi)
    have haM := evalBary_poly.comp (((hd.prod hv0).prod (hφ.prod hvM)).prod hi)
    have habsP := (rat_lt' haP (const (0 : ℚ))).ite (rat_neg.comp haP) haP
    have habsM := (rat_lt' haM (const (0 : ℚ))).ite (rat_neg.comp haM) haM
    have hc1 := rat_lt' (const ((3 : ℚ) / 2)) habsP
    have hc2 := rat_lt' (const ((3 : ℚ) / 2)) habsM
    exact hc1.ite ((optionSome (encList encRat)).comp hvP)
      (hc2.ite ((optionSome (encList encRat)).comp hvM) (const none))
  have hfun : (fun p : (IntLPIneq × List ℚ × List (List ℚ)) × ℕ ↦
      findSwapForIdx p.1.1 p.1.2.1 p.1.2.2 p.2) = fun p ↦ findSwapStage2 (findSwapStage1 p) := rfl
  rw [hfun]
  exact hs2.comp hs1

private def swapStage1 (p : IntLPIneq × List (List ℚ)) :
    (IntLPIneq × List (List ℚ)) × (List ℚ × List (List ℚ)) :=
  let d := p.1.numCols
  let v0 := p.2.getD 0 []
  let Minv := invertRatMat d (simplexEdgeMatList d p.2)
  (p, (v0, Minv))

private def swapStage2 (q : (IntLPIneq × List (List ℚ)) × (List ℚ × List (List ℚ))) :
    List (List ℚ) :=
  let P := q.1.1
  let verts := q.1.2
  let v0 := q.2.1
  let Minv := q.2.2
  let hit : Option (ℕ × List ℚ) := (List.range (P.numCols + 1)).foldl
    (fun acc i ↦
      Option.elim acc
        (Option.elim (findSwapForIdx P v0 Minv i) none fun vNew ↦ some (i, vNew))
        fun prev ↦ some prev)
    none
  Option.elim hit verts fun p ↦ verts.set p.1 p.2

private lemma swapStep_poly :
    ComputableInPolyTime (fun p : IntLPIneq × List (List ℚ) ↦ swapStep p.1 p.2)
      (encPair IntLPIneq.enc (encList (encList encRat))) (encList (encList encRat)) := by
  let encA := encPair IntLPIneq.enc (encList (encList encRat))
  let encB := encPair (encList encRat) (encList (encList encRat))
  let encQ := encPair encA encB
  let encHit := encOption (encPair encUnary (encList encRat))
  have hs1 : ComputableInPolyTime swapStage1 encA encQ := by
    have hP := fst IntLPIneq.enc (encList (encList encRat))
    have hVs := snd IntLPIneq.enc (encList (encList encRat))
    have hd := IntLPIneq.enc_numCols_polyTime hP
    have hv0 := listGetDWithInput hVs (const 0) ([] : List ℚ)
    have hM := simplexEdgeMatList_poly.comp (hd.prod hVs)
    have hMinv := invertRatMat_poly.comp (hd.prod hM)
    exact id'.prod (hv0.prod hMinv)
  have hs2 : ComputableInPolyTime swapStage2 encQ (encList (encList encRat)) := by
    have hP := (fst IntLPIneq.enc _).comp (fst encA encB)
    have hVs := (snd IntLPIneq.enc _).comp (fst encA encB)
    have hv0 := (fst (encList encRat) _).comp (snd encA encB)
    have hMinv := (snd (encList encRat) _).comp (snd encA encB)
    have hd1 := unary_add' (IntLPIneq.enc_numCols_polyTime hP) (const 1)
    let encPar := encPair IntLPIneq.enc encB
    have hpar : ComputableInPolyTime
        (fun q : (IntLPIneq × List (List ℚ)) × (List ℚ × List (List ℚ)) ↦ (q.1.1, q.2))
        encQ encPar :=
      hP.prod (snd encA encB)
    have hfoldStep : ComputableInPolyTime
        (fun s : ((IntLPIneq × (List ℚ × List (List ℚ))) × Option (ℕ × List ℚ)) × ℕ ↦
          Option.elim s.1.2
            (Option.elim (findSwapForIdx s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2) none
              fun vNew ↦ some (s.2, vNew))
            fun prev ↦ some prev)
        (encPair (encPair encPar encHit) encUnary) encHit := by
      let encS := encPair (encPair encPar encHit) encUnary
      have hacc := (snd encPar encHit).comp (fst (encPair encPar encHit) encUnary)
      have hi := snd (encPair encPar encHit) encUnary
      have hparS := (fst encPar encHit).comp (fst (encPair encPar encHit) encUnary)
      have hfind := findSwapForIdx_poly.comp (hparS.prod hi)
      have hnoneBranch := optionElimWithInput hfind (const none)
        (body := fun s vNew ↦ some (s.2, vNew))
        ((optionSome (encPair encUnary (encList encRat))).comp
          ((hi.comp (fst encS (encList encRat))).prod (snd encS (encList encRat))))
      exact optionElimWithInput hacc hnoneBranch
        (body := fun _ prev ↦ some prev)
        ((optionSome (encPair encUnary (encList encRat))).comp
          (snd encS (encPair encUnary (encList encRat))))
    -- Every `some (idx, vNew)` found during the fold has `idx ≤ d` and `vNew` bounded by
    -- `vertexEntryBound P`, giving a uniform polynomial encoding bound on the accumulator.
    have hhit : ComputableInPolyTime
        (fun q : (IntLPIneq × List (List ℚ)) × (List ℚ × List (List ℚ)) ↦
          (List.range (q.1.1.numCols + 1)).foldl
            (fun acc i ↦ Option.elim acc
              (Option.elim (findSwapForIdx q.1.1 q.2.1 q.2.2 i) none fun vNew ↦ some (i, vNew))
              fun prev ↦ some prev)
            none)
        encQ encHit := by
      refine (foldlWith_spec
        (encP := encPar) (encA := encUnary) (encB := encHit)
        (par := fun q ↦ (q.1.1, q.2)) (list := fun q ↦ List.range (q.1.1.numCols + 1))
        (init := fun _ ↦ none)
        (step := fun par acc i ↦ Option.elim acc
          (Option.elim (findSwapForIdx par.1 par.2.1 par.2.2 i) none fun vNew ↦ some (i, vNew))
          fun prev ↦ some prev)
        hpar (unary_range' hd1) (const none) hfoldStep
        (fun q _ acc ↦ ∀ p, acc = some p →
          p.1 ≤ q.1.1.numCols ∧ VertsBounded q.1.1 [p.2])
        (fun _ _ h ↦ by cases h)
        (fun q consumed state value hpre hinv p hp ↦ by
          cases state with
          | some prev =>
            simp only [Option.elim_some, Option.some.injEq] at hp; subst hp; exact hinv _ rfl
          | none =>
            simp only [Option.elim_none] at hp
            rcases hfi : findSwapForIdx q.1.1 q.2.1 q.2.2 value with _ | vNew
            · rw [hfi] at hp; cases hp
            · rw [hfi, Option.elim_some, Option.some.injEq] at hp; subst hp
              have hval_lt : value < q.1.1.numCols + 1 := by
                obtain ⟨rest, hrest⟩ := hpre
                have hmem : value ∈ List.range (q.1.1.numCols + 1) := by rw [← hrest]; simp
                exact List.mem_range.mp hmem
              refine ⟨by omega, fun v hv ↦ ?_⟩
              simp only [List.mem_singleton] at hv; subst hv
              exact findSwapForIdx_uncond_bounds q.1.1 q.2.1 q.2.2 value hfi)
        (size := fun q ↦ 2 * (encQ q).length + vertsEncPoly (encQ q).length + 4)
        (((PolyBounded.const 2).mul PolyBounded.self).add
          ((vertsEncPoly_polyBounded_of _).add (PolyBounded.const 4)))
        (fun q _ state _ hinv ↦ by
          cases state with
          | none =>
            dsimp only [encHit]; simp only [encOption_none, List.length_nil]; omega
          | some p =>
            obtain ⟨hp1, hp2⟩ := hinv p rfl
            have hPL : (IntLPIneq.enc q.1.1).length ≤ (encQ q).length := by
              change _ ≤ (encPair (encPair IntLPIneq.enc (encList (encList encRat)))
                (encPair (encList encRat) (encList (encList encRat))) q).length
              simp only [length_encPair]; omega
            have hd_le : q.1.1.numCols ≤ (encQ q).length :=
              (intLP_numCols_le_enc q.1.1).trans hPL
            have hv_le : (encList encRat p.2).length ≤
                vertsEncPoly (IntLPIneq.enc q.1.1).length := by
              have h1 := verts_enc_length_le q.1.1 (verts := [p.2]) (by simp) hp2
              have h2 := length_le_encList_of_mem (encList encRat) (l := [p.2]) List.mem_cons_self
              exact h2.trans h1
            have hmono : vertsEncPoly (IntLPIneq.enc q.1.1).length ≤
                vertsEncPoly (encQ q).length := by
              set a := (IntLPIneq.enc q.1.1).length
              set b := (encQ q).length
              dsimp only [vertsEncPoly]
              have ha1 : (a + 2) * (a + 1) ≤ (b + 2) * (b + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have ha2 : (a + 2) * ((a + 2) + ((a + 2) * (a + 1) + 2)) ≤
                  (b + 2) * ((b + 2) + ((b + 2) * (b + 1) + 2)) :=
                Nat.mul_le_mul (by omega) (by omega)
              have ha3 : a * (6 * ((a + 2) * ((a + 2) + ((a + 2) * (a + 1) + 2)) + 2) + 7) ≤
                  b * (6 * ((b + 2) * ((b + 2) + ((b + 2) * (b + 1) + 2)) + 2) + 7) :=
                Nat.mul_le_mul hPL (by omega)
              exact Nat.mul_le_mul (by omega) (by omega)
            dsimp only [encHit]
            simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
              List.length_replicate]
            omega)).1
    exact optionElimWithInput hhit hVs
      (body := fun q p ↦ q.1.2.set p.1 p.2)
      (listSetWithInput (encList encRat) (hVs.comp (fst encQ (encPair encUnary (encList encRat))))
        ((fst encUnary (encList encRat)).comp (snd encQ _))
        ((snd encUnary (encList encRat)).comp (snd encQ _)))
  have hfun : (fun p : IntLPIneq × List (List ℚ) ↦ swapStep p.1 p.2) =
      fun p ↦ swapStage2 (swapStage1 p) := rfl
  rw [hfun]
  exact hs2.comp hs1

private lemma roundedSimplex_poly :
    ComputableInPolyTime roundedSimplex IntLPIneq.enc (encList (encList encRat)) := by
  have hstep : ComputableInPolyTime
      (fun q : (IntLPIneq × List (List ℚ)) × ℕ ↦ swapStep q.1.1 q.1.2)
      (encPair (encPair IntLPIneq.enc (encList (encList encRat))) encUnary)
      (encList (encList encRat)) :=
    swapStep_poly.comp (fst (encPair IntLPIneq.enc (encList (encList encRat))) encUnary)
  exact (foldlWith_spec
    (encP := IntLPIneq.enc) (encA := encUnary) (encB := encList (encList encRat))
    (par := fun P ↦ P) (list := fun P ↦ List.range (maxSwaps P))
    (init := initSimplex) (step := fun P verts _ ↦ swapStep P verts)
    id' (unary_range' maxSwaps_poly) initSimplex_poly hstep
    (fun P _ verts ↦ verts.length = P.numCols + 1 ∧ VertsBounded P verts)
    (fun P ↦ initSimplex_uncond_bounds P)
    (fun P _ state _ _ ⟨hlen, hbd⟩ ↦ by
      obtain ⟨hl', hb'⟩ := swapStep_uncond_bounds P hbd
      exact ⟨hl'.trans hlen, hb'⟩)
    (size := fun P ↦ vertsEncPoly (IntLPIneq.enc P).length)
    vertsEncPoly_polyBounded
    (fun P _ state _ ⟨hlen, hbd⟩ ↦ verts_enc_length_le P hlen.le hbd)).1

private def simplexRoundBuild
    (q : (IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ))) : SimplexRoundResult :=
  let d := q.1.1.numCols
  let verts := q.1.2
  let M := q.2.1
  let Minv := q.2.2
  let scale : ℚ := ((d * (d + 1) : ℕ) : ℚ)
  let linMap : List (List ℚ) := (List.range d).map fun i ↦
    (List.range d).map fun j ↦ scale * (Minv.getD i []).getD j 0
  let invLinMap : List (List ℚ) := (List.range d).map fun i ↦
    (List.range d).map fun j ↦ (M.getD i []).getD j 0 / scale
  let center : List ℚ := (List.range d).map fun j ↦
    ratListSum (verts.map fun v ↦ v.getD j 0) / ((d + 1 : ℕ) : ℚ)
  ⟨linMap, invLinMap, center⟩

/-- Lenstra's simplex rounding transformation `simplexRound` is computable in polynomial time on
multi-tape Turing machines. -/
theorem simplexRound_poly :
    ComputableInPolyTime simplexRound IntLPIneq.enc SimplexRoundResult.enc := by
  let encA := encPair IntLPIneq.enc (encList (encList encRat))
  let encB := encPair (encList (encList encRat)) (encList (encList encRat))
  let encQ := encPair encA encB
  have hprep : ComputableInPolyTime
      (fun P : IntLPIneq ↦
        let verts := roundedSimplex P
        let M := simplexEdgeMatList P.numCols verts
        ((P, verts), (M, invertRatMat P.numCols M)))
      IntLPIneq.enc encQ := by
    have hV := id'.prod roundedSimplex_poly
    have hM := simplexEdgeMatList_poly.comp
      ((IntLPIneq.enc_numCols_polyTime (fst IntLPIneq.enc _)).prod (snd IntLPIneq.enc _))
    have hMinv := invertRatMat_poly.comp
      ((IntLPIneq.enc_numCols_polyTime (fst IntLPIneq.enc _)).prod hM)
    exact (id'.prod (hM.prod hMinv)).comp hV
  have hbuild : ComputableInPolyTime simplexRoundBuild encQ SimplexRoundResult.enc := by
    have hP := (fst IntLPIneq.enc _).comp (fst encA encB)
    have hVs := (snd IntLPIneq.enc _).comp (fst encA encB)
    have hM := (fst (encList (encList encRat)) _).comp (snd encA encB)
    have hMinv := (snd (encList (encList encRat)) _).comp (snd encA encB)
    have hd := IntLPIneq.enc_numCols_polyTime hP
    have hscale : ComputableInPolyTime
        (fun q : (IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ)) ↦
          ((q.1.1.numCols * (q.1.1.numCols + 1) : ℕ) : ℚ))
        encQ encRat :=
      rat_natCast.comp (unary_to_binary.comp (unary_mul' hd (unary_add' hd (const 1))))
    have hlin : ComputableInPolyTime
        (fun q : (IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ)) ↦
          (List.range q.1.1.numCols).map fun i ↦ (List.range q.1.1.numCols).map fun j ↦
            ((q.1.1.numCols * (q.1.1.numCols + 1) : ℕ) : ℚ) * (q.2.2.getD i []).getD j 0)
        encQ (encList (encList encRat)) := by
      refine mapWithInput (unary_range' hd) ?_
      let encQI := encPair encQ encUnary
      refine mapWithInput (unary_range' (hd.comp (fst encQ encUnary))) ?_
      have hsc := hscale.comp (fst encQI encUnary).fst'
      have hrow := listGetDWithInput (hMinv.comp (fst encQI encUnary).fst')
        (fst encQI encUnary).snd' ([] : List ℚ)
      exact rat_mul' hsc (listGetDWithInput hrow (snd encQI encUnary) (0 : ℚ))
    have hinv : ComputableInPolyTime
        (fun q : (IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ)) ↦
          (List.range q.1.1.numCols).map fun i ↦ (List.range q.1.1.numCols).map fun j ↦
            (q.2.1.getD i []).getD j 0 / ((q.1.1.numCols * (q.1.1.numCols + 1) : ℕ) : ℚ))
        encQ (encList (encList encRat)) := by
      refine mapWithInput (unary_range' hd) ?_
      let encQI := encPair encQ encUnary
      refine mapWithInput (unary_range' (hd.comp (fst encQ encUnary))) ?_
      have hsc := hscale.comp (fst encQI encUnary).fst'
      have hrow := listGetDWithInput (hM.comp (fst encQI encUnary).fst')
        (fst encQI encUnary).snd' ([] : List ℚ)
      exact rat_div' (listGetDWithInput hrow (snd encQI encUnary) (0 : ℚ)) hsc
    have hcenter : ComputableInPolyTime
        (fun q : (IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ)) ↦
          (List.range q.1.1.numCols).map fun j ↦
            ratListSum (q.1.2.map fun v ↦ v.getD j 0) / ((q.1.1.numCols + 1 : ℕ) : ℚ))
        encQ (encList encRat) := by
      refine mapWithInput (unary_range' hd) ?_
      let encQJ := encPair encQ encUnary
      have hsum : ComputableInPolyTime
          (fun x : ((IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ))) × ℕ ↦
            ratListSum (x.1.1.2.map fun v ↦ v.getD x.2 0))
          encQJ encRat :=
        ratListSum_poly.comp
          (mapWithInput (hVs.comp (fst encQ encUnary))
            (listGetDWithInput (snd encQJ (encList encRat)) (fst encQJ (encList encRat)).snd'
              (0 : ℚ)))
      have hd1Q : ComputableInPolyTime
          (fun x : ((IntLPIneq × List (List ℚ)) × (List (List ℚ) × List (List ℚ))) × ℕ ↦
            ((x.1.1.1.numCols + 1 : ℕ) : ℚ))
          encQJ encRat :=
        rat_natCast.comp (unary_to_binary.comp
          (unary_add' (hd.comp (fst encQ encUnary)) (const 1)))
      exact rat_div' hsum hd1Q
    exact SimplexRoundResult.enc_mk_polyTime hlin hinv hcenter
  have hfun : simplexRound = fun P ↦
      simplexRoundBuild
        (let verts := roundedSimplex P
         let M := simplexEdgeMatList P.numCols verts
         ((P, verts), (M, invertRatMat P.numCols M))) := rfl
  rw [hfun]
  exact hbuild.comp hprep

end SimplexRoundingPolyCerts

end Papers.arxiv_2409_03681
