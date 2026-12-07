module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.TreewidthDP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Active Vertex-Cover Pattern Precomputation (`activePatterns`)

This module defines the executable `k`-only precomputation `activePatterns Φ k` and establishes
its combinatorial correctness helpers used in `TreewidthDPAlg` to prove Theorem 3.9
(`thm:algorithm-alternating-enumerator-vc`) and Corollary 5.5 (the all-even algorithm):

* `SInt`, `SRat`, `sRatToRat`, `sRatAdd`, `sRatNeg`, `sRatDivNat`: executable signed-rational
  arithmetic with `Primrec` and `ComputableInPolyTime` conversions to `ℚ`.
* `pairList`, `edgesOfMask`, `graphOfMask`, `graphOfMaskEquiv`, `altEnumFromTable`: bitmask
  enumeration of all `k`-vertex graphs and exact alternating-enumerator table computation.
* `decodeDigits`, `isPermList`, `permOfCode`, `invCount`, `orbitMin`, `orbitsIndep`, `orbitReps`,
  `quotEdges`, `minVertexCover`: permutation-orbit quotient and minimum vertex cover construction.
* `activePatterns`, `evalIndSubVC`, `evalIndSubVCOpCount`: top-level pattern precomputation and
  evaluation definitions.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

section SignedRatHelpers

/-- Signed natural number `(isNeg, magnitude)` representing `±magnitude : ℤ`. -/
abbrev SInt : Type := Bool × ℕ

/-- Signed rational pair `(num, den)` representing `num / den : ℚ`. -/
abbrev SRat : Type := SInt × ℕ

/-- Integer value of a signed natural number. -/
def sIntVal (x : SInt) : ℤ :=
  if x.1 then -(x.2 : ℤ) else (x.2 : ℤ)

/-- Normalize sign so `0` has `isNeg = false`. -/
def sIntNorm (s : Bool) (a : ℕ) : SInt :=
  (if a = 0 then false else s, a)

/-- Negation on `SInt`. -/
def sIntNeg (x : SInt) : SInt :=
  sIntNorm (!x.1) x.2

/-- Addition on `SInt`. -/
def sIntAdd (x y : SInt) : SInt :=
  if x.1 = y.1 then sIntNorm x.1 (x.2 + y.2)
  else if y.2 ≤ x.2 then sIntNorm x.1 (x.2 - y.2)
  else sIntNorm y.1 (y.2 - x.2)

/-- Multiplication on `SInt`. -/
def sIntMul (x y : SInt) : SInt :=
  sIntNorm (x.1 != y.1) (x.2 * y.2)

/-- Rational value of `SRat`. -/
def sRatToRat (x : SRat) : ℚ :=
  Rat.divInt (sIntVal x.1) (x.2 : ℤ)

/-- Addition on `SRat`. -/
def sRatAdd (x y : SRat) : SRat :=
  (sIntAdd (sIntMul x.1 (false, y.2)) (sIntMul y.1 (false, x.2)), x.2 * y.2)

/-- Negation on `SRat`. -/
def sRatNeg (x : SRat) : SRat :=
  (sIntNeg x.1, x.2)

/-- Division by a natural number on `SRat`. -/
def sRatDivNat (x : SRat) (d : ℕ) : SRat :=
  (x.1, x.2 * d)

private theorem sIntVal_norm (s : Bool) (a : ℕ) :
    sIntVal (sIntNorm s a) = if s then -(a : ℤ) else (a : ℤ) := by
  unfold sIntVal sIntNorm
  dsimp only
  by_cases ha : a = 0
  · subst ha; cases s <;> simp
  · simp [ha]

private theorem sIntVal_neg (x : SInt) : sIntVal (sIntNeg x) = -sIntVal x := by
  rcases x with ⟨s, a⟩
  unfold sIntNeg
  rw [sIntVal_norm]
  cases s <;> simp [sIntVal]

private theorem sIntVal_add (x y : SInt) : sIntVal (sIntAdd x y) = sIntVal x + sIntVal y := by
  rcases x with ⟨sx, ax⟩
  rcases y with ⟨sy, ay⟩
  unfold sIntAdd
  cases sx <;> cases sy <;> dsimp only
  · simp only [↓reduceIte]
    rw [sIntVal_norm]
    simp [sIntVal]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : ay ≤ ax
    · simp only [h, ↓reduceIte]
      rw [sIntVal_norm]
      simp only [sIntVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub h]
      ring
    · have hlt : ax ≤ ay := by omega
      simp only [h, ↓reduceIte]
      rw [sIntVal_norm]
      simp only [sIntVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hlt]
      ring
  · simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases h : ay ≤ ax
    · simp only [h, ↓reduceIte]
      rw [sIntVal_norm]
      simp only [sIntVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub h]
      ring
    · have hlt : ax ≤ ay := by omega
      simp only [h, ↓reduceIte]
      rw [sIntVal_norm]
      simp only [sIntVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hlt]
      ring
  · simp only [↓reduceIte]
    rw [sIntVal_norm]
    simp only [sIntVal, ↓reduceIte, Nat.cast_add]
    ring

private theorem sIntVal_mul (x y : SInt) : sIntVal (sIntMul x y) = sIntVal x * sIntVal y := by
  rcases x with ⟨sx, ax⟩
  rcases y with ⟨sy, ay⟩
  unfold sIntMul
  rw [sIntVal_norm]
  cases sx <;> cases sy <;> simp [sIntVal]

private theorem sRatToRat_eq_div (x : SRat) :
    sRatToRat x = (sIntVal x.1 : ℚ) / (x.2 : ℚ) := by
  unfold sRatToRat
  rw [Rat.divInt_eq_div]
  simp

theorem sRatToRat_neg (x : SRat) : sRatToRat (sRatNeg x) = -sRatToRat x := by
  rw [sRatToRat_eq_div, sRatToRat_eq_div, sRatNeg, sIntVal_neg, Int.cast_neg, neg_div]

theorem sRatToRat_add {x y : SRat} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    sRatToRat (sRatAdd x y) = sRatToRat x + sRatToRat y := by
  rw [sRatToRat_eq_div, sRatToRat_eq_div, sRatToRat_eq_div]
  dsimp only [sRatAdd]
  rw [sIntVal_add, sIntVal_mul, sIntVal_mul]
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  simp only [sIntVal, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  field_simp

theorem sRatToRat_divNat (x : SRat) (d : ℕ) :
    sRatToRat (sRatDivNat x d) = sRatToRat x / (d : ℚ) := by
  rw [sRatToRat_eq_div, sRatToRat_eq_div]
  dsimp only [sRatDivNat]
  rw [Nat.cast_mul, div_div]

theorem sRatToRat_eq_zero_iff {x : SRat} (hx : x.2 ≠ 0) :
    sRatToRat x = 0 ↔ x.1.2 = 0 := by
  rw [sRatToRat_eq_div]
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  rw [div_eq_zero_iff]
  simp only [hx', or_false, Int.cast_eq_zero]
  rcases x with ⟨⟨s, a⟩, d⟩
  cases s <;> simp [sIntVal]

/-- Binary encoding of `SRat`. -/
def encSRat : SRat ↪ List Bool :=
  encPair (encPair encBool encNat) encNat

theorem encSRat_apply (x : SRat) :
    encSRat x = encPair (encPair encBool encNat) encNat x := by
  unfold encSRat
  rfl

theorem primrec_encSRat : Primrec encSRat :=
  (primrec_encPair (primrec_encPair (Primrec.list_cons.comp Primrec.id (Primrec.const []))
    primrec_encNat) primrec_encNat).of_eq fun _ => rfl

theorem computableInPolyTime_sRatToRat :
    ComputableInPolyTime sRatToRat encSRat encRat := by
  have hraw : ComputableInPolyTime (fun x : SRat => x) encSRat
      (encPair (encPair encBool encNat) encNat) := by
    obtain ⟨t, s, ht, hs, hm⟩ := ComputableInPolyTime.id' (encIn := encSRat)
    exact ⟨t, s, ht, hs, hm⟩
  have hsign := (ComputableInPolyTime.fst encBool encNat).comp
    ((ComputableInPolyTime.fst (encPair encBool encNat) encNat).comp hraw)
  have hmag := (ComputableInPolyTime.snd encBool encNat).comp
    ((ComputableInPolyTime.fst (encPair encBool encNat) encNat).comp hraw)
  have hden := (ComputableInPolyTime.snd (encPair encBool encNat) encNat).comp hraw
  have hmagInt := ComputableInPolyTime.intBin_natCast.comp hmag
  have hnegMag := ComputableInPolyTime.intBin_neg.comp hmagInt
  have hnum := hsign.ite hnegMag hmagInt
  have hdenInt := ComputableInPolyTime.intBin_natCast.comp hden
  have hdiv := ComputableInPolyTime.rat_divInt' hnum hdenInt
  exact hdiv.of_enc_eq fun x => congrArg encRat (by
    dsimp only [Function.comp_apply]
    unfold sRatToRat sIntVal
    rfl)

theorem primrec_sIntNorm : Primrec₂ sIntNorm :=
  Primrec.pair
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const false) Primrec.fst)
    Primrec.snd

theorem primrec_sIntNeg : Primrec sIntNeg :=
  primrec_sIntNorm.comp (Primrec.not.comp Primrec.fst) Primrec.snd

theorem primrec_sIntAdd : Primrec₂ sIntAdd := by
  unfold sIntAdd
  refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_sIntNorm.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (Primrec.ite (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (primrec_sIntNorm.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
      (primrec_sIntNorm.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))))

theorem primrec_sIntMul : Primrec₂ sIntMul := by
  have hxor : Primrec₂ (fun a b : Bool => a != b) :=
    Primrec.dom_bool₂ _
  exact primrec_sIntNorm.comp
    (hxor.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primrec_sRatAdd : Primrec₂ sRatAdd :=
  Primrec.pair
    (primrec_sIntAdd.comp
      (primrec_sIntMul.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.const false) (Primrec.snd.comp Primrec.snd)))
      (primrec_sIntMul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.const false) (Primrec.snd.comp Primrec.fst))))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primrec_sRatNeg : Primrec sRatNeg :=
  Primrec.pair (primrec_sIntNeg.comp Primrec.fst) Primrec.snd

theorem primrec_sRatDivNat : Primrec₂ sRatDivNat :=
  Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

end SignedRatHelpers

section PatternPrecomputation

/-- All ordered pairs `(i, j)` with `i < j < k`. -/
@[expose] def pairList (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    (List.range k).flatMap fun j => if i < j then [(i, j)] else []

/-- Edge list corresponding to bitmask `mask` over `pairList k`. -/
@[expose] def edgesOfMask (k mask : ℕ) : List (ℕ × ℕ) :=
  let ps := pairList k
  (List.range ps.length).flatMap fun idx =>
    if mask.testBit idx then [(ps[idx]?).getD (0, 0)] else []

/-- Graph on `Fin k` associated with bitmask `mask`. -/
def graphOfMask (k mask : ℕ) : SimpleGraph (Fin k) where
  Adj u v := memEdgeListU (edgesOfMask k mask) u.1 v.1 = true
  symm := ⟨fun u v h => by
    rw [memEdgeListU_eq_true_iff] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rw [memEdgeListU_eq_true_iff] at h
    exact h.1 rfl⟩

instance instDecidableRelGraphOfMask (k mask : ℕ) : DecidableRel (graphOfMask k mask).Adj :=
  fun u v => inferInstanceAs (Decidable (memEdgeListU (edgesOfMask k mask) u.1 v.1 = true))

/-- Signed rational representation of `Φ.eval ⟨p.1, p.2⟩.induced`. -/
@[expose] noncomputable def evalRatPartsOf (Φ : GraphInvariant ℚ) (p : List ℕ × List (ℕ × ℕ)) :
    SRat :=
  let q := Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced
  ((decide (q.num < 0), q.num.natAbs), q.den)

/-- Precomputed table of `evalRatPartsOf Φ` over all `2 ^ (pairList k).length` graphs on `Fin k`. -/
@[expose] noncomputable def evalTable (Φ : GraphInvariant ℚ) (k : ℕ) : List SRat :=
  (List.range (2 ^ (pairList k).length)).map fun mask =>
    evalRatPartsOf Φ (List.range k, edgesOfMask k mask)

/-- Number of `1`-bits of `mask` among positions `< len`. -/
@[expose] def popCount (len mask : ℕ) : ℕ :=
  (List.range len).foldl (fun acc idx => if mask.testBit idx then acc + 1 else acc) 0

theorem popCount_zero (mask : ℕ) : popCount 0 mask = 0 := by rfl

theorem popCount_succ (n mask : ℕ) :
    popCount (n + 1) mask = popCount n mask + if mask.testBit n then 1 else 0 := by
  unfold popCount
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  split_ifs <;> omega

/-- Alternating enumerator `Φ↓(graphOfMask k maskH)` computed from `table = evalTable Φ k`. -/
@[expose] def altEnumFromTable (table : List SRat) (k maskH : ℕ) : SRat :=
  let mLen := (pairList k).length
  let eH := popCount mLen maskH
  (List.range (2 ^ mLen)).foldl (fun acc subMask =>
    if subMask &&& maskH == subMask then
      let v := (table[subMask]?).getD ((false, 0), 1)
      let eS := popCount mLen subMask
      let term := if (eH + eS) % 2 == 1 then sRatNeg v else v
      sRatAdd acc term
    else acc) ((false, 0), 1)

/-- Base-`base` length-`len` digit list of `code`. -/
@[expose] def decodeDigits (base len code : ℕ) : List ℕ :=
  (List.range len).map fun i => (code / base ^ i) % base

/-- Test whether `L` represents a permutation of `Fin k`. -/
@[expose] def isPermList (k : ℕ) (L : List ℕ) : Bool :=
  decide (L.length = k) &&
    (List.range k).foldl (fun acc u =>
      acc && L.foldl (fun hit x => hit || decide (x = u)) false) true

/-- Number of inversions `(i < j, L[j] < L[i])` of a permutation list `L` on `Fin k`. -/
@[expose] def invCount (k : ℕ) (L : List ℕ) : ℕ :=
  ((List.range k).flatMap fun i =>
    (List.range k).flatMap fun j =>
      if i < j ∧ (L[j]?).getD 0 < (L[i]?).getD 0 then [1] else []).length

/-- Apply permutation list `L` repeatedly `r` times to `u`. -/
@[expose] def iterPerm (L : List ℕ) (r u : ℕ) : ℕ :=
  (List.range r).foldl (fun x _ => (L[x]?).getD 0) u

/-- Canonical minimum element of the cycle orbit of `u` under `L` on `Fin k`. -/
@[expose] def orbitMin (k : ℕ) (L : List ℕ) (u : ℕ) : ℕ :=
  (List.range k).foldl (fun acc r => min acc (iterPerm L r u)) u

/-- Check whether every cycle orbit of `L` is an independent set in `edgesH`. -/
@[expose] def orbitsIndep (k : ℕ) (edgesH : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  edgesH.foldl (fun acc e => acc && decide (orbitMin k L e.1 ≠ orbitMin k L e.2)) true

/-- Canonical sorted list of cycle-orbit representatives of `L` on `Fin k`. -/
@[expose] def orbitReps (k : ℕ) (L : List ℕ) : List ℕ :=
  (List.range k).flatMap fun u => if orbitMin k L u = u then [u] else []

/-- First index of `x` in `xs` (executable `foldl` form for `Primrec`). -/
@[expose] def idxInList (xs : List ℕ) (x : ℕ) : ℕ :=
  (xs.foldl (fun st y =>
    if st.1 then st else if y = x then (true, st.2) else (false, st.2 + 1)) (false, 0)).2

/-- Quotient edge list obtained by mapping each edge endpoint to its orbit index in `orbitReps`. -/
@[expose] def quotEdges (k : ℕ) (edgesH : List (ℕ × ℕ)) (L : List ℕ) : List (ℕ × ℕ) :=
  let reps := orbitReps k L
  edgesH.map fun e => (idxInList reps (orbitMin k L e.1), idxInList reps (orbitMin k L e.2))

theorem mem_quotEdges_iff (k : ℕ) (edgesH : List (ℕ × ℕ)) (L : List ℕ) (p : ℕ × ℕ) :
    p ∈ quotEdges k edgesH L ↔
      ∃ e ∈ edgesH,
        (idxInList (orbitReps k L) (orbitMin k L e.1),
          idxInList (orbitReps k L) (orbitMin k L e.2)) = p := by
  unfold quotEdges; exact List.mem_map

/-- Check whether `C` covers every edge in `es`. -/
@[expose] def isVCList (es : List (ℕ × ℕ)) (C : List ℕ) : Bool :=
  es.foldl (fun acc e =>
    acc && (C.foldl (fun h x => h || decide (x = e.1)) false ||
            C.foldl (fun h x => h || decide (x = e.2)) false)) true

/-- Minimum vertex cover of the graph `(Fin m, es)` found by brute force over subsets of `Fin m`. -/
@[expose] def minVertexCover (m : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  (List.range (2 ^ m)).foldl (fun best mask =>
    let cand := (List.range m).flatMap fun i => if mask.testBit i then [i] else []
    if isVCList es cand && decide (cand.length < best.length) then cand else best) (List.range m)

/-- Executable `k!`. -/
@[expose] def factList (k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc i => acc * (i + 1)) 1

/-- Raw pattern type with `SRat` coefficient before rational normalization. -/
abbrev RawVCPattern : Type := (ℕ × List (ℕ × ℕ)) × (List ℕ × SRat)

/-- Binary encoding of `RawVCPattern`. -/
abbrev encRawVCPattern : RawVCPattern ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair encUnary encUnary)))
    (encPair (encList encUnary) encSRat)

/-- Build the raw vertex-cover pattern list for slice `k` from `table = evalTable Φ k`. -/
@[expose] def activePatternsRawFromTable (k : ℕ) (table : List SRat) : List RawVCPattern :=
  let mLen := (pairList k).length
  let kFact := factList k
  (List.range (2 ^ mLen)).flatMap fun maskH =>
    let a := altEnumFromTable table k maskH
    if a.1.2 = 0 then []
    else
      let edgesH := edgesOfMask k maskH
      (List.range (k ^ k)).flatMap fun code =>
        let L := decodeDigits k k code
        if isPermList k L && orbitsIndep k edgesH L then
          let reps := orbitReps k L
          let m := reps.length
          let qes := quotEdges k edgesH L
          let C := minVertexCover m qes
          let coeff0 := sRatDivNat a kFact
          let coeff := if invCount k L % 2 = 1 then sRatNeg coeff0 else coeff0
          [((m, qes), (C, coeff))]
        else []

/-- Convert a `RawVCPattern` to a `VCPattern`. -/
@[expose] def rawToVCPattern (p : RawVCPattern) : VCPattern :=
  (p.1, (p.2.1, sRatToRat p.2.2))

theorem rawToVCPattern_eq (p : RawVCPattern) :
    rawToVCPattern p = (p.1, (p.2.1, sRatToRat p.2.2)) := by rfl

/-- Active vertex-cover patterns for slice `k` of `Φ`. -/
@[expose] noncomputable def activePatterns (Φ : GraphInvariant ℚ) (k : ℕ) : List VCPattern :=
  (activePatternsRawFromTable k (evalTable Φ k)).map rawToVCPattern

theorem activePatterns_eq (Φ : GraphInvariant ℚ) (k : ℕ) :
    activePatterns Φ k = (activePatternsRawFromTable k (evalTable Φ k)).map rawToVCPattern := by rfl

theorem activePatternsRawFromTable_eq (k : ℕ) (table : List SRat) :
    activePatternsRawFromTable k table = (List.range (2 ^ (pairList k).length)).flatMap fun maskH =>
      if (altEnumFromTable table k maskH).1.2 = 0 then [] else
        (List.range (k ^ k)).flatMap fun code =>
          let L := decodeDigits k k code
          if isPermList k L && orbitsIndep k (edgesOfMask k maskH) L then
            let qes := quotEdges k (edgesOfMask k maskH) L
            let c0 := sRatDivNat (altEnumFromTable table k maskH) (factList k)
            [(( (orbitReps k L).length, qes), (minVertexCover (orbitReps k L).length qes,
              if invCount k L % 2 = 1 then sRatNeg c0 else c0))]
          else [] := by rfl

/-- Evaluate `#IndSub(Φ^{(k)} → G)` by summing `coeff · homCountVC` over `activePatterns Φ k`. -/
@[expose] noncomputable def evalIndSubVC (Φ : GraphInvariant ℚ) (k : ℕ)
    (G : Cslib.Complexity.Graph) : ℚ :=
  (activePatterns Φ k).foldl
    (fun acc pat => acc + pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 G : ℚ)) 0

theorem evalIndSubVC_eq_foldl (Φ : GraphInvariant ℚ) (k : ℕ) (G : Cslib.Complexity.Graph) :
    evalIndSubVC Φ k G = (activePatterns Φ k).foldl
      (fun acc pat => acc + pat.2.2 * (homCountVC pat.1.1 pat.1.2 pat.2.1 G : ℚ)) 0 := by rfl

/-- Total elementary vertex-cover homomorphism operation count of `evalIndSubVC Φ k` on an
`n`-vertex graph. -/
@[expose] noncomputable def evalIndSubVCOpCount (Φ : GraphInvariant ℚ) (k n : ℕ) : ℕ :=
  (activePatterns Φ k).foldl (fun acc pat => acc + homCountVCOpCount pat.1.1 pat.2.1.length n) 0

theorem evalIndSubVCOpCount_eq_foldl (Φ : GraphInvariant ℚ) (k n : ℕ) :
    evalIndSubVCOpCount Φ k n = (activePatterns Φ k).foldl
      (fun acc pat => acc + homCountVCOpCount pat.1.1 pat.2.1.length n) 0 := by rfl

/-! ### Correctness of `activePatterns` and `evalIndSubVC` -/

theorem mem_pairList_iff {k : ℕ} {e : ℕ × ℕ} :
    e ∈ pairList k ↔ e.1 < e.2 ∧ e.2 < k := by
  unfold pairList; simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, hmem⟩
    split_ifs at hmem with hlt
    · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨hlt, hj⟩
    · simp at hmem
  · rintro ⟨hlt, hk⟩; exact ⟨e.1, by omega, e.2, hk, by simp [hlt]⟩

theorem pairList_nodup (k : ℕ) : (pairList k).Nodup := by
  unfold pairList; rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ => by split_ifs <;> simp,
    List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne e h1 h2 => by
      dsimp only at h1 h2; split_ifs at h1 h2
      · simp only [List.mem_singleton] at h1 h2; exact hne (congrArg Prod.snd (h1.symm.trans h2))
      all_goals simp at h1 h2⟩,
    List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne e h1 h2 => by
      simp only [List.mem_flatMap, List.mem_range] at h1 h2
      rcases h1 with ⟨j₁, _, hm1⟩; rcases h2 with ⟨j₂, _, hm2⟩; split_ifs at hm1 hm2
      · simp only [List.mem_singleton] at hm1 hm2
        exact hne (congrArg Prod.fst (hm1.symm.trans hm2))
      all_goals simp at hm1 hm2⟩

theorem mem_edgesOfMask_iff {k mask : ℕ} {e : ℕ × ℕ} :
    e ∈ edgesOfMask k mask ↔
      ∃ (idx : ℕ) (hidx : idx < (pairList k).length),
        mask.testBit idx = true ∧ (pairList k)[idx] = e := by
  unfold edgesOfMask; simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, hmem⟩
    split_ifs at hmem with hb
    · simp only [List.mem_singleton] at hmem
      rw [List.getElem?_eq_getElem hidx, Option.getD_some] at hmem
      exact ⟨idx, hidx, hb, hmem.symm⟩
    · simp at hmem
  · rintro ⟨idx, hidx, hb, heq⟩
    refine ⟨idx, hidx, ?_⟩
    simp [hb, List.getElem?_eq_getElem hidx, heq]

private theorem testBit_two_pow_add {k b idx : ℕ} (hb : b.testBit k = false) :
    (2 ^ k + b).testBit idx = ((k == idx) || b.testBit idx) := by
  have hmod2 : (b / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    have hne : (b / 2 ^ k) % 2 ≠ 1 := fun h1 => by simp [h1] at hb
    omega
  rcases lt_trichotomy idx k with hlt | rfl | hgt
  · have hbeq : (k == idx) = false := beq_false_of_ne (by omega)
    rw [hbeq, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ idx * 2 ^ (k - idx) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
    have hdiv : (2 ^ k + b) / 2 ^ idx = 2 ^ (k - idx) + b / 2 ^ idx := by
      rw [hpow, Nat.mul_add_div hpos]
    have heven : 2 ∣ 2 ^ (k - idx) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      have : k - idx = d + 1 := by omega
      rw [this, pow_succ]
      exact dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    rw [hdiv, hm, Nat.mul_add_mod]
  · simp only [beq_self_eq_true, Bool.true_or]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
    have hdiv : (2 ^ idx + b) / 2 ^ idx = 1 + b / 2 ^ idx := by
      rw [show (2 ^ idx + b) / 2 ^ idx = (2 ^ idx * 1 + b) / 2 ^ idx by simp,
        Nat.mul_add_div hpos]
    rw [hdiv]
    simp [Nat.add_mod, hmod2]
  · have hbeq : (k == idx) = false := beq_false_of_ne (by omega)
    rw [hbeq, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv_succ : (2 ^ k + b) / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hb_div : (2 ^ k + b) / 2 ^ k = 1 + b / 2 ^ k := by
        rw [show (2 ^ k + b) / 2 ^ k = (2 ^ k * 1 + b) / 2 ^ k by simp,
          Nat.mul_add_div hpos]
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hb_div]
      omega
    have hpow : 2 ^ idx = 2 ^ (k + 1) * 2 ^ (idx - (k + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hgt]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_succ]

private theorem testBit_sum_pow_two {n : ℕ} (s : Finset (Fin n)) (idx : ℕ) :
    (∑ i ∈ s, 2 ^ i.1).testBit idx = if h : idx < n then decide (⟨idx, h⟩ ∈ s) else false := by
  classical
  induction s using Finset.induction_on generalizing idx with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hb : (∑ i ∈ s, 2 ^ i.1).testBit a.1 = false := by
      rw [ih a.1]
      simp [a.2, ha]
    rw [testBit_two_pow_add hb, ih idx]
    split_ifs with hlt
    · by_cases hEq : a.1 = idx
      · have : a = ⟨idx, hlt⟩ := Fin.ext hEq
        subst this
        simp
      · have hne : (⟨idx, hlt⟩ : Fin n) ≠ a := fun h => hEq (congrArg Fin.val h).symm
        simp [hEq, hne]
    · have hne : a.1 ≠ idx := fun h => hlt (h ▸ a.2)
      simp [hne]

private theorem sum_pow_two_lt {n : ℕ} (s : Finset (Fin n)) :
    ∑ i ∈ s, 2 ^ i.1 < 2 ^ n := by
  have hle : ∑ i ∈ s, 2 ^ i.1 ≤ ∑ i : Fin n, 2 ^ i.1 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum_range : ∀ m, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hsum : (∑ i : Fin n, 2 ^ i.1) + 1 = 2 ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
    exact hsum_range n
  omega

theorem graphOfMask_adj_iff_testBit {k mask : ℕ} {idx : ℕ} (hidx : idx < (pairList k).length)
    (u v : Fin k) (hp : (pairList k)[idx] = (u.1, v.1)) :
    (graphOfMask k mask).Adj u v ↔ mask.testBit idx = true := by
  have hlt : u.1 < v.1 := (mem_pairList_iff.mp (hp ▸ List.getElem_mem hidx)).1
  have hnd := pairList_nodup k
  change memEdgeListU (edgesOfMask k mask) u.1 v.1 = true ↔ _
  rw [memEdgeListU_eq_true_iff]
  simp only [mem_edgesOfMask_iff]
  constructor
  · rintro ⟨_, ⟨j, hj, hbj, hjp⟩ | ⟨j, hj, hbj, hjp⟩⟩
    · have hjeq : j = idx :=
        (List.Nodup.getElem_inj_iff hnd).mp (hjp.trans hp.symm)
      exact hjeq ▸ hbj
    · have hlt' : v.1 < u.1 := (mem_pairList_iff.mp (hjp ▸ List.getElem_mem hj)).1
      omega
  · intro hb
    exact ⟨by omega, Or.inl ⟨idx, hidx, hb, hp⟩⟩

private theorem graphOfMask_le_iff {k m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ (pairList k).length) :
    graphOfMask k m₁ ≤ graphOfMask k m₂ ↔ (m₁ &&& m₂) = m₁ := by
  have hbit : (m₁ &&& m₂) = m₁ ↔ ∀ idx < (pairList k).length,
      m₁.testBit idx = true → m₂.testBit idx = true := by
    constructor
    · intro h idx _ h1
      have := congrArg (fun n => n.testBit idx) h
      rw [Nat.testBit_and, h1, Bool.true_and] at this
      exact this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro idx
      rw [Nat.testBit_and]
      by_cases hlt : idx < (pairList k).length
      · cases h1 : m₁.testBit idx
        · simp
        · simp [h idx hlt h1]
      · have hge : (pairList k).length ≤ idx := Nat.le_of_not_lt hlt
        have h1 : m₁.testBit idx = false :=
          Nat.testBit_eq_false_of_lt (hm₁.trans_le (Nat.pow_le_pow_right (by decide) hge))
        simp [h1]
  rw [hbit]
  constructor
  · intro hle idx hidx h1
    have hmem := mem_pairList_iff.mp (List.getElem_mem hidx)
    let u : Fin k := ⟨(pairList k)[idx].1, Nat.lt_trans hmem.1 hmem.2⟩
    let v : Fin k := ⟨(pairList k)[idx].2, hmem.2⟩
    have hp : (pairList k)[idx] = (u.1, v.1) := rfl
    have hadj1 : (graphOfMask k m₁).Adj u v := (graphOfMask_adj_iff_testBit hidx u v hp).mpr h1
    exact (graphOfMask_adj_iff_testBit hidx u v hp).mp (hle hadj1)
  · intro h u v huv
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne ((graphOfMask k m₁).ne_of_adj huv)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (u.1, v.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hlt, v.2⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
      have h1 := (graphOfMask_adj_iff_testBit hidx u v hp).mp huv
      exact (graphOfMask_adj_iff_testBit hidx u v hp).mpr (h idx hidx h1)
    · have hmem : (v.1, u.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hgt, u.2⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
      have h1 := (graphOfMask_adj_iff_testBit hidx v u hp).mp huv.symm
      exact ((graphOfMask_adj_iff_testBit hidx v u hp).mpr (h idx hidx h1)).symm

/-- Bijection between edge bitmasks `Fin (2 ^ |pairList k|)` and simple graphs on `Fin k`. -/
noncomputable def graphOfMaskEquiv (k : ℕ) :
    Fin (2 ^ (pairList k).length) ≃ SimpleGraph (Fin k) := by
  classical
  refine
    { toFun := fun m => graphOfMask k m.1
      invFun := fun H =>
        ⟨∑ idx ∈ Finset.univ.filter (fun idx : Fin (pairList k).length =>
            let h := mem_pairList_iff.mp (List.getElem_mem idx.2)
            H.Adj ⟨(pairList k)[idx.1].1, Nat.lt_trans h.1 h.2⟩
              ⟨(pairList k)[idx.1].2, h.2⟩), 2 ^ idx.1, sum_pow_two_lt _⟩
      left_inv := fun m => by
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro idx
        rw [testBit_sum_pow_two]
        by_cases hlt : idx < (pairList k).length
        · simp only [hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem := mem_pairList_iff.mp (List.getElem_mem hlt)
          have hiff := graphOfMask_adj_iff_testBit (mask := m.1) hlt
            ⟨(pairList k)[idx].1, Nat.lt_trans hmem.1 hmem.2⟩
            ⟨(pairList k)[idx].2, hmem.2⟩ rfl
          cases hb : m.1.testBit idx <;> simp [hiff, hb]
        · simp only [hlt, ↓reduceDIte]
          have hge : (pairList k).length ≤ idx := Nat.le_of_not_lt hlt
          exact (Nat.testBit_eq_false_of_lt
            (m.2.trans_le (Nat.pow_le_pow_right (by decide) hge))).symm
      right_inv := fun H => by
        ext u v
        by_cases hne : u.1 = v.1
        · have : u = v := Fin.ext hne
          subst this
          simp
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : (u.1, v.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hlt, v.2⟩
            obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
            rw [graphOfMask_adj_iff_testBit hidx u v hp, testBit_sum_pow_two]
            simp only [hidx, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            have h1 : (⟨(pairList k)[idx].1, Nat.lt_trans
                (mem_pairList_iff.mp (List.getElem_mem hidx)).1
                (mem_pairList_iff.mp (List.getElem_mem hidx)).2⟩ : Fin k) = u :=
              Fin.ext (congrArg Prod.fst hp)
            have h2 : (⟨(pairList k)[idx].2,
                (mem_pairList_iff.mp (List.getElem_mem hidx)).2⟩ : Fin k) = v :=
              Fin.ext (congrArg Prod.snd hp)
            rw [h1, h2]
          · have hmem : (v.1, u.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hgt, u.2⟩
            obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
            rw [SimpleGraph.adj_comm, graphOfMask_adj_iff_testBit hidx v u hp, testBit_sum_pow_two]
            simp only [hidx, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
              decide_eq_true_eq]
            have h1 : (⟨(pairList k)[idx].1, Nat.lt_trans
                (mem_pairList_iff.mp (List.getElem_mem hidx)).1
                (mem_pairList_iff.mp (List.getElem_mem hidx)).2⟩ : Fin k) = v :=
              Fin.ext (congrArg Prod.fst hp)
            have h2 : (⟨(pairList k)[idx].2,
                (mem_pairList_iff.mp (List.getElem_mem hidx)).2⟩ : Fin k) = u :=
              Fin.ext (congrArg Prod.snd hp)
            rw [h1, h2, SimpleGraph.adj_comm] }

theorem graphOfMaskEquiv_apply (k : ℕ) (m : Fin (2 ^ (pairList k).length)) :
    graphOfMaskEquiv k m = graphOfMask k m.1 := by
  unfold graphOfMaskEquiv
  rfl

private theorem popCount_eq_card_edgeFinset (k mask : ℕ) :
    popCount (pairList k).length mask = (graphOfMask k mask).edgeFinset.card := by
  have hfold : ∀ n, popCount n mask =
      ((Finset.range n).filter fun idx => mask.testBit idx = true).card := by
    intro n
    unfold popCount
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      have hnot : n ∉ (Finset.range n).filter (fun idx => mask.testBit idx = true) := by
        simp
      split_ifs with hb
      · rw [Finset.card_insert_of_notMem hnot]
      · rfl
  rw [hfold]
  refine Finset.card_bij (fun idx hidx =>
      let hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      let h := mem_pairList_iff.mp (List.getElem_mem hlt)
      s(⟨((pairList k)[idx]'hlt).1, Nat.lt_trans h.1 h.2⟩,
        ⟨((pairList k)[idx]'hlt).2, h.2⟩)) ?_ ?_ ?_
  · intro idx hidx
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
    have hb := (Finset.mem_filter.mp hidx).2
    rw [SimpleGraph.mem_edgeFinset]
    exact (graphOfMask_adj_iff_testBit hlt _ _ rfl).mpr hb
  · intro a ha b hb hEq
    have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hblt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hma := mem_pairList_iff.mp (List.getElem_mem halt)
    have hmb := mem_pairList_iff.mp (List.getElem_mem hblt)
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp : (pairList k)[a] = (pairList k)[b] :=
        Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
      exact (List.Nodup.getElem_inj_iff (pairList_nodup k)).mp hp
    · have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      dsimp only at h1' h2'
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (graphOfMask k mask).Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (u.1, v.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hlt, v.2⟩
        obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx,
          (graphOfMask_adj_iff_testBit hidx u v hp).mp huv⟩, ?_⟩
        exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (congrArg Prod.fst hp))
          (Fin.ext (congrArg Prod.snd hp))
      · have hmem : (v.1, u.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hgt, u.2⟩
        obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx,
          (graphOfMask_adj_iff_testBit hidx v u hp).mp huv.symm⟩, ?_⟩
        rw [Sym2.eq_swap (a := u) (b := v)]
        exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (congrArg Prod.fst hp))
          (Fin.ext (congrArg Prod.snd hp))

private def graphOfMask_induced_iso (k mask : ℕ) :
    (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k mask)).induced ≃g
      graphOfMask k mask where
  toFun v := ⟨v.1, List.mem_range.mp v.2⟩
  invFun u := ⟨u.1, List.mem_range.mpr u.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    change memEdgeListU (edgesOfMask k mask) u v = true ↔
      (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k mask)).toSimpleGraph.Adj u v
    rw [memEdgeListU_eq_true_iff, Cslib.Complexity.Graph.toSimpleGraph_adj]

private theorem evalRatPartsOf_correct (Φ : GraphInvariant ℚ) (k mask : ℕ) :
    sRatToRat (evalRatPartsOf Φ (List.range k, edgesOfMask k mask)) =
      Φ.eval (graphOfMask k mask) ∧
    (evalRatPartsOf Φ (List.range k, edgesOfMask k mask)).2 ≠ 0 := by
  set q := Φ.eval (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k mask)).induced
  have hden : q.den ≠ 0 := q.den_nz
  refine ⟨?_, hden⟩
  have h1 : sRatToRat (evalRatPartsOf Φ (List.range k, edgesOfMask k mask)) = q := by
    rw [sRatToRat_eq_div]
    unfold evalRatPartsOf
    dsimp only [q]
    have hnum : sIntVal (decide (q.num < 0), q.num.natAbs) = q.num := by
      unfold sIntVal
      dsimp only
      cases hz : q.num with
      | ofNat n => simp
      | negSucc n =>
        have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        simp only [h, decide_true, ↓reduceIte, Int.natAbs_negSucc]
        rw [Int.negSucc_eq]
        omega
    rw [hnum, Rat.num_div_den]
  rw [h1]
  exact Φ.eval_congr (graphOfMask_induced_iso k mask)

theorem altEnumFromTable_correct (Φ : GraphInvariant ℚ) (k maskH : ℕ) :
    sRatToRat (altEnumFromTable (evalTable Φ k) k maskH) = Φ.altEnum (graphOfMask k maskH) ∧
    (altEnumFromTable (evalTable Φ k) k maskH).2 ≠ 0 := by
  classical
  let mLen := (pairList k).length
  let eH := popCount mLen maskH
  let step (acc : SRat) (subMask : ℕ) : SRat :=
    if subMask &&& maskH == subMask then
      let v := ((evalTable Φ k)[subMask]?).getD ((false, 0), 1)
      let eS := popCount mLen subMask
      let term := if (eH + eS) % 2 == 1 then sRatNeg v else v
      sRatAdd acc term
    else acc
  have hfold : ∀ N ≤ 2 ^ mLen,
      sRatToRat ((List.range N).foldl step ((false, 0), 1)) =
        ∑ subMask ∈ (Finset.range N).filter (fun s => (s &&& maskH) = s),
          (-1 : ℚ) ^ (eH + popCount mLen subMask) * Φ.eval (graphOfMask k subMask) ∧
      ((List.range N).foldl step ((false, 0), 1)).2 ≠ 0 := by
    intro N hN
    induction N with
    | zero =>
      simp [sRatToRat_eq_div, sIntVal]
    | succ N ih =>
      obtain ⟨ihval, ihden⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.range_add_one, Finset.filter_insert]
      dsimp only [step]
      have hnot : N ∉ (Finset.range N).filter (fun s => (s &&& maskH) = s) := by simp
      by_cases hsub : (N &&& maskH) = N
      · simp only [hsub, beq_self_eq_true, ↓reduceIte]
        have hNlt : N < (evalTable Φ k).length := by
          simp only [evalTable, List.length_map, List.length_range]
          exact hN
        have hget : ((evalTable Φ k)[N]?).getD ((false, 0), 1) =
            evalRatPartsOf Φ (List.range k, edgesOfMask k N) := by
          rw [List.getElem?_eq_getElem hNlt, Option.getD_some]
          simp [evalTable]
        obtain ⟨hv_eq, hv_den⟩ := evalRatPartsOf_correct Φ k N
        have hterm_den :
            (if (eH + popCount mLen N) % 2 == 1 then
              sRatNeg (evalRatPartsOf Φ (List.range k, edgesOfMask k N))
            else evalRatPartsOf Φ (List.range k, edgesOfMask k N)).2 ≠ 0 := by
          split_ifs <;> exact hv_den
        have hterm_val :
            sRatToRat (if (eH + popCount mLen N) % 2 == 1 then
              sRatNeg (evalRatPartsOf Φ (List.range k, edgesOfMask k N))
            else evalRatPartsOf Φ (List.range k, edgesOfMask k N)) =
              (-1 : ℚ) ^ (eH + popCount mLen N) * Φ.eval (graphOfMask k N) := by
          by_cases hpar : (eH + popCount mLen N) % 2 = 1
          · simp only [hpar, beq_self_eq_true, ↓reduceIte, sRatToRat_neg, hv_eq]
            have hodd : Odd (eH + popCount mLen N) := Nat.odd_iff.mpr hpar
            rw [hodd.neg_one_pow, neg_one_mul]
          · have hev : Even (eH + popCount mLen N) := Nat.even_iff.mpr (by omega)
            simp only [beq_iff_eq, hpar, ↓reduceIte, hv_eq, hev.neg_one_pow, one_mul]
        rw [hget]
        refine ⟨?_, mul_ne_zero ihden hterm_den⟩
        rw [sRatToRat_add ihden hterm_den, ihval, hterm_val, Finset.sum_insert hnot, add_comm]
      · rw [ite_eq_right fun h => absurd (beq_iff_eq.mp h) hsub,
          ite_eq_right fun h => absurd h hsub]
        exact ⟨ihval, ihden⟩
  obtain ⟨hval, hden⟩ := hfold (2 ^ mLen) le_rfl
  refine ⟨?_, hden⟩
  change sRatToRat ((List.range (2 ^ mLen)).foldl step ((false, 0), 1)) = _
  rw [hval, GraphInvariant.altEnum_eq_sum_sub]
  refine Finset.sum_nbij'
    (fun s => (graphOfMask k s).edgeFinset)
    (fun S => (graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) S)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hslt : s < 2 ^ mLen := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hsand : (s &&& maskH) = s := (Finset.mem_filter.mp hs).2
    have hle : graphOfMask k s ≤ graphOfMask k maskH :=
      (graphOfMask_le_iff hslt).mpr hsand
    exact Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono hle)
  · intro S hS
    let s := ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) S)).1
    have hslt : s < 2 ^ mLen := ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) S)).2
    have hgs : graphOfMask k s = edgeSubgraph (Fin k) S :=
      (graphOfMaskEquiv k).apply_symm_apply (edgeSubgraph (Fin k) S)
    have hle : graphOfMask k s ≤ graphOfMask k maskH := by
      rw [hgs]
      intro u v huv
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hS (edgeSubgraph_adj.mp huv).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslt, (graphOfMask_le_iff hslt).mp hle⟩
  · intro s hs
    have hslt : s < 2 ^ mLen := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    rw [edgeSubgraph_edgeFinset]
    exact congrArg Fin.val ((graphOfMaskEquiv k).symm_apply_apply ⟨s, hslt⟩)
  · intro S hS
    have hgs : graphOfMask k ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) S)).1 =
        edgeSubgraph (Fin k) S :=
      (graphOfMaskEquiv k).apply_symm_apply (edgeSubgraph (Fin k) S)
    have hfe : ∀ (G₁ G₂ : SimpleGraph (Fin k)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        G₁ = G₂ → G₁.edgeFinset = G₂.edgeFinset := by
      rintro G₁ _ _ _ rfl
      congr 1
      exact Subsingleton.elim _ _
    rw [hfe _ _ hgs]
    exact edgeFinset_edgeSubgraph_of_subset (Finset.mem_powerset.mp hS)
  · intro s hs
    have hslt : s < 2 ^ mLen := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hsand : (s &&& maskH) = s := (Finset.mem_filter.mp hs).2
    have hle : graphOfMask k s ≤ graphOfMask k maskH :=
      (graphOfMask_le_iff hslt).mpr hsand
    have hcard_le : (graphOfMask k s).edgeFinset.card ≤ (graphOfMask k maskH).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    rw [edgeSubgraph_edgeFinset]
    dsimp only [eH]
    rw [popCount_eq_card_edgeFinset, popCount_eq_card_edgeFinset]
    congr 1
    have hpar : (graphOfMask k maskH).edgeFinset.card + (graphOfMask k s).edgeFinset.card =
        ((graphOfMask k maskH).edgeFinset.card - (graphOfMask k s).edgeFinset.card) +
          2 * (graphOfMask k s).edgeFinset.card := by omega
    rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem foldl_or_eq_any {α : Type*} (l : List α) (p : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc || p x) init = (init || l.any p) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

private theorem foldl_and_eq_all {α : Type*} (l : List α) (p : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && p x) init = (init && l.all p) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

private theorem decodeDigits_length (base len code : ℕ) :
    (decodeDigits base len code).length = len := by
  simp [decodeDigits]

private theorem decodeDigits_getD (base len code i : ℕ) (hi : i < len) :
    ((decodeDigits base len code)[i]?).getD 0 = (code / base ^ i) % base := by
  have hlt : i < (decodeDigits base len code).length := by simp [decodeDigits, hi]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp [decodeDigits]

private theorem isPermList_iff (k : ℕ) (L : List ℕ) :
    isPermList k L = true ↔ L.length = k ∧ ∀ u < k, u ∈ L := by
  unfold isPermList
  simp only [Bool.and_eq_true, decide_eq_true_eq, foldl_and_eq_all, Bool.true_and,
    List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ => forall₂_congr fun u _ => ?_
  rw [foldl_or_eq_any, Bool.false_or, List.any_eq_true]
  exact ⟨fun ⟨x, hx, hEq⟩ => (decide_eq_true_eq.mp hEq) ▸ hx,
    fun hu => ⟨u, hu, decide_eq_true rfl⟩⟩

private theorem perm_of_isPermList {k : ℕ} {L : List ℕ} (hL : isPermList k L = true) :
    Function.Bijective (fun i : Fin k =>
      (⟨(L[i.1]?).getD 0, by
        have ⟨hlen, hsurj⟩ := (isPermList_iff k L).mp hL
        have hsub : L.toFinset = Finset.range k := by
          have h1 : Finset.range k ⊆ L.toFinset := fun u hu =>
            List.mem_toFinset.mpr (hsurj u (Finset.mem_range.mp hu))
          have h2 : L.toFinset.card ≤ (Finset.range k).card := by
            rw [Finset.card_range]
            exact (List.toFinset_card_le L).trans hlen.le
          exact (Finset.eq_of_subset_of_card_le h1 h2).symm
        have hi : i.1 < L.length := hlen.symm ▸ i.2
        rw [List.getElem?_eq_getElem hi, Option.getD_some]
        exact Finset.mem_range.mp (hsub ▸ List.mem_toFinset.mpr (List.getElem_mem hi))⟩ : Fin k))
          := by
  have ⟨hlen, hsurj⟩ := (isPermList_iff k L).mp hL
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun u => ?_, rfl⟩
  obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem (hsurj u.1 u.2)
  refine ⟨⟨i, hlen ▸ hi⟩, Fin.ext ?_⟩
  dsimp only
  rw [List.getElem?_eq_getElem hi, Option.getD_some, hLi]

/-- Permutation on `Fin k` decoded from a valid base-`k` digit code. -/
noncomputable def permOfCode (k : ℕ) (c : {code : Fin (k ^ k) //
    isPermList k (decodeDigits k k code.1) = true}) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective _ (perm_of_isPermList c.2)

theorem permOfCode_apply (k : ℕ) (c : {code : Fin (k ^ k) //
    isPermList k (decodeDigits k k code.1) = true}) (i : Fin k) :
    (permOfCode k c i).1 = ((decodeDigits k k c.1.1)[i.1]?).getD 0 := by
  unfold permOfCode
  rfl

theorem permOfCode_bijective (k : ℕ) : Function.Bijective (permOfCode k) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨fun a b _ => Subtype.ext (Fin.ext (by omega)), fun σ => ?_⟩
    refine ⟨⟨⟨0, by decide⟩, by decide⟩, ?_⟩
    ext i; exact Fin.elim0 i
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    refine ⟨?_, ?_⟩
    · intro a b hab
      apply Subtype.ext; apply Fin.ext
      have hdigits (len x y : ℕ) (hx : x < k ^ len) (hy : y < k ^ len)
          (hd : ∀ i < len, (x / k ^ i) % k = (y / k ^ i) % k) : x = y := by
        induction len generalizing x y with
        | zero => simp at hx hy; omega
        | succ len ih =>
          have h0 : x % k = y % k := by simpa using hd 0 (Nat.succ_pos len)
          have hq : x / k = y / k := ih (x / k) (y / k)
            (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx))
            (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hy))
            fun i hi => by
              have := hd (i + 1) (Nat.succ_lt_succ hi)
              rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
          have hx' := Nat.div_add_mod x k
          have hy' := Nat.div_add_mod y k
          rw [hq, h0] at hx'; omega
      exact hdigits k a.1.1 b.1.1 a.1.2 b.1.2 fun i hi => by
        have hval := congrArg (fun e : Equiv.Perm (Fin k) => (e ⟨i, hi⟩).1) hab
        rwa [permOfCode_apply, permOfCode_apply, decodeDigits_getD _ _ _ _ hi,
          decodeDigits_getD _ _ _ _ hi] at hval
    · intro σ
      let code : ℕ := ∑ i : Fin k, (σ i).1 * k ^ i.1
      have hcode_lt : code < k ^ k := by
        have hle : ∀ n ≤ k, ∑ i ∈ Finset.range n,
            (if h : i < k then (σ ⟨i, h⟩).1 else 0) * k ^ i < k ^ n := by
          intro n _
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, pow_succ']
            have hbound : (if h : n < k then (σ ⟨n, h⟩).1 else 0) ≤ k - 1 := by
              split_ifs with h
              · have := (σ ⟨n, h⟩).2; omega
              · omega
            have hih := ih (by omega)
            have hmul : (if h : n < k then (σ ⟨n, h⟩).1 else 0) * k ^ n ≤ (k - 1) * k ^ n :=
              Nat.mul_le_mul_right _ hbound
            have hsplit : k * k ^ n = (k - 1) * k ^ n + k ^ n := by
              cases k with
              | zero => omega
              | succ k' => simp [Nat.succ_mul, add_comm]
            omega
        have hEq : code = ∑ i ∈ Finset.range k,
            (if h : i < k then (σ ⟨i, h⟩).1 else 0) * k ^ i := by
          dsimp only [code]
          rw [← Fin.sum_univ_eq_sum_range (fun i =>
            (if h : i < k then (σ ⟨i, h⟩).1 else 0) * k ^ i) k]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        rw [hEq]
        exact hle k le_rfl
      have hdig : ∀ i : Fin k, (code / k ^ i.1) % k = (σ i).1 := by
        intro i
        have hsplit : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j < m, f j < k) →
            ∀ j < m, ((∑ r ∈ Finset.range m, f r * k ^ r) / k ^ j) % k = f j := by
          intro m
          induction m with
          | zero => intro _ _ j hj; omega
          | succ m ih =>
            intro f hf j hj
            have hsum_step : ∑ r ∈ Finset.range (m + 1), f r * k ^ r =
                f 0 + k * ∑ r ∈ Finset.range m, f (r + 1) * k ^ r := by
              rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [pow_succ']; ring
            rw [hsum_step]
            cases j with
            | zero =>
              rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos m))]
            | succ j =>
              rw [pow_succ', ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt (hf 0 (Nat.succ_pos m)),
                zero_add]
              exact ih (fun r => f (r + 1)) (fun r hr => hf (r + 1) (Nat.succ_lt_succ hr)) j
                (Nat.lt_of_succ_lt_succ hj)
        have hEq : code = ∑ r ∈ Finset.range k,
            (if h : r < k then (σ ⟨r, h⟩).1 else 0) * k ^ r := by
          dsimp only [code]
          rw [← Fin.sum_univ_eq_sum_range (fun r =>
            (if h : r < k then (σ ⟨r, h⟩).1 else 0) * k ^ r) k]
          refine Finset.sum_congr rfl fun r _ => by simp [r.2]
        rw [hEq, hsplit k _ (fun r hr => by simp [hr]) i.1 i.2]
        simp [i.2]
      have hperm : isPermList k (decodeDigits k k code) = true := by
        rw [isPermList_iff]
        refine ⟨decodeDigits_length k k code, fun u hu => ?_⟩
        let i := σ.symm ⟨u, hu⟩
        have hi : (σ i).1 = u := congrArg Fin.val (σ.apply_symm_apply ⟨u, hu⟩)
        rw [← hi, ← hdig i, ← decodeDigits_getD k k code i.1 i.2]
        have hlt : i.1 < (decodeDigits k k code).length := by rw [decodeDigits_length]; exact i.2
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      refine ⟨⟨⟨code, hcode_lt⟩, hperm⟩, ?_⟩
      ext i
      rw [permOfCode_apply, decodeDigits_getD k k code i.1 i.2, hdig i]

private theorem invCount_eq_card_inversions {k : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true}) :
    invCount k (decodeDigits k k c.1.1) = (Finset.univ.inversions (permOfCode k c)).card := by
  classical
  unfold invCount
  have hlen : ∀ (l : List ℕ) (f : ℕ → List ℕ), (l.flatMap f).length =
      (l.map fun i => (f i).length).sum := fun _ _ => List.length_flatMap
  rw [hlen]
  have hsum_map : ∀ (n : ℕ) (f : ℕ →
    ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  rw [hsum_map]
  have hinner (i : ℕ) :
      ((List.range k).flatMap fun j =>
          if i < j ∧ ((decodeDigits k k c.1.1)[j]?).getD 0 <
              ((decodeDigits k k c.1.1)[i]?).getD 0
          then [1] else []).length =
        ((Finset.range k).filter fun j =>
          i < j ∧ ((decodeDigits k k c.1.1)[j]?).getD 0 <
            ((decodeDigits k k c.1.1)[i]?).getD 0).card := by
    rw [hlen, hsum_map]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [hinner]
  rw [← Fin.sum_univ_eq_sum_range, Finset.inversions_univ, Finset.card_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : ((decodeDigits k k c.1.1)[i.1]?).getD 0 = (permOfCode k c i).1 :=
    (permOfCode_apply k c i).symm
  have hj : ((decodeDigits k k c.1.1)[j.1]?).getD 0 = (permOfCode k c j).1 :=
    (permOfCode_apply k c j).symm
  rw [hi, hj]
  by_cases h : i < j ∧ permOfCode k c j < permOfCode k c i
  · simp [h]
  · simp [h]

theorem invCount_sign_eq {k : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true}) :
    (if invCount k (decodeDigits k k c.1.1) % 2 = 1 then (-1 : ℚ) else 1) =
      ((Equiv.Perm.sign (permOfCode k c) : ℤ) : ℚ) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, ← invCount_eq_card_inversions c]
  push_cast
  by_cases hodd : invCount k (decodeDigits k k c.1.1) % 2 = 1
  · simp [hodd, (Nat.odd_iff.mpr hodd).neg_one_pow]
  · have hev : Even (invCount k (decodeDigits k k c.1.1)) := Nat.even_iff.mpr (by omega)
    simp [hodd, hev.neg_one_pow]

theorem factList_eq_factorial (k : ℕ) : factList k = k.factorial := by
  unfold factList
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Nat.factorial_succ, mul_comm]

private theorem iterPerm_eq_pow {k : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true})
    (r : ℕ) (u : Fin k) :
    iterPerm (decodeDigits k k c.1.1) r u.1 = (((permOfCode k c) ^ r) u).1 := by
  induction r with
  | zero => simp [iterPerm]
  | succ r ih =>
    unfold iterPerm at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      pow_succ', Equiv.Perm.mul_apply, permOfCode_apply]

private theorem orbit_reachable_lt {k : ℕ} (σ : Equiv.Perm (Fin k)) (u v : Fin k)
    (h : (orbitSetoid σ).r u v) : ∃ r < k, (σ ^ r) u = v := by
  classical
  obtain ⟨n, hn⟩ := (orbitSetoid_rel_iff σ u v).mp h
  let r := Nat.find (⟨n, hn⟩ : ∃ m, (σ ^ m) u = v)
  have hr : (σ ^ r) u = v := Nat.find_spec (⟨n, hn⟩ : ∃ m, (σ ^ m) u = v)
  refine ⟨r, ?_, hr⟩
  by_contra hge
  have hk_le : k ≤ r := Nat.le_of_not_lt hge
  have hnotinj : ¬Function.Injective (fun j : Fin (k + 1) => (σ ^ j.1) u) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (by omega)
  let d := b.1 - a.1
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ r := by omega
  have hpow : (σ ^ (r - d)) u = v := by
    have h1 : (σ ^ d) u = u := by
      have ha : (σ ^ a.1) ((σ ^ d) u) = (σ ^ a.1) u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a.1 + d = b.1 by omega, hab]
      exact (σ ^ a.1).injective ha
    have h2 : (σ ^ (r - d)) ((σ ^ d) u) = (σ ^ r) u := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hd_le]
    rw [h1] at h2
    exact h2.trans hr
  have hmin := Nat.find_min (⟨n, hn⟩ : ∃ m, (σ ^ m) u = v) (by omega : r - d < r)
  exact hmin hpow

theorem orbitMin_props {k : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true}) (u : Fin k) :
    let L := decodeDigits k k c.1.1
    let σ := permOfCode k c
    (∃ hlt : orbitMin k L u.1 < k, (orbitSetoid σ).r u ⟨orbitMin k L u.1, hlt⟩) ∧
    ∀ v : Fin k, (orbitSetoid σ).r u v → orbitMin k L u.1 ≤ v.1 := by
  intro L σ
  have hfold : ∀ n ≤ k,
      (∃ r ≤ n, (List.range n).foldl (fun acc r => min acc (iterPerm L r u.1)) u.1 =
        ((σ ^ r) u).1) ∧
      ∀ r < n, (List.range n).foldl (fun acc r => min acc (iterPerm L r u.1)) u.1 ≤
        ((σ ^ r) u).1 := by
    intro n _
    induction n with
    | zero =>
      exact ⟨⟨0, le_rfl, by simp⟩, fun r hr => by omega⟩
    | succ n ih =>
      obtain ⟨⟨r₀, hr₀, heq⟩, hle⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, iterPerm_eq_pow c]
      refine ⟨?_, fun r hr => ?_⟩
      · rcases le_total ((List.range n).foldl (fun acc r => min acc (iterPerm L r u.1)) u.1)
            (((σ ^ n) u).1) with h1 | h2
        · rw [min_eq_left h1]
          exact ⟨r₀, by omega, heq⟩
        · rw [min_eq_right h2]
          exact ⟨n, Nat.le_succ n, rfl⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact (min_le_left _ _).trans (hle r hlt)
        · exact min_le_right _ _
  obtain ⟨⟨r₀, _, heq⟩, hle⟩ := hfold k le_rfl
  unfold orbitMin
  refine ⟨⟨by rw [heq]; exact ((σ ^ r₀) u).2,
    (orbitSetoid_rel_iff σ _ _).mpr ⟨r₀, Fin.ext heq.symm⟩⟩, fun v hv => ?_⟩
  obtain ⟨r, hr, hrv⟩ := orbit_reachable_lt σ u v hv
  simpa [hrv] using hle r hr

theorem orbitMin_eq_iff {k : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true}) (u v : Fin k) :
    orbitMin k (decodeDigits k k c.1.1) u.1 = orbitMin k (decodeDigits k k c.1.1) v.1 ↔
      (orbitSetoid (permOfCode k c)).r u v := by
  set L := decodeDigits k k c.1.1
  set σ := permOfCode k c
  obtain ⟨⟨hu_lt, hu_rel⟩, hu_min⟩ := orbitMin_props c u
  obtain ⟨⟨hv_lt, hv_rel⟩, hv_min⟩ := orbitMin_props c v
  constructor
  · intro hEq
    have hfin : (⟨orbitMin k L u.1, hu_lt⟩ : Fin k) = ⟨orbitMin k L v.1, hv_lt⟩ := Fin.ext hEq
    exact (orbitSetoid σ).trans hu_rel (hfin ▸ (orbitSetoid σ).symm hv_rel)
  · intro huv
    have h1 : orbitMin k L u.1 ≤ orbitMin k L v.1 :=
      hu_min ⟨orbitMin k L v.1, hv_lt⟩ ((orbitSetoid σ).trans huv hv_rel)
    have h2 : orbitMin k L v.1 ≤ orbitMin k L u.1 :=
      hv_min ⟨orbitMin k L u.1, hu_lt⟩ ((orbitSetoid σ).trans ((orbitSetoid σ).symm huv) hu_rel)
    omega

theorem orbitMin_idem {k : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true}) (u : Fin k) :
    orbitMin k (decodeDigits k k c.1.1) (orbitMin k (decodeDigits k k c.1.1) u.1) =
      orbitMin k (decodeDigits k k c.1.1) u.1 := by
  obtain ⟨⟨hlt, hrel⟩, _⟩ := orbitMin_props c u
  exact ((orbitMin_eq_iff c ⟨orbitMin k (decodeDigits k k c.1.1) u.1, hlt⟩ u).mpr
    ((orbitSetoid (permOfCode k c)).symm hrel))

theorem orbitsIndep_iff {k maskH : ℕ}
    (c : {code : Fin (k ^ k) // isPermList k (decodeDigits k k code.1) = true}) :
    orbitsIndep k (edgesOfMask k maskH) (decodeDigits k k c.1.1) = true ↔
      ∀ u v : Fin k, (graphOfMask k maskH).Adj u v → ¬(orbitSetoid (permOfCode k c)).r u v := by
  unfold orbitsIndep
  rw [foldl_and_eq_all, Bool.true_and, List.all_eq_true]
  constructor
  · intro h u v huv hrel
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (u.1, v.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hlt, v.2⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
      have hb := (graphOfMask_adj_iff_testBit hidx u v hp).mp huv
      have he : (u.1, v.1) ∈ edgesOfMask k maskH := mem_edgesOfMask_iff.mpr ⟨idx, hidx, hb, hp⟩
      exact (decide_eq_true_eq.mp (h (u.1, v.1) he)) ((orbitMin_eq_iff c u v).mpr hrel)
    · have hmem : (v.1, u.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hgt, u.2⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
      have hb := (graphOfMask_adj_iff_testBit hidx v u hp).mp huv.symm
      have he : (v.1, u.1) ∈ edgesOfMask k maskH := mem_edgesOfMask_iff.mpr ⟨idx, hidx, hb, hp⟩
      exact (decide_eq_true_eq.mp (h (v.1, u.1) he))
        ((orbitMin_eq_iff c v u).mpr ((orbitSetoid (permOfCode k c)).symm hrel))
  · intro h e he
    obtain ⟨idx, hidx, hb, hp⟩ := mem_edgesOfMask_iff.mp he
    have hmem := mem_pairList_iff.mp (hp ▸ List.getElem_mem hidx)
    let u : Fin k := ⟨e.1, by omega⟩
    let v : Fin k := ⟨e.2, hmem.2⟩
    have huv : (graphOfMask k maskH).Adj u v :=
      (graphOfMask_adj_iff_testBit hidx u v hp).mpr hb
    exact decide_eq_true fun hEq => h u v huv ((orbitMin_eq_iff c u v).mp hEq)

theorem idxInList_eq_idxOf (xs : List ℕ) (x : ℕ) :
    idxInList xs x = xs.idxOf x := by
  unfold idxInList
  suffices h : ∀ (l : List ℕ) (k : ℕ),
      (l.foldl (fun st y =>
        if st.1 then st else if y = x then (true, st.2) else (false, st.2 + 1)) (false, k)).2 =
      k + l.idxOf x by
    simpa using h xs 0
  intro l
  induction l with
  | nil => intro k; simp
  | cons a l ih =>
    intro k
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : a = x
    · subst ha
      have hfix : ∀ (ys : List ℕ) (n : ℕ),
          (ys.foldl (fun st y =>
            if st.1 then st else if y = a then (true, st.2) else (false, st.2 + 1)) (true, n)) =
          (true, n) := by
        intro ys
        induction ys with
        | nil => intro n; rfl
        | cons _ _ ih' => intro n; simpa using ih' n
      simp [hfix]
    · simp only [ha, ↓reduceIte, ih (k + 1), List.idxOf_cons_ne _ ha]
      omega

theorem orbitReps_nodup (k : ℕ) (L : List ℕ) : (orbitReps k L).Nodup := by
  unfold orbitReps
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => by split_ifs <;> simp, ?_⟩
  exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hne x h1 h2 => by
    dsimp only at h1 h2
    split_ifs at h1 h2
    · simp only [List.mem_singleton] at h1 h2
      exact hne (h1.symm.trans h2)
    all_goals simp at h1 h2

theorem mem_orbitReps_iff {k : ℕ} (L : List ℕ) {u : ℕ} :
    u ∈ orbitReps k L ↔ u < k ∧ orbitMin k L u = u := by
  unfold orbitReps
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, hmem⟩
    split_ifs at hmem with hEq
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨ha, hEq⟩
    · simp at hmem
  · rintro ⟨hu, hEq⟩
    exact ⟨u, hu, by simp [hEq]⟩

theorem orbitReps_length_le (k : ℕ) (L : List ℕ) : (orbitReps k L).length ≤ k := by
  have hsub : (orbitReps k L).toFinset ⊆ Finset.range k := fun u hu =>
    Finset.mem_range.mpr ((mem_orbitReps_iff L).mp (List.mem_toFinset.mp hu)).1
  have h1 := List.toFinset_card_of_nodup (orbitReps_nodup k L)
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_range] at h2
  omega

private theorem isVCList_iff (es : List (ℕ × ℕ)) (C : List ℕ) :
    isVCList es C = true ↔ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  unfold isVCList
  rw [foldl_and_eq_all, Bool.true_and, List.all_eq_true]
  refine forall₂_congr fun e _ => ?_
  rw [Bool.or_eq_true, foldl_or_eq_any, foldl_or_eq_any, Bool.false_or, Bool.false_or,
    List.any_eq_true, List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h | h)
    · exact Or.inl ⟨e.1, h, rfl⟩
    · exact Or.inr ⟨e.2, h, rfl⟩

theorem minVertexCover_props {m : ℕ} (F : SimpleGraph (Fin m))
    (es : List (ℕ × ℕ)) (hes_lt : ∀ e ∈ es, e.1 < m ∧ e.2 < m) (hes_ne : ∀ e ∈ es, e.1 ≠ e.2)
    (hes_iff : ∀ u v : Fin m, memEdgeListU es u.1 v.1 = true ↔ F.Adj u v) :
    let C := minVertexCover m es
    C.Nodup ∧ (∀ u ∈ C, u < m) ∧ (∀ u v : Fin m, F.Adj u v → u.1 ∈ C ∨ v.1 ∈ C) ∧
      C.length ≤ F.vertexCoverNum.toNat := by
  classical
  let step (best : List ℕ) (mask : ℕ) : List ℕ :=
    let cand := (List.range m).flatMap fun i => if mask.testBit i then [i] else []
    if isVCList es cand && decide (cand.length < best.length) then cand else best
  have hcand_props (mask : ℕ) :
      let cand := (List.range m).flatMap fun i => if mask.testBit i then [i] else []
      cand.Nodup ∧ ∀ u ∈ cand, u < m := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => by split_ifs <;> simp, ?_⟩
      exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hne x h1 h2 => by
        dsimp only at h1 h2
        split_ifs at h1 h2
        · simp only [List.mem_singleton] at h1 h2; exact hne (h1.symm.trans h2)
        all_goals simp at h1 h2
    · simp only [List.mem_flatMap, List.mem_range] at hu
      rcases hu with ⟨i, hi, hm⟩
      split_ifs at hm
      · simp only [List.mem_singleton] at hm; exact hm ▸ hi
      · simp at hm
  have hinit_vc : isVCList es (List.range m) = true := by
    rw [isVCList_iff]
    intro e he
    exact Or.inl (List.mem_range.mpr (hes_lt e he).1)
  have hinv : ∀ N,
      let best := (List.range N).foldl step (List.range m)
      best.Nodup ∧ (∀ u ∈ best, u < m) ∧ isVCList es best = true ∧
      ∀ mask < N,
        let cand := (List.range m).flatMap fun i => if mask.testBit i then [i] else []
        isVCList es cand = true → best.length ≤ cand.length := by
    intro N
    induction N with
    | zero =>
      exact ⟨List.nodup_range, fun u hu => List.mem_range.mp hu, hinit_vc, fun _ h => by omega⟩
    | succ N ih =>
      obtain ⟨hnd, hlt, hvc, hmin⟩ := ih
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [step]
      set best := (List.range N).foldl step (List.range m)
      set candN := (List.range m).flatMap fun i => if N.testBit i then [i] else []
      by_cases hbetter : isVCList es candN = true ∧ candN.length < best.length
      · have htrue : (isVCList es candN && decide (candN.length < best.length)) = true :=
          (Bool.and_eq_true _ _).mpr ⟨hbetter.1, decide_eq_true hbetter.2⟩
        simp only [htrue, ↓reduceIte]
        refine ⟨(hcand_props N).1, (hcand_props N).2, hbetter.1, fun mask hmask hmvc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmask with hlt' | rfl
        · exact hbetter.2.le.trans (hmin mask hlt' hmvc)
        · exact le_rfl
      · have hcond : (isVCList es candN && decide (candN.length < best.length)) = false := by
          by_cases h1 : isVCList es candN = true
          · have h2 : ¬(candN.length < best.length) := fun h => hbetter ⟨h1, h⟩
            simp [h1, h2]
          · simp [Bool.eq_false_iff.mpr h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hnd, hlt, hvc, fun mask hmask hmvc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmask with hlt' | rfl
        · exact hmin mask hlt' hmvc
        · by_contra hgt
          dsimp only [candN] at hbetter
          exact hbetter ⟨hmvc, by omega⟩
  obtain ⟨hnd, hlt, hvc, hmin⟩ := hinv (2 ^ m)
  refine ⟨hnd, hlt, ?_, ?_⟩
  · intro u v huv
    have hmem := (hes_iff u v).mpr huv
    rw [memEdgeListU_eq_true_iff] at hmem
    rcases hmem.2 with hab | hab
    · exact (isVCList_iff es _).mp hvc (u.1, v.1) hab
    · exact ((isVCList_iff es _).mp hvc (v.1, u.1) hab).symm
  · obtain ⟨S, hScard, hSvc⟩ := F.vertexCoverNum_exists
    let Sf : Finset (Fin m) := Finset.univ.filter fun u => u ∈ S
    have hScoe : (Sf : Set (Fin m)) = S := by ext u; simp [Sf]
    have hSfcard : Sf.card = F.vertexCoverNum.toNat := by
      rw [← hScard, ← hScoe, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
    let mask : ℕ := ∑ i ∈ Sf, 2 ^ i.1
    have hmask_lt : mask < 2 ^ m := sum_pow_two_lt Sf
    let cand := (List.range m).flatMap fun i => if mask.testBit i then [i] else []
    have hcand_mem (i : Fin m) : i.1 ∈ cand ↔ i ∈ Sf := by
      simp only [cand, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨j, hj, hm⟩
        split_ifs at hm with hb
        · simp only [List.mem_singleton] at hm
          have ht := testBit_sum_pow_two Sf j
          rw [hb] at ht; simp only [hj, ↓reduceDIte] at ht
          exact (Fin.ext hm.symm : (⟨j, hj⟩ : Fin m) = i) ▸ decide_eq_true_eq.mp ht.symm
        · simp at hm
      · intro hi
        have ht : mask.testBit i.1 = if h : i.1 < m then decide (⟨i.1, h⟩ ∈ Sf) else false :=
          testBit_sum_pow_two Sf i.1
        simp only [i.2, ↓reduceDIte, decide_eq_true hi] at ht
        exact ⟨i.1, i.2, by simp [ht]⟩
    have hcand_vc : isVCList es cand = true := by
      rw [isVCList_iff]; intro e he
      have ⟨h1, h2⟩ := hes_lt e he
      have hadj : F.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := (hes_iff ⟨e.1, h1⟩ ⟨e.2, h2⟩).mp (by
        rw [memEdgeListU_eq_true_iff]; exact ⟨hes_ne e he, Or.inl he⟩)
      rcases hSvc hadj with hu | hv
      · exact Or.inl ((hcand_mem ⟨e.1, h1⟩).mpr (by simpa [Sf] using hu))
      · exact Or.inr ((hcand_mem ⟨e.2, h2⟩).mpr (by simpa [Sf] using hv))
    have hcand_len : cand.length = Sf.card := by
      rw [← List.toFinset_card_of_nodup (hcand_props mask).1]
      refine Finset.card_bij (fun u hu => ⟨u, (hcand_props mask).2 u (List.mem_toFinset.mp hu)⟩)
        (fun u hu => (hcand_mem ⟨u, _⟩).mp (List.mem_toFinset.mp hu))
        (fun _ _ _ _ hEq => congrArg Fin.val hEq)
        (fun u hu => ⟨u.1, List.mem_toFinset.mpr ((hcand_mem u).mpr hu), Fin.ext rfl⟩)
    exact (hmin mask hmask_lt hcand_vc).trans (by rw [hcand_len, hSfcard])

end PatternPrecomputation

end Papers.arxiv_2407_07051
