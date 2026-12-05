module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2403_02543.AffineCubeInterpPoly
public import Papers.arxiv_2403_02543.AffineCubeRREF
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.FiniteFieldInterp
public import Papers.arxiv_2403_02543.PCPOuterCodec

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Classical Subroutines for `NEXP ⊆ PDQMA` and `NEXP ⊆ DQMA`

This module implements and certifies the polynomial-time classical bit-level fiber projection,
sample-table reconstruction, punctured low-degree verification, and two-query PCP answer
extraction shared by both the `PDQMA` and `DQMA` lower-bound reductions from `NEXP`.

## Main definitions

* `Papers.arxiv_2403_02543.unpackRawUnaryList`, `unpackUnaryList`, `queryToFieldVec`:
  fixed-width binary unpacking into unary field coordinates and Boolean-cube query vectors.
* `Papers.arxiv_2403_02543.fiberPrime`, `fiberElemBits`, `fiberRandBits`, `fiberWitLen`,
  `fiberCoinsLen`, `fiberInLen`, `fiberOutLen`, `pdqmaC0`, `pdqmaBlockLen`, `pdqmaSamples`:
  explicit polynomial-time protocol parameters.
* `Papers.arxiv_2403_02543.fiberMapBits`: classical fiber representative computation compiled
  reversibly in Phase 1.
* `Papers.arxiv_2403_02543.pdqmaAcceptFn`: classical Phase-2 verifier checking `c₀`-hit
  consistency, punctured low-degree extension, and the underlying 2-query PCP verdict.

## Main results

* `Papers.arxiv_2403_02543.computableInPolyTime_fiberMapBits`: `fiberMapBits` is poly-time.
* `Papers.arxiv_2403_02543.computableInPolyTime_pdqmaAcceptFn`: `pdqmaAcceptFn` is poly-time.
* `Papers.arxiv_2403_02543.pointOfCoords_wPrime_eq`: exact RREF coordinate extraction for `w'`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped BigOperators

/-! ### Part 1: Bit-Chunk Unpacking and Query-to-Hypercube Embedding -/

/-- Unpack `count` contiguous `b`-bit MSB-first chunks, capping each at `p` for unary encoding.
A chunk satisfies `< p` iff its capped value is `< p`. -/
@[expose] def unpackRawUnaryList (p b count : ℕ) (bits : List Bool) : List ℕ :=
  (List.range count).map fun i => min p (binaryValue ((bits.drop (i * b)).take b))

theorem unpackRawUnaryList_eq (p b count : ℕ) (bits : List Bool) :
    unpackRawUnaryList p b count bits =
      (List.range count).map fun i => min p (binaryValue ((bits.drop (i * b)).take b)) := rfl

theorem length_unpackRawUnaryList (p b count : ℕ) (bits : List Bool) :
    (unpackRawUnaryList p b count bits).length = count := by
  simp [unpackRawUnaryList]

theorem mem_unpackRawUnaryList_le (p b count : ℕ) (bits : List Bool) :
    ∀ x ∈ unpackRawUnaryList p b count bits, x ≤ p := by
  intro x hx
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
  exact Nat.min_le_left _ _

theorem all_lt_unpackRawUnaryList_iff (p b count : ℕ) (bits : List Bool) :
    (unpackRawUnaryList p b count bits).all (fun x => decide (x < p)) = true ↔
      ∀ i < count, binaryValue ((bits.drop (i * b)).take b) < p := by
  simp only [unpackRawUnaryList, List.all_eq_true, List.mem_map, List.mem_range,
    decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i hi
    exact (min_lt_iff.mp this).resolve_left (lt_irrefl p)
  · exact min_lt_iff.mpr (Or.inr (h i hi))

theorem unpackRawUnaryList_packNatList_append {p b : ℕ} (hp : 0 < p) (hb : p < 2 ^ b)
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < p) (pad : List Bool) :
    unpackRawUnaryList p b xs.length (packNatList p b xs ++ pad) = xs := by
  have hup := unpackNatList_packNatList_append hp hb xs hxs pad
  refine List.ext_getElem (by simp [unpackRawUnaryList]) fun i hi₁ hi₂ => ?_
  have hi : i < xs.length := by simpa [unpackRawUnaryList] using hi₁
  have hsplit : packNatList p b xs =
      packNatList p b (xs.take i) ++
        (binaryWord b (xs[i] % p) ++ packNatList p b (xs.drop (i + 1))) := by
    have hxs_eq : xs = xs.take i ++ (xs[i] :: xs.drop (i + 1)) := by
      simp [List.take_append_drop]
    have hfl := congrArg (List.flatMap fun x => binaryWord b (x % p)) hxs_eq
    simpa only [packNatList_eq, hp.ne', ↓reduceIte, List.flatMap_append,
      List.flatMap_cons] using hfl
  have hlen_pre : (packNatList p b (xs.take i)).length = i * b := by
    rw [length_packNatList hp hb, List.length_take, Nat.min_eq_left hi.le]
  have hlen_mid : (binaryWord b (xs[i] % p)).length = b :=
    length_binaryWord ((Nat.mod_lt _ hp).trans hb)
  have hlt : xs[i] < p := hxs _ (List.getElem_mem hi)
  simp only [unpackRawUnaryList, List.getElem_map, List.getElem_range]
  rw [hsplit, List.append_assoc, List.append_assoc, List.drop_left' hlen_pre,
    List.take_left' hlen_mid, binaryValue_binaryWord, Nat.mod_eq_of_lt hlt,
    Nat.min_eq_right hlt.le]

theorem computableInPolyTime_unpackRawUnaryList {α : Type} {enc : α ↪ List Bool}
    {fp fb fcount : α → ℕ} {fbits : α → List Bool}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hb : ComputableInPolyTime fb enc encUnary)
    (hcount : ComputableInPolyTime fcount enc encUnary)
    (hbits : ComputableInPolyTime fbits enc encBits) :
    ComputableInPolyTime (fun a => unpackRawUnaryList (fp a) (fb a) (fcount a) (fbits a))
      enc (encList encUnary) := by
  unfold unpackRawUnaryList
  refine mapWithInput (f := fun a i =>
    min (fp a) (binaryValue (((fbits a).drop (i * fb a)).take (fb a)))) (range.comp hcount) ?_
  have ha := fst enc encUnary
  have hi := snd enc encUnary
  have hp' := hp.comp ha
  have hb' := hb.comp ha
  have hbits' := hbits.comp ha
  have hchunk := bitsTakeWithInput (bitsDropWithInput hbits' (unary_mul' hi hb')) hb'
  exact binary_min_unary' hp' (bitsBinaryValue.comp hchunk)

/-- Unpack `count` contiguous `b`-bit MSB-first chunks modulo `p` (in unary). -/
@[expose] def unpackUnaryList (p b count : ℕ) (bits : List Bool) : List ℕ :=
  (List.range count).map fun i => modUnary (binaryValue ((bits.drop (i * b)).take b)) p

theorem unpackUnaryList_eq (p b count : ℕ) (bits : List Bool) :
    unpackUnaryList p b count bits =
      (List.range count).map fun i => modUnary (binaryValue ((bits.drop (i * b)).take b)) p := rfl

theorem length_unpackUnaryList (p b count : ℕ) (bits : List Bool) :
    (unpackUnaryList p b count bits).length = count := by
  simp [unpackUnaryList]

theorem mem_unpackUnaryList_lt {p b count : ℕ} (hp : 0 < p) (bits : List Bool) :
    ∀ x ∈ unpackUnaryList p b count bits, x < p := by
  intro x hx
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
  exact modUnary_lt hp

theorem computableInPolyTime_unpackUnaryList {α : Type} {enc : α ↪ List Bool}
    {fp fb fcount : α → ℕ} {fbits : α → List Bool}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hb : ComputableInPolyTime fb enc encUnary)
    (hcount : ComputableInPolyTime fcount enc encUnary)
    (hbits : ComputableInPolyTime fbits enc encBits) :
    ComputableInPolyTime (fun a => unpackUnaryList (fp a) (fb a) (fcount a) (fbits a))
      enc (encList encUnary) := by
  unfold unpackUnaryList
  refine mapWithInput (f := fun a i =>
    modUnary (binaryValue (((fbits a).drop (i * fb a)).take (fb a))) (fp a)) (range.comp hcount) ?_
  have ha := fst enc encUnary
  have hi := snd enc encUnary
  have hp' := hp.comp ha
  have hb' := hb.comp ha
  have hbits' := hbits.comp ha
  have hchunk := bitsTakeWithInput (bitsDropWithInput hbits' (unary_mul' hi hb')) hb'
  exact computableInPolyTime_modUnary_of_binary (bitsBinaryValue.comp hchunk) hp'

/-- Exact bit-vector embedding `Fin N → Bool` of a natural number `q` via `Nat.bits`. -/
@[expose] def bitVecOfNat (N q : ℕ) : Fin N → Bool :=
  fun i => q.bits.getD i.val false

theorem bitVecOfNat_apply (N q : ℕ) (i : Fin N) :
    bitVecOfNat N q i = q.bits.getD i.val false := rfl

theorem bits_getD_eq_testBit (q i : ℕ) : q.bits.getD i false = q.testBit i := by
  induction q using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : n = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n b (fun hn => by
        cases b with
        | false => exact absurd ⟨hn, rfl⟩ h0
        | true => simp)]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getD_cons_succ, Nat.testBit_bit_succ]
        exact ih i

theorem bitVecOfNat_injective_of_lt {N q₁ q₂ : ℕ} (h1 : q₁ < 2 ^ N) (h2 : q₂ < 2 ^ N)
    (heq : bitVecOfNat N q₁ = bitVecOfNat N q₂) : q₁ = q₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · have h := congrFun heq ⟨i, hi⟩
    simp only [bitVecOfNat, bits_getD_eq_testBit] at h
    exact h
  · have hle : 2 ^ N ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 hle),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 hle)]

/-- Embed a query index `q : ℕ` into `{0, 1}^N ⊆ List ℕ` (length `N`). -/
@[expose] def queryToFieldVec (N q : ℕ) : List ℕ :=
  (List.range N).map fun i => if q.bits.getD i false then 1 else 0

theorem length_queryToFieldVec (N q : ℕ) : (queryToFieldVec N q).length = N := by
  simp [queryToFieldVec]

theorem listToVec_queryToFieldVec {N p : ℕ} (q : ℕ) :
    listToVec (N := N) p (queryToFieldVec N q) = bitPoint (bitVecOfNat N q) := by
  funext i
  simp only [listToVec_apply, queryToFieldVec, bitPoint, bitVecOfNat]
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_range]
  cases q.bits.getD i.val false <;> simp

theorem computableInPolyTime_queryToFieldVec {α : Type} {enc : α ↪ List Bool}
    {fN fq : α → ℕ}
    (hN : ComputableInPolyTime fN enc encUnary)
    (hq : ComputableInPolyTime fq enc encNat) :
    ComputableInPolyTime (fun a => queryToFieldVec (fN a) (fq a)) enc (encList encUnary) := by
  unfold queryToFieldVec
  refine mapWithInput (f := fun a i => if (fq a).bits.getD i false then 1 else 0)
    (range.comp hN) ?_
  have hbits : ComputableInPolyTime (fun p : α × ℕ => (fq p.1).bits)
      (encPair enc encUnary) encBits := natBits.comp (hq.comp (fst enc encUnary))
  have hbit := listGetDWithInput (bitsToList.comp hbits) (snd enc encUnary) false
  exact (hbit.ite' (const 1) (const 0)).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_natSize :
    ComputableInPolyTime Nat.size encUnary encUnary := by
  have h := (encoding_length encBits).comp (natBits.comp unary_to_binary)
  exact h.of_enc_eq fun n => congrArg encUnary (by
    simp only [Function.comp_apply, encBits_apply, Nat.size_eq_bits_len])

/-! ### Part 2: Concrete Protocol Parameters -/

/-- Prime field size `p(n) ∈ [M, 2 * M]` with `M = max (max K 10^7) (30000 * N n + 2)`. -/
@[expose] def fiberPrime (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  nextPrime (max (max K (10 ^ 7)) (30000 * N n + 2))

/-- Bit-width `b(n) = (p(n)).size` for a single field element in `ZMod (p n)`. -/
@[expose] def fiberElemBits (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  (fiberPrime K N n).size

/-- Bit-width `B(n) = b(n) + (N n).size + 30` for near-uniform field sampling mod `p(n)`. -/
@[expose] def fiberRandBits (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  fiberElemBits K N n + (N n).size + 30

/-- Witness register length `(N n + 1) * b(n)` holding `(z, y)`. -/
@[expose] def fiberWitLen (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  (N n + 1) * fiberElemBits K N n

/-- Coin register length `C n + 4 * N n * B(n)` holding `(ρ_raw, v₀, v₁, v₂, v₃)`. -/
@[expose] def fiberCoinsLen (K : ℕ) (C N : ℕ → ℕ) (n : ℕ) : ℕ :=
  C n + 4 * N n * fiberRandBits K N n

/-- Total input register length `fiberWitLen + fiberCoinsLen` read by Phase-1 fiber map. -/
@[expose] def fiberInLen (K : ℕ) (C N : ℕ → ℕ) (n : ℕ) : ℕ :=
  fiberWitLen K N n + fiberCoinsLen K C N n

/-- Output register length `1 + N n * b(n)` holding `(ok && zOk, pack(e))`. -/
@[expose] def fiberOutLen (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  1 + N n * fiberElemBits K N n

/-- Consistency hit threshold `c₀ = 7 * b + 20`. -/
@[expose] def pdqmaC0 (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  7 * fiberElemBits K N n + 20

/-- Coupon-collector block length `p ^ 6 * (7 * b + 30)`. -/
@[expose] def pdqmaBlockLen (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  powCap6 (fiberPrime K N n) 6 * (7 * fiberElemBits K N n + 30)

/-- Total Phase-2 samples `c₀ * B_block`. -/
@[expose] def pdqmaSamples (K : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  pdqmaC0 K N n * pdqmaBlockLen K N n

theorem fiberElemBits_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    fiberElemBits K N n = (fiberPrime K N n).size := rfl
theorem fiberRandBits_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    fiberRandBits K N n = fiberElemBits K N n + (N n).size + 30 := rfl
theorem fiberWitLen_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    fiberWitLen K N n = (N n + 1) * fiberElemBits K N n := rfl
theorem fiberCoinsLen_eq (K : ℕ) (C N : ℕ → ℕ) (n : ℕ) :
    fiberCoinsLen K C N n = C n + 4 * N n * fiberRandBits K N n := rfl
theorem fiberInLen_eq (K : ℕ) (C N : ℕ → ℕ) (n : ℕ) :
    fiberInLen K C N n = fiberWitLen K N n + fiberCoinsLen K C N n := rfl
theorem fiberOutLen_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    fiberOutLen K N n = 1 + N n * fiberElemBits K N n := rfl
theorem pdqmaC0_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    pdqmaC0 K N n = 7 * fiberElemBits K N n + 20 := rfl
theorem pdqmaBlockLen_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    pdqmaBlockLen K N n = powCap6 (fiberPrime K N n) 6 * (7 * fiberElemBits K N n + 30) := rfl
theorem pdqmaSamples_eq (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    pdqmaSamples K N n = pdqmaC0 K N n * pdqmaBlockLen K N n := rfl

theorem fiberPrime_spec (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    (fiberPrime K N n).Prime ∧
    K ≤ fiberPrime K N n ∧
    10 ^ 7 ≤ fiberPrime K N n ∧
    30000 * N n + 2 ≤ fiberPrime K N n := by
  have hM : 2 ≤ max (max K (10 ^ 7)) (30000 * N n + 2) :=
    le_trans (by norm_num) (le_trans (le_max_right K (10 ^ 7)) (le_max_left _ _))
  obtain ⟨hpr, hge, _⟩ := nextPrime_spec hM
  refine ⟨hpr, ?_, ?_, ?_⟩
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
  · exact le_trans (le_max_right _ _) hge

theorem fiberPrime_lt_two_pow_elemBits (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    fiberPrime K N n < 2 ^ fiberElemBits K N n :=
  Nat.lt_size_self _

theorem fiberElemBits_ge_24 (K : ℕ) (N : ℕ → ℕ) (n : ℕ) :
    24 ≤ fiberElemBits K N n := by
  have hp := (fiberPrime_spec K N n).2.2.1
  have hlt := fiberPrime_lt_two_pow_elemBits K N n
  by_contra h
  have hle : fiberElemBits K N n ≤ 23 := by omega
  have hpow : 2 ^ fiberElemBits K N n ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hle
  norm_num at hpow
  omega

theorem computableInPolyTime_fiberPrime (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberPrime K N) encUnary encUnary := by
  unfold fiberPrime
  have h1 : ComputableInPolyTime (fun n => 30000 * N n + 2) encUnary encUnary :=
    unary_add' (unary_mul' (const 30000) hN) (const 2)
  have hmax : ComputableInPolyTime (fun n => max (max K (10 ^ 7)) (30000 * N n + 2))
      encUnary encUnary := by
    have hle := binary_le' (const (max K (10 ^ 7))) (unary_to_binary.comp h1)
    exact (hle.ite' h1 (const (max K (10 ^ 7)))).of_enc_eq fun n => congrArg encUnary <| by
      simp only [Function.comp_apply, decide_eq_true_eq]
      split_ifs with h <;> omega
  exact (computableInPolyTime_nextPrime.comp hmax).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_fiberElemBits (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberElemBits K N) encUnary encUnary :=
  (computableInPolyTime_natSize.comp (computableInPolyTime_fiberPrime K hN)).of_enc_eq
    fun _ => congrArg encUnary rfl

theorem computableInPolyTime_fiberRandBits (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberRandBits K N) encUnary encUnary :=
  (unary_add' (unary_add' (computableInPolyTime_fiberElemBits K hN)
    (computableInPolyTime_natSize.comp hN)) (const 30)).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_fiberWitLen (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberWitLen K N) encUnary encUnary :=
  (unary_mul' (unary_add' hN (const 1)) (computableInPolyTime_fiberElemBits K hN)).of_enc_eq
    fun _ => congrArg encUnary rfl

theorem computableInPolyTime_fiberCoinsLen (K : ℕ) {C N : ℕ → ℕ}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberCoinsLen K C N) encUnary encUnary :=
  (unary_add' hC (unary_mul' (unary_mul' (const 4) hN)
    (computableInPolyTime_fiberRandBits K hN))).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_fiberInLen (K : ℕ) {C N : ℕ → ℕ}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberInLen K C N) encUnary encUnary :=
  (unary_add' (computableInPolyTime_fiberWitLen K hN)
    (computableInPolyTime_fiberCoinsLen K hC hN)).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_fiberOutLen (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberOutLen K N) encUnary encUnary :=
  (unary_add' (const 1) (unary_mul' hN (computableInPolyTime_fiberElemBits K hN))).of_enc_eq
    fun _ => congrArg encUnary rfl

theorem computableInPolyTime_pdqmaC0 (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (pdqmaC0 K N) encUnary encUnary :=
  (unary_add' (unary_mul' (const 7) (computableInPolyTime_fiberElemBits K hN))
    (const 20)).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_pdqmaBlockLen (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (pdqmaBlockLen K N) encUnary encUnary :=
  (unary_mul' (computableInPolyTime_powCap6.comp
      ((computableInPolyTime_fiberPrime K hN).prod (const 6)))
    (unary_add' (unary_mul' (const 7) (computableInPolyTime_fiberElemBits K hN))
      (const 30))).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_pdqmaSamples (K : ℕ) {N : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (pdqmaSamples K N) encUnary encUnary :=
  (unary_mul' (computableInPolyTime_pdqmaC0 K hN)
    (computableInPolyTime_pdqmaBlockLen K hN)).of_enc_eq fun _ => congrArg encUnary rfl

/-! ### Part 3: Classical Fiber Representative Map `fiberMapBits` -/

/-- Extract the four `ZMod p` direction vectors `(v₀, v₁, v₂, v₃)` from the coin bits. -/
@[expose] def extractDirsNat (p B NN : ℕ) (vBits : List Bool) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  (unpackUnaryList p B NN vBits,
   unpackUnaryList p B NN (vBits.drop (NN * B)),
   unpackUnaryList p B NN (vBits.drop (2 * NN * B)),
   unpackUnaryList p B NN (vBits.drop (3 * NN * B)))

/-- Build the canonical 5-vector RREF basis `U` from `x`, `ρ`, and `vBits`. -/
@[expose] def buildFiberBasisNat (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (p B NN : ℕ) (x ρ vBits : List Bool) : List (ℕ × List ℕ) :=
  let qs := V_pcp.queries (x, ρ)
  let w := queryToFieldVec NN (qs.getD 0 0)
  let w' := queryToFieldVec NN (qs.getD 1 0)
  let dirs := extractDirsNat p B NN vBits
  rrefBasis5Nat p (vecSubMod p w' w) dirs.1 dirs.2.1 dirs.2.2.1 dirs.2.2.2

/-- Phase-1 classical fiber projection `(n, inp ++ x) ↦ (ok && zOk) :: packNatList p b e`. -/
@[expose] def fiberMapBits (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (q : ℕ × List Bool) : List Bool :=
  let n := q.1
  let inp := q.2.take (fiberInLen K C N n)
  let x := q.2.drop (fiberInLen K C N n)
  let p := fiberPrime K N n
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let z := unpackRawUnaryList p b NN (inp.take (NN * b))
  let zOk := z.all fun a => decide (a < p)
  let ρ := (inp.drop W).take (min (C n) (V_pcp.coins x))
  let vBits := inp.drop (W + C n)
  let qs := V_pcp.queries (x, ρ)
  let w := queryToFieldVec NN (qs.getD 0 0)
  let U := buildFiberBasisNat K V_pcp p B NN x ρ vBits
  let res := canonRepNat p U w z
  (res.1 && zOk) :: packNatList p b res.2

theorem extractDirsNat_eq (p B NN : ℕ) (vBits : List Bool) :
    extractDirsNat p B NN vBits =
      (unpackUnaryList p B NN vBits, unpackUnaryList p B NN (vBits.drop (NN * B)),
       unpackUnaryList p B NN (vBits.drop (2 * NN * B)),
       unpackUnaryList p B NN (vBits.drop (3 * NN * B))) := rfl

theorem buildFiberBasisNat_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (p B NN : ℕ) (x ρ vBits : List Bool) :
    buildFiberBasisNat K V_pcp p B NN x ρ vBits =
      let qs := V_pcp.queries (x, ρ)
      let w := queryToFieldVec NN (qs.getD 0 0)
      let w' := queryToFieldVec NN (qs.getD 1 0)
      let dirs := extractDirsNat p B NN vBits
      rrefBasis5Nat p (vecSubMod p w' w) dirs.1 dirs.2.1 dirs.2.2.1 dirs.2.2.2 := rfl

theorem fiberMapBits_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (q : ℕ × List Bool) :
    fiberMapBits K V_pcp C N q =
      let n := q.1; let inp := q.2.take (fiberInLen K C N n)
      let x := q.2.drop (fiberInLen K C N n); let p := fiberPrime K N n
      let b := fiberElemBits K N n; let B := fiberRandBits K N n
      let NN := N n; let W := fiberWitLen K N n
      let z := unpackRawUnaryList p b NN (inp.take (NN * b))
      let zOk := z.all fun a => decide (a < p)
      let ρ := (inp.drop W).take (min (C n) (V_pcp.coins x))
      let vBits := inp.drop (W + C n)
      let qs := V_pcp.queries (x, ρ); let w := queryToFieldVec NN (qs.getD 0 0)
      let U := buildFiberBasisNat K V_pcp p B NN x ρ vBits
      let res := canonRepNat p U w z
      (res.1 && zOk) :: packNatList p b res.2 := rfl

theorem length_fiberMapBits (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (q : ℕ × List Bool) :
    (fiberMapBits K V_pcp C N q).length = fiberOutLen K N q.1 := by
  have hp := (fiberPrime_spec K N q.1).1.pos
  have hb := fiberPrime_lt_two_pow_elemBits K N q.1
  unfold fiberMapBits fiberOutLen
  dsimp only
  rw [List.length_cons, length_packNatList hp hb, canonRepNat_length, length_unpackRawUnaryList,
    add_comm]

theorem computableInPolyTime_buildFiberBasisNat (K : ℕ)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV : V_pcp.PolyTime encBits (encFin K))
    {α : Type} {enc : α ↪ List Bool}
    {fp fB fNN : α → ℕ} {fx fρ fv : α → List Bool}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hB : ComputableInPolyTime fB enc encUnary)
    (hNN : ComputableInPolyTime fNN enc encUnary)
    (hx : ComputableInPolyTime fx enc encBits)
    (hρ : ComputableInPolyTime fρ enc encBits)
    (hv : ComputableInPolyTime fv enc encBits) :
    ComputableInPolyTime
      (fun a => buildFiberBasisNat K V_pcp (fp a) (fB a) (fNN a) (fx a) (fρ a) (fv a))
      enc encBasisNat := by
  have hqs := hV.queries.comp (hx.prod hρ)
  have hq0 := listGetDWithInput hqs (const 0) 0
  have hq1 := listGetDWithInput hqs (const 1) 0
  have hw := computableInPolyTime_queryToFieldVec hNN hq0
  have hw' := computableInPolyTime_queryToFieldVec hNN hq1
  have hdiff := computableInPolyTime_vecSubMod.comp (hp.prod (hw'.prod hw))
  have hNB := unary_mul' hNN hB
  have h2NB := unary_mul' (unary_mul' (const 2) hNN) hB
  have h3NB := unary_mul' (unary_mul' (const 3) hNN) hB
  have hv0 := computableInPolyTime_unpackUnaryList hp hB hNN hv
  have hv1 := computableInPolyTime_unpackUnaryList hp hB hNN (bitsDropWithInput hv hNB)
  have hv2 := computableInPolyTime_unpackUnaryList hp hB hNN (bitsDropWithInput hv h2NB)
  have hv3 := computableInPolyTime_unpackUnaryList hp hB hNN (bitsDropWithInput hv h3NB)
  exact (computableInPolyTime_rrefBasis5Nat.comp
    (hp.prod (hdiff.prod (hv0.prod (hv1.prod (hv2.prod hv3)))))).of_enc_eq fun _ =>
      congrArg encBasisNat (by simp only [Function.comp_apply]; rfl)

private theorem list_unary_to_binary {α : Type} {enc : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encUnary)) :
    ComputableInPolyTime f enc (encList encNat) :=
  (mapWithInput (f := fun _ x => x) hf (unary_to_binary.comp (snd enc encUnary))).of_enc_eq
    fun a => congrArg (encList encNat) (List.map_id (f a)).symm

private theorem computableInPolyTime_allLt {α : Type} {enc : α ↪ List Bool}
    {fp : α → ℕ} {fl : α → List ℕ}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hl : ComputableInPolyTime fl enc (encList encUnary)) :
    ComputableInPolyTime (fun a => (fl a).all fun x => decide (x < fp a)) enc encBool :=
  allWith (test := fun r : ℕ × ℕ => decide (r.2 < r.1))
    (binary_lt' (unary_to_binary.comp (snd encUnary encUnary))
      (unary_to_binary.comp (fst encUnary encUnary)))
    hp hl

theorem computableInPolyTime_fiberMapBits (K : ℕ)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV : V_pcp.PolyTime encBits (encFin K))
    {C N : ℕ → ℕ}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fiberMapBits K V_pcp C N) (encPair encUnary encBits) encBits := by
  let encIn := encPair encUnary encBits
  have hn : ComputableInPolyTime (fun q : ℕ × List Bool => q.1) encIn encUnary := fst _ _
  have hq2 : ComputableInPolyTime (fun q : ℕ × List Bool => q.2) encIn encBits := snd _ _
  have hinLen := (computableInPolyTime_fiberInLen K hC hN).comp hn
  have hinp := bitsTakeWithInput hq2 hinLen
  have hx := bitsDropWithInput hq2 hinLen
  have hp := (computableInPolyTime_fiberPrime K hN).comp hn
  have hb := (computableInPolyTime_fiberElemBits K hN).comp hn
  have hB := (computableInPolyTime_fiberRandBits K hN).comp hn
  have hNN := hN.comp hn
  have hW := (computableInPolyTime_fiberWitLen K hN).comp hn
  have hNb := unary_mul' hNN hb
  have hz := computableInPolyTime_unpackRawUnaryList hp hb hNN (bitsTakeWithInput hinp hNb)
  have hzOk := computableInPolyTime_allLt hp hz
  have hcoins := binary_min_unary' (hC.comp hn) (hV.coins.comp hx)
  have hρ := bitsTakeWithInput (bitsDropWithInput hinp hW) hcoins
  have hvBits := bitsDropWithInput hinp (unary_add' hW (hC.comp hn))
  have hqs := hV.queries.comp (hx.prod hρ)
  have hw := computableInPolyTime_queryToFieldVec hNN (listGetDWithInput hqs (const 0) 0)
  have hU := computableInPolyTime_buildFiberBasisNat K V_pcp hV hp hB hNN hx hρ hvBits
  have hres := computableInPolyTime_canonRepNat.comp (((hp.prod hU).prod hw).prod hz)
  have hok := (fst encBool (encList encUnary)).comp hres
  have he := (snd encBool (encList encUnary)).comp hres
  have hflag := bool_and' hok hzOk
  have heBin := list_unary_to_binary he
  have hpack := computableInPolyTime_packNatList (unary_to_binary.comp hp) hb heBin
  exact (bitsCons hflag hpack).of_enc_eq fun _ =>
    congrArg encBits (by unfold fiberMapBits; simp only [Function.comp_apply])

/-! ### Part 4: RREF Coordinate Extraction for `w'` and Two-Query PCP Answer Packing -/

/-- Grid index of `w'` in the `(r + 1)`-dimensional base-`p` coordinate table of `B(e)` (`t_r = 0`),
computed using the RREF pivot coordinates of `w' - w`. -/
@[expose] def idxOfWPrimeNat (p : ℕ) (U : List (ℕ × List ℕ)) (w w' : List ℕ) : ℕ :=
  let diffW := vecSubMod p w' w
  min (powCap6 p 6) ((U.zipIdx.map fun row => diffW.getD row.1.1 0 * powCap6 p row.2).sum)

/-- Exact coordinate vector of `w'` in `B(e)`: `(w' - w)` on each RREF pivot, `0` on `e`. -/
@[expose] def coordsOfWPrime {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (w w' : Fin N → F) : Fin (U.length + 1) → F :=
  Fin.snoc (fun i : Fin U.length => (w' - w) (U[i]).1) 0

theorem coordsOfWPrime_eq {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (w w' : Fin N → F) :
    coordsOfWPrime U w w' = Fin.snoc (fun i : Fin U.length => (w' - w) (U[i]).1) 0 := rfl

theorem pointOfCoords_wPrime_eq {N : ℕ} {F : Type*} [Field F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) {w w' e : Fin N → F}
    (hmem : InBasisSpan U (w' - w)) :
    pointOfCoords U w e (coordsOfWPrime U w w') = w' := by
  obtain ⟨c, hc⟩ := hmem
  rw [pointOfCoords_eq]; unfold coordsOfWPrime
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
  have hcoeff (i : Fin U.length) : (w' - w) (U[i]).1 = c i := by
    rw [hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hU.2, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hcoeff, ← hc]
  abel

theorem idxOfWPrimeNat_eq_gridIdx {N p : ℕ} [Fact p.Prime]
    (U : List (ℕ × List ℕ)) (hUlen : U.length ≤ 5)
    (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N) {w w' : List ℕ}
    (_hw : w.length = N) (hw' : w'.length = N) :
    let Uz := basisToZMod (N := N) p U
    let c := coordsOfWPrime Uz (listToVec p w) (listToVec p w')
    idxOfWPrimeNat p U w w' = gridIdx p (fun i => ⟨(c i).val, (c i).val_lt⟩) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hlenZ : (basisToZMod (N := N) p U).length = U.length := basisToZMod_length U hU
  set Uz := basisToZMod (N := N) p U
  set c := coordsOfWPrime Uz (listToVec p w) (listToVec p w')
  set α : Fin (Uz.length + 1) → Fin p := fun i => ⟨(c i).val, (c i).val_lt⟩
  have hsum_eq :
      ((U.zipIdx.map fun row => (vecSubMod p w' w).getD row.1.1 0 * powCap6 p row.2).sum) =
        gridIdx p α := by
    have hfn : (U.zipIdx.map fun row => (vecSubMod p w' w).getD row.1.1 0 * powCap6 p row.2) =
        List.ofFn fun i : Fin U.length =>
          (vecSubMod p w' w).getD (U[i]).1 0 * p ^ i.val := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_map, List.length_zipIdx] at hi
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn,
        powCap6_eq_pow (by omega : i ≤ 6)]
      rfl
    rw [hfn, List.sum_ofFn, gridIdx_eq]
    rw [Fin.sum_univ_castSucc]
    have hlast : (α (Fin.last Uz.length)).val = 0 := by
      simp [α, c, coordsOfWPrime]
    rw [hlast, zero_mul, add_zero]
    let eqv : Fin U.length ≃ Fin Uz.length := finCongr hlenZ.symm
    refine Fintype.sum_equiv eqv _ _ fun i => ?_
    have hval_i : (eqv i).val = i.val := rfl
    have hpiv : (Uz[eqv i]).1.val = (U[i]).1 := by
      have haux : ∀ (L : List (ℕ × List ℕ)) (hL : ∀ row ∈ L, row.1 < N ∧ row.2.length = N),
          ∀ (idx : ℕ) (hidx : idx < L.length),
            ((basisToZMod (N := N) p L)[idx]'(by rw [basisToZMod_length L hL]; exact hidx)).1.val =
              (L[idx]'hidx).1 := by
        intro L
        induction L with
        | nil => intro _ idx hidx; simp at hidx
        | cons r Ls ih =>
          intro hLr idx hidx
          have hr := hLr r List.mem_cons_self
          have hLs : ∀ row ∈ Ls, row.1 < N ∧ row.2.length = N :=
            fun row hrow => hLr row (List.mem_cons_of_mem _ hrow)
          cases idx with
          | zero => simp [basisToZMod_eq, hr.1]
          | succ idx' =>
            simp only [basisToZMod_eq, List.filterMap_cons, hr.1, ↓reduceDIte,
              List.getElem_cons_succ]
            exact ih hLs idx' (Nat.lt_of_succ_lt_succ hidx)
      exact haux U hU i.val i.isLt
    have hlt_diff : (U[i]).1 < (vecSubMod p w' w).length := by
      rw [vecSubMod_length, hw']; exact (hU _ (List.getElem_mem i.isLt)).1
    have hent_lt : (vecSubMod p w' w).getD (U[i]).1 0 < p := by
      rw [List.getD_eq_getElem _ _ hlt_diff]
      have hmem : (vecSubMod p w' w)[(U[i]).1]'hlt_diff ∈ vecSubMod p w' w := List.getElem_mem _
      obtain ⟨_, -, heq⟩ := List.mem_map.mp hmem
      rw [← heq]; exact modUnary_lt hp_pos
    have hcast : ((vecSubMod p w' w).getD (U[i]).1 0 : ZMod p) = c (eqv i).castSucc := by
      have hsub := listToVec_vecSubMod (N := N) hp_pos (u := w') (v := w) hw'
      have hpt := congrFun hsub (Uz[eqv i]).1
      simp only [c, coordsOfWPrime, Fin.snoc_castSucc]
      simpa only [listToVec_apply, hpiv, Pi.sub_apply] using hpt
    have hval_eq : (vecSubMod p w' w).getD (U[i]).1 0 = (α (eqv i).castSucc).val := by
      dsimp only [α]
      rw [← hcast, ZMod.val_natCast_of_lt hent_lt]
    rw [hval_eq, Fin.val_castSucc, hval_i]
  unfold idxOfWPrimeNat
  dsimp only
  rw [hsum_eq]
  have hlt : gridIdx p α < powCap6 p 6 := by
    rw [powCap6_eq_pow le_rfl]
    calc gridIdx p α < p ^ (Uz.length + 1) := gridIdx_lt hp_pos α
      _ ≤ p ^ 6 := Nat.pow_le_pow_right hp_pos (by omega)
  exact Nat.min_eq_right hlt.le

theorem computableInPolyTime_idxOfWPrimeNat {α : Type} {enc : α ↪ List Bool}
    {fp : α → ℕ} {fU : α → List (ℕ × List ℕ)} {fw fw' : α → List ℕ}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hU : ComputableInPolyTime fU enc encBasisNat)
    (hw : ComputableInPolyTime fw enc (encList encUnary))
    (hw' : ComputableInPolyTime fw' enc (encList encUnary)) :
    ComputableInPolyTime (fun a => idxOfWPrimeNat (fp a) (fU a) (fw a) (fw' a))
      enc encUnary := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  have hU' : ComputableInPolyTime fU enc (encList encRow) := hU.of_enc_eq fun _ => rfl
  have hdiff := computableInPolyTime_vecSubMod.comp (hp.prod (hw'.prod hw))
  have hlenU := (length_list encRow).comp hU'
  have hterms : ComputableInPolyTime
      (fun a => (List.range (fU a).length).map fun i =>
        (vecSubMod (fp a) (fw' a) (fw a)).getD ((fU a).getD i (0, [])).1 0 * powCap6 (fp a) i)
      enc (encList encNat) := by
    refine mapWithInput (f := fun a i =>
      (vecSubMod (fp a) (fw' a) (fw a)).getD ((fU a).getD i (0, [])).1 0 * powCap6 (fp a) i)
      (range.comp hlenU) ?_
    have ha := fst enc encUnary
    have hi := snd enc encUnary
    have hrow := listGetDWithInput (hU'.comp ha) hi (0, [])
    have hpiv := (fst encUnary encL).comp hrow
    have hval := listGetDWithInput (hdiff.comp ha) hpiv 0
    have hpow := computableInPolyTime_powCap6.comp ((hp.comp ha).prod hi)
    exact binary_mul.comp ((unary_to_binary.comp hval).prod (unary_to_binary.comp hpow))
  have hsum := binary_sum.comp hterms
  have hcap := computableInPolyTime_powCap6.comp (hp.prod (const 6))
  exact (binary_min_unary' hcap hsum).of_enc_eq fun a => congrArg encUnary <| by
    unfold idxOfWPrimeNat
    dsimp only [Function.comp_apply]
    congr 1
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_zipIdx] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add]
    rw [List.getD_eq_getElem _ _ hi]

/-- Construct a `List (Fin K)` of length matching `qs` (`≤ 2`) from extracted values `v0, v1`. -/
@[expose] def evalTwoFin (K : ℕ) (hK : 0 < K) (qs : List ℕ) (v0 v1 : ℕ) : List (Fin K) :=
  if qs.length == 0 then []
  else if qs.length == 1 then [⟨v0 % K, Nat.mod_lt v0 hK⟩]
  else if qs.length == 2 then [⟨v0 % K, Nat.mod_lt v0 hK⟩, ⟨v1 % K, Nat.mod_lt v1 hK⟩]
  else []

theorem evalTwoFin_eq_map {K : ℕ} (hK : 0 < K) {qs : List ℕ} (hqs : qs.length ≤ 2)
    (pf : ℕ → Fin K) {v0 v1 : ℕ}
    (h0 : qs.length ≥ 1 → v0 = (pf (qs.getD 0 0)).val)
    (h1 : qs.length = 2 → v1 = (pf (qs.getD 1 0)).val) :
    evalTwoFin K hK qs v0 v1 = qs.map pf := by
  rcases qs with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, rest⟩⟩⟩
  · simp [evalTwoFin]
  · simp only [evalTwoFin, List.length_cons, List.length_nil, zero_add, beq_self_eq_true,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    congr 1
    apply Fin.ext
    rw [h0 (by simp)]
    simp [Nat.mod_eq_of_lt (pf q0).isLt]
  · simp only [evalTwoFin, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    congr 1
    · apply Fin.ext
      rw [h0 (by simp)]
      simp [Nat.mod_eq_of_lt (pf q0).isLt]
    · congr 1
      apply Fin.ext
      rw [h1 rfl]
      simp [Nat.mod_eq_of_lt (pf q1).isLt]
  · simp at hqs

theorem computableInPolyTime_evalTwoFin (K : ℕ) (hK : 0 < K)
    {α : Type} {enc : α ↪ List Bool}
    {fqs : α → List ℕ} {fv0 fv1 : α → ℕ}
    (hqs : ComputableInPolyTime fqs enc (encList encNat))
    (hv0 : ComputableInPolyTime fv0 enc encUnary)
    (hv1 : ComputableInPolyTime fv1 enc encUnary) :
    ComputableInPolyTime (fun a => evalTwoFin K hK (fqs a) (fv0 a) (fv1 a))
      enc (encList (encFin K)) := by
  have hlen := (length_list encNat).comp hqs
  have h0 := unary_beq hlen (const 0)
  have h1 := unary_beq hlen (const 1)
  have h2 := unary_beq hlen (const 2)
  have hf0 : ComputableInPolyTime (fun a => (⟨fv0 a % K, Nat.mod_lt _ hK⟩ : Fin K))
      enc (encFin K) :=
    (binary_mod' (unary_to_binary.comp hv0) (const K)).of_enc_eq fun _ => rfl
  have hf1 : ComputableInPolyTime (fun a => (⟨fv1 a % K, Nat.mod_lt _ hK⟩ : Fin K))
      enc (encFin K) :=
    (binary_mod' (unary_to_binary.comp hv1) (const K)).of_enc_eq fun _ => rfl
  have hnil : ComputableInPolyTime (fun _ : α => ([] : List (Fin K))) enc (encList (encFin K)) :=
    const []
  have hsing := ComputableInPolyTime.cons' hf0 hnil
  have hpair := ComputableInPolyTime.cons' hf0 (ComputableInPolyTime.cons' hf1 hnil)
  exact (h0.ite' hnil (h1.ite' hsing (h2.ite' hpair hnil))).of_enc_eq fun a => by
    unfold evalTwoFin
    dsimp only [Function.comp_apply]

/-! ### Part 5: Phase-2 Sample-Table Reconstruction and Verification `pdqmaAcceptFn` -/

/-- Single grid-index entry of the Phase-2 punctured sample-table check. -/
@[expose] def pdqmaGridEntry (p c0 : ℕ) (U : List (ℕ × List ℕ)) (w e : List ℕ)
    (zyList : List (List ℕ × ℕ)) (idx : ℕ) : Bool × ℕ :=
  let r := U.length
  let step := powCap6 p r
  if idx / step = 0 then (true, 0)
  else
    let t := (List.range (r + 1)).map fun a => modUnary (idx / powCap6 p a) p
    let zPt := pointOfCoordsNat p U w e t
    let hits := zyList.filter fun zy => zy.1 == zPt
    let y0 := (hits.getD 0 ([], 0)).2
    (decide (c0 ≤ hits.length) && hits.all (fun zy => zy.2 == y0), y0)

theorem pdqmaGridEntry_eq (p c0 : ℕ) (U : List (ℕ × List ℕ)) (w e : List ℕ)
    (zyList : List (List ℕ × ℕ)) (idx : ℕ) :
    pdqmaGridEntry p c0 U w e zyList idx =
      let r := U.length; let step := powCap6 p r
      if idx / step = 0 then (true, 0)
      else
        let t := (List.range (r + 1)).map fun a => modUnary (idx / powCap6 p a) p
        let zPt := pointOfCoordsNat p U w e t
        let hits := zyList.filter fun zy => zy.1 == zPt
        let y0 := (hits.getD 0 ([], 0)).2
        (decide (c0 ≤ hits.length) && hits.all (fun zy => zy.2 == y0), y0) := rfl

private abbrev GridIn : Type :=
  (((ℕ × ℕ) × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List (List ℕ × ℕ)

private def encGridIn : GridIn ↪ List Bool :=
  let encL := encList encUnary
  encPair (encPair (encPair (encPair encUnary encUnary) encBasisNat) (encPair encL encL))
    (encList (encPair encL encUnary))

private def pdqmaGridEntryNonzero (g : GridIn) (idx : ℕ) : Bool × ℕ :=
  let p := g.1.1.1.1
  let c0 := g.1.1.1.2
  let U := g.1.1.2
  let w := g.1.2.1
  let e := g.1.2.2
  let zyList := g.2
  let r := U.length
  let t := (List.range (r + 1)).map fun a => modUnary (idx / powCap6 p a) p
  let zPt := pointOfCoordsNat p U w e t
  let hits := zyList.filter fun zy => zy.1 == zPt
  let y0 := (hits.getD 0 ([], 0)).2
  (decide (c0 ≤ hits.length) && hits.all (fun zy => zy.2 == y0), y0)

private theorem computableInPolyTime_pdqmaGridEntryNonzero :
    ComputableInPolyTime (fun q : GridIn × ℕ => pdqmaGridEntryNonzero q.1 q.2)
      (encPair encGridIn encUnary) (encPair encBool encUnary) := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  let encZY := encPair encL encUnary
  let encP := encPair encGridIn encUnary
  have hg : ComputableInPolyTime (fun q : GridIn × ℕ => q.1) encP encGridIn := fst _ _
  have hidx : ComputableInPolyTime (fun q : GridIn × ℕ => q.2) encP encUnary := snd _ _
  have hg1 := (fst _ _).comp hg
  have hg11 := (fst _ _).comp hg1
  have hp : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.1.1.1.1) encP encUnary :=
    (fst _ _).comp ((fst _ _).comp hg11)
  have hc0 : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.1.1.1.2) encP encUnary :=
    (snd _ _).comp ((fst _ _).comp hg11)
  have hU : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.1.1.2) encP encBasisNat :=
    (snd _ _).comp hg11
  have hU' : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.1.1.2) encP (encList encRow) :=
    hU.of_enc_eq fun _ => rfl
  have hw : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.1.2.1) encP encL :=
    (fst _ _).comp ((snd _ _).comp hg1)
  have he : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.1.2.2) encP encL :=
    (snd _ _).comp ((snd _ _).comp hg1)
  have hzy : ComputableInPolyTime (fun q : GridIn × ℕ => q.1.2) encP (encList encZY) :=
    (snd _ _).comp hg
  have hr1 := unary_add' ((length_list encRow).comp hU') (const 1)
  have ht : ComputableInPolyTime
      (fun q : GridIn × ℕ =>
        (List.range (q.1.1.1.2.length + 1)).map fun a =>
          modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1) encP encL := by
    refine mapWithInput (f := fun q a => modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1)
      (range.comp hr1) ?_
    have hq := fst encP encUnary
    have ha := snd encP encUnary
    have hpA := hp.comp hq
    have hpow := computableInPolyTime_powCap6.comp (hpA.prod ha)
    have hdiv := binary_div' (unary_to_binary.comp (hidx.comp hq)) (unary_to_binary.comp hpow)
    exact computableInPolyTime_modUnary_of_binary hdiv hpA
  have hzPt := computableInPolyTime_pointOfCoordsNat.comp (((hp.prod hU).prod (hw.prod he)).prod ht)
  have hhits : ComputableInPolyTime
      (fun q : GridIn × ℕ =>
        q.1.2.filter fun zy =>
          zy.1 == pointOfCoordsNat q.1.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
            ((List.range (q.1.1.1.2.length + 1)).map fun a =>
              modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1))
      encP (encList encZY) := by
    refine filterWith (par := fun q : GridIn × ℕ =>
        pointOfCoordsNat q.1.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
          ((List.range (q.1.1.1.2.length + 1)).map fun a =>
            modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1))
      (test := fun r : List ℕ × (List ℕ × ℕ) => r.2.1 == r.1) ?_ hzPt hzy
    have h1 := fst encL encZY
    have h2 := (fst encL encUnary).comp (snd encL encZY)
    exact ComputableInPolyTime.beq h2 h1
  have hhitsLen := (length_list encZY).comp hhits
  have hc0Ok := binary_le' (unary_to_binary.comp hc0) (unary_to_binary.comp hhitsLen)
  have hy0 : ComputableInPolyTime
      (fun q : GridIn × ℕ =>
        ((q.1.2.filter fun zy =>
          zy.1 == pointOfCoordsNat q.1.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2
            ((List.range (q.1.1.1.2.length + 1)).map fun a =>
              modUnary (q.2 / powCap6 q.1.1.1.1.1 a) q.1.1.1.1.1)).getD 0 ([], 0)).2)
      encP encUnary :=
    (snd encL encUnary).comp (listGetDWithInput hhits (const 0) ([], 0))
  have hallSame := allWith
    (test := fun r : ℕ × (List ℕ × ℕ) => r.2.2 == r.1)
    (unary_beq ((snd encL encUnary).comp (snd encUnary encZY)) (fst encUnary encZY))
    hy0 hhits
  exact ((bool_and' hc0Ok hallSame).prod hy0).of_enc_eq fun _ =>
    congrArg (encPair encBool encUnary) (by simp only [Function.comp_apply]; rfl)

/-- Build the `(allOk, table)` pair across all `p ^ (U.length + 1)` grid coordinates. -/
@[expose] def pdqmaBuildTable (p c0 : ℕ) (U : List (ℕ × List ℕ)) (w e : List ℕ)
    (zyList : List (List ℕ × ℕ)) : Bool × List ℕ :=
  let rows := (List.range (powCap6 p (U.length + 1))).map
    (pdqmaGridEntry p c0 U w e zyList)
  (rows.all (·.1), rows.map (·.2))

theorem pdqmaBuildTable_eq (p c0 : ℕ) (U : List (ℕ × List ℕ)) (w e : List ℕ)
    (zyList : List (List ℕ × ℕ)) :
    pdqmaBuildTable p c0 U w e zyList =
      let rows := (List.range (powCap6 p (U.length + 1))).map (pdqmaGridEntry p c0 U w e zyList)
      (rows.all (·.1), rows.map (·.2)) := rfl

private theorem computableInPolyTime_pdqmaBuildTable :
    ComputableInPolyTime
      (fun g : GridIn => pdqmaBuildTable g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2.1 g.1.2.2 g.2)
      encGridIn (encPair encBool (encList encUnary)) := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  have hg1 := fst (encPair (encPair (encPair encUnary encUnary) encBasisNat) (encPair encL encL))
    (encList (encPair encL encUnary))
  have hg11 := (fst _ _).comp hg1
  have hp : ComputableInPolyTime (fun g : GridIn => g.1.1.1.1) encGridIn encUnary :=
    (fst _ _).comp ((fst _ _).comp hg11)
  have hU : ComputableInPolyTime (fun g : GridIn => g.1.1.2) encGridIn (encList encRow) :=
    ((snd _ _).comp hg11).of_enc_eq fun _ => rfl
  have hr := (length_list encRow).comp hU
  have htot := computableInPolyTime_powCap6.comp (hp.prod (unary_add' hr (const 1)))
  have hrows : ComputableInPolyTime
      (fun g : GridIn => (List.range (powCap6 g.1.1.1.1 (g.1.1.2.length + 1))).map
        (pdqmaGridEntry g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2.1 g.1.2.2 g.2))
      encGridIn (encList (encPair encBool encUnary)) := by
    refine mapWithInput (f := fun g idx =>
        pdqmaGridEntry g.1.1.1.1 g.1.1.1.2 g.1.1.2 g.1.2.1 g.1.2.2 g.2 idx)
      (range.comp htot) ?_
    have hg' := fst encGridIn encUnary
    have hidx' := snd encGridIn encUnary
    have hstep := computableInPolyTime_powCap6.comp ((hp.comp hg').prod (hr.comp hg'))
    have hdiv0 := decide_eq'
      (binary_div' (unary_to_binary.comp hidx') (unary_to_binary.comp hstep)) (const 0)
    exact (hdiv0.ite' (const (true, 0)) computableInPolyTime_pdqmaGridEntryNonzero).of_enc_eq
      fun _ => congrArg (encPair encBool encUnary)
        (by simp only [Function.comp_apply, decide_eq_true_eq, pdqmaGridEntry,
              pdqmaGridEntryNonzero])
  have hall := allWith (test := fun r : Unit × (Bool × ℕ) => r.2.1)
    ((fst encBool encUnary).comp (snd encUnit (encPair encBool encUnary))) (const ()) hrows
  have htab := mapWithInput (f := fun _ (r : Bool × ℕ) => r.2) hrows
    ((snd encBool encUnary).comp (snd encGridIn (encPair encBool encUnary)))
  exact (hall.prod htab).of_enc_eq fun _ =>
    congrArg (encPair encBool (encList encUnary)) rfl

/-- Decode `(z, y)` from a single sample bitstring of width `≥ (N + 1) * b`. -/
@[expose] def decodeSampleZY (p b NN : ℕ) (s : List Bool) : List ℕ × ℕ :=
  (unpackRawUnaryList p b NN (s.take (NN * b)),
   min p (binaryValue ((s.drop (NN * b)).take b)))

/-- Check that all decoded `(z, y)` samples lie strictly inside `[0, p)^N × [0, p)`. -/
@[expose] def allSamplesInRange (p : ℕ) (zyList : List (List ℕ × ℕ)) : Bool :=
  zyList.all fun zy => (zy.1.all fun a => decide (a < p)) && decide (zy.2 < p)

/-- Phase-2 classical acceptance decision algorithm for `NEXP ⊆ PDQMA`. -/
@[expose] def pdqmaAcceptFn (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (C N outStart : ℕ → ℕ)
    (q : List Bool × List (List Bool)) : Bool :=
  let x := q.1
  let S := q.2
  let n := x.length
  let p := fiberPrime K N n
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let OS := outStart n
  let c0 := pdqmaC0 K N n
  if !(decide (S.length = pdqmaSamples K N n) && decide (0 < S.length)) then false
  else
    let s0 := S.getD 0 []
    let okBit := s0.getD OS false
    let ρ := (s0.drop W).take (min (C n) (V_pcp.coins x))
    let vBits := s0.drop (W + C n)
    let qs := V_pcp.queries (x, ρ)
    let w := queryToFieldVec NN (qs.getD 0 0)
    let w' := queryToFieldVec NN (qs.getD 1 0)
    let U := buildFiberBasisNat K V_pcp p B NN x ρ vBits
    let r := U.length
    let e := unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))
    let eOk := e.all fun a => decide (a < p)
    let zyList := S.map (decodeSampleZY p b NN)
    let samplesOk := allSamplesInRange p zyList
    let built := pdqmaBuildTable p c0 U w e zyList
    let lowDegOk := checkLowDegOnPuncturedNat p r NN built.2
    let extTab := extFromUnitsNat p r built.2
    let valW := extTab.getD 0 0
    let idxW' := idxOfWPrimeNat p U w w'
    let valW' := extTab.getD idxW' 0
    let ans := evalTwoFin K hK qs valW valW'
    okBit && eOk && samplesOk && built.1 && lowDegOk &&
      decide (valW < K) && decide (valW' < K) && V_pcp.verdict ((x, ρ), ans)

theorem decodeSampleZY_eq (p b NN : ℕ) (s : List Bool) :
    decodeSampleZY p b NN s =
      (unpackRawUnaryList p b NN (s.take (NN * b)),
       min p (binaryValue ((s.drop (NN * b)).take b))) := rfl

theorem allSamplesInRange_eq (p : ℕ) (zyList : List (List ℕ × ℕ)) :
    allSamplesInRange p zyList =
      zyList.all fun zy => (zy.1.all fun a => decide (a < p)) && decide (zy.2 < p) := rfl

theorem pdqmaAcceptFn_eq (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (C N outStart : ℕ → ℕ)
    (q : List Bool × List (List Bool)) :
    pdqmaAcceptFn K hK V_pcp C N outStart q =
      let x := q.1; let S := q.2; let n := x.length; let p := fiberPrime K N n
      let b := fiberElemBits K N n; let B := fiberRandBits K N n; let NN := N n
      let W := fiberWitLen K N n; let OS := outStart n; let c0 := pdqmaC0 K N n
      if !(decide (S.length = pdqmaSamples K N n) && decide (0 < S.length)) then false
      else
        let s0 := S.getD 0 []; let okBit := s0.getD OS false
        let ρ := (s0.drop W).take (min (C n) (V_pcp.coins x))
        let vBits := s0.drop (W + C n); let qs := V_pcp.queries (x, ρ)
        let w := queryToFieldVec NN (qs.getD 0 0); let w' := queryToFieldVec NN (qs.getD 1 0)
        let U := buildFiberBasisNat K V_pcp p B NN x ρ vBits; let r := U.length
        let e := unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))
        let eOk := e.all fun a => decide (a < p); let zyList := S.map (decodeSampleZY p b NN)
        let samplesOk := allSamplesInRange p zyList
        let built := pdqmaBuildTable p c0 U w e zyList
        let lowDegOk := checkLowDegOnPuncturedNat p r NN built.2
        let extTab := extFromUnitsNat p r built.2; let valW := extTab.getD 0 0
        let idxW' := idxOfWPrimeNat p U w w'; let valW' := extTab.getD idxW' 0
        let ans := evalTwoFin K hK qs valW valW'
        okBit && eOk && samplesOk && built.1 && lowDegOk &&
          decide (valW < K) && decide (valW' < K) && V_pcp.verdict ((x, ρ), ans) := rfl

private theorem computableInPolyTime_decodeSampleZY :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool => decodeSampleZY q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBits)
      (encPair (encList encUnary) encUnary) := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encBits
  have h1 := fst (encPair (encPair encUnary encUnary) encUnary) encBits
  have hs := snd (encPair (encPair encUnary encUnary) encUnary) encBits
  have h11 := (fst (encPair encUnary encUnary) encUnary).comp h1
  have hp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List Bool => q.1.1.1) encP encUnary :=
    (fst encUnary encUnary).comp h11
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List Bool => q.1.1.2) encP encUnary :=
    (snd encUnary encUnary).comp h11
  have hNN : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × List Bool => q.1.2) encP encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp h1
  have hNb := unary_mul' hNN hb
  have hz := computableInPolyTime_unpackRawUnaryList hp hb hNN (bitsTakeWithInput hs hNb)
  have hy := binary_min_unary' hp
    (bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hs hNb) hb))
  exact (hz.prod hy).of_enc_eq fun _ => by unfold decodeSampleZY; rfl

private theorem computableInPolyTime_allSamplesInRange :
    ComputableInPolyTime (fun q : ℕ × List (List ℕ × ℕ) => allSamplesInRange q.1 q.2)
      (encPair encUnary (encList (encPair (encList encUnary) encUnary))) encBool := by
  let encL := encList encUnary
  let encZY := encPair encL encUnary
  refine allWith (test := fun r : ℕ × (List ℕ × ℕ) =>
      (r.2.1.all fun a => decide (a < r.1)) && decide (r.2.2 < r.1)) ?_
    (fst encUnary (encList encZY)) (snd encUnary (encList encZY))
  have hpR := fst encUnary encZY
  have hzR := (fst encL encUnary).comp (snd encUnary encZY)
  have hyR := (snd encL encUnary).comp (snd encUnary encZY)
  have hzAll := computableInPolyTime_allLt hpR hzR
  have hyLt := binary_lt' (unary_to_binary.comp hyR) (unary_to_binary.comp hpR)
  exact bool_and' hzAll hyLt

theorem computableInPolyTime_pdqmaAcceptFn (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV : V_pcp.PolyTime encBits (encFin K))
    {C N outStart : ℕ → ℕ}
    (hC : ComputableInPolyTime C encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hOS : ComputableInPolyTime outStart encUnary encUnary) :
    ComputableInPolyTime (pdqmaAcceptFn K hK V_pcp C N outStart)
      (encPair encBits (encList encBits)) encBool := by
  let encL := encList encUnary
  let encRow := encPair encUnary encL
  let encZY := encPair encL encUnary
  let encIn := encPair encBits (encList encBits)
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hS : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.2)
      encIn (encList encBits) := snd _ _
  have hn := length_bits.comp hx
  have hp := (computableInPolyTime_fiberPrime K hN).comp hn
  have hb := (computableInPolyTime_fiberElemBits K hN).comp hn
  have hB := (computableInPolyTime_fiberRandBits K hN).comp hn
  have hNN := hN.comp hn
  have hW := (computableInPolyTime_fiberWitLen K hN).comp hn
  have hOSn := hOS.comp hn
  have hc0 := (computableInPolyTime_pdqmaC0 K hN).comp hn
  have hsamp := (computableInPolyTime_pdqmaSamples K hN).comp hn
  have hSlen := (length_list encBits).comp hS
  have hlenOk := bool_and'
    (decide_eq' (unary_to_binary.comp hSlen) (unary_to_binary.comp hsamp))
    (binary_lt' (const 0) (unary_to_binary.comp hSlen))
  have hs0 := listGetDWithInput hS (const 0) []
  have hokBit := listGetDWithInput (bitsToList.comp hs0) hOSn false
  have hcoins := binary_min_unary' (hC.comp hn) (hV.coins.comp hx)
  have hρ := bitsTakeWithInput (bitsDropWithInput hs0 hW) hcoins
  have hvBits := bitsDropWithInput hs0 (unary_add' hW (hC.comp hn))
  have hqs := hV.queries.comp (hx.prod hρ)
  have hw := computableInPolyTime_queryToFieldVec hNN (listGetDWithInput hqs (const 0) 0)
  have hw' := computableInPolyTime_queryToFieldVec hNN (listGetDWithInput hqs (const 1) 0)
  have hU := computableInPolyTime_buildFiberBasisNat K V_pcp hV hp hB hNN hx hρ hvBits
  have hU' : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        buildFiberBasisNat K V_pcp (fiberPrime K N q.1.length) (fiberRandBits K N q.1.length)
          (N q.1.length) q.1
          (((q.2.getD 0 []).drop (fiberWitLen K N q.1.length)).take
            (min (C q.1.length) (V_pcp.coins q.1)))
          ((q.2.getD 0 []).drop (fiberWitLen K N q.1.length + C q.1.length)))
      encIn (encList encRow) := hU.of_enc_eq fun _ =>
        congrArg (encList encRow) (by simp only [Function.comp_apply])
  have hr := (length_list encRow).comp hU'
  have hNb := unary_mul' hNN hb
  have he := computableInPolyTime_unpackRawUnaryList hp hb hNN
    (bitsTakeWithInput (bitsDropWithInput hs0 (unary_add' hOSn (const 1))) hNb)
  have heOk := computableInPolyTime_allLt hp he
  have hzyStep : ComputableInPolyTime
      (fun p : (List Bool × List (List Bool)) × List Bool =>
        decodeSampleZY (fiberPrime K N p.1.1.length) (fiberElemBits K N p.1.1.length)
          (N p.1.1.length) p.2)
      (encPair encIn encBits) encZY :=
    (computableInPolyTime_decodeSampleZY.comp
      ((((hp.prod hb).prod hNN).comp (fst encIn encBits)).prod (snd encIn encBits))).of_enc_eq
      fun _ => rfl
  have hzyList := mapWithInput
    (f := fun (q : List Bool × List (List Bool)) (s : List Bool) =>
      decodeSampleZY (fiberPrime K N q.1.length) (fiberElemBits K N q.1.length) (N q.1.length) s)
    hS hzyStep
  have hsamplesOk := computableInPolyTime_allSamplesInRange.comp (hp.prod hzyList)
  have hbuilt := computableInPolyTime_pdqmaBuildTable.comp
    ((((hp.prod hc0).prod hU).prod (hw.prod he)).prod hzyList)
  have hbuiltOk := (fst encBool encL).comp hbuilt
  have htab := (snd encBool encL).comp hbuilt
  have hlowDeg := computableInPolyTime_checkLowDegOnPuncturedNat.comp
    (((hp.prod hr).prod hNN).prod htab)
  have hext := computableInPolyTime_extFromUnitsNat.comp ((hp.prod hr).prod htab)
  have hvalW := listGetDWithInput hext (const 0) 0
  have hidxW' := computableInPolyTime_idxOfWPrimeNat hp hU hw hw'
  have hvalW' := listGetDWithInput hext hidxW' 0
  have hans := computableInPolyTime_evalTwoFin K hK hqs hvalW hvalW'
  have hverd := hV.verdict.comp ((hx.prod hρ).prod hans)
  have hvalWOk := binary_lt' (unary_to_binary.comp hvalW) (const K)
  have hvalW'Ok := binary_lt' (unary_to_binary.comp hvalW') (const K)
  have hbody := bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' hokBit heOk) hsamplesOk) hbuiltOk) hlowDeg) hvalWOk) hvalW'Ok) hverd
  exact ((bool_not.comp hlenOk).ite' (const false) hbody).of_enc_eq fun q => by
    unfold pdqmaAcceptFn
    dsimp only [Function.comp_apply]

end Papers.arxiv_2403_02543
