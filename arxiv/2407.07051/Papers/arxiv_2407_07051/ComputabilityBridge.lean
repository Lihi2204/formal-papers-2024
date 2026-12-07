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

public import Papers.arxiv_2407_07051.ColoredGraphEnc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.GroupTheory.Perm.Sign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computability Bridges and Vertex-Cover Homomorphism Factorization

This module provides two reusable pillars used by both the algorithmic upper bounds (Theorem 3.9
and Corollary 5.5) and the parameterized hardness reductions (Theorem 3.7):

* **Computability bridges** (`isComputable_of_computable_enc`, `primrec_encNat`, `primrec_encUnary`,
  `IsComputable.exists_computable_bound`, `computable_eval_ratParts`): exact equivalence between
  Mathlib's `Computable` and native multi-tape Turing machine `IsComputable`, together with a
  computable halting-time bound `T : ℕ → ℕ` for any total machine on `encNat`.
* **Exact permutation-orbit and vertex-cover factorization identities**
  (`card_injHom_eq_sum_perm_hom`, `factorial_mul_indSubCount_eq_sum_altEnum_injHom`,
  `card_hom_eq_sum_vertexCover`, `maxActiveVertexCoverNum`, `maxActiveVertexCoverNum_allEven`):
  express `k! · #IndSub(Φ^{(k)} → G)` explicitly as a sum of homomorphism counts `#Hom(H / σ → G)`
  over active graphs `H` (`Φ↓(H) ≠ 0`) and independent-set cycle quotients `H / σ`, each factoring
  over assignments to a vertex cover `C` of size at most `vc(H) ≤ maxActiveVertexCoverNum Φ k`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Computability Bridges Between `Mathlib.Computable` and `Turing.MultiTapeTM` -/

section ComputabilityBridges

/-- Interpret a little-endian bit list as a natural number. -/
def bitsToNat (w : List Bool) : ℕ :=
  w.foldr Nat.bit 0

private theorem bitsToNat_cons (b : Bool) (w : List Bool) :
    bitsToNat (b :: w) = Nat.bit b (bitsToNat w) := rfl

private theorem bitsToNat_append_true_pos (w : List Bool) :
    0 < bitsToNat (w ++ [true]) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.cons_append, bitsToNat_cons]
    cases b
    · simp [Nat.bit]; omega
    · simp [Nat.bit]

private theorem bits_bit_of_pos (b : Bool) {n : ℕ} (hn : 0 < n) :
    (Nat.bit b n).bits = b :: n.bits := by
  have hne : Nat.bit b n ≠ 0 := by
    cases b
    · simp [Nat.bit]; omega
    · simp [Nat.bit]
  rw [Nat.bits, Nat.binaryRec_eq _ _ (Or.inr fun _ => by omega)]
  rfl

private theorem bits_bitsToNat_append_true (w : List Bool) :
    (bitsToNat (w ++ [true])).bits = w ++ [true] := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.cons_append, bitsToNat_cons, bits_bit_of_pos b (bitsToNat_append_true_pos w), ih]

theorem bitsToNat_bits (n : ℕ) : bitsToNat n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases hn : n = 0
    · subst hn
      cases b <;> decide
    · rw [bits_bit_of_pos b (Nat.pos_of_ne_zero hn), bitsToNat_cons, ih]

/-- `bitsToNat` is primitive recursive. -/
theorem primrec_bitsToNat : Primrec bitsToNat := by
  have hbit : Primrec₂ fun (_ : List Bool) (p : Bool × ℕ) => Nat.bit p.1 p.2 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂.of_eq
      fun _ p => by cases p.1 <;> rfl
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hbit).of_eq fun _ => rfl

/-- Any function `f : ℕ → β` whose encoded output `n ↦ encOut (f n)` is `Computable` in Mathlib's
sense is `IsComputable f encNat encOut` by a total binary multi-tape Turing machine. -/
theorem isComputable_of_computable_enc {β : Type} {encOut : β ↪ List Bool} {f : ℕ → β}
    (hf : Computable (fun n => encOut (f n))) :
    IsComputable f encNat encOut := by
  let g : ℕ → ℕ := fun n => bitsToNat (encOut (f n) ++ [true])
  have hg_comp : Computable g :=
    primrec_bitsToNat.to_comp.comp (Computable.list_append.comp hf (Computable.const [true]))
  have hg_tm : IsComputable g encNat encNat := by
    have h0 := hg_comp.isComputable
    obtain ⟨t, s, k, State, hfin, tm, htm⟩ := h0
    exact ⟨t, s, k, State, hfin, tm, fun n => by simpa [Encodable.encode'] using htm n⟩
  have hdrop :
      ComputableInPolyTime (fun w : List Bool => w.reverse.tail.reverse) encBits encBits := by
    have h1 : ComputableInPolyTime (fun w : List Bool => w.reverse) encBits encBits :=
      ComputableInPolyTime.listToBits.comp
        ((ComputableInPolyTime.listReverse encBool).comp ComputableInPolyTime.bitsToList)
    have h2 : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits :=
      ComputableInPolyTime.listToBits.comp
        ((ComputableInPolyTime.listTail encBool).comp ComputableInPolyTime.bitsToList)
    exact h1.comp (h2.comp h1)
  have hbits : IsComputable (fun n => encOut (f n) ++ [true]) encNat encBits := by
    obtain ⟨t, s, k, State, hfin, tm, htm⟩ := hg_tm
    exact ⟨t, s, k, State, hfin, tm, fun n => by
      have h := htm n
      dsimp only [g] at h
      rw [encNat_apply, encNat_apply, bits_bitsToNat_append_true] at h
      simpa [encNat_apply, encBits_apply] using h⟩
  have hcomp := hdrop.isComputable.comp hbits
  obtain ⟨t, s, k, State, hfin, tm, htm⟩ := hcomp
  refine ⟨t, s, k, State, hfin, tm, fun n => ?_⟩
  have h := htm n
  simpa [Function.comp_apply, encBits_apply, List.reverse_append] using h

/-- Every total multi-tape Turing machine computable function `f : ℕ → β` admits a computable
(`IsComputable T encNat encNat`) halting-time bound `T` with `ComputableInO f encNat encOut T T`. -/
theorem IsComputable.exists_computable_bound {β : Type} {encOut : β ↪ List Bool} {f : ℕ → β}
    (hf : IsComputable f encNat encOut) :
    ∃ T : ℕ → ℕ, IsComputable T encNat encNat ∧ ComputableInO f encNat encOut T T := by
  obtain ⟨k, State, hfin, tm, htm⟩ := isComputable_iff.mp hf
  have hhalted (n : ℕ) : ∃ t, (tm.runFor (encNat n) t).isSome = true := by
    obtain ⟨t, ht, hout⟩ := htm n
    refine ⟨t, ?_⟩
    have hmem : encOut (f n) ∈ tm.runFor (encNat n) t := tm.mem_runFor_iff.mpr ⟨ht, hout⟩
    exact Option.isSome_iff_exists.mpr ⟨encOut (f n), Option.mem_def.mp hmem⟩
  let T : ℕ → ℕ := fun n => Nat.find (hhalted n)
  have hT_comp : Computable T := by
    have hpred : Primrec₂ (fun n t => (tm.runFor (encNat n) t).isSome) :=
      Primrec.option_isSome.comp₂
        (tm.primrec_runFor.comp₂ (Turing.PartrecToTM2.primrec_bits.comp Primrec.fst).to₂
          Primrec.snd.to₂)
    let p : ℕ → ℕ →. Bool := fun n t => Part.some ((tm.runFor (encNat n) t).isSome)
    have hp : Partrec₂ p := hpred.to_comp.partrec₂
    have hr : Partrec (fun n => Nat.rfind (p n)) := Partrec.rfind hp
    refine hr.of_eq fun n => Part.ext fun m => ?_
    rw [Nat.mem_rfind, PFun.coe_val, Part.mem_some_iff]
    simp only [p, Part.mem_some_iff]
    constructor
    · rintro ⟨hm, hmin⟩
      refine ((Nat.find_eq_iff (hhalted n)).mpr ⟨hm.symm, fun r hr htrue => ?_⟩).symm
      have hf := (hmin hr).symm
      rw [htrue] at hf
      exact Bool.noConfusion hf
    · rintro rfl
      exact ⟨(Nat.find_spec (hhalted n)).symm,
        fun {r} hr => (Bool.eq_false_iff.mpr (Nat.find_min (hhalted n) hr)).symm⟩
  have hT_tm : IsComputable T encNat encNat := by
    have h0 := hT_comp.isComputable
    obtain ⟨t, s, k', State', hfin', tm', htm'⟩ := h0
    exact ⟨t, s, k', State', hfin', tm', fun n => by simpa [Encodable.encode'] using htm' n⟩
  have hts : ComputableInTimeAndSpace f encNat encOut T (fun n => k * T n + k) := by
    refine ⟨k, State, hfin, tm, fun n => ?_⟩
    have hspec := Nat.find_spec (hhalted n)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hspec
    have hrun := tm.mem_runFor_iff.mp (Option.mem_def.mpr hy)
    obtain ⟨_, s0, hts0⟩ := (htm n).exists_computesInTimeAndSpace
    have hraw : tm.ComputesInTimeAndSpace (encNat n) (encOut (f n)) (T n) s0 :=
      ⟨htm n, runsInTime_of_halted hrun.1, hts0.2.2⟩
    exact hraw.space_linear
  refine ⟨T, hT_tm, ComputableInO.of_bounds hts (k + 1) (fun n => ?_) (fun n => ?_) (fun n => ?_)⟩
  · nlinarith
  · nlinarith
  · have hl := hts.length_le n
    nlinarith

/-- Helper: Mathlib `Primrec` for `frame`. -/
theorem primrec_frame : Primrec frame := by
  have hstep : Primrec₂ fun (_ : List Bool) (p : Bool × List Bool) =>
      true :: p.1 :: p.2 :=
    (Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const [false]) hstep).of_eq fun w => by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change true :: b :: List.foldr (fun b s => true :: (b, s).1 :: (b, s).2) [false] (id w) =
        frame (b :: w)
      rw [ih]
      rfl

/-- Helper: Mathlib `Primrec` for `encPair eA eB` whenever `eA, eB` are `Primrec`. -/
theorem primrec_encPair {α β : Type} [Primcodable α] [Primcodable β]
    {eA : α ↪ List Bool} {eB : β ↪ List Bool} (hA : Primrec eA) (hB : Primrec eB) :
    Primrec (encPair eA eB) :=
  (Primrec.list_append.comp (primrec_frame.comp (hA.comp Primrec.fst))
    (hB.comp Primrec.snd)).of_eq fun _ => rfl

/-- Helper: Mathlib `Primrec` for `encNat` (`Nat.bits`). -/
theorem primrec_encNat : Primrec (fun n : ℕ => encNat n) :=
  Turing.PartrecToTM2.primrec_bits

/-- Helper: Mathlib `Computable` for `encNat` (`Nat.bits`). -/
theorem computable_encNat : Computable (fun n : ℕ => encNat n) :=
  primrec_encNat.to_comp

/-- Helper: Mathlib `Primrec` for `encUnary`. -/
theorem primrec_encUnary : Primrec (fun n : ℕ => encUnary n) :=
  Turing.MultiTapeTM.primrec_encUnary

/-- Helper: Mathlib `Computable` for `encUnary`. -/
theorem computable_encUnary : Computable (fun n : ℕ => encUnary n) :=
  primrec_encUnary.to_comp

/-- Helper: Mathlib `Primrec` for `encList e` whenever `e` is `Primrec`. -/
theorem primrec_encList {α : Type} [Primcodable α] {e : α ↪ List Bool}
    (he : Primrec e) : Primrec (fun l : List α => encList e l) := by
  have hmap : Primrec (fun l : List α => l.map (fun a => frame (e a))) :=
    Primrec.list_map Primrec.id (primrec_frame.comp (he.comp Primrec.snd)).to₂
  exact (Primrec.list_flatten.comp hmap).of_eq fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [encList_cons, List.flatten_cons, ih]

/-- Helper: Mathlib `Computable` for `encList e` whenever `e` is `Primrec`. -/
theorem computable_encList {α : Type} [Primcodable α] {e : α ↪ List Bool}
    (he : Primrec e) : Computable (fun l : List α => encList e l) :=
  (primrec_encList he).to_comp

/-- Helper: Mathlib `Computable` for `encGraph` on `List ℕ × List (ℕ × ℕ)`. -/
theorem computable_encGraph_prod :
    Computable (fun p : List ℕ × List (ℕ × ℕ) => encGraph ⟨p.1, p.2⟩) := by
  have h1 : Primrec (encList encNat) := primrec_encList primrec_encNat
  have h2 : Primrec (encList (encPair encNat encNat)) :=
    primrec_encList (primrec_encPair primrec_encNat primrec_encNat)
  exact (primrec_encPair h1 h2).to_comp.of_eq fun _ => rfl

/-- Helper: Mathlib `Primrec` for `encIntBin` on `ℤ`. -/
theorem primrec_encIntBin : Primrec (fun z : ℤ => encIntBin z) := by
  have henc_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl
  have henc_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
  have hneg : Primrec (fun z : ℤ => decide (z < 0)) := by
    have hpar : Primrec (fun n : ℕ => decide (n % 2 = 1)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)).decide
    exact (hpar.comp Primrec.encode).of_eq fun z => by
      cases z with
      | ofNat n =>
        rw [henc_ofNat]
        have h1 : (2 * n) % 2 = 0 := by omega
        simp [h1]
      | negSucc n =>
        rw [henc_negSucc]
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        simp [h1, h2]
  have habs : Primrec (fun z : ℤ => z.natAbs) := by
    have hdiv : Primrec (fun n : ℕ => (n + 1) / 2) :=
      Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)
    exact (hdiv.comp Primrec.encode).of_eq fun z => by
      cases z with
      | ofNat n => rw [henc_ofNat]; simp; omega
      | negSucc n => rw [henc_negSucc]; simp; omega
  exact (Primrec.list_cons.comp hneg (primrec_encNat.comp habs)).of_eq fun z => by
    rw [encIntBin_apply, encNat_apply]

/-- Helper: Mathlib `Computable` for `encIntBin` on `ℤ`. -/
theorem computable_encIntBin : Computable (fun z : ℤ => encIntBin z) :=
  primrec_encIntBin.to_comp

/-- Helper: Mathlib `Primrec` for `encRatData` on `ℤ × ℕ`. -/
theorem primrec_encRatData : Primrec (fun p : ℤ × ℕ => encRatData p) :=
  primrec_encPair primrec_encIntBin primrec_encNat

/-- Helper: Mathlib `Computable` for `encRatData` on `ℤ × ℕ`. -/
theorem computable_encRatData : Computable (fun p : ℤ × ℕ => encRatData p) :=
  primrec_encRatData.to_comp

/-- From `ComputableGraphInvariantRat Φ`, the rational numerator/denominator pair of
`Φ.eval ⟨vs, es⟩.induced` is `Computable` in Mathlib's sense on `List ℕ × List (ℕ × ℕ)`. -/
theorem computable_eval_ratParts {Φ : GraphInvariant ℚ} (hΦ : ComputableGraphInvariantRat Φ) :
    Computable (fun p : List ℕ × List (ℕ × ℕ) =>
      ((Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).num,
       (Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).den)) := by
  have hIs : IsComputable (fun G : Cslib.Complexity.Graph => Φ.eval G.induced) encGraph encRat :=
    hΦ.exists_bounds
  have hden_tm : IsComputable (fun G : Cslib.Complexity.Graph => (Φ.eval G.induced).den)
      encGraph encNat :=
    ComputableInPolyTime.rat_den.isComputable.comp hIs
  have habs_tm : IsComputable (fun G : Cslib.Complexity.Graph => (Φ.eval G.induced).num.natAbs)
      encGraph encNat :=
    ComputableInPolyTime.intBin_natAbs.isComputable.comp
      (ComputableInPolyTime.rat_num.isComputable.comp hIs)
  have hneg_tm : IsComputable
      (fun G : Cslib.Complexity.Graph => decide ((Φ.eval G.induced).num < 0))
      encGraph encBool :=
    ComputableInPolyTime.intBin_isNeg.isComputable.comp
      (ComputableInPolyTime.rat_num.isComputable.comp hIs)
  let eProd : List ℕ × List (ℕ × ℕ) ↪ List Bool :=
    ⟨fun p => encGraph ⟨p.1, p.2⟩, fun a b h => by
      have hG := encGraph.injective h
      exact Prod.ext (congrArg Cslib.Complexity.Graph.vertices hG)
        (congrArg Cslib.Complexity.Graph.edges hG)⟩
  have hpull {β : Type} {eB : β ↪ List Bool} {g : Cslib.Complexity.Graph → β}
      (hg : IsComputable g encGraph eB) :
      IsComputable (fun p : List ℕ × List (ℕ × ℕ) => g ⟨p.1, p.2⟩) eProd eB := by
    obtain ⟨t, s, k, State, hfin, tm, htm⟩ := hg
    exact ⟨fun p => t ⟨p.1, p.2⟩, fun p => s ⟨p.1, p.2⟩, k, State, hfin, tm,
      fun p => htm ⟨p.1, p.2⟩⟩
  have hden : Computable (fun p : List ℕ × List (ℕ × ℕ) =>
      (Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).den) :=
    ((hpull hden_tm).computable computable_encGraph_prod primrec_bitsToNat.to_comp bitsToNat_bits)
  have habs : Computable (fun p : List ℕ × List (ℕ × ℕ) =>
      (Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).num.natAbs) :=
    ((hpull habs_tm).computable computable_encGraph_prod primrec_bitsToNat.to_comp bitsToNat_bits)
  have hneg : Computable (fun p : List ℕ × List (ℕ × ℕ) =>
      decide ((Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).num < 0)) :=
    (hpull hneg_tm).computable_bool computable_encGraph_prod
  have hmkInt : Primrec (fun p : Bool × ℕ => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)) := by
    have henc_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    have henc_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    have hpos : Primrec (fun n : ℕ => (n : ℤ)) :=
      Primrec.encode_iff.mp ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n =>
        (henc_ofNat n).symm)
    have hneg_nat : Primrec (fun n : ℕ => -(n : ℤ)) := by
      have hcode : Primrec (fun n : ℕ => if n = 0 then 0 else 2 * (n - 1) + 1) :=
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.pred))
      exact Primrec.encode_iff.mp (hcode.of_eq fun n => by
        cases n with
        | zero => exact (henc_ofNat 0).symm
        | succ m =>
          have h1 : -(↑(m + 1) : ℤ) = Int.negSucc m := rfl
          rw [h1, henc_negSucc]
          simp)
    exact (Primrec.cond Primrec.fst (hneg_nat.comp Primrec.snd) (hpos.comp Primrec.snd)).of_eq
      fun p => by cases p.1 <;> rfl
  have hnum : Computable (fun p : List ℕ × List (ℕ × ℕ) =>
      (Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).num) :=
    (hmkInt.to_comp.comp (Computable.pair hneg habs)).of_eq fun p => by
      dsimp only
      generalize (Φ.eval (Cslib.Complexity.Graph.mk p.1 p.2).induced).num = z
      cases z with
      | ofNat n =>
        simp
      | negSucc n =>
        have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        simp only [h1, decide_true, ↓reduceIte, Int.natAbs_negSucc]
        rw [Int.negSucc_eq]
        omega
  exact Computable.pair hnum hden

/-- From `ComputableGraphInvariantZMod p Φ`, the canonical residue `(Φ.eval ⟨vs, es⟩.induced).val`
is `Computable` in Mathlib's sense on `List ℕ × List (ℕ × ℕ)`. -/
theorem computable_eval_zmodVal {p : ℕ} [NeZero p] {Φ : GraphInvariant (ZMod p)}
    (hΦ : ComputableGraphInvariantZMod p Φ) :
    Computable (fun q : List ℕ × List (ℕ × ℕ) =>
      (Φ.eval (Cslib.Complexity.Graph.mk q.1 q.2).induced).val) := by
  have hval_tm : IsComputable (fun G : Cslib.Complexity.Graph => (Φ.eval G.induced).val)
      encGraph encNat :=
    (computableInPolyTime_zmod_val p).isComputable.comp hΦ.exists_bounds
  let eProd : List ℕ × List (ℕ × ℕ) ↪ List Bool :=
    ⟨fun q => encGraph ⟨q.1, q.2⟩, fun a b h => by
      have hG := encGraph.injective h
      exact Prod.ext (congrArg Cslib.Complexity.Graph.vertices hG)
        (congrArg Cslib.Complexity.Graph.edges hG)⟩
  have hpull : IsComputable
      (fun q : List ℕ × List (ℕ × ℕ) => (Φ.eval (Cslib.Complexity.Graph.mk q.1 q.2).induced).val)
      eProd encNat := by
    obtain ⟨t, s, k, State, hfin, tm, htm⟩ := hval_tm
    exact ⟨fun q => t ⟨q.1, q.2⟩, fun q => s ⟨q.1, q.2⟩, k, State, hfin, tm, fun q => htm ⟨q.1,
      q.2⟩⟩
  exact hpull.computable computable_encGraph_prod primrec_bitsToNat.to_comp bitsToNat_bits

end ComputabilityBridges

/-! ### Exact Permutation-Orbit Expansion and Vertex-Cover Homomorphism Factorization -/

section VertexCoverFactorization

/-- Cycle-orbit equivalence relation generated by a permutation `σ : Equiv.Perm (Fin k)`. -/
def orbitSetoid {k : ℕ} (σ : Equiv.Perm (Fin k)) : Setoid (Fin k) where
  r u v := ∃ n : ℕ, (σ ^ n) u = v
  iseqv :=
    { refl := fun u => ⟨0, rfl⟩
      symm := fun {u v} ⟨n, hn⟩ => by
        obtain ⟨d, hdpos, hd⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
        refine ⟨(d - n % d) % d, ?_⟩
        rw [← hn]
        have hcomp : (σ ^ ((d - n % d) % d)) ((σ ^ n) u) =
            (σ ^ ((d - n % d) % d + n)) u := by
          rw [pow_add, Equiv.Perm.mul_apply]
        rw [hcomp]
        have hmod : ((d - n % d) % d + n) % d = 0 := by
          have hlt : n % d < d := Nat.mod_lt n hdpos
          by_cases h0 : n % d = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : d - n % d < d)]
            have hdiv := Nat.div_add_mod n d
            have hEq : d - n % d + n = (n / d + 1) * d := by
              rw [Nat.add_mul, one_mul, mul_comm (n / d) d]
              omega
            rw [hEq, Nat.mul_mod_left]
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        rw [hq, pow_mul, hd, one_pow, Equiv.Perm.one_apply]
      trans := fun {u v w} ⟨n, hn⟩ ⟨m, hm⟩ => ⟨m + n, by
        rw [pow_add, Equiv.Perm.mul_apply, hn, hm]⟩ }

theorem orbitSetoid_rel_iff {k : ℕ} (σ : Equiv.Perm (Fin k)) (u v : Fin k) :
    (orbitSetoid σ).r u v ↔ ∃ n : ℕ, (σ ^ n) u = v := Iff.rfl

private theorem orbitSetoid_apply_self {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Fin k) :
    (orbitSetoid σ).r u (σ u) :=
  ⟨1, by simp⟩

/-- **Permutation-Orbit Expansion of Injective Homomorphism Counts**:
for every `H : SimpleGraph (Fin k)` and finite `G`, summing over the set `s` of permutations whose
cycle partition is an independent-set partition of `H`,
`#InjHom(H → G) = ∑_{σ ∈ s} sign(σ) · #Hom(H / orbit(σ) → G)`. -/
theorem card_injHom_eq_sum_perm_hom {k : ℕ} {V : Type*} [Finite V]
    (H : SimpleGraph (Fin k)) (G : SimpleGraph V)
    (s : Finset (Equiv.Perm (Fin k)))
    (hs : ∀ σ, σ ∈ s ↔ IsIndepPartition H (orbitSetoid σ)) :
    (Nat.card {φ : H →g G // Function.Injective φ} : ℤ) =
      ∑ σ ∈ s,
        (Equiv.Perm.sign σ : ℤ) * (Nat.card (quotientGraph H (orbitSetoid σ) →g G) : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hs_eq : s = Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
      IsIndepPartition H (orbitSetoid σ)) := by
    ext σ; simp [hs]
  rw [hs_eq]
  have hhom_equiv (σ : Equiv.Perm (Fin k)) (hσ : IsIndepPartition H (orbitSetoid σ)) :
      (quotientGraph H (orbitSetoid σ) →g G) ≃ {φ : H →g G // ∀ v, φ (σ v) = φ v} :=
    { toFun := fun ψ =>
        ⟨⟨fun v => ψ (Quotient.mk (orbitSetoid σ) v), fun {u v} huv =>
          ψ.map_rel ⟨fun heq => hσ (Quotient.exact heq) huv, u, v, rfl, rfl, huv⟩⟩,
         fun v => congrArg ψ (Quotient.sound (orbitSetoid_apply_self σ v)).symm⟩
      invFun := fun ⟨φ, hφ⟩ =>
        have hpow : ∀ n (u : Fin k), φ ((σ ^ n) u) = φ u := by
          intro n
          induction n with
          | zero => intro u; simp
          | succ n ih =>
            intro u
            rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]
        ⟨Quotient.lift φ (fun u v ⟨n, hn⟩ => by rw [← hn, hpow n u]),
         by
           rintro a b ⟨_, u, v, rfl, rfl, huv⟩
           exact φ.map_rel huv⟩
      left_inv := fun ψ => by ext q; induction q using Quotient.inductionOn with | _ v => rfl
      right_inv := fun ⟨φ, _⟩ => Subtype.ext (by ext v; rfl) }
  have hcard_eq (σ : Equiv.Perm (Fin k)) (hσ : IsIndepPartition H (orbitSetoid σ)) :
      (Nat.card (quotientGraph H (orbitSetoid σ) →g G) : ℤ) =
        ∑ φ : H →g G, if ∀ v, φ (σ v) = φ v then (1 : ℤ) else 0 := by
    rw [Nat.card_congr (hhom_equiv σ hσ), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs <;> simp
  have hswap :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => IsIndepPartition H (orbitSetoid σ)),
        (Equiv.Perm.sign σ : ℤ) * (Nat.card (quotientGraph H (orbitSetoid σ) →g G) : ℤ) =
      ∑ φ : H →g G,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ v, φ (σ v) = φ v),
          (Equiv.Perm.sign σ : ℤ) := by
    calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
            IsIndepPartition H (orbitSetoid σ)),
          (Equiv.Perm.sign σ : ℤ) * (Nat.card (quotientGraph H (orbitSetoid σ) →g G) : ℤ)
        = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
            IsIndepPartition H (orbitSetoid σ)),
            ∑ φ : H →g G, if ∀ v, φ (σ v) = φ v then (Equiv.Perm.sign σ : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [hcard_eq σ (Finset.mem_filter.mp hσ).2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          split_ifs <;> simp
      _ = ∑ φ : H →g G, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
            IsIndepPartition H (orbitSetoid σ)),
            if ∀ v, φ (σ v) = φ v then (Equiv.Perm.sign σ : ℤ) else 0 := Finset.sum_comm
      _ = ∑ φ : H →g G, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ v, φ (σ v) = φ v),
            (Equiv.Perm.sign σ : ℤ) := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hφ u v ⟨n, hn⟩ huv
          have hpow : ∀ m (w : Fin k), φ ((σ ^ m) w) = φ w := by
            intro m
            induction m with
            | zero => intro w; simp
            | succ m ih =>
              intro w
              rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]
          have hconst : φ u = φ v := by rw [← hn, hpow n u]
          exact G.ne_of_adj (φ.map_rel huv) hconst
  rw [hswap]
  have hinner (φ : H →g G) :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ v, φ (σ v) = φ v),
        (Equiv.Perm.sign σ : ℤ) = if Function.Injective φ then 1 else 0 := by
    split_ifs with hinj
    · have hsing : Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ v, φ (σ v) = φ v) = {1} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          ext v
          exact congrArg Fin.val (hinj (h v))
        · rintro rfl v; rfl
      rw [hsing, Finset.sum_singleton, map_one]
      rfl
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u, v, huv, hne⟩ := hinj
      let τ : Equiv.Perm (Fin k) := Equiv.swap u v
      refine Finset.sum_involution (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
      · intro σ _
        rw [map_mul, Equiv.Perm.sign_swap hne]
        simp
      · intro σ _ _ h
        have hτ1 : τ = 1 := mul_right_cancel (h.trans (one_mul σ).symm)
        have hswap_u : τ u = u := congrArg (fun e : Equiv.Perm (Fin k) => e u) hτ1
        simp [τ] at hswap_u
        exact hne hswap_u.symm
      · intro σ hσ
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, fun w => ?_⟩
        rw [Equiv.Perm.mul_apply]
        have h1 : φ (τ (σ w)) = φ (σ w) := by
          by_cases hwu : σ w = u
          · rw [hwu]; simp [τ, huv]
          · by_cases hwv : σ w = v
            · rw [hwv]; simp [τ, huv]
            · simp [τ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
        exact h1.trans (hσ.2 w)
      · intro σ _
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  simp_rw [hinner]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs <;> simp

private theorem sum_powerset_neg_one_pow_eq_zero {α R : Type*} [CommRing R]
    {s : Finset α} (hs : s.Nonempty) :
    ∑ T ∈ s.powerset, (-1 : R) ^ T.card = 0 := by
  classical
  obtain ⟨e₀, he₀⟩ := hs
  let s' := s.erase e₀
  have hdisj : Disjoint s'.powerset (s'.powerset.image (insert e₀)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    exact (Finset.notMem_erase e₀ s) (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e₀ U))
  have hinj : Set.InjOn (insert e₀) (s'.powerset : Set (Finset α)) := by
    intro A hA B hB hAB
    have hAe : e₀ ∉ A := fun h =>
      (Finset.notMem_erase e₀ s) (Finset.mem_powerset.mp (Finset.mem_coe.mp hA) h)
    have hBe : e₀ ∉ B := fun h =>
      (Finset.notMem_erase e₀ s) (Finset.mem_powerset.mp (Finset.mem_coe.mp hB) h)
    have := congrArg (fun X => X.erase e₀) hAB
    simpa [Finset.erase_insert hAe, Finset.erase_insert hBe] using this
  rw [← Finset.insert_erase he₀, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTe : e₀ ∉ T := fun h =>
    (Finset.notMem_erase e₀ s) (Finset.mem_powerset.mp hT h)
  rw [Finset.card_insert_of_notMem hTe, pow_succ]
  ring

private theorem eval_eq_sum_altEnum_le {R : Type*} [CommRing R] {k : ℕ}
    (Φ : GraphInvariant R) (F : SimpleGraph (Fin k))
    [DecidablePred fun H : SimpleGraph (Fin k) => H ≤ F] :
    Φ.eval F = ∑ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin k) => H ≤ F),
      Φ.altEnum H := by
  classical
  have hsub (H : SimpleGraph (Fin k)) :
      Φ.altEnum H = ∑ S ∈ Finset.univ.filter (fun S : SimpleGraph (Fin k) => S ≤ H),
        (-1 : R) ^ (H.edgeFinset.card + S.edgeFinset.card) * Φ.eval S := by
    rw [GraphInvariant.altEnum_eq_sum_sub]
    refine Finset.sum_nbij' (fun E => edgeSubgraph (Fin k) E) (fun S => S.edgeFinset)
      ?_ ?_ ?_ ?_ ?_
    · intro E hE
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hE (edgeSubgraph_adj.mp huv).2)
    · intro S hS
      exact Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono (Finset.mem_filter.mp hS).2)
    · intro E hE
      convert edgeFinset_edgeSubgraph_of_subset (Finset.mem_powerset.mp hE)
    · intro S _
      exact edgeSubgraph_edgeFinset S
    · intro E hE
      have hle : E.card ≤ H.edgeFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
      have hedge : ∀ inst : Fintype (edgeSubgraph (Fin k) E).edgeSet,
          @SimpleGraph.edgeFinset _ _ inst = E := fun _ => by
        convert edgeFinset_edgeSubgraph_of_subset (Finset.mem_powerset.mp hE)
      rw [hedge]
      congr 1
      have hpar : H.edgeFinset.card + E.card = (H.edgeFinset.card - E.card) + 2 * E.card := by
        omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  simp_rw [hsub]
  rw [Finset.sum_sigma']
  have hswap :
      ∑ p ∈ (Finset.univ.filter (fun H : SimpleGraph (Fin k) => H ≤ F)).sigma
          (fun H => Finset.univ.filter (fun S : SimpleGraph (Fin k) => S ≤ H)),
        (-1 : R) ^ (p.1.edgeFinset.card + p.2.edgeFinset.card) * Φ.eval p.2 =
      ∑ S ∈ Finset.univ.filter (fun S : SimpleGraph (Fin k) => S ≤ F),
        (∑ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin k) => S ≤ H ∧ H ≤ F),
          (-1 : R) ^ (H.edgeFinset.card + S.edgeFinset.card)) * Φ.eval S := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨H, S⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.2, hp.1⟩
    · rintro ⟨S, H⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.2, hp.2.1⟩
    · rintro ⟨_, _⟩ _; rfl
    · rintro ⟨_, _⟩ _; rfl
    · rintro ⟨_, _⟩ _; rfl
  rw [hswap, Finset.sum_eq_single F]
  · have hsing : Finset.univ.filter (fun H : SimpleGraph (Fin k) => F ≤ H ∧ H ≤ F) = {F} := by
      ext H
      simp [le_antisymm_iff, and_comm]
    rw [hsing, Finset.sum_singleton, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro S hSF hne
    have hSF' : S ≤ F := (Finset.mem_filter.mp hSF).2
    have hsubE : S.edgeFinset ⊆ F.edgeFinset := SimpleGraph.edgeFinset_mono hSF'
    have hDne : (F.edgeFinset \ S.edgeFinset).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hle
      apply hne
      apply le_antisymm hSF'
      intro u v huv
      have hmemF : s(u, v) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      exact SimpleGraph.mem_edgeFinset.mp (hle hmemF)
    have hsum0 : ∑ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin k) => S ≤ H ∧ H ≤ F),
        (-1 : R) ^ (H.edgeFinset.card + S.edgeFinset.card) = 0 := by
      have hbij :
          ∑ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin k) => S ≤ H ∧ H ≤ F),
            (-1 : R) ^ (H.edgeFinset.card + S.edgeFinset.card) =
          ∑ T ∈ (F.edgeFinset \ S.edgeFinset).powerset, (-1 : R) ^ T.card := by
        refine Finset.sum_nbij' (fun H => H.edgeFinset \ S.edgeFinset)
          (fun T => edgeSubgraph (Fin k) (S.edgeFinset ∪ T)) ?_ ?_ ?_ ?_ ?_
        · intro H hH
          have hH' := (Finset.mem_filter.mp hH).2
          exact Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (SimpleGraph.edgeFinset_mono hH'.2) le_rfl)
        · intro T hT
          have hT' := Finset.mem_powerset.mp hT
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro u v huv
            exact edgeSubgraph_adj.mpr ⟨S.ne_of_adj huv,
              Finset.mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr huv)⟩
          · intro u v huv
            rcases Finset.mem_union.mp (edgeSubgraph_adj.mp huv).2 with h1 | h2
            · exact hSF' (SimpleGraph.mem_edgeFinset.mp h1)
            · exact SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset (hT' h2))
        · intro H hH
          have hH' := (Finset.mem_filter.mp hH).2
          have hu : S.edgeFinset ∪ (H.edgeFinset \ S.edgeFinset) = H.edgeFinset :=
            Finset.union_sdiff_of_subset (SimpleGraph.edgeFinset_mono hH'.1)
          rw [hu]
          exact edgeSubgraph_edgeFinset H
        · intro T hT
          have hT' := Finset.mem_powerset.mp hT
          have hdisj : Disjoint S.edgeFinset T :=
            Disjoint.mono_right hT' disjoint_sdiff_self_right
          have hsubF : S.edgeFinset ∪ T ⊆ F.edgeFinset :=
            Finset.union_subset hsubE (hT'.trans Finset.sdiff_subset)
          have hedge : ∀ inst : Fintype (edgeSubgraph (Fin k) (S.edgeFinset ∪ T)).edgeSet,
              @SimpleGraph.edgeFinset _ _ inst = S.edgeFinset ∪ T := fun _ => by
            convert edgeFinset_edgeSubgraph_of_subset hsubF
          rw [hedge, Finset.union_sdiff_cancel_left hdisj]
        · intro H hH
          have hH' := (Finset.mem_filter.mp hH).2
          have hle : S.edgeFinset ⊆ H.edgeFinset := SimpleGraph.edgeFinset_mono hH'.1
          have hc : H.edgeFinset.card = S.edgeFinset.card + (H.edgeFinset \ S.edgeFinset).card := by
            have := Finset.card_sdiff_add_card_eq_card hle
            omega
          rw [hc, show S.edgeFinset.card + (H.edgeFinset \ S.edgeFinset).card + S.edgeFinset.card =
            2 * S.edgeFinset.card + (H.edgeFinset \ S.edgeFinset).card by omega,
            pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hbij]
      exact sum_powerset_neg_one_pow_eq_zero hDne
    rw [hsum0, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)).elim

/-- Exact labeled expansion:
`k! · #IndSub(Φ^{(k)} → G) = ∑_{H : SimpleGraph (Fin k)} Φ↓(H) · #InjHom(H → G)`. -/
theorem factorial_mul_indSubCount_eq_sum_altEnum_injHom {k : ℕ} {V : Type*} [Fintype V]
    (Φ : GraphInvariant ℚ) (G : SimpleGraph V) :
    (k.factorial : ℚ) * (Φ.slice k).indSubCount G =
      ∑ H : SimpleGraph (Fin k),
        Φ.altEnum H * (Nat.card {φ : H →g G // Function.Injective φ} : ℚ) := by
  classical
  have h1 : (k.factorial : ℚ) * (Φ.slice k).indSubCount G =
      ∑ ι : Fin k ↪ V, Φ.eval (G.comap ι) := by
    rw [(Φ.slice k).indSubCount_eq_sum_powersetCard (Φ.slice_isKVertex k) G,
      Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ι : Fin k ↪ V => Finset.univ.image ι)
      (t := (Finset.univ : Finset V).powersetCard k)
      (fun ι _ => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ ι.injective,
          Finset.card_fin]⟩)]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hXcard : X.card = k := (Finset.mem_powersetCard.mp hX).2
    have hconst : ∀ ι ∈ Finset.univ.filter (fun ι : Fin k ↪ V => Finset.univ.image ι = X),
        Φ.eval (G.comap ι) = (Φ.slice k).eval (G.induce (X : Set V)) := by
      intro ι hι
      have himg : Finset.univ.image ι = X := (Finset.mem_filter.mp hι).2
      have hcardX : Nat.card (X : Set V) = k := by
        rw [Nat.card_eq_fintype_card]
        simpa using hXcard
      rw [GraphInvariant.slice_eval_of_card_eq _ _ hcardX]
      have hmem : ∀ y : V, y ∈ X → ∃ i : Fin k, ι i = y := by
        intro y hy
        rw [← himg] at hy
        rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      refine Φ.eval_congr
        { toFun := fun i =>
            ⟨ι i, by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
          invFun := fun x => (hmem x.1 x.2).choose
          left_inv := fun i => ι.injective (hmem (ι i) (by
            rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))).choose_spec
          right_inv := fun x => Subtype.ext (hmem x.1 x.2).choose_spec
          map_rel_iff' := fun {i j} => Iff.rfl }
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    symm
    congr 1
    have hfib : (Finset.univ.filter (fun ι : Fin k ↪ V => Finset.univ.image ι = X)).card =
        k.factorial := by
      have heq : {ι : Fin k ↪ V // Finset.univ.image ι = X} ≃ (Fin k ≃ X) :=
        { toFun := fun ⟨ι, hι⟩ =>
            Equiv.ofBijective
              (fun i => ⟨ι i, hι ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
              ⟨fun i j h => ι.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
                rcases Finset.mem_image.mp (hι.symm ▸ hx) with ⟨i, _, hi⟩
                exact ⟨i, Subtype.ext hi⟩⟩
          invFun := fun e =>
            ⟨⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩, by
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
                fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
          left_inv := fun ⟨ι, _⟩ => Subtype.ext (by ext i; rfl)
          right_inv := fun e => by ext i; rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr heq,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k))
          (Fintype.equivFinOfCardEq (by simpa using hXcard))),
        Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hfib
  rw [h1]
  have hle_sum (ι : Fin k ↪ V) :
      Φ.eval (G.comap ι) =
        ∑ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin k) => H ≤ G.comap ι), Φ.altEnum H :=
    eval_eq_sum_altEnum_le Φ (G.comap ι)
  simp_rw [hle_sum]
  rw [Finset.sum_sigma']
  have hswap :
      ∑ p ∈ (Finset.univ : Finset (Fin k ↪ V)).sigma
          (fun ι => Finset.univ.filter (fun H : SimpleGraph (Fin k) => H ≤ G.comap ι)),
        Φ.altEnum p.2 =
      ∑ H : SimpleGraph (Fin k),
        Φ.altEnum H * ((Finset.univ.filter (fun ι : Fin k ↪ V => H ≤ G.comap ι)).card : ℚ) := by
    simp_rw [mul_comm (Φ.altEnum _), ← nsmul_eq_mul, ← Finset.sum_const]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨ι, H⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · rintro ⟨H, ι⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · rintro ⟨_, _⟩ _; rfl
    · rintro ⟨_, _⟩ _; rfl
    · rintro ⟨_, _⟩ _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact_mod_cast Fintype.card_congr
    ({ toFun := fun ⟨ι, hι⟩ => ⟨⟨ι, fun h => hι h⟩, ι.injective⟩
       invFun := fun ⟨φ, hφ⟩ => ⟨⟨φ, hφ⟩, fun {_ _} h => φ.map_rel h⟩
       left_inv := fun ⟨_, _⟩ => rfl
       right_inv := fun ⟨_, _⟩ => rfl } :
      {ι : Fin k ↪ V // H ≤ G.comap ι} ≃ {φ : H →g G // Function.Injective φ})

/-- **Vertex-Cover Homomorphism Factorization**: for any `F : SimpleGraph (Fin m)` and any vertex
cover `C : Finset (Fin m)` of `F`,
`#Hom(F → G) = ∑_{α : C → V valid on F[C]} ∏_{w ∈ Cᶜ} |{x ∈ V | ∀ u ∈ C, F.Adj w u →
  G.Adj x (α u)}|`. -/
theorem card_hom_eq_sum_vertexCover {m : ℕ} {V : Type*} [Fintype V]
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (C : Finset (Fin m))
    (hC : ∀ u v : Fin m, F.Adj u v → u ∈ C ∨ v ∈ C) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (F →g G) =
      ∑ α : {f : C → V // ∀ u v : C, F.Adj u.1 v.1 → G.Adj (f u) (f v)},
        ∏ w ∈ Cᶜ, Nat.card {x : V // ∀ u : C, F.Adj w u.1 → G.Adj x (α.1 u)} := by
  classical
  let ValidC := {f : C → V // ∀ u v : C, F.Adj u.1 v.1 → G.Adj (f u) (f v)}
  let Ext (α : ValidC) := ∀ w : (Cᶜ : Finset (Fin m)),
    {x : V // ∀ u : C, F.Adj w.1 u.1 → G.Adj x (α.1 u)}
  have heq : (F →g G) ≃ Σ α : ValidC, Ext α :=
    { toFun := fun φ =>
        ⟨⟨fun u => φ u.1, fun u v huv => φ.map_rel huv⟩,
         fun w => ⟨φ w.1, fun u hwu => φ.map_rel hwu⟩⟩
      invFun := fun ⟨α, β⟩ =>
        ⟨fun x => if hx : x ∈ C then α.1 ⟨x, hx⟩ else (β ⟨x, Finset.mem_compl.mpr hx⟩).1,
         by
           intro u v huv
           by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
           · simp only [hu, hv, ↓reduceDIte]
             exact α.2 ⟨u, hu⟩ ⟨v, hv⟩ huv
           · simp only [hu, hv, ↓reduceDIte]
             exact ((β ⟨v, Finset.mem_compl.mpr hv⟩).2 ⟨u, hu⟩ huv.symm).symm
           · simp only [hu, hv, ↓reduceDIte]
             exact (β ⟨u, Finset.mem_compl.mpr hu⟩).2 ⟨v, hv⟩ huv
           · exact ((hC u v huv).elim hu hv).elim⟩
      left_inv := fun φ => by
        ext x
        change (if hx : x ∈ C then φ x else φ x) = φ x
        split_ifs <;> rfl
      right_inv := fun ⟨α, β⟩ => by
        have h1 : (⟨fun u : C => if hx : u.1 ∈ C then α.1 ⟨u.1, hx⟩
            else (β ⟨u.1, Finset.mem_compl.mpr hx⟩).1, fun u v huv => by
              simp only [u.2, v.2, ↓reduceDIte]; exact α.2 u v huv⟩ : ValidC) = α :=
          Subtype.ext (funext fun u => by simp [u.2])
        refine Sigma.ext h1 ?_
        refine Function.hfunext rfl ?_
        rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hweq
        cases hweq
        have hnot : w₁ ∉ C := Finset.mem_compl.mp hw₁
        have hsub_heq : ∀ {P Q : V → Prop} {a : Subtype P} {b : Subtype Q},
            P = Q → a.1 = b.1 → HEq a b := by
          rintro P _ ⟨a, ha⟩ ⟨b, hb⟩ rfl h
          cases h
          rfl
        refine hsub_heq ?_ ?_
        · funext x
          exact propext (forall_congr' fun u => forall_congr' fun _ => by
            change G.Adj x (if hx : u.1 ∈ C then α.1 ⟨u.1, hx⟩
              else (β ⟨u.1, Finset.mem_compl.mpr hx⟩).1) ↔ G.Adj x (α.1 u)
            simp only [u.2, ↓reduceDIte])
        · change (if hx : w₁ ∈ C then α.1 ⟨w₁, hx⟩
            else (β ⟨w₁, Finset.mem_compl.mpr hx⟩).1) = (β ⟨w₁, hw₁⟩).1
          simp only [hnot, ↓reduceDIte] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card]
  exact Finset.prod_coe_sort Cᶜ fun w =>
    Nat.card {x : V // ∀ u : C, F.Adj w u.1 → G.Adj x (α.1 u)}

/-- The maximum vertex cover number `t(k)` among all `k`-vertex graphs `H` with `Φ↓(H) ≠ 0`
(with `0` if no such graph exists), as in Theorem 3.9. -/
noncomputable def maxActiveVertexCoverNum (Φ : GraphInvariant ℚ) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun H : SimpleGraph (Fin k) => Φ.altEnum H ≠ 0).sup
    fun H => H.vertexCoverNum.toNat

theorem vertexCoverNum_le_maxActiveVertexCoverNum {Φ : GraphInvariant ℚ} {k : ℕ}
    {H : SimpleGraph (Fin k)} (hH : Φ.altEnum H ≠ 0) :
    H.vertexCoverNum.toNat ≤ maxActiveVertexCoverNum Φ k := by
  classical
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin k) => H.vertexCoverNum.toNat)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)

/-- For the all-even property `Φ_even`, every active `k`-vertex graph is bipartite and therefore has
vertex cover number at most `⌊k / 2⌋`. -/
theorem maxActiveVertexCoverNum_allEven (k : ℕ) :
    maxActiveVertexCoverNum (GraphInvariant.allEvenProp ℚ) k ≤ k / 2 := by
  classical
  unfold maxActiveVertexCoverNum
  refine Finset.sup_le fun H hH => ?_
  have hbip : H.IsBipartite :=
    (alternating_enumerator_alleven_ne_zero_iff H).mp (Finset.mem_filter.mp hH).2
  exact vertexCoverNum_le_half_of_isBipartite hbip

end VertexCoverFactorization

end Papers.arxiv_2407_07051
