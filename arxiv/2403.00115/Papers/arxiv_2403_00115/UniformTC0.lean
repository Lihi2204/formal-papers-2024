module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import Papers.arxiv_2403_00115.Defs

import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Arithmetic
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dlogtime-Uniform `TC₀` Circuits on SLP-Encoded Integers (Appendix B)

Formalization of Appendix B of *PosSLP and Sum of Squares* (`arXiv:2403.00115v1`):

- `TC0GateKind`, `DlogtimeUniformTC0Family`: layered constant-depth threshold circuits with
  unbounded fan-in `AND`, `OR`, `MAJ`, input, negated-input, and constant gates, whose gate-type
  and wire predicates are decidable in polynomial time in the binary encoding of `(n, t, f, g)`
  (Ruzzo 1981 dlogtime-uniformity).
- `evalGate_mem_CountingFunction` and `eval_mem_CH`: general depth-induction lifting theorem
  showing that evaluating any dlogtime-uniform `TC₀` circuit family on any `CH`-accessible
  input-bit oracle stays in `CH`, adding one counting-hierarchy level per circuit layer via
  `CountingFunction.sum_range`.
- `slpLanguage_mem_CH_of_bitSLP` (Lemma B.1, conditional on `BitSLP ∈ CH`, Allender et al. 2009
  Theorem 4.1): if `BitSLP` lies in `CH_c`, then for every dlogtime-uniform `TC₀` circuit family
  `F`, the SLP language `slpLanguage F` lies in `CountingLevel (c + F.depth + 1)` (hence in `CH`).
- `tc0_mem_CH`: unconditional specialization to binary natural numbers (`c = 0`), showing every
  dlogtime-uniform `TC₀` language on binary inputs lies in `CH`.
- `lsbZeroTC0Family` and `div2SLP_mem_CH_of_bitSLP`: explicit depth-1 dlogtime-uniform `TC₀`
  circuit family testing whether the `ℓ` least significant bits are `0` (`2 ^ ℓ ∣ N`), giving
  Appendix B's conditional alternative proof of Lemma 2.7 (`Div2SLP ∈ CH`) alongside the
  unconditional proof `div2SLP_mem_CH` in `Div2SLPCH.lean`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity IntSLP Turing.MultiTapeTM

/-! ### Dlogtime-Uniform `TC₀` Circuit Families -/

/-- Gate types in a `TC₀` threshold circuit (unbounded `AND`, `OR`, `MAJ`, plus input/negated-input
and constant gates). -/
inductive TC0GateKind : Type where
  | input
  | negInput
  | andGate
  | orGate
  | majGate
  | constFalse
  | constTrue
  deriving DecidableEq, Repr

namespace TC0GateKind

/-- Canonical numeric tag for `TC0GateKind`. -/
@[expose]
def toNat : TC0GateKind → ℕ
  | .input => 0
  | .negInput => 1
  | .andGate => 2
  | .orGate => 3
  | .majGate => 4
  | .constFalse => 5
  | .constTrue => 6

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> simp [toNat] at h <;> rfl

/-- Binary bit-string encoding of `TC0GateKind`. -/
@[expose]
def encTC0GateKind : TC0GateKind ↪ List Bool :=
  ⟨fun k => encNat k.toNat, encNat.injective.comp toNat_injective⟩

theorem finite_tc0GateKind : Finite TC0GateKind :=
  Finite.of_injective (fun k : TC0GateKind => (⟨k.toNat, by cases k <;> decide⟩ : Fin 7))
    (fun a b h => toNat_injective (congrArg Fin.val h))

end TC0GateKind

/-- A layered constant-depth dlogtime-uniform `TC₀` circuit family (Ruzzo 1981):
for each binary input length `n`, the circuit has `depth + 1` layers `0, 1, ..., depth` with at
most `gateBound n` gates per layer; gate types `gateKind n t g`, interlayer wires `wire n t f g`,
layer size `gateBound n`, and output gate `outputGate n` are all computable in polynomial time
in the binary encodings of the integer indices (i.e. time `poly(log n)`). -/
structure DlogtimeUniformTC0Family where
  /-- Constant circuit depth (top layer index). -/
  depth : ℕ
  /-- Upper bound on gate indices per layer for input parameter `n`. -/
  gateBound : ℕ → ℕ
  /-- `gateBound` is computable in polynomial time in binary `n`. -/
  gateBound_polyTime : ComputableInPolyTime gateBound encNat encNat
  /-- Type of gate `g` at layer `t` for input parameter `n`. -/
  gateKind : ℕ → ℕ → ℕ → TC0GateKind
  /-- `gateKind` is computable in polynomial time in binary `(n, t, g)`. -/
  gateKind_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => gateKind p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) TC0GateKind.encTC0GateKind
  /-- `wire n t f g = true` iff gate `f` at layer `t` feeds into gate `g` at layer `t + 1`. -/
  wire : ℕ → ℕ → ℕ → ℕ → Bool
  /-- `wire` is computable in polynomial time in binary `(n, t, f, g)`. -/
  wire_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => wire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat encNat) encNat) encNat) encBool
  /-- Designated output gate index at layer `depth`. -/
  outputGate : ℕ → ℕ
  /-- `outputGate` is computable in polynomial time in binary `n`. -/
  outputGate_polyTime : ComputableInPolyTime outputGate encNat encNat

namespace DlogtimeUniformTC0Family

/-- Boolean semantics of a gate given its kind, input bit, and `(isAnd, isOr, isMaj)` summaries
of its incoming wires. -/
@[expose]
def evalKind (k : TC0GateKind) (bit isAnd isOr isMaj : Bool) : Bool :=
  match k with
  | .input => bit
  | .negInput => !bit
  | .andGate => isAnd
  | .orGate => isOr
  | .majGate => isMaj
  | .constFalse => false
  | .constTrue => true

/-- Evaluate gate `g` at layer `t` on input parameter `n` and input-bit oracle `x : ℕ → Bool`.
Unbounded `AND`, `OR`, and `MAJ` gates aggregate all incoming wires `f < gateBound n` from
layer `t - 1` (`AND`: all incoming wires are `1`; `OR`: at least one incoming wire is `1`;
`MAJ`: strictly more than half of incoming wires are `1`, matching the balanced accepting/rejecting
`PP` simulation in Appendix B). -/
@[expose]
def evalGate (F : DlogtimeUniformTC0Family) (n : ℕ) (x : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, g => evalKind (F.gateKind n 0 g) (x g) true false false
  | t + 1, g =>
    let wireCount := ∑ f ∈ Finset.range (F.gateBound n), if F.wire n t f g then 1 else 0
    let trueCount :=
      ∑ f ∈ Finset.range (F.gateBound n),
        if F.wire n t f g && F.evalGate n x t f then 1 else 0
    evalKind (F.gateKind n (t + 1) g) (x g)
      (decide (trueCount = wireCount))
      (decide (1 ≤ trueCount))
      (decide (wireCount < 2 * trueCount))

/-- Output bit of circuit family `F` on input parameter `n` and input-bit oracle `x`. -/
@[expose]
def eval (F : DlogtimeUniformTC0Family) (n : ℕ) (x : ℕ → Bool) : Bool :=
  F.evalGate n x F.depth (F.outputGate n)

end DlogtimeUniformTC0Family

/-! ### `BitSLP` and the SLP Version `slpLanguage F` -/

/-- The bit-extraction problem `BitSLP`: given `(P, n, i)`, return the `i`-th bit of the
`n`-bit sign-magnitude binary representation `Bin(P.eval)` (`intSignMagBit P.eval n i`:
magnitude bits at `i < n` and sign bit at `i = n`). -/
@[expose]
def bitSLPFunc (p : IntSLP × ℕ × ℕ) : Bool :=
  intSignMagBit p.1.eval p.2.1 p.2.2

/-- The SLP language `SLP(F)` associated to a dlogtime-uniform `TC₀` circuit family `F`,
evaluating `F` on the `(2 ^ P.size + 2)`-bit sign-magnitude binary representation `Bin(P.eval)`
(with `2 ^ P.size + 1` magnitude bits and sign bit at index `2 ^ P.size + 1`). -/
@[expose]
def slpLanguage (F : DlogtimeUniformTC0Family) : Set IntSLP :=
  { P | F.eval (2 ^ P.size + 2) (fun i => intSignMagBit P.eval (2 ^ P.size + 1) i) = true }

/-! ### Depth-Induction Lifting Theorem into `CH` -/

/-- **General Depth-Induction Theorem (Appendix B)**: Let `inputBit : α × ℕ → Bool` lie in
`CountingFunction c` and let `len : α → ℕ` be polynomial-time computable. For every
dlogtime-uniform `TC₀` circuit family `F` and every layer `t : ℕ`, evaluating gate `g` at layer
`t` on input `(a, g)` lies in `CountingFunction (c + t)`. -/
theorem evalGate_mem_CountingFunction {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    (F : DlogtimeUniformTC0Family) {len : α → ℕ} (hlen : ComputableInPolyTime len enc encNat)
    {c : ℕ} {inputBit : α × ℕ → Bool}
    (hbit : inputBit ∈ CountingFunction c (encPair enc encNat) encBool) :
    ∀ t : ℕ,
      (fun p : α × ℕ => F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t p.2) ∈
        CountingFunction (c + t) (encPair enc encNat) encBool := by
  let encP := encPair enc encNat
  have hfstP : ComputableInPolyTime (fun p : α × ℕ => p.1) encP enc :=
    ComputableInPolyTime.fst enc encNat
  have hsndP : ComputableInPolyTime (fun p : α × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd enc encNat
  have hlenP : ComputableInPolyTime (fun p : α × ℕ => len p.1) encP encNat :=
    hlen.comp hfstP
  have : Finite TC0GateKind := TC0GateKind.finite_tc0GateKind
  intro t
  induction t with
  | zero =>
    have hkind : (fun p : α × ℕ => F.gateKind (len p.1) 0 p.2) ∈
        CountingFunction c encP TC0GateKind.encTC0GateKind :=
      CountingFunction.mono (Nat.zero_le c)
        (CountingFunction.of_polyTime (F.gateKind_polyTime.comp
          ((hlenP.prod (ComputableInPolyTime.const 0)).prod hsndP)))
    have hcomb : ComputableInPolyTime
        (fun q : TC0GateKind × Bool => DlogtimeUniformTC0Family.evalKind q.1 q.2 true false false)
        (encPair TC0GateKind.encTC0GateKind encBool) encBool :=
      ComputableInPolyTime.of_finite _
    have hres := CountingFunction.map (CountingFunction.prod hkind hbit) hcomb
    dsimp only at hres
    convert hres using 1
    funext p; rfl
  | succ t ih =>
    let encT := encPair encP encNat
    let DP : Decoder encP := Decoder.pair D Decoder.nat
    have hfstT : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1) encT encP :=
      ComputableInPolyTime.fst encP encNat
    have haT : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.1) encT enc :=
      hfstP.comp hfstT
    have hgT : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) encT encNat :=
      hsndP.comp hfstT
    have hfT : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) encT encNat :=
      ComputableInPolyTime.snd encP encNat
    have hlenT : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => len q.1.1) encT encNat :=
      hlen.comp haT
    have hwirePT : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ => F.wire (len q.1.1) t q.2 q.1.2) encT encBool :=
      F.wire_polyTime.comp (((hlenT.prod (ComputableInPolyTime.const t)).prod hfT).prod hgT)
    have hwireCF : (fun q : (α × ℕ) × ℕ => F.wire (len q.1.1) t q.2 q.1.2) ∈
        CountingFunction (c + t) encT encBool :=
      CountingFunction.mono (Nat.zero_le _) (CountingFunction.of_polyTime hwirePT)
    have hvalPrev : (fun q : (α × ℕ) × ℕ =>
        F.evalGate (len q.1.1) (fun i => inputBit (q.1.1, i)) t q.2) ∈
        CountingFunction (c + t) encT encBool :=
      CountingFunction.preprocess (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) ih (haT.prod hfT)
    have hboolToNat : ComputableInPolyTime (fun b : Bool => if b then (1 : ℕ) else 0)
        encBool encNat :=
      ComputableInPolyTime.of_finite _
    have handToNat : ComputableInPolyTime
        (fun b : Bool × Bool => if b.1 && b.2 then (1 : ℕ) else 0)
        (encPair encBool encBool) encNat :=
      ComputableInPolyTime.of_finite _
    have hisWire : (fun q : (α × ℕ) × ℕ => if F.wire (len q.1.1) t q.2 q.1.2 then 1 else 0) ∈
        CountingFunction (c + t) encT encNat :=
      CountingFunction.map hwireCF hboolToNat
    have hisTrue : (fun q : (α × ℕ) × ℕ =>
        if F.wire (len q.1.1) t q.2 q.1.2 &&
          F.evalGate (len q.1.1) (fun i => inputBit (q.1.1, i)) t q.2 then 1 else 0) ∈
        CountingFunction (c + t) encT encNat :=
      CountingFunction.map (CountingFunction.prod hwireCF hvalPrev) handToNat
    have hbound : ComputableInPolyTime (fun p : α × ℕ => F.gateBound (len p.1)) encP encNat :=
      F.gateBound_polyTime.comp hlenP
    have hwireCount : (fun p : α × ℕ =>
        ∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 then 1 else 0) ∈
        CountingFunction (c + t + 1) encP encNat :=
      CountingFunction.sum_range DP hisWire hbound
    have htrueCount : (fun p : α × ℕ =>
        ∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 &&
            F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0) ∈
        CountingFunction (c + t + 1) encP encNat :=
      CountingFunction.sum_range DP hisTrue hbound
    have h2true : (fun p : α × ℕ =>
        2 * ∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 &&
            F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0) ∈
        CountingFunction (c + t + 1) encP encNat :=
      CountingFunction.nat_mul
        (CountingFunction.mono (Nat.zero_le _)
          (CountingFunction.of_polyTime (ComputableInPolyTime.const 2)))
        htrueCount
    have hle1 : (fun p : α × ℕ =>
        decide ((∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 &&
            F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0) ≤
          ∑ f ∈ Finset.range (F.gateBound (len p.1)),
            if F.wire (len p.1) t f p.2 then 1 else 0)) ∈
        CountingFunction (c + t + 1) encP encBool :=
      CountingFunction.map (CountingFunction.prod htrueCount hwireCount)
        ComputableInPolyTime.binary_le
    have hle2 : (fun p : α × ℕ =>
        decide ((∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 then 1 else 0) ≤
          ∑ f ∈ Finset.range (F.gateBound (len p.1)),
            if F.wire (len p.1) t f p.2 &&
              F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0)) ∈
        CountingFunction (c + t + 1) encP encBool :=
      CountingFunction.map (CountingFunction.prod hwireCount htrueCount)
        ComputableInPolyTime.binary_le
    have hisAnd : (fun p : α × ℕ =>
        decide ((∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 &&
            F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0) =
          ∑ f ∈ Finset.range (F.gateBound (len p.1)),
            if F.wire (len p.1) t f p.2 then 1 else 0)) ∈
        CountingFunction (c + t + 1) encP encBool := by
      have hcombAnd : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
          (encPair encBool encBool) encBool :=
        ComputableInPolyTime.of_finite _
      have h := CountingFunction.map (CountingFunction.prod hle1 hle2) hcombAnd
      convert h using 1
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact le_antisymm_iff
    have hisOr : (fun p : α × ℕ =>
        decide (1 ≤ ∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 &&
            F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0)) ∈
        CountingFunction (c + t + 1) encP encBool := by
      have h1 : (fun _ : α × ℕ => (1 : ℕ)) ∈ CountingFunction (c + t + 1) encP encNat :=
        CountingFunction.mono (Nat.zero_le _)
          (CountingFunction.of_polyTime (ComputableInPolyTime.const 1))
      have hor := CountingFunction.map (CountingFunction.prod h1 htrueCount)
        ComputableInPolyTime.binary_le
      dsimp only at hor
      exact hor
    have hisMaj : (fun p : α × ℕ =>
        decide ((∑ f ∈ Finset.range (F.gateBound (len p.1)),
          if F.wire (len p.1) t f p.2 then 1 else 0) <
          2 * ∑ f ∈ Finset.range (F.gateBound (len p.1)),
            if F.wire (len p.1) t f p.2 &&
              F.evalGate (len p.1) (fun i => inputBit (p.1, i)) t f then 1 else 0)) ∈
        CountingFunction (c + t + 1) encP encBool :=
      CountingFunction.map (CountingFunction.prod hwireCount h2true)
        ((ComputableInPolyTime.fst encNat encNat).binary_lt'
          (ComputableInPolyTime.snd encNat encNat))
    have hkind : (fun p : α × ℕ => F.gateKind (len p.1) (t + 1) p.2) ∈
        CountingFunction (c + t + 1) encP TC0GateKind.encTC0GateKind :=
      CountingFunction.mono (Nat.zero_le _)
        (CountingFunction.of_polyTime (F.gateKind_polyTime.comp
          ((hlenP.prod (ComputableInPolyTime.const (t + 1))).prod hsndP)))
    have hbit' : inputBit ∈ CountingFunction (c + t + 1) encP encBool :=
      CountingFunction.mono (by omega) hbit
    let comb : TC0GateKind × Bool × Bool × Bool × Bool → Bool := fun q =>
      DlogtimeUniformTC0Family.evalKind q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have hcomb : ComputableInPolyTime comb
        (encPair TC0GateKind.encTC0GateKind
          (encPair encBool (encPair encBool (encPair encBool encBool)))) encBool :=
      ComputableInPolyTime.of_finite comb
    have hres := CountingFunction.map
      (CountingFunction.prod hkind
        (CountingFunction.prod hbit'
          (CountingFunction.prod hisAnd (CountingFunction.prod hisOr hisMaj))))
      hcomb
    rw [← Nat.add_assoc]
    convert hres using 1
    funext ⟨a, g⟩
    simp only [DlogtimeUniformTC0Family.evalGate, comb]

/-- Evaluating a dlogtime-uniform `TC₀` circuit family on any `CH`-accessible input-bit oracle
decides a language in `CountingLevel (c + F.depth + 1)` (hence in `CH`). -/
theorem eval_mem_CH {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    (F : DlogtimeUniformTC0Family) {len : α → ℕ} (hlen : ComputableInPolyTime len enc encNat)
    {c : ℕ} {inputBit : α × ℕ → Bool}
    (hbit : inputBit ∈ CountingFunction c (encPair enc encNat) encBool) :
    { a : α | F.eval (len a) (fun i => inputBit (a, i)) = true } ∈ CH enc := by
  have htop := evalGate_mem_CountingFunction D F hlen hbit F.depth
  have hout : ComputableInPolyTime (fun a : α => (a, F.outputGate (len a)))
      enc (encPair enc encNat) :=
    (ComputableInPolyTime.id' (encIn := enc)).prod (F.outputGate_polyTime.comp hlen)
  have heval : (fun a : α => F.eval (len a) (fun i => inputBit (a, i))) ∈
      CountingFunction (c + F.depth) enc encBool :=
    CountingFunction.preprocess (g := fun a => (a, F.outputGate (len a))) htop hout
  exact ⟨c + F.depth + 1, CountingFunction.decision heval⟩

/-- **Lemma B.1 (Appendix B, conditional on `BitSLP ∈ CH`, Allender et al. 2009 Theorem 4.1)**:
If `BitSLP` lies in `CH_c` (`CountingFunction c`), then for every dlogtime-uniform `TC₀` circuit
family `F`, `SLP(F) ∈ CH`. -/
theorem slpLanguage_mem_CH_of_bitSLP (F : DlogtimeUniformTC0Family) {c : ℕ}
    (hBitSLP : bitSLPFunc ∈
      CountingFunction c (encPair encIntSLP (encPair encNat encNat)) encBool) :
    slpLanguage F ∈ CH encIntSLP := by
  have hlen : ComputableInPolyTime (fun P : IntSLP => 2 ^ P.size + 2) encIntSLP encNat :=
    (ComputableInPolyTime.binary_two_pow.comp IntSLP.computableInPolyTime_size).binary_add'
      (ComputableInPolyTime.const 2)
  have hbit : (fun q : IntSLP × ℕ => intSignMagBit q.1.eval (2 ^ q.1.size + 1) q.2) ∈
      CountingFunction c (encPair encIntSLP encNat) encBool := by
    have hg : ComputableInPolyTime (fun q : IntSLP × ℕ => (q.1, (2 ^ q.1.size + 1, q.2)))
        (encPair encIntSLP encNat) (encPair encIntSLP (encPair encNat encNat)) := by
      have hP : ComputableInPolyTime (fun q : IntSLP × ℕ => q.1)
          (encPair encIntSLP encNat) encIntSLP :=
        ComputableInPolyTime.fst encIntSLP encNat
      have hi : ComputableInPolyTime (fun q : IntSLP × ℕ => q.2)
          (encPair encIntSLP encNat) encNat :=
        ComputableInPolyTime.snd encIntSLP encNat
      have hn : ComputableInPolyTime (fun q : IntSLP × ℕ => 2 ^ q.1.size + 1)
          (encPair encIntSLP encNat) encNat :=
        ((ComputableInPolyTime.binary_two_pow.comp
          IntSLP.computableInPolyTime_size).comp hP).binary_add' (ComputableInPolyTime.const 1)
      exact hP.prod (hn.prod hi)
    exact CountingFunction.preprocess (g := fun q : IntSLP × ℕ => (q.1, (2 ^ q.1.size + 1, q.2)))
      hBitSLP hg
  exact eval_mem_CH IntSLP.decoderIntSLP F hlen hbit

/-! ### Unconditional Specialization to Binary Natural Numbers (`TC₀ ⊆ CH`) -/

/-- Every dlogtime-uniform `TC₀` circuit family applied directly to binary natural numbers
`N : ℕ` (with `len N = N.size` and `x i = N.testBit i`) decides a language in `CH encNat`
unconditionally under standard Lean axioms. -/
theorem tc0_mem_CH (F : DlogtimeUniformTC0Family) :
    { N : ℕ | F.eval N.size (fun i => N.testBit i) = true } ∈ CH encNat := by
  have hnatSize : ComputableInPolyTime Nat.size encNat encUnary :=
    ((ComputableInPolyTime.length encBool).comp ComputableInPolyTime.natBits).of_enc_eq
      fun n => congrArg encUnary (Nat.size_eq_bits_len n).symm
  have hfst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.fst encNat encNat
  have hsnd : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.snd encNat encNat
  have hsizeU : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size) (encPair encNat encNat) encUnary :=
    hnatSize.comp hfst
  have hsizeB : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hsizeU
  have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1.size))
      (encPair encNat encNat) encBool :=
    hsnd.binary_lt' hsizeB
  have hclampB : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 < p.1.size then p.2 else 0)
      (encPair encNat encNat) encNat :=
    (ComputableInPolyTime.ite hlt hsnd (ComputableInPolyTime.const 0)).of_enc_eq fun p =>
      congrArg encNat (by by_cases h : p.2 < p.1.size <;> simp [h])
  have hclampU : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 < p.1.size then p.2 else 0)
      (encPair encNat encNat) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hclampB hsizeU (fun p => by
      split_ifs with h <;> omega)
  have hbitPT : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encNat encNat) encBool := by
    have htb := ComputableInPolyTime.binary_testBit hfst hclampU
    have hite := ComputableInPolyTime.ite hlt htb (ComputableInPolyTime.const false)
    exact hite.of_enc_eq fun p => congrArg encBool (by
      by_cases h : p.2 < p.1.size
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hlt2 : p.1 < 2 ^ p.2 :=
          lt_of_lt_of_le (Nat.lt_size_self p.1) (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt2])
  have hlen : ComputableInPolyTime Nat.size encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnatSize
  exact eval_mem_CH (c := 0) Decoder.nat F hlen (CountingFunction.of_polyTime hbitPT)

/-! ### Explicit Depth-1 `TC₀` Family for Divisibility by `2 ^ ℓ` (Non-Vacuity & `Div2SLP`) -/

/-- Explicit depth-1 dlogtime-uniform `TC₀` circuit family checking whether the `n` least
significant bits of an input are all `0`.
Layer `0` negates each input bit `g`; layer `1` gate `0` computes the unbounded `AND` of
layer-`0` gates `0, 1, ..., n - 1`. -/
def lsbZeroTC0Family : DlogtimeUniformTC0Family where
  depth := 1
  gateBound := id
  gateBound_polyTime := ComputableInPolyTime.id'
  gateKind := fun _ t _ => if t = 0 then .negInput else .andGate
  gateKind_polyTime := by
    let encT := encPair (encPair encNat encNat) encNat
    have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encT encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
    have hpos : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decide (0 < p.1.2)) encT encBool :=
      ComputableInPolyTime.binary_pos.comp ht
    have hite := ComputableInPolyTime.ite hpos
      (ComputableInPolyTime.const (encOut := TC0GateKind.encTC0GateKind) TC0GateKind.andGate)
      (ComputableInPolyTime.const (encOut := TC0GateKind.encTC0GateKind) TC0GateKind.negInput)
    exact hite.of_enc_eq fun p => congrArg TC0GateKind.encTC0GateKind (by
      by_cases h : p.1.2 = 0 <;> simp [h])
  wire := fun n _ f _ => decide (f < n)
  wire_polyTime := by
    let encA := encPair encNat encNat
    let encB := encPair encA encNat
    let encC := encPair encB encNat
    have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encC encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.fst encA encNat).comp (ComputableInPolyTime.fst encB encNat))
    have hf : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) encC encNat :=
      (ComputableInPolyTime.snd encA encNat).comp (ComputableInPolyTime.fst encB encNat)
    exact hf.binary_lt' hn
  outputGate := fun _ => 0
  outputGate_polyTime := ComputableInPolyTime.const 0

/-- `lsbZeroTC0Family` accepts `(n, x)` iff `x i = false` for every `i < n`. -/
theorem lsbZeroTC0Family_eval_iff (n : ℕ) (x : ℕ → Bool) :
    lsbZeroTC0Family.eval n x = true ↔ ∀ i < n, x i = false := by
  simp only [DlogtimeUniformTC0Family.eval, DlogtimeUniformTC0Family.evalGate,
    DlogtimeUniformTC0Family.evalKind, lsbZeroTC0Family, id_eq, Nat.add_one_ne_zero, ↓reduceIte,
    decide_eq_true_eq]
  have hwire : (∑ f ∈ Finset.range n, if f < n then (1 : ℕ) else 0) = n := by
    calc ∑ f ∈ Finset.range n, (if f < n then (1 : ℕ) else 0)
        = ∑ _f ∈ Finset.range n, (1 : ℕ) :=
          Finset.sum_congr rfl fun f hf => by simp [Finset.mem_range.mp hf]
      _ = n := by simp
  have htrue : (∑ f ∈ Finset.range n,
      if (decide (f < n) && !x f) = true then (1 : ℕ) else 0) =
      ∑ f ∈ Finset.range n, if !x f then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun f hf => ?_
    simp [Finset.mem_range.mp hf]
  rw [hwire, htrue]
  constructor
  · intro hsum i hi
    by_contra hne
    have hxi : x i = true := Bool.eq_true_of_not_eq_false hne
    have hlt : (∑ f ∈ Finset.range n, if !x f then (1 : ℕ) else 0) <
        ∑ _f ∈ Finset.range n, (1 : ℕ) := by
      refine Finset.sum_lt_sum (fun f _ => by split_ifs <;> omega) ?_
      exact ⟨i, Finset.mem_range.mpr hi, by simp [hxi]⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hlt
    omega
  · intro hall
    calc ∑ f ∈ Finset.range n, (if !x f then (1 : ℕ) else 0)
        = ∑ _f ∈ Finset.range n, (1 : ℕ) :=
          Finset.sum_congr rfl fun f hf => by simp [hall f (Finset.mem_range.mp hf)]
      _ = n := by simp

private theorem testBit_two_mul_succ (m i : ℕ) : (2 * m).testBit (i + 1) = m.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show 2 * m = m * 2 by ring, Nat.mul_div_mul_right _ _ (by omega : 0 < 2)]

/-- A natural number `N` is divisible by `2 ^ ℓ` iff its `ℓ` least significant binary bits
are all `0`. -/
theorem two_pow_dvd_iff_forall_testBit_false (N ℓ : ℕ) :
    2 ^ ℓ ∣ N ↔ ∀ i < ℓ, N.testBit i = false := by
  induction ℓ generalizing N with
  | zero => simp
  | succ ℓ ih =>
    constructor
    · rintro ⟨q, rfl⟩ i hi
      cases i with
      | zero =>
        rw [Nat.testBit_zero, pow_succ', mul_assoc]
        simp
      | succ i' =>
        rw [pow_succ', mul_assoc, testBit_two_mul_succ]
        exact (ih (2 ^ ℓ * q)).mp ⟨q, rfl⟩ i' (by omega)
    · intro hall
      have h0 : N.testBit 0 = false := hall 0 (Nat.zero_lt_succ ℓ)
      have h2 : 2 ∣ N := by
        rw [Nat.testBit_zero] at h0
        exact Nat.dvd_of_mod_eq_zero (by simpa using h0)
      obtain ⟨m, rfl⟩ := h2
      have hm : 2 ^ ℓ ∣ m := (ih m).mpr fun i hi => by
        have := hall (i + 1) (by omega)
        rwa [testBit_two_mul_succ] at this
      rw [pow_succ']
      exact mul_dvd_mul_left 2 hm

/-- **Appendix B Alternative Proof of Lemma 2.7**: Assuming `BitSLP ∈ CH_c`, evaluating
`lsbZeroTC0Family` at input length `ℓ` places `Div2SLP ∈ CH`. (An unconditional proof under
standard Lean axioms is given in `Div2SLPCH.div2SLP_mem_CH`.) -/
theorem div2SLP_mem_CH_of_bitSLP {c : ℕ}
    (hBitSLP : bitSLPFunc ∈
      CountingFunction c (encPair encIntSLP (encPair encNat encNat)) encBool) :
    Div2SLP ∈ CH (encPair encIntSLP encNat) := by
  let encP := encPair encIntSLP encNat
  let Dpair : Decoder encP := Decoder.pair IntSLP.decoderIntSLP Decoder.nat
  have hbit : (fun q : (IntSLP × ℕ) × ℕ => intSignMagBit q.1.1.eval q.1.2 q.2) ∈
      CountingFunction c (encPair encP encNat) encBool :=
    CountingFunction.preprocess (g := fun q : (IntSLP × ℕ) × ℕ => (q.1.1, (q.1.2, q.2))) hBitSLP
      (((ComputableInPolyTime.fst encIntSLP encNat).comp
        (ComputableInPolyTime.fst encP encNat)).prod
        (((ComputableInPolyTime.snd encIntSLP encNat).comp
          (ComputableInPolyTime.fst encP encNat)).prod (ComputableInPolyTime.snd encP encNat)))
  have hmem := eval_mem_CH Dpair lsbZeroTC0Family (ComputableInPolyTime.snd encIntSLP encNat) hbit
  convert hmem using 1
  ext ⟨P, ℓ⟩
  change 2 ^ ℓ ∣ P.eval.natAbs ↔
    lsbZeroTC0Family.eval ℓ (fun i => intSignMagBit P.eval ℓ i) = true
  rw [lsbZeroTC0Family_eval_iff, two_pow_dvd_iff_forall_testBit_false]
  constructor
  · intro h i hi
    rw [intSignMagBit_lt hi]
    exact h i hi
  · intro h i hi
    rw [← intSignMagBit_lt hi]
    exact h i hi

end Papers.arxiv_2403_00115
