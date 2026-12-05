module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Nobach, "Pseudo-random generators
   using linear feedback shift registers with output extraction", arXiv:2404.12011,
   https://arxiv.org/abs/2404.12011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.PRG.LFSR
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for LFSRs with Output Extraction (`arXiv:2404.12011`)

This module defines the linear feedback shift registers, output extraction tables, run-length
decompositions, and spectral/correlation functionals studied in Holger Nobach, *Pseudo-random
generators using linear feedback shift registers with output extraction* (`arXiv:2404.12011`).

## Indexing convention

In `Cslib.BitString n` (`Fin n → Bool`) and `Cslib.Crypto.PRG.LFSR`, coordinate `0` is the output
flip-flop (`r_n` in Figs. 1 and 3 of `main.tex`), coordinate `k` is flip-flop `r_{n - k}`, and
coordinate `n - 1` is the input flip-flop `r_1`. Under this convention, `sLFSRStep taps` matches
`Cslib.Crypto.PRG.LFSR.step` verbatim, and the 16-bit standard Fibonacci LFSR of Fig. 1
(`fig:sLFSR`, taps at flip-flops `11, 13, 14, 16`) corresponds to tap indices `{0, 2, 3, 5}` and
characteristic polynomial `X ^ 16 + X ^ 5 + X ^ 3 + X ^ 2 + 1` over `ZMod 2`.

## Main definitions

* `sLFSRStep`, `sLFSRStream`, `charPoly`, `IsPrimitiveTaps`, `IsMaximalLFSR`: standard Fibonacci
  LFSR dynamics, characteristic polynomial, and maximality (Section 2, `sec:sLFSR`).
* `prefixNor`, `eLFSRStep`, `eLFSRStream`, `prefixNand`, `eLFSRNandStep`: extended LFSR inserting
  the all-zero state via a NOR gate (Section 4, `sec:eLFSR`, Fig. 3), together with the literal
  NAND variant analyzed in the formalization notes.
* `sLFSR16Taps`: tap mask of the 16-bit example LFSR `sLFSR16` (Fig. 1, `fig:sLFSR`).
* `vonNeumannStep`, `vonNeumannOutput`, `vonNeumannSliding`: non-overlapping and bit-recycling
  von Neumann extractors (Section 3, `sec:vonNeumann_generator`, Table 1).
* `threeBitStep`, `threeBitStepBits`, `threeBitOutput`: three-bit translation table extractor
  (Section 5, `sec:threebit_generator`, Table 2).
* `runTripletStep`, `runTripletOutput`, `runLengthBit`, `BitRun`, `IsCyclicRunDecomp`: triplet and
  run-length interpretations of the run extractor (Section 6, `sec:run_generator`, Tables 3–4).
* `fourBitStep`, `fourBitValidList`: balanced four-bit extractor achieving `17/32` efficiency
  (Section 8, Conclusion).
* `circularAutocorr`, `dftCoeff`, `powerSpectrum`: circular autocorrelation and discrete power
  spectrum for balanced periodic bit streams (Section 7, Characterization).
-/

public section

namespace Papers.arxiv_2404_12011

open Cslib

/-! ### Boolean–`ZMod 2` conversion -/

/-- Convert a Boolean bit (`false ↦ 0`, `true ↦ 1`) to `ZMod 2`. -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- `boolToZMod2 false = 0`. -/
@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

/-- `boolToZMod2 true = 1`. -/
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

/-- `boolToZMod2` sends `xor` to addition in `ZMod 2`. -/
@[simp] theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` sends Boolean ring addition (`+`) to addition in `ZMod 2`. -/
@[simp] theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` sends `&&` to multiplication in `ZMod 2`. -/
@[simp] theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` sends Boolean ring multiplication (`*`) to multiplication in `ZMod 2`. -/
@[simp] theorem boolToZMod2_mul (a b : Bool) :
    boolToZMod2 (a * b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` sends logical negation to addition of `1` in `ZMod 2`. -/
@[simp] theorem boolToZMod2_not (a : Bool) :
    boolToZMod2 (!a) = boolToZMod2 a + 1 := by
  cases a <;> decide

/-- `boolToZMod2` is injective. -/
theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `boolToZMod2` commutes with finite sums over `Bool` (using `BooleanRing`). -/
theorem boolToZMod2_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolToZMod2 (∑ i ∈ s, f i) = ∑ i ∈ s, boolToZMod2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, boolToZMod2_add, ih]

/-- `boolToZMod2` maps Boolean dot products to `ZMod 2` dot products. -/
theorem boolToZMod2_dotProduct {n : ℕ} (u v : BitString n) :
    boolToZMod2 (u ⬝ᵥ v) = ∑ i : Fin n, boolToZMod2 (u i) * boolToZMod2 (v i) := by
  simp only [dotProduct, boolToZMod2_sum, boolToZMod2_mul]

/-! ### Section 2: Standard Fibonacci LFSR (`sec:sLFSR`, Fig. 1) -/

/-- One clock cycle of an `n`-bit standard Fibonacci-type LFSR with tap mask `taps`.
Coordinate `0` is the output flip-flop `r_n`; the feedback bit `taps ⬝ᵥ state` enters at
coordinate `n - 1` (flip-flop `r_1`). -/
@[expose] def sLFSRStep {n : ℕ} (taps state : BitString n) : BitString n :=
  fun i ↦ if h : i.val + 1 < n then state ⟨i.val + 1, h⟩ else taps ⬝ᵥ state

/-- Primary bit stream `a_t` produced by an `n`-bit standard LFSR (`0 < n`) started in `state`. -/
@[expose] def sLFSRStream {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) : Bool :=
  ((sLFSRStep taps)^[t] state) ⟨0, hn⟩

/-- Evaluation formula for `sLFSRStream`. -/
theorem sLFSRStream_eq {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) :
    sLFSRStream taps state hn t = ((sLFSRStep taps)^[t] state) ⟨0, hn⟩ := by
  rfl

/-- Interior coordinates of `sLFSRStep` shift down by one index. -/
@[simp] theorem sLFSRStep_apply_lt {n : ℕ} (taps state : BitString n) (i : Fin n)
    (hi : i.val + 1 < n) :
    sLFSRStep taps state i = state ⟨i.val + 1, hi⟩ := by
  simp [sLFSRStep, hi]

/-- The top coordinate `n - 1` of `sLFSRStep` receives the linear feedback `taps ⬝ᵥ state`. -/
@[simp] theorem sLFSRStep_apply_last {n : ℕ} (taps state : BitString n) (hn : 0 < n) :
    sLFSRStep taps state ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = taps ⬝ᵥ state := by
  simp only [sLFSRStep]
  rw [dite_eq_right (by omega)]

/-- The all-zero state is a fixed point of `sLFSRStep`. -/
@[simp] theorem sLFSRStep_zero {n : ℕ} (taps : BitString n) :
    sLFSRStep taps 0 = 0 := by
  funext i
  by_cases hi : i.val + 1 < n
  · simp [sLFSRStep, hi]
  · simp [sLFSRStep, hi]

/-- Characteristic polynomial `X^n + ∑_{k < n} taps_k X^k ∈ (ZMod 2)[X]` of a Fibonacci LFSR. -/
noncomputable def charPoly {n : ℕ} (taps : BitString n) : Polynomial (ZMod 2) :=
  Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (boolToZMod2 (taps k)) * Polynomial.X ^ (k : ℕ)

/-- Explicit formula for `charPoly` as a polynomial over `ZMod 2`. -/
theorem charPoly_eq {n : ℕ} (taps : BitString n) :
    charPoly taps =
      Polynomial.X ^ n +
        ∑ k : Fin n, Polynomial.C (boolToZMod2 (taps k)) * Polynomial.X ^ (k : ℕ) := by
  rfl

/-- Lower-degree coefficients of `charPoly taps` are given by `taps`. -/
theorem charPoly_coeff_lt {n : ℕ} (taps : BitString n) {k : ℕ} (hk : k < n) :
    (charPoly taps).coeff k = boolToZMod2 (taps ⟨k, hk⟩) := by
  rw [charPoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right (Nat.ne_of_lt hk), zero_add, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hj
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Degree-`n` coefficient of `charPoly taps` is `1`. -/
theorem charPoly_coeff_self {n : ℕ} (taps : BitString n) :
    (charPoly taps).coeff n = 1 := by
  rw [charPoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl,
    Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
  · simp
  · intro j _
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : n ≠ j.val := Nat.ne_of_gt j.isLt
    simp [hne]

/-- Coefficients of `charPoly taps` strictly above degree `n` vanish. -/
theorem charPoly_coeff_gt {n : ℕ} (taps : BitString n) {k : ℕ} (hk : n < k) :
    (charPoly taps).coeff k = 0 := by
  rw [charPoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right (Nat.ne_of_gt hk), zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
  intro j _
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : k ≠ j.val := Nat.ne_of_gt (lt_trans j.isLt hk)
  simp [hne]

/-- `charPoly taps` has `natDegree = n`. -/
@[simp] theorem charPoly_natDegree {n : ℕ} (taps : BitString n) :
    (charPoly taps).natDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact charPoly_coeff_gt taps hk
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [charPoly_coeff_self]
    decide

/-- `charPoly taps` is monic. -/
theorem charPoly_monic {n : ℕ} (taps : BitString n) : (charPoly taps).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, charPoly_natDegree, charPoly_coeff_self]

/-- Algebraic primitivity of a tap mask: `0 < n` and the root of `charPoly taps` in
`AdjoinRoot (charPoly taps)` has multiplicative order `2 ^ n - 1`. -/
def IsPrimitiveTaps {n : ℕ} (taps : BitString n) : Prop :=
  0 < n ∧ orderOf (AdjoinRoot.root (charPoly taps)) = 2 ^ n - 1

/-- Characterization of `IsPrimitiveTaps`. -/
theorem isPrimitiveTaps_iff {n : ℕ} {taps : BitString n} :
    IsPrimitiveTaps taps ↔ 0 < n ∧ orderOf (AdjoinRoot.root (charPoly taps)) = 2 ^ n - 1 := by
  rfl

/-- Dynamical maximality of an `n`-bit standard LFSR: `0 < n` and every nonzero state returns to
itself after `2 ^ n - 1` steps with all `2 ^ n - 1` intermediate states distinct. -/
def IsMaximalLFSR {n : ℕ} (taps : BitString n) : Prop :=
  0 < n ∧
    ∀ s : BitString n, s ≠ 0 →
      (sLFSRStep taps)^[2 ^ n - 1] s = s ∧
        Set.InjOn (fun t : ℕ ↦ (sLFSRStep taps)^[t] s) (Set.Iio (2 ^ n - 1))

/-- Characterization of `IsMaximalLFSR`. -/
theorem isMaximalLFSR_iff {n : ℕ} {taps : BitString n} :
    IsMaximalLFSR taps ↔
      0 < n ∧
        ∀ s : BitString n, s ≠ 0 →
          (sLFSRStep taps)^[2 ^ n - 1] s = s ∧
            Set.InjOn (fun t : ℕ ↦ (sLFSRStep taps)^[t] s) (Set.Iio (2 ^ n - 1)) := by
  rfl

/-- Tap mask of the 16-bit Fibonacci-type LFSR `sLFSR16` in Fig. 1 (`fig:sLFSR`, taps at
flip-flops `11, 13, 14, 16`, corresponding to coordinates `5, 3, 2, 0`). -/
@[expose] def sLFSR16Taps : BitString 16 :=
  fun i ↦ decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 5)

/-- Coordinate formula for `sLFSR16Taps`. -/
theorem sLFSR16Taps_eq (i : Fin 16) :
    sLFSR16Taps i = decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 5) := by
  rfl

/-- The state with only the last flip-flop (`r_n`, coordinate `0`) equal to `1`. -/
@[expose] def lastFlipFlopState {n : ℕ} : BitString n :=
  fun i ↦ decide (i.val = 0)

/-- Coordinate formula for `lastFlipFlopState`. -/
theorem lastFlipFlopState_eq {n : ℕ} (i : Fin n) :
    lastFlipFlopState i = decide (i.val = 0) := by
  rfl

/-- Coordinate `0` of `lastFlipFlopState` is `true`. -/
@[simp] theorem lastFlipFlopState_zero {n : ℕ} (hn : 0 < n) :
    lastFlipFlopState ⟨0, hn⟩ = true := by
  simp [lastFlipFlopState]

/-- Nonzero coordinates of `lastFlipFlopState` are `false`. -/
theorem lastFlipFlopState_of_ne_zero {n : ℕ} {i : Fin n} (hi : i.val ≠ 0) :
    lastFlipFlopState i = false := by
  simp [lastFlipFlopState, hi]

/-- The state with only the first flip-flop (`r_1`, coordinate `n - 1`) equal to `1`. -/
@[expose] def firstFlipFlopState {n : ℕ} : BitString n :=
  fun i ↦ decide (i.val = n - 1)

/-- Coordinate formula for `firstFlipFlopState`. -/
theorem firstFlipFlopState_eq {n : ℕ} (i : Fin n) :
    firstFlipFlopState i = decide (i.val = n - 1) := by
  rfl

/-- Coordinate `n - 1` of `firstFlipFlopState` is `true`. -/
@[simp] theorem firstFlipFlopState_last {n : ℕ} (hn : 0 < n) :
    firstFlipFlopState ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = true := by
  simp [firstFlipFlopState]

/-- Coordinates strictly below `n - 1` of `firstFlipFlopState` are `false`. -/
theorem firstFlipFlopState_of_ne_last {n : ℕ} {i : Fin n} (hi : i.val ≠ n - 1) :
    firstFlipFlopState i = false := by
  simp [firstFlipFlopState, hi]

/-! ### Section 4: Extended Fibonacci LFSR (`sec:eLFSR`, Fig. 3) -/

/-- `(n - 1)`-input NOR gate on the first `n - 1` flip-flops (`r_1, …, r_{n-1}`, coordinates
`1, …, n - 1`), outputting `true` iff all of them are `false` (Fig. 3, `main.tex:334–335`). -/
@[expose] def prefixNor {n : ℕ} (state : BitString n) : Bool :=
  decide (∀ i : Fin n, 0 < i.val → state i = false)

/-- Boolean characterization of `prefixNor`. -/
theorem prefixNor_eq {n : ℕ} (state : BitString n) :
    prefixNor state = decide (∀ i : Fin n, 0 < i.val → state i = false) := by
  rfl

/-- One clock cycle of an `n`-bit extended Fibonacci LFSR (`eLFSR`, Fig. 3, `sec:eLFSR`):
inverts the feedback bit iff the first `n - 1` flip-flops are all zero, inserting the all-zero
state into the cycle. -/
@[expose] def eLFSRStep {n : ℕ} (taps state : BitString n) : BitString n :=
  fun i ↦
    if h : i.val + 1 < n then state ⟨i.val + 1, h⟩
    else xor (taps ⬝ᵥ state) (prefixNor state)

/-- Primary bit stream `a_t` produced by an `n`-bit extended LFSR (`0 < n`) started in `state`. -/
@[expose] def eLFSRStream {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) : Bool :=
  ((eLFSRStep taps)^[t] state) ⟨0, hn⟩

/-- Evaluation formula for `eLFSRStream`. -/
theorem eLFSRStream_eq {n : ℕ} (taps state : BitString n) (hn : 0 < n) (t : ℕ) :
    eLFSRStream taps state hn t = ((eLFSRStep taps)^[t] state) ⟨0, hn⟩ := by
  rfl

/-- Interior coordinates of `eLFSRStep` shift down by one index. -/
@[simp] theorem eLFSRStep_apply_lt {n : ℕ} (taps state : BitString n) (i : Fin n)
    (hi : i.val + 1 < n) :
    eLFSRStep taps state i = state ⟨i.val + 1, hi⟩ := by
  simp [eLFSRStep, hi]

/-- The top coordinate `n - 1` of `eLFSRStep` receives `xor (taps ⬝ᵥ state) (prefixNor state)`. -/
@[simp] theorem eLFSRStep_apply_last {n : ℕ} (taps state : BitString n) (hn : 0 < n) :
    eLFSRStep taps state ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      xor (taps ⬝ᵥ state) (prefixNor state) := by
  simp only [eLFSRStep]
  rw [dite_eq_right (by omega)]

/-- `(n - 1)`-input literal NAND gate on the first `n - 1` flip-flops (`r_1, …, r_{n-1}`), used to
document the prose wording ("NAND", `main.tex:333–334`) vs. Fig. 3's `nor gate` (`main.tex:245`). -/
@[expose] def prefixNand {n : ℕ} (state : BitString n) : Bool :=
  decide (¬ ∀ i : Fin n, 0 < i.val → state i = true)

/-- Boolean characterization of `prefixNand`. -/
theorem prefixNand_eq {n : ℕ} (state : BitString n) :
    prefixNand state = decide (¬ ∀ i : Fin n, 0 < i.val → state i = true) := by
  rfl

/-- Extended-LFSR transition obtained by replacing the NOR gate of Fig. 3 with a literal NAND gate
on flip-flops `r_1, …, r_{n-1}`. -/
@[expose] def eLFSRNandStep {n : ℕ} (taps state : BitString n) : BitString n :=
  fun i ↦
    if h : i.val + 1 < n then state ⟨i.val + 1, h⟩
    else xor (taps ⬝ᵥ state) (prefixNand state)

/-- Interior coordinates of `eLFSRNandStep` shift down by one index. -/
@[simp] theorem eLFSRNandStep_apply_lt {n : ℕ} (taps state : BitString n) (i : Fin n)
    (hi : i.val + 1 < n) :
    eLFSRNandStep taps state i = state ⟨i.val + 1, hi⟩ := by
  simp [eLFSRNandStep, hi]

/-- The top coordinate `n - 1` of `eLFSRNandStep` receives
`xor (taps ⬝ᵥ state) (prefixNand state)`. -/
@[simp] theorem eLFSRNandStep_apply_last {n : ℕ} (taps state : BitString n) (hn : 0 < n) :
    eLFSRNandStep taps state ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      xor (taps ⬝ᵥ state) (prefixNand state) := by
  simp only [eLFSRNandStep]
  rw [dite_eq_right (by omega)]

/-! ### Section 3: Von Neumann extractor (`sec:vonNeumann_generator`, Table 1) -/

/-- Translation table of the von Neumann extractor (Table 1, `tab:vonNeumann_generator`):
`(0,0) ↦ Λ`, `(0,1) ↦ 1`, `(1,0) ↦ 0`, `(1,1) ↦ Λ`. -/
@[expose] def vonNeumannStep : Bool → Bool → Option Bool
  | false, false => none
  | false, true => some true
  | true, false => some false
  | true, true => none

/-- `vonNeumannStep false false = none`. -/
@[simp] theorem vonNeumannStep_false_false : vonNeumannStep false false = none := by rfl

/-- `vonNeumannStep false true = some true`. -/
@[simp] theorem vonNeumannStep_false_true : vonNeumannStep false true = some true := by rfl

/-- `vonNeumannStep true false = some false`. -/
@[simp] theorem vonNeumannStep_true_false : vonNeumannStep true false = some false := by rfl

/-- `vonNeumannStep true true = none`. -/
@[simp] theorem vonNeumannStep_true_true : vonNeumannStep true true = none := by rfl

/-- Non-overlapping (step-2) von Neumann extractor reading disjoint pairs `(a_{2j}, a_{2j+1})`. -/
@[expose] def vonNeumannOutput (a : ℕ → Bool) (j : ℕ) : Option Bool :=
  vonNeumannStep (a (2 * j)) (a (2 * j + 1))

/-- Evaluation formula for `vonNeumannOutput`. -/
theorem vonNeumannOutput_eq (a : ℕ → Bool) (j : ℕ) :
    vonNeumannOutput a j = vonNeumannStep (a (2 * j)) (a (2 * j + 1)) := by
  rfl

/-- Bit-recycling (step-1) von Neumann extractor reading overlapping pairs `(a_j, a_{j+1})`
(`main.tex:215–216`, `440–447`). -/
@[expose] def vonNeumannSliding (a : ℕ → Bool) (j : ℕ) : Option Bool :=
  vonNeumannStep (a j) (a (j + 1))

/-- Evaluation formula for `vonNeumannSliding`. -/
theorem vonNeumannSliding_eq (a : ℕ → Bool) (j : ℕ) :
    vonNeumannSliding a j = vonNeumannStep (a j) (a (j + 1)) := by
  rfl

/-- Valid output bit list emitted by `vonNeumannOutput a` over `len` pairs (`2 * len` bits). -/
@[expose] def vonNeumannValidList (a : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).filterMap (vonNeumannOutput a)

/-- Valid output bit list emitted by `vonNeumannSliding a` over `len` overlapping steps. -/
@[expose] def vonNeumannSlidingValidList (a : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).filterMap (vonNeumannSliding a)

/-- Expansion of `vonNeumannSlidingValidList` as a `List.filterMap`. -/
theorem vonNeumannSlidingValidList_eq (a : ℕ → Bool) (len : ℕ) :
    vonNeumannSlidingValidList a len = (List.range len).filterMap (vonNeumannSliding a) := by
  rfl

/-! ### Section 5: Three-bit extractor (`sec:threebit_generator`, Table 2) -/

/-- Translation table of the three-bit extractor (Table 2, `tab:threebit_generator`), mapping
three input bits `(a_{3j}, a_{3j+1}, a_{3j+2})` to two three-state outputs `(b_{2j}, b_{2j+1})`. -/
@[expose] def threeBitStep : Bool → Bool → Bool → Option Bool × Option Bool
  | false, false, false => (none, none)
  | false, false, true => (some false, none)
  | false, true, false => (some true, some true)
  | false, true, true => (some false, some true)
  | true, false, false => (some true, some false)
  | true, false, true => (some true, none)
  | true, true, false => (some false, some false)
  | true, true, true => (none, none)

/-- Valid output bits (0, 1, or 2 bits) emitted by `threeBitStep x y z`. -/
@[expose] def threeBitStepBits (x y z : Bool) : List Bool :=
  let p := threeBitStep x y z
  [p.1, p.2].filterMap id

/-- Non-overlapping (step-3) three-bit extractor reading triples `(a_{3j}, a_{3j+1}, a_{3j+2})`. -/
@[expose] def threeBitOutput (a : ℕ → Bool) (j : ℕ) : Option Bool × Option Bool :=
  threeBitStep (a (3 * j)) (a (3 * j + 1)) (a (3 * j + 2))

/-- Evaluation formula for `threeBitOutput`. -/
theorem threeBitOutput_eq (a : ℕ → Bool) (j : ℕ) :
    threeBitOutput a j = threeBitStep (a (3 * j)) (a (3 * j + 1)) (a (3 * j + 2)) := by
  rfl

/-- Valid output bit list emitted by `threeBitOutput a` over `len` triples (`3 * len` bits). -/
@[expose] def threeBitValidList (a : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).flatMap fun j ↦
    threeBitStepBits (a (3 * j)) (a (3 * j + 1)) (a (3 * j + 2))

/-- Expansion of `threeBitValidList` as a `List.flatMap`. -/
theorem threeBitValidList_eq (a : ℕ → Bool) (len : ℕ) :
    threeBitValidList a len =
      (List.range len).flatMap fun j ↦
        threeBitStepBits (a (3 * j)) (a (3 * j + 1)) (a (3 * j + 2)) := by
  rfl

/-! ### Section 6: Run extractor (`sec:run_generator`, Tables 3–4) -/

/-- Three-bit sliding-window translation table of the run extractor (Table 3,
`tab:triplet_generator`): outputs `some z` iff `x ≠ y`, and `none` (`Λ`) otherwise. -/
@[expose] def runTripletStep (x y z : Bool) : Option Bool :=
  if x != y then some z else none

/-- Explicit formula for `runTripletStep`. -/
theorem runTripletStep_eq (x y z : Bool) :
    runTripletStep x y z = if x != y then some z else none := by
  rfl

/-- `runTripletStep` outputs `none` when its first two arguments coincide. -/
@[simp] theorem runTripletStep_self (x z : Bool) : runTripletStep x x z = none := by
  simp [runTripletStep]

/-- Run extractor (three-bit interpretation) on sliding triples `(a_j, a_{j+1}, a_{j+2})`. -/
@[expose] def runTripletOutput (a : ℕ → Bool) (j : ℕ) : Option Bool :=
  runTripletStep (a j) (a (j + 1)) (a (j + 2))

/-- Evaluation formula for `runTripletOutput`. -/
theorem runTripletOutput_eq (a : ℕ → Bool) (j : ℕ) :
    runTripletOutput a j = runTripletStep (a j) (a (j + 1)) (a (j + 2)) := by
  rfl

/-- Valid output bit list emitted by `runTripletOutput a` over `len` clock steps. -/
@[expose] def runTripletValidList (a : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).filterMap (runTripletOutput a)

/-- Expansion of `runTripletValidList` as a `List.filterMap`. -/
theorem runTripletValidList_eq (a : ℕ → Bool) (len : ℕ) :
    runTripletValidList a len = (List.range len).filterMap (runTripletOutput a) := by
  rfl

/-- Run-length translation table of the run extractor (Table 4, `tab:runlength_generator`):
a run of length `1` outputs `!val`, while a run of length `≥ 2` outputs `val`. -/
@[expose] def runLengthBit (val : Bool) (len : ℕ) : Bool :=
  if len = 1 then !val else val

/-- `runLengthBit` flips a run of length `1`. -/
@[simp] theorem runLengthBit_one (val : Bool) : runLengthBit val 1 = !val := by
  simp [runLengthBit]

/-- `runLengthBit` preserves a run of length `≠ 1`. -/
theorem runLengthBit_of_ne_one (val : Bool) {len : ℕ} (h : len ≠ 1) :
    runLengthBit val len = val := by
  simp [runLengthBit, h]

/-- A non-empty maximal run of identical bits. -/
@[ext] structure BitRun where
  /-- The common bit value of the run. -/
  val : Bool
  /-- The length of the run. -/
  len : ℕ
  /-- Every run has positive length. -/
  len_pos : 0 < len
  deriving DecidableEq

/-- Expand a `BitRun` into its list of `len` copies of `val`. -/
@[expose] def BitRun.toList (r : BitRun) : List Bool :=
  List.replicate r.len r.val

/-- Expansion of `BitRun.toList` as `List.replicate`. -/
theorem BitRun.toList_eq (r : BitRun) : r.toList = List.replicate r.len r.val := by
  rfl

/-- Output bit assigned to a `BitRun` by the run-length interpretation (Table 4,
`tab:runlength_generator`). -/
@[expose] def BitRun.outputBit (r : BitRun) : Bool :=
  runLengthBit r.val r.len

/-- Formula for `BitRun.outputBit`. -/
theorem BitRun.outputBit_eq (r : BitRun) : r.outputBit = runLengthBit r.val r.len := by
  rfl

/-- A list of non-empty bit runs forms a cyclic maximal-run decomposition when it has at least
two runs and adjacent runs (including last-to-first wrap-around) have opposite bit values. -/
def IsCyclicRunDecomp (runs : List BitRun) : Prop :=
  2 ≤ runs.length ∧
    (∀ (i : ℕ) (hi : i + 1 < runs.length),
      (runs[i]'(Nat.lt_of_succ_lt hi)).val ≠ (runs[i + 1]'hi).val) ∧
    ∀ (h0 : 0 < runs.length),
      (runs[runs.length - 1]'(Nat.sub_lt h0 Nat.one_pos)).val ≠ (runs[0]'h0).val

/-- Characterization of `IsCyclicRunDecomp`. -/
theorem isCyclicRunDecomp_iff {runs : List BitRun} :
    IsCyclicRunDecomp runs ↔
      2 ≤ runs.length ∧
        (∀ (i : ℕ) (hi : i + 1 < runs.length),
          (runs[i]'(Nat.lt_of_succ_lt hi)).val ≠ (runs[i + 1]'hi).val) ∧
        ∀ (h0 : 0 < runs.length),
          (runs[runs.length - 1]'(Nat.sub_lt h0 Nat.one_pos)).val ≠ (runs[0]'h0).val := by
  rfl

/-- Periodic bit stream obtained by repeating the concatenation of a list of runs cyclically. -/
@[expose] def cyclicRunStream (runs : List BitRun) (t : ℕ) : Bool :=
  let flat := runs.flatMap BitRun.toList
  if h : 0 < flat.length then flat[t % flat.length]'(Nat.mod_lt t h) else false

/-- Evaluation formula for `cyclicRunStream`. -/
theorem cyclicRunStream_eq (runs : List BitRun) (t : ℕ) :
    cyclicRunStream runs t =
      let flat := runs.flatMap BitRun.toList
      if h : 0 < flat.length then flat[t % flat.length]'(Nat.mod_lt t h) else false := by
  rfl

/-! ### Section 8: Balanced four-bit extractor (`main.tex:762–765`) -/

/-- A balanced four-bit translation table mapping 4 input bits to up to 3 valid output bits:
`0000` and `1111` yield 0 bits, 2 inputs yield all 1-bit outputs, 4 inputs yield all 2-bit outputs,
and 8 inputs yield all 3-bit outputs (`34 / 64 = 17 / 32` efficiency, `main.tex:762–763`). -/
@[expose] def fourBitStep : Bool → Bool → Bool → Bool → List Bool
  | false, false, false, false => []
  | false, false, false, true => [false]
  | false, false, true, false => [false, false]
  | false, false, true, true => [false, true]
  | false, true, false, false => [false, false, false]
  | false, true, false, true => [false, false, true]
  | false, true, true, false => [false, true, false]
  | false, true, true, true => [false, true, true]
  | true, false, false, false => [true, false, false]
  | true, false, false, true => [true, false, true]
  | true, false, true, false => [true, true, false]
  | true, false, true, true => [true, true, true]
  | true, true, false, false => [true, false]
  | true, true, false, true => [true, true]
  | true, true, true, false => [true]
  | true, true, true, true => []

/-- Valid output bit list emitted by `fourBitStep` on `len` non-overlapping 4-bit blocks. -/
@[expose] def fourBitValidList (a : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).flatMap fun j ↦
    fourBitStep (a (4 * j)) (a (4 * j + 1)) (a (4 * j + 2)) (a (4 * j + 3))

/-- Expansion of `fourBitValidList` as a `List.flatMap`. -/
theorem fourBitValidList_eq (a : ℕ → Bool) (len : ℕ) :
    fourBitValidList a len =
      (List.range len).flatMap fun j ↦
        fourBitStep (a (4 * j)) (a (4 * j + 1)) (a (4 * j + 2)) (a (4 * j + 3)) := by
  rfl

/-! ### Section 7: Circular autocorrelation and discrete power spectrum (`main.tex:663–689`) -/

/-- Real-valued bit encoding (`false ↦ 0`, `true ↦ 1`). -/
@[expose] noncomputable def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- `bitVal false = 0`. -/
@[simp] theorem bitVal_false : bitVal false = 0 := rfl

/-- `bitVal true = 1`. -/
@[simp] theorem bitVal_true : bitVal true = 1 := rfl

/-- Squaring a `{0, 1}` bit value leaves it unchanged. -/
@[simp] theorem bitVal_sq (b : Bool) : (bitVal b) ^ 2 = bitVal b := by
  cases b <;> simp

/-- Arithmetic mean of a finite binary block `b : Fin P → Bool`. -/
noncomputable def seqMean {P : ℕ} (b : Fin P → Bool) : ℝ :=
  (∑ j : Fin P, bitVal (b j)) / (P : ℝ)

/-- Expansion of `seqMean`. -/
theorem seqMean_eq {P : ℕ} (b : Fin P → Bool) :
    seqMean b = (∑ j : Fin P, bitVal (b j)) / (P : ℝ) := by
  rfl

/-- Zero-mean centered sequence `b_j - mean(b)`. -/
noncomputable def seqCentered {P : ℕ} (b : Fin P → Bool) (j : Fin P) : ℝ :=
  bitVal (b j) - seqMean b

/-- Expansion of `seqCentered`. -/
theorem seqCentered_eq {P : ℕ} (b : Fin P → Bool) (j : Fin P) :
    seqCentered b j = bitVal (b j) - seqMean b := by
  rfl

/-- Normalized circular autocorrelation at lag `τ` of a `P`-periodic bit stream (`0 < P`). -/
noncomputable def circularAutocorr {P : ℕ} (hP : 0 < P) (b : Fin P → Bool) (τ : ℕ) : ℝ :=
  (∑ j : Fin P, seqCentered b j * seqCentered b ⟨(j.val + τ) % P, Nat.mod_lt _ hP⟩) /
    (∑ j : Fin P, (seqCentered b j) ^ 2)

/-- Expansion of `circularAutocorr`. -/
theorem circularAutocorr_eq {P : ℕ} (hP : 0 < P) (b : Fin P → Bool) (τ : ℕ) :
    circularAutocorr hP b τ =
      (∑ j : Fin P, seqCentered b j * seqCentered b ⟨(j.val + τ) % P, Nat.mod_lt _ hP⟩) /
        (∑ j : Fin P, (seqCentered b j) ^ 2) := by
  rfl

/-- Normalized discrete Fourier transform coefficient `B_k` of a `P`-periodic binary sequence. -/
noncomputable def dftCoeff {P : ℕ} (b : Fin P → Bool) (k : Fin P) : ℂ :=
  ((P : ℂ)⁻¹) *
    ∑ j : Fin P,
      (bitVal (b j) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ))

/-- Expansion of `dftCoeff`. -/
theorem dftCoeff_eq {P : ℕ} (b : Fin P → Bool) (k : Fin P) :
    dftCoeff b k =
      ((P : ℂ)⁻¹) *
        ∑ j : Fin P,
          (bitVal (b j) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / (P : ℂ)) := by
  rfl

/-- Discrete power spectrum `|B_k|^2` at frequency bin `k` of a `P`-periodic binary sequence. -/
noncomputable def powerSpectrum {P : ℕ} (b : Fin P → Bool) (k : Fin P) : ℝ :=
  ‖dftCoeff b k‖ ^ 2

/-- Expansion of `powerSpectrum`. -/
theorem powerSpectrum_eq {P : ℕ} (b : Fin P → Bool) (k : Fin P) :
    powerSpectrum b k = ‖dftCoeff b k‖ ^ 2 := by
  rfl

end Papers.arxiv_2404_12011
