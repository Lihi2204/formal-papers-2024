module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Papers.arxiv_2411_02602.Theorem1BQP
public import Papers.arxiv_2411_02602.OracleCoupling

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time History Replay for Oracle Simulation

Deterministic history replay (`replayStep`, `replayHistory`, `prepXBufFn`, `outAcceptFn`) and
polynomial-time certificates for `ampAvgCircuit` widths/gates and memoized oracle lookups, used by
the reverse Theorem 1 simulator (`BPP^A ⊆ BQP`).

## Main definitions

* `Papers.arxiv_2411_02602.lookupFirst`
* `Papers.arxiv_2411_02602.replayStep`, `Papers.arxiv_2411_02602.replayHistory`
* `Papers.arxiv_2411_02602.prepXBufFn`, `Papers.arxiv_2411_02602.outAcceptFn`

## Main results

* `Papers.arxiv_2411_02602.lookupFirst_eq_lookup`
* `Papers.arxiv_2411_02602.computableInPolyTime_ampAvgCircuit_width`
* `Papers.arxiv_2411_02602.computableInPolyTime_ampAvgCircuit_gates`
* `Papers.arxiv_2411_02602.computableInPolyTime_prepXBufFn`
* `Papers.arxiv_2411_02602.computableInPolyTime_outAcceptFn`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open GateCode Finset

section ReplayPolyTime

/-- Left-fold lookup returning the first value matching key `req` in an association list. -/
@[expose] def lookupFirst (req : List Bool) (memo : List (List Bool × List Bool)) :
    Option (List Bool) :=
  memo.foldl (fun acc kv => acc.elim (if kv.1 = req then some kv.2 else none) some) none

theorem lookupFirst_eq_lookup (req : List Bool) (memo : List (List Bool × List Bool)) :
    lookupFirst req memo = memo.lookup req := by
  have hgen : ∀ (l : List (List Bool × List Bool)) (init : Option (List Bool)),
      l.foldl (fun acc kv => acc.elim (if kv.1 = req then some kv.2 else none) some) init =
        init.elim (l.lookup req) some := by
    intro l
    induction l with
    | nil => intro init; cases init <;> rfl
    | cons kv rest ih =>
      intro init
      cases init with
      | some v =>
        simp only [List.foldl_cons, Option.elim_some]
        exact ih (some v)
      | none =>
        simp only [List.foldl_cons, Option.elim_none, List.lookup]
        by_cases h : kv.1 = req
        · rw [ite_eq_left h, show (req == kv.1) = true from beq_iff_eq.mpr h.symm]
          exact ih (some kv.2)
        · rw [ite_eq_right h, show (req == kv.1) = false from beq_false_of_ne (Ne.symm h)]
          exact ih none
  exact hgen memo none

private theorem computableInPolyTime_lookupFirst :
    ComputableInPolyTime (fun p : List Bool × List (List Bool × List Bool) => lookupFirst p.1 p.2)
      (encPair encBits (encList (encPair encBits encBits))) (encOption encBits) := by
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × Option (List Bool)) × (List Bool × List Bool) =>
        q.1.2.elim (if q.2.1 = q.1.1 then some q.2.2 else none) some)
      (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits))
      (encOption encBits) := by
    have hnone : ComputableInPolyTime
        (fun q : (List Bool × Option (List Bool)) × (List Bool × List Bool) =>
          if q.2.1 = q.1.1 then some q.2.2 else none)
        (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits))
        (encOption encBits) := by
      have hcond : ComputableInPolyTime
          (fun q : (List Bool × Option (List Bool)) × (List Bool × List Bool) =>
            decide (q.2.1 = q.1.1))
          (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits)) encBool :=
        ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
      have hthen : ComputableInPolyTime
          (fun q : (List Bool × Option (List Bool)) × (List Bool × List Bool) => some q.2.2)
          (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits))
          (encOption encBits) :=
        (ComputableInPolyTime.optionSome encBits).comp (by fun_prop)
      have helse : ComputableInPolyTime
          (fun _ : (List Bool × Option (List Bool)) × (List Bool × List Bool) =>
            (none : Option (List Bool)))
          (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits))
          (encOption encBits) := ComputableInPolyTime.const none
      simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond hthen helse
    have hsome : ComputableInPolyTime
        (fun q : ((List Bool × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          some q.2)
        (encPair (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits)) encBits)
        (encOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp (by fun_prop)
    exact ComputableInPolyTime.optionElimWithInput (by fun_prop) hnone hsome
  refine (ComputableInPolyTime.foldlWith_spec (encA := encPair encBits encBits)
    (encL := encList (encPair encBits encBits)) (encB := encOption encBits)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ => none)
    (step := fun req acc kv => acc.elim (if kv.1 = req then some kv.2 else none) some)
    (by fun_prop) (by fun_prop) (ComputableInPolyTime.const none) hstep
    (fun p _ acc => acc = none ∨ ∃ kv ∈ p.2, acc = some kv.2)
    (fun _ => Or.inl rfl)
    (fun p _ acc kv hpref hinv => by
      cases acc with
      | some v => exact hinv
      | none =>
        dsimp only [Option.elim_none]
        split_ifs
        · exact Or.inr ⟨kv, hpref.subset (by simp), rfl⟩
        · exact Or.inl rfl)
    (size := fun p => (encList (encPair encBits encBits) p.2).length + 2)
    (by
      have h1 : PolyBounded (fun p : List Bool × List (List Bool × List Bool) =>
          (encPair encBits (encList (encPair encBits encBits)) p).length)
          (fun p => (encList (encPair encBits encBits) p.2).length) :=
        PolyBounded.self.mono fun p => by simp only [length_encPair]; omega
      exact h1.add (PolyBounded.const 2))
    (fun p _ acc _ hinv => by
      rcases hinv with rfl | ⟨kv, hkv, rfl⟩
      · simp [encOption]
      · have hmem_le : ∀ (l : List (List Bool × List Bool)), kv ∈ l →
            (encPair encBits encBits kv).length ≤ (encList (encPair encBits encBits) l).length := by
          intro l
          induction l with
          | nil => intro h; simp at h
          | cons hd tl ih =>
            intro h
            have hcons : (encList (encPair encBits encBits) (hd :: tl)).length =
                2 * (encPair encBits encBits hd).length + 1 +
                  (encList (encPair encBits encBits) tl).length := by
              simp [encList_cons, length_frame]
            rcases List.mem_cons.mp h with rfl | htl
            · omega
            · have := ih htl; omega
        have hle := hmem_le p.2 hkv
        have hkv_le : kv.2.length ≤ (encPair encBits encBits kv).length := by
          simp only [length_encPair, encBits_apply]; omega
        have hopt : (encOption encBits (some kv.2)).length = kv.2.length + 1 := rfl
        omega)).1

private theorem computableInPolyTime_ampRounds (qV : Polynomial ℕ) :
    ComputableInPolyTime (fun T : ℕ => ampRounds qV T) encUnary encUnary := by
  have hq := computableInPolyTime_polyEval qV
  simp_rw [ampRounds_eq]
  fun_prop

private theorem computableInPolyTime_ampThresh {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s)
    (qV : Polynomial ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => ampThresh c s qV p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hc := hgap.computable_c
  have hs := hgap.computable_s
  have hL := computableInPolyTime_ampRounds qV
  have hL_nat : ComputableInPolyTime (fun p : ℕ × ℕ => ampRounds qV p.1)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hL.comp (by fun_prop))
  have hL_rat : ComputableInPolyTime (fun p : ℕ × ℕ => (ampRounds qV p.1 : ℚ))
      (encPair encUnary encUnary) encRat :=
    ComputableInPolyTime.rat_natCast.comp hL_nat
  have hmid : ComputableInPolyTime (fun p : ℕ × ℕ => (c p.2 + s p.2) / 2)
      (encPair encUnary encUnary) encRat :=
    ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_add' (hc.comp (by fun_prop)) (hs.comp (by fun_prop)))
      (ComputableInPolyTime.const (2 : ℚ))
  have hq : ComputableInPolyTime
      (fun p : ℕ × ℕ => (ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2))
      (encPair encUnary encUnary) encRat :=
    ComputableInPolyTime.rat_mul' hL_rat hmid
  have hfl : ComputableInPolyTime
      (fun p : ℕ × ℕ => (Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2))).natAbs)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.rat_floor' hq)
  have hnonneg (p : ℕ × ℕ) : 0 ≤ (ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2) := by
    have hsn := hgap.nonneg_s p.2
    have hcn : (0 : ℚ) ≤ c p.2 := by
      have : (s p.2 : ℝ) ≤ (c p.2 : ℝ) := hgap.le p.2
      have hsc : s p.2 ≤ c p.2 := by exact_mod_cast this
      linarith
    positivity
  have hle_L (p : ℕ × ℕ) : ampThresh c s qV p.1 p.2 ≤ ampRounds qV p.1 := by
    rw [ampThresh_eq]
    have h1 : (c p.2 + s p.2) / 2 ≤ 1 := by
      have hcle := hgap.le_one_c p.2
      have hsc : s p.2 ≤ c p.2 := by exact_mod_cast hgap.le p.2
      linarith
    have h2 : (ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2) ≤ (ampRounds qV p.1 : ℚ) := by
      nlinarith [show (0 : ℚ) ≤ (ampRounds qV p.1 : ℚ) by positivity]
    have hfl_le : (Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2)) : ℚ) ≤
        (ampRounds qV p.1 : ℚ) := (Rat.floor_le _).trans h2
    have h3 : Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2)) ≤
      (ampRounds qV p.1 : ℤ) := by
      exact_mod_cast hfl_le
    omega
  have heq : (fun p : ℕ × ℕ => ampThresh c s qV p.1 p.2) =
      fun p => (Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2))).natAbs := by
    funext p
    rw [ampThresh_eq]
    have hlt : (0 : ℚ) <
        ((Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2)) + 1 : ℤ) : ℚ) :=
      lt_of_le_of_lt (hnonneg p) (Rat.lt_floor_add_one _)
    have hfl_nn : 0 ≤ Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2)) := by
      have h1 : (0 : ℤ) < Rat.floor ((ampRounds qV p.1 : ℚ) * ((c p.2 + s p.2) / 2)) + 1 := by
        exact_mod_cast hlt
      omega
    omega
  refine ComputableInPolyTime.binary_to_unary_bounded
    (heq ▸ hfl) (hL.comp (by fun_prop)) hle_L

private theorem computableInPolyTime_isValidApproxQuery :
    ComputableInPolyTime isValidApproxQuery encBits encBool := by
  have hre : ComputableInPolyTime
      (fun req : List Bool => encApproxQuery (unframe req, (dropFrame req).length))
      encBits encBits :=
    ComputableInPolyTime.encoding_comp (output := encApproxQuery)
      (ComputableInPolyTime.unframe.prod
        (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame))
  change ComputableInPolyTime (fun req => isValidApproxQuery req) encBits encBool
  simp_rw [isValidApproxQuery_eq]
  exact ComputableInPolyTime.decide_eq' hre ComputableInPolyTime.id'

private theorem computableInPolyTime_sampleEstimate :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => sampleEstimate p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      encRat := by
  let encP := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
  have hw_u : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) encP encUnary := by fun_prop
  have hprec_u : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) encP encUnary := by fun_prop
  have hT_u : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) encP encUnary := by fun_prop
  have hS_u : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
  have hcnt_u : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2) encP encUnary := by fun_prop
  have h2w : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => 2 ^ p.1.1.1.1) encP encNat :=
    ComputableInPolyTime.binary_two_pow.comp hw_u
  have hprec : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hprec_u
  have hT : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hT_u
  have hS : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hS_u
  have hcnt : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hcnt_u
  have h2 : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (2 : ℕ)) encP encNat := ComputableInPolyTime.const 2
  have h1 : ComputableInPolyTime
      (fun _ : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (1 : ℕ)) encP encNat := ComputableInPolyTime.const 1
  have hcond : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => decide (2 ^ p.1.1.1.1 < 2 * (p.1.1.2 + 1)))
      encP encBool :=
    ComputableInPolyTime.binary_lt' h2w
      (ComputableInPolyTime.binary_mul' h2 (ComputableInPolyTime.binary_add' hT h1))
  have hbranch1 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (((2 * p.2 * 2 ^ p.1.1.1.1 + p.1.2) / (2 * p.1.2) : ℕ) : ℚ))
      encP encRat := by
    have hnum := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' h2 hcnt) h2w) hS
    have hden := ComputableInPolyTime.binary_mul' h2 hS
    exact ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.binary_div' hnum hden)
  have hbranch2 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        Rat.divInt (((2 * (p.1.1.1.2 + 1) * p.2 * 2 ^ p.1.1.1.1) / p.1.2 : ℕ) : ℤ)
          ((2 * (p.1.1.1.2 + 1) : ℕ) : ℤ))
      encP encRat := by
    have hden_nat := ComputableInPolyTime.binary_mul' h2
      (ComputableInPolyTime.binary_add' hprec h1)
    have hnum_nat := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' hden_nat hcnt) h2w
    have hdiv_nat := ComputableInPolyTime.binary_div' hnum_nat hS
    exact ComputableInPolyTime.rat_divInt'
      (ComputableInPolyTime.intBin_natCast.comp hdiv_nat)
      (ComputableInPolyTime.intBin_natCast.comp hden_nat)
  simp_rw [sampleEstimate_eq]
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond hbranch1 hbranch2

theorem computableInPolyTime_shiftGates {γ : Type} {enc : γ ↪ List Bool}
    {o : γ → ℕ} {gs : γ → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map (GateCode.shift (o c)))
      enc (encList encGateCode) := by
  have hstep : ComputableInPolyTime (fun p : ℕ × GateCode => GateCode.shift p.1 p.2)
      (encPair encUnary encGateCode) encGateCode := by
    have hctrl : ComputableInPolyTime
        (fun p : ℕ × GateCode => p.2.2.2.map (· + p.1))
        (encPair encUnary encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith (f := fun q : ℕ × ℕ => q.2 + q.1) (by fun_prop)
        (ComputableInPolyTime.fst encUnary encGateCode) (by fun_prop)
    change ComputableInPolyTime
      (fun p : ℕ × GateCode => (p.2.1, p.2.2.1 + p.1, p.2.2.2.map (· + p.1))) _ _
    fun_prop
  exact ComputableInPolyTime.mapWith hstep ho hgs

theorem computableInPolyTime_ampAvgCircuit_width (V : UniformVerifierFamily)
    {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s) (qV : Polynomial ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ampAvgCircuit V c s qV p.1 p.2).width p.2)
      (encPair encUnary encUnary) encUnary := by
  have := V.computableInPolyTime_width
  have := V.computableInPolyTime_witnessLength
  have hL := computableInPolyTime_ampRounds qV
  have hT := computableInPolyTime_ampThresh hgap qV
  have heq : (fun p : ℕ × ℕ => (ampAvgCircuit V c s qV p.1 p.2).width p.2) =
      fun p => mwWidth V (fun _ => ampRounds qV p.1) (fun _ => ampThresh c s qV p.1 p.2) p.2 +
        V.witnessLength p.2 :=
    funext fun p => ampAvgCircuit_width V c s qV p.1 p.2
  rw [heq]
  exact ComputableInPolyTime.unary_add'
    (computableInPolyTime_mwWidth V (ComputableInPolyTime.snd encUnary encUnary)
      (hL.comp (ComputableInPolyTime.fst encUnary encUnary)) hT)
    (V.computableInPolyTime_witnessLength.comp (ComputableInPolyTime.snd encUnary encUnary))

theorem computableInPolyTime_ampAvgCircuit_gates (V : UniformVerifierFamily)
    {c s : ℕ → ℚ} (hgap : HasInversePolyGap c s) (qV : Polynomial ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ampAvgCircuit V c s qV p.1 p.2).gates p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  have := V.computableInPolyTime_witnessLength
  have hL := computableInPolyTime_ampRounds qV
  have hT := computableInPolyTime_ampThresh hgap qV
  have hmwW := computableInPolyTime_mwWidth V (ComputableInPolyTime.snd encUnary encUnary)
    (hL.comp (ComputableInPolyTime.fst encUnary encUnary)) hT
  have hH := computableInPolyTime_hadamardCodes (enc := encPair encUnary encUnary)
    (o := Prod.snd) (p := fun p => V.witnessLength p.2) (by fun_prop) (by fun_prop)
  have hEPR := computableInPolyTime_eprCnotCodes (enc := encPair encUnary encUnary)
    (n := Prod.snd) (m := fun p => mwWidth V (fun _ => ampRounds qV p.1)
      (fun _ => ampThresh c s qV p.1 p.2) p.2)
    (w := fun p => V.witnessLength p.2) (by fun_prop) hmwW (by fun_prop)
  have hmw := computableInPolyTime_mwCodes V (ComputableInPolyTime.snd encUnary encUnary)
    (hL.comp (ComputableInPolyTime.fst encUnary encUnary)) hT
  have heq : (fun p : ℕ × ℕ => (ampAvgCircuit V c s qV p.1 p.2).gates p.2) =
      fun p => hadamardCodes p.2 (V.witnessLength p.2) ++
        eprCnotCodes p.2
          (mwWidth V (fun _ => ampRounds qV p.1) (fun _ => ampThresh c s qV p.1 p.2) p.2)
          (V.witnessLength p.2) ++
        mwCodes V (fun _ => ampRounds qV p.1) (fun _ => ampThresh c s qV p.1 p.2) p.2 :=
    funext fun p => ampAvgCircuit_gates V c s qV p.1 p.2
  rw [heq]
  have hHE := (ComputableInPolyTime.listAppend encGateCode).comp (hH.prod hEPR)
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hHE.prod hmw)

/-- Deterministic single-step replay of a `MultiTapePTM` with a memoized oracle table, reading
coin `coin` and the step's sample outcome bits `outs`. -/
@[expose] def replayStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    (st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool))
    (stepBits : Bool × List Bool) :
    FiniteConfig k Bool Control Unit × List (List Bool × List Bool) :=
  let (cfg, memo) := st
  let (coin, outs) := stepBits
  match cfg.tapes.state with
  | none => (cfg, memo)
  | some control =>
    match machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols coin with
    | .step action symbol move => (cfg.step action symbol move, memo)
    | .query () next =>
      let req := (cfg.channels ()).1
      match lookupFirst req memo with
      | some r => (cfg.receive () next r, memo)
      | none =>
        let r :=
          if isValidApproxQuery req then
            let xq := unframe req
            let precDen := (dropFrame req).length
            let S := sampleCount T
            let cnt := ((outs.drop (xq.length * S)).take S).count true
            encRat (sampleEstimate (V.witnessLength xq.length) precDen T S cnt)
          else []
        (cfg.receive () next r, (req, r) :: memo)

/-- Extract step `u`'s `(coin, outs)` slice from the flat history bitstring `bits`
(`n` input bits followed by `t` blocks of `1 + B` bits). -/
@[expose] def extractStepBits (n B : ℕ) (bits : List Bool) (u : ℕ) : Bool × List Bool :=
  let base := n + u * (1 + B)
  (bits.getD base false, (bits.drop (base + 1)).take B)

/-- Replay `steps` steps from `FiniteConfig.init machine.initial (bits.take n)` using the history
bits in `bits`. -/
@[expose] def replayHistory {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily)
    (n T steps : ℕ) (bits : List Bool) :
    FiniteConfig k Bool Control Unit × List (List Bool × List Bool) :=
  let B := (T + 1) * sampleCount T
  (List.range steps).foldl
    (fun st u => replayStep machine V T st (extractStepBits n B bits u))
    (FiniteConfig.init machine.initial (bits.take n), [])

/-- Query-preparation Boolean function for step `t`: given `((n, t), bits)` where `bits` holds
`x`, steps `0..t-1` history, and `coin_t`, outputs `unframe req_t` if step `t` makes a fresh valid
query, and `[]` otherwise. -/
@[expose] def prepXBufFn {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ)
    (p : (ℕ × ℕ) × List Bool) : List Bool :=
  let n := p.1.1
  let T := cM * (n + 1) ^ dM
  let t := min p.1.2 T
  let B := (T + 1) * sampleCount T
  let (cfg, memo) := replayHistory machine V n T t p.2
  let coin := p.2.getD (n + t * (1 + B)) false
  match cfg.tapes.state with
  | none => []
  | some control =>
    match machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols coin with
    | .step _ _ _ => []
    | .query () _ =>
      let req := (cfg.channels ()).1
      match lookupFirst req memo with
      | some _ => []
      | none => if isValidApproxQuery req then unframe req else []

/-- Final acceptance Boolean function: given `(n, bits)` of length `histLen n (T n)`, replays all
`T n` steps and outputs `[decide (cfg_T.tapes.output = encBool true)]`. -/
@[expose] def outAcceptFn {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ)
    (p : ℕ × List Bool) : List Bool :=
  let n := p.1
  let T := cM * (n + 1) ^ dM
  let (cfg, _) := replayHistory machine V n T T p.2
  [decide (cfg.tapes.output = encBool true)]

theorem extractStepBits_eq (n B : ℕ) (bits : List Bool) (u : ℕ) :
    extractStepBits n B bits u =
      (bits.getD (n + u * (1 + B)) false, (bits.drop (n + u * (1 + B) + 1)).take B) := rfl

theorem replayStep_none {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    {st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)}
    (hst : st.1.tapes.state = none) (stepBits : Bool × List Bool) :
    replayStep machine V T st stepBits = st := by
  rcases st with ⟨cfg, memo⟩
  rcases stepBits with ⟨coin, outs⟩
  dsimp only at hst
  simp [replayStep, hst]

theorem replayStep_step {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    {st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)}
    {control : Control} (hst : st.1.tapes.state = some control)
    {coin : Bool} {outs : List Bool}
    {action symbol move}
    (hact : machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
      st.1.answerSymbols coin = .step action symbol move) :
    replayStep machine V T st (coin, outs) =
      (st.1.step action symbol move, st.2) := by
  rcases st with ⟨cfg, memo⟩
  dsimp only at hst hact
  simp [replayStep, hst, hact]

theorem replayStep_query_cached {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    {st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)}
    {control next : Control} (hst : st.1.tapes.state = some control)
    {coin : Bool} {outs r : List Bool}
    (hact : machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
      st.1.answerSymbols coin = .query () next)
    (hlu : st.2.lookup (st.1.channels ()).1 = some r) :
    replayStep machine V T st (coin, outs) = (st.1.receive () next r, st.2) := by
  rcases st with ⟨cfg, memo⟩
  dsimp only at hst hact hlu
  simp [replayStep, hst, hact, lookupFirst_eq_lookup, hlu]

theorem replayStep_query_fresh_invalid {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    {st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)}
    {control next : Control} (hst : st.1.tapes.state = some control)
    {coin : Bool} {outs : List Bool}
    (hact : machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
      st.1.answerSymbols coin = .query () next)
    (hlu : st.2.lookup (st.1.channels ()).1 = none)
    (hval : isValidApproxQuery (st.1.channels ()).1 = false) :
    replayStep machine V T st (coin, outs) =
      (st.1.receive () next [], ((st.1.channels ()).1, []) :: st.2) := by
  rcases st with ⟨cfg, memo⟩
  dsimp only at hst hact hlu hval
  simp [replayStep, hst, hact, lookupFirst_eq_lookup, hlu, hval]

theorem replayStep_query_fresh_valid {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    {st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)}
    {control next : Control} (hst : st.1.tapes.state = some control)
    {coin : Bool} {outs : List Bool}
    (hact : machine.tr control st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
      st.1.answerSymbols coin = .query () next)
    (hlu : st.2.lookup (st.1.channels ()).1 = none)
    (hval : isValidApproxQuery (st.1.channels ()).1 = true) :
    let req := (st.1.channels ()).1
    let xq := unframe req
    let precDen := (dropFrame req).length
    let S := sampleCount T
    let cnt := ((outs.drop (xq.length * S)).take S).count true
    let r := encRat (sampleEstimate (V.witnessLength xq.length) precDen T S cnt)
    replayStep machine V T st (coin, outs) = (st.1.receive () next r, (req, r) :: st.2) := by
  rcases st with ⟨cfg, memo⟩
  dsimp only at hst hact hlu hval
  simp [replayStep, hst, hact, lookupFirst_eq_lookup, hlu, hval]

theorem replayStep_channels_length_le_succ {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (T : ℕ)
    (st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool))
    (stepBits : Bool × List Bool) :
    ((replayStep machine V T st stepBits).1.channels ()).1.length ≤
      (st.1.channels ()).1.length + 1 := by
  rcases st with ⟨cfg, memo⟩
  rcases stepBits with ⟨coin, outs⟩
  unfold replayStep
  dsimp only
  cases hst : cfg.tapes.state with
  | none => dsimp only; omega
  | some control =>
    dsimp only
    cases hact : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols coin with
    | step action symbol move =>
      dsimp only
      exact length_channel_step_le cfg action symbol move
    | query q next =>
      cases q
      dsimp only
      cases lookupFirst (cfg.channels ()).1 memo <;> simp [FiniteConfig.receive]

theorem replayHistory_zero {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily)
    (n T : ℕ) (bits : List Bool) :
    replayHistory machine V n T 0 bits =
      (FiniteConfig.init machine.initial (bits.take n), []) := rfl

theorem replayHistory_succ {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily)
    (n T steps : ℕ) (bits : List Bool) :
    replayHistory machine V n T (steps + 1) bits =
      replayStep machine V T (replayHistory machine V n T steps bits)
        (extractStepBits n ((T + 1) * sampleCount T) bits steps) := by
  unfold replayHistory
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem replayHistory_eq_foldl {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily)
    (n T steps : ℕ) (bits : List Bool) :
    replayHistory machine V n T steps bits =
      (List.range steps).foldl
        (fun st u => replayStep machine V T st
          (extractStepBits n ((T + 1) * sampleCount T) bits u))
        (FiniteConfig.init machine.initial (bits.take n), []) := rfl

theorem prepXBufFn_eq_unframe {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM n t : ℕ)
    (bits : List Bool) (ht : t ≤ cM * (n + 1) ^ dM)
    {control next : Control}
    (hst : (replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.tapes.state = some control)
    (hact : machine.tr control
      (replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.tapes.inputSymbol
      (replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.tapes.workTapeSymbols
      (replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.answerSymbols
      (bits.getD (n + t * (1 + (cM * (n + 1) ^ dM + 1) * sampleCount (cM * (n + 1) ^ dM))) false) =
      .query () next)
    (hlu : (replayHistory machine V n (cM * (n + 1) ^ dM) t bits).2.lookup
      ((replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.channels ()).1 = none)
    (hval : isValidApproxQuery
      ((replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.channels ()).1 = true) :
    prepXBufFn machine V cM dM ((n, t), bits) =
      unframe ((replayHistory machine V n (cM * (n + 1) ^ dM) t bits).1.channels ()).1 := by
  unfold prepXBufFn
  simp only [Nat.min_eq_left ht, hst, hact, lookupFirst_eq_lookup, hlu, hval, ↓reduceIte]

theorem outAcceptFn_eq {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM n : ℕ)
    (bits : List Bool) :
    outAcceptFn machine V cM dM (n, bits) =
      let T := cM * (n + 1) ^ dM
      [decide ((replayHistory machine V n T T bits).1.tapes.output = encBool true)] := rfl

private theorem length_sampleEstimate_reply_le (w precDen T S cnt : ℕ)
    (hcnt : cnt ≤ S) (hS : 0 < S) :
    (encRat (sampleEstimate w precDen T S cnt)).length ≤ 2 * w + 3 * precDen + 16 := by
  refine length_encRat_le_of_abs_le ?_ (sampleEstimate_den_le w precDen T S cnt)
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcnt_le : (cnt : ℝ) ≤ (S : ℝ) := by exact_mod_cast hcnt
  have h2w_ge : (1 : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.one_le_pow w 2 (by omega)
  rw [sampleEstimate_eq]
  split_ifs with hsmall
  · have hq_nn : (0 : ℝ) ≤ (((2 * cnt * 2 ^ w + S) / (2 * S) : ℕ) : ℝ) := by positivity
    rw [Rat.cast_natCast, abs_of_nonneg hq_nn]
    have hdiv : ((2 * cnt * 2 ^ w + S) / (2 * S)) * (2 * S) ≤ 2 * cnt * 2 ^ w + S :=
      Nat.div_mul_le_self _ _
    have hdivR : (((2 * cnt * 2 ^ w + S) / (2 * S) : ℕ) : ℝ) * (2 * (S : ℝ)) ≤
        2 * (cnt : ℝ) * (2 : ℝ) ^ w + (S : ℝ) := by exact_mod_cast hdiv
    nlinarith
  · set D : ℕ := 2 * (precDen + 1)
    set num : ℕ := D * cnt * 2 ^ w
    have hcast : ((Rat.divInt ((num / S : ℕ) : ℤ) (D : ℤ) : ℚ) : ℝ) =
        ((num / S : ℕ) : ℝ) / (D : ℝ) := by rw [Rat.cast_divInt]; push_cast; rfl
    rw [hcast, abs_of_nonneg (by positivity)]
    have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp only [D]; positivity
    rw [div_le_iff₀ hDpos]
    have hdiv : (num / S) * S ≤ num := Nat.div_mul_le_self num S
    have hdivR : ((num / S : ℕ) : ℝ) * (S : ℝ) ≤ (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w := by
      have : ((num / S * S : ℕ) : ℝ) ≤ (num : ℝ) := by exact_mod_cast hdiv
      dsimp only [num] at this; push_cast at this; linarith
    have hprod : ((num / S : ℕ) : ℝ) * (S : ℝ) ≤ 2 * (2 : ℝ) ^ w * (D : ℝ) * (S : ℝ) := by
      have h1 : (D : ℝ) * (cnt : ℝ) * (2 : ℝ) ^ w ≤ (D : ℝ) * (S : ℝ) * (2 : ℝ) ^ w := by
        nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ w by positivity]
      nlinarith [show (0 : ℝ) ≤ (D : ℝ) * (S : ℝ) * (2 : ℝ) ^ w by positivity]
    exact le_of_mul_le_mul_right hprod hSpos

private theorem computableInPolyTime_replayStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × (FiniteConfig k Bool Control Unit × List (List Bool × List Bool))) ×
          (Bool × List Bool) =>
        replayStep machine V p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair encFiniteConfig (encList (encPair encBits encBits))))
        (encPair encBool encBits))
      (encPair encFiniteConfig (encList (encPair encBits encBits))) := by
  let encSt := encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
    (encList (encPair encBits encBits))
  let encIn := encPair (encPair encUnary encSt) (encPair encBool encBits)
  let Ty := (ℕ × (FiniteConfig k Bool Control Unit × List (List Bool × List Bool))) ×
    (Bool × List Bool)
  have hW := V.computableInPolyTime_witnessLength
  have hcfg : ComputableInPolyTime (fun p : Ty => p.1.2.1) encIn
      (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hmemo : ComputableInPolyTime (fun p : Ty => p.1.2.2) encIn
      (encList (encPair encBits encBits)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hTarg : ComputableInPolyTime (fun p : Ty => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcoin : ComputableInPolyTime (fun p : Ty => p.2.1) encIn encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have houts : ComputableInPolyTime (fun p : Ty => p.2.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have htapes : ComputableInPolyTime (fun p : Ty => p.1.2.1.tapes) encIn
      (encFiniteCfg (k := k) (State := Control)) :=
    ComputableInPolyTime.finiteConfig_tapes.comp hcfg
  unfold replayStep
  refine ComputableInPolyTime.finite_cases (input := encIn) (output := encSt)
    (tagEncoding := encFinite (Option Control))
    (tag := fun p : Ty => p.1.2.1.tapes.state)
    (branch := fun stOpt (p : Ty) =>
      match stOpt with
      | none => p.1.2
      | some control =>
        match machine.tr control p.1.2.1.tapes.inputSymbol p.1.2.1.tapes.workTapeSymbols
            p.1.2.1.answerSymbols p.2.1 with
        | .step action symbol move => (p.1.2.1.step action symbol move, p.1.2.2)
        | .query () next =>
          let req := (p.1.2.1.channels ()).1
          match lookupFirst req p.1.2.2 with
          | some r => (p.1.2.1.receive () next r, p.1.2.2)
          | none =>
            let r :=
              if isValidApproxQuery req then
                let xq := unframe req
                let precDen := (dropFrame req).length
                let S := sampleCount p.1.1
                let cnt := ((p.2.2.drop (xq.length * S)).take S).count true
                encRat (sampleEstimate (V.witnessLength xq.length) precDen p.1.1 S cnt)
              else []
            (p.1.2.1.receive () next r, (req, r) :: p.1.2.2))
    (ComputableInPolyTime.finiteCfg_state.comp htapes) ?_
  intro stOpt
  cases stOpt with
  | none => exact hcfg.prod hmemo
  | some control =>
    refine ComputableInPolyTime.finite_cases (input := encIn) (output := encSt)
      (tagEncoding := encPair (encFinEnum (Option Bool))
        (encPair (encFinEnum (Fin k → Option Bool))
          (encPair (encFinite (Unit → Option Bool)) encBool)))
      (tag := fun p : Ty => (p.1.2.1.tapes.inputSymbol, p.1.2.1.tapes.workTapeSymbols,
        p.1.2.1.answerSymbols, p.2.1))
      (branch := fun syms (p : Ty) =>
        match machine.tr control syms.1 syms.2.1 syms.2.2.1 syms.2.2.2 with
        | .step action symbol move => (p.1.2.1.step action symbol move, p.1.2.2)
        | .query () next =>
          let req := (p.1.2.1.channels ()).1
          match lookupFirst req p.1.2.2 with
          | some r => (p.1.2.1.receive () next r, p.1.2.2)
          | none =>
            let r :=
              if isValidApproxQuery req then
                let xq := unframe req
                let precDen := (dropFrame req).length
                let S := sampleCount p.1.1
                let cnt := ((p.2.2.drop (xq.length * S)).take S).count true
                encRat (sampleEstimate (V.witnessLength xq.length) precDen p.1.1 S cnt)
              else []
            (p.1.2.1.receive () next r, (req, r) :: p.1.2.2))
      ((ComputableInPolyTime.finiteCfg_inputSymbol.comp htapes).prod
        ((ComputableInPolyTime.finiteCfg_workTapeSymbols.comp htapes).prod
          ((ComputableInPolyTime.finiteConfig_answerSymbols.comp hcfg).prod hcoin))) ?_
    rintro ⟨inSym, workSyms, ansSyms, coin⟩
    cases machine.tr control inSym workSyms ansSyms coin with
    | step action symbol move =>
      exact ((ComputableInPolyTime.finiteConfig_step action symbol move).comp hcfg).prod hmemo
    | query op next =>
      cases op
      have hreq : ComputableInPolyTime (fun p : Ty => (p.1.2.1.channels ()).1) encIn encBits := by
        have hch := (ComputableInPolyTime.pi_apply (encPair encBits (encBiTape encBool)) ()).comp
          (ComputableInPolyTime.finiteConfig_channels.comp hcfg)
        exact hch.fst'
      have hlu : ComputableInPolyTime (fun p : Ty => lookupFirst (p.1.2.1.channels ()).1 p.1.2.2)
          encIn (encOption encBits) :=
        computableInPolyTime_lookupFirst.comp (hreq.prod hmemo)
      have hfresh : ComputableInPolyTime
          (fun p : Ty =>
            let req := (p.1.2.1.channels ()).1
            if isValidApproxQuery req then
              let xq := unframe req
              let precDen := (dropFrame req).length
              let S := sampleCount p.1.1
              let cnt := ((p.2.2.drop (xq.length * S)).take S).count true
              encRat (sampleEstimate (V.witnessLength xq.length) precDen p.1.1 S cnt)
            else []) encIn encBits := by
        have hval : ComputableInPolyTime (fun p : Ty => isValidApproxQuery (p.1.2.1.channels ()).1)
            encIn encBool := computableInPolyTime_isValidApproxQuery.comp hreq
        have hxq : ComputableInPolyTime (fun p : Ty => unframe (p.1.2.1.channels ()).1)
            encIn encBits := ComputableInPolyTime.unframe.comp hreq
        have hm : ComputableInPolyTime (fun p : Ty => (unframe (p.1.2.1.channels ()).1).length)
            encIn encUnary := ComputableInPolyTime.length_bits.comp hxq
        have hprec : ComputableInPolyTime (fun p : Ty => (dropFrame (p.1.2.1.channels ()).1).length)
            encIn encUnary :=
          ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.dropFrame.comp hreq)
        have hS : ComputableInPolyTime (fun p : Ty => sampleCount p.1.1) encIn encUnary :=
          computableInPolyTime_sampleCount.comp hTarg
        have hcnt : ComputableInPolyTime (fun p : Ty =>
            ((p.2.2.drop ((unframe (p.1.2.1.channels ()).1).length * sampleCount p.1.1)).take
              (sampleCount p.1.1)).count true) encIn encUnary := by
          have hslice := ComputableInPolyTime.bitsTakeWithInput
            (ComputableInPolyTime.bitsDropWithInput houts
              (ComputableInPolyTime.unary_mul' hm hS)) hS
          exact ComputableInPolyTime.bitsCountWithInput hslice (ComputableInPolyTime.const true)
        have hargs : ComputableInPolyTime
            (fun p : Ty =>
              ((((V.witnessLength (unframe (p.1.2.1.channels ()).1).length,
                  (dropFrame (p.1.2.1.channels ()).1).length), p.1.1), sampleCount p.1.1),
                ((p.2.2.drop ((unframe (p.1.2.1.channels ()).1).length * sampleCount p.1.1)).take
                  (sampleCount p.1.1)).count true))
            encIn
            (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary) :=
          (((hW.comp hm).prod hprec).prod hTarg).prod hS |>.prod hcnt
        have hest : ComputableInPolyTime (fun p : Ty =>
            sampleEstimate (V.witnessLength (unframe (p.1.2.1.channels ()).1).length)
              (dropFrame (p.1.2.1.channels ()).1).length p.1.1 (sampleCount p.1.1)
              (((p.2.2.drop ((unframe (p.1.2.1.channels ()).1).length * sampleCount p.1.1)).take
                (sampleCount p.1.1)).count true)) encIn encRat := by
          simpa only [Function.comp_def] using computableInPolyTime_sampleEstimate.comp hargs
        exact ComputableInPolyTime.ite hval
          (ComputableInPolyTime.encoding_comp hest) (ComputableInPolyTime.const [])
      have hnone_br : ComputableInPolyTime
          (fun p : Ty =>
            let req := (p.1.2.1.channels ()).1
            let r :=
              if isValidApproxQuery req then
                let xq := unframe req
                let precDen := (dropFrame req).length
                let S := sampleCount p.1.1
                let cnt := ((p.2.2.drop (xq.length * S)).take S).count true
                encRat (sampleEstimate (V.witnessLength xq.length) precDen p.1.1 S cnt)
              else []
            (p.1.2.1.receive () next r, (req, r) :: p.1.2.2)) encIn encSt := by
        have hrec := ComputableInPolyTime.finiteConfig_receive hcfg hfresh () next
        have hmemo' := (ComputableInPolyTime.cons (encPair encBits encBits)).comp
          ((hreq.prod hfresh).prod hmemo)
        simpa only [Function.comp_def] using hrec.prod hmemo'
      have hsome_br : ComputableInPolyTime
          (fun q : Ty × List Bool => (q.1.1.2.1.receive () next q.2, q.1.1.2.2))
          (encPair encIn encBits) encSt := by
        have hrec := ComputableInPolyTime.finiteConfig_receive
          (hcfg.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) () next
        exact hrec.prod (hmemo.comp (ComputableInPolyTime.fst _ _))
      have heq : (fun p : (ℕ × (FiniteConfig k Bool Control Unit × List (List Bool × List Bool))) ×
          (Bool × List Bool) =>
          match lookupFirst (p.1.2.1.channels ()).1 p.1.2.2 with
          | some r => (p.1.2.1.receive () next r, p.1.2.2)
          | none =>
            let req := (p.1.2.1.channels ()).1
            let r :=
              if isValidApproxQuery req then
                let xq := unframe req
                let precDen := (dropFrame req).length
                let S := sampleCount p.1.1
                let cnt := ((p.2.2.drop (xq.length * S)).take S).count true
                encRat (sampleEstimate (V.witnessLength xq.length) precDen p.1.1 S cnt)
              else []
            (p.1.2.1.receive () next r, (req, r) :: p.1.2.2)) =
          fun p => (lookupFirst (p.1.2.1.channels ()).1 p.1.2.2).elim
            (let req := (p.1.2.1.channels ()).1
             let r :=
               if isValidApproxQuery req then
                 let xq := unframe req
                 let precDen := (dropFrame req).length
                 let S := sampleCount p.1.1
                 let cnt := ((p.2.2.drop (xq.length * S)).take S).count true
                 encRat (sampleEstimate (V.witnessLength xq.length) precDen p.1.1 S cnt)
               else []
             (p.1.2.1.receive () next r, (req, r) :: p.1.2.2))
            (fun r => (p.1.2.1.receive () next r, p.1.2.2)) := by
        funext p; cases lookupFirst (p.1.2.1.channels ()).1 p.1.2.2 <;> rfl
      rw [heq]
      exact ComputableInPolyTime.optionElimWithInput hlu hnone_br hsome_br

private theorem lookupFirst_mem {req r : List Bool} {memo : List (List Bool × List Bool)}
    (h : lookupFirst req memo = some r) : (req, r) ∈ memo := by
  rw [lookupFirst_eq_lookup] at h
  induction memo with
  | nil => simp [List.lookup] at h
  | cons kv rest ih =>
    simp only [List.lookup] at h
    cases hbeq : (req == kv.1) with
    | true =>
      rw [hbeq] at h
      have h1 : req = kv.1 := beq_iff_eq.mp hbeq
      have h2 : kv.2 = r := Option.some.inj h
      exact List.mem_cons.mpr (Or.inl (Prod.ext h1 h2.symm))
    | false =>
      rw [hbeq] at h
      exact List.mem_cons.mpr (Or.inr (ih h))

private def replayHistoryStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ)
    (p : (ℕ × ℕ) × List Bool)
    (st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool))
    (u : ℕ) : FiniteConfig k Bool Control Unit × List (List Bool × List Bool) :=
  let T := cM * (p.1.1 + 1) ^ dM
  replayStep machine V T st (extractStepBits p.1.1 ((T + 1) * sampleCount T) p.2 u)

private def replayAnsBound (cM dM Cw dw n : ℕ) : ℕ :=
  let T := cM * (n + 1) ^ dM
  2 * (Cw * (T + 1) ^ dw) + 3 * T + 16

private def replayInv {k : ℕ} {Control : Type} (cM dM Cw dw : ℕ)
    (p : (ℕ × ℕ) × List Bool) (consumed : List ℕ)
    (st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)) : Prop :=
  FiniteConfig.SpaceBound p.1.1 consumed.length (replayAnsBound cM dM Cw dw p.1.1) st.1 ∧
  st.2.length ≤ consumed.length ∧
  ∀ kv ∈ st.2, kv.1.length ≤ cM * (p.1.1 + 1) ^ dM ∧
    kv.2.length ≤ replayAnsBound cM dM Cw dw p.1.1

private theorem computableInPolyTime_replayHistoryStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ) :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × (FiniteConfig k Bool Control Unit ×
          List (List Bool × List Bool))) × ℕ =>
        replayHistoryStep machine V cM dM q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
          (encList (encPair encBits encBits)))) encUnary)
      (encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
        (encList (encPair encBits encBits))) := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  let encSt := encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
    (encList (encPair encBits encBits))
  let encQ := encPair (encPair encIn encSt) encUnary
  let QTy := (((ℕ × ℕ) × List Bool) × (FiniteConfig k Bool Control Unit ×
    List (List Bool × List Bool))) × ℕ
  let Tfn : ℕ → ℕ := fun n => cM * (n + 1) ^ dM
  have hTfn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => Tfn p.1.1) encIn encUnary := by
    dsimp only [Tfn]; fun_prop
  have hB : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (Tfn p.1.1 + 1) * sampleCount (Tfn p.1.1))
      encIn encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hTfn (ComputableInPolyTime.const 1))
      (computableInPolyTime_sampleCount.comp hTfn)
  have hq_in : ComputableInPolyTime (fun q : QTy => q.1.1) encQ encIn :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hq_st : ComputableInPolyTime (fun q : QTy => q.1.2) encQ encSt :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq_u : ComputableInPolyTime (fun q : QTy => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hq_n : ComputableInPolyTime (fun q : QTy => q.1.1.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hq_in)
  have hq_bits : ComputableInPolyTime (fun q : QTy => q.1.1.2) encQ encBits :=
    (ComputableInPolyTime.snd _ _).comp hq_in
  have hq_B : ComputableInPolyTime
      (fun q : QTy => (Tfn q.1.1.1.1 + 1) * sampleCount (Tfn q.1.1.1.1)) encQ encUnary :=
    hB.comp hq_in
  have hbase : ComputableInPolyTime
      (fun q : QTy => q.1.1.1.1 + q.2 * (1 + (Tfn q.1.1.1.1 + 1) * sampleCount (Tfn q.1.1.1.1)))
      encQ encUnary :=
    ComputableInPolyTime.unary_add' hq_n
      (ComputableInPolyTime.unary_mul' hq_u
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hq_B))
  have hcoin : ComputableInPolyTime
      (fun q : QTy => q.1.1.2.getD
        (q.1.1.1.1 + q.2 * (1 + (Tfn q.1.1.1.1 + 1) * sampleCount (Tfn q.1.1.1.1))) false)
      encQ encBool :=
    ComputableInPolyTime.bitsGetDWithInput hq_bits hbase false
  have houts : ComputableInPolyTime
      (fun q : QTy => (q.1.1.2.drop
        (q.1.1.1.1 + q.2 * (1 + (Tfn q.1.1.1.1 + 1) * sampleCount (Tfn q.1.1.1.1)) + 1)).take
          ((Tfn q.1.1.1.1 + 1) * sampleCount (Tfn q.1.1.1.1))) encQ encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hq_bits
        (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 1))) hq_B
  have harg : ComputableInPolyTime
      (fun q : QTy => ((Tfn q.1.1.1.1, q.1.2),
        extractStepBits q.1.1.1.1 ((Tfn q.1.1.1.1 + 1) * sampleCount (Tfn q.1.1.1.1))
          q.1.1.2 q.2))
      encQ (encPair (encPair encUnary encSt) (encPair encBool encBits)) :=
    ((hTfn.comp hq_in).prod hq_st).prod (hcoin.prod houts)
  have hcomp := (computableInPolyTime_replayStep machine V).comp harg
  simpa only [Function.comp_def, replayHistoryStep, Tfn] using hcomp

private theorem replayHistoryStep_preserves_inv {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily)
    (cM dM Cw dw : ℕ) (hW_le : ∀ m, V.witnessLength m ≤ Cw * (m + 1) ^ dw)
    (p : (ℕ × ℕ) × List Bool) (consumed : List ℕ)
    (st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool)) (u : ℕ)
    (hpref : consumed ++ [u] <+: List.range (min p.1.2 (cM * (p.1.1 + 1) ^ dM)))
    (hinv : replayInv cM dM Cw dw p consumed st) :
    replayInv cM dM Cw dw p (consumed ++ [u]) (replayHistoryStep machine V cM dM p st u) := by
  rcases st with ⟨cfg, memo⟩
  obtain ⟨hsb, hmlen, hkv⟩ := hinv
  dsimp only at hsb hmlen hkv
  unfold replayInv replayHistoryStep replayStep
  dsimp only
  set T := cM * (p.1.1 + 1) ^ dM
  set ansBound := replayAnsBound cM dM Cw dw p.1.1
  have hlen_le : consumed.length < T := by
    have h1 := hpref.length_le
    simp only [List.length_append, List.length_singleton, List.length_range] at h1
    omega
  cases hs : cfg.tapes.state with
  | none =>
    dsimp only
    refine ⟨hsb.mono le_rfl (by simp) le_rfl, by simp; omega, hkv⟩
  | some control =>
    dsimp only
    cases htr : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols (extractStepBits p.1.1 ((T + 1) * sampleCount T) p.2 u).1 with
    | step action symbol move =>
      dsimp only
      refine ⟨by simpa [List.length_append] using hsb.step action symbol move,
        by simp; omega, hkv⟩
    | query op next =>
      cases op
      dsimp only
      set req := (cfg.channels ()).1
      have hreq_le : req.length ≤ T := (hsb.query ()).trans (by omega)
      cases hlu : lookupFirst req memo with
      | some r =>
        dsimp only
        have hmem : (req, r) ∈ memo := lookupFirst_mem hlu
        refine ⟨by simpa [List.length_append] using
          hsb.receive () next r (hkv (req, r) hmem).2, by simp; omega, hkv⟩
      | none =>
        dsimp only
        have hr_le : (if isValidApproxQuery req then
            let xq := unframe req
            let precDen := (dropFrame req).length
            let S := sampleCount T
            let cnt := (((extractStepBits p.1.1 ((T + 1) * S) p.2 u).2.drop
              (xq.length * S)).take S).count true
            encRat (sampleEstimate (V.witnessLength xq.length) precDen T S cnt)
          else []).length ≤ ansBound := by
          split_ifs with hv
          · set S := sampleCount T
            have hSpos : 0 < S := sampleCount_pos T
            have hcnt_le : (((extractStepBits p.1.1 ((T + 1) * S) p.2 u).2.drop
                ((unframe req).length * S)).take S).count true ≤ S :=
              (List.count_le_length).trans (List.length_take_le S _)
            have h1 := length_sampleEstimate_reply_le (V.witnessLength (unframe req).length)
              (dropFrame req).length T S _ hcnt_le hSpos
            obtain ⟨⟨xq, precDen⟩, hqeq⟩ := (isValidApproxQuery_iff req).mp hv
            have huf := unframe_dropFrame_of_encApproxQuery (xq, precDen)
            rw [← hqeq] at hreq_le
            have hxq_le : (unframe req).length ≤ T := by
              rw [← hqeq, huf.1]
              dsimp only
              have : xq.length ≤ (encApproxQuery (xq, precDen)).length := by
                rw [length_encApproxQuery]; omega
              omega
            have hprec_le : (dropFrame req).length ≤ T := by
              rw [← hqeq, huf.2]
              dsimp only
              have : precDen ≤ (encApproxQuery (xq, precDen)).length := by
                rw [length_encApproxQuery]; omega
              omega
            have hwm : V.witnessLength (unframe req).length ≤ Cw * (T + 1) ^ dw :=
              (hW_le _).trans (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) dw))
            dsimp only [ansBound, replayAnsBound, T] at h1 hwm ⊢; omega
          · simp
        refine ⟨by simpa [List.length_append] using hsb.receive () next _ hr_le,
          by simp; omega, ?_⟩
        intro kv hkvm
        rcases List.mem_cons.mp hkvm with rfl | hkvm
        · exact ⟨hreq_le, hr_le⟩
        · exact hkv kv hkvm

private theorem replayInv_size_le {k : ℕ} {Control : Type} [Finite Control]
    (cM dM Cw dw cCfg : ℕ)
    (hcCfg : ∀ n t a (cfg : FiniteConfig k Bool Control Unit),
      FiniteConfig.SpaceBound n t a cfg →
      (encFiniteConfig cfg).length ≤ cCfg * (n + t + a + 1))
    (p : (ℕ × ℕ) × List Bool) (consumed : List ℕ)
    (st : FiniteConfig k Bool Control Unit × List (List Bool × List Bool))
    (hpref : consumed <+: List.range (min p.1.2 (cM * (p.1.1 + 1) ^ dM)))
    (hinv : replayInv cM dM Cw dw p consumed st) :
    (encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
      (encList (encPair encBits encBits)) st).length ≤
      (2 * cCfg) * (p.1.1 + cM * (p.1.1 + 1) ^ dM + replayAnsBound cM dM Cw dw p.1.1 + 1) +
        (cM * (p.1.1 + 1) ^ dM * (2 * (2 * (cM * (p.1.1 + 1) ^ dM) +
          replayAnsBound cM dM Cw dw p.1.1 + 1) + 1) + 4) := by
  obtain ⟨hsb, hmlen, hkv⟩ := hinv
  set T := cM * (p.1.1 + 1) ^ dM
  set A := replayAnsBound cM dM Cw dw p.1.1
  have hclen : consumed.length ≤ T := by
    have := hpref.length_le; simp only [List.length_range] at this; omega
  have hcfg_le : (encFiniteConfig st.1).length ≤ cCfg * (p.1.1 + T + A + 1) :=
    hcCfg p.1.1 T A st.1 (hsb.mono le_rfl hclen le_rfl)
  have hmemo_le : (encList (encPair encBits encBits) st.2).length ≤
      T * (2 * (2 * T + A + 1) + 1) := by
    have h1 := length_encList_le (encPair encBits encBits) st.2
      (b := 2 * T + A + 1) (fun kv hkvm => by
        simp only [length_encPair, encBits_apply]
        have := hkv kv hkvm; dsimp only [T, A] at this ⊢; omega)
    exact h1.trans (Nat.mul_le_mul_right _ (hmlen.trans hclen))
  simp only [length_encPair]
  have h2cfg : 2 * (encFiniteConfig st.1).length ≤ (2 * cCfg) * (p.1.1 + T + A + 1) := by
    calc 2 * (encFiniteConfig st.1).length
        ≤ 2 * (cCfg * (p.1.1 + T + A + 1)) := Nat.mul_le_mul_left 2 hcfg_le
      _ = (2 * cCfg) * (p.1.1 + T + A + 1) := (Nat.mul_assoc _ _ _).symm
  omega

private theorem computableInPolyTime_replaySteps (cM dM : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => min p.1.2 (cM * (p.1.1 + 1) ^ dM))
      (encPair (encPair encUnary encUnary) encBits) encUnary := by
  fun_prop

private def replayInit {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (p : (ℕ × ℕ) × List Bool) :
    FiniteConfig k Bool Control Unit × List (List Bool × List Bool) :=
  (FiniteConfig.init machine.initial (p.2.take p.1.1), [])

private theorem computableInPolyTime_replayInit {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    ComputableInPolyTime (replayInit machine)
      (encPair (encPair encUnary encUnary) encBits)
      (encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
        (encList (encPair encBits encBits))) := by
  have htake := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits)
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits))
  exact (ComputableInPolyTime.finiteConfig_init htake machine.initial).prod
    (ComputableInPolyTime.const [])

private theorem replayInit_inv {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (cM dM Cw dw : ℕ)
    (p : (ℕ × ℕ) × List Bool) :
    replayInv cM dM Cw dw p [] (replayInit machine p) := by
  refine ⟨(FiniteConfig.spaceBound_init machine.initial (p.2.take p.1.1)
      (replayAnsBound cM dM Cw dw p.1.1)).mono (List.length_take_le _ _) le_rfl le_rfl,
    le_rfl, fun _ h => by simp [replayInit] at h⟩

private theorem computableInPolyTime_replayHistory {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        replayHistory machine V p.1.1 (cM * (p.1.1 + 1) ^ dM)
          (min p.1.2 (cM * (p.1.1 + 1) ^ dM)) p.2)
      (encPair (encPair encUnary encUnary) encBits)
      (encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
        (encList (encPair encBits encBits))) := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  let encSt := encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
    (encList (encPair encBits encBits))
  obtain ⟨Cw, dw, hCw⟩ := V.computableInPolyTime_witnessLength.polyBounded_length.exists_le
  have hW_le : ∀ m, V.witnessLength m ≤ Cw * (m + 1) ^ dw := fun m => by
    have := hCw m; simpa [encUnary_apply] using this
  obtain ⟨cCfg, hcCfg⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => List.range (min p.1.2 (cM * (p.1.1 + 1) ^ dM)))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_replaySteps cM dM)
  have hinit := computableInPolyTime_replayInit machine
  have hstep := computableInPolyTime_replayHistoryStep machine V cM dM
  have hn : PolyBounded (fun p : (ℕ × ℕ) × List Bool => (encIn p).length) (fun p => p.1.1) :=
    PolyBounded.self.mono fun p => by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hTpb : PolyBounded (fun p : (ℕ × ℕ) × List Bool => (encIn p).length)
      (fun p => cM * (p.1.1 + 1) ^ dM) :=
    (PolyBounded.const cM).mul ((hn.add (PolyBounded.const 1)).pow dM)
  have hanspb : PolyBounded (fun p : (ℕ × ℕ) × List Bool => (encIn p).length)
      (fun p => replayAnsBound cM dM Cw dw p.1.1) :=
    (((PolyBounded.const 2).mul
        ((PolyBounded.const Cw).mul ((hTpb.add (PolyBounded.const 1)).pow dw))).add
      ((PolyBounded.const 3).mul hTpb)).add (PolyBounded.const 16)
  have hpoly_size : PolyBounded (fun p : (ℕ × ℕ) × List Bool => (encIn p).length)
      (fun p => (2 * cCfg) * (p.1.1 + cM * (p.1.1 + 1) ^ dM +
          replayAnsBound cM dM Cw dw p.1.1 + 1) +
        (cM * (p.1.1 + 1) ^ dM * (2 * (2 * (cM * (p.1.1 + 1) ^ dM) +
          replayAnsBound cM dM Cw dw p.1.1 + 1) + 1) + 4)) :=
    ((PolyBounded.const (2 * cCfg)).mul
        (((hn.add hTpb).add hanspb).add (PolyBounded.const 1))).add
      ((hTpb.mul (((PolyBounded.const 2).mul
          ((((PolyBounded.const 2).mul hTpb).add hanspb).add (PolyBounded.const 1))).add
        (PolyBounded.const 1))).add (PolyBounded.const 4))
  have hid : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p) encIn encIn :=
    ComputableInPolyTime.id'
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        (List.range (min p.1.2 (cM * (p.1.1 + 1) ^ dM))).foldl
          (replayHistoryStep machine V cM dM p) (replayInit machine p))
      encIn encSt :=
    (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encP := encIn) (encA := encUnary)
      (encL := encList encUnary) (encB := encSt) (par := fun p => p)
      (list := fun p => List.range (min p.1.2 (cM * (p.1.1 + 1) ^ dM)))
      (init := replayInit machine)
      (step := replayHistoryStep machine V cM dM)
      hid hlist hinit hstep (replayInv cM dM Cw dw)
      (replayInit_inv machine cM dM Cw dw)
      (fun p consumed st u hpref hinv =>
        replayHistoryStep_preserves_inv machine V cM dM Cw dw hW_le p consumed st u hpref hinv)
      hpoly_size
      (fun p consumed st hpref hinv =>
        replayInv_size_le cM dM Cw dw cCfg hcCfg p consumed st hpref hinv)).1
  have heq : (fun p : (ℕ × ℕ) × List Bool =>
      replayHistory machine V p.1.1 (cM * (p.1.1 + 1) ^ dM)
        (min p.1.2 (cM * (p.1.1 + 1) ^ dM)) p.2) =
      (fun p : (ℕ × ℕ) × List Bool =>
        (List.range (min p.1.2 (cM * (p.1.1 + 1) ^ dM))).foldl
          (replayHistoryStep machine V cM dM p) (replayInit machine p)) := by
    funext p; rfl
  rw [heq]
  exact hfold

theorem computableInPolyTime_prepXBufFn {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ) :
    ComputableInPolyTime (prepXBufFn machine V cM dM)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  let encIn := encPair (encPair encUnary encUnary) encBits
  let encSt := encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
    (encList (encPair encBits encBits))
  have hrep := computableInPolyTime_replayHistory machine V cM dM
  have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => cM * (p.1.1 + 1) ^ dM)
      encIn encUnary := by fun_prop
  have hcoin : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        p.2.getD (p.1.1 + min p.1.2 (cM * (p.1.1 + 1) ^ dM) *
          (1 + (cM * (p.1.1 + 1) ^ dM + 1) * sampleCount (cM * (p.1.1 + 1) ^ dM))) false)
      encIn encBool := by
    have hidx : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List Bool =>
          p.1.1 + min p.1.2 (cM * (p.1.1 + 1) ^ dM) *
            (1 + (cM * (p.1.1 + 1) ^ dM + 1) * sampleCount (cM * (p.1.1 + 1) ^ dM)))
        encIn encUnary := by
      have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => cM * (p.1.1 + 1) ^ dM)
          encIn encUnary := by fun_prop
      have hsc := computableInPolyTime_sampleCount.comp hT
      fun_prop
    exact ComputableInPolyTime.bitsGetDWithInput (by fun_prop) hidx false
  have hpost : ComputableInPolyTime
      (fun q : (FiniteConfig k Bool Control Unit × List (List Bool × List Bool)) × Bool =>
        match q.1.1.tapes.state with
        | none => ([] : List Bool)
        | some control =>
          match machine.tr control q.1.1.tapes.inputSymbol q.1.1.tapes.workTapeSymbols
              q.1.1.answerSymbols q.2 with
          | .step _ _ _ => []
          | .query () _ =>
            let req := (q.1.1.channels ()).1
            match lookupFirst req q.1.2 with
            | some _ => []
            | none => if isValidApproxQuery req then unframe req else [])
      (encPair encSt encBool) encBits := by
    let QTy := (FiniteConfig k Bool Control Unit × List (List Bool × List Bool)) × Bool
    have hq_cfg : ComputableInPolyTime (fun q : QTy => q.1.1) (encPair encSt encBool)
        (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hq_memo : ComputableInPolyTime (fun q : QTy => q.1.2) (encPair encSt encBool)
        (encList (encPair encBits encBits)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hq_coin : ComputableInPolyTime (fun q : QTy => q.2) (encPair encSt encBool) encBool :=
      ComputableInPolyTime.snd _ _
    have hq_tapes : ComputableInPolyTime (fun q : QTy => q.1.1.tapes) (encPair encSt encBool)
        (encFiniteCfg (k := k) (State := Control)) :=
      ComputableInPolyTime.finiteConfig_tapes.comp hq_cfg
    refine ComputableInPolyTime.finite_cases (input := encPair encSt encBool) (output := encBits)
      (tagEncoding := encFinite (Option Control))
      (tag := fun q : QTy => q.1.1.tapes.state)
      (branch := fun stOpt (q : QTy) =>
        match stOpt with
        | none => []
        | some control =>
          match machine.tr control q.1.1.tapes.inputSymbol q.1.1.tapes.workTapeSymbols
              q.1.1.answerSymbols q.2 with
          | .step _ _ _ => []
          | .query () _ =>
            let req := (q.1.1.channels ()).1
            match lookupFirst req q.1.2 with
            | some _ => []
            | none => if isValidApproxQuery req then unframe req else [])
      (ComputableInPolyTime.finiteCfg_state.comp hq_tapes) ?_
    intro stOpt
    cases stOpt with
    | none => exact ComputableInPolyTime.const []
    | some control =>
      refine ComputableInPolyTime.finite_cases (input := encPair encSt encBool) (output := encBits)
        (tagEncoding := encPair (encFinEnum (Option Bool))
          (encPair (encFinEnum (Fin k → Option Bool))
            (encPair (encFinite (Unit → Option Bool)) encBool)))
        (tag := fun q : QTy => (q.1.1.tapes.inputSymbol, q.1.1.tapes.workTapeSymbols,
          q.1.1.answerSymbols, q.2))
        (branch := fun syms (q : QTy) =>
          match machine.tr control syms.1 syms.2.1 syms.2.2.1 syms.2.2.2 with
          | .step _ _ _ => []
          | .query () _ =>
            let req := (q.1.1.channels ()).1
            match lookupFirst req q.1.2 with
            | some _ => []
            | none => if isValidApproxQuery req then unframe req else [])
        ((ComputableInPolyTime.finiteCfg_inputSymbol.comp hq_tapes).prod
          ((ComputableInPolyTime.finiteCfg_workTapeSymbols.comp hq_tapes).prod
            ((ComputableInPolyTime.finiteConfig_answerSymbols.comp hq_cfg).prod hq_coin))) ?_
      rintro ⟨inSym, workSyms, ansSyms, coin⟩
      cases machine.tr control inSym workSyms ansSyms coin with
      | step _ _ _ => exact ComputableInPolyTime.const []
      | query op _ =>
        cases op
        have hreq : ComputableInPolyTime (fun q : QTy => (q.1.1.channels ()).1)
            (encPair encSt encBool) encBits := by
          have hch := (ComputableInPolyTime.pi_apply (encPair encBits (encBiTape encBool)) ()).comp
            (ComputableInPolyTime.finiteConfig_channels.comp hq_cfg)
          exact hch.fst'
        have hlu : ComputableInPolyTime (fun q : QTy => lookupFirst (q.1.1.channels ()).1 q.1.2)
            (encPair encSt encBool) (encOption encBits) :=
          computableInPolyTime_lookupFirst.comp (hreq.prod hq_memo)
        have hval := computableInPolyTime_isValidApproxQuery.comp hreq
        have huf := ComputableInPolyTime.unframe.comp hreq
        have hnone := ComputableInPolyTime.ite hval huf (ComputableInPolyTime.const [])
        have heq : (fun q : (FiniteConfig k Bool Control Unit ×
            List (List Bool × List Bool)) × Bool =>
            match lookupFirst (q.1.1.channels ()).1 q.1.2 with
            | some _ => []
            | none => if isValidApproxQuery (q.1.1.channels ()).1 then
                unframe (q.1.1.channels ()).1 else []) =
            fun q => (lookupFirst (q.1.1.channels ()).1 q.1.2).elim
              (if isValidApproxQuery (q.1.1.channels ()).1 then
                unframe (q.1.1.channels ()).1 else []) (fun _ => []) := by
          funext q; cases lookupFirst (q.1.1.channels ()).1 q.1.2 <;> rfl
        rw [heq]
        exact ComputableInPolyTime.optionElimWithInput hlu hnone (ComputableInPolyTime.const [])
  exact hpost.comp (hrep.prod hcoin)

theorem computableInPolyTime_outAcceptFn {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (V : UniformVerifierFamily) (cM dM : ℕ) :
    ComputableInPolyTime (outAcceptFn machine V cM dM)
      (encPair encUnary encBits) encBits := by
  have hrep : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        replayHistory machine V p.1 (cM * (p.1 + 1) ^ dM) (cM * (p.1 + 1) ^ dM) p.2)
      (encPair encUnary encBits)
      (encPair encFiniteConfig (encList (encPair encBits encBits))) := by
    have h := (computableInPolyTime_replayHistory machine V cM dM).comp
      (((ComputableInPolyTime.fst encUnary encBits).prod
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × List Bool => cM * (p.1 + 1) ^ dM)
          (encPair encUnary encBits) encUnary)).prod (ComputableInPolyTime.snd encUnary encBits))
    simpa only [Function.comp_def, min_self] using h
  have hout : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (replayHistory machine V p.1 (cM * (p.1 + 1) ^ dM) (cM * (p.1 +
          1) ^ dM) p.2).1.tapes.output)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.finiteCfg_output.comp
      (ComputableInPolyTime.finiteConfig_tapes.comp hrep.fst')
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        decide ((replayHistory machine V p.1 (cM * (p.1 + 1) ^ dM)
          (cM * (p.1 + 1) ^ dM) p.2).1.tapes.output = encBool true))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.decide_eq' hout (ComputableInPolyTime.const (encBool true))
  unfold outAcceptFn
  exact ComputableInPolyTime.encoding_comp hdec

end ReplayPolyTime

end Papers.arxiv_2411_02602
