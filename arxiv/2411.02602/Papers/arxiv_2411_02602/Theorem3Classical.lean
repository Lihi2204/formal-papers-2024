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
public import Papers.arxiv_2411_02602.SpectralAndGap
public import Papers.arxiv_2411_02602.THSPathSum
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Probabilistic.Sampling

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.BitString
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Classical Additive-Error Approximations to `#BQP`

This module completes the formalization of Theorem 3 of Rhodes, Slezak, Chowdhury, and Subaşı
(`arXiv:2411.02602`, Section 3, `main.tex:217-223`, `353-393`), building on the exact path-sum
expansion in `THSPathSum`:

1. **`#P` and `GapP` membership** (`thsPosPathCount_mem_SharpP`, `thsNegPathCount_mem_SharpP`,
   `thsPathTraceGap_mem_GapP`): the positive and negative path counts `g(x), f(x)` belong to
   `SharpP encBits`, and their difference `r(x) = g(x) - f(x)` belongs to `GapP encBits`.
2. **Strict PPT classical additive-error estimator** (`classicalTHSEstimator`,
   `isPPTOn_classicalTHSEstimator`, `theorem3_classical_trace_approx`,
   `theorem3_classical_additive_approx`): sampling `M = 4 (precDen + 1)²` independent uniform
   `N*`-bit paths in strict PPT estimates `Re(Tr[𝒱_x])` within `ε · 2^{N* - h_r}` with probability
   at least `3 / 4`, giving both the unconditional interval bound of `main.tex:382-390` and a
   genuine Definition-5 additive-error approximation at
   `u(|x|) = 2^{2 t_r (w_r + a_tot) - (a_tot + 1) - h_r}` in the regime where the bias terms
   `(1 - c) 2^{w_r}` and `s 2^{w_r}` are at most `(ε / 2) u(|x|)`.
3. **Compiling counterexamples for `## Formalization Notes`**:
   * `theorem3_depth_counterexample`: `H^{⊗ 2}` has depth `1 < h = 2` (gate count vs. depth).
   * `theorem3_line392_counterexample`: `T = 1, h = 1, w = 1, a = 0` gives `w - N* + h = 1 > 0`.
   * `theorem3_zero_witness_ancilla_counterexample`: `w = 0, a = 0` gives `2^{N* - h} ≤ 1 / 2`.

## Main definitions

* `Papers.arxiv_2411_02602.thsSampleCount`
* `Papers.arxiv_2411_02602.classicalTHSEstimatorEval`
* `Papers.arxiv_2411_02602.classicalTHSEstimator`

## Main results

* `Papers.arxiv_2411_02602.thsPosPathCount_mem_SharpP`
* `Papers.arxiv_2411_02602.thsNegPathCount_mem_SharpP`
* `Papers.arxiv_2411_02602.thsPathTraceGap_mem_GapP`
* `Papers.arxiv_2411_02602.isPPTOn_classicalTHSEstimator`
* `Papers.arxiv_2411_02602.theorem3_classical_trace_approx`
* `Papers.arxiv_2411_02602.theorem3_classical_additive_approx`
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Part 1: Polynomial-time computability and `#P` / `GapP` membership -/

section ClassicalPolyTime

theorem computableInPolyTime_mulPhaseCode {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => mulPhaseCode (a x) (b x)) enc encUnary := by
  simp_rw [mulPhaseCode_eq]
  have hcond : ComputableInPolyTime (fun x => decide (a x = 0 ∨ b x = 0)) enc encBool := by
    have h1 := ComputableInPolyTime.unary_beq ha (ComputableInPolyTime.const 0)
    have h2 := ComputableInPolyTime.unary_beq hb (ComputableInPolyTime.const 0)
    have hor : ComputableInPolyTime (fun x => (a x == 0) || (b x == 0)) enc encBool :=
      (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 || p.2)).comp (h1.prod h2)
    refine hor.of_enc_eq fun x => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  simpa only [decide_eq_true_eq] using
    ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0) (by fun_prop)

theorem computableInPolyTime_conjPhaseCode {γ : Type} {enc : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => conjPhaseCode (a x)) enc encUnary := by
  simp_rw [conjPhaseCode_eq]
  have hcond := ComputableInPolyTime.unary_beq ha (ComputableInPolyTime.const 0)
  simpa only [beq_iff_eq] using
    ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0) (by fun_prop)

theorem computableInPolyTime_qEntryCode {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → PhaseGateCode} {u v : γ → List Bool}
    (hg : ComputableInPolyTime g enc encPhaseGateCode)
    (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => qEntryCode (g x) (u x) (v x)) enc encUnary := by
  have hg1 : ComputableInPolyTime (fun x => (g x).1) enc encBool :=
    (ComputableInPolyTime.fst encBool encGateCode).comp hg
  have hgc : ComputableInPolyTime (fun x => (g x).2) enc encGateCode :=
    (ComputableInPolyTime.snd encBool encGateCode).comp hg
  have hg21 : ComputableInPolyTime (fun x => (g x).2.1) enc encBool :=
    (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hgc
  have hgt : ComputableInPolyTime (fun x => (g x).2.2.1) enc encUnary :=
    ((ComputableInPolyTime.fst encUnary (encList encUnary)).comp
      (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary)))).comp hgc
  have hgcs : ComputableInPolyTime (fun x => (g x).2.2.2) enc (encList encUnary) :=
    ((ComputableInPolyTime.snd encUnary (encList encUnary)).comp
      (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary)))).comp hgc
  have hequv : ComputableInPolyTime (fun x => decide (u x = v x)) enc encBool := by
    have h := ComputableInPolyTime.beq hu hv
    convert h using 1
    funext x
    exact Bool.eq_iff_iff.mpr (by simp)
  have hvt : ComputableInPolyTime (fun x => (v x).getD (g x).2.2.1 false) enc encBool :=
    ComputableInPolyTime.bitsGetDWithInput hv hgt false
  have hut : ComputableInPolyTime (fun x => (u x).getD (g x).2.2.1 false) enc encBool :=
    ComputableInPolyTime.bitsGetDWithInput hu hgt false
  have hphase_inv : ComputableInPolyTime
      (fun x => if decide (u x = v x) then
        (if (v x).getD (g x).2.2.1 false then 4 else 1) else 0)
      enc encUnary :=
    ComputableInPolyTime.ite hequv
      (ComputableInPolyTime.ite hvt (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  have hphase_fwd : ComputableInPolyTime
      (fun x => if decide (u x = v x) then
        (if (v x).getD (g x).2.2.1 false then 2 else 1) else 0)
      enc encUnary :=
    ComputableInPolyTime.ite hequv
      (ComputableInPolyTime.ite hvt (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  have hbranch_p := ComputableInPolyTime.ite hg21 hphase_inv hphase_fwd
  -- Hadamard branch
  let EHad := encPair (encPair encBits (encPair encBits encUnary)) encUnary
  have hhad_test : ComputableInPolyTime
      (fun p : (List Bool × List Bool × ℕ) × ℕ =>
        decide (p.2 = p.1.2.2) || decide (p.1.1.getD p.2 false = p.1.2.1.getD p.2 false))
      EHad encBool := by
    have hp11 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ) × ℕ => p.1.1)
        EHad encBits :=
      (ComputableInPolyTime.fst encBits (encPair encBits encUnary)).comp
        (ComputableInPolyTime.fst _ _)
    have hp121 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ) × ℕ => p.1.2.1)
        EHad encBits :=
      (ComputableInPolyTime.fst encBits encUnary).comp
        ((ComputableInPolyTime.snd encBits (encPair encBits encUnary)).comp
          (ComputableInPolyTime.fst _ _))
    have hp122 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ) × ℕ => p.1.2.2)
        EHad encUnary :=
      (ComputableInPolyTime.snd encBits encUnary).comp
        ((ComputableInPolyTime.snd encBits (encPair encBits encUnary)).comp
          (ComputableInPolyTime.fst _ _))
    have hp2 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ) × ℕ => p.2)
        EHad encUnary :=
      ComputableInPolyTime.snd _ _
    have h1 := ComputableInPolyTime.unary_beq hp2 hp122
    have h2 := ComputableInPolyTime.bitsGetDWithInput hp11 hp2 false
    have h3 := ComputableInPolyTime.bitsGetDWithInput hp121 hp2 false
    have h23 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ) × ℕ =>
        decide (p.1.1.getD p.2 false = p.1.2.1.getD p.2 false)) EHad encBool := by
      have hb : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ) × ℕ =>
          !(xor (p.1.1.getD p.2 false) (p.1.2.1.getD p.2 false))) EHad encBool := by fun_prop
      convert hb using 1
      funext p; cases p.1.1.getD p.2 false <;> cases p.1.2.1.getD p.2 false <;> rfl
    fun_prop
  have hhad_all : ComputableInPolyTime
      (fun x => (List.range (u x).length).all fun j =>
        decide (j = (g x).2.2.1) || decide ((u x).getD j false = (v x).getD j false))
      enc encBool :=
    ComputableInPolyTime.allWith hhad_test (hu.prod (hv.prod hgt))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_bits.comp hu))
  have hhad_branch : ComputableInPolyTime
      (fun x =>
        if (List.range (u x).length).all fun j =>
            decide (j = (g x).2.2.1) || decide ((u x).getD j false = (v x).getD j false) then
          if (u x).getD (g x).2.2.1 false && (v x).getD (g x).2.2.1 false then 3 else 1
        else 0) enc encUnary :=
    ComputableInPolyTime.ite hhad_all
      (ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  -- Classical gate branch
  have hctrl : ComputableInPolyTime (fun x => (g x).2.2.2.all fun c => (v x).getD c false)
      enc encBool :=
    ComputableInPolyTime.allWith
      (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary) false)
      hv hgcs
  let ECl := encPair (encPair encBits (encPair encBits (encPair encUnary encBool))) encUnary
  have hcl_test : ComputableInPolyTime
      (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ =>
        decide (p.1.1.getD p.2 false =
          if p.2 = p.1.2.2.1 then p.1.2.1.getD p.1.2.2.1 false ^^ p.1.2.2.2
          else p.1.2.1.getD p.2 false))
      ECl encBool := by
    have hp1 := ComputableInPolyTime.fst
      (encPair encBits (encPair encBits (encPair encUnary encBool))) encUnary
    have hp2 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ => p.2)
        ECl encUnary := ComputableInPolyTime.snd _ _
    have hp11 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ => p.1.1)
        ECl encBits :=
      (ComputableInPolyTime.fst encBits _).comp hp1
    have hp12 := (ComputableInPolyTime.snd encBits
      (encPair encBits (encPair encUnary encBool))).comp hp1
    have hp121 : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ => p.1.2.1)
        ECl encBits :=
      (ComputableInPolyTime.fst encBits (encPair encUnary encBool)).comp hp12
    have hp122 := (ComputableInPolyTime.snd encBits (encPair encUnary encBool)).comp hp12
    have hp1221 : ComputableInPolyTime
        (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ => p.1.2.2.1) ECl encUnary :=
      (ComputableInPolyTime.fst encUnary encBool).comp hp122
    have hp1222 : ComputableInPolyTime
        (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ => p.1.2.2.2) ECl encBool :=
      (ComputableInPolyTime.snd encUnary encBool).comp hp122
    have hL := ComputableInPolyTime.bitsGetDWithInput hp11 hp2 false
    have hEq := ComputableInPolyTime.unary_beq hp2 hp1221
    have hVt := ComputableInPolyTime.bitsGetDWithInput hp121 hp1221 false
    have hVj := ComputableInPolyTime.bitsGetDWithInput hp121 hp2 false
    have hR : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ =>
        if p.2 = p.1.2.2.1 then p.1.2.1.getD p.1.2.2.1 false ^^ p.1.2.2.2
        else p.1.2.1.getD p.2 false) ECl encBool := by
      have hxor : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ =>
          p.1.2.1.getD p.1.2.2.1 false ^^ p.1.2.2.2) ECl encBool :=
        (ComputableInPolyTime.of_finite (fun q : Bool × Bool => q.1 ^^ q.2)).comp
          (hVt.prod hp1222)
      simpa only [beq_iff_eq] using ComputableInPolyTime.ite hEq hxor hVj
    have hb : ComputableInPolyTime (fun p : (List Bool × List Bool × ℕ × Bool) × ℕ =>
        !(xor (p.1.1.getD p.2 false)
          (if p.2 = p.1.2.2.1 then p.1.2.1.getD p.1.2.2.1 false ^^ p.1.2.2.2
           else p.1.2.1.getD p.2 false))) ECl encBool := by fun_prop
    convert hb using 1
    funext p
    cases p.1.1.getD p.2 false <;>
      cases (if p.2 = p.1.2.2.1 then p.1.2.1.getD p.1.2.2.1 false ^^ p.1.2.2.2
        else p.1.2.1.getD p.2 false) <;> rfl
  have hcl_all : ComputableInPolyTime
      (fun x => (List.range (u x).length).all fun j =>
        decide ((u x).getD j false =
          if j = (g x).2.2.1 then
            (v x).getD (g x).2.2.1 false ^^ ((g x).2.2.2.all fun c => (v x).getD c false)
          else (v x).getD j false)) enc encBool :=
    ComputableInPolyTime.allWith hcl_test (hu.prod (hv.prod (hgt.prod hctrl)))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_bits.comp hu))
  have hcl_branch : ComputableInPolyTime
      (fun x =>
        let ctrl := (g x).2.2.2.all fun c => (v x).getD c false
        if (List.range (u x).length).all fun j =>
            decide ((u x).getD j false =
              if j = (g x).2.2.1 then (v x).getD (g x).2.2.1 false ^^ ctrl
              else (v x).getD j false) then 1 else 0) enc encUnary :=
    ComputableInPolyTime.ite hcl_all (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  simp_rw [qEntryCode_eq]
  exact ComputableInPolyTime.ite hg1 hbranch_p
    (ComputableInPolyTime.ite hg21 hhad_branch hcl_branch)

theorem computableInPolyTime_ketChainCode {γ : Type} {enc : γ ↪ List Bool}
    {m : γ → ℕ} {gs : γ → List PhaseGateCode} {initBits yBits zBits : γ → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encPhaseGateCode))
    (hinit : ComputableInPolyTime initBits enc encBits)
    (hy : ComputableInPolyTime yBits enc encBits)
    (hz : ComputableInPolyTime zBits enc encBits) :
    ComputableInPolyTime (fun x => ketChainCode (m x) (gs x) (initBits x) (yBits x) (zBits x))
      enc encUnary := by
  let encParam := encPair encUnary (encPair (encList encPhaseGateCode)
    (encPair encBits (encPair encBits encBits)))
  have hpar : ComputableInPolyTime (fun x => (m x, gs x, initBits x, yBits x, zBits x))
      enc encParam :=
    hm.prod (hgs.prod (hinit.prod (hy.prod hz)))
  let E := encPair (encPair encParam encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
        let m0 := q.1.1.1
        let gs0 := q.1.1.2.1
        let init0 := q.1.1.2.2.1
        let y0 := q.1.1.2.2.2.1
        let z0 := q.1.1.2.2.2.2
        let acc := q.1.2
        let j := q.2
        let cur := if j = 0 then init0 else (z0.drop ((j - 1) * m0)).take m0
        let nxt := if j + 1 = gs0.length then y0 else (z0.drop (j * m0)).take m0
        let g := gs0.getD j (false, false, 0, [])
        mulPhaseCode acc (qEntryCode g nxt cur))
      E encUnary := by
    have hq1 := ComputableInPolyTime.fst (encPair encParam encUnary) encUnary
    have hq11 := (ComputableInPolyTime.fst encParam encUnary).comp hq1
    have hm0 : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.1.1.1) E encUnary :=
      (ComputableInPolyTime.fst encUnary _).comp hq11
    have hq112 := (ComputableInPolyTime.snd encUnary
      (encPair (encList encPhaseGateCode) (encPair encBits (encPair encBits encBits)))).comp hq11
    have hgs0 : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.1.1.2.1) E (encList encPhaseGateCode) :=
      (ComputableInPolyTime.fst (encList encPhaseGateCode) _).comp hq112
    have hq1122 := (ComputableInPolyTime.snd (encList encPhaseGateCode)
      (encPair encBits (encPair encBits encBits))).comp hq112
    have hinit0 : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.1.1.2.2.1) E encBits :=
      (ComputableInPolyTime.fst encBits _).comp hq1122
    have hq11222 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hq1122
    have hy0 : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.1.1.2.2.2.1) E encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp hq11222
    have hz0 : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.1.1.2.2.2.2) E encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hq11222
    have hacc : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.1.2) E encUnary :=
      (ComputableInPolyTime.snd encParam encUnary).comp hq1
    have hj : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          q.2) E encUnary :=
      ComputableInPolyTime.snd (encPair encParam encUnary) encUnary
    have hj_sub_mul : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          (q.2 - 1) * q.1.1.1) E encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_sub.comp (hj.prod (ComputableInPolyTime.const 1))).prod hm0)
    have hcur_alt := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hz0 hj_sub_mul) hm0
    have hcur : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          if q.2 = 0 then q.1.1.2.2.1 else (q.1.1.2.2.2.2.drop ((q.2 - 1) * q.1.1.1)).take q.1.1.1)
        E encBits := by
      simpa only [beq_iff_eq, Function.comp_def] using
        ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hj (ComputableInPolyTime.const 0))
          hinit0 hcur_alt
    have hj_mul := ComputableInPolyTime.unary_mul.comp (hj.prod hm0)
    have hnxt_alt := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hz0 hj_mul) hm0
    have hlen_gs := (ComputableInPolyTime.length_list encPhaseGateCode).comp hgs0
    have hj_succ := ComputableInPolyTime.unary_add.comp (hj.prod (ComputableInPolyTime.const 1))
    have hnxt : ComputableInPolyTime
        (fun q : ((ℕ × List PhaseGateCode × List Bool × List Bool × List Bool) × ℕ) × ℕ =>
          if q.2 + 1 = q.1.1.2.1.length then q.1.1.2.2.2.1
          else (q.1.1.2.2.2.2.drop (q.2 * q.1.1.1)).take q.1.1.1) E encBits := by
      simpa only [beq_iff_eq, Function.comp_def] using
        ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hj_succ hlen_gs) hy0 hnxt_alt
    have hg_at := ComputableInPolyTime.listGetDWithInput hgs0 hj (false, false, 0, [])
    exact computableInPolyTime_mulPhaseCode hacc
      (computableInPolyTime_qEntryCode hg_at hnxt hcur)
  simp_rw [ketChainCode_eq]
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encB := encUnary) (encL := encList encUnary) (encP := encParam)
    (step := fun par acc j =>
      let cur := if j = 0 then par.2.2.1 else (par.2.2.2.2.drop ((j - 1) * par.1)).take par.1
      let nxt := if j + 1 = par.2.1.length then par.2.2.2.1
        else (par.2.2.2.2.drop (j * par.1)).take par.1
      let g := par.2.1.getD j (false, false, 0, [])
      mulPhaseCode acc (qEntryCode g nxt cur))
    hpar
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encPhaseGateCode).comp hgs))
    (ComputableInPolyTime.const 1) hstep
    (PolyBounded.const 4) fun _ acc _ _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact (mulPhaseCode_le_four _ _).trans (Nat.le_add_left 4 _)

theorem computableInPolyTime_thsPathCode (V : UniformTHSVerifierFamily) :
    ComputableInPolyTime (fun q : List Bool × List Bool => thsPathCode V q.1 q.2)
      (encPair encBits encBits) encUnary := by
  let EP := encPair encBits encBits
  have hq1 : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) EP encBits :=
    ComputableInPolyTime.fst encBits encBits
  have hq2 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) EP encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hn : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length) EP encUnary :=
    ComputableInPolyTime.length_bits.comp hq1
  have hm := V.computableInPolyTime_width.comp hn
  have hw := V.computableInPolyTime_witnessLength.comp hn
  have hgs := V.computableInPolyTime_gates.comp hn
  have hT := (ComputableInPolyTime.length_list encPhaseGateCode).comp hgs
  have hhalf := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.unary_sub.comp (hT.prod (ComputableInPolyTime.const 1))).prod hm)
  have hm_sub := ComputableInPolyTime.unary_sub.comp (hm.prod (ComputableInPolyTime.const 1))
  have hu := ComputableInPolyTime.bitsTakeWithInput hq2 hw
  have hy := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hq2 hw) hm_sub)
  have hoff1 := ComputableInPolyTime.unary_add.comp (hw.prod hm_sub)
  have hzk := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hq2 hoff1) hhalf
  have hoff2 := ComputableInPolyTime.unary_add.comp (hoff1.prod hhalf)
  have hzb := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hq2 hoff2) hhalf
  have hlen_rep := ComputableInPolyTime.unary_sub.comp
    (hm.prod (ComputableInPolyTime.unary_add.comp (hn.prod hw)))
  have hrep : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        List.replicate (V.width q.1.length - (q.1.length + V.witnessLength q.1.length)) false)
      EP encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hlen_rep
  have hinit := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hq1 hu) hrep) hm
  have hk := computableInPolyTime_ketChainCode hm hgs hinit hy hzk
  have hb := computableInPolyTime_ketChainCode hm hgs hinit hy hzb
  simp_rw [thsPathCode_eq]
  exact computableInPolyTime_mulPhaseCode (computableInPolyTime_conjPhaseCode hb) hk

theorem computableInPolyTime_thsPathBits (V : UniformTHSVerifierFamily) :
    ComputableInPolyTime (thsPathBits V) encUnary encUnary := by
  have hm := V.computableInPolyTime_width
  have hw := V.computableInPolyTime_witnessLength
  have hT : ComputableInPolyTime V.gateCount encUnary encUnary :=
    (ComputableInPolyTime.length_list encPhaseGateCode).comp V.computableInPolyTime_gates
  change ComputableInPolyTime (fun n => thsPathBits V n) encUnary encUnary
  simp_rw [thsPathBits_eq_sum]
  have hm1 := ComputableInPolyTime.unary_sub.comp (hm.prod (ComputableInPolyTime.const 1))
  have hT1 := ComputableInPolyTime.unary_sub.comp (hT.prod (ComputableInPolyTime.const 1))
  have hleft := ComputableInPolyTime.unary_add.comp (hw.prod hm1)
  have hright := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hT1)).prod hm)
  exact ComputableInPolyTime.unary_add.comp (hleft.prod hright)

private theorem thsCount_mem_SharpP (V : UniformTHSVerifierFamily) (target : ℕ) :
    (fun x : List Bool =>
      (Finset.univ.filter fun p : Fin (thsPathBits V x.length) → Bool =>
        thsPathCode V x (List.ofFn p) = target).card) ∈ SharpP encBits := by
  have hbits := computableInPolyTime_thsPathBits V
  obtain ⟨c, d, hbound⟩ := hbits.polyBounded_length.exists_le
  let P : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hP_ge (n : ℕ) : thsPathBits V n ≤ P.eval n := by
    have h := hbound n
    simp only [encUnary_apply, List.length_replicate] at h
    simpa only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h
  let ver : List Bool × List Bool → Bool := fun q =>
    let N := thsPathBits V q.1.length
    decide (thsPathCode V q.1 (q.2.take N) = target) &&
      decide (q.2.drop N = List.replicate (P.eval q.1.length - N) false)
  have hver : ComputableInPolyTime ver (encPair encBits encBits) encBool := by
    let EP := encPair encBits encBits
    have hq1 : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) EP encBits :=
      ComputableInPolyTime.fst encBits encBits
    have hq2 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) EP encBits :=
      ComputableInPolyTime.snd encBits encBits
    have hlen : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length) EP encUnary :=
      ComputableInPolyTime.length_bits.comp hq1
    have hN := hbits.comp hlen
    have htake := ComputableInPolyTime.bitsTakeWithInput hq2 hN
    have hdrop := ComputableInPolyTime.bitsDropWithInput hq2 hN
    have hcode := (computableInPolyTime_thsPathCode V).comp (hq1.prod htake)
    have h1 := ComputableInPolyTime.unary_beq hcode (ComputableInPolyTime.const target)
    have hP : ComputableInPolyTime (fun q : List Bool × List Bool => P.eval q.1.length)
        EP encUnary := by
      have hpow : ∀ k : ℕ, ComputableInPolyTime
          (fun q : List Bool × List Bool => (q.1.length + 1) ^ k) EP encUnary := by
        intro k
        induction k with
        | zero => simpa using ComputableInPolyTime.const (encIn := EP) (encOut := encUnary) 1
        | succ k ih =>
          simpa only [pow_succ, Function.comp_def] using ComputableInPolyTime.unary_mul.comp
            (ih.prod (ComputableInPolyTime.unary_add.comp
              (hlen.prod (ComputableInPolyTime.const 1))))
      simpa only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Function.comp_def] using
        ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c).prod (hpow d))
    have hPlen := ComputableInPolyTime.unary_sub.comp (hP.prod hN)
    have hrep : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          List.replicate (P.eval q.1.length - thsPathBits V q.1.length) false)
        EP encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hPlen
    have h1' : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          decide (thsPathCode V q.1 (q.2.take (thsPathBits V q.1.length)) = target))
        EP encBool := by
      convert h1 using 1
      funext q; exact Bool.eq_iff_iff.mpr (by simp)
    have h2 : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          decide (q.2.drop (thsPathBits V q.1.length) =
            List.replicate (P.eval q.1.length - thsPathBits V q.1.length) false))
        EP encBool := by
      have h := ComputableInPolyTime.beq hdrop hrep
      convert h using 1
      funext q; exact Bool.eq_iff_iff.mpr (by simp)
    unfold ver
    exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)).comp (h1'.prod h2)
  refine ⟨P, ver, hver, fun x => ?_⟩
  set N := thsPathBits V x.length
  set L := P.eval x.length
  have hNL : N ≤ L := hP_ge x.length
  unfold acceptCount
  change (Finset.univ.filter fun p : Fin N → Bool =>
      thsPathCode V x (List.ofFn p) = target).card =
    (Finset.univ.filter fun w : Fin L → Bool => ver (x, List.ofFn w) = true).card
  refine Finset.card_nbij'
    (fun p : Fin N → Bool => fun i : Fin L => if h : i.1 < N then p ⟨i.1, h⟩ else false)
    (fun q : Fin L → Bool => fun i : Fin N => q ⟨i.1, lt_of_lt_of_le i.2 hNL⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have htake_eq :
        (List.ofFn fun i : Fin L => if h : i.1 < N then p ⟨i.1, h⟩ else false).take N =
          List.ofFn p := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      have hrN : r < N := by simpa using hr2
      simp [hrN]
    have hdrop_eq :
        (List.ofFn fun i : Fin L => if h : i.1 < N then p ⟨i.1, h⟩ else false).drop N =
          List.replicate (L - N) false := by
      refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_replicate]
      rw [dite_eq_right (by omega)]
    simp only [ver, N, L, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨htake_eq.symm ▸ hp, hdrop_eq⟩
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ver,
      Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
    have htake_eq : (List.ofFn q).take N = List.ofFn fun i : Fin N =>
        q ⟨i.1, lt_of_lt_of_le i.2 hNL⟩ := by
      refine List.ext_getElem (by simp; omega) fun r hr1 hr2 => ?_
      simp
    exact htake_eq ▸ hq.1
  · intro p _
    funext i; simp [i.2]
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ver,
      Bool.and_eq_true, decide_eq_true_eq] at hq
    funext i
    by_cases hi : i.1 < N
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hidx : i.1 - N < L - N := by omega
      have hget := congrArg (fun l => l[i.1 - N]?) hq.2
      change ((List.ofFn q).drop N)[i.1 - N]? = (List.replicate (L - N) false)[i.1 - N]? at hget
      rw [List.getElem?_drop, List.getElem?_ofFn, List.getElem?_replicate,
        show N + (i.1 - N) = i.1 by omega, dite_eq_left i.2, ite_eq_left hidx,
        Option.some.injEq] at hget
      exact hget.symm

/-- Both positive and negative path counts lie in `#P`, and their difference `g - f` lies in `GapP`
(`main.tex:371-379`). -/
theorem thsPosPathCount_mem_SharpP (V : UniformTHSVerifierFamily) :
    thsPosPathCount V ∈ SharpP encBits :=
  thsCount_mem_SharpP V 1

theorem thsNegPathCount_mem_SharpP (V : UniformTHSVerifierFamily) :
    thsNegPathCount V ∈ SharpP encBits :=
  thsCount_mem_SharpP V 3

theorem thsPathTraceGap_mem_GapP (V : UniformTHSVerifierFamily) :
    thsPathTraceGap V ∈ GapP encBits :=
  GapP.natCast_sub_natCast_mem (thsPosPathCount_mem_SharpP V) (thsNegPathCount_mem_SharpP V)

end ClassicalPolyTime

/-! ### Part 2: Finite-sample Chebyshev bound and strict PPT estimator -/

section ClassicalEstimator

/-- **Finite-sample Chebyshev bound** for bounded signed functions `f : (Fin N → Bool) → ℤ`
with `|f(p)| ≤ 1`: the empirical mean of `M ≥ 1` i.i.d. uniform samples deviates from the true
mean `μ = (∑ p, f(p)) / 2^N` by more than `ε > 0` with probability at most `1 / (M ε²)`. -/
theorem finite_chebyshev_signed {N M : ℕ} (hM : 0 < M) (f : (Fin N → Bool) → ℤ)
    (hf : ∀ p, |f p| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let μ : ℝ := (∑ p : Fin N → Bool, (f p : ℝ)) / (2 : ℝ) ^ N
    ((Finset.univ.filter fun r : Fin M → (Fin N → Bool) =>
        ε < |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ|).card : ℝ) /
        ((2 : ℝ) ^ N) ^ M ≤
      1 / (M * ε ^ 2) := by
  intro μ
  set D : ℝ := (2 : ℝ) ^ N
  have hDpos : 0 < D := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hcardN : ((Finset.univ : Finset (Fin N → Bool)).card : ℝ) = D := by
    simp [D]
  have hcardM : ((Finset.univ : Finset (Fin M → (Fin N → Bool))).card : ℝ) = D ^ M := by
    simp [D]
  let g : (Fin N → Bool) → ℝ := fun p => (f p : ℝ) - μ
  have hg_sum : ∑ p : Fin N → Bool, g p = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardN, μ]
    field_simp [hDpos.ne']
    ring
  have hg_sq_le : ∑ p : Fin N → Bool, (g p) ^ 2 ≤ D := by
    have hsq : ∑ p : Fin N → Bool, (g p) ^ 2 =
        (∑ p : Fin N → Bool, ((f p : ℝ)) ^ 2) - D * μ ^ 2 := by
      have hexp (p : Fin N → Bool) :
          (g p) ^ 2 = ((f p : ℝ)) ^ 2 - 2 * μ * (f p : ℝ) + μ ^ 2 := by
        dsimp only [g]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcardN]
      have hsf : ∑ p : Fin N → Bool, (f p : ℝ) = D * μ := by
        dsimp only [μ, D]; field_simp [hDpos.ne']
      rw [hsf]; ring
    rw [hsq]
    have hle1 : ∑ p : Fin N → Bool, ((f p : ℝ)) ^ 2 ≤ D := by
      calc ∑ p : Fin N → Bool, ((f p : ℝ)) ^ 2
          ≤ ∑ _p : Fin N → Bool, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h1 : |(f p : ℝ)| ≤ 1 := by exact_mod_cast hf p
            rw [← sq_abs (f p : ℝ)]
            nlinarith [abs_nonneg (f p : ℝ)]
        _ = D := by simp [D]
    nlinarith [sq_nonneg μ]
  have hsecond : ∑ r : Fin M → (Fin N → Bool), (∑ j : Fin M, g (r j)) ^ 2 ≤ M * D ^ M := by
    have hsq_exp (r : Fin M → (Fin N → Bool)) :
        (∑ j : Fin M, g (r j)) ^ 2 = ∑ j : Fin M, ∑ k : Fin M, g (r j) * g (r k) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    simp_rw [hsq_exp]
    rw [Finset.sum_comm]
    have hinner (j : Fin M) :
        ∑ r : Fin M → (Fin N → Bool), ∑ k : Fin M, g (r j) * g (r k) =
          D ^ (M - 1) * ∑ p : Fin N → Bool, (g p) ^ 2 := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · let e := Equiv.piSplitAt j (fun _ : Fin M => (Fin N → Bool))
        rw [← Fintype.sum_equiv e.symm (fun q => g q.1 * g q.1)
          (fun r => g (r j) * g (r j)) (fun q => by
            simp [e, Equiv.piSplitAt])]
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← sq]
        rw [← Finset.mul_sum]
        congr 1
        simp [Fintype.card_pi, Fintype.card_subtype_compl, D]
      · intro k _ hkj
        let e := Equiv.piSplitAt j (fun _ : Fin M => (Fin N → Bool))
        rw [← Fintype.sum_equiv e.symm (fun q => g q.1 * g (q.2 ⟨k, hkj⟩))
          (fun r => g (r j) * g (r k)) (fun q => by
            simp [e, Equiv.piSplitAt, hkj])]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hg_sum, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : D ^ (M - 1) * D = D ^ M := by
      conv_rhs => rw [← Nat.sub_add_cancel hM, pow_succ]
    calc (M : ℝ) * (D ^ (M - 1) * ∑ p : Fin N → Bool, (g p) ^ 2)
        ≤ (M : ℝ) * (D ^ (M - 1) * D) := by gcongr
      _ = M * D ^ M := by rw [hpow]
  set bad := Finset.univ.filter fun r : Fin M → (Fin N → Bool) =>
    ε < |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ|
  have hmarkov : (bad.card : ℝ) * (M * ε) ^ 2 ≤ M * D ^ M := by
    calc (bad.card : ℝ) * (M * ε) ^ 2
        = ∑ _r ∈ bad, (M * ε) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ bad, (∑ j : Fin M, g (r j)) ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hbad : ε < |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ| := (Finset.mem_filter.mp hr).2
          have hS : ∑ j : Fin M, g (r j) = M * ((∑ j : Fin M, (f (r j) : ℝ)) / M - μ) := by
            simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
          rw [hS, mul_pow]
          have habs : ε ^ 2 ≤ ((∑ j : Fin M, (f (r j) : ℝ)) / M - μ) ^ 2 := by
            nlinarith [sq_abs ((∑ j : Fin M, (f (r j) : ℝ)) / M - μ)]
          nlinarith [sq_nonneg (M : ℝ)]
      _ ≤ ∑ r : Fin M → (Fin N → Bool), (∑ j : Fin M, g (r j)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ M * D ^ M := hsecond
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Number of i.i.d. path samples `M = 4 * (precDen + 1)²` for Chebyshev success `≥ 3 / 4`. -/
@[expose] def thsSampleCount (precDen : ℕ) : ℕ :=
  4 * (precDen + 1) ^ 2

/-- Deterministic seeded evaluation of the classical BFLW path-sampling estimator for `V` on
`(x, precDen)` given `M * N*` fair random bits `seed`. -/
@[expose] def classicalTHSEstimatorEval (V : UniformTHSVerifierFamily)
    (q : List Bool × ℕ) (seed : List Bool) : ℚ :=
  let x := q.1
  let precDen := q.2
  let M := thsSampleCount precDen
  let N := thsPathBits V x.length
  let h := V.hadamardCount x.length
  let sumSign : ℤ := (List.range M).foldl (fun acc j =>
    let p := (seed.drop (j * N)).take N
    acc + phaseCodeSign (thsPathCode V x p)) 0
  ((sumSign : ℚ) * ((2 : ℚ) ^ N)) / ((M : ℚ) * ((2 : ℚ) ^ h))

/-- Strict PPT classical estimator for `Re(Tr[𝒱_x])` at precision `ε = 1 / (precDen + 1)` and
normalization `u = 2^{N* - h_r}` (`main.tex:380-393`). -/
@[expose] noncomputable def classicalTHSEstimator (V : UniformTHSVerifierFamily)
    (q : List Bool × ℕ) : ProbComp ℚ :=
  (fun seed => classicalTHSEstimatorEval V q seed) <$>
    BitString.sampleList (thsSampleCount q.2 * thsPathBits V q.1.length)

theorem computableInPolyTime_phaseHadamardCount :
    ComputableInPolyTime phaseHadamardCount (encList encPhaseGateCode) encUnary := by
  have heq : phaseHadamardCount = fun gs : List PhaseGateCode =>
      gs.countP (fun g => !g.1 && g.2.1) := by
    funext gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [phaseHadamardCount_cons]
      rcases g with ⟨isP, isH, t, cs⟩
      cases isP <;> cases isH <;> simp [ih]
  rw [heq]
  have hpred : ComputableInPolyTime (fun p : Bool × PhaseGateCode => !p.2.1 && p.2.2.1)
      (encPair encBool encPhaseGateCode) encBool := by
    have h2 := ComputableInPolyTime.snd encBool encPhaseGateCode
    have h1 : ComputableInPolyTime (fun p : Bool × PhaseGateCode => p.2.1)
        (encPair encBool encPhaseGateCode) encBool :=
      (ComputableInPolyTime.fst encBool encGateCode).comp h2
    have h21 : ComputableInPolyTime (fun p : Bool × PhaseGateCode => p.2.2.1)
        (encPair encBool encPhaseGateCode) encBool :=
      (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp
        ((ComputableInPolyTime.snd encBool encGateCode).comp h2)
    fun_prop
  exact ComputableInPolyTime.countPWith hpred
    (ComputableInPolyTime.const (encIn := encList encPhaseGateCode) (encOut := encBool) false)
    ComputableInPolyTime.id'

private def thsSignStep (V : UniformTHSVerifierFamily) (par : List Bool × List Bool × ℕ)
    (acc : ℤ) (j : ℕ) : ℤ :=
  acc + phaseCodeSign (thsPathCode V par.1 ((par.2.1.drop (j * par.2.2)).take par.2.2))

private theorem computableInPolyTime_thsSignStep (V : UniformTHSVerifierFamily) :
    ComputableInPolyTime
      (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ => thsSignStep V q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encBits (encPair encBits encUnary)) encIntBin) encUnary)
      encIntBin := by
  let EPar := encPair encBits (encPair encBits encUnary)
  let ES := encPair (encPair EPar encIntBin) encUnary
  have hq1s := ComputableInPolyTime.fst (encPair EPar encIntBin) encUnary
  have hq11s := (ComputableInPolyTime.fst EPar encIntBin).comp hq1s
  have hxs : ComputableInPolyTime (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ => q.1.1.1)
      ES encBits :=
    (ComputableInPolyTime.fst encBits (encPair encBits encUnary)).comp hq11s
  have hq112s := (ComputableInPolyTime.snd encBits (encPair encBits encUnary)).comp hq11s
  have hss : ComputableInPolyTime
      (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ => q.1.1.2.1) ES encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp hq112s
  have hNs : ComputableInPolyTime
      (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ => q.1.1.2.2) ES encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp hq112s
  have hacc : ComputableInPolyTime (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ => q.1.2)
      ES encIntBin :=
    (ComputableInPolyTime.snd EPar encIntBin).comp hq1s
  have hj : ComputableInPolyTime (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ => q.2)
      ES encUnary :=
    ComputableInPolyTime.snd (encPair EPar encIntBin) encUnary
  have hslice := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hss
      (ComputableInPolyTime.unary_mul.comp (hj.prod hNs))) hNs
  have hcode := (computableInPolyTime_thsPathCode V).comp (hxs.prod hslice)
  have hsign : ComputableInPolyTime
      (fun q : ((List Bool × List Bool × ℕ) × ℤ) × ℕ =>
        phaseCodeSign (thsPathCode V q.1.1.1
          ((q.1.1.2.1.drop (q.2 * q.1.1.2.2)).take q.1.1.2.2)))
      ES encIntBin := by
    simp_rw [phaseCodeSign_eq]
    have hc1 := ComputableInPolyTime.unary_beq hcode (ComputableInPolyTime.const 1)
    have hc3 := ComputableInPolyTime.unary_beq hcode (ComputableInPolyTime.const 3)
    simpa only [beq_iff_eq, Function.comp_def] using
      ComputableInPolyTime.ite hc1 (ComputableInPolyTime.const (1 : ℤ))
        (ComputableInPolyTime.ite hc3 (ComputableInPolyTime.const (-1 : ℤ))
          (ComputableInPolyTime.const (0 : ℤ)))
  exact ComputableInPolyTime.intBin_add' hacc hsign

/-- The classical path-sampling estimator `classicalTHSEstimator V` is a uniform strict PPT
program (`IsPPTOn encApproxQuery encRat`). -/
theorem isPPTOn_classicalTHSEstimator (V : UniformTHSVerifierFamily) :
    IsPPTOn encApproxQuery encRat (classicalTHSEstimator V) := by
  have hq1 : ComputableInPolyTime (fun q : List Bool × ℕ => q.1) encApproxQuery encBits :=
    ComputableInPolyTime.fst encBits encUnary
  have hq2 : ComputableInPolyTime (fun q : List Bool × ℕ => q.2) encApproxQuery encUnary :=
    ComputableInPolyTime.snd encBits encUnary
  have hq2_succ := ComputableInPolyTime.unary_add.comp (hq2.prod (ComputableInPolyTime.const 1))
  have hM : ComputableInPolyTime (fun q : List Bool × ℕ => thsSampleCount q.2)
      encApproxQuery encUnary := by
    unfold thsSampleCount
    simpa only [sq, Function.comp_def] using ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 4).prod
        (ComputableInPolyTime.unary_mul.comp (hq2_succ.prod hq2_succ)))
  have hN : ComputableInPolyTime (fun q : List Bool × ℕ => thsPathBits V q.1.length)
      encApproxQuery encUnary :=
    (computableInPolyTime_thsPathBits V).comp (ComputableInPolyTime.length_bits.comp hq1)
  have hcount : ComputableInPolyTime
      (fun q : List Bool × ℕ => thsSampleCount q.2 * thsPathBits V q.1.length)
      encApproxQuery encUnary :=
    ComputableInPolyTime.unary_mul.comp (hM.prod hN)
  have heval : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × List Bool => classicalTHSEstimatorEval V p.1 p.2)
      (encPair encApproxQuery encBits) encRat := by
    let E := encPair encApproxQuery encBits
    have hp1 := ComputableInPolyTime.fst encApproxQuery encBits
    have hMp := hM.comp hp1
    have hNp := hN.comp hp1
    have hx := hq1.comp hp1
    have hlen := ComputableInPolyTime.length_bits.comp hx
    have hhp : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool => V.hadamardCount p.1.1.length) E encUnary :=
      computableInPolyTime_phaseHadamardCount.comp (V.computableInPolyTime_gates.comp hlen)
    let EPar := encPair encBits (encPair encBits encUnary)
    have hs : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.2) E encBits :=
      ComputableInPolyTime.snd encApproxQuery encBits
    have hpar : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool => (p.1.1, p.2, thsPathBits V p.1.1.length))
        E EPar :=
      hx.prod (hs.prod hNp)
    have hrange : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool => List.range (thsSampleCount p.1.2))
        E (encList encUnary) :=
      ComputableInPolyTime.range.comp hMp
    have hsum : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool =>
          (List.range (thsSampleCount p.1.2)).foldl
            (thsSignStep V (p.1.1, p.2, thsPathBits V p.1.1.length)) 0)
        E encIntBin :=
      ComputableInPolyTime.foldlWith_of_bounded_growth
        (encA := encUnary) (encB := encIntBin) (encL := encList encUnary) (encP := EPar)
        (step := thsSignStep V)
        hpar hrange (ComputableInPolyTime.const (0 : ℤ)) (computableInPolyTime_thsSignStep V)
        (PolyBounded.const 2) fun p acc j _ => by
          rw [thsSignStep, length_encIntBin, length_encIntBin]
          set d : ℤ := phaseCodeSign (thsPathCode V p.1.1
              ((p.2.drop (j * thsPathBits V p.1.1.length)).take (thsPathBits V p.1.1.length)))
          have h1 : -1 ≤ d ∧ d ≤ 1 := abs_le.mp (abs_phaseCodeSign_le_one _)
          have habs : (acc + d).natAbs ≤ acc.natAbs + 1 := by omega
          have hsize : (acc.natAbs + 1).size ≤ acc.natAbs.size + 1 := by
            refine Nat.size_le.mpr ?_
            have := Nat.lt_size_self acc.natAbs
            rw [pow_succ]; omega
          exact (Nat.add_le_add_right ((Nat.size_le_size habs).trans hsize) 1).trans (by omega)
    have hsumQ := ComputableInPolyTime.rat_intCast.comp hsum
    have h2N : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool => ((2 : ℚ) ^ thsPathBits V p.1.1.length))
        E encRat := by
      have hbin := ComputableInPolyTime.binary_two_pow.comp hNp
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
        ComputableInPolyTime.rat_natCast.comp hbin
    have h2h : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool => ((2 : ℚ) ^ V.hadamardCount p.1.1.length))
        E encRat := by
      have hbin := ComputableInPolyTime.binary_two_pow.comp hhp
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Function.comp_def] using
        ComputableInPolyTime.rat_natCast.comp hbin
    have hMQ : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List Bool => (thsSampleCount p.1.2 : ℚ)) E encRat :=
      ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hMp)
    unfold classicalTHSEstimatorEval
    exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hsumQ h2N)
      (ComputableInPolyTime.rat_mul' hMQ h2h)
  exact IsPPTOn.of_seeded hcount heval

/-- **Theorem 3 (unconditional trace approximation, `main.tex:380-390`)**:
for every `{Toffoli, H, S}` verifier family `V` with `1 ≤ V.gateCount x.length`, completeness
`c(|x|) ≤ 1`, soundness `0 ≤ s(|x|)`, and precision `ε = 1 / (precDen + 1)`, the strict PPT
estimator `classicalTHSEstimator V (x, precDen)` outputs `est : ℚ` within `ε · 2^{N* - h_r}` of
`Re(Tr[𝒱_x])` — and hence in
`[N_{≥ c}(𝒱_x) - (1 - c) 2^{w_r} - ε 2^{N* - h_r}, N_{≥ s}(𝒱_x) + s 2^{w_r} + ε 2^{N* - h_r}]` —
with probability at least `3 / 4`. -/
theorem theorem3_classical_trace_approx (V : UniformTHSVerifierFamily) (c s : ℕ → ℚ)
    (x : List Bool) (hT : 1 ≤ V.gateCount x.length)
    (hc : (c x.length : ℝ) ≤ 1) (hs : 0 ≤ (s x.length : ℝ)) (precDen : ℕ) :
    let N := thsPathBits V x.length
    let h := V.hadamardCount x.length
    let u : ℝ := (2 : ℝ) ^ N / (2 : ℝ) ^ h
    let ε : ℝ := 1 / ((precDen : ℝ) + 1)
    (3 / 4 : ℝ) ≤
      ((ProbComp.eval (classicalTHSEstimator V (x, precDen))).toOuterMeasure
        {est : ℚ |
          |(est : ℝ) - RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x))| ≤ ε * u ∧
          (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length)
            : ℝ) -
            (1 - (c x.length : ℝ)) * (2 : ℝ) ^ (V.witnessLength x.length) - ε * u ≤ (est : ℝ) ∧
          (est : ℝ) ≤
            (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length)
              : ℝ) +
              (s x.length : ℝ) * (2 : ℝ) ^ (V.witnessLength x.length) + ε * u}).toReal := by
  intro N h u ε
  set M := thsSampleCount precDen
  have hMpos : 0 < M := by unfold M thsSampleCount; positivity
  have hεpos : 0 < ε := by positivity
  have hOpLe : ∀ ψ : Qubits (V.witnessLength x.length),
      ‖ψ‖ = 1 → RCLike.re (inner ℂ ψ (V.acceptOp x ψ)) ≤ 1 := fun ψ hψ => by
    rw [V.re_inner_acceptOp]
    have hmap : V.acceptMap x ψ = restrictOutcomes (accepting (V.width x.length))
        (Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
          (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ)) := by
      rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, V.acceptMap_ket, embedState_ket,
        V.glue_witnessQubits_inputState]
      rfl
    rw [hmap, norm_restrictOutcomes_sq]
    set φ := Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ)
    have hunit : ‖φ‖ = 1 := by
      dsimp only [φ]
      rw [(Circuit.eval _).norm_map, (embedState _ _).norm_map, hψ]
    calc measureProb φ (accepting (V.width x.length))
        = ∑ y ∈ accepting (V.width x.length), ‖φ.ofLp y‖ ^ 2 := rfl
      _ ≤ ∑ y : Fin (V.width x.length) → Bool, ‖φ.ofLp y‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ‖φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq φ).symm
      _ = 1 := by rw [hunit]; norm_num
  have ⟨htr_ge, htr_le⟩ := trace_sandwich_of_bounds (V.isPositive_acceptOp x) hOpLe hc hs
  have hdim : Module.finrank ℂ (Qubits (V.witnessLength x.length)) =
      2 ^ V.witnessLength x.length := by
    simp [Qubits]
  rw [hdim, Nat.cast_pow, Nat.cast_ofNat] at htr_ge htr_le
  rw [classicalTHSEstimator, ProbComp.eval_map, BitString.eval_sampleList,
    BitString.toOuterMeasure_map_uniformList_toReal]
  let f : (Fin N → Bool) → ℤ := fun p => phaseCodeSign (thsPathCode V x (List.ofFn p))
  let μ : ℝ := (∑ p : Fin N → Bool, (f p : ℝ)) / (2 : ℝ) ^ N
  have hμ_mul : μ * u = RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) := by
    rw [re_trace_ths_eq_pathGap_div V x hT, ← sum_phaseCodeSign_thsPathCode V x, Int.cast_sum]
    dsimp only [μ, u, f, h]
    have h2N : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    field_simp [h2N]
    ring
  have hcheb := finite_chebyshev_signed hMpos f (fun p => abs_phaseCodeSign_le_one _) hεpos
  have hMε : 1 / ((M : ℝ) * ε ^ 2) = 1 / 4 := by
    dsimp only [M, thsSampleCount, ε]
    have hne : ((precDen : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [hMε] at hcheb
  let eBlock : (Fin (M * N) → Bool) ≃ (Fin M → (Fin N → Bool)) :=
    (Equiv.piCongrLeft' (fun _ => Bool) finProdFinEquiv.symm).trans (Equiv.curry _ _ _)
  have heval_eq (r : Fin (M * N) → Bool) :
      (classicalTHSEstimatorEval V (x, precDen) (List.ofFn r) : ℝ) =
        ((∑ j : Fin M, (f (eBlock r j) : ℝ)) / M) * u := by
    unfold classicalTHSEstimatorEval
    dsimp only [M, N, h, u]
    push_cast
    have hfold_eq :
        ((List.range M).foldl (fun acc j =>
          acc + phaseCodeSign (thsPathCode V x (((List.ofFn r).drop (j * N)).take N))) (0 : ℤ)) =
        ∑ j : Fin M, f (eBlock r j) := by
      have hfold_sum : ∀ (k : ℕ) (g : ℕ → ℤ),
          (List.range k).foldl (fun acc j => acc + g j) 0 = ∑ j ∈ Finset.range k, g j := by
        intro k g
        induction k with
        | zero => simp
        | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            Finset.sum_range_succ, ih]
      rw [hfold_sum M (fun j =>
          phaseCodeSign (thsPathCode V x (((List.ofFn r).drop (j * N)).take N))),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      congr 2
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have : (j.1 + 1) * N ≤ M * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt j.2)
        have : j.1 * N + N ≤ M * N := by linarith
        omega) fun t ht1 ht2 => ?_
      have htN : t < N := by simpa using ht2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, eBlock,
        Equiv.trans_apply, Equiv.curry_apply]
      congr 1
      ext
      simp [finProdFinEquiv]
      ring
    rw [hfold_eq, Int.cast_sum]
    have h2h : ((2 : ℝ) ^ h) ≠ 0 := by positivity
    have hMr : (M : ℝ) ≠ 0 := by positivity
    field_simp [h2h, hMr]
    rfl
  set S_good := Finset.univ.filter fun r : Fin (M * N) → Bool =>
    |(classicalTHSEstimatorEval V (x, precDen) (List.ofFn r) : ℝ) -
        RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x))| ≤ ε * u ∧
      (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length) : ℝ) -
        (1 - (c x.length : ℝ)) * (2 : ℝ) ^ (V.witnessLength x.length) - ε * u ≤
          (classicalTHSEstimatorEval V (x, precDen) (List.ofFn r) : ℝ) ∧
      (classicalTHSEstimatorEval V (x, precDen) (List.ofFn r) : ℝ) ≤
        (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length) : ℝ) +
          (s x.length : ℝ) * (2 : ℝ) ^ (V.witnessLength x.length) + ε * u
  set S_cheb := Finset.univ.filter fun r : Fin M → (Fin N → Bool) =>
    |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ| ≤ ε
  have hcard_le : S_cheb.card ≤ S_good.card := by
    refine Finset.card_le_card_of_injOn eBlock.symm (fun r hr => ?_)
      (fun _ _ _ _ h => eBlock.symm.injective h)
    simp only [Finset.mem_coe, S_cheb, S_good, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hdist : |(classicalTHSEstimatorEval V (x, precDen) (List.ofFn (eBlock.symm r)) : ℝ) -
        RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x))| ≤ ε * u := by
      rw [heval_eq, Equiv.apply_symm_apply, ← hμ_mul, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < u)]
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    have hbounds := abs_sub_le_iff.mp hdist
    refine ⟨hdist, by linarith, by linarith⟩
  have hsum_card : S_cheb.card +
      (Finset.univ.filter fun r : Fin M → (Fin N → Bool) =>
        ε < |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ|).card = (2 ^ N) ^ M := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun r : Fin M → (Fin N → Bool) => |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ| ≤ ε)
    simp only [not_le, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool] at h
    exact h
  have hpow_eq : ((2 : ℝ) ^ (M * N)) = ((2 : ℝ) ^ N) ^ M := by
    rw [mul_comm, pow_mul]
  have hgood_ge : (3 / 4 : ℝ) ≤ (S_cheb.card : ℝ) / ((2 : ℝ) ^ N) ^ M := by
    have htot : (S_cheb.card : ℝ) / ((2 : ℝ) ^ N) ^ M +
        ((Finset.univ.filter fun r : Fin M → (Fin N → Bool) =>
          ε < |(∑ j : Fin M, (f (r j) : ℝ)) / M - μ|).card : ℝ) / ((2 : ℝ) ^ N) ^ M = 1 := by
      rw [← add_div, ← Nat.cast_add, hsum_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        div_self (by positivity)]
    linarith
  simp only [Set.mem_ofPred_eq]
  change (3 / 4 : ℝ) ≤ (S_good.card : ℝ) / ((2 : ℝ) ^ (M * N))
  rw [hpow_eq]
  exact hgood_ge.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity))

/-- **Theorem 3 (true Definition-5 additive-error approximation, `main.tex:219-221, 380-393`)**:
under the sharp regime where the completeness/soundness bias terms `(1 - c) 2^{w_r}` and
`s 2^{w_r}` are at most `(ε / 2) u(|x|)` at `u(|x|) = 2^{2 t_r (w_r + a_tot) - (a_tot + 1) - h_r}`,
running the strict PPT estimator `classicalTHSEstimator V` at doubled precision `2 * precDen + 1`
produces a genuine Definition-5 additive-error approximation to `V.sharpBQPInterval c s` with
probability at least `3 / 4`. -/
theorem theorem3_classical_additive_approx (V : UniformTHSVerifierFamily) {c s : ℕ → ℚ}
    (hgap : HasInversePolyGap c s) (x : List Bool) (hT : 1 ≤ V.gateCount x.length)
    (precDen : ℕ)
    (hbias_c : (1 - (c x.length : ℝ)) * (2 : ℝ) ^ (V.witnessLength x.length) ≤
      (1 / (2 * ((precDen : ℝ) + 1))) *
        ((2 : ℝ) ^ (thsPathBits V x.length) / (2 : ℝ) ^ (V.hadamardCount x.length)))
    (hbias_s : (s x.length : ℝ) * (2 : ℝ) ^ (V.witnessLength x.length) ≤
      (1 / (2 * ((precDen : ℝ) + 1))) *
        ((2 : ℝ) ^ (thsPathBits V x.length) / (2 : ℝ) ^ (V.hadamardCount x.length)))
    (hscale : (1 / 2 : ℝ) ≤ (1 / ((precDen : ℝ) + 1)) *
      ((2 : ℝ) ^ (thsPathBits V x.length) / (2 : ℝ) ^ (V.hadamardCount x.length))) :
    let u : ℕ → ℝ := fun n =>
      (2 : ℝ) ^ (thsPathBits V n) / (2 : ℝ) ^ (V.hadamardCount n)
    let ε : ℝ := 1 / ((precDen : ℝ) + 1)
    (3 / 4 : ℝ) ≤
      ((ProbComp.eval (classicalTHSEstimator V (x, 2 * precDen + 1))).toOuterMeasure
        {est : ℚ | IsAdditiveApprox (V.sharpBQPInterval c s) u ε x est}).toReal := by
  intro u ε
  have hc1 : (c x.length : ℝ) ≤ 1 := by exact_mod_cast hgap.le_one_c x.length
  have hs0 : 0 ≤ (s x.length : ℝ) := by exact_mod_cast hgap.nonneg_s x.length
  have hmain := theorem3_classical_trace_approx V c s x hT hc1 hs0 (2 * precDen + 1)
  have hε2 : (1 : ℝ) / (((2 * precDen + 1 : ℕ) : ℝ) + 1) = 1 / (2 * ((precDen : ℝ) + 1)) := by
    push_cast; ring
  have hsub :
      {est : ℚ |
        |(est : ℝ) - RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x))| ≤
          (1 / (((2 * precDen + 1 : ℕ) : ℝ) + 1)) * u x.length ∧
        (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length) : ℝ) -
          (1 - (c x.length : ℝ)) * (2 : ℝ) ^ (V.witnessLength x.length) -
            (1 / (((2 * precDen + 1 : ℕ) : ℝ) + 1)) * u x.length ≤ (est : ℝ) ∧
        (est : ℝ) ≤
          (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length)
            : ℝ) +
            (s x.length : ℝ) * (2 : ℝ) ^ (V.witnessLength x.length) +
              (1 / (((2 * precDen + 1 : ℕ) : ℝ) + 1)) * u x.length} ⊆
      {est : ℚ | IsAdditiveApprox (V.sharpBQPInterval c s) u ε x est} := by
    intro est ⟨_, hlo, hhi⟩
    change IsAdditiveApprox (V.sharpBQPInterval c s) u ε x est
    rw [isAdditiveApprox_iff]
    rw [hε2] at hlo hhi
    set nc := countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length)
    set ns := countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length)
    have hnc_le_ns : nc ≤ ns :=
      countEigenvaluesGe_anti (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
        (by exact_mod_cast le_of_lt (hgap.lt x.length))
    have hsplit_eps : ε * u x.length =
        (1 / (2 * ((precDen : ℝ) + 1))) * u x.length +
          (1 / (2 * ((precDen : ℝ) + 1))) * u x.length := by
      dsimp only [ε]
      have hne : ((precDen : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hlo' : (nc : ℝ) - ε * u x.length ≤ (est : ℝ) := by
      dsimp only [u] at hlo hsplit_eps ⊢
      linarith
    have hhi' : (est : ℝ) ≤ (ns : ℝ) + ε * u x.length := by
      dsimp only [u] at hhi hsplit_eps ⊢
      linarith
    obtain ⟨y, hy, hyabs⟩ := exists_mem_Icc_abs_sub_le hnc_le_ns hscale hlo' hhi'
    exact ⟨y, (V.mem_sharpBQPInterval).mpr hy, hyabs⟩
  have hne_top : (ProbComp.eval (classicalTHSEstimator V (x, 2 * precDen + 1))).toOuterMeasure
      {est : ℚ | IsAdditiveApprox (V.sharpBQPInterval c s) u ε x est} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      ((ProbComp.eval _).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        (by simp [PMF.toOuterMeasure_apply])
  exact hmain.trans
    (ENNReal.toReal_mono hne_top ((ProbComp.eval _).toOuterMeasure.mono hsub))

end ClassicalEstimator

/-! ### Part 3: Compiling counterexamples for `## Formalization Notes` -/

section Counterexamples

/-- **Counterexample 1 (`main.tex:220` & `392`, depth vs. gate count)**:
a parallel Hadamard layer `H^{⊗ 2}` on `2` qubits has circuit depth `1` while using `h = 2`
Hadamard gates, refuting the literal claim that `h ≤ T` when `T` denotes circuit depth rather than
circuit size (gate count). -/
theorem theorem3_depth_counterexample :
    ∃ (depth h : ℕ), depth = 1 ∧ h = 2 ∧ ¬ (h ≤ depth) :=
  ⟨1, 2, rfl, rfl, by omega⟩

/-- **Counterexample 2 (`main.tex:392`, non-inverse-polynomial bias factor)**:
for `T = 1`, `h = 1`, `w = 1`, `a = 0`, the path bit-length is `N* = 2 · 1 · (1 + 0) - (0 + 1) = 1`,
so the exponent in `main.tex:390-392` is `w - N* + h = 1 > 0` (`2^{w - N* + h} = 2`), giving
`(1 - c) · 2^{w - N* + h} = 2 (1 - c)` (which is `Ω(1)`, not inverse-polynomial, whenever
`c = 2 / 3`). -/
theorem theorem3_line392_counterexample :
    let T : ℕ := 1
    let h : ℕ := 1
    let w : ℕ := 1
    let a : ℕ := 0
    let Nstar : ℕ := 2 * T * (w + a) - (a + 1)
    let c : ℝ := 2 / 3
    h ≤ T ∧ Nstar = 1 ∧ ((w : ℤ) - (Nstar : ℤ) + (h : ℤ)) = 1 ∧
      (1 - c) * (2 : ℝ) ^ ((w : ℤ) - (Nstar : ℤ) + (h : ℤ)) = 2 / 3 := by
  norm_num

/-- **Counterexample 3 (`main.tex:220, 380`, degenerate `w = a = 0` regime)**:
when `w = 0` and `a = 0`, the formula `2 T (w + a) - (a + 1) - h` evaluates (over `ℤ`) to
`-1 - h < 0`, so `2^{2 T (w + a) - (a + 1) - h} ≤ 1 / 2`. -/
theorem theorem3_zero_witness_ancilla_counterexample (T h : ℕ) :
    let w : ℕ := 0
    let a : ℕ := 0
    (2 : ℝ) ^ ((2 * T * (w + a) : ℤ) - ((a : ℤ) + 1) - (h : ℤ)) ≤ 1 / 2 := by
  dsimp only
  have hexp : (2 * (T : ℤ) * ((0 : ℤ) + (0 : ℤ)) - ((0 : ℤ) + 1) - (h : ℤ)) ≤ -1 := by omega
  calc (2 : ℝ) ^ (2 * (T : ℤ) * ((0 : ℤ) + (0 : ℤ)) - ((0 : ℤ) + 1) - (h : ℤ))
      ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
    _ = 1 / 2 := by norm_num

end Counterexamples

end Papers.arxiv_2411_02602
