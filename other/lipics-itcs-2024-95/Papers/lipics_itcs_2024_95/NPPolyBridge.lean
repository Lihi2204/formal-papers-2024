/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Tzameret, Lu-Ming Zhang, "Stretching
   Demi-Bits and Nondeterministic-Secure Pseudorandomness", lipics-itcs-2024-95, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import Papers.lipics_itcs_2024_95.Defs
public import Papers.lipics_itcs_2024_95.DemiBitStretch
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `NP/poly`, Hitting Set Generators, and Uniform Polytime Stretch (Section 4.1)

This module formalizes the Section 4.1 equivalence between `NP/poly` languages, polynomial-size
nondeterministic circuits, hitting set generators against `NP/poly`, and super-polynomial
demi-bits, together with the uniform polynomial-time specialization of Algorithm 24 at
`c = 1 / 2`.

## Main definitions

* `IsNondetCircuitLang`: languages decided by polynomial-size `NondetCircuit` families.
* `IsHSGAgainstNPPoly`: hitting set generators against `NP/poly`.
* `ceilSqrtNat`, `stretchBlockCountHalf`: discrete square-root stretch count `max 1 ⌈N^{1/2}⌉`.
* `demiStretchHalfEval`: explicit discrete square-root stretching evaluation map.

## Main results

* `mem_NPPoly_iff_isNondetCircuitLang`: `(L : Set (List Bool)) ∈ NPPoly encBits` iff
  `IsNondetCircuitLang L`.
* `proposition26_hsg_iff_demiBit` and `proposition26_exists_hsg_iff_exists_demiBit`:
  Proposition 26 (`[26]`), equating hitting set generators against `NP/poly` with
  super-polynomial demi-bits.
* `stretchBlockCount_half`: `stretchBlockCount (1 / 2) N` matches `stretchBlockCountHalf N`.
* `polynomiallyBounded_complexity_of_isUniformPolyTimeGenerator`: uniform polynomial-time
  generators have polynomially bounded circuit complexity.
* `isUniformPolyTimeGenerator_demiStretchHalfEval`: uniform polynomial-time computability of
  `demiStretchHalfEval b`.
* `isSuperPolyDemiBit_demiStretchHalf`, `isHSGAgainstNPPoly_demiStretchHalf`: uniform
  polynomial-time stretching preserves super-polynomial demi-hardness and the HSG property
  against `NP/poly`.
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Filter

/-! ### `NP/poly` and polynomial-size nondeterministic circuits -/

/-- A language `L : Language Bool` is decided by polynomial-size nondeterministic circuits if
there is a family `D n : NondetCircuit n` of polynomially bounded size such that `x ∈ L` iff
`D x.length` accepts `x`. -/
@[expose] def IsNondetCircuitLang (L : Language Bool) : Prop :=
  ∃ (D : ∀ n, NondetCircuit n), PolynomiallyBounded (fun n => (D n).size) ∧
    ∀ x : List Bool, x ∈ L ↔ (D x.length).accepts (fun i => x[i]) = true

private theorem polynomiallyBounded_comp_poly {t f : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hf : PolynomiallyBounded f) : PolynomiallyBounded (fun n => t (f n)) :=
  ht.comp hf

private def advFrameWiring (a : List Bool) (n P : ℕ)
    (j : Fin ((frame a).length + n + P)) : Fin (n + P) ⊕ Bool :=
  if h1 : j.val < (frame a).length then
    .inr (frame a)[j.val]
  else if h2 : j.val < (frame a).length + n then
    .inl (Fin.castAdd P ⟨j.val - (frame a).length, by omega⟩)
  else
    .inl (Fin.natAdd n ⟨j.val - ((frame a).length + n), by have := j.isLt; omega⟩)

private theorem ofFn_substitute_advFrameWiring (a : List Bool) {n P : ℕ} (x : BitString n)
    (r : BitString P) :
    List.ofFn (substitute (advFrameWiring a n P) (Fin.append x r)) =
      frame a ++ List.ofFn x ++ List.ofFn r := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_ofFn]
  have hlen_app : (frame a ++ List.ofFn x).length = (frame a).length + n := by
    rw [List.length_append, List.length_ofFn]
  by_cases hj1 : j < (frame a).length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
    dsimp only [substitute, advFrameWiring]
    rw [dite_eq_left_of_eq_true (eq_true hj1)]
    rfl
  · by_cases hj2 : j < (frame a).length + n
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      dsimp only [substitute, advFrameWiring]
      rw [dite_eq_right_of_eq_false (eq_false hj1), dite_eq_left_of_eq_true (eq_true hj2)]
      simp only [Sum.elim_inl, Fin.append_left, List.getElem_ofFn, length_frame]
    · rw [List.getElem_append_right (by omega)]
      dsimp only [substitute, advFrameWiring]
      rw [dite_eq_right_of_eq_false (eq_false hj1), dite_eq_right_of_eq_false (eq_false hj2)]
      simp only [Sum.elim_inl, Fin.append_right, List.getElem_ofFn, hlen_app, length_frame]

private theorem mem_NPPoly_to_isNondetCircuitLang {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ NPPoly encBits) : IsNondetCircuitLang L := by
  obtain ⟨adv, hadv, B, hB, hLB⟩ := hL
  obtain ⟨p, V, hV, hBV⟩ := Complexity.mem_NP.mp hB
  obtain ⟨t, s, ht, -, htm⟩ := hV
  obtain ⟨M, C, hM, hC⟩ := exists_complexity_slice_le_of_computableInTime htm
  let wLen : ℕ → ℕ := fun n => p.eval (2 * (adv n).length + 1 + n)
  let midLen : ℕ → ℕ := fun n => (frame (adv n)).length + n
  let fullLen : ℕ → ℕ := fun n => 2 * midLen n + 1 + wLen n
  let Vn : ∀ n, BooleanFunction (n + wLen n) := fun n z =>
    M.slice (fullLen n)
      (substitute (frameWiring (midLen n) (wLen n))
        (substitute (advFrameWiring (adv n) n (wLen n)) z))
  let D : ∀ n, NondetCircuit n := fun n => NondetCircuit.ofVerifier (Vn n)
  have hVn_iff (n : ℕ) (x : BitString n) (r : BitString (wLen n)) :
      Vn n (Fin.append x r) = true ↔
        V ((adv n, List.ofFn x), List.ofFn r) = true := by
    have h1 :
        List.ofFn (substitute (frameWiring (midLen n) (wLen n))
          (substitute (advFrameWiring (adv n) n (wLen n)) (Fin.append x r))) =
          frame (frame (adv n) ++ List.ofFn x) ++ List.ofFn r := by
      let y : BitString (midLen n) := fun i =>
        (frame (adv n) ++ List.ofFn x)[i.val]'(by
          simp only [List.length_append, List.length_ofFn, midLen]; exact i.isLt)
      have hy : List.ofFn y = frame (adv n) ++ List.ofFn x := by
        refine List.ext_getElem (by simp [midLen]) fun j hj₁ hj₂ => ?_
        simp [y]
      have hsub : substitute (advFrameWiring (adv n) n (wLen n)) (Fin.append x r) =
          Fin.append y r := by
        apply List.ofFn_injective
        rw [ofFn_substitute_advFrameWiring, List.ofFn_fin_append, hy, List.append_assoc]
      rw [hsub, ofFn_substitute_frameWiring, hy]
    rw [show Vn n (Fin.append x r) = true ↔ _ from Language.slice_eq_true_iff, h1]
    have henc :
        encPair (encPair encBits encBits) encBits ((adv n, List.ofFn x), List.ofFn r) =
          frame (frame (adv n) ++ List.ofFn x) ++ List.ofFn r := by
      simp [encPair_apply, encBits_apply]
    rw [← henc, ← hM]
  refine ⟨D, ?_, ?_⟩
  · have h_adv_len : PolynomiallyBounded (fun n => (adv n).length) := hadv
    have h_mid : PolynomiallyBounded midLen := by
      dsimp only [midLen]
      simp_rw [length_frame]
      fun_prop
    have h_w : PolynomiallyBounded wLen :=
      (PolynomiallyBounded.polynomial_eval p).comp (by fun_prop)
    have h_full : PolynomiallyBounded fullLen := by
      dsimp only [fullLen]
      fun_prop
    have : PolynomiallyBounded (fun n => t (fullLen n)) :=
      polynomiallyBounded_comp_poly ht h_full
    have h_bound : PolynomiallyBounded
        (fun n => n + wLen n + (C * (fullLen n + t (fullLen n) + 1) ^ 2 + 4)) := by
      fun_prop
    refine h_bound.mono_of_le fun n => ?_
    rw [NondetCircuit.ofVerifier_size]
    have hsub1 : complexity interpretation (single (Vn n)) ≤
        complexity interpretation
          (single fun u : BitString (midLen n + wLen n) =>
            M.slice (fullLen n) (substitute (frameWiring (midLen n) (wLen n)) u)) + 2 := by
      simpa [Vn, Nat.add_assoc] using complexity_substitute_le
        (advFrameWiring (adv n) n (wLen n))
        (fun u : BitString (midLen n + wLen n) =>
          M.slice (fullLen n) (substitute (frameWiring (midLen n) (wLen n)) u))
    have hsub2 : complexity interpretation
          (single fun u : BitString (midLen n + wLen n) =>
            M.slice (fullLen n) (substitute (frameWiring (midLen n) (wLen n)) u)) ≤
        complexity interpretation (single (M.slice (fullLen n))) + 2 :=
      complexity_substitute_le (frameWiring (midLen n) (wLen n)) (M.slice (fullLen n))
    have hslice := hC (fullLen n)
    have hcomp_le : complexity interpretation (single (Vn n)) ≤
        C * (fullLen n + t (fullLen n) + 1) ^ 2 + 4 :=
      hsub1.trans (Nat.add_le_add_right (hsub2.trans (Nat.add_le_add_right hslice 2)) 2)
    exact Nat.add_le_add_left hcomp_le (n + wLen n)
  · intro x
    have hx_fn : List.ofFn (fun i : Fin x.length => x[i]) = x := List.ofFn_getElem
    have hLx : x ∈ L ↔ (adv (encBits x).length, x) ∈ B := hLB x
    rw [hLx, hBV (adv (encBits x).length, x)]
    simp only [encBits_apply, encPair_apply, List.length_append, length_frame]
    rw [NondetCircuit.ofVerifier_accepts, existsGuess, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hVw⟩
      let r : BitString (wLen x.length) := fun i => w[i.val]'(by dsimp only [wLen]; omega)
      refine ⟨r, ?_⟩
      rw [hVn_iff]
      have hr : List.ofFn r = w := by
        refine List.ext_getElem (by simp [hw, wLen]) fun j _ _ => by simp [r]
      rwa [hx_fn, hr]
    · rintro ⟨r, hr⟩
      rw [hVn_iff, hx_fn] at hr
      exact ⟨List.ofFn r, by simp [wLen], hr⟩

private theorem isNondetCircuitLang_to_mem_NPPoly {L : Language Bool}
    (hL : IsNondetCircuitLang L) : (L : Set (List Bool)) ∈ NPPoly encBits := by
  obtain ⟨D, hsize, hD⟩ := hL
  obtain ⟨C, d, hcd⟩ := polynomiallyBounded_iff_le.mp hsize
  let P : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ d
  have hP (n : ℕ) : (D n).size ≤ P.eval n := by
    simpa [P] using hcd n
  let adv : ℕ → List Bool := fun n =>
    unaryField (P.eval n) (D n).witnessLen ++
      certificate (n + (D n).witnessLen) (P.eval n)
        (D n).circuit.code.1 ((D n).circuit.outputs 0).toNat
  let wLenFn : List Bool → ℕ → ℕ := fun u n => (u.take (P.eval n)).count true
  let V : (List Bool × List Bool) × List Bool → Bool := fun p =>
    let u := p.1.1
    let x := p.1.2
    let r := p.2
    let n := x.length
    let w := wLenFn u n
    let dec := readCertificate (n + w) (P.eval n) (u.drop (P.eval n))
    evalOutput (x ++ r.take w) dec.1 dec.2
  have hV_poly :
      ComputableInPolyTime V (encPair (encPair encBits encBits) encBits) encBool := by
    let encIn := encPair (encPair encBits encBits) encBits
    have hu : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1)
        encIn encBits := (fst encBits encBits).comp (fst (encPair encBits encBits) encBits)
    have hx : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2)
        encIn encBits := (snd encBits encBits).comp (fst (encPair encBits encBits) encBits)
    have hr : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.2)
        encIn encBits := snd (encPair encBits encBits) encBits
    have hn : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2.length)
        encIn encUnary := length_bits.comp hx
    have hPn : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => P.eval p.1.2.length) encIn encUnary :=
      (unary_eval P).comp hn
    have hw : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => wLenFn p.1.1 p.1.2.length)
        encIn encUnary :=
      bitsCountWithInput (bitsTakeWithInput hu hPn) (const true)
    have hdec : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          readCertificate (p.1.2.length + wLenFn p.1.1 p.1.2.length) (P.eval p.1.2.length)
            (p.1.1.drop (P.eval p.1.2.length)))
        encIn (encPair (encList encGate) encNat) :=
      computableInPolyTime_readCertificate (unary_add' hn hw) hPn (bitsDropWithInput hu hPn)
    have hinput : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          p.1.2 ++ p.2.take (wLenFn p.1.1 p.1.2.length))
        encIn encBits :=
      bitsAppend hx (bitsTakeWithInput hr hw)
    exact computableInPolyTime_evalOutput hinput hdec.fst' hdec.snd'
  let B : Set (List Bool × List Bool) :=
    {q | ∃ r : List Bool, r.length = P.eval (encPair encBits encBits q).length ∧ V (q, r) = true}
  have hB : B ∈ NP (encPair encBits encBits) :=
    Complexity.mem_NP.mpr ⟨P, V, hV_poly, fun _ => Iff.rfl⟩
  refine ⟨adv, ?_, B, hB, ?_⟩
  · have h_len (n : ℕ) : (adv n).length ≤ P.eval n + 3 * (n + P.eval n + P.eval n + 1) ^ 2 := by
      have hw_le : (D n).witnessLen ≤ P.eval n := (D n).witnessLen_le_size.trans (hP n)
      have hc_le : (D n).circuit.size ≤ P.eval n := (D n).circuit_size_le_size.trans (hP n)
      rw [show (adv n).length =
          (unaryField (P.eval n) (D n).witnessLen).length +
            (certificate (n + (D n).witnessLen) (P.eval n) (D n).circuit.code.1
              ((D n).circuit.outputs 0).toNat).length from List.length_append]
      rw [length_unaryField _ _ hw_le, length_certificate_code _ hc_le]
      have hcert1 : certLength (n + (D n).witnessLen) (P.eval n) ≤
          certLength (n + P.eval n) (P.eval n) :=
        certLength_mono_left (Nat.add_le_add_left hw_le n) (P.eval n)
      have hcert2 := certLength_le_three_mul_sq (n + P.eval n) (P.eval n)
      omega
    have hpoly_bound : PolynomiallyBounded
        (fun n => P.eval n + 3 * (n + P.eval n + P.eval n + 1) ^ 2) := by
      fun_prop
    exact hpoly_bound.mono_of_le h_len
  · intro x
    set n := x.length
    have hw_le : (D n).witnessLen ≤ P.eval n := (D n).witnessLen_le_size.trans (hP n)
    have hc_le : (D n).circuit.size ≤ P.eval n := (D n).circuit_size_le_size.trans (hP n)
    have huf_len : (unaryField (P.eval n) (D n).witnessLen).length = P.eval n :=
      length_unaryField _ _ hw_le
    have hw_adv : wLenFn (adv n) n = (D n).witnessLen := by
      simp only [wLenFn, adv, List.take_left' huf_len, count_unaryField]
    have hdrop_adv : (adv n).drop (P.eval n) =
        certificate (n + (D n).witnessLen) (P.eval n)
          (D n).circuit.code.1 ((D n).circuit.outputs 0).toNat := by
      simp only [adv, List.drop_left' huf_len]
    have hdec_adv :
        readCertificate (n + wLenFn (adv n) n) (P.eval n) ((adv n).drop (P.eval n)) =
          ((D n).circuit.code.1, ((D n).circuit.outputs 0).toNat) := by
      rw [hw_adv, hdrop_adv]
      simpa using readCertificate_certificate_code_append (D n).circuit hc_le []
    have hlen_le_P : (D n).witnessLen ≤ P.eval (encPair encBits encBits (adv n, x)).length := by
      have hx_le : n ≤ (encPair encBits encBits (adv n, x)).length := by
        simp only [encPair_apply, encBits_apply, List.length_append, length_frame, n]
        omega
      exact hw_le.trans (P.eval_mono hx_le)
    refine (hD x).trans ?_
    rw [NondetCircuit.accepts_eq_true_iff]
    simp only [encBits_apply]
    change (∃ r0 : BitString (D n).witnessLen,
        (D n).circuit.eval interpretation (Fin.append (fun i => x[i]) r0) 0 = true) ↔
      (adv n, x) ∈ B
    constructor
    · rintro ⟨r0, hr0⟩
      let m := P.eval (encPair encBits encBits (adv n, x)).length
      let r : List Bool := List.ofFn r0 ++ List.replicate (m - (D n).witnessLen) false
      have hr_len : r.length = m := by
        simp only [r, List.length_append, List.length_ofFn, List.length_replicate]
        omega
      refine ⟨r, hr_len, ?_⟩
      change evalOutput (x ++ r.take (wLenFn (adv n) n))
        (readCertificate (n + wLenFn (adv n) n) (P.eval n) ((adv n).drop (P.eval n))).1
        (readCertificate (n + wLenFn (adv n) n) (P.eval n) ((adv n).drop (P.eval n))).2 = true
      rw [hdec_adv, hw_adv]
      have htake : r.take (D n).witnessLen = List.ofFn r0 := by
        simp [r, List.take_left' (by simp : (List.ofFn r0).length = (D n).witnessLen)]
      rw [htake, show x = List.ofFn (fun i : Fin n => x[i]) from List.ofFn_getElem.symm,
        ← List.ofFn_fin_append, ← Circuit.eval_eq_evalOutput]
      exact hr0
    · rintro ⟨r, hr_len, hVr⟩
      change evalOutput (x ++ r.take (wLenFn (adv n) n))
        (readCertificate (n + wLenFn (adv n) n) (P.eval n) ((adv n).drop (P.eval n))).1
        (readCertificate (n + wLenFn (adv n) n) (P.eval n) ((adv n).drop (P.eval n))).2 =
          true at hVr
      rw [hdec_adv, hw_adv] at hVr
      have hr_ge : (D n).witnessLen ≤ r.length := hr_len ▸ hlen_le_P
      let r0 : BitString (D n).witnessLen := fun i => r[i.val]'(by omega)
      refine ⟨r0, ?_⟩
      have htake : r.take (D n).witnessLen = List.ofFn r0 := by
        refine List.ext_getElem (by simp [List.length_take, hr_ge]) fun j hj₁ hj₂ => ?_
        simp [r0]
      rw [htake, show x = List.ofFn (fun i : Fin n => x[i]) from List.ofFn_getElem.symm,
        ← List.ofFn_fin_append, ← Circuit.eval_eq_evalOutput] at hVr
      exact hVr

/-- Equivalence between `NP/poly` on bit strings and polynomial-size nondeterministic circuits
(Section 4.1). -/
theorem mem_NPPoly_iff_isNondetCircuitLang {L : Language Bool} :
    (L : Set (List Bool)) ∈ NPPoly encBits ↔ IsNondetCircuitLang L :=
  ⟨mem_NPPoly_to_isNondetCircuitLang, isNondetCircuitLang_to_mem_NPPoly⟩

/-! ### Hitting set generators and Proposition 26 -/

/-- A family `g_n : {0, 1}^n → {0, 1}^{l n}` is a hitting set generator (HSG) against `NP/poly`
if for every `A ∈ NP/poly` and every `k`, for all sufficiently large `n`, whenever `A` has
density at least `2^{l n} / (l n + 1)^k` on `{0, 1}^{l n}`, the image of `g n` intersects `A`
(Section 4.1). -/
@[expose] def IsHSGAgainstNPPoly {l : ℕ → ℕ} (g : ∀ n, BitString n → BitString (l n)) : Prop :=
  ∀ A ∈ NPPoly encBits, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ((@Finset.filter (BitString (l n)) (fun y => List.ofFn y ∈ A) (Classical.decPred _)
        Finset.univ).card : ℝ) ≥ (2 : ℝ) ^ (l n) / (((l n : ℝ) + 1) ^ k) →
    ∃ x : BitString n, List.ofFn (g n x) ∈ A

private theorem accepts_congr_of_eq {D : ∀ m, NondetCircuit m} {A : Language Bool}
    (hD : ∀ w : List Bool, w ∈ A ↔ (D w.length).accepts (fun i => w[i]) = true)
    {m : ℕ} (y : BitString m) :
    List.ofFn y ∈ A ↔ (D m).accepts y = true := by
  rw [hD (List.ofFn y)]
  have aux : ∀ (k : ℕ) (hk : k = m) (v : BitString k),
      (∀ i : Fin k, v i = y (Fin.cast hk i)) →
      ((D k).accepts v = true ↔ (D m).accepts y = true) := by
    rintro k rfl v hv
    have hfun : v = y := funext hv
    rw [hfun]
  exact aux (List.ofFn y).length List.length_ofFn (fun i => (List.ofFn y)[i]) fun i => by
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    rfl

private noncomputable def constFalseNondetCircuit (M : ℕ) : NondetCircuit M :=
  NondetCircuit.ofVerifier (fun _ : BitString (M + 0) => false)

private theorem constFalseNondetCircuit_size (M : ℕ) :
    (constFalseNondetCircuit M).size ≤ M + 1 := by
  have hcomp : complexity interpretation (single fun _ : BitString (M + 0) => false) ≤ 1 :=
    (Synthesis.of_forall_eq_const (s := inputs (M + 0)) false fun _ => rfl).complexity_le
  rw [constFalseNondetCircuit, NondetCircuit.ofVerifier_size]
  omega

private theorem cast_nondetCircuit_breaksDemi {n M1 M2 s : ℕ} (hM : M1 = M2)
    {g : BitString n → BitString M1} (hbr : BreaksDemi g s) :
    ∃ D : NondetCircuit M2, D.size ≤ s ∧ uniformProb D.accepts ≥ (1 : ℝ) / s ∧
      ∀ x : BitString n, D.accepts (g x ∘ Fin.cast hM.symm) = false := by
  subst hM
  obtain ⟨_, D, hsize, hacc, hzero⟩ := hbr
  refine ⟨D, hsize, hacc, ?_⟩
  rw [uniformProb_eq_zero_iff] at hzero
  exact fun x => by simpa using hzero x

private theorem nondetCircuit_accepts_cast {M₁ M₂ : ℕ} (hM : M₁ = M₂)
    (C : ∀ m, NondetCircuit m) (y : BitString M₁) :
    (C M₁).accepts y = (C M₂).accepts (y ∘ Fin.cast hM.symm) := by
  subst hM
  rfl

/-- **Proposition 26 (`[26]`)**: for any strictly stretching length function `l`, `g` is a hitting
set generator against `NP/poly` if and only if `g` is a super-polynomial demi-bit against
`NP/poly`. -/
theorem proposition26_hsg_iff_demiBit {l : ℕ → ℕ} (hl : ∀ n, n < l n)
    (g : ∀ n, BitString n → BitString (l n)) :
    IsHSGAgainstNPPoly g ↔ IsSuperPolyDemiBit g := by
  classical
  constructor
  · intro hHSG
    by_contra hnot
    change ¬ (∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ (l n + 1) ^ k →
      ¬ BreaksDemi (g n) s) at hnot
    push Not at hnot
    obtain ⟨k, hfreq⟩ := hnot
    let Bad : ℕ → Prop := fun n => ∃ s ≤ (l n + 1) ^ k, BreaksDemi (g n) s
    have hfreqBad : ∃ᶠ n : ℕ in atTop, Bad n := hfreq
    let chosenCircuit : ∀ M, (∃ n, l n = M ∧ Bad n) → NondetCircuit M := fun M h =>
      let hn₀ := Classical.choose_spec h
      let hs₀ := Classical.choose_spec hn₀.2
      Classical.choose (cast_nondetCircuit_breaksDemi hn₀.1 hs₀.2)
    let C : ∀ M : ℕ, NondetCircuit M := fun M =>
      if h : ∃ n, l n = M ∧ Bad n then chosenCircuit M h else constFalseNondetCircuit M
    let A : Language Bool := {w : List Bool | (C w.length).accepts (fun i => w[i]) = true}
    have hC_poly : PolynomiallyBounded (fun M => (C M).size) := by
      refine PolynomiallyBounded.mono_of_le (g := fun M => (M + 1) ^ max k 1) (by fun_prop)
        fun M => ?_
      dsimp only [C]
      split_ifs with h
      · have hn₀ := Classical.choose_spec h
        have hs₀ := Classical.choose_spec hn₀.2
        have hD := Classical.choose_spec (cast_nondetCircuit_breaksDemi hn₀.1 hs₀.2)
        have hle1 : Classical.choose hn₀.2 ≤ (M + 1) ^ k := by simpa [hn₀.1] using hs₀.1
        exact hD.1.trans (hle1.trans (Nat.pow_le_pow_right (by omega) (le_max_left k 1)))
      · have hle := constFalseNondetCircuit_size M
        have h1 : M + 1 ≤ (M + 1) ^ max k 1 := Nat.le_self_pow (by omega) (M + 1)
        exact hle.trans h1
    have hA_NPPoly : (A : Set (List Bool)) ∈ NPPoly encBits :=
      mem_NPPoly_iff_isNondetCircuitLang.mpr ⟨C, hC_poly, fun _ => Iff.rfl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hHSG A hA_NPPoly k)
    let Bnd : ℕ := (Finset.range N).sup l + 1
    obtain ⟨n₁, hn₁_ge, hn₁_bad⟩ := frequently_atTop.mp hfreqBad Bnd
    have hM_exists : ∃ n, l n = l n₁ ∧ Bad n := ⟨n₁, rfl, hn₁_bad⟩
    set n₀ := Classical.choose hM_exists
    have hn₀ : l n₀ = l n₁ ∧ Bad n₀ := Classical.choose_spec hM_exists
    have hn₀_ge : N ≤ n₀ := by
      by_contra hlt
      push Not at hlt
      have hmem : n₀ ∈ Finset.range N := Finset.mem_range.mpr hlt
      have hsup : l n₀ ≤ (Finset.range N).sup l := Finset.le_sup hmem
      have hl_lt : Bnd ≤ l n₁ := (by omega : Bnd ≤ n₁).trans (hl n₁).le
      omega
    have hC_eq : C (l n₁) = chosenCircuit (l n₁) hM_exists := by
      dsimp only [C]
      split_ifs
      rfl
    have hD := Classical.choose_spec (cast_nondetCircuit_breaksDemi hn₀.1
      (Classical.choose_spec hn₀.2).2)
    have hs₀ := Classical.choose_spec hn₀.2
    set s₀ := Classical.choose hn₀.2
    have hprob_dense : ((Finset.univ.filter fun y : BitString (l n₀) =>
        List.ofFn y ∈ A).card : ℝ) ≥ (2 : ℝ) ^ (l n₀) / (((l n₀ : ℝ) + 1) ^ k) := by
      have hfilt : (Finset.univ.filter fun y : BitString (l n₀) => List.ofFn y ∈ A) =
          Finset.univ.filter fun y : BitString (l n₀) => (C (l n₀)).accepts y = true := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact accepts_congr_of_eq (fun _ => Iff.rfl) y
      rw [hfilt]
      have hcast_prob : uniformProb (C (l n₀)).accepts =
          uniformProb (chosenCircuit (l n₁) hM_exists).accepts := by
        have hcongr : uniformProb (C (l n₀)).accepts = uniformProb (C (l n₁)).accepts := by
          have : ∀ m1 m2, m1 = m2 →
              uniformProb (C m1).accepts = uniformProb (C m2).accepts := by
            rintro m1 m2 rfl; rfl
          exact this (l n₀) (l n₁) hn₀.1
        rw [hcongr, hC_eq]
      have h1 : (1 : ℝ) / (((l n₀ : ℝ) + 1) ^ k) ≤ uniformProb (C (l n₀)).accepts := by
        rw [hcast_prob]
        have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀.2.1
        have hs₀_le : (s₀ : ℝ) ≤ ((l n₀ : ℝ) + 1) ^ k := by exact_mod_cast hs₀.1
        have hdiv : (1 : ℝ) / (((l n₀ : ℝ) + 1) ^ k) ≤ (1 : ℝ) / (s₀ : ℝ) :=
          one_div_le_one_div_of_le hs₀_pos hs₀_le
        exact hdiv.trans hD.2.1
      rw [uniformProb_eq_card_div] at h1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (l n₀) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1 h2pos.le
      rw [div_mul_cancel₀ _ h2pos.ne'] at hmul
      simpa [div_eq_mul_inv, mul_comm] using hmul
    obtain ⟨x, hx⟩ := hN n₀ hn₀_ge hprob_dense
    have hx_acc : (C (l n₀)).accepts (g n₀ x) = true :=
      (accepts_congr_of_eq (fun _ => Iff.rfl) (g n₀ x)).mp hx
    have hzero_x : (C (l n₀)).accepts (g n₀ x) = false := by
      rw [nondetCircuit_accepts_cast hn₀.1 C (g n₀ x), hC_eq]
      exact hD.2.2 x
    exact Bool.false_ne_true (hzero_x.symm.trans hx_acc)
  · intro hsp A hA k
    obtain ⟨D, hpoly, hD⟩ := mem_NPPoly_iff_isNondetCircuitLang.mp hA
    obtain ⟨C, d, hCd⟩ := polynomiallyBounded_iff_le.mp hpoly
    let K : ℕ := max k (C + d)
    filter_upwards [hsp K] with n hn hdense
    have hln_pos : 1 ≤ l n := (hl n).trans_le le_rfl |>.trans_le (Nat.le_refl _) |> fun h => by
      omega
    have h2_le : 2 ≤ l n + 1 := by omega
    have hC_le : C ≤ (l n + 1) ^ C :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2_le C)
    have hD_size : (D (l n)).size ≤ (l n + 1) ^ K := by
      calc (D (l n)).size ≤ C * (l n + 1) ^ d := hCd (l n)
        _ ≤ (l n + 1) ^ C * (l n + 1) ^ d := Nat.mul_le_mul_right _ hC_le
        _ = (l n + 1) ^ (C + d) := (pow_add _ _ _).symm
        _ ≤ (l n + 1) ^ K := Nat.pow_le_pow_right (by omega) (le_max_right k (C + d))
    let s : ℕ := (l n + 1) ^ K
    have hs_pos : 0 < s := Nat.pow_pos (by omega)
    have hnot_br : ¬ BreaksDemi (g n) s := hn s le_rfl
    by_contra hmiss
    push Not at hmiss
    have hacc : uniformProb (D (l n)).accepts ≥ (1 : ℝ) / s := by
      have hfilt : (Finset.univ.filter fun y : BitString (l n) => (D (l n)).accepts y = true) =
          Finset.univ.filter fun y : BitString (l n) => List.ofFn y ∈ A := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (accepts_congr_of_eq hD y).symm
      rw [uniformProb_eq_card_div, hfilt]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (l n) := by positivity
      have h1 : (1 : ℝ) / (((l n : ℝ) + 1) ^ k) ≤
          ((Finset.univ.filter fun y : BitString (l n) => List.ofFn y ∈ A).card : ℝ) /
            (2 : ℝ) ^ (l n) := by
        rw [le_div_iff₀ h2pos]
        simpa [div_eq_mul_inv, mul_comm] using hdense
      have h2 : (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / (((l n : ℝ) + 1) ^ k) := by
        have hk_pos : (0 : ℝ) < (((l n : ℝ) + 1) ^ k) := by positivity
        have hk_le : ((l n : ℝ) + 1) ^ k ≤ (s : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ l n + 1) (le_max_left k (C + d))
        exact one_div_le_one_div_of_le hk_pos hk_le
      exact h2.trans h1
    have hzero : uniformProb (fun x => (D (l n)).accepts (g n x)) = 0 := by
      rw [uniformProb_eq_zero_iff]
      intro x
      rw [← Bool.not_eq_true, ← accepts_congr_of_eq hD (g n x)]
      exact hmiss x
    exact hnot_br ⟨hs_pos, D (l n), hD_size, hacc, hzero⟩

/-- **Proposition 26 (`[26]`), existential class phrasing**: for any class predicate `𝒟` on
strictly stretching generators `BitString n → BitString (l n)`, a hitting set generator in `𝒟`
against `NP/poly` exists if and only if a super-polynomial demi-bit in `𝒟` exists. -/
theorem proposition26_exists_hsg_iff_exists_demiBit {l : ℕ → ℕ} (hl : ∀ n, n < l n)
    (𝒟 : (∀ n, BitString n → BitString (l n)) → Prop) :
    (∃ g, 𝒟 g ∧ IsHSGAgainstNPPoly g) ↔ (∃ g, 𝒟 g ∧ IsSuperPolyDemiBit g) :=
  exists_congr fun g => and_congr_right fun _ => proposition26_hsg_iff_demiBit hl g

/-! ### Uniform polynomial-time demi-bit stretch (`c = 1 / 2`) -/

/-- Discrete ceiling of `√N`: equal to `Nat.sqrt N` when `N` is a perfect square and
`Nat.sqrt N + 1` otherwise. -/
@[expose] def ceilSqrtNat (N : ℕ) : ℕ :=
  if Nat.sqrt N * Nat.sqrt N = N then Nat.sqrt N else Nat.sqrt N + 1

/-- Discrete stretch count `max 1 ⌈N^{1/2}⌉` used in uniform polynomial-time Algorithm 24. -/
@[expose] def stretchBlockCountHalf (N : ℕ) : ℕ :=
  max 1 (ceilSqrtNat N)

private theorem ceilSqrtNat_eq_ceil_rpow (N : ℕ) :
    ceilSqrtNat N = ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Nat.ceil_zero]
    simp [ceilSqrtNat]
  · set s := Nat.sqrt N
    have hs_le : s * s ≤ N := Nat.sqrt_le N
    have hlt_succ : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    have hrpow : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
    rw [hrpow]
    unfold ceilSqrtNat
    by_cases hsq : s * s = N
    · have hs_eq : Nat.sqrt N = s := rfl
      rw [hs_eq]
      simp only [hsq, ↓reduceIte]
      have hsq_r : (N : ℝ) = (s : ℝ) * (s : ℝ) := by exact_mod_cast hsq.symm
      rw [hsq_r, Real.sqrt_mul_self (Nat.cast_nonneg s), Nat.ceil_natCast]
    · have hs_eq : Nat.sqrt N = s := rfl
      rw [hs_eq]
      simp only [hsq, ↓reduceIte]
      have hss_lt : s * s < N := lt_of_le_of_ne hs_le hsq
      have h1 : (s : ℝ) < Real.sqrt N := by
        rw [Real.lt_sqrt (Nat.cast_nonneg s)]
        exact_mod_cast (by simpa [sq] using hss_lt)
      have h2 : Real.sqrt N < (s : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast (by simpa [sq] using hlt_succ)
      symm
      rw [Nat.ceil_eq_iff (by omega : s + 1 ≠ 0)]
      exact ⟨by push_cast; exact h1, by push_cast; exact h2.le⟩

/-- At `c = 1 / 2`, `stretchBlockCount (1 / 2) N` equals `stretchBlockCountHalf N`. -/
theorem stretchBlockCount_half (N : ℕ) :
    stretchBlockCount (1 / 2 : ℝ) N =
      max 1 (if Nat.sqrt N * Nat.sqrt N = N then Nat.sqrt N else Nat.sqrt N + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hle : stretchBlockCount (1 / 2 : ℝ) 0 ≤ 1 :=
      stretchBlockCount_le_succ (by norm_num) (by norm_num) 0
    have hge : 1 ≤ stretchBlockCount (1 / 2 : ℝ) 0 :=
      one_le_stretchBlockCount (1 / 2 : ℝ) 0
    have h0 :
        max 1 (if Nat.sqrt 0 * Nat.sqrt 0 = 0 then Nat.sqrt 0 else Nat.sqrt 0 + 1) = 1 := by
      simp
    omega
  · rw [stretchBlockCount_eq_ceil hN (by norm_num), ← ceilSqrtNat_eq_ceil_rpow]
    have hpos : 1 ≤ ceilSqrtNat N := by
      unfold ceilSqrtNat
      split_ifs with h
      · exact Nat.sqrt_pos.mpr hN
      · omega
    exact (max_eq_right hpos).symm

/-- `ceilSqrtNat` increases by at most `1` at each successor step. -/
theorem ceilSqrtNat_step (N : ℕ) :
    ceilSqrtNat N ≤ ceilSqrtNat (N + 1) ∧ ceilSqrtNat (N + 1) ≤ ceilSqrtNat N + 1 := by
  set s := Nat.sqrt N
  have hs_le : s * s ≤ N := Nat.sqrt_le N; have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have aux_lt (h : N + 1 < (s + 1) * (s + 1)) : Nat.sqrt (N + 1) = s :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using h)))
      (Nat.le_sqrt.mpr (by omega))
  by_cases hsq : s * s = N
  · have hcN : ceilSqrtNat N = s := by simp [ceilSqrtNat, s, hsq]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [ceilSqrtNat]
    · have hs_pos : 1 ≤ s := Nat.sqrt_pos.mpr hN
      have hsqrt1 := aux_lt (by nlinarith)
      have hsq1 : ¬ (Nat.sqrt (N + 1) * Nat.sqrt (N + 1) = N + 1) := by rw [hsqrt1]; omega
      have hcN1 : ceilSqrtNat (N + 1) = s + 1 := by
        dsimp only [ceilSqrtNat]; rw [ite_eq_right_iff.mpr fun h => absurd h hsq1, hsqrt1]
      omega
  · have hcN : ceilSqrtNat N = s + 1 := by simp [ceilSqrtNat, s, hsq]
    by_cases hN1 : N + 1 = (s + 1) * (s + 1)
    · have hsqrt1 : Nat.sqrt (N + 1) = s + 1 := by rw [hN1, Nat.sqrt_eq]
      have hsq1 : Nat.sqrt (N + 1) * Nat.sqrt (N + 1) = N + 1 := by rw [hsqrt1]; exact hN1.symm
      have hcN1 : ceilSqrtNat (N + 1) = s + 1 := by
        dsimp only [ceilSqrtNat]; rw [ite_eq_left_iff.mpr fun h => absurd hsq1 h, hsqrt1]
      omega
    · have hsqrt1 := aux_lt (by omega)
      have hsq1 : ¬ (Nat.sqrt (N + 1) * Nat.sqrt (N + 1) = N + 1) := by rw [hsqrt1]; omega
      have hcN1 : ceilSqrtNat (N + 1) = s + 1 := by
        dsimp only [ceilSqrtNat]; rw [ite_eq_right_iff.mpr fun h => absurd h hsq1, hsqrt1]
      omega

/-- `stretchBlockCountHalf` is nondecreasing and increases by at most `1` per step. -/
theorem stretchBlockCountHalf_step (N : ℕ) :
    stretchBlockCountHalf N ≤ stretchBlockCountHalf (N + 1) ∧
      stretchBlockCountHalf (N + 1) ≤ stretchBlockCountHalf N + 1 := by
  have ⟨h1, h2⟩ := ceilSqrtNat_step N; unfold stretchBlockCountHalf; omega

/-- `stretchBlockCountHalf N` is at least `1`. -/
theorem stretchBlockCountHalf_pos (N : ℕ) : 1 ≤ stretchBlockCountHalf N := le_max_left 1 _

/-- The square of `stretchBlockCountHalf N` is at least `N`. -/
theorem stretchBlockCountHalf_sq_ge (N : ℕ) :
    N ≤ stretchBlockCountHalf N * stretchBlockCountHalf N := by
  have hsq : N ≤ ceilSqrtNat N * ceilSqrtNat N := by
    dsimp only [ceilSqrtNat]; split_ifs with h
    · exact h.symm.le
    · exact (Nat.lt_succ_sqrt N).le
  exact hsq.trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))

/-- For `N ≥ 1`, `stretchBlockCountHalf N ≤ N`. -/
theorem stretchBlockCountHalf_le_self {N : ℕ} (hN : 1 ≤ N) :
    stretchBlockCountHalf N ≤ N := by
  unfold stretchBlockCountHalf ceilSqrtNat
  have hs_le : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  split_ifs with h
  · exact max_le hN hs_le
  · have hlt : Nat.sqrt N < N := by
      rcases eq_or_lt_of_le hs_le with heq | hlt
      · exfalso; apply h; have := Nat.sqrt_le N; rw [heq] at this; nlinarith
      · exact hlt
    omega

/-- Evaluation of `stretchBlockCountHalf` at a perfect square `n * n`. -/
theorem stretchBlockCountHalf_sq (n : ℕ) :
    stretchBlockCountHalf (n * n) = max 1 n := by
  simp [stretchBlockCountHalf, ceilSqrtNat, Nat.sqrt_eq]

/-- `stretchBlockCountHalf 0 = 1`. -/
@[simp] theorem stretchBlockCountHalf_zero : stretchBlockCountHalf 0 = 1 := by
  simp [stretchBlockCountHalf, ceilSqrtNat]

/-- `stretchBlockCountHalf 1 = 1`. -/
@[simp] theorem stretchBlockCountHalf_one : stretchBlockCountHalf 1 = 1 := by
  simp [stretchBlockCountHalf, ceilSqrtNat]

/-- Explicit discrete square-root stretch evaluation map (Algorithm 24 at `c = 1 / 2`), defined
by splitting `x : BitString N` into `m = stretchBlockCountHalf N` blocks of length `n = ⌊N / m⌋`
and a remainder suffix. -/
def demiStretchHalfEval (b : ∀ n, BitString n → BitString (n + 1)) (N : ℕ)
    (x : BitString N) : BitString (N + stretchBlockCountHalf N) :=
  let m := stretchBlockCountHalf N
  let n := N / m
  fun idx =>
    if h1 : idx.val < m * (n + 1) then
      have hn1 : 0 < n + 1 := Nat.succ_pos n
      have hi : idx.val / (n + 1) < m :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
      have hj : idx.val % (n + 1) < n + 1 := Nat.mod_lt _ hn1
      let chunk : BitString n := fun t =>
        x ⟨(idx.val / (n + 1)) * n + t.val, by
          have hmul1 : (idx.val / (n + 1)) * n + t.val < (idx.val / (n + 1) + 1) * n := by
            rw [add_mul, one_mul]; omega
          have hmul2 : (idx.val / (n + 1) + 1) * n ≤ m * n :=
            Nat.mul_le_mul_right n hi
          have hmn : m * n ≤ N := Nat.mul_div_le N m
          omega⟩
      b n chunk ⟨idx.val % (n + 1), hj⟩
    else
      x ⟨m * n + (idx.val - m * (n + 1)), by
        have hmul : m * (n + 1) = m * n + m := by rw [mul_add, mul_one]
        omega⟩

private theorem getElem_flatMap_range {α : Type*} (f : ℕ → List α) (m w : ℕ) (hw : 0 < w)
    (hlen : ∀ i < m, (f i).length = w) (idx : ℕ)
    (hidx : idx < ((List.range m).flatMap f).length) :
    ((List.range m).flatMap f)[idx] =
      (f (idx / w))[idx % w]'(by
        have hlen_tot : ((List.range m).flatMap f).length = m * w := by
          rw [List.length_flatMap, List.map_congr_left fun i hi =>
            hlen i (List.mem_range.mp hi), List.map_const', List.length_range, List.sum_replicate,
            smul_eq_mul]
        have hdiv : idx / w < m := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        rw [hlen _ hdiv]
        exact Nat.mod_lt _ hw) := by
  induction m generalizing idx with
  | zero => simp at hidx
  | succ m ih =>
    have hlen_m : ((List.range m).flatMap f).length = m * w := by
      rw [List.length_flatMap, List.map_congr_left fun i hi =>
        hlen i (Nat.lt_succ_of_lt (List.mem_range.mp hi)), List.map_const', List.length_range,
        List.sum_replicate, smul_eq_mul]
    have hsplit : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hidx' : idx < ((List.range m).flatMap f ++ f m).length := hsplit ▸ hidx
    by_cases hlt : idx < m * w
    · have aux : ((List.range (m + 1)).flatMap f)[idx] = ((List.range m).flatMap f)[idx]'(by
          omega) := by
        simp only [hsplit]
        exact List.getElem_append_left (by omega)
      rw [aux]
      exact ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi)) idx (by omega)
    · have hfm_len : (f m).length = w := hlen m (Nat.lt_succ_self m)
      have hlt_tot : idx < m * w + w := by
        simpa [List.length_append, hlen_m, hfm_len] using hidx'
      have hsub : idx - m * w < w := by omega
      have hidx_eq : idx = w * m + (idx - m * w) := by rw [Nat.mul_comm]; omega
      have hdiv : idx / w = m := by
        conv_lhs => rw [hidx_eq]
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hsub, add_zero]
      have hmod : idx % w = idx - m * w := by
        conv_lhs => rw [hidx_eq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
      have aux1 : ((List.range (m + 1)).flatMap f)[idx] =
          ((List.range m).flatMap f ++ f m)[idx]'hidx' := by
        simp only [hsplit]
      have aux2 : ((List.range m).flatMap f ++ f m)[idx]'hidx' =
          (f m)[idx - ((List.range m).flatMap f).length]'(by omega) :=
        List.getElem_append_right (by omega)
      have aux3 : (f m)[idx - ((List.range m).flatMap f).length]'(by omega) =
          (f m)[idx - m * w]'(by omega) := by
        congr 1
        rw [hlen_m]
      rw [aux1, aux2, aux3]
      simp only [hdiv, hmod]

private theorem getD_listEvalOfFamily {l : ℕ → ℕ}
    (g : ∀ n, BitString n → BitString (l n)) (x : List Bool) (j : ℕ) (hj : j < l x.length) :
    (listEvalOfFamily g x).getD j false =
      g x.length (fun i => x[i.val]) ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_listEvalOfFamily]; exact hj),
    Option.getD_some]
  exact getElem_listEvalOfFamily g x j hj

private theorem listEvalOfFamily_demiStretchHalfEval
    (b : ∀ n, BitString n → BitString (n + 1)) (x : List Bool) :
    listEvalOfFamily (demiStretchHalfEval b) x =
      ((List.range (stretchBlockCountHalf x.length)).flatMap fun i =>
        listEvalOfFamily b ((x.drop (i * (x.length / stretchBlockCountHalf x.length))).take
          (x.length / stretchBlockCountHalf x.length))) ++
      x.drop (stretchBlockCountHalf x.length * (x.length / stretchBlockCountHalf x.length)) := by
  set N := x.length
  set M := stretchBlockCountHalf N
  set n := N / M
  have hMn_le : M * n ≤ N := Nat.mul_div_le N M
  have hchunk_len : ∀ i < M, ((x.drop (i * n)).take n).length = n := fun i hi => by
    rw [List.length_take, List.length_drop]
    have hmul : (i + 1) * n ≤ M * n := Nat.mul_le_mul_right n hi
    rw [add_mul, one_mul] at hmul
    omega
  have hflat_len : ((List.range M).flatMap fun i =>
      listEvalOfFamily b ((x.drop (i * n)).take n)).length = M * (n + 1) := by
    rw [List.length_flatMap, List.map_congr_left fun i hi => ?_, List.map_const',
      List.length_range, List.sum_replicate, smul_eq_mul]
    rw [length_listEvalOfFamily, hchunk_len i (List.mem_range.mp hi)]
  refine List.ext_getElem (by
    rw [length_listEvalOfFamily, List.length_append, hflat_len, List.length_drop]
    change N + M = M * (n + 1) + (N - M * n)
    rw [mul_add, mul_one]
    omega) fun idx h₁ h₂ => ?_
  have h₁' : idx < N + M := by simpa [length_listEvalOfFamily] using h₁
  have h_lhs : (listEvalOfFamily (demiStretchHalfEval b) x)[idx] =
      demiStretchHalfEval b N (fun i => x[i.val]) ⟨idx, h₁'⟩ :=
    getElem_listEvalOfFamily (demiStretchHalfEval b) x idx h₁'
  rw [h_lhs]
  dsimp only [demiStretchHalfEval]
  by_cases hlt : idx < M * (n + 1)
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    rw [List.getElem_append_left (by omega)]
    rw [getElem_flatMap_range _ M (n + 1) (Nat.succ_pos n) (fun i hi => by
      rw [length_listEvalOfFamily, hchunk_len i hi]) idx (by omega)]
    set i := idx / (n + 1)
    set j := idx % (n + 1)
    have hi_lt : i < M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
    have hj_lt : j < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    have hci_len : ((x.drop (i * n)).take n).length = n := hchunk_len i hi_lt
    have h_rhs :
        (listEvalOfFamily b ((x.drop (i * n)).take n))[j]'(by
          rw [length_listEvalOfFamily, hci_len]; exact hj_lt) =
          b ((x.drop (i * n)).take n).length
            (fun t => ((x.drop (i * n)).take n)[t.val]) ⟨j, by rw [hci_len]; exact hj_lt⟩ :=
      getElem_listEvalOfFamily b ((x.drop (i * n)).take n) j (by rw [hci_len]; exact hj_lt)
    rw [h_rhs]
    have aux : ∀ (k : ℕ) (hk : k = n) (v : BitString k) (w : BitString n),
        (∀ t : Fin k, v t = w ⟨t.val, hk ▸ t.isLt⟩) →
        b n w ⟨j, hj_lt⟩ = b k v ⟨j, hk ▸ hj_lt⟩ := by
      rintro k rfl v w hvw
      have hfun : v = w := funext fun t => hvw t
      rw [hfun]
    exact aux _ hci_len _ _ fun t => by simp [List.getElem_take, List.getElem_drop]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]
    have hmul : M * (n + 1) = M * n + M := by rw [mul_add, mul_one]
    have hlen_drop : (x.drop (M * n)).length = N - M * n := List.length_drop
    have h_app : (((List.range M).flatMap fun i =>
          listEvalOfFamily b ((x.drop (i * n)).take n)) ++ x.drop (M * n))[idx] =
        (x.drop (M * n))[idx -
          ((List.range M).flatMap fun i =>
            listEvalOfFamily b ((x.drop (i * n)).take n)).length]'(by
          rw [hflat_len, hlen_drop]; omega) :=
      List.getElem_append_right (by rw [hflat_len]; omega)
    have h_sub : (x.drop (M * n))[idx -
          ((List.range M).flatMap fun i =>
            listEvalOfFamily b ((x.drop (i * n)).take n)).length]'(by
          rw [hflat_len, hlen_drop]; omega) =
        (x.drop (M * n))[idx - M * (n + 1)]'(by rw [hlen_drop, hmul]; omega) := by
      congr 1
      rw [hflat_len]
    rw [h_app, h_sub, List.getElem_drop]

/-- If `b` is computable in uniform polynomial time, then its circuit complexity is
polynomially bounded. -/
theorem polynomiallyBounded_complexity_of_isUniformPolyTimeGenerator
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b) :
    PolynomiallyBounded (fun n => complexity interpretation (b n)) := by
  let outBit : List Bool × ℕ → Bool := fun p => (listEvalOfFamily b p.1).getD p.2 false
  have hout_poly : ComputableInPolyTime outBit (encPair encBits encUnary) encBool :=
    bitsGetDWithInput (hb.comp (fst encBits encUnary)) (snd encBits encUnary) false
  obtain ⟨t, s, ht, -, htm⟩ := hout_poly
  obtain ⟨L, C, hL, hC⟩ := exists_complexity_slice_le_of_computableInTime htm
  let wiring : ∀ n (j : Fin (n + 1)), Fin (2 * n + 1 + j.val) → Fin n ⊕ Bool :=
    fun n j idx =>
      if h1 : idx.val < 2 * n then
        if idx.val % 2 = 0 then .inr true else .inl ⟨idx.val / 2, by omega⟩
      else if idx.val = 2 * n then
        .inr false
      else
        .inr true
  have hsub_eq (n : ℕ) (j : Fin (n + 1)) (x : BitString n) :
      List.ofFn (substitute (wiring n j) x) =
        frame (List.ofFn x) ++ List.replicate j.val true := by
    refine List.ext_getElem (by simp) fun idx h₁ h₂ => ?_
    simp only [List.length_ofFn] at h₁
    rw [List.getElem_ofFn]
    by_cases h1 : idx < 2 * n + 1
    · rw [List.getElem_append_left (by simp [h1]), getElem_frame]
      simp only [List.length_ofFn]
      by_cases h0 : idx < 2 * n
      · simp only [substitute, wiring, h0, ↓reduceDIte]
        by_cases hmod : idx % 2 = 0 <;> simp [hmod]
      · obtain rfl : idx = 2 * n := by omega
        simp [substitute, wiring]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [substitute, wiring, show ¬ idx < 2 * n by omega, show idx ≠ 2 * n by omega]
  have hbit_eq (n : ℕ) (j : Fin (n + 1)) (x : BitString n) :
      b n x j = L.slice (2 * n + 1 + j.val) (substitute (wiring n j) x) := by
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hsub_eq n j x]
    have h1 := hL (List.ofFn x, j.val)
    simp only [encPair_apply, encBits_apply, encUnary_apply] at h1
    rw [← h1]
    dsimp only [outBit]
    rw [getD_listEvalOfFamily b (List.ofFn x) j.val (by rw [List.length_ofFn]; exact j.isLt)]
    have aux : ∀ (k : ℕ) (hk : k = n) (v : BitString k),
        (∀ i : Fin k, v i = x (Fin.cast hk i)) →
        (b k v ⟨j.val, hk ▸ j.isLt⟩ = true ↔ b n x j = true) := by
      rintro k rfl v hv
      have hfun : v = x := funext hv
      rw [hfun]
    exact (aux (List.ofFn x).length List.length_ofFn (fun i => (List.ofFn x)[i]) fun i => by
      simp only [Fin.getElem_fin, List.getElem_ofFn]
      rfl).symm
  obtain ⟨Ct, dt, hCt⟩ := polynomiallyBounded_iff_le.mp ht
  refine PolynomiallyBounded.mono_of_le
    (g := fun n => (n + 1) * (C * (3 * n + 1 + Ct * (3 * n + 2) ^ dt + 1) ^ 2 + 2))
    (by fun_prop) fun n => ?_
  calc complexity interpretation (b n)
      ≤ ∑ j : Fin (n + 1), complexity interpretation (single fun x => b n x j) :=
        complexity_pi_le (fun j x => b n x j)
    _ ≤ ∑ _j : Fin (n + 1), (C * (3 * n + 1 + Ct * (3 * n + 2) ^ dt + 1) ^ 2 + 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hfun : (fun x : BitString n => b n x j) =
            fun x => L.slice (2 * n + 1 + j.val) (substitute (wiring n j) x) :=
          funext (hbit_eq n j)
        rw [hfun]
        have hsub := complexity_substitute_le (wiring n j) (L.slice (2 * n + 1 + j.val))
        have hslice := hC (2 * n + 1 + j.val)
        have hlen_le : 2 * n + 1 + j.val ≤ 3 * n + 1 := by omega
        have ht_le : t (2 * n + 1 + j.val) ≤ Ct * (3 * n + 2) ^ dt :=
          (hCt (2 * n + 1 + j.val)).trans (Nat.mul_le_mul_left Ct
            (Nat.pow_le_pow_left (by omega) dt))
        have hsq : (2 * n + 1 + j.val + t (2 * n + 1 + j.val) + 1) ^ 2 ≤
            (3 * n + 1 + Ct * (3 * n + 2) ^ dt + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hmul := Nat.mul_le_mul_left C hsq
        omega
    _ = (n + 1) * (C * (3 * n + 1 + Ct * (3 * n + 2) ^ dt + 1) ^ 2 + 2) := by
        simp [Finset.sum_const]

/-- The explicit discrete square-root stretch `demiStretchHalfEval b` is computable in uniform
polynomial time whenever `b` is. -/
theorem isUniformPolyTimeGenerator_demiStretchHalfEval
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b) :
    IsUniformPolyTimeGenerator (demiStretchHalfEval b) := by
  have hfam : listEvalOfFamily (demiStretchHalfEval b) =
      fun x : List Bool =>
        ((List.range (stretchBlockCountHalf x.length)).flatMap fun i =>
          listEvalOfFamily b ((x.drop (i * (x.length / stretchBlockCountHalf x.length))).take
            (x.length / stretchBlockCountHalf x.length))) ++
        x.drop (stretchBlockCountHalf x.length * (x.length / stretchBlockCountHalf x.length)) :=
    funext (listEvalOfFamily_demiStretchHalfEval b)
  change ComputableInPolyTime (listEvalOfFamily (demiStretchHalfEval b)) encBits encBits
  rw [hfam]
  have hN_unary : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    length_bits
  have hN_nat : ComputableInPolyTime (fun x : List Bool => x.length) encBits encNat :=
    unary_to_binary.comp hN_unary
  have hsqrt : ComputableInPolyTime (fun x : List Bool => Nat.sqrt x.length) encBits encNat :=
    binary_sqrt.comp hN_nat
  have hceil : ComputableInPolyTime (fun x : List Bool => ceilSqrtNat x.length) encBits encNat := by
    have heq : (fun x : List Bool => ceilSqrtNat x.length) =
        fun x => if decide (Nat.sqrt x.length * Nat.sqrt x.length = x.length) then
          Nat.sqrt x.length else Nat.sqrt x.length + 1 := by
      funext x; simp [ceilSqrtNat]
    rw [heq]
    exact ite' (decide_eq' (binary_mul' hsqrt hsqrt) hN_nat) hsqrt
      (binary_add' hsqrt (const 1))
  have hm_nat :
      ComputableInPolyTime (fun x : List Bool => stretchBlockCountHalf x.length)
        encBits encNat := by
    have heq : (fun x : List Bool => stretchBlockCountHalf x.length) =
        fun x => if decide (1 < ceilSqrtNat x.length) then ceilSqrtNat x.length else 1 := by
      funext x
      unfold stretchBlockCountHalf
      rcases lt_or_ge 1 (ceilSqrtNat x.length) with h | h
      · simp [max_eq_right h.le, h]
      · simp [max_eq_left h, Nat.not_lt.mpr h]
    rw [heq]
    exact ite' (binary_lt' (const 1) hceil) hceil (const 1)
  have hm_le (x : List Bool) : stretchBlockCountHalf x.length ≤ x.length + 1 := by
    unfold stretchBlockCountHalf ceilSqrtNat
    have hsqrt_le : Nat.sqrt x.length ≤ x.length := Nat.sqrt_le_self x.length
    rw [Nat.max_def]
    split_ifs <;> omega
  have hm_unary : ComputableInPolyTime
      (fun x : List Bool => stretchBlockCountHalf x.length) encBits encUnary :=
    binary_to_unary_bounded hm_nat (unary_add' hN_unary (const 1)) hm_le
  have hrange : ComputableInPolyTime
      (fun x : List Bool => List.range (stretchBlockCountHalf x.length))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp hm_unary
  have hx1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
    (encPair encBits encUnary) encBits :=
    fst encBits encUnary
  have hi : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
    (encPair encBits encUnary) encUnary :=
    snd encBits encUnary
  have hm1 : ComputableInPolyTime
      (fun p : List Bool × ℕ => stretchBlockCountHalf p.1.length)
      (encPair encBits encUnary) encUnary :=
    hm_unary.comp hx1
  have hn1 : ComputableInPolyTime
      (fun p : List Bool × ℕ => p.1.length / stretchBlockCountHalf p.1.length)
      (encPair encBits encUnary) encUnary :=
    unary_div' (length_bits.comp hx1) hm1
  have hbody : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        listEvalOfFamily b
          ((p.1.drop (p.2 * (p.1.length / stretchBlockCountHalf p.1.length))).take
            (p.1.length / stretchBlockCountHalf p.1.length)))
      (encPair encBits encUnary) encBits :=
    hb.comp (bitsTakeWithInput (bitsDropWithInput hx1 (unary_mul' hi hn1)) hn1)
  have hhead : ComputableInPolyTime
      (fun x : List Bool =>
        (List.range (stretchBlockCountHalf x.length)).flatMap fun i =>
          listEvalOfFamily b
            ((x.drop (i * (x.length / stretchBlockCountHalf x.length))).take
              (x.length / stretchBlockCountHalf x.length)))
      encBits encBits :=
    flatMapToBitsWithInput hrange hbody
  have hrem : ComputableInPolyTime
      (fun x : List Bool =>
        x.drop (stretchBlockCountHalf x.length * (x.length / stretchBlockCountHalf x.length)))
      encBits encBits :=
    bitsDropWithInput id' (unary_mul' hm_unary (unary_div' hN_unary hm_unary))
  exact bitsAppend hhead hrem

/-- Algorithm 24 at `c = 1 / 2` agrees bit-for-bit with the explicit discrete square-root stretch
`demiStretchHalfEval`. -/
theorem demiStretchHalf_eq (b : ∀ n, BitString n → BitString (n + 1)) (N : ℕ) (x : BitString N) :
    List.ofFn (demiStretchEval b (1 / 2 : ℝ) N x) = List.ofFn (demiStretchHalfEval b N x) := by
  have hm : stretchBlockCount (1 / 2 : ℝ) N = stretchBlockCountHalf N :=
    stretchBlockCount_half N
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hm]) fun idx h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  dsimp only [demiStretchHalfEval]
  have hcast : ∀ (m₁ m₂ : ℕ) (heq : m₁ = m₂) (h1 : idx < N + m₁) (_h2 : idx < N + m₂),
      (if h : idx < m₁ * (N / m₁ + 1) then
        b (N / m₁) ((blockSplit m₁ (N / m₁) N (N - m₁ * (N / m₁))
          (Nat.add_sub_cancel' (Nat.mul_div_le N m₁)) x).1
          ⟨idx / (N / m₁ + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩)
          ⟨idx % (N / m₁ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      else
        (blockSplit m₁ (N / m₁) N (N - m₁ * (N / m₁))
          (Nat.add_sub_cancel' (Nat.mul_div_le N m₁)) x).2
          ⟨idx - m₁ * (N / m₁ + 1), by
            have hmul : m₁ * (N / m₁ + 1) = m₁ * (N / m₁) + m₁ := by rw [mul_add, mul_one]
            omega⟩) =
      (if h : idx < m₂ * (N / m₂ + 1) then
        b (N / m₂) (fun t => x ⟨(idx / (N / m₂ + 1)) * (N / m₂) + t.val, by
          have hi : idx / (N / m₂ + 1) < m₂ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
          have hmul1 : (idx / (N / m₂ + 1)) * (N / m₂) + t.val <
              (idx / (N / m₂ + 1) + 1) * (N / m₂) := by rw [add_mul, one_mul]; omega
          have hmul2 : (idx / (N / m₂ + 1) + 1) * (N / m₂) ≤ m₂ * (N / m₂) :=
            Nat.mul_le_mul_right _ hi
          have hmn : m₂ * (N / m₂) ≤ N := Nat.mul_div_le N m₂
          omega⟩)
          ⟨idx % (N / m₂ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      else
        x ⟨m₂ * (N / m₂) + (idx - m₂ * (N / m₂ + 1)), by
          have hmul : m₂ * (N / m₂ + 1) = m₂ * (N / m₂) + m₂ := by rw [mul_add, mul_one]
          omega⟩) := by
    intro m₁ m₂ heq h1 _h2; subst heq; rfl
  let m₁ := stretchBlockCount (1 / 2 : ℝ) N
  let n₁ := N / m₁
  have h1' : idx < N + m₁ := by rw [List.length_ofFn] at h₁; exact h₁
  have h2' : idx < N + stretchBlockCountHalf N := by rw [List.length_ofFn] at h₂; exact h₂
  have hout : m₁ * (n₁ + 1) + (N - m₁ * n₁) = N + m₁ := by
    rw [mul_add, mul_one]; dsimp only [n₁]; have := Nat.mul_div_le N m₁; omega
  have hL : demiStretchEval b (1 / 2 : ℝ) N x ⟨idx, h1'⟩ =
      if h : idx < m₁ * (n₁ + 1) then
        b n₁ ((blockSplit m₁ n₁ N (N - m₁ * n₁)
          (Nat.add_sub_cancel' (Nat.mul_div_le N m₁)) x).1
          ⟨idx / (n₁ + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩)
          ⟨idx % (n₁ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      else
        (blockSplit m₁ n₁ N (N - m₁ * n₁)
          (Nat.add_sub_cancel' (Nat.mul_div_le N m₁)) x).2
          ⟨idx - m₁ * (n₁ + 1), by omega⟩ :=
    blockSplit_symm_apply hout
      (fun i => b n₁ ((blockSplit m₁ n₁ N (N - m₁ * n₁)
        (Nat.add_sub_cancel' (Nat.mul_div_le N m₁)) x).1 i))
      (blockSplit m₁ n₁ N (N - m₁ * n₁) (Nat.add_sub_cancel' (Nat.mul_div_le N m₁)) x).2
      ⟨idx, h1'⟩
  have hL' : demiStretchEval b (1 / 2 : ℝ) N x ⟨idx, by rw [List.length_ofFn] at h₁; exact h₁⟩ =
      demiStretchEval b (1 / 2 : ℝ) N x ⟨idx, h1'⟩ := rfl
  exact hL'.trans (hL.trans (hcast m₁ (stretchBlockCountHalf N) hm h1' h2'))

/-- Algorithm 24 at `c = 1 / 2` preserves uniform polynomial-time computability. -/
theorem isUniformPolyTimeGenerator_demiStretchHalf
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b) :
    IsUniformPolyTimeGenerator (demiStretchEval b (1 / 2 : ℝ)) := by
  have heq : listEvalOfFamily (demiStretchEval b (1 / 2 : ℝ)) =
      listEvalOfFamily (demiStretchHalfEval b) :=
    funext fun x => demiStretchHalf_eq b x.length (fun i => x[i])
  change ComputableInPolyTime (listEvalOfFamily (demiStretchEval b (1 / 2 : ℝ))) encBits encBits
  rw [heq]
  exact isUniformPolyTimeGenerator_demiStretchHalfEval hb

/-- Algorithm 24 at `c = 1 / 2` preserves super-polynomial demi-hardness for uniform
polynomial-time generators. -/
theorem isSuperPolyDemiBit_demiStretchHalf
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b)
    (hb_sp : IsSuperPolyDemiBit b) :
    IsSuperPolyDemiBit (demiStretchEval b (1 / 2 : ℝ)) :=
  isSuperPolyDemiBit_demiStretchEval b
    (polynomiallyBounded_complexity_of_isUniformPolyTimeGenerator hb)
    hb_sp (by norm_num) (by norm_num)

/-- Algorithm 24 at `c = 1 / 2` turns any uniform polynomial-time super-polynomial demi-bit into
a hitting set generator against `NP/poly`. -/
theorem isHSGAgainstNPPoly_demiStretchHalf
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b)
    (hb_sp : IsSuperPolyDemiBit b) :
    IsHSGAgainstNPPoly (demiStretchEval b (1 / 2 : ℝ)) :=
  (proposition26_hsg_iff_demiBit
    (fun n => Nat.lt_add_of_pos_right (stretchBlockCount_pos (1 / 2 : ℝ) n))
    (demiStretchEval b (1 / 2 : ℝ))).mpr
    (isSuperPolyDemiBit_demiStretchHalf hb hb_sp)

end Papers.lipics_itcs_2024_95
