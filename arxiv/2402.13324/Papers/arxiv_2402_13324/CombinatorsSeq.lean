module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.CombinatorsRep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Sequential, Adaptive, and Pure-State-Sampling QPT Combinators

Builds on `CombinatorsRep` to provide the remaining three QPT algorithm constructions:

* `seqTwoCalls` and `classicalOutputPMF_seqTwoCalls`: two sequential classical-input `QPTAlgorithm`
  calls with full register reset in between, giving exact `PMF.bind` semantics (used by the
  one-wayness distinguisher `D_inv`).
* `iteratedBitPMF`, `adaptiveBitLoop`, and `classicalOutputPMF_adaptiveBitLoop`: `R(n)` adaptive
  single-bit-returning invocations of a classical-input `QPTAlgorithm` with reset (used by
  Algorithm 2 prefix search in `PDOWFToSeparation`).
* `singleSampleGen` and `exists_singleSampleGen`: compiles any `QPTStateGenerator` cleanly
  preparing `φ` into a classical-input `QPTAlgorithm` whose output distribution is the exact
  computational-basis measurement distribution `‖(φ λ k).ofLp z‖ ^ 2` (used by the BS23 PD-OWF
  construction in `ShortPRSToPDOWF`).
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM Finset
open scoped NNReal BigOperators

/-! ### Combinator 3: `seqTwoCalls` (two sequential classical-input calls with reset) -/

/-- Execute classical-input `B₁` on `mkQuery₁ x` with reset, then execute classical-input `B₂` on
`mkQuery₂ (x, out₁)` with reset, and return `post (x, out₁, out₂)`. -/
def seqTwoCalls (B₁ B₂ : QPTAlgorithm)
    (L₁ L₂ : ℕ → ℕ)
    (mkQuery₁ : List Bool → List Bool)
    (mkQuery₂ : List Bool × List Bool → List Bool)
    (post : List Bool × List Bool × List Bool → List Bool)
    (hL₁ : ComputableInPolyTime L₁ encUnary encUnary)
    (hL₂ : ComputableInPolyTime L₂ encUnary encUnary)
    (hmk₁ : ComputableInPolyTime mkQuery₁ encBits encBits)
    (hmk₂ : ComputableInPolyTime mkQuery₂ (encPair encBits encBits) encBits)
    (hpost : ComputableInPolyTime post (encPair encBits (encPair encBits encBits)) encBits) :
    QPTAlgorithm where
  width n := max (maxUpTo B₁.width (L₁ n)) (maxUpTo B₂.width (L₂ n))
  qWidth _ := 0
  steps n :=
    let W := max (maxUpTo B₁.width (L₁ n)) (maxUpTo B₂.width (L₂ n))
    let S₁ := maxUpTo B₁.steps (L₁ n)
    let S₂ := maxUpTo B₂.steps (L₂ n)
    (S₁ + 2 * W + 1) + (S₂ + 2 * W + 1)
  stepOp p :=
    let x := p.1
    let h := p.2
    let n := x.length
    let W := max (maxUpTo B₁.width (L₁ n)) (maxUpTo B₂.width (L₂ n))
    let S₁ := maxUpTo B₁.steps (L₁ n)
    let S₂ := maxUpTo B₂.steps (L₂ n)
    let P₁ := S₁ + 2 * W + 1
    let q₁ := mkQuery₁ x
    if h.length < P₁ then
      paddedRoundStep B₁ W S₁ q₁ h
    else
      let out₁ := B₁.finish (q₁, h.take (B₁.steps q₁.length))
      let q₂ := mkQuery₂ (x, out₁)
      paddedRoundStep B₂ W S₂ q₂ (h.drop P₁)
  finish p :=
    let x := p.1
    let h := p.2
    let n := x.length
    let W := max (maxUpTo B₁.width (L₁ n)) (maxUpTo B₂.width (L₂ n))
    let S₁ := maxUpTo B₁.steps (L₁ n)
    let P₁ := S₁ + 2 * W + 1
    let q₁ := mkQuery₁ x
    let out₁ := B₁.finish (q₁, h.take (B₁.steps q₁.length))
    let q₂ := mkQuery₂ (x, out₁)
    let out₂ := B₂.finish (q₂, (h.drop P₁).take (B₂.steps q₂.length))
    post (x, out₁, out₂)
  computableInPolyTime_width := by
    have hW₁ : ComputableInPolyTime (fun n => maxUpTo B₁.width (L₁ n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B₁.computableInPolyTime_width).comp hL₁
    have hW₂ : ComputableInPolyTime (fun n => maxUpTo B₂.width (L₂ n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B₂.computableInPolyTime_width).comp hL₂
    have hmax : ComputableInPolyTime
        (fun n => if maxUpTo B₁.width (L₁ n) ≤ maxUpTo B₂.width (L₂ n) then
          maxUpTo B₂.width (L₂ n) else maxUpTo B₁.width (L₁ n)) encUnary encUnary :=
      ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_le.comp (hW₁.prod hW₂)) hW₂ hW₁
    refine hmax.of_enc_eq fun n => ?_
    by_cases h : maxUpTo B₁.width (L₁ n) ≤ maxUpTo B₂.width (L₂ n)
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_ge h)]
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := by
    have hW₁ : ComputableInPolyTime (fun n => maxUpTo B₁.width (L₁ n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B₁.computableInPolyTime_width).comp hL₁
    have hW₂ : ComputableInPolyTime (fun n => maxUpTo B₂.width (L₂ n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B₂.computableInPolyTime_width).comp hL₂
    have hW : ComputableInPolyTime
        (fun n => max (maxUpTo B₁.width (L₁ n)) (maxUpTo B₂.width (L₂ n))) encUnary encUnary := by
      have hmax : ComputableInPolyTime
          (fun n => if maxUpTo B₁.width (L₁ n) ≤ maxUpTo B₂.width (L₂ n) then
            maxUpTo B₂.width (L₂ n) else maxUpTo B₁.width (L₁ n)) encUnary encUnary :=
        ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.unary_le.comp (hW₁.prod hW₂)) hW₂ hW₁
      refine hmax.of_enc_eq fun n => ?_
      by_cases h : maxUpTo B₁.width (L₁ n) ≤ maxUpTo B₂.width (L₂ n)
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_ge h)]
    have hS₁ : ComputableInPolyTime (fun n => maxUpTo B₁.steps (L₁ n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B₁.computableInPolyTime_steps).comp hL₁
    have hS₂ : ComputableInPolyTime (fun n => maxUpTo B₂.steps (L₂ n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B₂.computableInPolyTime_steps).comp hL₂
    dsimp only
    fun_prop
  computableInPolyTime_stepOp := by
    have hW₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₁.width (L₁ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₁.computableInPolyTime_width).comp hL₁).comp (by fun_prop)
    have hW₂ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₂.width (L₂ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₂.computableInPolyTime_width).comp hL₂).comp (by fun_prop)
    have hW : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          max (maxUpTo B₁.width (L₁ p.1.length)) (maxUpTo B₂.width (L₂ p.1.length)))
        (encPair encBits encBits) encUnary := by
      have hmax := ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_le.comp (hW₁.prod hW₂)) hW₂ hW₁
      refine hmax.of_enc_eq fun p => ?_
      by_cases h : maxUpTo B₁.width (L₁ p.1.length) ≤ maxUpTo B₂.width (L₂ p.1.length)
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_ge h)]
    have hS₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₁.steps (L₁ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₁.computableInPolyTime_steps).comp hL₁).comp (by fun_prop)
    have hS₂ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₂.steps (L₂ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₂.computableInPolyTime_steps).comp hL₂).comp (by fun_prop)
    have hP₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          maxUpTo B₁.steps (L₁ p.1.length) +
            2 * max (maxUpTo B₁.width (L₁ p.1.length)) (maxUpTo B₂.width (L₂ p.1.length)) + 1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hq₁ : ComputableInPolyTime (fun p : List Bool × List Bool => mkQuery₁ p.1)
        (encPair encBits encBits) encBits := hmk₁.comp (ComputableInPolyTime.fst _ _)
    have hB₁s : ComputableInPolyTime
        (fun p : List Bool × List Bool => B₁.steps (mkQuery₁ p.1).length)
        (encPair encBits encBits) encUnary :=
      B₁.computableInPolyTime_steps.comp (by fun_prop)
    have hout₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length)))
        (encPair encBits encBits) encBits :=
      B₁.computableInPolyTime_finish.comp (hq₁.prod (by fun_prop))
    have hq₂ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          mkQuery₂ (p.1, B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length))))
        (encPair encBits encBits) encBits :=
      hmk₂.comp ((ComputableInPolyTime.fst _ _).prod hout₁)
    have hdrop : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          p.2.drop (maxUpTo B₁.steps (L₁ p.1.length) +
            2 * max (maxUpTo B₁.width (L₁ p.1.length)) (maxUpTo B₂.width (L₂ p.1.length)) + 1))
        (encPair encBits encBits) encBits := by fun_prop
    have hpad1 := computableInPolyTime_paddedRoundStep B₁ hW hS₁ hq₁
      (ComputableInPolyTime.snd _ _)
    have hpad2 := computableInPolyTime_paddedRoundStep B₂ hW hS₂ hq₂ hdrop
    exact ComputableInPolyTime.ite_decide (by fun_prop) hpad1 hpad2
  computableInPolyTime_finish := by
    have hW₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₁.width (L₁ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₁.computableInPolyTime_width).comp hL₁).comp (by fun_prop)
    have hW₂ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₂.width (L₂ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₂.computableInPolyTime_width).comp hL₂).comp (by fun_prop)
    have hW : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          max (maxUpTo B₁.width (L₁ p.1.length)) (maxUpTo B₂.width (L₂ p.1.length)))
        (encPair encBits encBits) encUnary := by
      have hmax := ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_le.comp (hW₁.prod hW₂)) hW₂ hW₁
      refine hmax.of_enc_eq fun p => ?_
      by_cases h : maxUpTo B₁.width (L₁ p.1.length) ≤ maxUpTo B₂.width (L₂ p.1.length)
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_ge h)]
    have hS₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B₁.steps (L₁ p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B₁.computableInPolyTime_steps).comp hL₁).comp (by fun_prop)
    have hP₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          maxUpTo B₁.steps (L₁ p.1.length) +
            2 * max (maxUpTo B₁.width (L₁ p.1.length)) (maxUpTo B₂.width (L₂ p.1.length)) + 1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hq₁ : ComputableInPolyTime (fun p : List Bool × List Bool => mkQuery₁ p.1)
        (encPair encBits encBits) encBits := hmk₁.comp (ComputableInPolyTime.fst _ _)
    have hB₁s : ComputableInPolyTime
        (fun p : List Bool × List Bool => B₁.steps (mkQuery₁ p.1).length)
        (encPair encBits encBits) encUnary :=
      B₁.computableInPolyTime_steps.comp (by fun_prop)
    have hout₁ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length)))
        (encPair encBits encBits) encBits :=
      B₁.computableInPolyTime_finish.comp (hq₁.prod (by fun_prop))
    have hq₂ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          mkQuery₂ (p.1, B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length))))
        (encPair encBits encBits) encBits :=
      hmk₂.comp ((ComputableInPolyTime.fst _ _).prod hout₁)
    have hB₂s : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          B₂.steps (mkQuery₂ (p.1,
            B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length)))).length)
        (encPair encBits encBits) encUnary :=
      B₂.computableInPolyTime_steps.comp (by fun_prop)
    have hout₂ : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          B₂.finish
            (mkQuery₂ (p.1, B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length))),
             (p.2.drop (maxUpTo B₁.steps (L₁ p.1.length) +
               2 * max (maxUpTo B₁.width (L₁ p.1.length)) (maxUpTo B₂.width (L₂ p.1.length)) +
               1)).take (B₂.steps (mkQuery₂ (p.1,
                 B₁.finish (mkQuery₁ p.1, p.2.take (B₁.steps (mkQuery₁ p.1).length)))).length)))
        (encPair encBits encBits) encBits :=
      B₂.computableInPolyTime_finish.comp (hq₂.prod (by fun_prop))
    exact hpost.comp ((ComputableInPolyTime.fst _ _).prod (hout₁.prod hout₂))
  qWidth_le_width _ := Nat.zero_le _

@[simp]
theorem seqTwoCalls_qWidth (B₁ B₂ : QPTAlgorithm) (L₁ L₂ : ℕ → ℕ)
    (mkQuery₁ : List Bool → List Bool) (mkQuery₂ : List Bool × List Bool → List Bool)
    (post : List Bool × List Bool × List Bool → List Bool)
    (hL₁ hL₂ hmk₁ hmk₂ hpost) (n : ℕ) :
    (seqTwoCalls B₁ B₂ L₁ L₂ mkQuery₁ mkQuery₂ post hL₁ hL₂ hmk₁ hmk₂ hpost).qWidth n = 0 := by
  rfl

/-- Exact `PMF.bind` semantics of `seqTwoCalls`. -/
theorem classicalOutputPMF_seqTwoCalls (B₁ B₂ : QPTAlgorithm)
    (L₁ L₂ : ℕ → ℕ) (mkQuery₁ : List Bool → List Bool)
    (mkQuery₂ : List Bool × List Bool → List Bool)
    (post : List Bool × List Bool × List Bool → List Bool)
    (hL₁ hL₂ hmk₁ hmk₂ hpost) (O : QuantumOracle) (x : List Bool)
    (hLen₁ : (mkQuery₁ x).length ≤ L₁ x.length)
    (hLen₂ : ∀ out₁ ∈ (B₁.classicalOutputPMF O (mkQuery₁ x)).support,
      (mkQuery₂ (x, out₁)).length ≤ L₂ x.length) :
    (seqTwoCalls B₁ B₂ L₁ L₂ mkQuery₁ mkQuery₂ post hL₁ hL₂ hmk₁ hmk₂ hpost).classicalOutputPMF
        O x =
      (B₁.classicalOutputPMF O (mkQuery₁ x)).bind fun out₁ =>
        (B₂.classicalOutputPMF O (mkQuery₂ (x, out₁))).map fun out₂ =>
          post (x, out₁, out₂) := by
  let A := seqTwoCalls B₁ B₂ L₁ L₂ mkQuery₁ mkQuery₂ post hL₁ hL₂ hmk₁ hmk₂ hpost
  let W := max (maxUpTo B₁.width (L₁ x.length)) (maxUpTo B₂.width (L₂ x.length))
  let S₁ := maxUpTo B₁.steps (L₁ x.length)
  let S₂ := maxUpTo B₂.steps (L₂ x.length)
  let P₁ := S₁ + 2 * W + 1
  let P₂ := S₂ + 2 * W + 1
  let q₁ := mkQuery₁ x
  have hW₁ : B₁.width q₁.length ≤ W := (le_maxUpTo B₁.width hLen₁).trans (le_max_left _ _)
  have hS₁ : B₁.steps q₁.length ≤ S₁ := le_maxUpTo B₁.steps hLen₁
  obtain ⟨amp₁, hamp₁_run, hamp₁_sum⟩ := runSteps_paddedRound B₁ O q₁ hW₁ hS₁
  ext y
  have h1 : A.classicalOutputPMF O x y =
      ∑' z, A.classicalOutputPMF O x z * (if z = y then 1 else 0) := by
    rw [tsum_eq_single y]; · simp
    · intro z hz; simp [hz]
  rw [h1, tsum_classicalOutputPMF_mul]
  change ∑ h : Fin (P₁ + P₂) → Bool,
      ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (P₁ + P₂) h‖ ^ 2) *
        (if A.finish (x, List.ofFn h) = y then 1 else 0) = _
  rw [← (appendBitsEquiv P₁ P₂).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ u₁ : Fin P₁ → Bool,
      (∑ u₂ : Fin P₂ → Bool,
        ENNReal.ofReal
          (‖A.evalBranch O x (ket fun _ => false) (P₁ + P₂) (appendBits u₁ u₂)‖ ^ 2) *
          (if A.finish (x, List.ofFn (appendBits u₁ u₂)) = y then 1 else 0)) =
      ENNReal.ofReal (‖amp₁ u₁‖ ^ 2) *
        ((B₂.classicalOutputPMF O (mkQuery₂ (x, B₁.finish (q₁, (List.ofFn u₁).take
          (B₁.steps q₁.length))))).map
            (fun out₂ => post (x, B₁.finish (q₁, (List.ofFn u₁).take (B₁.steps q₁.length)),
              out₂)) y) := fun u₁ => by
    let out₁ := B₁.finish (q₁, (List.ofFn u₁).take (B₁.steps q₁.length))
    have hstep1 : ∀ l : List Bool, l.length < P₁ →
        A.stepOp (x, l) = paddedRoundStep B₁ W S₁ q₁ l := fun l hl => by
      dsimp only [A, seqTwoCalls]
      exact ite_eq_left hl
    by_cases hamp0 : amp₁ u₁ = 0
    · have hzero : ∀ u₂ : Fin P₂ → Bool,
          A.evalBranch O x (ket fun _ => false) (P₁ + P₂) (appendBits u₁ u₂) = 0 := fun u₂ => by
        rw [runSteps_evalBranch, runSteps_append, initState_ket_false A x.length]
        change runSteps O W (fun l => A.stepOp (x, List.ofFn u₁ ++ l))
          (runSteps O W (fun l => A.stepOp (x, l)) (ket fun _ => false) P₁ u₁) P₂ u₂ = 0
        have hp1 : runSteps O W (fun l => A.stepOp (x, l)) (ket fun _ => false) P₁ u₁ = 0 := by
          rw [runSteps_congr O W _ hstep1, hamp₁_run, hamp0, zero_smul]
        rw [hp1, runSteps_zero_vec]
      simp [hzero, hamp0]
    · have hout₁_mem : out₁ ∈ (B₁.classicalOutputPMF O q₁).support := by
        rw [PMF.mem_support_iff]
        intro hzero_p
        have hsum0 := hamp₁_sum (fun z => if z = out₁ then 1 else 0)
        have hrhs0 : ∑' z, B₁.classicalOutputPMF O q₁ z * (if z = out₁ then 1 else 0) = 0 := by
          rw [tsum_eq_single out₁]
          · simp [hzero_p]
          · intro z hz; simp [hz]
        rw [hrhs0] at hsum0
        have hu1_le : ENNReal.ofReal (‖amp₁ u₁‖ ^ 2) ≤ 0 := by
          have hle := Finset.single_le_sum (f := fun u =>
            ENNReal.ofReal (‖amp₁ u‖ ^ 2) *
              (if B₁.finish (q₁, (List.ofFn u).take (B₁.steps q₁.length)) = out₁ then 1 else 0))
            (fun _ _ => zero_le) (Finset.mem_univ u₁)
          rw [hsum0] at hle
          simpa only [out₁, ↓reduceIte, mul_one] using hle
        have hpos : 0 < ENNReal.ofReal (‖amp₁ u₁‖ ^ 2) :=
          ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hamp0))
        exact (not_lt_of_ge hu1_le) hpos
      have hLen₂' : (mkQuery₂ (x, out₁)).length ≤ L₂ x.length := hLen₂ out₁ hout₁_mem
      have hW₂ : B₂.width (mkQuery₂ (x, out₁)).length ≤ W :=
        (le_maxUpTo B₂.width hLen₂').trans (le_max_right _ _)
      have hS₂ : B₂.steps (mkQuery₂ (x, out₁)).length ≤ S₂ := le_maxUpTo B₂.steps hLen₂'
      obtain ⟨amp₂, hamp₂_run, hamp₂_sum⟩ :=
        runSteps_paddedRound B₂ O (mkQuery₂ (x, out₁)) hW₂ hS₂
      have hstep_run : ∀ u₂ : Fin P₂ → Bool,
          A.evalBranch O x (ket fun _ => false) (P₁ + P₂) (appendBits u₁ u₂) =
            (amp₁ u₁ * amp₂ u₂) • ket (fun _ => false) := fun u₂ => by
        rw [runSteps_evalBranch, runSteps_append, initState_ket_false A x.length]
        change runSteps O W (fun l => A.stepOp (x, List.ofFn u₁ ++ l))
          (runSteps O W (fun l => A.stepOp (x, l)) (ket fun _ => false) P₁ u₁) P₂ u₂ = _
        have hp1 : runSteps O W (fun l => A.stepOp (x, l)) (ket fun _ => false) P₁ u₁ =
            amp₁ u₁ • ket (fun _ => false) := by
          rw [runSteps_congr O W _ hstep1, hamp₁_run]
        rw [hp1, runSteps_smul]
        have hp2 : ∀ l : List Bool, l.length < P₂ →
            A.stepOp (x, List.ofFn u₁ ++ l) =
              paddedRoundStep B₂ W S₂ (mkQuery₂ (x, out₁)) l := fun l _ => by
          have hnotlt : ¬ (List.ofFn u₁ ++ l).length < P₁ := by simp [P₁]
          have htake : (List.ofFn u₁ ++ l).take (B₁.steps q₁.length) =
              (List.ofFn u₁).take (B₁.steps q₁.length) :=
            List.take_append_of_le_length (by simp [P₁]; omega)
          have hdrop : (List.ofFn u₁ ++ l).drop P₁ = l := by
            rw [List.drop_append_of_le_length (by simp [P₁]), List.drop_eq_nil_of_le (by simp [P₁]),
              List.nil_append]
          simp only [A, seqTwoCalls, W, S₁, S₂, P₁, q₁, out₁, hnotlt, ↓reduceIte, htake, hdrop]
        rw [runSteps_congr O W _ hp2, hamp₂_run, smul_smul]
        rfl
      have hfin : ∀ u₂ : Fin P₂ → Bool,
          A.finish (x, List.ofFn (appendBits u₁ u₂)) =
            post (x, out₁,
              B₂.finish (mkQuery₂ (x, out₁),
                (List.ofFn u₂).take (B₂.steps (mkQuery₂ (x, out₁)).length))) := fun u₂ => by
        rw [listOfFn_appendBits]
        have htake : (List.ofFn u₁ ++ List.ofFn u₂).take (B₁.steps q₁.length) =
            (List.ofFn u₁).take (B₁.steps q₁.length) :=
          List.take_append_of_le_length (by simp [P₁]; omega)
        have hdrop : (List.ofFn u₁ ++ List.ofFn u₂).drop P₁ = List.ofFn u₂ := by
          rw [List.drop_append_of_le_length (by simp [P₁]), List.drop_eq_nil_of_le (by simp [P₁]),
            List.nil_append]
        simp only [A, seqTwoCalls, W, S₁, P₁, q₁, out₁, htake, hdrop]
      have hrew : ∑ u₂ : Fin P₂ → Bool,
            ENNReal.ofReal
              (‖A.evalBranch O x (ket fun _ => false) (P₁ + P₂) (appendBits u₁ u₂)‖ ^ 2) *
              (if A.finish (x, List.ofFn (appendBits u₁ u₂)) = y then 1 else 0) =
          ENNReal.ofReal (‖amp₁ u₁‖ ^ 2) *
            ∑ u₂ : Fin P₂ → Bool,
              ENNReal.ofReal (‖amp₂ u₂‖ ^ 2) *
                (if post (x, out₁, B₂.finish (mkQuery₂ (x, out₁),
                  (List.ofFn u₂).take (B₂.steps (mkQuery₂ (x, out₁)).length))) = y
                then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [hstep_run u₂, hfin u₂, norm_smul, norm_ket, mul_one, norm_mul, mul_pow,
          ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      rw [hrew, hamp₂_sum (fun out₂ => if post (x, out₁, out₂) = y then 1 else 0)]
      congr 1
      rw [PMF.map_apply]
      refine tsum_congr fun out₂ => ?_
      by_cases hp : post (x, out₁, out₂) = y
      · rw [ite_eq_left hp, ite_eq_left hp.symm, mul_one]
      · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), mul_zero]
  simp only [appendBitsEquiv_apply]
  simp_rw [hterm]
  rw [hamp₁_sum (fun out₁ =>
    (B₂.classicalOutputPMF O (mkQuery₂ (x, out₁))).map (fun out₂ => post (x, out₁, out₂)) y),
    PMF.bind_apply]

/-! ### Combinator 4: `adaptiveBitLoop` (adaptive single-bit prefix search) -/

/-- `r`-step adaptive bit-generating process whose next bit distribution `step bs : PMF Bool`
depends on the prefix `bs` of previously generated bits. -/
noncomputable def iteratedBitPMF (step : List Bool → PMF Bool) : ℕ → PMF (List Bool)
  | 0 => PMF.pure []
  | r + 1 => (iteratedBitPMF step r).bind fun bs => (step bs).map fun b => bs ++ [b]

theorem tsum_iteratedBitPMF_mul (step : List Bool → PMF Bool) (g : List Bool → ENNReal) :
    ∀ r : ℕ,
      ∑' bs, iteratedBitPMF step r bs * g bs =
        match r with
        | 0 => g []
        | r' + 1 => ∑' bs, iteratedBitPMF step r' bs * ∑' b, step bs b * g (bs ++ [b])
  | 0 => by simp [iteratedBitPMF]
  | r + 1 => by
    simp only [iteratedBitPMF, PMF.bind_apply, PMF.map_apply]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun bs => ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    congr 1
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun b => ?_
    rw [tsum_eq_single (bs ++ [b])]
    · simp
    · intro z hz; simp [hz]

theorem length_of_mem_support_iteratedBitPMF (step : List Bool → PMF Bool) :
    ∀ {r : ℕ} {bs : List Bool}, bs ∈ (iteratedBitPMF step r).support → bs.length = r
  | 0, bs, h => by
    simp only [iteratedBitPMF, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | r + 1, bs, h => by
    simp only [iteratedBitPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    rcases h with ⟨ys, hys, b, _, rfl⟩
    have := length_of_mem_support_iteratedBitPMF step hys
    simp [this]

/-- Reconstruct the `r` adaptive decision bits from transcript `h` by folding over rounds
`0, …, r - 1`. -/
def extractAdaptiveBits (B : QPTAlgorithm) (mkQuery : List Bool × List Bool → List Bool)
    (P : ℕ) (x h : List Bool) (r : ℕ) : List Bool :=
  (List.range r).foldl
    (fun bs j =>
      let q := mkQuery (x, bs)
      let seg := (h.drop (j * P)).take (B.steps q.length)
      bs ++ [(B.finish (q, seg)).headD false])
    []

private theorem length_foldl_snoc_bit {α : Type*} (f : List Bool → α → Bool) (l : List α)
    (acc : List Bool) :
    (l.foldl (fun bs j => bs ++ [f bs j]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem computableInPolyTime_extractAdaptiveBits (B : QPTAlgorithm)
    (mkQuery : List Bool × List Bool → List Bool)
    (hmk : ComputableInPolyTime mkQuery (encPair encBits encBits) encBits)
    {γ : Type} {encIn : γ ↪ List Bool}
    {P r : γ → ℕ} {x h : γ → List Bool}
    (hP : ComputableInPolyTime P encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits)
    (hh : ComputableInPolyTime h encIn encBits) :
    ComputableInPolyTime (fun a => extractAdaptiveBits B mkQuery (P a) (x a) (h a) (r a))
      encIn encBits := by
  unfold extractAdaptiveBits
  let par : γ → (List Bool × List Bool) × ℕ := fun a => ((x a, h a), P a)
  let encP := encPair (encPair encBits encBits) encUnary
  let stepFn : ((List Bool × List Bool) × ℕ) → List Bool → ℕ → List Bool := fun p acc j =>
    let q := mkQuery (p.1.1, acc)
    let seg := (p.1.2.drop (j * p.2)).take (B.steps q.length)
    acc ++ [(B.finish (q, seg)).headD false]
  have hpar : ComputableInPolyTime par encIn encP := (hx.prod hh).prod hP
  have hstep : ComputableInPolyTime
      (fun s : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ => stepFn s.1.1 s.1.2 s.2)
      (encPair (encPair encP encBits) encUnary) encBits := by
    dsimp only [stepFn]
    have hq : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ =>
          mkQuery (s.1.1.1.1, s.1.2))
        (encPair (encPair encP encBits) encUnary) encBits :=
      hmk.comp (by fun_prop)
    have hBs : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ =>
          B.steps (mkQuery (s.1.1.1.1, s.1.2)).length)
        (encPair (encPair encP encBits) encUnary) encUnary :=
      B.computableInPolyTime_steps.comp (by fun_prop)
    have hseg : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ =>
          (s.1.1.1.2.drop (s.2 * s.1.1.2)).take (B.steps (mkQuery (s.1.1.1.1, s.1.2)).length))
        (encPair (encPair encP encBits) encUnary) encBits := by fun_prop
    have hbit : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ =>
          (B.finish (mkQuery (s.1.1.1.1, s.1.2),
            (s.1.1.1.2.drop (s.2 * s.1.1.2)).take
              (B.steps (mkQuery (s.1.1.1.1, s.1.2)).length))).headD false)
        (encPair (encPair encP encBits) encUnary) encBool :=
      (ComputableInPolyTime.headD (encL := encBits) false).comp
        (B.computableInPolyTime_finish.comp (hq.prod hseg))
    have hsing : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × ℕ) × List Bool) × ℕ =>
          [(B.finish (mkQuery (s.1.1.1.1, s.1.2),
            (s.1.1.1.2.drop (s.2 * s.1.1.2)).take
              (B.steps (mkQuery (s.1.1.1.1, s.1.2)).length))).headD false])
        (encPair (encPair encP encBits) encUnary) encBits :=
      (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp hbit
    exact ComputableInPolyTime.bitsAppend (by fun_prop) hsing
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encBits)
    (encL := encList encUnary) (encP := encP) (step := stepFn)
    hpar (ComputableInPolyTime.range.comp hr) (ComputableInPolyTime.const []) hstep
    hr.polyBounded fun a i hi => ?_
  simp only [encBits_apply]
  rw [length_foldl_snoc_bit]
  simp only [List.length_nil, Nat.zero_add, List.length_take, List.length_range]
  exact Nat.min_le_right _ _

/-- Execute `R x.length` adaptive reset rounds of classical-input `B`, passing `(x, prevBits)` to
`mkQuery`, appending each bit `(B.finish ...).headD false`, and returning `post (x, bits)`. -/
def adaptiveBitLoop (B : QPTAlgorithm)
    (R L : ℕ → ℕ)
    (mkQuery : List Bool × List Bool → List Bool)
    (post : List Bool × List Bool → List Bool)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hmk : ComputableInPolyTime mkQuery (encPair encBits encBits) encBits)
    (hpost : ComputableInPolyTime post (encPair encBits encBits) encBits) : QPTAlgorithm where
  width n := maxUpTo B.width (L n)
  qWidth _ := 0
  steps n := R n * (maxUpTo B.steps (L n) + 2 * maxUpTo B.width (L n) + 1)
  stepOp p :=
    let x := p.1
    let h := p.2
    let n := x.length
    let W := maxUpTo B.width (L n)
    let S := maxUpTo B.steps (L n)
    let P := S + 2 * W + 1
    let r := h.length / P
    let prevBits := extractAdaptiveBits B mkQuery P x h r
    let q := mkQuery (x, prevBits)
    paddedRoundStep B W S q (h.drop (r * P))
  finish p :=
    let x := p.1
    let h := p.2
    let n := x.length
    let W := maxUpTo B.width (L n)
    let S := maxUpTo B.steps (L n)
    let P := S + 2 * W + 1
    let bits := extractAdaptiveBits B mkQuery P x h (R n)
    post (x, bits)
  computableInPolyTime_width := (computableInPolyTime_maxUpTo B.computableInPolyTime_width).comp hL
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := by
    have hW : ComputableInPolyTime (fun n => maxUpTo B.width (L n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B.computableInPolyTime_width).comp hL
    have hS : ComputableInPolyTime (fun n => maxUpTo B.steps (L n)) encUnary encUnary :=
      (computableInPolyTime_maxUpTo B.computableInPolyTime_steps).comp hL
    fun_prop
  computableInPolyTime_stepOp := by
    have hW : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B.width (L p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B.computableInPolyTime_width).comp hL).comp (by fun_prop)
    have hS : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B.steps (L p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B.computableInPolyTime_steps).comp hL).comp (by fun_prop)
    have hP : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hr : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          p.2.length / (maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1))
        (encPair encBits encBits) encUnary := by fun_prop
    have hprev := computableInPolyTime_extractAdaptiveBits B mkQuery hmk hP hr
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have hq : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          mkQuery (p.1, extractAdaptiveBits B mkQuery
            (maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1)
            p.1 p.2 (p.2.length / (maxUpTo B.steps (L p.1.length) +
              2 * maxUpTo B.width (L p.1.length) + 1))))
        (encPair encBits encBits) encBits :=
      hmk.comp ((ComputableInPolyTime.fst _ _).prod hprev)
    have hseg : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          p.2.drop ((p.2.length / (maxUpTo B.steps (L p.1.length) +
            2 * maxUpTo B.width (L p.1.length) + 1)) *
            (maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1)))
        (encPair encBits encBits) encBits := by fun_prop
    exact computableInPolyTime_paddedRoundStep B hW hS hq hseg
  computableInPolyTime_finish := by
    have hW : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B.width (L p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B.computableInPolyTime_width).comp hL).comp (by fun_prop)
    have hS : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B.steps (L p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B.computableInPolyTime_steps).comp hL).comp (by fun_prop)
    have hP : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hRlen : ComputableInPolyTime (fun p : List Bool × List Bool => R p.1.length)
        (encPair encBits encBits) encUnary := hR.comp (by fun_prop)
    have hbits := computableInPolyTime_extractAdaptiveBits B mkQuery hmk hP hRlen
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    exact hpost.comp ((ComputableInPolyTime.fst _ _).prod hbits)
  qWidth_le_width _ := Nat.zero_le _

@[simp]
theorem adaptiveBitLoop_qWidth (B : QPTAlgorithm) (R L : ℕ → ℕ)
    (mkQuery : List Bool × List Bool → List Bool)
    (post : List Bool × List Bool → List Bool)
    (hR hL hmk hpost) (n : ℕ) :
    (adaptiveBitLoop B R L mkQuery post hR hL hmk hpost).qWidth n = 0 := by
  rfl

private theorem extractAdaptiveBits_append (B : QPTAlgorithm)
    (mkQuery : List Bool × List Bool → List Bool) (L P : ℕ) (x : List Bool)
    (hS : ∀ q : List Bool, q.length ≤ L → B.steps q.length ≤ P)
    (hmkL : ∀ bs : List Bool, (mkQuery (x, bs)).length ≤ L)
    {r : ℕ} (h₁ l : List Bool) (hh₁ : h₁.length = r * P) :
    extractAdaptiveBits B mkQuery P x (h₁ ++ l) r = extractAdaptiveBits B mkQuery P x h₁ r := by
  unfold extractAdaptiveBits
  have hgen : ∀ k ≤ r,
      ((List.range k).foldl
        (fun bs j => bs ++ [(B.finish (mkQuery (x, bs),
          ((h₁ ++ l).drop (j * P)).take (B.steps (mkQuery (x, bs)).length))).headD false]) []) =
      ((List.range k).foldl
        (fun bs j => bs ++ [(B.finish (mkQuery (x, bs),
          (h₁.drop (j * P)).take (B.steps (mkQuery (x, bs)).length))).headD false]) []) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_succ_le hk)]
      set bs := (List.range k).foldl _ []
      have hlen : B.steps (mkQuery (x, bs)).length ≤ P := hS _ (hmkL bs)
      have hkP : k * P ≤ h₁.length := by rw [hh₁]; exact Nat.mul_le_mul_right P (Nat.le_of_lt hk)
      have hrem : B.steps (mkQuery (x, bs)).length ≤ h₁.length - k * P := by
        rw [hh₁]
        have : (k + 1) * P ≤ r * P := Nat.mul_le_mul_right P hk
        rw [Nat.succ_mul] at this
        omega
      have hdrop : (h₁ ++ l).drop (k * P) = h₁.drop (k * P) ++ l :=
        List.drop_append_of_le_length hkP
      have htake : (h₁.drop (k * P) ++ l).take (B.steps (mkQuery (x, bs)).length) =
          (h₁.drop (k * P)).take (B.steps (mkQuery (x, bs)).length) :=
        List.take_append_of_le_length (by simpa using hrem)
      rw [hdrop, htake]
  exact hgen r le_rfl

/-- Exact iterated-bind semantics of `adaptiveBitLoop`. -/
theorem classicalOutputPMF_adaptiveBitLoop (B : QPTAlgorithm)
    (R L : ℕ → ℕ) (mkQuery : List Bool × List Bool → List Bool)
    (post : List Bool × List Bool → List Bool)
    (hR hL hmk hpost) (O : QuantumOracle) (x : List Bool)
    (hLen : ∀ bs : List Bool, bs.length < R x.length → (mkQuery (x, bs)).length ≤ L x.length) :
    (adaptiveBitLoop B R L mkQuery post hR hL hmk hpost).classicalOutputPMF O x =
      (iteratedBitPMF
        (fun bs => (B.classicalOutputPMF O (mkQuery (x, bs))).map (·.headD false))
        (R x.length)).map (fun bs => post (x, bs)) := by
  let A := adaptiveBitLoop B R L mkQuery post hR hL hmk hpost
  let W := maxUpTo B.width (L x.length)
  let S := maxUpTo B.steps (L x.length)
  let P := S + 2 * W + 1
  have hPpos : 0 < P := by omega
  let stepPMF : List Bool → PMF Bool :=
    fun bs => (B.classicalOutputPMF O (mkQuery (x, bs))).map (·.headD false)
  have hrounds : ∀ r ≤ R x.length,
      (∀ h : Fin (r * P) → Bool,
        ∃ c : ℂ, A.evalBranch O x (ket fun _ => false) (r * P) h = c • ket (fun _ => false)) ∧
      (∀ g : List Bool → ENNReal,
        ∑ h : Fin (r * P) → Bool,
          ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (r * P) h‖ ^ 2) *
            g (extractAdaptiveBits B mkQuery P x (List.ofFn h) r) =
        ∑' bs, iteratedBitPMF stepPMF r bs * g bs) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun h => ⟨1, by
        rw [evalBranch_cast A O x _ (Nat.zero_mul P).symm, QPTAlgorithm.evalBranch_zero,
          initState_ket_false, one_smul]⟩, fun g => ?_⟩
      have h0 : ∀ h : Fin (0 * P) → Bool,
          ‖A.evalBranch O x (ket fun _ => false) (0 * P) h‖ ^ 2 = 1 := fun h => by
        rw [evalBranch_cast A O x _ (Nat.zero_mul P).symm, QPTAlgorithm.evalBranch_zero,
          initState_ket_false, norm_ket, one_pow]
      have hout0 : ∀ h : Fin (0 * P) → Bool,
          extractAdaptiveBits B mkQuery P x (List.ofFn h) 0 = [] := fun _ => rfl
      simp_rw [h0, hout0]
      simp [iteratedBitPMF]
    | succ r ih =>
      have ihr := ih (Nat.le_of_succ_le hr)
      have hmul : (r + 1) * P = r * P + P := Nat.succ_mul r P
      have hprefix_append : ∀ (h₁ : Fin (r * P) → Bool) (l : List Bool),
          extractAdaptiveBits B mkQuery P x (List.ofFn h₁ ++ l) r =
            extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r := fun h₁ l => by
        -- Prove directly by induction on `k ≤ r` using `hLen` for `bs.length < r < R x.length`
        unfold extractAdaptiveBits
        have hgen : ∀ k ≤ r,
            ((List.range k).foldl
              (fun bs j => bs ++ [(B.finish (mkQuery (x, bs),
                ((List.ofFn h₁ ++ l).drop (j * P)).take
                  (B.steps (mkQuery (x, bs)).length))).headD false]) []) =
            ((List.range k).foldl
              (fun bs j => bs ++ [(B.finish (mkQuery (x, bs),
                ((List.ofFn h₁).drop (j * P)).take
                  (B.steps (mkQuery (x, bs)).length))).headD false]) []) := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [ihk (Nat.le_of_succ_le hk)]
            set bs := (List.range k).foldl _ []
            have hbs_len : bs.length = k := by
              rw [length_foldl_snoc_bit]; simp
            have hqlen : (mkQuery (x, bs)).length ≤ L x.length := hLen bs (by omega)
            have hBs_le : B.steps (mkQuery (x, bs)).length ≤ P :=
              (le_maxUpTo B.steps hqlen).trans (by omega)
            have hkP : k * P ≤ (List.ofFn h₁).length := by
              simp only [List.length_ofFn]
              exact Nat.mul_le_mul_right P (Nat.le_of_lt hk)
            have hrem : B.steps (mkQuery (x, bs)).length ≤ (List.ofFn h₁).length - k * P := by
              simp only [List.length_ofFn]
              have : (k + 1) * P ≤ r * P := Nat.mul_le_mul_right P hk
              rw [Nat.succ_mul] at this
              omega
            have hdrop : (List.ofFn h₁ ++ l).drop (k * P) = (List.ofFn h₁).drop (k * P) ++ l :=
              List.drop_append_of_le_length hkP
            have htake : ((List.ofFn h₁).drop (k * P) ++ l).take
                  (B.steps (mkQuery (x, bs)).length) =
                ((List.ofFn h₁).drop (k * P)).take (B.steps (mkQuery (x, bs)).length) :=
              List.take_append_of_le_length (by simpa using hrem)
            rw [hdrop, htake]
        exact hgen r le_rfl
      have hsplit_run : ∀ (h₁ : Fin (r * P) → Bool) (u : Fin P → Bool),
          let bs := extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r
          A.evalBranch O x (ket fun _ => false) (r * P + P) (appendBits h₁ u) =
            runSteps O W (paddedRoundStep B W S (mkQuery (x, bs)))
              (A.evalBranch O x (ket fun _ => false) (r * P) h₁) P u := fun h₁ u => by
        rw [runSteps_evalBranch, runSteps_append, ← runSteps_evalBranch]
        refine runSteps_congr O W _ (fun l hl => ?_) u
        have hlen : (List.ofFn h₁ ++ l).length = r * P + l.length := by simp
        have hdiv : (r * P + l.length) / P = r := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPpos, Nat.div_eq_of_lt hl, Nat.zero_add]
        have hdrop : (List.ofFn h₁ ++ l).drop (r * P) = l := by
          rw [List.drop_append_of_le_length (by simp)]; simp
        simp only [A, adaptiveBitLoop, W, S, P, hlen, hdiv, hdrop, hprefix_append h₁ l]
      have hsplit_bits : ∀ (h₁ : Fin (r * P) → Bool) (u : Fin P → Bool),
          let bs := extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r
          let q := mkQuery (x, bs)
          extractAdaptiveBits B mkQuery P x (List.ofFn (appendBits h₁ u ∘ Fin.cast hmul)) (r + 1) =
            bs ++ [(B.finish (q, (List.ofFn u).take (B.steps q.length))).headD false] := by
        intro h₁ u
        have hof : List.ofFn (appendBits h₁ u ∘ Fin.cast hmul) = List.ofFn h₁ ++ List.ofFn u := by
          rw [← listOfFn_appendBits]
          apply List.ext_getElem
          · simp [hmul]
          · intro i hi₁ hi₂
            simp only [List.getElem_ofFn, Function.comp_apply]
            congr 1
        rw [hof]
        dsimp only
        conv_lhs =>
          unfold extractAdaptiveBits
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hfold_eq :
            (List.range r).foldl
              (fun bs j =>
                let q := mkQuery (x, bs)
                let seg := ((List.ofFn h₁ ++ List.ofFn u).drop (j * P)).take (B.steps q.length)
                bs ++ [(B.finish (q, seg)).headD false])
              [] = extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r :=
          hprefix_append h₁ (List.ofFn u)
        simp only [hfold_eq]
        rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp),
          List.nil_append]
      have hbs_len : ∀ h₁ : Fin (r * P) → Bool,
          (extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r).length = r := fun h₁ => by
        unfold extractAdaptiveBits
        rw [length_foldl_snoc_bit]
        simp
      constructor
      · intro h
        let h₁ : Fin (r * P) → Bool := fun i => h ⟨i.val, by omega⟩
        let u : Fin P → Bool := fun i => h ⟨r * P + i.val, by omega⟩
        have hEq : h ∘ Fin.cast hmul.symm = appendBits h₁ u := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [appendBits_castAdd, Function.comp_apply, h₁]; congr 1
          · simp only [appendBits_natAdd, Function.comp_apply, u]; congr 1
        obtain ⟨c, hc⟩ := ihr.1 h₁
        let bs := extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r
        have hqlen : (mkQuery (x, bs)).length ≤ L x.length :=
          hLen bs (by rw [hbs_len h₁]; omega)
        obtain ⟨amp, hamp_run, _⟩ :=
          runSteps_paddedRound B O (mkQuery (x, bs))
            (le_maxUpTo B.width hqlen) (le_maxUpTo B.steps hqlen)
        refine ⟨c * amp u, ?_⟩
        rw [evalBranch_cast A O x _ hmul.symm, hEq, hsplit_run]
        calc runSteps O W (paddedRoundStep B W S (mkQuery (x, bs)))
              (A.evalBranch O x (ket fun _ => false) (r * P) h₁) P u
            = runSteps O W (paddedRoundStep B W S (mkQuery (x, bs)))
                (c • ket fun _ => false) P u :=
                congrArg (fun v : Qubits W =>
                  runSteps O W (paddedRoundStep B W S (mkQuery (x, bs))) v P u) hc
          _ = c • runSteps O W (paddedRoundStep B W S (mkQuery (x, bs)))
                (ket fun _ => false) P u :=
                runSteps_smul O W (paddedRoundStep B W S (mkQuery (x, bs)))
                  c (ket fun _ => false) P u
          _ = (c * amp u) • ket fun _ => false := by rw [hamp_run, smul_smul]
      · intro g
        let e : (Fin (r * P) → Bool) × (Fin P → Bool) ≃ (Fin ((r + 1) * P) → Bool) :=
          (appendBitsEquiv (r * P) P).trans
            (Equiv.arrowCongr (finCongr hmul.symm) (Equiv.refl Bool))
        rw [← e.sum_comp, Fintype.sum_prod_type]
        have hstep_sum : ∀ h₁ : Fin (r * P) → Bool,
            let bs := extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r
            (∑ u : Fin P → Bool,
              ENNReal.ofReal
                (‖A.evalBranch O x (ket fun _ => false) ((r + 1) * P) (e (h₁, u))‖ ^ 2) *
                  g (extractAdaptiveBits B mkQuery P x (List.ofFn (e (h₁, u))) (r + 1))) =
            ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (r * P) h₁‖ ^ 2) *
              ∑' b, stepPMF bs b * g (bs ++ [b]) := fun h₁ => by
          let bs := extractAdaptiveBits B mkQuery P x (List.ofFn h₁) r
          let q := mkQuery (x, bs)
          have hqlen : q.length ≤ L x.length := hLen bs (by rw [hbs_len h₁]; omega)
          obtain ⟨c, hc⟩ := ihr.1 h₁
          obtain ⟨amp, hamp_run, hamp_sum⟩ :=
            runSteps_paddedRound B O q (le_maxUpTo B.width hqlen) (le_maxUpTo B.steps hqlen)
          have hnorm_c : ‖A.evalBranch O x (ket fun _ => false) (r * P) h₁‖ ^ 2 = ‖c‖ ^ 2 := by
            rw [hc, norm_smul, norm_ket, mul_one]
          have hmap_sum : ∑' b, stepPMF bs b * g (bs ++ [b]) =
              ∑' out, B.classicalOutputPMF O q out * g (bs ++ [out.headD false]) := by
            simp only [stepPMF, PMF.map_apply]
            simp_rw [← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            refine tsum_congr fun out => ?_
            rw [tsum_eq_single (out.headD false)]
            · simp only [↓reduceIte]; rfl
            · intro b hb; rw [ite_eq_right hb, zero_mul]
          dsimp only
          rw [hnorm_c, hmap_sum, ← hamp_sum (fun out => g (bs ++ [out.headD false])),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have he_eq : e (h₁, u) = appendBits h₁ u ∘ Fin.cast hmul := by
            funext i
            simp only [e, Equiv.trans_apply, appendBitsEquiv_apply, Equiv.arrowCongr_apply,
              Equiv.refl_apply, Function.comp_apply]
            rfl
          have he_cast : e (h₁, u) ∘ Fin.cast hmul.symm = appendBits h₁ u := by
            funext i; simp [he_eq]
          have hrun_u :
              A.evalBranch O x (ket fun _ => false) ((r + 1) * P) (e (h₁, u)) =
                (c * amp u) • ket fun _ => false := by
            rw [evalBranch_cast A O x _ hmul.symm, he_cast, hsplit_run]
            calc runSteps O W (paddedRoundStep B W S q)
                  (A.evalBranch O x (ket fun _ => false) (r * P) h₁) P u
                = runSteps O W (paddedRoundStep B W S q) (c • ket fun _ => false) P u :=
                    congrArg (fun v : Qubits W =>
                      runSteps O W (paddedRoundStep B W S q) v P u) hc
              _ = c • runSteps O W (paddedRoundStep B W S q) (ket fun _ => false) P u :=
                    runSteps_smul O W (paddedRoundStep B W S q) c (ket fun _ => false) P u
              _ = (c * amp u) • ket fun _ => false := by rw [hamp_run, smul_smul]
          rw [hrun_u, he_eq, hsplit_bits, norm_smul, norm_ket, mul_one, norm_mul, mul_pow,
            ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
        simp_rw [hstep_sum]
        exact (ihr.2 (fun bs => ∑' b, stepPMF bs b * g (bs ++ [b]))).trans
          (tsum_iteratedBitPMF_mul stepPMF g (r + 1)).symm
  ext y
  rw [PMF.map_apply]
  have h1 : A.classicalOutputPMF O x y =
      ∑' z, A.classicalOutputPMF O x z * (if z = y then 1 else 0) := by
    rw [tsum_eq_single y]; · simp
    · intro z hz; simp [hz]
  rw [h1, tsum_classicalOutputPMF_mul]
  have hmain := (hrounds (R x.length) le_rfl).2 (fun bs => if post (x, bs) = y then 1 else 0)
  have h2 : ∑ h : Fin (A.steps x.length) → Bool,
        ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (A.steps x.length) h‖ ^ 2) *
          (if A.finish (x, List.ofFn h) = y then 1 else 0) =
      ∑' bs, iteratedBitPMF stepPMF (R x.length) bs * (if post (x, bs) = y then 1 else 0) :=
    hmain
  rw [h2]
  refine tsum_congr fun bs => ?_
  by_cases hp : post (x, bs) = y
  · simp only [hp, ↓reduceIte, mul_one]; rfl
  · simp only [hp, Ne.symm hp, ↓reduceIte, mul_zero]

/-! ### Combinator 5: `singleSampleGen` (computational-basis sampler for a `QPTStateGenerator`) -/

/-- Convert an optional unitary instruction to a `QOp` (`none ↦ .noop`). -/
def qUnitaryOpOptionToQOp : Option QUnitaryOp → QOp
  | some (.inl g) => .gate g
  | some (.inr ws) => .oracle ws
  | none => .noop

@[fun_prop]
theorem computableInPolyTime_qUnitaryOpOptionToQOp :
    ComputableInPolyTime qUnitaryOpOptionToQOp (encOption encQUnitaryOp) encQOp := by
  have hinner : ComputableInPolyTime
      (fun p : Option QUnitaryOp × QUnitaryOp =>
        p.2.elim QOp.gate QOp.oracle)
      (encPair (encOption encQUnitaryOp) encQUnitaryOp) encQOp :=
    ComputableInPolyTime.sumElimWithInput (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_qOp_gate (ComputableInPolyTime.snd _ _))
      (computableInPolyTime_qOp_oracle (ComputableInPolyTime.snd _ _))
  have hopt := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : Option QUnitaryOp) (x : QUnitaryOp) => x.elim QOp.gate QOp.oracle)
    ComputableInPolyTime.id' (ComputableInPolyTime.const QOp.noop) hinner
  refine hopt.of_enc_eq fun o => ?_
  rcases o with _ | (g | ws) <;> rfl

/-- Compile a `QPTStateGenerator` `G` (with polynomial circuit-length bound `c * (λ + 1) ^ d`) into
a classical-input `QPTAlgorithm` that executes `G.ops k` and measures the `G.outQubits k.length`
output qubits in the computational basis. -/
def singleSampleGen (G : QPTStateGenerator) (c d : ℕ) : QPTAlgorithm where
  width lam := G.width lam
  qWidth _ := 0
  steps lam := c * (lam + 1) ^ d + G.outQubits lam
  stepOp p :=
    let k := p.1
    let h := p.2
    let B := c * (k.length + 1) ^ d
    if h.length < B then
      qUnitaryOpOptionToQOp ((G.ops k)[h.length]?)
    else
      .measure (h.length - B)
  finish p :=
    let k := p.1
    let h := p.2
    h.drop (c * (k.length + 1) ^ d)
  computableInPolyTime_width := G.computableInPolyTime_width
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := by
    have h1 : ComputableInPolyTime (fun lam : ℕ => c * (lam + 1) ^ d) encUnary encUnary := by
      fun_prop
    exact ComputableInPolyTime.unary_add.comp (h1.prod G.computableInPolyTime_outQubits)
  computableInPolyTime_stepOp := by
    have hB : ComputableInPolyTime (fun p : List Bool × List Bool => c * (p.1.length + 1) ^ d)
        (encPair encBits encBits) encUnary := by fun_prop
    have hops : ComputableInPolyTime (fun p : List Bool × List Bool => G.ops p.1)
        (encPair encBits encBits) (encList encQUnitaryOp) :=
      G.computableInPolyTime_ops.comp (ComputableInPolyTime.fst _ _)
    have hget : ComputableInPolyTime
        (fun p : List Bool × List Bool => (G.ops p.1)[p.2.length]?)
        (encPair encBits encBits) (encOption encQUnitaryOp) :=
      ComputableInPolyTime.getElem? hops (by fun_prop)
    have hbranch1 := computableInPolyTime_qUnitaryOpOptionToQOp.comp hget
    have hsub : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.length - c * (p.1.length + 1) ^ d)
        (encPair encBits encBits) encUnary := by fun_prop
    have hbranch2 := computableInPolyTime_qOp_measure hsub
    exact ComputableInPolyTime.ite_decide (by fun_prop) hbranch1 hbranch2
  computableInPolyTime_finish := by
    have hB : ComputableInPolyTime (fun p : List Bool × List Bool => c * (p.1.length + 1) ^ d)
        (encPair encBits encBits) encUnary := by fun_prop
    fun_prop
  qWidth_le_width _ := Nat.zero_le _

@[simp]
theorem singleSampleGen_qWidth (G : QPTStateGenerator) (c d n : ℕ) :
    (singleSampleGen G c d).qWidth n = 0 := by
  rfl

private theorem runSteps_unitary_list (O : QuantumOracle) (W : ℕ) (ops : List QUnitaryOp) :
    ∀ (t : ℕ), ops.length ≤ t → ∀ (v : Qubits W) (u : Fin t → Bool),
      runSteps O W (fun l => qUnitaryOpOptionToQOp ops[l.length]?) v t u =
        if ∀ i : Fin t, u i = false then evalUnitaryOps O W ops v else 0
  | 0, ht, v, u => by
    have hnil : ops = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ht)
    subst hnil
    simp [runSteps_zero]
  | t + 1, ht, v, u => by
    by_cases hlt : ops.length ≤ t
    · rw [runSteps_succ, runSteps_unitary_list O W ops t hlt v (fun i => u i.castSucc)]
      have hnone : ops[(List.ofFn fun i : Fin t => u i.castSucc).length]? = none := by
        rw [List.length_ofFn]
        exact List.getElem?_eq_none hlt
      rw [hnone]
      dsimp only [qUnitaryOpOptionToQOp]
      by_cases hlast : u (Fin.last t) = false
      · have hiff : (∀ i : Fin (t + 1), u i = false) ↔ (∀ i : Fin t, u i.castSucc = false) :=
          ⟨fun H i => H i.castSucc, fun H i => Fin.lastCases hlast H i⟩
        simp [QPTAlgorithm.stepBranch_noop, hlast, hiff]
      · have hnot : ¬ ∀ i : Fin (t + 1), u i = false := fun H => hlast (H (Fin.last t))
        simp [QPTAlgorithm.stepBranch_noop, hlast, hnot]
    · have heq : ops.length = t + 1 := by omega
      have hne : ops ≠ [] := by intro h; subst h; simp at heq
      rcases List.eq_nil_or_concat ops with rfl | ⟨initOps, lastOp, rfl⟩
      · exact (hne rfl).elim
      rw [List.concat_eq_append] at heq ⊢
      have hinit_len : initOps.length = t := by simpa using heq
      rw [runSteps_succ]
      have hcongr : runSteps O W (fun l => qUnitaryOpOptionToQOp (initOps ++ [lastOp])[l.length]?)
          v t (fun i => u i.castSucc) =
          runSteps O W (fun l => qUnitaryOpOptionToQOp initOps[l.length]?)
            v t (fun i => u i.castSucc) := by
        refine runSteps_congr O W _ (fun l hl => ?_) _
        have hl' : l.length < initOps.length := by omega
        rw [List.getElem?_append_left hl']
      rw [hcongr, runSteps_unitary_list O W initOps t (by omega) v (fun i => u i.castSucc)]
      have hget : (initOps ++ [lastOp])[(List.ofFn fun i : Fin t => u i.castSucc).length]? =
          some lastOp := by
        rw [List.length_ofFn, ← hinit_len, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      rw [hget, evalUnitaryOps_append, evalUnitaryOps_cons, evalUnitaryOps_nil]
      by_cases hlast : u (Fin.last t) = false
      · have hiff : (∀ i : Fin (t + 1), u i = false) ↔ (∀ i : Fin t, u i.castSucc = false) :=
          ⟨fun H i => H i.castSucc, fun H i => Fin.lastCases hlast H i⟩
        cases lastOp with
        | inl g =>
          by_cases hprev : ∀ i : Fin t, u i.castSucc = false
          · simp [qUnitaryOpOptionToQOp, QPTAlgorithm.stepBranch_gate, applyUnitaryOp_inl,
              hlast, hprev, hiff.mpr hprev]
          · simp [qUnitaryOpOptionToQOp, QPTAlgorithm.stepBranch_gate, hlast, hprev,
              show ¬ ∀ i : Fin (t + 1), u i = false from fun H => hprev (hiff.mp H)]
        | inr ws =>
          by_cases hprev : ∀ i : Fin t, u i.castSucc = false
          · simp [qUnitaryOpOptionToQOp, QPTAlgorithm.stepBranch_oracle, applyUnitaryOp_inr,
              hlast, hprev, hiff.mpr hprev]
          · simp [qUnitaryOpOptionToQOp, QPTAlgorithm.stepBranch_oracle, hlast, hprev,
              show ¬ ∀ i : Fin (t + 1), u i = false from fun H => hprev (hiff.mp H)]
      · have hnot : ¬ ∀ i : Fin (t + 1), u i = false := fun H => hlast (H (Fin.last t))
        cases lastOp <;>
          simp [qUnitaryOpOptionToQOp, QPTAlgorithm.stepBranch_gate,
            QPTAlgorithm.stepBranch_oracle, hlast, hnot]

private theorem runSteps_measurePrefix_embedState (O : QuantumOracle) {q W : ℕ} (hq : q ≤ W)
    (φ : Qubits q) :
    ∀ (m : ℕ) (hm : m ≤ q) (u : Fin m → Bool),
      ‖runSteps O W (fun l => .measure l.length)
          (embedState (blockEmb 0 (by simpa using hq)) (fun _ => false) φ) m u‖ ^ 2 =
        ∑ z : Fin q → Bool,
          if ∀ i : Fin m, z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = u i then
            ‖φ.ofLp z‖ ^ 2
          else 0 := by
  intro m hm u
  let emb := blockEmb 0 (by simpa using hq)
  have hcoord : ∀ (k : ℕ) (hk : k ≤ q) (v : Fin k → Bool) (y : Fin W → Bool),
      (runSteps O W (fun l => .measure l.length)
        (embedState emb (fun _ => false) φ) k v).ofLp y =
      if ∀ i : Fin k, y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hq⟩ = v i then
        (embedState emb (fun _ => false) φ).ofLp y
      else 0 := by
    intro k
    induction k with
    | zero => intro _ _ y; simp [runSteps_zero]
    | succ k ih =>
      intro hk v y
      rw [runSteps_succ]
      have hkW : k < W := lt_of_lt_of_le hk hq
      simp only [List.length_ofFn, QPTAlgorithm.stepBranch_measure, projectWire_ofLp_of_lt hkW]
      rw [ih (Nat.le_of_succ_le hk) (fun i => v i.castSucc) y]
      have hiff :
          (∀ i : Fin (k + 1), y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hq⟩ = v i) ↔
          (y ⟨k, hkW⟩ = v (Fin.last k) ∧
            ∀ i : Fin k,
              y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)) hq⟩ =
                v i.castSucc) := by
        constructor
        · intro H; exact ⟨H (Fin.last k), fun i => H i.castSucc⟩
        · rintro ⟨hl, hp⟩ i; exact Fin.lastCases hl hp i
      by_cases hy : y ⟨k, hkW⟩ = v (Fin.last k)
      · by_cases hp : ∀ i : Fin k,
            y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)) hq⟩ =
              v i.castSucc
        · simp [hy, hp, hiff.mpr ⟨hy, hp⟩]
        · simp [hy, hp, show ¬ ∀ i : Fin (k + 1),
            y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hq⟩ = v i from
            fun H => hp (hiff.mp H).2]
      · simp [hy, show ¬ ∀ i : Fin (k + 1),
            y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hq⟩ = v i from
            fun H => hy (hiff.mp H).1]
  change ‖runSteps O W (fun l => .measure l.length)
      (embedState emb (fun _ => false) φ) m u‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hcoord m hm u]
  let pad : (Fin q → Bool) → (Fin W → Bool) := fun z j =>
    if h : j.val < q then z ⟨j.val, h⟩ else false
  have hpad_inj : Function.Injective pad := fun z₁ z₂ h => by
    funext i
    have := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hq⟩
    simpa [pad, i.isLt] using this
  have hnonzero_iff : ∀ y : Fin W → Bool,
      AgreeOff emb y (fun _ => false) ↔ ∃ z : Fin q → Bool, pad z = y := fun y => by
    constructor
    · intro h
      refine ⟨y ∘ emb, ?_⟩
      funext j
      by_cases hj : j.val < q
      · simp [pad, hj, emb, blockEmb]
      · simp only [pad, hj, ↓reduceDIte]
        exact (h j fun k hk => by
          have : k.val = j.val := by simpa [emb, blockEmb, Fin.ext_iff] using hk
          omega).symm
    · rintro ⟨z, rfl⟩ j hj
      have hge : ¬ j.val < q := fun hlt => hj ⟨j.val, hlt⟩ (by ext; simp [emb, blockEmb])
      simp [pad, hge]
  have hsum_img : ∑ y : Fin W → Bool,
        ‖if ∀ i : Fin m, y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hm) hq⟩ = u i then
          (embedState emb (fun _ => false) φ).ofLp y
        else 0‖ ^ 2 =
      ∑ y ∈ Finset.univ.image pad,
        ‖if ∀ i : Fin m, y ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hm) hq⟩ = u i then
          (embedState emb (fun _ => false) φ).ofLp y
        else 0‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hnot : ¬ AgreeOff emb y (fun _ => false) := by
      rw [hnonzero_iff]
      intro ⟨z, hz⟩
      exact hy (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩)
    rw [embedState_apply, ite_eq_right hnot]
    simp
  rw [hsum_img, Finset.sum_image (fun a _ b _ h => hpad_inj h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hagree : AgreeOff emb (pad z) (fun _ => false) := (hnonzero_iff (pad z)).mpr ⟨z, rfl⟩
  have hcomp : pad z ∘ emb = z := by funext i; simp [pad, emb, blockEmb, i.isLt]
  have hcond : (∀ i : Fin m, pad z ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt hm) hq⟩ = u i) ↔
      ∀ i : Fin m, z ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = u i := by
    refine forall_congr' fun i => ?_
    simp [pad, lt_of_lt_of_le i.isLt hm]
  rw [embedState_apply, ite_eq_left hagree, hcomp]
  simp only [hcond]
  split_ifs <;> simp

/-- Exact `ENNReal` expectation under `(singleSampleGen G c d).classicalOutputPMF O (List.ofFn k)`
when `G` cleanly prepares `φ` and `c * (λ + 1) ^ d` bounds `(G.ops k).length`. -/
theorem tsum_singleSampleGen_mul (G : QPTStateGenerator) (c d : ℕ) (O : QuantumOracle)
    {φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (G.outQubits lam)}
    (hprep : G.Prepares O φ)
    (hbound : ∀ k : List Bool, (G.ops k).length ≤ c * (k.length + 1) ^ d)
    (lam : ℕ) (k : Fin lam → Bool) (g : List Bool → ENNReal) :
    ∑' y, (singleSampleGen G c d).classicalOutputPMF O (List.ofFn k) y * g y =
      ∑ z : Fin (G.outQubits lam) → Bool,
        ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z) := by
  let A := singleSampleGen G c d
  let B := c * (lam + 1) ^ d
  let q := G.outQubits lam
  let W := G.width lam
  have hklen : (List.ofFn k).length = lam := List.length_ofFn
  change ∑' y, A.classicalOutputPMF O (List.ofFn k) y * g y = _
  rw [tsum_classicalOutputPMF_mul]
  have hsteps : A.steps (List.ofFn k).length = B + q := by simp [A, singleSampleGen, B, q]
  let e : (Fin B → Bool) × (Fin q → Bool) ≃ (Fin (A.steps (List.ofFn k).length) → Bool) :=
    (appendBitsEquiv B q).trans
      (Equiv.arrowCongr (finCongr hsteps.symm) (Equiv.refl Bool))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (u : Fin B → Bool) (z : Fin q → Bool),
      ENNReal.ofReal
          (‖A.evalBranch O (List.ofFn k) (ket fun _ => false)
            (A.steps (List.ofFn k).length) (e (u, z))‖ ^ 2) *
          g (A.finish (List.ofFn k, List.ofFn (e (u, z)))) =
        if u = fun _ => false then
          ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z)
        else 0 := fun u z => by
    have hcast_e : e (u, z) = appendBits u z ∘ Fin.cast hsteps := by
      funext i
      simp only [e, Equiv.trans_apply, appendBitsEquiv_apply, Equiv.arrowCongr_apply,
        Equiv.refl_apply, Function.comp_apply]
      rfl
    have hof : List.ofFn (e (u, z)) = List.ofFn u ++ List.ofFn z := by
      rw [← listOfFn_appendBits, hcast_e]
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn, ← hklen, hsteps, List.length_ofFn]
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, Function.comp_apply]
        congr 1
    have hfin : A.finish (List.ofFn k, List.ofFn (e (u, z))) = List.ofFn z := by
      rw [hof]
      simp only [A, singleSampleGen, hklen]
      rw [List.drop_append_of_le_length (by simp [B]), List.drop_eq_nil_of_le (by simp [B]),
        List.nil_append]
    have hnorm : ‖A.evalBranch O (List.ofFn k) (ket fun _ => false)
          (A.steps (List.ofFn k).length) (e (u, z))‖ ^ 2 =
        if u = fun _ => false then ‖(φ lam k).ofLp z‖ ^ 2 else 0 := by
      have hnorm_cast : ∀ {W₁ W₂ s₁ s₂ : ℕ} (hW : W₁ = W₂) (hs : s₁ = s₂)
          (step : List Bool → QOp) (h : Fin s₁ → Bool),
          ‖runSteps O W₁ step (ket fun _ => false) s₁ h‖ =
            ‖runSteps O W₂ step (ket fun _ => false) s₂ (h ∘ Fin.cast hs.symm)‖ := by
        rintro W₁ _ s₁ _ rfl rfl step h; rfl
      have hW_eq : A.width (List.ofFn k).length = W := by simp [A, singleSampleGen, W]
      have he_back : e (u, z) ∘ Fin.cast hsteps.symm = appendBits u z := by
        funext i; simp [hcast_e]
      rw [runSteps_evalBranch, initState_ket_false A (List.ofFn k).length,
        hnorm_cast hW_eq hsteps, he_back, runSteps_append]
      have hp1 : runSteps O W (fun l => A.stepOp (List.ofFn k, l)) (ket fun _ => false) B u =
          if ∀ i : Fin B, u i = false then
            embedState (blockEmb 0 (by simpa using G.outQubits_le_width lam))
              (fun _ => false) (φ lam k)
          else 0 := by
        have hcongr1 : ∀ l : List Bool, l.length < B →
            A.stepOp (List.ofFn k, l) = qUnitaryOpOptionToQOp (G.ops (List.ofFn k))[l.length]? :=
          fun l hl => by simp [A, singleSampleGen, B, hklen, hl]
        rw [runSteps_congr O W _ hcongr1,
          runSteps_unitary_list O W (G.ops (List.ofFn k)) B
            (by simpa [B, hklen] using hbound (List.ofFn k)) (ket fun _ => false) u]
        have hrun : evalUnitaryOps O W (G.ops (List.ofFn k)) (ket fun _ => false) =
            embedState (blockEmb 0 (by simpa using G.outQubits_le_width lam))
              (fun _ => false) (φ lam k) := by
          rw [← G.runKey_eq O k, G.runKey_eq_of_prepares hprep lam k]
        rw [hrun]
      rw [hp1]
      by_cases hu : u = fun _ => false
      · have hall : ∀ i : Fin B, u i = false := fun i => by rw [hu]
        rw [ite_eq_left hall, ite_eq_left hu]
        have hcongr2 : ∀ l : List Bool, l.length < q →
            A.stepOp (List.ofFn k, List.ofFn u ++ l) = .measure l.length := fun l _ => by
          simp [A, singleSampleGen, B, hklen]
        rw [runSteps_congr O W _ hcongr2,
          runSteps_measurePrefix_embedState O (G.outQubits_le_width lam) (φ lam k) q le_rfl z]
        have hiff : ∀ z' : Fin q → Bool, (∀ i : Fin q, z' i = z i) ↔ z' = z := fun _ =>
          funext_iff.symm
        simp [hiff]
      · have hnot : ¬ ∀ i : Fin B, u i = false := fun H => hu (funext H)
        rw [ite_eq_right hnot, ite_eq_right hu, runSteps_zero_vec]
        simp
    rw [hfin, hnorm]
    by_cases hu : u = fun _ => false <;> simp [hu]
  simp_rw [hterm]
  simp [q]

/-- Existence of a classical-input sampling `QPTAlgorithm` `S` for any `QPTStateGenerator` `G`
cleanly preparing `φ`. -/
theorem exists_singleSampleGen (G : QPTStateGenerator) :
    ∃ S : QPTAlgorithm, (∀ n, S.qWidth n = 0) ∧
      ∀ (O : QuantumOracle) (φ : (lam : ℕ) → (Fin lam → Bool) → Qubits (G.outQubits lam)),
        G.Prepares O φ →
        ∀ (lam : ℕ) (k : Fin lam → Bool) (g : List Bool → ENNReal),
          ∑' y, S.classicalOutputPMF O (List.ofFn k) y * g y =
            ∑ z : Fin (G.outQubits lam) → Bool,
              ENNReal.ofReal (‖(φ lam k).ofLp z‖ ^ 2) * g (List.ofFn z) := by
  obtain ⟨c, d, hbound⟩ := G.computableInPolyTime_ops.polyBounded_length.exists_le
  refine ⟨singleSampleGen G c d, singleSampleGen_qWidth G c d, fun O φ hprep lam k g => ?_⟩
  refine tsum_singleSampleGen_mul G c d O hprep (fun l => ?_) lam k g
  have hlen := length_le_length_encList encQUnitaryOp (G.ops l)
  exact hlen.trans (by simpa [encBits_apply] using hbound l)

end Papers.arxiv_2402_13324
