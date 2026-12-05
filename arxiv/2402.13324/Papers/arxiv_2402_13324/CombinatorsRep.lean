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

public import Papers.arxiv_2402_13324.Combinators

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Padded Reset Rounds, Parallel Repetition, and BQP Amplification

Builds on `Combinators` to provide:

* `paddedRoundStep` and `runSteps_paddedRound`: executing one classical-input `QPTAlgorithm` inside
  a uniformly padded width/step window followed by full register reset, yielding exact `ENNReal`
  expectation transfer.
* `iidListPMF` and `iidListPMF_countP_toReal`: exact i.i.d. list distribution and Bernoulli-sum
  correspondence.
* `repeatCall` and `classicalOutputPMF_repeatCall`: `R(n)` independent reset invocations of a
  classical-input `QPTAlgorithm`.
* `amplifyBQP`, `amplifyBQP_yes`, `amplifyBQP_no`: majority-vote amplification of `PromiseBQP^O`
  algorithms with exponential error bound `exp (-R / 18)`.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM Finset
open scoped NNReal BigOperators

/-! ### Single padded execution round with register reset -/

/-- Step function for a single padded execution of classical-input `B` on query `q` inside a
register of width `W ≥ B.width q.length`, step budget `S ≥ B.steps q.length`, followed by a full
`2 * W` measure-and-reset and 1 trailing `.noop` (total `P = S + 2 * W + 1` steps). -/
def paddedRoundStep (B : QPTAlgorithm) (W S : ℕ) (q : List Bool) (l : List Bool) : QOp :=
  let k := l.length
  if k < B.steps q.length then
    sanitizeOp (B.width q.length) (B.stepOp (q, l))
  else if k < S then
    .noop
  else if k < S + 2 * W then
    resetOp (l.drop S)
  else
    .noop

/-- Polynomial-time computability of `paddedRoundStep`. -/
theorem computableInPolyTime_paddedRoundStep {α : Type} {encA : α ↪ List Bool}
    (B : QPTAlgorithm) {W S : α → ℕ} {q h : α → List Bool}
    (hW : ComputableInPolyTime W encA encUnary)
    (hS : ComputableInPolyTime S encA encUnary)
    (hq : ComputableInPolyTime q encA encBits)
    (hh : ComputableInPolyTime h encA encBits) :
    ComputableInPolyTime (fun a => paddedRoundStep B (W a) (S a) (q a) (h a)) encA encQOp := by
  unfold paddedRoundStep
  have hBs : ComputableInPolyTime (fun a => B.steps (q a).length) encA encUnary :=
    B.computableInPolyTime_steps.comp (by fun_prop)
  have hBw : ComputableInPolyTime (fun a => B.width (q a).length) encA encUnary :=
    B.computableInPolyTime_width.comp (by fun_prop)
  have hst := computableInPolyTime_sanitizeOp.comp
    (hBw.prod (B.computableInPolyTime_stepOp.comp (hq.prod hh)))
  have hdrop : ComputableInPolyTime (fun a => (h a).drop (S a)) encA encBits := by fun_prop
  have hrst := computableInPolyTime_resetOp.comp hdrop
  refine ComputableInPolyTime.ite_decide (by fun_prop) hst ?_
  refine ComputableInPolyTime.ite_decide (by fun_prop) (ComputableInPolyTime.const QOp.noop) ?_
  exact ComputableInPolyTime.ite_decide (by fun_prop) hrst (ComputableInPolyTime.const QOp.noop)

/-- Unnormalized `ENNReal` expectation under `B.classicalOutputPMF O q`. -/
theorem tsum_classicalOutputPMF_mul (B : QPTAlgorithm) (O : QuantumOracle) (q : List Bool)
    (g : List Bool → ENNReal) :
    ∑' z, B.classicalOutputPMF O q z * g z =
      ∑ h : Fin (B.steps q.length) → Bool,
        ENNReal.ofReal (‖B.evalBranch O q (ket fun _ => false) (B.steps q.length) h‖ ^ 2) *
          g (B.finish (q, List.ofFn h)) := by
  rw [QPTAlgorithm.classicalOutputPMF_eq, QPTAlgorithm.outputPMF_eq_map]
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [QPTAlgorithm.transcriptPMF_apply, tsum_eq_single (B.finish (q, List.ofFn h))]
  · simp
  · intro z hz
    simp [hz]

/-- Executing one padded reset round starting from `|0^W⟩` leaves the register in a scalar multiple
of `|0^W⟩`, and summing any `ENNReal`-valued function of `B.finish` weighted by squared norm equals
the exact expectation over `B.classicalOutputPMF O q`. -/
theorem runSteps_paddedRound (B : QPTAlgorithm)
    (O : QuantumOracle) {W S : ℕ} (q : List Bool)
    (hW : B.width q.length ≤ W) (hS : B.steps q.length ≤ S) :
    ∃ amp : (Fin (S + 2 * W + 1) → Bool) → ℂ,
      (∀ u, runSteps O W (paddedRoundStep B W S q) (ket fun _ => false) (S + 2 * W + 1) u =
        amp u • ket (fun _ => false)) ∧
      (∀ g : List Bool → ENNReal,
        ∑ u : Fin (S + 2 * W + 1) → Bool,
          ENNReal.ofReal (‖amp u‖ ^ 2) * g (B.finish (q, (List.ofFn u).take (B.steps q.length))) =
        ∑' z, B.classicalOutputPMF O q z * g z) := by
  let s := B.steps q.length
  let w := B.width q.length
  let amp : (Fin (S + 2 * W + 1) → Bool) → ℂ := fun u =>
    let hB : Fin s → Bool := fun i => u ⟨i.val, by omega⟩
    let hPad : Fin (S - s) → Bool := fun i => u ⟨s + i.val, by omega⟩
    let hRst : Fin (2 * W) → Bool := fun i => u ⟨S + i.val, by omega⟩
    let bEnd : Bool := u ⟨S + 2 * W, by omega⟩
    if (∀ i : Fin (S - s), hPad i = false) ∧
        (∀ i : Fin W, oddBits W hRst i = false) ∧ bEnd = false then
      (embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
        (B.evalBranch O q (ket fun _ => false) s hB)).ofLp (evenBits W hRst)
    else 0
  refine ⟨amp, ?_, ?_⟩
  · intro u
    let hB : Fin s → Bool := fun i => u ⟨i.val, by omega⟩
    let hPad : Fin (S - s) → Bool := fun i => u ⟨s + i.val, by omega⟩
    let hRst : Fin (2 * W) → Bool := fun i => u ⟨S + i.val, by omega⟩
    let bEnd : Bool := u ⟨S + 2 * W, by omega⟩
    rw [runSteps_succ]
    have hlast_op : paddedRoundStep B W S q
        (List.ofFn fun i : Fin (S + 2 * W) => u i.castSucc) = .noop := by
      unfold paddedRoundStep
      have hlen : (List.ofFn fun i : Fin (S + 2 * W) => u i.castSucc).length = S + 2 * W := by simp
      rw [hlen]
      simp [show ¬ S + 2 * W < B.steps q.length by omega, show ¬ S + 2 * W < S by omega]
    rw [hlast_op]
    let uS : Fin S → Bool := fun i => u ⟨i.val, by omega⟩
    have hcast_eq : (fun i : Fin (S + 2 * W) => u i.castSucc) = appendBits uS hRst := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [appendBits_castAdd, uS]; congr 1
      · simp only [appendBits_natAdd, hRst]; congr 1
    rw [hcast_eq, runSteps_append]
    have hrst_op : ∀ l : List Bool, l.length < 2 * W →
        paddedRoundStep B W S q (List.ofFn uS ++ l) = resetOp l := fun l hl => by
      have hlen : (List.ofFn uS ++ l).length = S + l.length := by simp
      have hdrop : (List.ofFn uS ++ l).drop S = l := by
        rw [List.drop_append_of_le_length (by simp)]; simp
      unfold paddedRoundStep
      rw [hlen, hdrop]
      simp [show ¬ S + l.length < B.steps q.length by omega,
        show ¬ S + l.length < S by omega, show S + l.length < S + 2 * W by omega]
    rw [runSteps_congr O W _ hrst_op, runSteps_resetOp_full O]
    have hS_eq : s + (S - s) = S := by omega
    have huS_run : runSteps O W (paddedRoundStep B W S q) (ket fun _ => false) S uS =
        if ∀ i : Fin (S - s), hPad i = false then
          embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
            (B.evalBranch O q (ket fun _ => false) s hB)
        else 0 := by
      have huS_eq : uS ∘ Fin.cast hS_eq = appendBits hB hPad := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [uS, hB]
        · simp [uS, hPad]
      rw [runSteps_cast O W _ _ hS_eq, huS_eq, runSteps_append]
      have hpad_op : ∀ l : List Bool, l.length < S - s →
          paddedRoundStep B W S q (List.ofFn hB ++ l) = .noop := fun l hl => by
        have hlen : (List.ofFn hB ++ l).length = s + l.length := by simp
        unfold paddedRoundStep
        rw [hlen]
        simp [show ¬ s + l.length < B.steps q.length by omega,
          show s + l.length < S by omega]
      rw [runSteps_congr O W _ hpad_op, runSteps_noop O W _ _ (fun _ _ => rfl)]
      have hB_op : ∀ l : List Bool, l.length < s →
          paddedRoundStep B W S q l = sanitizeOp w (B.stepOp (q, l)) := fun l hl => by
        unfold paddedRoundStep
        simp [s, w, hl]
      rw [runSteps_congr O W _ hB_op, ← embedState_ket_false hW,
        runSteps_sanitize_embedState O hW, runSteps_evalBranch,
        initState_ket_false B q.length]
    rw [huS_run]
    have hlast_val : u (Fin.last (S + 2 * W)) = bEnd := rfl
    rw [hlast_val, QPTAlgorithm.stepBranch_noop]
    by_cases hp : ∀ i : Fin (S - s), hPad i = false
    · by_cases ho : ∀ i : Fin W, oddBits W hRst i = false
      · by_cases hb : bEnd = false
        · dsimp only [amp, hB, hPad, hRst, bEnd] at hp ho hb ⊢
          simp [hp, ho, hb]
        · dsimp only [amp, hB, hPad, hRst, bEnd] at hp ho hb ⊢
          simp [hp, ho, hb]
      · dsimp only [amp, hB, hPad, hRst, bEnd] at hp ho ⊢
        simp [hp, ho]
    · dsimp only [amp, hB, hPad, hRst, bEnd] at hp ⊢
      simp [hp]
  · intro g
    rw [tsum_classicalOutputPMF_mul]
    let e1 : (Fin s → Bool) × (Fin (S - s) → Bool) ≃ (Fin S → Bool) :=
      (appendBitsEquiv s (S - s)).trans
        (Equiv.arrowCongr (finCongr (by omega : s + (S - s) = S)) (Equiv.refl Bool))
    let e2 : (Fin S → Bool) × (Fin (2 * W) → Bool) ≃ (Fin (S + 2 * W) → Bool) :=
      appendBitsEquiv S (2 * W)
    let e3 : (Fin (S + 2 * W) → Bool) × Bool ≃ (Fin (S + 2 * W + 1) → Bool) :=
      (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) Bool).symm).trans
        (appendBitsEquiv (S + 2 * W) 1)
    let eAssoc :
        (Fin s → Bool) × (Fin (S - s) → Bool) × (Fin W → Bool) × (Fin W → Bool) × Bool ≃
        (((Fin s → Bool) × (Fin (S - s) → Bool)) ×
          ((Fin W → Bool) × (Fin W → Bool))) × Bool :=
      { toFun := fun ⟨a, b, c, d, e⟩ => (((a, b), (c, d)), e)
        invFun := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, e⟩ => (a, b, c, d, e)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eTotal :=
      eAssoc.trans <|
        ((Equiv.prodCongr e1 (evenOddEquiv W).symm).trans e2 |>.prodCongr (Equiv.refl Bool)).trans
          e3
    rw [← eTotal.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have htake : ∀ (hB : Fin s → Bool) (hPad : Fin (S - s) → Bool)
        (ev od : Fin W → Bool) (b : Bool),
        (List.ofFn (eTotal (hB, hPad, ev, od, b))).take (B.steps q.length) = List.ofFn hB := by
      intro hB hPad ev od b
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        simp only [List.length_ofFn] at hi₂
        simp only [List.getElem_take, List.getElem_ofFn]
        have h1 : eTotal (hB, hPad, ev, od, b) ⟨i, by omega⟩ =
            e2 (e1 (hB, hPad), (evenOddEquiv W).symm (ev, od)) ⟨i, by omega⟩ := by
          simp only [eTotal, eAssoc, e3, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
            Equiv.refl_apply, Prod.map_apply, appendBitsEquiv_apply]
          rw [show (⟨i, by omega⟩ : Fin (S + 2 * W + 1)) = Fin.castAdd 1 ⟨i, by omega⟩ from rfl,
            appendBits_castAdd]
        have h2 : e2 (e1 (hB, hPad), (evenOddEquiv W).symm (ev, od)) ⟨i, by omega⟩ =
            e1 (hB, hPad) ⟨i, by omega⟩ := by
          simp only [e2, appendBitsEquiv_apply]
          rw [show (⟨i, by omega⟩ : Fin (S + 2 * W)) = Fin.castAdd (2 * W) ⟨i, by omega⟩ from rfl,
            appendBits_castAdd]
        have h3 : e1 (hB, hPad) ⟨i, by omega⟩ = hB ⟨i, hi₂⟩ := by
          simp only [e1, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.refl_apply, appendBitsEquiv_apply]
          rw [show (finCongr (by omega : s + (S - s) = S)).symm ⟨i, by omega⟩ =
              Fin.castAdd (S - s) ⟨i, hi₂⟩ from rfl, appendBits_castAdd]
        rw [h1, h2, h3]
    have hamp_eval : ∀ (hB : Fin s → Bool) (hPad : Fin (S - s) → Bool)
        (ev od : Fin W → Bool) (b : Bool),
        amp (eTotal (hB, hPad, ev, od, b)) =
          if hPad = (fun _ => false) ∧ od = (fun _ => false) ∧ b = false then
            (embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
              (B.evalBranch O q (ket fun _ => false) s hB)).ofLp ev
          else 0 := by
      intro hB hPad ev od b
      let u := eTotal (hB, hPad, ev, od, b)
      have huB : (fun i : Fin s => u ⟨i.val, by omega⟩) = hB := by
        funext i
        have hget : ((List.ofFn u).take (B.steps q.length))[i.val]'(by simp; omega) =
            (List.ofFn hB)[i.val]'(by simp) := by
          simp only [u, htake]
        simpa only [List.getElem_take, List.getElem_ofFn] using hget
      have huPad : ∀ i : Fin (S - s), u ⟨s + i.val, by omega⟩ = hPad i := by
        intro i
        have h1 : u ⟨s + i.val, by omega⟩ =
            e2 (e1 (hB, hPad), (evenOddEquiv W).symm (ev, od)) ⟨s + i.val, by omega⟩ := by
          simp only [u, eTotal, eAssoc, e3, Equiv.trans_apply, Equiv.coe_fn_mk,
            Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, appendBitsEquiv_apply]
          rw [show (⟨s + i.val, by omega⟩ : Fin (S + 2 * W + 1)) =
              Fin.castAdd 1 ⟨s + i.val, by omega⟩ from rfl, appendBits_castAdd]
        have h2 : e2 (e1 (hB, hPad), (evenOddEquiv W).symm (ev, od)) ⟨s + i.val, by omega⟩ =
            e1 (hB, hPad) ⟨s + i.val, by omega⟩ := by
          simp only [e2, appendBitsEquiv_apply]
          rw [show (⟨s + i.val, by omega⟩ : Fin (S + 2 * W)) =
              Fin.castAdd (2 * W) ⟨s + i.val, by omega⟩ from rfl, appendBits_castAdd]
        have h3 : e1 (hB, hPad) ⟨s + i.val, by omega⟩ = hPad i := by
          simp only [e1, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.refl_apply, appendBitsEquiv_apply]
          rw [show (finCongr (by omega : s + (S - s) = S)).symm ⟨s + i.val, by omega⟩ =
              Fin.natAdd s i by ext; simp, appendBits_natAdd]
        rw [h1, h2, h3]
      have huRst : (fun i : Fin (2 * W) => u ⟨S + i.val, by omega⟩) =
          (evenOddEquiv W).symm (ev, od) := by
        funext i
        have h1 : u ⟨S + i.val, by omega⟩ =
            e2 (e1 (hB, hPad), (evenOddEquiv W).symm (ev, od)) ⟨S + i.val, by omega⟩ := by
          simp only [u, eTotal, eAssoc, e3, Equiv.trans_apply, Equiv.coe_fn_mk,
            Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, appendBitsEquiv_apply]
          rw [show (⟨S + i.val, by omega⟩ : Fin (S + 2 * W + 1)) =
              Fin.castAdd 1 ⟨S + i.val, by omega⟩ from rfl, appendBits_castAdd]
        have h2 : e2 (e1 (hB, hPad), (evenOddEquiv W).symm (ev, od)) ⟨S + i.val, by omega⟩ =
            (evenOddEquiv W).symm (ev, od) i := by
          simp only [e2, appendBitsEquiv_apply]
          rw [show (⟨S + i.val, by omega⟩ : Fin (S + 2 * W)) = Fin.natAdd S i by ext; simp,
            appendBits_natAdd]
        rw [h1, h2]
      have hub : u ⟨S + 2 * W, by omega⟩ = b := by
        simp only [u, eTotal, eAssoc, e3, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
          Equiv.refl_apply, Prod.map_apply, appendBitsEquiv_apply]
        rw [show (⟨S + 2 * W, by omega⟩ : Fin (S + 2 * W + 1)) =
            Fin.natAdd (S + 2 * W) 0 by ext; simp, appendBits_natAdd]
        rfl
      have hev : evenBits W ((evenOddEquiv W).symm (ev, od)) = ev :=
        evenBits_evenOddEquiv_symm W ev od
      have hod : oddBits W ((evenOddEquiv W).symm (ev, od)) = od :=
        oddBits_evenOddEquiv_symm W ev od
      dsimp only [amp]
      change (if (∀ i : Fin (S - s), u ⟨s + i.val, by omega⟩ = false) ∧
          (∀ i : Fin W, oddBits W (fun i => u ⟨S + i.val, by omega⟩) i = false) ∧
          u ⟨S + 2 * W, by omega⟩ = false then
        ((embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
          (B.evalBranch O q (ket fun _ => false) s (fun i => u ⟨i.val, by omega⟩))).ofLp
            (evenBits W (fun i => u ⟨S + i.val, by omega⟩))) else 0) = _
      simp_rw [huPad]
      rw [huB, huRst, hub, hev, hod]
      simp [funext_iff]
    simp_rw [htake, hamp_eval]
    refine Finset.sum_congr rfl fun hB _ => ?_
    have hinner : ∀ (hPad : Fin (S - s) → Bool) (ev : Fin W → Bool),
        (∑ od : Fin W → Bool, ∑ b : Bool,
          ENNReal.ofReal (‖if hPad = (fun _ => false) ∧ od = (fun _ => false) ∧ b = false then
            (embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
              (B.evalBranch O q (ket fun _ => false) s hB)).ofLp ev
            else 0‖ ^ 2) * g (B.finish (q, List.ofFn hB))) =
        if hPad = fun _ => false then
          ENNReal.ofReal (‖(embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
            (B.evalBranch O q (ket fun _ => false) s hB)).ofLp ev‖ ^ 2) *
              g (B.finish (q, List.ofFn hB))
        else 0 := fun hPad ev => by
      by_cases hp : hPad = fun _ => false
      · simp only [hp, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp
        · intro od _ hod; simp [hod]
        · simp
      · simp [hp]
    simp_rw [hinner]
    have hsum_ev : ∀ hPad : Fin (S - s) → Bool,
        (∑ ev : Fin W → Bool,
          if hPad = fun _ => false then
            ENNReal.ofReal (‖(embedState (blockEmb 0 (by simpa using hW)) (fun _ => false)
              (B.evalBranch O q (ket fun _ => false) s hB)).ofLp ev‖ ^ 2) *
                g (B.finish (q, List.ofFn hB))
          else 0) =
        if hPad = fun _ => false then
          ENNReal.ofReal (‖B.evalBranch O q (ket fun _ => false) s hB‖ ^ 2) *
            g (B.finish (q, List.ofFn hB))
        else 0 := fun hPad => by
      by_cases hp : hPad = fun _ => false
      · simp only [hp, ↓reduceIte, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map]
      · simp [hp]
    simp_rw [hsum_ev]
    simp [s]

/-! ### Combinator 2: `repeatCall` and `amplifyBQP` -/

/-- `R` independent identically distributed draws from `p : PMF α`, collected into a list of
length `R`. -/
noncomputable def iidListPMF {α : Type*} (p : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | r + 1 => (iidListPMF p r).bind fun xs => p.map fun y => xs ++ [y]

theorem tsum_iidListPMF_mul {α : Type*} (p : PMF α) (g : List α → ENNReal) :
    ∀ r : ℕ,
      ∑' xs, iidListPMF p r xs * g xs =
        match r with
        | 0 => g []
        | r' + 1 => ∑' xs, iidListPMF p r' xs * ∑' y, p y * g (xs ++ [y])
  | 0 => by simp [iidListPMF]
  | r + 1 => by
    simp only [iidListPMF, PMF.bind_apply, PMF.map_apply]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun xs => ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    congr 1
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    rw [tsum_eq_single (xs ++ [y])]
    · simp
    · intro z hz; simp [hz]

theorem length_of_mem_support_iidListPMF {α : Type*} (p : PMF α) :
    ∀ {r : ℕ} {xs : List α}, xs ∈ (iidListPMF p r).support → xs.length = r
  | 0, xs, h => by
    simp only [iidListPMF, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | r + 1, xs, h => by
    simp only [iidListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    rcases h with ⟨ys, hys, z, _, rfl⟩
    have := length_of_mem_support_iidListPMF p hys
    simp [this]

/-- Relating `iidListPMF p R` mapped through a Boolean test `test : α → Bool` to the discrete
Bernoulli product measure `bernWeight`. -/
theorem iidListPMF_countP_toReal {α : Type*} (p : PMF α) (test : α → Bool) (R : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((iidListPMF p R).map (fun xs => decide (P (xs.countP test))) true).toReal =
      ∑ v : Fin R → Bool,
        if P (countTrue v) then bernWeight ((p.map test) true).toReal v else 0 := by
  let q : ℝ := ((p.map test) true).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (p.map test) true)
  have hpt : (p.map test) true = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hpf : (p.map test) false = ENNReal.ofReal (1 - q) := by
    have hsum : (p.map test) true + (p.map test) false = 1 := by
      have := (p.map test).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at this
      exact this
    have h1 : (p.map test) false = 1 - (p.map test) true :=
      ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact hsum)
    rw [h1, hpt, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hq0]
  have hgeneral : ∀ (r : ℕ) (f : ℕ → ENNReal),
      ∑' xs, iidListPMF p r xs * f (xs.countP test) =
        ∑ v : Fin r → Bool, ENNReal.ofReal (bernWeight q v) * f (countTrue v) := by
    intro r
    induction r with
    | zero =>
      intro f
      simp [iidListPMF, bernWeight_eq, countTrue_eq]
    | succ r ih =>
      intro f
      rw [tsum_iidListPMF_mul]
      have hinner : ∀ xs : List α,
          ∑' y, p y * f ((xs ++ [y]).countP test) =
            (p.map test) true * f (xs.countP test + 1) +
              (p.map test) false * f (xs.countP test) := fun xs => by
        have hstep : ∀ y : α,
            (xs ++ [y]).countP test = xs.countP test + if test y then 1 else 0 := fun y => by
          cases hty : test y <;> simp [List.countP_append, hty]
        simp_rw [hstep]
        have hsplit : ∀ y : α,
            p y * f (xs.countP test + if test y then 1 else 0) =
              (if true = test y then p y else 0) * f (xs.countP test + 1) +
                (if false = test y then p y else 0) * f (xs.countP test) := fun y => by
          cases test y <;> simp
        simp_rw [hsplit]
        rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
        simp [PMF.map_apply]
      simp_rw [hinner]
      rw [ih (fun c => (p.map test) true * f (c + 1) + (p.map test) false * f c)]
      let eSnoc : (Fin r → Bool) × Bool ≃ (Fin (r + 1) → Bool) :=
        { toFun := fun s => Fin.snoc (α := fun _ => Bool) s.1 s.2
          invFun := fun v => (fun i => v i.castSucc, v (Fin.last r))
          left_inv := fun s => by ext i <;> simp
          right_inv := fun v => by
            funext i; refine Fin.lastCases (by simp) (fun j => by simp) i }
      rw [← eSnoc.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool, mul_add]
      have hbw : ∀ b : Bool,
          bernWeight q (eSnoc (v, b)) = bernWeight q v * (if b then q else 1 - q) := fun b => by
        rw [bernWeight_eq, bernWeight_eq, Fin.prod_univ_castSucc]
        simp [eSnoc]
      have hct : ∀ b : Bool,
          countTrue (eSnoc (v, b)) = countTrue v + if b then 1 else 0 := fun b => by
        rw [countTrue_eq, countTrue_eq, Finset.card_filter, Finset.card_filter,
          Fin.sum_univ_castSucc]
        simp [eSnoc]
      simp only [hbw, hct, ↓reduceIte, Bool.false_eq_true, add_zero,
        ENNReal.ofReal_mul (bernWeight_nonneg hq0 hq1 v), ← hpt, ← hpf, mul_assoc]
  have hmap : (iidListPMF p R).map (fun xs => decide (P (xs.countP test))) true =
      ∑' xs, iidListPMF p R xs * (if P (xs.countP test) then 1 else 0) := by
    rw [PMF.map_apply]
    refine tsum_congr fun xs => ?_
    by_cases hP : P (xs.countP test) <;> simp [hP]
  rw [hmap, hgeneral R (fun c => if P c then 1 else 0)]
  rw [ENNReal.toReal_sum (fun v _ => by
    by_cases hP : P (countTrue v) <;> simp [hP])]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hP : P (countTrue v)
  · simp only [hP, ↓reduceIte, mul_one, ENNReal.toReal_ofReal (bernWeight_nonneg hq0 hq1 v)]
    rfl
  · simp [hP]

/-- Execute `R x.length` independent reset copies of classical-input `B` on `mkQuery x`, collecting
the list of outputs and applying `post (x, outs)`. -/
def repeatCall (B : QPTAlgorithm)
    (R L : ℕ → ℕ) (mkQuery : List Bool → List Bool)
    (post : List Bool × List (List Bool) → List Bool)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hmk : ComputableInPolyTime mkQuery encBits encBits)
    (hpost : ComputableInPolyTime post (encPair encBits (encList encBits)) encBits) :
    QPTAlgorithm where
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
    let seg := h.drop (r * P)
    paddedRoundStep B W S (mkQuery x) seg
  finish p :=
    let x := p.1
    let h := p.2
    let n := x.length
    let W := maxUpTo B.width (L n)
    let S := maxUpTo B.steps (L n)
    let P := S + 2 * W + 1
    let q := mkQuery x
    let outs := (List.range (R n)).map fun r =>
      B.finish (q, (h.drop (r * P)).take (B.steps q.length))
    post (x, outs)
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
    have hseg : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          p.2.drop ((p.2.length / (maxUpTo B.steps (L p.1.length) +
            2 * maxUpTo B.width (L p.1.length) + 1)) *
            (maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1)))
        (encPair encBits encBits) encBits := by fun_prop
    have hq : ComputableInPolyTime (fun p : List Bool × List Bool => mkQuery p.1)
        (encPair encBits encBits) encBits := hmk.comp (ComputableInPolyTime.fst _ _)
    have hBs : ComputableInPolyTime (fun p : List Bool × List Bool => B.steps (mkQuery p.1).length)
        (encPair encBits encBits) encUnary :=
      B.computableInPolyTime_steps.comp (by fun_prop)
    have hBw : ComputableInPolyTime (fun p : List Bool × List Bool => B.width (mkQuery p.1).length)
        (encPair encBits encBits) encUnary :=
      B.computableInPolyTime_width.comp (by fun_prop)
    have hBstep : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          sanitizeOp (B.width (mkQuery p.1).length)
            (B.stepOp (mkQuery p.1,
              p.2.drop ((p.2.length / (maxUpTo B.steps (L p.1.length) +
                2 * maxUpTo B.width (L p.1.length) + 1)) *
                (maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1)))))
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_sanitizeOp.comp
        (hBw.prod (B.computableInPolyTime_stepOp.comp (hq.prod hseg)))
    have hrst : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          resetOp ((p.2.drop ((p.2.length / (maxUpTo B.steps (L p.1.length) +
            2 * maxUpTo B.width (L p.1.length) + 1)) *
            (maxUpTo B.steps (L p.1.length) + 2 * maxUpTo B.width (L p.1.length) + 1))).drop
            (maxUpTo B.steps (L p.1.length))))
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_resetOp.comp (by fun_prop)
    unfold paddedRoundStep
    dsimp only
    refine ComputableInPolyTime.ite_decide (by fun_prop) hBstep ?_
    refine ComputableInPolyTime.ite_decide (by fun_prop) (ComputableInPolyTime.const QOp.noop) ?_
    exact ComputableInPolyTime.ite_decide (by fun_prop) hrst (ComputableInPolyTime.const QOp.noop)
  computableInPolyTime_finish := by
    have hW : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B.width (L p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B.computableInPolyTime_width).comp hL).comp (by fun_prop)
    have hS : ComputableInPolyTime
        (fun p : List Bool × List Bool => maxUpTo B.steps (L p.1.length))
        (encPair encBits encBits) encUnary :=
      ((computableInPolyTime_maxUpTo B.computableInPolyTime_steps).comp hL).comp (by fun_prop)
    have hRlen : ComputableInPolyTime (fun p : List Bool × List Bool => R p.1.length)
        (encPair encBits encBits) encUnary := hR.comp (by fun_prop)
    have houts : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (List.range (R p.1.length)).map fun r =>
            B.finish (mkQuery p.1,
              (p.2.drop (r * (maxUpTo B.steps (L p.1.length) +
                2 * maxUpTo B.width (L p.1.length) + 1))).take (B.steps (mkQuery p.1).length)))
        (encPair encBits encBits) (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp hRlen) ?_
      have hq : ComputableInPolyTime
          (fun a : (List Bool × List Bool) × ℕ => mkQuery a.1.1)
          (encPair (encPair encBits encBits) encUnary) encBits :=
        hmk.comp (by fun_prop)
      have hBs : ComputableInPolyTime
          (fun a : (List Bool × List Bool) × ℕ => B.steps (mkQuery a.1.1).length)
          (encPair (encPair encBits encBits) encUnary) encUnary :=
        B.computableInPolyTime_steps.comp (by fun_prop)
      have hP : ComputableInPolyTime
          (fun a : (List Bool × List Bool) × ℕ =>
            maxUpTo B.steps (L a.1.1.length) + 2 * maxUpTo B.width (L a.1.1.length) + 1)
          (encPair (encPair encBits encBits) encUnary) encUnary := by
        have hW' := hW.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
        have hS' := hS.comp (ComputableInPolyTime.fst (encPair encBits encBits) encUnary)
        fun_prop
      have hseg : ComputableInPolyTime
          (fun a : (List Bool × List Bool) × ℕ =>
            (a.1.2.drop (a.2 * (maxUpTo B.steps (L a.1.1.length) +
              2 * maxUpTo B.width (L a.1.1.length) + 1))).take (B.steps (mkQuery a.1.1).length))
          (encPair (encPair encBits encBits) encUnary) encBits := by fun_prop
      exact B.computableInPolyTime_finish.comp (hq.prod hseg)
    exact hpost.comp ((ComputableInPolyTime.fst encBits encBits).prod houts)
  qWidth_le_width _ := Nat.zero_le _

@[simp]
theorem repeatCall_qWidth (B : QPTAlgorithm) (R L : ℕ → ℕ)
    (mkQuery : List Bool → List Bool) (post : List Bool × List (List Bool) → List Bool)
    (hR hL hmk hpost) (n : ℕ) :
    (repeatCall B R L mkQuery post hR hL hmk hpost).qWidth n = 0 := by
  rfl

/-- Exact output distribution of `repeatCall`: `R x.length` i.i.d. draws from
`B.classicalOutputPMF O (mkQuery x)` mapped through `post (x, ·)`. -/
theorem classicalOutputPMF_repeatCall (B : QPTAlgorithm)
    (R L : ℕ → ℕ) (mkQuery : List Bool → List Bool)
    (post : List Bool × List (List Bool) → List Bool)
    (hR hL hmk hpost) (O : QuantumOracle) (x : List Bool)
    (hLen : (mkQuery x).length ≤ L x.length) :
    (repeatCall B R L mkQuery post hR hL hmk hpost).classicalOutputPMF O x =
      (iidListPMF (B.classicalOutputPMF O (mkQuery x)) (R x.length)).map
        (fun outs => post (x, outs)) := by
  let A := repeatCall B R L mkQuery post hR hL hmk hpost
  let W := maxUpTo B.width (L x.length)
  let S := maxUpTo B.steps (L x.length)
  let P := S + 2 * W + 1
  let q := mkQuery x
  have hPpos : 0 < P := by omega
  have hW : B.width q.length ≤ W := le_maxUpTo B.width hLen
  have hS : B.steps q.length ≤ S := le_maxUpTo B.steps hLen
  obtain ⟨amp, hamp_run, hamp_sum⟩ := runSteps_paddedRound B O q hW hS
  let extractOuts (r : ℕ) (h : Fin (r * P) → Bool) : List (List Bool) :=
    (List.range r).map fun j => B.finish (q, ((List.ofFn h).drop (j * P)).take (B.steps q.length))
  have hrounds : ∀ r : ℕ,
      (∀ h : Fin (r * P) → Bool,
        ∃ c : ℂ, A.evalBranch O x (ket fun _ => false) (r * P) h = c • ket (fun _ => false)) ∧
      (∀ g : List (List Bool) → ENNReal,
        ∑ h : Fin (r * P) → Bool,
          ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (r * P) h‖ ^ 2) *
            g (extractOuts r h) =
        ∑' outs, iidListPMF (B.classicalOutputPMF O q) r outs * g outs) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun h => ⟨1, by
        rw [evalBranch_cast A O x _ (Nat.zero_mul P).symm, QPTAlgorithm.evalBranch_zero,
          initState_ket_false, one_smul]⟩, fun g => ?_⟩
      have h0 : ∀ h : Fin (0 * P) → Bool,
          ‖A.evalBranch O x (ket fun _ => false) (0 * P) h‖ ^ 2 = 1 := fun h => by
        rw [evalBranch_cast A O x _ (Nat.zero_mul P).symm, QPTAlgorithm.evalBranch_zero,
          initState_ket_false, norm_ket, one_pow]
      have hout0 : ∀ h : Fin (0 * P) → Bool, extractOuts 0 h = [] := fun _ => rfl
      simp_rw [h0, hout0]
      simp [iidListPMF]
    | succ r ih =>
      have hmul : (r + 1) * P = r * P + P := Nat.succ_mul r P
      have hsplit_run : ∀ (h₁ : Fin (r * P) → Bool) (u : Fin P → Bool),
          A.evalBranch O x (ket fun _ => false) (r * P + P) (appendBits h₁ u) =
            runSteps O W (paddedRoundStep B W S q)
              (A.evalBranch O x (ket fun _ => false) (r * P) h₁) P u := fun h₁ u => by
        rw [runSteps_evalBranch, runSteps_append, ← runSteps_evalBranch]
        refine runSteps_congr O W _ (fun l hl => ?_) u
        have hlen : (List.ofFn h₁ ++ l).length = r * P + l.length := by simp
        have hdiv : (r * P + l.length) / P = r := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPpos, Nat.div_eq_of_lt hl, Nat.zero_add]
        have hdrop : (List.ofFn h₁ ++ l).drop (r * P) = l := by
          rw [List.drop_append_of_le_length (by simp)]; simp
        simp only [A, repeatCall, W, S, P, q, hlen, hdiv, hdrop]
      have hsplit_outs : ∀ (h₁ : Fin (r * P) → Bool) (u : Fin P → Bool),
          extractOuts (r + 1) (appendBits h₁ u ∘ Fin.cast hmul) =
            extractOuts r h₁ ++ [B.finish (q, (List.ofFn u).take (B.steps q.length))] := by
        intro h₁ u
        have hof : List.ofFn (appendBits h₁ u ∘ Fin.cast hmul) = List.ofFn h₁ ++ List.ofFn u := by
          rw [← listOfFn_appendBits]
          apply List.ext_getElem
          · simp [hmul]
          · intro i hi₁ hi₂
            simp only [List.getElem_ofFn, Function.comp_apply]
            congr 1
        simp only [extractOuts, hof, List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · refine List.map_congr_left fun j hj => ?_
          have hjr : j < r := List.mem_range.mp hj
          have hjP : j * P + B.steps q.length ≤ r * P := by
            have : (j + 1) * P ≤ r * P := Nat.mul_le_mul_right P hjr
            rw [Nat.succ_mul] at this
            omega
          have hdrop : (List.ofFn h₁ ++ List.ofFn u).drop (j * P) =
              (List.ofFn h₁).drop (j * P) ++ List.ofFn u := by
            rw [List.drop_append_of_le_length (by
              have : j * P ≤ r * P := Nat.mul_le_mul_right P (Nat.le_of_lt hjr)
              simpa using this)]
          have htake : ((List.ofFn h₁).drop (j * P) ++ List.ofFn u).take (B.steps q.length) =
              ((List.ofFn h₁).drop (j * P)).take (B.steps q.length) := by
            rw [List.take_append_of_le_length (by simp; omega)]
          rw [hdrop, htake]
        · congr 2
          rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp),
            List.nil_append]
      constructor
      · intro h
        let h₁ : Fin (r * P) → Bool := fun i => h ⟨i.val, by omega⟩
        let u : Fin P → Bool := fun i => h ⟨r * P + i.val, by omega⟩
        have hEq : h ∘ Fin.cast hmul.symm = appendBits h₁ u := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [appendBits_castAdd, Function.comp_apply, h₁]; congr 1
          · simp only [appendBits_natAdd, Function.comp_apply, u]; congr 1
        obtain ⟨c, hc⟩ := ih.1 h₁
        refine ⟨c * amp u, ?_⟩
        rw [evalBranch_cast A O x _ hmul.symm, hEq, hsplit_run]
        calc runSteps O W (paddedRoundStep B W S q)
              (A.evalBranch O x (ket fun _ => false) (r * P) h₁) P u
            = runSteps O W (paddedRoundStep B W S q) (c • ket fun _ => false) P u :=
                congrArg (fun v : Qubits W =>
                  runSteps O W (paddedRoundStep B W S q) v P u) hc
          _ = c • runSteps O W (paddedRoundStep B W S q) (ket fun _ => false) P u :=
                runSteps_smul O W (paddedRoundStep B W S q) c (ket fun _ => false) P u
          _ = (c * amp u) • ket fun _ => false := by rw [hamp_run, smul_smul]
      · intro g
        let e : (Fin (r * P) → Bool) × (Fin P → Bool) ≃ (Fin ((r + 1) * P) → Bool) :=
          (appendBitsEquiv (r * P) P).trans
            (Equiv.arrowCongr (finCongr hmul.symm) (Equiv.refl Bool))
        rw [← e.sum_comp, Fintype.sum_prod_type]
        have hstep_sum : ∀ h₁ : Fin (r * P) → Bool,
            (∑ u : Fin P → Bool,
              ENNReal.ofReal
                (‖A.evalBranch O x (ket fun _ => false) ((r + 1) * P) (e (h₁, u))‖ ^ 2) *
                  g (extractOuts (r + 1) (e (h₁, u)))) =
            ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (r * P) h₁‖ ^ 2) *
              ∑' y, B.classicalOutputPMF O q y * g (extractOuts r h₁ ++ [y]) := fun h₁ => by
          obtain ⟨c, hc⟩ := ih.1 h₁
          have hnorm_c : ‖A.evalBranch O x (ket fun _ => false) (r * P) h₁‖ ^ 2 = ‖c‖ ^ 2 := by
            rw [hc, norm_smul, norm_ket, mul_one]
          rw [hnorm_c, ← hamp_sum (fun y => g (extractOuts r h₁ ++ [y])), Finset.mul_sum]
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
          rw [hrun_u, he_eq, hsplit_outs, norm_smul, norm_ket, mul_one, norm_mul, mul_pow,
            ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
        simp_rw [hstep_sum]
        exact (ih.2 (fun outs => ∑' y, B.classicalOutputPMF O q y * g (outs ++ [y]))).trans
          (tsum_iidListPMF_mul (B.classicalOutputPMF O q) g (r + 1)).symm
  ext y
  rw [PMF.map_apply]
  have h1 : A.classicalOutputPMF O x y =
      ∑' z, A.classicalOutputPMF O x z * (if z = y then 1 else 0) := by
    rw [tsum_eq_single y]
    · simp
    · intro z hz; simp [hz]
  rw [h1, tsum_classicalOutputPMF_mul]
  have hmain := (hrounds (R x.length)).2 (fun outs => if post (x, outs) = y then 1 else 0)
  have h2 : ∑ h : Fin (A.steps x.length) → Bool,
        ENNReal.ofReal (‖A.evalBranch O x (ket fun _ => false) (A.steps x.length) h‖ ^ 2) *
          (if A.finish (x, List.ofFn h) = y then 1 else 0) =
      ∑' outs, iidListPMF (B.classicalOutputPMF O q) (R x.length) outs *
        (if post (x, outs) = y then 1 else 0) := hmain
  rw [h2]
  refine tsum_congr fun outs => ?_
  by_cases hp : post (x, outs) = y
  · rw [hp]; simp [q]
  · simp [hp, Ne.symm hp]

/-- Majority-vote amplification of a classical-input `QPTAlgorithm` `B` using `R(n)` independent
reset repetitions. -/
def amplifyBQP (B : QPTAlgorithm) (R : ℕ → ℕ)
    (hR : ComputableInPolyTime R encUnary encUnary) : QPTAlgorithm :=
  repeatCall B R id id
    (fun p => [Cslib.BitString.listStrictMajority (p.2.map fun out => out.headD false)])
    hR ComputableInPolyTime.id' ComputableInPolyTime.id'
    (by
      have hbits : ComputableInPolyTime
          (fun p : List Bool × List (List Bool) => p.2.map fun out => out.headD false)
          (encPair encBits (encList encBits)) encBits :=
        ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.headD (encL := encBits) false).comp
            (ComputableInPolyTime.snd _ _))
      have hmaj : ComputableInPolyTime
          (fun p : List Bool × List (List Bool) =>
            Cslib.BitString.listStrictMajority (p.2.map fun out => out.headD false))
          (encPair encBits (encList encBits)) encBool :=
        ComputableInPolyTime.bitsStrictMajorityWithInput hbits
      exact (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp hmaj)

@[simp]
theorem amplifyBQP_qWidth (B : QPTAlgorithm) (R : ℕ → ℕ)
    (hR : ComputableInPolyTime R encUnary encUnary) (n : ℕ) :
    (amplifyBQP B R hR).qWidth n = 0 := by
  rfl

private theorem listStrictMajority_map_iff (outs : List (List Bool)) :
    Cslib.BitString.listStrictMajority (outs.map fun out => out.headD false) = true ↔
      outs.length < 2 * outs.countP (fun out => out.headD false) := by
  unfold Cslib.BitString.listStrictMajority
  simp only [List.length_map, List.countP_eq_length_filter, List.filter_map, List.length_map,
    decide_eq_true_eq]
  rfl

private theorem map_congr_of_support {α β : Type*} (μ : PMF α) {f g : α → β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff μ a).mpr ha)]

/-- Acceptance probability of `amplifyBQP` on a YES instance (`p ≥ 2 / 3`): error at most
`exp (-R x.length / 18)`. -/
theorem amplifyBQP_yes (B : QPTAlgorithm)
    (R : ℕ → ℕ) (hR : ComputableInPolyTime R encUnary encUnary)
    (O : QuantumOracle) (x : List Bool)
    (hprob : (2 / 3 : ℝ) ≤ B.classicalAcceptProb O x) :
    1 - Real.exp (-(R x.length : ℝ) / 18) ≤ (amplifyBQP B R hR).classicalAcceptProb O x := by
  let A := amplifyBQP B R hR
  let r := R x.length
  let p := B.classicalAcceptProb O x
  have hp0 : 0 ≤ p := by
    dsimp only [p]; rw [QPTAlgorithm.classicalAcceptProb_eq]; exact B.acceptProb_nonneg O x _
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [QPTAlgorithm.classicalAcceptProb_eq]
    exact B.acceptProb_le_one O x (norm_ket _)
  have hpmap : ((B.classicalOutputPMF O x).map (fun out => out.headD false) true).toReal = p := by
    dsimp only [p]; rw [QPTAlgorithm.classicalOutputPMF_eq, QPTAlgorithm.classicalAcceptProb_eq]
    exact (B.acceptProb_eq_outputPMF_headD O x (ket fun _ => false) (norm_ket _)).symm
  have hacc : A.classicalAcceptProb O x =
      ∑ v : Fin r → Bool, if r < 2 * countTrue v then bernWeight p v else 0 := by
    rw [QPTAlgorithm.classicalAcceptProb_eq,
      A.acceptProb_eq_outputPMF_headD O x (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalOutputPMF_eq]
    have hA_pmf : A.classicalOutputPMF O x =
        (iidListPMF (B.classicalOutputPMF O x) r).map
          (fun outs =>
            [Cslib.BitString.listStrictMajority (outs.map fun out => out.headD false)]) :=
      classicalOutputPMF_repeatCall B R id id _ hR _ _ _ O x le_rfl
    rw [hA_pmf, PMF.map_comp]
    have hmap_eq : (iidListPMF (B.classicalOutputPMF O x) r).map
        ((fun l : List Bool => l.headD false) ∘
          fun outs =>
            [Cslib.BitString.listStrictMajority (outs.map fun out => out.headD false)]) =
        (iidListPMF (B.classicalOutputPMF O x) r).map
          (fun outs => decide (r < 2 * outs.countP (fun out => out.headD false))) := by
      refine map_congr_of_support _ fun outs houts => ?_
      have hlen : outs.length = r := length_of_mem_support_iidListPMF _ houts
      simp only [Function.comp_apply, List.headD_cons]
      rw [Bool.eq_iff_iff, listStrictMajority_map_iff, hlen, decide_eq_true_eq]
    rw [hmap_eq, iidListPMF_countP_toReal (P := fun c => r < 2 * c), hpmap]
  have hcomp_sum : A.classicalAcceptProb O x +
      (∑ v : Fin r → Bool with ¬ (r < 2 * countTrue v), bernWeight p v) = 1 := by
    rw [hacc, ← Finset.sum_filter, ← sum_bernWeight (R := r) p]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin r → Bool =>
      r < 2 * countTrue v) (bernWeight p)
  have hfail_le : (∑ v : Fin r → Bool with ¬ (r < 2 * countTrue v), bernWeight p v) ≤
      Real.exp (-(r : ℝ) / 18) := by
    have hsub : (Finset.univ.filter fun v : Fin r → Bool => ¬ (r < 2 * countTrue v)) ⊆
        Finset.univ.filter fun v : Fin r → Bool =>
          (countTrue v : ℝ) ≤ (r : ℝ) * (p - 1 / 6) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv ⊢
      have hvR : (2 * countTrue v : ℝ) ≤ (r : ℝ) := by exact_mod_cast hv
      nlinarith
    calc ∑ v : Fin r → Bool with ¬ (r < 2 * countTrue v), bernWeight p v
        ≤ ∑ v : Fin r → Bool with (countTrue v : ℝ) ≤ (r : ℝ) * (p - 1 / 6),
            bernWeight p v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => bernWeight_nonneg hp0 hp1 v
      _ ≤ Real.exp (-2 * (r : ℝ) * (1 / 6 : ℝ) ^ 2) :=
          bernoulli_lower_tail_le hp0 hp1 (by norm_num)
      _ = Real.exp (-(r : ℝ) / 18) := by congr 1; ring
  linarith

/-- Acceptance probability of `amplifyBQP` on a NO instance (`p ≤ 1 / 3`): false-positive rate
at most `exp (-R x.length / 18)`. -/
theorem amplifyBQP_no (B : QPTAlgorithm)
    (R : ℕ → ℕ) (hR : ComputableInPolyTime R encUnary encUnary)
    (O : QuantumOracle) (x : List Bool)
    (hprob : B.classicalAcceptProb O x ≤ (1 / 3 : ℝ)) :
    (amplifyBQP B R hR).classicalAcceptProb O x ≤ Real.exp (-(R x.length : ℝ) / 18) := by
  let A := amplifyBQP B R hR
  let r := R x.length
  let p := B.classicalAcceptProb O x
  have hp0 : 0 ≤ p := by
    dsimp only [p]; rw [QPTAlgorithm.classicalAcceptProb_eq]; exact B.acceptProb_nonneg O x _
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [QPTAlgorithm.classicalAcceptProb_eq]
    exact B.acceptProb_le_one O x (norm_ket _)
  have hpmap : ((B.classicalOutputPMF O x).map (fun out => out.headD false) true).toReal = p := by
    dsimp only [p]; rw [QPTAlgorithm.classicalOutputPMF_eq, QPTAlgorithm.classicalAcceptProb_eq]
    exact (B.acceptProb_eq_outputPMF_headD O x (ket fun _ => false) (norm_ket _)).symm
  have hacc : A.classicalAcceptProb O x =
      ∑ v : Fin r → Bool with r < 2 * countTrue v, bernWeight p v := by
    rw [QPTAlgorithm.classicalAcceptProb_eq,
      A.acceptProb_eq_outputPMF_headD O x (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalOutputPMF_eq]
    have hA_pmf : A.classicalOutputPMF O x =
        (iidListPMF (B.classicalOutputPMF O x) r).map
          (fun outs =>
            [Cslib.BitString.listStrictMajority (outs.map fun out => out.headD false)]) :=
      classicalOutputPMF_repeatCall B R id id _ hR _ _ _ O x le_rfl
    rw [hA_pmf, PMF.map_comp]
    have hmap_eq : (iidListPMF (B.classicalOutputPMF O x) r).map
        ((fun l : List Bool => l.headD false) ∘
          fun outs =>
            [Cslib.BitString.listStrictMajority (outs.map fun out => out.headD false)]) =
        (iidListPMF (B.classicalOutputPMF O x) r).map
          (fun outs => decide (r < 2 * outs.countP (fun out => out.headD false))) := by
      refine map_congr_of_support _ fun outs houts => ?_
      have hlen : outs.length = r := length_of_mem_support_iidListPMF _ houts
      simp only [Function.comp_apply, List.headD_cons]
      rw [Bool.eq_iff_iff, listStrictMajority_map_iff, hlen, decide_eq_true_eq]
    rw [hmap_eq, iidListPMF_countP_toReal (P := fun c => r < 2 * c), hpmap, ← Finset.sum_filter]
  rw [hacc]
  have hsub : (Finset.univ.filter fun v : Fin r → Bool => r < 2 * countTrue v) ⊆
      Finset.univ.filter fun v : Fin r → Bool =>
        (r : ℝ) * (p + 1 / 6) ≤ (countTrue v : ℝ) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hvR : (r : ℝ) < (2 * countTrue v : ℝ) := by exact_mod_cast hv
    nlinarith
  calc ∑ v : Fin r → Bool with r < 2 * countTrue v, bernWeight p v
      ≤ ∑ v : Fin r → Bool with (r : ℝ) * (p + 1 / 6) ≤ (countTrue v : ℝ),
          bernWeight p v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => bernWeight_nonneg hp0 hp1 v
    _ ≤ Real.exp (-2 * (r : ℝ) * (1 / 6 : ℝ) ^ 2) :=
        bernoulli_upper_tail_le hp0 hp1 (by norm_num)
    _ = Real.exp (-(r : ℝ) / 18) := by congr 1; ring

end Papers.arxiv_2402_13324
