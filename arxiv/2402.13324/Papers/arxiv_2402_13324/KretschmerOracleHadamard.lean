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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import Papers.arxiv_2402_13324.KretschmerOracleGadgets

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Kretschmer Oracle Hadamard-Test Amplitude Sampler

Constructs the exact 1-query Hadamard-test QPT algorithm `hadamardTestAlg` and proves
`classicalAcceptProb_hadamardTestAlg`: on any unit state `Ψ ⟨λ, k⟩` and basis index `z`,
it accepts with exact probability `(1 + Re((Ψ ⟨λ, k⟩)_z)) / 2` or `(1 + Im((Ψ ⟨λ, k⟩)_z)) / 2`.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Query encoding and Hadamard-test QPT algorithm -/

/-- Query type `((k, z), isImag)` for `hadamardTestAlg`. -/
abbrev HadamardQuery := (List Bool × List Bool) × Bool

/-- Canonical binary encoding of `HadamardQuery`. -/
def encHadamardQuery : HadamardQuery ↪ List Bool :=
  encPair (encPair encBits encBits) encBool

theorem encHadamardQuery_eq (q : HadamardQuery) :
    encHadamardQuery q = encPair (encPair encBits encBits) encBool q := by
  rfl

/-- Polynomial-time total decoder for `encHadamardQuery`. -/
def decHadamardQuery : Decoder encHadamardQuery :=
  Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bool

private def hadamardStepOp (p : List Bool × List Bool) : QOp :=
  let u := p.1
  let s := p.2.length
  let q := decHadamardQuery.decode u
  let k := q.1.1
  let z := q.1.2
  let isImag := q.2
  let lam := k.length
  if s = 2 * u.length + 8 then QOp.measure 0
  else if k.length ≠ z.length ∨ u.length < k.length then QOp.noop
  else if s = 0 then QOp.gate (false, false, 1, [])
  else if s ≤ lam then
    if k.getD (s - 1) false then QOp.gate (false, false, s + 1, []) else QOp.noop
  else if s = lam + 1 then QOp.gate (false, true, 0, [])
  else if s = lam + 2 then QOp.oracle (List.range (2 * lam + 3))
  else if s = lam + 3 then QOp.gate (false, false, 0, [])
  else if s = lam + 4 then QOp.gate (false, false, lam + 2, [0])
  else if s ≤ 2 * lam + 4 then
    if z.getD (s - (lam + 5)) false then
      QOp.gate (false, false, (s - (lam + 5)) + lam + 3, [0])
    else QOp.noop
  else if s = 2 * lam + 5 then QOp.gate (false, false, 0, [])
  else if s = 2 * lam + 6 then
    if isImag then QOp.gate (true, true, 0, []) else QOp.noop
  else if s = 2 * lam + 7 then QOp.gate (false, true, 0, [])
  else QOp.noop

/-- Exact 1-query Hadamard-test QPT algorithm estimating `Re(⟨z|Ψ_{λ,k}⟩)` (`isImag = false`)
or `Im(⟨z|Ψ_{λ,k}⟩)` (`isImag = true`) with acceptance probability `(1 + Re/Im) / 2`. -/
def hadamardTestAlg : QPTAlgorithm where
  width n := 2 * n + 3
  qWidth _ := 0
  steps n := 2 * n + 9
  stepOp := hadamardStepOp
  finish p := [!(p.2.getLastD true)]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := by fun_prop
  computableInPolyTime_stepOp := by
    unfold hadamardStepOp
    dsimp only
    have hu : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hq : ComputableInPolyTime (fun p : List Bool × List Bool => decHadamardQuery.decode p.1)
        (encPair encBits encBits) (encPair (encPair encBits encBits) encBool) :=
      decHadamardQuery.computableInPolyTime.comp hu
    have hk : ComputableInPolyTime
        (fun p : List Bool × List Bool => (decHadamardQuery.decode p.1).1.1)
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hq)
    have hz : ComputableInPolyTime
        (fun p : List Bool × List Bool => (decHadamardQuery.decode p.1).1.2)
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hq)
    have him : ComputableInPolyTime
        (fun p : List Bool × List Bool => (decHadamardQuery.decode p.1).2)
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.snd _ _).comp hq
    have hlam : ComputableInPolyTime
        (fun p : List Bool × List Bool => (decHadamardQuery.decode p.1).1.1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hzlen : ComputableInPolyTime
        (fun p : List Bool × List Bool => (decHadamardQuery.decode p.1).1.2.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hulen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hgetD_poly : ∀ (f : List Bool × List Bool → List Bool) (idx : List Bool × List Bool → ℕ),
        ComputableInPolyTime f (encPair encBits encBits) encBits →
        ComputableInPolyTime idx (encPair encBits encBits) encUnary →
        ComputableInPolyTime (fun p => decide ((f p).getD (idx p) false = true))
          (encPair encBits encBits) encBool := fun f idx hf hidx => by
      have hdrop : ComputableInPolyTime (fun p => ((f p).drop (idx p)).headD false)
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.headD (encL := encBits) false).comp (by fun_prop)
      refine hdrop.of_enc_eq fun p => ?_
      congr 1
      have hb : ((f p).getD (idx p) false) = decide ((f p).getD (idx p) false = true) := by
        cases (f p).getD (idx p) false <;> rfl
      rw [← hb]
      by_cases hlt : idx p < (f p).length
      · simp [List.getD_eq_getElem?_getD, hlt, List.head?_drop]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt),
          List.drop_eq_nil_of_le (not_lt.mp hlt)]
    have hgate_cnot : ∀ (tgt : List Bool × List Bool → ℕ),
        ComputableInPolyTime tgt (encPair encBits encBits) encUnary →
        ComputableInPolyTime (fun p => QOp.gate (false, false, tgt p, [0]))
          (encPair encBits encBits) encQOp := fun tgt htgt =>
      computableInPolyTime_qOp_gate (by
        have h1 : ComputableInPolyTime (fun p => (false, false, tgt p, ([0] : List ℕ)))
            (encPair encBits encBits)
            (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
          fun_prop
        exact h1.of_enc_eq fun _ => rfl)
    have hgate_not : ∀ (tgt : List Bool × List Bool → ℕ),
        ComputableInPolyTime tgt (encPair encBits encBits) encUnary →
        ComputableInPolyTime (fun p => QOp.gate (false, false, tgt p, []))
          (encPair encBits encBits) encQOp := fun tgt htgt =>
      computableInPolyTime_qOp_gate (by
        have h1 : ComputableInPolyTime (fun p => (false, false, tgt p, ([] : List ℕ)))
            (encPair encBits encBits)
            (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
          fun_prop
        exact h1.of_enc_eq fun _ => rfl)
    have hbad : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          decide ((decHadamardQuery.decode p.1).1.1.length ≠
            (decHadamardQuery.decode p.1).1.2.length ∨
            p.1.length < (decHadamardQuery.decode p.1).1.1.length))
        (encPair encBits encBits) encBool := by
      have h1 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            !(decide ((decHadamardQuery.decode p.1).1.1.length =
              (decHadamardQuery.decode p.1).1.2.length)))
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
          (ComputableInPolyTime.decide_eq' hlam hzlen)
      have h2 := ComputableInPolyTime.unary_lt.comp (hulen.prod hlam)
      have hor : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            !(decide ((decHadamardQuery.decode p.1).1.1.length =
              (decHadamardQuery.decode p.1).1.2.length)) ||
              decide (p.1.length < (decHadamardQuery.decode p.1).1.1.length))
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
          (fun x : Bool × Bool => x.1 || x.2)).comp (h1.prod h2)
      exact hor.of_enc_eq fun p => by
        refine congrArg encBool ?_
        by_cases ha : (decHadamardQuery.decode p.1).1.1.length =
          (decHadamardQuery.decode p.1).1.2.length <;>
          by_cases hb : p.1.length < (decHadamardQuery.decode p.1).1.1.length <;> simp [ha, hb]
    have him_dec : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide ((decHadamardQuery.decode p.1).2 = true))
        (encPair encBits encBits) encBool :=
      him.of_enc_eq fun p => by cases (decHadamardQuery.decode p.1).2 <;> rfl
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (ComputableInPolyTime.const (QOp.measure 0)) ?_
    refine ComputableInPolyTime.ite_decide hbad computableInPolyTime_qOp_noop ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (QOp.gate (false, false, 1, []))) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le.comp (hs.prod hlam))
      (ComputableInPolyTime.ite_decide
        (hgetD_poly _ _ hk (by fun_prop))
        (hgate_not _ (by fun_prop))
        computableInPolyTime_qOp_noop) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (ComputableInPolyTime.const (QOp.gate (false, true, 0, []))) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (computableInPolyTime_qOp_oracle (ComputableInPolyTime.range.comp (by fun_prop))) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (ComputableInPolyTime.const (QOp.gate (false, false, 0, []))) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (hgate_cnot _ (by fun_prop)) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le.comp (hs.prod (by fun_prop)))
      (ComputableInPolyTime.ite_decide
        (hgetD_poly _ _ hz (by fun_prop))
        (hgate_cnot _ (by fun_prop))
        computableInPolyTime_qOp_noop) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (ComputableInPolyTime.const (QOp.gate (false, false, 0, []))) ?_
    refine ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (ComputableInPolyTime.ite_decide him_dec
        (ComputableInPolyTime.const (QOp.gate (true, true, 0, [])))
        computableInPolyTime_qOp_noop) ?_
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hs (by fun_prop))
      (ComputableInPolyTime.const (QOp.gate (false, true, 0, [])))
      computableInPolyTime_qOp_noop
  computableInPolyTime_finish := by
    have hlast : ComputableInPolyTime (fun p : List Bool × List Bool => !(p.2.getLastD true))
        (encPair encBits encBits) encBool := by
      have hrev : ComputableInPolyTime (fun p : List Bool × List Bool => !(p.2.reverse.headD true))
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
          ((ComputableInPolyTime.headD (encL := encBits) true).comp (by fun_prop))
      exact hrev.of_enc_eq fun p => by
        congr 2; exact list_getLastD_eq_reverse_headD p.2 true
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hlast
  qWidth_le_width _ := Nat.zero_le _

@[simp]
theorem hadamardTestAlg_qWidth (n : ℕ) : hadamardTestAlg.qWidth n = 0 := by rfl

private theorem hadamardTestAlg_stepOp (p : List Bool × List Bool) :
    hadamardTestAlg.stepOp p = hadamardStepOp p := by
  rfl

private theorem hadamardTestAlg_finish (p : List Bool × List Bool) :
    hadamardTestAlg.finish p = [!(p.2.getLastD true)] := by
  rfl

/-! ### Norm calculation for the final Hadamard-test projection -/

private theorem hadamard_proj_norm_sq (Ψ : StateSpace) {lam : ℕ} (k z : Fin lam → Bool)
    (isImag : Bool) (hnorm : ‖Ψ ⟨lam, k⟩‖ = 1) :
    let m := 2 * lam + 3
    let hm_eq : 2 * lam + 3 = m := rfl
    let targetZ : Fin m → Bool := mkStateBitstring hm_eq k (Fin.cons true z)
    let targetZ0 : Fin m → Bool := Function.update targetZ ⟨0, by omega⟩ false
    let ψState : Qubits m := WithLp.toLp 2 fun y =>
      if y ⟨0, by omega⟩ = true ∧ y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
          stateTargetBits hm_eq y 0 = true then
        (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm_eq y i.succ
      else 0
    let α : ℂ := if isImag then -Complex.I else 1
    let finalSmall : Qubits m :=
      applyPhaseGate m (false, true, 0, [])
        (((Real.sqrt 2 : ℂ)⁻¹) • (ket targetZ0 + α • ψState))
    ‖projectWire m 0 false finalSmall‖ ^ 2 =
      (1 + if isImag then ((Ψ ⟨lam, k⟩).ofLp z).im else ((Ψ ⟨lam, k⟩).ofLp z).re) / 2 := by
  intro m hm_eq targetZ targetZ0 ψState α finalSmall
  have hne0 : ∀ {k : ℕ} (hk : k < m), k ≠ 0 → (⟨k, hk⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
    fun _ h heq => h (congrArg Fin.val heq)
  have hproj_coord : ∀ y : Fin m → Bool,
      (projectWire m 0 false finalSmall).ofLp y =
        if y ⟨0, by omega⟩ = false ∧ y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
            stateTargetBits hm_eq y 0 = true then
          (1 / 2 : ℂ) *
            ((if (fun i : Fin lam => stateTargetBits hm_eq y i.succ) = z then 1 else 0) +
              α * (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm_eq y i.succ)
        else 0 := fun y => by
    rw [projectWire_ofLp_of_lt (by omega : 0 < m)]
    by_cases hy0 : y ⟨0, by omega⟩ = false
    · simp only [hy0, ↓reduceIte, true_and]
      have hH_apply : ∀ v : Qubits m,
          (applyPhaseGate m (false, true, 0, []) v).ofLp y =
            ((Real.sqrt 2 : ℂ)⁻¹) *
              (v.ofLp y + v.ofLp (Function.update y ⟨0, by omega⟩ true)) := fun v => by
        have hv : v = ∑ x : Fin m → Bool, v.ofLp x • ket x := by ext w; simp [ket_apply]
        conv_lhs => rw [hv, map_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, applyPhaseGate_hadamard_ket (by omega : 0 < m), WithLp.ofLp_add,
          Pi.add_apply, ket_apply]
        have hy_not_upd : ∀ x : Fin m → Bool, y ≠ Function.update x ⟨0, by omega⟩ true :=
          fun x h => by
            have h0 := congrFun h ⟨0, by omega⟩
            rw [Function.update_self, hy0] at h0
            exact Bool.false_ne_true h0
        simp only [hy_not_upd, ↓reduceIte, mul_zero, add_zero]
        have hiff : ∀ x : Fin m → Bool,
            y = Function.update x ⟨0, by omega⟩ false ↔
              x = y ∨ x = Function.update y ⟨0, by omega⟩ true := fun x => by
          constructor
          · intro h
            cases hx0 : x ⟨0, by omega⟩
            · left; funext i; by_cases hi : i = ⟨0, by omega⟩
              · subst hi; rw [hx0, hy0]
              · have := congrFun h i; rw [Function.update_of_ne hi] at this; exact this.symm
            · right; funext i; by_cases hi : i = ⟨0, by omega⟩
              · subst hi; rw [Function.update_self, hx0]
              · have := congrFun h i; rw [Function.update_of_ne hi] at this
                rw [Function.update_of_ne hi]; exact this.symm
          · rintro (rfl | rfl)
            · funext i; by_cases hi : i = ⟨0, by omega⟩
              · subst hi; rw [Function.update_self, hy0]
              · rw [Function.update_of_ne hi]
            · funext i; by_cases hi : i = ⟨0, by omega⟩
              · subst hi; rw [Function.update_self, hy0]
              · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        have hne_pair : y ≠ Function.update y ⟨0, by omega⟩ true := fun h => by
          have h0 := congrFun h ⟨0, by omega⟩
          rw [Function.update_self, hy0] at h0
          exact Bool.false_ne_true h0
        have hsum2 : ∑ x : Fin m → Bool, v.ofLp x * ((Real.sqrt 2 : ℂ)⁻¹ *
              if y = Function.update x ⟨0, by omega⟩ false then 1 else 0) =
            ∑ x ∈ ({y, Function.update y ⟨0, by omega⟩ true} : Finset (Fin m → Bool)),
              v.ofLp x * ((Real.sqrt 2 : ℂ)⁻¹ * 1) := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [ite_eq_left ((hiff x).mpr hx)]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [ite_eq_right (fun h => (hiff x).mp h |>.elim hx.1 hx.2), mul_zero, mul_zero]
        rw [hsum2, Finset.sum_pair hne_pair]
        ring
      dsimp only [finalSmall]
      rw [hH_apply]
      have hinv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add, Pi.add_apply, smul_eq_mul,
        ← mul_add, ← mul_assoc, hinv_sq]
      have hψ_f : ψState.ofLp y = 0 := by
        dsimp only [ψState]
        simp only [hy0, Bool.false_eq_true, false_and, ↓reduceIte]
      have htZ_t : (ket targetZ0).ofLp (Function.update y ⟨0, by omega⟩ true) = 0 := by
        rw [ket_apply]
        have hne : Function.update y ⟨0, by omega⟩ true ≠ targetZ0 := fun h => by
          have h0 := congrFun h ⟨0, by omega⟩
          simp only [targetZ0, Function.update_self] at h0
          exact Bool.noConfusion h0
        simp only [hne, ↓reduceIte]
      rw [hψ_f, htZ_t, mul_zero, add_zero, zero_add]
      have hu1 : (Function.update y ⟨0, by omega⟩ true) ⟨1, by omega⟩ = y ⟨1, by omega⟩ :=
        Function.update_of_ne (hne0 (by omega) (by omega)) _ _
      have huk : stateKeyBits hm_eq (Function.update y ⟨0, by omega⟩ true) =
          stateKeyBits hm_eq y := by
        funext i
        rw [stateKeyBits_apply, stateKeyBits_apply]
        exact Function.update_of_ne (hne0 (by omega) (by omega)) _ _
      have hut : stateTargetBits hm_eq (Function.update y ⟨0, by omega⟩ true) =
          stateTargetBits hm_eq y := by
        funext j
        rw [stateTargetBits_apply, stateTargetBits_apply]
        exact Function.update_of_ne (hne0 (by omega) (by omega)) _ _
      have hψ_t : ψState.ofLp (Function.update y ⟨0, by omega⟩ true) =
          if y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
              stateTargetBits hm_eq y 0 = true then
            (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm_eq y i.succ
          else 0 := by
        dsimp only [ψState]
        simp only [Function.update_self, true_and, hu1, huk, hut]
      have hket_iff : y = targetZ0 ↔
          y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧ stateTargetBits hm_eq y 0 = true ∧
            (fun i : Fin lam => stateTargetBits hm_eq y i.succ) = z := by
        constructor
        · rintro rfl
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [show targetZ0 ⟨1, by omega⟩ = targetZ ⟨1, by omega⟩ from
              Function.update_of_ne (hne0 (by omega) (by omega)) _ _]
            exact mkStateBitstring_one hm_eq k _
          · funext i
            rw [stateKeyBits_apply, show targetZ0 ⟨i.val + 2, by omega⟩ =
              targetZ ⟨i.val + 2, by omega⟩ from
              Function.update_of_ne (hne0 (by omega) (by omega)) _ _,
              ← stateKeyBits_apply hm_eq targetZ i]
            exact congrFun (stateKeyBits_mkStateBitstring hm_eq k _) i
          · rw [stateTargetBits_apply, show targetZ0 ⟨(0 : Fin (lam + 1)).val + lam + 2, by omega⟩ =
              targetZ ⟨(0 : Fin (lam + 1)).val + lam + 2, by omega⟩ from
              Function.update_of_ne (hne0 (by omega) (by omega)) _ _,
              ← stateTargetBits_apply hm_eq targetZ 0]
            exact congrFun (stateTargetBits_mkStateBitstring hm_eq k (Fin.cons true z)) 0
          · funext i
            rw [stateTargetBits_apply, show targetZ0 ⟨i.succ.val + lam + 2, by omega⟩ =
              targetZ ⟨i.succ.val + lam + 2, by omega⟩ from
              Function.update_of_ne (hne0 (by omega) (by omega)) _ _,
              ← stateTargetBits_apply hm_eq targetZ i.succ]
            exact congrFun (stateTargetBits_mkStateBitstring hm_eq k (Fin.cons true z)) i.succ
        · rintro ⟨hy1, hyk, hyf, hyt⟩
          have hupd_eq : Function.update y ⟨0, by omega⟩ true = targetZ := by
            rw [← mkStateBitstring_key_target hm_eq (Function.update_self _ _ _)
                (by rw [hu1]; exact hy1),
              huk, hut, hyk]
            congr 1
            funext j
            refine Fin.cases ?_ (fun i => ?_) j
            · simpa using hyf
            · simpa using congrFun hyt i
          funext i
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi; rw [hy0]; simp only [targetZ0, Function.update_self]
          · rw [show targetZ0 i = targetZ i from Function.update_of_ne hi _ _, ← hupd_eq,
              Function.update_of_ne hi]
      rw [hψ_t, ket_apply]
      by_cases hblk : y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
          stateTargetBits hm_eq y 0 = true
      · simp only [hblk, ↓reduceIte, hket_iff, true_and]
      · have hnotz : y ≠ targetZ0 := fun h => hblk ⟨(hket_iff.mp h).1, (hket_iff.mp h).2.1,
          (hket_iff.mp h).2.2.1⟩
        simp only [hblk, hnotz, ↓reduceIte, mul_zero, add_zero]
    · simp only [Bool.eq_true_of_not_eq_false hy0, Bool.true_eq_false, false_and, ↓reduceIte]
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hproj_coord]
  let embW : (Fin lam → Bool) ↪ (Fin m → Bool) :=
    ⟨fun w => Function.update (mkStateBitstring hm_eq k (Fin.cons true w)) ⟨0, by omega⟩ false,
      fun w₁ w₂ h => by
        funext i
        have hval := congrFun h ⟨i.succ.val + lam + 2, by omega⟩
        dsimp only at hval
        rw [Function.update_of_ne (hne0 (by omega) (by omega)),
          Function.update_of_ne (hne0 (by omega) (by omega))] at hval
        have h1 := congrFun (stateTargetBits_mkStateBitstring hm_eq k (Fin.cons true w₁)) i.succ
        have h2 := congrFun (stateTargetBits_mkStateBitstring hm_eq k (Fin.cons true w₂)) i.succ
        rw [stateTargetBits_apply, Fin.cons_succ] at h1 h2
        rw [← h1, hval, h2]⟩
  have hembW : ∀ w : Fin lam → Bool,
      embW w = Function.update (mkStateBitstring hm_eq k (Fin.cons true w)) ⟨0, by omega⟩ false :=
    fun _ => rfl
  have hsum_w : (∑ y : Fin m → Bool,
        ‖if y ⟨0, by omega⟩ = false ∧ y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
            stateTargetBits hm_eq y 0 = true then
          (1 / 2 : ℂ) *
            ((if (fun i : Fin lam => stateTargetBits hm_eq y i.succ) = z then 1 else 0) +
              α * (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm_eq y i.succ)
        else 0‖ ^ 2) =
      ∑ w : Fin lam → Bool,
        ‖(1 / 2 : ℂ) * ((if w = z then 1 else 0) + α * (Ψ ⟨lam, k⟩).ofLp w)‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embW))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h0 : embW w ⟨0, by omega⟩ = false := by rw [hembW, Function.update_self]
      have h1 : embW w ⟨1, by omega⟩ = true := by
        rw [hembW, Function.update_of_ne (hne0 (by omega) (by omega))]
        exact mkStateBitstring_one hm_eq k _
      have hk_w : stateKeyBits hm_eq (embW w) = k := by
        funext i
        rw [stateKeyBits_apply, hembW,
          Function.update_of_ne (hne0 (by omega) (by omega)),
          ← stateKeyBits_apply hm_eq (mkStateBitstring hm_eq k (Fin.cons true w)) i]
        exact congrFun (stateKeyBits_mkStateBitstring hm_eq k _) i
      have ht_w : stateTargetBits hm_eq (embW w) = Fin.cons true w := by
        funext j
        rw [stateTargetBits_apply, hembW,
          Function.update_of_ne (hne0 (by omega) (by omega)),
          ← stateTargetBits_apply hm_eq (mkStateBitstring hm_eq k (Fin.cons true w)) j]
        exact congrFun (stateTargetBits_mkStateBitstring hm_eq k _) j
      simp only [h0, h1, hk_w, ht_w, Fin.cons_zero, Fin.cons_succ, and_self, ↓reduceIte]
    · intro y _ hy
      by_cases hcond : y ⟨0, by omega⟩ = false ∧ y ⟨1, by omega⟩ = true ∧
          stateKeyBits hm_eq y = k ∧ stateTargetBits hm_eq y 0 = true
      · exfalso
        apply hy
        rw [Finset.mem_map]
        refine ⟨fun i => stateTargetBits hm_eq y i.succ, Finset.mem_univ _, ?_⟩
        funext idx
        by_cases hidx : idx = ⟨0, by omega⟩
        · subst hidx; rw [hembW, Function.update_self, hcond.1]
        · rw [hembW, Function.update_of_ne hidx]
          have hupd : Function.update y ⟨0, by omega⟩ true =
              mkStateBitstring hm_eq k
                (Fin.cons true fun i => stateTargetBits hm_eq y i.succ) := by
            have hu1 : (Function.update y ⟨0, by omega⟩ true) ⟨1, by omega⟩ = true := by
              rw [Function.update_of_ne (hne0 (by omega) (by omega))]; exact hcond.2.1
            have huk : stateKeyBits hm_eq (Function.update y ⟨0, by omega⟩ true) = k := by
              funext i
              rw [stateKeyBits_apply,
                Function.update_of_ne (hne0 (by omega) (by omega)),
                ← stateKeyBits_apply hm_eq y i]
              exact congrFun hcond.2.2.1 i
            have hut : stateTargetBits hm_eq (Function.update y ⟨0, by omega⟩ true) =
                Fin.cons true fun i => stateTargetBits hm_eq y i.succ := by
              funext j
              rw [stateTargetBits_apply,
                Function.update_of_ne (hne0 (by omega) (by omega)),
                ← stateTargetBits_apply hm_eq y j]
              refine Fin.cases ?_ (fun i => rfl) j
              exact hcond.2.2.2
            rw [← mkStateBitstring_key_target hm_eq (Function.update_self _ _ _) hu1, huk, hut]
          rw [← hupd, Function.update_of_ne hidx]
      · simp only [hcond, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
  rw [hsum_w]
  have hα_norm : ‖α‖ = 1 := by cases isImag <;> simp [α]
  have hsum_norm : ∑ w : Fin lam → Bool, ‖(Ψ ⟨lam, k⟩).ofLp w‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
  have hterm_exp : ∀ w : Fin lam → Bool,
      ‖(1 / 2 : ℂ) * ((if w = z then 1 else 0) + α * (Ψ ⟨lam, k⟩).ofLp w)‖ ^ 2 =
        (1 / 4 : ℝ) * (‖(Ψ ⟨lam, k⟩).ofLp w‖ ^ 2 +
          if w = z then 1 + 2 * (α * (Ψ ⟨lam, k⟩).ofLp z).re else 0) := fun w => by
    rw [norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    by_cases hw : w = z
    · subst hw
      simp only [↓reduceIte]
      have hsq : ‖(1 : ℂ) + α * (Ψ ⟨lam, k⟩).ofLp w‖ ^ 2 =
          1 + 2 * (α * (Ψ ⟨lam, k⟩).ofLp w).re + ‖(Ψ ⟨lam, k⟩).ofLp w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul,
          ← Complex.sq_norm, ← Complex.sq_norm, hα_norm, one_pow, one_mul, one_mul,
          Complex.conj_re]
        ring
      rw [hsq]; ring
    · simp only [hw, ↓reduceIte, zero_add, add_zero, norm_mul, hα_norm, one_mul]; ring
  simp_rw [hterm_exp]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_norm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hre_α : (α * (Ψ ⟨lam, k⟩).ofLp z).re =
      if isImag then ((Ψ ⟨lam, k⟩).ofLp z).im else ((Ψ ⟨lam, k⟩).ofLp z).re := by
    cases isImag <;> simp [α]
  rw [hre_α]
  ring

/-! ### Exact acceptance probability of `hadamardTestAlg` -/

/-- Exact acceptance probability of `hadamardTestAlg` on `((k, z), isImag)` for any unit state
`Ψ ⟨lam, k⟩`: `(1 + Re((Ψ ⟨lam, k⟩)_z)) / 2` if `isImag = false`, and
`(1 + Im((Ψ ⟨lam, k⟩)_z)) / 2` if `isImag = true`. -/
theorem classicalAcceptProb_hadamardTestAlg (C : List Bool → Bool) (Ψ : StateSpace)
    {lam : ℕ} (k z : Fin lam → Bool) (isImag : Bool) (hnorm : ‖Ψ ⟨lam, k⟩‖ = 1) :
    hadamardTestAlg.classicalAcceptProb (kretschmerOracle C Ψ)
        (encHadamardQuery ((List.ofFn k, List.ofFn z), isImag)) =
      (1 + if isImag then ((Ψ ⟨lam, k⟩).ofLp z).im else ((Ψ ⟨lam, k⟩).ofLp z).re) / 2 := by
  let u := encHadamardQuery ((List.ofFn k, List.ofFn z), isImag)
  let O := kretschmerOracle C Ψ
  let W := hadamardTestAlg.width u.length
  let m := 2 * lam + 3
  have hW_eq : W = 2 * u.length + 3 := rfl
  have hdec : decHadamardQuery.decode u = ((List.ofFn k, List.ofFn z), isImag) :=
    decHadamardQuery.decode_enc _
  have hlam_le_u : lam ≤ u.length := by
    dsimp only [u]
    rw [encHadamardQuery_eq, length_encPair]
    dsimp only
    rw [length_encPair]
    dsimp only
    simp only [encBits_apply, List.length_ofFn]
    omega
  have hmW : m ≤ W := by rw [hW_eq]; dsimp only [m]; omega
  let emb : Fin m ↪ Fin W := blockEmb 0 (by simpa using hmW)
  have hS : hadamardTestAlg.steps u.length = (2 * u.length + 8) + 1 := rfl
  have hnot_bad : ¬ (lam ≠ lam ∨ u.length < lam) := by omega
  have hstep_eq : ∀ s < 2 * u.length + 8,
      hadamardTestAlg.stepOp (u, List.replicate s false) =
        if s = 0 then QOp.gate (false, false, 1, [])
        else if s ≤ lam then
          if (List.ofFn k).getD (s - 1) false then QOp.gate (false, false, s + 1, []) else QOp.noop
        else if s = lam + 1 then QOp.gate (false, true, 0, [])
        else if s = lam + 2 then QOp.oracle (List.range m)
        else if s = lam + 3 then QOp.gate (false, false, 0, [])
        else if s = lam + 4 then QOp.gate (false, false, lam + 2, [0])
        else if s ≤ 2 * lam + 4 then
          if (List.ofFn z).getD (s - (lam + 5)) false then
            QOp.gate (false, false, (s - (lam + 5)) + lam + 3, [0])
          else QOp.noop
        else if s = 2 * lam + 5 then QOp.gate (false, false, 0, [])
        else if s = 2 * lam + 6 then
          if isImag then QOp.gate (true, true, 0, []) else QOp.noop
        else if s = 2 * lam + 7 then QOp.gate (false, true, 0, [])
        else QOp.noop := fun s hs => by
    rw [hadamardTestAlg_stepOp]
    simp only [hadamardStepOp, List.length_replicate, hdec, show s ≠ 2 * u.length + 8 by omega,
      ↓reduceIte, List.length_ofFn, hnot_bad, m]
  have hno_meas : ∀ t < 2 * u.length + 8, ∀ w,
      hadamardTestAlg.stepOp (u, List.replicate t false) ≠ .measure w := by
    intro t ht w
    rw [hstep_eq t ht]
    have hif : ∀ {P : Prop} [Decidable P] {a b : QOp},
        a ≠ .measure w → b ≠ .measure w → (if P then a else b) ≠ .measure w := by
      intro P _ a b ha hb; split_ifs <;> assumption
    repeat first | apply hif | exact fun h => nomatch h
  have hmeas :
      hadamardTestAlg.stepOp (u, List.replicate (2 * u.length + 8) false) = .measure 0 := by
    rw [hadamardTestAlg_stepOp]
    dsimp only [hadamardStepOp]
    rw [List.length_replicate, ite_eq_left rfl]
  have hne0_fin : ∀ {k : ℕ} (hk : k < m), k ≠ 0 → (⟨k, hk⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
    fun _ h heq => h (congrArg Fin.val heq)
  have hwf_not : ∀ i < m, PhaseGateCode.WellFormed m (false, false, i, []) := fun i hi => by
    simp [PhaseGateCode.WellFormed, GateCode.WellFormed, hi]
  have hwf_h : PhaseGateCode.WellFormed m (false, true, 0, []) := by
    simp [PhaseGateCode.WellFormed, GateCode.WellFormed, show 0 < m by omega]
  have hwf_cnot : ∀ i < m, i ≠ 0 → PhaseGateCode.WellFormed m (false, false, i, [0]) :=
    fun i hi hne => by
      simp [PhaseGateCode.WellFormed, GateCode.WellFormed, hi, show 0 < m by omega, hne]
  have hwf_s : PhaseGateCode.WellFormed m (true, true, 0, []) := by
    simp [PhaseGateCode.WellFormed, show 0 < m by omega]
  have hm_eq : 2 * lam + 3 = m := rfl
  let base : Fin m → Bool := mkStateBitstring hm_eq k fun _ => false
  let base0 : Fin m → Bool := Function.update base ⟨0, by omega⟩ false
  -- Phase 1: steps `0 .. lam` prepare `|base0⟩`.
  let kPref : ℕ → (Fin m → Bool) := fun t i =>
    if i.val = 1 then true
    else if 2 ≤ i.val ∧ i.val < t + 1 then (List.ofFn k).getD (i.val - 2) false
    else false
  have hphase1 : ∀ t ≤ lam,
      pureStepState hadamardTestAlg O u (ket fun _ => false) (t + 1) =
        embedState emb (fun _ => false) (ket (kPref (t + 1))) := by
    intro t ht
    induction t with
    | zero =>
      rw [pureStepState_succ, pureStepState_zero, initState_ket_false, hstep_eq 0 (by omega)]
      simp only [↓reduceIte, QPTAlgorithm.stepBranch_gate]
      have hket0 : (ket (fun _ : Fin W => false)) =
          embedState emb (fun _ => false) (ket (fun _ : Fin m => false)) := by
        ext y
        rw [embedState_apply, ket_apply, ket_apply]
        by_cases hy : AgreeOff emb y (fun _ => false)
        · simp only [hy, ↓reduceIte]
          have hiff : y = (fun _ => false) ↔ y ∘ emb = fun _ => false := by
            constructor
            · intro h; rw [h]; rfl
            · intro h; funext j
              by_cases hj : j.val < m
              · exact congrFun h ⟨j.val, hj⟩
              · exact hy j fun i hi => by
                  have hval : i.val = j.val := by simpa [emb, blockEmb, Fin.ext_iff] using hi
                  omega
          simp [hiff]
        · have hne : y ≠ fun _ => false := fun h => hy (by intro j _; rw [h])
          simp [hy, hne]
      rw [hket0, applyPhaseGate_embedState hmW (hwf_not 1 (by omega)),
        applyPhaseGate_not_ket (by omega : 1 < m)]
      refine congrArg (fun f : Fin m → Bool => embedState emb (fun _ => false) (ket f))
        (funext fun i => ?_)
      by_cases hi : i = ⟨1, by omega⟩
      · subst hi; simp only [Function.update_self, Bool.not_false, kPref, ↓reduceIte]
      · have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
        have hnot : ¬ (2 ≤ i.val ∧ i.val < 0 + 1 + 1) := by omega
        simp only [Function.update_of_ne hi, kPref, hne, hnot, ↓reduceIte]
    | succ t ih =>
      rw [pureStepState_succ, ih (Nat.le_of_succ_le ht), hstep_eq (t + 1) (by omega)]
      have hne0 : t + 1 ≠ 0 := by omega
      have hle : t + 1 ≤ lam := ht
      simp only [hne0, ↓reduceIte, hle, Nat.add_sub_cancel]
      by_cases hk_t : (List.ofFn k).getD t false = true
      · simp only [hk_t, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
        rw [applyPhaseGate_embedState hmW (hwf_not (t + 2) (by omega)),
          applyPhaseGate_not_ket (by omega : t + 2 < m)]
        refine congrArg (fun f : Fin m → Bool => embedState emb (fun _ => false) (ket f))
          (funext fun i => ?_)
        by_cases hi : i = ⟨t + 2, by omega⟩
        · subst hi
          have h1 : t + 2 ≠ 1 := by omega
          have h2 : ¬ (t + 2 < t + 1 + 1) := by omega
          have h3 : 2 ≤ t + 2 := by omega
          have h4 : t + 2 < t + 1 + 1 + 1 := by omega
          simp only [Function.update_self, kPref, h1, h2, h3, h4, and_false, and_true,
            Nat.add_sub_cancel, ↓reduceIte, Bool.not_false, hk_t]
        · have hne : i.val ≠ t + 2 := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          by_cases h1 : i.val = 1
          · simp only [kPref, h1, ↓reduceIte]
          · have hiff : (2 ≤ i.val ∧ i.val < t + 1 + 1) ↔ (2 ≤ i.val ∧ i.val < t + 1 + 1 + 1) := by
              omega
            simp only [kPref, h1, hiff, ↓reduceIte]
      · simp only [hk_t, Bool.false_eq_true, ↓reduceIte, QPTAlgorithm.stepBranch_noop]
        refine congrArg (fun f : Fin m → Bool => embedState emb (fun _ => false) (ket f))
          (funext fun i => ?_)
        by_cases h1 : i.val = 1
        · simp only [kPref, h1, ↓reduceIte]
        · by_cases hi : i.val = t + 2
          · have h2 : ¬ (i.val < t + 1 + 1) := by omega
            have h3 : 2 ≤ i.val := by omega
            have h4 : i.val < t + 1 + 1 + 1 := by omega
            have hkf : (List.ofFn k).getD (i.val - 2) false = false := by
              rw [hi, Nat.add_sub_cancel]
              exact Bool.eq_false_iff.mpr hk_t
            simp only [kPref, h1, h2, h3, h4, and_false, and_true, ↓reduceIte, hkf]
          · have hiff : (2 ≤ i.val ∧ i.val < t + 1 + 1) ↔ (2 ≤ i.val ∧ i.val < t + 1 + 1 + 1) := by
              omega
            simp only [kPref, h1, hiff, ↓reduceIte]
  have hkPref_eq : kPref (lam + 1) = base0 := by
    funext i
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]; simp [kPref, base0]
    · have hne0 : i ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      rw [show base0 i = base i from Function.update_of_ne hne0 _ _]
      dsimp only [kPref, base]
      rw [mkStateBitstring_apply]
      by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases hk : i.val < lam + 2
        · have h2 : 2 ≤ i.val := by omega
          have hlt : i.val - 2 < lam := by omega
          simp only [h0, h1, hk, h2, and_self, ↓reduceDIte, ↓reduceIte,
            List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, Option.getD_some]
        · simp only [h0, h1, hk, and_false, ↓reduceDIte, ↓reduceIte]
  -- Phase 2: step `lam + 1` (`H 0`) and step `lam + 2` (`.oracle (List.range m)`).
  let ψState : Qubits m := WithLp.toLp 2 fun y =>
    if y ⟨0, by omega⟩ = true ∧ y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
        stateTargetBits hm_eq y 0 = true then
      (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm_eq y i.succ
    else 0
  have hphase2 : pureStepState hadamardTestAlg O u (ket fun _ => false) (lam + 3) =
      embedState emb (fun _ => false)
        (((Real.sqrt 2 : ℂ)⁻¹) • (ket base0 + ψState)) := by
    have hs1 : pureStepState hadamardTestAlg O u (ket fun _ => false) (lam + 2) =
        embedState emb (fun _ => false)
          (((Real.sqrt 2 : ℂ)⁻¹) • (ket base0 + ket base)) := by
      rw [pureStepState_succ, hphase1 lam le_rfl, hkPref_eq, hstep_eq (lam + 1) (by omega)]
      have hne0 : lam + 1 ≠ 0 := by omega
      have hnle : ¬ (lam + 1 ≤ lam) := by omega
      simp only [hne0, hnle, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
      rw [applyPhaseGate_embedState hmW hwf_h, applyPhaseGate_hadamard_ket (by omega : 0 < m)]
      have hb0_0 : base0 ⟨0, by omega⟩ = false := Function.update_self _ _ _
      have hupd_f : Function.update base0 ⟨0, by omega⟩ false = base0 := by
        funext i; by_cases hi : i = ⟨0, by omega⟩
        · subst hi; rw [Function.update_self, hb0_0]
        · rw [Function.update_of_ne hi]
      have hupd_t : Function.update base0 ⟨0, by omega⟩ true = base := by
        funext i; by_cases hi : i = ⟨0, by omega⟩
        · subst hi; rw [Function.update_self]; exact (mkStateBitstring_zero hm_eq k _).symm
        · rw [Function.update_of_ne hi]; exact Function.update_of_ne hi _ _
      rw [hb0_0, hupd_f, hupd_t]
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      rfl
    rw [pureStepState_succ, hs1, hstep_eq (lam + 2) (by omega)]
    have hne0 : lam + 2 ≠ 0 := by omega
    have hnle : ¬ (lam + 2 ≤ lam) := by omega
    have hne1 : lam + 2 ≠ lam + 1 := by omega
    simp only [hne0, hnle, hne1, ↓reduceIte, QPTAlgorithm.stepBranch_oracle]
    rw [applyOracle_range_embedState O hmW, map_smul, map_add,
      kretschmerOracle_ket_ctrl_false C Ψ (by omega : 3 ≤ m) (Function.update_self _ _ _),
      kretschmerOracle_ket_state_zero C Ψ hm_eq k hnorm]
  -- Phase 3: `NOT 0`, `CNOT (0 → lam + 2)`, target `CNOT`s, `NOT 0`.
  let ψState0 : Qubits m := WithLp.toLp 2 fun y =>
    if y ⟨0, by omega⟩ = false ∧ y ⟨1, by omega⟩ = true ∧ stateKeyBits hm_eq y = k ∧
        stateTargetBits hm_eq y 0 = true then
      (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm_eq y i.succ
    else 0
  have hnot0_ψ : applyPhaseGate m (false, false, 0, []) ψState = ψState0 := by
    have hlin : ∀ v : Qubits m, (applyPhaseGate m (false, false, 0, []) v).ofLp =
        fun y => v.ofLp (Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩))) := fun v => by
      have hv : v = ∑ x : Fin m → Bool, v.ofLp x • ket x := by ext y; simp [ket_apply]
      funext y
      conv_lhs => rw [hv, map_sum]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, applyPhaseGate_not_ket (by omega : 0 < m), ket_apply]
      rw [Finset.sum_eq_single (Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩)))]
      · have hinv : Function.update (Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩)))
            ⟨0, by omega⟩
            (!((Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩))) ⟨0, by omega⟩)) = y := by
          funext i; by_cases hi : i = ⟨0, by omega⟩
          · subst hi; rw [Function.update_self, Function.update_self, Bool.not_not]
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        rw [hinv, ite_eq_left rfl, mul_one]
      · intro x _ hne
        have hne' : y ≠ Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)) := by
          intro h
          apply hne
          rw [h]
          funext i; by_cases hi : i = ⟨0, by omega⟩
          · subst hi; rw [Function.update_self, Function.update_self, Bool.not_not]
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        rw [ite_eq_right hne', mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    ext y
    rw [congrFun (hlin ψState) y]
    have h1 : (Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩))) ⟨1, by omega⟩ =
        y ⟨1, by omega⟩ := Function.update_of_ne (hne0_fin (by omega) (by omega)) _ _
    have hk_upd : stateKeyBits hm_eq (Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩))) =
        stateKeyBits hm_eq y := by
      funext i
      rw [stateKeyBits_apply, stateKeyBits_apply]
      exact Function.update_of_ne (hne0_fin (by omega) (by omega)) _ _
    have ht_upd : stateTargetBits hm_eq (Function.update y ⟨0, by omega⟩ (!(y ⟨0, by omega⟩))) =
        stateTargetBits hm_eq y := by
      funext j
      rw [stateTargetBits_apply, stateTargetBits_apply]
      exact Function.update_of_ne (hne0_fin (by omega) (by omega)) _ _
    simp only [ψState, ψState0, Function.update_self, h1, hk_upd, ht_upd]
    cases y ⟨0, by omega⟩ <;> simp
  have hnot0_ψ0 : applyPhaseGate m (false, false, 0, []) ψState0 = ψState := by
    have hinv : ∀ v : Qubits m,
        applyPhaseGate m (false, false, 0, []) (applyPhaseGate m (false, false, 0, []) v) = v := by
      intro v
      have hv : v = ∑ x : Fin m → Bool, v.ofLp x • ket x := by ext y; simp [ket_apply]
      rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, applyPhaseGate_not_ket (by omega : 0 < m),
        applyPhaseGate_not_ket (by omega : 0 < m)]
      refine congrArg (fun f : Fin m → Bool => v.ofLp x • ket f) (funext fun i => ?_)
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; rw [Function.update_self, Function.update_self, Bool.not_not]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    rw [← hnot0_ψ, hinv]
  have hcnot_ψ0 : ∀ tgt < m, tgt ≠ 0 →
      applyPhaseGate m (false, false, tgt, [0]) ψState0 = ψState0 := fun tgt htgt hne0 => by
    have hv : ψState0 = ∑ x : Fin m → Bool, ψState0.ofLp x • ket x := by ext y; simp [ket_apply]
    conv_lhs => rw [hv, map_sum]
    conv_rhs => rw [hv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul]
    by_cases hx0 : x ⟨0, by omega⟩ = false
    · rw [applyPhaseGate_cnot_ket (by omega : 0 < m) htgt hne0.symm, hx0]
      simp [Function.update_eq_self]
    · have hz0 : ψState0.ofLp x = 0 := by
        dsimp only [ψState0]
        simp only [Bool.eq_true_of_not_eq_false hx0, Bool.true_eq_false, false_and, ↓reduceIte]
      simp only [hz0, zero_smul]
  have hstep3 : pureStepState hadamardTestAlg O u (ket fun _ => false) (lam + 4) =
      embedState emb (fun _ => false)
        (((Real.sqrt 2 : ℂ)⁻¹) • (ket base + ψState0)) := by
    rw [pureStepState_succ, hphase2, hstep_eq (lam + 3) (by omega)]
    have h0 : lam + 3 ≠ 0 := by omega
    have h1 : ¬ (lam + 3 ≤ lam) := by omega
    have h2 : lam + 3 ≠ lam + 1 := by omega
    have h3 : lam + 3 ≠ lam + 2 := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
    rw [applyPhaseGate_embedState hmW (hwf_not 0 (by omega)), map_smul, map_add,
      applyPhaseGate_not_ket (by omega : 0 < m), hnot0_ψ]
    have hupd : Function.update base0 ⟨0, by omega⟩ (!(base0 ⟨0, by omega⟩)) = base := by
      funext i; by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        rw [Function.update_self]
        have hb0 : base0 ⟨0, by omega⟩ = false := Function.update_self _ _ _
        rw [hb0, Bool.not_false]
        exact (mkStateBitstring_zero hm_eq k _).symm
      · rw [Function.update_of_ne hi]; exact Function.update_of_ne hi _ _
    rw [hupd]
  let zPref : ℕ → (Fin m → Bool) := fun t =>
    mkStateBitstring hm_eq k fun j =>
      if h0 : j.val = 0 then true
      else if j.val - 1 < t then z ⟨j.val - 1, by have := j.isLt; omega⟩
      else false
  have hstep4 : pureStepState hadamardTestAlg O u (ket fun _ => false) (lam + 5) =
      embedState emb (fun _ => false)
        (((Real.sqrt 2 : ℂ)⁻¹) • (ket (zPref 0) + ψState0)) := by
    rw [pureStepState_succ, hstep3, hstep_eq (lam + 4) (by omega)]
    have h0 : lam + 4 ≠ 0 := by omega
    have h1 : ¬ (lam + 4 ≤ lam) := by omega
    have h2 : lam + 4 ≠ lam + 1 := by omega
    have h3 : lam + 4 ≠ lam + 2 := by omega
    have h4 : lam + 4 ≠ lam + 3 := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
    rw [applyPhaseGate_embedState hmW (hwf_cnot (lam + 2) (by omega) (by omega)),
      map_smul, map_add,
      applyPhaseGate_cnot_ket (by omega : 0 < m) (by omega : lam + 2 < m) (by omega),
      hcnot_ψ0 (lam + 2) (by omega) (by omega)]
    refine congrArg (fun f : Fin m → Bool =>
        embedState emb (fun _ => false) (((Real.sqrt 2 : ℂ)⁻¹) • (ket f + ψState0)))
      (funext fun i => ?_)
    by_cases hi : i = ⟨lam + 2, by omega⟩
    · subst hi
      have hb0 : base ⟨0, by omega⟩ = true := mkStateBitstring_zero hm_eq k _
      rw [Function.update_self, ite_eq_left hb0]
      dsimp only [base, zPref]
      rw [mkStateBitstring_apply, mkStateBitstring_apply]
      have ha : ¬ (lam + 2 = 0) := by omega
      have hb : ¬ (lam + 2 = 1) := by omega
      have hc : ¬ (lam + 2 < lam + 2) := by omega
      simp only [ha, hb, hc, ↓reduceDIte, Nat.sub_self, Bool.not_false]
    · rw [Function.update_of_ne hi]
      have hne : i.val ≠ lam + 2 := fun h => hi (Fin.ext h)
      dsimp only [base, zPref]
      rw [mkStateBitstring_apply, mkStateBitstring_apply]
      by_cases h0' : i.val = 0
      · simp only [h0', ↓reduceDIte]
      · by_cases h1' : i.val = 1
        · simp only [h1', ↓reduceDIte]
        · by_cases hk' : i.val < lam + 2
          · simp only [h0', h1', hk', ↓reduceDIte]
          · have hne0 : i.val - (lam + 2) ≠ 0 := by omega
            simp only [h0', h1', hk', ↓reduceDIte, hne0, ↓reduceIte, Nat.not_lt_zero]
  have hphase3 : ∀ t ≤ lam,
      pureStepState hadamardTestAlg O u (ket fun _ => false) (lam + 5 + t) =
        embedState emb (fun _ => false)
          (((Real.sqrt 2 : ℂ)⁻¹) • (ket (zPref t) + ψState0)) := by
    intro t ht
    induction t with
    | zero => simpa using hstep4
    | succ t ih =>
      rw [show lam + 5 + (t + 1) = (lam + 5 + t) + 1 by omega, pureStepState_succ,
        ih (Nat.le_of_succ_le ht), hstep_eq (lam + 5 + t) (by omega)]
      have h0 : lam + 5 + t ≠ 0 := by omega
      have h1 : ¬ (lam + 5 + t ≤ lam) := by omega
      have h2 : lam + 5 + t ≠ lam + 1 := by omega
      have h3 : lam + 5 + t ≠ lam + 2 := by omega
      have h4 : lam + 5 + t ≠ lam + 3 := by omega
      have h5 : lam + 5 + t ≠ lam + 4 := by omega
      have hle : lam + 5 + t ≤ 2 * lam + 4 := by omega
      have hsub : lam + 5 + t - (lam + 5) = t := by omega
      simp only [h0, h1, h2, h3, h4, h5, hle, ↓reduceIte, hsub]
      by_cases hzt : (List.ofFn z).getD t false = true
      · have hzval : z ⟨t, by omega⟩ = true := by
          simpa [List.getD_eq_getElem?_getD, show t < lam by omega] using hzt
        simp only [hzt, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
        rw [applyPhaseGate_embedState hmW (hwf_cnot (t + lam + 3) (by omega) (by omega)),
          map_smul, map_add,
          applyPhaseGate_cnot_ket (by omega : 0 < m) (by omega : t + lam + 3 < m) (by omega),
          hcnot_ψ0 (t + lam + 3) (by omega) (by omega)]
        refine congrArg (fun f : Fin m → Bool =>
            embedState emb (fun _ => false) (((Real.sqrt 2 : ℂ)⁻¹) • (ket f + ψState0)))
          (funext fun i => ?_)
        have hz0 : zPref t ⟨0, by omega⟩ = true := mkStateBitstring_zero hm_eq k _
        by_cases hi : i = ⟨t + lam + 3, by omega⟩
        · subst hi
          simp only [Function.update_self, hz0, ↓reduceIte]
          dsimp only [zPref]
          rw [mkStateBitstring_apply, mkStateBitstring_apply]
          have hc0 : t + lam + 3 ≠ 0 := by omega
          have hc1 : t + lam + 3 ≠ 1 := by omega
          have hck : ¬ (t + lam + 3 < lam + 2) := by omega
          have hsub1 : t + lam + 3 - (lam + 2) = t + 1 := by omega
          simp only [hc0, hc1, hck, ↓reduceDIte, hsub1, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel, lt_irrefl, lt_add_iff_pos_right,
            Nat.zero_lt_one, Bool.not_false, hzval]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ t + lam + 3 := fun h => hi (Fin.ext h)
          dsimp only [zPref]
          rw [mkStateBitstring_apply, mkStateBitstring_apply]
          by_cases ha : i.val = 0
          · simp only [ha, ↓reduceDIte]
          · by_cases hb : i.val = 1
            · simp only [hb, ↓reduceDIte]
            · by_cases hc : i.val < lam + 2
              · simp only [ha, hb, hc, ↓reduceDIte]
              · simp only [ha, hb, hc, ↓reduceDIte]
                by_cases hd : i.val - (lam + 2) = 0
                · simp only [hd, ↓reduceDIte]
                · have hiff : i.val - (lam + 2) - 1 < t ↔ i.val - (lam + 2) - 1 < t + 1 := by
                    omega
                  simp only [hd, hiff, ↓reduceDIte]
      · have hzval : z ⟨t, by omega⟩ = false := by
          have hget : (List.ofFn z).getD t false = z ⟨t, by omega⟩ := by
            simp [List.getD_eq_getElem?_getD, show t < lam by omega]
          rw [hget] at hzt
          exact Bool.eq_false_iff.mpr hzt
        simp only [hzt, Bool.false_eq_true, ↓reduceIte, QPTAlgorithm.stepBranch_noop]
        refine congrArg (fun f : Fin m → Bool =>
            embedState emb (fun _ => false) (((Real.sqrt 2 : ℂ)⁻¹) • (ket f + ψState0)))
          (funext fun i => ?_)
        dsimp only [zPref]
        rw [mkStateBitstring_apply, mkStateBitstring_apply]
        by_cases ha : i.val = 0
        · simp only [ha, ↓reduceDIte]
        · by_cases hb : i.val = 1
          · simp only [hb, ↓reduceDIte]
          · by_cases hc : i.val < lam + 2
            · simp only [ha, hb, hc, ↓reduceDIte]
            · simp only [ha, hb, hc, ↓reduceDIte]
              by_cases hd : i.val - (lam + 2) = 0
              · simp only [hd, ↓reduceDIte]
              · by_cases hit : i.val - (lam + 2) - 1 = t
                · have hnt : ¬ (i.val - (lam + 2) - 1 < t) := by omega
                  have hlt : i.val - (lam + 2) - 1 < t + 1 := by omega
                  have hfin : (⟨i.val - (lam + 2) - 1, by omega⟩ : Fin lam) = ⟨t, by omega⟩ :=
                    Fin.ext hit
                  simp only [hd, hnt, hlt, hfin, hzval, ↓reduceDIte, ↓reduceIte]
                · have hiff : i.val - (lam + 2) - 1 < t ↔ i.val - (lam + 2) - 1 < t + 1 := by
                    omega
                  simp only [hd, hiff, ↓reduceDIte]
  let targetZ : Fin m → Bool := mkStateBitstring hm_eq k (Fin.cons true z)
  let targetZ0 : Fin m → Bool := Function.update targetZ ⟨0, by omega⟩ false
  have hzPref_eq : zPref lam = targetZ := by
    funext i
    dsimp only [zPref, targetZ]
    rw [mkStateBitstring_apply, mkStateBitstring_apply]
    by_cases ha : i.val = 0
    · simp only [ha, ↓reduceDIte]
    · by_cases hb : i.val = 1
      · simp only [hb, ↓reduceDIte]
      · by_cases hc : i.val < lam + 2
        · simp only [ha, hb, hc, ↓reduceDIte]
        · simp only [ha, hb, hc, ↓reduceDIte]
          by_cases h0j : i.val - (lam + 2) = 0
          · simp only [h0j, ↓reduceDIte]
            rfl
          · let r : Fin lam := ⟨i.val - (lam + 2) - 1, by omega⟩
            have hfin : (⟨i.val - (lam + 2), by omega⟩ : Fin (lam + 1)) = r.succ :=
              Fin.ext (by dsimp only [r, Fin.val_succ]; omega)
            have hlt : i.val - (lam + 2) - 1 < lam := by omega
            simp only [h0j, hlt, hfin, ↓reduceDIte, ↓reduceIte, Fin.cons_succ]
            rfl
  -- Phase 4: `NOT 0`, optional `S† 0`, `H 0`, then `.noop` padding.
  let α : ℂ := if isImag then -Complex.I else 1
  have hstep_not0 : pureStepState hadamardTestAlg O u (ket fun _ => false) (2 * lam + 6) =
      embedState emb (fun _ => false)
        (((Real.sqrt 2 : ℂ)⁻¹) • (ket targetZ0 + ψState)) := by
    have hpre := hphase3 lam le_rfl
    rw [show lam + 5 + lam = 2 * lam + 5 by omega, hzPref_eq] at hpre
    rw [pureStepState_succ, hpre, hstep_eq (2 * lam + 5) (by omega)]
    have h0 : 2 * lam + 5 ≠ 0 := by omega
    have h1 : ¬ (2 * lam + 5 ≤ lam) := by omega
    have h2 : 2 * lam + 5 ≠ lam + 1 := by omega
    have h3 : 2 * lam + 5 ≠ lam + 2 := by omega
    have h4 : 2 * lam + 5 ≠ lam + 3 := by omega
    have h5 : 2 * lam + 5 ≠ lam + 4 := by omega
    have h6 : ¬ (2 * lam + 5 ≤ 2 * lam + 4) := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
    rw [applyPhaseGate_embedState hmW (hwf_not 0 (by omega)), map_smul, map_add,
      applyPhaseGate_not_ket (by omega : 0 < m), hnot0_ψ0]
    have ht0 : targetZ ⟨0, by omega⟩ = true := mkStateBitstring_zero hm_eq k _
    rw [ht0, Bool.not_true]
  have hstep_phase : pureStepState hadamardTestAlg O u (ket fun _ => false) (2 * lam + 7) =
      embedState emb (fun _ => false)
        (((Real.sqrt 2 : ℂ)⁻¹) • (ket targetZ0 + α • ψState)) := by
    rw [pureStepState_succ, hstep_not0, hstep_eq (2 * lam + 6) (by omega)]
    have h0 : 2 * lam + 6 ≠ 0 := by omega
    have h1 : ¬ (2 * lam + 6 ≤ lam) := by omega
    have h2 : 2 * lam + 6 ≠ lam + 1 := by omega
    have h3 : 2 * lam + 6 ≠ lam + 2 := by omega
    have h4 : 2 * lam + 6 ≠ lam + 3 := by omega
    have h5 : 2 * lam + 6 ≠ lam + 4 := by omega
    have h6 : ¬ (2 * lam + 6 ≤ 2 * lam + 4) := by omega
    have h7 : 2 * lam + 6 ≠ 2 * lam + 5 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    cases isImag
    · simp only [Bool.false_eq_true, ↓reduceIte, QPTAlgorithm.stepBranch_noop, α, one_smul]
    · simp only [↓reduceIte, QPTAlgorithm.stepBranch_gate]
      rw [applyPhaseGate_embedState hmW hwf_s, map_smul, map_add,
        applyPhaseGate_ctrlPhase_ket true (by omega : 0 < m)]
      have ht0 : targetZ0 ⟨0, by omega⟩ = false := Function.update_self _ _ _
      rw [ht0]
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      have hs_ψ : applyPhaseGate m (true, true, 0, []) ψState = (-Complex.I) • ψState := by
        have hv : ψState = ∑ x : Fin m → Bool, ψState.ofLp x • ket x := by ext y; simp [ket_apply]
        conv_lhs => rw [hv, map_sum]
        conv_rhs => rw [hv, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, applyPhaseGate_ctrlPhase_ket true (by omega : 0 < m)]
        by_cases hx0 : x ⟨0, by omega⟩ = true
        · simp only [hx0, ↓reduceIte, Bool.cond_true, smul_smul, mul_comm]
        · have hz0 : ψState.ofLp x = 0 := by
            dsimp only [ψState]
            simp only [Bool.eq_false_iff.mpr hx0, Bool.false_eq_true, false_and, ↓reduceIte]
          simp only [hz0, zero_smul, smul_zero]
      rw [hs_ψ]
      rfl
  let finalSmall : Qubits m :=
    applyPhaseGate m (false, true, 0, []) (((Real.sqrt 2 : ℂ)⁻¹) • (ket targetZ0 + α • ψState))
  have hstep_h : pureStepState hadamardTestAlg O u (ket fun _ => false) (2 * lam + 8) =
      embedState emb (fun _ => false) finalSmall := by
    rw [pureStepState_succ, hstep_phase, hstep_eq (2 * lam + 7) (by omega)]
    have h0 : 2 * lam + 7 ≠ 0 := by omega
    have h1 : ¬ (2 * lam + 7 ≤ lam) := by omega
    have h2 : 2 * lam + 7 ≠ lam + 1 := by omega
    have h3 : 2 * lam + 7 ≠ lam + 2 := by omega
    have h4 : 2 * lam + 7 ≠ lam + 3 := by omega
    have h5 : 2 * lam + 7 ≠ lam + 4 := by omega
    have h6 : ¬ (2 * lam + 7 ≤ 2 * lam + 4) := by omega
    have h7 : 2 * lam + 7 ≠ 2 * lam + 5 := by omega
    have h8 : 2 * lam + 7 ≠ 2 * lam + 6 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, QPTAlgorithm.stepBranch_gate]
    rw [applyPhaseGate_embedState hmW hwf_h]
  have hstep_pad : ∀ t, 2 * lam + 8 ≤ t → t ≤ 2 * u.length + 8 →
      pureStepState hadamardTestAlg O u (ket fun _ => false) t =
        embedState emb (fun _ => false) finalSmall := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases hbase : t + 1 = 2 * lam + 8
      · rw [hbase]; exact hstep_h
      · rw [pureStepState_succ, ih (by omega) (by omega), hstep_eq t (by omega)]
        have h0 : t ≠ 0 := by omega
        have h1 : ¬ (t ≤ lam) := by omega
        have h2 : t ≠ lam + 1 := by omega
        have h3 : t ≠ lam + 2 := by omega
        have h4 : t ≠ lam + 3 := by omega
        have h5 : t ≠ lam + 4 := by omega
        have h6 : ¬ (t ≤ 2 * lam + 4) := by omega
        have h7 : t ≠ 2 * lam + 5 := by omega
        have h8 : t ≠ 2 * lam + 6 := by omega
        have h9 : t ≠ 2 * lam + 7 := by omega
        simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, QPTAlgorithm.stepBranch_noop]
  have hfinal_state : pureStepState hadamardTestAlg O u (ket fun _ => false) (2 * u.length + 8) =
      embedState emb (fun _ => false) finalSmall :=
    hstep_pad (2 * u.length + 8) (by omega) le_rfl
  have hacc_eq : hadamardTestAlg.classicalAcceptProb O u =
      ‖projectWire m 0 false finalSmall‖ ^ 2 := by
    rw [QPTAlgorithm.classicalAcceptProb_eq,
      hadamardTestAlg.acceptProb_eq_outputPMF_headD O u (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalOutputPMF_eq, PMF.map_apply]
    have hfin : ∀ b : Bool,
        hadamardTestAlg.finish (u, List.replicate (2 * u.length + 8) false ++ [b]) = [!b] :=
      fun b => by
        rw [hadamardTestAlg_finish, list_getLastD_eq_reverse_headD]
        simp
    have htsum : (∑' a, @ite ENNReal (true = a.headD false) (Classical.propDecidable _)
          (hadamardTestAlg.classicalOutputPMF O u a) 0) =
        hadamardTestAlg.classicalOutputPMF O u [true] := by
      have hsupp : ∀ a : List Bool, a ≠ [true] → a ≠ [false] →
          hadamardTestAlg.classicalOutputPMF O u a = 0 := fun a ha1 ha2 => by
        rw [classicalOutputPMF_single_final_measure hadamardTestAlg O u hS hno_meas hmeas a,
          hfin false, hfin true]
        simp only [Bool.not_false, Bool.not_true, ite_eq_right (Ne.symm ha1),
          ite_eq_right (Ne.symm ha2), mul_zero, add_zero]
      rw [tsum_eq_single [true]]
      · simp
      · intro a ha
        by_cases ha2 : a = [false]
        · subst ha2; simp
        · simp [hsupp a ha ha2]
    rw [htsum, classicalOutputPMF_single_final_measure hadamardTestAlg O u hS hno_meas hmeas [true],
      hfin false, hfin true]
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, mul_one, List.cons.injEq,
      Bool.false_eq_true, and_true, mul_zero, add_zero, ENNReal.toReal_ofReal (sq_nonneg _),
      hfinal_state]
    change ‖projectWire W 0 false (embedState emb (fun _ => false) finalSmall)‖ ^ 2 = _
    rw [projectWire_embedState hmW (by omega : 0 < m), LinearIsometry.norm_map]
  rw [hacc_eq]
  exact hadamard_proj_norm_sq Ψ k z isImag hnorm

end Papers.arxiv_2402_13324
