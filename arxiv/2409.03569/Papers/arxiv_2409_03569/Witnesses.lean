module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03569.Forq
public import Papers.arxiv_2409_03569.LimitAverage

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Running Examples, Formalization-Note Counterexamples, and Joint-Hypothesis Witnesses

This module formalizes:

1. **Figure 1 (`main.tex:229-271`)**: the 4-state, 4-letter device power-consumption automaton
   `powerAutomaton` (`p0, p1, p2, p3` over `{on, off, eco, err}`) together with every claimed
   evaluation in the introduction (`(off · on)^ω` has `Inf = 0` and `LimInfAvg = LimSupAvg = 1`;
   `on^ω` witnesses `topVal valLimInfAvg = 2`; `powerAutomaton` is non-empty w.r.t. `1`).
2. **Formalization Note counterexamples (`main.tex:441`)**: concrete 2-state witnesses
   `counterexample_incomingTop_fails_valInf` and `counterexample_incomingTop_fails_valSup` showing
   why naive incoming-transition top-value reweighting fails for non-prefix-independent `Inf` and
   `Sup` automata, paired with the sharp repair via `supSafetyClosureAuto` and
   `detSupLivenessAuto`.
3. **Non-degenerate joint-hypothesis witnesses**: concrete intended-domain instantiations of
   runtime monitoring (`DecisionProblems`), safety-liveness decomposition
   (`SafetyLivenessConstructions`), FORQ inclusion covers and polynomial translations (`Forq`),
   and the limit-average constant-function reduction (`LimitAverage`) on both constant and
   non-constant multi-state automata.
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter
open scoped BigOperators

/-! ### Figure 1: Power-consumption automaton (`main.tex:229-271`) -/

/-- Input alphabet `{on, off, eco, err}` of the power-consumption automaton in Figure 1
(`main.tex:233-263`). -/
inductive PowerAction : Type
  | on
  | off
  | eco
  | err
  deriving DecidableEq

instance : Fintype PowerAction where
  elems := {.on, .off, .eco, .err}
  complete a := by cases a <;> simp

instance : Nonempty PowerAction := ⟨.on⟩

/-- States `{p0, p1, p2, p3}` of the power-consumption automaton in Figure 1
(`main.tex:238-242`). -/
inductive PowerState : Type
  | p0
  | p1
  | p2
  | p3
  deriving DecidableEq

instance : Fintype PowerState where
  elems := {.p0, .p1, .p2, .p3}
  complete q := by cases q <;> simp

/-- Transition target of `powerAutomaton` from state `q` on action `a`. -/
def powerNext (q : PowerState) (a : PowerAction) : ℚ × PowerState :=
  match q with
  | .p3 => (0, .p3)
  | .p0 | .p1 | .p2 =>
    match a with
    | .on => (2, .p0)
    | .off => (0, .p1)
    | .eco => (1, .p2)
    | .err => (0, .p3)

/-- The 4-state quantitative automaton from Figure 1 (`main.tex:233-263`) modeling device power
consumption over `{on, off, eco, err}`. -/
def powerAutomaton : QuantAutomaton PowerAction PowerState where
  init := .p0
  delta q a := {powerNext q a}
  total _ _ := Finset.singleton_nonempty _

/-- `powerAutomaton` is deterministic (`main.tex:233-263`). -/
theorem powerAutomaton_isDeterministic : powerAutomaton.IsDeterministic :=
  QuantAutomaton.isDeterministic_iff.mpr fun _ _ ↦ Finset.card_singleton _

/-- The alternating word `(off · on)^ω` from `main.tex:231`. -/
def offOnWord : ωSequence PowerAction :=
  periodicWord [.off, .on] (by simp)

private lemma offOnWord_even (k : ℕ) : offOnWord (2 * k) = .off := by
  simp only [offOnWord, periodicWord_apply, List.length_cons, List.length_nil]
  have hmod : (2 * k) % 2 = 0 := by omega
  simp [hmod]

private lemma offOnWord_odd (k : ℕ) : offOnWord (2 * k + 1) = .on := by
  simp only [offOnWord, periodicWord_apply, List.length_cons, List.length_nil]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [hmod]

private def powerRunOffOn : powerAutomaton.Run offOnWord where
  states n := if n % 2 = 0 then .p0 else .p1
  weights n := if n % 2 = 0 then 0 else 2
  start := rfl
  step i := by
    simp only [powerAutomaton, Finset.mem_singleton]
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) % 2 = 0 := by omega
      have h2 : (k + k + 1) % 2 = 1 := by omega
      have hw : offOnWord (k + k) = .off := by
        simpa [two_mul] using offOnWord_even k
      simp [h1, h2, hw, powerNext]
    · have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
      have hw : offOnWord (2 * k + 1) = .on := offOnWord_odd k
      simp [h1, h2, hw, powerNext]

/-- Figure 1 claim (`main.tex:231`): `(off · on)^ω` has `Inf`-value `0`. -/
theorem powerAutomaton_eval_offOn_valInf :
    powerAutomaton.eval valInf offOnWord = 0 := by
  rw [QuantAutomaton.eval_eq_of_isDeterministic powerAutomaton_isDeterministic valInf powerRunOffOn]
  apply le_antisymm
  · have h0 := (le_valInf_iff_of_finite_range (powerAutomaton.run_weights_mem powerRunOffOn) _).mp
      le_rfl 0
    simpa [powerRunOffOn] using h0
  · rw [le_valInf_iff_of_finite_range (powerAutomaton.run_weights_mem powerRunOffOn)]
    intro i
    dsimp only [powerRunOffOn]
    split_ifs <;> norm_num

private lemma powerRunOffOn_periodic (k r : ℕ) (_ : r < 2) :
    powerRunOffOn.weights (k * 2 + r) = powerRunOffOn.weights r := by
  dsimp only [powerRunOffOn]
  have hmod : (k * 2 + r) % 2 = r % 2 := by omega
  rw [hmod]

/-- Figure 1 claim (`main.tex:231`): `(off · on)^ω` has `LimInfAvg`-value `1`. -/
theorem powerAutomaton_eval_offOn_valLimInfAvg :
    powerAutomaton.eval valLimInfAvg offOnWord = 1 := by
  rw [QuantAutomaton.eval_eq_of_isDeterministic powerAutomaton_isDeterministic valLimInfAvg
    powerRunOffOn, valLimInfAvg_periodic (p := 2) (by norm_num) powerRunOffOn_periodic]
  simp [Finset.sum_range_succ, powerRunOffOn]

/-- Figure 1 claim (`main.tex:231`): `(off · on)^ω` has `LimSupAvg`-value `1`. -/
theorem powerAutomaton_eval_offOn_valLimSupAvg :
    powerAutomaton.eval valLimSupAvg offOnWord = 1 := by
  rw [QuantAutomaton.eval_eq_of_isDeterministic powerAutomaton_isDeterministic valLimSupAvg
    powerRunOffOn, valLimSupAvg_periodic (p := 2) (by norm_num) powerRunOffOn_periodic]
  simp [Finset.sum_range_succ, powerRunOffOn]

private lemma powerAutomaton_weight_le_two {q q' : PowerState} {a : PowerAction} {x : ℚ}
    (h : (x, q') ∈ powerAutomaton.delta q a) : x ≤ 2 := by
  simp only [powerAutomaton, Finset.mem_singleton] at h
  cases q <;> cases a <;> simp [powerNext] at h <;> linarith

private def powerRunOn : powerAutomaton.Run (ωSequence.const .on) where
  states _ := .p0
  weights _ := 2
  start := rfl
  step _ := by simp [powerAutomaton, powerNext]

/-- Figure 1 claim (`main.tex:270`): `on^ω` achieves `LimInfAvg`-value `2`. -/
theorem powerAutomaton_eval_on_valLimInfAvg :
    powerAutomaton.eval valLimInfAvg (ωSequence.const .on) = 2 := by
  rw [QuantAutomaton.eval_eq_of_isDeterministic powerAutomaton_isDeterministic valLimInfAvg
    powerRunOn]
  have hw : powerRunOn.weights = fun _ ↦ (2 : ℚ) := rfl
  rw [hw, valLimInfAvg_const]
  norm_num

/-- Figure 1 claim (`main.tex:270`): the top value of `powerAutomaton` under `LimInfAvg` is `2`. -/
theorem powerAutomaton_topVal_valLimInfAvg :
    powerAutomaton.topVal valLimInfAvg = 2 := by
  apply le_antisymm
  · refine powerAutomaton.topVal_le_of_forall_eval fun w ↦
      powerAutomaton.eval_le_of_forall_run fun ρ ↦ ?_
    have hbdd : SeqBounded ρ.weights powerAutomaton.minWeight 2 :=
      seqBounded_iff.mpr fun i ↦
        ⟨(seqBounded_iff.mp (powerAutomaton.run_seqBounded ρ) i).1,
         powerAutomaton_weight_le_two (ρ.step i)⟩
    have hle := (valLimInfAvg_bounds hbdd).2
    simpa using hle
  · rw [← powerAutomaton_eval_on_valLimInfAvg]
    exact powerAutomaton.eval_le_topVal valBounded_valLimInfAvg (ωSequence.const .on)

/-- Figure 1 claim (`main.tex:270`): `powerAutomaton` is non-empty w.r.t. threshold `v = 1` under
`LimInfAvg`. -/
theorem powerAutomaton_isNonEmpty_valLimInfAvg_one :
    powerAutomaton.IsNonEmpty valLimInfAvg 1 := by
  rw [powerAutomaton.isNonEmpty_valLimInfAvg_iff, powerAutomaton_topVal_valLimInfAvg]
  norm_num

private def powerRunErr : powerAutomaton.Run (ωSequence.const .err) where
  states n := if n = 0 then .p0 else .p3
  weights _ := 0
  start := rfl
  step i := by cases i <;> simp [powerAutomaton, powerNext]

/-- `err^ω` achieves `LimInfAvg`-value `0` in `powerAutomaton`. -/
theorem powerAutomaton_eval_err_valLimInfAvg :
    powerAutomaton.eval valLimInfAvg (ωSequence.const .err) = 0 := by
  rw [QuantAutomaton.eval_eq_of_isDeterministic powerAutomaton_isDeterministic valLimInfAvg
    powerRunErr]
  have hw : powerRunErr.weights = fun _ ↦ (0 : ℚ) := rfl
  rw [hw, valLimInfAvg_const]
  norm_num

/-- Non-constant witness for `LimitAverage.lean`: `powerAutomaton` is not constant under
`LimInfAvg`, and therefore its derived co-Büchi automaton `constCheckC` is not universal w.r.t.
`1`. -/
theorem powerAutomaton_not_isConstant_and_not_universal_constCheckC :
    ¬ powerAutomaton.IsConstant valLimInfAvg ∧
    ¬ (powerAutomaton.constCheckC).IsUniversal valLimInf 1 := by
  have hnc : ¬ powerAutomaton.IsConstant valLimInfAvg := by
    rw [QuantAutomaton.isConstant_iff]
    rintro ⟨c, hc⟩
    have h1 := hc offOnWord
    have h2 := hc (ωSequence.const .on)
    rw [powerAutomaton_eval_offOn_valLimInfAvg] at h1
    rw [powerAutomaton_eval_on_valLimInfAvg] at h2
    linarith
  exact ⟨hnc, mt powerAutomaton.isConstant_valLimInfAvg_iff_universal_constCheckC.mpr hnc⟩

/-! ### Formalization Note counterexamples for `main.tex:441` (`Inf` and `Sup`) -/

/-- Two-state deterministic automaton `q₀ —a:0→ q₁`, `q₁ —a:10→ q₁` over a 1-letter alphabet. -/
def infCounterexampleAuto : QuantAutomaton Unit Bool where
  init := false
  delta q _ := match q with
    | false => {(0, true)}
    | true => {(10, true)}
  total q _ := by cases q <;> exact Finset.singleton_nonempty _

/-- Two-state deterministic automaton `q₀ —a:10→ q₁`, `q₁ —a:0→ q₁` over a 1-letter alphabet. -/
def supCounterexampleAuto : QuantAutomaton Unit Bool where
  init := false
  delta q _ := match q with
    | false => {(10, true)}
    | true => {(0, true)}
  total q _ := by cases q <;> exact Finset.singleton_nonempty _

/-- Formalization Note (`main.tex:441`, `arXiv:2409.03569`): directly assigning each state's top
value to all its incoming transitions does not compute the safety closure of an `Inf` automaton
(which is already safe, so its safety closure is itself). -/
theorem counterexample_incomingTop_fails_valInf :
    let A := infCounterexampleAuto
    let topQ : Bool → ℚ := fun q ↦ if q then 10 else 0
    (∀ q : Bool, (topQ q : ℝ) = (A.fromState q).topVal valInf) ∧
    (A.incomingTopAuto topQ).eval valInf (ωSequence.const ()) ≠
      A.realSafetyClosure valInf (ωSequence.const ()) := by
  intro A topQ
  have hdetA : A.IsDeterministic := QuantAutomaton.isDeterministic_iff.mpr fun q _ ↦ by
    cases q <;> exact Finset.card_singleton _
  have hw_uniq : ∀ w : ωSequence Unit, w = ωSequence.const () := fun w ↦ by
    ext n
  have heval_false : A.eval valInf (ωSequence.const ()) = 0 := by
    let ρ : A.Run (ωSequence.const ()) := {
      states := fun n ↦ n ≠ 0
      weights := fun n ↦ if n = 0 then 0 else 10
      start := rfl
      step := fun i ↦ by cases i <;> simp [A, infCounterexampleAuto]
    }
    rw [QuantAutomaton.eval_eq_of_isDeterministic hdetA valInf ρ]
    apply le_antisymm
    · have h0 : valInf ρ.weights ≤ (ρ.weights 0 : ℝ) :=
        (le_valInf_iff_of_finite_range (A.run_weights_mem ρ) _).mp le_rfl 0
      simpa [ρ] using h0
    · rw [le_valInf_iff_of_finite_range (A.run_weights_mem ρ)]
      intro i; cases i <;> norm_num [ρ]
  have heval_true : (A.fromState true).eval valInf (ωSequence.const ()) = 10 := by
    let ρ : (A.fromState true).Run (ωSequence.const ()) := {
      states := fun _ ↦ true
      weights := fun _ ↦ 10
      start := by simp
      step := fun _ ↦ by simp [A, infCounterexampleAuto]
    }
    rw [QuantAutomaton.eval_eq_of_isDeterministic (QuantAutomaton.isDeterministic_fromState hdetA _)
      valInf ρ]
    have hw : ρ.weights = fun _ ↦ (10 : ℚ) := rfl
    rw [hw, valInf_const]
    norm_num
  have htop : ∀ q : Bool, (topQ q : ℝ) = (A.fromState q).topVal valInf := by
    intro q
    have hrange : ∀ (B : QuantAutomaton Unit Bool) (c : ℝ),
        B.eval valInf (ωSequence.const ()) = c → B.topVal valInf = c := fun B c hc ↦ by
      rw [QuantAutomaton.topVal_eq_sSup_range]
      have : Set.range (B.eval valInf) = {c} := by
        ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨w, hw⟩ ↦ by rw [hw_uniq w, hc] at hw; exact hw.symm,
          fun hr ↦ ⟨ωSequence.const (), hr ▸ hc⟩⟩
      rw [this, csSup_singleton]
    cases q
    · have hfrom : A.fromState false = A := A.fromState_init_self
      rw [hfrom, hrange A 0 heval_false]; simp [topQ]
    · rw [hrange (A.fromState true) 10 heval_true]; simp [topQ]
  refine ⟨htop, ?_⟩
  have hcl : A.realSafetyClosure valInf (ωSequence.const ()) = 0 := by
    have hsafe := (A.isSafe_toProp_iff valBounded_valInf).mp A.isSafe_valInf (ωSequence.const ())
    rw [← hsafe, heval_false]
  have hinc : (A.incomingTopAuto topQ).eval valInf (ωSequence.const ()) = 10 := by
    have hdet_inc : (A.incomingTopAuto topQ).IsDeterministic :=
      QuantAutomaton.isDeterministic_iff.mpr fun q _ ↦ by
        cases q
        · have : (A.incomingTopAuto topQ).delta false () = {(10, true)} := by
            ext ⟨y, r⟩
            rw [A.mem_incomingTopAuto_delta topQ]
            simp [A, infCounterexampleAuto, topQ]
            cases r <;> simp [eq_comm]
          rw [this, Finset.card_singleton]
        · have : (A.incomingTopAuto topQ).delta true () = {(10, true)} := by
            ext ⟨y, r⟩
            rw [A.mem_incomingTopAuto_delta topQ]
            simp [A, infCounterexampleAuto, topQ]
            cases r <;> simp [eq_comm]
          rw [this, Finset.card_singleton]
    let ρ : (A.incomingTopAuto topQ).Run (ωSequence.const ()) := {
      states := fun n ↦ n ≠ 0
      weights := fun _ ↦ 10
      start := by simp [A, infCounterexampleAuto]
      step := fun i ↦ by
        rw [A.mem_incomingTopAuto_delta topQ]
        cases i
        · exact ⟨0, by simp [A, infCounterexampleAuto], by simp [topQ]⟩
        · exact ⟨10, by simp [A, infCounterexampleAuto], by simp [topQ]⟩
    }
    rw [QuantAutomaton.eval_eq_of_isDeterministic hdet_inc valInf ρ]
    have hw : ρ.weights = fun _ ↦ (10 : ℚ) := rfl
    rw [hw, valInf_const]
    norm_num
  rw [hinc, hcl]
  norm_num

/-- Formalization Note (`main.tex:441`, `arXiv:2409.03569`): directly assigning each state's top
value to all its incoming transitions does not compute the safety closure of a `Sup` automaton
without tracking the running maximum weight (repaired by `supSafetyClosureAuto`). -/
theorem counterexample_incomingTop_fails_valSup :
    let A := supCounterexampleAuto
    let topQ : Bool → ℚ := fun q ↦ if q then 0 else 10
    (∀ q : Bool, (topQ q : ℝ) = (A.fromState q).topVal valSup) ∧
    (A.incomingTopAuto topQ).eval valInf (ωSequence.const ()) ≠
      A.realSafetyClosure valSup (ωSequence.const ()) := by
  intro A topQ
  have hdetA : A.IsDeterministic := QuantAutomaton.isDeterministic_iff.mpr fun q _ ↦ by
    cases q <;> exact Finset.card_singleton _
  have hw_uniq : ∀ w : ωSequence Unit, w = ωSequence.const () := fun w ↦ by
    ext n
  have heval_false : A.eval valSup (ωSequence.const ()) = 10 := by
    let ρ : A.Run (ωSequence.const ()) := {
      states := fun n ↦ n ≠ 0
      weights := fun n ↦ if n = 0 then 10 else 0
      start := rfl
      step := fun i ↦ by cases i <;> simp [A, supCounterexampleAuto]
    }
    rw [QuantAutomaton.eval_eq_of_isDeterministic hdetA valSup ρ]
    apply le_antisymm
    · obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range (A.run_weights_mem ρ)
      obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range (A.run_weights_mem ρ) (y : ℝ)).mp
        (by rw [hy])
      rw [hy]
      have hle : y ≤ 10 := by
        have hi' : y ≤ ρ.weights i := Rat.cast_le.mp hi
        cases i <;> simp [ρ] at hi' <;> linarith
      exact_mod_cast hle
    · rw [le_valSup_iff_of_finite_range (A.run_weights_mem ρ)]
      exact ⟨0, by simp [ρ]⟩
  have heval_true : (A.fromState true).eval valSup (ωSequence.const ()) = 0 := by
    let ρ : (A.fromState true).Run (ωSequence.const ()) := {
      states := fun _ ↦ true
      weights := fun _ ↦ 0
      start := by simp
      step := fun _ ↦ by simp [A, supCounterexampleAuto]
    }
    rw [QuantAutomaton.eval_eq_of_isDeterministic (QuantAutomaton.isDeterministic_fromState hdetA _)
      valSup ρ]
    have hw : ρ.weights = fun _ ↦ (0 : ℚ) := rfl
    rw [hw, valSup_const]
    norm_num
  have htop : ∀ q : Bool, (topQ q : ℝ) = (A.fromState q).topVal valSup := by
    intro q
    have hrange : ∀ (B : QuantAutomaton Unit Bool) (c : ℝ),
        B.eval valSup (ωSequence.const ()) = c → B.topVal valSup = c := fun B c hc ↦ by
      rw [QuantAutomaton.topVal_eq_sSup_range]
      have : Set.range (B.eval valSup) = {c} := by
        ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨w, hw⟩ ↦ by rw [hw_uniq w, hc] at hw; exact hw.symm,
          fun hr ↦ ⟨ωSequence.const (), hr ▸ hc⟩⟩
      rw [this, csSup_singleton]
    cases q
    · have hfrom : A.fromState false = A := A.fromState_init_self
      rw [hfrom, hrange A 10 heval_false]; simp [topQ]
    · rw [hrange (A.fromState true) 0 heval_true]; simp [topQ]
  refine ⟨htop, ?_⟩
  have hcl : A.realSafetyClosure valSup (ωSequence.const ()) = 10 := by
    rw [QuantAutomaton.realSafetyClosure_eq]
    have hconst : ∀ n : ℕ, (⨆ w' : ωSequence Unit,
        A.eval valSup ((ωSequence.const ()).take n ++ω w')) = 10 := fun n ↦ by
      have : (fun w' : ωSequence Unit ↦ A.eval valSup ((ωSequence.const ()).take n ++ω w')) =
          fun _ ↦ (10 : ℝ) := funext fun w' ↦ by
        rw [hw_uniq ((ωSequence.const ()).take n ++ω w'), heval_false]
      rw [this, ciSup_const]
    simp_rw [hconst, ciInf_const]
  have hinc : (A.incomingTopAuto topQ).eval valInf (ωSequence.const ()) = 0 := by
    have hdet_inc : (A.incomingTopAuto topQ).IsDeterministic :=
      QuantAutomaton.isDeterministic_iff.mpr fun q _ ↦ by
        cases q
        · have : (A.incomingTopAuto topQ).delta false () = {(0, true)} := by
            ext ⟨y, r⟩
            rw [A.mem_incomingTopAuto_delta topQ]
            simp [A, supCounterexampleAuto, topQ]
            cases r <;> simp [eq_comm]
          rw [this, Finset.card_singleton]
        · have : (A.incomingTopAuto topQ).delta true () = {(0, true)} := by
            ext ⟨y, r⟩
            rw [A.mem_incomingTopAuto_delta topQ]
            simp [A, supCounterexampleAuto, topQ]
            cases r <;> simp [eq_comm]
          rw [this, Finset.card_singleton]
    let ρ : (A.incomingTopAuto topQ).Run (ωSequence.const ()) := {
      states := fun n ↦ n ≠ 0
      weights := fun _ ↦ 0
      start := by simp [A, supCounterexampleAuto]
      step := fun i ↦ by
        rw [A.mem_incomingTopAuto_delta topQ]
        cases i
        · exact ⟨10, by simp [A, supCounterexampleAuto], by simp [topQ]⟩
        · exact ⟨0, by simp [A, supCounterexampleAuto], by simp [topQ]⟩
    }
    rw [QuantAutomaton.eval_eq_of_isDeterministic hdet_inc valInf ρ]
    have hw : ρ.weights = fun _ ↦ (0 : ℚ) := rfl
    rw [hw, valInf_const]
    norm_num
  rw [hinc, hcl]
  norm_num

/-! ### Non-degenerate joint-hypothesis witnesses across main theorems -/

/-- Two-state, two-letter alternating-weight automaton (`false —a/b:0→ true`, `true —a/b:2→ false`)
whose `LimInfAvg` and `LimSupAvg` values are identically `1` on every infinite word. -/
def alternatingConstAuto : QuantAutomaton Bool Bool where
  init := false
  delta q _ := match q with
    | false => {(0, true)}
    | true => {(2, false)}
  total q _ := by cases q <;> exact Finset.singleton_nonempty _

/-- Non-degenerate positive witness for `LimitAverage`: `alternatingConstAuto` (2 states, 2
letters, non-constant transition weights `0` and `2`) is constant with value `1` under both
`LimInfAvg` and `LimSupAvg`, and therefore its derived co-Büchi automaton `constCheckC` is
universal w.r.t. `1`. -/
theorem witness_limitAverage_constant_auto :
    alternatingConstAuto.IsConstant valLimInfAvg ∧
    alternatingConstAuto.IsConstant valLimSupAvg ∧
    (alternatingConstAuto.constCheckC).IsUniversal valLimInf 1 := by
  have hdet : alternatingConstAuto.IsDeterministic :=
    QuantAutomaton.isDeterministic_iff.mpr fun q _ ↦ by
      cases q <;> exact Finset.card_singleton _
  have heval_inf : ∀ w : ωSequence Bool, alternatingConstAuto.eval valLimInfAvg w = 1 := fun w ↦ by
    let ρ : alternatingConstAuto.Run w := {
      states := fun n ↦ n % 2 = 1
      weights := fun n ↦ if n % 2 = 0 then 0 else 2
      start := rfl
      step := fun i ↦ by
        simp only [alternatingConstAuto]
        rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (k + k) % 2 = 0 := by omega
          have h2 : (k + k + 1) % 2 = 1 := by omega
          simp [h1, h2]
        · have h1 : (2 * k + 1) % 2 = 1 := by omega
          have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
          simp [h1, h2]
    }
    have hper : ∀ k r : ℕ, r < 2 → ρ.weights (k * 2 + r) = ρ.weights r := fun k r hr ↦ by
      dsimp only [ρ]
      have : (k * 2 + r) % 2 = r % 2 := by omega
      rw [this]
    rw [QuantAutomaton.eval_eq_of_isDeterministic hdet valLimInfAvg ρ,
      valLimInfAvg_periodic (p := 2) (by norm_num) hper]
    simp [Finset.sum_range_succ, ρ]
  have hci : alternatingConstAuto.IsConstant valLimInfAvg :=
    QuantAutomaton.isConstant_iff.mpr ⟨1, heval_inf⟩
  have hcs : alternatingConstAuto.IsConstant valLimSupAvg :=
    alternatingConstAuto.isConstant_valLimInfAvg_iff_isConstant_valLimSupAvg.mp hci
  have huniv : (alternatingConstAuto.constCheckC).IsUniversal valLimInf 1 :=
    alternatingConstAuto.isConstant_valLimInfAvg_iff_universal_constCheckC.mp hci
  exact ⟨hci, hcs, huniv⟩

/-- Non-degenerate joint-hypothesis witness for `Forq` and `DecisionProblems`: on `powerAutomaton`
(4 states, 4 letters), the polynomial translations `supToLimSup`, `infToLimSup`, and
`limInfToLimSup` preserve evaluation on `(off · on)^ω`, the FORQ stem and SCC-period subsumption
relations are jointly inhabited, and `powerAutomaton` is included in itself under `LimSup` via the
FORQ cover theorem. -/
theorem witness_forq_and_translations :
    powerAutomaton.forqStemLE [.off] [.off] ∧
    powerAutomaton.forqPeriodLESCC [.off] ⟨[.on], by simp⟩ ⟨[.on], by simp⟩ ∧
    powerAutomaton.infToLimSup.eval valLimSup offOnWord = 0 ∧
    powerAutomaton.IsIncluded powerAutomaton valLimSup := by
  refine ⟨powerAutomaton.forqStemLE_refl [.off],
    powerAutomaton.forqPeriodLESCC_refl [.off] ⟨[.on], by simp⟩, ?_, ?_⟩
  · rw [powerAutomaton.eval_infToLimSup_eq offOnWord, powerAutomaton_eval_offOn_valInf]
  · exact (QuantAutomaton.isIncluded_valLimSup_iff_of_forq_cover powerAutomaton powerAutomaton
      Set.univ (fun u v hstab ↦ ⟨(u, v), Set.mem_univ _, le_rfl, hstab,
        powerAutomaton.forqStemLE_refl u, powerAutomaton.forqPeriodLESCC_refl u v⟩)).mpr
      fun _ _ ↦ le_rfl

/-- Non-degenerate joint-hypothesis witness for `SafetyLivenessConstructions` (`detSupLivenessAuto`
and `supSafetyClosureAuto` on `supCounterexampleAuto`) and runtime monitoring on `powerAutomaton`
(`main.tex:496, 531, 743-746`): reading `[.err]` from `p0` moves `powerAutomaton` to the sink `p3`,
where the monitor's upper bound drops from `2` to `0`. -/
theorem witness_safety_liveness_and_monitoring :
    let topQ : Bool → ℚ := fun q ↦ if q then 0 else 10
    (supCounterexampleAuto.supSafetyClosureAuto topQ).eval valInf (ωSequence.const ()) = 10 ∧
    (supCounterexampleAuto.detSupLivenessAuto topQ 10).eval valSup (ωSequence.const ()) = 10 ∧
    (⨆ w' : ωSequence PowerAction,
      powerAutomaton.eval valLimInfAvg ([PowerAction.err] ++ω w')) = 0 := by
  intro topQ
  have htop : ∀ q : Bool, (topQ q : ℝ) = (supCounterexampleAuto.fromState q).topVal valSup :=
    counterexample_incomingTop_fails_valSup.1
  have hdetS : supCounterexampleAuto.IsDeterministic :=
    QuantAutomaton.isDeterministic_iff.mpr fun q _ ↦ by
      cases q <;> exact Finset.card_singleton _
  have htopA : ((10 : ℚ) : ℝ) = supCounterexampleAuto.topVal valSup := by
    have h0 := htop false
    have hfrom : supCounterexampleAuto.fromState false = supCounterexampleAuto :=
      supCounterexampleAuto.fromState_init_self
    rw [hfrom] at h0
    simpa [topQ] using h0
  have hcl_val : supCounterexampleAuto.realSafetyClosure valSup (ωSequence.const ()) = 10 := by
    have hhw : ∀ w : ωSequence Unit, w = ωSequence.const () := fun w ↦ by ext n
    have hev : supCounterexampleAuto.eval valSup (ωSequence.const ()) = 10 := by
      let ρ : supCounterexampleAuto.Run (ωSequence.const ()) := {
        states := fun n ↦ n ≠ 0
        weights := fun n ↦ if n = 0 then 10 else 0
        start := rfl
        step := fun i ↦ by cases i <;> simp [supCounterexampleAuto]
      }
      rw [QuantAutomaton.eval_eq_of_isDeterministic hdetS valSup ρ]
      apply le_antisymm
      · obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range (supCounterexampleAuto.run_weights_mem ρ)
        obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range
          (supCounterexampleAuto.run_weights_mem ρ) (y : ℝ)).mp (by rw [hy])
        rw [hy]
        have hle : y ≤ 10 := by
          have hi' : y ≤ ρ.weights i := Rat.cast_le.mp hi
          cases i <;> simp [ρ] at hi' <;> linarith
        exact_mod_cast hle
      · rw [le_valSup_iff_of_finite_range (supCounterexampleAuto.run_weights_mem ρ)]
        exact ⟨0, by simp [ρ]⟩
    rw [QuantAutomaton.realSafetyClosure_eq]
    have hconst : ∀ n : ℕ, (⨆ w' : ωSequence Unit,
        supCounterexampleAuto.eval valSup ((ωSequence.const ()).take n ++ω w')) = 10 := fun n ↦ by
      have : (fun w' : ωSequence Unit ↦
          supCounterexampleAuto.eval valSup ((ωSequence.const ()).take n ++ω w')) =
          fun _ ↦ (10 : ℝ) := funext fun w' ↦ by
        rw [hhw ((ωSequence.const ()).take n ++ω w'), hev]
      rw [this, ciSup_const]
    simp_rw [hconst, ciInf_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [supCounterexampleAuto.eval_supSafetyClosureAuto_valInf_eq topQ htop, hcl_val]
  · rw [QuantAutomaton.eval_detSupLivenessAuto_valSup_eq hdetS topQ htop 10 htopA, ← htopA]
    split_ifs with h
    · norm_num
    · exfalso; apply h; rw [hcl_val]
      let ρ : supCounterexampleAuto.Run (ωSequence.const ()) := {
        states := fun n ↦ n ≠ 0
        weights := fun n ↦ if n = 0 then 10 else 0
        start := rfl
        step := fun i ↦ by cases i <;> simp [supCounterexampleAuto]
      }
      rw [QuantAutomaton.eval_eq_of_isDeterministic hdetS valSup ρ]
      apply le_antisymm
      · obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range (supCounterexampleAuto.run_weights_mem ρ)
        obtain ⟨i, hi⟩ := (le_valSup_iff_of_finite_range
          (supCounterexampleAuto.run_weights_mem ρ) (y : ℝ)).mp (by rw [hy])
        rw [hy]
        have hle : y ≤ 10 := by
          have hi' : y ≤ ρ.weights i := Rat.cast_le.mp hi
          cases i <;> simp [ρ] at hi' <;> linarith
        exact_mod_cast hle
      · rw [le_valSup_iff_of_finite_range (supCounterexampleAuto.run_weights_mem ρ)]
        exact ⟨0, by simp [ρ]⟩
  · rw [QuantAutomaton.monitor_sup_eq_topVal powerAutomaton_isDeterministic
      isPrefixIndep_valLimInfAvg [.err]]
    have hstate : QuantAutomaton.detRunState powerAutomaton powerAutomaton.init [.err] = .p3 :=
      (QuantAutomaton.detRunState_unique powerAutomaton_isDeterministic
        (QuantAutomaton.FinRun.cons 0 (by simp [powerAutomaton, powerNext]) (.nil .p3))).symm
    rw [hstate]
    apply le_antisymm
    · refine (powerAutomaton.fromState .p3).topVal_le_of_forall_eval fun w' ↦
        (powerAutomaton.fromState .p3).eval_le_of_forall_run fun ρ ↦ ?_
      have hst : ∀ n, ρ.states n = .p3 := fun n ↦ by
        induction n with
        | zero => simpa using ρ.start
        | succ k ih =>
          have h := ρ.step k
          rw [ih] at h
          simp only [QuantAutomaton.fromState_delta, powerAutomaton, powerNext,
            Finset.mem_singleton, Prod.mk.injEq] at h
          exact h.2
      have hwt : ρ.weights = fun _ ↦ (0 : ℚ) := funext fun i ↦ by
        have h := ρ.step i
        rw [hst i] at h
        simp only [QuantAutomaton.fromState_delta, powerAutomaton, powerNext,
          Finset.mem_singleton, Prod.mk.injEq] at h
        exact h.1
      rw [hwt, valLimInfAvg_const]
      norm_num
    · let ρ0 : (powerAutomaton.fromState .p3).Run (ωSequence.const .on) := {
        states := fun _ ↦ .p3
        weights := fun _ ↦ 0
        start := by simp
        step := fun _ ↦ by simp [powerAutomaton, powerNext]
      }
      have h0 : valLimInfAvg ρ0.weights = 0 := by
        have hw : ρ0.weights = fun _ ↦ (0 : ℚ) := rfl
        rw [hw, valLimInfAvg_const]; norm_num
      exact h0 ▸ ((powerAutomaton.fromState .p3).le_eval_of_run valBounded_valLimInfAvg ρ0).trans
        ((powerAutomaton.fromState .p3).eval_le_topVal valBounded_valLimInfAvg _)

end Papers.arxiv_2409_03569
