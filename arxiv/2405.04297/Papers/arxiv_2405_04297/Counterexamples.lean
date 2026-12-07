module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Froleyks, Emily Yu, Armin Biere, Keijo
   Heljanko, "Certifying Phase Abstraction", arXiv:2405.04297, https://arxiv.org/abs/2405.04297.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04297.FoldedWitness
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Counterexamples for Source Discrepancies

This module provides compiling counterexample theorems under standard Lean axioms for the
localized discrepancies identified in `main.tex`
(`arXiv:2405.04297`):

- `reducedCex_not_isWitness`, `reducedCex_inter_ne`: `thm:reduced` (`main.tex:726-731`,
  `1388-1389`) without latch freshness `Disjoint (C.latches \ C.reducedCircuit.latches) W.latches`;
- `periodicSignal_missing_delay_counterexample`,
  `periodicSignal_missing_delay_k0_pos_counterexample`: `def:ps` (`main.tex:361`) omitting `+ d`,
  breaking Lemma 6 (`main.tex:1431`) when `d > 0` both for `k^0 = 0` (`d = δ`) and `k^0 = 1 ∈ ℕ⁺`;
- `literalUnfolded_cubeLasso_and_loopInv_counterexample`,
  `literalUnfolded_nfolded_counterexample`, `deterministic_nInput_unfolding_entropy_obstruction`:
  literal `def:unfold` (`main.tex:420-435`) breaking Lemma 5, Lemma 6,
  `thm:nfolded`, and the input-history cardinality bound for `|I| ≥ 1, n ≥ 2`;
- `literalFoldedWitness_q3_counterexample`, `literalFoldedWitness_resetN_counterexample`,
  `literalFoldedWitness_inputDepQ_counterexample`, `literalFoldedWitness_inputDepQ_full_q0_q8`:
  literal `def:unfoldwit` (`main.tex:810-889`) reversed `q^3` indices (`L868-870`), premature
  `s_l = s'_l` auxiliary latch reset (`L837`), and unquantified `Q'(J^0, ...)` (`L879`);
- `lem_konly_f_common_input_counterexample`: literal `lem:konly_f` (`main.tex:1303-1304`)
  omitting common inputs `I ∩ I'`.
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic.PL

/-! ### 1. Counterexample for `thm:reduced` without freshness (`main.tex:726-731`, `1388-1389`) -/

section ReducedCounterexample

/-- Two-latch circuit whose second latch `1` lies outside the cone of influence of `prop = ¬l_0`. -/
def reducedCexCircuit : Circuit (Fin 1) (Fin 2) where
  inputs := {0}
  latches := {0, 1}
  reset _ := ⊥
  trans _ := ⊥
  prop := Proposition.neg (.atom (.inr 0))
  reset_vars _ _ _ hv := by simp at hv
  trans_vars _ _ _ hv := by simp at hv
  prop_vars v hv := by
    simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp

/-- Witness circuit of `reducedCexCircuit.reducedCircuit` that reuses the dropped latch `1` with a
conflicting reset function `r_1 = ⊤`. -/
def reducedCexWitness : Circuit (Fin 1) (Fin 2) where
  inputs := ∅
  latches := {0, 1}
  reset l := if l = 0 then ⊥ else ⊤
  trans l := if l = 0 then ⊥ else ⊤
  prop := Proposition.neg (.atom (.inr 0))
  reset_vars l _ v hv := by
    split_ifs at hv <;> simp at hv
  trans_vars l _ v hv := by
    split_ifs at hv <;> simp at hv
  prop_vars v hv := by
    simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp

/-- `reducedCexCircuit` is stratified. -/
theorem reducedCexCircuit_stratified : reducedCexCircuit.Stratified := by
  rw [Circuit.stratified_iff]
  refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
  simp [reducedCexCircuit] at hk

/-- Latch `1` is dropped by COI reduction of `reducedCexCircuit`. -/
theorem reducedCexCircuit_latch_one_not_mem_reduced :
    (1 : Fin 2) ∉ reducedCexCircuit.reducedCircuit.latches := by
  have hsub : reducedCexCircuit.coi ⊆ ({Sum.inr (0 : Fin 2)} : Finset (Fin 1 ⊕ Fin 2)) := by
    apply Circuit.coi_subset_of_closed
    · simp [reducedCexCircuit]
    · intro l _ hl
      simp only [Finset.mem_singleton, Sum.inr.injEq] at hl
      subst hl
      simp [reducedCexCircuit]
  intro hmem
  rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hmem
  have h1 := hsub hmem.2
  simp at h1

/-- `reducedCexWitness` is a valid witness circuit of `reducedCexCircuit.reducedCircuit`. -/
theorem reducedCexWitness_isWitness_reduced :
    IsWitnessCircuit reducedCexWitness reducedCexCircuit.reducedCircuit := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff]
    refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
    dsimp only [reducedCexWitness] at hk
    split_ifs at hk <;> simp at hk
  · refine ⟨?_, ?_, by rw [Circuit.reducedCircuit_prop]; exact (SemEquiv.refl _).toSemImp⟩
    · intro l hl
      have hlRed := (Finset.mem_inter.mp hl).1
      have hl0 : l = 0 := by
        have hmem : l = 0 ∨ l = 1 := by
          rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hlRed
          simpa [reducedCexCircuit] using hlRed.1
        rcases hmem with rfl | rfl
        · rfl
        · exact absurd hlRed reducedCexCircuit_latch_one_not_mem_reduced
      subst hl0
      rw [semEquiv_iff]
      intro σ
      simp [reducedCexCircuit, reducedCexWitness]
    · intro l hl
      have hlRed := (Finset.mem_inter.mp hl).1
      have hl0 : l = 0 := by
        have hmem : l = 0 ∨ l = 1 := by
          rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hlRed
          simpa [reducedCexCircuit] using hlRed.1
        rcases hmem with rfl | rfl
        · rfl
        · exact absurd hlRed reducedCexCircuit_latch_one_not_mem_reduced
      subst hl0
      rw [semEquiv_iff]
      intro σ
      simp [reducedCexCircuit, reducedCexWitness]
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hR
      have h0 := hR.apply (l := 0) (by simp [reducedCexWitness])
      simpa [reducedCexWitness] using h0
    · intro σ σ' _ hStep
      have h0 := hStep.apply (l := 0) (by simp [reducedCexWitness])
      simpa [reducedCexWitness] using h0

/-- Counterexample falsifying `L' ∩ M' = L ∩ M'` (`main.tex:1388-1389`) when freshness is omitted.
-/
theorem reducedCex_inter_ne :
    reducedCexCircuit.reducedCircuit.latches ∩ reducedCexWitness.latches ≠
      reducedCexCircuit.latches ∩ reducedCexWitness.latches := by
  intro heq
  have hmem : (1 : Fin 2) ∈ reducedCexCircuit.latches ∩ reducedCexWitness.latches := by
    simp [reducedCexCircuit, reducedCexWitness]
  rw [← heq] at hmem
  exact reducedCexCircuit_latch_one_not_mem_reduced (Finset.mem_inter.mp hmem).1

/-- Counterexample for `thm:reduced` (`main.tex:726-731`) without latch freshness:
`reducedCexWitness` is a witness of `reducedCexCircuit.reducedCircuit` yet fails to be a witness of
`reducedCexCircuit`. -/
theorem reducedCex_not_isWitness :
    ¬ IsWitnessCircuit reducedCexWitness reducedCexCircuit := by
  intro hW
  have h1 : (1 : Fin 2) ∈ reducedCexCircuit.latches ∩ reducedCexWitness.latches := by
    simp [reducedCexCircuit, reducedCexWitness]
  have heq := (hW.sim.reset_equiv 1 h1).eval_eq (fun _ => false)
  simp [reducedCexCircuit, reducedCexWitness] at heq

end ReducedCounterexample

/-! ### 2. Counterexample for `def:ps` omitting delay `+ d` (`main.tex:361`, `1431`) -/

section DelayOffsetCounterexample

/-- Single-latch circuit starting at `0` and transitioning immediately to constant `1`. -/
def delayCexCircuit : Circuit Empty (Fin 1) where
  inputs := ∅
  latches := {0}
  reset _ := ⊥
  trans _ := ⊤
  prop := ⊤
  reset_vars _ _ _ hv := by simp at hv
  trans_vars _ _ _ hv := by simp at hv
  prop_vars _ hv := by simp at hv

/-- Cube lasso of `delayCexCircuit` with stem `δ = 1` and loop `ω = 1`: `c_0 = {¬0}`, `c_1 = {0}`,
`c_2 = {0}`. -/
def delayCexLasso : CubeLasso delayCexCircuit 1 1 where
  cubes i :=
    if i.1 = 0 then
      ⟨{(0, false)}, by intro v; simp⟩
    else
      ⟨{(0, true)}, by intro v; simp⟩
  cubes_latches i lit hlit := by
    split_ifs at hlit
    · simp only [Finset.mem_singleton] at hlit
      subst hlit
      simp [delayCexCircuit]
    · simp only [Finset.mem_singleton] at hlit
      subst hlit
      simp [delayCexCircuit]
  init σ hR := by
    have h0 := hR.apply (l := 0) (by simp [delayCexCircuit])
    simp only [delayCexCircuit, eval_bot] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]
  step i σ σ' _ hStep := by
    have h0 := hStep.apply (l := 0) (by simp [delayCexCircuit])
    simp only [delayCexCircuit, eval_top] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    have hne : (i.succ : Fin 3).1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]
  loopBack σ σ' _ hStep := by
    have h0 := hStep.apply (l := 0) (by simp [delayCexCircuit])
    simp only [delayCexCircuit, eval_top] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    simp only [Nat.one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]

/-- Phase pattern `[false, true]` satisfying the literal `main.tex:361` condition (without `+ d`)
for `d = 1, n = 2, k^0 = 0, k^1 = 1`. -/
def delayCexLitPhases : Fin 2 → SignalTarget (Fin 1)
  | ⟨0, _⟩ => .inl false
  | ⟨1, _⟩ => .inl true

/-- Counterexample for `def:ps` (`main.tex:361`) and Lemma 6 (`main.tex:1431`): with
`d = 1, n = 2, δ = 1, ω = 1, k^0 = 0, k^1 = 1`, `delayCexLitPhases = [false, true]` satisfies
`c_{i + j*n} ⇒ (l ≃ v^i)` (literal `main.tex:361` without `+ d`), yet on a reset state of the
1-forwarded 2-unfolded circuit (which satisfies the unfolded loop invariant `φ`), `l^0 = true ≠
false = v^0`. -/
theorem periodicSignal_missing_delay_counterexample :
    (∀ (i : Fin 2) (j : Fin 1) (τ : Fin 1 → Bool),
      (delayCexLasso.cubes ⟨i.1 + j.1 * 2, by omega⟩).Satisfies τ →
      τ 0 = (delayCexLitPhases i).evalLatch τ) ∧
    ∃ σ : UnfoldIn (ForwardIn Empty 1) Empty 2 ⊕
        UnfoldLatch (ForwardIn Empty 1) (ForwardLatch (Fin 1) 1) Empty 2 → Bool,
      (unfoldedCircuit (α := Empty) (β := Empty) (forwardedCircuit delayCexCircuit 1) 2
        (by omega)).IsResetState σ ∧
      eval σ (unfoldedLoopInvariant (α := Empty) (β := Empty) (by omega : 0 < 2)
        (by omega : 1 ≤ 1) delayCexLasso (δ' := 0) (ω' := 0) (by omega) (by omega)) = true ∧
      σ (.inr (.phase ⟨0, by omega⟩ (.main 0))) ≠
        eval σ (liftSignalTarget (ι := Empty) (β := Empty) 1 2 ⟨0, by omega⟩
          (delayCexLitPhases ⟨0, by omega⟩)).toForm := by
  constructor
  · intro i j τ hsat
    rw [Cube.satisfies_iff] at hsat
    have hj : j.1 = 0 := by omega
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      have h0 := hsat (0, false) (by simp [delayCexLasso])
      simpa [delayCexLitPhases, Literal.eval] using h0
    | 1, _ =>
      have h1 := hsat (0, true) (by simp [delayCexLasso])
      simpa [delayCexLitPhases, Literal.eval] using h1
  · let σ : UnfoldIn (ForwardIn Empty 1) Empty 2 ⊕
        UnfoldLatch (ForwardIn Empty 1) (ForwardLatch (Fin 1) 1) Empty 2 → Bool := fun
      | .inl i => nomatch i
      | .inr (.phase _ (.main _)) => true
      | .inr (.phase _ (.hist _ _)) => false
      | .inr (.histIn _ x) => nomatch x
      | .inr (.extra e) => nomatch e
    have hReset : (unfoldedCircuit (α := Empty) (β := Empty) (forwardedCircuit delayCexCircuit 1) 2
        (by omega)).IsResetState σ := by
      rw [unfoldedCircuit_isResetState_iff]
      refine ⟨?_, ?_⟩
      · rw [Circuit.isResetState_iff]
        intro l _
        cases l with
        | main l =>
          rw [forwardedCircuit_reset_main_pos delayCexCircuit 1 (by omega)]
          simp [σ, delayCexCircuit]
        | hist t l =>
          have ht : t.1 = 0 := by omega
          rw [forwardedCircuit_reset_hist_zero delayCexCircuit 1 t ht]
          simp [σ, delayCexCircuit]
      · intro p
        rw [Circuit.isStep_iff]
        intro l _
        cases l with
        | main l =>
          rw [forwardedCircuit_trans_main]
          simp [σ, delayCexCircuit]
        | hist t l =>
          rw [forwardedCircuit_trans_hist]
          simp [σ]
    have hInv := (unfoldedLoopInvariant_inductive (α := Empty) (β := Empty)
      (by omega : 0 < 2) (by omega : 1 ≤ 1) delayCexLasso (δ' := 0) (ω' := 0)
      (by omega) (by omega) ∅ (fun _ h => absurd h (Finset.notMem_empty _))).1
    refine ⟨σ, hReset, hInv.init hReset, ?_⟩
    simp [σ, delayCexLitPhases]

/-- Single-latch toggling clock circuit (`r_0 = ⊥`, `f_0 = ¬l_0`) witnessing that `def:ps`
(`main.tex:361`) without `+ d` also fails when `k^0 ∈ ℕ⁺` (`k^0 = 1`). -/
def delayCexClockCircuit : Circuit Empty (Fin 1) where
  inputs := ∅
  latches := {0}
  reset _ := ⊥
  trans _ := Proposition.neg (.atom (.inr 0))
  prop := ⊤
  reset_vars _ _ _ hv := by simp at hv
  trans_vars _ _ v hv := by
    simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp
  prop_vars _ hv := by simp at hv

/-- Cube lasso of `delayCexClockCircuit` with stem `δ = 3` and loop `ω = 1`:
`c_0 = {¬0}, c_1 = {0}, c_2 = {¬0}, c_3 = {0}, c_4 = {¬0}`. -/
def delayCexClockLasso : CubeLasso delayCexClockCircuit 3 1 where
  cubes i := ⟨{(0, decide (i.1 % 2 = 1))}, by
    intro v; cases decide (i.1 % 2 = 1) <;> simp⟩
  cubes_latches i lit hlit := by
    simp only [Finset.mem_singleton] at hlit
    subst hlit
    simp [delayCexClockCircuit]
  init σ hR := by
    have h0 := hR.apply (l := 0) (by simp [delayCexClockCircuit])
    simp only [delayCexClockCircuit, eval_bot] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    simp only [Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]
  step i σ σ' hsat hStep := by
    rw [Cube.satisfies_iff] at hsat ⊢
    have hprev := hsat (0, decide (i.1 % 2 = 1)) (by simp)
    simp only [Literal.eval, Function.comp_apply] at hprev
    have hst := hStep.apply (l := 0) (by simp [delayCexClockCircuit])
    simp only [delayCexClockCircuit, eval_neg, eval_atom] at hst
    intro lit hlit
    simp only [Finset.mem_singleton] at hlit
    subst hlit
    have hval : σ (.inr 0) = decide (i.1 % 2 = 1) := by simpa using hprev
    have hmod : (!decide (i.1 % 2 = 1)) = decide ((i.1 + 1) % 2 = 1) := by
      rcases i with ⟨iv, hiv⟩
      match iv, hiv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
    simp [Literal.eval, hst, hval, hmod]
  loopBack σ σ' hsat hStep := by
    rw [Cube.satisfies_iff] at hsat ⊢
    have hprev := hsat (0, false) (by simp)
    simp only [Literal.eval, Function.comp_apply] at hprev
    have hst := hStep.apply (l := 0) (by simp [delayCexClockCircuit])
    simp only [delayCexClockCircuit, eval_neg, eval_atom] at hst
    intro lit hlit
    simp only [Finset.mem_singleton] at hlit
    subst hlit
    have hval : σ (.inr 0) = false := by simpa using hprev
    simp [Literal.eval, hst, hval]

/-- Phase pattern `[false, true]` satisfying literal `main.tex:361` (without `+ d`) for
`d = 1, n = 2, δ = 3, ω = 1, k^0 = 1 ∈ ℕ⁺, k^1 = 1 ∈ ℕ⁺`. -/
def delayCexClockLitPhases : Fin 2 → SignalTarget (Fin 1)
  | ⟨0, _⟩ => .inl false
  | ⟨1, _⟩ => .inl true

/-- Counterexample for `def:ps` (`main.tex:361`) and Lemma 6 (`main.tex:1431`) with strictly
positive `k^0 = 1 ∈ ℕ⁺` (`d = 1, n = 2, δ = 3, ω = 1, k^1 = 1`): `delayCexClockLitPhases`
satisfies `c_{i + j*n} ⇒ (l ≃ v^i)`, yet on a reset state of the 1-forwarded 2-unfolded circuit
satisfying `φ`, `l^0 = true ≠ false = v^0`. -/
theorem periodicSignal_missing_delay_k0_pos_counterexample :
    let d := 1
    let n := 2
    let δ := 3
    let ω := 1
    let k0 := 1
    let k1 := 1
    0 < n ∧ d ≤ δ ∧ 0 < k0 ∧ 0 < k1 ∧ k0 * n + d = δ ∧ k1 * n = ω + 1 ∧
    (∀ (i : Fin n) (j : Fin (k0 + k1)) (τ : Fin 1 → Bool),
      (delayCexClockLasso.cubes ⟨i.1 + j.1 * n, by omega⟩).Satisfies τ →
      τ 0 = (delayCexClockLitPhases i).evalLatch τ) ∧
    ∃ σ : UnfoldIn (ForwardIn Empty d) Empty n ⊕
        UnfoldLatch (ForwardIn Empty d) (ForwardLatch (Fin 1) d) Empty n → Bool,
      (unfoldedCircuit (α := Empty) (β := Empty) (forwardedCircuit delayCexClockCircuit d) n
        (by omega)).IsResetState σ ∧
      eval σ (unfoldedLoopInvariant (α := Empty) (β := Empty) (by omega : 0 < n)
        (by omega : d ≤ δ) delayCexClockLasso (δ' := 1) (ω' := 0) (by omega)
        (by omega)) = true ∧
      σ (.inr (.phase ⟨0, by omega⟩ (.main 0))) ≠
        eval σ (liftSignalTarget (ι := Empty) (β := Empty) d n ⟨0, by omega⟩
          (delayCexClockLitPhases ⟨0, by omega⟩)).toForm := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro i j τ hsat
    rw [Cube.satisfies_iff] at hsat
    have h := hsat (0, decide ((i.1 + j.1 * 2) % 2 = 1)) (by simp [delayCexClockLasso])
    simp only [Literal.eval] at h
    have hτ : τ 0 = decide ((i.1 + j.1 * 2) % 2 = 1) := by simpa using h
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => simpa [delayCexClockLitPhases] using hτ
    | 0, _, 1, _ => simpa [delayCexClockLitPhases] using hτ
    | 1, _, 0, _ => simpa [delayCexClockLitPhases] using hτ
    | 1, _, 1, _ => simpa [delayCexClockLitPhases] using hτ
  · let σ : UnfoldIn (ForwardIn Empty 1) Empty 2 ⊕
        UnfoldLatch (ForwardIn Empty 1) (ForwardLatch (Fin 1) 1) Empty 2 → Bool
      | .inl i => nomatch i
      | .inr (.histIn _ x) => nomatch x
      | .inr (.extra b) => nomatch b
      | .inr (.phase ⟨0, _⟩ (.hist _ _)) => false
      | .inr (.phase ⟨0, _⟩ (.main _)) => true
      | .inr (.phase ⟨1, _⟩ (.hist _ _)) => false
      | .inr (.phase ⟨1, _⟩ (.main _)) => false
    have hReset : (unfoldedCircuit (α := Empty) (β := Empty)
        (forwardedCircuit delayCexClockCircuit 1) 2 (by omega)).IsResetState σ := by
      rw [unfoldedCircuit_isResetState_iff]
      constructor
      · rw [Circuit.isResetState_iff]
        intro l hl
        simp only [forwardedCircuit_latches, Finset.mem_union, Finset.mem_image,
          Finset.mem_product, Finset.mem_univ, true_and] at hl
        rcases hl with ⟨l0, _, rfl⟩ | ⟨⟨t, l0⟩, _, rfl⟩
        · have hl0 : l0 = 0 := Subsingleton.elim l0 0
          subst hl0
          simp [forwardedCircuit_reset_main_pos, delayCexClockCircuit, eval_relabel, σ]
        · have ht : t = 0 := Subsingleton.elim t 0
          have hl0 : l0 = 0 := Subsingleton.elim l0 0
          subst ht hl0
          simp [forwardedCircuit_reset_hist_zero, delayCexClockCircuit, eval_relabel, σ]
      · intro p
        have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hp
        rw [Circuit.isStep_iff]
        intro l hl
        simp only [forwardedCircuit_latches, Finset.mem_union, Finset.mem_image,
          Finset.mem_product, Finset.mem_univ, true_and] at hl
        rcases hl with ⟨l0, _, rfl⟩ | ⟨⟨t, l0⟩, _, rfl⟩
        · have hl0 : l0 = 0 := Subsingleton.elim l0 0
          subst hl0
          simp [forwardedCircuit_trans_main, delayCexClockCircuit, eval_relabel, σ]
        · have ht : t = 0 := Subsingleton.elim t 0
          have hl0 : l0 = 0 := Subsingleton.elim l0 0
          subst ht hl0
          simp [forwardedCircuit_trans_hist, σ]
    have hInd := unfoldedLoopInvariant_inductive (α := Empty) (β := Empty) (by omega : 0 < 2)
      (by omega : 1 ≤ 3) delayCexClockLasso (δ' := 1) (ω' := 0) (by omega) (by omega)
      ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    refine ⟨σ, hReset, hInd.1.init hReset, ?_⟩
    simp [σ, delayCexClockLitPhases]

/-- Verification that the repaired `PeriodicSignal` (with `+ d`) succeeds on
`delayCexClockCircuit` / `delayCexClockLasso` with `k^0 = 1 ≥ 1`. -/
theorem delayCexClock_repaired_k0_pos_periodicSignal :
    let sig : ∀ l ∈ delayCexClockCircuit.latches, PeriodicSignal delayCexClockLasso l 1 2 :=
      fun l _ =>
        { hn := by omega
          hd := by omega
          phases := fun i => if i.1 = 0 then .inl true else .inl false
          phases_latches := fun _ _ _ h => by split_ifs at h
          k0 := 1
          k1 := 1
          hk1_pos := by omega
          hδ := by omega
          hω := by omega
          periodic := fun i j τ hsat => by
            rw [Cube.satisfies_iff] at hsat
            have h := hsat (0, decide ((1 + i.1 + j.1 * 2) % 2 = 1))
              (by simp [delayCexClockLasso])
            simp only [Literal.eval] at h
            have hτ : τ 0 = decide ((1 + i.1 + j.1 * 2) % 2 = 1) := by simpa using h
            have hl0 : l = 0 := Subsingleton.elim l 0
            subst hl0
            rcases i with ⟨iv, hiv⟩
            rcases j with ⟨jv, hjv⟩
            match iv, hiv, jv, hjv with
            | 0, _, 0, _ => simpa using hτ
            | 0, _, 1, _ => simpa using hτ
            | 1, _, 0, _ => simpa using hτ
            | 1, _, 1, _ => simpa using hτ }
    let C' := unfoldedCircuit (α := Empty) (β := Empty)
      (forwardedCircuit delayCexClockCircuit 1) 2 (by omega)
    let φ := unfoldedLoopInvariant (α := Empty) (β := Empty) (by omega : 0 < 2)
      (by omega : 1 ≤ 3) delayCexClockLasso (δ' := 1) (ω' := 0) (by omega) (by omega)
    C'.InductiveInvariant φ ∧
    ∀ σ, eval σ φ = true →
      ∀ l (hl : l ∈ delayCexClockCircuit.latches) (p : Fin 2),
        σ (.inr (.phase p (.main l))) =
          eval σ (liftSignalTarget (ι := Empty) (β := Empty) 1 2 p
            ((sig l hl).phases p)).toForm := by
  intro sig C' φ
  exact unfoldedLoopInvariant_inductive (α := Empty) (β := Empty) (by omega : 0 < 2)
    (by omega : 1 ≤ 3) delayCexClockLasso (δ' := 1) (ω' := 0) (by omega) (by omega)
    delayCexClockCircuit.latches sig

end DelayOffsetCounterexample

/-! ### 3. Counterexamples for literal `def:unfold` (`main.tex:420-435`) -/

section LiteralUnfoldCounterexamples

/-- Literal `n`-step unfolded circuit from Definition `def:unfold` (`main.tex:420-435`), where
`f'_{l^0} = f_l(I^{n-1}, L^{n-1})` and `f'_{l^i} = f_l(I^i, L^{i-1})` for `i > 0`. -/
def literalUnfoldedCircuit {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) : Circuit (Fin n × ι) (Fin n × κ) where
  inputs := Finset.univ ×ˢ C.inputs
  latches := Finset.univ ×ˢ C.latches
  reset pl :=
    if hp : pl.1.1 = 0 then
      relabel (Sum.map (fun i => (⟨0, hn⟩, i)) (fun k => (⟨0, hn⟩, k))) (C.reset pl.2)
    else
      let prev : Fin n := ⟨pl.1.1 - 1, by omega⟩
      relabel (Sum.map (fun i => (prev, i)) (fun k => (prev, k))) (C.trans pl.2)
  trans pl :=
    if hp : pl.1.1 = 0 then
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      relabel (Sum.map (fun i => (last, i)) (fun k => (last, k))) (C.trans pl.2)
    else
      let prev : Fin n := ⟨pl.1.1 - 1, by omega⟩
      relabel (Sum.map (fun i => (pl.1, i)) (fun k => (prev, k))) (C.trans pl.2)
  prop := listAnd ((List.finRange n).map fun p =>
    relabel (Sum.map (fun i => (p, i)) (fun k => (p, k))) C.prop)
  reset_vars pl hpl v hv := by
    rcases Finset.mem_product.mp hpl with ⟨_, hlC⟩
    dsimp only at hv
    split_ifs at hv with hp
    · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.reset_vars pl.2 hlC u hu
      cases u with
      | inl i => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
      | inr k => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
    · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.trans_vars pl.2 hlC u hu
      cases u with
      | inl i => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
      | inr k => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
  trans_vars pl hpl v hv := by
    rcases Finset.mem_product.mp hpl with ⟨_, hlC⟩
    dsimp only at hv
    split_ifs at hv with hp
    · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.trans_vars pl.2 hlC u hu
      cases u with
      | inl i => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
      | inr k => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
    · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.trans_vars pl.2 hlC u hu
      cases u with
      | inl i => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
      | inr k => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
  prop_vars v hv := by
    rcases mem_vars_listAnd.mp hv with ⟨φ, hφ, hvf⟩
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    rcases mem_vars_relabel.mp hvf with ⟨u, hu, rfl⟩
    have huC := C.prop_vars u hu
    cases u with
    | inl i => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩
    | inr k => exact Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩

/-- Input-free 2-bit mod-4 binary counter (`00 → 01 → 10 → 11 → 00 → …`): latch `0` is the LSB
(`l_0' = ¬l_0`) and latch `1` is the MSB (`l_1' = l_0 ⊕ l_1`). -/
def mod4Circuit : Circuit Empty (Fin 2) where
  inputs := ∅
  latches := {0, 1}
  reset _ := ⊥
  trans
    | ⟨0, _⟩ => Proposition.neg (.atom (.inr 0))
    | ⟨1, _⟩ => Proposition.neg (iffForm (.atom (.inr 0)) (.atom (.inr 1)))
  prop := ⊤
  reset_vars _ _ _ hv := by simp at hv
  trans_vars l _ v hv := by
    rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ =>
      simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
      subst hv
      simp
    | 1, _ =>
      simp only [vars_neg, vars_iffForm, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
  prop_vars _ hv := by simp at hv

/-- `mod4Circuit` is stratified. -/
theorem mod4Circuit_stratified : mod4Circuit.Stratified := by
  rw [Circuit.stratified_iff]
  refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
  simp [mod4Circuit] at hk

/-- Counterexample for literal `def:unfold` (`main.tex:420-435`) falsifying Lemma 5
(`main.tex:1405-1414`) and Lemma 6 (`main.tex:1429-1434`): on the 2-bit mod-4 counter
`mod4Circuit` (`I = ∅`, `n = 2`), literal unfolding starts at `(L^0, L^1) = (00, 01)` (`c'_0`),
steps in one transition to `(L^0, L^1) = (10, 01)` (where `L^1 = 01 ≠ 11 = c_3`), and therefore
leaves the unfolded loop invariant `c'_0 ∨ c'_1` (`(00, 01) ∨ (10, 11)`). -/
theorem literalUnfolded_cubeLasso_and_loopInv_counterexample :
    ∃ (σ₀ σ₁ : (Fin 2 × Empty) ⊕ (Fin 2 × Fin 2) → Bool),
      (literalUnfoldedCircuit mod4Circuit 2 (by omega)).IsResetState σ₀ ∧
      (literalUnfoldedCircuit mod4Circuit 2 (by omega)).IsStep σ₀ σ₁ ∧
      (σ₀ (.inr (0, 0)) = false ∧ σ₀ (.inr (0, 1)) = false ∧
       σ₀ (.inr (1, 0)) = true ∧ σ₀ (.inr (1, 1)) = false) ∧
      (σ₁ (.inr (0, 0)) = false ∧ σ₁ (.inr (0, 1)) = true ∧
       σ₁ (.inr (1, 0)) = true ∧ σ₁ (.inr (1, 1)) = false) ∧
      ¬ ((σ₁ (.inr (0, 1)) = false ∧ σ₁ (.inr (1, 1)) = false) ∨
         (σ₁ (.inr (0, 1)) = true ∧ σ₁ (.inr (1, 1)) = true)) := by
  let σ₀ : (Fin 2 × Empty) ⊕ (Fin 2 × Fin 2) → Bool := fun
    | .inl i => nomatch i.2
    | .inr (⟨0, _⟩, _) => false
    | .inr (⟨1, _⟩, ⟨0, _⟩) => true
    | .inr (⟨1, _⟩, ⟨1, _⟩) => false
  let σ₁ : (Fin 2 × Empty) ⊕ (Fin 2 × Fin 2) → Bool := fun
    | .inl i => nomatch i.2
    | .inr (⟨0, _⟩, ⟨0, _⟩) => false
    | .inr (⟨0, _⟩, ⟨1, _⟩) => true
    | .inr (⟨1, _⟩, ⟨0, _⟩) => true
    | .inr (⟨1, _⟩, ⟨1, _⟩) => false
  refine ⟨σ₀, σ₁, ?_, ?_, by simp [σ₀], by simp [σ₁], by simp [σ₁]⟩
  · rw [Circuit.isResetState_iff]
    rintro ⟨⟨p, hp⟩, ⟨l, hl⟩⟩ _
    match p, hp, l, hl with
    | 0, _, 0, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀]
    | 0, _, 1, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀]
    | 1, _, 0, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀]
    | 1, _, 1, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀]
  · rw [Circuit.isStep_iff]
    rintro ⟨⟨p, hp⟩, ⟨l, hl⟩⟩ _
    match p, hp, l, hl with
    | 0, _, 0, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀, σ₁]
    | 0, _, 1, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀, σ₁]
    | 1, _, 0, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀, σ₁]
    | 1, _, 1, _ => simp [literalUnfoldedCircuit, mod4Circuit, σ₀, σ₁]

/-- Auxiliary-latch witness circuit for `(literalUnfoldedCircuit mod4Circuit 2 _).map id some`,
adding one toggling latch `none` (`u' = ¬u`) with inductive invariant
`Q' = ¬l_0^0 ∧ l_0^1 ∧ (u ↔ (l_1^0 ≠ l_1^1))`. -/
def mod4LiteralWitness : Circuit (Fin 2 × Empty) (Option (Fin 2 × Fin 2)) where
  inputs := ∅
  latches := Finset.univ
  reset
    | none => ⊥
    | some pl =>
      relabel (Sum.map id some) ((literalUnfoldedCircuit mod4Circuit 2 (by omega)).reset pl)
  trans
    | none => Proposition.neg (.atom (.inr none))
    | some pl =>
      relabel (Sum.map id some) ((literalUnfoldedCircuit mod4Circuit 2 (by omega)).trans pl)
  prop :=
    .and (Proposition.neg (.atom (.inr (some (0, 0)))))
      (.and (.atom (.inr (some (1, 0))))
        (iffForm (.atom (.inr none))
          (Proposition.neg (iffForm (.atom (.inr (some (0, 1))))
            (.atom (.inr (some (1, 1))))))))
  reset_vars l _ v hv := by
    cases l with
    | none => simp at hv
    | some pl =>
      rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      cases u with
      | inl i => exact nomatch i.2
      | inr k => exact Finset.mem_univ _
  trans_vars l _ v hv := by
    cases l with
    | none =>
      simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
      subst hv
      exact Finset.mem_univ _
    | some pl =>
      rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      cases u with
      | inl i => exact nomatch i.2
      | inr k => exact Finset.mem_univ _
  prop_vars v hv := by
    simp only [vars_and, vars_neg, vars_iffForm, vars_atom, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_univ _

/-- `mod4LiteralWitness` is a genuine witness circuit of the literal 2-unfolded `mod4Circuit`. -/
theorem mod4LiteralWitness_isWitness :
    IsWitnessCircuit mod4LiteralWitness
      ((literalUnfoldedCircuit mod4Circuit 2 (by omega)).map id some) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff]
    refine ⟨fun
      | none => 0
      | some (p, _) => p.1, ?_⟩
    intro l _
    cases l with
    | none =>
      right
      intro k hk
      simp [mod4LiteralWitness] at hk
    | some pl =>
      rcases pl with ⟨⟨p, hp⟩, ⟨l, hl⟩⟩
      match p, hp, l, hl with
      | 0, _, 0, _ =>
        right
        intro k hk
        rcases mem_vars_relabel.mp hk with ⟨u, hu, _⟩
        rcases mem_vars_relabel.mp hu with ⟨w, hw, _⟩
        simp [mod4Circuit] at hw
      | 0, _, 1, _ =>
        right
        intro k hk
        rcases mem_vars_relabel.mp hk with ⟨u, hu, _⟩
        rcases mem_vars_relabel.mp hu with ⟨w, hw, _⟩
        simp [mod4Circuit] at hw
      | 1, _, 0, _ =>
        right
        intro k hk
        rcases mem_vars_relabel.mp hk with ⟨u, hu, heq1⟩
        cases u with
        | inl i => cases heq1
        | inr pl' =>
          simp only [Sum.map_inr, Sum.inr.injEq] at heq1
          subst heq1
          rcases mem_vars_relabel.mp hu with ⟨w, hw, heq2⟩
          cases w with
          | inl i => exact nomatch i
          | inr k' =>
            simp only [Sum.map_inr, Sum.inr.injEq] at heq2
            subst heq2
            dsimp only
            omega
      | 1, _, 1, _ =>
        right
        intro k hk
        rcases mem_vars_relabel.mp hk with ⟨u, hu, heq1⟩
        cases u with
        | inl i => cases heq1
        | inr pl' =>
          simp only [Sum.map_inr, Sum.inr.injEq] at heq1
          subst heq1
          rcases mem_vars_relabel.mp hu with ⟨w, hw, heq2⟩
          cases w with
          | inl i => exact nomatch i
          | inr k' =>
            simp only [Sum.map_inr, Sum.inr.injEq] at heq2
            subst heq2
            dsimp only
            omega
  · refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have hlM := (Finset.mem_inter.mp hl).1
      rw [Circuit.map_latches] at hlM
      rcases Finset.mem_image.mp hlM with ⟨pl, hpl, rfl⟩
      rw [Circuit.map_reset_eq (Option.some_injective _) hpl]
      exact SemEquiv.refl _
    · intro l hl
      have hlM := (Finset.mem_inter.mp hl).1
      rw [Circuit.map_latches] at hlM
      rcases Finset.mem_image.mp hlM with ⟨pl, hpl, rfl⟩
      rw [Circuit.map_trans_eq (Option.some_injective _) hpl]
      exact SemEquiv.refl _
    · rw [semImp_iff]
      intro σ _
      simp [Circuit.map_prop, literalUnfoldedCircuit, mod4Circuit, List.finRange]
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hR
      have hu := hR.apply (l := none) (by simp [mod4LiteralWitness])
      have h00 := hR.apply (l := some (0, 0)) (by simp [mod4LiteralWitness])
      have h01 := hR.apply (l := some (0, 1)) (by simp [mod4LiteralWitness])
      have h10 := hR.apply (l := some (1, 0)) (by simp [mod4LiteralWitness])
      have h11 := hR.apply (l := some (1, 1)) (by simp [mod4LiteralWitness])
      simp [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit] at hu h00 h01 h10 h11
      simp [mod4LiteralWitness, hu, h00, h01, h10, h11]
    · intro σ σ' hQ hStep
      simp only [mod4LiteralWitness, eval_and, eval_neg, eval_iffForm, eval_atom,
        Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hQ ⊢
      rcases hQ with ⟨h00, h10, hu⟩
      have hu' : σ' (.inr none) = !σ (.inr none) := by
        simpa [mod4LiteralWitness] using hStep.apply (l := none) (by simp [mod4LiteralWitness])
      have h00' : σ' (.inr (some (0, 0))) = !σ (.inr (some (1, 0))) := by
        simpa [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit] using
          hStep.apply (l := some (0, 0)) (by simp [mod4LiteralWitness])
      have h01' : σ' (.inr (some (0, 1))) =
          !(σ (.inr (some (1, 0))) == σ (.inr (some (1, 1)))) := by
        simpa [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit] using
          hStep.apply (l := some (0, 1)) (by simp [mod4LiteralWitness])
      have h10' : σ' (.inr (some (1, 0))) = !σ (.inr (some (0, 0))) := by
        simpa [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit] using
          hStep.apply (l := some (1, 0)) (by simp [mod4LiteralWitness])
      have h11' : σ' (.inr (some (1, 1))) =
          !(σ (.inr (some (0, 0))) == σ (.inr (some (0, 1)))) := by
        simpa [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit] using
          hStep.apply (l := some (1, 1)) (by simp [mod4LiteralWitness])
      rw [h10] at h00' h01'
      rw [h00] at h10' h11'
      rw [hu', h00', h01', h10', h11', hu]
      cases σ (.inr (some (0, 1))) <;> cases σ (.inr (some (1, 1))) <;> decide

/-- Counterexample showing literal `def:unfold` breaks `thm:nfolded` (`main.tex:900-908`):
`mod4LiteralWitness` is a genuine witness circuit of the literal 2-unfolded `mod4Circuit`, yet
folding along a true 2-step execution of `mod4Circuit` (`(00, 01) ↦ (10, 11)`) while advancing the
auxiliary latch `u = none` by `mod4LiteralWitness.trans none` (`0 ↦ 1`) exits
`mod4LiteralWitness.prop`. -/
theorem literalUnfolded_nfolded_counterexample :
    ∃ (σ₀ σ₁ : (Fin 2 × Empty) ⊕ Option (Fin 2 × Fin 2) → Bool),
      mod4LiteralWitness.IsResetState σ₀ ∧
      eval σ₀ mod4LiteralWitness.prop = true ∧
      (∀ l ∈ mod4Circuit.latches,
        σ₁ (.inr (some (0, l))) =
          eval (fun v => match v with | .inl i => nomatch i | .inr k => σ₀ (.inr (some (1, k))))
            (mod4Circuit.trans l)) ∧
      (∀ l ∈ mod4Circuit.latches,
        σ₁ (.inr (some (1, l))) =
          eval (fun v => match v with | .inl i => nomatch i | .inr k => σ₁ (.inr (some (0, k))))
            (mod4Circuit.trans l)) ∧
      σ₁ (.inr none) = eval σ₀ (mod4LiteralWitness.trans none) ∧
      eval σ₁ mod4LiteralWitness.prop = false := by
  let σ₀ : (Fin 2 × Empty) ⊕ Option (Fin 2 × Fin 2) → Bool := fun
    | .inl i => nomatch i.2
    | .inr none => false
    | .inr (some (⟨0, _⟩, _)) => false
    | .inr (some (⟨1, _⟩, ⟨0, _⟩)) => true
    | .inr (some (⟨1, _⟩, ⟨1, _⟩)) => false
  let σ₁ : (Fin 2 × Empty) ⊕ Option (Fin 2 × Fin 2) → Bool := fun
    | .inl i => nomatch i.2
    | .inr none => true
    | .inr (some (⟨0, _⟩, ⟨0, _⟩)) => false
    | .inr (some (⟨0, _⟩, ⟨1, _⟩)) => true
    | .inr (some (⟨1, _⟩, ⟨0, _⟩)) => true
    | .inr (some (⟨1, _⟩, ⟨1, _⟩)) => true
  have hR₀ : mod4LiteralWitness.IsResetState σ₀ := by
    rw [Circuit.isResetState_iff]
    intro l _
    cases l with
    | none => simp [mod4LiteralWitness, σ₀]
    | some pl =>
      rcases pl with ⟨⟨p, hp⟩, ⟨k, hk⟩⟩
      match p, hp, k, hk with
      | 0, _, 0, _ => simp [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit, σ₀]
      | 0, _, 1, _ => simp [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit, σ₀]
      | 1, _, 0, _ => simp [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit, σ₀]
      | 1, _, 1, _ => simp [mod4LiteralWitness, literalUnfoldedCircuit, mod4Circuit, σ₀]
  refine ⟨σ₀, σ₁, hR₀, mod4LiteralWitness_isWitness.inductiveInv.init hR₀, ?_, ?_, ?_, ?_⟩
  · intro l _
    rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ => simp [mod4Circuit, σ₀, σ₁]
    | 1, _ => simp [mod4Circuit, σ₀, σ₁]
  · intro l _
    rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ => simp [mod4Circuit, σ₁]
    | 1, _ => simp [mod4Circuit, σ₁]
  · simp [mod4LiteralWitness, σ₀, σ₁]
  · simp [mod4LiteralWitness, σ₁]

/-- Pigeonhole / input-entropy obstruction for `def:unfold` (`main.tex:420-435`): for any phase
number `n ≥ 2` and `k ≥ 1` primary inputs, `2^(n * k) < 2^((2n - 1) * k)`, so no deterministic map
from `n` input blocks `(I^0, …, I^{n-1})` can surject onto the `(2n - 1)` consecutive input blocks
needed to drive both reset phases `(L^0, …, L^{n-1})` and next-step phases `(L^n, …, L^{2n-1})`.
This explains why the repaired `unfoldedCircuit` latches `n - 1` intermediate input blocks. -/
theorem deterministic_nInput_unfolding_entropy_obstruction {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ ∃ f : (Fin n × Fin k → Bool) → (Fin (2 * n - 1) × Fin k → Bool),
      Function.Surjective f := by
  rintro ⟨f, hf⟩
  have hle := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
  have hlt : n * k < (2 * n - 1) * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
  have hpow : 2 ^ (n * k) < 2 ^ ((2 * n - 1) * k) := Nat.pow_lt_pow_right (by omega) hlt
  omega

end LiteralUnfoldCounterexamples

/-! ### 4. Counterexamples for literal `def:unfoldwit` (`main.tex:810-889`) -/

section LiteralFoldedWitnessCounterexamples

/-- Counterexample for the reversed shift-register indices in `q^3` (`main.tex:868-870`): on
`delayCexCircuit` (`r_0 = ⊥`, `f_0 = ⊤`, `n = 2`), stepping from reset `t = 0` (`L^0 = 0`) to
`t = 1` sets `L^0(1) = F(L^0(0)) = 1` and shifts `L^1(1) = L^0(0) = 0`, where the literal formula
`L^1 ≃ F(I^0, L^0)` evaluates to `0 == 1 = false` whereas the repaired formula `L^0 ≃ F(I^1, L^1)`
evaluates to `1 == 1 = true`. -/
theorem literalFoldedWitness_q3_counterexample :
    ∃ (σ₀ σ₁ : Empty ⊕ Fin 2 → Bool),
      σ₀ (.inr 0) = eval (fun | .inl i => nomatch i | .inr _ => σ₀ (.inr 0))
        (delayCexCircuit.reset 0) ∧
      σ₁ (.inr 0) = eval (fun | .inl i => nomatch i | .inr _ => σ₀ (.inr 0))
        (delayCexCircuit.trans 0) ∧
      σ₁ (.inr 1) = σ₀ (.inr 0) ∧
      (σ₁ (.inr 1) == eval (fun | .inl i => nomatch i | .inr _ => σ₁ (.inr 0))
        (delayCexCircuit.trans 0)) = false ∧
      (σ₁ (.inr 0) == eval (fun | .inl i => nomatch i | .inr _ => σ₁ (.inr 1))
        (delayCexCircuit.trans 0)) = true := by
  let σ₀ : Empty ⊕ Fin 2 → Bool := fun
    | .inl i => nomatch i
    | .inr _ => false
  let σ₁ : Empty ⊕ Fin 2 → Bool := fun
    | .inl i => nomatch i
    | .inr ⟨0, _⟩ => true
    | .inr ⟨1, _⟩ => false
  refine ⟨σ₀, σ₁, by simp [delayCexCircuit, σ₀], by simp [delayCexCircuit, σ₀, σ₁],
    by simp [σ₀, σ₁], by simp [delayCexCircuit, σ₁], by simp [delayCexCircuit, σ₁]⟩

/-- Witness circuit for `unfoldedCircuit delayCexCircuit 2` with one auxiliary latch `extra 0`
initialized to `L^1_0` (`s'_u = L^1_0`), preserved (`f'_u = u`), and property `Q' = u`. -/
def resetNCexWitness :
    Circuit (UnfoldIn Empty Empty 2) (UnfoldLatch Empty (Fin 1) (Fin 1) 2) where
  inputs := ∅
  latches :=
    (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).latches ∪ {.extra 0}
  reset
    | .extra _ => .atom (.inr (.phase 1 0))
    | l => (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).reset l
  trans
    | .extra _ => .atom (.inr (.extra 0))
    | l => (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).trans l
  prop := .atom (.inr (.extra 0))
  reset_vars l hl v hv := by
    cases l with
    | extra b =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv
      apply Finset.mem_union_left
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [delayCexCircuit]⟩, rfl⟩)
    | phase p k =>
      have hl' : UnfoldLatch.phase p k ∈
          (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact h
        · simp at h
      have hv' := (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2
        (by omega)).reset_vars _ hl' v hv
      cases v with
      | inl i => exact nomatch i
      | inr k' => exact Finset.mem_union_left _ hv'
    | histIn p x => exact nomatch x
  trans_vars l hl v hv := by
    cases l with
    | extra b =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    | phase p k =>
      have hl' : UnfoldLatch.phase p k ∈
          (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact h
        · simp at h
      have hv' := (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2
        (by omega)).trans_vars _ hl' v hv
      cases v with
      | inl i => exact nomatch i
      | inr k' => exact Finset.mem_union_left _ hv'
    | histIn p x => exact nomatch x
  prop_vars v hv := by
    simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- `resetNCexWitness` is a genuine witness circuit of `unfoldedCircuit delayCexCircuit 2`. -/
theorem resetNCexWitness_isWitness :
    IsWitnessCircuit resetNCexWitness
      (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff]
    refine ⟨fun
      | .phase p _ => p.1
      | .histIn _ _ => 0
      | .extra _ => 2, ?_⟩
    intro l _
    cases l with
    | extra _ =>
      right
      intro k hk
      simp only [resetNCexWitness, vars_atom, Finset.mem_singleton, Sum.inr.injEq] at hk
      subst hk
      dsimp only
      decide
    | histIn _ x => exact nomatch x
    | phase p k =>
      rcases p with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ =>
        right
        intro k' hk'
        change Sum.inr k' ∈ vars ((unfoldedCircuit (α := Empty) (β := Fin 1)
          delayCexCircuit 2 (by omega)).reset (.phase ⟨0, by omega⟩ k)) at hk'
        rw [unfoldedCircuit_reset_phase_zero] at hk'
        rcases mem_vars_subst.mp hk' with ⟨u, hu, _⟩
        simp [delayCexCircuit] at hu
      | 1, _ =>
        right
        intro k' hk'
        change Sum.inr k' ∈ vars ((unfoldedCircuit (α := Empty) (β := Fin 1)
          delayCexCircuit 2 (by omega)).reset (.phase ⟨1, by omega⟩ k)) at hk'
        rw [unfoldedCircuit_reset_phase_pos _ _ _ _ Nat.one_ne_zero] at hk'
        rcases mem_vars_subst.mp hk' with ⟨u, hu, _⟩
        simp [delayCexCircuit] at hu
  · refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have hlC' := (Finset.mem_inter.mp hl).1
      cases l with
      | phase p k => exact SemEquiv.refl _
      | histIn _ x => exact nomatch x
      | extra _ =>
        rw [unfoldedCircuit_latches] at hlC'
        simp only [Finset.mem_union, Finset.mem_image] at hlC'
        rcases hlC' with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    · intro l hl
      have hlC' := (Finset.mem_inter.mp hl).1
      cases l with
      | phase p k => exact SemEquiv.refl _
      | histIn _ x => exact nomatch x
      | extra _ =>
        rw [unfoldedCircuit_latches] at hlC'
        simp only [Finset.mem_union, Finset.mem_image] at hlC'
        rcases hlC' with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    · rw [semImp_iff]
      intro σ _
      rw [eval_unfoldedCircuit_prop_iff]
      intro _
      simp [delayCexCircuit]
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hR
      have hu := hR.apply (l := .extra 0) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have h1Mem : UnfoldLatch.phase (1 : Fin 2) (0 : Fin 1) ∈ resetNCexWitness.latches := by
        apply Finset.mem_union_left
        rw [unfoldedCircuit_latches]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [delayCexCircuit]⟩, rfl⟩)
      have h1 := hR.apply h1Mem
      simp only [resetNCexWitness, eval_atom] at hu ⊢
      rw [hu]
      change σ (.inr (.phase 1 0)) = eval σ ((unfoldedCircuit (α := Empty) (β := Fin 1)
        delayCexCircuit 2 (by omega)).reset (.phase 1 0)) at h1
      rw [unfoldedCircuit_reset_phase_pos _ _ _ _ (by decide), eval_subst] at h1
      simpa [delayCexCircuit] using h1
    · intro σ σ' hQ hStep
      have hu := hStep.apply (l := .extra 0)
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      simp only [resetNCexWitness, eval_atom] at hQ hu ⊢
      rw [hu, hQ]

/-- Counterexample for premature auxiliary-latch reset `s_l = s'_l` (`main.tex:837`):
`resetNCexWitness` is a genuine witness circuit of `unfoldedCircuit delayCexCircuit 2`, yet
evaluating `s_u = s'_u = L^1_0` at `t = 0` when `L^1_0` is uninitialized (`s_{L^1_0} = L^1_0`)
admits a reset state with `L^1_0 = false` and `u = false`, which propagates to `u = false` and
violates `Q' = u`. -/
theorem literalFoldedWitness_resetN_counterexample :
    IsWitnessCircuit resetNCexWitness
      (unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)) ∧
    ∃ σ₀ : UnfoldIn Empty Empty 2 ⊕ UnfoldLatch Empty (Fin 1) (Fin 1) 2 → Bool,
      σ₀ (.inr (.phase 0 0)) =
        eval σ₀ ((unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).reset
          (.phase 0 0)) ∧
      σ₀ (.inr (.extra 0)) = eval σ₀ (resetNCexWitness.reset (.extra 0)) ∧
      eval σ₀ (resetNCexWitness.trans (.extra 0)) = false ∧
      eval σ₀ resetNCexWitness.prop = false := by
  refine ⟨resetNCexWitness_isWitness, ?_⟩
  let σ₀ : UnfoldIn Empty Empty 2 ⊕ UnfoldLatch Empty (Fin 1) (Fin 1) 2 → Bool := fun
    | .inl i => nomatch i
    | .inr _ => false
  refine ⟨σ₀, ?_, ?_, ?_, ?_⟩
  · change σ₀ (.inr (.phase ⟨0, by omega⟩ 0)) =
      eval σ₀ ((unfoldedCircuit (α := Empty) (β := Fin 1) delayCexCircuit 2 (by omega)).reset
        (.phase ⟨0, by omega⟩ 0))
    rw [unfoldedCircuit_reset_phase_zero, eval_subst]
    simp [σ₀, delayCexCircuit]
  · simp [σ₀, resetNCexWitness]
  · simp [σ₀, resetNCexWitness]
  · simp [σ₀, resetNCexWitness]

/-- Zero-latch-reset single-latch circuit (`I = ∅`, `L = {0}`, `r_0 = ⊥`, `f_0 = ⊥`, `P = ¬l_0`). -/
def inputDepBaseCircuit : Circuit Empty (Fin 1) where
  inputs := ∅
  latches := {0}
  reset _ := ⊥
  trans _ := ⊥
  prop := Proposition.neg (.atom (.inr 0))
  reset_vars _ _ _ hv := by simp at hv
  trans_vars _ _ _ hv := by simp at hv
  prop_vars v hv := by
    simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp

/-- Witness circuit for `unfoldedCircuit inputDepBaseCircuit 2` with one witness-only input
`j = extra 0` and one auxiliary latch `u = extra 0` (`r_u = ⊥`, `f_u = u ∧ ¬j`), whose inductive
invariant `Q' = ¬l^0 ∧ ¬l^1 ∧ (¬u ∨ j)` genuinely depends on `j ∈ J'`. -/
def inputDepWitness :
    Circuit (UnfoldIn Empty (Fin 1) 2) (UnfoldLatch Empty (Fin 1) (Fin 1) 2) where
  inputs := {.extra 0}
  latches :=
    (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)).latches ∪
      {.extra 0}
  reset
    | .extra _ => ⊥
    | l => (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)).reset l
  trans
    | .extra _ => .and (.atom (.inr (.extra 0))) (Proposition.neg (.atom (.inl (.extra 0))))
    | l => (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)).trans l
  prop :=
    .and (Proposition.neg (.atom (.inr (.phase 0 0))))
      (.and (Proposition.neg (.atom (.inr (.phase 1 0))))
        (.or (Proposition.neg (.atom (.inr (.extra 0)))) (.atom (.inl (.extra 0)))))
  reset_vars l hl v hv := by
    cases l with
    | extra _ => simp at hv
    | histIn _ x => exact nomatch x
    | phase p k =>
      have hl' : UnfoldLatch.phase p k ∈
          (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)).latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact h
        · simp at h
      have hv' := (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2
        (by omega)).reset_vars _ hl' v hv
      cases v with
      | inl i =>
        rw [unfoldedCircuit_inputs] at hv'
        simp [inputDepBaseCircuit] at hv'
      | inr k' => exact Finset.mem_union_left _ hv'
  trans_vars l hl v hv := by
    cases l with
    | extra _ =>
      simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_singleton_self _
    | histIn _ x => exact nomatch x
    | phase p k =>
      have hl' : UnfoldLatch.phase p k ∈
          (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)).latches := by
        rcases Finset.mem_union.mp hl with h | h
        · exact h
        · simp at h
      have hv' := (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2
        (by omega)).trans_vars _ hl' v hv
      cases v with
      | inl i =>
        rw [unfoldedCircuit_inputs] at hv'
        simp [inputDepBaseCircuit] at hv'
      | inr k' => exact Finset.mem_union_left _ hv'
  prop_vars v hv := by
    simp only [vars_and, vars_or, vars_neg, vars_atom, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply Finset.mem_union_left
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [inputDepBaseCircuit]⟩, rfl⟩)
    · apply Finset.mem_union_left
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [inputDepBaseCircuit]⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_singleton_self _

/-- `inputDepWitness` is a genuine witness circuit of `unfoldedCircuit inputDepBaseCircuit 2`. -/
theorem inputDepWitness_isWitness :
    IsWitnessCircuit inputDepWitness
      (unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff]
    refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
    cases l with
    | extra _ => simp [inputDepWitness] at hk
    | histIn _ x => exact nomatch x
    | phase p k' =>
      rcases p with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ =>
        change Sum.inr k ∈ vars ((unfoldedCircuit (α := Fin 1) (β := Fin 1)
          inputDepBaseCircuit 2 (by omega)).reset (.phase ⟨0, by omega⟩ k')) at hk
        rw [unfoldedCircuit_reset_phase_zero] at hk
        rcases mem_vars_subst.mp hk with ⟨u, hu, _⟩
        simp [inputDepBaseCircuit] at hu
      | 1, _ =>
        change Sum.inr k ∈ vars ((unfoldedCircuit (α := Fin 1) (β := Fin 1)
          inputDepBaseCircuit 2 (by omega)).reset (.phase ⟨1, by omega⟩ k')) at hk
        rw [unfoldedCircuit_reset_phase_pos _ _ _ _ Nat.one_ne_zero] at hk
        rcases mem_vars_subst.mp hk with ⟨u, hu, _⟩
        simp [inputDepBaseCircuit] at hu
  · refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have hlC' := (Finset.mem_inter.mp hl).1
      cases l with
      | phase p k => exact SemEquiv.refl _
      | histIn _ x => exact nomatch x
      | extra _ =>
        rw [unfoldedCircuit_latches] at hlC'
        simp only [Finset.mem_union, Finset.mem_image] at hlC'
        rcases hlC' with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    · intro l hl
      have hlC' := (Finset.mem_inter.mp hl).1
      cases l with
      | phase p k => exact SemEquiv.refl _
      | histIn _ x => exact nomatch x
      | extra _ =>
        rw [unfoldedCircuit_latches] at hlC'
        simp only [Finset.mem_union, Finset.mem_image] at hlC'
        rcases hlC' with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    · rw [semImp_iff]
      intro σ hQ
      simp only [inputDepWitness, eval_and, eval_or, eval_neg, eval_atom,
        Bool.and_eq_true, Bool.not_eq_true'] at hQ
      rw [eval_unfoldedCircuit_prop_iff]
      rintro ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ =>
        simp only [inputDepBaseCircuit, eval_neg, eval_atom, unfoldPhaseState_inr,
          Bool.not_eq_true']
        exact hQ.1
      | 1, _ =>
        simp only [inputDepBaseCircuit, eval_neg, eval_atom, unfoldPhaseState_inr,
          Bool.not_eq_true']
        exact hQ.2.1
  · rw [Circuit.inductiveInvariant_iff]
    have h0Mem : UnfoldLatch.phase (0 : Fin 2) (0 : Fin 1) ∈ inputDepWitness.latches := by
      apply Finset.mem_union_left
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [inputDepBaseCircuit]⟩, rfl⟩)
    have h1Mem : UnfoldLatch.phase (1 : Fin 2) (0 : Fin 1) ∈ inputDepWitness.latches := by
      apply Finset.mem_union_left
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [inputDepBaseCircuit]⟩, rfl⟩)
    refine ⟨?_, ?_⟩
    · intro σ hR
      have h0 := hR.apply h0Mem
      have h1 := hR.apply h1Mem
      have hu := hR.apply (l := .extra 0) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      change σ (.inr (.phase 0 0)) = eval σ ((unfoldedCircuit (α := Fin 1) (β := Fin 1)
        inputDepBaseCircuit 2 (by omega)).reset (.phase ⟨0, by omega⟩ 0)) at h0
      change σ (.inr (.phase 1 0)) = eval σ ((unfoldedCircuit (α := Fin 1) (β := Fin 1)
        inputDepBaseCircuit 2 (by omega)).reset (.phase ⟨1, by omega⟩ 0)) at h1
      rw [unfoldedCircuit_reset_phase_zero] at h0
      rw [unfoldedCircuit_reset_phase_pos _ _ _ _ (by decide)] at h1
      simp only [inputDepWitness, inputDepBaseCircuit, eval_subst, eval_bot] at h0 h1 hu
      simp [inputDepWitness, h0, h1, hu]
    · intro σ σ' hQ hStep
      simp only [inputDepWitness, eval_and, eval_or, eval_neg, eval_atom,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hQ ⊢
      have h0 := hStep.apply h0Mem
      have h1 := hStep.apply h1Mem
      have hu := hStep.apply (l := .extra 0)
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      change σ' (.inr (.phase 0 0)) = eval σ ((unfoldedCircuit (α := Fin 1) (β := Fin 1)
        inputDepBaseCircuit 2 (by omega)).trans (.phase ⟨0, by omega⟩ 0)) at h0
      change σ' (.inr (.phase 1 0)) = eval σ ((unfoldedCircuit (α := Fin 1) (β := Fin 1)
        inputDepBaseCircuit 2 (by omega)).trans (.phase ⟨1, by omega⟩ 0)) at h1
      rw [unfoldedCircuit_trans_phase, unfoldStepForm_zero] at h0
      rw [unfoldedCircuit_trans_phase, unfoldStepForm_succ] at h1
      simp only [inputDepWitness, inputDepBaseCircuit, eval_subst, eval_bot, eval_and, eval_neg,
        eval_atom] at h0 h1 hu
      refine ⟨h0, h1, Or.inl ?_⟩
      rw [hu]
      rcases hQ.2.2 with huf | hjt
      · simp [huf]
      · simp [hjt]

/-- Counterexample for unquantified `Q'(J^0, ...)` in `q^5` (`main.tex:879`) verifying that all
remaining conjuncts (`q^0`–`q^4`, `q^6`–`q^8`) hold simultaneously at `σ` before literal `q^5`
fails after one step at `σ'`. -/
theorem literalFoldedWitness_inputDepQ_full_q0_q8 :
    let W := foldedWitnessCircuit inputDepBaseCircuit 2 (by omega) (by omega) inputDepWitness
      inputDepWitness_isWitness.stratified
    let C' := unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)
    let evalLitQ5 : (FoldIn Empty (Fin 1) 2 ⊕ FoldLatch Empty (Fin 1) (Fin 1) (Fin 1) 2 → Bool) →
        Fin 2 → Bool := fun τ i =>
      eval (Sum.elim (fun j => τ (.inl (.extra j)))
        (winMapVal C'.latches (i.1 + 1) (by omega) τ)) inputDepWitness.prop
    ∃ σ σ',
      W.IsStep σ σ' ∧
      eval (fStateAt 2 ⟨0, by omega⟩ σ) inputDepBaseCircuit.prop = true ∧
      σ (.inr (.initB ⟨0, by omega⟩)) = true ∧
      (∀ k : Fin 3, σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        σ (.inr (.initB ⟨k.1, by omega⟩)) = true) ∧
      (∀ k : Fin 3, σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        inputDepBaseCircuit.IsStep (fStateAt 2 ⟨k.1 + 1, by omega⟩ σ)
          (fStateAt 2 ⟨k.1, by omega⟩ σ)) ∧
      (∀ k : Fin 3, σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = false →
        σ (.inr (.initB ⟨k.1, by omega⟩)) = true →
          inputDepBaseCircuit.IsResetState (fStateAt 2 ⟨k.1, by omega⟩ σ)) ∧
      σ (.inr (.initB ⟨3, by omega⟩)) = true ∧
      σ (.inr (.phaseE ⟨0, by omega⟩)) = false ∧
      σ' (.inr (.phaseE ⟨0, by omega⟩)) = true ∧
      evalLitQ5 σ ⟨0, by omega⟩ = true ∧
      evalLitQ5 σ' ⟨1, by omega⟩ = false := by
  intro W C' evalLitQ5
  let σ : FoldIn Empty (Fin 1) 2 ⊕ FoldLatch Empty (Fin 1) (Fin 1) (Fin 1) 2 → Bool := fun
    | .inl (.orig x) => nomatch x
    | .inl (.extra _) => true
    | .inr (.origL _) => false
    | .inr (.shiftIn _ x) => nomatch x
    | .inr (.shiftL _ _) => false
    | .inr (.auxN _) => true
    | .inr (.holdJ _) => true
    | .inr (.initB _) => true
    | .inr (.phaseE _) => false
  let σ' : FoldIn Empty (Fin 1) 2 ⊕ FoldLatch Empty (Fin 1) (Fin 1) (Fin 1) 2 → Bool := fun
    | .inl (.orig x) => nomatch x
    | .inl (.extra _) => false
    | .inr (.origL _) => false
    | .inr (.shiftIn _ x) => nomatch x
    | .inr (.shiftL _ _) => false
    | .inr (.auxN _) => true
    | .inr (.holdJ _) => true
    | .inr (.initB _) => true
    | .inr (.phaseE _) => true
  have hL : ∀ (k : Fin 4) (l : Fin 1), eval σ (fLAt 2 k l) = false := by
    intro k l
    rcases k with ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ => simpa [σ] using eval_fLAt_zero (by omega) l σ
    | kv' + 1, hkv => simpa using eval_fLAt_succ ⟨kv', by omega⟩ hkv l σ
  have h0Mem : UnfoldLatch.phase (0 : Fin 2) (0 : Fin 1) ∈ C'.latches := by
    rw [unfoldedCircuit_latches]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [inputDepBaseCircuit]⟩, rfl⟩)
  have h1Mem : UnfoldLatch.phase (1 : Fin 2) (0 : Fin 1) ∈ C'.latches := by
    rw [unfoldedCircuit_latches]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(1, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [inputDepBaseCircuit]⟩, rfl⟩)
  have huNotMem : UnfoldLatch.extra (0 : Fin 1) ∉ C'.latches := by
    rw [unfoldedCircuit_latches]
    simp only [Finset.mem_union, Finset.mem_image, not_or]
    exact ⟨(by rintro ⟨_, _, hc⟩; cases hc), (by rintro ⟨_, _, hc⟩; cases hc)⟩
  refine ⟨σ, σ', ?_, ?_, rfl, fun _ _ => rfl, ?_, fun k h => by simp [σ] at h,
    rfl, rfl, rfl, ?_, ?_⟩
  · rw [Circuit.isStep_iff]
    intro l _
    cases l with
    | origL k =>
      rw [foldedWitnessCircuit_trans_origL]
      simp [σ, σ', inputDepBaseCircuit]
    | shiftIn _ x => exact nomatch x
    | shiftL k l' =>
      rw [foldedWitnessCircuit_trans_shiftL]
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero => rw [eval_fLAt_zero]
      | succ r => rw [eval_fLAt_succ ⟨r, by omega⟩]
    | initB k =>
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        rw [foldedWitnessCircuit_trans_initB_zero]
        simp [σ']
      | succ r =>
        rw [foldedWitnessCircuit_trans_initB_succ (k := ⟨r, by omega⟩)]
        simp [σ, σ']
    | phaseE p =>
      have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hp0
      rw [foldedWitnessCircuit_trans_phaseE_zero]
      simp [σ, σ']
    | holdJ j =>
      rw [foldedWitnessCircuit_trans_holdJ]
      cases j with
      | phase _ x => exact nomatch x
      | extra a =>
        have hnotC' : UnfoldIn.extra a ∉ C'.inputs := by
          rw [unfoldedCircuit_inputs]; simp [inputDepBaseCircuit]
        rw [loadInMapForm_of_notMem _ _ _ _ hnotC']
        simp [σ, σ']
    | auxN l' =>
      rw [foldedWitnessCircuit_trans_auxN]
      simp [σ, σ']
  · simp [inputDepBaseCircuit, hL 0 0]
  · intro k _
    rw [Circuit.isStep_iff]
    intro l _
    simp [inputDepBaseCircuit, hL ⟨k.1, by omega⟩ l]
  · simp only [evalLitQ5, inputDepWitness, eval_and, eval_or, eval_neg, eval_atom,
      Sum.elim_inl, Sum.elim_inr]
    rw [winMapVal_of_mem _ _ _ _ h0Mem, winMapVal_of_mem _ _ _ _ h1Mem,
      winMapVal_of_notMem _ _ _ _ huNotMem]
    simp only [eval_winLatchForm_phase]
    rw [show eval σ (fLAt 2 ⟨0 + 1 + (2 - 1 - (0 : Fin 2).1), by omega⟩ 0) =
        eval σ (fLAt 2 ⟨1 + 1, by omega⟩ 0) from rfl,
      show eval σ (fLAt 2 ⟨0 + 1 + (2 - 1 - (1 : Fin 2).1), by omega⟩ 0) =
        eval σ (fLAt 2 ⟨0 + 1, by omega⟩ 0) from rfl,
      eval_fLAt_succ ⟨1, by omega⟩, eval_fLAt_succ ⟨0, by omega⟩]
    rfl
  · simp only [evalLitQ5, inputDepWitness, eval_and, eval_or, eval_neg, eval_atom,
      Sum.elim_inl, Sum.elim_inr]
    rw [winMapVal_of_mem _ _ _ _ h0Mem, winMapVal_of_mem _ _ _ _ h1Mem,
      winMapVal_of_notMem _ _ _ _ huNotMem]
    simp only [eval_winLatchForm_phase]
    rw [show eval σ' (fLAt 2 ⟨1 + 1 + (2 - 1 - (0 : Fin 2).1), by omega⟩ 0) =
        eval σ' (fLAt 2 ⟨2 + 1, by omega⟩ 0) from rfl,
      show eval σ' (fLAt 2 ⟨1 + 1 + (2 - 1 - (1 : Fin 2).1), by omega⟩ 0) =
        eval σ' (fLAt 2 ⟨1 + 1, by omega⟩ 0) from rfl,
      eval_fLAt_succ ⟨2, by omega⟩, eval_fLAt_succ ⟨1, by omega⟩]
    rfl

/-- Counterexample for unquantified `Q'(J^0, ...)` in `q^5` (`main.tex:879`): `inputDepWitness` is
a valid witness circuit of `unfoldedCircuit inputDepBaseCircuit 2`, yet in `W` (when `b^3 = true`,
`e^0 = false` so `i = 0 < n - 1`, `u = true`, `j = true`, `L = 0`), the literal unquantified
`Q'(J^0, ...)` holds at `σ`, while after a single valid transition `σ → σ'` of `W` with
`j' = false`, `u` is held (`e^0 = false` so `u' = u = true`), `e^0' = true` (`i' = 1`), and
`Q'(J^0', ...)` fails at `σ'`. -/
theorem literalFoldedWitness_inputDepQ_counterexample :
    let W := foldedWitnessCircuit inputDepBaseCircuit 2 (by omega) (by omega) inputDepWitness
      inputDepWitness_isWitness.stratified
    let C' := unfoldedCircuit (α := Fin 1) (β := Fin 1) inputDepBaseCircuit 2 (by omega)
    let evalLitQ5 : (FoldIn Empty (Fin 1) 2 ⊕ FoldLatch Empty (Fin 1) (Fin 1) (Fin 1) 2 → Bool) →
        Fin 2 → Bool := fun τ i =>
      eval (Sum.elim (fun j => τ (.inl (.extra j)))
        (winMapVal C'.latches (i.1 + 1) (by omega) τ)) inputDepWitness.prop
    ∃ σ σ',
      W.IsStep σ σ' ∧
      σ (.inr (.initB ⟨3, by omega⟩)) = true ∧
      σ (.inr (.phaseE ⟨0, by omega⟩)) = false ∧
      σ' (.inr (.phaseE ⟨0, by omega⟩)) = true ∧
      evalLitQ5 σ ⟨0, by omega⟩ = true ∧
      evalLitQ5 σ' ⟨1, by omega⟩ = false := by
  rcases literalFoldedWitness_inputDepQ_full_q0_q8 with
    ⟨σ, σ', hStep, _, _, _, _, _, hb3, he0, he0', hq0, hq1⟩
  exact ⟨σ, σ', hStep, hb3, he0, he0', hq0, hq1⟩

end LiteralFoldedWitnessCounterexamples

/-! ### 5. Note on literal `lem:konly_f` wording (`main.tex:1303-1304`) -/

section LemKonlyFCounterexample

/-- Single-latch circuit whose transition `f_0 = x_0` depends on its primary input `x_0`. -/
def lemKonlyFCexCircuit : Circuit (Fin 1) (Fin 1) where
  inputs := {0}
  latches := {0}
  reset _ := ⊥
  trans _ := .atom (.inl 0)
  prop := ⊤
  reset_vars _ _ _ hv := by simp at hv
  trans_vars _ _ v hv := by
    simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv; simp
  prop_vars _ hv := by simp at hv

/-- Counterexample showing `lem:konly_f` (`main.tex:1303-1304`) cannot omit common inputs `I ∩ I'`:
`lemKonlyFCexCircuit` simulates itself under `RestrictedSim`, yet `f_0` depends on the common
input `0 ∈ I ∩ I'`. -/
theorem lem_konly_f_common_input_counterexample :
    RestrictedSim lemKonlyFCexCircuit lemKonlyFCexCircuit ∧
    ¬ SemIndep (lemKonlyFCexCircuit.trans 0) (.inl 0) := by
  refine ⟨⟨fun _ _ => SemEquiv.refl _, fun _ _ => SemEquiv.refl _, ?_⟩, ?_⟩
  · rw [semImp_iff]; intro _ h; exact h
  · intro hind
    have h := (semIndep_iff.mp hind) (fun _ => false)
    simp [lemKonlyFCexCircuit] at h

end LemKonlyFCounterexample

end Papers.arxiv_2405_04297
