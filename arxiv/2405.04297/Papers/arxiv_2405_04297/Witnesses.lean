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

/-!
# Concrete Non-Vacuity Witnesses for Phase Abstraction Certification

This module provides two non-degenerate intended-domain joint non-vacuity witnesses exercising
the full phase abstraction certification pipeline (`phaseAbstraction_certification_sound`,
`foldedWitnessCircuit_isWitness`, `foldedWitnessOne_isWitness`,
`compositeWitnessCircuit_unfolded_isWitness`, `isWitnessCircuit_of_reduced`,
`isWitnessCircuit_of_rewrite`, and `safe_of_restrictedSim`):

- `fig6Circuit_isSafe`: the 2-latch clock-copy circuit from Figure 6 (`main.tex:916-925`,
  `d = 0`, `n = 2`);
- `delayedInput_strict_coi_reduction`, `delayedInputCircuit_isSafe`,
  `delayedInputCircuit_isSafe_n1`: an input-bearing 3-latch circuit (`ι = Fin 1`, `κ = Fin 3`,
  `d = 1`, both `n = 2` and `n = 1`) with strict COI reduction, non-trivial De Morgan rewriting,
  and non-empty witness-only inputs `J'` and auxiliary latches `N`.
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic.PL

/-! ### 1. Non-Vacuity Witness A: Figure 6 Clock-Copy Circuit (`main.tex:916-925`) -/

section Fig6Witness

/-- The Figure 6 circuit (`main.tex:916-925`): latch `0` alternates (`l_0' = ¬l_0`), latch `1`
copies the previous clock value (`l_1' = l_0`), and the safety property asserts that at least one
latch is unset (`¬(l_0 ∧ l_1)`). -/
def fig6Circuit : Circuit Empty (Fin 2) where
  inputs := ∅
  latches := {0, 1}
  reset _ := ⊥
  trans
    | ⟨0, _⟩ => Proposition.neg (.atom (.inr 0))
    | ⟨1, _⟩ => .atom (.inr 0)
  prop := Proposition.neg (.and (.atom (.inr 0)) (.atom (.inr 1)))
  reset_vars _ _ _ hv := by simp at hv
  trans_vars l _ v hv := by
    rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ =>
      simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
      subst hv; simp
    | 1, _ =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; simp
  prop_vars v hv := by
    simp only [vars_neg, vars_and, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp

/-- `fig6Circuit` is stratified. -/
theorem fig6Circuit_stratified : fig6Circuit.Stratified := by
  rw [Circuit.stratified_iff]
  refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
  simp [fig6Circuit] at hk

/-- Cube lasso of `fig6Circuit` with `δ = 0, ω = 1`: `c_0 = {¬l_0}`, `c_1 = {l_0}`. -/
def fig6Lasso : CubeLasso fig6Circuit 0 1 where
  cubes i :=
    if i.1 = 0 then
      ⟨{(0, false)}, by intro v; simp⟩
    else
      ⟨{(0, true)}, by intro v; simp⟩
  cubes_latches i lit hlit := by
    split_ifs at hlit <;>
    · simp only [Finset.mem_singleton] at hlit
      subst hlit
      simp [fig6Circuit]
  init σ hR := by
    have h0 := hR.apply (l := 0) (by simp [fig6Circuit])
    simp only [fig6Circuit, eval_bot] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]
  step i σ σ' hsat hStep := by
    rw [Cube.satisfies_iff] at hsat ⊢
    have h0 := hsat (0, false) (by simp)
    simp only [Literal.eval, Function.comp_apply, beq_false, Bool.not_eq_true'] at h0
    have hst := hStep.apply (l := 0) (by simp [fig6Circuit])
    simp only [fig6Circuit, eval_neg, eval_atom, h0, Bool.not_false] at hst
    intro lit hlit
    have hne : (i.succ : Fin 2).1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, hst]
  loopBack σ σ' hsat hStep := by
    rw [Cube.satisfies_iff] at hsat ⊢
    have h1 := hsat (0, true) (by simp)
    simp only [Literal.eval, Function.comp_apply, beq_true] at h1
    have hst := hStep.apply (l := 0) (by simp [fig6Circuit])
    simp only [fig6Circuit, eval_neg, eval_atom, h1, Bool.not_true] at hst
    intro lit hlit
    simp only [↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, hst]

/-- Periodic signals for `fig6Circuit` (`d = 0, n = 2`): latch `0` has constant periodic pattern
`[false, true]`; latch `1` maps identically to `[l_1, l_1]`. -/
def fig6Sig : ∀ l ∈ fig6Circuit.latches, PeriodicSignal fig6Lasso l 0 2 := fun l _ =>
  if hl0 : l = 0 then
    { hn := by omega
      hd := by omega
      phases := fun i => if i.1 = 0 then .inl false else .inl true
      phases_latches := fun i k b h => by split_ifs at h
      k0 := 0
      k1 := 1
      hk1_pos := by omega
      hδ := by omega
      hω := by omega
      periodic := fun i j τ hsat => by
        subst hl0
        rw [Cube.satisfies_iff] at hsat
        have hj : j.1 = 0 := by omega
        rcases i with ⟨iv, hiv⟩
        match iv, hiv with
        | 0, _ =>
          have h := hsat (0, false) (by simp [fig6Lasso])
          simpa [Literal.eval] using h
        | 1, _ =>
          have h := hsat (0, true) (by simp [fig6Lasso])
          simpa [Literal.eval] using h }
  else
    { hn := by omega
      hd := by omega
      phases := fun _ => .inr (1, true)
      phases_latches := fun _ k b h => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [fig6Circuit]
      k0 := 0
      k1 := 1
      hk1_pos := by omega
      hδ := by omega
      hω := by omega
      periodic := fun _ _ τ _ => by
        have hl1 : l = 1 := by omega
        subst hl1
        simp [Literal.eval] }

/-- Factored 2-unfolded Figure 6 circuit. -/
abbrev fig6Factored :
    Circuit (UnfoldIn (ForwardIn Empty 0) Empty 2)
      (UnfoldLatch (ForwardIn Empty 0) (ForwardLatch (Fin 2) 0) Empty 2) :=
  (unfoldedCircuit (α := Empty) (β := Empty) (forwardedCircuit fig6Circuit 0) 2
    (by omega)).factorCircuit (unfoldedSignalMap (β := Empty) fig6Sig)
    (unfoldedSignalMap_mem_latches (α := Empty) (β := Empty) (by omega) fig6Sig)

/-- Backend inductive witness circuit for `fig6Factored.reducedCircuit`, retaining the three
latches `{l_0^0, l_0^1, l_1^1}` with inductive invariant `¬l_0^0 ∧ l_0^1 ∧ ¬l_1^1`. -/
def fig6BackendWitness :
    Circuit (UnfoldIn (ForwardIn Empty 0) Empty 2)
      (UnfoldLatch (ForwardIn Empty 0) (ForwardLatch (Fin 2) 0) Empty 2) where
  inputs := ∅
  latches := {.phase 0 (.main 0), .phase 1 (.main 0), .phase 1 (.main 1)}
  reset l :=
    if l = .phase 0 (.main 0) then ⊥
    else if l = .phase 1 (.main 0) then ⊤
    else if l = .phase 1 (.main 1) then .atom (.inr (.phase 0 (.main 0)))
    else ⊥
  trans l :=
    if l = .phase 0 (.main 0) then ⊥
    else if l = .phase 1 (.main 0) then ⊤
    else if l = .phase 1 (.main 1) then
      Proposition.neg (.atom (.inr (.phase 1 (.main 0))))
    else ⊥
  prop :=
    .and (Proposition.neg (.atom (.inr (.phase 0 (.main 0)))))
      (.and (.atom (.inr (.phase 1 (.main 0))))
        (Proposition.neg (.atom (.inr (.phase 1 (.main 1))))))
  reset_vars l _ v hv := by
    split_ifs at hv
    · simp at hv
    · simp at hv
    · simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; simp
    · simp at hv
  trans_vars l _ v hv := by
    split_ifs at hv
    · simp at hv
    · simp at hv
    · simp only [vars_neg, vars_atom, Finset.mem_singleton] at hv
      subst hv; simp
    · simp at hv
  prop_vars v hv := by
    simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp

/-- All three latches of `fig6BackendWitness` lie in `fig6Factored.coi`. -/
private theorem fig6BackendWitness_latches_mem_coi :
    ∀ l ∈ fig6BackendWitness.latches, Sum.inr l ∈ fig6Factored.coi := by
  intro l hl
  apply Circuit.vars_prop_subset_coi
  rw [Circuit.factorCircuit_prop, unfoldedCircuit_prop, mem_vars_listAnd]
  simp only [fig6BackendWitness, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · refine ⟨_, List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩, ?_⟩
    rw [mem_vars_subst]
    refine ⟨.inr (.main 0), ?_, by simp [uLatch_eq_atom]⟩
    rw [forwardedCircuit_prop, mem_vars_relabel]
    exact ⟨.inr 0, by simp [fig6Circuit], rfl⟩
  · refine ⟨_, List.mem_map.mpr ⟨1, List.mem_finRange _, rfl⟩, ?_⟩
    rw [mem_vars_subst]
    refine ⟨.inr (.main 0), ?_, by simp [uLatch_eq_atom]⟩
    rw [forwardedCircuit_prop, mem_vars_relabel]
    exact ⟨.inr 0, by simp [fig6Circuit], rfl⟩
  · refine ⟨_, List.mem_map.mpr ⟨1, List.mem_finRange _, rfl⟩, ?_⟩
    rw [mem_vars_subst]
    refine ⟨.inr (.main 1), ?_, by simp [uLatch_eq_atom]⟩
    rw [forwardedCircuit_prop, mem_vars_relabel]
    exact ⟨.inr 1, by simp [fig6Circuit], rfl⟩

/-- `fig6BackendWitness` is a witness circuit of `fig6Factored.reducedCircuit`. -/
theorem fig6BackendWitness_isWitness :
    IsWitnessCircuit fig6BackendWitness fig6Factored.reducedCircuit := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff]
    refine ⟨fun
      | .phase ⟨0, _⟩ _ => 0
      | .phase ⟨1, _⟩ (.main ⟨0, _⟩) => 0
      | _ => 1, ?_⟩
    intro l hl
    simp only [fig6BackendWitness, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · right; intro k hk
      simp [fig6BackendWitness] at hk
    · right; intro k hk
      simp [fig6BackendWitness] at hk
    · right; intro k hk
      have hk' : k = .phase 0 (.main 0) := by simpa [fig6BackendWitness] using hk
      subst hk'; dsimp only; decide
  · refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have hlW := (Finset.mem_inter.mp hl).2
      simp only [fig6BackendWitness, Finset.mem_insert, Finset.mem_singleton] at hlW
      rcases hlW with rfl | rfl | rfl
      · rw [Circuit.reducedCircuit_reset]
        have hsig : unfoldedSignalMap (β := Empty) fig6Sig (.phase 0 (.main 0)) = .inl false := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [fig6Circuit])]
          simp [fig6Sig]
        rw [Circuit.factorCircuit_reset_const _ _ _ hsig, semEquiv_iff]
        intro σ; simp [fig6BackendWitness]
      · rw [Circuit.reducedCircuit_reset]
        have hsig : unfoldedSignalMap (β := Empty) fig6Sig (.phase 1 (.main 0)) = .inl true := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [fig6Circuit])]
          simp [fig6Sig]
        rw [Circuit.factorCircuit_reset_const _ _ _ hsig, semEquiv_iff]
        intro σ; simp [fig6BackendWitness]
      · rw [Circuit.reducedCircuit_reset]
        have hsig : unfoldedSignalMap (β := Empty) fig6Sig (.phase 1 (.main 1)) =
            .inr (.phase 1 (.main 1), true) := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [fig6Circuit])]
          simp [fig6Sig]
        rw [Circuit.factorCircuit_reset_pos _ _ _ hsig,
          unfoldedCircuit_reset_phase_pos _ _ _ _ (by decide), semEquiv_iff]
        intro σ
        rw [forwardedCircuit_trans_main, eval_subst, eval_relabel]
        simp [fig6Circuit, fig6BackendWitness, uLatch_eq_atom]
    · intro l hl
      have hlW := (Finset.mem_inter.mp hl).2
      simp only [fig6BackendWitness, Finset.mem_insert, Finset.mem_singleton] at hlW
      rcases hlW with rfl | rfl | rfl
      · rw [Circuit.reducedCircuit_trans]
        have hsig : unfoldedSignalMap (β := Empty) fig6Sig (.phase 0 (.main 0)) = .inl false := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [fig6Circuit])]
          simp [fig6Sig]
        rw [Circuit.factorCircuit_trans_const _ _ _ hsig, semEquiv_iff]
        intro σ; simp [fig6BackendWitness]
      · rw [Circuit.reducedCircuit_trans]
        have hsig : unfoldedSignalMap (β := Empty) fig6Sig (.phase 1 (.main 0)) = .inl true := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [fig6Circuit])]
          simp [fig6Sig]
        rw [Circuit.factorCircuit_trans_const _ _ _ hsig, semEquiv_iff]
        intro σ; simp [fig6BackendWitness]
      · rw [Circuit.reducedCircuit_trans]
        have hsig : unfoldedSignalMap (β := Empty) fig6Sig (.phase 1 (.main 1)) =
            .inr (.phase 1 (.main 1), true) := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [fig6Circuit])]
          simp [fig6Sig]
        rw [Circuit.factorCircuit_trans_pos _ _ _ hsig, unfoldedCircuit_trans_phase, semEquiv_iff]
        intro σ
        have h1 : eval σ (unfoldStepForm (α := Empty) (β := Empty) (forwardedCircuit fig6Circuit 0)
            2 (by omega) (0 + 1) (by omega) (.main 1)) =
            !σ (.inr (.phase 1 (.main 0))) := by
          rw [unfoldStepForm_succ, forwardedCircuit_trans_main, eval_subst, eval_relabel]
          simp only [fig6Circuit, eval_atom, Function.comp_apply, Sum.map_inr, Sum.elim_inr]
          rw [unfoldStepForm_zero, forwardedCircuit_trans_main, eval_subst, eval_relabel]
          simp [uLatch_eq_atom]
        simpa [fig6BackendWitness] using h1
    · rw [semImp_iff]
      intro σ hQ
      simp only [fig6BackendWitness, eval_and, eval_neg, eval_atom,
        Bool.and_eq_true, Bool.not_eq_true'] at hQ
      rw [Circuit.reducedCircuit_prop, Circuit.factorCircuit_prop, eval_unfoldedCircuit_prop_iff]
      rintro ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ =>
        simp only [forwardedCircuit_prop, fig6Circuit, eval_relabel, eval_neg, eval_and,
          eval_atom, Function.comp_apply, Sum.map_inr, unfoldPhaseState_inr]
        change !(σ (.inr (.phase 0 (.main 0))) && _) = true
        simp [hQ.1]
      | 1, _ =>
        simp only [forwardedCircuit_prop, fig6Circuit, eval_relabel, eval_neg, eval_and,
          eval_atom, Function.comp_apply, Sum.map_inr, unfoldPhaseState_inr]
        change !(_ && σ (.inr (.phase 1 (.main 1)))) = true
        simp [hQ.2.2]
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hR
      have h00 : σ (.inr (.phase 0 (.main 0))) = false := by
        simpa [fig6BackendWitness] using
          hR.apply (l := .phase 0 (.main 0)) (by simp [fig6BackendWitness])
      have h10 : σ (.inr (.phase 1 (.main 0))) = true := by
        simpa [fig6BackendWitness] using
          hR.apply (l := .phase 1 (.main 0)) (by simp [fig6BackendWitness])
      have h11 : σ (.inr (.phase 1 (.main 1))) = σ (.inr (.phase 0 (.main 0))) := by
        simpa [fig6BackendWitness] using
          hR.apply (l := .phase 1 (.main 1)) (by simp [fig6BackendWitness])
      simp [fig6BackendWitness, h00, h10, h11]
    · intro σ σ' hQ hStep
      simp only [fig6BackendWitness, eval_and, eval_neg, eval_atom,
        Bool.and_eq_true, Bool.not_eq_true'] at hQ ⊢
      have h00 := hStep.apply (l := .phase 0 (.main 0)) (by simp [fig6BackendWitness])
      have h10 := hStep.apply (l := .phase 1 (.main 0)) (by simp [fig6BackendWitness])
      have h11 := hStep.apply (l := .phase 1 (.main 1)) (by simp [fig6BackendWitness])
      simp [fig6BackendWitness] at h00 h10 h11
      simp [h00, h10, h11, hQ.2.1]

/-- Joint non-vacuity witness (Figure 6, `main.tex:916-925`): end-to-end certification via
`phaseAbstraction_certification_sound` proves `fig6Circuit.IsSafe`. -/
theorem fig6Circuit_isSafe : fig6Circuit.IsSafe := by
  have hRew : IsRewriteCircuit fig6Factored fig6Factored :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, SemEquiv.refl _⟩
  have hFresh :
      Disjoint (fig6Factored.latches \ fig6Factored.reducedCircuit.latches)
        fig6BackendWitness.latches := by
    rw [Finset.disjoint_left]
    intro l hsd hlW
    rw [Finset.mem_sdiff, Circuit.reducedCircuit_latches, Finset.mem_filter] at hsd
    exact hsd.2 ⟨hsd.1, fig6BackendWitness_latches_mem_coi l hlW⟩
  exact phaseAbstraction_certification_sound (α := Empty) (β := Empty)
    fig6Circuit_stratified (δ := 0) (ω := 1) (d := 0) (n := 2) (δ' := 0) (ω' := 0)
    (by omega) (by omega) fig6Lasso (by omega) (by omega) fig6Sig
    (fun k hk => absurd hk (Nat.not_lt_zero k)) hRew fig6BackendWitness_isWitness hFresh

end Fig6Witness

/-! ### 2. Non-Vacuity Witness B: Delayed Input-Bearing Circuit with Strict COI Reduction -/

section DelayedInputWitness

/-- Input-bearing 3-latch circuit (`ι = Fin 1`, `κ = Fin 3`, delay `d = 1`):
- `l_0`: `r_0 = ⊥`, `f_0 = ⊤` (`0, 1, 1, 1, …`, periodic with `d = 1`);
- `l_1`: `r_1 = ⊥`, `f_1 = x_0` (input-dependent latch);
- `l_2`: `r_2 = ⊥`, `f_2 = l_1 ∧ ¬l_2` (outside `coi(P)`, dropped by COI reduction);
- `P = ¬(¬l_0 ∧ l_1)`. -/
def delayedInputCircuit : Circuit (Fin 1) (Fin 3) where
  inputs := {0}
  latches := {0, 1, 2}
  reset _ := ⊥
  trans
    | ⟨0, _⟩ => ⊤
    | ⟨1, _⟩ => .atom (.inl 0)
    | ⟨2, _⟩ => .and (.atom (.inr 1)) (Proposition.neg (.atom (.inr 2)))
  prop := Proposition.neg (.and (Proposition.neg (.atom (.inr 0))) (.atom (.inr 1)))
  reset_vars _ _ _ hv := by simp at hv
  trans_vars l _ v hv := by
    rcases l with ⟨lv, hlv⟩
    match lv, hlv with
    | 0, _ => simp at hv
    | 1, _ =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; simp
    | 2, _ =>
      simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
  prop_vars v hv := by
    simp only [vars_neg, vars_and, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp

/-- `delayedInputCircuit` is stratified. -/
theorem delayedInputCircuit_stratified : delayedInputCircuit.Stratified := by
  rw [Circuit.stratified_iff]
  refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
  simp [delayedInputCircuit] at hk

/-- Cube lasso of `delayedInputCircuit` with `δ = 1, ω = 1`: `c_0 = {¬l_0}`, `c_1 = {l_0}`,
`c_2 = {l_0}`. -/
def delayedInputLasso : CubeLasso delayedInputCircuit 1 1 where
  cubes i :=
    if i.1 = 0 then
      ⟨{(0, false)}, by intro v; simp⟩
    else
      ⟨{(0, true)}, by intro v; simp⟩
  cubes_latches i lit hlit := by
    split_ifs at hlit <;>
    · simp only [Finset.mem_singleton] at hlit
      subst hlit
      simp [delayedInputCircuit]
  init σ hR := by
    have h0 := hR.apply (l := 0) (by simp [delayedInputCircuit])
    simp only [delayedInputCircuit, eval_bot] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]
  step i σ σ' _ hStep := by
    have h0 := hStep.apply (l := 0) (by simp [delayedInputCircuit])
    simp only [delayedInputCircuit, eval_top] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    have hne : (i.succ : Fin 3).1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]
  loopBack σ σ' _ hStep := by
    have h0 := hStep.apply (l := 0) (by simp [delayedInputCircuit])
    simp only [delayedInputCircuit, eval_top] at h0
    rw [Cube.satisfies_iff]
    intro lit hlit
    simp only [Nat.one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hlit
    subst hlit
    simp [Literal.eval, h0]

/-- Periodic signals for `delayedInputCircuit` (`d = 1, n = 2`): `l_0` has constant delayed pattern
`[true, true]`; `l_1` and `l_2` map to themselves. -/
def delayedInputSig2 : ∀ l ∈ delayedInputCircuit.latches, PeriodicSignal delayedInputLasso l 1 2 :=
  fun l hl =>
    if hl0 : l = 0 then
      { hn := by omega
        hd := by omega
        phases := fun _ => .inl true
        phases_latches := fun _ _ _ h => by cases h
        k0 := 0
        k1 := 1
        hk1_pos := by omega
        hδ := by omega
        hω := by omega
        periodic := fun i j τ hsat => by
          subst hl0
          rw [Cube.satisfies_iff] at hsat
          have h := hsat (0, true) (by simp [delayedInputLasso])
          simpa [Literal.eval] using h }
    else
      { hn := by omega
        hd := by omega
        phases := fun _ => .inr (l, true)
        phases_latches := fun _ k b h => by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact hl
        k0 := 0
        k1 := 1
        hk1_pos := by omega
        hδ := by omega
        hω := by omega
        periodic := fun _ _ τ _ => by simp [Literal.eval] }

/-- Factored 1-forwarded, 2-unfolded `delayedInputCircuit` with extra input/latch sorts `Fin 1`. -/
abbrev delayedInputFactored2 :
    Circuit (UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 2)
      (UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 2) :=
  (unfoldedCircuit (α := Fin 1) (β := Fin 1) (forwardedCircuit delayedInputCircuit 1) 2
    (by omega)).factorCircuit (unfoldedSignalMap (β := Fin 1) delayedInputSig2)
    (unfoldedSignalMap_mem_latches (α := Fin 1) (β := Fin 1) (by omega) delayedInputSig2)

/-- Strict COI reduction witness: latch `phase 0 (main 2)` belongs to
`delayedInputFactored2.latches` yet is dropped by `delayedInputFactored2.reducedCircuit`. -/
theorem delayedInput_strict_coi_reduction :
    UnfoldLatch.phase (0 : Fin 2) (ForwardLatch.main (2 : Fin 3)) ∈
      delayedInputFactored2.latches \ delayedInputFactored2.reducedCircuit.latches := by
  have hMem : UnfoldLatch.phase (0 : Fin 2) (ForwardLatch.main (2 : Fin 3)) ∈
      delayedInputFactored2.latches := by
    rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(0, ForwardLatch.main 2), Finset.mem_product.mpr ⟨Finset.mem_univ _, by
        rw [forwardedCircuit_latches]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [delayedInputCircuit]))⟩,
        rfl⟩)
  rw [Finset.mem_sdiff, Circuit.reducedCircuit_latches, Finset.mem_filter]
  refine ⟨hMem, fun h => ?_⟩
  let isMainTwo :
      UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 2 ⊕
        UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 2 → Bool
    | .inr (.phase _ (.main ⟨2, _⟩)) => true
    | _ => false
  let T : Finset (UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 2 ⊕
      UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 2) :=
    (delayedInputFactored2.inputs.image Sum.inl ∪
      delayedInputFactored2.latches.image Sum.inr).filter (fun v => !isMainTwo v)
  have hcoi : delayedInputFactored2.coi ⊆ T := by
    apply Circuit.coi_subset_of_closed
    · intro v hv
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hvC := delayedInputFactored2.prop_vars v hv
        cases v with
        | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvC)
        | inr k => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvC)
      · rw [Circuit.factorCircuit_prop, unfoldedCircuit_prop, mem_vars_listAnd] at hv
        rcases hv with ⟨φ, hφ, hvf⟩
        rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
        rcases mem_vars_subst.mp hvf with ⟨u, hu, hvu⟩
        rw [forwardedCircuit_prop, mem_vars_relabel] at hu
        rcases hu with ⟨w, hw, rfl⟩
        simp only [delayedInputCircuit, vars_neg, vars_and, vars_atom, Finset.mem_union,
          Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;>
        · simp only [Sum.map_inr, Sum.elim_inr, uLatch_eq_atom, vars_atom,
            Finset.mem_singleton] at hvu
          subst hvu; rfl
    · intro l hl hlT
      have hnotTwo : isMainTwo (.inr l) = false := by
        simpa [T, Finset.mem_filter] using (Finset.mem_filter.mp hlT).2
      have hSub : ∀ f : Form _,
          (∀ v ∈ vars f, Sum.elim (· ∈ delayedInputFactored2.inputs)
            (· ∈ delayedInputFactored2.latches) v) →
          (∀ v ∈ vars f, isMainTwo v = false) →
          vars f ⊆ T := by
        intro f hf hno v hv
        refine Finset.mem_filter.mpr ⟨?_, by simp [hno v hv]⟩
        have hvC := hf v hv
        cases v with
        | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvC)
        | inr k => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvC)
      refine ⟨hSub _ (fun v hv => by
            have := delayedInputFactored2.reset_vars l hl v hv; cases v <;> exact this) ?_,
        hSub _ (fun v hv => by
            have := delayedInputFactored2.trans_vars l hl v hv; cases v <;> exact this) ?_⟩
      · intro v hv
        cases l with
        | phase p lf =>
          cases lf with
          | main k =>
            rcases p with ⟨pv, hpv⟩
            rcases k with ⟨kv, hkv⟩
            match pv, hpv, kv, hkv with
            | 0, _, 0, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨0, by omega⟩ (.main ⟨0, by omega⟩)) = .inl true := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_reset_const _ _ _ hs] at hv; simp at hv
            | 1, _, 0, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨1, by omega⟩ (.main ⟨0, by omega⟩)) = .inl true := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_reset_const _ _ _ hs] at hv; simp at hv
            | 0, _, 1, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨0, by omega⟩ (.main ⟨1, by omega⟩)) =
                  .inr (.phase ⟨0, by omega⟩ (.main ⟨1, by omega⟩), true) := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_reset_pos _ _ _ hs, unfoldedCircuit_reset_phase_zero,
                forwardedCircuit_reset_main_pos _ 1 (by omega)] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              rcases mem_vars_relabel.mp hu with ⟨w, hw, rfl⟩
              simp only [delayedInputCircuit, vars_atom, Finset.mem_singleton] at hw
              subst hw
              simp only [Sum.map_inl, Sum.elim_inl] at hvu
              rw [uPhaseIn_of_lt _ _ _ (by decide), uLatchedIn_eq_atom] at hvu
              simp only [vars_atom, Finset.mem_singleton] at hvu
              subst hvu; rfl
            | 1, _, 1, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨1, by omega⟩ (.main ⟨1, by omega⟩)) =
                  .inr (.phase ⟨1, by omega⟩ (.main ⟨1, by omega⟩), true) := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_reset_pos _ _ _ hs,
                unfoldedCircuit_reset_phase_pos _ _ _ _ Nat.one_ne_zero,
                forwardedCircuit_trans_main] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              rcases mem_vars_relabel.mp hu with ⟨w, hw, rfl⟩
              simp only [delayedInputCircuit, vars_atom, Finset.mem_singleton] at hw
              subst hw
              simp only [Sum.map_inl, Sum.elim_inl, uLatchedIn_eq_atom, vars_atom,
                Finset.mem_singleton] at hvu
              subst hvu; rfl
            | 0, _, 2, _ => simp [isMainTwo] at hnotTwo
            | 1, _, 2, _ => simp [isMainTwo] at hnotTwo
          | hist t k =>
            have hs := unfoldedSignalMap_phase_hist (β := Fin 1) delayedInputSig2 p t k
            rw [Circuit.factorCircuit_reset_pos _ _ _ hs] at hv
            rcases p with ⟨pv, hpv⟩
            match pv, hpv with
            | 0, _ =>
              have ht : t.1 = 0 := by omega
              rw [unfoldedCircuit_reset_phase_zero,
                forwardedCircuit_reset_hist_zero _ 1 t ht] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, _⟩
              rcases mem_vars_relabel.mp hu with ⟨w, hw, _⟩
              simp [delayedInputCircuit] at hw
            | 1, _ =>
              rw [unfoldedCircuit_reset_phase_pos _ _ _ _ Nat.one_ne_zero,
                forwardedCircuit_trans_hist] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              simp only [vars_atom, Finset.mem_singleton] at hu
              subst hu
              simp only [Sum.elim_inr, uLatch_eq_atom, vars_atom, Finset.mem_singleton] at hvu
              subst hvu; rfl
        | histIn p x =>
          have hs := unfoldedSignalMap_histIn (β := Fin 1) delayedInputSig2 p x
          rw [Circuit.factorCircuit_reset_pos _ _ _ hs, unfoldedCircuit_reset_histIn,
            uLatchedIn_eq_atom, vars_atom, Finset.mem_singleton] at hv
          subst hv; rfl
        | extra e =>
          rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hl
          simp only [Finset.mem_union, Finset.mem_image] at hl
          rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
      · intro v hv
        cases l with
        | phase p lf =>
          cases lf with
          | main k =>
            rcases p with ⟨pv, hpv⟩
            rcases k with ⟨kv, hkv⟩
            match pv, hpv, kv, hkv with
            | 0, _, 0, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨0, by omega⟩ (.main ⟨0, by omega⟩)) = .inl true := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_trans_const _ _ _ hs] at hv; simp at hv
            | 1, _, 0, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨1, by omega⟩ (.main ⟨0, by omega⟩)) = .inl true := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_trans_const _ _ _ hs] at hv; simp at hv
            | 0, _, 1, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨0, by omega⟩ (.main ⟨1, by omega⟩)) =
                  .inr (.phase ⟨0, by omega⟩ (.main ⟨1, by omega⟩), true) := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_trans_pos _ _ _ hs, unfoldedCircuit_trans_phase,
                unfoldStepForm_zero, forwardedCircuit_trans_main] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              rcases mem_vars_relabel.mp hu with ⟨w, hw, rfl⟩
              simp only [delayedInputCircuit, vars_atom, Finset.mem_singleton] at hw
              subst hw
              simp only [Sum.map_inl, Sum.elim_inl, uIn_eq_atom, vars_atom,
                Finset.mem_singleton] at hvu
              subst hvu; rfl
            | 1, _, 1, _ =>
              have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2
                  (.phase ⟨1, by omega⟩ (.main ⟨1, by omega⟩)) =
                  .inr (.phase ⟨1, by omega⟩ (.main ⟨1, by omega⟩), true) := by
                rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
                simp [delayedInputSig2]
              rw [Circuit.factorCircuit_trans_pos _ _ _ hs, unfoldedCircuit_trans_phase] at hv
              change v ∈ vars (unfoldStepForm _ 2 _ (0 + 1) _ _) at hv
              rw [unfoldStepForm_succ, forwardedCircuit_trans_main] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              rcases mem_vars_relabel.mp hu with ⟨w, hw, rfl⟩
              simp only [delayedInputCircuit, vars_atom, Finset.mem_singleton] at hw
              subst hw
              simp only [Sum.map_inl, Sum.elim_inl, uIn_eq_atom, vars_atom,
                Finset.mem_singleton] at hvu
              subst hvu; rfl
            | 0, _, 2, _ => simp [isMainTwo] at hnotTwo
            | 1, _, 2, _ => simp [isMainTwo] at hnotTwo
          | hist t k =>
            have hs := unfoldedSignalMap_phase_hist (β := Fin 1) delayedInputSig2 p t k
            rw [Circuit.factorCircuit_trans_pos _ _ _ hs, unfoldedCircuit_trans_phase] at hv
            rcases p with ⟨pv, hpv⟩
            match pv, hpv with
            | 0, _ =>
              rw [unfoldStepForm_zero, forwardedCircuit_trans_hist] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              simp only [vars_atom, Finset.mem_singleton] at hu
              subst hu
              simp only [Sum.elim_inr, uLatch_eq_atom, vars_atom, Finset.mem_singleton] at hvu
              subst hvu; rfl
            | 1, _ =>
              change v ∈ vars (unfoldStepForm _ 2 _ (0 + 1) _ _) at hv
              rw [unfoldStepForm_succ, forwardedCircuit_trans_hist] at hv
              rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
              simp only [vars_atom, Finset.mem_singleton] at hu
              subst hu
              simp only [Sum.elim_inr] at hvu
              rw [unfoldStepForm_zero, forwardedCircuit_trans_hist] at hvu
              rcases mem_vars_subst.mp hvu with ⟨u', hu', hvu'⟩
              simp only [vars_atom, Finset.mem_singleton] at hu'
              subst hu'
              simp only [Sum.elim_inr, uLatch_eq_atom, vars_atom, Finset.mem_singleton] at hvu'
              subst hvu'; rfl
        | histIn p x =>
          have hs := unfoldedSignalMap_histIn (β := Fin 1) delayedInputSig2 p x
          rw [Circuit.factorCircuit_trans_pos _ _ _ hs, unfoldedCircuit_trans_histIn,
            uIn_eq_atom, vars_atom, Finset.mem_singleton] at hv
          subst hv; rfl
        | extra e =>
          rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hl
          simp only [Finset.mem_union, Finset.mem_image] at hl
          rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
  have hBad := (Finset.mem_filter.mp (hcoi h.2)).2
  simp [isMainTwo] at hBad

/-- Non-trivial De Morgan rewrite of `delayedInputFactored2` replacing `¬(¬l_0 ∧ l_1)` with
`l_0 ∨ ¬l_1` at both phases. -/
def delayedInputRewrite2 :
    Circuit (UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 2)
      (UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 2) where
  inputs := delayedInputFactored2.inputs
  latches := delayedInputFactored2.latches
  reset := delayedInputFactored2.reset
  trans := delayedInputFactored2.trans
  prop :=
    .and (.or (.atom (.inr (.phase 0 (.main 0))))
      (Proposition.neg (.atom (.inr (.phase 0 (.main 1))))))
      (.or (.atom (.inr (.phase 1 (.main 0))))
        (Proposition.neg (.atom (.inr (.phase 1 (.main 1))))))
  reset_vars := delayedInputFactored2.reset_vars
  trans_vars := delayedInputFactored2.trans_vars
  prop_vars v hv := by
    simp only [vars_and, vars_or, vars_neg, vars_atom, Finset.mem_union,
      Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl) <;>
    · rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(_, _), Finset.mem_product.mpr ⟨Finset.mem_univ _, by
          rw [forwardedCircuit_latches]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (by simp [delayedInputCircuit]))⟩, rfl⟩)

/-- `delayedInputRewrite2` is a rewrite circuit of `delayedInputFactored2`. -/
theorem delayedInputRewrite2_isRewrite :
    IsRewriteCircuit delayedInputRewrite2 delayedInputFactored2 where
  inputs_eq := rfl
  latches_eq := rfl
  reset_eq _ _ := rfl
  trans_eq _ _ := rfl
  prop_equiv := by
    rw [semEquiv_iff]
    intro σ
    rw [Circuit.factorCircuit_prop, Bool.eq_iff_iff, eval_unfoldedCircuit_prop_iff]
    simp only [delayedInputRewrite2, eval_and, eval_or, eval_neg, eval_atom,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [forwardedCircuit_prop, delayedInputCircuit, eval_relabel, eval_neg, eval_and,
        eval_atom, Function.comp_apply, Sum.map_inr, unfoldPhaseState_inr, Bool.not_and,
        Bool.not_not, Bool.or_eq_true, Bool.not_eq_true'] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ =>
        simp only [forwardedCircuit_prop, delayedInputCircuit, eval_relabel, eval_neg, eval_and,
          eval_atom, Function.comp_apply, Sum.map_inr, unfoldPhaseState_inr, Bool.not_and,
          Bool.not_not, Bool.or_eq_true, Bool.not_eq_true']
        exact h0
      | 1, _ =>
        simp only [forwardedCircuit_prop, delayedInputCircuit, eval_relabel, eval_neg, eval_and,
          eval_atom, Function.comp_apply, Sum.map_inr, unfoldPhaseState_inr, Bool.not_and,
          Bool.not_not, Bool.or_eq_true, Bool.not_eq_true']
        exact h1

/-- Backend witness circuit for `delayedInputRewrite2.reducedCircuit` with non-empty witness-only
input `J' = {extra 0}` and non-empty auxiliary latch `N = {extra 0}`. -/
def delayedInputBackendWitness2 :
    Circuit (UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 2)
      (UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 2) where
  inputs := {.extra 0}
  latches := {.phase 0 (.main 0), .phase 1 (.main 0), .extra 0}
  reset
    | .extra _ => ⊥
    | _ => ⊤
  trans
    | .extra _ => ⊥
    | _ => ⊤
  prop :=
    .and (.atom (.inr (.phase 0 (.main 0))))
      (.and (.atom (.inr (.phase 1 (.main 0))))
        (Proposition.neg (.atom (.inr (.extra 0)))))
  reset_vars l _ v hv := by
    cases l <;> simp at hv
  trans_vars l _ v hv := by
    cases l <;> simp at hv
  prop_vars v hv := by
    simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp

/-- `delayedInputBackendWitness2` is a witness circuit of `delayedInputRewrite2.reducedCircuit`. -/
theorem delayedInputBackendWitness2_isWitness :
    IsWitnessCircuit delayedInputBackendWitness2 delayedInputRewrite2.reducedCircuit := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.stratified_iff]
    refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
    cases l <;> simp [delayedInputBackendWitness2] at hk
  · refine ⟨?_, ?_, ?_⟩
    · intro l hl
      have hlR := (Finset.mem_inter.mp hl).1
      have hlW := (Finset.mem_inter.mp hl).2
      simp only [delayedInputBackendWitness2, Finset.mem_insert, Finset.mem_singleton] at hlW
      rcases hlW with rfl | rfl | rfl
      · rw [Circuit.reducedCircuit_reset]
        have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2 (.phase 0 (.main 0)) =
            .inl true := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
          simp [delayedInputSig2]
        change SemEquiv (delayedInputFactored2.reset _) _
        rw [Circuit.factorCircuit_reset_const _ _ _ hs, semEquiv_iff]
        intro σ; simp [delayedInputBackendWitness2]
      · rw [Circuit.reducedCircuit_reset]
        have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2 (.phase 1 (.main 0)) =
            .inl true := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
          simp [delayedInputSig2]
        change SemEquiv (delayedInputFactored2.reset _) _
        rw [Circuit.factorCircuit_reset_const _ _ _ hs, semEquiv_iff]
        intro σ; simp [delayedInputBackendWitness2]
      · rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hlR
        have hlF : UnfoldLatch.extra (0 : Fin 1) ∈ delayedInputFactored2.latches := hlR.1
        rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hlF
        simp only [Finset.mem_union, Finset.mem_image] at hlF
        rcases hlF with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    · intro l hl
      have hlR := (Finset.mem_inter.mp hl).1
      have hlW := (Finset.mem_inter.mp hl).2
      simp only [delayedInputBackendWitness2, Finset.mem_insert, Finset.mem_singleton] at hlW
      rcases hlW with rfl | rfl | rfl
      · rw [Circuit.reducedCircuit_trans]
        have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2 (.phase 0 (.main 0)) =
            .inl true := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
          simp [delayedInputSig2]
        change SemEquiv (delayedInputFactored2.trans _) _
        rw [Circuit.factorCircuit_trans_const _ _ _ hs, semEquiv_iff]
        intro σ; simp [delayedInputBackendWitness2]
      · rw [Circuit.reducedCircuit_trans]
        have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig2 (.phase 1 (.main 0)) =
            .inl true := by
          rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
          simp [delayedInputSig2]
        change SemEquiv (delayedInputFactored2.trans _) _
        rw [Circuit.factorCircuit_trans_const _ _ _ hs, semEquiv_iff]
        intro σ; simp [delayedInputBackendWitness2]
      · rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hlR
        have hlF : UnfoldLatch.extra (0 : Fin 1) ∈ delayedInputFactored2.latches := hlR.1
        rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hlF
        simp only [Finset.mem_union, Finset.mem_image] at hlF
        rcases hlF with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
    · rw [semImp_iff]
      intro σ hQ
      simp only [delayedInputBackendWitness2, eval_and, eval_neg, eval_atom,
        Bool.and_eq_true, Bool.not_eq_true'] at hQ
      rw [Circuit.reducedCircuit_prop]
      simp [delayedInputRewrite2, hQ.1, hQ.2.1]
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hR
      have h0 := hR.apply (l := .phase 0 (.main 0)) (by simp [delayedInputBackendWitness2])
      have h1 := hR.apply (l := .phase 1 (.main 0)) (by simp [delayedInputBackendWitness2])
      have hu := hR.apply (l := .extra 0) (by simp [delayedInputBackendWitness2])
      simp only [delayedInputBackendWitness2, eval_top, eval_bot] at h0 h1 hu
      simp [delayedInputBackendWitness2, h0, h1, hu]
    · intro σ σ' _ hStep
      have h0 := hStep.apply (l := .phase 0 (.main 0)) (by simp [delayedInputBackendWitness2])
      have h1 := hStep.apply (l := .phase 1 (.main 0)) (by simp [delayedInputBackendWitness2])
      have hu := hStep.apply (l := .extra 0) (by simp [delayedInputBackendWitness2])
      simp only [delayedInputBackendWitness2, eval_top, eval_bot] at h0 h1 hu
      simp [delayedInputBackendWitness2, h0, h1, hu]

/-- Joint non-vacuity witness (`d = 1, n = 2`, non-empty `I`, strict COI reduction, non-trivial
rewrite, non-empty `J'` and `N`): end-to-end certification proves `delayedInputCircuit.IsSafe`. -/
theorem delayedInputCircuit_isSafe : delayedInputCircuit.IsSafe := by
  have hBmc : ∀ k < 1, ∀ s : Fin (k + 1) → (Fin 1 ⊕ Fin 3 → Bool),
      delayedInputCircuit.IsResetState (s 0) → delayedInputCircuit.Unrolling k s →
      eval (s (Fin.last k)) delayedInputCircuit.prop = true := by
    intro k hk s hR _
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 := hR.apply (l := 1) (by simp [delayedInputCircuit])
    simp only [delayedInputCircuit, eval_bot] at h1
    simp [delayedInputCircuit, h1]
  have hFresh :
      Disjoint (delayedInputRewrite2.latches \ delayedInputRewrite2.reducedCircuit.latches)
        delayedInputBackendWitness2.latches := by
    rw [Finset.disjoint_left]
    intro l hsd hlW
    rw [Finset.mem_sdiff, Circuit.reducedCircuit_latches, Finset.mem_filter] at hsd
    simp only [delayedInputBackendWitness2, Finset.mem_insert, Finset.mem_singleton] at hlW
    rcases hlW with rfl | rfl | rfl
    · apply hsd.2
      refine ⟨hsd.1, Circuit.vars_prop_subset_coi _ ?_⟩
      simp [delayedInputRewrite2]
    · apply hsd.2
      refine ⟨hsd.1, Circuit.vars_prop_subset_coi _ ?_⟩
      simp [delayedInputRewrite2]
    · have hlF : UnfoldLatch.extra (0 : Fin 1) ∈ delayedInputFactored2.latches := hsd.1
      rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hlF
      simp only [Finset.mem_union, Finset.mem_image] at hlF
      rcases hlF with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
  exact phaseAbstraction_certification_sound (α := Fin 1) (β := Fin 1)
    delayedInputCircuit_stratified (δ := 1) (ω := 1) (d := 1) (n := 2) (δ' := 0) (ω' := 0)
    (by omega) (by omega) delayedInputLasso (by omega) (by omega) delayedInputSig2
    hBmc delayedInputRewrite2_isRewrite delayedInputBackendWitness2_isWitness hFresh

/-- Periodic signals for `delayedInputCircuit` with `d = 1, n = 1` (`k0 = 0, k1 = 2`), exercising
the `n = 1` folding branch `foldedWitnessOne_isWitness`. -/
def delayedInputSig1 : ∀ l ∈ delayedInputCircuit.latches, PeriodicSignal delayedInputLasso l 1 1 :=
  fun l hl =>
    if hl0 : l = 0 then
      { hn := by omega
        hd := by omega
        phases := fun _ => .inl true
        phases_latches := fun _ _ _ h => by cases h
        k0 := 0
        k1 := 2
        hk1_pos := by omega
        hδ := by omega
        hω := by omega
        periodic := fun i j τ hsat => by
          subst hl0
          rw [Cube.satisfies_iff] at hsat
          have h := hsat (0, true) (by simp [delayedInputLasso])
          simpa [Literal.eval] using h }
    else
      { hn := by omega
        hd := by omega
        phases := fun _ => .inr (l, true)
        phases_latches := fun _ k b h => by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact hl
        k0 := 0
        k1 := 2
        hk1_pos := by omega
        hδ := by omega
        hω := by omega
        periodic := fun _ _ τ _ => by simp [Literal.eval] }

/-- Factored 1-forwarded, 1-unfolded `delayedInputCircuit`. -/
abbrev delayedInputFactored1 :
    Circuit (UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 1)
      (UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 1) :=
  (unfoldedCircuit (α := Fin 1) (β := Fin 1) (forwardedCircuit delayedInputCircuit 1) 1
    (by omega)).factorCircuit (unfoldedSignalMap (β := Fin 1) delayedInputSig1)
    (unfoldedSignalMap_mem_latches (α := Fin 1) (β := Fin 1) (by omega) delayedInputSig1)

/-- Backend witness circuit for `delayedInputFactored1.reducedCircuit` (`n = 1` branch). -/
def delayedInputBackendWitness1 :
    Circuit (UnfoldIn (ForwardIn (Fin 1) 1) (Fin 1) 1)
      (UnfoldLatch (ForwardIn (Fin 1) 1) (ForwardLatch (Fin 3) 1) (Fin 1) 1) where
  inputs := {.extra 0}
  latches := {.phase 0 (.main 0), .extra 0}
  reset
    | .extra _ => ⊥
    | _ => ⊤
  trans
    | .extra _ => ⊥
    | _ => ⊤
  prop := .and (.atom (.inr (.phase 0 (.main 0))))
    (Proposition.neg (.atom (.inr (.extra 0))))
  reset_vars l _ v hv := by cases l <;> simp at hv
  trans_vars l _ v hv := by cases l <;> simp at hv
  prop_vars v hv := by
    simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp

/-- Joint non-vacuity witness exercising the `n = 1` folding path (`foldedWitnessOne_isWitness`)
via `phaseAbstraction_certification_sound`. -/
theorem delayedInputCircuit_isSafe_n1 : delayedInputCircuit.IsSafe := by
  have hBmc : ∀ k < 1, ∀ s : Fin (k + 1) → (Fin 1 ⊕ Fin 3 → Bool),
      delayedInputCircuit.IsResetState (s 0) → delayedInputCircuit.Unrolling k s →
      eval (s (Fin.last k)) delayedInputCircuit.prop = true := by
    intro k hk s hR _
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 := hR.apply (l := 1) (by simp [delayedInputCircuit])
    simp only [delayedInputCircuit, eval_bot] at h1
    simp [delayedInputCircuit, h1]
  have hRew : IsRewriteCircuit delayedInputFactored1 delayedInputFactored1 :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, SemEquiv.refl _⟩
  have hW : IsWitnessCircuit delayedInputBackendWitness1 delayedInputFactored1.reducedCircuit := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Circuit.stratified_iff]
      refine ⟨fun _ => 0, fun l _ => Or.inr fun k hk => ?_⟩
      cases l <;> simp [delayedInputBackendWitness1] at hk
    · refine ⟨?_, ?_, ?_⟩
      · intro l hl
        have hlR := (Finset.mem_inter.mp hl).1
        have hlW := (Finset.mem_inter.mp hl).2
        simp only [delayedInputBackendWitness1, Finset.mem_insert, Finset.mem_singleton] at hlW
        rcases hlW with rfl | rfl
        · rw [Circuit.reducedCircuit_reset]
          have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig1 (.phase 0 (.main 0)) =
              .inl true := by
            rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
            simp [delayedInputSig1]
          rw [Circuit.factorCircuit_reset_const _ _ _ hs, semEquiv_iff]
          intro σ; simp [delayedInputBackendWitness1]
        · rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hlR
          have hlF := hlR.1
          rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hlF
          simp only [Finset.mem_union, Finset.mem_image] at hlF
          rcases hlF with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
      · intro l hl
        have hlR := (Finset.mem_inter.mp hl).1
        have hlW := (Finset.mem_inter.mp hl).2
        simp only [delayedInputBackendWitness1, Finset.mem_insert, Finset.mem_singleton] at hlW
        rcases hlW with rfl | rfl
        · rw [Circuit.reducedCircuit_trans]
          have hs : unfoldedSignalMap (β := Fin 1) delayedInputSig1 (.phase 0 (.main 0)) =
              .inl true := by
            rw [unfoldedSignalMap_phase_main _ _ (by simp [delayedInputCircuit])]
            simp [delayedInputSig1]
          rw [Circuit.factorCircuit_trans_const _ _ _ hs, semEquiv_iff]
          intro σ; simp [delayedInputBackendWitness1]
        · rw [Circuit.reducedCircuit_latches, Finset.mem_filter] at hlR
          have hlF := hlR.1
          rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hlF
          simp only [Finset.mem_union, Finset.mem_image] at hlF
          rcases hlF with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
      · rw [semImp_iff]
        intro σ hQ
        simp only [delayedInputBackendWitness1, eval_and, eval_neg, eval_atom,
          Bool.and_eq_true, Bool.not_eq_true'] at hQ
        rw [Circuit.reducedCircuit_prop, Circuit.factorCircuit_prop, eval_unfoldedCircuit_prop_iff]
        rintro ⟨pv, hpv⟩
        have hp0 : pv = 0 := by omega
        subst hp0
        simp only [forwardedCircuit_prop, delayedInputCircuit, eval_relabel, eval_neg, eval_and,
          eval_atom, Function.comp_apply, Sum.map_inr, unfoldPhaseState_inr]
        change !(!σ (.inr (.phase 0 (.main 0))) && _) = true
        simp [hQ.1]
    · rw [Circuit.inductiveInvariant_iff]
      refine ⟨?_, ?_⟩
      · intro σ hR
        have h0 := hR.apply (l := .phase 0 (.main 0)) (by simp [delayedInputBackendWitness1])
        have hu := hR.apply (l := .extra 0) (by simp [delayedInputBackendWitness1])
        simp only [delayedInputBackendWitness1, eval_top, eval_bot] at h0 hu
        simp [delayedInputBackendWitness1, h0, hu]
      · intro σ σ' _ hStep
        have h0 := hStep.apply (l := .phase 0 (.main 0)) (by simp [delayedInputBackendWitness1])
        have hu := hStep.apply (l := .extra 0) (by simp [delayedInputBackendWitness1])
        simp only [delayedInputBackendWitness1, eval_top, eval_bot] at h0 hu
        simp [delayedInputBackendWitness1, h0, hu]
  have hFresh :
      Disjoint (delayedInputFactored1.latches \ delayedInputFactored1.reducedCircuit.latches)
        delayedInputBackendWitness1.latches := by
    rw [Finset.disjoint_left]
    intro l hsd hlW
    rw [Finset.mem_sdiff, Circuit.reducedCircuit_latches, Finset.mem_filter] at hsd
    simp only [delayedInputBackendWitness1, Finset.mem_insert, Finset.mem_singleton] at hlW
    rcases hlW with rfl | rfl
    · apply hsd.2
      refine ⟨hsd.1, Circuit.vars_prop_subset_coi _ ?_⟩
      rw [Circuit.factorCircuit_prop, unfoldedCircuit_prop, mem_vars_listAnd]
      refine ⟨_, List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩, ?_⟩
      rw [mem_vars_subst]
      refine ⟨.inr (.main 0), ?_, by simp [uLatch_eq_atom]⟩
      rw [forwardedCircuit_prop, mem_vars_relabel]
      exact ⟨.inr 0, by simp [delayedInputCircuit], rfl⟩
    · have hlF := hsd.1
      rw [Circuit.factorCircuit_latches, unfoldedCircuit_latches] at hlF
      simp only [Finset.mem_union, Finset.mem_image] at hlF
      rcases hlF with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
  exact phaseAbstraction_certification_sound (α := Fin 1) (β := Fin 1)
    delayedInputCircuit_stratified (δ := 1) (ω := 1) (d := 1) (n := 1) (δ' := 0) (ω' := 1)
    (by omega) (by omega) delayedInputLasso (by omega) (by omega) delayedInputSig1
    hBmc hRew hW hFresh

end DelayedInputWitness

end Papers.arxiv_2405_04297
