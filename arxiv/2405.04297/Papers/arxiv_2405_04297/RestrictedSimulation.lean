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

public import Papers.arxiv_2405_04297.Basic
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

/-!
# Restricted Simulation, Witness Circuits, Rewriting, and COI Reduction

This module formalizes Section 3 (rewriting and cone-of-influence reduction,
`main.tex`, lines 491–527), Section 4.1 (`Restricted simulation`,
lines 550–697), the COI/rewrite witness results of Section 4.2 (lines 722–746), and Appendix
Sections A.1–A.2 (`Comparison: Stratified and Restricted Simulation` and
`Correctness: Restricted-Simulation-Based Witnesses`, lines 1210–1396) of
Froleyks, Yu, Biere, and Heljanko, *Certifying Phase Abstraction* (`arXiv:2405.04297`).

## Main definitions

- `RestrictedSim`: restricted simulation relation between circuits (`def:ressim`)
- `IsWitnessCircuit`: restricted-simulation witness circuit (`def:wit`)
- `StratifiedSim`, `StratifiedKWitness`: stratified simulation and $k$-witness circuits
  (Biere et al. 2022)
- `IsRewriteCircuit`: property-preserving rewrite circuit (`main.tex:491-494`)
- `Circuit.coi`, `Circuit.reducedCircuit`: cone of influence and COI-reduced circuit (`def:reduced`)

## Main results

- `reset_semIndep_of_resetEquiv`, `resetFormulaOn_common_dependsOn` (Lemma `lem:konly`)
- `reset_extension_of_resetEquiv` (Lemma `lem:resext`)
- `trans_semIndep_of_transEquiv`, `trans_dependsOn_common` (Lemma `lem:konly_f`)
- `step_extension_of_transEquiv` (Lemma `lem:fext`)
- `safe_of_restrictedSim` (Theorem `thm:safety`), `safe_of_isWitnessCircuit`
- `restrictedSim_of_stratifiedSim` (Proposition `prop:strat`)
- `isWitnessCircuit_of_stratifiedKWitness` (Proposition `prop:kwit`)
- `isWitnessCircuit_of_rewrite` (Proposition, `main.tex:742-746`)
- `isWitnessCircuit_of_reduced` (Theorem `thm:reduced`, with latch-freshness hypothesis),
  `isWitnessCircuit_freshened_of_reduced`, `isSafe_of_witness_reduced` (unconditional up to
  alpha-renaming)
-/

public section

namespace Papers.arxiv_2405_04297

section RestrictedSim

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Restricted simulation relation (`def:ressim`, `main.tex:559-578`): `C'` simulates `C` iff
their reset and transition functions are semantically equivalent on all shared latches `L ∩ L'`,
and `P' ⇒ P`. -/
structure RestrictedSim (C' C : Circuit ι κ) : Prop where
  /-- Reset condition (`def:ressim.1`): `∀ l ∈ L ∩ L', r_l ≡ r'_l`. -/
  reset_equiv : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.reset l) (C'.reset l)
  /-- Transition condition (`def:ressim.2`): `∀ l ∈ L ∩ L', f_l ≡ f'_l`. -/
  trans_equiv : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.trans l) (C'.trans l)
  /-- Property condition (`def:ressim.3`): `P' ⇒ P`. -/
  prop_imp : SemImp C'.prop C.prop

/-- Common variable set `(I ∩ I') ⊕ (L ∩ L')` of two circuits `C` and `C'`. -/
def commonVars (C C' : Circuit ι κ) : Set (ι ⊕ κ) :=
  {v | match v with
    | .inl i => i ∈ C.inputs ∩ C'.inputs
    | .inr l => l ∈ C.latches ∩ C'.latches}

/-- Membership characterization for `commonVars`. -/
theorem mem_commonVars_iff {C C' : Circuit ι κ} {v : ι ⊕ κ} :
    v ∈ commonVars C C' ↔
      match v with
      | .inl i => i ∈ C.inputs ∩ C'.inputs
      | .inr l => l ∈ C.latches ∩ C'.latches := Iff.rfl

/-- Semantic independence of each shared latch's reset function in `C'` from every non-common
variable (core of Lemma `lem:konly`, `main.tex:652-658`, `1241-1271`). -/
theorem reset_semIndep_of_resetEquiv {C C' : Circuit ι κ}
    (hReset : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.reset l) (C'.reset l))
    {l : κ} (hl : l ∈ C.latches ∩ C'.latches) {v : ι ⊕ κ} (hv : v ∉ commonVars C C') :
    SemIndep (C'.reset l) v := by
  have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
  have hlC' : l ∈ C'.latches := (Finset.mem_inter.mp hl).2
  cases v with
  | inl i =>
    simp only [mem_commonVars_iff, Finset.mem_inter, not_and] at hv
    by_cases hiC : i ∈ C.inputs
    · have hiC' : i ∉ C'.inputs := hv hiC
      apply semIndep_of_notMem_vars
      intro hmem
      exact hiC' (C'.reset_vars l hlC' (.inl i) hmem)
    · apply (semIndep_of_notMem_vars ?_).of_semEquiv (hReset l hl)
      intro hmem
      exact hiC (C.reset_vars l hlC (.inl i) hmem)
  | inr k =>
    simp only [mem_commonVars_iff, Finset.mem_inter, not_and] at hv
    by_cases hkC : k ∈ C.latches
    · have hkC' : k ∉ C'.latches := hv hkC
      apply semIndep_of_notMem_vars
      intro hmem
      exact hkC' (C'.reset_vars l hlC' (.inr k) hmem)
    · apply (semIndep_of_notMem_vars ?_).of_semEquiv (hReset l hl)
      intro hmem
      exact hkC (C.reset_vars l hlC (.inr k) hmem)

/-- Lemma `lem:konly` (`main.tex:652-658`, `1241-1271`): under the reset condition of restricted
simulation, `R'(L ∩ L')` semantically depends only on the common variables
`(I ∩ I') ∪ (L ∩ L')`. -/
theorem resetFormulaOn_common_dependsOn {C C' : Circuit ι κ}
    (hReset : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.reset l) (C'.reset l)) :
    DependsOn (fun σ => eval σ (C'.resetFormulaOn (C.latches ∩ C'.latches))) (commonVars C C') := by
  apply dependsOn_of_forall_semIndep
  intro v hv
  apply C'.semIndep_resetFormulaOn
  · intro l hl heq
    subst heq
    exact hv hl
  · intro l hl
    exact reset_semIndep_of_resetEquiv hReset hl hv

/-- Lemma `lem:resext` (`main.tex:1274-1294`): if `C'` is stratified and satisfies the reset
condition with `C`, then every reset state `σ` of `C` can be extended to a reset state `σ'` of
`C'` agreeing with `σ` on all common inputs `I ∩ I'` and common latches `L ∩ L'`. -/
theorem reset_extension_of_resetEquiv {C C' : Circuit ι κ} (hC' : C'.Stratified)
    (hReset : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.reset l) (C'.reset l))
    {σ : ι ⊕ κ → Bool} (hσ : C.IsResetState σ) :
    ∃ σ' : ι ⊕ κ → Bool,
      C'.IsResetState σ' ∧
      (∀ i ∈ C.inputs ∩ C'.inputs, σ' (.inl i) = σ (.inl i)) ∧
      (∀ l ∈ C.latches ∩ C'.latches, σ' (.inr l) = σ (.inr l)) := by
  obtain ⟨σ', hR', hIn, hL⟩ := hC'.exists_reset_extension (C.latches ∩ C'.latches) σ
    (fun l _ hl => by
      have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
      rw [hσ.apply hlC, (hReset l hl).eval_eq σ])
    (fun l _ hl k _ hkn => by
      apply reset_semIndep_of_resetEquiv hReset hl
      simpa [mem_commonVars_iff] using hkn)
  exact ⟨σ', hR', fun i _ => hIn i, hL⟩

/-- Semantic independence of each shared latch's transition function in `C'` from every non-common
variable (Lemma `lem:konly_f`, `main.tex:1299-1309`). -/
theorem trans_semIndep_of_transEquiv {C C' : Circuit ι κ}
    (hTrans : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.trans l) (C'.trans l))
    {l : κ} (hl : l ∈ C.latches ∩ C'.latches) {v : ι ⊕ κ} (hv : v ∉ commonVars C C') :
    SemIndep (C'.trans l) v := by
  have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
  have hlC' : l ∈ C'.latches := (Finset.mem_inter.mp hl).2
  cases v with
  | inl i =>
    simp only [mem_commonVars_iff, Finset.mem_inter, not_and] at hv
    by_cases hiC : i ∈ C.inputs
    · have hiC' : i ∉ C'.inputs := hv hiC
      apply semIndep_of_notMem_vars
      intro hmem
      exact hiC' (C'.trans_vars l hlC' (.inl i) hmem)
    · apply (semIndep_of_notMem_vars ?_).of_semEquiv (hTrans l hl)
      intro hmem
      exact hiC (C.trans_vars l hlC (.inl i) hmem)
  | inr k =>
    simp only [mem_commonVars_iff, Finset.mem_inter, not_and] at hv
    by_cases hkC : k ∈ C.latches
    · have hkC' : k ∉ C'.latches := hv hkC
      apply semIndep_of_notMem_vars
      intro hmem
      exact hkC' (C'.trans_vars l hlC' (.inr k) hmem)
    · apply (semIndep_of_notMem_vars ?_).of_semEquiv (hTrans l hl)
      intro hmem
      exact hkC (C.trans_vars l hlC (.inr k) hmem)

/-- Lemma `lem:konly_f` (`main.tex:1299-1309`): under the transition condition of restricted
simulation, `f'_l` for `l ∈ L ∩ L'` semantically depends only on common variables
`(I ∩ I') ∪ (L ∩ L')`. (Literal `main.tex:1303-1304` writes "latches in `L ∩ L'`" omitting
common inputs `I ∩ I'`; the proof at `main.tex:1307-1308` and `lem:fext` require common variables
`(I ∩ I') ∪ (L ∩ L')`.) -/
theorem trans_dependsOn_common {C C' : Circuit ι κ}
    (hTrans : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.trans l) (C'.trans l))
    {l : κ} (hl : l ∈ C.latches ∩ C'.latches) :
    DependsOn (fun σ => eval σ (C'.trans l)) (commonVars C C') :=
  dependsOn_of_forall_semIndep (fun _ hv => trans_semIndep_of_transEquiv hTrans hl hv)

/-- Lemma `lem:fext` (`main.tex:1310-1346`): if `u` and `u'` agree on all common variables and
`v` is a successor of `u` in `C`, then there exists a successor `v'` of `u'` in `C'` agreeing with
`v` on all common variables `(I ∩ I') ∪ (L ∩ L')`. -/
theorem step_extension_of_transEquiv {C C' : Circuit ι κ}
    (hTrans : ∀ l ∈ C.latches ∩ C'.latches, SemEquiv (C.trans l) (C'.trans l))
    {u u' v : ι ⊕ κ → Bool}
    (hAgreeIn : ∀ i ∈ C.inputs ∩ C'.inputs, u' (.inl i) = u (.inl i))
    (hAgreeL : ∀ l ∈ C.latches ∩ C'.latches, u' (.inr l) = u (.inr l))
    (hStep : C.IsStep u v) :
    ∃ v' : ι ⊕ κ → Bool,
      C'.IsStep u' v' ∧
      (∀ i ∈ C.inputs ∩ C'.inputs, v' (.inl i) = v (.inl i)) ∧
      (∀ l ∈ C.latches ∩ C'.latches, v' (.inr l) = v (.inr l)) := by
  let v' : ι ⊕ κ → Bool := fun
    | .inl i => v (.inl i)
    | .inr l => eval u' (C'.trans l)
  refine ⟨v', Circuit.isStep_iff.mpr (fun _ _ => rfl), fun _ _ => rfl, ?_⟩
  intro l hl
  have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
  have hDep := trans_dependsOn_common hTrans hl
  have hEq : eval u' (C'.trans l) = eval u (C'.trans l) := by
    apply hDep
    intro x hx
    cases x with
    | inl i => exact hAgreeIn i hx
    | inr k => exact hAgreeL k hx
  rw [show v' (.inr l) = eval u' (C'.trans l) from rfl, hEq, ← (hTrans l hl).eval_eq u,
    hStep.apply hlC]

/-- Theorem `thm:safety` (`main.tex:670-676`, `1348-1370`): if `C'` is stratified, simulates `C`
under restricted simulation, and is safe, then `C` is safe. -/
theorem safe_of_restrictedSim {C C' : Circuit ι κ} (hC' : C'.Stratified)
    (hSim : RestrictedSim C' C) (hSafe : C'.IsSafe) : C.IsSafe := by
  rw [Circuit.isSafe_iff]
  intro k s hReset hUnroll
  have hTrace : ∀ m : ℕ, (hm : m ≤ k) →
      ∃ s' : Fin (m + 1) → (ι ⊕ κ → Bool),
        C'.IsResetState (s' 0) ∧
        C'.Unrolling m s' ∧
        (∀ i ∈ C.inputs ∩ C'.inputs,
          s' (Fin.last m) (.inl i) = s ⟨m, Nat.lt_succ_of_le hm⟩ (.inl i)) ∧
        (∀ l ∈ C.latches ∩ C'.latches,
          s' (Fin.last m) (.inr l) = s ⟨m, Nat.lt_succ_of_le hm⟩ (.inr l)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨s0', hR0', hIn0, hL0⟩ :=
        reset_extension_of_resetEquiv hC' hSim.reset_equiv hReset
      refine ⟨fun _ => s0', hR0', Circuit.unrolling_iff.mpr (fun i => Fin.elim0 i), hIn0, hL0⟩
    | succ m ih =>
      intro hm
      obtain ⟨s', hR', hU', hIn, hL⟩ := ih (Nat.le_of_succ_le hm)
      have hStepC : C.IsStep (s ⟨m, by omega⟩) (s ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
        hUnroll.step ⟨m, hm⟩
      obtain ⟨v', hStep', hIn', hL'⟩ :=
        step_extension_of_transEquiv hSim.trans_equiv hIn hL hStepC
      let s'' : Fin (m + 2) → (ι ⊕ κ → Bool) := Fin.snoc s' v'
      refine ⟨s'', ?_, Circuit.unrolling_iff.mpr ?_, ?_, ?_⟩
      · simpa [s'', Fin.snoc_zero] using hR'
      · intro i
        by_cases hi : i.1 < m
        · have h1 : s'' i.castSucc = s' ⟨i.1, by omega⟩ := by
            simp only [s'', Fin.snoc_castSucc]
          have h2 : s'' i.succ = s' ⟨i.1 + 1, by omega⟩ := by
            have : i.succ = (⟨i.1 + 1, by omega⟩ : Fin (m + 1)).castSucc := by
              ext; simp
            rw [this]
            simp only [s'', Fin.snoc_castSucc]
          rw [h1, h2]
          exact hU'.step ⟨i.1, hi⟩
        · have him : i = Fin.last m := Fin.ext (by simp; omega)
          subst him
          have h1 : s'' (Fin.last m).castSucc = s' (Fin.last m) := by
            simp only [s'', Fin.snoc_castSucc]
          have h2 : s'' (Fin.last m).succ = v' := by
            simp only [s'', Fin.succ_last, Fin.snoc_last]
          rw [h1, h2]
          exact hStep'
      · simpa [s'', Fin.snoc_last] using hIn'
      · simpa [s'', Fin.snoc_last] using hL'
  obtain ⟨s', hR', hU', hIn, hL⟩ := hTrace k (le_refl k)
  have hP' : eval (s' (Fin.last k)) C'.prop = true := hSafe.apply hR' hU'
  let τ : ι ⊕ κ → Bool := fun
    | .inl i => if i ∈ C.inputs then s (Fin.last k) (.inl i) else s' (Fin.last k) (.inl i)
    | .inr l => if l ∈ C.latches then s (Fin.last k) (.inr l) else s' (Fin.last k) (.inr l)
  have hτP' : eval τ C'.prop = eval (s' (Fin.last k)) C'.prop := by
    apply eval_congr
    intro v hv
    have hvC' := C'.prop_vars v hv
    cases v with
    | inl i =>
      dsimp only [τ]
      split_ifs with hiC
      · exact (hIn i (Finset.mem_inter.mpr ⟨hiC, hvC'⟩)).symm
      · rfl
    | inr l =>
      dsimp only [τ]
      split_ifs with hlC
      · exact (hL l (Finset.mem_inter.mpr ⟨hlC, hvC'⟩)).symm
      · rfl
  have hτP : eval τ C.prop = eval (s (Fin.last k)) C.prop := by
    apply eval_congr
    intro v hv
    have hvC := C.prop_vars v hv
    cases v with
    | inl i => simp [τ, hvC]
    | inr l => simp [τ, hvC]
  rw [← hτP]
  exact hSim.prop_imp.eval_eq_true τ (by rw [hτP', hP'])

/-! ### Witness circuits and comparison with stratified simulation -/

/-- Witness circuit (`def:wit`, `main.tex:686-693`): a stratified circuit `W` simulating `C`
under restricted simulation whose property `W.prop` is an inductive invariant in `W`. -/
structure IsWitnessCircuit (W C : Circuit ι κ) : Prop where
  /-- `W` has stratified reset functions. -/
  stratified : W.Stratified
  /-- `W` simulates `C` under restricted simulation. -/
  sim : RestrictedSim W C
  /-- `W.prop` is an inductive invariant in `W`. -/
  inductiveInv : W.InductiveInvariant W.prop

/-- Any circuit admitting a witness circuit is safe (immediate corollary of `thm:safety`). -/
theorem safe_of_isWitnessCircuit {W C : Circuit ι κ} (hW : IsWitnessCircuit W C) : C.IsSafe :=
  safe_of_restrictedSim hW.stratified hW.sim
    (hW.inductiveInv.isSafe (SemEquiv.refl W.prop).toSemImp)

/-- Stratified simulation relation from Biere et al. 2022 (`main.tex:582-586`, `1215-1221`):
identical input sets `I' = I`, latch inclusion `L ⊆ L'`, reset/transition equivalence on `L`,
and `P' ⇒ P`. -/
structure StratifiedSim (C' C : Circuit ι κ) : Prop where
  /-- Identical input sets `I' = I`. -/
  inputs_eq : C'.inputs = C.inputs
  /-- Latch subset inclusion `L ⊆ L'`. -/
  latches_subset : C.latches ⊆ C'.latches
  /-- Reset equivalence on `L`. -/
  reset_equiv : ∀ l ∈ C.latches, SemEquiv (C.reset l) (C'.reset l)
  /-- Transition equivalence on `L`. -/
  trans_equiv : ∀ l ∈ C.latches, SemEquiv (C.trans l) (C'.trans l)
  /-- Property implication `P' ⇒ P`. -/
  prop_imp : SemImp C'.prop C.prop

/-- Proposition `prop:strat` (`main.tex:1215-1221`): stratified simulation implies restricted
simulation. -/
theorem restrictedSim_of_stratifiedSim {C' C : Circuit ι κ} (h : StratifiedSim C' C) :
    RestrictedSim C' C where
  reset_equiv l hl := h.reset_equiv l (Finset.mem_inter.mp hl).1
  trans_equiv l hl := h.trans_equiv l (Finset.mem_inter.mp hl).1
  prop_imp := h.prop_imp

/-- Stratified $k$-witness circuit in the sense of Biere et al. 2022 (`main.tex:1228-1233`):
a stratified circuit `W` simulating `C` under stratified simulation with an inductive property. -/
structure StratifiedKWitness (W C : Circuit ι κ) : Prop where
  /-- `W` has stratified reset functions. -/
  stratified : W.Stratified
  /-- `W` simulates `C` under stratified simulation. -/
  sim : StratifiedSim W C
  /-- `W.prop` is an inductive invariant in `W`. -/
  inductiveInv : W.InductiveInvariant W.prop

/-- Proposition `prop:kwit` (`main.tex:1228-1233`): every stratified $k$-witness circuit of `C` is
a witness circuit of `C` under Definition `def:wit`. -/
theorem isWitnessCircuit_of_stratifiedKWitness {W C : Circuit ι κ}
    (h : StratifiedKWitness W C) : IsWitnessCircuit W C where
  stratified := h.stratified
  sim := restrictedSim_of_stratifiedSim h.sim
  inductiveInv := h.inductiveInv

/-! ### Rewrite circuits -/

/-- Rewrite circuit (`main.tex:491-494`): `C'` has the same inputs, latches, resets, and
transitions as `C`, and a semantically equivalent safety property `P ≡ P'`. -/
structure IsRewriteCircuit (C' C : Circuit ι κ) : Prop where
  /-- Same input set. -/
  inputs_eq : C'.inputs = C.inputs
  /-- Same latch set. -/
  latches_eq : C'.latches = C.latches
  /-- Identical reset functions on `C.latches`. -/
  reset_eq : ∀ l ∈ C.latches, C'.reset l = C.reset l
  /-- Identical transition functions on `C.latches`. -/
  trans_eq : ∀ l ∈ C.latches, C'.trans l = C.trans l
  /-- Semantically equivalent property `P ≡ P'`. -/
  prop_equiv : SemEquiv C.prop C'.prop

/-- Proposition (`main.tex:742-746`): a witness circuit of a rewrite circuit `C'` is also a
witness circuit of `C`. -/
theorem isWitnessCircuit_of_rewrite {C C' W : Circuit ι κ}
    (hRew : IsRewriteCircuit C' C) (hW : IsWitnessCircuit W C') :
    IsWitnessCircuit W C where
  stratified := hW.stratified
  sim :=
    { reset_equiv := fun l hl => by
        have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
        have hl' : l ∈ C'.latches ∩ W.latches := by
          rw [hRew.latches_eq]
          exact hl
        rw [← hRew.reset_eq l hlC]
        exact hW.sim.reset_equiv l hl'
      trans_equiv := fun l hl => by
        have hlC : l ∈ C.latches := (Finset.mem_inter.mp hl).1
        have hl' : l ∈ C'.latches ∩ W.latches := by
          rw [hRew.latches_eq]
          exact hl
        rw [← hRew.trans_eq l hlC]
        exact hW.sim.trans_equiv l hl'
      prop_imp := hW.sim.prop_imp.trans hRew.prop_equiv.symm.toSemImp }
  inductiveInv := hW.inductiveInv

/-! ### Cone of influence and reduced circuits -/

/-- One closure step of the cone of influence operator (`def:reduced`, `main.tex:520-526`). -/
def Circuit.coiStep (C : Circuit ι κ) (S : Finset (ι ⊕ κ)) : Finset (ι ⊕ κ) :=
  vars C.prop ∪ S ∪ S.biUnion fun
    | .inl _ => ∅
    | .inr l => if l ∈ C.latches then vars (C.reset l) ∪ vars (C.trans l) else ∅

/-- Monotonicity of `coiStep`. -/
theorem Circuit.coiStep_mono (C : Circuit ι κ) {S₁ S₂ : Finset (ι ⊕ κ)} (h : S₁ ⊆ S₂) :
    C.coiStep S₁ ⊆ C.coiStep S₂ := by
  intro v hv
  simp only [Circuit.coiStep, Finset.mem_union, Finset.mem_biUnion] at hv ⊢
  rcases hv with (hp | hs) | ⟨u, hu, hvu⟩
  · exact Or.inl (Or.inl hp)
  · exact Or.inl (Or.inr (h hs))
  · exact Or.inr ⟨u, h hu, hvu⟩

/-- `S ⊆ C.coiStep S`. -/
theorem Circuit.subset_coiStep (C : Circuit ι κ) (S : Finset (ι ⊕ κ)) : S ⊆ C.coiStep S := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_right (vars C.prop) hv)

/-- Cone of influence `coi(P)` of the property `C.prop` (`def:reduced`, `main.tex:520-526`),
computed as the least fixed point of `coiStep` via `C.latches.card + 1` iterations. -/
def Circuit.coi (C : Circuit ι κ) : Finset (ι ⊕ κ) :=
  C.coiStep^[C.latches.card + 1] (vars C.prop)

/-- Monotonicity of `coiStep` iterates in the step count. -/
private theorem coiStep_iter_mono (C : Circuit ι κ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    C.coiStep^[k₁] (vars C.prop) ⊆ C.coiStep^[k₂] (vars C.prop) := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply' C.coiStep m]
    exact ih.trans (C.subset_coiStep _)

/-- Fixed-point property of `Circuit.coi`: `C.coiStep C.coi = C.coi`. -/
theorem Circuit.coiStep_coi (C : Circuit ι κ) : C.coiStep C.coi = C.coi := by
  let Lset : ℕ → Finset κ := fun k =>
    C.latches.filter (fun l => .inr l ∈ C.coiStep^[k] (vars C.prop))
  have hLsub : ∀ k, Lset k ⊆ Lset (k + 1) := by
    intro k l hl
    simp only [Lset, Finset.mem_filter] at hl ⊢
    refine ⟨hl.1, ?_⟩
    rw [Function.iterate_succ_apply' C.coiStep k]
    exact C.subset_coiStep _ hl.2
  have hLcard : ∀ k, (Lset k).card ≤ C.latches.card := fun k =>
    Finset.card_le_card (Finset.filter_subset _ _)
  have hExistsEq : ∃ k ≤ C.latches.card, Lset k = Lset (k + 1) := by
    by_contra hAll
    push Not at hAll
    have hGrow : ∀ m ≤ C.latches.card + 1, m ≤ (Lset m).card := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hne : Lset m ≠ Lset (m + 1) := hAll m (Nat.le_of_succ_le_succ hm)
        have hss : Lset m ⊂ Lset (m + 1) := ssubset_iff_subset_ne.mpr ⟨hLsub m, hne⟩
        have hlt : (Lset m).card < (Lset (m + 1)).card := Finset.card_lt_card hss
        have := ih (Nat.le_of_succ_le hm)
        omega
    have h1 := hGrow (C.latches.card + 1) (le_refl _)
    have h2 := hLcard (C.latches.card + 1)
    omega
  rcases hExistsEq with ⟨k, hk, hEq⟩
  have hStepFix : C.coiStep^[k + 2] (vars C.prop) = C.coiStep^[k + 1] (vars C.prop) := by
    apply Finset.Subset.antisymm _ (by
      rw [Function.iterate_succ_apply' C.coiStep (k + 1)]
      exact C.subset_coiStep _)
    intro v hv
    rw [Function.iterate_succ_apply' C.coiStep (k + 1)] at hv
    simp only [Circuit.coiStep, Finset.mem_union, Finset.mem_biUnion] at hv
    rcases hv with (hp | hs) | ⟨u, hu, hvu⟩
    · rw [Function.iterate_succ_apply' C.coiStep k]
      simp [Circuit.coiStep, hp]
    · exact hs
    · cases u with
      | inl i => simp at hvu
      | inr l =>
        dsimp only at hvu
        split_ifs at hvu with hl
        · have hl1 : l ∈ Lset (k + 1) := Finset.mem_filter.mpr ⟨hl, hu⟩
          have hl0 : l ∈ Lset k := hEq.symm ▸ hl1
          have huk : .inr l ∈ C.coiStep^[k] (vars C.prop) := (Finset.mem_filter.mp hl0).2
          rw [Function.iterate_succ_apply' C.coiStep k]
          simp only [Circuit.coiStep, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨.inr l, huk, by simp [hl, hvu]⟩
        · simp at hvu
  have hFixAbove : ∀ m, k + 1 ≤ m →
      C.coiStep^[m] (vars C.prop) = C.coiStep^[k + 1] (vars C.prop) := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply' C.coiStep m, ih]
      simpa only [Function.iterate_succ_apply' C.coiStep (k + 1)] using hStepFix
  have hN1 : C.coi = C.coiStep^[k + 1] (vars C.prop) := hFixAbove (C.latches.card + 1) (by omega)
  have hN2 : C.coiStep C.coi = C.coiStep^[k + 1] (vars C.prop) := by
    rw [Circuit.coi, ← Function.iterate_succ_apply' C.coiStep (C.latches.card + 1)]
    exact hFixAbove (C.latches.card + 2) (by omega)
  rw [hN2, hN1]

/-- `vars C.prop ⊆ C.coi`. -/
theorem Circuit.vars_prop_subset_coi (C : Circuit ι κ) : vars C.prop ⊆ C.coi :=
  coiStep_iter_mono C (Nat.zero_le _)

/-- For every latch `l ∈ C.latches` in `C.coi`, `vars (C.reset l) ⊆ C.coi`. -/
theorem Circuit.vars_reset_subset_coi (C : Circuit ι κ) {l : κ}
    (hl : l ∈ C.latches) (hcoi : Sum.inr l ∈ C.coi) :
    vars (C.reset l) ⊆ C.coi := by
  intro v hv
  rw [← C.coiStep_coi]
  simp only [Circuit.coiStep, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨.inr l, hcoi, by simp [hl, hv]⟩

/-- For every latch `l ∈ C.latches` in `C.coi`, `vars (C.trans l) ⊆ C.coi`. -/
theorem Circuit.vars_trans_subset_coi (C : Circuit ι κ) {l : κ}
    (hl : l ∈ C.latches) (hcoi : Sum.inr l ∈ C.coi) :
    vars (C.trans l) ⊆ C.coi := by
  intro v hv
  rw [← C.coiStep_coi]
  simp only [Circuit.coiStep, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨.inr l, hcoi, by simp [hl, hv]⟩

/-- Leastness of `C.coi` (`def:reduced`, `main.tex:520-526`): any set containing `vars C.prop`
and closed under `vars (C.reset l)` and `vars (C.trans l)` for latches in it contains `C.coi`. -/
theorem Circuit.coi_subset_of_closed (C : Circuit ι κ) {T : Finset (ι ⊕ κ)}
    (hProp : vars C.prop ⊆ T)
    (hClosed : ∀ l ∈ C.latches, Sum.inr l ∈ T →
      vars (C.reset l) ⊆ T ∧ vars (C.trans l) ⊆ T) :
    C.coi ⊆ T := by
  suffices ∀ k, C.coiStep^[k] (vars C.prop) ⊆ T from this (C.latches.card + 1)
  intro k
  induction k with
  | zero => exact hProp
  | succ k ih =>
    rw [Function.iterate_succ_apply' C.coiStep k]
    intro v hv
    simp only [Circuit.coiStep, Finset.mem_union, Finset.mem_biUnion] at hv
    rcases hv with (hp | hs) | ⟨u, hu, hvu⟩
    · exact hProp hp
    · exact ih hs
    · cases u with
      | inl i => simp at hvu
      | inr l =>
        dsimp only at hvu
        split_ifs at hvu with hl
        · rcases Finset.mem_union.mp hvu with hr | ht
          · exact (hClosed l hl (ih hu)).1 hr
          · exact (hClosed l hl (ih hu)).2 ht
        · simp at hvu

/-- Cone-of-influence reduced circuit (`def:reduced`, `main.tex:500-527`). -/
def Circuit.reducedCircuit (C : Circuit ι κ) : Circuit ι κ where
  inputs := C.inputs.filter (fun i => Sum.inl i ∈ C.coi)
  latches := C.latches.filter (fun l => Sum.inr l ∈ C.coi)
  reset := C.reset
  trans := C.trans
  prop := C.prop
  reset_vars l hl v hv := by
    rcases Finset.mem_filter.mp hl with ⟨hlC, hlcoi⟩
    have hvC := C.reset_vars l hlC v hv
    have hvcoi := C.vars_reset_subset_coi hlC hlcoi hv
    cases v with
    | inl i => exact Finset.mem_filter.mpr ⟨hvC, hvcoi⟩
    | inr k => exact Finset.mem_filter.mpr ⟨hvC, hvcoi⟩
  trans_vars l hl v hv := by
    rcases Finset.mem_filter.mp hl with ⟨hlC, hlcoi⟩
    have hvC := C.trans_vars l hlC v hv
    have hvcoi := C.vars_trans_subset_coi hlC hlcoi hv
    cases v with
    | inl i => exact Finset.mem_filter.mpr ⟨hvC, hvcoi⟩
    | inr k => exact Finset.mem_filter.mpr ⟨hvC, hvcoi⟩
  prop_vars v hv := by
    have hvC := C.prop_vars v hv
    have hvcoi := C.vars_prop_subset_coi hv
    cases v with
    | inl i => exact Finset.mem_filter.mpr ⟨hvC, hvcoi⟩
    | inr k => exact Finset.mem_filter.mpr ⟨hvC, hvcoi⟩

/-- Inputs of `Circuit.reducedCircuit`. -/
@[simp] theorem Circuit.reducedCircuit_inputs (C : Circuit ι κ) :
    C.reducedCircuit.inputs = C.inputs.filter (fun i => Sum.inl i ∈ C.coi) := by rfl

/-- Latches of `Circuit.reducedCircuit`. -/
@[simp] theorem Circuit.reducedCircuit_latches (C : Circuit ι κ) :
    C.reducedCircuit.latches = C.latches.filter (fun l => Sum.inr l ∈ C.coi) := by rfl

/-- Reset functions of `Circuit.reducedCircuit`. -/
@[simp] theorem Circuit.reducedCircuit_reset (C : Circuit ι κ) :
    C.reducedCircuit.reset = C.reset := by rfl

/-- Transition functions of `Circuit.reducedCircuit`. -/
@[simp] theorem Circuit.reducedCircuit_trans (C : Circuit ι κ) :
    C.reducedCircuit.trans = C.trans := by rfl

/-- Property of `Circuit.reducedCircuit`. -/
@[simp] theorem Circuit.reducedCircuit_prop (C : Circuit ι κ) :
    C.reducedCircuit.prop = C.prop := by rfl

/-- COI reduction preserves stratification. -/
theorem Circuit.Stratified.reducedCircuit {C : Circuit ι κ} (hStrat : C.Stratified) :
    C.reducedCircuit.Stratified := by
  rw [Circuit.stratified_iff] at hStrat ⊢
  rcases hStrat with ⟨rank, hRank⟩
  exact ⟨rank, fun l hl => hRank l (Finset.mem_filter.mp hl).1⟩

/-- Theorem `thm:reduced` (`main.tex:726-731`, `1377-1396`, repaired with latch-freshness):
a witness circuit `W` of the COI-reduced circuit `C.reducedCircuit` is also a witness circuit of
`C`, provided `W` does not reuse latches dropped by COI reduction
(`Disjoint (C.latches \ C.reducedCircuit.latches) W.latches`). -/
theorem isWitnessCircuit_of_reduced {C W : Circuit ι κ}
    (hW : IsWitnessCircuit W C.reducedCircuit)
    (hFresh : Disjoint (C.latches \ C.reducedCircuit.latches) W.latches) :
    IsWitnessCircuit W C where
  stratified := hW.stratified
  sim :=
    { reset_equiv := fun l hl => by
        rcases Finset.mem_inter.mp hl with ⟨hlC, hlW⟩
        have hlRed : l ∈ C.reducedCircuit.latches := by
          by_contra hnot
          exact Finset.disjoint_left.mp hFresh (Finset.mem_sdiff.mpr ⟨hlC, hnot⟩) hlW
        exact hW.sim.reset_equiv l (Finset.mem_inter.mpr ⟨hlRed, hlW⟩)
      trans_equiv := fun l hl => by
        rcases Finset.mem_inter.mp hl with ⟨hlC, hlW⟩
        have hlRed : l ∈ C.reducedCircuit.latches := by
          by_contra hnot
          exact Finset.disjoint_left.mp hFresh (Finset.mem_sdiff.mpr ⟨hlC, hnot⟩) hlW
        exact hW.sim.trans_equiv l (Finset.mem_inter.mpr ⟨hlRed, hlW⟩)
      prop_imp := hW.sim.prop_imp }
  inductiveInv := hW.inductiveInv

/-- Alpha-renaming map on latches that moves any latch in `S` into a fresh right-summand copy
while leaving all remaining latches in `Sum.inl`. -/
def freshenLatch (S : Finset κ) (l : κ) : κ ⊕ κ :=
  if l ∈ S then .inr l else .inl l

/-- Evaluation of `freshenLatch S` on `l ∈ S`. -/
theorem freshenLatch_of_mem {S : Finset κ} {l : κ} (hl : l ∈ S) :
    freshenLatch S l = .inr l := by
  simp only [freshenLatch, hl, ↓reduceIte]

/-- Evaluation of `freshenLatch S` on `l ∉ S`. -/
theorem freshenLatch_of_notMem {S : Finset κ} {l : κ} (hl : l ∉ S) :
    freshenLatch S l = .inl l := by
  simp only [freshenLatch, hl, ↓reduceIte]

/-- `freshenLatch S` is injective. -/
theorem freshenLatch_injective (S : Finset κ) :
    Function.Injective (freshenLatch S) := by
  intro l₁ l₂ h
  by_cases h₁ : l₁ ∈ S <;> by_cases h₂ : l₂ ∈ S
  · rw [freshenLatch_of_mem h₁, freshenLatch_of_mem h₂] at h
    exact Sum.inr.inj h
  · rw [freshenLatch_of_mem h₁, freshenLatch_of_notMem h₂] at h
    cases h
  · rw [freshenLatch_of_notMem h₁, freshenLatch_of_mem h₂] at h
    cases h
  · rw [freshenLatch_of_notMem h₁, freshenLatch_of_notMem h₂] at h
    exact Sum.inl.inj h

/-- Alpha-renaming map on latches that moves any latch dropped by COI reduction
(`C.latches \ C.reducedCircuit.latches`) into a fresh right-summand copy while leaving all
remaining latches (in particular, `C.reducedCircuit.latches`) in `Sum.inl`. -/
abbrev coiFreshenLatch (C : Circuit ι κ) : κ → κ ⊕ κ :=
  freshenLatch (C.latches \ C.reducedCircuit.latches)

/-- Up to alpha-renaming colliding dropped latches (`coiFreshenLatch`), Theorem `thm:reduced`
(`main.tex:726-731`) holds unconditionally with no freshness hypothesis: any witness circuit `W`
of `C.reducedCircuit` yields a witness circuit `W.map id (coiFreshenLatch C)` of
`C.map id Sum.inl`. -/
theorem isWitnessCircuit_freshened_of_reduced {C W : Circuit ι κ}
    (hW : IsWitnessCircuit W C.reducedCircuit) :
    IsWitnessCircuit (W.map id (coiFreshenLatch C)) (C.map id Sum.inl) := by
  let C₁ := C.map id (Sum.inl : κ → κ ⊕ κ)
  let W₁ := W.map id (coiFreshenLatch C)
  have hInj : Function.Injective (coiFreshenLatch C) := freshenLatch_injective _
  have hAgreeCommon : ∀ (σ : ι ⊕ (κ ⊕ κ) → Bool),
      ∀ v ∈ commonVars C.reducedCircuit W,
        (σ ∘ Sum.map id (Sum.inl : κ → κ ⊕ κ)) v =
          (σ ∘ Sum.map id (coiFreshenLatch C)) v := by
    intro σ v hv
    cases v with
    | inl i => rfl
    | inr k =>
      have hkRed : k ∈ C.reducedCircuit.latches := (Finset.mem_inter.mp hv).1
      have hkNotDrop : k ∉ C.latches \ C.reducedCircuit.latches := fun hsd =>
        (Finset.mem_sdiff.mp hsd).2 hkRed
      simp only [Function.comp_apply, Sum.map_inr, coiFreshenLatch,
        freshenLatch_of_notMem hkNotDrop]
  refine ⟨hW.stratified.map hInj, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro l₂ hl
    rcases Finset.mem_inter.mp hl with ⟨hlC₁, hlW₁⟩
    rcases Finset.mem_image.mp (by simpa [C₁] using hlC₁) with ⟨l, hlC, rfl⟩
    rcases Finset.mem_image.mp (by simpa [W₁] using hlW₁) with ⟨l', hlW', hEq⟩
    have hl'NotDrop : l' ∉ C.latches \ C.reducedCircuit.latches := by
      intro hsd
      rw [coiFreshenLatch, freshenLatch_of_mem hsd] at hEq
      cases hEq
    have hlEq : l' = l := by
      rw [coiFreshenLatch, freshenLatch_of_notMem hl'NotDrop] at hEq
      exact Sum.inl.inj hEq
    subst l'
    have hlRed : l ∈ C.reducedCircuit.latches := by
      by_contra hnot
      exact hl'NotDrop (Finset.mem_sdiff.mpr ⟨hlC, hnot⟩)
    have hlInter : l ∈ C.reducedCircuit.latches ∩ W.latches :=
      Finset.mem_inter.mpr ⟨hlRed, hlW'⟩
    change SemEquiv (C₁.reset (.inl l)) (W₁.reset (.inl l))
    have hWReset : W₁.reset (.inl l) = W₁.reset (coiFreshenLatch C l) := by
      rw [coiFreshenLatch, freshenLatch_of_notMem hl'NotDrop]
    rw [hWReset, C.map_reset_eq Sum.inl_injective hlC,
      W.map_reset_eq hInj hlW', semEquiv_iff]
    intro σ
    rw [eval_relabel, eval_relabel]
    have hDep : DependsOn (fun τ => eval τ (W.reset l)) (commonVars C.reducedCircuit W) :=
      dependsOn_of_forall_semIndep
        (fun _ hv => reset_semIndep_of_resetEquiv hW.sim.reset_equiv hlInter hv)
    have h1 := (hW.sim.reset_equiv l hlInter).eval_eq (σ ∘ Sum.map id Sum.inl)
    have h2 := hDep (hAgreeCommon σ)
    exact h1.trans h2
  · intro l₂ hl
    rcases Finset.mem_inter.mp hl with ⟨hlC₁, hlW₁⟩
    rcases Finset.mem_image.mp (by simpa [C₁] using hlC₁) with ⟨l, hlC, rfl⟩
    rcases Finset.mem_image.mp (by simpa [W₁] using hlW₁) with ⟨l', hlW', hEq⟩
    have hl'NotDrop : l' ∉ C.latches \ C.reducedCircuit.latches := by
      intro hsd
      rw [coiFreshenLatch, freshenLatch_of_mem hsd] at hEq
      cases hEq
    have hlEq : l' = l := by
      rw [coiFreshenLatch, freshenLatch_of_notMem hl'NotDrop] at hEq
      exact Sum.inl.inj hEq
    subst l'
    have hlRed : l ∈ C.reducedCircuit.latches := by
      by_contra hnot
      exact hl'NotDrop (Finset.mem_sdiff.mpr ⟨hlC, hnot⟩)
    have hlInter : l ∈ C.reducedCircuit.latches ∩ W.latches :=
      Finset.mem_inter.mpr ⟨hlRed, hlW'⟩
    change SemEquiv (C₁.trans (.inl l)) (W₁.trans (.inl l))
    have hWTrans : W₁.trans (.inl l) = W₁.trans (coiFreshenLatch C l) := by
      rw [coiFreshenLatch, freshenLatch_of_notMem hl'NotDrop]
    rw [hWTrans, C.map_trans_eq Sum.inl_injective hlC,
      W.map_trans_eq hInj hlW', semEquiv_iff]
    intro σ
    rw [eval_relabel, eval_relabel]
    have hDep : DependsOn (fun τ => eval τ (W.trans l)) (commonVars C.reducedCircuit W) :=
      trans_dependsOn_common hW.sim.trans_equiv hlInter
    have h1 := (hW.sim.trans_equiv l hlInter).eval_eq (σ ∘ Sum.map id Sum.inl)
    have h2 := hDep (hAgreeCommon σ)
    exact h1.trans h2
  · rw [semImp_iff]
    intro σ hQ
    rw [Circuit.map_prop, eval_relabel] at hQ ⊢
    have hP := hW.sim.prop_imp.eval_eq_true _ hQ
    rw [Circuit.reducedCircuit_prop] at hP
    rw [← hP]
    apply eval_congr
    intro v hv
    cases v with
    | inl i => rfl
    | inr k =>
      have hkC : k ∈ C.latches := C.prop_vars (.inr k) hv
      have hkCoi : Sum.inr k ∈ C.coi := C.vars_prop_subset_coi hv
      have hkRed : k ∈ C.reducedCircuit.latches :=
        Finset.mem_filter.mpr ⟨hkC, hkCoi⟩
      have hkNotDrop : k ∉ C.latches \ C.reducedCircuit.latches := fun hsd =>
        (Finset.mem_sdiff.mp hsd).2 hkRed
      simp only [Function.comp_apply, Sum.map_inr, coiFreshenLatch,
        freshenLatch_of_notMem hkNotDrop]
  · rw [Circuit.inductiveInvariant_iff]
    refine ⟨?_, ?_⟩
    · intro σ hR
      rw [Circuit.isResetState_map_iff hInj] at hR
      rw [Circuit.map_prop, eval_relabel]
      exact hW.inductiveInv.init hR
    · intro σ σ' hQ hStep
      rw [Circuit.isStep_map_iff hInj] at hStep
      rw [Circuit.map_prop, eval_relabel] at hQ ⊢
      exact hW.inductiveInv.step hQ hStep

/-- Unconditional safety corollary of `thm:reduced` (`main.tex:726-731`): any witness circuit of
`C.reducedCircuit` guarantees `C.IsSafe` without a latch-freshness assumption. -/
theorem isSafe_of_witness_reduced {C W : Circuit ι κ}
    (hW : IsWitnessCircuit W C.reducedCircuit) : C.IsSafe :=
  (C.isSafe_map_iff Function.injective_id Sum.inl_injective).mp
    (safe_of_isWitnessCircuit (isWitnessCircuit_freshened_of_reduced hW))

end RestrictedSim

end Papers.arxiv_2405_04297
