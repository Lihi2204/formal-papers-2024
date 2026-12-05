module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.BinaryReduction
public import Papers.arxiv_2410_15110.MixedBinaryReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Binary Reduction Algorithm: Continuous Phase and Binary Projection

This module formalizes the continuous-variable elimination phase of Algorithm 3
(`\label{algo:ReduceMixed}`) and the binary-coordinate projection reduction `cMIRReduceMixed` from
Section 6 (`chapters/mixedbinary.tex`) of `arXiv:2410.15110v2` (Examples 2 and 3 live in
`MixedBinaryExamples.lean`, and end-to-end Algorithm 3 soundness lives in
`MixedBinarySoundness.lean`):

- Algorithm 3 continuous-elimination phase (`ReduceMixedResult`, `contReasonPreds`,
  `reduceMixedContSteps`, `reduceMixedContLoop`, `weakenCont`, `reduceMixedCont`,
  `reduceMixedCont_sound`).
- Binary-coordinate projection and mixed-binary MIR reduction (`restrictVec`,
  `restrictConstraint`, `restrictNodeState`, `extendConstraint`, `cMIRReduceMixed`,
  `cMIRReduceMixed_valid_and_infeasible`).

## Main declarations

- `Papers.«arxiv-2410.15110».ReduceMixedResult`, `Papers.«arxiv-2410.15110».contReasonPreds`,
  `Papers.«arxiv-2410.15110».reduceMixedContLoop`, `Papers.«arxiv-2410.15110».weakenCont`,
  `Papers.«arxiv-2410.15110».reduceMixedCont`, `Papers.«arxiv-2410.15110».reduceMixedCont_sound`.
- `Papers.«arxiv-2410.15110».restrictConstraint`, `Papers.«arxiv-2410.15110».restrictNodeState`,
  `Papers.«arxiv-2410.15110».extendConstraint`, `Papers.«arxiv-2410.15110».cMIRReduceMixed`,
  `Papers.«arxiv-2410.15110».cMIRReduceMixed_valid_and_infeasible`.

## Source correspondence

Compiled source in `chapters/mixedbinary.tex`
(`arXiv:2410.15110v2`):

- `\label{algo:ReduceMixed}` (lines 131–173): `ReduceMixedResult`, `contReasonPreds`,
  `reduceMixedContSteps`, `reduceMixedContLoop`, `weakenCont`, `reduceMixedCont`,
  `reduceMixedCont_sound`, `cMIRReduceMixed`, `cMIRReduceMixed_valid_and_infeasible`.

## Formalization notes

In `chapters/mixedbinary.tex` Algorithm 3 (`\label{algo:ReduceMixed}`, lines 157–170): (1) checking
`nr(C_reason, ρ_{p̃,q̃}) ≠ ∅` only at `ρ_{p̃,q̃}` can exit while a continuous variable from `C_cont`
is relaxable at `ρ_{p̃,q̃}` yet non-relaxable at `ρ_{p̂,q̂}`, repaired by post-loop `weakenCont`;
and (2) selecting `max` over `var(ρ_{p,q}) ∈ nr(C_reason, ρ_{p,q}) ∩ K` without opposite-sign
matching fails on two-sided continuous tightenings, repaired in `contReasonPreds` (see
`Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma sum_ereal_ne_bot {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at hfa ⊢; generalize (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe _ =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe _ => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma term_ne_top_of_sum_ne_top {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hsum : ∑ i ∈ s, f i ≠ ⊤) {j : α} (hj : j ∈ s) : f j ≠ ⊤ := by
  classical
  intro htop; refine hsum ?_; rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun k hk ↦ hnb k (Finset.mem_of_mem_erase hk))

private lemma sum_ereal_toReal_eq {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hnt : ∑ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  have hE : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      (EReal.coe_toReal (term_ne_top_of_sum_ne_top hnb hnt hj) (hnb j hj)).symm
  rw [hE, EReal.toReal_coe]

/-! ### Algorithm 3: MBP Continuous-Variable Elimination (`\label{algo:ReduceMixed}`) -/

/-- Outcome of Algorithm 3 (`\label{algo:ReduceMixed}`, `mixedbinary.tex:154`): either an early
conflict constraint already infeasible in the predecessor state `ρHatPre`, or a reduced reason
constraint. -/
inductive ReduceMixedResult (n : Type*) where
  /-- Early conflict constraint infeasible in `ρHatPre` (`mixedbinary.tex:163-167`). -/
  | earlyConflict (C : LinearConstraint n)
  /-- Reduced reason constraint returned after continuous elimination and binary reduction. -/
  | reducedReason (C : LinearConstraint n)

/-- Underlying `LinearConstraint` carried by a `ReduceMixedResult`. -/
def ReduceMixedResult.constraint {n : Type*} : ReduceMixedResult n → LinearConstraint n
  | .earlyConflict C => C
  | .reducedReason C => C

@[simp] lemma ReduceMixedResult.constraint_earlyConflict {n : Type*} (C : LinearConstraint n) :
    (ReduceMixedResult.earlyConflict C).constraint = C := by rfl

@[simp] lemma ReduceMixedResult.constraint_reducedReason {n : Type*} (C : LinearConstraint n) :
    (ReduceMixedResult.reducedReason C).constraint = C := by rfl

/-- Predecessor states in `states` strictly below `idx` whose bound change propagated a continuous
variable currently non-relaxable for `C` with opposite coefficient sign
(`mixedbinary.tex:159`). -/
noncomputable def contReasonPreds {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (idx : StateIndex) (C : LinearConstraint n) : Finset StateIndex := by
  classical
  exact states.filter fun i ↦ i < idx ∧ ∃ c ∈ nonRelaxableContVars I C ℓG uG (stateOf i),
    (stateOf i).varidx = some c ∧
      ∃ C_cont, (stateOf i).reason = some C_cont ∧ C.a c * C_cont.a c < 0

@[simp] lemma mem_contReasonPreds_iff {n : Type*} [Fintype n] {I : Set n}
    {ℓG uG : n → EReal} {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {idx i : StateIndex} {C : LinearConstraint n} :
    i ∈ contReasonPreds I ℓG uG states stateOf idx C ↔
      i ∈ states ∧ i < idx ∧ ∃ c ∈ nonRelaxableContVars I C ℓG uG (stateOf i),
        (stateOf i).varidx = some c ∧
          ∃ C_cont, (stateOf i).reason = some C_cont ∧ C.a c * C_cont.a c < 0 := by
  classical simp [contReasonPreds]

/-- Bounded fuel recursion implementing the continuous-elimination loop of Algorithm 3
(`mixedbinary.tex:157-168`). -/
noncomputable def reduceMixedContSteps {n : Type*} [Fintype n] (fuel : ℕ) (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idx : StateIndex) (C : LinearConstraint n) : ReduceMixedResult n :=
  match fuel with
  | 0 => .reducedReason C
  | k + 1 =>
    if hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty then
      let S := contReasonPreds I ℓG uG states stateOf idx C
      if hS : S.Nonempty then
        let idx' := S.max' hS
        let c := ((stateOf idx').varidx).getD hnr.choose
        let C_cont := ((stateOf idx').reason).getD C
        let C' := resolve C C_cont c
        @ite _ (IsInfeasible C' ρHatPre) (Classical.propDecidable _) (.earlyConflict C')
          (reduceMixedContSteps k I ℓG uG states stateOf ρHatPre idx' C')
      else .reducedReason C
    else .reducedReason C

@[simp] lemma reduceMixedContSteps_zero {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idx : StateIndex) (C : LinearConstraint n) :
    reduceMixedContSteps 0 I ℓG uG states stateOf ρHatPre idx C = .reducedReason C := by rfl

lemma reduceMixedContSteps_succ {n : Type*} [Fintype n] (k : ℕ) (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idx : StateIndex) (C : LinearConstraint n) :
    reduceMixedContSteps (k + 1) I ℓG uG states stateOf ρHatPre idx C =
      if hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty then
        let S := contReasonPreds I ℓG uG states stateOf idx C
        if hS : S.Nonempty then
          let idx' := S.max' hS
          let c := ((stateOf idx').varidx).getD hnr.choose
          let C_cont := ((stateOf idx').reason).getD C
          let C' := resolve C C_cont c
          @ite _ (IsInfeasible C' ρHatPre) (Classical.propDecidable _) (.earlyConflict C')
            (reduceMixedContSteps k I ℓG uG states stateOf ρHatPre idx' C')
        else .reducedReason C
      else .reducedReason C := by rfl

/-- Continuous-variable elimination `while` loop of Algorithm 3 (`\label{algo:ReduceMixed}`,
`mixedbinary.tex:156-168`), bounded by `states.card` since `idx` strictly decreases in `states`. -/
noncomputable def reduceMixedContLoop {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) :
    ReduceMixedResult n :=
  reduceMixedContSteps states.card I ℓG uG states stateOf ρHatPre idxHat C_reason

lemma reduceMixedContLoop_def {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) :
    reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason =
      reduceMixedContSteps states.card I ℓG uG states stateOf ρHatPre idxHat C_reason := by rfl

/-- Post-loop weakening of all continuous variables (`j ∉ I`) to global bounds `(ℓG, uG)`,
eliminating any residual continuous variable that was relaxable at the loop-exit state. -/
noncomputable def weakenCont {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (C : LinearConstraint n) : LinearConstraint n :=
  weakenSet (@Finset.filter n (· ∉ I) (fun j ↦ Classical.propDecidable (j ∉ I)) Finset.univ)
    ℓG uG C

lemma weakenCont_def {n : Type*} [Fintype n] (I : Set n) [DecidablePred (· ∈ I)]
    (ℓG uG : n → EReal) (C : LinearConstraint n) :
    weakenCont I ℓG uG C = weakenSet (Finset.univ.filter (· ∉ I)) ℓG uG C := by
  simp only [weakenCont]; congr 1; ext j; simp

@[simp] lemma weakenCont_a_of_notMem {n : Type*} [Fintype n] {I : Set n}
    (ℓG uG : n → EReal) (C : LinearConstraint n) {j : n} (hj : j ∉ I) :
    (weakenCont I ℓG uG C).a j = 0 := by
  let _ : DecidablePred (· ∉ I) := fun k ↦ Classical.propDecidable (k ∉ I)
  exact weakenSet_a_of_mem ℓG uG C (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

@[simp] lemma weakenCont_a_of_mem {n : Type*} [Fintype n] {I : Set n}
    (ℓG uG : n → EReal) (C : LinearConstraint n) {j : n} (hj : j ∈ I) :
    (weakenCont I ℓG uG C).a j = C.a j := by
  let _ : DecidablePred (· ∉ I) := fun k ↦ Classical.propDecidable (k ∉ I)
  exact weakenSet_a_of_notMem ℓG uG C fun hm ↦ (Finset.mem_filter.mp hm).2 hj

@[simp] lemma weakenCont_rhs {n : Type*} [Fintype n] (I : Set n) [DecidablePred (· ∈ I)]
    (ℓG uG : n → EReal) (C : LinearConstraint n) :
    (weakenCont I ℓG uG C).rhs =
      C.rhs - ∑ j ∈ Finset.univ.filter (· ∉ I), (termMaxAct (C.a j) (ℓG j) (uG j)).toReal := by
  simp only [weakenCont, weakenSet_rhs]; congr 1
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Continuous-to-binary reduction of Algorithm 3 (`\label{algo:ReduceMixed}`): runs
`reduceMixedContLoop` and, if no early conflict occurs, weakens remaining continuous variables to
`(ℓG, uG)` so the returned constraint is supported purely on `I`. -/
noncomputable def reduceMixedCont {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) :
    ReduceMixedResult n :=
  match reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason with
  | .earlyConflict C' => .earlyConflict C'
  | .reducedReason C' => .reducedReason (weakenCont I ℓG uG C')

lemma reduceMixedCont_def {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) :
    reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason =
      match reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason with
      | .earlyConflict C' => .earlyConflict C'
      | .reducedReason C' => .reducedReason (weakenCont I ℓG uG C') := by rfl

private lemma reduceMixedContSteps_valid_and_termination {n : Type*} [Fintype n]
    {I : Set n} {ℓG uG : n → EReal} {states : Finset StateIndex}
    {stateOf : StateIndex → NodeState n} {ρHatPre : NodeState n} {X : Set (n → ℝ)}
    (hReasons : ∀ i ∈ states, ∀ C_cont, (stateOf i).reason = some C_cont →
      ∀ x ∈ X, C_cont.Satisfies x) :
    ∀ (fuel : ℕ) (idx : StateIndex) (C : LinearConstraint n),
      (states.filter (· < idx)).card ≤ fuel → (∀ x ∈ X, C.Satisfies x) →
      (∀ x ∈ X,
        (reduceMixedContSteps fuel I ℓG uG states stateOf ρHatPre idx C).constraint.Satisfies x) ∧
      (∀ C', reduceMixedContSteps fuel I ℓG uG states stateOf ρHatPre idx C = .earlyConflict C' →
        IsInfeasible C' ρHatPre) ∧
      (∀ C', reduceMixedContSteps fuel I ℓG uG states stateOf ρHatPre idx C = .reducedReason C' →
        ∃ endIdx, nonRelaxableContVars I C' ℓG uG (stateOf endIdx) = ∅ ∨
          contReasonPreds I ℓG uG states stateOf endIdx C' = ∅) := by
  intro fuel; induction fuel with
  | zero =>
    intro idx C hcard hC
    refine ⟨hC, fun C' h ↦ by simp [reduceMixedContSteps_zero] at h, fun C' h ↦ ?_⟩
    rw [reduceMixedContSteps_zero] at h; cases h
    refine ⟨idx, Or.inr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_)⟩
    rcases mem_contReasonPreds_iff.mp hi with ⟨hi_st, hi_lt, _⟩
    have hpos : 0 < (states.filter (· < idx)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_st, hi_lt⟩⟩
    omega
  | succ k ih =>
    intro idx C hcard hC; unfold reduceMixedContSteps
    by_cases hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hnr)]
      let S := contReasonPreds I ℓG uG states stateOf idx C
      by_cases hS : S.Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hS)]
        let idx' := S.max' hS
        let c := ((stateOf idx').varidx).getD hnr.choose
        let C_cont := ((stateOf idx').reason).getD C
        let C' := resolve C C_cont c
        rcases mem_contReasonPreds_iff.mp (Finset.max'_mem S hS) with
          ⟨hidx'_st, hidx'_lt, _, _, _, C_r, hC_r, _⟩
        have hC'_valid : ∀ x ∈ X, C'.Satisfies x := fun x hx ↦ by
          dsimp only [C', C_cont]; rw [hC_r, Option.getD_some]
          exact resolve_satisfies _ (hC x hx) (hReasons idx' hidx'_st C_r hC_r x hx)
        by_cases hinf : IsInfeasible C' ρHatPre
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hinf)]
          exact ⟨hC'_valid, (fun _ h ↦ by cases h; exact hinf), (fun _ h ↦ by cases h)⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hinf)]
          have hsub : states.filter (· < idx') ⊆ states.filter (· < idx) := fun j hj ↦
            Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hj).1, lt_trans (Finset.mem_filter.mp hj).2 hidx'_lt⟩
          have hne : states.filter (· < idx') ≠ states.filter (· < idx) := fun heq ↦ by
            have hmem : idx' ∈ states.filter (· < idx') :=
              heq ▸ Finset.mem_filter.mpr ⟨hidx'_st, hidx'_lt⟩
            exact lt_irrefl idx' (Finset.mem_filter.mp hmem).2
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          exact ih idx' C' (by omega) hC'_valid
      · rw [dite_eq_right_of_eq_false (eq_false hS)]
        exact ⟨hC, (fun _ h ↦ by cases h),
          (fun _ h ↦ by cases h; exact ⟨idx, Or.inr (Finset.not_nonempty_iff_eq_empty.mp hS)⟩)⟩
    · rw [dite_eq_right_of_eq_false (eq_false hnr)]
      exact ⟨hC, (fun _ h ↦ by cases h),
        (fun _ h ↦ by cases h; exact ⟨idx, Or.inl (Finset.not_nonempty_iff_eq_empty.mp hnr)⟩)⟩

/-- Soundness and termination of Algorithm 3's continuous-to-binary reduction
(`\label{algo:ReduceMixed}`, `mixedbinary.tex:147-173`): within at most `states.card` resolutions,
`reduceMixedCont` either returns an early conflict valid on `X` and infeasible in `ρHatPre`, or
(when remaining continuous terms at loop exit have finite `termMaxAct` on global bounds `(ℓG, uG)`)
returns a globally valid constraint `C_bin` supported purely on `I` (`∀ j ∉ I, C_bin.a j = 0`). -/
theorem reduceMixedCont_sound {n : Type*} [Fintype n] {I : Set n} {ℓG uG : n → EReal}
    (hboxG : IsExtendedBox ℓG uG) {states : Finset StateIndex}
    {stateOf : StateIndex → NodeState n} {ρHatPre : NodeState n} {idxHat : StateIndex}
    {C_reason : LinearConstraint n} {X : Set (n → ℝ)} (hX_box : X ⊆ boundBox ℓG uG)
    (hReason0 : ∀ x ∈ X, C_reason.Satisfies x)
    (hReasons : ∀ i ∈ states, ∀ C_cont, (stateOf i).reason = some C_cont →
      ∀ x ∈ X, C_cont.Satisfies x)
    (hTermFin : ∀ C',
      reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason = .reducedReason C' →
        ∀ s ∉ I, termMaxAct (C'.a s) (ℓG s) (uG s) < ⊤) :
    (∀ x ∈ X,
      (reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason).constraint.Satisfies x) ∧
    (∀ C_confl',
      reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason = .earlyConflict C_confl' →
        IsInfeasible C_confl' ρHatPre) ∧
    (∀ C_bin,
      reduceMixedCont I ℓG uG states stateOf ρHatPre idxHat C_reason = .reducedReason C_bin →
        ∀ j ∉ I, C_bin.a j = 0) := by
  let : DecidablePred (· ∈ I) := Classical.decPred _
  rcases reduceMixedContSteps_valid_and_termination (ρHatPre := ρHatPre) (X := X) hReasons
    states.card idxHat C_reason (Finset.card_filter_le _ _) hReason0 with ⟨hvalidL, hearlyL, _⟩
  cases hL : reduceMixedContLoop I ℓG uG states stateOf ρHatPre idxHat C_reason with
  | earlyConflict C' =>
    have h1 := hvalidL; rw [← reduceMixedContLoop_def, hL] at h1
    have h2 := hearlyL C'
      (reduceMixedContLoop_def I ℓG uG states stateOf ρHatPre idxHat C_reason ▸ hL)
    simp only [reduceMixedCont_def, hL]
    exact ⟨h1, fun _ h ↦ by cases h; exact h2, fun _ h ↦ by cases h⟩
  | reducedReason C' =>
    have h1 := hvalidL; rw [← reduceMixedContLoop_def, hL] at h1
    simp only [reduceMixedCont_def, hL, ReduceMixedResult.constraint_reducedReason]
    refine ⟨?_, ?_, ?_⟩
    · rw [weakenCont_def]
      exact fun x hx ↦ dominates_iff.mp (dominates_weakenSet _ hboxG C' fun s hs ↦
        hTermFin C' hL s (Finset.mem_filter.mp hs).2) x (hX_box hx) (h1 x hx)
    · intro _ h; cases h
    · intro _ h j hjI; cases h; exact weakenCont_a_of_notMem ℓG uG C' hjI

/-! ### Projection to binary coordinates and mixed-binary MIR reduction -/

/-- Restrict a variable vector `x : n → ℝ` to the binary-variable index subtype
`{j : n // j ∈ I}`. -/
def restrictVec {n : Type*} (I : Set n) (x : n → ℝ) : {j : n // j ∈ I} → ℝ := fun j ↦ x j.1

/-- Restrict a linear constraint `C : LinearConstraint n` to `{j : n // j ∈ I}`. -/
def restrictConstraint {n : Type*} (I : Set n) (C : LinearConstraint n) :
    LinearConstraint {j : n // j ∈ I} where
  a := fun j ↦ C.a j.1
  rhs := C.rhs

/-- Restrict a node state `ρ : NodeState n` to `{j : n // j ∈ I}`. -/
def restrictNodeState {n : Type*} (I : Set n) (ρ : NodeState n) :
    NodeState {j : n // j ∈ I} where
  ℓ := fun j ↦ ρ.ℓ j.1
  u := fun j ↦ ρ.u j.1

/-- Extend a pure-binary linear constraint `C : LinearConstraint {j : n // j ∈ I}` back to `n` by
setting coefficients outside `I` to `0`. -/
noncomputable def extendConstraint {n : Type*} (I : Set n)
    (C : LinearConstraint {j : n // j ∈ I}) : LinearConstraint n := by
  classical
  exact { a := fun j ↦ if hj : j ∈ I then C.a ⟨j, hj⟩ else 0, rhs := C.rhs }

@[simp] lemma restrictVec_apply {n : Type*} (I : Set n) (x : n → ℝ) (j : {j : n // j ∈ I}) :
    restrictVec I x j = x j.1 := by rfl

@[simp] lemma restrictConstraint_a {n : Type*} (I : Set n) (C : LinearConstraint n)
    (j : {j : n // j ∈ I}) : (restrictConstraint I C).a j = C.a j.1 := by rfl

@[simp] lemma restrictConstraint_rhs {n : Type*} (I : Set n) (C : LinearConstraint n) :
    (restrictConstraint I C).rhs = C.rhs := by rfl

@[simp] lemma restrictNodeState_ℓ {n : Type*} (I : Set n) (ρ : NodeState n)
    (j : {j : n // j ∈ I}) : (restrictNodeState I ρ).ℓ j = ρ.ℓ j.1 := by rfl

@[simp] lemma restrictNodeState_u {n : Type*} (I : Set n) (ρ : NodeState n)
    (j : {j : n // j ∈ I}) : (restrictNodeState I ρ).u j = ρ.u j.1 := by rfl

@[simp] lemma extendConstraint_a_of_mem {n : Type*} (I : Set n)
    (C : LinearConstraint {j : n // j ∈ I}) {j : n} (hj : j ∈ I) :
    (extendConstraint I C).a j = C.a ⟨j, hj⟩ := by
  classical simp [extendConstraint, hj]

@[simp] lemma extendConstraint_a_of_notMem {n : Type*} (I : Set n)
    (C : LinearConstraint {j : n // j ∈ I}) {j : n} (hj : j ∉ I) :
    (extendConstraint I C).a j = 0 := by
  classical simp [extendConstraint, hj]

@[simp] lemma extendConstraint_rhs {n : Type*} (I : Set n)
    (C : LinearConstraint {j : n // j ∈ I}) :
    (extendConstraint I C).rhs = C.rhs := by
  classical simp [extendConstraint]

private lemma sum_subtype_eq_sum_filter {n M : Type*} [Fintype n] [AddCommMonoid M]
    (I : Set n) [DecidablePred (· ∈ I)] [Fintype {j : n // j ∈ I}] (f : n → M) :
    (∑ j : {j : n // j ∈ I}, f j.1) = ∑ j ∈ Finset.univ.filter (· ∈ I), f j := by
  let FI : Finset n := Finset.univ.filter (· ∈ I)
  have heq : ∑ j : {j : n // j ∈ I}, f j.1 = ∑ j : FI, f j.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp [FI])
      (fun j ↦ f j.1) (fun j ↦ f j.1) fun _ ↦ rfl
  rw [heq, Finset.sum_coe_sort FI]

private lemma extendConstraint_dotProduct {n : Type*} [Fintype n] (I : Set n)
    [Fintype {j : n // j ∈ I}] (C : LinearConstraint {j : n // j ∈ I}) (x : n → ℝ) :
    (extendConstraint I C).a ⬝ᵥ x = C.a ⬝ᵥ restrictVec I x := by
  classical
  rw [dotProduct, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  have hnot : ∑ j ∈ Finset.univ.filter (· ∉ I),
      (extendConstraint I C).a j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [extendConstraint_a_of_notMem I C (Finset.mem_filter.mp hj).2]
  have hsub : ∑ j ∈ Finset.univ.filter (· ∈ I), (extendConstraint I C).a j * x j =
      ∑ j : {j : n // j ∈ I}, C.a j * restrictVec I x j := by
    rw [← sum_subtype_eq_sum_filter I fun j ↦ (extendConstraint I C).a j * x j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [extendConstraint_a_of_mem I C j.2, restrictVec_apply]
  rw [hnot, add_zero, hsub]

private lemma dotProduct_eq_restrict {n : Type*} [Fintype n] {I : Set n}
    [Fintype {j : n // j ∈ I}] {C : LinearConstraint n} (hsupp : ∀ j ∉ I, C.a j = 0)
    (x : n → ℝ) :
    C.a ⬝ᵥ x = (restrictConstraint I C).a ⬝ᵥ restrictVec I x := by
  classical
  rw [dotProduct, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  have hnot : ∑ j ∈ Finset.univ.filter (· ∉ I), C.a j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hsupp j (Finset.mem_filter.mp hj).2]
  rw [hnot, add_zero, ← sum_subtype_eq_sum_filter I fun j ↦ C.a j * x j]; rfl

private lemma maxAct_eq_restrict_add_cont {n : Type*} [Fintype n] (I : Set n)
    [DecidablePred (· ∈ I)] [Fintype {j : n // j ∈ I}] (C : LinearConstraint n)
    (ρ : NodeState n) :
    maxAct C ρ = maxAct (restrictConstraint I C) (restrictNodeState I ρ) +
      ∑ j ∈ Finset.univ.filter (· ∉ I), termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) := by
  rw [maxAct_def, maxAct_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
  congr 1
  rw [← sum_subtype_eq_sum_filter I fun j ↦ termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)]; rfl

private lemma resMaxAct_eq_restrict_of_supp {n : Type*} [Fintype n] {I : Set n}
    [Fintype {j : n // j ∈ I}] {C : LinearConstraint n} (hsupp : ∀ j ∉ I, C.a j = 0)
    (ρ : NodeState n) {r : n} (hr : r ∈ I) :
    resMaxAct C ρ r = resMaxAct (restrictConstraint I C) (restrictNodeState I ρ) ⟨r, hr⟩ := by
  classical
  rw [resMaxAct_eq_sum_erase, resMaxAct_eq_sum_erase,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r) (· ∈ I)]
  have hnot : ∑ j ∈ (Finset.univ.erase r).filter (· ∉ I),
      termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hsupp j (Finset.mem_filter.mp hj).2, termMaxAct_zero]
  rw [hnot, add_zero]
  let FI : Finset n := (Finset.univ.erase r).filter (· ∈ I)
  let e : {j : n // j ∈ FI} ≃
      {j : {j : n // j ∈ I} // j ∈ Finset.univ.erase (⟨r, hr⟩ : {j : n // j ∈ I})} :=
    { toFun := fun j ↦
        ⟨⟨j.1, (Finset.mem_filter.mp j.2).2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp j.2).1).1
            (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      invFun := fun j ↦
        ⟨j.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp j.2).1 (Subtype.ext h),
            Finset.mem_univ _⟩, j.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort FI,
    ← Finset.sum_coe_sort (Finset.univ.erase (⟨r, hr⟩ : {j : n // j ∈ I}))]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma abs_cMIRReduceGeneral_a_self {n : Type*} [Fintype n] {C : LinearConstraint n}
    (ρ : NodeState n) {r : n} (har : C.a r ≠ 0) :
    |(cMIRReduceGeneral C ρ r).a r| = 1 := by
  rw [cMIRReduceGeneral_def, ite_eq_right_of_eq_false _ _ (eq_false har)]
  by_cases hrP : r ∈ negCoefVars C <;> simp [hrP, reasoncMIR_a_self]

private lemma propagatesStep_restrict_of_supp {n : Type*} [Fintype n] {I : Set n}
    [Fintype {j : n // j ∈ I}] {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hr : r ∈ I) (hsupp : ∀ j ∉ I, C.a j = 0)
    (hprop : PropagatesStep I C ρPre ρPost r) :
    PropagatesStep Set.univ (restrictConstraint I C)
        (restrictNodeState I ρPre) (restrictNodeState I ρPost) ⟨r, hr⟩ ∧
      (IsTightProp Set.univ (restrictConstraint I C) (restrictNodeState I ρPre) ⟨r, hr⟩ ↔
        IsTightProp I C ρPre r) := by
  classical
  rcases propagatesStep_iff.mp hprop with ⟨hbox1, hbox2, hfeas, hres, hother, hdir⟩
  have hmax_eq : maxAct C ρPre =
      maxAct (restrictConstraint I C) (restrictNodeState I ρPre) := by
    rw [maxAct_eq_restrict_add_cont I C ρPre,
      Finset.sum_eq_zero fun j hj ↦ by rw [hsupp j (Finset.mem_filter.mp hj).2, termMaxAct_zero],
      add_zero]
  have hres_eq := resMaxAct_eq_restrict_of_supp hsupp ρPre hr
  have hpb_eq : propBound (restrictConstraint I C) (restrictNodeState I ρPre) ⟨r, hr⟩ =
      propBound C ρPre r := by
    simp only [propBound_def, restrictConstraint_a, restrictConstraint_rhs, hres_eq]
  have htight_iff :
      IsTightProp Set.univ (restrictConstraint I C) (restrictNodeState I ρPre) ⟨r, hr⟩ ↔
        IsTightProp I C ρPre r := by
    simp only [isTightProp_iff, Set.mem_univ, not_true_eq_false, hr, false_or, hpb_eq]
  refine ⟨propagatesStep_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, htight_iff⟩
  · exact isExtendedBox_iff.mpr fun j ↦ isExtendedBox_iff.mp hbox1 j.1
  · exact isExtendedBox_iff.mpr fun j ↦ isExtendedBox_iff.mp hbox2 j.1
  · rw [isFeasible_iff, restrictConstraint_rhs, ← hmax_eq]; exact isFeasible_iff.mp hfeas
  · rw [← hres_eq]; exact hres
  · intro j hj
    exact hother j.1 fun h ↦ hj (Subtype.ext h)
  · rcases hdir with ⟨ha, hlt, hℓ, hu⟩ | ⟨ha, hlt, hu, hℓ⟩
    · refine Or.inl ⟨ha, ?_, ?_, hu⟩
      · simpa [deducedLower_of_mem _ _ (Set.mem_univ _), deducedLower_of_mem _ _ hr, hpb_eq]
          using hlt
      · simpa [deducedLower_of_mem _ _ (Set.mem_univ _), deducedLower_of_mem _ _ hr, hpb_eq]
          using hℓ
    · refine Or.inr ⟨ha, ?_, ?_, hℓ⟩
      · simpa [deducedUpper_of_mem _ _ (Set.mem_univ _), deducedUpper_of_mem _ _ hr, hpb_eq]
          using hlt
      · simpa [deducedUpper_of_mem _ _ (Set.mem_univ _), deducedUpper_of_mem _ _ hr, hpb_eq]
          using hu

/-- Mixed-binary complemented MIR reduction: given a binary-supported constraint `C_bin`
(`∀ j ∉ I, C_bin.a j = 0`) propagating binary coordinate `r ∈ I`, applies `cMIRReduceGeneral` on
`{j : n // j ∈ I}` and zero-extends the resulting reduced constraint back to `n`. -/
noncomputable def cMIRReduceMixed {n : Type*} [Fintype n] (I : Set n)
    (C_bin : LinearConstraint n) (ρPre : NodeState n) (r : n) : LinearConstraint n := by
  classical
  exact if hr : r ∈ I then
    extendConstraint I
      (cMIRReduceGeneral (restrictConstraint I C_bin) (restrictNodeState I ρPre) ⟨r, hr⟩)
  else C_bin

@[simp] lemma cMIRReduceMixed_a_of_notMem {n : Type*} [Fintype n] {I : Set n}
    (C_bin : LinearConstraint n) (ρPre : NodeState n) {r : n} (hr : r ∈ I) {j : n}
    (hj : j ∉ I) : (cMIRReduceMixed I C_bin ρPre r).a j = 0 := by
  classical
  simp only [cMIRReduceMixed, hr, ↓reduceDIte]
  exact extendConstraint_a_of_notMem I _ hj

/-- Validity and resolution-infeasibility preservation for `cMIRReduceMixed` (`mixedbinary.tex`,
Algorithm 3 binary phase): if `C_bin` is supported purely on `I` and propagates binary coordinate
`r ∈ I` non-tightly from `{0, 1}` binary bounds in `ρPre` to `ρPost`, then `cMIRReduceMixed`
remains supported on `I`, preserves all solutions binary on `I`, and resolves any conflict
constraint `Cconfl` (including constraints with arbitrary nonzero continuous coefficients) feasible
in `ρPre` and infeasible in `ρPost` into a constraint infeasible in `ρPre`. -/
theorem cMIRReduceMixed_valid_and_infeasible {n : Type*} [Fintype n] {I : Set n}
    {C_bin : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hr : r ∈ I) (hsupp : ∀ j ∉ I, C_bin.a j = 0)
    (hbdsI : ∀ j ∈ I, (ρPre.ℓ j = 0 ∨ ρPre.ℓ j = 1) ∧ (ρPre.u j = 0 ∨ ρPre.u j = 1))
    (hprop : PropagatesStep I C_bin ρPre ρPost r)
    (hntight : ¬ IsTightProp I C_bin ρPre r) :
    (∀ j ∉ I, (cMIRReduceMixed I C_bin ρPre r).a j = 0) ∧
    (∀ x : n → ℝ, (∀ j ∈ I, IsBinary (x j)) → C_bin.Satisfies x →
      (cMIRReduceMixed I C_bin ρPre r).Satisfies x) ∧
    ∀ {Cconfl : LinearConstraint n}, IsFeasible Cconfl ρPre → IsInfeasible Cconfl ρPost →
      IsInfeasible (resolve Cconfl (cMIRReduceMixed I C_bin ρPre r) r) ρPre := by
  classical
  have hsub := propagatesStep_restrict_of_supp hr hsupp hprop
  have hpropI := hsub.1
  have hntightI :
      ¬ IsTightProp Set.univ (restrictConstraint I C_bin) (restrictNodeState I ρPre) ⟨r, hr⟩ :=
    fun h ↦ hntight (hsub.2.mp h)
  have hbds_sub : ∀ j : {j : n // j ∈ I},
      ((restrictNodeState I ρPre).ℓ j = 0 ∨ (restrictNodeState I ρPre).ℓ j = 1) ∧
      ((restrictNodeState I ρPre).u j = 0 ∨ (restrictNodeState I ρPre).u j = 1) :=
    fun j ↦ hbdsI j.1 j.2
  have hcMIR_I := cMIRReduceGeneral_valid_and_infeasible hbds_sub hpropI hntightI
  let C_red_I :=
    cMIRReduceGeneral (restrictConstraint I C_bin) (restrictNodeState I ρPre) ⟨r, hr⟩
  have hdef_mixed : cMIRReduceMixed I C_bin ρPre r = extendConstraint I C_red_I := by
    simp only [cMIRReduceMixed, hr, ↓reduceDIte, C_red_I]
  refine ⟨fun j hj ↦ cMIRReduceMixed_a_of_notMem C_bin ρPre hr hj, ?_, ?_⟩
  · intro x hx_bin hsat
    rw [hdef_mixed, LinearConstraint.satisfies_iff, extendConstraint_dotProduct,
      extendConstraint_rhs]
    have hy_bin : IsBinaryVec (restrictVec I x) :=
      isBinaryVec_iff.mpr fun j ↦ hx_bin j.1 j.2
    have hy_sat : (restrictConstraint I C_bin).Satisfies (restrictVec I x) := by
      rw [LinearConstraint.satisfies_iff, restrictConstraint_rhs, ← dotProduct_eq_restrict hsupp x]
      exact LinearConstraint.satisfies_iff.mp hsat
    exact LinearConstraint.satisfies_iff.mp (hcMIR_I.1 (restrictVec I x) hy_bin hy_sat)
  · intro Cconfl hfeas hinf
    rcases propagatesStep_iff.mp hprop with ⟨hboxPre, hboxPost, _, _, hother, hdir⟩
    have har0 : (restrictConstraint I C_bin).a ⟨r, hr⟩ ≠ 0 := by
      rw [restrictConstraint_a]
      rcases hdir with ⟨hp, _⟩ | ⟨hn, _⟩
      · exact ne_of_gt hp
      · exact ne_of_lt hn
    have habs_self : |C_red_I.a ⟨r, hr⟩| = 1 :=
      abs_cMIRReduceGeneral_a_self (restrictNodeState I ρPre) har0
    have hcont_eq :
        ∑ j ∈ Finset.univ.filter (· ∉ I), termMaxAct (Cconfl.a j) (ρPost.ℓ j) (ρPost.u j) =
        ∑ j ∈ Finset.univ.filter (· ∉ I), termMaxAct (Cconfl.a j) (ρPre.ℓ j) (ρPre.u j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjr : j ≠ r := fun heq ↦ (Finset.mem_filter.mp hj).2 (heq ▸ hr)
        rcases hother j hjr with ⟨hℓ, hu⟩; rw [hℓ, hu]
    let R_E : EReal :=
      ∑ j ∈ Finset.univ.filter (· ∉ I),
        termMaxAct (Cconfl.a j) (ρPre.ℓ j) (ρPre.u j)
    have hR_nb : R_E ≠ ⊥ := sum_ereal_ne_bot _ fun j _ ↦ by
      rcases isExtendedBox_iff.mp hboxPre j with ⟨hlu, hl, hu⟩
      exact termMaxAct_ne_bot _ hlu hl hu
    have hmaxI_post_nb : maxAct (restrictConstraint I Cconfl) (restrictNodeState I ρPost) ≠ ⊥ := by
      rw [maxAct_def]
      exact sum_ereal_ne_bot _ fun j _ ↦ by
        rcases isExtendedBox_iff.mp hboxPost j.1 with ⟨hlu, hl, hu⟩
        exact termMaxAct_ne_bot _ hlu hl hu
    have hmax_post_eq : maxAct Cconfl ρPost =
        maxAct (restrictConstraint I Cconfl) (restrictNodeState I ρPost) + R_E := by
      rw [maxAct_eq_restrict_add_cont I Cconfl ρPost, hcont_eq]
    have hR_nt : R_E ≠ ⊤ := fun htop ↦ by
      have hmax_top : maxAct Cconfl ρPost = ⊤ := by
        rw [hmax_post_eq, htop, EReal.add_top_of_ne_bot hmaxI_post_nb]
      exact not_top_lt (hmax_top ▸ isInfeasible_iff.mp hinf)
    let R_cont : ℝ := R_E.toReal
    have hR_coe : (R_cont : EReal) = R_E := EReal.coe_toReal hR_nt hR_nb
    let D_I : LinearConstraint {j : n // j ∈ I} :=
      { a := (restrictConstraint I Cconfl).a, rhs := Cconfl.rhs - R_cont }
    have hD_max_eq : ∀ ρ : NodeState {j : n // j ∈ I},
        maxAct D_I ρ = maxAct (restrictConstraint I Cconfl) ρ := fun ρ ↦ by
      simp only [maxAct_def, D_I]
    have hmaxI_pre_nb : maxAct D_I (restrictNodeState I ρPre) ≠ ⊥ := by
      rw [maxAct_def]
      exact sum_ereal_ne_bot _ fun j _ ↦ by
        rcases isExtendedBox_iff.mp hboxPre j.1 with ⟨hlu, hl, hu⟩
        exact termMaxAct_ne_bot _ hlu hl hu
    have hD_feas : IsFeasible D_I (restrictNodeState I ρPre) := by
      rw [isFeasible_iff]
      have hmax_pre : ((Cconfl.rhs : ℝ) : EReal) ≤
          maxAct D_I (restrictNodeState I ρPre) + (R_cont : EReal) := by
        rw [hD_max_eq, hR_coe, ← maxAct_eq_restrict_add_cont I Cconfl ρPre]
        exact isFeasible_iff.mp hfeas
      cases hM : maxAct D_I (restrictNodeState I ρPre) using EReal.rec with
      | bot => exact False.elim (hmaxI_pre_nb hM)
      | top => exact le_top
      | coe m =>
        rw [hM, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmax_pre
        exact EReal.coe_le_coe_iff.mpr (by dsimp [D_I]; linarith)
    have hD_inf : IsInfeasible D_I (restrictNodeState I ρPost) := by
      rw [isInfeasible_iff]
      have hmax_post : maxAct D_I (restrictNodeState I ρPost) + (R_cont : EReal) <
          ((Cconfl.rhs : ℝ) : EReal) := by
        rw [hD_max_eq, hR_coe, ← hmax_post_eq]
        exact isInfeasible_iff.mp hinf
      cases hM : maxAct D_I (restrictNodeState I ρPost) using EReal.rec with
      | bot => exact False.elim (hmaxI_post_nb ((hD_max_eq _).symm.trans hM))
      | top =>
        rw [hM, EReal.top_add_of_ne_bot (EReal.coe_ne_bot R_cont)] at hmax_post
        exact False.elim (not_top_lt hmax_post)
      | coe m =>
        rw [hM, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hmax_post
        exact EReal.coe_lt_coe_iff.mpr (by dsimp [D_I]; linarith)
    have hresI_inf : IsInfeasible (resolve D_I C_red_I ⟨r, hr⟩) (restrictNodeState I ρPre) :=
      hcMIR_I.2 hD_feas hD_inf
    let C_res := resolve Cconfl (cMIRReduceMixed I C_bin ρPre r) r
    have hres_a_abs : |(cMIRReduceMixed I C_bin ρPre r).a r| = 1 := by
      rw [hdef_mixed, extendConstraint_a_of_mem I C_red_I hr]; exact habs_self
    have hres_restr_a : (restrictConstraint I C_res).a = (resolve D_I C_red_I ⟨r, hr⟩).a := by
      ext j
      simp only [C_res, restrictConstraint_a, resolve_a, habs_self, D_I,
        hdef_mixed, extendConstraint_a_of_mem I C_red_I hr,
        extendConstraint_a_of_mem I C_red_I j.2]
    have hres_cont : ∀ j ∉ I, C_res.a j = Cconfl.a j := fun j hj ↦ by
      simp only [C_res, resolve_a, hres_a_abs, one_mul,
        cMIRReduceMixed_a_of_notMem C_bin ρPre hr hj, mul_zero, add_zero]
    have hmax_res : maxAct C_res ρPre =
        maxAct (resolve D_I C_red_I ⟨r, hr⟩) (restrictNodeState I ρPre) + (R_cont : EReal) := by
      rw [maxAct_eq_restrict_add_cont I C_res ρPre,
        show maxAct (restrictConstraint I C_res) (restrictNodeState I ρPre) =
          maxAct (resolve D_I C_red_I ⟨r, hr⟩) (restrictNodeState I ρPre) by
          simp only [maxAct_def, hres_restr_a], hR_coe]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hres_cont j (Finset.mem_filter.mp hj).2]
    rw [isInfeasible_iff, hmax_res]
    have hlt_I := isInfeasible_iff.mp hresI_inf
    cases hMI : maxAct (resolve D_I C_red_I ⟨r, hr⟩) (restrictNodeState I ρPre) using EReal.rec with
    | bot =>
      rw [EReal.bot_add]; exact EReal.bot_lt_coe _
    | top =>
      rw [hMI] at hlt_I; exact False.elim (not_top_lt hlt_I)
    | coe m =>
      rw [hMI, EReal.coe_lt_coe_iff] at hlt_I
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      have hrhs_eq : C_res.rhs = (resolve D_I C_red_I ⟨r, hr⟩).rhs + R_cont := by
        simp only [C_res, resolve_rhs, restrictConstraint_a, habs_self, one_mul, hdef_mixed,
          extendConstraint_a_of_mem I C_red_I hr, extendConstraint_rhs, D_I]
        ring
      linarith

end Papers.arxiv_2410_15110
