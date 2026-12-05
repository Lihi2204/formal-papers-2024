module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Abate, Mirco Giacobbe, Yannik
   Schnitzer, "Bisimulation Learning", arXiv:2405.15723, https://arxiv.org/abs/2405.15723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Set.Basic

import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Basic

/-!
# Transition Systems, Quotients, and Stutter-Insensitive Bisimulations

This module formalizes Section 3 (Definitions 1–6 and Lemmas 1–2) of Abate, Giacobbe, and
Schnitzer, *Bisimulation Learning* (`arXiv:2405.15723`, `main.tex`).

## Main definitions

- `TransitionSystem`: Non-blocking state transition system `(S, I, T)` (Definition 1, `def:ts`),
  together with determinism, infinite and finite trajectories, and a bridge `toLTS` to `Cslib.LTS`.
- `LabelledTransitionSystem`: Transition system equipped with atomic propositions `AP` and a
  labelling function `label : S → Set AP` (Definition 1, `def:ts`).
- `TransitionSystem.IsDivergent` and `TransitionSystem.IsDivergenceSensitive`: Divergence of a
  state within an equivalence class and divergence-sensitivity of a partition (Definition 3).
- `TransitionSystem.quotient` and `LabelledTransitionSystem.quotient`: Quotient transition system
  `M/≃` over `Quotient r` (Definitions 4–5, `def:quotient`).
- `LabelledTransitionSystem.IsStutterInsensitiveBisimulation`: Stutter-insensitive bisimulation
  (Definition 6, `def:stuttBisim`).
- `LabelledTransitionSystem.IsStrongBisimulation`: Strong bisimulation on labelled transition
  systems, bridged to `Cslib.LTS.IsHomBisimulation`.

## Main results

- `isDeterministic_quotient_of_stutterInsensitiveBisimulation`: Every stutter-insensitive
  bisimulation on a deterministic labelled transition system admits a deterministic quotient
  (Lemma 1, `lem:detQuo`).
- `isDivergenceSensitive_of_stutterInsensitiveBisimulation`: Every stutter-insensitive
  bisimulation on a deterministic labelled transition system is divergence-sensitive
  (Lemma 2, `lem:stuttdiv`).
-/

public section

namespace Papers.arxiv_2405_15723

universe u v

/-- A non-blocking transition system `(S, I, T)` consisting of an initial region `init ⊆ S`
and a non-blocking transition function `trans : S → Set S` with `(trans s).Nonempty` for every
`s : S` (Definition 1, `def:ts`). -/
@[ext]
structure TransitionSystem (S : Type u) where
  /-- Initial region `I ⊆ S`. -/
  init : Set S
  /-- Transition function `T : S → 2^S \ {∅}`. -/
  trans : S → Set S
  /-- Every state has at least one successor. -/
  nonblocking : ∀ s : S, (trans s).Nonempty

/-- A labelled transition system extends a transition system with a labelling (observation)
function `label : S → Set AP` over a type of atomic propositions `AP`
(Definition 1, `def:ts`). -/
@[ext]
structure LabelledTransitionSystem (S : Type u) (AP : Type v) extends TransitionSystem S where
  /-- Labelling function `⟦·⟧ : S → 2^AP`. -/
  label : S → Set AP

namespace TransitionSystem

variable {S : Type u}

/-- The unlabelled `Cslib.LTS` view of a transition system, encoding `s' ∈ M.trans s` as a
`Unit`-labelled transition. -/
def toLTS (M : TransitionSystem S) : Cslib.LTS S Unit where
  Tr s _ s' := s' ∈ M.trans s

@[simp]
theorem toLTS_tr_iff (M : TransitionSystem S) (s s' : S) (u : Unit) :
    M.toLTS.Tr s u s' ↔ s' ∈ M.trans s :=
  Iff.rfl

/-- A transition system is deterministic if `|T(s)| = 1` for every state `s`, i.e. every state
has a unique successor (Definition 1, `def:ts`). -/
def IsDeterministic (M : TransitionSystem S) : Prop :=
  ∀ s : S, ∃! s' : S, s' ∈ M.trans s

/-- Characterization of `IsDeterministic` as unique successors. -/
theorem isDeterministic_iff (M : TransitionSystem S) :
    M.IsDeterministic ↔ ∀ s : S, ∃! s' : S, s' ∈ M.trans s :=
  Iff.rfl

/-- Equivalently, a non-blocking transition system is deterministic iff every successor set is a
subsingleton. -/
theorem isDeterministic_iff_subsingleton (M : TransitionSystem S) :
    M.IsDeterministic ↔ ∀ s : S, (M.trans s).Subsingleton := by
  constructor
  · intro hdet s s₁ hs₁ s₂ hs₂
    obtain ⟨t, _, ht⟩ := hdet s
    exact (ht s₁ hs₁).trans (ht s₂ hs₂).symm
  · intro hsub s
    obtain ⟨t, ht⟩ := M.nonblocking s
    exact ⟨t, ht, fun s' hs' ↦ hsub s hs' ht⟩

/-- Determinism of a transition system coincides with `Cslib.LTS.Deterministic` on `M.toLTS`. -/
theorem isDeterministic_iff_toLTS_deterministic (M : TransitionSystem S) :
    M.IsDeterministic ↔ M.toLTS.Deterministic := by
  rw [isDeterministic_iff_subsingleton, Cslib.LTS.deterministic_iff_subsingleton_image]
  constructor
  · intro h s _ s₁ hs₁ s₂ hs₂
    exact h s hs₁ hs₂
  · intro h s s₁ hs₁ s₂ hs₂
    exact h s () hs₁ hs₂

/-- For a deterministic transition system, the unique successor of a state `s`. -/
noncomputable def nextState (M : TransitionSystem S) (hdet : M.IsDeterministic) (s : S) : S :=
  (hdet s).choose

/-- `M.nextState hdet s` belongs to `M.trans s`. -/
theorem nextState_mem (M : TransitionSystem S) (hdet : M.IsDeterministic) (s : S) :
    M.nextState hdet s ∈ M.trans s :=
  (hdet s).choose_spec.1

/-- For a deterministic transition system, `s' ∈ M.trans s` iff `s' = M.nextState hdet s`. -/
theorem mem_trans_iff_eq_nextState (M : TransitionSystem S) (hdet : M.IsDeterministic)
    {s s' : S} : s' ∈ M.trans s ↔ s' = M.nextState hdet s := by
  constructor
  · intro hs'
    exact (hdet s).choose_spec.2 s' hs'
  · rintro rfl
    exact M.nextState_mem hdet s

/-- For a deterministic transition system, `M.trans s = {M.nextState hdet s}`. -/
theorem trans_eq_singleton (M : TransitionSystem S) (hdet : M.IsDeterministic) (s : S) :
    M.trans s = {M.nextState hdet s} := by
  ext s'
  exact M.mem_trans_iff_eq_nextState hdet

/-- Characterization of `nextState`: if `s' ∈ M.trans s`, then `M.nextState hdet s = s'`. -/
theorem nextState_eq_of_mem (M : TransitionSystem S) (hdet : M.IsDeterministic)
    {s s' : S} (hs' : s' ∈ M.trans s) : M.nextState hdet s = s' :=
  ((M.mem_trans_iff_eq_nextState hdet).mp hs').symm

/-- An infinite trajectory `τ = s_0, s_1, s_2, ...` of `M` satisfies `τ (i + 1) ∈ M.trans (τ i)`
for every `i : ℕ` (Definition 1, `def:ts`). -/
def IsTrajectory (M : TransitionSystem S) (τ : ℕ → S) : Prop :=
  ∀ i : ℕ, τ (i + 1) ∈ M.trans (τ i)

/-- Characterization of infinite trajectories. -/
theorem isTrajectory_iff (M : TransitionSystem S) (τ : ℕ → S) :
    M.IsTrajectory τ ↔ ∀ i : ℕ, τ (i + 1) ∈ M.trans (τ i) :=
  Iff.rfl

/-- Step projection of an infinite trajectory. -/
theorem IsTrajectory.step {M : TransitionSystem S} {τ : ℕ → S} (hτ : M.IsTrajectory τ) (i : ℕ) :
    τ (i + 1) ∈ M.trans (τ i) :=
  hτ i

/-- Infinite trajectories correspond directly to `Cslib.LTS.OmegaExecution` on `M.toLTS`. -/
theorem isTrajectory_iff_omegaExecution (M : TransitionSystem S) (τ : ℕ → S) :
    M.IsTrajectory τ ↔ M.toLTS.OmegaExecution ⟨τ⟩ ⟨fun _ ↦ ()⟩ :=
  Iff.rfl

/-- Shifting an infinite trajectory by `k` steps yields an infinite trajectory. -/
theorem IsTrajectory.shift {M : TransitionSystem S} {τ : ℕ → S} (hτ : M.IsTrajectory τ) (k : ℕ) :
    M.IsTrajectory (fun i ↦ τ (i + k)) := by
  intro i
  have hi := hτ (i + k)
  simpa [Nat.add_right_comm] using hi

/-- An infinite trajectory is initialised if `τ 0 ∈ M.init` (Definition 1, `def:ts`). -/
def IsInitTrajectory (M : TransitionSystem S) (τ : ℕ → S) : Prop :=
  τ 0 ∈ M.init ∧ M.IsTrajectory τ

/-- Characterization of initialised infinite trajectories. -/
theorem isInitTrajectory_iff (M : TransitionSystem S) (τ : ℕ → S) :
    M.IsInitTrajectory τ ↔ τ 0 ∈ M.init ∧ M.IsTrajectory τ :=
  Iff.rfl

/-- Initial-state projection of an initialised trajectory. -/
theorem IsInitTrajectory.mem_init {M : TransitionSystem S} {τ : ℕ → S}
    (hτ : M.IsInitTrajectory τ) : τ 0 ∈ M.init :=
  hτ.1

/-- Underlying trajectory projection of an initialised trajectory. -/
theorem IsInitTrajectory.isTrajectory {M : TransitionSystem S} {τ : ℕ → S}
    (hτ : M.IsInitTrajectory τ) : M.IsTrajectory τ :=
  hτ.2

/-- A finite trajectory `t_0, t_1, ..., t_k` of length `k + 1` satisfies
`τ (i + 1) ∈ M.trans (τ i)` for every `i < k` (Definition 1, `def:ts`). -/
def IsFiniteTrajectory (M : TransitionSystem S) {k : ℕ} (τ : Fin (k + 1) → S) : Prop :=
  ∀ i : Fin k, τ i.succ ∈ M.trans (τ i.castSucc)

/-- Characterization of finite trajectories. -/
theorem isFiniteTrajectory_iff (M : TransitionSystem S) {k : ℕ} (τ : Fin (k + 1) → S) :
    M.IsFiniteTrajectory τ ↔ ∀ i : Fin k, τ i.succ ∈ M.trans (τ i.castSucc) :=
  Iff.rfl

/-- Step projection of a finite trajectory. -/
theorem IsFiniteTrajectory.step {M : TransitionSystem S} {k : ℕ} {τ : Fin (k + 1) → S}
    (hτ : M.IsFiniteTrajectory τ) (i : Fin k) : τ i.succ ∈ M.trans (τ i.castSucc) :=
  hτ i

/-- Every state in a non-blocking transition system admits an infinite trajectory starting
from it. -/
theorem exists_trajectory_from (M : TransitionSystem S) (s : S) :
    ∃ τ : ℕ → S, τ 0 = s ∧ M.IsTrajectory τ := by
  let step : S → S := fun x ↦ (M.nonblocking x).choose
  refine ⟨fun i ↦ step^[i] s, rfl, fun i ↦ ?_⟩
  change step^[i + 1] s ∈ M.trans (step^[i] s)
  rw [Function.iterate_succ_apply']
  exact (M.nonblocking (step^[i] s)).choose_spec

/-- The unique infinite trajectory starting at `s` in a deterministic transition system. -/
noncomputable def detTrajectory (M : TransitionSystem S) (hdet : M.IsDeterministic)
    (s : S) (i : ℕ) : S :=
  (M.nextState hdet)^[i] s

@[simp]
theorem detTrajectory_zero (M : TransitionSystem S) (hdet : M.IsDeterministic) (s : S) :
    M.detTrajectory hdet s 0 = s := by
  unfold detTrajectory
  rfl

@[simp]
theorem detTrajectory_succ (M : TransitionSystem S) (hdet : M.IsDeterministic) (s : S) (i : ℕ) :
    M.detTrajectory hdet s (i + 1) = M.nextState hdet (M.detTrajectory hdet s i) :=
  Function.iterate_succ_apply' _ _ _

/-- The deterministic trajectory from `s` satisfies `detTrajectory (i + 1) = detTrajectory`
starting from `nextState s`. -/
theorem detTrajectory_succ_eq_from_next (M : TransitionSystem S) (hdet : M.IsDeterministic)
    (s : S) (i : ℕ) :
    M.detTrajectory hdet s (i + 1) = M.detTrajectory hdet (M.nextState hdet s) i :=
  Function.iterate_succ_apply _ _ _

/-- `detTrajectory` is a valid infinite trajectory. -/
theorem detTrajectory_isTrajectory (M : TransitionSystem S) (hdet : M.IsDeterministic) (s : S) :
    M.IsTrajectory (M.detTrajectory hdet s) := by
  intro i
  rw [detTrajectory_succ]
  exact M.nextState_mem hdet _

/-- In a deterministic transition system, every infinite trajectory is uniquely determined by its
starting state. -/
theorem eq_detTrajectory_of_isTrajectory {M : TransitionSystem S} (hdet : M.IsDeterministic)
    {τ : ℕ → S} (hτ : M.IsTrajectory τ) :
    τ = M.detTrajectory hdet (τ 0) := by
  funext i
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [detTrajectory_succ, ← ih]
    exact (M.mem_trans_iff_eq_nextState hdet).mp (hτ n)

/-- In a deterministic transition system, every finite trajectory agrees with `detTrajectory`
on its domain. -/
theorem eq_detTrajectory_of_isFiniteTrajectory {M : TransitionSystem S} (hdet : M.IsDeterministic)
    {k : ℕ} {τ : Fin (k + 1) → S} (hτ : M.IsFiniteTrajectory τ) (i : Fin (k + 1)) :
    τ i = M.detTrajectory hdet (τ 0) i.val := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt_succ hn
    have hstep := hτ ⟨m, hm⟩
    have heq := (M.mem_trans_iff_eq_nextState hdet).mp hstep
    rw [detTrajectory_succ]
    change τ ⟨m + 1, hn⟩ = M.nextState hdet (M.detTrajectory hdet (τ 0) m)
    rw [← ih (Nat.lt_of_succ_lt hn)]
    exact heq

/-- Prepending a state `u` with `τ 0 ∈ M.trans u` to a finite trajectory yields a finite
trajectory one step longer. -/
def consFiniteTrajectory {k : ℕ} (u : S) (τ : Fin (k + 1) → S) : Fin (k + 2) → S :=
  Fin.cons u τ

theorem isFiniteTrajectory_cons {M : TransitionSystem S} {k : ℕ} {u : S}
    {τ : Fin (k + 1) → S} (hu : τ 0 ∈ M.trans u) (hτ : M.IsFiniteTrajectory τ) :
    M.IsFiniteTrajectory (consFiniteTrajectory u τ) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa [consFiniteTrajectory] using hu
  · intro j
    simpa [consFiniteTrajectory] using hτ j

/-- The equivalence class in `S` represented by an element `R : Quotient r` (Definition 2). -/
def equivClass (r : Setoid S) (R : Quotient r) : Set S :=
  {s : S | Quotient.mk r s = R}

@[simp]
theorem mem_equivClass_iff (r : Setoid S) (R : Quotient r) (s : S) :
    s ∈ equivClass r R ↔ Quotient.mk r s = R :=
  Iff.rfl

/-- Every equivalence class in `Quotient r` is nonempty. -/
theorem equivClass_nonempty (r : Setoid S) (R : Quotient r) : (equivClass r R).Nonempty := by
  induction R using Quotient.ind with
  | _ s => exact ⟨s, rfl⟩

/-- Distinct quotient elements represent disjoint equivalence classes. -/
theorem equivClass_injective (r : Setoid S) : Function.Injective (equivClass r) := by
  intro R Q hRQ
  obtain ⟨s, hs⟩ := equivClass_nonempty r R
  have hsQ : s ∈ equivClass r Q := hRQ ▸ hs
  exact hs.symm.trans hsQ

/-- A state `s` is `r`-divergent if there exists an infinite trajectory starting at `s` that
remains in the equivalence class of `s` forever (Definition 3). -/
def IsDivergent (M : TransitionSystem S) (r : Setoid S) (s : S) : Prop :=
  ∃ τ : ℕ → S, τ 0 = s ∧ M.IsTrajectory τ ∧ ∀ i : ℕ, r (τ i) s

/-- Characterization of `r`-divergence. -/
theorem isDivergent_iff (M : TransitionSystem S) (r : Setoid S) (s : S) :
    M.IsDivergent r s ↔ ∃ τ : ℕ → S, τ 0 = s ∧ M.IsTrajectory τ ∧ ∀ i : ℕ, r (τ i) s :=
  Iff.rfl

/-- A partition `r` is divergence-sensitive if `r`-equivalent states share `r`-divergence
(Definition 3). -/
def IsDivergenceSensitive (M : TransitionSystem S) (r : Setoid S) : Prop :=
  ∀ ⦃s t : S⦄, r s t → M.IsDivergent r s → M.IsDivergent r t

/-- Characterization of divergence-sensitivity. -/
theorem isDivergenceSensitive_iff (M : TransitionSystem S) (r : Setoid S) :
    M.IsDivergenceSensitive r ↔ ∀ ⦃s t : S⦄, r s t → M.IsDivergent r s → M.IsDivergent r t :=
  Iff.rfl

/-- Apply divergence-sensitivity to equivalent states. -/
theorem IsDivergenceSensitive.of_rel {M : TransitionSystem S} {r : Setoid S}
    (hdiv : M.IsDivergenceSensitive r) {s t : S} (hst : r s t) (hs : M.IsDivergent r s) :
    M.IsDivergent r t :=
  hdiv hst hs

/-- Characterization of `r`-divergence for deterministic transition systems: `s` is `r`-divergent
iff its unique trajectory `detTrajectory` stays in the equivalence class of `s`. -/
theorem isDivergent_iff_detTrajectory {M : TransitionSystem S} (hdet : M.IsDeterministic)
    (r : Setoid S) (s : S) :
    M.IsDivergent r s ↔ ∀ i : ℕ, r (M.detTrajectory hdet s i) s := by
  constructor
  · rintro ⟨τ, h0, hτ, hstay⟩ i
    have heq := M.eq_detTrajectory_of_isTrajectory hdet hτ
    rw [h0] at heq
    rw [← heq]
    exact hstay i
  · intro hstay
    exact ⟨M.detTrajectory hdet s, rfl, M.detTrajectory_isTrajectory hdet s, hstay⟩

/-- The quotient transition relation `T/≃` of Definition 4 (`def:quotient`):
1. For `R ≠ Q`, `Q ∈ T/≃(R)` iff some `s ∈ R` has a successor in `Q`.
2. `R ∈ T/≃(R)` iff some `s ∈ R` is `r`-divergent. -/
def quotientTrans (M : TransitionSystem S) (r : Setoid S) (R : Quotient r) : Set (Quotient r) :=
  {Q : Quotient r |
    (R ≠ Q ∧ ∃ s : S, Quotient.mk r s = R ∧ ∃ s' ∈ M.trans s, Quotient.mk r s' = Q) ∨
    (R = Q ∧ ∃ s : S, Quotient.mk r s = R ∧ M.IsDivergent r s)}

/-- Membership characterization for off-diagonal quotient transitions (Definition 4, clause 1). -/
theorem mem_quotientTrans_of_ne {M : TransitionSystem S} {r : Setoid S} {R Q : Quotient r}
    (hne : R ≠ Q) :
    Q ∈ M.quotientTrans r R ↔
      ∃ s : S, Quotient.mk r s = R ∧ ∃ s' ∈ M.trans s, Quotient.mk r s' = Q := by
  constructor
  · rintro (⟨_, h⟩ | ⟨heq, _⟩)
    · exact h
    · exact absurd heq hne
  · intro h
    exact Or.inl ⟨hne, h⟩

/-- Membership characterization for self-loop quotient transitions (Definition 4, clause 2). -/
theorem mem_quotientTrans_self_iff {M : TransitionSystem S} {r : Setoid S} (R : Quotient r) :
    R ∈ M.quotientTrans r R ↔ ∃ s : S, Quotient.mk r s = R ∧ M.IsDivergent r s := by
  constructor
  · rintro (⟨hne, _⟩ | ⟨_, h⟩)
    · exact absurd rfl hne
    · exact h
  · intro h
    exact Or.inr ⟨rfl, h⟩

/-- For every partition `r` on a non-blocking transition system `M`, the quotient transition
relation `quotientTrans M r` is automatically non-blocking. -/
theorem quotientTrans_nonblocking (M : TransitionSystem S) (r : Setoid S) (R : Quotient r) :
    (M.quotientTrans r R).Nonempty := by
  classical
  by_cases hexit : ∃ s : S, Quotient.mk r s = R ∧ ∃ s' ∈ M.trans s, Quotient.mk r s' ≠ R
  · rcases hexit with ⟨s, hs, s', hs', hne⟩
    exact ⟨Quotient.mk r s', Or.inl ⟨hne.symm, s, hs, s', hs', rfl⟩⟩
  · push Not at hexit
    obtain ⟨s₀, hs₀⟩ := equivClass_nonempty r R
    have hclosed : ∀ s : S, Quotient.mk r s = R → ∀ s' ∈ M.trans s, Quotient.mk r s' = R :=
      fun s hs s' hs' ↦ hexit s hs s' hs'
    obtain ⟨τ, h0, hτ⟩ := M.exists_trajectory_from s₀
    have hstay_R : ∀ i : ℕ, Quotient.mk r (τ i) = R := by
      intro i
      induction i with
      | zero => simpa [h0] using hs₀
      | succ n ih => exact hclosed (τ n) ih (τ (n + 1)) (hτ n)
    have hdiv : M.IsDivergent r s₀ := by
      refine ⟨τ, h0, hτ, fun i ↦ ?_⟩
      exact Quotient.exact ((hstay_R i).trans hs₀.symm)
    exact ⟨R, Or.inr ⟨rfl, s₀, hs₀, hdiv⟩⟩

/-- The quotient transition system `M/≃` under a partition `r` (Definition 4, `def:quotient`). -/
def quotient (M : TransitionSystem S) (r : Setoid S) : TransitionSystem (Quotient r) where
  init := {R : Quotient r | ∃ s ∈ M.init, Quotient.mk r s = R}
  trans := M.quotientTrans r
  nonblocking := M.quotientTrans_nonblocking r

/-- Membership in the quotient initial region: `R ∈ I/≃` iff `R ∩ I ≠ ∅`
(Definition 4, `def:quotient`). -/
theorem mem_quotient_init_iff (M : TransitionSystem S) (r : Setoid S) (R : Quotient r) :
    R ∈ (M.quotient r).init ↔ (equivClass r R ∩ M.init).Nonempty := by
  constructor
  · rintro ⟨s, hsI, hsR⟩
    exact ⟨s, hsR, hsI⟩
  · rintro ⟨s, hsR, hsI⟩
    exact ⟨s, hsI, hsR⟩

/-- Off-diagonal quotient transition membership on `M.quotient r`. -/
theorem mem_quotient_trans_of_ne (M : TransitionSystem S) (r : Setoid S) {R Q : Quotient r}
    (hne : R ≠ Q) :
    Q ∈ (M.quotient r).trans R ↔
      ∃ s : S, Quotient.mk r s = R ∧ ∃ s' ∈ M.trans s, Quotient.mk r s' = Q :=
  M.mem_quotientTrans_of_ne hne

/-- Self-loop quotient transition membership on `M.quotient r`. -/
theorem mem_quotient_trans_self_iff (M : TransitionSystem S) (r : Setoid S) (R : Quotient r) :
    R ∈ (M.quotient r).trans R ↔ ∃ s : S, Quotient.mk r s = R ∧ M.IsDivergent r s :=
  M.mem_quotientTrans_self_iff R

/-- General quotient transition membership characterization (Definition 4). -/
theorem mem_quotient_trans_iff (M : TransitionSystem S) (r : Setoid S) (R Q : Quotient r) :
    Q ∈ (M.quotient r).trans R ↔
      (R ≠ Q ∧ ∃ s : S, Quotient.mk r s = R ∧ ∃ s' ∈ M.trans s, Quotient.mk r s' = Q) ∨
      (R = Q ∧ ∃ s : S, Quotient.mk r s = R ∧ M.IsDivergent r s) :=
  Iff.rfl

/-- Initial-region membership characterization for `M.quotient r`. -/
theorem mem_quotient_init_iff_exists (M : TransitionSystem S) (r : Setoid S) (R : Quotient r) :
    R ∈ (M.quotient r).init ↔ ∃ s ∈ M.init, Quotient.mk r s = R :=
  Iff.rfl

/-- Constructor lemma for `consFiniteTrajectory` at index `0`. -/
@[simp]
theorem consFiniteTrajectory_zero {k : ℕ} (u : S) (τ : Fin (k + 1) → S) :
    consFiniteTrajectory u τ 0 = u := by
  unfold consFiniteTrajectory
  rfl

/-- Constructor lemma for `consFiniteTrajectory` at successor indices. -/
@[simp]
theorem consFiniteTrajectory_succ {k : ℕ} (u : S) (τ : Fin (k + 1) → S) (i : Fin (k + 1)) :
    consFiniteTrajectory u τ i.succ = τ i := by
  simp [consFiniteTrajectory]

end TransitionSystem

namespace LabelledTransitionSystem

variable {S : Type u} {AP : Type v}

/-- A partition `r` is label-preserving if `r`-equivalent states have identical observations
(Definition 5). -/
def IsLabelPreserving (M : LabelledTransitionSystem S AP) (r : Setoid S) : Prop :=
  ∀ ⦃s t : S⦄, r s t → M.label s = M.label t

/-- Characterization of label-preserving partitions. -/
theorem isLabelPreserving_iff (M : LabelledTransitionSystem S AP) (r : Setoid S) :
    M.IsLabelPreserving r ↔ ∀ ⦃s t : S⦄, r s t → M.label s = M.label t :=
  Iff.rfl

/-- Apply a label-preserving partition to equivalent states. -/
theorem IsLabelPreserving.eq {M : LabelledTransitionSystem S AP} {r : Setoid S}
    (hlp : M.IsLabelPreserving r) {s t : S} (hst : r s t) : M.label s = M.label t :=
  hlp hst

/-- The quotient labelled transition system `M/≃` under a label-preserving partition `r`
(Definitions 4–5). -/
def quotient (M : LabelledTransitionSystem S AP) (r : Setoid S)
    (hlp : M.IsLabelPreserving r) : LabelledTransitionSystem (Quotient r) AP where
  toTransitionSystem := M.toTransitionSystem.quotient r
  label := Quotient.lift M.label (fun _ _ h ↦ hlp h)

@[simp]
theorem quotient_label_mk (M : LabelledTransitionSystem S AP) (r : Setoid S)
    (hlp : M.IsLabelPreserving r) (s : S) :
    (M.quotient r hlp).label (Quotient.mk r s) = M.label s := by
  unfold quotient
  rfl

@[simp]
theorem quotient_toTransitionSystem (M : LabelledTransitionSystem S AP) (r : Setoid S)
    (hlp : M.IsLabelPreserving r) :
    (M.quotient r hlp).toTransitionSystem = M.toTransitionSystem.quotient r := by
  unfold quotient
  rfl

/-- A label-preserving partition `r` is a stutter-insensitive bisimulation if whenever `r s t`
and `s' ∈ M.trans s` with `¬ r s s'`, there exists a finite trajectory `t_0, ..., t_k` starting at
`t_0 = t`, staying equivalent to `s` for all `i < k`, and ending at `t_k` equivalent to `s'`
(Definition 6, `def:stuttBisim`). -/
def IsStutterInsensitiveBisimulation (M : LabelledTransitionSystem S AP) (r : Setoid S) : Prop :=
  M.IsLabelPreserving r ∧
    ∀ ⦃s s' t : S⦄, r s t → s' ∈ M.trans s → ¬ r s s' →
      ∃ (k : ℕ) (τ : Fin (k + 1) → S),
        M.IsFiniteTrajectory τ ∧
        τ 0 = t ∧
        (∀ i : Fin k, r (τ i.castSucc) s) ∧
        r (τ ⟨k, Nat.lt_succ_self k⟩) s'

/-- Characterization of stutter-insensitive bisimulations. -/
theorem isStutterInsensitiveBisimulation_iff (M : LabelledTransitionSystem S AP) (r : Setoid S) :
    M.IsStutterInsensitiveBisimulation r ↔
      M.IsLabelPreserving r ∧
        ∀ ⦃s s' t : S⦄, r s t → s' ∈ M.trans s → ¬ r s s' →
          ∃ (k : ℕ) (τ : Fin (k + 1) → S),
            M.IsFiniteTrajectory τ ∧
            τ 0 = t ∧
            (∀ i : Fin k, r (τ i.castSucc) s) ∧
            r (τ ⟨k, Nat.lt_succ_self k⟩) s' :=
  Iff.rfl

/-- A stutter-insensitive bisimulation is label-preserving. -/
theorem IsStutterInsensitiveBisimulation.isLabelPreserving
    {M : LabelledTransitionSystem S AP} {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) : M.IsLabelPreserving r :=
  hbis.1

/-- Strong bisimulation on a labelled transition system: a label-preserving partition whose
transitions are matched in a single step, coinciding with `Cslib.LTS.IsHomBisimulation` on
`M.toLTS` (Remark 3). -/
def IsStrongBisimulation (M : LabelledTransitionSystem S AP) (r : Setoid S) : Prop :=
  M.IsLabelPreserving r ∧ M.toLTS.IsHomBisimulation (fun s t ↦ r s t)

/-- On a deterministic labelled transition system, a partition is a strong bisimulation iff it
is label-preserving and `nextState` preserves equivalence. -/
theorem isStrongBisimulation_iff_nextState {M : LabelledTransitionSystem S AP}
    (hdet : M.IsDeterministic) (r : Setoid S) :
    M.IsStrongBisimulation r ↔
      M.IsLabelPreserving r ∧
        ∀ ⦃s t : S⦄, r s t → r (M.nextState hdet s) (M.nextState hdet t) := by
  constructor
  · rintro ⟨hlp, hbis⟩
    refine ⟨hlp, fun s t hst ↦ ?_⟩
    obtain ⟨t', ht', hr'⟩ := (hbis hst ()).1 (M.nextState hdet s) (M.nextState_mem hdet s)
    rwa [← M.nextState_eq_of_mem hdet ht'] at hr'
  · rintro ⟨hlp, hstep⟩
    refine ⟨hlp, fun s t hst _ ↦ ⟨?_, ?_⟩⟩
    · intro s' hs'
      have hs'eq := (M.mem_trans_iff_eq_nextState hdet).mp hs'
      refine ⟨M.nextState hdet t, M.nextState_mem hdet t, ?_⟩
      simpa [hs'eq] using hstep hst
    · intro t' ht'
      have ht'eq := (M.mem_trans_iff_eq_nextState hdet).mp ht'
      refine ⟨M.nextState hdet s, M.nextState_mem hdet s, ?_⟩
      simpa [ht'eq] using hstep hst

/-- Every strong bisimulation is a stutter-insensitive bisimulation (Remark 3). -/
theorem IsStrongBisimulation.isStutterInsensitiveBisimulation
    {M : LabelledTransitionSystem S AP} {r : Setoid S}
    (hstrong : M.IsStrongBisimulation r) : M.IsStutterInsensitiveBisimulation r := by
  refine ⟨hstrong.1, fun s s' t hst hs' _ ↦ ?_⟩
  obtain ⟨t', ht', hr'⟩ := (hstrong.2 hst ()).1 s' hs'
  let τ : Fin 2 → S := fun i ↦ if i.val = 0 then t else t'
  refine ⟨1, τ, ?_, rfl, ?_, ?_⟩
  · intro ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact ht'
  · intro ⟨i, hi⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact r.symm hst
  · exact r.symm hr'

/-- Helper: in a deterministic system with a stutter-insensitive bisimulation `r`, if a state
`s` exits its class to `s'`, then the deterministic trajectory of any equivalent state `t`
reaches a first exit step landing in the equivalence class of `s'`. -/
private theorem exists_exit_of_stutterInsensitiveBisimulation
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic) {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) {s s' t : S}
    (hst : r s t) (hs' : s' ∈ M.trans s) (hne : ¬ r s s') :
    ∃ k : ℕ, 0 < k ∧
      (∀ i < k, r (M.detTrajectory hdet t i) s) ∧
      r (M.detTrajectory hdet t k) s' := by
  obtain ⟨k, τ, hτ, h0, hstay, hend⟩ := hbis.2 hst hs' hne
  have hagree : ∀ i : Fin (k + 1), τ i = M.detTrajectory hdet t i.val := by
    intro i
    have h := M.eq_detTrajectory_of_isFiniteTrajectory hdet hτ i
    rwa [h0] at h
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exfalso
      have h0eq : τ ⟨0, Nat.lt_succ_self 0⟩ = t := h0
      rw [h0eq] at hend
      exact hne (r.trans hst hend)
    · exact hpos
  refine ⟨k, hkpos, fun i hi ↦ ?_, ?_⟩
  · have hstep := hstay ⟨i, hi⟩
    have ha := hagree ⟨i, Nat.lt_succ_of_lt hi⟩
    simpa [ha] using hstep
  · have ha := hagree ⟨k, Nat.lt_succ_self k⟩
    simpa [ha] using hend

/-- **Lemma 2** (`lem:stuttdiv`, `main.tex:397-405`): Every stutter-insensitive bisimulation on a
deterministic labelled transition system is divergence-sensitive. -/
theorem isDivergenceSensitive_of_stutterInsensitiveBisimulation
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic) {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) :
    M.IsDivergenceSensitive r := by
  classical
  intro s t hst hsdiv
  rw [M.isDivergent_iff_detTrajectory hdet] at hsdiv ⊢
  by_contra hnot
  push Not at hnot
  let m : ℕ := Nat.find hnot
  have hm_spec : ¬ r (M.detTrajectory hdet t m) t := Nat.find_spec hnot
  have hm_min : ∀ i < m, r (M.detTrajectory hdet t i) t := by
    intro i hi
    by_contra hni
    exact Nat.find_min hnot hi hni
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · exfalso
      apply hm_spec
      rw [hm0, M.detTrajectory_zero]
    · exact hpos
  let n : ℕ := m - 1
  have hn_lt : n < m := Nat.sub_lt hm_pos Nat.one_pos
  have hn_succ : n + 1 = m := Nat.sub_add_cancel hm_pos
  let u : S := M.detTrajectory hdet t n
  let u' : S := M.detTrajectory hdet t m
  have hu_t : r u t := hm_min n hn_lt
  have hu_s : r u s := r.trans hu_t (r.symm hst)
  have hu'_mem : u' ∈ M.trans u := by
    change M.detTrajectory hdet t m ∈ M.trans (M.detTrajectory hdet t n)
    rw [← hn_succ, M.detTrajectory_succ]
    exact M.nextState_mem hdet _
  have hu'_ne : ¬ r u u' := by
    intro h
    exact hm_spec (r.trans (r.symm h) hu_t)
  obtain ⟨k, _, _, hend⟩ :=
    exists_exit_of_stutterInsensitiveBisimulation hdet hbis hu_s hu'_mem hu'_ne
  have hs_stay : r (M.detTrajectory hdet s k) s := hsdiv k
  have hs_u : r s u := r.symm hu_s
  exact hu'_ne (r.trans (r.symm hs_u) (r.trans (r.symm hs_stay) hend))

/-- **Lemma 1** (`lem:detQuo`, `main.tex:368-374`): Every stutter-insensitive bisimulation on a
deterministic labelled transition system admits a deterministic quotient. -/
theorem isDeterministic_quotient_of_stutterInsensitiveBisimulation
    {M : LabelledTransitionSystem S AP} (hdet : M.IsDeterministic) {r : Setoid S}
    (hbis : M.IsStutterInsensitiveBisimulation r) :
    (M.quotient r hbis.isLabelPreserving).IsDeterministic := by
  rw [TransitionSystem.isDeterministic_iff_subsingleton]
  intro R Q hQ V hV
  change Q ∈ M.toTransitionSystem.quotientTrans r R at hQ
  change V ∈ M.toTransitionSystem.quotientTrans r R at hV
  rcases hQ with ⟨hRQ, s, hsR, s', hs'mem, hs'Q⟩ | ⟨rfl, s, hsR, hsdiv⟩
  · rcases hV with ⟨hRV, t, htR, t', ht'mem, ht'V⟩ | ⟨rfl, t, htR, htdiv⟩
    · -- Both `Q` and `V` are off-diagonal exits from `R`.
      have hst : r s t := Quotient.exact (hsR.trans htR.symm)
      have hsne : ¬ r s s' := fun h ↦ hRQ (hsR.symm.trans ((Quotient.sound h).trans hs'Q))
      have htne : ¬ r t t' := fun h ↦ hRV (htR.symm.trans ((Quotient.sound h).trans ht'V))
      obtain ⟨k, hkpos, hstay, hend⟩ :=
        exists_exit_of_stutterInsensitiveBisimulation hdet hbis hst hs'mem hsne
      have ht1 : M.detTrajectory hdet t 1 = t' := by
        rw [M.detTrajectory_succ, M.detTrajectory_zero]
        exact M.nextState_eq_of_mem hdet ht'mem
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hkpos) with hlt | heq
      · exfalso
        have h1stay : r (M.detTrajectory hdet t 1) s := hstay 1 hlt
        rw [ht1] at h1stay
        exact htne (r.trans (r.symm hst) (r.symm h1stay))
      · rw [← heq, ht1] at hend
        exact hs'Q.symm.trans ((Quotient.sound (r.symm hend)).trans ht'V)
    · -- `Q ≠ R` exits while `V = R` diverges: impossible in a deterministic system.
      exfalso
      have hst : r s t := Quotient.exact (hsR.trans htR.symm)
      have hsne : ¬ r s s' := fun h ↦ hRQ (hsR.symm.trans ((Quotient.sound h).trans hs'Q))
      obtain ⟨k, _, _, hend⟩ :=
        exists_exit_of_stutterInsensitiveBisimulation hdet hbis hst hs'mem hsne
      have htstay := (M.isDivergent_iff_detTrajectory hdet r t).mp htdiv k
      exact hsne (r.trans hst (r.trans (r.symm htstay) hend))
  · rcases hV with ⟨hRV, t, htR, t', ht'mem, ht'V⟩ | ⟨rfl, _⟩
    · -- `Q = R` diverges while `V ≠ R` exits: symmetric impossibility.
      exfalso
      have hts : r t s := Quotient.exact (htR.trans hsR.symm)
      have htne : ¬ r t t' := fun h ↦ hRV (htR.symm.trans ((Quotient.sound h).trans ht'V))
      obtain ⟨k, _, _, hend⟩ :=
        exists_exit_of_stutterInsensitiveBisimulation hdet hbis hts ht'mem htne
      have hsstay := (M.isDivergent_iff_detTrajectory hdet r s).mp hsdiv k
      exact htne (r.trans hts (r.symm (r.trans (r.symm hend) hsstay)))
    · rfl

end LabelledTransitionSystem

end Papers.arxiv_2405_15723
