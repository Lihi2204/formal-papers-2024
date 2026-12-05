module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v1), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Papers.arxiv_2408_04385.Defs

import Mathlib.Analysis.Convex.Combination

/-!
# Trajectories, Bellman Value Equations, Set Expectations, and Reference Simplices

Finite valid trajectories, cumulative Delta $\tau(h)$, trajectory distributions $P_\pi$,
multi-criterion state and action value functions $V^\pi, Q^\pi$ with Bellman equations and
backwards-induction uniqueness, set-valued discrete expectations $\mathbb{E}_{x \sim p}[X(x)]$,
aspiration fulfillment, and reference simplices $\mathcal{V}^{\mathcal{R}}(s)$ and
$\mathcal{Q}^{\mathcal{R}}(s, a)$, formalizing Section 2 (lines 161–194) and the set-expectation
and reference-simplex foundations of Section 3 (lines 197–200, 218–219, 285–300) of Dima,
Fischer, Heitzig, and Oliver (`arXiv:2408.04385v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.TrajectoryFrom`, `TrajectoryFrom.total`, `TrajectoryFrom.termState`,
  `trajPMF`: finite valid trajectories, cumulative Delta $\tau(h)$, terminal state reached, and
  induced trajectory distributions.
- `Papers.arxiv_2408_04385.stateVal`, `actionVal`, `markovStateVal`, `markovActionVal`,
  `pureStateVal`, `pureActionVal`: expected future Totals and Bellman equations.
- `Papers.arxiv_2408_04385.FulfillsAspiration`, `pmfSetExpect`: aspiration fulfillment
  $V^\pi(m_0, s_0) \in \mathcal{E}_0$ and discrete Minkowski set expectation.
- `Papers.arxiv_2408_04385.refStateSimplex`, `refActionSimplex`,
  `refStateSimplex_subset_iUnion_pmfSetExpect`, `refActionSimplex_subset_pmfSetExpect`: reference
  simplices $\mathcal{V}^{\mathcal{R}}(s), \mathcal{Q}^{\mathcal{R}}(s, a)$ and recursive
  inclusions (Equations 6–7).

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v1`):
- Total `\label{tauhT}` (Section 2, lines 161–165): `TrajectoryFrom`, `TrajectoryFrom.total`,
  `trajPMF`.
- Value functions & Bellman equations `\label{Vpibellman}`, `\label{Qpibellman}` (Section 2,
  lines 166–185): `stateVal`, `actionVal`, `stateVal_of_mem_termStates`,
  `stateVal_eq_expect_actionVal`, `actionVal_eq_expect_stateVal`, `stateVal_unique_of_bellman`.
- Aspiration fulfillment & set expectations (Section 3, lines 198–200, 218–219):
  `FulfillsAspiration`, `pmfSetExpect`, `pmfSetExpect_eq_sum_smul`.
- Reference simplices & inclusions (Section 3, lines 285–300, Equations 6–7): `refStateSimplex`,
  `refActionSimplex`, `refStateSimplex_subset_iUnion_pmfSetExpect`,
  `refActionSimplex_subset_pmfSetExpect`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_04385

open Set
open scoped Pointwise

/-! ### Finite Trajectories, Received Total, and Bellman Value Functions -/

/-- Valid finite trajectories starting from memory state `m` and environment state `s`, ending in
`E.termStates` along positive-probability environment transitions. -/
inductive TrajectoryFrom {S A : Type*} (E : Environment S A) (M : Type*) : M → S → Type _ where
  /-- Zero-step trajectory at a terminal state $s \in \mathcal{S}_\top$. -/
  | terminal {m : M} {s : S} (hs : s ∈ E.termStates) : TrajectoryFrom E M m s
  /-- One transition $(m, s) \xrightarrow{a, m'} s'$ followed by a continuation trajectory. -/
  | step (m : M) {s : S} (hs : s ∉ E.termStates) (a : A) (m' : M) (s' : E.NonInitial)
      (htrans : E.trans ⟨s, hs⟩ a s' ≠ 0) (rest : TrajectoryFrom E M m' s'.1) :
      TrajectoryFrom E M m s

namespace TrajectoryFrom

variable {S A M : Type*} {E : Environment S A} {d : ℕ}

/-- Number of transitions $T$ in a trajectory. -/
def length : ∀ {m : M} {s : S}, TrajectoryFrom E M m s → ℕ
  | _, _, .terminal _ => 0
  | _, _, .step _ _ _ _ _ _ rest => rest.length + 1

@[simp]
theorem length_terminal {m : M} {s : S} (hs : s ∈ E.termStates) :
    (TrajectoryFrom.terminal hs : TrajectoryFrom E M m s).length = 0 := by
  rfl

@[simp]
theorem length_step (m : M) {s : S} (hs : s ∉ E.termStates) (a : A) (m' : M)
    (s' : E.NonInitial) (htr : E.trans ⟨s, hs⟩ a s' ≠ 0) (rest : TrajectoryFrom E M m' s'.1) :
    (TrajectoryFrom.step m hs a m' s' htr rest).length = rest.length + 1 := by
  rfl

/-- Terminal state $s_T \in \mathcal{S}_\top$ reached at the end of trajectory $h$. -/
def termState : ∀ {m : M} {s : S}, TrajectoryFrom E M m s → {t : S // t ∈ E.termStates}
  | _, _, .terminal hs => ⟨_, hs⟩
  | _, _, .step _ _ _ _ _ _ rest => rest.termState

@[simp]
theorem termState_terminal {m : M} {s : S} (hs : s ∈ E.termStates) :
    (TrajectoryFrom.terminal hs : TrajectoryFrom E M m s).termState = ⟨s, hs⟩ := by
  rfl

@[simp]
theorem termState_step (m : M) {s : S} (hs : s ∉ E.termStates) (a : A) (m' : M)
    (s' : E.NonInitial) (htr : E.trans ⟨s, hs⟩ a s' ≠ 0) (rest : TrajectoryFrom E M m' s'.1) :
    (TrajectoryFrom.step m hs a m' s' htr rest).termState = rest.termState := by
  rfl

/-- Cumulative Delta $\tau(h) = \sum_{t=1}^T f(s_{t-1}, a_t, s_t)$ received along trajectory $h$. -/
def total (f : EvalFn E d) : ∀ {m : M} {s : S}, TrajectoryFrom E M m s → EuclideanSpace ℝ (Fin d)
  | _, _, .terminal _ => 0
  | _, _, .step _ hs a _ s' _ rest => f ⟨_, hs⟩ a s' + rest.total f

@[simp]
theorem total_terminal (f : EvalFn E d) {m : M} {s : S} (hs : s ∈ E.termStates) :
    (TrajectoryFrom.terminal hs : TrajectoryFrom E M m s).total f = 0 := by
  rfl

@[simp]
theorem total_step (f : EvalFn E d) (m : M) {s : S} (hs : s ∉ E.termStates) (a : A) (m' : M)
    (s' : E.NonInitial) (htr : E.trans ⟨s, hs⟩ a s' ≠ 0) (rest : TrajectoryFrom E M m' s'.1) :
    (TrajectoryFrom.step m hs a m' s' htr rest).total f = f ⟨s, hs⟩ a s' + rest.total f := by
  rfl

theorem length_le_maxStepsToTerm [Finite S] {m : M} {s : S}
    (h : TrajectoryFrom E M m s) : h.length ≤ E.maxStepsToTerm s := by
  induction h with
  | terminal hs => simp [hs]
  | step m₀ hs a m' s' htr rest ih =>
    have hlt := E.lt_maxStepsToTerm_of_step (E.step_of_trans_ne_zero ⟨_, hs⟩ a s' htr)
    dsimp only at hlt
    rw [length_step]
    omega

/-- Every trajectory space `TrajectoryFrom E M m s` in a finite acyclic environment is finite. -/
instance instFinite [Finite S] [Finite A] [Finite M] (m : M) (s : S) :
    Finite (TrajectoryFrom E M m s) := by
  suffices ∀ (n : ℕ) (m : M) (s : S), E.maxStepsToTerm s ≤ n → Finite (TrajectoryFrom E M m s) from
    this (E.maxStepsToTerm s) m s le_rfl
  intro n
  induction n with
  | zero =>
    intro m s hn
    refine Finite.of_injective
      (fun (_ : TrajectoryFrom E M m s) ↦ (PUnit.unit : PUnit)) fun h₁ h₂ _ ↦ ?_
    cases h₁ with
    | terminal _ =>
      cases h₂ with
      | terminal _ => rfl
      | step _ hs₂ _ _ _ _ _ =>
        have h1 := E.one_le_maxStepsToTerm_of_notMem hs₂
        omega
    | step _ hs₁ _ _ _ _ _ =>
      have h1 := E.one_le_maxStepsToTerm_of_notMem hs₁
      omega
  | succ n ih =>
    intro m s hn
    classical
    by_cases hs : s ∈ E.termStates
    · refine Finite.of_injective
        (fun (_ : TrajectoryFrom E M m s) ↦ (PUnit.unit : PUnit)) fun h₁ h₂ _ ↦ ?_
      cases h₁ with
      | terminal _ =>
        cases h₂ with
        | terminal _ => rfl
        | step _ hs₂ _ _ _ _ _ => exact False.elim (hs₂ hs)
      | step _ hs₁ _ _ _ _ _ => exact False.elim (hs₁ hs)
    · let StepData :=
        (am : A × M) × (s' : {u : E.NonInitial // E.trans ⟨s, hs⟩ am.1 u ≠ 0}) ×
          TrajectoryFrom E M am.2 s'.1.1
      let _ : ∀ (am : A × M) (s' : {u : E.NonInitial // E.trans ⟨s, hs⟩ am.1 u ≠ 0}),
          Finite (TrajectoryFrom E M am.2 s'.1.1) := by
        intro am s'
        have hlt : E.maxStepsToTerm s'.1.1 < E.maxStepsToTerm s :=
          E.lt_maxStepsToTerm_of_step (E.step_of_trans_ne_zero ⟨s, hs⟩ am.1 s'.1 s'.2)
        exact ih am.2 s'.1.1 (by omega)
      let enc : TrajectoryFrom E M m s → StepData := fun h ↦
        match h with
        | .terminal hs' => False.elim (hs hs')
        | .step _ _ a m' s' htr rest => ⟨(a, m'), ⟨s', htr⟩, rest⟩
      refine Finite.of_injective enc fun h₁ h₂ heq ↦ ?_
      cases h₁ with
      | terminal hs₁ => exact False.elim (hs hs₁)
      | step _ hs₁ a₁ m₁ s'₁ htr₁ rest₁ =>
        cases h₂ with
        | terminal hs₂ => exact False.elim (hs hs₂)
        | step _ hs₂ a₂ m₂ s'₂ htr₂ rest₂ =>
          dsimp only [enc] at heq
          injection heq with ham hrest
          injection ham with ha hm
          subst ha hm
          injection hrest with hs' htr_rest
          have hs'_eq : s'₁ = s'₂ := Subtype.ext (congrArg (fun x ↦ x.1.1) hs')
          subst hs'_eq
          have hrest_eq : rest₁ = rest₂ := eq_of_heq htr_rest
          subst hrest_eq
          rfl

end TrajectoryFrom

section ValueFunctions

variable {S A M : Type*} {E : Environment S A} {d : ℕ}

/-- Trajectory distribution $P_\pi(\cdot \mid m, s)$ induced by memory-based policy `π` starting at
$(m, s)$, defined by backwards recursion along `E.wellFounded_inv_step`. -/
noncomputable def trajPMF [Finite S] (π : MemoryPolicy E M) :
    (m : M) → (s : S) → PMF (TrajectoryFrom E M m s) :=
  fun m s ↦
    (E.wellFounded_inv_step.fix
      (C := fun s ↦ (m : M) → PMF (TrajectoryFrom E M m s))
      (fun s rec m ↦ by
        classical
        exact if hs : s ∈ E.termStates then
          PMF.pure (.terminal hs)
        else
          (π.act m ⟨s, hs⟩).bind fun am ↦
            (pmfSupport (E.trans ⟨s, hs⟩ am.1)).bind fun s' ↦
              (rec s'.1.1 (E.step_of_trans_ne_zero ⟨s, hs⟩ am.1 s'.1 s'.2) am.2).map
                (TrajectoryFrom.step m hs am.1 am.2 s'.1 s'.2))
      s) m

@[simp]
theorem trajPMF_of_mem_termStates [Finite S] (π : MemoryPolicy E M) (m : M)
    {s : S} (hs : s ∈ E.termStates) :
    trajPMF π m s = PMF.pure (.terminal hs) := by
  unfold trajPMF
  rw [WellFounded.fix_eq]
  simp [hs]

theorem trajPMF_of_notMem_termStates [Finite S] (π : MemoryPolicy E M) (m : M)
    (s : E.NonTerminal) :
    trajPMF π m s.1 =
      (π.act m s).bind fun am ↦
        (pmfSupport (E.trans s am.1)).bind fun s' ↦
          (trajPMF π am.2 s'.1.1).map (TrajectoryFrom.step m s.2 am.1 am.2 s'.1 s'.2) := by
  unfold trajPMF
  conv_lhs => rw [WellFounded.fix_eq]
  simp [s.2]

/-- State value function $V^\pi(m, s) = \mathbb{E}_{h \sim P_\pi(\cdot \mid m, s)}[\tau(h)]$, the
expected cumulative Delta accumulated in future steps from $(m, s)$. -/
noncomputable def stateVal [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (m : M) (s : S) : EuclideanSpace ℝ (Fin d) :=
  pmfExpect (trajPMF π m s) (TrajectoryFrom.total f)

theorem stateVal_def [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d) (m : M) (s : S) :
    stateVal π f m s = pmfExpect (trajPMF π m s) (TrajectoryFrom.total f) := by
  rfl

/-- Action value function $Q^\pi(s, a, m) = \mathbb{E}_{s' \sim \mathcal{T}(s, a)}[f(s, a, s') +
V^\pi(m, s')]$. -/
noncomputable def actionVal [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) : EuclideanSpace ℝ (Fin d) :=
  pmfExpect (E.trans s a) (fun s' ↦ f s a s' + stateVal π f m s'.1)

theorem actionVal_def [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) :
    actionVal π f s a m = pmfExpect (E.trans s a) (fun s' ↦ f s a s' + stateVal π f m s'.1) := by
  rfl

/-- Base case: for terminal states $s \in \mathcal{S}_\top$, $V^\pi(m, s) = 0$. -/
@[simp]
theorem stateVal_of_mem_termStates [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d) (m : M)
    {s : S} (hs : s ∈ E.termStates) :
    stateVal π f m s = 0 := by
  rw [stateVal_def, trajPMF_of_mem_termStates π m hs, pmfExpect_pure, TrajectoryFrom.total_terminal]

/-- Action Bellman equation:
$Q^\pi(s, a, m) = \mathbb{E}_{s' \sim \mathcal{T}(s, a)}[f(s, a, s') + V^\pi(m, s')]$. -/
@[simp]
theorem actionVal_eq_expect_stateVal [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (m : M) :
    actionVal π f s a m = pmfExpect (E.trans s a) (fun s' ↦ f s a s' + stateVal π f m s'.1) := by
  rfl

/-- State Bellman equation: for non-terminal states
$s \in \mathcal{S} \setminus \mathcal{S}_\top$,
$V^\pi(m, s) = \mathbb{E}_{(a, m') \sim \pi(m, s)}[Q^\pi(s, a, m')]$. -/
theorem stateVal_eq_expect_actionVal [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d) (m : M) (s : E.NonTerminal) :
    stateVal π f m s.1 = pmfExpect (π.act m s) (fun am ↦ actionVal π f s am.1 am.2) := by
  rw [stateVal_def, trajPMF_of_notMem_termStates, pmfExpect_bind]
  refine pmfExpect_congr_support fun am _ ↦ ?_
  rw [pmfExpect_bind]
  have hinner : ∀ s' : {u : E.NonInitial // E.trans s am.1 u ≠ 0},
      pmfExpect ((trajPMF π am.2 s'.1.1).map
          (TrajectoryFrom.step m s.2 am.1 am.2 s'.1 s'.2))
        (TrajectoryFrom.total f) =
        f s am.1 s'.1 + stateVal π f am.2 s'.1.1 := by
    intro s'
    rw [pmfExpect_map]
    simp only [TrajectoryFrom.total_step]
    rw [pmfExpect_add, pmfExpect_const, stateVal_def]
  rw [pmfExpect_pmfSupport (E.trans s am.1) _
    (fun u ↦ f s am.1 u + stateVal π f am.2 u.1) (fun u hu ↦ hinner ⟨u, hu⟩)]
  rfl

/-- Backwards-induction uniqueness: any function $W : M \to S \to \mathbb{R}^d$ vanishing on
`E.termStates` and satisfying the Bellman equations equals `stateVal π f`. -/
theorem stateVal_unique_of_bellman [Finite S] [Finite A] [Finite M]
    (π : MemoryPolicy E M) (f : EvalFn E d)
    (W : M → S → EuclideanSpace ℝ (Fin d))
    (hterm : ∀ m {s}, s ∈ E.termStates → W m s = 0)
    (hstep : ∀ m (s : E.NonTerminal), W m s.1 =
      pmfExpect (π.act m s) (fun am ↦
        pmfExpect (E.trans s am.1) (fun s' ↦ f s am.1 s' + W am.2 s'.1))) :
    W = stateVal π f := by
  have hall : ∀ s : S, ∀ m : M, W m s = stateVal π f m s := by
    intro s
    refine E.wellFounded_inv_step.induction (C := fun u ↦ ∀ m : M, W m u = stateVal π f m u)
      s fun u ih m ↦ ?_
    by_cases hu : u ∈ E.termStates
    · rw [hterm m hu, stateVal_of_mem_termStates π f m hu]
    · rw [hstep m ⟨u, hu⟩, stateVal_eq_expect_actionVal π f m ⟨u, hu⟩]
      refine pmfExpect_congr_support fun am _ ↦ ?_
      rw [actionVal_def]
      refine pmfExpect_congr_support fun s' hs' ↦ ?_
      rw [ih s'.1 (E.step_of_trans_ne_zero ⟨u, hu⟩ am.1 s' hs') am.2]
  ext m s i
  exact congrFun (congrArg WithLp.ofLp (hall s m)) i

/-- Transporting a memory-based policy across a bijection $e : M \simeq M'$ preserves `stateVal`. -/
@[simp]
theorem stateVal_mapEquiv {M' : Type*} [Finite S] [Finite A] [Finite M] [Finite M']
    (π : MemoryPolicy E M) (e : M ≃ M') (f : EvalFn E d) (m : M) (s : S) :
    stateVal (π.mapEquiv e) f (e m) s = stateVal π f m s := by
  have hW : (fun m₀ s₀ ↦ stateVal (π.mapEquiv e) f (e m₀) s₀) = stateVal π f := by
    refine stateVal_unique_of_bellman π f _ (fun m₀ {s₀} hs₀ ↦ ?_) (fun m₀ s₀ ↦ ?_)
    · exact stateVal_of_mem_termStates (π.mapEquiv e) f (e m₀) hs₀
    · rw [stateVal_eq_expect_actionVal (π.mapEquiv e) f (e m₀) s₀]
      simp only [MemoryPolicy.mapEquiv_act, Equiv.symm_apply_apply]
      rw [pmfExpect_map]
      rfl
  exact congrFun (congrFun hW m) s

/-- State value $V^\pi(s)$ of a Markovian policy $\pi \in \Pi^0$ (eliding singleton memory). -/
noncomputable def markovStateVal [Finite S] (π : MarkovPolicy E) (f : EvalFn E d) (s : S) :
    EuclideanSpace ℝ (Fin d) :=
  stateVal (MarkovPolicy.toMemoryPolicy π) f () s

theorem markovStateVal_def [Finite S] (π : MarkovPolicy E) (f : EvalFn E d) (s : S) :
    markovStateVal π f s = stateVal (MarkovPolicy.toMemoryPolicy π) f () s := by
  rfl

/-- Action value $Q^\pi(s, a)$ of a Markovian policy $\pi \in \Pi^0$. -/
noncomputable def markovActionVal [Finite S] (π : MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : EuclideanSpace ℝ (Fin d) :=
  actionVal (MarkovPolicy.toMemoryPolicy π) f s a ()

theorem markovActionVal_def [Finite S] (π : MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    markovActionVal π f s a = actionVal (MarkovPolicy.toMemoryPolicy π) f s a () := by
  rfl

@[simp]
theorem markovStateVal_of_mem_termStates [Finite S] (π : MarkovPolicy E) (f : EvalFn E d)
    {s : S} (hs : s ∈ E.termStates) :
    markovStateVal π f s = 0 :=
  stateVal_of_mem_termStates (MarkovPolicy.toMemoryPolicy π) f () hs

@[simp]
theorem markovActionVal_eq_expect [Finite S] (π : MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    markovActionVal π f s a =
      pmfExpect (E.trans s a) (fun s' ↦ f s a s' + markovStateVal π f s'.1) := by
  rfl

theorem markovStateVal_eq_expect_actionVal [Finite S] [Finite A]
    (π : MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) :
    markovStateVal π f s.1 = pmfExpect (π s) (fun a ↦ markovActionVal π f s a) := by
  rw [markovStateVal_def, stateVal_eq_expect_actionVal, MarkovPolicy.toMemoryPolicy_act,
    pmfExpect_map]
  rfl

/-- State value $V^\pi(s)$ of a pure Markov policy $\pi \in \Pi^p$. -/
noncomputable def pureStateVal [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d) (s : S) :
    EuclideanSpace ℝ (Fin d) :=
  markovStateVal (PureMarkovPolicy.toMarkovPolicy π) f s

theorem pureStateVal_def [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d) (s : S) :
    pureStateVal π f s = markovStateVal (PureMarkovPolicy.toMarkovPolicy π) f s := by
  rfl

/-- Action value $Q^\pi(s, a)$ of a pure Markov policy $\pi \in \Pi^p$. -/
noncomputable def pureActionVal [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : EuclideanSpace ℝ (Fin d) :=
  markovActionVal (PureMarkovPolicy.toMarkovPolicy π) f s a

theorem pureActionVal_def [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    pureActionVal π f s a = markovActionVal (PureMarkovPolicy.toMarkovPolicy π) f s a := by
  rfl

@[simp]
theorem pureStateVal_of_mem_termStates [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d)
    {s : S} (hs : s ∈ E.termStates) :
    pureStateVal π f s = 0 :=
  markovStateVal_of_mem_termStates (PureMarkovPolicy.toMarkovPolicy π) f hs

@[simp]
theorem pureActionVal_eq_expect [Finite S] (π : PureMarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    pureActionVal π f s a =
      pmfExpect (E.trans s a) (fun s' ↦ f s a s' + pureStateVal π f s'.1) := by
  rfl

@[simp]
theorem pureStateVal_eq_pureActionVal [Finite S] [Finite A]
    (π : PureMarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) :
    pureStateVal π f s.1 = pureActionVal π f s (π s) := by
  rw [pureStateVal_def, markovStateVal_eq_expect_actionVal, PureMarkovPolicy.toMarkovPolicy_apply,
    pmfExpect_pure, pureActionVal_def]

/-- A memory-based policy `π` fulfills initial aspiration `E₀` iff
$V^\pi(m_0, s_0) \in \mathcal{E}_0$. -/
def FulfillsAspiration [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  stateVal π f π.initMem E.initState ∈ E₀

theorem fulfillsAspiration_def [Finite S] (π : MemoryPolicy E M) (f : EvalFn E d)
    (E₀ : Set (EuclideanSpace ℝ (Fin d))) :
    FulfillsAspiration π f E₀ = (stateVal π f π.initMem E.initState ∈ E₀) := by
  rfl

@[simp]
theorem fulfillsAspiration_iff [Finite S] {π : MemoryPolicy E M} {f : EvalFn E d}
    {E₀ : Set (EuclideanSpace ℝ (Fin d))} :
    FulfillsAspiration π f E₀ ↔ stateVal π f π.initMem E.initState ∈ E₀ := by
  rfl

end ValueFunctions

/-! ### Discrete Set-Valued Expectations -/

private lemma mem_finset_sum_set {α V : Type*} [AddCommMonoid V]
    (t : Finset α) (Y : α → Set V) (v : V) :
    v ∈ ∑ x ∈ t, Y x ↔ ∃ y : α → V, (∀ x ∈ t, y x ∈ Y x) ∧ ∑ x ∈ t, y x = v := by
  classical
  induction t using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨fun hv ↦ ⟨fun _ ↦ 0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), ?_⟩,
      fun ⟨_, _, hsum⟩ ↦ ?_⟩
    · simpa using hv.symm
    · simpa using hsum.symm
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, w, hw, rfl⟩
      obtain ⟨y, hy_mem, rfl⟩ := (ih w).mp hw
      refine ⟨Function.update y a u, fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxt
        · simpa using hu
        · have hne : x ≠ a := fun h ↦ hat (h ▸ hxt)
          simpa [hne] using hy_mem x hxt
      · rw [Finset.sum_insert hat, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun x hxt ↦ ?_
        have hne : x ≠ a := fun h ↦ hat (h ▸ hxt)
        simp [hne]
    · rintro ⟨y, hy_mem, rfl⟩
      rw [Finset.sum_insert hat]
      refine ⟨y a, hy_mem a (Finset.mem_insert_self a t), ∑ x ∈ t, y x, ?_, rfl⟩
      exact (ih _).mpr ⟨y, fun x hxt ↦ hy_mem x (Finset.mem_insert_of_mem hxt), rfl⟩

section SetExpect

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Expectation $\mathbb{E}_{x \sim p}[X(x)]$ of a set-valued function with respect to a discrete
`PMF`, consisting of all expectations $\mathbb{E}_{x \sim p}[g(x)]$ of selections $g(x) \in X(x)$
on the positive-probability support of $p$. -/
def pmfSetExpect (p : PMF α) (X : α → Set V) : Set V :=
  {v : V | ∃ g : α → V, (∀ x, p x ≠ 0 → g x ∈ X x) ∧ pmfExpect p g = v}

theorem pmfSetExpect_def (p : PMF α) (X : α → Set V) :
    pmfSetExpect p X = {v : V | ∃ g : α → V, (∀ x, p x ≠ 0 → g x ∈ X x) ∧ pmfExpect p g = v} := by
  rfl

@[simp]
theorem mem_pmfSetExpect_iff {p : PMF α} {X : α → Set V} {v : V} :
    v ∈ pmfSetExpect p X ↔ ∃ g : α → V, (∀ x, p x ≠ 0 → g x ∈ X x) ∧ pmfExpect p g = v := by
  rfl

theorem pmfExpect_mem_pmfSetExpect {p : PMF α} {X : α → Set V} {g : α → V}
    (hg : ∀ x, p x ≠ 0 → g x ∈ X x) :
    pmfExpect p g ∈ pmfSetExpect p X :=
  ⟨g, hg, rfl⟩

theorem pmfSetExpect_mono {p : PMF α} {X Y : α → Set V}
    (hXY : ∀ x, p x ≠ 0 → X x ⊆ Y x) :
    pmfSetExpect p X ⊆ pmfSetExpect p Y := by
  rintro v ⟨g, hg, rfl⟩
  exact ⟨g, fun x hx ↦ hXY x hx (hg x hx), rfl⟩

theorem pmfSetExpect_nonempty (p : PMF α) {X : α → Set V}
    (hne : ∀ x, p x ≠ 0 → (X x).Nonempty) :
    (pmfSetExpect p X).Nonempty := by
  classical
  let g : α → V := fun x ↦ if hx : p x ≠ 0 then (hne x hx).some else 0
  refine ⟨pmfExpect p g, g, fun x hx ↦ ?_, rfl⟩
  dsimp only [g]
  split_ifs
  exact (hne x hx).some_mem

theorem pmfSetExpect_convex [Finite α] (p : PMF α) {X : α → Set V}
    (hconv : ∀ x, p x ≠ 0 → Convex ℝ (X x)) :
    Convex ℝ (pmfSetExpect p X) := by
  rintro v₁ ⟨g₁, hg₁, rfl⟩ v₂ ⟨g₂, hg₂, rfl⟩ a b ha hb hab
  refine ⟨fun x ↦ a • g₁ x + b • g₂ x, fun x hx ↦ hconv x hx (hg₁ x hx) (hg₂ x hx) ha hb hab, ?_⟩
  rw [pmfExpect_add, pmfExpect_smul, pmfExpect_smul]

/-- For a family of convex sets `X a`, the union
$\bigcup_{p \in \Delta(\alpha)} \mathbb{E}_{a \sim p}[X(a)]$ over all discrete probability
distributions `p : PMF α` is convex. -/
theorem convex_iUnion_pmfSetExpect [Finite α] {X : α → Set V}
    (hconv : ∀ x, Convex ℝ (X x)) :
    Convex ℝ (⋃ p : PMF α, pmfSetExpect p X) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  intro v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁ ht₂ ht
  rw [mem_iUnion] at hv₁ hv₂ ⊢
  obtain ⟨p₁, g₁, hg₁, rfl⟩ := hv₁
  obtain ⟨p₂, g₂, hg₂, rfl⟩ := hv₂
  let pr : α → ℝ := fun x ↦ t₁ * (p₁ x).toReal + t₂ * (p₂ x).toReal
  have hpr_nn : ∀ x, 0 ≤ pr x := fun x ↦
    add_nonneg (mul_nonneg ht₁ ENNReal.toReal_nonneg) (mul_nonneg ht₂ ENNReal.toReal_nonneg)
  have hpr_sum : ∀ q : PMF α, ∑ x : α, (q x).toReal = 1 := fun q ↦ by
    have h1 : ∑ x : α, q x = 1 := by simpa [tsum_fintype] using q.tsum_coe
    have htop : ∀ x ∈ (Finset.univ : Finset α), q x ≠ ⊤ := fun x _ ↦ q.apply_ne_top x
    have htr := (ENNReal.toReal_sum htop).symm
    rw [h1, ENNReal.toReal_one] at htr
    exact htr
  have hsum1 : ∑ x : α, pr x = 1 := by
    simp only [pr, Finset.sum_add_distrib, ← Finset.mul_sum, hpr_sum, mul_one, ht]
  let p : PMF α := PMF.ofFintype (fun x ↦ ENNReal.ofReal (pr x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hpr_nn x, hsum1, ENNReal.ofReal_one])
  have hp_tr : ∀ x, (p x).toReal = pr x := fun x ↦ by
    simp [p, ENNReal.toReal_ofReal (hpr_nn x)]
  let g : α → V := fun x ↦
    if pr x = 0 then 0
    else (t₁ * (p₁ x).toReal / pr x) • g₁ x + (t₂ * (p₂ x).toReal / pr x) • g₂ x
  refine ⟨p, g, fun x hx ↦ ?_, ?_⟩
  · have hpos : 0 < pr x := by
      have hne0 : (p x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hx, p.apply_ne_top x⟩
      rw [hp_tr] at hne0
      exact (hpr_nn x).lt_of_ne' hne0
    have hne : pr x ≠ 0 := hpos.ne'
    simp only [g, hne, ↓reduceIte]
    by_cases h1 : t₁ * (p₁ x).toReal = 0
    · have hw2 : t₂ * (p₂ x).toReal = pr x := by dsimp [pr]; linarith
      have hp2_ne : p₂ x ≠ 0 := by
        intro hp20
        simp [hp20] at hw2
        exact hne hw2.symm
      rw [h1, zero_div, zero_smul, zero_add, hw2, div_self hne, one_smul]
      exact hg₂ x hp2_ne
    · by_cases h2 : t₂ * (p₂ x).toReal = 0
      · have hw1 : t₁ * (p₁ x).toReal = pr x := by dsimp [pr]; linarith
        have hp1_ne : p₁ x ≠ 0 := by
          intro hp10
          simp [hp10] at hw1
          exact hne hw1.symm
        rw [h2, zero_div, zero_smul, add_zero, hw1, div_self hne, one_smul]
        exact hg₁ x hp1_ne
      · have hp1_ne : p₁ x ≠ 0 := fun hp0 ↦ h1 (by simp [hp0])
        have hp2_ne : p₂ x ≠ 0 := fun hp0 ↦ h2 (by simp [hp0])
        refine hconv x (hg₁ x hp1_ne) (hg₂ x hp2_ne)
          (div_nonneg (mul_nonneg ht₁ ENNReal.toReal_nonneg) hpos.le)
          (div_nonneg (mul_nonneg ht₂ ENNReal.toReal_nonneg) hpos.le) ?_
        rw [← add_div]
        exact div_self hne
  · simp only [pmfExpect_apply_fintype, hp_tr, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hne : pr x = 0
    · have h1 : t₁ * (p₁ x).toReal = 0 := by
        linarith [mul_nonneg ht₁ (@ENNReal.toReal_nonneg (p₁ x)),
          mul_nonneg ht₂ (@ENNReal.toReal_nonneg (p₂ x))]
      have h2 : t₂ * (p₂ x).toReal = 0 := by linarith [show pr x = _ from rfl]
      rw [hne, zero_smul, smul_smul, h1, zero_smul, smul_smul, h2, zero_smul, add_zero]
    · simp only [g, hne, ↓reduceIte, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]

@[simp]
theorem pmfSetExpect_singleton (p : PMF α) (g : α → V) :
    pmfSetExpect p (fun x ↦ {g x}) = {pmfExpect p g} := by
  ext v
  simp only [mem_pmfSetExpect_iff, mem_singleton_iff]
  refine ⟨?_, fun hv ↦ ⟨g, fun _ _ ↦ rfl, hv.symm⟩⟩
  rintro ⟨g', hg', rfl⟩
  exact pmfExpect_congr_support hg'

theorem pmfSetExpect_const_of_convex [Finite α] (p : PMF α) {C : Set V}
    (hC : Convex ℝ C) (hne : C.Nonempty) :
    pmfSetExpect p (fun _ ↦ C) = C := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  apply Subset.antisymm
  · rintro v ⟨g, hg, rfl⟩
    obtain ⟨c₀, hc₀⟩ := hne
    let g' : α → V := fun x ↦ if p x ≠ 0 then g x else c₀
    have heq : pmfExpect p g = pmfExpect p g' :=
      pmfExpect_congr_support fun x hx ↦ by simp [g', hx]
    rw [heq, pmfExpect_apply_fintype]
    have hsum : ∑ x : α, (p x).toReal = 1 := by
      have h1 : ∑ x : α, p x = 1 := by simpa [tsum_fintype] using p.tsum_coe
      have htop : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
      have htr := (ENNReal.toReal_sum htop).symm
      rw [h1, ENNReal.toReal_one] at htr
      exact htr
    refine hC.sum_mem (fun x _ ↦ ENNReal.toReal_nonneg) hsum fun x _ ↦ ?_
    by_cases hx : p x ≠ 0
    · simpa [g', hx] using hg x hx
    · push Not at hx
      simp [g', hx, hc₀]
  · intro c hc
    refine ⟨fun _ ↦ c, fun _ _ ↦ hc, pmfExpect_const p c⟩

/-- When every `X x` is nonempty on a finite index type, `pmfSetExpect p X` coincides with the
Minkowski sum $\sum_x p(x)\,X(x)$. -/
theorem pmfSetExpect_eq_sum_smul [Fintype α] (p : PMF α) {X : α → Set V}
    (hne : ∀ x, (X x).Nonempty) :
    pmfSetExpect p X = ∑ x : α, (p x).toReal • X x := by
  classical
  ext v
  rw [mem_pmfSetExpect_iff, mem_finset_sum_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    rw [pmfExpect_apply_fintype]
    refine ⟨fun x ↦ (p x).toReal • (if p x ≠ 0 then g x else (hne x).some), fun x _ ↦ ?_, ?_⟩
    · refine smul_mem_smul_set ?_
      by_cases hx : p x ≠ 0
      · simpa [hx] using hg x hx
      · push Not at hx
        simpa [hx] using (hne x).some_mem
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : p x ≠ 0
      · simp [hx]
      · push Not at hx
        simp [hx]
  · rintro ⟨y, hy, rfl⟩
    have hmem : ∀ x : α, ∃ z ∈ X x, (p x).toReal • z = y x := fun x ↦ by
      simpa [mem_smul_set] using hy x (Finset.mem_univ x)
    choose g hg_mem hg_eq using hmem
    refine ⟨g, fun x _ ↦ hg_mem x, ?_⟩
    rw [pmfExpect_apply_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ hg_eq x

end SetExpect

/-! ### Reference Simplices and Recursive Inclusions -/

section ReferenceSimplices

variable {S A ι : Type*} {E : Environment S A} {d : ℕ}

/-- State reference simplex (hull) $\mathcal{V}^{\mathcal{R}}(s) = \mathrm{conv}\{V^{\pi_i}(s)\}$
associated to a family `R : ι → MarkovPolicy E` of memoryless reference policies. -/
noncomputable def refStateSimplex [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d) (s : S) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range fun i ↦ markovStateVal (R i) f s)

theorem refStateSimplex_def [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d) (s : S) :
    refStateSimplex R f s = convexHull ℝ (Set.range fun i ↦ markovStateVal (R i) f s) := by
  rfl

/-- Action reference simplex (hull)
$\mathcal{Q}^{\mathcal{R}}(s, a) = \mathrm{conv}\{Q^{\pi_i}(s, a)\}$ associated to a family
`R : ι → MarkovPolicy E` of memoryless reference policies. -/
noncomputable def refActionSimplex [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range fun i ↦ markovActionVal (R i) f s a)

theorem refActionSimplex_def [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    refActionSimplex R f s a = convexHull ℝ (Set.range fun i ↦ markovActionVal (R i) f s a) := by
  rfl

theorem markovStateVal_mem_refStateSimplex [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : S) (i : ι) : markovStateVal (R i) f s ∈ refStateSimplex R f s :=
  subset_convexHull ℝ _ (mem_range_self i)

theorem markovActionVal_mem_refActionSimplex [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) (i : ι) :
    markovActionVal (R i) f s a ∈ refActionSimplex R f s a :=
  subset_convexHull ℝ _ (mem_range_self i)

theorem convex_refStateSimplex [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d) (s : S) :
    Convex ℝ (refStateSimplex R f s) :=
  convex_convexHull ℝ _

theorem convex_refActionSimplex [Finite S] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) :
    Convex ℝ (refActionSimplex R f s a) :=
  convex_convexHull ℝ _

theorem refStateSimplex_nonempty [Finite S] [Nonempty ι] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : S) : (refStateSimplex R f s).Nonempty :=
  let ⟨i⟩ := ‹Nonempty ι›
  ⟨markovStateVal (R i) f s, markovStateVal_mem_refStateSimplex R f s i⟩

theorem refActionSimplex_nonempty [Finite S] [Nonempty ι] (R : ι → MarkovPolicy E)
    (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    (refActionSimplex R f s a).Nonempty :=
  let ⟨i⟩ := ‹Nonempty ι›
  ⟨markovActionVal (R i) f s a, markovActionVal_mem_refActionSimplex R f s a i⟩

theorem isCompact_refStateSimplex [Finite S] [Finite ι] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : S) : IsCompact (refStateSimplex R f s) :=
  (finite_range _).isCompact_convexHull ℝ

theorem isCompact_refActionSimplex [Finite S] [Finite ι] (R : ι → MarkovPolicy E) (f : EvalFn E d)
    (s : E.NonTerminal) (a : A) : IsCompact (refActionSimplex R f s a) :=
  (finite_range _).isCompact_convexHull ℝ

@[simp]
theorem refStateSimplex_of_mem_termStates [Finite S] [Nonempty ι] (R : ι → MarkovPolicy E)
    (f : EvalFn E d) {s : S} (hs : s ∈ E.termStates) :
    refStateSimplex R f s = {0} := by
  have hrng : (Set.range fun i ↦ markovStateVal (R i) f s) = {0} := by
    ext v
    simp [hs]
  rw [refStateSimplex_def, hrng, convexHull_singleton]

/-- Equation (6) (`MAIN.tex` line 297):
$\mathcal{V}^{\mathcal{R}}(s) \subseteq \bigcup_{p \in \Delta(\mathcal{A})}
\mathbb{E}_{a \sim p}(\mathcal{Q}^{\mathcal{R}}(s, a))$. -/
theorem refStateSimplex_subset_iUnion_pmfSetExpect [Finite S] [Finite A]
    (R : ι → MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) :
    refStateSimplex R f s.1 ⊆
      ⋃ p : PMF A, pmfSetExpect p (refActionSimplex R f s) := by
  rw [refStateSimplex_def]
  refine convexHull_min ?_ (convex_iUnion_pmfSetExpect fun a ↦ convex_refActionSimplex R f s a)
  rintro v ⟨i, rfl⟩
  dsimp only
  rw [mem_iUnion]
  refine ⟨R i s, ?_⟩
  rw [markovStateVal_eq_expect_actionVal]
  exact pmfExpect_mem_pmfSetExpect fun a _ ↦ markovActionVal_mem_refActionSimplex R f s a i

/-- Equation (7) (`MAIN.tex` line 299):
$\mathcal{Q}^{\mathcal{R}}(s, a) \subseteq
\mathbb{E}_{s' \sim s, a}(f(s, a, s') + \mathcal{V}^{\mathcal{R}}(s'))$. -/
theorem refActionSimplex_subset_pmfSetExpect [Finite S]
    (R : ι → MarkovPolicy E) (f : EvalFn E d) (s : E.NonTerminal) (a : A) :
    refActionSimplex R f s a ⊆
      pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + refStateSimplex R f s'.1) := by
  have hconv_rhs : Convex ℝ
      (pmfSetExpect (E.trans s a) (fun s' ↦ {f s a s'} + refStateSimplex R f s'.1)) :=
    pmfSetExpect_convex (E.trans s a) fun s' _ ↦
      (convex_singleton (f s a s')).add (convex_refStateSimplex R f s'.1)
  rw [refActionSimplex_def]
  refine convexHull_min ?_ hconv_rhs
  rintro q ⟨i, rfl⟩
  dsimp only
  rw [markovActionVal_eq_expect]
  refine pmfExpect_mem_pmfSetExpect fun s' _ ↦ ?_
  exact add_mem_add (mem_singleton _) (markovStateVal_mem_refStateSimplex R f s'.1 i)

end ReferenceSimplices

end Papers.arxiv_2408_04385
