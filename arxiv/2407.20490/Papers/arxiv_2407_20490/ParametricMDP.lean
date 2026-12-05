module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Parametric Markov Decision Processes and Upper Bidiagonal Damage Dynamics

Formalization of the Markov decision process transition matrices, action-set partition into
deterministic actions $\mathcal{A}^D$ and binary-absorbing non-deterministic actions
$\mathcal{A}^N$, state-invariant upper bidiagonal transition matrices $P(u^N; q)$, exact
$t$-step powers, stochastic monotonicity in state and transition probability $q$, and multi-step
almost-sure safety bounds for time-varying damage sequences.

## Main declarations

- `Papers.arxiv_2407_20490.mdpTransitionMatrix`,
  `Papers.arxiv_2407_20490.mdpTransitionMatrix_mem_rowStochastic`,
  `pmfOfRowStochastic`: correspondence between MDP transition probability mass
  functions and row-stochastic matrices.
- `Papers.arxiv_2407_20490.detActionSet`, `Papers.arxiv_2407_20490.stateDepNondetActionSet`,
  `Papers.arxiv_2407_20490.nondetActionSet`,
  `Papers.arxiv_2407_20490.nondetActionSet_subset_stateDepNondetActionSet`,
  `Papers.arxiv_2407_20490.disjoint_detActionSet_stateDepNondetActionSet`,
  `Papers.arxiv_2407_20490.disjoint_detActionSet_nondetActionSet`,
  `Papers.arxiv_2407_20490.mem_detActionSet_iff_exists_fun`,
  `Papers.arxiv_2407_20490.mem_detActionSet_iff_exists_pure`: deterministic, state-dependent, and
  state-invariant binary-absorbing non-deterministic action sets, inclusion, disjointness, and
  functional characterization of deterministic actions.
- `Papers.arxiv_2407_20490.exists_permMatrix_eq_mdpTransitionMatrix_iff`,
  `Papers.arxiv_2407_20490.exists_permMatrix_eq_mdpTransitionMatrix_iff_mem_colStochastic`,
  `Papers.arxiv_2407_20490.not_exists_permMatrix_of_mem_detActionSet_fin2`,
  `upperBidiagonalTransition_one_not_permMatrix`: sharp characterization of when
  a deterministic transition matrix is a permutation matrix, together with explicit counterexamples
  for non-bijective deterministic transitions.
- `Papers.arxiv_2407_20490.upperBidiagonalTransition`, `Papers.arxiv_2407_20490.upperBidiagonalPMF`,
  `Papers.arxiv_2407_20490.upperBidiagonalTransition_mem_rowStochastic_iff`,
  `Papers.arxiv_2407_20490.upperBidiagonalTransition_zero`,
  `Papers.arxiv_2407_20490.upperBidiagonalPMF_mem_nondetActionSet`,
  `Papers.arxiv_2407_20490.exists_mem_stateDepNondetActionSet_notMem_nondetActionSet`,
  `Papers.arxiv_2407_20490.exists_nondetActionSet_ssubset_stateDepNondetActionSet`,
  `Papers.arxiv_2407_20490.upperBidiagonalTransition_eq_zero_of_lt`,
  `det_upperBidiagonalTransition`: state-invariant upper bidiagonal transition
  matrices, strict separation witness from the state-dependent family, row-stochasticity, upper
  triangularity, and determinant $(1 - q)^{n - 1}$.
- `Papers.arxiv_2407_20490.upperBidiagonalTransition_pow_apply_of_lt`,
  `upperBidiagonalTransition_pow_apply_last`: exact binomial formulas for the
  $t$-step transition probabilities.
- `Papers.arxiv_2407_20490.upperBidiagonalProd`,
  `Papers.arxiv_2407_20490.upperBidiagonalTransition_mulVec_mono_state`,
  `Papers.arxiv_2407_20490.upperBidiagonalTransition_mulVec_mono_param`,
  `Papers.arxiv_2407_20490.upperBidiagonalProd_mulVec_mono_param`,
  `upperBidiagonalTransition_pow_last_mono_param`: time-varying products of upper
  bidiagonal transitions and first-order stochastic monotonicity in state and damage probability.
- `Papers.arxiv_2407_20490.upperBidiagonalProd_apply_eq_zero_of_count_nonzero_lt`,
  `Papers.arxiv_2407_20490.upperBidiagonalProd_last_eq_zero_of_length_lt`,
  `Papers.arxiv_2407_20490.upperBidiagonalProd_last_eq_zero_of_all_zero`,
  `Papers.arxiv_2407_20490.upperBidiagonalProd_last_ge_pow_of_le`,
  `upperBidiagonalProd_last_pos_of_pos`: almost-sure safety criteria and converse
  strict positivity of failure probability for time-varying damage sequences.

## Source correspondence

Corresponds to Section 3.1 (`\label{sec:mdp}`, `\label{eq:transition_matrix}`,
`\label{eq:nondet_actions}`, `\label{eq:parametrized_transition_matrix}`) and the multi-step
damage-horizon safety criterion in Section 4.1 of Tezzele, Carr, Topcu, and Willcox,
*Adaptive planning for risk-aware predictive digital twins* (`arXiv:2407.20490`). In Section 3.1,
`stateDepNondetActionSet` captures the per-state binary-absorbing predicate
(`\label{eq:nondet_actions}` and the state-dependent family $P(u; q(s))$), while
`nondetActionSet` captures the state-invariant single-parameter action set (`q \in (0, 1)`)
parametrizing $P(u^N; q)$ in `\label{eq:parametrized_transition_matrix}`.

Regarding deterministic actions in Section 3.1 (`\label{sec:mdp}`), the membership condition for
$\mathcal{A}^D$ ensures only that each row contains a single entry equal to $1$ (equivalently,
$P(u^D)$ is the transition matrix of a function $f : S \to S$), which is a permutation matrix if
and only if $f$ is bijective (equivalently, $P(u^D)$ is also column-stochastic). Non-bijective
deterministic actions—including the boundary case $P(u^N; 1)$ for $n \ge 2$—belong to
$\mathcal{A}^D$ yet are not permutation matrices; see
`Papers.arxiv_2407_20490.exists_permMatrix_eq_mdpTransitionMatrix_iff`,
`Papers.arxiv_2407_20490.not_exists_permMatrix_of_mem_detActionSet_fin2`, and
`Papers.arxiv_2407_20490.upperBidiagonalTransition_one_not_permMatrix`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2407_20490

/-! ### MDP transition probability matrices -/

section TransitionMatrix

/-- The transition probability matrix associated to an action `u` in an MDP with transition kernel
`P : S → A → PMF S`, whose `(s, s')` entry is the real probability `(P s u s').toReal`. -/
noncomputable def mdpTransitionMatrix {S A : Type*} (P : S → A → PMF S) (u : A) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ (P s u s').toReal

/-- Definitional unfolding of `mdpTransitionMatrix`. -/
theorem mdpTransitionMatrix_def {S A : Type*} (P : S → A → PMF S) (u : A) :
    mdpTransitionMatrix P u = Matrix.of fun s s' ↦ (P s u s').toReal := rfl

@[simp, grind =]
theorem mdpTransitionMatrix_apply {S A : Type*} (P : S → A → PMF S) (u : A) (s s' : S) :
    mdpTransitionMatrix P u s s' = (P s u s').toReal := rfl

/-- Every MDP transition probability matrix on a finite state space is row-stochastic. -/
theorem mdpTransitionMatrix_mem_rowStochastic {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → PMF S) (u : A) :
    mdpTransitionMatrix P u ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun s ↦ PMF.sum_toReal_eq_one (P s u)⟩

/-- Construct a transition kernel `S → PMF S` from a row-stochastic real matrix on a finite state
space. -/
noncomputable def pmfOfRowStochastic {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (hM : M ∈ Matrix.rowStochastic ℝ S) (s : S) : PMF S :=
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal (M s s')) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ Matrix.nonneg_of_mem_rowStochastic hM,
      Matrix.sum_row_of_mem_rowStochastic hM s, ENNReal.ofReal_one]

/-- Definitional unfolding of `pmfOfRowStochastic`. -/
theorem pmfOfRowStochastic_def {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (hM : M ∈ Matrix.rowStochastic ℝ S) (s : S) :
    pmfOfRowStochastic M hM s = PMF.ofFintype (fun s' ↦ ENNReal.ofReal (M s s')) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦ Matrix.nonneg_of_mem_rowStochastic hM,
        Matrix.sum_row_of_mem_rowStochastic hM s, ENNReal.ofReal_one]) := rfl

@[simp, grind =]
theorem pmfOfRowStochastic_apply {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (hM : M ∈ Matrix.rowStochastic ℝ S) (s s' : S) :
    pmfOfRowStochastic M hM s s' = ENNReal.ofReal (M s s') := rfl

/-- The real transition probability of `pmfOfRowStochastic M hM s` at `s'` equals `M s s'`. -/
@[grind =]
theorem pmfOfRowStochastic_toReal {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (hM : M ∈ Matrix.rowStochastic ℝ S) (s s' : S) :
    (pmfOfRowStochastic M hM s s').toReal = M s s' :=
  ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hM)

/-- The MDP transition matrix built from `pmfOfRowStochastic M hM` recovers `M`. -/
@[simp]
theorem mdpTransitionMatrix_pmfOfRowStochastic {S A : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) (hM : M ∈ Matrix.rowStochastic ℝ S) (u : A) :
    mdpTransitionMatrix (fun s (_ : A) ↦ pmfOfRowStochastic M hM s) u = M := by
  ext s s'; rw [mdpTransitionMatrix_apply, pmfOfRowStochastic_toReal]

end TransitionMatrix

/-! ### Deterministic and binary-absorbing non-deterministic action sets -/

section ActionSets

/-- The set `𝒜ᴰ` of deterministic actions: for every state `s`, there exists a successor state
`s'` reached with probability `1`. -/
def detActionSet {S A : Type*} (P : S → A → PMF S) : Set A :=
  {u | ∀ s : S, ∃ s' : S, (P s u s').toReal = 1}

/-- Definitional unfolding of `detActionSet`. -/
theorem detActionSet_def {S A : Type*} (P : S → A → PMF S) :
    detActionSet P = {u | ∀ s : S, ∃ s' : S, (P s u s').toReal = 1} := rfl

@[simp, grind =]
theorem mem_detActionSet_iff {S A : Type*} (P : S → A → PMF S) (u : A) :
    u ∈ detActionSet P ↔ ∀ s : S, ∃ s' : S, (P s u s').toReal = 1 := Iff.rfl

/-- The set of state-dependent binary-absorbing non-deterministic actions (`P(u; q(s))`): there
is a unique absorbing state `sbar` with self-transition probability `1`, and every other state `s`
transitions to two distinct states with probabilities `q(s)` and `1 - q(s)` for some
`q(s) ∈ (0, 1)`. -/
def stateDepNondetActionSet {S A : Type*} (P : S → A → PMF S) : Set A :=
  {u | ∃ sbar : S, (P sbar u sbar).toReal = 1 ∧ (∀ s : S, s ≠ sbar → (P s u s).toReal ≠ 1) ∧
    ∀ s : S, s ≠ sbar → ∃ s' s'' : S, s' ≠ s'' ∧ ∃ q : ℝ, q ∈ Set.Ioo 0 1 ∧
      (P s u s').toReal = q ∧ (P s u s'').toReal = 1 - q}

/-- Definitional unfolding of `stateDepNondetActionSet`. -/
theorem stateDepNondetActionSet_def {S A : Type*} (P : S → A → PMF S) :
    stateDepNondetActionSet P = {u | ∃ sbar : S, (P sbar u sbar).toReal = 1 ∧
      (∀ s : S, s ≠ sbar → (P s u s).toReal ≠ 1) ∧
      ∀ s : S, s ≠ sbar → ∃ s' s'' : S, s' ≠ s'' ∧ ∃ q : ℝ, q ∈ Set.Ioo 0 1 ∧
        (P s u s').toReal = q ∧ (P s u s'').toReal = 1 - q} := rfl

@[simp, grind =]
theorem mem_stateDepNondetActionSet_iff {S A : Type*} (P : S → A → PMF S) (u : A) :
    u ∈ stateDepNondetActionSet P ↔ ∃ sbar : S, (P sbar u sbar).toReal = 1 ∧
      (∀ s : S, s ≠ sbar → (P s u s).toReal ≠ 1) ∧
      ∀ s : S, s ≠ sbar → ∃ s' s'' : S, s' ≠ s'' ∧ ∃ q : ℝ, q ∈ Set.Ioo 0 1 ∧
        (P s u s').toReal = q ∧ (P s u s'').toReal = 1 - q := Iff.rfl

/-- The set `𝒜ᴺ` of state-invariant binary-absorbing non-deterministic actions: there is a unique
absorbing state `sbar` with self-transition probability `1` and a single action-level parameter
`q ∈ (0, 1)` such that every other state transitions to two distinct states with probabilities `q`
and `1 - q`. -/
def nondetActionSet {S A : Type*} (P : S → A → PMF S) : Set A :=
  {u | ∃ sbar : S, ∃ q ∈ Set.Ioo 0 1,
    (P sbar u sbar).toReal = 1 ∧ (∀ s : S, s ≠ sbar → (P s u s).toReal ≠ 1) ∧
    ∀ s : S, s ≠ sbar →
      ∃ s' s'' : S, s' ≠ s'' ∧ (P s u s').toReal = q ∧ (P s u s'').toReal = 1 - q}

/-- Definitional unfolding of `nondetActionSet`. -/
theorem nondetActionSet_def {S A : Type*} (P : S → A → PMF S) :
    nondetActionSet P = {u | ∃ sbar : S, ∃ q ∈ Set.Ioo 0 1, (P sbar u sbar).toReal = 1 ∧
      (∀ s : S, s ≠ sbar → (P s u s).toReal ≠ 1) ∧
      ∀ s : S, s ≠ sbar →
        ∃ s' s'' : S, s' ≠ s'' ∧ (P s u s').toReal = q ∧ (P s u s'').toReal = 1 - q} := rfl

@[simp, grind =]
theorem mem_nondetActionSet_iff {S A : Type*} (P : S → A → PMF S) (u : A) :
    u ∈ nondetActionSet P ↔ ∃ sbar : S, ∃ q ∈ Set.Ioo 0 1, (P sbar u sbar).toReal = 1 ∧
      (∀ s : S, s ≠ sbar → (P s u s).toReal ≠ 1) ∧
      ∀ s : S, s ≠ sbar →
        ∃ s' s'' : S, s' ≠ s'' ∧ (P s u s').toReal = q ∧ (P s u s'').toReal = 1 - q := Iff.rfl

/-- Every state-invariant binary-absorbing non-deterministic action belongs to the state-dependent
binary-absorbing non-deterministic action set. -/
theorem nondetActionSet_subset_stateDepNondetActionSet {S A : Type*} (P : S → A → PMF S) :
    nondetActionSet P ⊆ stateDepNondetActionSet P := by
  rintro u ⟨sbar, q, hq, hsbar, hne, hbin⟩
  exact ⟨sbar, hsbar, hne, fun s hs ↦
    let ⟨s', s'', hs'ne, h1, h2⟩ := hbin s hs; ⟨s', s'', hs'ne, q, hq, h1, h2⟩⟩

private lemma pmf_eq_pure_of_toReal_eq_one {S : Type*} (μ : PMF S) {s' : S}
    (h : (μ s').toReal = 1) : μ = PMF.pure s' := by
  have h1 : μ s' = 1 := by
    rw [← ENNReal.ofReal_toReal (μ.apply_ne_top s'), h, ENNReal.ofReal_one]
  have hsupp : μ.support = {s'} := (μ.apply_eq_one_iff s').1 h1
  ext x
  by_cases hx : x = s'
  · subst hx; simp [h1]
  · simp [(μ.apply_eq_zero_iff x).2 (by simp [hsupp, hx]), hx]

private lemma mdpTransitionMatrix_apply_of_pure {S A : Type*} [DecidableEq S]
    (P : S → A → PMF S) {u : A} {f : S → S} (hf : ∀ s, P s u = PMF.pure (f s)) (s s' : S) :
    mdpTransitionMatrix P u s s' = if f s = s' then 1 else 0 := by
  simp only [mdpTransitionMatrix_apply, hf s, PMF.pure_apply]
  by_cases h : f s = s'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- On a finite state space with at least two states, the deterministic action set and the
state-dependent binary-absorbing non-deterministic action set are disjoint. -/
theorem disjoint_detActionSet_stateDepNondetActionSet {S A : Type*} [Fintype S]
    (hS : 2 ≤ Fintype.card S) (P : S → A → PMF S) :
    Disjoint (detActionSet P) (stateDepNondetActionSet P) := by
  rw [Set.disjoint_left]
  rintro u huD ⟨sbar, _, _, hbin⟩
  have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨s, hsne⟩ := exists_ne sbar
  obtain ⟨s₁, hs₁⟩ := huD s
  obtain ⟨s', s'', hs'ne, q, ⟨hq0, hq1⟩, hs', hs''⟩ := hbin s hsne
  have hpure : P s u = PMF.pure s₁ := pmf_eq_pure_of_toReal_eq_one (P s u) hs₁
  by_cases h1 : s' = s₁
  · have hzero : (P s u s'').toReal = 0 := by simp [hpure, (h1 ▸ hs'ne).symm]
    linarith
  · have hzero : (P s u s').toReal = 0 := by simp [hpure, h1]
    linarith

/-- On a finite state space with at least two states, the deterministic action set and the
state-invariant binary-absorbing non-deterministic action set are disjoint. -/
theorem disjoint_detActionSet_nondetActionSet {S A : Type*} [Fintype S]
    (hS : 2 ≤ Fintype.card S) (P : S → A → PMF S) :
    Disjoint (detActionSet P) (nondetActionSet P) :=
  (disjoint_detActionSet_stateDepNondetActionSet hS P).mono_right
    (nondetActionSet_subset_stateDepNondetActionSet P)

/-- An action is deterministic if and only if its transition kernel is `PMF.pure (f s)` for some
state-update function `f : S → S`. -/
theorem mem_detActionSet_iff_exists_pure {S A : Type*} (P : S → A → PMF S) (u : A) :
    u ∈ detActionSet P ↔ ∃ f : S → S, ∀ s, P s u = PMF.pure (f s) := by
  constructor
  · intro hu
    choose f hf using hu
    exact ⟨f, fun s ↦ pmf_eq_pure_of_toReal_eq_one (P s u) (hf s)⟩
  · rintro ⟨f, hf⟩ s
    exact ⟨f s, by simp [hf s]⟩

/-- An action is deterministic if and only if its transition probability matrix has a single `1`
entry `(f s)` in each row and `0` elsewhere, for some function `f : S → S`. -/
theorem mem_detActionSet_iff_exists_fun {S A : Type*} [DecidableEq S]
    (P : S → A → PMF S) (u : A) :
    u ∈ detActionSet P ↔
      ∃ f : S → S, ∀ s s', mdpTransitionMatrix P u s s' = if f s = s' then 1 else 0 := by
  rw [mem_detActionSet_iff_exists_pure]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, mdpTransitionMatrix_apply_of_pure P hf⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun s ↦ ?_⟩⟩
  exact pmf_eq_pure_of_toReal_eq_one (P s u) (by simpa [mdpTransitionMatrix_apply] using hf s (f s))

/-- Sharp characterization of permutation-matrix deterministic actions: for an action with
deterministic transition function `f : S → S`, the transition matrix `mdpTransitionMatrix P u` is
a permutation matrix if and only if `f` is bijective. -/
theorem exists_permMatrix_eq_mdpTransitionMatrix_iff {S A : Type*} [DecidableEq S]
    (P : S → A → PMF S) {u : A} {f : S → S} (hf : ∀ s, P s u = PMF.pure (f s)) :
    (∃ σ : Equiv.Perm S, mdpTransitionMatrix P u = σ.permMatrix ℝ) ↔ Function.Bijective f := by
  have hentry := mdpTransitionMatrix_apply_of_pure P hf
  constructor
  · rintro ⟨σ, hσ⟩
    have hfeq : f = σ := by
      funext s
      have h1 : mdpTransitionMatrix P u s (f s) = 1 := by rw [hentry, ite_eq_left rfl]
      rw [hσ] at h1
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq] at h1
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at h1
      exact zero_ne_one h1
    rw [hfeq]
    exact σ.bijective
  · intro hbij
    refine ⟨Equiv.ofBijective f hbij, ?_⟩
    ext s s'
    rw [hentry]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Equiv.ofBijective_apply]

/-- A deterministic action on a finite state space has a permutation transition matrix if and only
if its transition matrix is column-stochastic. -/
theorem exists_permMatrix_eq_mdpTransitionMatrix_iff_mem_colStochastic {S A : Type*}
    [Fintype S] [DecidableEq S] (P : S → A → PMF S) {u : A} {f : S → S}
    (hf : ∀ s, P s u = PMF.pure (f s)) :
    (∃ σ : Equiv.Perm S, mdpTransitionMatrix P u = σ.permMatrix ℝ) ↔
      mdpTransitionMatrix P u ∈ Matrix.colStochastic ℝ S := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [hσ]; exact Matrix.permMatrix_mem_colStochastic
  · intro hcol
    rw [exists_permMatrix_eq_mdpTransitionMatrix_iff P hf,
      Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun s' ↦ ?_, rfl⟩
    have hsum : ∑ s : S, mdpTransitionMatrix P u s s' = 1 :=
      Matrix.sum_col_of_mem_colStochastic hcol s'
    by_contra hnsurj; push Not at hnsurj
    have hzero : ∑ s : S, mdpTransitionMatrix P u s s' = 0 := Finset.sum_eq_zero fun s _ ↦ by
      rw [mdpTransitionMatrix_apply_of_pure P hf, ite_eq_right (hnsurj s)]
    linarith

/-- Concrete counterexample on `Fin 2` showing that membership in `detActionSet` does not imply
that the transition matrix is a permutation matrix. -/
theorem not_exists_permMatrix_of_mem_detActionSet_fin2 :
    ∃ (P : Fin 2 → Unit → PMF (Fin 2)),
      () ∈ detActionSet P ∧
      mdpTransitionMatrix P () ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), mdpTransitionMatrix P () = σ.permMatrix ℝ := by
  let P : Fin 2 → Unit → PMF (Fin 2) := fun _ _ ↦ PMF.pure (1 : Fin 2)
  refine ⟨P, (mem_detActionSet_iff_exists_pure P ()).2 ⟨fun _ ↦ 1, fun _ ↦ rfl⟩,
    mdpTransitionMatrix_mem_rowStochastic P (), ?_⟩
  rw [exists_permMatrix_eq_mdpTransitionMatrix_iff P (f := fun _ ↦ (1 : Fin 2)) (fun _ ↦ rfl)]
  exact fun hbij ↦ absurd (hbij.1 (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl) (by decide)

end ActionSets

/-! ### State-invariant upper bidiagonal transition matrices -/

section UpperBidiagonal

/-- State-invariant upper bidiagonal transition matrix `P(uᴺ; q)` of size `n × n`:
each non-terminal row `i` (with `i + 1 < n`) has `1 - q` on the diagonal and `q` on the
superdiagonal `(i, i + 1)`, while the terminal absorbing row `n - 1` has `1` on the diagonal. -/
def upperBidiagonalTransition (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 = n then (if j = i then 1 else 0)
    else if j = i then 1 - q
    else if j.val = i.val + 1 then q
    else 0

/-- Definitional unfolding of `upperBidiagonalTransition`. -/
theorem upperBidiagonalTransition_def (n : ℕ) (q : ℝ) :
    upperBidiagonalTransition n q = Matrix.of fun i j ↦
      if i.val + 1 = n then (if j = i then 1 else 0)
      else if j = i then 1 - q else if j.val = i.val + 1 then q else 0 := rfl

@[simp, grind =]
theorem upperBidiagonalTransition_apply (n : ℕ) (q : ℝ) (i j : Fin n) :
    upperBidiagonalTransition n q i j =
      if i.val + 1 = n then (if j = i then 1 else 0)
      else if j = i then 1 - q else if j.val = i.val + 1 then q else 0 := rfl

/-- Entries of the last (absorbing) row of `upperBidiagonalTransition n q`. -/
theorem upperBidiagonalTransition_apply_last {n : ℕ} (q : ℝ) {i : Fin n} (hi : i.val + 1 = n)
    (j : Fin n) :
    upperBidiagonalTransition n q i j = if j = i then 1 else 0 := by
  simp [upperBidiagonalTransition_apply, hi]

/-- Diagonal entries of `upperBidiagonalTransition n q` on non-last rows. -/
theorem upperBidiagonalTransition_apply_diag {n : ℕ} (q : ℝ) {i : Fin n} (hi : i.val + 1 < n) :
    upperBidiagonalTransition n q i i = 1 - q := by
  simp [upperBidiagonalTransition_apply, Nat.ne_of_lt hi]

/-- Superdiagonal entries of `upperBidiagonalTransition n q`. -/
theorem upperBidiagonalTransition_apply_superdiag {n : ℕ} (q : ℝ) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    upperBidiagonalTransition n q i j = q := by
  have hne1 : i.val + 1 ≠ n := by omega
  have hne2 : j ≠ i := fun h ↦ by subst h; omega
  simp [upperBidiagonalTransition_apply, hne1, hne2, hij]

/-- Off-bidiagonal entries of `upperBidiagonalTransition n q` vanish. -/
theorem upperBidiagonalTransition_apply_other {n : ℕ} (q : ℝ) {i j : Fin n}
    (h1 : j ≠ i) (h2 : j.val ≠ i.val + 1) :
    upperBidiagonalTransition n q i j = 0 := by
  by_cases hlast : i.val + 1 = n <;> simp [upperBidiagonalTransition_apply, hlast, h1, h2]

/-- At `q = 0`, the upper bidiagonal transition matrix equals the identity matrix. -/
@[simp, grind =]
theorem upperBidiagonalTransition_zero (n : ℕ) :
    upperBidiagonalTransition n 0 = 1 := by
  ext i j
  rw [upperBidiagonalTransition_apply, Matrix.one_apply]
  by_cases hlast : i.val + 1 = n <;> by_cases hij : i = j
  · subst hij; simp [hlast]
  · simp [hlast, hij, Ne.symm hij]
  · subst hij; simp [hlast]
  · by_cases hsup : j.val = i.val + 1 <;> simp [hlast, hij, Ne.symm hij, hsup]

private lemma upperBidiagonalTransition_mulVec_apply {n : ℕ} (q : ℝ) (g : Fin n → ℝ) (i : Fin n) :
    (upperBidiagonalTransition n q *ᵥ g) i =
      if h : i.val + 1 < n then (1 - q) * g i + q * g ⟨i.val + 1, h⟩ else g i := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with h
  · let i' : Fin n := ⟨i.val + 1, h⟩
    have hine : i' ≠ i := fun heq ↦ Nat.succ_ne_self i.val (congrArg Fin.val heq)
    rw [← Finset.sum_subset (Finset.subset_univ ({i, i'} : Finset (Fin n)))]
    · rw [Finset.sum_pair hine.symm, upperBidiagonalTransition_apply_diag q h,
        upperBidiagonalTransition_apply_superdiag q rfl]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [upperBidiagonalTransition_apply_other q hk.1 (fun hv ↦ hk.2 (Fin.ext hv)), zero_mul]
  · have hlast : i.val + 1 = n := by omega
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by
        rw [upperBidiagonalTransition_apply_last q hlast, ite_eq_right hk, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      upperBidiagonalTransition_apply_last q hlast, ite_eq_left rfl, one_mul]

private lemma upperBidiagonalTransition_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ) (i j : Fin n) :
    (upperBidiagonalTransition n q * M) i j =
      if h : i.val + 1 < n then (1 - q) * M i j + q * M ⟨i.val + 1, h⟩ j else M i j := by
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    upperBidiagonalTransition_mulVec_apply q (fun k ↦ M k j) i

/-- For every `n : ℕ` and `q ∈ [0, 1]`, `upperBidiagonalTransition n q` is row-stochastic. -/
theorem upperBidiagonalTransition_mem_rowStochastic {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    upperBidiagonalTransition n q ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, funext fun i ↦ ?_⟩
  · rw [upperBidiagonalTransition_apply]; split_ifs <;> linarith [hq.1, hq.2]
  · rw [upperBidiagonalTransition_mulVec_apply]; split_ifs <;> simp

/-- For `n ≥ 2`, `upperBidiagonalTransition n q` is row-stochastic if and only if `q ∈ [0, 1]`. -/
theorem upperBidiagonalTransition_mem_rowStochastic_iff {n : ℕ} (hn : 2 ≤ n) (q : ℝ) :
    upperBidiagonalTransition n q ∈ Matrix.rowStochastic ℝ (Fin n) ↔ q ∈ Set.Icc 0 1 := by
  refine ⟨fun hM ↦ ?_, upperBidiagonalTransition_mem_rowStochastic⟩
  have h0 : 0 ≤ upperBidiagonalTransition n q ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    Matrix.nonneg_of_mem_rowStochastic hM
  have h1 : 0 ≤ upperBidiagonalTransition n q ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    Matrix.nonneg_of_mem_rowStochastic hM
  rw [upperBidiagonalTransition_apply_superdiag q (by simp)] at h0
  rw [upperBidiagonalTransition_apply_diag q (by simp; omega)] at h1
  exact ⟨h0, by linarith⟩

/-- Probability mass function kernel associated with `upperBidiagonalTransition n q` for
`0 ≤ q ≤ 1`. -/
noncomputable def upperBidiagonalPMF (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : Fin n) : PMF (Fin n) :=
  pmfOfRowStochastic (upperBidiagonalTransition n q)
    (upperBidiagonalTransition_mem_rowStochastic ⟨hq0, hq1⟩) i

/-- Definitional unfolding of `upperBidiagonalPMF`. -/
theorem upperBidiagonalPMF_def (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Fin n) :
    upperBidiagonalPMF n hq0 hq1 i =
      pmfOfRowStochastic (upperBidiagonalTransition n q)
        (upperBidiagonalTransition_mem_rowStochastic ⟨hq0, hq1⟩) i := rfl

@[simp, grind =]
theorem upperBidiagonalPMF_toReal (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i j : Fin n) :
    (upperBidiagonalPMF n hq0 hq1 i j).toReal = upperBidiagonalTransition n q i j :=
  pmfOfRowStochastic_toReal (upperBidiagonalTransition n q)
    (upperBidiagonalTransition_mem_rowStochastic ⟨hq0, hq1⟩) i j

/-- For `n ≥ 2` and `q ∈ (0, 1)`, the upper bidiagonal transition kernel belongs to
`nondetActionSet` with unique absorbing state `⟨n - 1, _⟩` and action-level parameter `q`. -/
theorem upperBidiagonalPMF_mem_nondetActionSet {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 1) :
    () ∈ nondetActionSet
      (fun (i : Fin n) (_ : Unit) ↦ upperBidiagonalPMF n (le_of_lt hq.1) (le_of_lt hq.2) i) := by
  let sbar : Fin n := ⟨n - 1, by omega⟩
  refine ⟨sbar, q, hq, ?_, ?_, ?_⟩
  · rw [upperBidiagonalPMF_toReal,
      upperBidiagonalTransition_apply_last q (i := sbar) (by dsimp [sbar]; omega),
      ite_eq_left rfl]
  · intro i hi
    have hlt : i.val + 1 < n := by have hne : i.val ≠ n - 1 := fun hv ↦ hi (Fin.ext hv); omega
    rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_diag q hlt]
    linarith [hq.1]
  · intro i hi
    have hlt : i.val + 1 < n := by have hne : i.val ≠ n - 1 := fun hv ↦ hi (Fin.ext hv); omega
    exact ⟨⟨i.val + 1, hlt⟩, i, fun h ↦ Nat.succ_ne_self i.val (congrArg Fin.val h),
      by rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_superdiag q rfl],
      by rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_diag q hlt]⟩

/-- Concrete strict-separation witness on `Fin 3` (`q(0) = 1 / 4`, `q(1) = 2 / 3`) showing that
an action can belong to `stateDepNondetActionSet` without belonging to `nondetActionSet`. -/
theorem exists_mem_stateDepNondetActionSet_notMem_nondetActionSet :
    ∃ (P : Fin 3 → Unit → PMF (Fin 3)),
      () ∈ stateDepNondetActionSet P ∧ () ∉ nondetActionSet P := by
  let qf : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 2 / 3
  have hqf : ∀ i, qf i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    dsimp [qf]; split_ifs <;> constructor <;> norm_num
  let P : Fin 3 → Unit → PMF (Fin 3) := fun i _ ↦
    upperBidiagonalPMF 3 (le_of_lt (hqf i).1) (le_of_lt (hqf i).2) i
  have hval : ∀ i j : Fin 3, (P i () j).toReal = upperBidiagonalTransition 3 (qf i) i j :=
    fun i j ↦ upperBidiagonalPMF_toReal 3 _ _ i j
  refine ⟨P, ⟨2, ?_, ?_, ?_⟩, ?_⟩
  · rw [hval, upperBidiagonalTransition_apply_last _ (i := (2 : Fin 3)) rfl, ite_eq_left rfl]
  · intro i hi
    have hlt : i.val + 1 < 3 := by have hne : i.val ≠ 2 := fun hv ↦ hi (Fin.ext hv); omega
    rw [hval, upperBidiagonalTransition_apply_diag _ hlt]; linarith [(hqf i).1]
  · intro i hi
    have hlt : i.val + 1 < 3 := by have hne : i.val ≠ 2 := fun hv ↦ hi (Fin.ext hv); omega
    refine ⟨⟨i.val + 1, hlt⟩, i, fun h ↦ Nat.succ_ne_self i.val (congrArg Fin.val h),
      qf i, hqf i, ?_, ?_⟩
    · rw [hval, upperBidiagonalTransition_apply_superdiag _ rfl]
    · rw [hval, upperBidiagonalTransition_apply_diag _ hlt]
  · rintro ⟨sbar, q, hq, hsbar, _, hbin⟩
    by_cases hsbar2 : sbar = 2
    · subst hsbar2
      obtain ⟨s0, _, _, h0, _⟩ := hbin 0 (by decide)
      obtain ⟨s1, _, _, h1, _⟩ := hbin 1 (by decide)
      rw [hval, upperBidiagonalTransition_apply] at h0 h1
      fin_cases s0 <;> fin_cases s1 <;> norm_num [qf] at h0 h1 <;> linarith [hq.1]
    · have hlt : sbar.val + 1 < 3 := by
        have hne : sbar.val ≠ 2 := fun hv ↦ hsbar2 (Fin.ext hv); omega
      rw [hval, upperBidiagonalTransition_apply_diag _ hlt] at hsbar
      linarith [(hqf sbar).1]

/-- Strict inclusion `nondetActionSet P ⊂ stateDepNondetActionSet P` realized on `Fin 3`. -/
theorem exists_nondetActionSet_ssubset_stateDepNondetActionSet :
    ∃ (P : Fin 3 → Unit → PMF (Fin 3)), nondetActionSet P ⊂ stateDepNondetActionSet P :=
  let ⟨P, hmem, hnot⟩ := exists_mem_stateDepNondetActionSet_notMem_nondetActionSet
  ⟨P, Set.ssubset_iff_subset_ne.2
    ⟨nondetActionSet_subset_stateDepNondetActionSet P, fun heq ↦ hnot (heq ▸ hmem)⟩⟩

/-- At `q = 1`, the upper bidiagonal transition kernel is deterministic (belongs to
`detActionSet`). -/
theorem upperBidiagonalPMF_one_mem_detActionSet (n : ℕ) :
    () ∈ detActionSet
      (fun (i : Fin n) (_ : Unit) ↦ upperBidiagonalPMF n zero_le_one le_rfl i) := by
  intro i
  by_cases hlast : i.val + 1 = n
  · exact ⟨i, by rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_last 1 hlast,
      ite_eq_left rfl]⟩
  · exact ⟨⟨i.val + 1, by omega⟩, by
      rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_superdiag 1 rfl]⟩

/-- For `n ≥ 2`, `upperBidiagonalTransition n 1` is deterministic and row-stochastic, yet is not a
permutation matrix (both states `n - 2` and `n - 1` transition deterministically to `n - 1`). -/
theorem upperBidiagonalTransition_one_not_permMatrix {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ σ : Equiv.Perm (Fin n), upperBidiagonalTransition n 1 = σ.permMatrix ℝ := by
  let P : Fin n → Unit → PMF (Fin n) := fun i _ ↦ upperBidiagonalPMF n zero_le_one le_rfl i
  let f : Fin n → Fin n := fun i ↦ if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i
  have hf : ∀ i, P i () = PMF.pure (f i) := fun i ↦ by
    apply pmf_eq_pure_of_toReal_eq_one; dsimp only [P, f]; split_ifs with h
    · rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_superdiag 1 rfl]
    · rw [upperBidiagonalPMF_toReal, upperBidiagonalTransition_apply_last 1 (by omega),
        ite_eq_left rfl]
  have hmat : mdpTransitionMatrix P () = upperBidiagonalTransition n 1 := by ext i j; simp [P]
  rw [← hmat, exists_permMatrix_eq_mdpTransitionMatrix_iff P hf]
  intro hbij
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hfab : f a = f b := by
    dsimp only [f]
    rw [dite_eq_left (by dsimp [a]; omega), dite_eq_right (by dsimp [b]; omega)]
    exact Fin.ext (by dsimp [a, b]; omega)
  exact absurd (congrArg Fin.val (hbij.1 hfab)) (by dsimp [a, b]; omega)

/-- `upperBidiagonalTransition n q` vanishes strictly below the main diagonal. -/
theorem upperBidiagonalTransition_eq_zero_of_lt {n : ℕ} (q : ℝ) {i j : Fin n} (hij : j < i) :
    upperBidiagonalTransition n q i j = 0 :=
  upperBidiagonalTransition_apply_other q (ne_of_lt hij) (by have h : j.val < i.val := hij; omega)

/-- `upperBidiagonalTransition n q` is upper triangular. -/
theorem upperBidiagonalTransition_isUpperTriangular (n : ℕ) (q : ℝ) :
    (upperBidiagonalTransition n q).IsUpperTriangular :=
  fun _ _ hij ↦ upperBidiagonalTransition_eq_zero_of_lt q hij

/-- For `n ≥ 1`, the determinant of `upperBidiagonalTransition n q` equals `(1 - q) ^ (n - 1)`. -/
theorem det_upperBidiagonalTransition {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    (upperBidiagonalTransition n q).det = (1 - q) ^ (n - 1) := by
  rw [Matrix.det_of_isUpperTriangular (upperBidiagonalTransition_isUpperTriangular n q)]
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ upperBidiagonalTransition n q i i)
    (Finset.mem_univ last),
    upperBidiagonalTransition_apply_last q (by dsimp [last]; omega), ite_eq_left rfl, one_mul]
  have hprod : ∏ i ∈ Finset.univ.erase last, upperBidiagonalTransition n q i i =
      ∏ _i ∈ Finset.univ.erase last, (1 - q) := Finset.prod_congr rfl fun i hi ↦
    upperBidiagonalTransition_apply_diag q (by
      have hval : i.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h); omega)
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ last),
    Finset.card_univ, Fintype.card_fin]

end UpperBidiagonal

/-! ### Exact `t`-step powers of `upperBidiagonalTransition` -/

section Powers

/-- Exact binomial formula for the non-last-column entries of `(upperBidiagonalTransition n q) ^ t`.
For any `j` with `j.val + 1 < n`, entry `(i, j)` equals
`C(t, j - i) * q ^ (j - i) * (1 - q) ^ (t - (j - i))` if `i ≤ j`, and `0` otherwise. -/
theorem upperBidiagonalTransition_pow_apply_of_lt {n : ℕ} (q : ℝ) (t : ℕ) {i j : Fin n}
    (hj : j.val + 1 < n) :
    ((upperBidiagonalTransition n q) ^ t) i j =
      if i ≤ j then
        (t.choose (j.val - i.val) : ℝ) * q ^ (j.val - i.val) *
          (1 - q) ^ (t - (j.val - i.val))
      else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hij : i ≤ j
    · by_cases heq : i = j
      · subst heq; simp
      · have hpos : 0 < j.val - i.val := by
          have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))
          omega
        simp [hij, heq, Nat.choose_eq_zero_of_lt hpos]
    · simp [hij, show i ≠ j from fun h ↦ hij (le_of_eq h)]
  | succ t ih =>
    rw [pow_succ', upperBidiagonalTransition_mul_apply]
    by_cases hi : i.val + 1 < n
    · rw [dite_eq_left hi, ih, ih]
      let i' : Fin n := ⟨i.val + 1, hi⟩
      by_cases hij : i ≤ j
      · rw [ite_eq_left hij, ite_eq_left hij]
        by_cases heq : i = j
        · subst heq
          have hnot : ¬ (i' ≤ i) := fun hle ↦ by
            have hv : i'.val ≤ i.val := hle; dsimp [i'] at hv; omega
          rw [ite_eq_right hnot]; simp [pow_succ']
        · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))
          have hi'j : i' ≤ j := by change i'.val ≤ j.val; dsimp [i']; omega
          rw [ite_eq_left hi'j]
          let k : ℕ := j.val - i.val - 1
          have hd : j.val - i.val = k + 1 := by dsimp [k]; omega
          have hd' : j.val - i'.val = k := by dsimp [i', k]; omega
          rw [hd, hd']
          simp only [Nat.choose_succ_succ, Nat.cast_add]
          by_cases htk : t < k
          · simp [Nat.choose_eq_zero_of_lt htk, Nat.choose_eq_zero_of_lt (by omega : t < k + 1)]
          · by_cases htk_eq : t = k
            · rw [htk_eq]; simp [pow_succ']
            · have hsub1 : t + 1 - (k + 1) = (t - (k + 1)) + 1 := by omega
              have hsub2 : t - k = (t - (k + 1)) + 1 := by omega
              rw [hsub1, hsub2, pow_succ (1 - q), pow_succ q]; ring
      · have hnot : ¬ (i' ≤ j) := fun hle ↦
          hij (le_trans (by change i.val ≤ i'.val; dsimp [i']; omega) hle)
        rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hnot]; ring
    · rw [dite_eq_right hi, ih]
      have hnot : ¬ (i ≤ j) := fun hle ↦ by have hv : i.val ≤ j.val := hle; omega
      rw [ite_eq_right hnot, ite_eq_right hnot]

/-- Exact formula for the absorption probability (last column) of
`(upperBidiagonalTransition n q) ^ t` from any initial state `i`. -/
theorem upperBidiagonalTransition_pow_apply_last {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℕ) (i : Fin n) :
    ((upperBidiagonalTransition n q) ^ t) i ⟨n - 1, by omega⟩ =
      1 - ∑ m ∈ Finset.range (n - 1 - i.val),
        (t.choose m : ℝ) * q ^ m * (1 - q) ^ (t - m) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hpow : (upperBidiagonalTransition n q) ^ t ∈ Matrix.rowStochastic ℝ (Fin n) :=
    Submonoid.pow_mem (Matrix.rowStochastic ℝ (Fin n))
      (upperBidiagonalTransition_mem_rowStochastic ⟨hq0, hq1⟩) t
  have hrow : ∑ j : Fin n, ((upperBidiagonalTransition n q) ^ t) i j = 1 :=
    Matrix.sum_row_of_mem_rowStochastic hpow i
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ ((upperBidiagonalTransition n q) ^ t) i j) (Finset.mem_univ last)] at hrow
  have hsum_erase :
      ∑ j ∈ Finset.univ.erase last, ((upperBidiagonalTransition n q) ^ t) i j =
        ∑ m ∈ Finset.range (n - 1 - i.val),
          (t.choose m : ℝ) * q ^ m * (1 - q) ^ (t - m) := by
    have hsplit :
        ∑ j ∈ Finset.univ.erase last, ((upperBidiagonalTransition n q) ^ t) i j =
          ∑ j ∈ (Finset.univ.erase last).filter (fun j ↦ i ≤ j),
            (t.choose (j.val - i.val) : ℝ) * q ^ (j.val - i.val) *
              (1 - q) ^ (t - (j.val - i.val)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hv : j.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
      exact upperBidiagonalTransition_pow_apply_of_lt q t (by omega)
    rw [hsplit]
    refine Finset.sum_nbij (fun j ↦ j.val - i.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_range] at hj ⊢
      have hv : j.val ≠ n - 1 := fun h ↦ hj.1 (Fin.ext h); omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      have heq' : j₁.val - i.val = j₂.val - i.val := heq
      have hle₁ : i.val ≤ j₁.val := hj₁.2; have hle₂ : i.val ≤ j₂.val := hj₂.2
      exact Fin.ext (by omega)
    · intro m hm
      simp only [Finset.coe_range, Set.mem_Iio] at hm
      refine ⟨⟨i.val + m, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun heq ↦ by have hv : i.val + m = n - 1 := congrArg Fin.val heq; omega,
        by change i.val ≤ i.val + m; omega⟩
  linarith

end Powers

/-! ### Time-varying products, stochastic monotonicity, and multi-step safety bounds -/

section TimeVaryingAndMonotonicity

/-- Product of time-varying state-invariant upper bidiagonal transition matrices along a list of
damage probabilities `qs : List ℝ`. -/
def upperBidiagonalProd (n : ℕ) (qs : List ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (qs.map (upperBidiagonalTransition n)).prod

/-- Definitional unfolding of `upperBidiagonalProd`. -/
theorem upperBidiagonalProd_def (n : ℕ) (qs : List ℝ) :
    upperBidiagonalProd n qs = (qs.map (upperBidiagonalTransition n)).prod := rfl

@[simp, grind =]
theorem upperBidiagonalProd_nil (n : ℕ) : upperBidiagonalProd n [] = 1 := rfl

@[simp, grind =]
theorem upperBidiagonalProd_cons (n : ℕ) (q : ℝ) (qs : List ℝ) :
    upperBidiagonalProd n (q :: qs) =
      upperBidiagonalTransition n q * upperBidiagonalProd n qs := rfl

/-- Constant damage probability `q` over `t` steps recovers the `t`-th matrix power. -/
@[simp, grind =]
theorem upperBidiagonalProd_replicate (n t : ℕ) (q : ℝ) :
    upperBidiagonalProd n (List.replicate t q) = (upperBidiagonalTransition n q) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.replicate_succ, upperBidiagonalProd_cons, ih, pow_succ']

/-- If every probability in `qs` lies in `[0, 1]`, then `upperBidiagonalProd n qs` is
row-stochastic. -/
theorem upperBidiagonalProd_mem_rowStochastic {n : ℕ} {qs : List ℝ}
    (hqs : ∀ q ∈ qs, q ∈ Set.Icc 0 1) :
    upperBidiagonalProd n qs ∈ Matrix.rowStochastic ℝ (Fin n) := by
  induction qs with
  | nil => rw [upperBidiagonalProd_nil]; exact Submonoid.one_mem _
  | cons q qs ih =>
    rw [upperBidiagonalProd_cons]
    exact Submonoid.mul_mem _
      (upperBidiagonalTransition_mem_rowStochastic (hqs q List.mem_cons_self))
      (ih fun r hr ↦ hqs r (List.mem_cons_of_mem q hr))

/-- Stochastic monotonicity in the state index: for `q ∈ [0, 1]`, the upper bidiagonal transition
operator preserves monotone functions `g : Fin n → ℝ`. -/
theorem upperBidiagonalTransition_mulVec_mono_state {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    {g : Fin n → ℝ} (hg : Monotone g) :
    Monotone (upperBidiagonalTransition n q *ᵥ g) := by
  intro i j hij
  rw [upperBidiagonalTransition_mulVec_apply, upperBidiagonalTransition_mulVec_apply]
  have hq0 : 0 ≤ q := hq.1
  have hq1 : 0 ≤ 1 - q := by linarith [hq.2]
  split_ifs with hi hj
  · have h1 : g i ≤ g j := hg hij
    have h2 : g ⟨i.val + 1, hi⟩ ≤ g ⟨j.val + 1, hj⟩ :=
      hg (by change i.val + 1 ≤ j.val + 1; exact Nat.add_le_add_right hij 1)
    nlinarith
  · have h1 : g i ≤ g j := hg hij
    have h2 : g ⟨i.val + 1, hi⟩ ≤ g j := hg (by change i.val + 1 ≤ j.val; omega)
    nlinarith
  · exfalso; have hle : i.val ≤ j.val := hij; omega
  · exact hg hij

/-- Stochastic monotonicity in the damage probability `q`: increasing `q` increases the expected
value of any monotone function `g : Fin n → ℝ`. -/
theorem upperBidiagonalTransition_mulVec_mono_param {n : ℕ} {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
    {g : Fin n → ℝ} (hg : Monotone g) (i : Fin n) :
    (upperBidiagonalTransition n q₁ *ᵥ g) i ≤ (upperBidiagonalTransition n q₂ *ᵥ g) i := by
  rw [upperBidiagonalTransition_mulVec_apply, upperBidiagonalTransition_mulVec_apply]
  split_ifs with hi
  · have hstep : g i ≤ g ⟨i.val + 1, hi⟩ := hg (by change i.val ≤ i.val + 1; omega)
    nlinarith
  · exact le_rfl

/-- Stochastic monotonicity of a time-varying upper bidiagonal product in the state index. -/
theorem upperBidiagonalProd_mulVec_mono_state {n : ℕ} {qs : List ℝ}
    (hqs : ∀ q ∈ qs, q ∈ Set.Icc 0 1) {g : Fin n → ℝ} (hg : Monotone g) :
    Monotone (upperBidiagonalProd n qs *ᵥ g) := by
  induction qs with
  | nil => simpa using hg
  | cons q qs ih =>
    rw [upperBidiagonalProd_cons, ← Matrix.mulVec_mulVec]
    exact upperBidiagonalTransition_mulVec_mono_state (hqs q List.mem_cons_self)
      (ih fun r hr ↦ hqs r (List.mem_cons_of_mem q hr))

/-- Multi-step stochastic monotonicity in the parameter sequence: if `g : Fin n → ℝ` is monotone
and `qs₁`, `qs₂` have equal length with entries in `[0, 1]` satisfying `qs₁[k] ≤ qs₂[k]` at every
step, then `(upperBidiagonalProd n qs₁ *ᵥ g) i ≤ (upperBidiagonalProd n qs₂ *ᵥ g) i`. -/
theorem upperBidiagonalProd_mulVec_mono_param {n : ℕ} {qs₁ qs₂ : List ℝ}
    (hlen : qs₁.length = qs₂.length)
    (hqs₁ : ∀ q ∈ qs₁, q ∈ Set.Icc 0 1) (hqs₂ : ∀ q ∈ qs₂, q ∈ Set.Icc 0 1)
    (hle : ∀ (k : ℕ) (hk₁ : k < qs₁.length) (hk₂ : k < qs₂.length), qs₁[k]'hk₁ ≤ qs₂[k]'hk₂)
    {g : Fin n → ℝ} (hg : Monotone g) (i : Fin n) :
    (upperBidiagonalProd n qs₁ *ᵥ g) i ≤ (upperBidiagonalProd n qs₂ *ᵥ g) i := by
  induction qs₁ generalizing qs₂ i with
  | nil =>
    cases qs₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons q₁ tl₁ ih =>
    cases qs₂ with
    | nil => simp at hlen
    | cons q₂ tl₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [upperBidiagonalProd_cons, upperBidiagonalProd_cons,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hq12 : q₁ ≤ q₂ := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have htl1 : ∀ q ∈ tl₁, q ∈ Set.Icc 0 1 := fun r hr ↦ hqs₁ r (List.mem_cons_of_mem q₁ hr)
      have htl2 : ∀ q ∈ tl₂, q ∈ Set.Icc 0 1 := fun r hr ↦ hqs₂ r (List.mem_cons_of_mem q₂ hr)
      have htle : ∀ (k : ℕ) (hk₁ : k < tl₁.length) (hk₂ : k < tl₂.length),
          tl₁[k]'hk₁ ≤ tl₂[k]'hk₂ := fun k hk₁ hk₂ ↦
        hle (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)
      have hstep1 :
          (upperBidiagonalTransition n q₁ *ᵥ (upperBidiagonalProd n tl₁ *ᵥ g)) i ≤
            (upperBidiagonalTransition n q₁ *ᵥ (upperBidiagonalProd n tl₂ *ᵥ g)) i := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih hlen htl1 htl2 htle j) ?_
        exact Matrix.nonneg_of_mem_rowStochastic
          (upperBidiagonalTransition_mem_rowStochastic (hqs₁ q₁ List.mem_cons_self))
      exact hstep1.trans
        (upperBidiagonalTransition_mulVec_mono_param hq12
          (upperBidiagonalProd_mulVec_mono_state htl2 hg) i)

/-- The `t`-step absorption probability into the terminal damage state `⟨n - 1, _⟩` is monotone
in the damage probability `q ∈ [0, 1]`. -/
theorem upperBidiagonalTransition_pow_last_mono_param {n : ℕ} (hn : 1 ≤ n)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) (t : ℕ) (i : Fin n) :
    ((upperBidiagonalTransition n q₁) ^ t) i ⟨n - 1, by omega⟩ ≤
      ((upperBidiagonalTransition n q₂) ^ t) i ⟨n - 1, by omega⟩ := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let g : Fin n → ℝ := fun j ↦ if j = last then 1 else 0
  have hg : Monotone g := fun a b hab ↦ by
    dsimp only [g]; split_ifs with ha hb
    · exact le_rfl
    · exfalso; have hle : a.val ≤ b.val := hab
      have haval : a.val = n - 1 := congrArg Fin.val ha
      have hbne : b.val ≠ n - 1 := fun h ↦ hb (Fin.ext h); omega
    · exact zero_le_one
    · exact le_rfl
  have heval : ∀ (M : Matrix (Fin n) (Fin n) ℝ), (M *ᵥ g) i = M i last := fun M ↦ by
    simp [Matrix.mulVec, dotProduct, g]
  rw [← heval ((upperBidiagonalTransition n q₁) ^ t),
    ← heval ((upperBidiagonalTransition n q₂) ^ t),
    ← upperBidiagonalProd_replicate, ← upperBidiagonalProd_replicate]
  refine upperBidiagonalProd_mulVec_mono_param (by simp) ?_ ?_ (fun _ _ _ ↦ by simp [hq12]) hg i
  · intro q hq; rw [(List.mem_replicate.1 hq).2]; exact ⟨hq₁, hq12.trans hq₂⟩
  · intro q hq; rw [(List.mem_replicate.1 hq).2]; exact ⟨hq₁.trans hq12, hq₂⟩

/-- Almost-sure safety bound for time-varying damage sequences: if the number of nonzero damage
probabilities in `qs` is strictly less than `j.val - i.val`, then transitioning from state `i` to
state `j` along `qs` has probability `0`. -/
theorem upperBidiagonalProd_apply_eq_zero_of_count_nonzero_lt {n : ℕ} (qs : List ℝ)
    {i j : Fin n} (hcount : (qs.filter (fun q ↦ decide (q ≠ 0))).length < j.val - i.val) :
    upperBidiagonalProd n qs i j = 0 := by
  induction qs generalizing i with
  | nil =>
    rw [upperBidiagonalProd_nil, Matrix.one_apply,
      ite_eq_right (fun heq ↦ by subst heq; simp at hcount)]
  | cons q qs ih =>
    rw [upperBidiagonalProd_cons]
    by_cases hq : q = 0
    · subst hq; rw [upperBidiagonalTransition_zero, one_mul]; exact ih (by simpa using hcount)
    · rw [upperBidiagonalTransition_mul_apply]
      have hfilt : ((q :: qs).filter (fun r ↦ decide (r ≠ 0))).length =
          (qs.filter (fun r ↦ decide (r ≠ 0))).length + 1 := by
        rw [List.filter_cons_of_pos (by simp [hq]), List.length_cons]
      rw [hfilt] at hcount
      split_ifs with hi
      · have h1 : upperBidiagonalProd n qs i j = 0 := ih (by omega)
        have h2 : upperBidiagonalProd n qs ⟨i.val + 1, hi⟩ j = 0 := by
          apply ih; change (qs.filter (fun r ↦ decide (r ≠ 0))).length < j.val - (i.val + 1)
          omega
        rw [h1, h2, mul_zero, mul_zero, add_zero]
      · exact ih (by omega)

/-- If the decision horizon `qs.length` is strictly smaller than the number of remaining damage
transitions `(n - 1) - i.val`, the terminal failure state is unreachable (probability `0`). -/
theorem upperBidiagonalProd_last_eq_zero_of_length_lt {n : ℕ} (hn : 1 ≤ n) (qs : List ℝ)
    (i : Fin n) (hlen : qs.length < (n - 1) - i.val) :
    upperBidiagonalProd n qs i ⟨n - 1, by omega⟩ = 0 :=
  upperBidiagonalProd_apply_eq_zero_of_count_nonzero_lt qs
    (lt_of_le_of_lt (List.length_filter_le _ _) hlen)

/-- If every step in `qs` has zero damage probability (`q = 0`) and `i` is not yet the terminal
state, the terminal failure state is reached with probability `0`. -/
theorem upperBidiagonalProd_last_eq_zero_of_all_zero {n : ℕ} (qs : List ℝ) {i : Fin n}
    (hi : i.val + 1 < n) (hzero : ∀ q ∈ qs, q = 0) :
    upperBidiagonalProd n qs i ⟨n - 1, by omega⟩ = 0 := by
  apply upperBidiagonalProd_apply_eq_zero_of_count_nonzero_lt
  have hnil : qs.filter (fun q ↦ decide (q ≠ 0)) = [] :=
    List.filter_eq_nil_iff.2 fun q hq ↦ by simp [hzero q hq]
  rw [hnil]; change 0 < (n - 1) - i.val; omega

/-- Converse lower bound on catastrophic failure probability: if all step damage probabilities in
`qs` lie in `[qmin, 1]` with `0 ≤ qmin` and the horizon length is at least `(n - 1) - i.val`,
then the failure probability from state `i` is at least `qmin ^ ((n - 1) - i.val)`. -/
theorem upperBidiagonalProd_last_ge_pow_of_le {n : ℕ} (hn : 1 ≤ n) (qs : List ℝ)
    {qmin : ℝ} (hqmin : 0 ≤ qmin)
    (hqs : ∀ q ∈ qs, q ∈ Set.Icc qmin 1)
    (i : Fin n) (hlen : (n - 1) - i.val ≤ qs.length) :
    qmin ^ ((n - 1) - i.val) ≤ upperBidiagonalProd n qs i ⟨n - 1, by omega⟩ := by
  induction qs generalizing i with
  | nil =>
    have hzero : (n - 1) - i.val = 0 := by simp at hlen; omega
    have hi : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by omega)
    rw [hzero, pow_zero, hi, upperBidiagonalProd_nil, Matrix.one_apply_eq]
  | cons q qs ih =>
    rw [upperBidiagonalProd_cons, upperBidiagonalTransition_mul_apply]
    have hq_mem : q ∈ Set.Icc qmin 1 := hqs q List.mem_cons_self
    have htl : ∀ r ∈ qs, r ∈ Set.Icc qmin 1 := fun r hr ↦ hqs r (List.mem_cons_of_mem q hr)
    have htl01 : ∀ r ∈ qs, r ∈ Set.Icc 0 1 := fun r hr ↦ ⟨hqmin.trans (htl r hr).1, (htl r hr).2⟩
    have hnn_prod : 0 ≤ upperBidiagonalProd n qs i ⟨n - 1, by omega⟩ :=
      Matrix.nonneg_of_mem_rowStochastic (upperBidiagonalProd_mem_rowStochastic htl01)
    split_ifs with hi
    · have hlen' : (n - 1) - (⟨i.val + 1, hi⟩ : Fin n).val ≤ qs.length := by
        simp only [List.length_cons] at hlen; change (n - 1) - (i.val + 1) ≤ qs.length; omega
      have hih : qmin ^ ((n - 1) - (i.val + 1)) ≤
          upperBidiagonalProd n qs ⟨i.val + 1, hi⟩ ⟨n - 1, by omega⟩ :=
        ih htl ⟨i.val + 1, hi⟩ hlen'
      have hfirst_nn : 0 ≤ (1 - q) * upperBidiagonalProd n qs i ⟨n - 1, by omega⟩ :=
        mul_nonneg (by linarith [hq_mem.2]) hnn_prod
      rw [show (n - 1) - i.val = ((n - 1) - (i.val + 1)) + 1 by omega, pow_succ']
      have hmul : qmin * qmin ^ ((n - 1) - (i.val + 1)) ≤
          q * upperBidiagonalProd n qs ⟨i.val + 1, hi⟩ ⟨n - 1, by omega⟩ :=
        mul_le_mul hq_mem.1 hih (pow_nonneg hqmin _) (hqmin.trans hq_mem.1)
      linarith
    · exact ih htl i (by omega)

/-- Strict positivity of failure probability when every step has damage probability at least
`qmin > 0` and the horizon is at least `(n - 1) - i.val`. -/
theorem upperBidiagonalProd_last_pos_of_pos {n : ℕ} (hn : 1 ≤ n) (qs : List ℝ)
    {qmin : ℝ} (hqmin : 0 < qmin)
    (hqs : ∀ q ∈ qs, q ∈ Set.Icc qmin 1)
    (i : Fin n) (hlen : (n - 1) - i.val ≤ qs.length) :
    0 < upperBidiagonalProd n qs i ⟨n - 1, by omega⟩ :=
  lt_of_lt_of_le (pow_pos hqmin _)
    (upperBidiagonalProd_last_ge_pow_of_le hn qs (le_of_lt hqmin) hqs i hlen)

end TimeVaryingAndMonotonicity

end Papers.arxiv_2407_20490
