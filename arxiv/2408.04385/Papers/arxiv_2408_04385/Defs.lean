module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Dima, Simon Fischer, Jobst Heitzig,
   Joss Oliver, "Non-maximizing policies that fulfill multi-criterion aspirations in
   expectation", arXiv:2408.04385 (v2), https://arxiv.org/abs/2408.04385, DOI:
   https://doi.org/10.1007/978-3-031-73903-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Acyclic Environments, Policies, and Discrete Expectations

Foundational discrete PMF expectation operators, finite acyclic Markov Decision Process
environments without scalar rewards, step-bound functions $\ell(s)$ and $\rho(s)$, and
memory-based, Markovian, and pure Markovian policy carriers, formalizing the first half of
Section 2 of Dima, Fischer, Heitzig, and Oliver (`arXiv:2408.04385v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04385.pmfSupport`, `Papers.arxiv_2408_04385.pmfExpect`: positive-support
  PMF restriction and discrete vector-valued expectation $\mathbb{E}_{x \sim p}[g(x)]$.
- `Papers.arxiv_2408_04385.Environment`: finite acyclic MDP environment
  $E = (\mathcal{S}, s_0, \mathcal{S}_\top, \mathcal{A}, \mathcal{T})$ without scalar rewards.
- `Papers.arxiv_2408_04385.Environment.maxStepsToTerm`, `Environment.minStepsFromInit`: maximal
  remaining steps $\ell(s) \ge 1$ and minimal steps from $s_0$ $\rho(s) \ge 0$.
- `Papers.arxiv_2408_04385.MemoryPolicy`, `MarkovPolicy`, `PureMarkovPolicy`: memory-based,
  Markovian (memoryless), and pure deterministic Markovian policies.
- `Papers.arxiv_2408_04385.EvalFn`: multi-criterion evaluation function
  $f : (\mathcal{S} \setminus \mathcal{S}_\top) \times \mathcal{A} \times
  (\mathcal{S} \setminus \{s_0\}) \to \mathbb{R}^d$.

## Source correspondence

`MAIN.tex` (`arXiv:2408.04385v2`, Section 2, lines 109–160, and
Section 5 step-count definitions, line 548):
- Environment & acyclicity (lines 112–125): `Environment`, `Environment.Step`,
  `Environment.wellFounded_inv_step`, `Environment.wellFounded_step`.
- Step bounds $\ell(s), \rho(s)$ (line 548): `Environment.maxStepsToTerm`,
  `Environment.minStepsFromInit`.
- Policies $\Pi_{\mathcal{M}}, \Pi^0, \Pi^p$ & evaluation function (lines 134–160):
  `MemoryPolicy`, `MarkovPolicy`, `PureMarkovPolicy`, `EvalFn`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_04385

open Set

/-! ### Discrete PMF Expectations in Normed Vector Spaces -/

section PMFExpect

variable {α : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restriction of a `PMF` to its positive-probability support `{x : α // p x ≠ 0}`. -/
noncomputable def pmfSupport (p : PMF α) : PMF {x : α // p x ≠ 0} :=
  ⟨fun x ↦ p x.1, by
    have h := p.property
    rw [← Subtype.val_injective.hasSum_iff] at h
    · exact h
    · intro x hx
      by_contra hne
      exact hx ⟨⟨x, hne⟩, rfl⟩⟩

@[simp]
theorem pmfSupport_apply (p : PMF α) (x : {x : α // p x ≠ 0}) :
    pmfSupport p x = p x.1 := by
  rfl

/-- Expectation $\mathbb{E}_{x \sim p}[g(x)] = \sum'_x p(x)\,g(x)$ of a vector-valued function
with respect to a discrete probability mass function. -/
noncomputable def pmfExpect (p : PMF α) (g : α → V) : V :=
  ∑' x : α, (p x).toReal • g x

theorem pmfExpect_def (p : PMF α) (g : α → V) :
    pmfExpect p g = ∑' x : α, (p x).toReal • g x := by
  rfl

@[simp]
theorem pmfExpect_apply_fintype [Fintype α] (p : PMF α) (g : α → V) :
    pmfExpect p g = ∑ x : α, (p x).toReal • g x := by
  exact tsum_fintype _

@[simp]
theorem pmfExpect_pure (a : α) (g : α → V) :
    pmfExpect (PMF.pure a) g = g a := by
  classical
  rw [pmfExpect_def, tsum_eq_single a]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

@[simp]
theorem pmfExpect_const [Finite α] (p : PMF α) (c : V) :
    pmfExpect p (fun _ ↦ c) = c := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [pmfExpect_apply_fintype, ← Finset.sum_smul]
  have hsum : ∑ x : α, (p x).toReal = 1 := by
    have h1 : ∑ x : α, p x = 1 := by simpa [tsum_fintype] using p.tsum_coe
    have htop : ∀ x ∈ (Finset.univ : Finset α), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
    have htr := (ENNReal.toReal_sum htop).symm
    rw [h1, ENNReal.toReal_one] at htr
    exact htr
  rw [hsum, one_smul]

theorem pmfExpect_congr_support {p : PMF α} {g₁ g₂ : α → V}
    (h : ∀ x, p x ≠ 0 → g₁ x = g₂ x) :
    pmfExpect p g₁ = pmfExpect p g₂ := by
  rw [pmfExpect_def, pmfExpect_def]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : p x = 0
  · simp [hx]
  · rw [h x hx]

theorem pmfExpect_add [Finite α] (p : PMF α) (g₁ g₂ : α → V) :
    pmfExpect p (fun x ↦ g₁ x + g₂ x) = pmfExpect p g₁ + pmfExpect p g₂ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  simp only [pmfExpect_apply_fintype, smul_add, Finset.sum_add_distrib]

theorem pmfExpect_smul [Finite α] (p : PMF α) (r : ℝ) (g : α → V) :
    pmfExpect p (fun x ↦ r • g x) = r • pmfExpect p g := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  simp only [pmfExpect_apply_fintype, smul_comm r, Finset.smul_sum]

theorem pmfExpect_map {β : Type*} [Finite α] [Finite β] (p : PMF α) (e : α → β) (g : β → V) :
    pmfExpect (p.map e) g = pmfExpect p (fun x ↦ g (e x)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  simp only [pmfExpect_apply_fintype, PMF.map_apply]
  have hrow : ∀ b : β,
      (∑' a : α, if b = e a then p a else 0).toReal • g b =
        ∑ a : α, (if b = e a then (p a).toReal else 0) • g b := by
    intro b
    rw [tsum_fintype]
    have htop : ∀ a ∈ (Finset.univ : Finset α), (if b = e a then p a else 0) ≠ ⊤ := by
      intro a _
      split_ifs <;> simp [p.apply_ne_top]
    rw [ENNReal.toReal_sum htop, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (e a)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

theorem pmfExpect_bind {β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : α → PMF β) (g : β → V) :
    pmfExpect (p.bind q) g = pmfExpect p (fun a ↦ pmfExpect (q a) g) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  simp only [pmfExpect_apply_fintype, PMF.bind_apply]
  have hrow : ∀ b : β,
      (∑' a : α, p a * q a b).toReal • g b =
        ∑ a : α, ((p a).toReal * (q a b).toReal) • g b := by
    intro b
    rw [tsum_fintype]
    have htop : ∀ a ∈ (Finset.univ : Finset α), p a * q a b ≠ ⊤ := fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)
    rw [ENNReal.toReal_sum htop, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_smul]

theorem pmfExpect_pmfSupport [Finite α] (p : PMF α) (g : {x : α // p x ≠ 0} → V)
    (g' : α → V) (hg : ∀ x (hx : p x ≠ 0), g ⟨x, hx⟩ = g' x) :
    pmfExpect (pmfSupport p) g = pmfExpect p g' := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype {x : α // p x ≠ 0} := Fintype.ofFinite _
  simp only [pmfExpect_apply_fintype, pmfSupport_apply]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun x : α ↦ p x ≠ 0)))]
  · refine (Finset.sum_bij (fun (x : {x : α // p x ≠ 0}) _ ↦ x.1) ?_ ?_ ?_ ?_).symm
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      rw [hg x.1 x.2]
  · intro x _ hx
    have h0 : p x = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [h0]

end PMFExpect

/-! ### Acyclic Environments -/

/-- A finite acyclic Markov Decision Process environment without a scalar reward function,
$E = (\mathcal{S}, s_0, \mathcal{S}_\top, \mathcal{A}, \mathcal{T})$, with initial state
`initState`, nonempty terminal set `termStates`, and transition kernel `trans` from non-terminal
states to non-initial states. -/
structure Environment (S A : Type*) where
  /-- Initial state $s_0 \in \mathcal{S}$. -/
  initState : S
  /-- Subset $\mathcal{S}_\top \subseteq \mathcal{S}$ of terminal states. -/
  termStates : Set S
  /-- Terminal state set is nonempty. -/
  termStates_nonempty : termStates.Nonempty
  /-- Transition probabilities $\mathcal{T} : (\mathcal{S} \setminus \mathcal{S}_\top) \times
  \mathcal{A} \to \Delta(\mathcal{S} \setminus \{s_0\})$. -/
  trans : {s : S // s ∉ termStates} → A → PMF {s' : S // s' ≠ initState}
  /-- Acyclicity: no state can be reached again in one or more positive-probability steps after
  leaving it. -/
  acyclic : ∀ s : S, ¬ Relation.TransGen
    (fun u v ↦ ∃ (hu : u ∉ termStates) (a : A) (hv : v ≠ initState),
      trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0) s s

namespace Environment

variable {S A : Type*} (E : Environment S A)

/-- Non-terminal states $\mathcal{S} \setminus \mathcal{S}_\top$. -/
abbrev NonTerminal : Type _ := {s : S // s ∉ E.termStates}

/-- Non-initial states $\mathcal{S} \setminus \{s_0\}$. -/
abbrev NonInitial : Type _ := {s' : S // s' ≠ E.initState}

/-- One-step positive-probability transition relation $u \to v$ in `E`. -/
def Step (u v : S) : Prop :=
  ∃ (hu : u ∉ E.termStates) (a : A) (hv : v ≠ E.initState), E.trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0

theorem step_def (u v : S) :
    E.Step u v = (∃ (hu : u ∉ E.termStates) (a : A) (hv : v ≠ E.initState),
      E.trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0) := by
  rfl

@[simp]
theorem step_iff {u v : S} :
    E.Step u v ↔ ∃ (hu : u ∉ E.termStates) (a : A) (hv : v ≠ E.initState),
      E.trans ⟨u, hu⟩ a ⟨v, hv⟩ ≠ 0 := by
  rfl

theorem not_transGen_step_self (s : S) : ¬ Relation.TransGen E.Step s s :=
  E.acyclic s

theorem step_of_trans_ne_zero (s : E.NonTerminal) (a : A) (s' : E.NonInitial)
    (h : E.trans s a s' ≠ 0) : E.Step s.1 s'.1 :=
  ⟨s.2, a, s'.2, h⟩

theorem not_step_of_mem_termStates {s v : S} (hs : s ∈ E.termStates) : ¬ E.Step s v := by
  rintro ⟨hu, -⟩
  exact hu hs

theorem not_step_initState (u : S) : ¬ E.Step u E.initState := by
  rintro ⟨_, _, hv, -⟩
  exact hv rfl

private lemma transGen_inv {R : S → S → Prop} {u v : S}
    (h : Relation.TransGen (fun x y ↦ R y x) u v) : Relation.TransGen R v u := by
  induction h with
  | single h1 => exact Relation.TransGen.single h1
  | tail _ h2 ih => exact Relation.TransGen.head h2 ih

/-- Well-foundedness of any irreflexive transitive relation on a finite type. -/
private lemma wellFounded_of_irrefl_transGen [Finite S] {R : S → S → Prop}
    (hirr : ∀ s : S, ¬ Relation.TransGen R s s) : WellFounded R := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro t ht
  by_contra hno
  push Not at hno
  obtain ⟨x₀, hx₀⟩ := ht
  have hnext : ∀ x : t, ∃ y : t, R y.1 x.1 := fun x ↦ by
    obtain ⟨y, hy, hryx⟩ := hno x.1 x.2
    exact ⟨⟨y, hy⟩, hryx⟩
  choose next hrel using hnext
  let seq : ℕ → t := fun n ↦ next^[n] ⟨x₀, hx₀⟩
  have hstep_seq : ∀ n : ℕ, R (seq (n + 1)).1 (seq n).1 := fun n ↦ by
    simpa [seq, Function.iterate_succ_apply'] using hrel (seq n)
  have hchain : ∀ m n : ℕ, m < n → Relation.TransGen R (seq n).1 (seq m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Relation.TransGen.single (hstep_seq m)
    | step _ ih => exact Relation.TransGen.head (hstep_seq _) ih
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hcyc := hchain i j hlt
    rw [heq] at hcyc
    exact hirr _ hcyc
  · exact hij rfl
  · have hcyc := hchain j i hgt
    rw [← heq] at hcyc
    exact hirr _ hcyc

/-- Backward step relation `fun s' s ↦ E.Step s s'` is well-founded on finite state spaces,
justifying backwards induction from terminal states. -/
theorem wellFounded_inv_step [Finite S] : WellFounded (fun s' s ↦ E.Step s s') :=
  wellFounded_of_irrefl_transGen fun s h ↦ E.acyclic s (transGen_inv h)

/-- Forward step relation `E.Step` is well-founded on finite state spaces, justifying forward
induction from initial and predecessor states. -/
theorem wellFounded_step [Finite S] : WellFounded E.Step :=
  wellFounded_of_irrefl_transGen E.acyclic

/-- Every non-terminal state has at least one outgoing positive-probability transition when the
action space is nonempty. -/
theorem exists_step_of_nonTerminal [Nonempty A] (s : E.NonTerminal) :
    ∃ s' : E.NonInitial, E.Step s.1 s'.1 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨s', hs'⟩ := (E.trans s a).support_nonempty
  exact ⟨s', E.step_of_trans_ne_zero s a s' ((PMF.mem_support_iff _ _).mp hs')⟩

private noncomputable def maxStepsStep [Finite S] (u : S) (rec : ∀ v : S, E.Step u v → ℕ) : ℕ := by
  classical
  exact if hu : u ∈ E.termStates then
    0
  else
    let _ : Fintype S := Fintype.ofFinite S
    1 + (Finset.univ.filter fun v : S ↦ E.Step u v).attach.sup
      fun w ↦ rec w.1 (Finset.mem_filter.mp w.2).2

/-- Maximal number of remaining transitions $\ell(s)$ after state $s$. Equals `0` on terminal
states and satisfies $\ell(s) \ge 1$ on all non-terminal states. -/
noncomputable def maxStepsToTerm [Finite S] : S → ℕ :=
  E.wellFounded_inv_step.fix E.maxStepsStep

@[simp]
theorem maxStepsToTerm_of_mem_termStates [Finite S] {s : S} (hs : s ∈ E.termStates) :
    E.maxStepsToTerm s = 0 := by
  rw [maxStepsToTerm, WellFounded.fix_eq, maxStepsStep]
  simp [hs]

/-- For every non-terminal state $s \notin \mathcal{S}_\top$, the maximal remaining step count
satisfies $\ell(s) \ge 1$. -/
theorem one_le_maxStepsToTerm_of_notMem [Finite S] {s : S} (hs : s ∉ E.termStates) :
    1 ≤ E.maxStepsToTerm s := by
  rw [maxStepsToTerm, WellFounded.fix_eq, maxStepsStep]
  simp [hs]

theorem lt_maxStepsToTerm_of_step [Finite S] {s s' : S} (h : E.Step s s') :
    E.maxStepsToTerm s' < E.maxStepsToTerm s := by
  classical
  have hs : s ∉ E.termStates := fun hterm ↦ E.not_step_of_mem_termStates hterm h
  have hrhs : E.maxStepsToTerm s = E.maxStepsStep s
      (fun w _ ↦ E.maxStepsToTerm w) :=
    WellFounded.fix_eq E.wellFounded_inv_step E.maxStepsStep s
  rw [hrhs]
  unfold maxStepsStep
  simp only [hs, ↓reduceDIte]
  let _ : Fintype S := Fintype.ofFinite S
  have hmem : s' ∈ Finset.univ.filter (fun v : S ↦ E.Step s v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hle : E.maxStepsToTerm s' ≤
      (Finset.univ.filter fun v : S ↦ E.Step s v).attach.sup
        (fun w ↦ E.maxStepsToTerm w.1) :=
    Finset.le_sup
      (f := fun w : {v : S // v ∈ Finset.univ.filter (fun v ↦ E.Step s v)} ↦
        E.maxStepsToTerm w.1)
      (Finset.mem_attach _ ⟨s', hmem⟩)
  omega

theorem maxStepsToTerm_le_of_forall_step [Finite S] {s : S} {k : ℕ} (hs : s ∉ E.termStates)
    (hk : ∀ v : S, E.Step s v → E.maxStepsToTerm v ≤ k) :
    E.maxStepsToTerm s ≤ 1 + k := by
  classical
  have hrhs : E.maxStepsToTerm s = E.maxStepsStep s (fun w _ ↦ E.maxStepsToTerm w) :=
    WellFounded.fix_eq E.wellFounded_inv_step E.maxStepsStep s
  rw [hrhs]
  unfold maxStepsStep
  simp only [hs, ↓reduceDIte]
  let _ : Fintype S := Fintype.ofFinite S
  have hsup :
      (Finset.univ.filter fun v : S ↦ E.Step s v).attach.sup
        (fun w ↦ E.maxStepsToTerm w.1) ≤ k := by
    refine Finset.sup_le fun w _ ↦ ?_
    exact hk w.1 (Finset.mem_filter.mp w.2).2
  omega

theorem maxStepsToTerm_eq_succ_of_step_of_forall [Finite S] {s v₀ : S} {k : ℕ}
    (hv₀ : E.Step s v₀) (hkv₀ : E.maxStepsToTerm v₀ = k)
    (hall : ∀ v : S, E.Step s v → E.maxStepsToTerm v ≤ k) :
    E.maxStepsToTerm s = k + 1 := by
  have hs : s ∉ E.termStates := fun hterm ↦ E.not_step_of_mem_termStates hterm hv₀
  have hlt : k < E.maxStepsToTerm s := hkv₀ ▸ E.lt_maxStepsToTerm_of_step hv₀
  have hle : E.maxStepsToTerm s ≤ 1 + k := E.maxStepsToTerm_le_of_forall_step hs hall
  omega

/-- Exact step-indexed reachability from `E.initState`. -/
inductive ReachableInSteps : ℕ → S → Prop where
  /-- Zero steps from `E.initState`. -/
  | zero : ReachableInSteps 0 E.initState
  /-- One additional positive-probability step. -/
  | succ {n : ℕ} {u v : S} : ReachableInSteps n u → E.Step u v → ReachableInSteps (n + 1) v

/-- Minimal number of transitions $\rho(s) \ge 0$ from `E.initState` to $s$ (equals `0` at
`E.initState` and on states unreachable from `E.initState`). -/
noncomputable def minStepsFromInit (s : S) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, E.ReachableInSteps n s then Nat.find h else 0

@[simp]
theorem minStepsFromInit_initState : E.minStepsFromInit E.initState = 0 := by
  classical
  have hex : ∃ n : ℕ, E.ReachableInSteps n E.initState := ⟨0, .zero⟩
  simp only [minStepsFromInit, hex, ↓reduceDIte, Nat.find_eq_zero]
  exact .zero

theorem minStepsFromInit_le_of_reachableInSteps {n : ℕ} {s : S}
    (h : E.ReachableInSteps n s) : E.minStepsFromInit s ≤ n := by
  classical
  have hex : ∃ m : ℕ, E.ReachableInSteps m s := ⟨n, h⟩
  simp only [minStepsFromInit, hex, ↓reduceDIte]
  exact Nat.find_min' hex h

theorem minStepsFromInit_eq_of_reachableInSteps {n : ℕ} {s : S}
    (h : E.ReachableInSteps n s) (hmin : ∀ m < n, ¬ E.ReachableInSteps m s) :
    E.minStepsFromInit s = n := by
  classical
  have hex : ∃ m : ℕ, E.ReachableInSteps m s := ⟨n, h⟩
  simp only [minStepsFromInit, hex, ↓reduceDIte]
  exact (Nat.find_eq_iff hex).mpr ⟨h, hmin⟩

end Environment

/-! ### Policies and Multi-Criterion Evaluation Functions -/

/-- A memory-based policy $\pi \in \Pi_{\mathcal{M}}$ with memory space `M`, initial memory state
`initMem`, and stochastic action-memory rule
$\pi : \mathcal{M} \times (\mathcal{S} \setminus \mathcal{S}_\top) \to
\Delta(\mathcal{A} \times \mathcal{M})$. -/
structure MemoryPolicy {S A : Type*} (E : Environment S A) (M : Type*) where
  /-- Initial memory state $m_0 \in \mathcal{M}$. -/
  initMem : M
  /-- Stochastic transition rule mapping $(m, s)$ to a distribution over $(a, m')$. -/
  act : M → E.NonTerminal → PMF (A × M)

/-- Transport a memory-based policy across a bijection $e : M \simeq M'$ of memory spaces. -/
noncomputable def MemoryPolicy.mapEquiv {S A M M' : Type*} {E : Environment S A}
    (π : MemoryPolicy E M) (e : M ≃ M') : MemoryPolicy E M' where
  initMem := e π.initMem
  act m' s := (π.act (e.symm m') s).map (Prod.map id e)

@[simp]
theorem MemoryPolicy.mapEquiv_initMem {S A M M' : Type*} {E : Environment S A}
    (π : MemoryPolicy E M) (e : M ≃ M') :
    (π.mapEquiv e).initMem = e π.initMem := by
  rfl

@[simp]
theorem MemoryPolicy.mapEquiv_act {S A M M' : Type*} {E : Environment S A}
    (π : MemoryPolicy E M) (e : M ≃ M') (m' : M') (s : E.NonTerminal) :
    (π.mapEquiv e).act m' s = (π.act (e.symm m') s).map (Prod.map id e) := by
  rfl

/-- A Markovian (memoryless) policy $\pi \in \Pi^0$, mapping each non-terminal state to a
distribution over actions. -/
abbrev MarkovPolicy {S A : Type*} (E : Environment S A) : Type _ :=
  E.NonTerminal → PMF A

/-- View a Markovian policy as a memory-based policy with singleton memory space `Unit`. -/
noncomputable def MarkovPolicy.toMemoryPolicy {S A : Type*} {E : Environment S A}
    (π : MarkovPolicy E) : MemoryPolicy E Unit where
  initMem := ()
  act _ s := (π s).map fun a ↦ (a, ())

@[simp]
theorem MarkovPolicy.toMemoryPolicy_initMem {S A : Type*} {E : Environment S A}
    (π : MarkovPolicy E) : (MarkovPolicy.toMemoryPolicy π).initMem = () := by
  rfl

@[simp]
theorem MarkovPolicy.toMemoryPolicy_act {S A : Type*} {E : Environment S A}
    (π : MarkovPolicy E) (u : Unit) (s : E.NonTerminal) :
    (MarkovPolicy.toMemoryPolicy π).act u s = (π s).map (fun a ↦ (a, ())) := by
  rfl

/-- A pure deterministic Markovian policy $\pi \in \Pi^p$, mapping each non-terminal state to a
deterministic action. -/
abbrev PureMarkovPolicy {S A : Type*} (E : Environment S A) : Type _ :=
  E.NonTerminal → A

/-- View a pure Markov policy as a Markovian policy via Dirac action distributions. -/
noncomputable def PureMarkovPolicy.toMarkovPolicy {S A : Type*} {E : Environment S A}
    (π : PureMarkovPolicy E) : MarkovPolicy E :=
  fun s ↦ PMF.pure (π s)

@[simp]
theorem PureMarkovPolicy.toMarkovPolicy_apply {S A : Type*} {E : Environment S A}
    (π : PureMarkovPolicy E) (s : E.NonTerminal) :
    PureMarkovPolicy.toMarkovPolicy π s = PMF.pure (π s) := by
  rfl

/-- View a pure Markov policy as a memory-based policy on `Unit`. -/
noncomputable def PureMarkovPolicy.toMemoryPolicy {S A : Type*} {E : Environment S A}
    (π : PureMarkovPolicy E) : MemoryPolicy E Unit :=
  MarkovPolicy.toMemoryPolicy (PureMarkovPolicy.toMarkovPolicy π)

/-- Multi-criterion evaluation function
$f : (\mathcal{S} \setminus \mathcal{S}_\top) \times \mathcal{A} \times
(\mathcal{S} \setminus \{s_0\}) \to \mathbb{R}^d$, assigning the Delta vector received under each
transition $(s, a) \to s'$. -/
abbrev EvalFn {S A : Type*} (E : Environment S A) (d : ℕ) : Type _ :=
  E.NonTerminal → A → E.NonInitial → EuclideanSpace ℝ (Fin d)

end Papers.arxiv_2408_04385
