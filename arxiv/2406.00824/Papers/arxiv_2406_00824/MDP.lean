module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Szekeres, Kristóf Marussy, István
   Majzik, "A Lazy Abstraction Algorithm for Markov Decision Processes: Theory and Initial
   Evaluation", arXiv:2406.00824, https://arxiv.org/abs/2406.00824. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Markov Decision Processes, Strategies, and Reachability Semantics

This module formalizes Markov Decision Processes (Definition 1, `main.tex:133-135`), finite
traces, history-dependent deterministic strategies, finite- and infinite-horizon reachability
probabilities, and the Bellman optimality equation for maximal reachability probability under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_00824.History`: finite alternating trace of states and actions.
* `Papers.arxiv_2406_00824.MDP`: discrete-time Markov Decision Process `(S, Act, T, s₀)`.
* `Papers.arxiv_2406_00824.MDP.Strategy`: history-dependent deterministic scheduler.
* `Papers.arxiv_2406_00824.MDP.reachProbWithin` / `MDP.reachProbFrom` / `MDP.reachProb`:
  strategy-induced reachability probabilities in `ℝ≥0∞`.
* `Papers.arxiv_2406_00824.MDP.maxReachProbFrom` / `MDP.maxReachProb` / `MDP.minReachProb`:
  maximal and minimal reachability probabilities.
* `Papers.arxiv_2406_00824.MDP.optReachProbWithin`: finite-horizon Bellman values `V_k(s)`.

## Main results

* `Papers.arxiv_2406_00824.MDP.optReachProbWithin_eq_iSup_reachProbWithin`: finite-horizon
  optimal value equals the supremum over history-dependent strategies.
* `Papers.arxiv_2406_00824.MDP.maxReachProbFrom_eq_iSup_optReachProbWithin`: maximal
  reachability probability equals `⨆ k, V_k(s)`.
* `Papers.arxiv_2406_00824.MDP.maxReachProbFrom_eq_bellman_of_not_mem`: Bellman optimality
  equation for maximal reachability probability on arbitrary MDPs.
-/

open scoped ENNReal

namespace Papers.arxiv_2406_00824

public section

/-- A finite alternating history of states and actions `s₀ --a₁--> s₁ --...--> sₖ`. -/
@[ext]
structure History (S Act : Type*) where
  /-- Initial state of the history. -/
  head : S
  /-- Sequence of `(action, nextState)` steps taken from `head`. -/
  steps : List (Act × S)

namespace History

variable {S Act : Type*}

/-- The 0-step history starting at `s`. -/
@[expose] def init (s : S) : History S Act := ⟨s, []⟩

/-- Append one `(action, nextState)` transition to a history. -/
@[expose] def snoc (h : History S Act) (a : Act) (s : S) : History S Act :=
  ⟨h.head, h.steps ++ [(a, s)]⟩

@[simp]
theorem head_init (s : S) : (init (Act := Act) s).head = s := by
  rfl

@[simp]
theorem steps_init (s : S) : (init (Act := Act) s).steps = [] := by
  rfl

@[simp]
theorem head_snoc (h : History S Act) (a : Act) (s : S) : (h.snoc a s).head = h.head := by
  rfl

@[simp]
theorem steps_snoc (h : History S Act) (a : Act) (s : S) :
    (h.snoc a s).steps = h.steps ++ [(a, s)] := by
  rfl

/-- The current (last) state of a history. -/
def last (h : History S Act) : S :=
  (h.steps.getLast?).elim h.head Prod.snd

/-- The number of action steps in a history. -/
def length (h : History S Act) : ℕ :=
  h.steps.length

@[simp]
theorem last_init (s : S) : (init (Act := Act) s).last = s := by
  simp [last]

@[simp]
theorem last_snoc (h : History S Act) (a : Act) (s : S) : (h.snoc a s).last = s := by
  simp [last]

@[simp]
theorem length_init (s : S) : (init (Act := Act) s).length = 0 := by
  simp [length]

@[simp]
theorem length_snoc (h : History S Act) (a : Act) (s : S) :
    (h.snoc a s).length = h.length + 1 := by
  simp [length]

/-- Prepend an initial state and action `(s, a)` to a history. -/
def cons (s : S) (a : Act) (h : History S Act) : History S Act :=
  ⟨s, (a, h.head) :: h.steps⟩

@[simp]
theorem last_cons (s : S) (a : Act) (h : History S Act) : (cons s a h).last = h.last := by
  unfold cons last
  cases hsteps : h.steps with
  | nil => simp
  | cons p ps =>
    have hne : (p :: ps) ≠ [] := List.cons_ne_nil p ps
    rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]
    simp

@[simp]
theorem cons_snoc (s : S) (a : Act) (h : History S Act) (b : Act) (s' : S) :
    cons s a (h.snoc b s') = (cons s a h).snoc b s' := by
  simp [cons, snoc]

@[simp]
theorem last_mk_nil (s : S) : (History.mk (Act := Act) s []).last = s := by
  simp [last]

theorem last_mk_cons (s : S) (a : Act) (s' : S) (xs : List (Act × S)) :
    (History.mk s ((a, s') :: xs)).last = (History.mk s' xs).last :=
  last_cons s a ⟨s', xs⟩

theorem last_map_steps {S₁ S₂ A₁ A₂ : Type*} (fS : S₁ → S₂) (fA : A₁ → A₂)
    (h : History S₁ A₁) :
    (History.mk (fS h.head) (h.steps.map fun p => (fA p.1, fS p.2))).last = fS h.last := by
  unfold last
  cases hs : h.steps with
  | nil => simp
  | cons p ps =>
    rw [List.getLast?_map]
    cases hlast : (p :: ps).getLast? <;> simp

theorem last_filterMap_isSome {S' C : Type*} (hd : S') (l : List (Option C × S'))
    (hopt : ∀ p ∈ l, p.1.isSome) :
    (History.mk hd (l.filterMap fun p => p.1.map fun c => (c, p.2))).last =
      (History.mk hd l).last := by
  unfold last
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs p _ =>
    rcases p with ⟨oc, s⟩
    have hsome : oc.isSome := hopt (oc, s) (by simp)
    cases oc with
    | none => simp at hsome
    | some c => simp [List.filterMap_append]

end History

/-- A discrete-time Markov Decision Process `M = (S, Act, T, s₀)`
(Definition 1, `main.tex:133-135`). The probabilistic transition function `trans` maps
`(s, a, s')` into `ℝ≥0∞` with `∑' s', trans s a s' ∈ {0, 1}` for every `s, a`. -/
@[ext]
structure MDP (S Act : Type*) where
  /-- Transition probabilities `T(s, a, s')`. -/
  trans : S → Act → S → ℝ≥0∞
  /-- For every state `s` and action `a`, the outgoing total mass is either `0` or `1`. -/
  sum_eq_zero_or_one : ∀ s a, (∑' s', trans s a s') = 0 ∨ (∑' s', trans s a s') = 1
  /-- Initial state `s₀`. -/
  init : S

namespace MDP

variable {S Act : Type*}

/-- An action `a` is enabled in state `s` iff `∑' s', T(s, a, s') = 1` (`main.tex:137`). -/
def Enabled (M : MDP S Act) (s : S) (a : Act) : Prop :=
  (∑' s', M.trans s a s') = 1

theorem enabled_iff (M : MDP S Act) (s : S) (a : Act) :
    M.Enabled s a ↔ (∑' s', M.trans s a s') = 1 :=
  Iff.rfl

theorem tsum_trans_eq_one {M : MDP S Act} {s : S} {a : Act} (h : M.Enabled s a) :
    (∑' s', M.trans s a s') = 1 :=
  h

theorem tsum_trans_eq_zero_of_not_enabled {M : MDP S Act} {s : S} {a : Act}
    (h : ¬ M.Enabled s a) : (∑' s', M.trans s a s') = 0 :=
  (M.sum_eq_zero_or_one s a).resolve_right h

theorem trans_eq_zero_of_not_enabled {M : MDP S Act} {s : S} {a : Act}
    (h : ¬ M.Enabled s a) (s' : S) : M.trans s a s' = 0 := by
  have hsum := M.tsum_trans_eq_zero_of_not_enabled h
  exact (tsum_eq_zero_iff (f := M.trans s a)).mp hsum s'

theorem enabled_of_trans_pos {M : MDP S Act} {s : S} {a : Act} {s' : S}
    (h : 0 < M.trans s a s') : M.Enabled s a := by
  by_contra hne
  exact (ne_of_gt h) (M.trans_eq_zero_of_not_enabled hne s')

theorem trans_le_one (M : MDP S Act) (s : S) (a : Act) (s' : S) :
    M.trans s a s' ≤ 1 := by
  calc
    M.trans s a s' ≤ ∑' t, M.trans s a t := le_tsum (M.trans s a) s'
    _ ≤ 1 := by
      rcases M.sum_eq_zero_or_one s a with h0 | h1
      · simp [h0]
      · simp [h1]

/-- Next-state probability distribution `T(s, a) ∈ 𝔻(S)` for an enabled action `a` at `s`. -/
noncomputable def nextDist (M : MDP S Act) (s : S) (a : Act) (h : M.Enabled s a) : PMF S :=
  ⟨M.trans s a, by rw [← h]; exact CompleteLattice.summable.hasSum⟩

@[simp]
theorem nextDist_apply (M : MDP S Act) (s : S) (a : Act) (h : M.Enabled s a) (s' : S) :
    M.nextDist s a h s' = M.trans s a s' := by
  rfl

/-- Validity predicate for a finite trace starting from `s`: every transition step
has strictly positive probability (`main.tex:137`). -/
def IsValidFrom (M : MDP S Act) : S → List (Act × S) → Prop
  | _, [] => True
  | s, (a, s') :: rest => 0 < M.trans s a s' ∧ M.IsValidFrom s' rest

/-- A finite trace of `M`: starts at `M.init` and every step has positive transition
probability (`main.tex:137`). -/
def IsTrace (M : MDP S Act) (h : History S Act) : Prop :=
  h.head = M.init ∧ M.IsValidFrom h.head h.steps

theorem isValidFrom_cons_iff {M : MDP S Act} {s : S} {a : Act} {s' : S}
    {rest : List (Act × S)} :
    M.IsValidFrom s ((a, s') :: rest) ↔ 0 < M.trans s a s' ∧ M.IsValidFrom s' rest :=
  Iff.rfl

theorem isTrace_iff (M : MDP S Act) (h : History S Act) :
    M.IsTrace h ↔ h.head = M.init ∧ M.IsValidFrom h.head h.steps :=
  Iff.rfl

theorem isValidFrom_append {M : MDP S Act} {s : S} {xs ys : List (Act × S)} :
    M.IsValidFrom s (xs ++ ys) ↔
      M.IsValidFrom s xs ∧ M.IsValidFrom ((xs.getLast?).elim s Prod.snd) ys := by
  induction xs generalizing s with
  | nil => simp [IsValidFrom]
  | cons p ps ih =>
    rcases p with ⟨a, s'⟩
    simp only [List.cons_append, IsValidFrom, ih]
    cases ps with
    | nil =>
      simp [IsValidFrom]
    | cons q qs =>
      have hne : (q :: qs) ≠ [] := List.cons_ne_nil q qs
      simp only [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne,
        Option.elim_some, and_assoc]

theorem isTrace_init (M : MDP S Act) : M.IsTrace (History.init M.init) :=
  ⟨rfl, trivial⟩

theorem isTrace_snoc_iff (M : MDP S Act) (h : History S Act) (a : Act) (s' : S) :
    M.IsTrace (h.snoc a s') ↔ M.IsTrace h ∧ 0 < M.trans h.last a s' := by
  unfold IsTrace History.snoc History.last
  simp only [isValidFrom_append, IsValidFrom, and_true]
  tauto

/-- A deterministic history-dependent strategy (scheduler) for `M`: selects an enabled
action whenever at least one action is enabled at the current state, and returns `none`
only at deadlock states. -/
@[ext]
structure Strategy (M : MDP S Act) where
  /-- Action selected after observing history `h`, or `none` if `h.last` has no enabled actions. -/
  choose : History S Act → Option Act
  /-- Every chosen action is enabled at the current state. -/
  enabled_of_choose : ∀ h a, choose h = some a → M.Enabled h.last a
  /-- Whenever an enabled action exists, the strategy selects one. -/
  isSome_of_exists_enabled : ∀ h, (∃ a, M.Enabled h.last a) → (choose h).isSome

instance instNonemptyStrategy (M : MDP S Act) : Nonempty (M.Strategy) := by
  classical
  refine ⟨⟨fun h => if he : ∃ a, M.Enabled h.last a then some he.choose else none, ?_, ?_⟩⟩
  · intro h a ha
    by_cases he : ∃ b, M.Enabled h.last b
    · simp only [he, ↓reduceDIte, Option.some.injEq] at ha
      subst ha
      exact he.choose_spec
    · simp [he] at ha
  · intro h he
    simp [he]

/-- Construct a strategy that picks enabled action `a` at the 0-step history `init s`, and
after transitioning to `s'` follows `sub s'`. -/
noncomputable def Strategy.prepend {M : MDP S Act} (s : S) (a : Act) (ha : M.Enabled s a)
    (sub : S → M.Strategy) : M.Strategy := by
  classical
  refine ⟨fun h =>
    match h.steps with
    | [] =>
      if hEq : h.head = s then some a
      else if he : ∃ b, M.Enabled h.head b then some he.choose else none
    | (_, s₁) :: rest => (sub s₁).choose ⟨s₁, rest⟩, ?_, ?_⟩
  · intro h b hb
    rcases h with ⟨hd, steps⟩
    cases steps with
    | nil =>
      dsimp only at hb
      by_cases hEq : hd = s
      · simp only [hEq, ↓reduceDIte, Option.some.injEq] at hb
        subst hb
        simpa [History.last, hEq] using ha
      · simp only [hEq, ↓reduceDIte] at hb
        by_cases he : ∃ c, M.Enabled hd c
        · simp only [he, ↓reduceDIte, Option.some.injEq] at hb
          subst hb
          simpa [History.last] using he.choose_spec
        · simp [he] at hb
    | cons p rest =>
      rcases p with ⟨a₁, s₁⟩
      have hlast : (History.mk hd ((a₁, s₁) :: rest)).last = (History.mk s₁ rest).last := by
        simpa [History.cons] using History.last_cons hd a₁ ⟨s₁, rest⟩
      rw [hlast]
      exact (sub s₁).enabled_of_choose ⟨s₁, rest⟩ b hb
  · intro h hex
    rcases h with ⟨hd, steps⟩
    cases steps with
    | nil =>
      dsimp only
      by_cases hEq : hd = s
      · simp [hEq]
      · have he : ∃ c, M.Enabled hd c := by simpa [History.last] using hex
        simp [hEq, he]
    | cons p rest =>
      rcases p with ⟨a₁, s₁⟩
      have hlast : (History.mk hd ((a₁, s₁) :: rest)).last = (History.mk s₁ rest).last := by
        simpa [History.cons] using History.last_cons hd a₁ ⟨s₁, rest⟩
      apply (sub s₁).isSome_of_exists_enabled ⟨s₁, rest⟩
      simpa [hlast] using hex

/-- Probability under strategy `σ` of reaching target set `E` within at most `k` steps
starting from history `h`. -/
noncomputable def reachProbWithin (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    ℕ → History S Act → ℝ≥0∞
  | 0, h => by classical exact if h.last ∈ E then 1 else 0
  | k + 1, h => by
    classical
    exact if h.last ∈ E then 1
    else match σ.choose h with
      | none => 0
      | some a => ∑' s', M.trans h.last a s' * M.reachProbWithin E σ k (h.snoc a s')

theorem reachProbWithin_of_mem {M : MDP S Act} {E : Set S} (σ : M.Strategy)
    (k : ℕ) {h : History S Act} (hh : h.last ∈ E) :
    M.reachProbWithin E σ k h = 1 := by
  cases k with
  | zero => simp [reachProbWithin, hh]
  | succ k => simp [reachProbWithin, hh]

theorem reachProbWithin_zero_of_not_mem {M : MDP S Act} {E : Set S} (σ : M.Strategy)
    {h : History S Act} (hh : h.last ∉ E) :
    M.reachProbWithin E σ 0 h = 0 := by
  simp [reachProbWithin, hh]

theorem reachProbWithin_succ_of_not_mem {M : MDP S Act} {E : Set S} (σ : M.Strategy)
    (k : ℕ) {h : History S Act} (hh : h.last ∉ E) :
    M.reachProbWithin E σ (k + 1) h =
      match σ.choose h with
      | none => 0
      | some a => ∑' s', M.trans h.last a s' * M.reachProbWithin E σ k (h.snoc a s') := by
  conv_lhs => unfold reachProbWithin
  simp only [hh, ↓reduceIte]
  rfl

theorem reachProbWithin_le_one (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    ∀ (k : ℕ) (h : History S Act), M.reachProbWithin E σ k h ≤ 1
  | 0, h => by
    by_cases hh : h.last ∈ E
    · rw [reachProbWithin_of_mem σ 0 hh]
    · rw [reachProbWithin_zero_of_not_mem σ hh]; exact zero_le
  | k + 1, h => by
    by_cases hh : h.last ∈ E
    · rw [reachProbWithin_of_mem σ (k + 1) hh]
    · rw [reachProbWithin_succ_of_not_mem σ k hh]
      cases hc : σ.choose h with
      | none => exact zero_le
      | some a =>
        calc
          ∑' s', M.trans h.last a s' * M.reachProbWithin E σ k (h.snoc a s')
              ≤ ∑' s', M.trans h.last a s' * 1 :=
                tsum_le_tsum fun s' =>
                  mul_le_mul' le_rfl (M.reachProbWithin_le_one E σ k (h.snoc a s'))
          _ = ∑' s', M.trans h.last a s' := by simp
          _ = 1 := M.tsum_trans_eq_one (σ.enabled_of_choose h a hc)

private theorem reachProbWithin_le_succ (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    ∀ (k : ℕ) (h : History S Act),
      M.reachProbWithin E σ k h ≤ M.reachProbWithin E σ (k + 1) h
  | 0, h => by
    by_cases hh : h.last ∈ E
    · rw [reachProbWithin_of_mem σ 0 hh, reachProbWithin_of_mem σ 1 hh]
    · rw [reachProbWithin_zero_of_not_mem σ hh]; exact zero_le
  | k + 1, h => by
    by_cases hh : h.last ∈ E
    · rw [reachProbWithin_of_mem σ (k + 1) hh, reachProbWithin_of_mem σ (k + 2) hh]
    · rw [reachProbWithin_succ_of_not_mem σ k hh,
        reachProbWithin_succ_of_not_mem σ (k + 1) hh]
      cases σ.choose h with
      | none => exact le_rfl
      | some a =>
        exact tsum_le_tsum fun s' =>
          mul_le_mul' le_rfl (reachProbWithin_le_succ M E σ k (h.snoc a s'))

theorem reachProbWithin_mono (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ h : History S Act,
      M.reachProbWithin E σ k₁ h ≤ M.reachProbWithin E σ k₂ h := by
  intro k₁ k₂ hle
  induction hle with
  | refl => intro h; exact le_rfl
  | @step k _ ih => intro h; exact le_trans (ih h) (reachProbWithin_le_succ M E σ k h)

theorem reachProbWithin_prepend_succ (M : MDP S Act) (E : Set S)
    (s : S) (hs : s ∉ E) (a : Act) (ha : M.Enabled s a) (sub : S → M.Strategy) (k : ℕ) :
    M.reachProbWithin E (Strategy.prepend s a ha sub) (k + 1) (History.init s) =
      ∑' s', M.trans s a s' * M.reachProbWithin E (sub s') k (History.init s') := by
  have hnot : (History.init (Act := Act) s).last ∉ E := by simpa using hs
  rw [reachProbWithin_succ_of_not_mem _ _ hnot]
  have hch : (Strategy.prepend s a ha sub).choose (History.init s) = some a := by
    simp [Strategy.prepend, History.init]
  rw [hch]
  simp only [History.last_init]
  refine tsum_congr fun s' => ?_
  congr 1
  have htail :
      ∀ (j : ℕ) (h : History S Act),
        M.reachProbWithin E (Strategy.prepend s a ha sub) j (History.cons s a h) =
          M.reachProbWithin E (sub h.head) j h := by
    intro j
    induction j with
    | zero =>
      intro h
      by_cases hh : h.last ∈ E
      · have hh' : (History.cons s a h).last ∈ E := by simpa [History.last_cons] using hh
        rw [reachProbWithin_of_mem _ 0 hh', reachProbWithin_of_mem _ 0 hh]
      · have hh' : (History.cons s a h).last ∉ E := by simpa [History.last_cons] using hh
        rw [reachProbWithin_zero_of_not_mem _ hh', reachProbWithin_zero_of_not_mem _ hh]
    | succ j ih =>
      intro h
      by_cases hh : h.last ∈ E
      · have hh' : (History.cons s a h).last ∈ E := by simpa [History.last_cons] using hh
        rw [reachProbWithin_of_mem _ (j + 1) hh', reachProbWithin_of_mem _ (j + 1) hh]
      · have hh' : (History.cons s a h).last ∉ E := by simpa [History.last_cons] using hh
        rw [reachProbWithin_succ_of_not_mem _ j hh', reachProbWithin_succ_of_not_mem _ j hh]
        have hch' :
            (Strategy.prepend s a ha sub).choose (History.cons s a h) = (sub h.head).choose h := by
          rfl
        rw [hch', History.last_cons]
        cases (sub h.head).choose h with
        | none => rfl
        | some b =>
          refine tsum_congr fun s'' => ?_
          rw [← History.cons_snoc, ih (h.snoc b s'')]
          rfl
  simpa [History.cons, History.snoc, History.init] using htail k (History.init s')

/-- Probability under strategy `σ` of eventually reaching target set `E` starting from
history `h`. -/
noncomputable def reachProbFrom (M : MDP S Act) (E : Set S) (σ : M.Strategy)
    (h : History S Act) : ℝ≥0∞ :=
  ⨆ k : ℕ, M.reachProbWithin E σ k h

/-- Probability under strategy `σ` of eventually reaching target set `E` from `M.init`. -/
noncomputable def reachProb (M : MDP S Act) (E : Set S) (σ : M.Strategy) : ℝ≥0∞ :=
  M.reachProbFrom E σ (History.init M.init)

theorem reachProb_eq_reachProbFrom (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    M.reachProb E σ = M.reachProbFrom E σ (History.init M.init) := by
  rfl

theorem le_reachProbFrom (M : MDP S Act) (E : Set S) (σ : M.Strategy) (h : History S Act)
    (k : ℕ) : M.reachProbWithin E σ k h ≤ M.reachProbFrom E σ h :=
  le_iSup (fun j => M.reachProbWithin E σ j h) k

theorem reachProbFrom_le_iff (M : MDP S Act) (E : Set S) (σ : M.Strategy)
    (h : History S Act) (r : ℝ≥0∞) :
    M.reachProbFrom E σ h ≤ r ↔ ∀ k : ℕ, M.reachProbWithin E σ k h ≤ r :=
  iSup_le_iff

theorem reachProb_le_iff (M : MDP S Act) (E : Set S) (σ : M.Strategy) (r : ℝ≥0∞) :
    M.reachProb E σ ≤ r ↔ ∀ k : ℕ, M.reachProbWithin E σ k (History.init M.init) ≤ r :=
  iSup_le_iff

theorem le_reachProb (M : MDP S Act) (E : Set S) (σ : M.Strategy) (k : ℕ) :
    M.reachProbWithin E σ k (History.init M.init) ≤ M.reachProb E σ :=
  M.le_reachProbFrom E σ (History.init M.init) k

theorem reachProbFrom_le_one (M : MDP S Act) (E : Set S) (σ : M.Strategy) (h : History S Act) :
    M.reachProbFrom E σ h ≤ 1 :=
  iSup_le fun k => M.reachProbWithin_le_one E σ k h

theorem reachProb_le_one (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    M.reachProb E σ ≤ 1 :=
  M.reachProbFrom_le_one E σ (History.init M.init)

theorem reachProbFrom_of_mem {M : MDP S Act} {E : Set S} (σ : M.Strategy)
    {h : History S Act} (hh : h.last ∈ E) :
    M.reachProbFrom E σ h = 1 := by
  apply le_antisymm (M.reachProbFrom_le_one E σ h)
  exact le_iSup_of_le 0 (by rw [reachProbWithin_of_mem σ 0 hh])

/-- Monotone convergence for `tsum` in `ℝ≥0∞`: for a pointwise monotone sequence
`k ↦ f k x`, `⨆ k, ∑' x, f k x = ∑' x, ⨆ k, f k x`. -/
theorem iSup_tsum_of_monotone {ι : Type*} (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ x, Monotone (fun k => f k x)) :
    (⨆ k, ∑' x, f k x) = ∑' x, ⨆ k, f k x := by
  apply le_antisymm
  · exact iSup_le fun k => tsum_le_tsum fun x => le_iSup (fun j => f j x) k
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hfin : (∑ x ∈ s, ⨆ k, f k x) = ⨆ k, ∑ x ∈ s, f k x := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        apply le_antisymm
        · rw [ENNReal.iSup_add]
          refine iSup_le fun k₁ => ?_
          rw [ENNReal.add_iSup]
          refine iSup_le fun k₂ => ?_
          refine le_iSup_of_le (max k₁ k₂) ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (hf a (le_max_left k₁ k₂))
            (Finset.sum_le_sum fun x _ => hf x (le_max_right k₁ k₂))
        · refine iSup_le fun k => ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (le_iSup (fun j => f j a) k)
            (le_iSup (fun j => ∑ x ∈ s, f j x) k)
    rw [hfin]
    exact iSup_le fun k => le_iSup_of_le k (sum_le_tsum s)

theorem reachProbFrom_eq_of_not_mem {M : MDP S Act} {E : Set S} (σ : M.Strategy)
    {h : History S Act} (hh : h.last ∉ E) :
    M.reachProbFrom E σ h =
      match σ.choose h with
      | none => 0
      | some a => ∑' s', M.trans h.last a s' * M.reachProbFrom E σ (h.snoc a s') := by
  have hshift : M.reachProbFrom E σ h = ⨆ k : ℕ, M.reachProbWithin E σ (k + 1) h := by
    apply le_antisymm
    · exact iSup_le fun k => le_iSup_of_le k (M.reachProbWithin_mono E σ (Nat.le_succ k) h)
    · exact iSup_le fun k => le_iSup (fun j => M.reachProbWithin E σ j h) (k + 1)
  rw [hshift]
  simp_rw [reachProbWithin_succ_of_not_mem σ _ hh]
  cases hc : σ.choose h with
  | none => simp
  | some a =>
    rw [iSup_tsum_of_monotone]
    · refine tsum_congr fun s' => ?_
      rw [← ENNReal.mul_iSup]
      rfl
    · intro s' k₁ k₂ hle
      exact mul_le_mul' le_rfl (M.reachProbWithin_mono E σ hle (h.snoc a s'))

/-- Maximal probability of reaching target set `E` from state `s` in `M`. -/
noncomputable def maxReachProbFrom (M : MDP S Act) (E : Set S) (s : S) : ℝ≥0∞ :=
  ⨆ σ : M.Strategy, M.reachProbFrom E σ (History.init s)

/-- Maximal probability of reaching target set `E` in `M` (`main.tex:139`). -/
noncomputable def maxReachProb (M : MDP S Act) (E : Set S) : ℝ≥0∞ :=
  ⨆ σ : M.Strategy, M.reachProb E σ

/-- Minimal probability of reaching target set `E` in `M` (`main.tex:312`). -/
noncomputable def minReachProb (M : MDP S Act) (E : Set S) : ℝ≥0∞ :=
  ⨅ σ : M.Strategy, M.reachProb E σ

theorem maxReachProb_eq_maxReachProbFrom (M : MDP S Act) (E : Set S) :
    M.maxReachProb E = M.maxReachProbFrom E M.init := by
  rfl

theorem le_maxReachProb (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    M.reachProb E σ ≤ M.maxReachProb E :=
  le_iSup (fun τ => M.reachProb E τ) σ

theorem maxReachProb_le_iff (M : MDP S Act) (E : Set S) (r : ℝ≥0∞) :
    M.maxReachProb E ≤ r ↔ ∀ σ : M.Strategy, M.reachProb E σ ≤ r :=
  iSup_le_iff

theorem minReachProb_le (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    M.minReachProb E ≤ M.reachProb E σ :=
  iInf_le (fun τ => M.reachProb E τ) σ

theorem le_minReachProb_iff (M : MDP S Act) (E : Set S) (r : ℝ≥0∞) :
    r ≤ M.minReachProb E ↔ ∀ σ : M.Strategy, r ≤ M.reachProb E σ :=
  le_iInf_iff

theorem maxReachProbFrom_le_one (M : MDP S Act) (E : Set S) (s : S) :
    M.maxReachProbFrom E s ≤ 1 :=
  iSup_le fun σ => M.reachProbFrom_le_one E σ (History.init s)

theorem maxReachProbFrom_of_mem {M : MDP S Act} {E : Set S} {s : S} (hs : s ∈ E) :
    M.maxReachProbFrom E s = 1 := by
  apply le_antisymm (M.maxReachProbFrom_le_one E s)
  obtain ⟨σ⟩ := M.instNonemptyStrategy
  exact le_iSup_of_le σ (by rw [reachProbFrom_of_mem σ (by simpa using hs)])

/-- Finite-horizon optimal reachability value `V_k(s)` for `M` via Bellman recursion. -/
noncomputable def optReachProbWithin (M : MDP S Act) (E : Set S) : ℕ → S → ℝ≥0∞
  | 0, s => by classical exact if s ∈ E then 1 else 0
  | k + 1, s => by
    classical
    exact if s ∈ E then 1
    else ⨆ (a : Act) (_ : M.Enabled s a), ∑' s', M.trans s a s' * M.optReachProbWithin E k s'

theorem optReachProbWithin_of_mem {M : MDP S Act} {E : Set S} (k : ℕ) {s : S} (hs : s ∈ E) :
    M.optReachProbWithin E k s = 1 := by
  cases k <;> simp [optReachProbWithin, hs]

theorem optReachProbWithin_zero_of_not_mem {M : MDP S Act} {E : Set S} {s : S} (hs : s ∉ E) :
    M.optReachProbWithin E 0 s = 0 := by
  simp [optReachProbWithin, hs]

theorem optReachProbWithin_succ_of_not_mem {M : MDP S Act} {E : Set S} (k : ℕ)
    {s : S} (hs : s ∉ E) :
    M.optReachProbWithin E (k + 1) s =
      ⨆ (a : Act) (_ : M.Enabled s a), ∑' s', M.trans s a s' * M.optReachProbWithin E k s' := by
  conv_lhs => unfold optReachProbWithin
  simp [hs]

theorem optReachProbWithin_le_one (M : MDP S Act) (E : Set S) :
    ∀ (k : ℕ) (s : S), M.optReachProbWithin E k s ≤ 1
  | 0, s => by
    by_cases hs : s ∈ E
    · rw [optReachProbWithin_of_mem 0 hs]
    · rw [optReachProbWithin_zero_of_not_mem hs]; exact zero_le
  | k + 1, s => by
    by_cases hs : s ∈ E
    · rw [optReachProbWithin_of_mem (k + 1) hs]
    · rw [optReachProbWithin_succ_of_not_mem k hs]
      refine iSup₂_le fun a ha => ?_
      calc
        ∑' s', M.trans s a s' * M.optReachProbWithin E k s'
            ≤ ∑' s', M.trans s a s' * 1 :=
              tsum_le_tsum fun s' =>
                mul_le_mul' le_rfl (M.optReachProbWithin_le_one E k s')
        _ = 1 := by simp [M.tsum_trans_eq_one ha]

private theorem optReachProbWithin_le_succ (M : MDP S Act) (E : Set S) :
    ∀ (k : ℕ) (s : S), M.optReachProbWithin E k s ≤ M.optReachProbWithin E (k + 1) s
  | 0, s => by
    by_cases hs : s ∈ E
    · rw [optReachProbWithin_of_mem 0 hs, optReachProbWithin_of_mem 1 hs]
    · rw [optReachProbWithin_zero_of_not_mem hs]; exact zero_le
  | k + 1, s => by
    by_cases hs : s ∈ E
    · rw [optReachProbWithin_of_mem (k + 1) hs, optReachProbWithin_of_mem (k + 2) hs]
    · rw [optReachProbWithin_succ_of_not_mem k hs, optReachProbWithin_succ_of_not_mem (k + 1) hs]
      exact iSup₂_mono fun a _ =>
        tsum_le_tsum fun s' => mul_le_mul' le_rfl (optReachProbWithin_le_succ M E k s')

theorem optReachProbWithin_mono (M : MDP S Act) (E : Set S) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ s : S,
      M.optReachProbWithin E k₁ s ≤ M.optReachProbWithin E k₂ s := by
  intro k₁ k₂ hle
  induction hle with
  | refl => intro s; exact le_rfl
  | @step k _ ih => intro s; exact le_trans (ih s) (optReachProbWithin_le_succ M E k s)

theorem reachProbWithin_le_optReachProbWithin (M : MDP S Act) (E : Set S) (σ : M.Strategy) :
    ∀ (k : ℕ) (h : History S Act),
      M.reachProbWithin E σ k h ≤ M.optReachProbWithin E k h.last
  | 0, h => by
    by_cases hh : h.last ∈ E
    · rw [reachProbWithin_of_mem σ 0 hh, optReachProbWithin_of_mem 0 hh]
    · rw [reachProbWithin_zero_of_not_mem σ hh, optReachProbWithin_zero_of_not_mem hh]
  | k + 1, h => by
    by_cases hh : h.last ∈ E
    · rw [reachProbWithin_of_mem σ (k + 1) hh, optReachProbWithin_of_mem (k + 1) hh]
    · rw [reachProbWithin_succ_of_not_mem σ k hh, optReachProbWithin_succ_of_not_mem k hh]
      cases hc : σ.choose h with
      | none => exact zero_le
      | some a =>
        have ha : M.Enabled h.last a := σ.enabled_of_choose h a hc
        refine le_iSup₂_of_le a ha ?_
        refine tsum_le_tsum fun s' => ?_
        have hih := M.reachProbWithin_le_optReachProbWithin E σ k (h.snoc a s')
        simpa [History.last_snoc] using mul_le_mul' le_rfl hih

private theorem exists_add_lt_of_lt_add {t a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : t < a + b) : ∃ t₁ t₂ : ℝ≥0∞, t₁ < a ∧ t₂ < b ∧ t < t₁ + t₂ := by
  have h1 : ∃ t₁ : ℝ≥0∞, t₁ < a ∧ t < t₁ + b := by
    have hsup : (⨆ x : { t₁ : ℝ≥0∞ // t₁ < a }, x.1 + b) = a + b := by
      have : Nonempty { t₁ : ℝ≥0∞ // t₁ < a } := ⟨⟨0, pos_iff_ne_zero.mpr ha⟩⟩
      rw [← ENNReal.iSup_add]
      congr 1
      apply le_antisymm
      · exact iSup_le fun x => le_of_lt x.2
      · exact le_of_forall_lt fun x hx => by
          obtain ⟨z, hxz, hza⟩ := exists_between hx
          exact lt_of_lt_of_le hxz (le_iSup (fun y : { t₁ : ℝ≥0∞ // t₁ < a } => y.1) ⟨z, hza⟩)
    rw [← hsup] at ht
    obtain ⟨⟨t₁, ht₁⟩, hlt⟩ := lt_iSup_iff.mp ht
    exact ⟨t₁, ht₁, hlt⟩
  obtain ⟨t₁, ht₁, hlt₁⟩ := h1
  have hsup2 : (⨆ x : { t₂ : ℝ≥0∞ // t₂ < b }, t₁ + x.1) = t₁ + b := by
    have : Nonempty { t₂ : ℝ≥0∞ // t₂ < b } := ⟨⟨0, pos_iff_ne_zero.mpr hb⟩⟩
    rw [← ENNReal.add_iSup]
    congr 1
    apply le_antisymm
    · exact iSup_le fun x => le_of_lt x.2
    · exact le_of_forall_lt fun x hx => by
        obtain ⟨z, hxz, hzb⟩ := exists_between hx
        exact lt_of_lt_of_le hxz (le_iSup (fun y : { t₂ : ℝ≥0∞ // t₂ < b } => y.1) ⟨z, hzb⟩)
  rw [← hsup2] at hlt₁
  obtain ⟨⟨t₂, ht₂⟩, hlt₂⟩ := lt_iSup_iff.mp hlt₁
  exact ⟨t₁, t₂, ht₁, ht₂, hlt₂⟩

private theorem lt_sum_exists_lt_terms {ι : Type*} (F : Finset ι) (w v : ι → ℝ≥0∞) {t : ℝ≥0∞}
    (ht : t < ∑ x ∈ F, w x * v x) :
    ∃ u : ι → ℝ≥0∞, (∀ x ∈ F, u x < v x ∨ u x = 0) ∧ t < ∑ x ∈ F, w x * u x := by
  classical
  induction F using Finset.induction_on generalizing t with
  | empty =>
    simp at ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at ht
    by_cases hzero : w a * v a = 0
    · rw [hzero, zero_add] at ht
      obtain ⟨u, hu, htu⟩ := ih ht
      refine ⟨Function.update u a 0, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxs
        · right; simp
        · have hne : x ≠ a := fun h => ha (h ▸ hxs)
          simpa [Function.update_of_ne hne] using hu x hxs
      · rw [Finset.sum_insert ha, Function.update_self, mul_zero, zero_add]
        have hsum_eq : ∑ x ∈ s, w x * Function.update u a 0 x = ∑ x ∈ s, w x * u x := by
          refine Finset.sum_congr rfl fun x hxs => ?_
          have hne : x ≠ a := fun h => ha (h ▸ hxs)
          rw [Function.update_of_ne hne]
        rwa [hsum_eq]
    · have hwa : w a ≠ 0 := left_ne_zero_of_mul hzero
      have hva : v a ≠ 0 := right_ne_zero_of_mul hzero
      by_cases hrest : ∑ x ∈ s, w x * v x = 0
      · rw [hrest, add_zero] at ht
        have hlt_va : t / w a < v a := by
          by_cases hwat : w a = ⊤
          · rw [hwat, ENNReal.div_top]
            exact pos_iff_ne_zero.mpr hva
          · exact (ENNReal.div_lt_iff (Or.inl hwa) (Or.inl hwat)).mpr
              (by simpa [mul_comm] using ht)
        obtain ⟨u₀, hu₀_gt, hu₀_lt⟩ := exists_between hlt_va
        refine ⟨Function.update (fun _ => 0) a u₀, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxs
          · left; simpa using hu₀_lt
          · right
            have hne : x ≠ a := fun h => ha (h ▸ hxs)
            simp [Function.update_of_ne hne]
        · rw [Finset.sum_insert ha, Function.update_self]
          refine lt_of_lt_of_le ?_ le_self_add
          by_cases hwat : w a = ⊤
          · rw [hwat, ENNReal.top_mul (ne_of_gt (lt_of_le_of_lt zero_le hu₀_gt))]
            exact lt_of_lt_of_le ht le_top
          · simpa [mul_comm] using (ENNReal.div_lt_iff (Or.inl hwa) (Or.inl hwat)).mp hu₀_gt
      · obtain ⟨t₁, t₂, ht₁, ht₂, hadd⟩ := exists_add_lt_of_lt_add hzero hrest ht
        obtain ⟨u, hu, htu₂⟩ := ih ht₂
        have hlt_va : t₁ / w a < v a := by
          by_cases hwat : w a = ⊤
          · rw [hwat, ENNReal.div_top]
            exact pos_iff_ne_zero.mpr hva
          · exact (ENNReal.div_lt_iff (Or.inl hwa) (Or.inl hwat)).mpr
              (by simpa [mul_comm] using ht₁)
        obtain ⟨u₀, hu₀_gt, hu₀_lt⟩ := exists_between hlt_va
        refine ⟨Function.update u a u₀, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxs
          · left; simpa using hu₀_lt
          · have hne : x ≠ a := fun h => ha (h ▸ hxs)
            simpa [Function.update_of_ne hne] using hu x hxs
        · rw [Finset.sum_insert ha, Function.update_self]
          have hsum_eq : ∑ x ∈ s, w x * Function.update u a u₀ x = ∑ x ∈ s, w x * u x := by
            refine Finset.sum_congr rfl fun x hxs => ?_
            have hne : x ≠ a := fun h => ha (h ▸ hxs)
            rw [Function.update_of_ne hne]
          rw [hsum_eq]
          have ht₁_lt : t₁ < w a * u₀ := by
            by_cases hwat : w a = ⊤
            · rw [hwat, ENNReal.top_mul (ne_of_gt (lt_of_le_of_lt zero_le hu₀_gt))]
              exact lt_of_lt_of_le ht₁ le_top
            · simpa [mul_comm] using (ENNReal.div_lt_iff (Or.inl hwa) (Or.inl hwat)).mp hu₀_gt
          exact lt_trans hadd (ENNReal.add_lt_add ht₁_lt htu₂)

theorem optReachProbWithin_eq_iSup_reachProbWithin (M : MDP S Act) (E : Set S) :
    ∀ (k : ℕ) (s : S),
      M.optReachProbWithin E k s = ⨆ σ : M.Strategy, M.reachProbWithin E σ k (History.init s) := by
  intro k
  induction k with
  | zero =>
    intro s
    obtain ⟨σ₀⟩ := M.instNonemptyStrategy
    by_cases hs : s ∈ E
    · apply le_antisymm
      · rw [optReachProbWithin_of_mem 0 hs]
        exact le_iSup_of_le σ₀ (by rw [reachProbWithin_of_mem σ₀ 0 (by simpa using hs)])
      · exact iSup_le fun σ => by
          rw [optReachProbWithin_of_mem 0 hs, reachProbWithin_of_mem σ 0 (by simpa using hs)]
    · apply le_antisymm
      · rw [optReachProbWithin_zero_of_not_mem hs]; exact zero_le
      · exact iSup_le fun σ => by
          rw [optReachProbWithin_zero_of_not_mem hs,
            reachProbWithin_zero_of_not_mem σ (by simpa using hs)]
  | succ k ih =>
    intro s
    apply le_antisymm
    · by_cases hs : s ∈ E
      · obtain ⟨σ₀⟩ := M.instNonemptyStrategy
        rw [optReachProbWithin_of_mem (k + 1) hs]
        exact le_iSup_of_le σ₀ (by rw [reachProbWithin_of_mem σ₀ (k + 1) (by simpa using hs)])
      · refine le_of_forall_lt fun t ht => ?_
        rw [optReachProbWithin_succ_of_not_mem k hs] at ht
        obtain ⟨a, hta⟩ := lt_iSup_iff.mp ht
        obtain ⟨ha, hta⟩ := lt_iSup_iff.mp hta
        rw [tsum_eq_iSup_sum] at hta
        obtain ⟨F, htF⟩ := lt_iSup_iff.mp hta
        obtain ⟨u, hu, htu⟩ := lt_sum_exists_lt_terms F (fun s' => M.trans s a s')
          (fun s' => M.optReachProbWithin E k s') htF
        have hsub : ∀ s' : S, ∃ σ : M.Strategy,
            s' ∈ F → u s' ≤ M.reachProbWithin E σ k (History.init s') := by
          intro s'
          by_cases hmem : s' ∈ F
          · rcases hu s' hmem with hlt | hu0
            · rw [ih s'] at hlt
              obtain ⟨σ, hσ⟩ := lt_iSup_iff.mp hlt
              exact ⟨σ, fun _ => le_of_lt hσ⟩
            · obtain ⟨σ₀⟩ := M.instNonemptyStrategy
              exact ⟨σ₀, fun _ => by simp [hu0]⟩
          · obtain ⟨σ₀⟩ := M.instNonemptyStrategy
            exact ⟨σ₀, fun hm => (hmem hm).elim⟩
        choose sub hsub using hsub
        refine lt_of_lt_of_le htu ?_
        refine le_trans ?_ (le_iSup (fun σ : M.Strategy =>
          M.reachProbWithin E σ (k + 1) (History.init s)) (Strategy.prepend s a ha sub))
        rw [reachProbWithin_prepend_succ M E s hs a ha sub k]
        calc
          ∑ s' ∈ F, M.trans s a s' * u s'
              ≤ ∑ s' ∈ F, M.trans s a s' * M.reachProbWithin E (sub s') k (History.init s') :=
                Finset.sum_le_sum fun s' hs' => mul_le_mul' le_rfl (hsub s' hs')
          _ ≤ ∑' s', M.trans s a s' * M.reachProbWithin E (sub s') k (History.init s') :=
                sum_le_tsum F
    · exact iSup_le fun σ => by
        simpa [History.last_init] using
          M.reachProbWithin_le_optReachProbWithin E σ (k + 1) (History.init s)

/-- Maximal reachability probability from `s` equals the supremum of finite-horizon optimal
values `V_k(s)`. -/
theorem maxReachProbFrom_eq_iSup_optReachProbWithin (M : MDP S Act) (E : Set S) (s : S) :
    M.maxReachProbFrom E s = ⨆ k : ℕ, M.optReachProbWithin E k s := by
  unfold maxReachProbFrom reachProbFrom
  rw [iSup_comm]
  refine iSup_congr fun k => ?_
  exact (M.optReachProbWithin_eq_iSup_reachProbWithin E k s).symm

/-- Bellman optimality equation for maximal reachability probability at any non-target state
on an arbitrary MDP. -/
theorem maxReachProbFrom_eq_bellman_of_not_mem (M : MDP S Act) (E : Set S) {s : S}
    (hs : s ∉ E) :
    M.maxReachProbFrom E s =
      ⨆ (a : Act) (_ : M.Enabled s a), ∑' s', M.trans s a s' * M.maxReachProbFrom E s' := by
  rw [maxReachProbFrom_eq_iSup_optReachProbWithin]
  have hshift : (⨆ k : ℕ, M.optReachProbWithin E k s) =
      ⨆ k : ℕ, M.optReachProbWithin E (k + 1) s := by
    apply le_antisymm
    · exact iSup_le fun k => le_iSup_of_le k (M.optReachProbWithin_mono E (Nat.le_succ k) s)
    · exact iSup_le fun k => le_iSup (fun j => M.optReachProbWithin E j s) (k + 1)
  rw [hshift]
  have hstep : ∀ k : ℕ, M.optReachProbWithin E (k + 1) s =
      ⨆ (a : Act) (_ : M.Enabled s a), ∑' s', M.trans s a s' * M.optReachProbWithin E k s' :=
    fun k => M.optReachProbWithin_succ_of_not_mem k hs
  simp_rw [hstep]
  apply le_antisymm
  · refine iSup_le fun k => iSup₂_le fun a ha => le_iSup₂_of_le a ha ?_
    refine tsum_le_tsum fun s' => mul_le_mul' le_rfl ?_
    rw [maxReachProbFrom_eq_iSup_optReachProbWithin]
    exact le_iSup (fun j => M.optReachProbWithin E j s') k
  · refine iSup₂_le fun a ha => ?_
    have hmon : (∑' s', M.trans s a s' * M.maxReachProbFrom E s') =
        ⨆ k : ℕ, ∑' s', M.trans s a s' * M.optReachProbWithin E k s' := by
      rw [iSup_tsum_of_monotone]
      · refine tsum_congr fun s' => ?_
        rw [← ENNReal.mul_iSup, maxReachProbFrom_eq_iSup_optReachProbWithin]
      · intro s' k₁ k₂ hle
        exact mul_le_mul' le_rfl (M.optReachProbWithin_mono E hle s')
    rw [hmon]
    exact iSup_le fun k => le_iSup_of_le k (le_iSup₂_of_le a ha le_rfl)

end MDP

end

end Papers.arxiv_2406_00824
