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

public import Papers.arxiv_2405_15723.DecisionTree

import Mathlib.Tactic.Linarith

/-!
# Concrete Examples: Euclidean Algorithm and Impossibility Counterexample

This module formalizes the concrete infinite-state systems analyzed in Abate, Giacobbe, and
Schnitzer, *Bisimulation Learning* (`arXiv:2405.15723`, `main.tex`):

1. **Section 2 (`fig:euclid`) & Section 4.2 (`fig:polylab`) — Euclidean Algorithm on `ℤ × ℤ`**:
   The deterministic infinite-state program subtracting the smaller variable from the larger until
   `x = y`, its label-preserving binary decision tree (`euclidBDT`), its 3-class stutter-insensitive
   bisimulation `{a, t, n}` certified via Theorem 3 (`thm:stateclass`) with linear ranking function
   `h(x, y) = (x + y).toNat`, and its exact conditional termination precondition
   `x = y ∨ (1 ≤ x ∧ 1 ≤ y)`. This also serves as a non-degenerate infinite-state joint witness
   exercising Lemmas 1–2, Theorems 1–3, Verifier Soundness, and Definition 8.
2. **Section 5.2.4 (`fig:ctx`, `main.tex:901-944`) — Limitations / Impossibility Counterexample**:
   The deterministic countdown system on `ℕ` labelled by `{zero, odd, even}`, the recursive family
   of $\mathrm{LTL}_{\setminus \bigcirc}$ formulas `countdownFormula n` distinguishing each state
   `n` from all smaller states, and the proof (via Theorem 1) that every stutter-insensitive
   bisimulation is the identity relation, hence no finite stutter-insensitive bisimulation or
   finite state classifier exists.

## Main definitions

- `EuclidAP`, `EuclidClass`, `euclidStep`, `euclidTS`, `euclidBDT`, `euclidQuotStep`, `euclidRank`.
- `CountdownAP`, `countdownTS`, `countdownTSWithInit`, `countdownFormula`.

## Main results

- `euclid_verifier_unsat`, `euclid_isStutterInsensitiveBisimulation`, and `euclid_terminates_iff`:
  Certified 3-class bisimulation and exact conditional termination for Figure 1 & Figure 6.
- `countdown_sat_iff`, `countdown_stutterInsensitiveBisimulation_eq`,
  `countdown_no_finite_stutterInsensitiveBisimulation`, and
  `countdown_no_finite_classifier_bisimulation`: Impossibility of a finite stutter-insensitive
  bisimulation for Figure 7 (`main.tex:903-944`).
-/

public section

namespace Papers.arxiv_2405_15723

/-! ## Section 2 (`fig:euclid`) & Figure 6 (`fig:polylab`): Euclidean Algorithm -/

/-- Atomic propositions for the Euclidean algorithm (Section 2, `fig:euclid`). -/
inductive EuclidAP
  /-- The loop condition `x ≠ y` is violated, i.e. the program has terminated (`x = y`). -/
  | terminated
  deriving DecidableEq

/-- The three abstract states `{a, t, n}` of the learned Euclidean quotient
(Figure 1b, `main.tex:227-235`). -/
inductive EuclidClass
  /-- Accepting / eventually-terminating region: `x ≠ y ∧ x ≥ 1 ∧ y ≥ 1`. -/
  | a
  /-- Terminated region: `x = y`. -/
  | t
  /-- Non-terminating region: `x ≠ y ∧ (x < 1 ∨ y < 1)`. -/
  | n
  deriving DecidableEq

/-- One step of the Euclidean subtraction loop on `ℤ × ℤ` (Figure 1a, `main.tex:207-214`),
self-looping once `x = y`. -/
def euclidStep (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.1 = s.2 then s
  else if s.2 < s.1 then (s.1 - s.2, s.2)
  else (s.1, s.2 - s.1)

/-- The Euclidean algorithm as a deterministic labelled transition system over `ℤ × ℤ` with
initial region `I` (Figure 1a, `main.tex:197-248`). -/
def euclidTS (I : Set (ℤ × ℤ)) : LabelledTransitionSystem (ℤ × ℤ) EuclidAP where
  init := I
  trans s := {euclidStep s}
  nonblocking s := ⟨euclidStep s, rfl⟩
  label s := if s.1 = s.2 then {.terminated} else ∅

/-- `euclidTS I` is deterministic for every initial region `I`. -/
theorem euclidTS_isDeterministic (I : Set (ℤ × ℤ)) : (euclidTS I).IsDeterministic :=
  (TransitionSystem.isDeterministic_iff _).mpr (fun s ↦ ⟨euclidStep s, rfl, fun _ h ↦ h⟩)

/-- `nextState` of `euclidTS I` is `euclidStep`. -/
theorem euclidTS_nextState (I : Set (ℤ × ℤ)) (s : ℤ × ℤ) :
    (euclidTS I).nextState (euclidTS_isDeterministic I) s = euclidStep s :=
  (euclidTS I).nextState_eq_of_mem (euclidTS_isDeterministic I) rfl

/-- Label-preserving binary decision tree for the Euclidean algorithm combining the top nodes
`x - y` and `y - x` of Figure 6 (`fig:polylab`, `main.tex:758-781`) with the learned partition
of Figure 1b (`fig:euclid`). -/
def euclidBDT : BDTTemplate (ℤ × ℤ) Unit EuclidClass :=
  .node (fun _ s ↦ (s.1 - s.2 : ℝ))
    (.node (fun _ s ↦ (s.2 - s.1 : ℝ))
      (.leaf .t)
      (.node (fun _ s ↦ (s.2 - 1 : ℝ)) (.leaf .a) (.leaf .n)))
    (.node (fun _ s ↦ (s.1 - 1 : ℝ)) (.leaf .a) (.leaf .n))

/-- The classifier induced by `euclidBDT`. -/
noncomputable def euclidClassifier (s : ℤ × ℤ) : EuclidClass :=
  euclidBDT.eval () s

/-- Characterization of the `t` class of `euclidBDT`: `x = y`. -/
theorem euclidClassifier_eq_t_iff (s : ℤ × ℤ) :
    euclidClassifier s = .t ↔ s.1 = s.2 := by
  unfold euclidClassifier euclidBDT
  by_cases h1 : s.2 ≤ s.1
  · have hr1 : 0 ≤ ((s.1 : ℝ) - (s.2 : ℝ)) := by
      have : (s.2 : ℝ) ≤ (s.1 : ℝ) := Int.cast_le.mpr h1
      linarith
    rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hr1]
    by_cases h2 : s.1 ≤ s.2
    · have hr2 : 0 ≤ ((s.2 : ℝ) - (s.1 : ℝ)) := by
        have : (s.1 : ℝ) ≤ (s.2 : ℝ) := Int.cast_le.mpr h2
        linarith
      rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hr2, BDTTemplate.eval_leaf]
      exact ⟨fun _ ↦ le_antisymm h2 h1, fun _ ↦ rfl⟩
    · have hr2 : ((s.2 : ℝ) - (s.1 : ℝ)) < 0 := by
        have : (s.2 : ℝ) < (s.1 : ℝ) := Int.cast_lt.mpr (lt_of_not_ge h2)
        linarith
      rw [BDTTemplate.eval_node_of_neg _ _ _ () s hr2]
      by_cases hy : (1 : ℤ) ≤ s.2
      · have hry : 0 ≤ ((s.2 : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast hy
          linarith
        rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hry, BDTTemplate.eval_leaf]
        exact ⟨fun h ↦ absurd h (by decide), fun heq ↦ absurd (le_of_eq heq) h2⟩
      · have hry : ((s.2 : ℝ) - 1) < 0 := by
          have : (s.2 : ℝ) < (1 : ℝ) := by exact_mod_cast (lt_of_not_ge hy)
          linarith
        rw [BDTTemplate.eval_node_of_neg _ _ _ () s hry, BDTTemplate.eval_leaf]
        exact ⟨fun h ↦ absurd h (by decide), fun heq ↦ absurd (le_of_eq heq) h2⟩
  · have hr1 : ((s.1 : ℝ) - (s.2 : ℝ)) < 0 := by
      have : (s.1 : ℝ) < (s.2 : ℝ) := Int.cast_lt.mpr (lt_of_not_ge h1)
      linarith
    rw [BDTTemplate.eval_node_of_neg _ _ _ () s hr1]
    by_cases hx : (1 : ℤ) ≤ s.1
    · have hrx : 0 ≤ ((s.1 : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hx
        linarith
      rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hrx, BDTTemplate.eval_leaf]
      exact ⟨fun h ↦ absurd h (by decide), fun heq ↦ absurd (le_of_eq heq.symm) h1⟩
    · have hrx : ((s.1 : ℝ) - 1) < 0 := by
        have : (s.1 : ℝ) < (1 : ℝ) := by exact_mod_cast (lt_of_not_ge hx)
        linarith
      rw [BDTTemplate.eval_node_of_neg _ _ _ () s hrx, BDTTemplate.eval_leaf]
      exact ⟨fun h ↦ absurd h (by decide), fun heq ↦ absurd (le_of_eq heq.symm) h1⟩

/-- Characterization of the `a` class of `euclidBDT`: `x ≠ y ∧ 1 ≤ x ∧ 1 ≤ y`. -/
theorem euclidClassifier_eq_a_iff (s : ℤ × ℤ) :
    euclidClassifier s = .a ↔ s.1 ≠ s.2 ∧ 1 ≤ s.1 ∧ 1 ≤ s.2 := by
  unfold euclidClassifier euclidBDT
  by_cases h1 : s.2 ≤ s.1
  · have hr1 : 0 ≤ ((s.1 : ℝ) - (s.2 : ℝ)) := by
      have : (s.2 : ℝ) ≤ (s.1 : ℝ) := Int.cast_le.mpr h1
      linarith
    rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hr1]
    by_cases h2 : s.1 ≤ s.2
    · have hr2 : 0 ≤ ((s.2 : ℝ) - (s.1 : ℝ)) := by
        have : (s.1 : ℝ) ≤ (s.2 : ℝ) := Int.cast_le.mpr h2
        linarith
      rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hr2, BDTTemplate.eval_leaf]
      exact ⟨fun h ↦ absurd h (by decide), fun ⟨hne, _⟩ ↦ absurd (le_antisymm h2 h1) hne⟩
    · have hr2 : ((s.2 : ℝ) - (s.1 : ℝ)) < 0 := by
        have : (s.2 : ℝ) < (s.1 : ℝ) := Int.cast_lt.mpr (lt_of_not_ge h2)
        linarith
      rw [BDTTemplate.eval_node_of_neg _ _ _ () s hr2]
      by_cases hy : (1 : ℤ) ≤ s.2
      · have hry : 0 ≤ ((s.2 : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast hy
          linarith
        rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hry, BDTTemplate.eval_leaf]
        exact ⟨fun _ ↦ ⟨fun heq ↦ h2 (le_of_eq heq), by omega, hy⟩, fun _ ↦ rfl⟩
      · have hry : ((s.2 : ℝ) - 1) < 0 := by
          have : (s.2 : ℝ) < (1 : ℝ) := by exact_mod_cast (lt_of_not_ge hy)
          linarith
        rw [BDTTemplate.eval_node_of_neg _ _ _ () s hry, BDTTemplate.eval_leaf]
        exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, _, hy'⟩ ↦ absurd hy' hy⟩
  · have hr1 : ((s.1 : ℝ) - (s.2 : ℝ)) < 0 := by
      have : (s.1 : ℝ) < (s.2 : ℝ) := Int.cast_lt.mpr (lt_of_not_ge h1)
      linarith
    rw [BDTTemplate.eval_node_of_neg _ _ _ () s hr1]
    by_cases hx : (1 : ℤ) ≤ s.1
    · have hrx : 0 ≤ ((s.1 : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hx
        linarith
      rw [BDTTemplate.eval_node_of_nonneg _ _ _ () s hrx, BDTTemplate.eval_leaf]
      exact ⟨fun _ ↦ ⟨fun heq ↦ h1 (le_of_eq heq.symm), hx, by omega⟩, fun _ ↦ rfl⟩
    · have hrx : ((s.1 : ℝ) - 1) < 0 := by
        have : (s.1 : ℝ) < (1 : ℝ) := by exact_mod_cast (lt_of_not_ge hx)
        linarith
      rw [BDTTemplate.eval_node_of_neg _ _ _ () s hrx, BDTTemplate.eval_leaf]
      exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hx', _⟩ ↦ absurd hx' hx⟩

/-- Characterization of the `n` class of `euclidBDT`: `x ≠ y ∧ (x < 1 ∨ y < 1)`. -/
theorem euclidClassifier_eq_n_iff (s : ℤ × ℤ) :
    euclidClassifier s = .n ↔ s.1 ≠ s.2 ∧ (s.1 < 1 ∨ s.2 < 1) := by
  have ht := euclidClassifier_eq_t_iff s
  have ha := euclidClassifier_eq_a_iff s
  cases hc : euclidClassifier s
  · rw [hc] at ha
    constructor
    · intro h; cases h
    · rintro ⟨_, hlt⟩
      have ⟨_, hx, hy⟩ := ha.mp rfl
      omega
  · rw [hc] at ht
    constructor
    · intro h; cases h
    · rintro ⟨hne, _⟩
      exact absurd (ht.mp rfl) hne
  · rw [hc] at ht ha
    constructor
    · intro _
      have hne : s.1 ≠ s.2 := fun heq ↦ by cases (ht.mpr heq)
      refine ⟨hne, ?_⟩
      by_contra hge
      push Not at hge
      cases (ha.mpr ⟨hne, hge.1, hge.2⟩)
    · intro _; rfl

/-- `euclidClassifier` is label-preserving on `euclidTS I`. -/
theorem euclidClassifier_labelPreserving (I : Set (ℤ × ℤ)) :
    (euclidTS I).IsLabelPreservingClassifier euclidClassifier := by
  rw [LabelledTransitionSystem.isLabelPreservingClassifier_iff]
  intro s₁ s₂ hEq
  have ht1 := euclidClassifier_eq_t_iff s₁
  have ht2 := euclidClassifier_eq_t_iff s₂
  have hiff : s₁.1 = s₁.2 ↔ s₂.1 = s₂.2 := by
    rw [← ht1, hEq, ht2]
  change (if s₁.1 = s₁.2 then ({EuclidAP.terminated} : Set EuclidAP) else ∅) =
    if s₂.1 = s₂.2 then {EuclidAP.terminated} else ∅
  simp only [hiff]

/-- Abstract quotient transition map `g : EuclidClass → EuclidClass` of Figure 1b
(`a ↦ t`, `t ↦ t`, `n ↦ n`). -/
def euclidQuotStep : EuclidClass → EuclidClass
  | .a => .t
  | .t => .t
  | .n => .n

/-- Linear ranking function `h_c(x, y) = (x + y).toNat` certifying termination from `a` to `t`. -/
def euclidRank (_ : EuclidClass) (s : ℤ × ℤ) : ℕ :=
  (s.1 + s.2).toNat

/-- Helper: one step of `euclidStep` on class `a` either enters `t` or stays in `a` while
strictly decreasing `(x + y).toNat`. -/
private theorem euclid_step_of_a {s : ℤ × ℤ} (ha : euclidClassifier s = .a) :
    euclidClassifier (euclidStep s) = .t ∨
      (euclidClassifier (euclidStep s) = .a ∧
        euclidRank .a (euclidStep s) < euclidRank .a s) := by
  obtain ⟨hne, hx, hy⟩ := (euclidClassifier_eq_a_iff s).mp ha
  unfold euclidStep
  split_ifs with heq0 hlt
  · exact absurd heq0 hne
  · by_cases heq : s.1 - s.2 = s.2
    · left
      exact (euclidClassifier_eq_t_iff _).mpr heq
    · right
      refine ⟨(euclidClassifier_eq_a_iff _).mpr ⟨heq, by omega, hy⟩, ?_⟩
      unfold euclidRank
      dsimp only
      omega
  · by_cases heq : s.1 = s.2 - s.1
    · left
      exact (euclidClassifier_eq_t_iff _).mpr heq
    · right
      refine ⟨(euclidClassifier_eq_a_iff _).mpr ⟨heq, hx, by omega⟩, ?_⟩
      unfold euclidRank
      dsimp only
      omega

/-- Helper: `euclidStep` leaves class `t` invariant. -/
private theorem euclid_step_of_t {s : ℤ × ℤ} (ht : euclidClassifier s = .t) :
    euclidClassifier (euclidStep s) = .t := by
  have heq := (euclidClassifier_eq_t_iff s).mp ht
  unfold euclidStep
  split_ifs
  exact ht

/-- Helper: `euclidStep` leaves class `n` invariant. -/
private theorem euclid_step_of_n {s : ℤ × ℤ} (hn : euclidClassifier s = .n) :
    euclidClassifier (euclidStep s) = .n := by
  obtain ⟨hne, hlt⟩ := (euclidClassifier_eq_n_iff s).mp hn
  apply (euclidClassifier_eq_n_iff _).mpr
  unfold euclidStep
  split_ifs with heq0 hgt
  · exact absurd heq0 hne
  · dsimp only
    have hy0 : s.2 < 1 := by omega
    exact ⟨by omega, Or.inr hy0⟩
  · dsimp only
    have hx0 : s.1 < 1 := by omega
    exact ⟨by omega, Or.inl hx0⟩

/-- **Verifier Unsatisfiability on Euclidean Algorithm** (Section 2 & Section 4.1):
No counterexample exists for `(euclidClassifier, euclidQuotStep, euclidRank)` over the entire
infinite state space `ℤ × ℤ`. -/
theorem euclid_verifier_unsat (I : Set (ℤ × ℤ)) :
    ¬ ∃ s : ℤ × ℤ,
      VerifierCounterexample (euclidTS I) (euclidTS_isDeterministic I)
        (fun _ : Unit ↦ euclidClassifier) (fun _ : Unit ↦ euclidQuotStep)
        (fun c (_ : Unit) s ↦ euclidRank c s) () () () s := by
  rintro ⟨s, hcex⟩
  rw [verifierCounterexample_iff, euclidTS_nextState] at hcex
  rcases hcex with hn1 | hn2
  · apply hn1
    rw [phi1_iff]
    intro c d hcd hfs hgc
    cases c <;> cases d
    · exact absurd rfl hcd
    · exact euclid_step_of_a hfs
    · cases hgc
    · cases hgc
    · exact absurd rfl hcd
    · cases hgc
    · cases hgc
    · cases hgc
    · exact absurd rfl hcd
  · apply hn2
    rw [phi2_iff]
    intro c d hcd hfs hfs'
    cases c
    · cases d
      · exact absurd rfl hcd
      · rfl
      · rcases euclid_step_of_a hfs with ht | ⟨ha, _⟩
        · rw [ht] at hfs'; cases hfs'
        · rw [ha] at hfs'; cases hfs'
    · rw [euclid_step_of_t hfs] at hfs'
      exact absurd hfs' hcd
    · rw [euclid_step_of_n hfs] at hfs'
      exact absurd hfs' hcd

/-- **Figure 1b Certification**: `Setoid.ker euclidClassifier` is a stutter-insensitive
bisimulation on the infinite-state Euclidean transition system `euclidTS I`, with quotient
transitions `a → {t}`, `t → {t}`, `n → {n}`. -/
theorem euclid_isStutterInsensitiveBisimulation (I : Set (ℤ × ℤ)) :
    (euclidTS I).IsStutterInsensitiveBisimulation (Setoid.ker euclidClassifier) :=
  (verifier_unsat_sound (euclidTS_isDeterministic I)
    (euclidClassifier_labelPreserving I) (euclid_verifier_unsat I)).1

/-- Exact conditional termination characterization for the Euclidean algorithm (Section 2,
`main.tex:197-199, 254-255`): starting from `(x, y) ∈ ℤ × ℤ`, the program satisfies
`◇ terminated` iff `x = y ∨ (1 ≤ x ∧ 1 ≤ y)`. -/
theorem euclid_terminates_iff (s : ℤ × ℤ) :
    (euclidTS {s}).Satisfies (LTLFormula.eventually (.atom .terminated)) ↔
      s.1 = s.2 ∨ (1 ≤ s.1 ∧ 1 ≤ s.2) := by
  have hsound := verifier_unsat_sound (euclidTS_isDeterministic {s})
    (euclidClassifier_labelPreserving {s}) (euclid_verifier_unsat {s})
  rcases hsound with ⟨hbis, hq, hltl⟩
  let Q := (euclidTS {s}).quotient (Setoid.ker euclidClassifier) hbis.isLabelPreserving
  rw [hltl (LTLFormula.eventually (.atom .terminated))]
  have ha_ne : (euclidClassifier ⁻¹' {EuclidClass.a}).Nonempty :=
    ⟨(2, 1), (euclidClassifier_eq_a_iff (2, 1)).mpr (by omega)⟩
  have ht_ne : (euclidClassifier ⁻¹' {EuclidClass.t}).Nonempty :=
    ⟨(0, 0), (euclidClassifier_eq_t_iff (0, 0)).mpr rfl⟩
  have hn_ne : (euclidClassifier ⁻¹' {EuclidClass.n}).Nonempty :=
    ⟨(0, 1), (euclidClassifier_eq_n_iff (0, 1)).mpr (by omega)⟩
  obtain ⟨hqa_ne, hqa_tr⟩ := hq .a ha_ne
  obtain ⟨hqn_ne, hqn_tr⟩ := hq .n hn_ne
  dsimp only [euclidQuotStep] at hqa_ne hqa_tr hqn_ne hqn_tr
  have hcls_t : LabelledTransitionSystem.classOfPreimage euclidClassifier .t hqa_ne =
      LabelledTransitionSystem.classOfPreimage euclidClassifier .t ht_ne := rfl
  have hcls_n : LabelledTransitionSystem.classOfPreimage euclidClassifier .n hqn_ne =
      LabelledTransitionSystem.classOfPreimage euclidClassifier .n hn_ne := rfl
  have hmk_t : Q.label (LabelledTransitionSystem.classOfPreimage euclidClassifier .t ht_ne) =
      {.terminated} := by
    rw [LabelledTransitionSystem.classOfPreimage_eq_mk euclidClassifier ht_ne
      ((euclidClassifier_eq_t_iff (0, 0)).mpr rfl)]
    exact LabelledTransitionSystem.quotient_label_mk _ _ _ (0, 0)
  have hmk_n : Q.label (LabelledTransitionSystem.classOfPreimage euclidClassifier .n hn_ne) =
      ∅ := by
    rw [LabelledTransitionSystem.classOfPreimage_eq_mk euclidClassifier hn_ne
      ((euclidClassifier_eq_n_iff (0, 1)).mpr (by omega))]
    change ((euclidTS {s}).quotient (Setoid.ker euclidClassifier) hbis.isLabelPreserving).label
      (Quotient.mk (Setoid.ker euclidClassifier) (0, 1)) = ∅
    rw [LabelledTransitionSystem.quotient_label_mk]
    simp [euclidTS]
  cases hc : euclidClassifier s
  · -- `s ∈ a`: `a → t` in 1 step in the quotient, so `Q ⊨ ◇ terminated` and `1 ≤ x ∧ 1 ≤ y`.
    have ⟨_, hx, hy⟩ := (euclidClassifier_eq_a_iff s).mp hc
    refine ⟨fun _ ↦ Or.inr ⟨hx, hy⟩, fun _ ↦ ?_⟩
    rw [LabelledTransitionSystem.satisfies_iff]
    intro σ hσ
    rw [LabelledTransitionSystem.satTraj_iff, LTLFormula.satTrace_eventually_iff]
    have hσ0 : σ 0 = LabelledTransitionSystem.classOfPreimage euclidClassifier .a ha_ne := by
      have hmem := hσ.mem_init
      rw [LabelledTransitionSystem.quotient_toTransitionSystem,
        TransitionSystem.mem_quotient_init_iff_exists] at hmem
      rcases hmem with ⟨u, hu, hmk⟩
      have hus : u = s := hu
      subst hus
      rw [← hmk, LabelledTransitionSystem.classOfPreimage_eq_mk euclidClassifier ha_ne hc]
    have hσ1 : σ 1 = LabelledTransitionSystem.classOfPreimage euclidClassifier .t ht_ne := by
      have hstep := hσ.isTrajectory.step 0
      rw [hσ0, hqa_tr] at hstep
      exact (Set.mem_singleton_iff.mp hstep).trans hcls_t
    refine ⟨1, Nat.zero_le 1, ?_⟩
    rw [LTLFormula.satTrace_atom, hσ1, hmk_t]
    exact Set.mem_singleton _
  · -- `s ∈ t`: `σ 0 = t` already has `terminated`, and `s.1 = s.2`.
    have heq := (euclidClassifier_eq_t_iff s).mp hc
    refine ⟨fun _ ↦ Or.inl heq, fun _ ↦ ?_⟩
    rw [LabelledTransitionSystem.satisfies_iff]
    intro σ hσ
    rw [LabelledTransitionSystem.satTraj_iff, LTLFormula.satTrace_eventually_iff]
    have hσ0 : σ 0 = LabelledTransitionSystem.classOfPreimage euclidClassifier .t ht_ne := by
      have hmem := hσ.mem_init
      rw [LabelledTransitionSystem.quotient_toTransitionSystem,
        TransitionSystem.mem_quotient_init_iff_exists] at hmem
      rcases hmem with ⟨u, hu, hmk⟩
      have hus : u = s := hu
      subst hus
      rw [← hmk, LabelledTransitionSystem.classOfPreimage_eq_mk euclidClassifier ht_ne hc]
    refine ⟨0, le_refl 0, ?_⟩
    rw [LTLFormula.satTrace_atom, hσ0, hmk_t]
    exact Set.mem_singleton _
  · -- `s ∈ n`: `n ↺` loops forever in `Q`, so `Q ⊭ ◇ terminated` and `¬(x = y ∨ (1 ≤ x ∧ 1 ≤ y))`.
    have ⟨hne, hlt⟩ := (euclidClassifier_eq_n_iff s).mp hc
    refine ⟨fun hQ ↦ ?_, fun hgood ↦ ?_⟩
    · exfalso
      rw [LabelledTransitionSystem.satisfies_iff] at hQ
      let Rn := LabelledTransitionSystem.classOfPreimage euclidClassifier .n hn_ne
      have hRn_init : Rn ∈ Q.init := by
        rw [LabelledTransitionSystem.quotient_toTransitionSystem,
          TransitionSystem.mem_quotient_init_iff_exists]
        exact ⟨s, rfl,
          (LabelledTransitionSystem.classOfPreimage_eq_mk euclidClassifier hn_ne hc).symm⟩
      have hRn_loop : Rn ∈ Q.trans Rn := by
        dsimp only [Q]
        rw [hqn_tr, hcls_n]
        exact Set.mem_singleton _
      have htraj : Q.IsInitTrajectory (fun _ ↦ Rn) :=
        (TransitionSystem.isInitTrajectory_iff _ _).mpr
          ⟨hRn_init, (TransitionSystem.isTrajectory_iff _ _).mpr (fun _ ↦ hRn_loop)⟩
      have hsat := hQ (fun _ ↦ Rn) htraj
      rw [LabelledTransitionSystem.satTraj_iff, LTLFormula.satTrace_eventually_iff] at hsat
      rcases hsat with ⟨k, _, hk⟩
      rw [LTLFormula.satTrace_atom] at hk
      change EuclidAP.terminated ∈ Q.label Rn at hk
      rw [hmk_n] at hk
      exact hk
    · rcases hgood with heq | ⟨hx, hy⟩
      · exact absurd heq hne
      · omega

/-! ## Section 5.2.4 (`fig:ctx`, `main.tex:901-944`): Impossibility Counterexample -/

/-- Atomic propositions `{zero, odd, even}` for the Section 5.2.4 countdown system
(`fig:ctx`, `main.tex:903-944`). -/
inductive CountdownAP
  /-- State `0`. -/
  | zero
  /-- Positive odd states `1, 3, 5, ...`. -/
  | odd
  /-- Positive even states `2, 4, 6, ...`. -/
  | even
  deriving DecidableEq

/-- The countdown transition system on `ℕ` with initial region `I`: `T(0) = {0}`,
`T(n + 1) = {n}`, labelled by `{zero}`, `{odd}`, `{even}` (`fig:ctx`, `main.tex:903-941`). -/
def countdownTSWithInit (I : Set ℕ) : LabelledTransitionSystem ℕ CountdownAP where
  init := I
  trans n := {n - 1}
  nonblocking n := ⟨n - 1, rfl⟩
  label
    | 0 => {.zero}
    | n + 1 => if (n + 1) % 2 = 1 then {.odd} else {.even}

/-- The full countdown system of Section 5.2.4 (`init = Set.univ`). -/
def countdownTS : LabelledTransitionSystem ℕ CountdownAP :=
  countdownTSWithInit Set.univ

/-- `countdownTSWithInit I` is deterministic for every initial region `I`. -/
theorem countdownTSWithInit_isDeterministic (I : Set ℕ) :
    (countdownTSWithInit I).IsDeterministic :=
  (TransitionSystem.isDeterministic_iff _).mpr (fun n ↦ ⟨n - 1, rfl, fun _ h ↦ h⟩)

/-- `countdownTS` is deterministic. -/
theorem countdownTS_isDeterministic : countdownTS.IsDeterministic :=
  countdownTSWithInit_isDeterministic Set.univ

/-- The unique infinite trajectory from `m` in `countdownTSWithInit I` is `i ↦ m - i`. -/
theorem countdown_detTrajectory_eq (I : Set ℕ) (m i : ℕ) :
    (countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I) m i = m - i := by
  induction i with
  | zero =>
    rw [TransitionSystem.detTrajectory_zero, Nat.sub_zero]
  | succ k ih =>
    rw [TransitionSystem.detTrajectory_succ, ih]
    have hnext : (countdownTSWithInit I).nextState (countdownTSWithInit_isDeterministic I) (m - k) =
        m - k - 1 :=
      (countdownTSWithInit I).nextState_eq_of_mem (countdownTSWithInit_isDeterministic I) rfl
    rw [hnext, Nat.sub_sub]

/-- Recursive family of $\mathrm{LTL}_{\setminus \bigcirc}$ formulas distinguishing each state `n`
in `countdownTS` from all smaller states (`main.tex:943`):
- `φ_0 = ◇ zero`
- `φ_(2k+1) = ◇ (odd ∧ φ_(2k))`
- `φ_(2k+2) = ◇ (even ∧ φ_(2k+1))` -/
def countdownFormula : ℕ → LTLFormula CountdownAP
  | 0 => LTLFormula.eventually (.atom .zero)
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      LTLFormula.eventually (.and (.atom .odd) (countdownFormula n))
    else
      LTLFormula.eventually (.and (.atom .even) (countdownFormula n))

/-- `countdownFormula 2` is literally `◇ (even ∧ ◇ (odd ∧ ◇ zero))` (`main.tex:943`). -/
theorem countdownFormula_two :
    countdownFormula 2 =
      LTLFormula.eventually (.and (.atom .even)
        (LTLFormula.eventually (.and (.atom .odd) (LTLFormula.eventually (.atom .zero))))) := by
  rfl

/-- Exact satisfaction characterization (`main.tex:943`): the trajectory starting at `m` in
`countdownTSWithInit I` satisfies `countdownFormula n` iff `n ≤ m`. -/
theorem countdown_sat_iff (I : Set ℕ) (n : ℕ) :
    ∀ m : ℕ,
      (countdownTSWithInit I).SatTraj
          ((countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I) m)
          0 (countdownFormula n) ↔
        n ≤ m := by
  induction n with
  | zero =>
    intro m
    rw [LabelledTransitionSystem.satTraj_iff, countdownFormula, LTLFormula.satTrace_eventually_iff]
    refine ⟨fun _ ↦ Nat.zero_le m, fun _ ↦ ⟨m, Nat.zero_le m, ?_⟩⟩
    rw [LTLFormula.satTrace_atom, countdown_detTrajectory_eq, Nat.sub_self]
    exact Set.mem_singleton _
  | succ n ih =>
    intro m
    have hshift : ∀ (k : ℕ) (φ : LTLFormula CountdownAP),
        φ.SatTrace (fun j ↦ (countdownTSWithInit I).label
          ((countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I) m j)) k ↔
        φ.SatTrace (fun j ↦ (countdownTSWithInit I).label
          ((countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I) (m - k) j))
          0 := by
      intro k φ
      have htr : (fun j ↦ (countdownTSWithInit I).label
          ((countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I)
            (m - k) j)) =
          (fun j ↦ (countdownTSWithInit I).label
            ((countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I) m
              (j + k))) := by
        funext j
        rw [countdown_detTrajectory_eq, countdown_detTrajectory_eq, Nat.sub_sub, Nat.add_comm]
      rw [htr, LTLFormula.satTrace_shift
        (fun j ↦ (countdownTSWithInit I).label
          ((countdownTSWithInit I).detTrajectory (countdownTSWithInit_isDeterministic I) m j))
        k φ 0, Nat.zero_add]
    rw [LabelledTransitionSystem.satTraj_iff, countdownFormula]
    split_ifs with hodd
    · rw [LTLFormula.satTrace_eventually_iff]
      constructor
      · rintro ⟨k, _, hk⟩
        rw [LTLFormula.satTrace_and, LTLFormula.satTrace_atom, countdown_detTrajectory_eq,
          hshift k (countdownFormula n)] at hk
        have hle : n ≤ m - k :=
          (ih (m - k)).mp ((LabelledTransitionSystem.satTraj_iff _ _ _ _).mpr hk.2)
        have hne : m - k ≠ n := by
          intro heq
          have hlab := hk.1
          rw [heq] at hlab
          cases n with
          | zero => cases hlab
          | succ n' =>
            have heven : (n' + 1) % 2 ≠ 1 := by omega
            change CountdownAP.odd ∈
              (if (n' + 1) % 2 = 1 then ({CountdownAP.odd} : Set CountdownAP) else {.even}) at hlab
            split_ifs at hlab
            · exact absurd ‹_› heven
            · cases hlab
        omega
      · intro hle
        refine ⟨m - (n + 1), Nat.zero_le _, ?_⟩
        rw [LTLFormula.satTrace_and, LTLFormula.satTrace_atom, countdown_detTrajectory_eq,
          hshift (m - (n + 1)) (countdownFormula n)]
        have hsub : m - (m - (n + 1)) = n + 1 := by omega
        rw [hsub]
        refine ⟨?_, (LabelledTransitionSystem.satTraj_iff _ _ _ _).mp
          ((ih (n + 1)).mpr (Nat.le_succ n))⟩
        change CountdownAP.odd ∈
          (if (n + 1) % 2 = 1 then ({CountdownAP.odd} : Set CountdownAP) else {.even})
        split_ifs
        exact Set.mem_singleton _
    · rw [LTLFormula.satTrace_eventually_iff]
      constructor
      · rintro ⟨k, _, hk⟩
        rw [LTLFormula.satTrace_and, LTLFormula.satTrace_atom, countdown_detTrajectory_eq,
          hshift k (countdownFormula n)] at hk
        have hle : n ≤ m - k :=
          (ih (m - k)).mp ((LabelledTransitionSystem.satTraj_iff _ _ _ _).mpr hk.2)
        have hne : m - k ≠ n := by
          intro heq
          have hlab := hk.1
          rw [heq] at hlab
          cases n with
          | zero => cases hlab
          | succ n' =>
            have hodd' : (n' + 1) % 2 = 1 := by omega
            change CountdownAP.even ∈
              (if (n' + 1) % 2 = 1 then ({CountdownAP.odd} : Set CountdownAP) else {.even}) at hlab
            split_ifs at hlab
            cases hlab
        omega
      · intro hle
        refine ⟨m - (n + 1), Nat.zero_le _, ?_⟩
        rw [LTLFormula.satTrace_and, LTLFormula.satTrace_atom, countdown_detTrajectory_eq,
          hshift (m - (n + 1)) (countdownFormula n)]
        have hsub : m - (m - (n + 1)) = n + 1 := by omega
        rw [hsub]
        refine ⟨?_, (LabelledTransitionSystem.satTraj_iff _ _ _ _).mp
          ((ih (n + 1)).mpr (Nat.le_succ n))⟩
        change CountdownAP.even ∈
          (if (n + 1) % 2 = 1 then ({CountdownAP.odd} : Set CountdownAP) else {.even})
        split_ifs
        exact Set.mem_singleton _

/-- Singleton-initialised countdown system satisfies `countdownFormula n` iff `n ≤ m`. -/
private theorem countdownWithInit_singleton_satisfies_iff (m n : ℕ) :
    (countdownTSWithInit {m}).Satisfies (countdownFormula n) ↔ n ≤ m := by
  rw [LabelledTransitionSystem.satisfies_iff]
  constructor
  · intro hsat
    have hdet := countdownTSWithInit_isDeterministic {m}
    have htraj : (countdownTSWithInit {m}).IsInitTrajectory
        ((countdownTSWithInit {m}).detTrajectory hdet m) :=
      (TransitionSystem.isInitTrajectory_iff _ _).mpr
        ⟨by rw [TransitionSystem.detTrajectory_zero]; rfl,
          (countdownTSWithInit {m}).detTrajectory_isTrajectory hdet m⟩
    exact (countdown_sat_iff {m} n m).mp (hsat _ htraj)
  · intro hle τ hτ
    have hdet := countdownTSWithInit_isDeterministic {m}
    have h0 : τ 0 = m := hτ.mem_init
    have heq := (countdownTSWithInit {m}).eq_detTrajectory_of_isTrajectory hdet hτ.isTrajectory
    rw [h0] at heq
    rw [heq]
    exact (countdown_sat_iff {m} n m).mpr hle

/-- **Section 5.2.4 Rigidity Theorem** (`fig:ctx`, `main.tex:943`): Every stutter-insensitive
bisimulation on `countdownTS` must be the equality relation (every state is its own equivalence
class). -/
theorem countdown_stutterInsensitiveBisimulation_eq {r : Setoid ℕ}
    (hbis : countdownTS.IsStutterInsensitiveBisimulation r) :
    ∀ m n : ℕ, r m n → m = n := by
  intro m n hmn
  have hbis_init : ∀ I : Set ℕ, (countdownTSWithInit I).IsStutterInsensitiveBisimulation r := by
    intro I
    rw [LabelledTransitionSystem.isStutterInsensitiveBisimulation_iff] at hbis ⊢
    refine ⟨(LabelledTransitionSystem.isLabelPreserving_iff _ _).mpr
      (fun _ _ h ↦ hbis.1.eq h), fun s s' t hst hs' hne ↦ ?_⟩
    obtain ⟨k, τ, hτ, h0, hstay, hend⟩ := hbis.2 hst hs' hne
    exact ⟨k, τ, (TransitionSystem.isFiniteTrajectory_iff _ _).mpr (fun i ↦ hτ.step i),
      h0, hstay, hend⟩
  have hq_eq : (countdownTSWithInit {m}).quotient r (hbis_init {m}).isLabelPreserving =
      (countdownTSWithInit {n}).quotient r (hbis_init {n}).isLabelPreserving := by
    ext R Q
    · rw [LabelledTransitionSystem.quotient_toTransitionSystem,
        LabelledTransitionSystem.quotient_toTransitionSystem,
        TransitionSystem.mem_quotient_init_iff_exists,
        TransitionSystem.mem_quotient_init_iff_exists]
      constructor
      · rintro ⟨s, hs, hmk⟩
        have hsm : s = m := hs
        subst hsm
        exact ⟨n, rfl, (Quotient.sound (r.symm hmn)).trans hmk⟩
      · rintro ⟨s, hs, hmk⟩
        have hsn : s = n := hs
        subst hsn
        exact ⟨m, rfl, (Quotient.sound hmn).trans hmk⟩
    · rw [LabelledTransitionSystem.quotient_toTransitionSystem,
        LabelledTransitionSystem.quotient_toTransitionSystem,
        TransitionSystem.mem_quotient_trans_iff,
        TransitionSystem.mem_quotient_trans_iff]
      have hdiv_iff : ∀ s : ℕ,
          (countdownTSWithInit {m}).IsDivergent r s ↔
            (countdownTSWithInit {n}).IsDivergent r s := by
        intro s
        simp only [TransitionSystem.isDivergent_iff, TransitionSystem.isTrajectory_iff]
        rfl
      simp only [hdiv_iff]
      rfl
    · induction R using Quotient.ind with
      | _ s =>
        rw [LabelledTransitionSystem.quotient_label_mk,
          LabelledTransitionSystem.quotient_label_mk]
        rfl
  have hiff : ∀ φ : LTLFormula CountdownAP,
      (countdownTSWithInit {m}).Satisfies φ ↔ (countdownTSWithInit {n}).Satisfies φ := by
    intro φ
    rw [(countdownTSWithInit {m}).satisfies_iff_quotient_of_deterministic
        (countdownTSWithInit_isDeterministic {m}) r (hbis_init {m}) φ,
      (countdownTSWithInit {n}).satisfies_iff_quotient_of_deterministic
        (countdownTSWithInit_isDeterministic {n}) r (hbis_init {n}) φ, hq_eq]
  have hle1 : m ≤ n := by
    rw [← countdownWithInit_singleton_satisfies_iff n m, ← hiff (countdownFormula m),
      countdownWithInit_singleton_satisfies_iff]
  have hle2 : n ≤ m := by
    rw [← countdownWithInit_singleton_satisfies_iff m n, hiff (countdownFormula n),
      countdownWithInit_singleton_satisfies_iff]
  exact le_antisymm hle1 hle2

/-- **Section 5.2.4 Impossibility Theorem** (`fig:ctx`, `main.tex:938, 943`): No finite
stutter-insensitive bisimulation exists for `countdownTS`. -/
theorem countdown_no_finite_stutterInsensitiveBisimulation :
    ¬ ∃ (r : Setoid ℕ), countdownTS.IsStutterInsensitiveBisimulation r ∧ Finite (Quotient r) := by
  rintro ⟨r, hbis, hfin⟩
  have hinj : Function.Injective (Quotient.mk r) := fun m n hmn ↦
    countdown_stutterInsensitiveBisimulation_eq hbis m n (Quotient.exact hmn)
  have hnatFin : Finite ℕ := Finite.of_injective (Quotient.mk r) hinj
  exact not_finite ℕ

/-- **Corollary (Section 5.2.4)**: No finite state classifier `f : ℕ → C` induces a
stutter-insensitive bisimulation on `countdownTS`. -/
theorem countdown_no_finite_classifier_bisimulation {C : Type*} [Finite C] (f : ℕ → C) :
    ¬ countdownTS.IsStutterInsensitiveBisimulation (Setoid.ker f) := by
  intro hbis
  apply countdown_no_finite_stutterInsensitiveBisimulation
  let liftF : Quotient (Setoid.ker f) → C :=
    @Quotient.lift ℕ C (Setoid.ker f) f (fun _ _ h ↦ h)
  have hinj : Function.Injective liftF := by
    intro R Q hRQ
    induction R using Quotient.ind with
    | _ x =>
      induction Q using Quotient.ind with
      | _ y => exact Quotient.sound hRQ
  exact ⟨Setoid.ker f, hbis, Finite.of_injective liftF hinj⟩

end Papers.arxiv_2405_15723
