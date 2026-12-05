module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Model Definitions and Truthfulness Characterization

Core definitions for online optimal stopping with interdependent values from Section 2 and
Appendix A of Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser,
*Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`).

## Main definitions

- `SignalProfile`, `Valuation`: nonnegative signal vectors `s : α → ℝ≥0` and valuations
  `v : SignalProfile α → ℝ≥0`.
- `restrictSignal`, `restrictPrefix`, `restrictInterval`: restriction of a signal profile to a
  subset of agents, replacing excluded signals by `0`.
- `AgentMode`, `effectiveVal`: myopic (`v_i(s_{[i]})`) vs. farsighted (`v_i(s)`) agent valuations.
- `IsSubadditive`: Definition 1 (subadditive over signals, `main.tex:202-207`).
- `IsSubmodular`: Definition 3 (submodular over signals, `main.tex:729-734`).
- `IsSingleCrossing`: single-crossing condition (`main.tex:381`, Footnote 4).
- `OnlineAllocation`, `PaymentRule`, `IsPromptPayment`, `IsEPIC`, `IsIR`, `IsUniversallyEPIC`:
  online allocation rules, payment rules, and Ex-Post Incentive Compatibility (Definition 2,
  `main.tex:219-223`, and lotteries over deterministic EPIC mechanisms, `main.tex:246`).
- `criticalPayment`: critical-value payment rule for monotone online allocations.

## Main results

- `IsSubmodular.isSubadditive` and `exists_subadditive_not_submodular`: subadditive valuations
  strictly generalize submodular valuations (`main.tex:209`).
- `isSingleCrossing_of_deriv_ge`: differentiable single-crossing condition implies finite-difference
  `IsSingleCrossing`.
- `criticalPayment_isEPIC`, `criticalPayment_isPrompt_of_myopic`,
  `exists_epic_payment_of_monotone`: Lemma 1 (`lem:truthful`, `main.tex:227-245`).
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-! ### Signal profiles, restrictions, and valuations -/

/-- A profile of nonnegative private signals held by agents indexed by `α`. -/
public abbrev SignalProfile (α : Type*) := α → ℝ≥0

/-- A nonnegative interdependent valuation function mapping signal profiles to `ℝ≥0`. -/
public abbrev Valuation (α : Type*) := SignalProfile α → ℝ≥0

/-- Restrict a signal profile `s` to a finite subset `X`, replacing `s i` with `0` for `i ∉ X`. -/
@[expose]
public def restrictSignal {α : Type*} [DecidableEq α] (s : SignalProfile α) (X : Finset α) :
    SignalProfile α :=
  fun i ↦ if i ∈ X then s i else 0

/-- The prefix `{j : Fin n | j ≤ i}` of agents arriving on or before time `i`. -/
@[expose]
public def prefixFinset {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.Iic i

/-- The strict prefix `{j : Fin n | j < i}` of agents arriving strictly before time `i`. -/
@[expose]
public def strictPrefixFinset {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.Iio i

/-- The interval `{j : Fin n | t < j ∧ j ≤ i}` of agents arriving after `t` and up to `i`. -/
@[expose]
public def intervalFinset {n : ℕ} (t i : Fin n) : Finset (Fin n) :=
  Finset.Ioc t i

/-- Restriction of a signal profile `s` to agents arriving on or before time `i` (`s_{[i]}`). -/
@[expose]
public def restrictPrefix {n : ℕ} (s : SignalProfile (Fin n)) (i : Fin n) :
    SignalProfile (Fin n) :=
  restrictSignal s (prefixFinset i)

/-- Restriction of a signal profile `s` to agents arriving in `(t, i]` (`s_{[t+1, i]}`). -/
@[expose]
public def restrictInterval {n : ℕ} (s : SignalProfile (Fin n)) (t i : Fin n) :
    SignalProfile (Fin n) :=
  restrictSignal s (intervalFinset t i)

/-- Pointwise evaluation formula for `restrictSignal`. -/
public theorem restrictSignal_apply {α : Type*} [DecidableEq α] (s : SignalProfile α)
    (X : Finset α) (i : α) :
    restrictSignal s X i = if i ∈ X then s i else 0 := rfl

@[simp]
public theorem restrictSignal_apply_of_mem {α : Type*} [DecidableEq α] (s : SignalProfile α)
    {X : Finset α} {i : α} (hi : i ∈ X) :
    restrictSignal s X i = s i := by
  simp [restrictSignal, hi]

@[simp]
public theorem restrictSignal_apply_of_notMem {α : Type*} [DecidableEq α] (s : SignalProfile α)
    {X : Finset α} {i : α} (hi : i ∉ X) :
    restrictSignal s X i = 0 := by
  simp [restrictSignal, hi]

@[simp]
public theorem mem_prefixFinset {n : ℕ} {i j : Fin n} :
    j ∈ prefixFinset i ↔ j ≤ i :=
  Finset.mem_Iic

@[simp]
public theorem mem_strictPrefixFinset {n : ℕ} {i j : Fin n} :
    j ∈ strictPrefixFinset i ↔ j < i :=
  Finset.mem_Iio

@[simp]
public theorem mem_intervalFinset {n : ℕ} {t i j : Fin n} :
    j ∈ intervalFinset t i ↔ t < j ∧ j ≤ i :=
  Finset.mem_Ioc

/-- Pointwise evaluation formula for `restrictPrefix`. -/
public theorem restrictPrefix_apply {n : ℕ} (s : SignalProfile (Fin n)) (i j : Fin n) :
    restrictPrefix s i j = if j ≤ i then s j else 0 := by
  simp [restrictPrefix, restrictSignal, prefixFinset]

@[simp]
public theorem restrictPrefix_apply_of_le {n : ℕ} (s : SignalProfile (Fin n)) {i j : Fin n}
    (h : j ≤ i) :
    restrictPrefix s i j = s j := by
  simp [restrictPrefix, prefixFinset, h]

@[simp]
public theorem restrictPrefix_apply_of_gt {n : ℕ} (s : SignalProfile (Fin n)) {i j : Fin n}
    (h : i < j) :
    restrictPrefix s i j = 0 := by
  simp [restrictPrefix, prefixFinset, not_le.mpr h]

/-- Pointwise evaluation formula for `restrictInterval`. -/
public theorem restrictInterval_apply {n : ℕ} (s : SignalProfile (Fin n)) (t i j : Fin n) :
    restrictInterval s t i j = if t < j ∧ j ≤ i then s j else 0 := by
  simp [restrictInterval, restrictSignal, intervalFinset]

@[simp]
public theorem restrictInterval_apply_of_mem {n : ℕ} (s : SignalProfile (Fin n)) {t i j : Fin n}
    (ht : t < j) (hi : j ≤ i) :
    restrictInterval s t i j = s j := by
  simp [restrictInterval, intervalFinset, ht, hi]

@[simp]
public theorem restrictSignal_empty {α : Type*} [DecidableEq α] (s : SignalProfile α) :
    restrictSignal s ∅ = 0 := by
  ext i
  simp [restrictSignal]

@[simp]
public theorem restrictSignal_univ {α : Type*} [Fintype α] [DecidableEq α] (s : SignalProfile α) :
    restrictSignal s Finset.univ = s := by
  ext i
  simp [restrictSignal]

/-- Restricting to a subset is pointwise non-increasing relative to the full signal profile. -/
public theorem restrictSignal_le {α : Type*} [DecidableEq α] (s : SignalProfile α) (X : Finset α) :
    restrictSignal s X ≤ s := by
  intro i
  by_cases hi : i ∈ X <;> simp [restrictSignal, hi]

/-- Restricting a signal profile is monotone in the subset `X`. -/
public theorem restrictSignal_mono_set {α : Type*} [DecidableEq α] (s : SignalProfile α)
    {X Y : Finset α} (hXY : X ⊆ Y) :
    restrictSignal s X ≤ restrictSignal s Y := by
  intro i
  by_cases hi : i ∈ X
  · simp [restrictSignal, hi, hXY hi]
  · simp [restrictSignal, hi]

/-- Restricting a signal profile is monotone in the signal profile `s`. -/
public theorem restrictSignal_mono_signal {α : Type*} [DecidableEq α] {s s' : SignalProfile α}
    (hs : s ≤ s') (X : Finset α) :
    restrictSignal s X ≤ restrictSignal s' X := by
  intro i
  by_cases hi : i ∈ X <;> simp [restrictSignal, hi, hs i]

/-- Successive signal restrictions intersect the index sets. -/
public theorem restrictSignal_restrictSignal {α : Type*} [DecidableEq α] (s : SignalProfile α)
    (X Y : Finset α) :
    restrictSignal (restrictSignal s X) Y = restrictSignal s (X ∩ Y) := by
  ext i
  by_cases hX : i ∈ X <;> by_cases hY : i ∈ Y <;> simp [restrictSignal, hX, hY]

/-- Updating signal `i` inside `restrictSignal s X` when `i ∈ X` commutes with restriction. -/
public theorem restrictSignal_update_of_mem {α : Type*} [DecidableEq α] (s : SignalProfile α)
    {X : Finset α} {i : α} (hi : i ∈ X) (z : ℝ≥0) :
    restrictSignal (Function.update s i z) X = Function.update (restrictSignal s X) i z := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [restrictSignal, hi]
  · by_cases hj : j ∈ X <;> simp [restrictSignal, hji, hj]

/-- Updating signal `i` outside `X` leaves `restrictSignal s X` unchanged. -/
public theorem restrictSignal_update_of_notMem {α : Type*} [DecidableEq α] (s : SignalProfile α)
    {X : Finset α} {i : α} (hi : i ∉ X) (z : ℝ≥0) :
    restrictSignal (Function.update s i z) X = restrictSignal s X := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [restrictSignal, hi]
  · by_cases hj : j ∈ X <;> simp [restrictSignal, hji, hj]

/-- Prefix restriction is monotone in the arrival index. -/
public theorem restrictPrefix_mono {n : ℕ} (s : SignalProfile (Fin n)) {i j : Fin n} (hij : i ≤ j) :
    restrictPrefix s i ≤ restrictPrefix s j :=
  restrictSignal_mono_set s (Finset.Iic_subset_Iic.mpr hij)

/-- Prefix restriction is bounded above by the full signal profile. -/
public theorem restrictPrefix_le {n : ℕ} (s : SignalProfile (Fin n)) (i : Fin n) :
    restrictPrefix s i ≤ s :=
  restrictSignal_le s _

/-- Interval restriction `s_{[t+1, i]}` is bounded above by prefix restriction `s_{[i]}`. -/
public theorem restrictInterval_le_restrictPrefix {n : ℕ} (s : SignalProfile (Fin n))
    (t i : Fin n) :
    restrictInterval s t i ≤ restrictPrefix s i := by
  refine restrictSignal_mono_set s ?_
  intro j hj
  simp only [intervalFinset, Finset.mem_Ioc] at hj
  simp [prefixFinset, hj.2]

/-- Two profiles agreeing on `{j | j ≤ i}` have identical `restrictPrefix · i`. -/
public theorem restrictPrefix_congr {n : ℕ} {s s' : SignalProfile (Fin n)} {i : Fin n}
    (h : ∀ j ≤ i, s j = s' j) :
    restrictPrefix s i = restrictPrefix s' i := by
  ext j
  by_cases hj : j ≤ i
  · simp [restrictPrefix, prefixFinset, hj, h j hj]
  · simp [restrictPrefix, prefixFinset, hj]

/-- Updating `s` at `i` commutes with `restrictPrefix · i`. -/
public theorem restrictPrefix_update_self {n : ℕ} (s : SignalProfile (Fin n)) (i : Fin n)
    (z : ℝ≥0) :
    restrictPrefix (Function.update s i z) i = Function.update (restrictPrefix s i) i z :=
  restrictSignal_update_of_mem s (by simp [prefixFinset]) z

/-- Updating `s` at `i` does not change `restrictPrefix · j` for `j < i`. -/
public theorem restrictPrefix_update_of_lt {n : ℕ} (s : SignalProfile (Fin n)) {j i : Fin n}
    (hji : j < i) (z : ℝ≥0) :
    restrictPrefix (Function.update s i z) j = restrictPrefix s j :=
  restrictSignal_update_of_notMem s (by simp [prefixFinset, not_le.mpr hji]) z

/-- Whether agents are myopic (values depend only on signals observed so far) or farsighted
(values depend on all signals). -/
public inductive AgentMode
  | myopic
  | farsighted
  deriving DecidableEq, Repr

/-- The effective value of agent `i` under signal profile `s` in a given `AgentMode`:
`v i (restrictPrefix s i)` when myopic, and `v i s` when farsighted. -/
@[expose]
public def effectiveVal {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n)) (i : Fin n)
    (s : SignalProfile (Fin n)) : ℝ≥0 :=
  match mode with
  | .myopic => v i (restrictPrefix s i)
  | .farsighted => v i s

@[simp]
public theorem effectiveVal_myopic {n : ℕ} (v : Fin n → Valuation (Fin n)) (i : Fin n)
    (s : SignalProfile (Fin n)) :
    effectiveVal .myopic v i s = v i (restrictPrefix s i) := rfl

@[simp]
public theorem effectiveVal_farsighted {n : ℕ} (v : Fin n → Valuation (Fin n)) (i : Fin n)
    (s : SignalProfile (Fin n)) :
    effectiveVal .farsighted v i s = v i s := rfl

/-- For monotone valuations, the myopic value is at most the farsighted value. -/
public theorem effectiveVal_myopic_le_farsighted {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (i : Fin n) (s : SignalProfile (Fin n)) :
    effectiveVal .myopic v i s ≤ effectiveVal .farsighted v i s :=
  hmono i (restrictPrefix_le s i)

/-- For monotone valuations, `effectiveVal mode v i` is monotone in the signal profile `s`. -/
public theorem effectiveVal_mono {n : ℕ} (mode : AgentMode) {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (i : Fin n) :
    Monotone (effectiveVal mode v i) := by
  intro s s' hss'
  cases mode with
  | myopic => exact hmono i (restrictSignal_mono_signal hss' _)
  | farsighted => exact hmono i hss'

/-- Maximum myopic welfare `max_i v_i(s_{[i]})` (equal to `0` when `n = 0`). -/
@[expose]
public def maxMyopicVal {n : ℕ} (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    ℝ≥0 :=
  Finset.univ.sup (fun i ↦ v i (restrictPrefix s i))

/-- Supremum characterization of `maxMyopicVal`. -/
public theorem maxMyopicVal_eq_sup {n : ℕ} (v : Fin n → Valuation (Fin n))
    (s : SignalProfile (Fin n)) :
    maxMyopicVal v s = Finset.univ.sup (fun i ↦ v i (restrictPrefix s i)) := rfl

/-- Maximum farsighted welfare `max_i v_i(s)` (equal to `0` when `n = 0`). -/
@[expose]
public def maxFarsightedVal {n : ℕ} (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) :
    ℝ≥0 :=
  Finset.univ.sup (fun i ↦ v i s)

/-- For monotone valuations, the myopic benchmark is at most the farsighted benchmark. -/
public theorem maxMyopicVal_le_maxFarsightedVal {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (s : SignalProfile (Fin n)) :
    maxMyopicVal v s ≤ maxFarsightedVal v s := by
  refine Finset.sup_le fun i _ ↦ ?_
  exact (hmono i (restrictPrefix_le s i)).trans
    (Finset.le_sup (f := fun j ↦ v j s) (Finset.mem_univ i))

/-! ### Valuation classes: subadditive, submodular, and single-crossing -/

/-- **Definition 1 (Subadditive over signals, `main.tex:202-207`)**: a valuation `v` is subadditive
over signals if for every signal profile `s` and every subset `X`, `v(s) ≤ v(s_X) + v(s_{Xᶜ})`. -/
@[expose]
public def IsSubadditive {α : Type*} [Fintype α] [DecidableEq α] (v : Valuation α) : Prop :=
  ∀ (s : SignalProfile α) (X : Finset α),
    v s ≤ v (restrictSignal s X) + v (restrictSignal s Xᶜ)

/-- Subadditivity applied to a restricted profile `s_Y` split along `X`. -/
public theorem IsSubadditive.restrict_split {α : Type*} [Fintype α] [DecidableEq α]
    {v : Valuation α} (hsub : IsSubadditive v) (s : SignalProfile α) (Y X : Finset α) :
    v (restrictSignal s Y) ≤ v (restrictSignal s (Y ∩ X)) + v (restrictSignal s (Y \ X)) := by
  have h := hsub (restrictSignal s Y) X
  rw [restrictSignal_restrictSignal, restrictSignal_restrictSignal] at h
  simpa [Finset.sdiff_eq_inter_compl] using h

/-- For `t < i`, a subadditive valuation splits `v(s_{[i]}) ≤ v(s_{[t]}) + v(s_{[t+1, i]})`. -/
public theorem IsSubadditive.prefix_split {n : ℕ} {v : Valuation (Fin n)} (hsub : IsSubadditive v)
    (s : SignalProfile (Fin n)) {t i : Fin n} (hti : t ≤ i) :
    v (restrictPrefix s i) ≤ v (restrictPrefix s t) + v (restrictInterval s t i) := by
  have h := hsub.restrict_split s (prefixFinset i) (prefixFinset t)
  have h1 : prefixFinset i ∩ prefixFinset t = prefixFinset t := by
    ext j
    simp only [prefixFinset, Finset.mem_inter, Finset.mem_Iic, and_iff_right_iff_imp]
    exact fun hjt ↦ hjt.trans hti
  have h2 : prefixFinset i \ prefixFinset t = intervalFinset t i := by
    ext j
    simp [prefixFinset, intervalFinset, not_le, and_comm]
  rw [h1, h2] at h
  exact h

/-- **Definition 3 (Submodular over signals, `main.tex:729-734`)**: for every agent `i` and signal
profiles `s' ≤ s`, the marginal gain from increasing coordinate `i` from `s' i` to `s i` is
smaller on the higher background `s_{-i}` than on `s'_{-i}`:
`v(s_i, s_{-i}) - v(s'_i, s_{-i}) ≤ v(s_i, s'_{-i}) - v(s'_i, s'_{-i})`. -/
@[expose]
public def IsSubmodular {α : Type*} [DecidableEq α] (v : Valuation α) : Prop :=
  ∀ (i : α) (s s' : SignalProfile α), s' ≤ s →
    (v s : ℝ) - (v (Function.update s i (s' i)) : ℝ) ≤
      (v (Function.update s' i (s i)) : ℝ) - (v s' : ℝ)

/-- Diminishing marginal returns of the induced set function `X ↦ v(s_X)` for a submodular
valuation (`main.tex:729-734`). -/
public theorem IsSubmodular.marginal_antitone {α : Type*} [DecidableEq α] {v : Valuation α}
    (hsm : IsSubmodular v) (s : SignalProfile α) {X Y : Finset α} (hXY : X ⊆ Y) {i : α}
    (hiY : i ∉ Y) :
    (v (restrictSignal s (insert i Y)) : ℝ) - (v (restrictSignal s Y) : ℝ) ≤
      (v (restrictSignal s (insert i X)) : ℝ) - (v (restrictSignal s X) : ℝ) := by
  have hiX : i ∉ X := fun h ↦ hiY (hXY h)
  have hle : restrictSignal s X ≤ restrictSignal s (insert i Y) :=
    restrictSignal_mono_set s (hXY.trans (Finset.subset_insert i Y))
  have h := hsm i (restrictSignal s (insert i Y)) (restrictSignal s X) hle
  have h1 : Function.update (restrictSignal s (insert i Y)) i (restrictSignal s X i) =
      restrictSignal s Y := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [restrictSignal, hiX, hiY]
    · by_cases hj : j ∈ Y <;> simp [restrictSignal, hji, hj]
  have h2 : Function.update (restrictSignal s X) i (restrictSignal s (insert i Y) i) =
      restrictSignal s (insert i X) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [restrictSignal]
    · by_cases hj : j ∈ X <;> simp [restrictSignal, hji, hj]
  rw [h1, h2] at h
  exact h

/-- Submodularity of the induced set function `X ↦ v(s_X)`: for all `X, Y`,
`v(s_{X ∪ Y}) + v(s_{X ∩ Y}) ≤ v(s_X) + v(s_Y)`. -/
public theorem IsSubmodular.union_inter_le {α : Type*} [DecidableEq α] {v : Valuation α}
    (hsm : IsSubmodular v) (s : SignalProfile α) (X Y : Finset α) :
    v (restrictSignal s (X ∪ Y)) + v (restrictSignal s (X ∩ Y)) ≤
      v (restrictSignal s X) + v (restrictSignal s Y) := by
  suffices h : ∀ (D : Finset α) (A B : Finset α), B ⊆ A → Disjoint D A →
      (v (restrictSignal s (A ∪ D)) : ℝ) - (v (restrictSignal s A) : ℝ) ≤
        (v (restrictSignal s (B ∪ D)) : ℝ) - (v (restrictSignal s B) : ℝ) by
    have hAB := h (Y \ X) X (X ∩ Y) Finset.inter_subset_left Finset.sdiff_disjoint
    have h1 : X ∪ (Y \ X) = X ∪ Y := Finset.union_sdiff_self_eq_union
    have h2 : (X ∩ Y) ∪ (Y \ X) = Y := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [h1, h2] at hAB
    exact_mod_cast (show (v (restrictSignal s (X ∪ Y)) : ℝ) + v (restrictSignal s (X ∩ Y)) ≤
      v (restrictSignal s X) + v (restrictSignal s Y) by linarith)
  intro D
  induction D using Finset.induction_on with
  | empty => intro A B _ _; simp
  | @insert a D' haD ih =>
    intro A B hBA hdisj
    have haA : a ∉ A := (Finset.disjoint_insert_left.mp hdisj).1
    have hdisj' : Disjoint D' A := (Finset.disjoint_insert_left.mp hdisj).2
    have haAD' : a ∉ A ∪ D' := by simp [haA, haD]
    have hstep := hsm.marginal_antitone s (Finset.union_subset_union_left hBA : B ∪ D' ⊆ A ∪ D')
      haAD'
    have hih := ih A B hBA hdisj'
    have hAU : A ∪ insert a D' = insert a (A ∪ D') := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hBU : B ∪ insert a D' = insert a (B ∪ D') := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hAU, hBU]
    linarith

/-- Every valuation that is submodular over signals is subadditive over signals (`main.tex:209`). -/
public theorem IsSubmodular.isSubadditive {α : Type*} [Fintype α] [DecidableEq α] {v : Valuation α}
    (hsm : IsSubmodular v) : IsSubadditive v := by
  intro s X
  have h := hsm.union_inter_le s X Xᶜ
  rw [Finset.union_compl, Finset.inter_compl, restrictSignal_univ] at h
  exact le_trans le_self_add h

/-- Subadditive valuations strictly generalize submodular valuations (`main.tex:209`): on 3 agents,
there exists a monotone valuation that is subadditive over signals but not submodular. -/
public theorem exists_subadditive_not_submodular :
    ∃ v : Valuation (Fin 3), Monotone v ∧ IsSubadditive v ∧ ¬ IsSubmodular v := by
  let count : SignalProfile (Fin 3) → ℕ :=
    fun s ↦ (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ s i).card
  let v : Valuation (Fin 3) := fun s ↦
    if count s = 0 then 0 else if count s = 3 then 2 else 1
  refine ⟨v, ?_, ?_, ?_⟩
  · intro s s' hss'
    have hcard : count s ≤ count s' :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans (hss' i)
    have hle3 : count s' ≤ 3 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ s' i)
    dsimp only [v]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · intro s X
    have hsplit : count s = count (restrictSignal s X) + count (restrictSignal s Xᶜ) := by
      dsimp only [count]
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ X
        · simp [restrictSignal, hi]
        · simp [restrictSignal, hi]
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        by_cases hiX : i ∈ X
        · rw [restrictSignal_apply_of_notMem s (by simp [hiX])] at hi2
          norm_num at hi2
        · rw [restrictSignal_apply_of_notMem s hiX] at hi1
          norm_num at hi1
    have hle3 : count s ≤ 3 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ s i)
    dsimp only [v]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · intro hsm
    let s : SignalProfile (Fin 3) := fun _ ↦ 1
    let s' : SignalProfile (Fin 3) := fun i ↦ if i = 0 then 1 else 0
    have hle : s' ≤ s := by
      intro i; dsimp [s, s']; split_ifs <;> norm_num
    have h := hsm 2 s s' hle
    have hc1 : count s = 3 := by
      have : (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ s i) = Finset.univ := by
        ext i; simp [s]
      simp [count, this]
    have hc2 : count (Function.update s 2 (s' 2)) = 2 := by
      have : (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ Function.update s 2 (s' 2) i) =
          {0, 1} := by
        ext i; fin_cases i <;> simp [s, s']
      simp [count, this]
    have hc3 : count (Function.update s' 2 (s 2)) = 2 := by
      have : (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ Function.update s' 2 (s 2) i) =
          {0, 2} := by
        ext i; fin_cases i <;> simp [s, s']
      simp [count, this]
    have hc4 : count s' = 1 := by
      have : (Finset.univ.filter fun i : Fin 3 ↦ (1 : ℝ≥0) ≤ s' i) = {0} := by
        ext i; fin_cases i <;> simp [s']
      simp [count, this]
    simp only [v, hc1, hc2, hc3, hc4] at h
    norm_num at h

/-- **Single-crossing condition** (`main.tex:381`, Footnote 4): increasing agent `i`'s signal
increases agent `i`'s own valuation by at least as much as it increases any other agent `j`'s
valuation: for all `i, j, s` and `s_i ≤ z`,
`v_j(s_{-i}, z) - v_j(s) ≤ v_i(s_{-i}, z) - v_i(s)`. -/
@[expose]
public def IsSingleCrossing {α : Type*} [DecidableEq α] (v : α → Valuation α) : Prop :=
  ∀ (i j : α) (s : SignalProfile α) (z : ℝ≥0), s i ≤ z →
    (v j (Function.update s i z) : ℝ) - (v j s : ℝ) ≤
      (v i (Function.update s i z) : ℝ) - (v i s : ℝ)

/-- If for every `i, j, s`, the partial derivative of `v_i` with respect to `s_i` dominates the
partial derivative of `v_j` with respect to `s_i` (`∂v_i/∂s_i ≥ ∂v_j/∂s_i`, `main.tex:381`
Footnote 4), then `v` satisfies `IsSingleCrossing`. -/
public theorem isSingleCrossing_of_deriv_ge {α : Type*} [DecidableEq α] {v : α → Valuation α}
    (hdiff : ∀ (i j : α) (s : SignalProfile α),
      DifferentiableOn ℝ (fun r : ℝ ↦ (v i (Function.update s i r.toNNReal) : ℝ) -
        (v j (Function.update s i r.toNNReal) : ℝ)) (Set.Ici 0))
    (hderiv : ∀ (i j : α) (s : SignalProfile α) {r : ℝ}, 0 ≤ r →
      0 ≤ deriv (fun x : ℝ ↦ (v i (Function.update s i x.toNNReal) : ℝ) -
        (v j (Function.update s i x.toNNReal) : ℝ)) r) :
    IsSingleCrossing v := by
  intro i j s z hsz
  let f : ℝ → ℝ := fun r ↦
    (v i (Function.update s i r.toNNReal) : ℝ) - (v j (Function.update s i r.toNNReal) : ℝ)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (hdiff i j s).continuousOn
      ((hdiff i j s).mono interior_subset)
      (fun x hx ↦ hderiv i j s (interior_subset hx))
  have hle : f (s i : ℝ) ≤ f (z : ℝ) :=
    hmono (NNReal.coe_nonneg (s i)) (NNReal.coe_nonneg z) (NNReal.coe_le_coe.mpr hsz)
  dsimp only [f] at hle
  simp only [Real.toNNReal_coe, Function.update_eq_self] at hle
  linarith

/-! ### Online allocations, payments, EPIC mechanisms, and Lemma 1 -/

/-- A deterministic online single-item allocation rule for `n` agents (`main.tex:217`).
The decision `alloc s i` for agent `i` depends only on the observed prefix `s_{[i]}`, and at most
one agent is selected for any signal profile. -/
@[ext]
public structure OnlineAllocation (n : ℕ) where
  /-- Indicator `alloc s i = true` iff agent `i` is selected on signal profile `s`. -/
  alloc : SignalProfile (Fin n) → Fin n → Bool
  /-- Online property: `alloc s i` depends only on signals `s_{[i]}` observed up to arrival `i`. -/
  dependsOnPrefix : ∀ (i : Fin n) (s s' : SignalProfile (Fin n)),
    (∀ j ≤ i, s j = s' j) → alloc s i = alloc s' i
  /-- Single-item feasibility: at most one agent is selected. -/
  atMostOne : ∀ (s : SignalProfile (Fin n)) (i j : Fin n),
    alloc s i = true → alloc s j = true → i = j

/-- A payment rule assigning a real payment `p s i` to each agent `i` on signal profile `s`. -/
public abbrev PaymentRule (n : ℕ) := SignalProfile (Fin n) → Fin n → ℝ

/-- A payment rule is prompt if `p s i` depends only on signals `s_{[i]}` observed up to arrival
`i` (`main.tex:214-217`). -/
@[expose]
public def IsPromptPayment {n : ℕ} (p : PaymentRule n) : Prop :=
  ∀ (i : Fin n) (s s' : SignalProfile (Fin n)), (∀ j ≤ i, s j = s' j) → p s i = p s' i

/-- A payment rule charges nonnegative payments (`p_i(s) ≥ 0`, `main.tex:217`). -/
@[expose]
public def IsNonnegPayment {n : ℕ} (p : PaymentRule n) : Prop :=
  ∀ (s : SignalProfile (Fin n)) (i : Fin n), 0 ≤ p s i

/-- Unselected agents pay zero (`p_i(s) = 0` when `x_i = 0`, `main.tex:217`). -/
@[expose]
public def IsLoserPaysZero {n : ℕ} (x : OnlineAllocation n) (p : PaymentRule n) : Prop :=
  ∀ (s : SignalProfile (Fin n)) (i : Fin n), x.alloc s i = false → p s i = 0

/-- Utility of agent `i` under true profile `s` and reported profile `s'` in mode `mode`. -/
@[expose]
public def agentUtility {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) (p : PaymentRule n) (i : Fin n)
    (s s' : SignalProfile (Fin n)) : ℝ :=
  (if x.alloc s' i then (effectiveVal mode v i s : ℝ) else 0) - p s' i

/-- Evaluation formula for `agentUtility`. -/
public theorem agentUtility_eq {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) (p : PaymentRule n) (i : Fin n)
    (s s' : SignalProfile (Fin n)) :
    agentUtility mode v x p i s s' =
      (if x.alloc s' i then (effectiveVal mode v i s : ℝ) else 0) - p s' i := rfl

/-- **Definition 2 (EPIC, `main.tex:219-223`)**: a mechanism `(x, p)` is Ex-Post Incentive
Compatible in `mode` (`myopic` or `farsighted`) if truth-telling maximizes every agent's utility
for every signal profile `s` and every unilateral deviation `s'_i`. -/
@[expose]
public def IsEPIC {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) (p : PaymentRule n) : Prop :=
  ∀ (i : Fin n) (s : SignalProfile (Fin n)) (s'_i : ℝ≥0),
    agentUtility mode v x p i s (Function.update s i s'_i) ≤ agentUtility mode v x p i s s

/-- Ex-post Individual Rationality: truthful participation yields nonnegative utility. -/
@[expose]
public def IsIR {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) (p : PaymentRule n) : Prop :=
  ∀ (i : Fin n) (s : SignalProfile (Fin n)), 0 ≤ agentUtility mode v x p i s s

/-- A deterministic online allocation rule is monotone in each agent's own signal
(`main.tex:228-232`). -/
@[expose]
public def IsMonotoneAlloc {n : ℕ} (x : OnlineAllocation n) : Prop :=
  ∀ (i : Fin n) (s : SignalProfile (Fin n)) (z : ℝ≥0),
    s i ≤ z → x.alloc s i = true → x.alloc (Function.update s i z) i = true

/-- A randomized online mechanism represented as a finite lottery over deterministic mechanisms
`(x_ω, p_ω)` with nonnegative weights summing to `1` (`main.tex:246`). -/
public structure RandomizedOnlineMechanism (n : ℕ) (ι : Type*) [Fintype ι] where
  /-- Probability weight of branch `ω`. -/
  weight : ι → ℝ
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  /-- Weights sum to `1`. -/
  sum_weight : ∑ ω : ι, weight ω = 1
  /-- Deterministic allocation rule in branch `ω`. -/
  allocRule : ι → OnlineAllocation n
  /-- Deterministic payment rule in branch `ω`. -/
  payRule : ι → PaymentRule n

/-- A randomized mechanism is universally EPIC if every deterministic mechanism in its support is
EPIC (`main.tex:246`). -/
@[expose]
public def IsUniversallyEPIC {n : ℕ} {ι : Type*} [Fintype ι] (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) (M : RandomizedOnlineMechanism n ι) : Prop :=
  ∀ ω : ι, 0 < M.weight ω → IsEPIC mode v (M.allocRule ω) (M.payRule ω)

/-- The critical payment rule of Lemma 1 (`lem:truthful`, `main.tex:238,242`):
if agent `i` wins, she pays `inf {effectiveVal mode v i (s_{-i}, s'_i) | x_i(s_{-i}, s'_i) = 1}`,
and `0` otherwise. -/
public noncomputable def criticalPayment {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) : PaymentRule n :=
  fun s i ↦
    if x.alloc s i then
      sInf {r : ℝ | ∃ z : ℝ≥0, x.alloc (Function.update s i z) i = true ∧
        r = (effectiveVal mode v i (Function.update s i z) : ℝ)}
    else
      0

/-- Explicit definition lemma for `criticalPayment`. -/
public theorem criticalPayment_eq {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) (s : SignalProfile (Fin n)) (i : Fin n) :
    criticalPayment mode v x s i =
      if x.alloc s i then
        sInf {r : ℝ | ∃ z : ℝ≥0, x.alloc (Function.update s i z) i = true ∧
          r = (effectiveVal mode v i (Function.update s i z) : ℝ)}
      else
        0 := by
  rfl

/-- The critical payment is nonnegative. -/
public theorem criticalPayment_nonneg {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) :
    IsNonnegPayment (criticalPayment mode v x) := by
  intro s i
  unfold criticalPayment
  split_ifs
  · refine Real.sInf_nonneg ?_
    rintro r ⟨z, -, rfl⟩
    exact NNReal.coe_nonneg _
  · exact le_rfl

/-- Under `criticalPayment`, unselected agents pay `0`. -/
public theorem criticalPayment_loserPaysZero {n : ℕ} (mode : AgentMode)
    (v : Fin n → Valuation (Fin n)) (x : OnlineAllocation n) :
    IsLoserPaysZero x (criticalPayment mode v x) := by
  intro s i h
  simp [criticalPayment, h]

/-- Under `criticalPayment`, truthful agents receive nonnegative utility (Individual
Rationality). -/
public theorem criticalPayment_isIR {n : ℕ} (mode : AgentMode) (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) :
    IsIR mode v x (criticalPayment mode v x) := by
  intro i s
  unfold agentUtility criticalPayment
  cases h : x.alloc s i
  · simp
  · simp only [↓reduceIte, sub_nonneg]
    refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro r ⟨z, -, rfl⟩
      exact NNReal.coe_nonneg _
    · exact ⟨s i, by simpa using h, by simp⟩

/-- When agents are myopic, `criticalPayment` is a prompt payment rule (`main.tex:233,242`). -/
public theorem criticalPayment_isPrompt_of_myopic {n : ℕ} (v : Fin n → Valuation (Fin n))
    (x : OnlineAllocation n) :
    IsPromptPayment (criticalPayment .myopic v x) := by
  intro i s s' hagree
  unfold criticalPayment
  have halloc : x.alloc s i = x.alloc s' i := x.dependsOnPrefix i s s' hagree
  rw [halloc]
  split_ifs
  · congr 1
    ext r
    constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, ?_, ?_⟩
    · rw [← x.dependsOnPrefix i (Function.update s i z) (Function.update s' i z)]
      · exact hz
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hagree j hj]
    · dsimp only [effectiveVal]
      congr 2
      exact restrictPrefix_congr fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hagree j hj]
    · rw [← x.dependsOnPrefix i (Function.update s' i z) (Function.update s i z)]
      · exact hz
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, (hagree j hj).symm]
    · dsimp only [effectiveVal]
      congr 2
      exact restrictPrefix_congr fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, (hagree j hj).symm]
  · rfl

/-- **Lemma 1 (`lem:truthful`, `main.tex:227-245`, explicit form)**: for monotone valuations `v` and
any monotone deterministic online allocation rule `x`, the critical payment rule makes `(x, p)`
EPIC in both myopic and farsighted modes. -/
public theorem criticalPayment_isEPIC {n : ℕ} (mode : AgentMode) {v : Fin n → Valuation (Fin n)}
    (hmono_v : ∀ i, Monotone (v i)) {x : OnlineAllocation n} (hmono_x : IsMonotoneAlloc x) :
    IsEPIC mode v x (criticalPayment mode v x) := by
  intro i s s'_i
  let s' := Function.update s i s'_i
  let S : Set ℝ := {r : ℝ | ∃ z : ℝ≥0, x.alloc (Function.update s i z) i = true ∧
    r = (effectiveVal mode v i (Function.update s i z) : ℝ)}
  have hS_eq : {r : ℝ | ∃ z : ℝ≥0, x.alloc (Function.update s' i z) i = true ∧
      r = (effectiveVal mode v i (Function.update s' i z) : ℝ)} = S := by
    ext r
    simp [S, s']
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨z, -, rfl⟩
    exact NNReal.coe_nonneg _
  unfold agentUtility criticalPayment
  change (if x.alloc s' i then (effectiveVal mode v i s : ℝ) else 0) -
      (if x.alloc s' i then sInf _ else 0) ≤
    (if x.alloc s i then (effectiveVal mode v i s : ℝ) else 0) -
      (if x.alloc s i then sInf S else 0)
  rw [hS_eq]
  cases htrue : x.alloc s i <;> cases hdev : x.alloc s' i
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_nonpos]
    have hS_ne : S.Nonempty := ⟨(effectiveVal mode v i s' : ℝ), s'_i, hdev, rfl⟩
    refine le_csInf hS_ne ?_
    rintro r ⟨z, hz, rfl⟩
    have hsz : s i ≤ z := by
      by_contra hlt
      push Not at hlt
      have hwin := hmono_x i (Function.update s i z) (s i) (by simpa using hlt.le) hz
      simp [htrue] at hwin
    have hprof : s ≤ Function.update s i z := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa using hsz
      · simp [hji]
    exact NNReal.coe_le_coe.mpr (effectiveVal_mono mode hmono_v i hprof)
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_nonneg]
    exact csInf_le hS_bdd ⟨s i, by simpa using htrue, by simp⟩
  · simp

/-- **Lemma 1 (`lem:truthful`, `main.tex:227-245`, existential form)**: for any monotone
deterministic online allocation rule `x`, there exists a nonnegative loser-pays-zero payment rule
`p` making `(x, p)` EPIC and IR, which is moreover prompt when agents are myopic. -/
public theorem exists_epic_payment_of_monotone {n : ℕ} (mode : AgentMode)
    {v : Fin n → Valuation (Fin n)} (hmono_v : ∀ i, Monotone (v i))
    {x : OnlineAllocation n} (hmono_x : IsMonotoneAlloc x) :
    ∃ p : PaymentRule n,
      IsNonnegPayment p ∧
      IsLoserPaysZero x p ∧
      IsEPIC mode v x p ∧
      IsIR mode v x p ∧
      (mode = .myopic → IsPromptPayment p) := by
  refine ⟨criticalPayment mode v x, criticalPayment_nonneg mode v x,
    criticalPayment_loserPaysZero mode v x, criticalPayment_isEPIC mode hmono_v hmono_x,
    criticalPayment_isIR mode v x, ?_⟩
  rintro rfl
  exact criticalPayment_isPrompt_of_myopic v x

end Papers.arxiv_2404_06293
