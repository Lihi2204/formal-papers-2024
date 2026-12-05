module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Papers.arxiv_2409_03569.ValueFunctions

import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.OfMap

/-!
# Quantitative Automata: Lasso Words, Runs, and Semantics

This module formalizes ultimately periodic (lasso) words `lasso`, total nondeterministic
quantitative automata `QuantAutomaton`, infinite and finite runs (`Run`, `FinRun`), reachability
and strongly connected components (`CanReach`, `Reachable`, `SameSCC`), `sup`- and `inf`-resolving
semantics (`eval`, `evalInf`, `topVal`, `botVal`), basic decision predicates (`IsNonEmpty`,
`IsUniversal`, `IsIncluded`, `IsEquivalent`, `IsConstant`), and threshold languages `thresholdLang`
from Section 2 of *QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`).

## Main definitions

* `Papers.arxiv_2409_03569.lasso`: ultimately periodic word `u v^ω` as a `Cslib.ωSequence`.
* `Papers.arxiv_2409_03569.QuantAutomaton`: total nondeterministic quantitative automaton.
* `Papers.arxiv_2409_03569.QuantAutomaton.Run`, `FinRun`: infinite and finite runs.
* `Papers.arxiv_2409_03569.QuantAutomaton.eval`, `evalInf`, `topVal`, `botVal`, `thresholdLang`.
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter

section LassoWords

variable {α : Type*}

/-- The periodic infinite word `v^ω` obtained by repeating a nonempty finite word `v`. -/
def periodicWord (v : List α) (hv : v ≠ []) : ωSequence α :=
  ⟨fun n ↦ v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv))⟩

/-- The ultimately periodic (lasso) word `u v^ω` for `u ∈ Σ*` and nonempty `v ∈ Σ+`. -/
def lasso (u v : List α) (hv : v ≠ []) : ωSequence α :=
  u ++ω periodicWord v hv

lemma lasso_eq_append (u v : List α) (hv : v ≠ []) :
    lasso u v hv = u ++ω periodicWord v hv := by
  simp [lasso]

lemma periodicWord_apply (v : List α) (hv : v ≠ []) (n : ℕ) :
    periodicWord v hv n = v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv)) := by
  simp [periodicWord]

lemma periodicWord_add_length (v : List α) (hv : v ≠ []) (n : ℕ) :
    periodicWord v hv (n + v.length) = periodicWord v hv n := by
  simp [periodicWord_apply, Nat.add_mod_right]

lemma periodicWord_add_mul_length (v : List α) (hv : v ≠ []) (k n : ℕ) :
    periodicWord v hv (n + k * v.length) = periodicWord v hv n := by
  simp [periodicWord_apply, Nat.add_mul_mod_self_right]

lemma periodicWord_append_eq (v : List α) (hv : v ≠ []) :
    v ++ω periodicWord v hv = periodicWord v hv := by
  ext n
  by_cases hn : n < v.length
  · rw [ωSequence.get_append_left (h := hn), periodicWord_apply]
    congr 1
    exact (Nat.mod_eq_of_lt hn).symm
  · push Not at hn
    rw [ωSequence.get_append_right' hn, periodicWord_apply, periodicWord_apply]
    congr 1
    have hsub : n - v.length + v.length = n := Nat.sub_add_cancel hn
    conv_rhs => rw [← hsub, Nat.add_mod_right]

lemma lasso_apply_lt (u v : List α) (hv : v ≠ []) {n : ℕ} (hn : n < u.length) :
    lasso u v hv n = u[n] :=
  ωSequence.get_append_left n u (periodicWord v hv) hn

lemma lasso_apply_ge (u v : List α) (hv : v ≠ []) {n : ℕ} (hn : u.length ≤ n) :
    lasso u v hv n = periodicWord v hv (n - u.length) :=
  ωSequence.get_append_right' hn

lemma lasso_periodic (u v : List α) (hv : v ≠ []) {n : ℕ} (hn : u.length ≤ n) :
    lasso u v hv (n + v.length) = lasso u v hv n := by
  rw [lasso_apply_ge u v hv (by omega), lasso_apply_ge u v hv hn]
  have hsub : n + v.length - u.length = (n - u.length) + v.length := by omega
  rw [hsub, periodicWord_add_length]

lemma lasso_periodic_mul (u v : List α) (hv : v ≠ []) {n : ℕ} (hn : u.length ≤ n) (k : ℕ) :
    lasso u v hv (n + k * v.length) = lasso u v hv n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : n + (k + 1) * v.length = (n + k * v.length) + v.length := by ring
    rw [heq, lasso_periodic u v hv (by omega), ih]

lemma lasso_extract_period (u v : List α) (hv : v ≠ []) (k : ℕ) :
    (lasso u v hv).extract (u.length + k * v.length) (u.length + (k + 1) * v.length) = v := by
  apply List.ext_getElem
  · rw [ωSequence.length_extract]
    have hmul : (k + 1) * v.length = k * v.length + v.length := by ring
    omega
  · intro i _ hi₂
    have hi_sub : i < u.length + (k + 1) * v.length - (u.length + k * v.length) := by
      have hmul : (k + 1) * v.length = k * v.length + v.length := by ring
      omega
    rw [ωSequence.get_extract hi_sub, lasso_apply_ge u v hv (by omega)]
    have hsub : u.length + k * v.length + i - u.length = i + k * v.length := by omega
    rw [hsub, periodicWord_add_mul_length, periodicWord_apply]
    congr 1
    exact Nat.mod_eq_of_lt hi₂

lemma lasso_take_stem (u v : List α) (hv : v ≠ []) :
    (lasso u v hv).take u.length = u := by
  rw [lasso, ωSequence.take_append_of_le_length (h := le_rfl), List.take_length]

lemma periodicWord_eq_flatten_const [Inhabited α] (v : List α) (hv : v ≠ []) :
    periodicWord v hv = (ωSequence.const v).flatten := by
  have hpos : ∀ k, 0 < (ωSequence.const v k).length := fun _ ↦ List.length_pos_iff.mpr hv
  have hcum : ∀ k, (ωSequence.const v).cumLen k = k * v.length := by
    intro k
    induction k with
    | zero => rw [ωSequence.cumLen_zero, Nat.zero_mul]
    | succ k ih =>
      rw [ωSequence.cumLen_succ, ih]
      change k * v.length + v.length = (k + 1) * v.length
      ring
  ext n
  have hlen : 0 < v.length := List.length_pos_iff.mpr hv
  have hdiv : n = (n / v.length) * v.length + n % v.length := by
    have h := Nat.div_add_mod n v.length
    rw [Nat.mul_comm] at h
    exact h.symm
  have hmod_lt : n % v.length < (ωSequence.const v (n / v.length)).length := Nat.mod_lt n hlen
  conv_rhs => rw [hdiv, ← hcum (n / v.length)]
  rw [ωSequence.flatten_get_add (ωSequence.const v) hmod_lt hpos]
  exact periodicWord_apply v hv n

/-- Shifting the stem by `k` copies of `v` and repeating `v` `m` times preserves the lasso word. -/
lemma lasso_shift_pow (u v : List α) (hv : v ≠ []) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    have hvm : (List.replicate m v).flatten ≠ [] := by
      intro h
      have hlen : (List.replicate m v).flatten.length = m * v.length := by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate]
      rw [h, List.length_nil] at hlen
      have hvlen : 0 < v.length := List.length_pos_iff.mpr hv
      exact Nat.ne_of_gt (Nat.mul_pos hm hvlen) hlen.symm
    lasso (u ++ (List.replicate k v).flatten) (List.replicate m v).flatten hvm =
      lasso u v hv := by
  intro hvm
  have hrep_len : ∀ r, (List.replicate r v).flatten.length = r * v.length := fun r ↦ by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  have hrep_get : ∀ r (i : ℕ) (hi : i < (List.replicate r v).flatten.length),
      (List.replicate r v).flatten[i]'hi = periodicWord v hv i := by
    intro r
    induction r with
    | zero => intro i hi; simp at hi
    | succ r ih =>
      intro i hi
      simp only [List.replicate_succ, List.flatten_cons]
      by_cases hlt : i < v.length
      · rw [List.getElem_append_left hlt, periodicWord_apply]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · push Not at hlt
        rw [List.getElem_append_right hlt]
        have hi' : i - v.length < (List.replicate r v).flatten.length := by
          rw [hrep_len] at hi ⊢
          have : (r + 1) * v.length = r * v.length + v.length := by ring
          omega
        rw [ih (i - v.length) hi', periodicWord_apply, periodicWord_apply]
        congr 1
        have hsub : i - v.length + v.length = i := Nat.sub_add_cancel hlt
        conv_rhs => rw [← hsub, Nat.add_mod_right]
  ext n
  by_cases hn1 : n < u.length
  · rw [lasso_apply_lt _ _ _ (by simp; omega), lasso_apply_lt _ _ _ hn1]
    exact List.getElem_append_left hn1
  · push Not at hn1
    by_cases hn2 : n < (u ++ (List.replicate k v).flatten).length
    · rw [lasso_apply_lt _ _ _ hn2, lasso_apply_ge _ _ _ hn1]
      rw [List.getElem_append_right hn1]
      have hlt_rep : n - u.length < (List.replicate k v).flatten.length := by
        rw [List.length_append] at hn2
        omega
      exact hrep_get k (n - u.length) hlt_rep
    · push Not at hn2
      rw [lasso_apply_ge _ _ _ hn2, lasso_apply_ge _ _ _ hn1]
      rw [periodicWord_apply]
      rw [hrep_get m _ (Nat.mod_lt _ (List.length_pos_iff.mpr hvm))]
      rw [periodicWord_apply, periodicWord_apply]
      congr 1
      have hlenm : (List.replicate m v).flatten.length = m * v.length := hrep_len m
      have hlenk : (u ++ (List.replicate k v).flatten).length = u.length + k * v.length := by
        rw [List.length_append, hrep_len]
      rw [hlenm, hlenk]
      have hmod1 : (n - (u.length + k * v.length)) % (m * v.length) % v.length =
          (n - (u.length + k * v.length)) % v.length :=
        Nat.mod_mul_left_mod _ m v.length
      rw [hmod1]
      have hsub : n - (u.length + k * v.length) + k * v.length = n - u.length := by
        rw [hlenk] at hn2
        omega
      rw [← hsub, Nat.add_mul_mod_self_right]

end LassoWords

section AutomatonDefs

/-- A total nondeterministic quantitative automaton `A = (Σ, Q, ι, δ)` over finite rational
weight-state transition sets (Section 2 of `arXiv:2409.03569`). -/
@[ext]
structure QuantAutomaton (α Q : Type*) where
  /-- The initial state `ι ∈ Q`. -/
  init : Q
  /-- Finite transition function `δ : Q × Σ → 2^{ℚ × Q}` over weight-state pairs. -/
  delta : Q → α → Finset (ℚ × Q)
  /-- Totality (completeness): every state-letter pair admits at least one transition. -/
  total : ∀ q a, (delta q a).Nonempty

namespace QuantAutomaton

variable {α Q : Type*}

/-- Every quantitative automaton has a nonempty state space (witnessed by `A.init`). -/
lemma nonempty_state (A : QuantAutomaton α Q) : Nonempty Q := ⟨A.init⟩

/-- An automaton is deterministic if `δ(q, a)` is a singleton for all `q ∈ Q` and `a ∈ Σ`. -/
def IsDeterministic (A : QuantAutomaton α Q) : Prop :=
  ∀ q a, (A.delta q a).card = 1

lemma isDeterministic_iff {A : QuantAutomaton α Q} :
    A.IsDeterministic ↔ ∀ q a, (A.delta q a).card = 1 := Iff.rfl

/-- Re-rooting `A` at state `q`, written `A^q` in Section 2. -/
def fromState (A : QuantAutomaton α Q) (q : Q) : QuantAutomaton α Q where
  init := q
  delta := A.delta
  total := A.total

lemma isDeterministic_fromState {A : QuantAutomaton α Q} (hdet : A.IsDeterministic) (q : Q) :
    (A.fromState q).IsDeterministic := hdet

@[simp]
lemma fromState_init (A : QuantAutomaton α Q) (q : Q) : (A.fromState q).init = q := by
  simp [fromState]

@[simp]
lemma fromState_delta (A : QuantAutomaton α Q) (q : Q) : (A.fromState q).delta = A.delta := by
  simp [fromState]

@[simp]
lemma fromState_fromState (A : QuantAutomaton α Q) (q₁ q₂ : Q) :
    (A.fromState q₁).fromState q₂ = A.fromState q₂ := by
  ext <;> simp

@[simp]
lemma fromState_init_self (A : QuantAutomaton α Q) : A.fromState A.init = A := by
  ext <;> simp

/-- A constant quantitative automaton emitting weight `c` on every transition. -/
def constAutomaton (α : Type*) (c : ℚ) : QuantAutomaton α Unit where
  init := ()
  delta _ _ := {(c, ())}
  total _ _ := Finset.singleton_nonempty _

@[simp]
lemma constAutomaton_init (α : Type*) (c : ℚ) : (constAutomaton α c).init = () := by
  simp [constAutomaton]

@[simp]
lemma constAutomaton_delta (α : Type*) (c : ℚ) (q : Unit) (a : α) :
    (constAutomaton α c).delta q a = {(c, ())} := by
  simp [constAutomaton]

/-- Reweighting every transition `(q, a, x, q')` of `A` by an edge-dependent function
`f q a x q'`. -/
noncomputable def reweight (A : QuantAutomaton α Q) (f : Q → α → ℚ → Q → ℚ) :
    QuantAutomaton α Q where
  init := A.init
  delta q a := by
    classical
    exact (A.delta q a).image fun p ↦ (f q a p.1 p.2, p.2)
  total q a := by
    classical
    exact (A.total q a).image _

@[simp]
lemma reweight_init (A : QuantAutomaton α Q) (f : Q → α → ℚ → Q → ℚ) :
    (A.reweight f).init = A.init := by
  simp [reweight]

lemma mem_reweight_delta (A : QuantAutomaton α Q) (f : Q → α → ℚ → Q → ℚ)
    {q q' : Q} {a : α} {y : ℚ} :
    (y, q') ∈ (A.reweight f).delta q a ↔
      ∃ x, (x, q') ∈ A.delta q a ∧ f q a x q' = y := by
  classical
  simp only [reweight, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨x, r, hr, hfx, rfl⟩
    exact ⟨x, hr, hfx⟩
  · rintro ⟨x, hr, hfx⟩
    exact ⟨x, q', hr, hfx, rfl⟩

/-- Mapping every transition weight by `f : ℚ → ℚ`. -/
noncomputable def mapWeights (A : QuantAutomaton α Q) (f : ℚ → ℚ) : QuantAutomaton α Q :=
  A.reweight fun _ _ x _ ↦ f x

@[simp]
lemma mapWeights_init (A : QuantAutomaton α Q) (f : ℚ → ℚ) :
    (A.mapWeights f).init = A.init := by
  simp [mapWeights]

lemma mem_mapWeights_delta (A : QuantAutomaton α Q) (f : ℚ → ℚ)
    {q q' : Q} {a : α} {y : ℚ} :
    (y, q') ∈ (A.mapWeights f).delta q a ↔ ∃ x, (x, q') ∈ A.delta q a ∧ f x = y :=
  mem_reweight_delta A _

/-- Shifting every transition weight of `A` by adding `c : ℚ`. -/
noncomputable def shiftWeights (A : QuantAutomaton α Q) (c : ℚ) : QuantAutomaton α Q :=
  A.mapWeights (· + c)

/-- Negating every transition weight of `A`. -/
noncomputable def negWeights (A : QuantAutomaton α Q) : QuantAutomaton α Q :=
  A.mapWeights (- ·)

@[simp]
lemma shiftWeights_init (A : QuantAutomaton α Q) (c : ℚ) :
    (A.shiftWeights c).init = A.init := by
  simp [shiftWeights]

lemma mem_shiftWeights_delta (A : QuantAutomaton α Q) (c : ℚ)
    {q q' : Q} {a : α} {y : ℚ} :
    (y, q') ∈ (A.shiftWeights c).delta q a ↔ ∃ x, (x, q') ∈ A.delta q a ∧ x + c = y :=
  mem_mapWeights_delta A (· + c)

@[simp]
lemma negWeights_init (A : QuantAutomaton α Q) : A.negWeights.init = A.init := by
  simp [negWeights]

lemma mem_negWeights_delta (A : QuantAutomaton α Q) {q q' : Q} {a : α} {y : ℚ} :
    (y, q') ∈ A.negWeights.delta q a ↔ ∃ x, (x, q') ∈ A.delta q a ∧ -x = y :=
  mem_mapWeights_delta A (- ·)

/-- The finite set of all transition weights appearing in `A`. -/
noncomputable def weights [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) : Finset ℚ := by
  classical
  exact (Finset.univ : Finset (Q × α)).biUnion fun qa ↦ (A.delta qa.1 qa.2).image Prod.fst

lemma mem_weights_of_mem_delta [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    {q q' : Q} {a : α} {x : ℚ} (h : (x, q') ∈ A.delta q a) : x ∈ A.weights := by
  classical
  simp only [weights, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
  exact ⟨q, a, x, q', h, rfl⟩

lemma weights_nonempty [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q) :
    A.weights.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨⟨x, q'⟩, h⟩ := A.total A.init a
  exact ⟨x, A.mem_weights_of_mem_delta h⟩

/-- The minimum transition weight of `A`. -/
noncomputable def minWeight [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q) : ℚ :=
  A.weights.min' A.weights_nonempty

/-- The maximum transition weight of `A`. -/
noncomputable def maxWeight [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q) : ℚ :=
  A.weights.max' A.weights_nonempty

lemma minWeight_le_of_mem_weights [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q)
    {x : ℚ} (hx : x ∈ A.weights) : A.minWeight ≤ x :=
  Finset.min'_le _ _ hx

lemma le_maxWeight_of_mem_weights [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q)
    {x : ℚ} (hx : x ∈ A.weights) : x ≤ A.maxWeight :=
  Finset.le_max' _ _ hx

lemma minWeight_le_of_mem_delta [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q)
    {q q' : Q} {a : α} {x : ℚ} (h : (x, q') ∈ A.delta q a) : A.minWeight ≤ x :=
  A.minWeight_le_of_mem_weights (A.mem_weights_of_mem_delta h)

lemma le_maxWeight_of_mem_delta [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q)
    {q q' : Q} {a : α} {x : ℚ} (h : (x, q') ∈ A.delta q a) : x ≤ A.maxWeight :=
  A.le_maxWeight_of_mem_weights (A.mem_weights_of_mem_delta h)

lemma minWeight_le_maxWeight [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q) :
    A.minWeight ≤ A.maxWeight := by
  obtain ⟨x, hx⟩ := A.weights_nonempty
  exact (A.minWeight_le_of_mem_weights hx).trans (A.le_maxWeight_of_mem_weights hx)

/-- An infinite run of `A` on an infinite word `w ∈ Σ^ω`. -/
@[ext]
structure Run (A : QuantAutomaton α Q) (w : ωSequence α) where
  /-- State sequence `q₀, q₁, …` visited along the run. -/
  states : ℕ → Q
  /-- Weight sequence `x₀, x₁, …` of the transitions taken along the run. -/
  weights : ℕ → ℚ
  /-- The run begins at the initial state `A.init`. -/
  start : states 0 = A.init
  /-- Every step `(weights i, states (i + 1))` is a valid transition of `A` on `w i`. -/
  step : ∀ i, (weights i, states (i + 1)) ∈ A.delta (states i) (w i)

/-- Every total quantitative automaton admits at least one infinite run on every infinite word. -/
lemma run_nonempty (A : QuantAutomaton α Q) (w : ωSequence α) : Nonempty (A.Run w) := by
  let build : ℕ → Q × ℚ :=
    Nat.rec (A.init, 0) fun n acc ↦
      let p := (A.total acc.1 (w n)).choose
      (p.2, p.1)
  refine ⟨⟨fun n ↦ (build n).1, fun n ↦ (build (n + 1)).2, rfl, fun i ↦ ?_⟩⟩
  change ((A.total (build i).1 (w i)).choose.1, (A.total (build i).1 (w i)).choose.2) ∈
    A.delta (build i).1 (w i)
  exact (A.total (build i).1 (w i)).choose_spec

/-- On a deterministic automaton, any two runs on the same word coincide. -/
lemma run_subsingleton_of_isDeterministic {A : QuantAutomaton α Q}
    (hdet : A.IsDeterministic) (w : ωSequence α) (ρ₁ ρ₂ : A.Run w) : ρ₁ = ρ₂ := by
  have hst : ∀ n, ρ₁.states n = ρ₂.states n := by
    intro n
    induction n with
    | zero => rw [ρ₁.start, ρ₂.start]
    | succ n ih =>
      have h1 := ρ₁.step n
      have h2 := ρ₂.step n
      rw [ih] at h1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hdet (ρ₂.states n) (w n))
      rw [hp, Finset.mem_singleton] at h1 h2
      exact (Prod.mk.inj (h1.trans h2.symm)).2
  ext n
  · exact hst n
  · have h1 := ρ₁.step n
    have h2 := ρ₂.step n
    rw [hst n] at h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hdet (ρ₂.states n) (w n))
    rw [hp, Finset.mem_singleton] at h1 h2
    exact (Prod.mk.inj (h1.trans h2.symm)).1

/-- Dropping the first `n` transitions of a run yields a run from `ρ.states n` on `w.drop n`. -/
def Run.drop {A : QuantAutomaton α Q} {w : ωSequence α} (ρ : A.Run w) (n : ℕ) :
    (A.fromState (ρ.states n)).Run (w.drop n) where
  states i := ρ.states (i + n)
  weights i := ρ.weights (i + n)
  start := by simp [fromState]
  step i := by
    have h : i + 1 + n = i + n + 1 := by omega
    simpa [fromState, ωSequence.get_drop, add_comm n i, h] using ρ.step (i + n)

@[simp]
lemma Run.drop_weights {A : QuantAutomaton α Q} {w : ωSequence α} (ρ : A.Run w) (n i : ℕ) :
    (ρ.drop n).weights i = ρ.weights (i + n) := by
  simp [Run.drop]

/-- Prepending a single transition `q —a:x→ q'` to an infinite run from `q'` on `w`. -/
def Run.consStep {A : QuantAutomaton α Q} {q q' : Q} {a : α} {x : ℚ}
    (h : (x, q') ∈ A.delta q a) {w : ωSequence α} (ρ : (A.fromState q').Run w) :
    (A.fromState q).Run ([a] ++ω w) where
  states i := match i with
    | 0 => q
    | i + 1 => ρ.states i
  weights i := match i with
    | 0 => x
    | i + 1 => ρ.weights i
  start := by simp [fromState]
  step i := by
    cases i with
    | zero =>
      have hstart : ρ.states 0 = q' := by simpa [fromState] using ρ.start
      have hget : ([a] ++ω w) 0 = a := by
        rw [ωSequence.get_append_left (h := by simp)]; rfl
      simpa [fromState, hstart, hget] using h
    | succ j =>
      have hget : ([a] ++ω w) (j + 1) = w j := by
        rw [ωSequence.get_append_right' (by simp)]; simp
      simpa [fromState, hget] using ρ.step j

@[simp]
lemma Run.consStep_weights_zero {A : QuantAutomaton α Q} {q q' : Q} {a : α} {x : ℚ}
    (h : (x, q') ∈ A.delta q a) {w : ωSequence α} (ρ : (A.fromState q').Run w) :
    (Run.consStep h ρ).weights 0 = x := by
  simp [Run.consStep]

@[simp]
lemma Run.consStep_weights_succ {A : QuantAutomaton α Q} {q q' : Q} {a : α} {x : ℚ}
    (h : (x, q') ∈ A.delta q a) {w : ωSequence α} (ρ : (A.fromState q').Run w) (i : ℕ) :
    (Run.consStep h ρ).weights (i + 1) = ρ.weights i := by
  simp [Run.consStep]

/-- A finite run `q —u→_A q'` of `A` from state `q` to `q'` reading a finite word `u`. -/
inductive FinRun (A : QuantAutomaton α Q) : Q → List α → Q → Type _ where
  /-- Empty run staying at state `q`. -/
  | nil (q : Q) : FinRun A q [] q
  /-- Prepending a single transition `q —a:x→ q₁` to a finite run `q₁ —u→ q₂`. -/
  | cons {q q₁ q₂ : Q} {a : α} {u : List α} (x : ℚ)
      (h : (x, q₁) ∈ A.delta q a) (rest : FinRun A q₁ u q₂) :
      FinRun A q (a :: u) q₂

/-- The list of transition weights along a finite run. -/
def FinRun.weights {A : QuantAutomaton α Q} : ∀ {q u q'}, FinRun A q u q' → List ℚ
  | _, _, _, .nil _ => []
  | _, _, _, .cons x _ rest => x :: rest.weights

@[simp]
lemma FinRun.weights_nil {A : QuantAutomaton α Q} (q : Q) :
    (FinRun.nil (A := A) q).weights = [] := by
  simp [FinRun.weights]

@[simp]
lemma FinRun.weights_cons {A : QuantAutomaton α Q} {q q₁ q₂ : Q} {a : α} {u : List α}
    (x : ℚ) (h : (x, q₁) ∈ A.delta q a) (rest : FinRun A q₁ u q₂) :
    (FinRun.cons x h rest).weights = x :: rest.weights := by
  simp [FinRun.weights]

@[simp]
lemma FinRun.length_weights {A : QuantAutomaton α Q} {q u q'} (r : FinRun A q u q') :
    r.weights.length = u.length := by
  induction r with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih]

/-- Concatenation of two composable finite runs. -/
def FinRun.comp {A : QuantAutomaton α Q} {q₁ q₂ q₃ : Q} {u v : List α} :
    FinRun A q₁ u q₂ → FinRun A q₂ v q₃ → FinRun A q₁ (u ++ v) q₃
  | .nil _, r₂ => r₂
  | .cons x h rest, r₂ => .cons x h (rest.comp r₂)

@[simp]
lemma FinRun.weights_comp {A : QuantAutomaton α Q} {q₁ q₂ q₃ : Q} {u v : List α}
    (r₁ : FinRun A q₁ u q₂) (r₂ : FinRun A q₂ v q₃) :
    (r₁.comp r₂).weights = r₁.weights ++ r₂.weights := by
  induction r₁ with
  | nil _ => simp [FinRun.comp]
  | cons _ _ _ ih => simp [FinRun.comp, ih]

/-- Sum of transition weights along a finite run. -/
def FinRun.sumWeight {A : QuantAutomaton α Q} {q u q'} (r : FinRun A q u q') : ℚ :=
  r.weights.sum

@[simp]
lemma FinRun.sumWeight_nil {A : QuantAutomaton α Q} (q : Q) :
    (FinRun.nil (A := A) q).sumWeight = 0 := by
  simp [FinRun.sumWeight]

@[simp]
lemma FinRun.sumWeight_cons {A : QuantAutomaton α Q} {q q₁ q₂ : Q} {a : α} {u : List α}
    (x : ℚ) (h : (x, q₁) ∈ A.delta q a) (rest : FinRun A q₁ u q₂) :
    (FinRun.cons x h rest).sumWeight = x + rest.sumWeight := by
  simp [FinRun.sumWeight]

@[simp]
lemma FinRun.sumWeight_comp {A : QuantAutomaton α Q} {q₁ q₂ q₃ : Q} {u v : List α}
    (r₁ : FinRun A q₁ u q₂) (r₂ : FinRun A q₂ v q₃) :
    (r₁.comp r₂).sumWeight = r₁.sumWeight + r₂.sumWeight := by
  simp [FinRun.sumWeight, List.sum_append]

/-- Maximum transition weight along a nonempty finite run. -/
def FinRun.maxWeight {A : QuantAutomaton α Q} :
    ∀ {q u q'}, u ≠ [] → FinRun A q u q' → ℚ
  | _, _, _, hu, .nil _ => False.elim (hu rfl)
  | _, _, _, _, .cons x _ (.nil _) => x
  | _, _, _, _, .cons x _ (.cons y hy rest) =>
      max x (FinRun.maxWeight (List.cons_ne_nil _ _) (.cons y hy rest))

lemma FinRun.le_maxWeight_of_mem_weights {A : QuantAutomaton α Q} {q u q'} (hu : u ≠ [])
    (r : FinRun A q u q') {x : ℚ} (hx : x ∈ r.weights) : x ≤ r.maxWeight hu := by
  induction r with
  | nil _ => exact False.elim (hu rfl)
  | cons y hy rest ih =>
    cases rest with
    | nil _ =>
      rw [FinRun.weights_cons, FinRun.weights_nil, List.mem_singleton] at hx
      subst hx
      simp [FinRun.maxWeight]
    | cons z hz rest' =>
      rw [FinRun.weights_cons, List.mem_cons] at hx
      simp only [FinRun.maxWeight]
      rcases hx with rfl | hx'
      · exact le_max_left _ _
      · exact (ih (List.cons_ne_nil _ _) hx').trans (le_max_right _ _)

lemma FinRun.maxWeight_mem_weights {A : QuantAutomaton α Q} {q u q'} (hu : u ≠ [])
    (r : FinRun A q u q') : r.maxWeight hu ∈ r.weights := by
  induction r with
  | nil _ => exact False.elim (hu rfl)
  | cons y hy rest ih =>
    cases rest with
    | nil _ => simp [FinRun.maxWeight]
    | cons z hz rest' =>
      rw [FinRun.weights_cons, List.mem_cons]
      simp only [FinRun.maxWeight]
      rcases le_total y (FinRun.maxWeight (List.cons_ne_nil _ _) (.cons z hz rest')) with h | h
      · rw [max_eq_right h]
        exact Or.inr (ih (List.cons_ne_nil _ _))
      · rw [max_eq_left h]
        exact Or.inl rfl

lemma FinRun.maxWeight_comp {A : QuantAutomaton α Q} {q₁ q₂ q₃ : Q} {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) (r₁ : FinRun A q₁ u q₂) (r₂ : FinRun A q₂ v q₃) :
    (r₁.comp r₂).maxWeight (List.append_ne_nil_of_left_ne_nil hu v) =
      max (r₁.maxWeight hu) (r₂.maxWeight hv) := by
  apply le_antisymm
  · have hmem := (r₁.comp r₂).maxWeight_mem_weights (List.append_ne_nil_of_left_ne_nil hu v)
    rw [FinRun.weights_comp, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact (r₁.le_maxWeight_of_mem_weights hu h1).trans (le_max_left _ _)
    · exact (r₂.le_maxWeight_of_mem_weights hv h2).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact (r₁.comp r₂).le_maxWeight_of_mem_weights _
        (by rw [FinRun.weights_comp, List.mem_append]; exact Or.inl (r₁.maxWeight_mem_weights hu))
    · exact (r₁.comp r₂).le_maxWeight_of_mem_weights _
        (by rw [FinRun.weights_comp, List.mem_append]; exact Or.inr (r₂.maxWeight_mem_weights hv))

/-- Splitting a finite run over `u ++ v` into a run over `u` followed by a run over `v`. -/
lemma FinRun.exists_split_append {A : QuantAutomaton α Q} {q₁ q₃ : Q} {u v : List α}
    (r : FinRun A q₁ (u ++ v) q₃) :
    ∃ (q₂ : Q) (r₁ : FinRun A q₁ u q₂) (r₂ : FinRun A q₂ v q₃),
      r.weights = r₁.weights ++ r₂.weights := by
  induction u generalizing q₁ with
  | nil => exact ⟨q₁, .nil q₁, r, by simp⟩
  | cons a u ih =>
    cases r with
    | cons x h rest =>
      obtain ⟨q₂, r₁, r₂, hw⟩ := ih rest
      exact ⟨q₂, .cons x h r₁, r₂, by simp [hw]⟩

/-- The `i`-th state visited by a finite run (`0 ≤ i ≤ u.length`). -/
def FinRun.stateAt {A : QuantAutomaton α Q} : ∀ {q u q'}, FinRun A q u q' → ℕ → Q
  | q, _, _, .nil _ => fun _ ↦ q
  | q, _, _, .cons _ _ rest => fun i ↦
      match i with
      | 0 => q
      | k + 1 => rest.stateAt k

lemma FinRun.stateAt_zero {A : QuantAutomaton α Q} {q u q'} (r : FinRun A q u q') :
    r.stateAt 0 = q := by
  cases r <;> simp [FinRun.stateAt]

lemma FinRun.stateAt_length {A : QuantAutomaton α Q} {q u q'} (r : FinRun A q u q') :
    r.stateAt u.length = q' := by
  induction r with
  | nil _ => simp [FinRun.stateAt]
  | cons _ _ _ ih => exact ih

lemma FinRun.step_at {A : QuantAutomaton α Q} {q u q'} (r : FinRun A q u q') {i : ℕ}
    (hi : i < u.length) :
    (r.weights[i]'(by rwa [r.length_weights]), r.stateAt (i + 1)) ∈
      A.delta (r.stateAt i) (u[i]'hi) := by
  induction r generalizing i with
  | nil _ => simp at hi
  | cons x h rest ih =>
    cases i with
    | zero => simpa [FinRun.stateAt, FinRun.stateAt_zero] using h
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

private lemma extract_cons_aux {w : ωSequence α} (k m : ℕ) :
    w.extract k (k + (m + 1)) = w k :: w.extract (k + 1) ((k + 1) + m) := by
  apply List.ext_getElem
  · simp [ωSequence.length_extract]
  · intro i hi₁ hi₂
    have hi_sub : i < k + (m + 1) - k := by
      rw [ωSequence.length_extract] at hi₁; exact hi₁
    rw [ωSequence.get_extract hi_sub]
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj_sub : j < k + 1 + m - (k + 1) := by
        simp only [List.length_cons, ωSequence.length_extract] at hi₂
        omega
      rw [ωSequence.get_extract hj_sub]
      congr 1
      omega

/-- Extract a finite run of length `m` starting at index `k` from an infinite run `ρ`. -/
lemma Run.exists_extractFinRun {A : QuantAutomaton α Q} {w : ωSequence α} (ρ : A.Run w)
    (k m : ℕ) :
    ∃ r : FinRun A (ρ.states k) (w.extract k (k + m)) (ρ.states (k + m)),
      r.weights = List.ofFn (fun i : Fin m ↦ ρ.weights (k + i)) := by
  induction m generalizing k with
  | zero =>
    have heq : w.extract k (k + 0) = [] := by simp [ωSequence.extract_eq_nil]
    rw [heq, Nat.add_zero]
    exact ⟨.nil (ρ.states k), by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih (k + 1)
    have hst : ρ.states (k + (m + 1)) = ρ.states ((k + 1) + m) := by congr 1; omega
    rw [extract_cons_aux k m, hst]
    refine ⟨.cons (ρ.weights k) (ρ.step k) r, ?_⟩
    rw [FinRun.weights_cons, hr, List.ofFn_succ]
    refine congrArg₂ List.cons (by simp) ?_
    congr 1
    funext i
    congr 1
    simp only [Fin.val_succ]
    omega

/-- Prepending a finite run `A.init —u→ q` to an infinite run from `q` on `w`. -/
def FinRun.prependRun {A : QuantAutomaton α Q} {u : List α} {q : Q} {w : ωSequence α}
    (r : FinRun A A.init u q) (ρ : (A.fromState q).Run w) : A.Run (u ++ω w) where
  states i := if i < u.length then r.stateAt i else ρ.states (i - u.length)
  weights i :=
    if h : i < u.length then r.weights[i]'(by rwa [r.length_weights])
    else ρ.weights (i - u.length)
  start := by
    by_cases h : 0 < u.length
    · simp [h, r.stateAt_zero]
    · have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu
      cases r
      simp [ρ.start]
  step i := by
    by_cases h : i < u.length
    · simp only [h, ↓reduceDIte, ↓reduceIte, ωSequence.get_append_left (h := h)]
      by_cases h' : i + 1 < u.length
      · simp only [h', ↓reduceIte]
        exact r.step_at h
      · simp only [h', ↓reduceIte]
        have hi : i + 1 = u.length := by omega
        have hst : ρ.states (i + 1 - u.length) = r.stateAt (i + 1) := by
          rw [hi, Nat.sub_self, ρ.start, fromState_init, r.stateAt_length]
        rw [hst]
        exact r.step_at h
    · push Not at h
      have h' : ¬ (i + 1 < u.length) := by omega
      simp only [not_lt.mpr h, h', ↓reduceDIte, ↓reduceIte, ωSequence.get_append_right' h]
      have hsub : i + 1 - u.length = (i - u.length) + 1 := by omega
      rw [hsub]
      exact ρ.step (i - u.length)

lemma FinRun.prependRun_weights_ge {A : QuantAutomaton α Q} {u : List α} {q : Q}
    {w : ωSequence α} (r : FinRun A A.init u q) (ρ : (A.fromState q).Run w)
    {i : ℕ} (hi : u.length ≤ i) :
    (r.prependRun ρ).weights i = ρ.weights (i - u.length) := by
  simp [FinRun.prependRun, not_lt.mpr hi]

lemma FinRun.prependRun_weights_lt {A : QuantAutomaton α Q} {u : List α} {q : Q}
    {w : ωSequence α} (r : FinRun A A.init u q) (ρ : (A.fromState q).Run w)
    {i : ℕ} (hi : i < u.length) :
    (r.prependRun ρ).weights i = r.weights[i]'(by rwa [r.length_weights]) := by
  simp [FinRun.prependRun, hi]

/-- Chaining a sequence of finite runs `qs k —v→ qs (k + 1)` over a nonempty period `v` into an
infinite run on `periodicWord v hv`. -/
def FinRun.chainPeriodic {A : QuantAutomaton α Q} {v : List α} (hv : v ≠ [])
    (qs : ℕ → Q) (seg : ∀ k, FinRun A (qs k) v (qs (k + 1))) :
    (A.fromState (qs 0)).Run (periodicWord v hv) where
  states i := (seg (i / v.length)).stateAt (i % v.length)
  weights i :=
    (seg (i / v.length)).weights[i % v.length]'(by
      rw [(seg _).length_weights]
      exact Nat.mod_lt i (List.length_pos_iff.mpr hv))
  start := by
    simp [Nat.zero_div, Nat.zero_mod, FinRun.stateAt_zero]
  step i := by
    have hvlen : 0 < v.length := List.length_pos_iff.mpr hv
    have hlt : i % v.length < v.length := Nat.mod_lt i hvlen
    have hstep := (seg (i / v.length)).step_at hlt
    rw [periodicWord_apply, fromState_delta]
    by_cases hwrap : i % v.length + 1 < v.length
    · have hdiv : (i + 1) / v.length = i / v.length := by
        have h1 : i = v.length * (i / v.length) + i % v.length := (Nat.div_add_mod i v.length).symm
        have h2 : i + 1 = v.length * (i / v.length) + (i % v.length + 1) := by omega
        rw [h2, Nat.mul_add_div hvlen, Nat.div_eq_of_lt hwrap, Nat.add_zero]
      have hmod : (i + 1) % v.length = i % v.length + 1 := by
        have h1 : i = v.length * (i / v.length) + i % v.length := (Nat.div_add_mod i v.length).symm
        have h2 : i + 1 = v.length * (i / v.length) + (i % v.length + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hst : (seg ((i + 1) / v.length)).stateAt ((i + 1) % v.length) =
          (seg (i / v.length)).stateAt (i % v.length + 1) := by
        rw [hmod]
        have : ∀ k₁ k₂ (h : k₁ = k₂), (seg k₁).stateAt (i % v.length + 1) =
            (seg k₂).stateAt (i % v.length + 1) := by rintro _ _ rfl; rfl
        exact this _ _ hdiv
      rw [hst]
      exact hstep
    · have heq : i % v.length + 1 = v.length := by omega
      have hdiv : (i + 1) / v.length = i / v.length + 1 := by
        have h1 : i = v.length * (i / v.length) + i % v.length := (Nat.div_add_mod i v.length).symm
        have h2 : i + 1 = v.length * (i / v.length + 1) := by
          calc i + 1 = v.length * (i / v.length) + (i % v.length + 1) := by omega
            _ = v.length * (i / v.length) + v.length := by rw [heq]
            _ = v.length * (i / v.length + 1) := by ring
        rw [h2, Nat.mul_div_cancel_left _ hvlen]
      have hmod : (i + 1) % v.length = 0 := by
        have h1 : i = v.length * (i / v.length) + i % v.length := (Nat.div_add_mod i v.length).symm
        have h2 : i + 1 = v.length * (i / v.length + 1) := by
          calc i + 1 = v.length * (i / v.length) + (i % v.length + 1) := by omega
            _ = v.length * (i / v.length) + v.length := by rw [heq]
            _ = v.length * (i / v.length + 1) := by ring
        rw [h2, Nat.mul_mod_right]
      have hst : (seg ((i + 1) / v.length)).stateAt ((i + 1) % v.length) =
          (seg (i / v.length)).stateAt (i % v.length + 1) := by
        rw [hmod, FinRun.stateAt_zero, heq, FinRun.stateAt_length, hdiv]
      rw [hst]
      exact hstep

lemma FinRun.chainPeriodic_weights {A : QuantAutomaton α Q} {v : List α} (hv : v ≠ [])
    (qs : ℕ → Q) (seg : ∀ k, FinRun A (qs k) v (qs (k + 1))) (k r : ℕ) (hr : r < v.length) :
    (FinRun.chainPeriodic hv qs seg).weights (k * v.length + r) =
      (seg k).weights[r]'(by rwa [(seg k).length_weights]) := by
  have hvlen : 0 < v.length := List.length_pos_iff.mpr hv
  have hdiv : (k * v.length + r) / v.length = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hvlen, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (k * v.length + r) % v.length = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  change (seg ((k * v.length + r) / v.length)).weights[(k * v.length + r) % v.length]'_ = _
  have haux : ∀ k₁ k₂ (hk : k₁ = k₂) m₁ m₂ (hm : m₁ = m₂) (h1 : m₁ < (seg k₁).weights.length)
      (h2 : m₂ < (seg k₂).weights.length),
      (seg k₁).weights[m₁]'h1 = (seg k₂).weights[m₂]'h2 := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  exact haux _ _ hdiv _ _ hmod _ _

/-- Cast the endpoints and word of a finite run along equalities. -/
def FinRun.cast {A : QuantAutomaton α Q} {q₁ q₁' q₂ q₂' : Q} {u u' : List α}
    (h₁ : q₁ = q₁') (hu : u = u') (h₂ : q₂ = q₂') (r : FinRun A q₁ u q₂) :
    FinRun A q₁' u' q₂' := by
  subst h₁; subst hu; subst h₂; exact r

@[simp]
lemma FinRun.weights_cast {A : QuantAutomaton α Q} {q₁ q₁' q₂ q₂' : Q} {u u' : List α}
    (h₁ : q₁ = q₁') (hu : u = u') (h₂ : q₂ = q₂') (r : FinRun A q₁ u q₂) :
    (r.cast h₁ hu h₂).weights = r.weights := by
  subst h₁; subst hu; subst h₂; rfl

/-- Chaining a stem finite run `A.init —u→ qs 0` and periodic finite runs
`qs k —v→ qs (k + 1)` into an infinite run on `lasso u v hv`. -/
def FinRun.chainLasso {A : QuantAutomaton α Q} {u v : List α} (hv : v ≠ [])
    (qs : ℕ → Q) (r₀ : FinRun A A.init u (qs 0))
    (seg : ∀ k, FinRun A (qs k) v (qs (k + 1))) : A.Run (lasso u v hv) :=
  r₀.prependRun (FinRun.chainPeriodic hv qs seg)

lemma FinRun.chainLasso_weights_lt {A : QuantAutomaton α Q} {u v : List α} (hv : v ≠ [])
    (qs : ℕ → Q) (r₀ : FinRun A A.init u (qs 0))
    (seg : ∀ k, FinRun A (qs k) v (qs (k + 1))) {i : ℕ} (hi : i < u.length) :
    (FinRun.chainLasso hv qs r₀ seg).weights i = r₀.weights[i]'(by rwa [r₀.length_weights]) :=
  r₀.prependRun_weights_lt _ hi

lemma FinRun.chainLasso_weights_period {A : QuantAutomaton α Q} {u v : List α} (hv : v ≠ [])
    (qs : ℕ → Q) (r₀ : FinRun A A.init u (qs 0))
    (seg : ∀ k, FinRun A (qs k) v (qs (k + 1))) (k r : ℕ) (hr : r < v.length) :
    (FinRun.chainLasso hv qs r₀ seg).weights (u.length + (k * v.length + r)) =
      (seg k).weights[r]'(by rwa [(seg k).length_weights]) := by
  rw [FinRun.chainLasso, FinRun.prependRun_weights_ge _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  exact FinRun.chainPeriodic_weights hv qs seg k r hr

/-- Reachability from `q₁` to `q₂` via some finite word. -/
def CanReach (A : QuantAutomaton α Q) (q₁ q₂ : Q) : Prop :=
  ∃ u : List α, Nonempty (FinRun A q₁ u q₂)

/-- Reachability of state `q` from the initial state `A.init`. -/
def Reachable (A : QuantAutomaton α Q) (q : Q) : Prop :=
  A.CanReach A.init q

/-- Two states belong to the same strongly connected component (SCC) of `A`. -/
def SameSCC (A : QuantAutomaton α Q) (q₁ q₂ : Q) : Prop :=
  A.CanReach q₁ q₂ ∧ A.CanReach q₂ q₁

lemma canReach_refl (A : QuantAutomaton α Q) (q : Q) : A.CanReach q q :=
  ⟨[], ⟨.nil q⟩⟩

lemma canReach_trans {A : QuantAutomaton α Q} {q₁ q₂ q₃ : Q}
    (h₁ : A.CanReach q₁ q₂) (h₂ : A.CanReach q₂ q₃) : A.CanReach q₁ q₃ := by
  obtain ⟨u, ⟨r₁⟩⟩ := h₁
  obtain ⟨v, ⟨r₂⟩⟩ := h₂
  exact ⟨u ++ v, ⟨r₁.comp r₂⟩⟩

lemma canReach_of_mem_delta {A : QuantAutomaton α Q} {q q' : Q} {a : α} {x : ℚ}
    (h : (x, q') ∈ A.delta q a) : A.CanReach q q' :=
  ⟨[a], ⟨.cons x h (.nil q')⟩⟩

lemma canReach_iff {A : QuantAutomaton α Q} {q₁ q₂ : Q} :
    A.CanReach q₁ q₂ ↔ ∃ u : List α, Nonempty (FinRun A q₁ u q₂) := Iff.rfl

lemma reachable_iff {A : QuantAutomaton α Q} {q : Q} :
    A.Reachable q ↔ A.CanReach A.init q := Iff.rfl

lemma sameSCC_iff {A : QuantAutomaton α Q} {q₁ q₂ : Q} :
    A.SameSCC q₁ q₂ ↔ A.CanReach q₁ q₂ ∧ A.CanReach q₂ q₁ := Iff.rfl

lemma sameSCC_refl (A : QuantAutomaton α Q) (q : Q) : A.SameSCC q q :=
  ⟨A.canReach_refl q, A.canReach_refl q⟩

lemma sameSCC_symm {A : QuantAutomaton α Q} {q₁ q₂ : Q} (h : A.SameSCC q₁ q₂) :
    A.SameSCC q₂ q₁ :=
  ⟨h.2, h.1⟩

lemma sameSCC_trans {A : QuantAutomaton α Q} {q₁ q₂ q₃ : Q}
    (h₁ : A.SameSCC q₁ q₂) (h₂ : A.SameSCC q₂ q₃) : A.SameSCC q₁ q₃ :=
  ⟨A.canReach_trans h₁.1 h₂.1, A.canReach_trans h₂.2 h₁.2⟩

end QuantAutomaton

end AutomatonDefs

section AutomatonSemantics

namespace QuantAutomaton

variable {α Q : Type*}

/-- The value `A(w)` of a `Val`-automaton `A` on word `w`, resolving nondeterminism by `sup`
(Section 2 of `arXiv:2409.03569`). -/
noncomputable def eval (A : QuantAutomaton α Q) (val : ValFunc) (w : ωSequence α) : ℝ :=
  sSup { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r }

/-- The value of an `inf`-resolving automaton on word `w` (used for `A₂` and `A₃` in Section 3). -/
noncomputable def evalInf (A : QuantAutomaton α Q) (val : ValFunc) (w : ωSequence α) : ℝ :=
  sInf { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r }

/-- Top value `⊤_A = sup_{w ∈ Σ^ω} A(w)` of `A`. -/
noncomputable def topVal (A : QuantAutomaton α Q) (val : ValFunc) : ℝ :=
  sSup (Set.range (A.eval val))

/-- Bottom value `⊥_A = inf_{w ∈ Σ^ω} A(w)` of `A`. -/
noncomputable def botVal (A : QuantAutomaton α Q) (val : ValFunc) : ℝ :=
  sInf (Set.range (A.eval val))

/-- Non-emptiness of `A` with respect to threshold `v ∈ ℚ`: `∃ w, A(w) ≥ v`. -/
def IsNonEmpty (A : QuantAutomaton α Q) (val : ValFunc) (v : ℚ) : Prop :=
  ∃ w : ωSequence α, (v : ℝ) ≤ A.eval val w

/-- Universality of `A` with respect to threshold `v ∈ ℚ`: `∀ w, A(w) ≥ v`. -/
def IsUniversal (A : QuantAutomaton α Q) (val : ValFunc) (v : ℚ) : Prop :=
  ∀ w : ωSequence α, (v : ℝ) ≤ A.eval val w

/-- Inclusion `A ⊆ B` for a common value function `val`: `∀ w, A(w) ≤ B(w)`. -/
def IsIncluded {Q₂ : Type*} (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂)
    (val : ValFunc) : Prop :=
  ∀ w : ωSequence α, A.eval val w ≤ B.eval val w

/-- Equivalence of `A` and `B`: `∀ w, A(w) = B(w)`. -/
def IsEquivalent {Q₂ : Type*} (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂)
    (val : ValFunc) : Prop :=
  ∀ w : ωSequence α, A.eval val w = B.eval val w

/-- Constant-function property: `∃ c ∈ ℝ, ∀ w, A(w) = c`. -/
def IsConstant (A : QuantAutomaton α Q) (val : ValFunc) : Prop :=
  ∃ c : ℝ, ∀ w : ωSequence α, A.eval val w = c

/-- Threshold language `L(A, v) = {w ∈ Σ^ω | A(w) ≥ v}` as a `Cslib.ωLanguage`. -/
def thresholdLang (A : QuantAutomaton α Q) (val : ValFunc) (v : ℚ) : ωLanguage α :=
  ⟨{ w : ωSequence α | (v : ℝ) ≤ A.eval val w }⟩

lemma isNonEmpty_iff {A : QuantAutomaton α Q} {val : ValFunc} {v : ℚ} :
    A.IsNonEmpty val v ↔ ∃ w : ωSequence α, (v : ℝ) ≤ A.eval val w := Iff.rfl

lemma isUniversal_iff {A : QuantAutomaton α Q} {val : ValFunc} {v : ℚ} :
    A.IsUniversal val v ↔ ∀ w : ωSequence α, (v : ℝ) ≤ A.eval val w := Iff.rfl

lemma isIncluded_iff {Q₂ : Type*} {A : QuantAutomaton α Q} {B : QuantAutomaton α Q₂}
    {val : ValFunc} :
    A.IsIncluded B val ↔ ∀ w : ωSequence α, A.eval val w ≤ B.eval val w := Iff.rfl

lemma isEquivalent_iff {Q₂ : Type*} {A : QuantAutomaton α Q} {B : QuantAutomaton α Q₂}
    {val : ValFunc} :
    A.IsEquivalent B val ↔ ∀ w : ωSequence α, A.eval val w = B.eval val w := Iff.rfl

lemma isConstant_iff {A : QuantAutomaton α Q} {val : ValFunc} :
    A.IsConstant val ↔ ∃ c : ℝ, ∀ w : ωSequence α, A.eval val w = c := Iff.rfl

lemma topVal_eq_sSup_range (A : QuantAutomaton α Q) (val : ValFunc) :
    A.topVal val = sSup (Set.range (A.eval val)) := by
  simp [topVal]

lemma botVal_eq_sInf_range (A : QuantAutomaton α Q) (val : ValFunc) :
    A.botVal val = sInf (Set.range (A.eval val)) := by
  simp [botVal]

@[simp]
lemma mem_thresholdLang (A : QuantAutomaton α Q) (val : ValFunc) (v : ℚ) (w : ωSequence α) :
    w ∈ A.thresholdLang val v ↔ (v : ℝ) ≤ A.eval val w := by
  simp [thresholdLang, ωLanguage.mem_def]

/-- Every run of a finite quantitative automaton has weights bounded in `[minWeight, maxWeight]`. -/
lemma run_seqBounded [Fintype Q] [Fintype α] [Nonempty α] (A : QuantAutomaton α Q)
    {w : ωSequence α} (ρ : A.Run w) : SeqBounded ρ.weights A.minWeight A.maxWeight :=
  seqBounded_iff.mpr fun i ↦
    ⟨A.minWeight_le_of_mem_delta (ρ.step i), A.le_maxWeight_of_mem_delta (ρ.step i)⟩

/-- Every run of `A` has weights in `A.weights`. -/
lemma run_weights_mem [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    {w : ωSequence α} (ρ : A.Run w) (i : ℕ) : ρ.weights i ∈ A.weights :=
  A.mem_weights_of_mem_delta (ρ.step i)

lemma runValues_nonempty (A : QuantAutomaton α Q) (val : ValFunc) (w : ωSequence α) :
    { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r }.Nonempty := by
  obtain ⟨ρ⟩ := A.run_nonempty w
  exact ⟨val ρ.weights, ρ, rfl⟩

lemma runValues_bddAbove [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (w : ωSequence α) :
    BddAbove { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r } := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨_, U, hU⟩ := valBounded_iff.mp hb A.minWeight A.maxWeight A.minWeight_le_maxWeight
  exact ⟨U, by rintro _ ⟨ρ, rfl⟩; exact (hU _ (A.run_seqBounded ρ)).2⟩

lemma runValues_bddBelow [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (w : ωSequence α) :
    BddBelow { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r } := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨L, _, hL⟩ := valBounded_iff.mp hb A.minWeight A.maxWeight A.minWeight_le_maxWeight
  exact ⟨L, by rintro _ ⟨ρ, rfl⟩; exact (hL _ (A.run_seqBounded ρ)).1⟩

lemma le_eval_of_run [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) {w : ωSequence α}
    (ρ : A.Run w) : val ρ.weights ≤ A.eval val w :=
  le_csSup (A.runValues_bddAbove hb w) ⟨ρ, rfl⟩

lemma eval_le_of_forall_run (A : QuantAutomaton α Q) {val : ValFunc} {w : ωSequence α} {r : ℝ}
    (h : ∀ ρ : A.Run w, val ρ.weights ≤ r) : A.eval val w ≤ r :=
  csSup_le (A.runValues_nonempty val w) (by rintro _ ⟨ρ, rfl⟩; exact h ρ)

lemma evalInf_le_of_run [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) {w : ωSequence α}
    (ρ : A.Run w) : A.evalInf val w ≤ val ρ.weights :=
  csInf_le (A.runValues_bddBelow hb w) ⟨ρ, rfl⟩

lemma le_evalInf_of_forall_run (A : QuantAutomaton α Q) {val : ValFunc} {w : ωSequence α} {r : ℝ}
    (h : ∀ ρ : A.Run w, r ≤ val ρ.weights) : r ≤ A.evalInf val w :=
  le_csInf (A.runValues_nonempty val w) (by rintro _ ⟨ρ, rfl⟩; exact h ρ)

lemma range_eval_nonempty [Nonempty α] (A : QuantAutomaton α Q) (val : ValFunc) :
    (Set.range (A.eval val)).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨A.eval val (ωSequence.const a), ωSequence.const a, rfl⟩

lemma topVal_le_of_forall_eval [Nonempty α] (A : QuantAutomaton α Q) {val : ValFunc} {r : ℝ}
    (h : ∀ w : ωSequence α, A.eval val w ≤ r) : A.topVal val ≤ r := by
  rw [topVal_eq_sSup_range]
  exact csSup_le (A.range_eval_nonempty val) (by rintro _ ⟨w, rfl⟩; exact h w)

lemma le_botVal_of_forall_eval [Nonempty α] (A : QuantAutomaton α Q) {val : ValFunc} {r : ℝ}
    (h : ∀ w : ωSequence α, r ≤ A.eval val w) : r ≤ A.botVal val := by
  rw [botVal_eq_sInf_range]
  exact le_csInf (A.range_eval_nonempty val) (by rintro _ ⟨w, rfl⟩; exact h w)

lemma range_eval_bddAbove [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    BddAbove (Set.range (A.eval val)) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨_, U, hU⟩ := valBounded_iff.mp hb A.minWeight A.maxWeight A.minWeight_le_maxWeight
  exact ⟨U, by rintro _ ⟨w, rfl⟩; exact A.eval_le_of_forall_run fun ρ ↦
    (hU _ (A.run_seqBounded ρ)).2⟩

lemma range_eval_bddBelow [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    BddBelow (Set.range (A.eval val)) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨L, _, hL⟩ := valBounded_iff.mp hb A.minWeight A.maxWeight A.minWeight_le_maxWeight
  exact ⟨L, by
    rintro _ ⟨w, rfl⟩
    obtain ⟨ρ⟩ := A.run_nonempty w
    exact (hL _ (A.run_seqBounded ρ)).1.trans (A.le_eval_of_run hb ρ)⟩

lemma eval_le_topVal [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (w : ωSequence α) :
    A.eval val w ≤ A.topVal val :=
  le_csSup (A.range_eval_bddAbove hb) ⟨w, rfl⟩

lemma botVal_le_eval [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (w : ωSequence α) :
    A.botVal val ≤ A.eval val w :=
  csInf_le (A.range_eval_bddBelow hb) ⟨w, rfl⟩

lemma botVal_le_topVal [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    A.botVal val ≤ A.topVal val := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact (A.botVal_le_eval hb (ωSequence.const a)).trans (A.eval_le_topVal hb (ωSequence.const a))

/-- On a deterministic automaton, `A.eval val w` equals `val ρ.weights` for the unique run `ρ`. -/
lemma eval_eq_of_isDeterministic {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    (val : ValFunc) {w : ωSequence α} (ρ : A.Run w) :
    A.eval val w = val ρ.weights := by
  have hset : { r : ℝ | ∃ ρ' : A.Run w, val ρ'.weights = r } = {val ρ.weights} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ρ', rfl⟩
      rw [run_subsingleton_of_isDeterministic hdet w ρ' ρ]
    · rintro rfl; exact ⟨ρ, rfl⟩
  rw [eval, hset, csSup_singleton]

/-- On `constAutomaton α c`, every run has constant weight `c`. -/
lemma eval_constAutomaton_of_const {val : ValFunc} {c : ℚ} (hc : val (fun _ ↦ c) = (c : ℝ))
    (w : ωSequence α) : (constAutomaton α c).eval val w = (c : ℝ) := by
  have hdet : (constAutomaton α c).IsDeterministic := fun _ _ ↦ by
    rw [constAutomaton_delta]; exact Finset.card_singleton _
  obtain ⟨ρ⟩ := (constAutomaton α c).run_nonempty w
  rw [eval_eq_of_isDeterministic hdet val ρ]
  have hw : ρ.weights = fun _ ↦ c := funext fun i ↦ by
    have h := ρ.step i
    rw [constAutomaton_delta, Finset.mem_singleton, Prod.mk.injEq] at h
    exact h.1
  rw [hw, hc]

lemma eval_constAutomaton_valInf (c : ℚ) (w : ωSequence α) :
    (constAutomaton α c).eval valInf w = (c : ℝ) :=
  eval_constAutomaton_of_const (valInf_const c) w

lemma eval_constAutomaton_valSup (c : ℚ) (w : ωSequence α) :
    (constAutomaton α c).eval valSup w = (c : ℝ) :=
  eval_constAutomaton_of_const (valSup_const c) w

lemma eval_constAutomaton_valLimInf (c : ℚ) (w : ωSequence α) :
    (constAutomaton α c).eval valLimInf w = (c : ℝ) :=
  eval_constAutomaton_of_const (valLimInf_const c) w

lemma eval_constAutomaton_valLimSup (c : ℚ) (w : ωSequence α) :
    (constAutomaton α c).eval valLimSup w = (c : ℝ) :=
  eval_constAutomaton_of_const (valLimSup_const c) w

/-- For any value function whose run values lie in `A.weights` (`Inf`, `Sup`, `LimInf`, `LimSup`),
`A.eval val w` is attained by an actual run and equals some weight in `A.weights`. -/
lemma eval_attained_of_val_mem_weights [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (val : ValFunc)
    (hmem : ∀ (w : ωSequence α) (ρ : A.Run w), ∃ x ∈ A.weights, val ρ.weights = (x : ℝ))
    (w : ωSequence α) :
    ∃ (ρ : A.Run w) (x : ℚ), x ∈ A.weights ∧ val ρ.weights = (x : ℝ) ∧ A.eval val w = (x : ℝ) := by
  classical
  let T : Finset ℚ := A.weights.filter fun q ↦ ∃ ρ : A.Run w, val ρ.weights = (q : ℝ)
  obtain ⟨ρ₀⟩ := A.run_nonempty w
  obtain ⟨x₀, hx₀W, hx₀eq⟩ := hmem w ρ₀
  have hTne : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀W, ρ₀, hx₀eq⟩⟩
  let x : ℚ := T.max' hTne
  have hxT : x ∈ T := Finset.max'_mem T hTne
  obtain ⟨hxW, ρ, hρeq⟩ := Finset.mem_filter.mp hxT
  refine ⟨ρ, x, hxW, hρeq, le_antisymm ?_ ?_⟩
  · refine A.eval_le_of_forall_run fun ρ' ↦ ?_
    obtain ⟨y, hyW, hyeq⟩ := hmem w ρ'
    rw [hyeq]
    exact Rat.cast_le.mpr (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hyW, ρ', hyeq⟩))
  · have hbdd : BddAbove { r : ℝ | ∃ ρ' : A.Run w, val ρ'.weights = r } := by
      refine ⟨(x : ℝ), ?_⟩
      rintro _ ⟨ρ', rfl⟩
      obtain ⟨y, hyW, hyeq⟩ := hmem w ρ'
      rw [hyeq]
      exact Rat.cast_le.mpr (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hyW, ρ', hyeq⟩))
    exact le_csSup hbdd ⟨ρ, hρeq⟩

lemma valInf_run_mem_weights [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    (w : ωSequence α) (ρ : A.Run w) : ∃ x ∈ A.weights, valInf ρ.weights = (x : ℝ) :=
  valInf_mem_of_finite_range (A.run_weights_mem ρ)

lemma valSup_run_mem_weights [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    (w : ωSequence α) (ρ : A.Run w) : ∃ x ∈ A.weights, valSup ρ.weights = (x : ℝ) :=
  valSup_mem_of_finite_range (A.run_weights_mem ρ)

lemma valLimInf_run_mem_weights [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    (w : ωSequence α) (ρ : A.Run w) : ∃ x ∈ A.weights, valLimInf ρ.weights = (x : ℝ) := by
  obtain ⟨x, hx, hval, _, _⟩ := valLimInf_mem_and_iff_of_finite_range (A.run_weights_mem ρ)
  exact ⟨x, hx, hval⟩

lemma valLimSup_run_mem_weights [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    (w : ωSequence α) (ρ : A.Run w) : ∃ x ∈ A.weights, valLimSup ρ.weights = (x : ℝ) := by
  obtain ⟨x, hx, hval, _, _⟩ := valLimSup_mem_and_iff_of_finite_range (A.run_weights_mem ρ)
  exact ⟨x, hx, hval⟩

/-- Shifting weights by `c` shifts `eval` by `c` whenever `val` is shift-equivariant on bounded
sequences. -/
lemma eval_shiftWeights [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (c : ℚ)
    (hshift : ∀ v : ℕ → ℚ, SeqBounded v A.minWeight A.maxWeight →
      val (fun i ↦ v i + c) = val v + (c : ℝ)) (w : ωSequence α) :
    (A.shiftWeights c).eval val w = A.eval val w + (c : ℝ) := by
  have hset : { r : ℝ | ∃ ρ : (A.shiftWeights c).Run w, val ρ.weights = r } =
      (· + (c : ℝ)) '' { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨ρ, rfl⟩
      have hstep : ∀ i, ∃ x, (x, ρ.states (i + 1)) ∈ A.delta (ρ.states i) (w i) ∧
          x + c = ρ.weights i := fun i ↦ (mem_mapWeights_delta A (· + c)).mp (ρ.step i)
      let ρ' : A.Run w := {
        states := ρ.states
        weights := fun i ↦ (hstep i).choose
        start := by simpa [shiftWeights] using ρ.start
        step := fun i ↦ (hstep i).choose_spec.1
      }
      have hw : ρ.weights = fun i ↦ ρ'.weights i + c := funext fun i ↦
        (hstep i).choose_spec.2.symm
      exact ⟨val ρ'.weights, ⟨ρ', rfl⟩, by rw [hw, hshift _ (A.run_seqBounded ρ')]⟩
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      let ρ' : (A.shiftWeights c).Run w := {
        states := ρ.states
        weights := fun i ↦ ρ.weights i + c
        start := by simpa [shiftWeights] using ρ.start
        step := fun i ↦ (mem_mapWeights_delta A (· + c)).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
      }
      exact ⟨ρ', hshift _ (A.run_seqBounded ρ)⟩
  rw [eval, eval, hset]
  exact ((OrderIso.addRight (c : ℝ)).map_csSup' (A.runValues_nonempty val w)
    (A.runValues_bddAbove hb w)).symm

/-- Negating weights converts `sup`-resolving `eval` into `- evalInf` with the dual value
function (step `A₂(w) = -A₁(w)` of Section 3). -/
lemma evalInf_negWeights [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {val valDual : ValFunc} (hb : ValBounded val)
    (hdual : ∀ v : ℕ → ℚ, SeqBounded v A.minWeight A.maxWeight →
      valDual (fun i ↦ -v i) = -val v) (w : ωSequence α) :
    (A.negWeights).evalInf valDual w = -A.eval val w := by
  have hset : { r : ℝ | ∃ ρ : A.negWeights.Run w, valDual ρ.weights = r } =
      Neg.neg '' { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨ρ, rfl⟩
      have hstep : ∀ i, ∃ x, (x, ρ.states (i + 1)) ∈ A.delta (ρ.states i) (w i) ∧
          -x = ρ.weights i := fun i ↦ (mem_mapWeights_delta A (- ·)).mp (ρ.step i)
      let ρ' : A.Run w := {
        states := ρ.states
        weights := fun i ↦ (hstep i).choose
        start := by simpa [negWeights] using ρ.start
        step := fun i ↦ (hstep i).choose_spec.1
      }
      have hw : ρ.weights = fun i ↦ -ρ'.weights i := funext fun i ↦
        (hstep i).choose_spec.2.symm
      exact ⟨val ρ'.weights, ⟨ρ', rfl⟩, by rw [hw, hdual _ (A.run_seqBounded ρ')]⟩
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      let ρ' : A.negWeights.Run w := {
        states := ρ.states
        weights := fun i ↦ -ρ.weights i
        start := by simpa [negWeights] using ρ.start
        step := fun i ↦ (mem_mapWeights_delta A (- ·)).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
      }
      exact ⟨ρ', hdual _ (A.run_seqBounded ρ)⟩
  rw [evalInf, eval, hset]
  have hne := A.runValues_nonempty val w
  have hbd := A.runValues_bddAbove hb w
  have hbd' : BddBelow (Neg.neg '' { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r }) := by
    obtain ⟨U, hU⟩ := hbd
    exact ⟨-U, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hU hy)⟩
  apply le_antisymm
  · rw [le_neg]
    refine csSup_le hne ?_
    rintro y hy
    have := csInf_le hbd' ⟨y, hy, rfl⟩
    linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (le_csSup hbd hy)

/-- Symmetric version: negating weights converts `inf`-resolving `evalInf` into `- eval` with the
dual value function (step `B(w) = -A₃(w)` of Section 3). -/
lemma eval_negWeights_eq_neg_evalInf [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {val valDual : ValFunc} (hb : ValBounded val)
    (hdual : ∀ v : ℕ → ℚ, SeqBounded v A.minWeight A.maxWeight →
      valDual (fun i ↦ -v i) = -val v) (w : ωSequence α) :
    (A.negWeights).eval valDual w = -A.evalInf val w := by
  have hset : { r : ℝ | ∃ ρ : A.negWeights.Run w, valDual ρ.weights = r } =
      Neg.neg '' { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨ρ, rfl⟩
      have hstep : ∀ i, ∃ x, (x, ρ.states (i + 1)) ∈ A.delta (ρ.states i) (w i) ∧
          -x = ρ.weights i := fun i ↦ (mem_mapWeights_delta A (- ·)).mp (ρ.step i)
      let ρ' : A.Run w := {
        states := ρ.states
        weights := fun i ↦ (hstep i).choose
        start := by simpa [negWeights] using ρ.start
        step := fun i ↦ (hstep i).choose_spec.1
      }
      have hw : ρ.weights = fun i ↦ -ρ'.weights i := funext fun i ↦
        (hstep i).choose_spec.2.symm
      exact ⟨val ρ'.weights, ⟨ρ', rfl⟩, by rw [hw, hdual _ (A.run_seqBounded ρ')]⟩
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      let ρ' : A.negWeights.Run w := {
        states := ρ.states
        weights := fun i ↦ -ρ.weights i
        start := by simpa [negWeights] using ρ.start
        step := fun i ↦ (mem_mapWeights_delta A (- ·)).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
      }
      exact ⟨ρ', hdual _ (A.run_seqBounded ρ)⟩
  rw [eval, evalInf, hset]
  have hne := A.runValues_nonempty val w
  have hbd := A.runValues_bddBelow hb w
  have hbd' : BddAbove (Neg.neg '' { r : ℝ | ∃ ρ : A.Run w, val ρ.weights = r }) := by
    obtain ⟨L, hL⟩ := hbd
    exact ⟨-L, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hL hy)⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (csInf_le hbd hy)
  · rw [neg_le]
    refine le_csInf hne ?_
    rintro y hy
    have := le_csSup hbd' ⟨y, hy, rfl⟩
    linarith

end QuantAutomaton

end AutomatonSemantics

end Papers.arxiv_2409_03569
