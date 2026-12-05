module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Bit-Bounded Massively Parallel Computation (MPC) Model

This module formalizes the deterministic Massively Parallel Computation (MPC) model of
Section 1.1 (`main.tex:162-170`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge
Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`).

## Main definitions

- `MPCProtocol m W`: a deterministic `m`-machine synchronous message-passing protocol over word
  type `W` (for combinatorial problems `W = Fin (2 ^ w)` with `w = O(log n)` bits per word; for
  comparison-based sequence problems over an arbitrary linear order `α`, `W = α ⊕ Fin (2 ^ w)`).
- `deliver`, `MPCProtocol.stepRound`, `MPCProtocol.run`: synchronous round execution where each
  machine's next-round local memory consists exclusively of the messages addressed to it.
- `MPCProtocol.RespectsSpace`: strict per-machine input, send, and receive memory cap `≤ s` words
  in every round `0 ≤ r ≤ R`.
- `MPCProtocol.localStep`, `MPCProtocol.route`, `MPCProtocol.seq`, `MPCProtocol.padRounds`,
  `MPCProtocol.liftLeft`, `MPCProtocol.batchParallel`: compositional protocol combinators.
- `MPCProtocol.compileFixed`: exact fixed-width `K`-word compiler lowering any structured message
  protocol `MPCProtocol m Msg` to `MPCProtocol m W` with identical machine count `m`, identical
  round count `R`, and space `K * s`.
- `distArray`: canonical block-partitioned input/output layout distributing `f : Fin n → X` across
  `m` machines with at most `b` elements per machine (`n ≤ m * b`).

## Main results

- `MPCProtocol.run_seq`, `MPCProtocol.respectsSpace_seq`: sequential composition soundness.
- `MPCProtocol.run_liftLeft`, `MPCProtocol.respectsSpace_liftLeft`: state-preserving subroutine
  invocation on sum types `A ⊕ B`.
- `MPCProtocol.run_batchParallel`, `MPCProtocol.respectsSpace_batchParallel`: parallel execution
  of `H` independent protocols on disjoint machine slices.
- `MPCProtocol.compileFixed_run`, `MPCProtocol.compileFixed_respectsSpace`: soundness of fixed-
  width word compilation into `Fin (2 ^ w)` machine words.
- `distArray_length_le`, `distArray_flatMap_eq`, `distArray_inj`: properties of canonical
  block-partitioned layouts.
-/

public section

namespace Papers.arxiv_2404_13486

section CoreModel

/-- A deterministic `m`-machine synchronous MPC protocol over word alphabet `W`
(`main.tex:165-169`). In round `r`, machine `u` inspects only its local memory `mem : List W` and
outputs a list of `(destination, word)` messages for round `r + 1`. -/
structure MPCProtocol (m : ℕ) (W : Type*) where
  /-- Round transition function: `step r u mem` is the list of `(dest, word)` messages sent by
  machine `u` in round `r` given local memory `mem`. -/
  step : ℕ → Fin m → List W → List (Fin m × W)

/-- Synchronous message delivery: collects all words addressed to machine `v` across all senders
`u : Fin m` in deterministic machine-index order. -/
def deliver {m : ℕ} {W : Type*} (msgs : Fin m → List (Fin m × W)) (v : Fin m) : List W :=
  (List.finRange m).flatMap fun u ↦
    (msgs u).filterMap fun p ↦ if p.1 = v then some p.2 else none

/-- Explicit flatMap formula for `deliver`. -/
theorem deliver_eq_flatMap {m : ℕ} {W : Type*} (msgs : Fin m → List (Fin m × W)) (v : Fin m) :
    deliver msgs v =
      (List.finRange m).flatMap fun u ↦
        (msgs u).filterMap fun p ↦ if p.1 = v then some p.2 else none := by rfl

/-- One synchronous round of `P` at round index `r`. -/
def MPCProtocol.stepRound {m : ℕ} {W : Type*} (P : MPCProtocol m W) (r : ℕ)
    (state : Fin m → List W) : Fin m → List W :=
  deliver fun u ↦ P.step r u (state u)

/-- Explicit evaluation of one synchronous round of `P`. -/
theorem MPCProtocol.stepRound_apply {m : ℕ} {W : Type*} (P : MPCProtocol m W) (r : ℕ)
    (state : Fin m → List W) (v : Fin m) :
    P.stepRound r state v = deliver (fun u ↦ P.step r u (state u)) v := by rfl

/-- Execute `P` for `R` synchronous rounds starting from initial machine memories `init`. -/
def MPCProtocol.run {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) : ℕ → Fin m → List W
  | 0 => init
  | r + 1 => P.stepRound r (P.run init r)

/-- Equation lemma for `MPCProtocol.run` at round `0`. -/
@[simp]
theorem MPCProtocol.run_zero {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) : P.run init 0 = init := by rfl

/-- Equation lemma for `MPCProtocol.run` at round `r + 1`. -/
@[simp]
theorem MPCProtocol.run_succ {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) (r : ℕ) :
    P.run init (r + 1) = P.stepRound r (P.run init r) := by rfl

/-- Space-bounded execution predicate (`main.tex:167`): every machine starts with at most `s` words,
sends at most `s` words in each round `r < R`, and holds/receives at most `s` words after every
round `r ≤ R`. -/
def MPCProtocol.RespectsSpace {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) (R s : ℕ) : Prop :=
  (∀ u : Fin m, (init u).length ≤ s) ∧
  (∀ r < R, ∀ u : Fin m, (P.step r u (P.run init r u)).length ≤ s) ∧
  (∀ r ≤ R, ∀ u : Fin m, (P.run init r u).length ≤ s)

/-- Defining characterization of `MPCProtocol.RespectsSpace`. -/
theorem MPCProtocol.respectsSpace_iff {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) (R s : ℕ) :
    P.RespectsSpace init R s ↔
      (∀ u : Fin m, (init u).length ≤ s) ∧
      (∀ r < R, ∀ u : Fin m, (P.step r u (P.run init r u)).length ≤ s) ∧
      (∀ r ≤ R, ∀ u : Fin m, (P.run init r u).length ≤ s) := by
  rfl

/-- Monotonicity of `RespectsSpace` in the space budget `s`. -/
theorem MPCProtocol.RespectsSpace.mono {m : ℕ} {W : Type*} {P : MPCProtocol m W}
    {init : Fin m → List W} {R s₁ s₂ : ℕ} (h : P.RespectsSpace init R s₁) (hle : s₁ ≤ s₂) :
    P.RespectsSpace init R s₂ :=
  ⟨fun u ↦ le_trans (h.1 u) hle, fun r hr u ↦ le_trans (h.2.1 r hr u) hle,
   fun r hr u ↦ le_trans (h.2.2 r hr u) hle⟩

/-- Membership characterization of `deliver`. -/
theorem mem_deliver_iff {m : ℕ} {W : Type*} (msgs : Fin m → List (Fin m × W)) (v : Fin m) (w : W) :
    w ∈ deliver msgs v ↔ ∃ u : Fin m, (v, w) ∈ msgs u := by
  unfold deliver
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨u, ⟨dest, val⟩, hmem, hif⟩
    split_ifs at hif with hEq
    simp only [Option.some.injEq] at hif
    subst hEq; subst hif
    exact ⟨u, hmem⟩
  · rintro ⟨u, hmem⟩
    exact ⟨u, (v, w), hmem, by simp⟩

/-- Exact length formula for `deliver` as a sum over all senders. -/
theorem deliver_length_eq_sum {m : ℕ} {W : Type*} (msgs : Fin m → List (Fin m × W)) (v : Fin m) :
    (deliver msgs v).length =
      ∑ u : Fin m, ((msgs u).filterMap fun p ↦ if p.1 = v then some p.2 else none).length := by
  unfold deliver
  rw [List.length_flatMap]
  have hsum : ∀ (l : List (Fin m)) (f : Fin m → ℕ), (l.map f).sum = ∑ u ∈ l.toFinset,
      l.count u * f u := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases ha : a ∈ t
      · have hto : (a :: t).toFinset = t.toFinset := by
          ext x; simp [List.mem_toFinset, ha]
        rw [hto]
        have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        have hrest : ∀ x ∈ t.toFinset.erase a,
            (a :: t).count x * f x = t.count x * f x := by
          intro x hx
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          rw [List.count_cons, beq_eq_false_iff_ne.mpr (Ne.symm hne)]
          simp
        rw [Finset.sum_congr rfl hrest, List.count_cons_self]
        ring
      · have hnot : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
        rw [List.toFinset_cons, Finset.sum_insert hnot]
        have hrest : ∀ x ∈ t.toFinset, (a :: t).count x * f x = t.count x * f x := by
          intro x hx
          have hne : a ≠ x := fun h ↦ hnot (h ▸ hx)
          rw [List.count_cons, beq_eq_false_iff_ne.mpr hne]
          simp
        rw [Finset.sum_congr rfl hrest, List.count_cons_self, List.count_eq_zero.mpr ha]
        simp
  rw [hsum]
  have hto : (List.finRange m).toFinset = Finset.univ := by
    ext x; simp
  rw [hto]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  rw [List.Nodup.count hnd]
  simp

/-- Self-delivery lemma: when every machine sends messages only to itself, `deliver` returns each
machine's own payload list verbatim. -/
theorem deliver_self {m : ℕ} {W : Type*} (f : Fin m → List W) (v : Fin m) :
    deliver (fun u ↦ (f u).map fun w ↦ (u, w)) v = f v := by
  unfold deliver
  have hpiece : ∀ u : Fin m,
      (((f u).map fun w ↦ (u, w)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      if u = v then f v else [] := by
    intro u
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      induction f u with
      | nil => rfl
      | cons a t ih => simp [ih]
    · simp only [huv, ↓reduceIte]
      induction f u with
      | nil => rfl
      | cons a t ih => simp [huv, ih]
  simp_rw [hpiece]
  have hflat : ∀ (l : List (Fin m)), l.Nodup → v ∈ l →
      (l.flatMap fun u ↦ if u = v then f v else []) = f v := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      by_cases hav : a = v
      · subst hav
        simp only [↓reduceIte]
        have hnil : (t.flatMap fun u ↦ if u = a then f a else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro u hu
          have hne : u ≠ a := fun h ↦ hnd.1 (h ▸ hu)
          simp [hne]
        rw [hnil, List.append_nil]
      · simp only [hav, ↓reduceIte, List.nil_append]
        have hv : v ∈ t := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl hav
          · exact ht
        exact ih hnd.2 hv
  exact hflat (List.finRange m) (List.nodup_finRange m) (List.mem_finRange v)

/-- `deliver` commutes with expanding every message into a block of words addressed to the same
destination. -/
theorem deliver_flatMap {m : ℕ} {A B : Type*} (msgs : Fin m → List (Fin m × A))
    (g : A → List B) (v : Fin m) :
    deliver (fun u ↦ (msgs u).flatMap fun p ↦ (g p.2).map fun b ↦ (p.1, b)) v =
      (deliver msgs v).flatMap g := by
  have haux : ∀ L : List (Fin m × A),
      ((L.flatMap fun p ↦ (g p.2).map fun b ↦ (p.1, b)).filterMap
        fun q ↦ if q.1 = v then some q.2 else none) =
      (L.filterMap fun p ↦ if p.1 = v then some p.2 else none).flatMap g := by
    intro L
    induction L with
    | nil => rfl
    | cons p t ih =>
      simp only [List.flatMap_cons, List.filterMap_append, List.filterMap_cons]
      by_cases hp : p.1 = v
      · simp only [hp, ↓reduceIte, List.flatMap_cons, ih]
        congr 1
        generalize g p.2 = ys
        induction ys with
        | nil => rfl
        | cons b bs ihb => simp [ihb]
      · simp only [hp, ↓reduceIte, ih]
        have hnil : (((g p.2).map fun b ↦ (p.1, b)).filterMap
            fun q ↦ if q.1 = v then some q.2 else none) = [] := by
          generalize g p.2 = ys
          induction ys with
          | nil => rfl
          | cons b bs ihb => simp [hp, ihb]
        rw [hnil, List.nil_append]
  unfold deliver
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun u _ ↦ haux (msgs u)

end CoreModel

section Combinators

/-- 1-round local computation protocol: each machine `u` transforms its local memory via `f u` and
retains the result on itself. -/
def MPCProtocol.localStep {m : ℕ} {W : Type*} (f : Fin m → List W → List W) : MPCProtocol m W where
  step _ u mem := (f u mem).map fun w ↦ (u, w)

/-- Result of executing `localStep f` for 1 round. -/
@[simp]
theorem MPCProtocol.run_localStep {m : ℕ} {W : Type*} (f : Fin m → List W → List W)
    (init : Fin m → List W) (u : Fin m) :
    (MPCProtocol.localStep f).run init 1 u = f u (init u) := by
  simp only [run_succ, run_zero, stepRound, localStep]
  exact deliver_self (fun v ↦ f v (init v)) u

/-- Space bound for `localStep f`. -/
theorem MPCProtocol.respectsSpace_localStep {m : ℕ} {W : Type*} (f : Fin m → List W → List W)
    (init : Fin m → List W) (s : ℕ)
    (hinit : ∀ u, (init u).length ≤ s) (hf : ∀ u, (f u (init u)).length ≤ s) :
    (MPCProtocol.localStep f).RespectsSpace init 1 s := by
  refine ⟨hinit, ?_, ?_⟩
  · intro r hr u
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [run_zero, localStep, List.length_map]
    exact hf u
  · intro r hr u
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · exact hinit u
    · rw [run_localStep]; exact hf u

/-- 1-round message routing protocol: each machine `u` emits `f u mem`. -/
def MPCProtocol.route {m : ℕ} {W : Type*} (f : Fin m → List W → List (Fin m × W)) :
    MPCProtocol m W where
  step _ u mem := f u mem

/-- Result of executing `route f` for 1 round. -/
@[simp]
theorem MPCProtocol.run_route {m : ℕ} {W : Type*} (f : Fin m → List W → List (Fin m × W))
    (init : Fin m → List W) (v : Fin m) :
    (MPCProtocol.route f).run init 1 v = deliver (fun u ↦ f u (init u)) v := by
  rfl

/-- Space bound for `route f`. -/
theorem MPCProtocol.respectsSpace_route {m : ℕ} {W : Type*}
    (f : Fin m → List W → List (Fin m × W)) (init : Fin m → List W) (s : ℕ)
    (hinit : ∀ u, (init u).length ≤ s)
    (hsend : ∀ u, (f u (init u)).length ≤ s)
    (hrecv : ∀ v, (deliver (fun u ↦ f u (init u)) v).length ≤ s) :
    (MPCProtocol.route f).RespectsSpace init 1 s := by
  refine ⟨hinit, ?_, ?_⟩
  · intro r hr u
    have hr0 : r = 0 := by omega
    subst hr0
    exact hsend u
  · intro r hr u
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · exact hinit u
    · exact hrecv u

/-- Sequential composition: run `P₁` for rounds `0 .. R₁ - 1`, then run `P₂` starting from round
`R₁`. -/
def MPCProtocol.seq {m : ℕ} {W : Type*} (P₁ : MPCProtocol m W) (R₁ : ℕ)
    (P₂ : MPCProtocol m W) : MPCProtocol m W where
  step r u mem := if r < R₁ then P₁.step r u mem else P₂.step (r - R₁) u mem

/-- Prefix execution of `P₁.seq R₁ P₂` agrees with `P₁` for all `r ≤ R₁`. -/
theorem MPCProtocol.run_seq_le {m : ℕ} {W : Type*} (P₁ : MPCProtocol m W) (R₁ : ℕ)
    (P₂ : MPCProtocol m W) (init : Fin m → List W) {r : ℕ} (hr : r ≤ R₁) :
    (P₁.seq R₁ P₂).run init r = P₁.run init r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hlt : k < R₁ := by omega
    rw [run_succ, run_succ, stepRound, stepRound, ih (by omega)]
    simp only [seq, hlt, ↓reduceIte]

/-- Full execution of `P₁.seq R₁ P₂` for `R₁ + R₂` rounds equals running `P₂` after `P₁`. -/
theorem MPCProtocol.run_seq {m : ℕ} {W : Type*} (P₁ : MPCProtocol m W) (R₁ : ℕ)
    (P₂ : MPCProtocol m W) (init : Fin m → List W) (R₂ : ℕ) :
    (P₁.seq R₁ P₂).run init (R₁ + R₂) = P₂.run (P₁.run init R₁) R₂ := by
  induction R₂ with
  | zero => simpa using run_seq_le P₁ R₁ P₂ init le_rfl
  | succ k ih =>
    have hge : ¬ (R₁ + k < R₁) := by omega
    have hsub : R₁ + k - R₁ = k := Nat.add_sub_cancel_left R₁ k
    change (P₁.seq R₁ P₂).stepRound (R₁ + k) ((P₁.seq R₁ P₂).run init (R₁ + k)) =
      P₂.stepRound k (P₂.run (P₁.run init R₁) k)
    rw [ih]
    simp only [stepRound, seq, hge, ↓reduceIte, hsub]

/-- Sequential composition preserves `RespectsSpace`. -/
theorem MPCProtocol.respectsSpace_seq {m : ℕ} {W : Type*} {P₁ P₂ : MPCProtocol m W}
    {init : Fin m → List W} {R₁ R₂ s : ℕ}
    (h₁ : P₁.RespectsSpace init R₁ s)
    (h₂ : P₂.RespectsSpace (P₁.run init R₁) R₂ s) :
    (P₁.seq R₁ P₂).RespectsSpace init (R₁ + R₂) s := by
  refine ⟨h₁.1, ?_, ?_⟩
  · intro r hr u
    by_cases hlt : r < R₁
    · rw [run_seq_le P₁ R₁ P₂ init (le_of_lt hlt)]
      simp only [seq, hlt, ↓reduceIte]
      exact h₁.2.1 r hlt u
    · have hge : R₁ ≤ r := le_of_not_gt hlt
      have hEq : r = R₁ + (r - R₁) := (Nat.add_sub_of_le hge).symm
      rw [hEq, run_seq]
      have hnot : ¬ (R₁ + (r - R₁) < R₁) := by omega
      simp only [seq, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      exact h₂.2.1 (r - R₁) (by omega) u
  · intro r hr u
    by_cases hle : r ≤ R₁
    · rw [run_seq_le P₁ R₁ P₂ init hle]
      exact h₁.2.2 r hle u
    · have hge : R₁ ≤ r := le_of_not_ge hle
      have hEq : r = R₁ + (r - R₁) := (Nat.add_sub_of_le hge).symm
      rw [hEq, run_seq]
      exact h₂.2.2 (r - R₁) (by omega) u

/-- Idle protocol: every machine retains its own memory verbatim in every round. -/
def MPCProtocol.idle (m : ℕ) (W : Type*) : MPCProtocol m W where
  step _ u mem := mem.map fun w ↦ (u, w)

/-- Executing `idle` for any number of rounds leaves the state unchanged. -/
@[simp]
theorem MPCProtocol.run_idle {m : ℕ} {W : Type*} (init : Fin m → List W) (R : ℕ) :
    (MPCProtocol.idle m W).run init R = init := by
  induction R with
  | zero => rfl
  | succ r ih =>
    funext u
    rw [run_succ, stepRound, ih]
    exact deliver_self init u

/-- `idle` respects space `s` whenever initial memories are `≤ s`. -/
theorem MPCProtocol.respectsSpace_idle {m : ℕ} {W : Type*} (init : Fin m → List W) (R s : ℕ)
    (hinit : ∀ u, (init u).length ≤ s) :
    (MPCProtocol.idle m W).RespectsSpace init R s := by
  refine ⟨hinit, fun r _ u ↦ ?_, fun r _ u ↦ ?_⟩
  · rw [run_idle]; simp only [idle, List.length_map]; exact hinit u
  · rw [run_idle]; exact hinit u

/-- Pad protocol `P` (of length `R`) with idle rounds so it can run for any `R' ≥ R` rounds with
identical final state. -/
def MPCProtocol.padRounds {m : ℕ} {W : Type*} (P : MPCProtocol m W) (R : ℕ) : MPCProtocol m W :=
  P.seq R (MPCProtocol.idle m W)

/-- Equation lemma for `MPCProtocol.padRounds`. -/
theorem MPCProtocol.padRounds_eq {m : ℕ} {W : Type*} (P : MPCProtocol m W) (R : ℕ) :
    P.padRounds R = P.seq R (MPCProtocol.idle m W) := by rfl

/-- Running `padRounds P R` for `R' ≥ R` rounds yields `P.run init R`. -/
theorem MPCProtocol.run_padRounds {m : ℕ} {W : Type*} (P : MPCProtocol m W)
    (init : Fin m → List W) {R R' : ℕ} (h : R ≤ R') :
    (P.padRounds R).run init R' = P.run init R := by
  have hEq : R' = R + (R' - R) := (Nat.add_sub_of_le h).symm
  rw [hEq, padRounds, run_seq, run_idle]

/-- `padRounds` preserves `RespectsSpace`. -/
theorem MPCProtocol.respectsSpace_padRounds {m : ℕ} {W : Type*} {P : MPCProtocol m W}
    {init : Fin m → List W} {R R' s : ℕ} (hP : P.RespectsSpace init R s) (h : R ≤ R') :
    (P.padRounds R).RespectsSpace init R' s := by
  have hEq : R' = R + (R' - R) := (Nat.add_sub_of_le h).symm
  rw [hEq]
  exact respectsSpace_seq hP (respectsSpace_idle _ _ _ (hP.2.2 R le_rfl))

/-- Extract the left components of a `List (A ⊕ B)`. -/
def leftItems {A B : Type*} (l : List (A ⊕ B)) : List A :=
  l.filterMap fun x ↦ match x with | Sum.inl a => some a | Sum.inr _ => none

/-- Extract the right components of a `List (A ⊕ B)`. -/
def rightItems {A B : Type*} (l : List (A ⊕ B)) : List B :=
  l.filterMap fun x ↦ match x with | Sum.inl _ => none | Sum.inr b => some b

/-- `leftItems` of the empty list is empty. -/
@[simp]
theorem leftItems_nil {A B : Type*} : leftItems (A := A) (B := B) [] = [] := by rfl

/-- `leftItems` keeps a `Sum.inl` head element. -/
@[simp]
theorem leftItems_cons_inl {A B : Type*} (a : A) (l : List (A ⊕ B)) :
    leftItems (Sum.inl a :: l) = a :: leftItems l := by rfl

/-- `leftItems` drops a `Sum.inr` head element. -/
@[simp]
theorem leftItems_cons_inr {A B : Type*} (b : B) (l : List (A ⊕ B)) :
    leftItems (Sum.inr b :: l) = leftItems l := by rfl

/-- `rightItems` of the empty list is empty. -/
@[simp]
theorem rightItems_nil {A B : Type*} : rightItems (A := A) (B := B) [] = [] := by rfl

/-- `rightItems` drops a `Sum.inl` head element. -/
@[simp]
theorem rightItems_cons_inl {A B : Type*} (a : A) (l : List (A ⊕ B)) :
    rightItems (Sum.inl a :: l) = rightItems l := by rfl

/-- `rightItems` keeps a `Sum.inr` head element. -/
@[simp]
theorem rightItems_cons_inr {A B : Type*} (b : B) (l : List (A ⊕ B)) :
    rightItems (Sum.inr b :: l) = b :: rightItems l := by rfl

/-- `leftItems` commutes with `List.flatMap`. -/
theorem leftItems_flatMap {α A B : Type*} (l : List α) (f : α → List (A ⊕ B)) :
    leftItems (l.flatMap f) = l.flatMap fun x ↦ leftItems (f x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [leftItems, List.flatMap_cons, List.filterMap_append] at ih ⊢; rw [ih]

/-- `rightItems` commutes with `List.flatMap`. -/
theorem rightItems_flatMap {α A B : Type*} (l : List α) (f : α → List (A ⊕ B)) :
    rightItems (l.flatMap f) = l.flatMap fun x ↦ rightItems (f x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [rightItems, List.flatMap_cons, List.filterMap_append] at ih ⊢; rw [ih]

/-- `leftItems l = []` iff `l` contains no `Sum.inl` elements. -/
theorem leftItems_eq_nil_iff {A B : Type*} (l : List (A ⊕ B)) :
    leftItems l = [] ↔ ∀ x ∈ l, ∀ a, x ≠ Sum.inl a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | inl a => simp
    | inr b => simp [ih]

/-- `rightItems l = []` iff `l` contains no `Sum.inr` elements. -/
theorem rightItems_eq_nil_iff {A B : Type*} (l : List (A ⊕ B)) :
    rightItems l = [] ↔ ∀ x ∈ l, ∀ b, x ≠ Sum.inr b := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | inl a => simp [ih]
    | inr b => simp

@[simp]
theorem leftItems_map_inl {A B : Type*} (l : List A) :
    leftItems (B := B) (l.map Sum.inl) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [leftItems]

@[simp]
theorem leftItems_map_inr {A B : Type*} (l : List B) :
    leftItems (A := A) (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [leftItems]

@[simp]
theorem rightItems_map_inl {A B : Type*} (l : List A) :
    rightItems (B := B) (l.map Sum.inl) = [] := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [rightItems]

@[simp]
theorem rightItems_map_inr {A B : Type*} (l : List B) :
    rightItems (A := A) (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [rightItems]

theorem leftItems_append {A B : Type*} (l₁ l₂ : List (A ⊕ B)) :
    leftItems (l₁ ++ l₂) = leftItems l₁ ++ leftItems l₂ := by
  simp [leftItems]

theorem rightItems_append {A B : Type*} (l₁ l₂ : List (A ⊕ B)) :
    rightItems (l₁ ++ l₂) = rightItems l₁ ++ rightItems l₂ := by
  simp [rightItems]

theorem length_eq_leftItems_add_rightItems {A B : Type*} (l : List (A ⊕ B)) :
    l.length = (leftItems l).length + (rightItems l).length := by
  induction l with
  | nil => simp [leftItems, rightItems]
  | cons x t ih =>
    cases x <;> simp [leftItems, rightItems] at ih ⊢ <;> omega

/-- Lift a protocol `P : MPCProtocol m A` to `MPCProtocol m (A ⊕ B)` so that `P` executes on the
`Sum.inl` items while every machine's `Sum.inr` items persist untouched across all rounds. -/
def MPCProtocol.liftLeft {m : ℕ} {A B : Type*} (P : MPCProtocol m A) : MPCProtocol m (A ⊕ B) where
  step r u mem :=
    (P.step r u (leftItems mem)).map (fun p ↦ (p.1, Sum.inl p.2)) ++
    (rightItems mem).map (fun b ↦ (u, Sum.inr b))

private lemma deliver_append {m : ℕ} {W : Type*}
    (f g : Fin m → List (Fin m × W)) (v : Fin m) :
    leftItems (B := Unit) ((deliver (fun u ↦ f u ++ g u) v).map Sum.inl) =
      deliver (fun u ↦ f u ++ g u) v := leftItems_map_inl _

private lemma deliver_liftLeft_split {m : ℕ} {A B : Type*}
    (msgsA : Fin m → List (Fin m × A)) (keepB : Fin m → List B) (v : Fin m) :
    leftItems (deliver (fun u ↦
      (msgsA u).map (fun p ↦ (p.1, Sum.inl p.2)) ++
      (keepB u).map (fun b ↦ (u, Sum.inr b))) v) = deliver msgsA v ∧
    rightItems (deliver (fun u ↦
      (msgsA u).map (fun p ↦ (p.1, Sum.inl p.2)) ++
      (keepB u).map (fun b ↦ (u, Sum.inr b))) v) = keepB v := by
  have hfilter_left : ∀ l : List (Fin m × A),
      leftItems (B := B) ((l.map fun p ↦ (p.1, Sum.inl p.2)).filterMap
        fun q ↦ if q.1 = v then some q.2 else none) =
      l.filterMap fun p ↦ if p.1 = v then some p.2 else none := by
    intro l
    induction l with
    | nil => rfl
    | cons p t ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
      by_cases h : p.1 = v
      · simp only [h, ↓reduceIte]; unfold leftItems; simp only [List.filterMap_cons]
        exact congrArg (p.2 :: ·) ih
      · simp only [h, ↓reduceIte]; exact ih
  have hfilter_right_A : ∀ l : List (Fin m × A),
      rightItems (B := B) ((l.map fun p ↦ (p.1, Sum.inl p.2)).filterMap
        fun q ↦ if q.1 = v then some q.2 else none) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons p t ih =>
      rw [List.map_cons, List.filterMap_cons]
      by_cases h : p.1 = v
      · simp only [h, ↓reduceIte]; unfold rightItems; simp only [List.filterMap_cons]; exact ih
      · simp only [h, ↓reduceIte]; exact ih
  have hfilter_left_B : ∀ (u : Fin m) (l : List B),
      leftItems (A := A) ((l.map fun b ↦ (u, Sum.inr b)).filterMap
        fun q ↦ if q.1 = v then some q.2 else none) = [] := by
    intro u l
    induction l with
    | nil => rfl
    | cons b t ih =>
      rw [List.map_cons, List.filterMap_cons]
      by_cases h : u = v
      · subst h; simp only [↓reduceIte]; unfold leftItems; simp only [List.filterMap_cons]; exact ih
      · simp only [h, ↓reduceIte]; exact ih
  have hfilter_right_B : ∀ (u : Fin m) (l : List B),
      rightItems (A := A) ((l.map fun b ↦ (u, Sum.inr b)).filterMap
        fun q ↦ if q.1 = v then some q.2 else none) =
      (l.map fun b ↦ (u, b)).filterMap fun q ↦ if q.1 = v then some q.2 else none := by
    intro u l
    induction l with
    | nil => rfl
    | cons b t ih =>
      rw [List.map_cons, List.map_cons, List.filterMap_cons, List.filterMap_cons]
      by_cases h : u = v
      · subst h; simp only [↓reduceIte]; unfold rightItems; simp only [List.filterMap_cons]
        exact congrArg (b :: ·) ih
      · simp only [h, ↓reduceIte]; exact ih
  have hleft_flat : ∀ (l : List (Fin m)) (f : Fin m → List (A ⊕ B)),
      leftItems (l.flatMap f) = l.flatMap fun u ↦ leftItems (f u) := by
    intro l f; induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, leftItems_append, ih]
  have hright_flat : ∀ (l : List (Fin m)) (f : Fin m → List (A ⊕ B)),
      rightItems (l.flatMap f) = l.flatMap fun u ↦ rightItems (f u) := by
    intro l f; induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, rightItems_append, ih]
  constructor
  · unfold deliver
    rw [hleft_flat]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [List.filterMap_append, leftItems_append, hfilter_left, hfilter_left_B, List.append_nil]
  · calc rightItems (deliver (fun u ↦
          (msgsA u).map (fun p ↦ (p.1, Sum.inl p.2)) ++
          (keepB u).map (fun b ↦ (u, Sum.inr b))) v)
        = (List.finRange m).flatMap fun u ↦
            ((keepB u).map fun b ↦ (u, b)).filterMap
              fun q ↦ if q.1 = v then some q.2 else none := by
          unfold deliver
          rw [hright_flat]
          refine List.flatMap_congr fun u _ ↦ ?_
          rw [List.filterMap_append, rightItems_append, hfilter_right_A, hfilter_right_B,
            List.nil_append]
      _ = deliver (fun u ↦ (keepB u).map fun b ↦ (u, b)) v := rfl
      _ = keepB v := deliver_self keepB v

/-- Execution invariant for `MPCProtocol.liftLeft`: at every round `r`, the `inl` items on each
machine match `P.run` and the `inr` items remain unchanged. -/
theorem MPCProtocol.run_liftLeft {m : ℕ} {A B : Type*} (P : MPCProtocol m A)
    (init : Fin m → List (A ⊕ B)) (r : ℕ) (v : Fin m) :
    leftItems (P.liftLeft.run init r v) = P.run (fun u ↦ leftItems (init u)) r v ∧
    rightItems (P.liftLeft.run init r v) = rightItems (init v) := by
  induction r generalizing v with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hstep : P.liftLeft.run init (k + 1) v = deliver (fun u ↦
        (P.step k u (leftItems (P.liftLeft.run init k u))).map (fun p ↦ (p.1, Sum.inl p.2)) ++
        (rightItems (P.liftLeft.run init k u)).map (fun b ↦ (u, Sum.inr b))) v := rfl
    have hsplit := deliver_liftLeft_split
      (fun u ↦ P.step k u (leftItems (P.liftLeft.run init k u)))
      (fun u ↦ rightItems (P.liftLeft.run init k u)) v
    rw [hstep, hsplit.1, hsplit.2]
    constructor
    · have hfn : (fun u ↦ P.step k u (leftItems (P.liftLeft.run init k u))) =
          fun u ↦ P.step k u (P.run (fun w ↦ leftItems (init w)) k u) :=
        funext fun u ↦ congrArg (P.step k u) (ih u).1
      rw [hfn]; rfl
    · exact (ih v).2

/-- Space bound for `MPCProtocol.liftLeft`: if `P` uses space `sA` on `leftItems ∘ init` and each
machine persists at most `sB` right items, then `P.liftLeft` uses space `sA + sB`. -/
theorem MPCProtocol.respectsSpace_liftLeft {m : ℕ} {A B : Type*} {P : MPCProtocol m A}
    {init : Fin m → List (A ⊕ B)} {R sA sB : ℕ}
    (hP : P.RespectsSpace (fun u ↦ leftItems (init u)) R sA)
    (hB : ∀ u, (rightItems (init u)).length ≤ sB) :
    P.liftLeft.RespectsSpace init R (sA + sB) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [length_eq_leftItems_add_rightItems]
    exact Nat.add_le_add (hP.1 u) (hB u)
  · intro r hr u
    change ((P.step r u (leftItems (P.liftLeft.run init r u))).map
      (fun p : Fin m × A ↦ (p.1, Sum.inl p.2)) ++
      (rightItems (P.liftLeft.run init r u)).map (fun b : B ↦ (u, Sum.inr b))).length ≤ sA + sB
    rw [List.length_append, List.length_map, List.length_map,
      (run_liftLeft P init r u).1, (run_liftLeft P init r u).2]
    exact Nat.add_le_add (hP.2.1 r hr u) (hB u)
  · intro r hr u
    rw [length_eq_leftItems_add_rightItems, (run_liftLeft P init r u).1,
      (run_liftLeft P init r u).2]
    exact Nat.add_le_add (hP.2.2 r hr u) (hB u)

/-- Parallel execution of `H` independent protocols on disjoint machine slices of size `m_sub`
inside `m` machines (`H * m_sub ≤ m`). Machines with index `≥ H * m_sub` remain idle. -/
def MPCProtocol.batchParallel {m : ℕ} {W : Type*} (H m_sub : ℕ) (hHm : H * m_sub ≤ m)
    (hsub : 0 < m_sub) (P : Fin H → MPCProtocol m_sub W) : MPCProtocol m W where
  step r u mem :=
    if hu : u.val < H * m_sub then
      let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
      let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
      (P q).step r i mem |>.map fun p ↦
        (⟨q.val * m_sub + p.1.val, by
          have h1 : (q.val + 1) * m_sub ≤ H * m_sub := Nat.mul_le_mul_right m_sub q.isLt
          have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
          have h3 : p.1.val < m_sub := p.1.isLt
          omega⟩, p.2)
    else
      mem.map fun w ↦ (u, w)

/-- Slice-index embedding `q * m_sub + i` into `Fin m`. -/
def sliceMachine {m : ℕ} (H m_sub : ℕ) (hHm : H * m_sub ≤ m) (q : Fin H) (i : Fin m_sub) :
    Fin m :=
  ⟨q.val * m_sub + i.val, by
    have h1 : (q.val + 1) * m_sub ≤ H * m_sub := Nat.mul_le_mul_right m_sub q.isLt
    have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
    have h3 : i.val < m_sub := i.isLt
    omega⟩

/-- Value formula for `sliceMachine`. -/
@[simp]
theorem sliceMachine_val {m : ℕ} (H m_sub : ℕ) (hHm : H * m_sub ≤ m) (q : Fin H) (i : Fin m_sub) :
    (sliceMachine H m_sub hHm q i).val = q.val * m_sub + i.val := by rfl

private lemma sliceMachine_div {m : ℕ} (H m_sub : ℕ) (hHm : H * m_sub ≤ m) (hsub : 0 < m_sub)
    (q : Fin H) (i : Fin m_sub) :
    (sliceMachine H m_sub hHm q i).val / m_sub = q.val := by
  simp only [sliceMachine]
  rw [mul_comm q.val m_sub, Nat.mul_add_div hsub, Nat.div_eq_of_lt i.isLt, add_zero]

private lemma sliceMachine_mod {m : ℕ} (H m_sub : ℕ) (hHm : H * m_sub ≤ m)
    (q : Fin H) (i : Fin m_sub) :
    (sliceMachine H m_sub hHm q i).val % m_sub = i.val := by
  simp only [sliceMachine]
  rw [mul_comm q.val m_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

private lemma sliceMachine_lt {m : ℕ} (H m_sub : ℕ) (hHm : H * m_sub ≤ m)
    (q : Fin H) (i : Fin m_sub) :
    (sliceMachine H m_sub hHm q i).val < H * m_sub := by
  simp only [sliceMachine]
  have h1 : (q.val + 1) * m_sub ≤ H * m_sub := Nat.mul_le_mul_right m_sub q.isLt
  have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
  have h3 : i.val < m_sub := i.isLt
  omega

/-- Helper: any strictly increasing list of `Fin n` of length `n` equals `List.finRange n`. -/
private lemma pairwise_lt_fin_eq_finRange {n : ℕ} {l : List (Fin n)}
    (hp : l.Pairwise (· < ·)) (hl : l.length = n) : l = List.finRange n := by
  have hge : ∀ k (hk : k < l.length), k ≤ (l[k]'hk).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt := List.pairwise_iff_getElem.mp hp k (k + 1) (by omega) hk (by omega)
      have : (l[k]'(by omega)).val < (l[k + 1]'hk).val := hlt
      omega
  have hle : ∀ k (hk : k < l.length), (l[k]'hk).val + (n - 1 - k) ≤ n - 1 := by
    intro k hk
    have hstep : ∀ d (hd : k + d < l.length), (l[k]'hk).val + d ≤ (l[k + d]'hd).val := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hlt := List.pairwise_iff_getElem.mp hp (k + d) (k + (d + 1)) (by omega) hd (by omega)
        have : (l[k + d]'(by omega)).val < (l[k + (d + 1)]'hd).val := hlt
        omega
    have hm1 : k + (n - 1 - k) < l.length := by omega
    have h1 := hstep (n - 1 - k) hm1
    have h2 : (l[k + (n - 1 - k)]'hm1).val < n := (l[k + (n - 1 - k)]'hm1).isLt
    omega
  apply List.ext_getElem (by rw [hl, List.length_finRange])
  intro k hk1 hk2
  apply Fin.ext
  rw [List.getElem_finRange]
  change (l[k]'hk1).val = k
  have a1 := hge k hk1
  have a2 := hle k hk1
  omega

/-- Execution theorem for `MPCProtocol.batchParallel`: each active slice `(q, i)` evolves exactly
according to `P q`, and idle machines `≥ H * m_sub` retain their initial memory. -/
theorem MPCProtocol.run_batchParallel {m : ℕ} {W : Type*} (H m_sub : ℕ) (hHm : H * m_sub ≤ m)
    (hsub : 0 < m_sub) (P : Fin H → MPCProtocol m_sub W) (init : Fin m → List W) (r : ℕ) :
    (∀ (q : Fin H) (i : Fin m_sub),
      (MPCProtocol.batchParallel H m_sub hHm hsub P).run init r (sliceMachine H m_sub hHm q i) =
        (P q).run (fun j ↦ init (sliceMachine H m_sub hHm q j)) r i) ∧
    (∀ u : Fin m, H * m_sub ≤ u.val →
      (MPCProtocol.batchParallel H m_sub hHm hsub P).run init r u = init u) := by
  induction r with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihAct, ihIdle⟩
    have hstep_eq : ∀ u : Fin m,
        (MPCProtocol.batchParallel H m_sub hHm hsub P).step k u
          ((MPCProtocol.batchParallel H m_sub hHm hsub P).run init k u) =
        if hu : u.val < H * m_sub then
          let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
          let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
          ((P q).step k i ((P q).run (fun j ↦ init (sliceMachine H m_sub hHm q j)) k i)).map
            fun p ↦ (sliceMachine H m_sub hHm q p.1, p.2)
        else
          (init u).map fun w ↦ (u, w) := by
      intro u
      by_cases hu : u.val < H * m_sub
      · let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
        let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
        have huEq : u = sliceMachine H m_sub hHm q i := by
          apply Fin.ext; simp only [sliceMachine, q, i]
          have hdm := Nat.div_add_mod u.val m_sub; rw [mul_comm] at hdm; exact hdm.symm
        have hrun : (MPCProtocol.batchParallel H m_sub hHm hsub P).run init k u =
            (P q).run (fun j ↦ init (sliceMachine H m_sub hHm q j)) k i := by
          rw [huEq]; exact ihAct q i
        rw [hrun]
        simp only [batchParallel, hu, ↓reduceDIte]
        rfl
      · rw [ihIdle u (le_of_not_gt hu)]
        simp only [batchParallel, hu, ↓reduceDIte]
    constructor
    · intro q i
      simp only [run_succ, stepRound]
      unfold deliver
      simp_rw [hstep_eq]
      let f : Fin m → List W := fun u ↦
        (if hu : u.val < H * m_sub then
          let q' : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
          let i' : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
          ((P q').step k i' ((P q').run (fun j ↦ init (sliceMachine H m_sub hHm q' j)) k i')).map
            fun p ↦ (sliceMachine H m_sub hHm q' p.1, p.2)
        else
          (init u).map fun w ↦ (u, w)).filterMap
          fun p ↦ if p.1 = sliceMachine H m_sub hHm q i then some p.2 else none
      change (List.finRange m).flatMap f = _
      have hf_other : ∀ u : Fin m, (¬ (u.val < H * m_sub) ∨ u.val / m_sub ≠ q.val) → f u = [] := by
        intro u hcond
        dsimp only [f]
        by_cases hu : u.val < H * m_sub
        · simp only [hu, ↓reduceDIte]
          have hneq : u.val / m_sub ≠ q.val := by
            rcases hcond with h | h
            · exact absurd hu h
            · exact h
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          rcases List.mem_map.mp hp with ⟨⟨j, w⟩, _, rfl⟩
          have hne : sliceMachine H m_sub hHm
              ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩ j ≠
              sliceMachine H m_sub hHm q i := by
            intro hEq
            have hd := congrArg (fun x : Fin m ↦ x.val / m_sub) hEq
            rw [sliceMachine_div H m_sub hHm hsub, sliceMachine_div H m_sub hHm hsub] at hd
            exact hneq hd
          simp [hne]
        · simp only [hu, ↓reduceDIte]
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
          have hne : u ≠ sliceMachine H m_sub hHm q i := by
            intro hEq
            have := sliceMachine_lt H m_sub hHm q i
            rw [← hEq] at this
            exact hu this
          simp [hne]
      have hsplit_range : List.finRange m =
          (List.finRange m).filter (fun u ↦ decide (u.val < q.val * m_sub)) ++
          (List.finRange m_sub).map (sliceMachine H m_sub hHm q) ++
          (List.finRange m).filter (fun u ↦ decide ((q.val + 1) * m_sub ≤ u.val)) := by
        symm
        apply pairwise_lt_fin_eq_finRange
        · rw [List.pairwise_append, List.pairwise_append]
          refine ⟨⟨(List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
              simp only [List.getElem_finRange]; exact hab).filter _, ?_, ?_⟩,
            (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
              simp only [List.getElem_finRange]; exact hab).filter _, ?_⟩
          · rw [List.pairwise_map]
            refine List.Pairwise.imp (R := (· < ·)) (fun {a b} hab ↦ ?_)
              (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
                simp only [List.getElem_finRange]; exact hab)
            change q.val * m_sub + a.val < q.val * m_sub + b.val
            exact Nat.add_lt_add_left hab _
          · intro a ha b hb
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
            rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
            change a.val < q.val * m_sub + j.val; omega
          · intro a ha b hb
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hb
            rcases List.mem_append.mp ha with ha | ha
            · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
              have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
              change a.val < b.val; omega
            · rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
              have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
              have hj : j.val < m_sub := j.isLt
              change q.val * m_sub + j.val < b.val; omega
        · have hc1 : ((List.finRange m).filter (fun u ↦ decide (u.val < q.val * m_sub))).length =
              q.val * m_sub := by
            have hle : q.val * m_sub ≤ m := by
              have h1 : (q.val + 1) * m_sub ≤ H * m_sub := Nat.mul_le_mul_right m_sub q.isLt
              have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
              omega
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
            have heq : ((List.finRange m).filter
                (fun u ↦ decide (u.val < q.val * m_sub))).toFinset =
                Finset.univ.filter (fun u : Fin m ↦ u.val < q.val * m_sub) := by
              ext x; simp
            rw [heq]
            have hbij : (Finset.univ.filter (fun u : Fin m ↦ u.val < q.val * m_sub)).card =
                (Finset.range (q.val * m_sub)).card := by
              refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact Finset.mem_range.mpr hu
              · intro u₁ _ u₂ _ h; exact Fin.ext h
              · intro t ht; rw [Finset.mem_range] at ht
                exact ⟨⟨t, by omega⟩, by simp [ht], rfl⟩
            rw [hbij, Finset.card_range]
          have hc2 : ((List.finRange m).filter
              (fun u ↦ decide ((q.val + 1) * m_sub ≤ u.val))).length =
              m - (q.val + 1) * m_sub := by
            have hle : (q.val + 1) * m_sub ≤ m :=
              le_trans (Nat.mul_le_mul_right m_sub q.isLt) hHm
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
            have heq : ((List.finRange m).filter
                (fun u ↦ decide ((q.val + 1) * m_sub ≤ u.val))).toFinset =
                Finset.univ.filter (fun u : Fin m ↦ (q.val + 1) * m_sub ≤ u.val) := by
              ext x; simp
            rw [heq]
            have hbij : (Finset.univ.filter
                (fun u : Fin m ↦ (q.val + 1) * m_sub ≤ u.val)).card =
                (Finset.range (m - (q.val + 1) * m_sub)).card := by
              refine Finset.card_bij (fun u _ ↦ u.val - (q.val + 1) * m_sub) ?_ ?_ ?_
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact Finset.mem_range.mpr (by have := u.isLt; omega)
              · intro u₁ hu₁ u₂ hu₂ h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
                exact Fin.ext (by omega)
              · intro t ht; rw [Finset.mem_range] at ht
                exact ⟨⟨(q.val + 1) * m_sub + t, by omega⟩, by simp, by simp⟩
            rw [hbij, Finset.card_range]
          simp only [List.length_append, List.length_map, List.length_finRange, hc1, hc2]
          have h1 : (q.val + 1) * m_sub ≤ m :=
            le_trans (Nat.mul_le_mul_right m_sub q.isLt) hHm
          have h2 : (q.val + 1) * m_sub = q.val * m_sub + m_sub := Nat.succ_mul _ _
          omega
      rw [hsplit_range, List.flatMap_append, List.flatMap_append]
      have hnil1 : ((List.finRange m).filter (fun u ↦ decide (u.val < q.val * m_sub))).flatMap f =
          [] := by
        rw [List.flatMap_eq_nil_iff]
        intro u hu
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu
        apply hf_other u
        right
        have hlt : u.val / m_sub < q.val :=
          Nat.div_lt_of_lt_mul (mul_comm q.val m_sub ▸ hu)
        omega
      have hnil2 : ((List.finRange m).filter
          (fun u ↦ decide ((q.val + 1) * m_sub ≤ u.val))).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro u hu
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu
        apply hf_other u
        right
        have hge : q.val + 1 ≤ u.val / m_sub :=
          (Nat.le_div_iff_mul_le hsub).mpr hu
        omega
      rw [hnil1, hnil2, List.nil_append, List.append_nil, List.flatMap_map]
      refine List.flatMap_congr fun j _ ↦ ?_
      dsimp only [f]
      have hlt := sliceMachine_lt H m_sub hHm q j
      simp only [hlt, ↓reduceDIte]
      have hqEq : (⟨(sliceMachine H m_sub hHm q j).val / m_sub,
          Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hlt)⟩ : Fin H) = q :=
        Fin.ext (sliceMachine_div H m_sub hHm hsub q j)
      have hjEq : (⟨(sliceMachine H m_sub hHm q j).val % m_sub, Nat.mod_lt _ hsub⟩ : Fin m_sub) =
          j := Fin.ext (sliceMachine_mod H m_sub hHm q j)
      have hcongr :
          (((P ⟨(sliceMachine H m_sub hHm q j).val / m_sub,
            Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hlt)⟩).step k
            ⟨(sliceMachine H m_sub hHm q j).val % m_sub, Nat.mod_lt _ hsub⟩
            ((P ⟨(sliceMachine H m_sub hHm q j).val / m_sub,
              Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hlt)⟩).run
              (fun j' ↦ init (sliceMachine H m_sub hHm
                ⟨(sliceMachine H m_sub hHm q j).val / m_sub,
                  Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hlt)⟩ j')) k
              ⟨(sliceMachine H m_sub hHm q j).val % m_sub, Nat.mod_lt _ hsub⟩)).map
            fun p ↦ (sliceMachine H m_sub hHm
              ⟨(sliceMachine H m_sub hHm q j).val / m_sub,
                Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hlt)⟩ p.1, p.2)) =
          ((P q).step k j ((P q).run (fun j' ↦ init (sliceMachine H m_sub hHm q j')) k j)).map
            fun p ↦ (sliceMachine H m_sub hHm q p.1, p.2) := by
        rw [hqEq, hjEq]
      rw [hcongr]
      generalize (P q).step k j ((P q).run (fun j' ↦ init (sliceMachine H m_sub hHm q j')) k j) = L
      induction L with
      | nil => rfl
      | cons p t iht =>
        simp only [List.map_cons, List.filterMap_cons]
        have hiff : sliceMachine H m_sub hHm q p.1 = sliceMachine H m_sub hHm q i ↔ p.1 = i := by
          constructor
          · intro hEq
            have := congrArg Fin.val hEq
            simp only [sliceMachine] at this
            exact Fin.ext (by omega)
          · intro hEq; rw [hEq]
        simp only [hiff]
        split_ifs <;> simp [iht]
    · intro u hu
      simp only [run_succ, stepRound]
      unfold deliver
      simp_rw [hstep_eq]
      have hpiece : ∀ v : Fin m,
          ((if hv : v.val < H * m_sub then
              let q' : Fin H := ⟨v.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hv)⟩
              let i' : Fin m_sub := ⟨v.val % m_sub, Nat.mod_lt _ hsub⟩
              ((P q').step k i'
                ((P q').run (fun j ↦ init (sliceMachine H m_sub hHm q' j)) k i')).map
                fun p ↦ (sliceMachine H m_sub hHm q' p.1, p.2)
            else
              (init v).map fun w ↦ (v, w)).filterMap
            fun p ↦ if p.1 = u then some p.2 else none) =
          if v = u then init u else [] := by
        intro v
        by_cases hv : v.val < H * m_sub
        · have hne : v ≠ u := fun h ↦ by subst h; omega
          simp only [hv, ↓reduceDIte, hne, ↓reduceIte]
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          rcases List.mem_map.mp hp with ⟨⟨j, w⟩, _, rfl⟩
          have hne' : sliceMachine H m_sub hHm _ j ≠ u := fun h ↦ by
            have := sliceMachine_lt H m_sub hHm ⟨v.val / m_sub,
              Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hv)⟩ j
            rw [h] at this; omega
          simp [hne']
        · simp only [hv, ↓reduceDIte]
          by_cases hvu : v = u
          · subst hvu
            simp only [↓reduceIte]
            induction init v with
            | nil => rfl
            | cons a t iht => simp [iht]
          · simp only [hvu, ↓reduceIte]
            induction init v with
            | nil => rfl
            | cons a t iht => simp [hvu, iht]
      simp_rw [hpiece]
      have hself := deliver_self init u
      unfold deliver at hself
      have hpiece2 : ∀ v : Fin m,
          (((init v).map fun w ↦ (v, w)).filterMap fun p ↦ if p.1 = u then some p.2 else none) =
          if v = u then init u else [] := by
        intro v
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte]
          induction init v with
          | nil => rfl
          | cons a t iht => simp [iht]
        · simp only [hvu, ↓reduceIte]
          induction init v with
          | nil => rfl
          | cons a t iht => simp [hvu, iht]
      simp_rw [hpiece2] at hself
      exact hself

/-- Space bound for `MPCProtocol.batchParallel`. -/
theorem MPCProtocol.respectsSpace_batchParallel {m : ℕ} {W : Type*} (H m_sub : ℕ)
    (hHm : H * m_sub ≤ m) (hsub : 0 < m_sub) (P : Fin H → MPCProtocol m_sub W)
    (init : Fin m → List W) (R s : ℕ)
    (hP : ∀ q : Fin H, (P q).RespectsSpace (fun j ↦ init (sliceMachine H m_sub hHm q j)) R s)
    (hIdle : ∀ u : Fin m, H * m_sub ≤ u.val → (init u).length ≤ s) :
    (MPCProtocol.batchParallel H m_sub hHm hsub P).RespectsSpace init R s := by
  have hinit : ∀ u : Fin m, (init u).length ≤ s := by
    intro u
    by_cases hu : u.val < H * m_sub
    · let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
      let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
      have huEq : u = sliceMachine H m_sub hHm q i := by
        apply Fin.ext; simp only [sliceMachine, q, i]
        have hdm := Nat.div_add_mod u.val m_sub; rw [mul_comm] at hdm; exact hdm.symm
      rw [huEq]; exact (hP q).1 i
    · exact hIdle u (le_of_not_gt hu)
  refine ⟨hinit, ?_, ?_⟩
  · intro r hr u
    by_cases hu : u.val < H * m_sub
    · let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
      let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
      have huEq : u = sliceMachine H m_sub hHm q i := by
        apply Fin.ext; simp only [sliceMachine, q, i]
        have hdm := Nat.div_add_mod u.val m_sub; rw [mul_comm] at hdm; exact hdm.symm
      have hrun : (MPCProtocol.batchParallel H m_sub hHm hsub P).run init r u =
          (P q).run (fun j ↦ init (sliceMachine H m_sub hHm q j)) r i := by
        rw [huEq]; exact (run_batchParallel H m_sub hHm hsub P init r).1 q i
      rw [hrun]
      simp only [batchParallel, hu, ↓reduceDIte, List.length_map]
      exact (hP q).2.1 r hr i
    · rw [(run_batchParallel H m_sub hHm hsub P init r).2 u (le_of_not_gt hu)]
      simp only [batchParallel, hu, ↓reduceDIte, List.length_map]
      exact hIdle u (le_of_not_gt hu)
  · intro r hr u
    by_cases hu : u.val < H * m_sub
    · let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
      let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
      have huEq : u = sliceMachine H m_sub hHm q i := by
        apply Fin.ext; simp only [sliceMachine, q, i]
        have hdm := Nat.div_add_mod u.val m_sub; rw [mul_comm] at hdm; exact hdm.symm
      rw [huEq, (run_batchParallel H m_sub hHm hsub P init r).1 q i]
      exact (hP q).2.2 r hr i
    · rw [(run_batchParallel H m_sub hHm hsub P init r).2 u (le_of_not_gt hu)]
      exact hIdle u (le_of_not_gt hu)

/-- Step equation for `MPCProtocol.localStep`. -/
theorem MPCProtocol.localStep_step {m : ℕ} {W : Type*} (f : Fin m → List W → List W)
    (r : ℕ) (u : Fin m) (mem : List W) :
    (MPCProtocol.localStep f).step r u mem = (f u mem).map fun w ↦ (u, w) := by rfl

/-- Step equation for `MPCProtocol.route`. -/
theorem MPCProtocol.route_step {m : ℕ} {W : Type*} (f : Fin m → List W → List (Fin m × W))
    (r : ℕ) (u : Fin m) (mem : List W) :
    (MPCProtocol.route f).step r u mem = f u mem := by rfl

/-- Step equation for `MPCProtocol.seq`. -/
theorem MPCProtocol.seq_step {m : ℕ} {W : Type*} (P₁ P₂ : MPCProtocol m W) (R₁ r : ℕ)
    (u : Fin m) (mem : List W) :
    (P₁.seq R₁ P₂).step r u mem =
      if r < R₁ then P₁.step r u mem else P₂.step (r - R₁) u mem := by rfl

/-- Step equation for `MPCProtocol.idle`. -/
theorem MPCProtocol.idle_step {m : ℕ} {W : Type*} (r : ℕ) (u : Fin m) (mem : List W) :
    (MPCProtocol.idle (m := m) (W := W)).step r u mem = mem.map fun w ↦ (u, w) := by rfl

/-- Step equation for `MPCProtocol.liftLeft`. -/
theorem MPCProtocol.liftLeft_step {m : ℕ} {L R : Type*} (P : MPCProtocol m L) (r : ℕ)
    (u : Fin m) (mem : List (L ⊕ R)) :
    P.liftLeft.step r u mem =
      ((P.step r u (leftItems mem)).map fun p ↦ (p.1, Sum.inl p.2)) ++
        (rightItems mem).map fun y ↦ (u, Sum.inr y) := by rfl

/-- Step equation for `MPCProtocol.batchParallel`. -/
theorem MPCProtocol.batchParallel_step {m : ℕ} {W : Type*} (H m_sub : ℕ) (hHm : H * m_sub ≤ m)
    (hsub : 0 < m_sub) (P : Fin H → MPCProtocol m_sub W) (r : ℕ) (u : Fin m) (mem : List W) :
    (MPCProtocol.batchParallel H m_sub hHm hsub P).step r u mem =
      if hu : u.val < H * m_sub then
        let q : Fin H := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (mul_comm H m_sub ▸ hu)⟩
        let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hsub⟩
        ((P q).step r i mem).map fun p ↦ (sliceMachine H m_sub hHm q p.1, p.2)
      else
        mem.map fun w ↦ (u, w) := by rfl

end Combinators

section FixedWidthCompilation

/-- Split a list into consecutive blocks of length `K` (`0 < K`). -/
def chunkList {W : Type*} (K : ℕ) (hK : 0 < K) : List W → List (List W)
  | [] => []
  | w :: ws =>
    (w :: ws).take K :: chunkList K hK ((w :: ws).drop K)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Chunking a concatenation of exact length-`K` blocks recovers those exact blocks. -/
theorem chunkList_flatMap_eq {Msg W : Type*} (K : ℕ) (hK : 0 < K) (enc : Msg → List W)
    (hLen : ∀ x : Msg, (enc x).length = K) (xs : List Msg) :
    chunkList K hK (xs.flatMap enc) = xs.map enc := by
  induction xs with
  | nil => simp [chunkList]
  | cons x t ih =>
    simp only [List.flatMap_cons, List.map_cons]
    have hne : enc x ≠ [] := by intro h; have := hLen x; rw [h] at this; simp at this; omega
    cases hx : enc x with
    | nil => exact absurd hx hne
    | cons w ws =>
      rw [List.cons_append]
      unfold chunkList
      have hlen_w : (w :: ws).length = K := by rw [← hx]; exact hLen x
      have htake : (w :: (ws ++ t.flatMap enc)).take K = w :: ws := by
        rw [← List.cons_append, List.take_left' hlen_w]
      have hdrop : (w :: (ws ++ t.flatMap enc)).drop K = t.flatMap enc := by
        rw [← List.cons_append, List.drop_left' hlen_w]
      rw [htake, hdrop, ih]

/-- Decode a stream of fixed-width `K`-word records via `dec`. -/
def decodeStream {Msg W : Type*} (K : ℕ) (hK : 0 < K) (dec : List W → Option Msg)
    (ws : List W) : List Msg :=
  (chunkList K hK ws).filterMap dec

/-- Left-inverse property of `decodeStream` on encoded message lists. -/
theorem decodeStream_flatMap_enc {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (enc : Msg → List W) (dec : List W → Option Msg)
    (hLen : ∀ x : Msg, (enc x).length = K) (hDec : ∀ x : Msg, dec (enc x) = some x)
    (xs : List Msg) :
    decodeStream K hK dec (xs.flatMap enc) = xs := by
  unfold decodeStream
  rw [chunkList_flatMap_eq K hK enc hLen xs]
  induction xs with
  | nil => rfl
  | cons x t ih => simp [hDec, ih]

/-- Fixed-width `K`-word protocol compiler: lowers any typed protocol `P : MPCProtocol m Msg` to
`MPCProtocol m W` by encoding each message as `K` consecutive `W`-words addressed to the same
destination. -/
def MPCProtocol.compileFixed {m : ℕ} {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (enc : Msg → List W) (dec : List W → Option Msg) (P : MPCProtocol m Msg) : MPCProtocol m W where
  step r u mem :=
    (P.step r u (decodeStream K hK dec mem)).flatMap fun p ↦ (enc p.2).map fun w ↦ (p.1, w)

/-- Exact simulation theorem for `MPCProtocol.compileFixed`: the compiled word-level protocol has
state `(P.run init r u).flatMap enc` after every round `r`. -/
theorem MPCProtocol.compileFixed_run {m : ℕ} {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (enc : Msg → List W) (dec : List W → Option Msg)
    (hLen : ∀ x : Msg, (enc x).length = K) (hDec : ∀ x : Msg, dec (enc x) = some x)
    (P : MPCProtocol m Msg) (init : Fin m → List Msg) (r : ℕ) :
    (P.compileFixed K hK enc dec).run (fun u ↦ (init u).flatMap enc) r =
      fun u ↦ (P.run init r u).flatMap enc := by
  induction r with
  | zero => rfl
  | succ k ih =>
    funext v
    rw [run_succ, stepRound, ih]
    simp only [compileFixed]
    simp_rw [decodeStream_flatMap_enc K hK enc dec hLen hDec]
    exact deliver_flatMap (fun u ↦ P.step k u (P.run init k u)) enc v

/-- Space bound for `MPCProtocol.compileFixed`: multiplying the per-machine word cap by `K`
suffices with identical machine count `m` and identical round count `R`. -/
theorem MPCProtocol.compileFixed_respectsSpace {m : ℕ} {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (enc : Msg → List W) (dec : List W → Option Msg)
    (hLen : ∀ x : Msg, (enc x).length = K) (hDec : ∀ x : Msg, dec (enc x) = some x)
    {P : MPCProtocol m Msg} {init : Fin m → List Msg} {R s : ℕ}
    (hP : P.RespectsSpace init R s) :
    (P.compileFixed K hK enc dec).RespectsSpace (fun u ↦ (init u).flatMap enc) R (K * s) := by
  have hflatLen : ∀ xs : List Msg, (xs.flatMap enc).length = K * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x t ih => simp [hLen x, ih]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [hflatLen]
    exact Nat.mul_le_mul_left K (hP.1 u)
  · intro r hr u
    rw [compileFixed_run K hK enc dec hLen hDec P init r]
    simp only [compileFixed, decodeStream_flatMap_enc K hK enc dec hLen hDec]
    have hsendLen : ∀ ps : List (Fin m × Msg),
        (ps.flatMap fun p ↦ (enc p.2).map fun w ↦ (p.1, w)).length = K * ps.length := by
      intro ps
      induction ps with
      | nil => simp
      | cons p t ih => simp [hLen p.2, ih]; ring
    rw [hsendLen]
    exact Nat.mul_le_mul_left K (hP.2.1 r hr u)
  · intro r hr u
    rw [compileFixed_run K hK enc dec hLen hDec P init r, hflatLen]
    exact Nat.mul_le_mul_left K (hP.2.2 r hr u)

/-- Left-inverse property of `decodeStream` on lists satisfying a domain predicate `Good`. -/
theorem decodeStream_flatMap_enc_of_good {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (Good : Msg → Prop) (enc : Msg → List W) (dec : List W → Option Msg)
    (hLen : ∀ x : Msg, (enc x).length = K) (hDec : ∀ x : Msg, Good x → dec (enc x) = some x)
    (xs : List Msg) (hxs : ∀ x ∈ xs, Good x) :
    decodeStream K hK dec (xs.flatMap enc) = xs := by
  unfold decodeStream
  rw [chunkList_flatMap_eq K hK enc hLen xs]
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.filterMap_cons, hDec x (hxs x List.mem_cons_self)]
    exact congrArg (x :: ·) (ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))

/-- Exact simulation of `MPCProtocol.compileFixed` under a `Good` message invariant. -/
theorem MPCProtocol.compileFixed_run_of_good {m : ℕ} {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (Good : Msg → Prop) (enc : Msg → List W) (dec : List W → Option Msg)
    (hLen : ∀ x : Msg, (enc x).length = K) (hDec : ∀ x : Msg, Good x → dec (enc x) = some x)
    (P : MPCProtocol m Msg) (init : Fin m → List Msg) (R : ℕ)
    (hInit : ∀ u, ∀ x ∈ init u, Good x)
    (hStep : ∀ r < R, ∀ u, ∀ p ∈ P.step r u (P.run init r u), Good p.2) :
    ∀ r ≤ R, (P.compileFixed K hK enc dec).run (fun u ↦ (init u).flatMap enc) r =
      fun u ↦ (P.run init r u).flatMap enc := by
  have hmem : ∀ r ≤ R, ∀ u, ∀ x ∈ P.run init r u, Good x := fun r hr u x hx ↦ by
    cases r with
    | zero => exact hInit u x hx
    | succ k =>
      rcases (mem_deliver_iff _ _ _).mp (by rwa [run_succ, stepRound] at hx) with ⟨v, hv⟩
      exact hStep k (by omega) v (u, x) hv
  intro r hr; induction r with
  | zero => rfl
  | succ k ih =>
    funext v; rw [run_succ, stepRound, ih (by omega)]; simp only [compileFixed]
    have hdec : ∀ u, decodeStream K hK dec ((P.run init k u).flatMap enc) = P.run init k u :=
      fun u ↦ decodeStream_flatMap_enc_of_good K hK Good enc dec hLen hDec _ (hmem k (by omega) u)
    simp_rw [hdec]; exact deliver_flatMap (fun u ↦ P.step k u (P.run init k u)) enc v

/-- Space bound for `MPCProtocol.compileFixed` under a `Good` message invariant. -/
theorem MPCProtocol.compileFixed_respectsSpace_of_good {m : ℕ} {Msg W : Type*} (K : ℕ) (hK : 0 < K)
    (Good : Msg → Prop) (enc : Msg → List W) (dec : List W → Option Msg)
    (hLen : ∀ x : Msg, (enc x).length = K) (hDec : ∀ x : Msg, Good x → dec (enc x) = some x)
    {P : MPCProtocol m Msg} {init : Fin m → List Msg} {R s : ℕ}
    (hP : P.RespectsSpace init R s) (hInit : ∀ u, ∀ x ∈ init u, Good x)
    (hStep : ∀ r < R, ∀ u, ∀ p ∈ P.step r u (P.run init r u), Good p.2) :
    (P.compileFixed K hK enc dec).RespectsSpace (fun u ↦ (init u).flatMap enc) R (K * s) := by
  have hrun := compileFixed_run_of_good K hK Good enc dec hLen hDec P init R hInit hStep
  have hmem : ∀ r ≤ R, ∀ u, ∀ x ∈ P.run init r u, Good x := fun r hr u x hx ↦ by
    cases r with
    | zero => exact hInit u x hx
    | succ k =>
      rcases (mem_deliver_iff _ _ _).mp (by rwa [run_succ, stepRound] at hx) with ⟨v, hv⟩
      exact hStep k (by omega) v (u, x) hv
  have hflatLen : ∀ xs : List Msg, (xs.flatMap enc).length = K * xs.length := fun xs ↦ by
    induction xs with | nil => simp | cons x t ih => simp [hLen x, ih]; ring
  refine ⟨fun u ↦ by rw [hflatLen]; exact Nat.mul_le_mul_left K (hP.1 u), fun r hr u ↦ ?_,
    fun r hr u ↦ by rw [hrun r hr, hflatLen]; exact Nat.mul_le_mul_left K (hP.2.2 r hr u)⟩
  rw [hrun r (le_of_lt hr)]
  simp only [compileFixed, decodeStream_flatMap_enc_of_good K hK Good enc dec hLen hDec _
    (hmem r (le_of_lt hr) u)]
  have hsendLen : ∀ ps : List (Fin m × Msg),
      (ps.flatMap fun p ↦ (enc p.2).map fun w ↦ (p.1, w)).length = K * ps.length := fun ps ↦ by
    induction ps with | nil => simp | cons p t ih => simp [hLen p.2, ih]; ring
  rw [hsendLen]; exact Nat.mul_le_mul_left K (hP.2.1 r hr u)

end FixedWidthCompilation

section DistributedLayouts

/-- Canonical block-partitioned distribution of an array `f : Fin n → X` across `m` machines
with block size `b`: machine `u` holds all `f i` whose index satisfies `i / b = u` in increasing
order of `i`. -/
def distArray {m n : ℕ} {X : Type*} (b : ℕ) (f : Fin n → X) (u : Fin m) : List X :=
  (List.finRange n).filterMap fun i ↦ if i.val / b = u.val then some (f i) else none

/-- Explicit filterMap formula for `distArray`. -/
theorem distArray_eq_filterMap {m n : ℕ} {X : Type*} (b : ℕ) (f : Fin n → X) (u : Fin m) :
    distArray b f u =
      (List.finRange n).filterMap fun i ↦ if i.val / b = u.val then some (f i) else none := by rfl

/-- Every machine holds at most `b` items under `distArray b f`. -/
theorem distArray_length_le {m n : ℕ} {X : Type*} {b : ℕ} (hb : 0 < b)
    (f : Fin n → X) (u : Fin m) :
    (distArray b f u).length ≤ b := by
  unfold distArray
  have hsub : ((List.finRange n).filterMap
      fun i ↦ if i.val / b = u.val then some (f i) else none).length =
      ((List.finRange n).filter fun i ↦ decide (i.val / b = u.val)).length := by
    induction List.finRange n with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : a.val / b = u.val <;> simp [h, ih]
  rw [hsub]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hto : ((List.finRange n).filter fun i ↦ decide (i.val / b = u.val)).toFinset =
      Finset.univ.filter fun i : Fin n ↦ i.val / b = u.val := by
    ext i; simp
  rw [hto]
  have hle : (Finset.univ.filter fun i : Fin n ↦ i.val / b = u.val).card ≤
      (Finset.range b).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val % b) ?_ ?_
    · intro i _; simp [Nat.mod_lt _ hb]
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      dsimp only at heq
      have hdm1 := Nat.div_add_mod i₁.val b
      have hdm2 := Nat.div_add_mod i₂.val b
      rw [hi₁] at hdm1; rw [hi₂] at hdm2
      exact Fin.ext (by omega)
  simpa using hle

/-- Concatenating `distArray b f u` across `u : Fin m` recovers `List.ofFn f` whenever `0 < b` and
`n ≤ m * b`. -/
theorem distArray_flatMap_eq {m n : ℕ} {X : Type*} {b : ℕ} (hb : 0 < b) (hnm : n ≤ m * b)
    (f : Fin n → X) :
    (List.finRange m).flatMap (distArray b f) = List.ofFn f := by
  unfold distArray
  have hmap : ∀ u : Fin m,
      ((List.finRange n).filterMap fun i ↦ if i.val / b = u.val then some (f i) else none) =
      ((List.finRange n).filter fun i ↦ decide (i.val / b = u.val)).map f := by
    intro u
    induction List.finRange n with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : a.val / b = u.val <;> simp [h, ih]
  simp_rw [hmap, ← List.map_flatMap, List.ofFn_eq_map]
  congr 1
  let L := (List.finRange m).flatMap fun u : Fin m ↦
    (List.finRange n).filter fun i : Fin n ↦ decide (i.val / b = u.val)
  change L = List.finRange n
  have hPair : L.Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun u _ ↦ ?_, ?_⟩
    · exact (List.pairwise_iff_getElem.mpr fun a c ha hc hac ↦ by
        simp only [List.getElem_finRange]; exact hac).filter _
    · refine List.Pairwise.imp (R := (· < ·)) (fun {u₁ u₂} hu a ha c hc ↦ ?_)
        (List.pairwise_iff_getElem.mpr fun a c ha hc hac ↦ by
          simp only [List.getElem_finRange]; exact hac)
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hc
      have hdm1 := Nat.div_add_mod a.val b
      have hdm2 := Nat.div_add_mod c.val b
      have hm1 := Nat.mod_lt a.val hb
      have hm2 := Nat.mod_lt c.val hb
      have hlt : u₁.val < u₂.val := hu
      have hmul : (u₁.val + 1) * b ≤ u₂.val * b := Nat.mul_le_mul_right b hlt
      have hadd : (u₁.val + 1) * b = u₁.val * b + b := Nat.succ_mul _ _
      rw [ha, mul_comm b] at hdm1; rw [hc, mul_comm b] at hdm2
      change a.val < c.val
      omega
  have hMem : ∀ i : Fin n, i ∈ L := by
    intro i
    simp only [L, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq]
    have hlt : i.val / b < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (mul_comm m b ▸ hnm))
    exact ⟨⟨i.val / b, hlt⟩, rfl⟩
  have hnd : L.Nodup := List.Pairwise.imp ne_of_lt hPair
  have hLen : L.length = n := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hto : L.toFinset = Finset.univ := by ext i; simp [hMem i]
    rw [hto]; simp
  exact pairwise_lt_fin_eq_finRange hPair hLen

/-- Recovering a global array from its canonical block-partitioned distribution is exact. -/
theorem distArray_inj {m n : ℕ} {X : Type*} {b : ℕ} (hb : 0 < b) (hnm : n ≤ m * b)
    {f g : Fin n → X} (h : distArray (m := m) b f = distArray b g) : f = g := by
  have hof : List.ofFn f = List.ofFn g := by
    rw [← distArray_flatMap_eq (m := m) hb hnm f, ← distArray_flatMap_eq (m := m) hb hnm g, h]
  funext i
  have h1 := congrArg (fun l : List X ↦ l[i.val]?) hof
  simpa using h1

/-- Standard logarithmic word-width bound: for every `n : ℕ`, `n < 2 ^ (Nat.log 2 (n + 2) + 1)`. -/
theorem lt_two_pow_log_add_two (n : ℕ) : n < 2 ^ (Nat.log 2 (n + 2) + 1) := by
  have h := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (n + 2)
  omega

/-- Polynomial bound in logarithmic word width:
`(n + 1) ^ k < 2 ^ (k * (Nat.log 2 (n + 2) + 1))`. -/
theorem pow_lt_two_pow_log (n k : ℕ) (hk : 0 < k) :
    (n + 1) ^ k < 2 ^ (k * (Nat.log 2 (n + 2) + 1)) := by
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 2) + 1) := by
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (n + 2); omega
  rw [mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left h1 (Nat.ne_of_gt hk)

end DistributedLayouts

end Papers.arxiv_2404_13486
