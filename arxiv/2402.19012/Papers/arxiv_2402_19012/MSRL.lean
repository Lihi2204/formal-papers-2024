module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2402_19012.Properties

import Mathlib.Tactic.Linarith

/-!
# Matos' `M-SRL` and Completeness of `For_est` (`arXiv:2402.19012`, Section 4)

This module formalizes Section 4 (first half) of Matteo Palazzo and Luca Roversi
(`arXiv:2402.19012`):

- Syntax, domains, writable domains, well-formedness, and inversion of Matos' Simple Reversible
  Language `M-SRL` (`MSRLTerm`, `main.tex:1110-1121`).
- Exact deterministic big-step evaluation (`evalMSRL`) and step-counted time complexity
  (`stepsMSRL`), together with read-only preservation and reversibility of `M-SRL`.
- The translation `IsTranslation` (Definition 9, `definition:Embedding SRL`) and a constructive
  witness `translateMSRL` for any infinite variable type `V`.
- State equivalence, cleanliness, and simulation (Notation 2), together with
  `literal_simulates_counterexample` documenting the `σ` vs `σ̂` typo in `main.tex:1171`.
- **Theorem 3 (`theorem:Soundness of forest w.r.t. MSRL`)**: `forest_complete_wrt_msrl` proving
  that `For_est` faithfully simulates every well-formed `M-SRL` program.
-/

namespace Papers.arxiv_2402_19012

public section

universe u

variable {V : Type u}

/-! ## Matos' `M-SRL`: Syntax, Domains, Well-Formedness, and Inversion -/

/-- Syntax of Matos' Simple Reversible Language `M-SRL` (`main.tex:1110-1115`). -/
inductive MSRLTerm (V : Type u) : Type u where
  /-- Register increment `INC r`. -/
  | inc (r : V) : MSRLTerm V
  /-- Register decrement `DEC r`. -/
  | dec (r : V) : MSRLTerm V
  /-- Sequential composition `P; Q`. -/
  | seq (P Q : MSRLTerm V) : MSRLTerm V
  /-- Reversible bounded iteration `for r { P }`. -/
  | forLoop (r : V) (P : MSRLTerm V) : MSRLTerm V
  deriving DecidableEq

/-- Domain $\mathrm{Dom}(P)$ of registers occurring in an `M-SRL` program. -/
def MSRLTerm.dom [DecidableEq V] : MSRLTerm V → Finset V
  | .inc r => {r}
  | .dec r => {r}
  | .seq P Q => P.dom ∪ Q.dom
  | .forLoop r P => insert r P.dom

@[simp] theorem MSRLTerm.dom_inc [DecidableEq V] (r : V) : (MSRLTerm.inc r).dom = {r} := by rfl
@[simp] theorem MSRLTerm.dom_dec [DecidableEq V] (r : V) : (MSRLTerm.dec r).dom = {r} := by rfl
@[simp] theorem MSRLTerm.dom_seq [DecidableEq V] (P Q : MSRLTerm V) :
    (MSRLTerm.seq P Q).dom = P.dom ∪ Q.dom := by rfl
@[simp] theorem MSRLTerm.dom_forLoop [DecidableEq V] (r : V) (P : MSRLTerm V) :
    (MSRLTerm.forLoop r P).dom = insert r P.dom := by rfl

/-- Writable domain $\mathrm{WDom}(P)$ of registers modified by an `M-SRL` program. -/
def MSRLTerm.wdom [DecidableEq V] : MSRLTerm V → Finset V
  | .inc r => {r}
  | .dec r => {r}
  | .seq P Q => P.wdom ∪ Q.wdom
  | .forLoop _ P => P.wdom

@[simp] theorem MSRLTerm.wdom_inc [DecidableEq V] (r : V) : (MSRLTerm.inc r).wdom = {r} := by rfl
@[simp] theorem MSRLTerm.wdom_dec [DecidableEq V] (r : V) : (MSRLTerm.dec r).wdom = {r} := by rfl
@[simp] theorem MSRLTerm.wdom_seq [DecidableEq V] (P Q : MSRLTerm V) :
    (MSRLTerm.seq P Q).wdom = P.wdom ∪ Q.wdom := by rfl
@[simp] theorem MSRLTerm.wdom_forLoop [DecidableEq V] (r : V) (P : MSRLTerm V) :
    (MSRLTerm.forLoop r P).wdom = P.wdom := by rfl

/-- Every writable register of an `M-SRL` program belongs to its domain. -/
theorem MSRLTerm.wdom_subset_dom [DecidableEq V] (P : MSRLTerm V) : P.wdom ⊆ P.dom := by
  induction P with
  | inc r | dec r => exact Finset.Subset.refl _
  | seq P Q ihP ihQ => exact Finset.union_subset_union ihP ihQ
  | forLoop r P ihP => exact ihP.trans (Finset.subset_insert r P.dom)

/-- Well-formedness of `M-SRL` programs: the loop register `r` of `for r { P }` cannot be
written by `P` (`main.tex:1114`). -/
inductive MSRLTerm.IsWF [DecidableEq V] : MSRLTerm V → Prop where
  /-- `INC r` is well-formed. -/
  | inc (r : V) : IsWF (.inc r)
  /-- `DEC r` is well-formed. -/
  | dec (r : V) : IsWF (.dec r)
  /-- `P; Q` is well-formed when `P` and `Q` are well-formed. -/
  | seq {P Q : MSRLTerm V} (hP : IsWF P) (hQ : IsWF Q) : IsWF (.seq P Q)
  /-- `for r { P }` is well-formed when `P` is well-formed and `r ∉ P.wdom`. -/
  | forLoop {r : V} {P : MSRLTerm V} (hP : IsWF P) (hr : r ∉ P.wdom) : IsWF (.forLoop r P)

/-- Syntactic inverse $P^-$ of an `M-SRL` program (`main.tex:1112-1113`). -/
def MSRLTerm.inv : MSRLTerm V → MSRLTerm V
  | .inc r => .dec r
  | .dec r => .inc r
  | .seq P Q => .seq Q.inv P.inv
  | .forLoop r P => .forLoop r P.inv

@[simp] theorem MSRLTerm.inv_inc (r : V) : (MSRLTerm.inc r).inv = .dec r := by rfl
@[simp] theorem MSRLTerm.inv_dec (r : V) : (MSRLTerm.dec r).inv = .inc r := by rfl
@[simp] theorem MSRLTerm.inv_seq (P Q : MSRLTerm V) :
    (MSRLTerm.seq P Q).inv = .seq Q.inv P.inv := by rfl
@[simp] theorem MSRLTerm.inv_forLoop (r : V) (P : MSRLTerm V) :
    (MSRLTerm.forLoop r P).inv = .forLoop r P.inv := by rfl

/-- `M-SRL` inversion is an involution: $(P^-)^- = P$. -/
@[simp] theorem MSRLTerm.inv_inv (P : MSRLTerm V) : P.inv.inv = P := by
  induction P with
  | inc _ | dec _ => rfl
  | seq P Q ihP ihQ => simp only [inv_seq, ihP, ihQ]
  | forLoop r P ihP => simp only [inv_forLoop, ihP]

/-- `M-SRL` inversion preserves `dom`. -/
@[simp] theorem MSRLTerm.dom_inv [DecidableEq V] (P : MSRLTerm V) : P.inv.dom = P.dom := by
  induction P with
  | inc _ | dec _ => rfl
  | seq P Q ihP ihQ => simp only [inv_seq, dom_seq, ihP, ihQ, Finset.union_comm]
  | forLoop r P ihP => simp only [inv_forLoop, dom_forLoop, ihP]

/-- `M-SRL` inversion preserves `wdom`. -/
@[simp] theorem MSRLTerm.wdom_inv [DecidableEq V] (P : MSRLTerm V) : P.inv.wdom = P.wdom := by
  induction P with
  | inc _ | dec _ => rfl
  | seq P Q ihP ihQ => simp only [inv_seq, wdom_seq, ihP, ihQ, Finset.union_comm]
  | forLoop r P ihP => simp only [inv_forLoop, wdom_forLoop, ihP]

/-- `M-SRL` inversion preserves well-formedness. -/
theorem MSRLTerm.IsWF.inv [DecidableEq V] {P : MSRLTerm V} (hP : P.IsWF) : P.inv.IsWF := by
  induction hP with
  | inc r => exact .dec r
  | dec r => exact .inc r
  | seq _ _ ihP ihQ => exact .seq ihQ ihP
  | forLoop _ hr ihP =>
      refine .forLoop ihP ?_
      simpa only [wdom_inv] using hr

/-! ## Operational Semantics, Step Count, and Reversibility of `M-SRL` -/

/-- Directional evaluator for `M-SRL`: `dir = true` runs `P` forward, `dir = false` runs `P.inv`. -/
def evalMSRLDir [DecidableEq V] : Bool → MSRLTerm V → State V → State V
  | true, .inc r, σ => Function.update σ r (σ r + 1)
  | false, .inc r, σ => Function.update σ r (σ r - 1)
  | true, .dec r, σ => Function.update σ r (σ r - 1)
  | false, .dec r, σ => Function.update σ r (σ r + 1)
  | true, .seq P Q, σ => evalMSRLDir true Q (evalMSRLDir true P σ)
  | false, .seq P Q, σ => evalMSRLDir false P (evalMSRLDir false Q σ)
  | dir, .forLoop r P, σ =>
      if 0 ≤ σ r then
        (evalMSRLDir dir P)^[(σ r).toNat] σ
      else
        (evalMSRLDir (!dir) P)^[(-σ r).toNat] σ

/-- Big-step evaluation function of an `M-SRL` program on a state `σ`. -/
def evalMSRL [DecidableEq V] (P : MSRLTerm V) (σ : State V) : State V :=
  evalMSRLDir true P σ

theorem evalMSRL_eq_dir [DecidableEq V] (P : MSRLTerm V) (σ : State V) :
    evalMSRL P σ = evalMSRLDir true P σ := by rfl

theorem evalMSRLDir_true_inc [DecidableEq V] (r : V) (σ : State V) :
    evalMSRLDir true (.inc r) σ = Function.update σ r (σ r + 1) := by rfl

theorem evalMSRLDir_false_inc [DecidableEq V] (r : V) (σ : State V) :
    evalMSRLDir false (.inc r) σ = Function.update σ r (σ r - 1) := by rfl

theorem evalMSRLDir_true_dec [DecidableEq V] (r : V) (σ : State V) :
    evalMSRLDir true (.dec r) σ = Function.update σ r (σ r - 1) := by rfl

theorem evalMSRLDir_false_dec [DecidableEq V] (r : V) (σ : State V) :
    evalMSRLDir false (.dec r) σ = Function.update σ r (σ r + 1) := by rfl

theorem evalMSRLDir_true_seq [DecidableEq V] (P Q : MSRLTerm V) (σ : State V) :
    evalMSRLDir true (.seq P Q) σ = evalMSRLDir true Q (evalMSRLDir true P σ) := by rfl

theorem evalMSRLDir_false_seq [DecidableEq V] (P Q : MSRLTerm V) (σ : State V) :
    evalMSRLDir false (.seq P Q) σ = evalMSRLDir false P (evalMSRLDir false Q σ) := by rfl

theorem evalMSRLDir_forLoop_nonneg [DecidableEq V] (dir : Bool) {r : V} {P : MSRLTerm V}
    {σ : State V} (h : 0 ≤ σ r) :
    evalMSRLDir dir (.forLoop r P) σ = (evalMSRLDir dir P)^[(σ r).toNat] σ := by
  simp only [evalMSRLDir, h, ↓reduceIte]

theorem evalMSRLDir_forLoop_neg [DecidableEq V] (dir : Bool) {r : V} {P : MSRLTerm V}
    {σ : State V} (h : σ r < 0) :
    evalMSRLDir dir (.forLoop r P) σ = (evalMSRLDir (!dir) P)^[(-σ r).toNat] σ := by
  have hnot : ¬ 0 ≤ σ r := by omega
  simp only [evalMSRLDir, hnot, ↓reduceIte]

/-- Flipping `dir` in `evalMSRLDir` is equivalent to evaluating `P.inv`. -/
theorem evalMSRLDir_not [DecidableEq V] (dir : Bool) (P : MSRLTerm V) (σ : State V) :
    evalMSRLDir (!dir) P σ = evalMSRLDir dir P.inv σ := by
  induction P generalizing dir σ with
  | inc r => cases dir <;> rfl
  | dec r => cases dir <;> rfl
  | seq P Q ihP ihQ =>
      cases dir
      · simp only [Bool.not_false, MSRLTerm.inv_seq, evalMSRLDir]
        have hP := ihP false σ
        have hQ := ihQ false (evalMSRLDir true P σ)
        simp only [Bool.not_false] at hP hQ
        rw [hQ, hP]
      · simp only [Bool.not_true, MSRLTerm.inv_seq, evalMSRLDir]
        have hQ := ihQ true σ
        have hP := ihP true (evalMSRLDir false Q σ)
        simp only [Bool.not_true] at hP hQ
        rw [hP, hQ]
  | forLoop r P ihP =>
      simp only [MSRLTerm.inv_forLoop, evalMSRLDir]
      split_ifs with h
      · have hfun : evalMSRLDir (!dir) P = evalMSRLDir dir P.inv := funext (ihP dir)
        rw [hfun]
      · have hfun : evalMSRLDir (!(!dir)) P = evalMSRLDir (!dir) P.inv := funext (ihP (!dir))
        rw [hfun]

@[simp] theorem evalMSRL_inc [DecidableEq V] (r : V) (σ : State V) :
    evalMSRL (.inc r) σ = Function.update σ r (σ r + 1) := by rfl

@[simp] theorem evalMSRL_dec [DecidableEq V] (r : V) (σ : State V) :
    evalMSRL (.dec r) σ = Function.update σ r (σ r - 1) := by rfl

@[simp] theorem evalMSRL_seq [DecidableEq V] (P Q : MSRLTerm V) (σ : State V) :
    evalMSRL (.seq P Q) σ = evalMSRL Q (evalMSRL P σ) := by rfl

/-- Evaluation of `for r { P }` when `σ r ≥ 0`. -/
theorem evalMSRL_forLoop_nonneg [DecidableEq V] {r : V} {P : MSRLTerm V} {σ : State V}
    (h : 0 ≤ σ r) :
    evalMSRL (.forLoop r P) σ = (evalMSRL P)^[(σ r).toNat] σ := by
  simp only [evalMSRL, evalMSRLDir, h, ↓reduceIte]
  rfl

/-- Evaluation of `for r { P }` when `σ r < 0`. -/
theorem evalMSRL_forLoop_neg [DecidableEq V] {r : V} {P : MSRLTerm V} {σ : State V}
    (h : σ r < 0) :
    evalMSRL (.forLoop r P) σ = (evalMSRL P.inv)^[(-σ r).toNat] σ := by
  have hnot : ¬ 0 ≤ σ r := by omega
  simp only [evalMSRL, evalMSRLDir, hnot, ↓reduceIte, Bool.not_true]
  have hfun : evalMSRLDir false P = evalMSRL P.inv := funext (evalMSRLDir_not true P)
  rw [hfun]

/-- Accumulator computing the total step count of `n` sequential iterations of a step function
`f` with per-iteration cost `cost`, charging 1 step per loop-control check. -/
def iterSteps (f : State V → State V) (cost : State V → ℕ) : ℕ → State V → ℕ
  | 0, _ => 1
  | n + 1, σ => cost σ + iterSteps f cost n (f σ) + 1

@[simp] theorem iterSteps_zero (f : State V → State V) (cost : State V → ℕ) (σ : State V) :
    iterSteps f cost 0 σ = 1 := by rfl

@[simp] theorem iterSteps_succ (f : State V → State V) (cost : State V → ℕ) (n : ℕ)
    (σ : State V) :
    iterSteps f cost (n + 1) σ = cost σ + iterSteps f cost n (f σ) + 1 := by rfl

/-- `n` iterations always cost at least `n + 1` steps. -/
theorem le_iterSteps (f : State V → State V) (cost : State V → ℕ) (n : ℕ) (σ : State V) :
    n + 1 ≤ iterSteps f cost n σ := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih =>
      simp only [iterSteps_succ]
      have := ih (f σ)
      omega

/-- Each individual iteration `k < n` has cost at most `iterSteps f cost n σ`. -/
theorem cost_iterate_le_iterSteps (f : State V → State V) (cost : State V → ℕ) :
    ∀ n k : ℕ, k < n → ∀ σ : State V, cost (f^[k] σ) ≤ iterSteps f cost n σ := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
      intro k hk σ
      cases k with
      | zero =>
          simp only [Function.iterate_zero, id_eq, iterSteps_succ]
          omega
      | succ k =>
          simp only [Function.iterate_succ, Function.comp_apply, iterSteps_succ]
          have := ih k (by omega) (f σ)
          omega

/-- Directional step counter for `M-SRL` programs. -/
def stepsMSRLDir [DecidableEq V] : Bool → MSRLTerm V → State V → ℕ
  | _, .inc _, _ => 1
  | _, .dec _, _ => 1
  | true, .seq P Q, σ =>
      stepsMSRLDir true P σ + stepsMSRLDir true Q (evalMSRLDir true P σ) + 1
  | false, .seq P Q, σ =>
      stepsMSRLDir false Q σ + stepsMSRLDir false P (evalMSRLDir false Q σ) + 1
  | dir, .forLoop r P, σ =>
      if 0 ≤ σ r then
        iterSteps (evalMSRLDir dir P) (stepsMSRLDir dir P) (σ r).toNat σ
      else
        iterSteps (evalMSRLDir (!dir) P) (stepsMSRLDir (!dir) P) (-σ r).toNat σ

/-- Step-count time complexity of an `M-SRL` program on initial state `σ`. -/
def stepsMSRL [DecidableEq V] (P : MSRLTerm V) (σ : State V) : ℕ :=
  stepsMSRLDir true P σ

theorem stepsMSRL_eq_dir [DecidableEq V] (P : MSRLTerm V) (σ : State V) :
    stepsMSRL P σ = stepsMSRLDir true P σ := by rfl

theorem stepsMSRLDir_true_seq [DecidableEq V] (P Q : MSRLTerm V) (σ : State V) :
    stepsMSRLDir true (.seq P Q) σ =
      stepsMSRLDir true P σ + stepsMSRLDir true Q (evalMSRLDir true P σ) + 1 := by rfl

theorem stepsMSRLDir_false_seq [DecidableEq V] (P Q : MSRLTerm V) (σ : State V) :
    stepsMSRLDir false (.seq P Q) σ =
      stepsMSRLDir false Q σ + stepsMSRLDir false P (evalMSRLDir false Q σ) + 1 := by rfl

theorem stepsMSRLDir_forLoop_nonneg [DecidableEq V] (dir : Bool) {r : V} {P : MSRLTerm V}
    {σ : State V} (h : 0 ≤ σ r) :
    stepsMSRLDir dir (.forLoop r P) σ =
      iterSteps (evalMSRLDir dir P) (stepsMSRLDir dir P) (σ r).toNat σ := by
  simp only [stepsMSRLDir, h, ↓reduceIte]

theorem stepsMSRLDir_forLoop_neg [DecidableEq V] (dir : Bool) {r : V} {P : MSRLTerm V}
    {σ : State V} (h : σ r < 0) :
    stepsMSRLDir dir (.forLoop r P) σ =
      iterSteps (evalMSRLDir (!dir) P) (stepsMSRLDir (!dir) P) (-σ r).toNat σ := by
  have hnot : ¬ 0 ≤ σ r := by omega
  simp only [stepsMSRLDir, hnot, ↓reduceIte]

/-- Executing `for r { P }` in direction `dir` from `σ` takes at least `|σ r|` steps. -/
theorem natAbs_le_stepsMSRLDir_forLoop [DecidableEq V] (dir : Bool) (r : V) (P : MSRLTerm V)
    (σ : State V) : (σ r).natAbs ≤ stepsMSRLDir dir (.forLoop r P) σ := by
  by_cases h : 0 ≤ σ r
  · rw [stepsMSRLDir_forLoop_nonneg dir h]
    have h1 := le_iterSteps (evalMSRLDir dir P) (stepsMSRLDir dir P) (σ r).toNat σ
    have h2 : (σ r).natAbs = (σ r).toNat := by omega
    omega
  · have hlt : σ r < 0 := by omega
    rw [stepsMSRLDir_forLoop_neg dir hlt]
    have h1 := le_iterSteps (evalMSRLDir (!dir) P) (stepsMSRLDir (!dir) P) (-σ r).toNat σ
    have h2 : (σ r).natAbs = (-σ r).toNat := by omega
    omega

/-- Flipping `dir` in `stepsMSRLDir` equals the step count of `P.inv`. -/
theorem stepsMSRLDir_not [DecidableEq V] (dir : Bool) (P : MSRLTerm V) (σ : State V) :
    stepsMSRLDir (!dir) P σ = stepsMSRLDir dir P.inv σ := by
  induction P generalizing dir σ with
  | inc _ | dec _ => cases dir <;> rfl
  | seq P Q ihP ihQ =>
      cases dir
      · simp only [Bool.not_false, MSRLTerm.inv_seq, stepsMSRLDir]
        have hP := ihP false σ
        have hQ := ihQ false (evalMSRLDir true P σ)
        have heP := evalMSRLDir_not false P σ
        simp only [Bool.not_false] at hP hQ heP
        rw [hP, hQ, heP]
      · simp only [Bool.not_true, MSRLTerm.inv_seq, stepsMSRLDir]
        have hQ := ihQ true σ
        have hP := ihP true (evalMSRLDir false Q σ)
        have heQ := evalMSRLDir_not true Q σ
        simp only [Bool.not_true] at hP hQ heQ
        rw [hQ, hP, heQ]
  | forLoop r P ihP =>
      simp only [MSRLTerm.inv_forLoop, stepsMSRLDir]
      split_ifs with h
      · have h1 : evalMSRLDir (!dir) P = evalMSRLDir dir P.inv := funext (evalMSRLDir_not dir P)
        have h2 : stepsMSRLDir (!dir) P = stepsMSRLDir dir P.inv := funext (ihP dir)
        rw [h1, h2]
      · have h1 : evalMSRLDir (!(!dir)) P = evalMSRLDir (!dir) P.inv :=
          funext (evalMSRLDir_not (!dir) P)
        have h2 : stepsMSRLDir (!(!dir)) P = stepsMSRLDir (!dir) P.inv := funext (ihP (!dir))
        rw [h1, h2]

@[simp] theorem stepsMSRL_inc [DecidableEq V] (r : V) (σ : State V) :
    stepsMSRL (.inc r) σ = 1 := by rfl

@[simp] theorem stepsMSRL_dec [DecidableEq V] (r : V) (σ : State V) :
    stepsMSRL (.dec r) σ = 1 := by rfl

@[simp] theorem stepsMSRL_seq [DecidableEq V] (P Q : MSRLTerm V) (σ : State V) :
    stepsMSRL (.seq P Q) σ = stepsMSRL P σ + stepsMSRL Q (evalMSRL P σ) + 1 := by rfl

/-- Step count of `for r { P }` when `σ r ≥ 0`. -/
theorem stepsMSRL_forLoop_nonneg [DecidableEq V] {r : V} {P : MSRLTerm V} {σ : State V}
    (h : 0 ≤ σ r) :
    stepsMSRL (.forLoop r P) σ = iterSteps (evalMSRL P) (stepsMSRL P) (σ r).toNat σ := by
  simp only [stepsMSRL, stepsMSRLDir, h, ↓reduceIte]
  rfl

/-- Step count of `for r { P }` when `σ r < 0`. -/
theorem stepsMSRL_forLoop_neg [DecidableEq V] {r : V} {P : MSRLTerm V} {σ : State V}
    (h : σ r < 0) :
    stepsMSRL (.forLoop r P) σ = iterSteps (evalMSRL P.inv) (stepsMSRL P.inv) (-σ r).toNat σ := by
  have hnot : ¬ 0 ≤ σ r := by omega
  simp only [stepsMSRL, stepsMSRLDir, hnot, ↓reduceIte, Bool.not_true]
  have h1 : evalMSRLDir false P = evalMSRL P.inv := funext (evalMSRLDir_not true P)
  have h2 : stepsMSRLDir false P = stepsMSRL P.inv := funext (stepsMSRLDir_not true P)
  rw [h1, h2]

/-- Executing `for r { P }` from `σ` takes at least `|σ r|` steps. -/
theorem natAbs_le_stepsMSRL_forLoop [DecidableEq V] (r : V) (P : MSRLTerm V) (σ : State V) :
    (σ r).natAbs ≤ stepsMSRL (.forLoop r P) σ := by
  by_cases h : 0 ≤ σ r
  · rw [stepsMSRL_forLoop_nonneg h]
    have h1 := le_iterSteps (evalMSRL P) (stepsMSRL P) (σ r).toNat σ
    have h2 : (σ r).natAbs = (σ r).toNat := by omega
    omega
  · have hlt : σ r < 0 := by omega
    rw [stepsMSRL_forLoop_neg hlt]
    have h1 := le_iterSteps (evalMSRL P.inv) (stepsMSRL P.inv) (-σ r).toNat σ
    have h2 : (σ r).natAbs = (-σ r).toNat := by omega
    omega

/-- Read-only preservation for `evalMSRLDir`: registers outside `P.wdom` are unchanged. -/
theorem evalMSRLDir_read_only [DecidableEq V] (dir : Bool) (P : MSRLTerm V) (σ : State V)
    {x : V} (hx : x ∉ P.wdom) : evalMSRLDir dir P σ x = σ x := by
  induction P generalizing dir σ with
  | inc r =>
      have hne : x ≠ r := by simpa using hx
      cases dir <;> simp [evalMSRLDir, Function.update, hne]
  | dec r =>
      have hne : x ≠ r := by simpa using hx
      cases dir <;> simp [evalMSRLDir, Function.update, hne]
  | seq P Q ihP ihQ =>
      simp only [MSRLTerm.wdom_seq, Finset.mem_union, not_or] at hx
      cases dir
      · simp only [evalMSRLDir]
        rw [ihP false _ hx.1, ihQ false _ hx.2]
      · simp only [evalMSRLDir]
        rw [ihQ true _ hx.2, ihP true _ hx.1]
  | forLoop r P ihP =>
      simp only [MSRLTerm.wdom_forLoop] at hx
      simp only [evalMSRLDir]
      split_ifs with h
      · clear h
        generalize (σ r).toNat = k
        induction k generalizing σ with
        | zero => rfl
        | succ k ihk =>
            rw [Function.iterate_succ_apply, ihk, ihP dir σ hx]
      · clear h
        generalize (-σ r).toNat = k
        induction k generalizing σ with
        | zero => rfl
        | succ k ihk =>
            rw [Function.iterate_succ_apply, ihk, ihP (!dir) σ hx]

/-- Read-only preservation for `M-SRL`: registers outside `P.wdom` are unchanged. -/
theorem msrl_read_only_preservation [DecidableEq V] (P : MSRLTerm V) (σ : State V)
    {x : V} (hx : x ∉ P.wdom) : evalMSRL P σ x = σ x :=
  evalMSRLDir_read_only true P σ hx

/-- Evaluation of `P` on `P.dom` depends only on the values of `σ` on `P.dom` (extensionality). -/
theorem evalMSRLDir_congr [DecidableEq V] (dir : Bool) (P : MSRLTerm V) {σ τ : State V}
    (h : ∀ x ∈ P.dom, σ x = τ x) :
    ∀ x ∈ P.dom, evalMSRLDir dir P σ x = evalMSRLDir dir P τ x := by
  induction P generalizing dir σ τ with
  | inc r =>
      intro x hx
      have hxr : x = r := by simpa using hx
      subst hxr
      have hr : σ x = τ x := h x (by simp)
      cases dir <;> simp [evalMSRLDir, hr]
  | dec r =>
      intro x hx
      have hxr : x = r := by simpa using hx
      subst hxr
      have hr : σ x = τ x := h x (by simp)
      cases dir <;> simp [evalMSRLDir, hr]
  | seq P Q ihP ihQ =>
      intro x hx
      cases dir
      · simp only [evalMSRLDir]
        have hQ : ∀ y ∈ Q.dom, evalMSRLDir false Q σ y = evalMSRLDir false Q τ y :=
          ihQ false (fun y hy => h y (by simp [hy]))
        have hmid : ∀ y ∈ P.dom, evalMSRLDir false Q σ y = evalMSRLDir false Q τ y := by
          intro y hy
          by_cases hyQ : y ∈ Q.dom
          · exact hQ y hyQ
          · have hyw : y ∉ Q.wdom := fun hw => hyQ (Q.wdom_subset_dom hw)
            rw [evalMSRLDir_read_only false Q σ hyw, evalMSRLDir_read_only false Q τ hyw]
            exact h y (by simp [hy])
        by_cases hxP : x ∈ P.dom
        · exact ihP false hmid x hxP
        · have hxw : x ∉ P.wdom := fun hw => hxP (P.wdom_subset_dom hw)
          rw [evalMSRLDir_read_only false P _ hxw, evalMSRLDir_read_only false P _ hxw]
          have hxQ : x ∈ Q.dom := by
            simp only [MSRLTerm.dom_seq, Finset.mem_union] at hx
            exact hx.resolve_left hxP
          exact hQ x hxQ
      · simp only [evalMSRLDir]
        have hP : ∀ y ∈ P.dom, evalMSRLDir true P σ y = evalMSRLDir true P τ y :=
          ihP true (fun y hy => h y (by simp [hy]))
        have hmid : ∀ y ∈ Q.dom, evalMSRLDir true P σ y = evalMSRLDir true P τ y := by
          intro y hy
          by_cases hyP : y ∈ P.dom
          · exact hP y hyP
          · have hyw : y ∉ P.wdom := fun hw => hyP (P.wdom_subset_dom hw)
            rw [evalMSRLDir_read_only true P σ hyw, evalMSRLDir_read_only true P τ hyw]
            exact h y (by simp [hy])
        by_cases hxQ : x ∈ Q.dom
        · exact ihQ true hmid x hxQ
        · have hxw : x ∉ Q.wdom := fun hw => hxQ (Q.wdom_subset_dom hw)
          rw [evalMSRLDir_read_only true Q _ hxw, evalMSRLDir_read_only true Q _ hxw]
          have hxP : x ∈ P.dom := by
            simp only [MSRLTerm.dom_seq, Finset.mem_union] at hx
            exact hx.resolve_right hxQ
          exact hP x hxP
  | forLoop r P ihP =>
      have hr : σ r = τ r := h r (by simp)
      have hiter : ∀ (d : Bool) (k : ℕ),
          ∀ x ∈ (MSRLTerm.forLoop r P).dom,
            (evalMSRLDir d P)^[k] σ x = (evalMSRLDir d P)^[k] τ x := by
        intro d k
        induction k with
        | zero =>
            intro x hx
            exact h x hx
        | succ k ihk =>
            intro x hx
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            by_cases hxP : x ∈ P.dom
            · exact ihP d (fun y hy => ihk y (by simp [hy])) x hxP
            · have hxw : x ∉ P.wdom := fun hw => hxP (P.wdom_subset_dom hw)
              rw [evalMSRLDir_read_only d P _ hxw, evalMSRLDir_read_only d P _ hxw]
              exact ihk x hx
      intro x hx
      simp only [evalMSRLDir, hr]
      split_ifs
      · exact hiter dir (τ r).toNat x hx
      · exact hiter (!dir) (-τ r).toNat x hx

/-- `evalMSRLDir (!dir)` is left-inverse to `evalMSRLDir dir` on well-formed `M-SRL` programs. -/
theorem evalMSRLDir_inv_left [DecidableEq V] {P : MSRLTerm V} (hP : P.IsWF) (dir : Bool)
    (σ : State V) : evalMSRLDir (!dir) P (evalMSRLDir dir P σ) = σ := by
  induction hP generalizing dir σ with
  | inc r =>
      cases dir <;> (ext y; by_cases hy : y = r <;> simp [evalMSRLDir, Function.update, hy])
  | dec r =>
      cases dir <;> (ext y; by_cases hy : y = r <;> simp [evalMSRLDir, Function.update, hy])
  | @seq P Q _ _ ihP ihQ =>
      cases dir
      · simp only [Bool.not_false, evalMSRLDir]
        have h1 := ihP false (evalMSRLDir false Q σ)
        have h2 := ihQ false σ
        simp only [Bool.not_false] at h1 h2
        rw [h1, h2]
      · simp only [Bool.not_true, evalMSRLDir]
        have h1 := ihQ true (evalMSRLDir true P σ)
        have h2 := ihP true σ
        simp only [Bool.not_true] at h1 h2
        rw [h1, h2]
  | @forLoop r P _ hr ihP =>
      have hiter_inv : ∀ (d : Bool) (k : ℕ) (s : State V),
          (evalMSRLDir (!d) P)^[k] ((evalMSRLDir d P)^[k] s) = s := by
        intro d k
        induction k with
        | zero => intro s; rfl
        | succ k ihk =>
            intro s
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihk, ihP d]
      have hiter_r : ∀ (d : Bool) (k : ℕ) (s : State V),
          ((evalMSRLDir d P)^[k] s) r = s r := by
        intro d k
        induction k with
        | zero => intro s; rfl
        | succ k ihk =>
            intro s
            rw [Function.iterate_succ_apply', evalMSRLDir_read_only d P _ hr, ihk]
      by_cases h : 0 ≤ σ r
      · have h1 : evalMSRLDir dir (.forLoop r P) σ = (evalMSRLDir dir P)^[(σ r).toNat] σ := by
          simp only [evalMSRLDir, h, ↓reduceIte]
        rw [h1]
        have hr' : ((evalMSRLDir dir P)^[(σ r).toNat] σ) r = σ r := hiter_r dir _ σ
        have h2 : evalMSRLDir (!dir) (.forLoop r P) ((evalMSRLDir dir P)^[(σ r).toNat] σ) =
            (evalMSRLDir (!dir) P)^[(σ r).toNat] ((evalMSRLDir dir P)^[(σ r).toNat] σ) := by
          simp only [evalMSRLDir, hr', h, ↓reduceIte]
        rw [h2]
        exact hiter_inv dir (σ r).toNat σ
      · have h1 : evalMSRLDir dir (.forLoop r P) σ =
            (evalMSRLDir (!dir) P)^[(-σ r).toNat] σ := by
          simp only [evalMSRLDir, h, ↓reduceIte]
        rw [h1]
        have hr' : ((evalMSRLDir (!dir) P)^[(-σ r).toNat] σ) r = σ r := hiter_r (!dir) _ σ
        have h2 : evalMSRLDir (!dir) (.forLoop r P) ((evalMSRLDir (!dir) P)^[(-σ r).toNat] σ) =
            (evalMSRLDir (!(!dir)) P)^[(-σ r).toNat] ((evalMSRLDir (!dir) P)^[(-σ r).toNat] σ) := by
          simp only [evalMSRLDir, hr', h, ↓reduceIte]
        rw [h2]
        exact hiter_inv (!dir) (-σ r).toNat σ

/-- Left-inverse property of `M-SRL` inversion: `evalMSRL P.inv (evalMSRL P σ) = σ`. -/
theorem msrl_inv_left [DecidableEq V] {P : MSRLTerm V} (hP : P.IsWF) (σ : State V) :
    evalMSRL P.inv (evalMSRL P σ) = σ := by
  rw [evalMSRL, ← evalMSRLDir_not true P]
  exact evalMSRLDir_inv_left hP true σ

/-- Extensionality of `evalMSRL`: agreement on `P.dom` implies agreement of outputs on `P.dom`. -/
theorem evalMSRL_congr [DecidableEq V] (P : MSRLTerm V) {σ τ : State V}
    (h : ∀ x ∈ P.dom, σ x = τ x) :
    ∀ x ∈ P.dom, evalMSRL P σ x = evalMSRL P τ x :=
  evalMSRLDir_congr true P h

/-- Reversibility of `M-SRL`: `evalMSRL P σ = τ ↔ evalMSRL P.inv τ = σ`. -/
theorem msrl_reversibility [DecidableEq V] {P : MSRLTerm V} (hP : P.IsWF) (σ τ : State V) :
    evalMSRL P σ = τ ↔ evalMSRL P.inv τ = σ := by
  constructor
  · rintro rfl
    exact msrl_inv_left hP σ
  · rintro rfl
    have := msrl_inv_left hP.inv τ
    rwa [MSRLTerm.inv_inv] at this

/-! ## Translating `M-SRL` into `For_est` (Definition 9) -/

/-- Translation relation `IsTranslation P F` formalizing Definition 9 (`definition:Embedding SRL`,
`main.tex:1140-1154`) verbatim, including its freshness and disjointness side conditions. -/
inductive IsTranslation [DecidableEq V] : MSRLTerm V → ForestTerm V → Prop where
  /-- `⟦INC r⟧ = r += 1`. -/
  | inc (r : V) : IsTranslation (.inc r) (.inc r (.const 1))
  /-- `⟦DEC r⟧ = r -= 1`. -/
  | dec (r : V) : IsTranslation (.dec r) (.dec r (.const 1))
  /-- `⟦Q; Q'⟧ = ⟦Q⟧; ⟦Q'⟧` with `Dom(Q; Q') ∩ l(⟦Q⟧) = Dom(Q; Q') ∩ l(⟦Q'⟧) = ∅`. -/
  | seq {Q Q' : MSRLTerm V} {F F' : ForestTerm V}
      (hQ : IsTranslation Q F) (hQ' : IsTranslation Q' F')
      (hdisjQ : Disjoint (Q.dom ∪ Q'.dom) F.lead)
      (hdisjQ' : Disjoint (Q.dom ∪ Q'.dom) F'.lead) :
      IsTranslation (.seq Q Q') (.seq F F')
  /-- `⟦for r { P }⟧ = from (i = 0 or 0) to (i = r or 0) { ⟦P⟧ }; i -= r`, with fresh
  `i ∉ {r} ∪ Dom(⟦P⟧) ∪ Dom(P)` and `Dom(for r { P }) ∩ l(⟦P⟧) = ∅`. -/
  | forLoop {r i : V} {P : MSRLTerm V} {F : ForestTerm V}
      (hP : IsTranslation P F)
      (hi : i ∉ ({r} ∪ F.dom ∪ P.dom))
      (hdisj : Disjoint (insert r P.dom) F.lead) :
      IsTranslation (.forLoop r P)
        (.seq (.fromTo i (.const 0) .false (.var r) .false F) (.dec i (.var r)))

/-- `Dom(⟦P⟧) = Dom(P) ∪ l(⟦P⟧)` (`main.tex:1181`). -/
theorem IsTranslation.dom_eq [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation P F) : F.dom = P.dom ∪ F.lead := by
  induction hT with
  | inc r | dec r => simp
  | seq _ _ _ _ ihQ ihQ' =>
      ext x
      simp only [ForestTerm.dom_seq, MSRLTerm.dom_seq, ForestTerm.lead_seq, ihQ, ihQ',
        Finset.mem_union]
      tauto
  | forLoop _ _ _ ihP =>
      ext x
      simp only [ForestTerm.dom_seq, ForestTerm.dom_fromTo, ForestTerm.dom_dec,
        ForestTerm.lead_seq, ForestTerm.lead_fromTo, ForestTerm.lead_dec,
        MSRLTerm.dom_forLoop, AExpr.dom_const, AExpr.dom_var, BExpr.dom_false, ihP,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        or_false, false_or]
      tauto

/-- `WDom(⟦P⟧) = WDom(P) ∪ l(⟦P⟧)`. -/
theorem IsTranslation.wdom_eq [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation P F) : F.wdom = P.wdom ∪ F.lead := by
  induction hT with
  | inc r | dec r => simp
  | seq _ _ _ _ ihQ ihQ' =>
      ext x
      simp only [ForestTerm.wdom_seq, MSRLTerm.wdom_seq, ForestTerm.lead_seq, ihQ, ihQ',
        Finset.mem_union]
      tauto
  | forLoop _ _ _ ihP =>
      ext x
      simp only [ForestTerm.wdom_seq, ForestTerm.wdom_fromTo, ForestTerm.wdom_dec,
        ForestTerm.lead_seq, ForestTerm.lead_fromTo, ForestTerm.lead_dec,
        MSRLTerm.wdom_forLoop, ihP, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
        or_false]
      tauto

/-- `Dom(P)` and `l(⟦P⟧)` are disjoint for every valid translation (`main.tex:1181`). -/
theorem IsTranslation.dom_disjoint_lead [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation P F) : Disjoint P.dom F.lead := by
  induction hT with
  | inc r | dec r => simp
  | seq _ _ hdisjQ hdisjQ' _ _ =>
      rw [MSRLTerm.dom_seq, ForestTerm.lead_seq, Finset.disjoint_union_right]
      exact ⟨hdisjQ, hdisjQ'⟩
  | @forLoop r i P F _ hi hdisj _ =>
      rw [MSRLTerm.dom_forLoop, ForestTerm.lead_seq, ForestTerm.lead_fromTo, ForestTerm.lead_dec]
      rw [Finset.disjoint_left] at hdisj ⊢
      intro x hx hmem
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hmem
      rcases hmem with rfl | hxlead
      · simp only [Finset.mem_insert] at hx
        apply hi
        rcases hx with rfl | hxP
        · simp
        · simp [hxP]
      · exact hdisj hx hxlead

/-- Every translation of a well-formed `M-SRL` program is a well-formed `For_est` term (`IsWF`). -/
theorem IsTranslation.isWF [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation P F) (hP : P.IsWF) : F.IsWF := by
  induction hT with
  | inc r => exact .inc (by simp)
  | dec r => exact .dec (by simp)
  | seq _ _ _ _ ihQ ihQ' =>
      cases hP with
      | seq hQ hQ' => exact .seq (ihQ hQ) (ihQ' hQ')
  | @forLoop r i P F hTP hi hdisj ihP =>
      cases hP with
      | forLoop hP' hr =>
          have hi_ne_r : i ≠ r := by
            intro hEq
            apply hi
            simp [hEq]
          have hi_not_Fdom : i ∉ F.dom := by
            intro hmem
            apply hi
            simp [hmem]
          have hr_not_Flead : r ∉ F.lead :=
            Finset.disjoint_left.mp hdisj (Finset.mem_insert_self r P.dom)
          refine .seq (.fromTo (ihP hP') ?_ (by simp) (by simp [hi_ne_r]))
            (.dec (by simp [hi_ne_r]))
          rw [Finset.disjoint_left]
          intro x hx hxw
          simp only [AExpr.dom_const, AExpr.dom_var, Finset.mem_union, Finset.mem_singleton,
            Finset.notMem_empty, or_false] at hx
          rcases hx with rfl | rfl
          · exact hi_not_Fdom (F.wdom_subset_dom hxw)
          · rw [hTP.wdom_eq, Finset.mem_union] at hxw
            rcases hxw with hrw | hrl
            · exact hr hrw
            · exact hr_not_Flead hrl

private noncomputable def freshVar [Infinite V] (S : Finset V) : V :=
  Classical.choose (Infinite.exists_notMem_finset S)

private theorem freshVar_notMem [Infinite V] (S : Finset V) : freshVar S ∉ S :=
  Classical.choose_spec (Infinite.exists_notMem_finset S)

/-- Helper for constructive translation avoiding a given finite set of variables. -/
noncomputable def translateMSRLAvoid [DecidableEq V] [Infinite V] (avoid : Finset V) :
    MSRLTerm V → ForestTerm V
  | .inc r => .inc r (.const 1)
  | .dec r => .dec r (.const 1)
  | .seq Q Q' =>
      let F := translateMSRLAvoid (avoid ∪ Q.dom ∪ Q'.dom) Q
      let F' := translateMSRLAvoid (avoid ∪ Q.dom ∪ Q'.dom) Q'
      .seq F F'
  | .forLoop r P =>
      let F := translateMSRLAvoid (insert r (avoid ∪ P.dom)) P
      let i := freshVar (avoid ∪ ({r} ∪ F.dom ∪ P.dom))
      .seq (.fromTo i (.const 0) .false (.var r) .false F) (.dec i (.var r))

/-- Specification of `translateMSRLAvoid`: produces a valid translation (Definition 9) whose
leading variables are disjoint from `avoid`. -/
theorem translateMSRLAvoid_spec [DecidableEq V] [Infinite V] :
    ∀ (P : MSRLTerm V) (avoid : Finset V),
      IsTranslation P (translateMSRLAvoid avoid P) ∧
      Disjoint avoid (translateMSRLAvoid avoid P).lead := by
  intro P
  induction P with
  | inc r | dec r =>
      intro avoid
      exact ⟨by constructor, by simp [translateMSRLAvoid]⟩
  | seq Q Q' ihQ ihQ' =>
      intro avoid
      rcases ihQ (avoid ∪ Q.dom ∪ Q'.dom) with ⟨hTQ, hdisjQ⟩
      rcases ihQ' (avoid ∪ Q.dom ∪ Q'.dom) with ⟨hTQ', hdisjQ'⟩
      have hQdom :
          Disjoint (Q.dom ∪ Q'.dom) (translateMSRLAvoid (avoid ∪ Q.dom ∪ Q'.dom) Q).lead := by
        rw [Finset.disjoint_left] at hdisjQ ⊢
        intro x hx
        exact hdisjQ (by simp only [Finset.mem_union] at hx ⊢; tauto)
      have hQ'dom :
          Disjoint (Q.dom ∪ Q'.dom) (translateMSRLAvoid (avoid ∪ Q.dom ∪ Q'.dom) Q').lead := by
        rw [Finset.disjoint_left] at hdisjQ' ⊢
        intro x hx
        exact hdisjQ' (by simp only [Finset.mem_union] at hx ⊢; tauto)
      have havoid : Disjoint avoid
          ((translateMSRLAvoid (avoid ∪ Q.dom ∪ Q'.dom) Q).lead ∪
            (translateMSRLAvoid (avoid ∪ Q.dom ∪ Q'.dom) Q').lead) := by
        rw [Finset.disjoint_union_right]
        constructor
        · rw [Finset.disjoint_left] at hdisjQ ⊢
          intro x hx; exact hdisjQ (by simp [hx])
        · rw [Finset.disjoint_left] at hdisjQ' ⊢
          intro x hx; exact hdisjQ' (by simp [hx])
      exact ⟨.seq hTQ hTQ' hQdom hQ'dom, by simpa [translateMSRLAvoid] using havoid⟩
  | forLoop r P ihP =>
      intro avoid
      let F := translateMSRLAvoid (insert r (avoid ∪ P.dom)) P
      let i := freshVar (avoid ∪ ({r} ∪ F.dom ∪ P.dom))
      rcases ihP (insert r (avoid ∪ P.dom)) with ⟨hTP, hdisjF⟩
      have hi : i ∉ avoid ∪ ({r} ∪ F.dom ∪ P.dom) := freshVar_notMem _
      have hi_dom : i ∉ ({r} ∪ F.dom ∪ P.dom) := fun h => hi (Finset.mem_union_right _ h)
      have hi_avoid : i ∉ avoid := fun h => hi (Finset.mem_union_left _ h)
      have hdisj_rP : Disjoint (insert r P.dom) F.lead := by
        rw [Finset.disjoint_left] at hdisjF ⊢
        intro x hx
        apply hdisjF
        simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
        tauto
      have hdisj_avoid : Disjoint avoid (({i} ∪ F.lead) ∪ ∅) := by
        rw [Finset.disjoint_left] at hdisjF ⊢
        intro x hx hmem
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hmem
        rcases hmem with rfl | hlead
        · exact hi_avoid hx
        · exact hdisjF (by simp [hx]) hlead
      exact ⟨.forLoop hTP hi_dom hdisj_rP, by simpa [translateMSRLAvoid, F, i] using hdisj_avoid⟩

/-- Constructive translation `⟦P⟧` from `M-SRL` into `For_est` for any infinite variable set `V`
(Definition 9). -/
noncomputable def translateMSRL [DecidableEq V] [Infinite V] (P : MSRLTerm V) : ForestTerm V :=
  translateMSRLAvoid P.dom P

/-- `translateMSRL P` satisfies Definition 9 (`IsTranslation P (translateMSRL P)`). -/
theorem isTranslation_translateMSRL [DecidableEq V] [Infinite V] (P : MSRLTerm V) :
    IsTranslation P (translateMSRL P) :=
  (translateMSRLAvoid_spec P P.dom).1

/-! ## Simulation Relation (Notation 2) and Completeness Theorem (Theorem 3) -/

/-- Two states agree on a finite set of variables (`σ ≃_P σh` when `S = P.dom`, Notation 2.1). -/
def StateEquivOn (S : Finset V) (σ σh : State V) : Prop :=
  ∀ r ∈ S, σ r = σh r

/-- `σ` is `F`-clean (`c(σ, F)`), assigning `0` to every leading variable of `F` (Notation 2.2). -/
def IsClean [DecidableEq V] (σ : State V) (F : ForestTerm V) : Prop :=
  ∀ x ∈ F.lead, σ x = 0

/-- Simulation relation `σ ⊑_P σh` (Notation 2.3, intended form matching `main.tex:1187`):
`σ` and `σh` agree on `P.dom` and `σh` is `F`-clean (assigns `0` to all leading variables of
`F = ⟦P⟧`). -/
def Simulates [DecidableEq V] (P : MSRLTerm V) (F : ForestTerm V) (σ σh : State V) : Prop :=
  StateEquivOn P.dom σ σh ∧ IsClean σh F

/-- Introduction rule for `Simulates`. -/
theorem simulates_mk [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V} {σ σh : State V}
    (heq : ∀ r ∈ P.dom, σ r = σh r) (hclean : ∀ x ∈ F.lead, σh x = 0) :
    Simulates P F σ σh :=
  ⟨heq, hclean⟩

/-- Agreement on `P.dom` extracted from `Simulates`. -/
theorem Simulates.equiv [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V} {σ σh : State V}
    (h : Simulates P F σ σh) {r : V} (hr : r ∈ P.dom) : σ r = σh r :=
  h.1 r hr

/-- Cleanliness on `F.lead` extracted from `Simulates`. -/
theorem Simulates.clean [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V} {σ σh : State V}
    (h : Simulates P F σ σh) {x : V} (hx : x ∈ F.lead) : σh x = 0 :=
  h.2 x hx

/-- Literal wording of Notation 2.3 (`main.tex:1171`), which accidentally wrote "`σ` is `⟦P⟧`-clean"
instead of "`σh` is `⟦P⟧`-clean". -/
def LiteralSimulates [DecidableEq V] (P : MSRLTerm V) (F : ForestTerm V) (σ σh : State V) : Prop :=
  StateEquivOn P.dom σ σh ∧ IsClean σ F

/-- Counterexample showing that Theorem 3 fails under the literal wording of Notation 2.3
(`LiteralSimulates`, `main.tex:1171`), where `σ` rather than `σh` is required to be `⟦P⟧`-clean. -/
theorem literal_simulates_counterexample :
    ∃ (P : MSRLTerm ℕ) (F : ForestTerm ℕ) (σ τ σh : State ℕ),
      P.IsWF ∧ IsTranslation P F ∧ evalMSRL P σ = τ ∧ LiteralSimulates P F σ σh ∧
      ¬ ∃ τh : State ℕ, EvalF σh F (some τh) := by
  let P : MSRLTerm ℕ := .forLoop 0 (.inc 1)
  let F : ForestTerm ℕ :=
    .seq (.fromTo 2 (.const 0) .false (.var 0) .false (.inc 1 (.const 1))) (.dec 2 (.var 0))
  let σ : State ℕ := fun _ => 0
  let σh : State ℕ := Function.update σ 2 1
  have hWF : P.IsWF := .forLoop (.inc 1) (by simp)
  have hT : IsTranslation P F := .forLoop (.inc 1) (by simp) (by simp)
  have heval : evalMSRL P σ = σ := by
    rw [evalMSRL_forLoop_nonneg (by simp [σ])]
    simp [σ]
  have hlit : LiteralSimulates P F σ σh := by
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [P, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, Finset.mem_insert,
        Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [σ, σh]
    · intro x _
      rfl
  refine ⟨P, F, σ, σ, σh, hWF, hT, heval, hlit, ?_⟩
  rintro ⟨τh, hF⟩
  have hfail_loop :
      EvalF σh (.fromTo 2 (.const 0) .false (.var 0) .false (.inc 1 (.const 1))) none :=
    evalF_fromTo_fwd_fail_bounds (by simp [σh, σ]) (by simp [σh, σ])
  have hfail : EvalF σh F none := evalF_seq_none hfail_loop
  have hcontra := evalF_deterministic hF hfail
  cases hcontra

private theorem loop_fresh_disjoint_facts [DecidableEq V]
    {r i : V} {Q : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation Q F)
    (hi : i ∉ ({r} ∪ F.dom ∪ Q.dom))
    (hrQ : r ∉ Q.wdom)
    (hdisj : Disjoint (insert r Q.dom) F.lead) :
    i ≠ r ∧ i ∉ F.dom ∧ i ∉ Q.dom ∧ i ∉ F.wdom ∧ i ∉ F.lead ∧ r ∉ F.wdom := by
  have hi_ne_r : i ≠ r := fun h => hi (by simp [h])
  have hi_not_Fdom : i ∉ F.dom := fun h => hi (by simp [h])
  have hi_not_Qdom : i ∉ Q.dom := fun h => hi (by simp [h])
  have hi_not_Fwdom : i ∉ F.wdom := fun h => hi_not_Fdom (F.wdom_subset_dom h)
  have hi_not_Flead : i ∉ F.lead := fun h => hi_not_Fwdom (F.lead_subset_wdom h)
  have hr_not_Flead : r ∉ F.lead := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self r Q.dom)
  have hr_not_Fwdom : r ∉ F.wdom := by
    rw [hT.wdom_eq, Finset.mem_union]
    exact not_or.mpr ⟨hrQ, hr_not_Flead⟩
  exact ⟨hi_ne_r, hi_not_Fdom, hi_not_Qdom, hi_not_Fwdom, hi_not_Flead, hr_not_Fwdom⟩

private theorem forwardLoop_simulates_iter [DecidableEq V]
    {r i : V} {Q : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation Q F)
    (hi : i ∉ ({r} ∪ F.dom ∪ Q.dom))
    (hrQ : r ∉ Q.wdom)
    (hdisj : Disjoint (insert r Q.dom) F.lead)
    (ihQ : ∀ {σ τ σh : State V}, evalMSRL Q σ = τ → Simulates Q F σ σh →
      ∃ τh : State V, EvalF σh F (some τh) ∧ Simulates Q F τ τh)
    {v : ℤ} :
    ∀ k : ℕ, ∀ {σ σh : State V},
      Simulates Q F σ σh →
      σh r = v →
      σh i + k = v →
      ∃ τh : State V,
        EvalFExt (some σh) (forwardLoopTerm i .false (.var r) .false F) (some τh) ∧
        Simulates Q F ((evalMSRL Q)^[k] σ) τh ∧
        τh i = v ∧ τh r = v := by
  rcases loop_fresh_disjoint_facts hT hi hrQ hdisj with
    ⟨hi_ne_r, _, hi_not_Qdom, hi_not_Fwdom, hi_not_Flead, hr_not_Fwdom⟩
  intro k
  induction k with
  | zero =>
      intro σ σh hsim hrv hiv
      have hiEq : σh i = evalA σh (.var r) := by
        simp only [evalA_var]
        omega
      refine ⟨σh, evalFExt_forwardLoop_base (Or.inl hiEq), hsim, by omega, hrv⟩
  | succ k ihk =>
      intro σ σh hsim hrv hiv
      rcases ihQ rfl hsim with ⟨μh, hF, hsim_μ⟩
      have hμi : μh i = σh i := read_only_preservation hF hi_not_Fwdom
      have hμr : μh r = v := (read_only_preservation hF hr_not_Fwdom).trans hrv
      let μh' : State V := Function.update μh i (μh i + 1)
      have hsim_μ' : Simulates Q F (evalMSRL Q σ) μh' := by
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hne : x ≠ i := fun hEq => hi_not_Qdom (hEq ▸ hx)
          simpa [μh', Function.update, hne] using hsim_μ.1 x hx
        · have hne : x ≠ i := fun hEq => hi_not_Flead (hEq ▸ hx)
          simpa [μh', Function.update, hne] using hsim_μ.2 x hx
      have hμ'r : μh' r = v := by simp [μh', hi_ne_r.symm, hμr]
      have hμ'i : μh' i + (k : ℤ) = v := by
        have : μh' i = σh i + 1 := by simp [μh', hμi]
        omega
      rcases ihk hsim_μ' hμ'r hμ'i with ⟨τh, hrest, hsim_τ, hτi, hτr⟩
      have hneq : σh i ≠ evalA σh (.var r) := by
        simp only [evalA_var]
        omega
      have hstep : EvalFExt (some σh) (forwardLoopTerm i .false (.var r) .false F) (some τh) :=
        evalFExt_forwardLoop_step hneq (by simp) hF (by simp) hrest
      refine ⟨τh, hstep, ?_, hτi, hτr⟩
      simpa only [Function.iterate_succ_apply] using hsim_τ

private theorem backwardLoop_simulates_iter [DecidableEq V]
    {r i : V} {Q : MSRLTerm V} {F : ForestTerm V}
    (hT : IsTranslation Q F)
    (hi : i ∉ ({r} ∪ F.dom ∪ Q.dom))
    (hrQ : r ∉ Q.wdom)
    (hdisj : Disjoint (insert r Q.dom) F.lead)
    (ihQinv : ∀ {σ τ σh : State V}, evalMSRL Q.inv σ = τ → Simulates Q F σ σh →
      ∃ τh : State V, EvalF σh F.inv (some τh) ∧ Simulates Q F τ τh)
    {v : ℤ} :
    ∀ k : ℕ, ∀ {σ σh : State V},
      Simulates Q F σ σh →
      σh r = v →
      σh i - k = v →
      ∃ τh : State V,
        EvalFExt (some σh) (backwardLoopTerm i .false (.var r) .false F) (some τh) ∧
        Simulates Q F ((evalMSRL Q.inv)^[k] σ) τh ∧
        τh i = v ∧ τh r = v := by
  rcases loop_fresh_disjoint_facts hT hi hrQ hdisj with
    ⟨hi_ne_r, _, hi_not_Qdom, hi_not_Fwdom, hi_not_Flead, hr_not_Fwdom⟩
  have hi_not_Finv_wdom : i ∉ F.inv.wdom := by simpa only [ForestTerm.wdom_inv] using hi_not_Fwdom
  have hr_not_Finv_wdom : r ∉ F.inv.wdom := by simpa only [ForestTerm.wdom_inv] using hr_not_Fwdom
  intro k
  induction k with
  | zero =>
      intro σ σh hsim hrv hiv
      have hiEq : σh i = evalA σh (.var r) := by
        simp only [evalA_var]
        omega
      refine ⟨σh, evalFExt_backwardLoop_base (Or.inl hiEq), hsim, by omega, hrv⟩
  | succ k ihk =>
      intro σ σh hsim hrv hiv
      let σh' : State V := Function.update σh i (σh i - 1)
      have hsim' : Simulates Q F σ σh' := by
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hne : x ≠ i := fun hEq => hi_not_Qdom (hEq ▸ hx)
          simpa [σh', Function.update, hne] using hsim.1 x hx
        · have hne : x ≠ i := fun hEq => hi_not_Flead (hEq ▸ hx)
          simpa [σh', Function.update, hne] using hsim.2 x hx
      rcases ihQinv rfl hsim' with ⟨μh, hFinv, hsim_μ⟩
      have hμi : μh i = σh i - 1 := by
        have := read_only_preservation hFinv hi_not_Finv_wdom
        simpa [σh'] using this
      have hμr : μh r = v := by
        have h1 := read_only_preservation hFinv hr_not_Finv_wdom
        have h2 : σh' r = v := by simp [σh', hi_ne_r.symm, hrv]
        exact h1.trans h2
      have hμi_dist : μh i - (k : ℤ) = v := by omega
      rcases ihk hsim_μ hμr hμi_dist with ⟨τh, hrest, hsim_τ, hτi, hτr⟩
      have hneq : σh i ≠ evalA σh (.var r) := by
        simp only [evalA_var]
        omega
      have hstep : EvalFExt (some σh) (backwardLoopTerm i .false (.var r) .false F) (some τh) :=
        evalFExt_backwardLoop_step hneq (by simp) hFinv (by simp) hrest
      refine ⟨τh, hstep, ?_, hτi, hτr⟩
      simpa only [Function.iterate_succ_apply] using hsim_τ

/-- **Theorem 3 (`theorem:Soundness of forest w.r.t. MSRL`, `main.tex:1176-1179`)**:
`For_est` is complete with respect to Matos' `M-SRL`. For every well-formed `P ∈ M-SRL`, every
valid translation `F` of `P` (Definition 9), and every state `σh` simulating `σ` w.r.t. `P`,
evaluating `F` from `σh` succeeds with a state `τh` simulating `evalMSRL P σ` w.r.t. `P`. -/
theorem forest_complete_wrt_msrl [DecidableEq V] {P : MSRLTerm V} {F : ForestTerm V}
    (hP : P.IsWF) (hT : IsTranslation P F) {σ τ σh : State V}
    (heval : evalMSRL P σ = τ) (hsim : Simulates P F σ σh) :
    ∃ τh : State V, EvalF σh F (some τh) ∧ Simulates P F τ τh := by
  subst heval
  induction hT generalizing σ σh with
  | inc r =>
      refine ⟨Function.update σh r (σh r + 1), ?_, ?_, ?_⟩
      · simpa only [evalA_const] using evalF_inc σh r (.const 1)
      · intro x hx
        have hxr : x = r := by simpa using hx
        subst hxr
        have hr : σ x = σh x := hsim.1 x (by simp)
        simp [hr]
      · intro x hx
        simp at hx
  | dec r =>
      refine ⟨Function.update σh r (σh r - 1), ?_, ?_, ?_⟩
      · simpa only [evalA_const] using evalF_dec σh r (.const 1)
      · intro x hx
        have hxr : x = r := by simpa using hx
        subst hxr
        have hr : σ x = σh x := hsim.1 x (by simp)
        simp [hr]
      · intro x hx
        simp at hx
  | @seq Q Q' F F' hTQ hTQ' hdisjQ hdisjQ' ihQ ihQ' =>
      cases hP with
      | seq hQ hQ' =>
          have hsimQ : Simulates Q F σ σh := by
            refine ⟨fun x hx => hsim.1 x (by simp [hx]), fun x hx => hsim.2 x (by simp [hx])⟩
          rcases ihQ hQ hsimQ with ⟨μh, hF, hsim_μ⟩
          have hsimQ' : Simulates Q' F' (evalMSRL Q σ) μh := by
            refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · by_cases hxQ : x ∈ Q.dom
              · exact hsim_μ.1 x hxQ
              · have hxQw : x ∉ Q.wdom := fun hw => hxQ (Q.wdom_subset_dom hw)
                have hxFl : x ∉ F.lead :=
                  Finset.disjoint_left.mp hdisjQ (Finset.mem_union_right _ hx)
                have hxFw : x ∉ F.wdom := by
                  rw [hTQ.wdom_eq, Finset.mem_union]
                  exact not_or.mpr ⟨hxQw, hxFl⟩
                rw [msrl_read_only_preservation Q σ hxQw, read_only_preservation hF hxFw]
                exact hsim.1 x (by simp [hx])
            · by_cases hxFl : x ∈ F.lead
              · exact hsim_μ.2 x hxFl
              · have hxQ : x ∉ Q.dom := fun hmem =>
                  Finset.disjoint_left.mp hdisjQ' (Finset.mem_union_left _ hmem) hx
                have hxQw : x ∉ Q.wdom := fun hw => hxQ (Q.wdom_subset_dom hw)
                have hxFw : x ∉ F.wdom := by
                  rw [hTQ.wdom_eq, Finset.mem_union]
                  exact not_or.mpr ⟨hxQw, hxFl⟩
                rw [read_only_preservation hF hxFw]
                exact hsim.2 x (by simp [hx])
          rcases ihQ' hQ' hsimQ' with ⟨τh, hF', hsim_τ⟩
          refine ⟨τh, evalF_seq_some hF hF', fun x hx => ?_, fun x hx => ?_⟩
          · simp only [MSRLTerm.dom_seq, Finset.mem_union] at hx
            by_cases hxQ' : x ∈ Q'.dom
            · exact hsim_τ.1 x hxQ'
            · have hxQ : x ∈ Q.dom := hx.resolve_right hxQ'
              have hxQ'w : x ∉ Q'.wdom := fun hw => hxQ' (Q'.wdom_subset_dom hw)
              have hxF'l : x ∉ F'.lead :=
                Finset.disjoint_left.mp hdisjQ' (Finset.mem_union_left _ hxQ)
              have hxF'w : x ∉ F'.wdom := by
                rw [hTQ'.wdom_eq, Finset.mem_union]
                exact not_or.mpr ⟨hxQ'w, hxF'l⟩
              simp only [evalMSRL_seq]
              rw [msrl_read_only_preservation Q' _ hxQ'w, read_only_preservation hF' hxF'w]
              exact hsim_μ.1 x hxQ
          · simp only [ForestTerm.lead_seq, Finset.mem_union] at hx
            by_cases hxF'l : x ∈ F'.lead
            · exact hsim_τ.2 x hxF'l
            · have hxFl : x ∈ F.lead := hx.resolve_right hxF'l
              have hxQ' : x ∉ Q'.dom := fun hmem =>
                Finset.disjoint_left.mp hdisjQ (Finset.mem_union_right _ hmem) hxFl
              have hxQ'w : x ∉ Q'.wdom := fun hw => hxQ' (Q'.wdom_subset_dom hw)
              have hxF'w : x ∉ F'.wdom := by
                rw [hTQ'.wdom_eq, Finset.mem_union]
                exact not_or.mpr ⟨hxQ'w, hxF'l⟩
              rw [read_only_preservation hF' hxF'w]
              exact hsim_μ.2 x hxFl
  | @forLoop r i Q F hTQ hi hdisj ihQ =>
      cases hP with
      | forLoop hQ hrQ =>
          rcases loop_fresh_disjoint_facts hTQ hi hrQ hdisj with
            ⟨hi_ne_r, _, hi_not_Qdom, _, hi_not_Flead, _⟩
          have hσi : σh i = 0 := hsim.2 i (by simp)
          have hσr : σ r = σh r := hsim.1 r (by simp)
          have hsimQ : Simulates Q F σ σh := by
            refine ⟨fun x hx => hsim.1 x (by simp [hx]), fun x hx => hsim.2 x (by simp [hx])⟩
          have hihQ : ∀ {s t sh : State V}, evalMSRL Q s = t → Simulates Q F s sh →
              ∃ th : State V, EvalF sh F (some th) ∧ Simulates Q F t th := by
            intro s t sh hEq hs
            subst hEq
            exact ihQ hQ hs
          by_cases hv : 0 ≤ σ r
          · have hv' : 0 ≤ σh r := by omega
            have hdist : σh i + ((σ r).toNat : ℤ) = σh r := by omega
            rcases forwardLoop_simulates_iter hTQ hi hrQ hdisj hihQ (σ r).toNat hsimQ rfl hdist
              with ⟨τh', hloop, hsim_τ', hτ'i, hτ'r⟩
            have hfromTo : EvalF σh (.fromTo i (.const 0) .false (.var r) .false F) (some τh') :=
              evalF_fromTo_fwd (by simp [hv']) (by simp [hσi]) (by simp [hσi, hv'])
                (Or.inl (by simp [hσi])) hloop
            let τh : State V := Function.update τh' i (τh' i - evalA τh' (.var r))
            have hdec : EvalF τh' (.dec i (.var r)) (some τh) := evalF_dec τh' i (.var r)
            refine ⟨τh, evalF_seq_some hfromTo hdec, fun x hx => ?_, fun x hx => ?_⟩
            · rw [evalMSRL_forLoop_nonneg hv]
              simp only [MSRLTerm.dom_forLoop, Finset.mem_insert] at hx
              rcases hx with hxr | hxQ
              · subst hxr
                have hiter_r : ((evalMSRL Q)^[(σ x).toNat] σ) x = σ x := by
                  generalize (σ x).toNat = k
                  induction k with
                  | zero => rfl
                  | succ k ihk =>
                      rw [Function.iterate_succ_apply', msrl_read_only_preservation Q _ hrQ, ihk]
                rw [hiter_r, hσr]
                simp [τh, hi_ne_r.symm, hτ'r]
              · have hne : x ≠ i := fun hEq => hi_not_Qdom (hEq ▸ hxQ)
                simpa [τh, Function.update, hne] using hsim_τ'.1 x hxQ
            · simp only [ForestTerm.lead_seq, ForestTerm.lead_fromTo, ForestTerm.lead_dec,
                Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx
              rcases hx with rfl | hxF
              · simp [τh, hτ'i, hτ'r]
              · have hne : x ≠ i := fun hEq => hi_not_Flead (hEq ▸ hxF)
                simpa [τh, Function.update, hne] using hsim_τ'.2 x hxF
          · have hvlt : σ r < 0 := by omega
            have hvlt' : σh r < 0 := by omega
            have hihQinv : ∀ {s t sh : State V}, evalMSRL Q.inv s = t → Simulates Q F s sh →
                ∃ th : State V, EvalF sh F.inv (some th) ∧ Simulates Q F t th := by
              intro s t sh hEq hs
              let th : State V := fun x => if x ∈ Q.dom then t x else sh x
              have ht_sim : Simulates Q F t th := by
                refine ⟨fun x hx => by simp [th, hx], fun x hx => ?_⟩
                have hxQ : x ∉ Q.dom := fun hmem =>
                  Finset.disjoint_left.mp hTQ.dom_disjoint_lead hmem hx
                simp [th, hxQ, hs.2 x hx]
              have hrev_msrl : evalMSRL Q t = s := (msrl_reversibility hQ t s).mpr hEq
              rcases ihQ hQ ht_sim with ⟨sh', hF_ts, hs'_sim⟩
              rw [hrev_msrl] at hs'_sim
              have hs'_eq : sh' = sh := by
                ext x
                by_cases hxQ : x ∈ Q.dom
                · exact (hs'_sim.1 x hxQ).symm.trans (hs.1 x hxQ)
                · by_cases hxFl : x ∈ F.lead
                  · exact (hs'_sim.2 x hxFl).trans (hs.2 x hxFl).symm
                  · have hxFw : x ∉ F.wdom := by
                      rw [hTQ.wdom_eq, Finset.mem_union]
                      exact not_or.mpr ⟨fun hw => hxQ (Q.wdom_subset_dom hw), hxFl⟩
                    rw [read_only_preservation hF_ts hxFw]
                    simp [th, hxQ]
              rw [hs'_eq] at hF_ts
              exact ⟨th, (forest_reversibility (hTQ.isWF hQ) th sh).mp hF_ts, ht_sim⟩
            have hdist : σh i - ((-σ r).toNat : ℤ) = σh r := by omega
            rcases backwardLoop_simulates_iter hTQ hi hrQ hdisj hihQinv (-σ r).toNat hsimQ rfl
              hdist with ⟨τh', hloop, hsim_τ', hτ'i, hτ'r⟩
            have hfromTo : EvalF σh (.fromTo i (.const 0) .false (.var r) .false F) (some τh') :=
              evalF_fromTo_bwd (by simp [hvlt']) (by simp [hσi, hvlt'.le]) (by simp [hσi])
                (Or.inl (by simp [hσi])) hloop
            let τh : State V := Function.update τh' i (τh' i - evalA τh' (.var r))
            have hdec : EvalF τh' (.dec i (.var r)) (some τh) := evalF_dec τh' i (.var r)
            refine ⟨τh, evalF_seq_some hfromTo hdec, fun x hx => ?_, fun x hx => ?_⟩
            · rw [evalMSRL_forLoop_neg hvlt]
              simp only [MSRLTerm.dom_forLoop, Finset.mem_insert] at hx
              rcases hx with hxr | hxQ
              · subst hxr
                have hrQinv : x ∉ Q.inv.wdom := by simpa only [MSRLTerm.wdom_inv] using hrQ
                have hiter_r : ((evalMSRL Q.inv)^[(-σ x).toNat] σ) x = σ x := by
                  generalize (-σ x).toNat = k
                  induction k with
                  | zero => rfl
                  | succ k ihk =>
                      rw [Function.iterate_succ_apply',
                        msrl_read_only_preservation Q.inv _ hrQinv, ihk]
                rw [hiter_r, hσr]
                simp [τh, hi_ne_r.symm, hτ'r]
              · have hne : x ≠ i := fun hEq => hi_not_Qdom (hEq ▸ hxQ)
                simpa [τh, Function.update, hne] using hsim_τ'.1 x hxQ
            · simp only [ForestTerm.lead_seq, ForestTerm.lead_fromTo, ForestTerm.lead_dec,
                Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx
              rcases hx with rfl | hxF
              · simp [τh, hτ'i, hτ'r]
              · have hne : x ≠ i := fun hEq => hi_not_Flead (hEq ▸ hxF)
                simpa [τh, Function.update, hne] using hsim_τ'.2 x hxF

/-- Instantiation of Theorem 3 at the canonical constructive translation `translateMSRL P`. -/
theorem forest_complete_wrt_msrl_translate [DecidableEq V] [Infinite V] {P : MSRLTerm V}
    (hP : P.IsWF) {σ τ σh : State V}
    (heval : evalMSRL P σ = τ) (hsim : Simulates P (translateMSRL P) σ σh) :
    ∃ τh : State V, EvalF σh (translateMSRL P) (some τh) ∧ Simulates P (translateMSRL P) τ τh :=
  forest_complete_wrt_msrl hP (isTranslation_translateMSRL P) heval hsim

end

end Papers.arxiv_2402_19012
