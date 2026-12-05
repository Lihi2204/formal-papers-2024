module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Brügge, "Liquid Amortization:
   Proving Amortized Complexity with LiquidHaskell (Functional Pearl)", arXiv:2407.13671,
   https://arxiv.org/abs/2407.13671, DOI: https://doi.org/10.1145/3677999.3678282. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2407_13671.Amortized

/-!
# Case Study 1: Stack with Multipop

This module formalizes Section 4 (`main.tex:258–368`) of Jan van Brügge,
*Liquid Amortization: Proving Amortized Complexity with LiquidHaskell (Functional Pearl)*
(`arXiv:2407.13671`): a purely functional stack supporting `push` and `multipop`, its stack-height
potential `phi`, recursive timing functions `pushT` and `multipopT`, constant `O(1)` amortized
complexity theorems `pushP` and `multipopP`, list-model functional correctness, a linear worst-case
single-operation witness, and a full adaptive-client `Cslib.DataStructure.Amortized` certificate
with uniform constant charge `2`. All theorems are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2407_13671.Stack`: functional stack (`empty | elem x s`, `main.tex:265`), with
  `push` (`main.tex:268–269`), `multipop` (`main.tex:272–280`), potential `phi`
  (`main.tex:288–292`), timing functions `pushT` (`main.tex:294–298`) and `multipopT`
  (`main.tex:301–307`), and list equivalence `equivList`.
* `Papers.arxiv_2407_13671.MultipopStackOp`, `Papers.arxiv_2407_13671.multipopStackSpec`,
  `Papers.arxiv_2407_13671.multipopStackImpl`: deterministic `Cslib.DataStructure` specification
  and step-cost-instrumented implementation of a stack with `push` and `multipop`.

## Main results

* `Papers.arxiv_2407_13671.Stack.pushP`: `pushT x s + phi (push x s) - phi s ≤ 2`
  (`main.tex:315–325`).
* `Papers.arxiv_2407_13671.Stack.multipopP`: `multipopT k s + phi (multipop k s).2 - phi s ≤ 2`
  (`main.tex:332–364`).
* `Papers.arxiv_2407_13671.Stack.multipopT_eq`,
  `Papers.arxiv_2407_13671.Stack.multipopT_self`: exact cost `1 + min k s.phi` and linear `1 + n`
  single-operation worst case (`main.tex:131`).
* `Papers.arxiv_2407_13671.multipopStack_amortized`,
  `Papers.arxiv_2407_13671.multipopStack_client_empty_le`: upstream
  `Cslib.DataStructure.Amortized` certificate proving that every adaptive client performing `m`
  `push`/`multipop` operations from `Stack.empty` has total actual cost at most `2 * m`.
* `Papers.arxiv_2407_13671.stack_nonvacuity`: concrete non-degenerate multi-element execution
  witnessing linear single-step `multipop` cost alongside the constant amortized bound.
-/

public section

namespace Papers.arxiv_2407_13671

open Cslib.DataStructure

universe u

/-- Purely functional stack data type `data Stack a = Empty | Elem a (Stack a)`
(`main.tex:265`). -/
inductive Stack (α : Type u) : Type u where
  /-- The empty stack. -/
  | empty : Stack α
  /-- A stack with top element `head` above remaining stack `tail`. -/
  | elem (head : α) (tail : Stack α) : Stack α
  deriving DecidableEq, Repr

namespace Stack

variable {α : Type u}

instance instInhabited : Inhabited (Stack α) := ⟨.empty⟩

/-- Convert a `Stack α` to its top-to-bottom `List α`. -/
@[expose] def toList : Stack α → List α
  | .empty => []
  | .elem x s => x :: toList s

/-- Construct a `Stack α` from a top-to-bottom `List α`. -/
@[expose] def ofList : List α → Stack α
  | [] => .empty
  | x :: xs => .elem x (ofList xs)

@[simp]
theorem toList_empty : (.empty : Stack α).toList = [] := rfl

@[simp]
theorem toList_elem (x : α) (s : Stack α) : (elem x s).toList = x :: s.toList := rfl

/-- Canonical equivalence between `Stack α` and `List α`. -/
def equivList (α : Type u) : Stack α ≃ List α where
  toFun := toList
  invFun := ofList
  left_inv :=
    let rec goL : ∀ s : Stack α, ofList (toList s) = s
      | .empty => rfl
      | .elem x s => congrArg (Stack.elem x) (goL s)
    goL
  right_inv :=
    let rec goR : ∀ xs : List α, toList (ofList xs) = xs
      | [] => rfl
      | x :: xs => congrArg (x :: ·) (goR xs)
    goR

/-- Push a new element onto the top of a stack (`main.tex:267–269`). -/
@[expose] def push (x : α) (s : Stack α) : Stack α :=
  .elem x s

@[simp]
theorem toList_push (x : α) (s : Stack α) : (push x s).toList = x :: s.toList := rfl

/-- Pop up to `k` elements from the top of a stack, returning the list of popped elements together
with the remaining stack (`main.tex:271–280`). -/
@[expose] def multipop : ℕ → Stack α → List α × Stack α
  | _, .empty => ([], .empty)
  | 0, s => ([], s)
  | n + 1, .elem x s =>
    let res := multipop n s
    (x :: res.1, res.2)

@[simp]
theorem multipop_empty (k : ℕ) : multipop k (.empty : Stack α) = ([], .empty) := by
  cases k <;> rfl

@[simp]
theorem multipop_zero (s : Stack α) : multipop 0 s = ([], s) := by
  cases s <;> rfl

@[simp]
theorem multipop_succ_elem (n : ℕ) (x : α) (s : Stack α) :
    multipop (n + 1) (.elem x s) = (x :: (multipop n s).1, (multipop n s).2) := rfl

/-- `multipop k s` returns `s.toList.take k` as its popped prefix. -/
@[simp]
theorem fst_multipop (k : ℕ) (s : Stack α) : (multipop k s).1 = s.toList.take k := by
  induction k generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | empty => simp
    | elem x s => simp [ih s]

/-- `multipop k s` leaves a residual stack representing `s.toList.drop k`. -/
@[simp]
theorem toList_snd_multipop (k : ℕ) (s : Stack α) :
    (multipop k s).2.toList = s.toList.drop k := by
  induction k generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | empty => simp
    | elem x s => simp [ih s]

/-- Stack-height potential function `phi :: Stack a -> Nat` (`main.tex:288–292`). -/
@[expose] def phi : Stack α → ℕ
  | .empty => 0
  | .elem _ s => 1 + phi s

@[simp]
theorem phi_empty : (.empty : Stack α).phi = 0 := rfl

@[simp]
theorem phi_elem (x : α) (s : Stack α) : (elem x s).phi = 1 + s.phi := rfl

@[simp]
theorem phi_eq_length_toList (s : Stack α) : s.phi = s.toList.length := by
  induction s with
  | empty => rfl
  | elem _ s ih => simp [ih, Nat.add_comm]

/-- Potential validity (`main.tex:149, 289`): `phi Empty = 0` and `0 ≤ (phi s : ℤ)` for all `s`. -/
theorem phi_nonneg (s : Stack α) : 0 ≤ (s.phi : ℤ) :=
  Int.natCast_nonneg s.phi

/-- Actual step-cost function `pushT :: a -> Stack a -> { x : Int | x >= 1 }`
(`main.tex:294–298`). -/
@[expose] def pushT (_ : α) (_ : Stack α) : ℕ := 1

/-- Positivity refinement `pushT x s ≥ 1` (`main.tex:296`). -/
theorem one_le_pushT (x : α) (s : Stack α) : 1 ≤ pushT x s := le_rfl

/-- Actual step-cost function `multipopT :: Nat -> Stack a -> { x : Int | x >= 1 }`
(`main.tex:301–307`). -/
@[expose] def multipopT : ℕ → Stack α → ℕ
  | _, .empty => 1
  | 0, _ => 1
  | n + 1, .elem _ s => 1 + multipopT n s

@[simp]
theorem multipopT_empty (k : ℕ) : multipopT k (.empty : Stack α) = 1 := by
  cases k <;> rfl

@[simp]
theorem multipopT_zero (s : Stack α) : multipopT 0 s = 1 := by
  cases s <;> rfl

@[simp]
theorem multipopT_succ_elem (n : ℕ) (x : α) (s : Stack α) :
    multipopT (n + 1) (.elem x s) = 1 + multipopT n s := rfl

/-- Positivity refinement `multipopT k s ≥ 1` (`main.tex:303`). -/
theorem one_le_multipopT (k : ℕ) (s : Stack α) : 1 ≤ multipopT k s := by
  cases k with
  | zero => simp
  | succ n => cases s <;> simp

/-- Closed-form actual runtime of `multipop k s`: `1 + min k s.phi`. -/
theorem multipopT_eq (k : ℕ) (s : Stack α) : multipopT k s = 1 + min k s.phi := by
  induction k generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | empty => simp
    | elem x s =>
      simp only [multipopT_succ_elem, ih s, phi_elem]
      omega

/-- Linear `O(n)` worst-case single-step runtime of `multipop` when popping the entire stack
(`main.tex:131`). -/
theorem multipopT_self (s : Stack α) : multipopT s.phi s = 1 + s.phi := by
  simp [multipopT_eq]

/-- Exact amortized cost of `push`: `pushT x s + phi (push x s) - phi s = 2`
(`main.tex:319–325`). -/
theorem push_amortized_eq (x : α) (s : Stack α) :
    (pushT x s : ℤ) + (push x s).phi - s.phi = 2 := by
  simp only [pushT, push, phi_elem]
  omega

/-- Natural-number potential bound for `push`. -/
theorem pushT_add_phi_le (x : α) (s : Stack α) :
    pushT x s + (push x s).phi ≤ 2 + s.phi := by
  simp only [pushT, push, phi_elem]
  omega

/-- Amortized complexity theorem `pushP` (`main.tex:315–325`):
`pushT x s + phi (push x s) - phi s ≤ 2`. -/
theorem pushP (x : α) (s : Stack α) :
    (pushT x s : ℤ) + (push x s).phi - s.phi ≤ 2 := by
  rw [push_amortized_eq]

/-- Exact amortized cost of `multipop`: every `multipop k s` has amortized cost `1`, because each
popped element's step cost is canceled by the unit decrease in stack height (`main.tex:344–364`). -/
theorem multipop_amortized_eq (k : ℕ) (s : Stack α) :
    (multipopT k s : ℤ) + (multipop k s).2.phi - s.phi = 1 := by
  induction k generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | empty => simp
    | elem x s =>
      have h := ih s
      simp only [multipopT_succ_elem, multipop_succ_elem, phi_elem]
      omega

/-- Natural-number potential bound for `multipop`. -/
theorem multipopT_add_phi_le (k : ℕ) (s : Stack α) :
    multipopT k s + (multipop k s).2.phi ≤ 2 + s.phi := by
  have h := multipop_amortized_eq k s
  omega

/-- Amortized complexity theorem `multipopP` (`main.tex:332–364`):
`multipopT k s + phi (snd (multipop k s)) - phi s ≤ 2`. -/
theorem multipopP (k : ℕ) (s : Stack α) :
    (multipopT k s : ℤ) + (multipop k s).2.phi - s.phi ≤ 2 := by
  have h := multipop_amortized_eq k s
  omega

end Stack

/-! ### Adaptive-Client `Cslib.DataStructure.Amortized` Realization -/

/-- Operations supported by a stack with `push` and `multipop` (`main.tex:265–281`). -/
inductive MultipopStackOp (α : Type u) : Type u where
  /-- Push an element onto the stack. -/
  | push (x : α) : MultipopStackOp α
  /-- Pop up to `k` elements from the stack. -/
  | multipop (k : ℕ) : MultipopStackOp α
  deriving DecidableEq, Repr

/-- Deterministic `Cslib.DataStructure.StateTransitionSpec` for a stack with `push` and
`multipop`, modeled by its top-to-bottom `List α`. -/
abbrev multipopStackSpec (α : Type u) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := List α)
    (Op := MultipopStackOp α)
    (Result := fun
      | .push _ => PUnit.{u + 1}
      | .multipop _ => List α)
    (fun s o ↦ match o with
      | .push x => (x :: s, PUnit.unit)
      | .multipop k => (s.drop k, s.take k))

/-- Single-operation native execution step on `Stack α`, recording `pushT` / `multipopT`. -/
@[expose] def multipopStackStep {α : Type u} (c : Stack α) (o : MultipopStackOp α) :
    StepResult (Stack α) (ULift.{u} ℕ) ((multipopStackSpec α).Result o) :=
  match o with
  | .push x => ⟨c.push x, PUnit.unit, .up (c.pushT x)⟩
  | .multipop k =>
    let res := c.multipop k
    ⟨res.2, res.1, .up (c.multipopT k)⟩

/-- Native execution relation for `multipopStackSpec α` backed by `Stack α`. -/
abbrev multipopStackExec (α : Type u) :
    Execution (multipopStackSpec α) (Stack α) (ULift.{u} ℕ) :=
  Execution.ofStep multipopStackStep

/-- Representation-preserving implementation of `multipopStackSpec α` by `Stack α`. -/
@[expose] def multipopStackImpl (α : Type u) :
    StateTransitionImpl (multipopStackSpec α) (multipopStackExec α) :=
  StateTransitionImpl.ofStep (D := multipopStackSpec α) (fun s c ↦ s = c.toList)
    multipopStackStep fun {_ c} o hr _ ↦ by
      subst hr
      cases o with
      | push x => exact ⟨rfl, rfl⟩
      | multipop k => exact ⟨c.fst_multipop k, (c.toList_snd_multipop k).symm⟩

/-- Upstream `Cslib.DataStructure.Amortized` certificate for Section 4 (`main.tex:315–365`):
every `push` and `multipop` operation has constant amortized charge `2` under potential
`Stack.phi`. -/
theorem multipopStack_amortized (α : Type u) :
    Amortized (multipopStackImpl α) ULift.down (fun _ c ↦ c.phi) (fun _ _ ↦ 2) :=
  Amortized.ofFn fun {_ c o _ _ _} _ _ he ↦ by
    cases o with
    | push x =>
      rcases he with ⟨rfl, rfl, rfl⟩
      exact c.pushT_add_phi_le x
    | multipop k =>
      rcases he with ⟨rfl, rfl, rfl⟩
      exact c.multipopT_add_phi_le k

/-- For any adaptive client `p` executing `m` `push` and `multipop` operations starting from the
empty stack `Stack.empty`, total actual runtime is bounded by `2 * m` (`main.tex:141–149,
315–365`). -/
theorem multipopStack_client_empty_le {α β : Type u}
    {p : (multipopStackSpec α).Client β} {c' : Stack α} {b : β} {traces : List (ULift.{u} ℕ)}
    (he : Executes (multipopStackExec α) p .empty b c' traces) :
    total ULift.down traces ≤ ((multipopStackSpec α).clientHistory [] p).length * 2 := by
  have hr : (multipopStackImpl α).rep [] .empty := rfl
  have hv : (multipopStackSpec α).ValidHistory [] ((multipopStackSpec α).clientHistory [] p) :=
    (multipopStackSpec α).validHistory_of_forall_valid (fun _ _ ↦ trivial) _ _
  have hbound := (multipopStack_amortized α).client_const hr hv he
  simp only [Stack.phi_empty, Nat.add_zero] at hbound
  omega

/-- Concrete non-degenerate joint witness for Section 4: pushing five elements onto `Stack.empty`
and running `multipop 5` followed by `multipop 5` incurs a linear single-step cost of `6` on the
first `multipop`, cost `1` on the second `multipop`, and cumulative cost `12 ≤ 2 * 7`. -/
theorem stack_nonvacuity :
    let s₅ := Stack.push 5 (Stack.push 4 (Stack.push 3 (Stack.push 2 (Stack.push 1 .empty))))
    let r₁ := Stack.multipop 5 s₅
    let r₂ := Stack.multipop 5 r₁.2
    s₅.phi = 5 ∧
      r₁.1 = [5, 4, 3, 2, 1] ∧
      Stack.multipopT 5 s₅ = 6 ∧
      Stack.multipopT 5 r₁.2 = 1 ∧
      (Stack.multipopT 5 s₅ : ℤ) + r₁.2.phi - s₅.phi ≤ 2 ∧
      5 * 1 + Stack.multipopT 5 s₅ + Stack.multipopT 5 r₂.2 ≤ 2 * 7 := by
  decide

end Papers.arxiv_2407_13671
