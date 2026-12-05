module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16997.Prelim

/-!
# Operational Semantics and Fuel-Bounded Evaluation of IMP

This module formalizes the state representation, big-step operational semantics
(`Eq:while-sem-recursive`), primitive-recursive fuel-bounded interpreter, and Winskel's
while-loop lemma (`lem:while-sem`) for the imperative target language `IMP` from Section 2.2
(`2prelim.tex`) of Jinwoo Kim, *"Program Synthesis is $\Sigma_3^0$-Complete"*
(`arXiv:2405.16997`).

## Main definitions

* `Papers.arxiv_2405_16997.State`: normalized finite-support integer state (`ℕ →₀ ℤ`).
* `Papers.arxiv_2405_16997.evalAExp`, `evalBExp`, `EvalStmt`: big-step semantics of `IMP`.
* `Papers.arxiv_2405_16997.execStmt`: fuel-bounded evaluator.

## Main results

* `Papers.arxiv_2405_16997.evalStmt_deterministic`: determinism of `EvalStmt`.
* `Papers.arxiv_2405_16997.evalStmt_iff_exists_execStmt`: equivalence of big-step semantics and
  fuel-bounded evaluation.
* `Papers.arxiv_2405_16997.primrec_evalAExp`, `primrec_evalBExp`, `primrec_execStmt`:
  primitive recursiveness of expression and fuel-bounded statement evaluation.
* `Papers.arxiv_2405_16997.evalStmt_while_iff_exists_seq`,
  `Papers.arxiv_2405_16997.evalStmt_while_iff_exists_beta`: Winskel's while-loop lemma
  (`lem:while-sem`).
-/

public section

open Encodable Denumerable

namespace Papers.arxiv_2405_16997

/-! ### Program states -/

private def trimZeros : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    let ys := trimZeros xs
    if ys = [] ∧ x = 0 then [] else x :: ys

private theorem trimZeros_no_trailing_zero : ∀ l : List ℤ, (trimZeros l).getLast? ≠ some 0
  | [] => by simp [trimZeros]
  | x :: xs => by
    simp only [trimZeros]
    split_ifs with h
    · simp
    · cases hys : trimZeros xs with
      | nil =>
        have hx : x ≠ 0 := by intro hx0; exact h ⟨hys, hx0⟩
        simp [hx]
      | cons y ys' =>
        have ih := trimZeros_no_trailing_zero xs
        rw [hys] at ih
        simpa [List.getLast?_cons_cons] using ih

private theorem getD_trimZeros : ∀ (l : List ℤ) (v : ℕ), (trimZeros l).getD v 0 = l.getD v 0
  | [], _ => rfl
  | x :: xs, v => by
    simp only [trimZeros]
    split_ifs with h
    · rcases h with ⟨hys, rfl⟩
      cases v with
      | zero => rfl
      | succ k =>
        have ih := getD_trimZeros xs k
        rw [hys] at ih
        simpa using ih
    · cases v with
      | zero => rfl
      | succ k => simpa using getD_trimZeros xs k

private theorem trimZeros_eq_self : ∀ {l : List ℤ}, l.getLast? ≠ some 0 → trimZeros l = l
  | [], _ => rfl
  | x :: xs, h => by
    cases xs with
    | nil =>
      have hx : x ≠ 0 := by simpa using h
      simp [trimZeros, hx]
    | cons y ys =>
      have h' : (y :: ys).getLast? ≠ some 0 := by simpa [List.getLast?_cons_cons] using h
      have ih := trimZeros_eq_self h'
      rw [trimZeros, ih]
      simp

private theorem primrec_trimZeros : Primrec trimZeros := by
  have heq : trimZeros = fun l : List ℤ ↦
      l.reverse.foldl (fun acc x ↦ bif decide (acc = [] ∧ x = 0) then [] else x :: acc) [] := by
    funext l
    suffices ∀ l' : List ℤ,
        l'.reverse.foldl (fun acc x ↦ bif decide (acc = [] ∧ x = 0) then [] else x :: acc) [] =
          trimZeros l' from (this l).symm
    intro l'
    induction l' with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        trimZeros]
      by_cases h : trimZeros xs = [] ∧ x = 0 <;> simp [h]
  rw [heq]
  have hstep : Primrec₂ (fun (_ : List ℤ) (p : List ℤ × ℤ) ↦
      bif decide (p.1 = [] ∧ p.2 = 0) then ([] : List ℤ) else p.2 :: p.1) := by
    have hcond : Primrec (fun q : List ℤ × (List ℤ × ℤ) ↦
        decide (q.2.1 = [] ∧ q.2.2 = 0)) :=
      Primrec.and.comp
        ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const ([] : List ℤ))).decide)
        ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ))).decide)
      |>.of_eq fun q ↦ by by_cases h1 : q.2.1 = [] <;> by_cases h2 : q.2.2 = 0 <;> simp [h1, h2]
    exact Primrec.cond hcond (Primrec.const ([] : List ℤ))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.list_reverse (Primrec.const ([] : List ℤ)) hstep

/-- Normalized finite-support integer state mapping variables (`ℕ`) to integer values (`ℤ`),
stored as a trailing-zero-free list of values (canonically bijective with `ℕ →₀ ℤ`). -/
@[ext]
structure State where
  /-- List of values for variables `0, 1, ..., vals.length - 1`, with no trailing zeros. -/
  vals : List ℤ
  /-- Canonical normalization: no trailing zero. -/
  no_trailing_zero : vals.getLast? ≠ some 0
  deriving DecidableEq, Repr

/-- The all-zero state. -/
@[expose]
def State.empty : State :=
  ⟨[], by simp⟩

/-- Look up the value of variable `v` in state `σ` (defaulting to `0`). -/
@[expose]
def State.get (σ : State) (v : ℕ) : ℤ :=
  σ.vals.getD v 0

/-- Underlying list lookup formula for `State.get`. -/
theorem State.get_eq_getD (σ : State) (v : ℕ) : σ.get v = σ.vals.getD v 0 := rfl

private def setList (l : List ℤ) (v : ℕ) (z : ℤ) : List ℤ :=
  match v, l with
  | 0, [] => [z]
  | 0, _ :: xs => z :: xs
  | k + 1, [] => 0 :: setList [] k z
  | k + 1, x :: xs => x :: setList xs k z

private theorem getD_setList_self : ∀ (l : List ℤ) (v : ℕ) (z : ℤ),
    (setList l v z).getD v 0 = z
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | [], k + 1, z => by simpa [setList] using getD_setList_self [] k z
  | _ :: xs, k + 1, z => by simpa [setList] using getD_setList_self xs k z

private theorem getD_setList_ne : ∀ (l : List ℤ) {v w : ℕ}, w ≠ v → ∀ (z : ℤ),
    (setList l v z).getD w 0 = l.getD w 0
  | [], 0, 0, h, _ => absurd rfl h
  | [], 0, k + 1, _, _ => rfl
  | _ :: _, 0, 0, h, _ => absurd rfl h
  | _ :: _, 0, k + 1, _, _ => rfl
  | [], k + 1, 0, _, _ => rfl
  | [], k + 1, j + 1, h, z => by
    simpa [setList] using getD_setList_ne [] (fun hjk ↦ h (congrArg Nat.succ hjk)) z
  | _ :: _, k + 1, 0, _, _ => rfl
  | _ :: xs, k + 1, j + 1, h, z => by
    simpa [setList] using getD_setList_ne xs (fun hjk ↦ h (congrArg Nat.succ hjk)) z

/-- Update variable `v` to value `z` in state `σ`. -/
def State.set (σ : State) (v : ℕ) (z : ℤ) : State :=
  ⟨trimZeros (setList σ.vals v z), trimZeros_no_trailing_zero _⟩

/-- Reading the updated variable returns the assigned value. -/
@[simp]
theorem State.get_set_self (σ : State) (v : ℕ) (z : ℤ) : (σ.set v z).get v = z := by
  rw [State.set, State.get, getD_trimZeros, getD_setList_self]

/-- Reading any other variable is unchanged by `State.set`. -/
theorem State.get_set_ne (σ : State) {v w : ℕ} (h : w ≠ v) (z : ℤ) :
    (σ.set v z).get w = σ.get w := by
  rw [State.set, State.get, getD_trimZeros, getD_setList_ne _ h, State.get]

/-- Reading any variable in `State.empty` returns `0`. -/
@[simp]
theorem State.get_empty (v : ℕ) : State.empty.get v = 0 := by
  simp [State.empty, State.get]

/-- Pointwise extensionality for `State`: two states are equal iff they agree on every variable. -/
theorem State.ext_get {σ₁ σ₂ : State} (h : ∀ v, σ₁.get v = σ₂.get v) : σ₁ = σ₂ := by
  rcases σ₁ with ⟨l₁, h₁⟩
  rcases σ₂ with ⟨l₂, h₂⟩
  suffices l₁ = l₂ by subst this; rfl
  have hget : ∀ v, l₁.getD v 0 = l₂.getD v 0 := h
  clear h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hall : ∀ k, (y :: ys).getD k 0 = 0 := fun k ↦ (hget k).symm
      have hlast : (y :: ys).getLast? = some 0 := by
        rw [List.getLast?_eq_getElem?]
        have hlen : 0 < (y :: ys).length := by simp
        have hgetk := hall ((y :: ys).length - 1)
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : (y :: ys).length - 1 < (y :: ys).length),
          Option.getD_some] at hgetk
        rw [List.getElem?_eq_getElem (by omega : (y :: ys).length - 1 < (y :: ys).length), hgetk]
      exact h₂ hlast
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      exfalso
      have hall : ∀ k, (x :: xs).getD k 0 = 0 := fun k ↦ hget k
      have hlast : (x :: xs).getLast? = some 0 := by
        rw [List.getLast?_eq_getElem?]
        have hlen : 0 < (x :: xs).length := by simp
        have hgetk := hall ((x :: xs).length - 1)
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : (x :: xs).length - 1 < (x :: xs).length),
          Option.getD_some] at hgetk
        rw [List.getElem?_eq_getElem (by omega : (x :: xs).length - 1 < (x :: xs).length), hgetk]
      exact h₁ hlast
    | cons y ys =>
      have hxy : x = y := by simpa using hget 0
      subst hxy
      have htail : ∀ k, xs.getD k 0 = ys.getD k 0 := fun k ↦ by simpa using hget (k + 1)
      have h1' : xs.getLast? ≠ some 0 := by
        cases xs with
        | nil => simp
        | cons a as => simpa [List.getLast?_cons_cons] using h₁
      have h2' : ys.getLast? ≠ some 0 := by
        cases ys with
        | nil => simp
        | cons a as => simpa [List.getLast?_cons_cons] using h₂
      rw [ih h1' (l₂ := ys) h2' htail]

/-- Setting a variable to its current value leaves the state unchanged. -/
@[simp]
theorem State.set_get_self (σ : State) (v : ℕ) : σ.set v (σ.get v) = σ := by
  apply State.ext_get
  intro w
  by_cases h : w = v
  · subst h; simp
  · simp [State.get_set_ne σ h]

/-- Initial state storing a single integer input `z` in variable `0` and `0` elsewhere. -/
@[expose]
def State.init (z : ℤ) : State :=
  State.empty.set 0 z

/-- Initial state storing a natural number input `n` in variable `0`. -/
@[expose]
def State.initNat (n : ℕ) : State :=
  State.init (n : ℤ)

/-- `State.initNat n` stores `(n : ℤ)` at variable `0`. -/
@[simp]
theorem State.get_initNat (n : ℕ) : (State.initNat n).get 0 = (n : ℤ) := by
  simp [State.initNat, State.init]

/-- Initial two-variable state `[x₀ ↦ a, x₁ ↦ b]`. -/
@[expose]
def State.ofPair (a b : ℤ) : State :=
  (State.empty.set 0 a).set 1 b

private theorem primrecPred_no_trailing_zero :
    PrimrecPred (fun l : List ℤ ↦ l.getLast? ≠ some 0) := by
  have heq : (fun l : List ℤ ↦ l.getLast? ≠ some 0) =
      fun l ↦ l.reverse.head? ≠ some 0 := by
    funext l
    simp [List.head?_reverse]
  rw [heq]
  have hhead : Primrec (fun l : List ℤ ↦ l.reverse.head?) :=
    (Primrec.list_getElem?.comp Primrec.list_reverse (Primrec.const 0)).of_eq fun l ↦ by
      cases l.reverse <;> rfl
  exact (Primrec.eq.comp hhead (Primrec.const (some (0 : ℤ)))).not

/-- Encodable instance for `State`, via its canonical normalized list representation. -/
instance instEncodableState : Encodable State where
  encode σ := encode σ.vals
  decode n := (decode (α := List ℤ) n).bind fun l ↦
    if h : l.getLast? ≠ some 0 then some ⟨l, h⟩ else none
  encodek σ := by simp [σ.no_trailing_zero]

private theorem encode_state_eq (σ : State) : encode σ = encode σ.vals := rfl

/-- Primitive-codable instance for `State`, via its canonical normalized list representation. -/
instance instPrimcodableState : Primcodable State where
  prim := by
    have hstep : Primrec₂ (fun (_ : ℕ) (l : List ℤ) ↦
        if l.getLast? ≠ some 0 then some (encode l) else (none : Option ℕ)) :=
      Primrec.ite (primrecPred_no_trailing_zero.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.encode.comp Primrec.snd))
        (Primrec.const none)
    have hbind : Primrec (fun n : ℕ ↦ (decode (α := List ℤ) n).bind fun l ↦
        if l.getLast? ≠ some 0 then some (encode l) else none) :=
      Primrec.option_bind Primrec.decode hstep
    refine Primrec.nat_iff.1 ((Primrec.encode.comp hbind).of_eq fun n ↦ ?_)
    change encode ((decode (α := List ℤ) n).bind fun l ↦
      if l.getLast? ≠ some 0 then some (encode l) else none) =
      encode ((decode (α := List ℤ) n).bind fun l ↦
        if h : l.getLast? ≠ some 0 then some (⟨l, h⟩ : State) else none)
    cases decode (α := List ℤ) n with
    | none => rfl
    | some l =>
      simp only [Option.bind_some]
      split_ifs <;> rfl

private theorem primrec_state_vals : Primrec State.vals :=
  Primrec.encode_iff.1 ((Primrec.encode (α := State)).of_eq encode_state_eq)

/-- Primitive recursiveness of `State.get`. -/
theorem primrec_state_get : Primrec₂ State.get := by
  have heq : (fun p : State × ℕ ↦ p.1.get p.2) = fun p ↦ (p.1.vals[p.2]?).getD 0 := by
    funext ⟨σ, v⟩; simp [State.get, List.getD_eq_getElem?_getD]
  change Primrec (fun p : State × ℕ ↦ p.1.get p.2)
  rw [heq]
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_state_vals.comp Primrec.fst) Primrec.snd)
    (Primrec.const (0 : ℤ))

private theorem primrec_setList : Primrec (fun p : (List ℤ × ℕ) × ℤ ↦ setList p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (List ℤ × ℕ) × ℤ ↦ setList p.1.1 p.1.2 p.2) = fun p ↦
      (List.range (max p.1.1.length (p.1.2 + 1))).map fun i ↦
        if i = p.1.2 then p.2 else p.1.1.getD i 0 := by
    funext ⟨⟨l, v⟩, z⟩
    have hlen : (setList l v z).length = max l.length (v + 1) := by
      induction v generalizing l with
      | zero => cases l <;> simp [setList]
      | succ k ih => cases l <;> simp [setList, ih]
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hget : (setList l v z)[i]'h1 = (setList l v z).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rw [hget]
      simp only [List.getElem_map, List.getElem_range]
      by_cases hiv : i = v
      · subst hiv; simp only [↓reduceIte]; exact getD_setList_self l i z
      · simp only [hiv, ↓reduceIte]; exact getD_setList_ne l hiv z
  rw [heq]
  have hmax : Primrec (fun p : (List ℤ × ℕ) × ℤ ↦ max p.1.1.length (p.1.2 + 1)) := by
    have h1 : Primrec (fun p : (List ℤ × ℕ) × ℤ ↦ p.1.1.length) :=
      Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
    have h2 : Primrec (fun p : (List ℤ × ℕ) × ℤ ↦ p.1.2 + 1) :=
      Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
    exact (Primrec.ite (Primrec.nat_le.comp h1 h2) h2 h1).of_eq fun p ↦ by
      by_cases h : p.1.1.length ≤ p.1.2 + 1
      · simp [h]
      · simp [h]; omega
  have hbody : Primrec₂ (fun (p : (List ℤ × ℕ) × ℤ) (i : ℕ) ↦
      if i = p.1.2 then p.2 else p.1.1.getD i 0) := by
    have hget : Primrec₂ (fun (p : (List ℤ × ℕ) × ℤ) (i : ℕ) ↦ (p.1.1[i]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const (0 : ℤ))
    exact (Primrec.ite
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst)
      hget).of_eq fun q ↦ by simp [List.getD_eq_getElem?_getD]
  exact Primrec.list_map (Primrec.list_range.comp hmax) hbody

/-- Primitive recursiveness of `State.set`. -/
theorem primrec_state_set : Primrec (fun p : (State × ℕ) × ℤ ↦ p.1.1.set p.1.2 p.2) := by
  have hvals : Primrec (fun p : (State × ℕ) × ℤ ↦ (p.1.1.set p.1.2 p.2).vals) :=
    primrec_trimZeros.comp (primrec_setList.comp
      (((primrec_state_vals.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  exact Primrec.encode_iff.1
    ((Primrec.encode.comp hvals).of_eq fun p ↦ (encode_state_eq _).symm)

/-- Primitive recursiveness of `State.init`. -/
theorem primrec_state_init : Primrec State.init :=
  primrec_state_set.comp ((Primrec.const (State.empty, (0 : ℕ))).pair Primrec.id)

/-- Primitive recursiveness of `State.initNat`. -/
theorem primrec_state_initNat : Primrec State.initNat :=
  primrec_state_init.comp primrec_int_ofNat

/-! ### Operational semantics of IMP (`Eq:while-sem-recursive`, `lem:while-sem`) -/

/-- Big-step evaluation of arithmetic expressions in state `σ`. -/
@[expose]
def evalAExp (σ : State) : AExp → ℤ
  | .zero => 0
  | .one => 1
  | .var v => σ.get v
  | .add e₁ e₂ => evalAExp σ e₁ + evalAExp σ e₂
  | .sub e₁ e₂ => evalAExp σ e₁ - evalAExp σ e₂
  | .mul e₁ e₂ => evalAExp σ e₁ * evalAExp σ e₂
  | .div e₁ e₂ => evalAExp σ e₁ / evalAExp σ e₂

/-- Evaluation of `.zero`. -/
@[simp] theorem evalAExp_zero (σ : State) : evalAExp σ .zero = 0 := rfl

/-- Evaluation of `.one`. -/
@[simp] theorem evalAExp_one (σ : State) : evalAExp σ .one = 1 := rfl

/-- Evaluation of `.var v`. -/
@[simp] theorem evalAExp_var (σ : State) (v : ℕ) : evalAExp σ (.var v) = σ.get v := rfl

/-- Evaluation of `.add e₁ e₂`. -/
@[simp] theorem evalAExp_add (σ : State) (e₁ e₂ : AExp) :
    evalAExp σ (.add e₁ e₂) = evalAExp σ e₁ + evalAExp σ e₂ := rfl

/-- Evaluation of `.sub e₁ e₂`. -/
@[simp] theorem evalAExp_sub (σ : State) (e₁ e₂ : AExp) :
    evalAExp σ (.sub e₁ e₂) = evalAExp σ e₁ - evalAExp σ e₂ := rfl

/-- Evaluation of `.mul e₁ e₂`. -/
@[simp] theorem evalAExp_mul (σ : State) (e₁ e₂ : AExp) :
    evalAExp σ (.mul e₁ e₂) = evalAExp σ e₁ * evalAExp σ e₂ := rfl

/-- Evaluation of `.div e₁ e₂`. -/
@[simp] theorem evalAExp_div (σ : State) (e₁ e₂ : AExp) :
    evalAExp σ (.div e₁ e₂) = evalAExp σ e₁ / evalAExp σ e₂ := rfl

/-- `AExp.ofNat n` evaluates to `(n : ℤ)` in every state. -/
@[simp]
theorem evalAExp_ofNat (σ : State) (n : ℕ) : evalAExp σ (AExp.ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      change evalAExp σ (AExp.ofNat (m + 1)) + 1 = (m + 2 : ℤ)
      rw [ih]; omega

/-- Big-step evaluation of Boolean expressions in state `σ`. -/
@[expose]
def evalBExp (σ : State) : BExp → Bool
  | .tt => true
  | .ff => false
  | .not b => !(evalBExp σ b)
  | .and b₁ b₂ => evalBExp σ b₁ && evalBExp σ b₂
  | .lt e₁ e₂ => decide (evalAExp σ e₁ < evalAExp σ e₂)
  | .eq e₁ e₂ => decide (evalAExp σ e₁ = evalAExp σ e₂)

/-- Evaluation of `.tt`. -/
@[simp] theorem evalBExp_tt (σ : State) : evalBExp σ .tt = true := rfl

/-- Evaluation of `.ff`. -/
@[simp] theorem evalBExp_ff (σ : State) : evalBExp σ .ff = false := rfl

/-- Evaluation of `.not b`. -/
@[simp] theorem evalBExp_not (σ : State) (b : BExp) :
    evalBExp σ (.not b) = !(evalBExp σ b) := rfl

/-- Evaluation of `.and b₁ b₂`. -/
@[simp] theorem evalBExp_and (σ : State) (b₁ b₂ : BExp) :
    evalBExp σ (.and b₁ b₂) = (evalBExp σ b₁ && evalBExp σ b₂) := rfl

/-- Evaluation of `.lt e₁ e₂`. -/
@[simp] theorem evalBExp_lt (σ : State) (e₁ e₂ : AExp) :
    evalBExp σ (.lt e₁ e₂) = decide (evalAExp σ e₁ < evalAExp σ e₂) := rfl

/-- Evaluation of `.eq e₁ e₂`. -/
@[simp] theorem evalBExp_eq (σ : State) (e₁ e₂ : AExp) :
    evalBExp σ (.eq e₁ e₂) = decide (evalAExp σ e₁ = evalAExp σ e₂) := rfl

/-- Big-step operational semantics `EvalStmt s σ π` (`⟨s, σ⟩ ⇓ π`, `Eq:while-sem-recursive`). -/
inductive EvalStmt : Stmt → State → State → Prop
  /-- Assignment updates variable `v` with the value of `e`. -/
  | assign (v : ℕ) (e : AExp) (σ : State) :
      EvalStmt (.assign v e) σ (σ.set v (evalAExp σ e))
  /-- Sequential composition runs `s₁` then `s₂`. -/
  | seq {s₁ s₂ : Stmt} {σ τ π : State} :
      EvalStmt s₁ σ τ → EvalStmt s₂ τ π → EvalStmt (.seq s₁ s₂) σ π
  /-- Conditional with true guard runs the body `s`. -/
  | ifTrue {b : BExp} {s : Stmt} {σ π : State} :
      evalBExp σ b = true → EvalStmt s σ π → EvalStmt (.ifThen b s) σ π
  /-- Conditional with false guard leaves the state unchanged. -/
  | ifFalse {b : BExp} {s : Stmt} {σ : State} :
      evalBExp σ b = false → EvalStmt (.ifThen b s) σ σ
  /-- Loop with false guard terminates immediately. -/
  | whileFalse {b : BExp} {s : Stmt} {σ : State} :
      evalBExp σ b = false → EvalStmt (.whileDo b s) σ σ
  /-- Loop with true guard executes `s` once and repeats (`Eq:while-sem-recursive`). -/
  | whileTrue {b : BExp} {s : Stmt} {σ τ π : State} :
      evalBExp σ b = true → EvalStmt s σ τ → EvalStmt (.whileDo b s) τ π →
      EvalStmt (.whileDo b s) σ π

/-- `Stmt.noop` preserves every state. -/
theorem evalStmt_noop (σ : State) : EvalStmt Stmt.noop σ σ := by
  simpa [stmt_noop_eq] using EvalStmt.assign 0 (.var 0) σ

/-- `EvalStmt` is deterministic: each statement and input state determines at most one output
state. -/
theorem evalStmt_deterministic {s : Stmt} {σ π₁ π₂ : State}
    (h₁ : EvalStmt s σ π₁) (h₂ : EvalStmt s σ π₂) : π₁ = π₂ := by
  induction h₁ generalizing π₂ with
  | assign v e σ =>
    cases h₂; rfl
  | seq h11 h12 ih1 ih2 =>
    cases h₂ with
    | seq h21 h22 => exact ih2 (ih1 h21 ▸ h22)
  | ifTrue hb h1 ih =>
    cases h₂ with
    | ifTrue _ h2 => exact ih h2
    | ifFalse hb' => simp [hb] at hb'
  | ifFalse hb =>
    cases h₂ with
    | ifTrue hb' _ => simp [hb] at hb'
    | ifFalse _ => rfl
  | whileFalse hb =>
    cases h₂ with
    | whileFalse _ => rfl
    | whileTrue hb' _ _ => simp [hb] at hb'
  | whileTrue hb h1 h1' ih1 ih2 =>
    cases h₂ with
    | whileFalse hb' => simp [hb] at hb'
    | whileTrue _ h2 h2' => exact ih2 (ih1 h2 ▸ h2')

/-! ### Fuel-bounded primitive-recursive evaluator -/

/-- Fuel-bounded big-step evaluator for `IMP` statements. -/
@[expose]
def execStmt : ℕ → Stmt → State → Option State
  | 0, _, _ => none
  | _ + 1, .assign v e, σ => some (σ.set v (evalAExp σ e))
  | fuel + 1, .seq s₁ s₂, σ =>
    match execStmt fuel s₁ σ with
    | some τ => execStmt fuel s₂ τ
    | none => none
  | fuel + 1, .ifThen b s, σ =>
    if evalBExp σ b then execStmt fuel s σ else some σ
  | fuel + 1, .whileDo b s, σ =>
    if evalBExp σ b then
      match execStmt fuel s σ with
      | some τ => execStmt fuel (.whileDo b s) τ
      | none => none
    else some σ

/-- Zero-fuel execution always returns `none`. -/
@[simp] theorem execStmt_zero (s : Stmt) (σ : State) : execStmt 0 s σ = none := rfl

/-- Positive-fuel execution of `.assign`. -/
@[simp] theorem execStmt_succ_assign (fuel v : ℕ) (e : AExp) (σ : State) :
    execStmt (fuel + 1) (.assign v e) σ = some (σ.set v (evalAExp σ e)) := rfl

/-- Positive-fuel execution of `.seq`. -/
theorem execStmt_succ_seq (fuel : ℕ) (s₁ s₂ : Stmt) (σ : State) :
    execStmt (fuel + 1) (.seq s₁ s₂) σ =
      match execStmt fuel s₁ σ with | some τ => execStmt fuel s₂ τ | none => none := rfl

/-- Positive-fuel execution of `.ifThen`. -/
theorem execStmt_succ_ifThen (fuel : ℕ) (b : BExp) (s : Stmt) (σ : State) :
    execStmt (fuel + 1) (.ifThen b s) σ =
      if evalBExp σ b then execStmt fuel s σ else some σ := rfl

/-- Monotonicity of `execStmt` in the fuel parameter. -/
theorem execStmt_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {s : Stmt} {σ π : State}
    (h : execStmt k₁ s σ = some π) : execStmt k₂ s σ = some π := by
  induction k₁ generalizing k₂ s σ π with
  | zero => simp [execStmt] at h
  | succ k ih =>
    cases k₂ with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ hle
      cases s with
      | assign v e => simpa [execStmt] using h
      | seq s₁ s₂ =>
        simp only [execStmt] at h ⊢
        cases h1 : execStmt k s₁ σ with
        | none => simp [h1] at h
        | some τ =>
          simp only [h1] at h
          rw [ih hkm h1]
          exact ih hkm h
      | ifThen b s =>
        simp only [execStmt] at h ⊢
        split_ifs at h ⊢
        · exact ih hkm h
        · exact h
      | whileDo b s =>
        simp only [execStmt] at h ⊢
        split_ifs at h ⊢
        · cases h1 : execStmt k s σ with
          | none => simp [h1] at h
          | some τ =>
            simp only [h1] at h
            rw [ih hkm h1]
            exact ih hkm h
        · exact h

/-- Soundness of fuel-bounded evaluation. -/
theorem evalStmt_of_execStmt {fuel : ℕ} {s : Stmt} {σ π : State}
    (h : execStmt fuel s σ = some π) : EvalStmt s σ π := by
  induction fuel generalizing s σ π with
  | zero => simp [execStmt] at h
  | succ k ih =>
    cases s with
    | assign v e =>
      simp only [execStmt, Option.some.injEq] at h
      subst h
      exact EvalStmt.assign v e σ
    | seq s₁ s₂ =>
      simp only [execStmt] at h
      cases h1 : execStmt k s₁ σ with
      | none => simp [h1] at h
      | some τ =>
        simp only [h1] at h
        exact EvalStmt.seq (ih h1) (ih h)
    | ifThen b s =>
      simp only [execStmt] at h
      cases hb : evalBExp σ b with
      | true =>
        simp only [hb, ↓reduceIte] at h
        exact EvalStmt.ifTrue hb (ih h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact EvalStmt.ifFalse hb
    | whileDo b s =>
      simp only [execStmt] at h
      cases hb : evalBExp σ b with
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases h1 : execStmt k s σ with
        | none => simp [h1] at h
        | some τ =>
          simp only [h1] at h
          exact EvalStmt.whileTrue hb (ih h1) (ih h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact EvalStmt.whileFalse hb

/-- Completeness of fuel-bounded evaluation. -/
theorem exists_execStmt_of_evalStmt {s : Stmt} {σ π : State}
    (h : EvalStmt s σ π) : ∃ fuel, execStmt fuel s σ = some π := by
  induction h with
  | assign v e σ => exact ⟨1, rfl⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨k₁, hk₁⟩ := ih1
    obtain ⟨k₂, hk₂⟩ := ih2
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [execStmt, execStmt_mono (le_max_left k₁ k₂) hk₁,
      execStmt_mono (le_max_right k₁ k₂) hk₂]
  | ifTrue hb _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simp [execStmt, hb, hk]⟩
  | ifFalse hb =>
    exact ⟨1, by simp [execStmt, hb]⟩
  | whileFalse hb =>
    exact ⟨1, by simp [execStmt, hb]⟩
  | whileTrue hb _ _ ih1 ih2 =>
    obtain ⟨k₁, hk₁⟩ := ih1
    obtain ⟨k₂, hk₂⟩ := ih2
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [execStmt, hb, ↓reduceIte, execStmt_mono (le_max_left k₁ k₂) hk₁,
      execStmt_mono (le_max_right k₁ k₂) hk₂]

/-- Big-step termination equals existence of a fuel bound for `execStmt`. -/
theorem evalStmt_iff_exists_execStmt {s : Stmt} {σ π : State} :
    EvalStmt s σ π ↔ ∃ fuel, execStmt fuel s σ = some π :=
  ⟨exists_execStmt_of_evalStmt, fun ⟨_, h⟩ ↦ evalStmt_of_execStmt h⟩

/-- Primitive recursiveness of `evalAExp`. -/
theorem primrec_evalAExp : Primrec₂ evalAExp := by
  have hnat : Primrec₂ (fun (σ : State) (n : ℕ) ↦ evalAExp σ (decodeAExp n)) := by
    let g : State → List ℤ → Option ℤ := fun σ prev ↦
      match prev.length with
      | 0 => some 0
      | 1 => some 1
      | m + 2 =>
        let q := m / 5
        match m % 5 with
        | 0 => some (σ.get q)
        | 1 => some ((prev[q.unpair.1]?).getD 0 + (prev[q.unpair.2]?).getD 0)
        | 2 => some ((prev[q.unpair.1]?).getD 0 - (prev[q.unpair.2]?).getD 0)
        | 3 => some ((prev[q.unpair.1]?).getD 0 * (prev[q.unpair.2]?).getD 0)
        | _ => some ((prev[q.unpair.1]?).getD 0 / (prev[q.unpair.2]?).getD 0)
    have hg : Primrec₂ g := by
      have hlen : Primrec (fun p : State × List ℤ ↦ p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hm : Primrec (fun p : State × List ℤ ↦ p.2.length - 2) :=
        Primrec.nat_sub.comp hlen (Primrec.const 2)
      have hq : Primrec (fun p : State × List ℤ ↦ (p.2.length - 2) / 5) :=
        Primrec.nat_div.comp hm (Primrec.const 5)
      have hr : Primrec (fun p : State × List ℤ ↦ (p.2.length - 2) % 5) :=
        Primrec.nat_mod.comp hm (Primrec.const 5)
      have hv1 : Primrec (fun p : State × List ℤ ↦
          (p.2[((p.2.length - 2) / 5).unpair.1]?).getD 0) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
          (Primrec.const (0 : ℤ))
      have hv2 : Primrec (fun p : State × List ℤ ↦
          (p.2[((p.2.length - 2) / 5).unpair.2]?).getD 0) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
          (Primrec.const (0 : ℤ))
      have hbody : Primrec (fun p : State × List ℤ ↦
          if p.2.length = 0 then (0 : ℤ)
          else if p.2.length = 1 then 1
          else if (p.2.length - 2) % 5 = 0 then p.1.get ((p.2.length - 2) / 5)
          else if (p.2.length - 2) % 5 = 1 then
            (p.2[((p.2.length - 2) / 5).unpair.1]?).getD 0 +
            (p.2[((p.2.length - 2) / 5).unpair.2]?).getD 0
          else if (p.2.length - 2) % 5 = 2 then
            (p.2[((p.2.length - 2) / 5).unpair.1]?).getD 0 -
            (p.2[((p.2.length - 2) / 5).unpair.2]?).getD 0
          else if (p.2.length - 2) % 5 = 3 then
            (p.2[((p.2.length - 2) / 5).unpair.1]?).getD 0 *
            (p.2[((p.2.length - 2) / 5).unpair.2]?).getD 0
          else
            (p.2[((p.2.length - 2) / 5).unpair.1]?).getD 0 /
            (p.2[((p.2.length - 2) / 5).unpair.2]?).getD 0) :=
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const 0)
          (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const 1)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
              (primrec_state_get.comp Primrec.fst hq)
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
                (primrec_int_add.comp hv1 hv2)
                (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
                  (primrec_int_sub.comp hv1 hv2)
                  (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3))
                    (primrec_int_mul.comp hv1 hv2)
                    (primrec_int_ediv.comp hv1 hv2))))))
      refine (Primrec.option_some.comp hbody).of_eq fun ⟨σ, prev⟩ ↦ ?_
      dsimp only [g]
      match h : prev.length with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        have h0 : m + 2 ≠ 0 := by omega
        have h1 : m + 2 ≠ 1 := by omega
        simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]
        have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
        generalize m % 5 = r at hlt
        match r with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | 3 => simp
        | 4 => simp
        | t + 5 => omega
    refine Primrec.nat_strong_rec _ hg fun σ n ↦ ?_
    simp only [g, List.length_map, List.length_range]
    match n with
    | 0 => simp [decodeAExp_zero]
    | 1 => simp [decodeAExp_one]
    | m + 2 =>
      let q := m / 5
      have hq : q < m + 2 := by omega
      have h1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
      have h2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
      have hg1 : ((List.range (m + 2)).map (fun k ↦ evalAExp σ (decodeAExp k)))[q.unpair.1]? =
          some (evalAExp σ (decodeAExp q.unpair.1)) := by
        rw [List.getElem?_eq_getElem (by simp [h1]), List.getElem_map, List.getElem_range]
      have hg2 : ((List.range (m + 2)).map (fun k ↦ evalAExp σ (decodeAExp k)))[q.unpair.2]? =
          some (evalAExp σ (decodeAExp q.unpair.2)) := by
        rw [List.getElem?_eq_getElem (by simp [h2]), List.getElem_map, List.getElem_range]
      rw [decodeAExp_add_two]
      have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
      rcases hcases with hr | hr | hr | hr | hr
      · simp [hr]
      · simp [hr, hg1, hg2, q]
      · simp [hr, hg1, hg2, q]
      · simp [hr, hg1, hg2, q]
      · simp [hr, hg1, hg2, q]
  exact (hnat.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨σ, e⟩ ↦ by
    change evalAExp σ (decodeAExp (encodeAExp e)) = evalAExp σ e
    rw [decodeAExp_encodeAExp]

/-- Primitive recursiveness of `evalBExp`. -/
theorem primrec_evalBExp : Primrec₂ evalBExp := by
  have hnat : Primrec₂ (fun (σ : State) (n : ℕ) ↦ evalBExp σ (decodeBExp n)) := by
    let g : State → List Bool → Option Bool := fun σ prev ↦
      match prev.length with
      | 0 => some true
      | 1 => some false
      | m + 2 =>
        let q := m / 4
        match m % 4 with
        | 0 => some (!((prev[q]?).getD false))
        | 1 => some (((prev[q.unpair.1]?).getD false) && ((prev[q.unpair.2]?).getD false))
        | 2 => some (decide (evalAExp σ (decodeAExp q.unpair.1) <
            evalAExp σ (decodeAExp q.unpair.2)))
        | _ => some (decide (evalAExp σ (decodeAExp q.unpair.1) =
            evalAExp σ (decodeAExp q.unpair.2)))
    have hg : Primrec₂ g := by
      have hlen : Primrec (fun p : State × List Bool ↦ p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hm : Primrec (fun p : State × List Bool ↦ p.2.length - 2) :=
        Primrec.nat_sub.comp hlen (Primrec.const 2)
      have hq : Primrec (fun p : State × List Bool ↦ (p.2.length - 2) / 4) :=
        Primrec.nat_div.comp hm (Primrec.const 4)
      have hr : Primrec (fun p : State × List Bool ↦ (p.2.length - 2) % 4) :=
        Primrec.nat_mod.comp hm (Primrec.const 4)
      have hbq : Primrec (fun p : State × List Bool ↦ (p.2[(p.2.length - 2) / 4]?).getD false) :=
        Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq) (Primrec.const false)
      have hb1 : Primrec (fun p : State × List Bool ↦
          (p.2[((p.2.length - 2) / 4).unpair.1]?).getD false) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
          (Primrec.const false)
      have hb2 : Primrec (fun p : State × List Bool ↦
          (p.2[((p.2.length - 2) / 4).unpair.2]?).getD false) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
          (Primrec.const false)
      have ha1 : Primrec (fun p : State × List Bool ↦
          evalAExp p.1 (decodeAExp ((p.2.length - 2) / 4).unpair.1)) :=
        primrec_evalAExp.comp Primrec.fst
          ((Primrec.ofNat (α := AExp)).comp (Primrec.fst.comp (Primrec.unpair.comp hq)))
      have ha2 : Primrec (fun p : State × List Bool ↦
          evalAExp p.1 (decodeAExp ((p.2.length - 2) / 4).unpair.2)) :=
        primrec_evalAExp.comp Primrec.fst
          ((Primrec.ofNat (α := AExp)).comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
      have hbody : Primrec (fun p : State × List Bool ↦
          if p.2.length = 0 then true
          else if p.2.length = 1 then false
          else if (p.2.length - 2) % 4 = 0 then !((p.2[(p.2.length - 2) / 4]?).getD false)
          else if (p.2.length - 2) % 4 = 1 then
            ((p.2[((p.2.length - 2) / 4).unpair.1]?).getD false) &&
            ((p.2[((p.2.length - 2) / 4).unpair.2]?).getD false)
          else if (p.2.length - 2) % 4 = 2 then
            decide (evalAExp p.1 (decodeAExp ((p.2.length - 2) / 4).unpair.1) <
              evalAExp p.1 (decodeAExp ((p.2.length - 2) / 4).unpair.2))
          else
            decide (evalAExp p.1 (decodeAExp ((p.2.length - 2) / 4).unpair.1) =
              evalAExp p.1 (decodeAExp ((p.2.length - 2) / 4).unpair.2))) :=
        Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const true)
          (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const false)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
              (Primrec.not.comp hbq)
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
                (Primrec.and.comp hb1 hb2)
                (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
                  (primrec_int_lt.comp (ha1.pair ha2))
                  ((Primrec.eq.comp ha1 ha2).decide)))))
      refine (Primrec.option_some.comp hbody).of_eq fun ⟨σ, prev⟩ ↦ ?_
      dsimp only [g]
      match h : prev.length with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        have h0 : m + 2 ≠ 0 := by omega
        have h1 : m + 2 ≠ 1 := by omega
        simp only [h0, h1, ↓reduceIte, Nat.add_sub_cancel]
        have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
        generalize m % 4 = r at hlt
        match r with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | 3 => simp
        | t + 4 => omega
    refine Primrec.nat_strong_rec _ hg fun σ n ↦ ?_
    simp only [g, List.length_map, List.length_range]
    match n with
    | 0 => simp [decodeBExp_zero]
    | 1 => simp [decodeBExp_one]
    | m + 2 =>
      let q := m / 4
      have hq : q < m + 2 := by omega
      have h1 : q.unpair.1 < m + 2 := lt_of_le_of_lt q.unpair_left_le hq
      have h2 : q.unpair.2 < m + 2 := lt_of_le_of_lt q.unpair_right_le hq
      have hgq : ((List.range (m + 2)).map (fun k ↦ evalBExp σ (decodeBExp k)))[q]? =
          some (evalBExp σ (decodeBExp q)) := by
        rw [List.getElem?_eq_getElem (by simp [hq]), List.getElem_map, List.getElem_range]
      have hg1 : ((List.range (m + 2)).map (fun k ↦ evalBExp σ (decodeBExp k)))[q.unpair.1]? =
          some (evalBExp σ (decodeBExp q.unpair.1)) := by
        rw [List.getElem?_eq_getElem (by simp [h1]), List.getElem_map, List.getElem_range]
      have hg2 : ((List.range (m + 2)).map (fun k ↦ evalBExp σ (decodeBExp k)))[q.unpair.2]? =
          some (evalBExp σ (decodeBExp q.unpair.2)) := by
        rw [List.getElem?_eq_getElem (by simp [h2]), List.getElem_map, List.getElem_range]
      rw [decodeBExp_add_two]
      have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hcases with hr | hr | hr | hr
      · simp [hr, hgq, q]
      · simp [hr, hg1, hg2, q]
      · simp [hr]
      · simp [hr]
  exact (hnat.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨σ, b⟩ ↦ by
    change evalBExp σ (decodeBExp (encodeBExp b)) = evalBExp σ b
    rw [decodeBExp_encodeBExp]

/-- Primitive recursiveness of fuel-bounded statement execution `execStmt`. -/
theorem primrec_execStmt :
    Primrec (fun p : ℕ × Stmt × State ↦ execStmt p.1 p.2.1 p.2.2) := by
  let stepFrame : List (ℕ × Stmt) × State → Option (List (ℕ × Stmt) × State) := fun p ↦
    match p.1 with
    | [] => some ([], p.2)
    | (k, s) :: rest =>
      match k with
      | 0 => none
      | k' + 1 =>
        let n := encodeStmt s
        let q := n / 4
        match n % 4 with
        | 0 => some (rest, p.2.set q.unpair.1 (evalAExp p.2 (decodeAExp q.unpair.2)))
        | 1 => some ((k', decodeStmt q.unpair.1) :: (k', decodeStmt q.unpair.2) :: rest, p.2)
        | 2 =>
          if evalBExp p.2 (decodeBExp q.unpair.1) then
            some ((k', decodeStmt q.unpair.2) :: rest, p.2)
          else some (rest, p.2)
        | _ =>
          if evalBExp p.2 (decodeBExp q.unpair.1) then
            some ((k', decodeStmt q.unpair.2) :: (k', s) :: rest, p.2)
          else some (rest, p.2)
  let runFrame : ℕ → List (ℕ × Stmt) × State → Option (List (ℕ × Stmt) × State) :=
    fun steps init ↦
      steps.rec (some init) fun _ ih ↦ ih.bind stepFrame
  have hstep_prim : Primrec stepFrame := by
    have hcons : Primrec₂ (fun (p : List (ℕ × Stmt) × State) (hd : (ℕ × Stmt) × List (ℕ × Stmt)) ↦
        let k := hd.1.1
        let s := hd.1.2
        let rest := hd.2
        let n := encodeStmt s
        let q := n / 4
        if k = 0 then (none : Option (List (ℕ × Stmt) × State))
        else if n % 4 = 0 then
          some (rest, p.2.set q.unpair.1 (evalAExp p.2 (decodeAExp q.unpair.2)))
        else if n % 4 = 1 then
          some ((k - 1, decodeStmt q.unpair.1) :: (k - 1, decodeStmt q.unpair.2) :: rest, p.2)
        else if n % 4 = 2 then
          if evalBExp p.2 (decodeBExp q.unpair.1) then
            some ((k - 1, decodeStmt q.unpair.2) :: rest, p.2)
          else some (rest, p.2)
        else
          if evalBExp p.2 (decodeBExp q.unpair.1) then
            some ((k - 1, decodeStmt q.unpair.2) :: (k - 1, s) :: rest, p.2)
          else some (rest, p.2)) := by
      have hk : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          u.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
      have hs : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          u.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
      have hrest : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          u.2.2) := Primrec.snd.comp Primrec.snd
      have hσ : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          u.1.2) := Primrec.snd.comp Primrec.fst
      have hn : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          encodeStmt u.2.1.2) := Primrec.encode.comp hs
      have hq : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          encodeStmt u.2.1.2 / 4) := Primrec.nat_div.comp hn (Primrec.const 4)
      have hr : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          encodeStmt u.2.1.2 % 4) := Primrec.nat_mod.comp hn (Primrec.const 4)
      have hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
      have hq2 := Primrec.snd.comp (Primrec.unpair.comp hq)
      have hk1 := Primrec.pred.comp hk
      have hb : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          evalBExp u.1.2 (decodeBExp (encodeStmt u.2.1.2 / 4).unpair.1)) :=
        primrec_evalBExp.comp hσ ((Primrec.ofNat (α := BExp)).comp hq1)
      have hs1 : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          decodeStmt (encodeStmt u.2.1.2 / 4).unpair.1) := (Primrec.ofNat (α := Stmt)).comp hq1
      have hs2 : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          decodeStmt (encodeStmt u.2.1.2 / 4).unpair.2) := (Primrec.ofNat (α := Stmt)).comp hq2
      have h0 : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          some (u.2.2, u.1.2.set (encodeStmt u.2.1.2 / 4).unpair.1
            (evalAExp u.1.2 (decodeAExp (encodeStmt u.2.1.2 / 4).unpair.2)))) :=
        Primrec.option_some.comp (hrest.pair
          (primrec_state_set.comp ((hσ.pair hq1).pair
            (primrec_evalAExp.comp hσ ((Primrec.ofNat (α := AExp)).comp hq2)))))
      have h1 : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          some ((u.2.1.1 - 1, decodeStmt (encodeStmt u.2.1.2 / 4).unpair.1) ::
            (u.2.1.1 - 1, decodeStmt (encodeStmt u.2.1.2 / 4).unpair.2) :: u.2.2, u.1.2)) :=
        Primrec.option_some.comp ((Primrec.list_cons.comp (hk1.pair hs1)
          (Primrec.list_cons.comp (hk1.pair hs2) hrest)).pair hσ)
      have h2 : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          if evalBExp u.1.2 (decodeBExp (encodeStmt u.2.1.2 / 4).unpair.1) then
            some ((u.2.1.1 - 1, decodeStmt (encodeStmt u.2.1.2 / 4).unpair.2) :: u.2.2, u.1.2)
          else some (u.2.2, u.1.2)) :=
        Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
          (Primrec.option_some.comp ((Primrec.list_cons.comp (hk1.pair hs2) hrest).pair hσ))
          (Primrec.option_some.comp (hrest.pair hσ))
        |>.of_eq fun u ↦ by
          cases evalBExp u.1.2 (decodeBExp (encodeStmt u.2.1.2 / 4).unpair.1) <;> rfl
      have h3 : Primrec (fun u : (List (ℕ × Stmt) × State) × ((ℕ × Stmt) × List (ℕ × Stmt)) ↦
          if evalBExp u.1.2 (decodeBExp (encodeStmt u.2.1.2 / 4).unpair.1) then
            some ((u.2.1.1 - 1, decodeStmt (encodeStmt u.2.1.2 / 4).unpair.2) ::
              (u.2.1.1 - 1, u.2.1.2) :: u.2.2, u.1.2)
          else some (u.2.2, u.1.2)) :=
        Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
          (Primrec.option_some.comp ((Primrec.list_cons.comp (hk1.pair hs2)
            (Primrec.list_cons.comp (hk1.pair hs) hrest)).pair hσ))
          (Primrec.option_some.comp (hrest.pair hσ))
        |>.of_eq fun u ↦ by
          cases evalBExp u.1.2 (decodeBExp (encodeStmt u.2.1.2 / 4).unpair.1) <;> rfl
      exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.const none)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) h0
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) h1
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) h2 h3)))
    refine (Primrec.list_casesOn Primrec.fst
      (Primrec.option_some.comp ((Primrec.const ([] : List (ℕ × Stmt))).pair Primrec.snd))
      hcons).of_eq fun ⟨stk, σ⟩ ↦ ?_
    cases stk with
    | nil => rfl
    | cons hd rest =>
      rcases hd with ⟨k, s⟩
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [stepFrame, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hlt : encodeStmt s % 4 < 4 := Nat.mod_lt _ (by decide)
        generalize encodeStmt s % 4 = r at hlt
        match r with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | 3 => simp
        | t + 4 => omega
  have hrun_prim : Primrec₂ runFrame := by
    have hstep' : Primrec₂ (fun (_ : List (ℕ × Stmt) × State)
        (q : ℕ × Option (List (ℕ × Stmt) × State)) ↦ q.2.bind stepFrame) :=
      Primrec.option_bind (Primrec.snd.comp Primrec.snd) (hstep_prim.comp Primrec.snd)
    have hbase : Primrec (fun init : List (ℕ × Stmt) × State ↦ some init) :=
      Primrec.option_some
    exact ((Primrec.nat_rec hbase hstep').comp Primrec.snd Primrec.fst).of_eq
      fun ⟨steps, init⟩ ↦ by
        induction steps with
        | zero => rfl
        | succ n ih => exact congrArg (fun o ↦ o.bind stepFrame) ih
  -- Fuel `k` frames expand into a binary tree of at most `2^k` frames, so `2^(k+1)` steps suffice.
  have hrun_add : ∀ a b init, runFrame (a + b) init = (runFrame a init).bind (runFrame b) := by
    intro a b init
    induction b generalizing init with
    | zero => cases runFrame a init <;> rfl
    | succ m ih =>
      have hsucc : a + (m + 1) = (a + m) + 1 := by omega
      rw [hsucc]
      change (runFrame (a + m) init).bind stepFrame = _
      rw [ih]
      cases runFrame a init with
      | none => rfl
      | some st => rfl
  have hrun_nil : ∀ m σ, runFrame m ([], σ) = some ([], σ) := by
    intro m σ
    induction m with
    | zero => rfl
    | succ k ih =>
      change (runFrame k ([], σ)).bind stepFrame = some ([], σ)
      rw [ih]; rfl
  have hrun_none_mono : ∀ {a b init}, a ≤ b → runFrame a init = none → runFrame b init = none := by
    intro a b init hab ha
    have : b = a + (b - a) := by omega
    rw [this, hrun_add, ha]; rfl
  have hrun_nil_mono : ∀ {a b init τ}, a ≤ b → runFrame a init = some ([], τ) →
      runFrame b init = some ([], τ) := by
    intro a b init τ hab ha
    have : b = a + (b - a) := by omega
    rw [this, hrun_add, ha]
    exact hrun_nil (b - a) τ
  have hstep_assign : ∀ k v e rest σ,
      stepFrame ((k + 1, .assign v e) :: rest, σ) = some (rest, σ.set v (evalAExp σ e)) := by
    intro k v e rest σ
    have hq : (4 * Nat.pair v (encodeAExp e)) / 4 = Nat.pair v (encodeAExp e) := by omega
    have hr : (4 * Nat.pair v (encodeAExp e)) % 4 = 0 := by omega
    simp [stepFrame, encodeStmt_assign, hq, hr, decodeAExp_encodeAExp]
  have hstep_seq : ∀ k s₁ s₂ rest σ,
      stepFrame ((k + 1, .seq s₁ s₂) :: rest, σ) = some ((k, s₁) :: (k, s₂) :: rest, σ) := by
    intro k s₁ s₂ rest σ
    have hq : (4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1) / 4 =
        Nat.pair (encodeStmt s₁) (encodeStmt s₂) := by omega
    have hr : (4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1) % 4 = 1 := by omega
    simp [stepFrame, encodeStmt_seq, hq, hr, decodeStmt_encodeStmt]
  have hstep_if : ∀ k b s rest σ,
      stepFrame ((k + 1, .ifThen b s) :: rest, σ) =
        if evalBExp σ b then some ((k, s) :: rest, σ) else some (rest, σ) := by
    intro k b s rest σ
    have hq : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2) / 4 =
        Nat.pair (encodeBExp b) (encodeStmt s) := by omega
    have hr : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2) % 4 = 2 := by omega
    simp [stepFrame, encodeStmt_ifThen, hq, hr, decodeBExp_encodeBExp, decodeStmt_encodeStmt]
  have hstep_while : ∀ k b s rest σ,
      stepFrame ((k + 1, .whileDo b s) :: rest, σ) =
        if evalBExp σ b then some ((k, s) :: (k, .whileDo b s) :: rest, σ) else some (rest, σ) := by
    intro k b s rest σ
    have hq : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3) / 4 =
        Nat.pair (encodeBExp b) (encodeStmt s) := by omega
    have hr : (4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3) % 4 = 3 := by omega
    simp [stepFrame, encodeStmt_whileDo, hq, hr, decodeBExp_encodeBExp, decodeStmt_encodeStmt]
  have hframe_eq : ∀ k s σ rest,
      (∀ τ, execStmt k s σ = some τ →
        ∃ t ≤ 2 ^ (k + 1) - 1, runFrame t ((k, s) :: rest, σ) = some (rest, τ)) ∧
      (execStmt k s σ = none →
        ∃ t ≤ 2 ^ (k + 1) - 1, runFrame t ((k, s) :: rest, σ) = none) := by
    intro k
    induction k with
    | zero =>
      intro s σ rest
      exact ⟨fun _ h ↦ by simp [execStmt] at h, fun _ ↦ ⟨1, by decide, rfl⟩⟩
    | succ k ih =>
      intro s σ rest
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      cases s with
      | assign v e =>
        constructor
        · intro τ hτ
          simp only [execStmt, Option.some.injEq] at hτ
          subst hτ
          refine ⟨1, by omega, ?_⟩
          change stepFrame ((k + 1, .assign v e) :: rest, σ) = _
          exact hstep_assign k v e rest σ
        · intro h; simp [execStmt] at h
      | seq s₁ s₂ =>
        constructor
        · intro τ hτ
          simp only [execStmt] at hτ
          cases h1 : execStmt k s₁ σ with
          | none => simp [h1] at hτ
          | some mid =>
            simp only [h1] at hτ
            obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s₁ σ ((k, s₂) :: rest)).1 mid h1
            obtain ⟨t₂, ht₂, hrun₂⟩ := (ih s₂ mid rest).1 τ hτ
            refine ⟨1 + t₁ + t₂, by omega, ?_⟩
            rw [hrun_add (1 + t₁) t₂, hrun_add 1 t₁]
            change ((stepFrame ((k + 1, .seq s₁ s₂) :: rest, σ)).bind (runFrame t₁)).bind
              (runFrame t₂) = some (rest, τ)
            rw [hstep_seq, Option.bind_some, hrun₁, Option.bind_some, hrun₂]
        · intro hnone
          simp only [execStmt] at hnone
          cases h1 : execStmt k s₁ σ with
          | none =>
            obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s₁ σ ((k, s₂) :: rest)).2 h1
            refine ⟨1 + t₁, by omega, ?_⟩
            rw [hrun_add 1 t₁]
            change (stepFrame ((k + 1, .seq s₁ s₂) :: rest, σ)).bind (runFrame t₁) = none
            rw [hstep_seq, Option.bind_some, hrun₁]
          | some mid =>
            simp only [h1] at hnone
            obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s₁ σ ((k, s₂) :: rest)).1 mid h1
            obtain ⟨t₂, ht₂, hrun₂⟩ := (ih s₂ mid rest).2 hnone
            refine ⟨1 + t₁ + t₂, by omega, ?_⟩
            rw [hrun_add (1 + t₁) t₂, hrun_add 1 t₁]
            change ((stepFrame ((k + 1, .seq s₁ s₂) :: rest, σ)).bind (runFrame t₁)).bind
              (runFrame t₂) = none
            rw [hstep_seq, Option.bind_some, hrun₁, Option.bind_some, hrun₂]
      | ifThen b s =>
        constructor
        · intro τ hτ
          simp only [execStmt] at hτ
          cases hb : evalBExp σ b with
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hτ
            subst hτ
            refine ⟨1, by omega, ?_⟩
            change stepFrame ((k + 1, .ifThen b s) :: rest, σ) = _
            simp [hstep_if, hb]
          | true =>
            simp only [hb, ↓reduceIte] at hτ
            obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s σ rest).1 τ hτ
            refine ⟨1 + t₁, by omega, ?_⟩
            rw [hrun_add 1 t₁]
            change (stepFrame ((k + 1, .ifThen b s) :: rest, σ)).bind (runFrame t₁) = _
            simp [hstep_if, hb, hrun₁]
        · intro hnone
          simp only [execStmt] at hnone
          cases hb : evalBExp σ b with
          | false => simp [hb] at hnone
          | true =>
            simp only [hb, ↓reduceIte] at hnone
            obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s σ rest).2 hnone
            refine ⟨1 + t₁, by omega, ?_⟩
            rw [hrun_add 1 t₁]
            change (stepFrame ((k + 1, .ifThen b s) :: rest, σ)).bind (runFrame t₁) = none
            simp [hstep_if, hb, hrun₁]
      | whileDo b s =>
        constructor
        · intro τ hτ
          simp only [execStmt] at hτ
          cases hb : evalBExp σ b with
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hτ
            subst hτ
            refine ⟨1, by omega, ?_⟩
            change stepFrame ((k + 1, .whileDo b s) :: rest, σ) = _
            simp [hstep_while, hb]
          | true =>
            simp only [hb, ↓reduceIte] at hτ
            cases h1 : execStmt k s σ with
            | none => simp [h1] at hτ
            | some mid =>
              simp only [h1] at hτ
              obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s σ ((k, .whileDo b s) :: rest)).1 mid h1
              obtain ⟨t₂, ht₂, hrun₂⟩ := (ih (.whileDo b s) mid rest).1 τ hτ
              refine ⟨1 + t₁ + t₂, by omega, ?_⟩
              rw [hrun_add (1 + t₁) t₂, hrun_add 1 t₁]
              change ((stepFrame ((k + 1, .whileDo b s) :: rest, σ)).bind (runFrame t₁)).bind
                (runFrame t₂) = some (rest, τ)
              simp [hstep_while, hb, hrun₁, hrun₂]
        · intro hnone
          simp only [execStmt] at hnone
          cases hb : evalBExp σ b with
          | false => simp [hb] at hnone
          | true =>
            simp only [hb, ↓reduceIte] at hnone
            cases h1 : execStmt k s σ with
            | none =>
              obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s σ ((k, .whileDo b s) :: rest)).2 h1
              refine ⟨1 + t₁, by omega, ?_⟩
              rw [hrun_add 1 t₁]
              change (stepFrame ((k + 1, .whileDo b s) :: rest, σ)).bind (runFrame t₁) = none
              simp [hstep_while, hb, hrun₁]
            | some mid =>
              simp only [h1] at hnone
              obtain ⟨t₁, ht₁, hrun₁⟩ := (ih s σ ((k, .whileDo b s) :: rest)).1 mid h1
              obtain ⟨t₂, ht₂, hrun₂⟩ := (ih (.whileDo b s) mid rest).2 hnone
              refine ⟨1 + t₁ + t₂, by omega, ?_⟩
              rw [hrun_add (1 + t₁) t₂, hrun_add 1 t₁]
              change ((stepFrame ((k + 1, .whileDo b s) :: rest, σ)).bind (runFrame t₁)).bind
                (runFrame t₂) = none
              simp [hstep_while, hb, hrun₁, hrun₂]
  have hpow_prim : Primrec (fun k : ℕ ↦ 2 ^ (k + 1)) := by
    have hstep2 : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ 2 * p.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
    refine ((Primrec.nat_rec (Primrec.const 2) hstep2).comp Primrec.id Primrec.id).of_eq fun k ↦ ?_
    induction k with
    | zero => rfl
    | succ m ih =>
      have ih' : Nat.rec 2 (fun (_ : ℕ) (IH : ℕ) ↦ 2 * IH) m = 2 ^ (m + 1) := ih
      change 2 * Nat.rec 2 (fun (_ : ℕ) (IH : ℕ) ↦ 2 * IH) m = 2 ^ (m + 2)
      rw [ih', Nat.pow_succ]
      exact Nat.mul_comm 2 (2 ^ (m + 1))
  have hfinal : Primrec (fun p : ℕ × Stmt × State ↦
      (runFrame (2 ^ (p.1 + 1)) ([(p.1, p.2.1)], p.2.2)).map Prod.snd) := by
    have hinit : Primrec (fun p : ℕ × Stmt × State ↦ ([(p.1, p.2.1)], p.2.2)) :=
      (Primrec.list_cons.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
        (Primrec.const ([] : List (ℕ × Stmt)))).pair (Primrec.snd.comp Primrec.snd)
    have hsome : Primrec₂ (fun (_ : ℕ × Stmt × State) (q : List (ℕ × Stmt) × State) ↦ some q.2) :=
      Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)
    exact (Primrec.option_bind (hrun_prim.comp (hpow_prim.comp Primrec.fst) hinit) hsome).of_eq
      fun p ↦ by cases runFrame (2 ^ (p.1 + 1)) ([(p.1, p.2.1)], p.2.2) <;> rfl
  refine hfinal.of_eq fun ⟨k, s, σ⟩ ↦ ?_
  cases h : execStmt k s σ with
  | none =>
    obtain ⟨t, ht, hrun⟩ := (hframe_eq k s σ []).2 h
    have hle : t ≤ 2 ^ (k + 1) := ht.trans (Nat.sub_le _ _)
    rw [hrun_none_mono hle hrun]; rfl
  | some τ =>
    obtain ⟨t, ht, hrun⟩ := (hframe_eq k s σ []).1 τ h
    have hle : t ≤ 2 ^ (k + 1) := ht.trans (Nat.sub_le _ _)
    rw [hrun_nil_mono hle hrun]; rfl

/-! ### Winskel's while-loop lemma (`lem:while-sem`) -/

/-- **Winskel's while-loop lemma** (`lem:while-sem`, sequence form): `while b do s` maps `σ` to
`π` iff there exists a finite sequence of states `σ = σ₀, σ₁, ..., σ_k = π` such that `b` holds
at each `σ_i` (`i < k`), `s` maps `σ_i` to `σ_{i+1}`, and `b` is false at `σ_k = π`. -/
theorem evalStmt_while_iff_exists_seq {b : BExp} {s : Stmt} {σ π : State} :
    EvalStmt (.whileDo b s) σ π ↔
      ∃ (k : ℕ) (states : Fin (k + 1) → State),
        states 0 = σ ∧
        states ⟨k, Nat.lt_succ_self k⟩ = π ∧
        (∀ i : Fin k, evalBExp (states i.castSucc) b = true ∧
          EvalStmt s (states i.castSucc) (states i.succ)) ∧
        evalBExp π b = false := by
  constructor
  · intro h
    generalize hw : Stmt.whileDo b s = w at h
    induction h with
    | assign _ _ _ => cases hw
    | seq _ _ _ _ => cases hw
    | ifTrue _ _ _ => cases hw
    | ifFalse _ => cases hw
    | whileFalse hb =>
      cases hw
      exact ⟨0, fun _ ↦ _, rfl, rfl, fun i ↦ Fin.elim0 i, hb⟩
    | whileTrue hb hs _ _ ih2 =>
      cases hw
      obtain ⟨k, states, h0, hk, hstep, hfalse⟩ := ih2 rfl
      refine ⟨k + 1, Fin.cons _ states, rfl, ?_, ?_, hfalse⟩
      · rw [← Fin.succ_mk, Fin.cons_succ]
        exact hk
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hb, by simpa [h0] using hs⟩
        · intro j
          simpa using hstep j
  · rintro ⟨k, states, h0, hk, hstep, hfalse⟩
    induction k generalizing σ with
    | zero =>
      have hEq : σ = π := h0.symm.trans hk
      subst hEq
      exact EvalStmt.whileFalse hfalse
    | succ m ih =>
      have hfirst := hstep 0
      simp only [Fin.castSucc_zero] at hfirst
      rw [h0] at hfirst
      have htail : EvalStmt (.whileDo b s) (states ⟨1, by omega⟩) π := by
        refine ih (fun j ↦ states j.succ) rfl hk (fun j ↦ ?_)
        simpa using hstep j.succ
      exact EvalStmt.whileTrue hfirst.1 hfirst.2 htail

/-- **Winskel's while-loop lemma** (`lem:while-sem`, Gödel-$\beta$ form): `while b do s` maps `σ`
to `π` iff there exist `k, a, b_β : ℕ` encoding the intermediate state sequence via
`godelBeta a b_β i`. -/
theorem evalStmt_while_iff_exists_beta {b : BExp} {s : Stmt} {σ π : State} :
    EvalStmt (.whileDo b s) σ π ↔
      ∃ (k a c : ℕ),
        decode (α := State) (godelBeta a c 0) = some σ ∧
        decode (α := State) (godelBeta a c k) = some π ∧
        (∀ i < k, ∃ τ₁ τ₂ : State,
          decode (α := State) (godelBeta a c i) = some τ₁ ∧
          decode (α := State) (godelBeta a c (i + 1)) = some τ₂ ∧
          evalBExp τ₁ b = true ∧ EvalStmt s τ₁ τ₂) ∧
        evalBExp π b = false := by
  rw [evalStmt_while_iff_exists_seq]
  constructor
  · rintro ⟨k, states, h0, hk, hstep, hfalse⟩
    let l : List ℕ := List.ofFn fun i : Fin (k + 1) ↦ encode (states i)
    obtain ⟨a, c, hbeta⟩ := godel_beta_lemma l
    refine ⟨k, a, c, ?_, ?_, ?_, hfalse⟩
    · have hlt : 0 < l.length := by simp [l]
      rw [hbeta 0 hlt, show l[0] = encode (states 0) from List.getElem_ofFn .., h0, encodek]
    · have hlt : k < l.length := by simp [l]
      have hget : l[k] = encode (states ⟨k, Nat.lt_succ_self k⟩) := List.getElem_ofFn ..
      rw [hbeta k hlt, hget, hk, encodek]
    · intro i hi
      have hi1 : i < l.length := by simp [l]; omega
      have hi2 : i + 1 < l.length := by simp [l]; omega
      refine ⟨states ⟨i, by omega⟩, states ⟨i + 1, by omega⟩, ?_, ?_, hstep ⟨i, hi⟩⟩
      · rw [hbeta i hi1, show l[i] = encode (states ⟨i, by omega⟩) from List.getElem_ofFn ..,
          encodek]
      · rw [hbeta (i + 1) hi2,
          show l[i + 1] = encode (states ⟨i + 1, by omega⟩) from List.getElem_ofFn .., encodek]
  · rintro ⟨k, a, c, h0, hk, hstep, hfalse⟩
    have hdec : ∀ i : Fin (k + 1), ∃ τ : State, decode (α := State) (godelBeta a c i) = some τ := by
      intro ⟨i, hi⟩
      by_cases hik : i < k
      · obtain ⟨τ₁, _, hτ₁, -⟩ := hstep i hik
        exact ⟨τ₁, hτ₁⟩
      · have heq : i = k := by omega
        subst heq
        exact ⟨π, hk⟩
    choose states hstates using hdec
    refine ⟨k, states, ?_, ?_, ?_, hfalse⟩
    · have := hstates 0
      dsimp only [Fin.val_zero] at this
      rw [h0] at this
      exact Option.some.inj this.symm
    · have := hstates ⟨k, Nat.lt_succ_self k⟩
      rw [hk] at this
      exact Option.some.inj this.symm
    · intro ⟨i, hi⟩
      obtain ⟨τ₁, τ₂, h1, h2, hb, hs⟩ := hstep i hi
      have e1 : states ⟨i, by omega⟩ = τ₁ := by
        have := hstates ⟨i, by omega⟩
        rw [h1] at this
        exact Option.some.inj this.symm
      have e2 : states ⟨i + 1, by omega⟩ = τ₂ := by
        have := hstates ⟨i + 1, by omega⟩
        rw [h2] at this
        exact Option.some.inj this.symm
      simpa [e1, e2] using And.intro hb hs

end Papers.arxiv_2405_16997
