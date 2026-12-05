module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.FiniteTerms

/-!
# Derivable Terms, Finite-State Automata in `FreePreKA`, and Prefix Expansion

This module formalizes Section 4.1 (`sec:automata`) of `arXiv:2411.15979v1` in `FreePreKA X`
for a finite commutable set `X`, under standard Lean axioms:

* `IsDerivable` (`deriv` expansion `e = boolZeroOne (nullHom e) + ∑ x : X, of x * δ x e`).
* Closure of derivability under `0`, `1`, `of x`, `+`, `*` (when either `nullHom e₁ = false` or
  `e₂` is derivable), and `e∗` (when `nullHom e = false`), (`lem:derivable-closure`).
* `FiniteAutomaton` and `IsFiniteState` (`def:finite-state`), together with closure of
  finite-state terms under all pre-Kleene operations (`lem:finite-state-closure`: `0`, `1`,
  `of x`, `+`, `*`, and `e∗` when `nullHom e = false`). Note: closure under `*` and `e∗` uses
  finite sum closure directly via generated finite sums over products / left-factors, proving both
  parts cleanly without needing a separate intermediate helper outside the module.
* `expansion_of_finiteAutomaton` (`lem:expansion`): for any `e` in a `FiniteAutomaton S` and any
  `k : ℕ`, `e = (∑ s ∈ ..., FreePreKA.ofS s) + ∑ s ∈ ..., FreePreKA.ofS s * e_s` where
  the first sum runs over traces `s` of length `< k` with `FreePreKA.ofS s ≤ e`, the second
  runs over traces `s` of length `k`, and each `e_s ∈ S`.

## Main declarations

* `Papers.arxiv_2411_15979.IsDerivable`: derivability predicate on `FreePreKA X`.
* `Papers.arxiv_2411_15979.isDerivable_zero`, `isDerivable_one`, `isDerivable_of`,
  `IsDerivable.add`, `IsDerivable.mul`, `IsDerivable.mul_of_null_false`, `IsDerivable.kstar`:
  closure of derivability (`lem:derivable-closure`).
* `Papers.arxiv_2411_15979.FiniteAutomaton`, `Papers.arxiv_2411_15979.IsFiniteState`:
  finite-state automata and finite-state terms (`def:finite-state`).
* `Papers.arxiv_2411_15979.isFiniteState_zero`, `isFiniteState_one`, `isFiniteState_of`,
  `IsFiniteState.add`, `IsFiniteState.mul`, `IsFiniteState.kstar`: closure of finite-state
  terms (`lem:finite-state-closure`).
* `Papers.arxiv_2411_15979.expansion_of_finiteAutomaton`: prefix unfolding lemma
  (`lem:expansion`).

## Source correspondence

* `arXiv:2411.15979v1`, Section 4.1 (`sec:automata`, `main.tex` lines 1127–1354):
  `IsDerivable`, `FiniteAutomaton`, `IsFiniteState`, `lem:derivable-closure`,
  `lem:finite-state-closure`, and `lem:expansion`.
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

universe u

/-! ### Derivable Terms and Closure (`lem:derivable-closure`) -/

section Derivable

variable {X : CommSet.{u}} [Fintype X]

/-- A term `e : FreePreKA X` over a finite commutable set `X` is **derivable** if there is a
family of derivatives `{δ x | x : X}` satisfying `e = [e]_0 + ∑ x : X, x * δ x`. -/
def IsDerivable (e : FreePreKA X) : Prop :=
  ∃ δ : X → FreePreKA X,
    e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x

theorem isDerivable_def (e : FreePreKA X) :
    IsDerivable e =
      (∃ δ : X → FreePreKA X,
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x) := by
  rfl

theorem isDerivable_iff {e : FreePreKA X} :
    IsDerivable e ↔
      ∃ δ : X → FreePreKA X,
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x :=
  Iff.rfl

private theorem finset_sum_mul_left' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (a : α) (f : ι → α) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, mul_add, ih, Finset.sum_insert hi]

private theorem finset_sum_mul_right' {ι α : Type*} [NonUnitalNonAssocSemiring α]
    (s : Finset ι) (f : ι → α) (b : α) :
    (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_mul, ih, Finset.sum_insert hi]

private theorem add_four_rearrange {α : Type*} [AddCommMonoid α] (a b c d : α) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

/-- `0 : FreePreKA X` is derivable with zero derivatives. -/
@[simp] theorem isDerivable_zero : IsDerivable (0 : FreePreKA X) := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [map_zero, bool_zero_eq_false, boolZeroOne_false, zero_add]
  simp

/-- `1 : FreePreKA X` is derivable with zero derivatives. -/
@[simp] theorem isDerivable_one : IsDerivable (1 : FreePreKA X) := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [map_one, bool_one_eq_true, boolZeroOne_true]
  simp

/-- Every generator `FreePreKA.of y` is derivable. -/
@[simp] theorem isDerivable_of (y : X) :
    IsDerivable (FreePreKA.of y) := by
  classical
  refine ⟨fun x ↦ if x = y then 1 else 0, ?_⟩
  rw [nullHom_of, boolZeroOne_false, zero_add]
  have hterm : ∀ x : X,
      FreePreKA.of x * (if x = y then (1 : FreePreKA X) else 0) =
        if x = y then FreePreKA.of y else 0 := fun x ↦ by
    split_ifs with hxy
    · rw [mul_one, hxy]
    · rw [mul_zero]
  simp_rw [hterm]
  have hsing : ∀ z : X, (∑ x : X, if x = z then FreePreKA.of z else 0) = FreePreKA.of z := by
    intro z
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hxz; simp [hxz]
    · intro hz; exact (hz (Finset.mem_univ z)).elim
  exact (hsing y).symm

/-- `IsDerivable` is closed under addition (`lem:derivable-closure`). -/
theorem IsDerivable.add {e₁ e₂ : FreePreKA X}
    (h₁ : IsDerivable e₁) (h₂ : IsDerivable e₂) : IsDerivable (e₁ + e₂) := by
  obtain ⟨δ₁, he₁⟩ := h₁
  obtain ⟨δ₂, he₂⟩ := h₂
  refine ⟨fun x ↦ δ₁ x + δ₂ x, ?_⟩
  calc
    e₁ + e₂
      = (boolZeroOne (nullHom e₁) + ∑ x : X, FreePreKA.of x * δ₁ x) +
          (boolZeroOne (nullHom e₂) + ∑ x : X, FreePreKA.of x * δ₂ x) := by
          conv_lhs => rw [he₁, he₂]
    _ = (boolZeroOne (nullHom e₁) + boolZeroOne (nullHom e₂)) +
          ((∑ x : X, FreePreKA.of x * δ₁ x) + (∑ x : X, FreePreKA.of x * δ₂ x)) :=
          add_four_rearrange _ _ _ _
    _ = boolZeroOne (nullHom (e₁ + e₂)) +
          ∑ x : X, FreePreKA.of x * (δ₁ x + δ₂ x) := by
          rw [map_add, boolZeroOne_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_add]

/-- When `nullHom e₁ = false` and `e₁` is derivable, `e₁ * e₂` is derivable regardless of
whether `e₂` is derivable (`lem:derivable-closure`). -/
theorem IsDerivable.mul_of_null_false {e₁ e₂ : FreePreKA X}
    (h₁ : IsDerivable e₁) (hnull : nullHom e₁ = false) : IsDerivable (e₁ * e₂) := by
  obtain ⟨δ₁, he₁⟩ := h₁
  refine ⟨fun x ↦ δ₁ x * e₂, ?_⟩
  have hn12 : nullHom (e₁ * e₂) = false := by
    rw [nullHom_mul_eq_and, hnull, Bool.false_and]
  rw [hn12, boolZeroOne_false, zero_add]
  calc
    e₁ * e₂
      = (boolZeroOne (nullHom e₁) + ∑ x : X, FreePreKA.of x * δ₁ x) * e₂ := by
          conv_lhs => rw [he₁]
    _ = (∑ x : X, FreePreKA.of x * δ₁ x) * e₂ := by
          rw [hnull, boolZeroOne_false, zero_add]
    _ = ∑ x : X, FreePreKA.of x * (δ₁ x * e₂) := by
          rw [finset_sum_mul_right']
          refine Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _

/-- Product of two derivable terms is derivable (`lem:derivable-closure`). -/
theorem IsDerivable.mul {e₁ e₂ : FreePreKA X}
    (h₁ : IsDerivable e₁) (h₂ : IsDerivable e₂) : IsDerivable (e₁ * e₂) := by
  obtain ⟨δ₁, he₁⟩ := h₁
  obtain ⟨δ₂, he₂⟩ := h₂
  refine ⟨fun x ↦ boolZeroOne (nullHom e₁) * δ₂ x + δ₁ x * e₂, ?_⟩
  calc
    e₁ * e₂
      = (boolZeroOne (nullHom e₁) + ∑ x : X, FreePreKA.of x * δ₁ x) * e₂ := by
          conv_lhs => rw [he₁]
    _ = boolZeroOne (nullHom e₁) * e₂ + (∑ x : X, FreePreKA.of x * δ₁ x) * e₂ := by
          rw [add_mul]
    _ = boolZeroOne (nullHom e₁) *
          (boolZeroOne (nullHom e₂) + ∑ x : X, FreePreKA.of x * δ₂ x) +
          ∑ x : X, FreePreKA.of x * (δ₁ x * e₂) := by
          congr 1
          · conv_lhs => rw [he₂]
          · rw [finset_sum_mul_right']
            exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    _ = boolZeroOne (nullHom (e₁ * e₂)) +
          ∑ x : X, FreePreKA.of x * (boolZeroOne (nullHom e₁) * δ₂ x + δ₁ x * e₂) := by
          rw [mul_add, map_mul, boolZeroOne_mul, add_assoc]
          congr 1
          rw [finset_sum_mul_left', ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_add, ← mul_assoc, boolZeroOne_mul_comm, mul_assoc]

/-- Star of a derivable term `e` with `nullHom e = false` is derivable
(`lem:derivable-closure`). -/
theorem IsDerivable.kstar {e : FreePreKA X}
    (h : IsDerivable e) (hnull : nullHom e = false) : IsDerivable (e∗) := by
  obtain ⟨δ, he⟩ := h
  refine ⟨fun x ↦ δ x * e∗, ?_⟩
  rw [nullHom_kstar, boolZeroOne_true]
  calc
    e∗ = 1 + e * e∗ := preKstar_eq_one_add_mul e
    _ = 1 + (boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x) * e∗ := by
          conv_lhs => rhs; lhs; rw [he]
    _ = 1 + ∑ x : X, FreePreKA.of x * (δ x * e∗) := by
          rw [hnull, boolZeroOne_false, zero_add, finset_sum_mul_right']
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _

end Derivable

/-! ### Finite-State Automata and Finite-State Terms (`def:finite-state`) -/

section FiniteState

/-- A **finite-state automaton** (`def:finite-state`) over a finite commutable set `X` is a
finite set `S : Finset (FreePreKA X)` containing `1`, closed under finite sums (equivalently `0`
and `+`), and closed under taking derivatives (`∀ e ∈ S, ∃ δ : X → FreePreKA X, ...`). -/
structure FiniteAutomaton (X : CommSet.{u}) [Fintype X] where
  /-- Finite set of states of the automaton. -/
  states : Finset (FreePreKA X)
  /-- `1` belongs to `states`. -/
  one_mem : (1 : FreePreKA X) ∈ states
  /-- `0` belongs to `states` (empty sum). -/
  zero_mem : (0 : FreePreKA X) ∈ states
  /-- `states` is closed under binary addition `+`. -/
  add_mem : ∀ {e₁ e₂ : FreePreKA X}, e₁ ∈ states → e₂ ∈ states → e₁ + e₂ ∈ states
  /-- Every state `e ∈ states` admits derivatives `δ x ∈ states`. -/
  deriv_mem : ∀ {e : FreePreKA X}, e ∈ states →
    ∃ δ : X → FreePreKA X,
      (∀ x : X, δ x ∈ states) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x

namespace FiniteAutomaton

variable {X : CommSet.{u}} [Fintype X]

theorem sum_mem (A : FiniteAutomaton X) {ι : Type*} (s : Finset ι)
    (f : ι → FreePreKA X) (hf : ∀ i ∈ s, f i ∈ A.states) : (∑ i ∈ s, f i) ∈ A.states := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact A.zero_mem
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact A.add_mem (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem boolZeroOne_mem (A : FiniteAutomaton X) (b : Bool) :
    (boolZeroOne b : FreePreKA X) ∈ A.states := by
  cases b
  · rw [boolZeroOne_false]; exact A.zero_mem
  · rw [boolZeroOne_true]; exact A.one_mem

/-- Every state of a `FiniteAutomaton` is derivable. -/
theorem isDerivable_of_mem (A : FiniteAutomaton X) {e : FreePreKA X} (he : e ∈ A.states) :
    IsDerivable e := by
  obtain ⟨δ, _, hδ⟩ := A.deriv_mem he
  exact ⟨δ, hδ⟩

end FiniteAutomaton

/-- A term `e : FreePreKA X` over a finite commutable set `X` is **finite-state** if it belongs
to the states of some `FiniteAutomaton X` (`def:finite-state`). -/
def IsFiniteState {X : CommSet.{u}} [Fintype X] (e : FreePreKA X) : Prop :=
  ∃ A : FiniteAutomaton X, e ∈ A.states

theorem isFiniteState_def {X : CommSet.{u}} [Fintype X] (e : FreePreKA X) :
    IsFiniteState e = ∃ A : FiniteAutomaton X, e ∈ A.states := by
  rfl

theorem isFiniteState_iff {X : CommSet.{u}} [Fintype X] {e : FreePreKA X} :
    IsFiniteState e ↔ ∃ A : FiniteAutomaton X, e ∈ A.states :=
  Iff.rfl

/-- Every finite-state term is derivable. -/
theorem IsFiniteState.isDerivable {X : CommSet.{u}} [Fintype X] {e : FreePreKA X}
    (h : IsFiniteState e) : IsDerivable e := by
  obtain ⟨A, hA⟩ := h
  exact A.isDerivable_of_mem hA

private theorem finset_sum_insert_idem {α : Type*} [IdemSemiring α] [DecidableEq α]
    (a : α) (U : Finset α) :
    a + ∑ u ∈ U, u = ∑ u ∈ insert a U, u := by
  by_cases ha : a ∈ U
  · rw [Finset.insert_eq_of_mem ha]
    have hsplit := Finset.add_sum_erase U (fun u ↦ u) ha
    calc
      a + ∑ u ∈ U, u = a + (a + ∑ u ∈ U.erase a, u) := by rw [← hsplit]
      _ = (a + a) + ∑ u ∈ U.erase a, u := (add_assoc _ _ _).symm
      _ = a + ∑ u ∈ U.erase a, u := by rw [add_idem]
      _ = ∑ u ∈ U, u := hsplit
  · rw [Finset.sum_insert ha]

private theorem finset_sum_add_eq_union {α : Type*} [IdemSemiring α] [DecidableEq α]
    (U₁ U₂ : Finset α) :
    (∑ u ∈ U₁, u) + (∑ u ∈ U₂, u) = ∑ u ∈ U₁ ∪ U₂, u := by
  induction U₁ using Finset.induction_on with
  | empty => simp
  | insert a U₁ ha ih =>
      rw [Finset.sum_insert ha, Finset.insert_union, add_assoc, ih, finset_sum_insert_idem]

/-- **Pre-automaton completion (`lem:generated-automaton`)**: given any finite base set `T` of
terms closed under derivatives into finite sums of `T ∪ {1}`, the closure
`{ ∑ u ∈ U, u | U ⊆ T ∪ {1} }` is a `FiniteAutomaton`. -/
noncomputable def FiniteAutomaton.generated {X : CommSet.{u}} [Fintype X]
    [DecidableEq (FreePreKA X)] (T : Finset (FreePreKA X))
    (hT : ∀ e ∈ T, ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) T, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x) :
    FiniteAutomaton X := by
  let B : Finset (FreePreKA X) := insert (1 : FreePreKA X) T
  let closure : Finset (FreePreKA X) := B.powerset.image fun U ↦ ∑ u ∈ U, u
  have mem_closure_of_sum_sub : ∀ U ⊆ B, (∑ u ∈ U, u) ∈ closure := fun U hU ↦
    Finset.mem_image.mpr ⟨U, Finset.mem_powerset.mpr hU, rfl⟩
  have one_mem_B : (1 : FreePreKA X) ∈ B := Finset.mem_insert_self _ _
  have add_mem_closure : ∀ {e₁ e₂ : FreePreKA X},
      e₁ ∈ closure → e₂ ∈ closure → e₁ + e₂ ∈ closure := by
    intro e₁ e₂ h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨U₁, hU₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨U₂, hU₂, rfl⟩
    rw [Finset.mem_powerset] at hU₁ hU₂
    rw [finset_sum_add_eq_union]
    exact mem_closure_of_sum_sub (U₁ ∪ U₂) (Finset.union_subset hU₁ hU₂)
  exact
    { states := closure
      one_mem := by
        simpa using mem_closure_of_sum_sub {1} (Finset.singleton_subset_iff.mpr one_mem_B)
      zero_mem := by
        simpa using mem_closure_of_sum_sub ∅ (Finset.empty_subset B)
      add_mem := add_mem_closure
      deriv_mem := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨U, hU, rfl⟩
        rw [Finset.mem_powerset] at hU
        induction U using Finset.induction_on with
        | empty =>
            refine ⟨fun _ ↦ 0, fun _ ↦ by
              simpa using mem_closure_of_sum_sub ∅ (Finset.empty_subset B), ?_⟩
            rw [Finset.sum_empty, map_zero, bool_zero_eq_false, boolZeroOne_false, zero_add]
            simp
        | insert u U hu ih =>
            have huB : u ∈ B := hU (Finset.mem_insert_self u U)
            have hUB : U ⊆ B := fun v hv ↦ hU (Finset.mem_insert_of_mem hv)
            have hU_mem : (∑ v ∈ U, v) ∈ closure := mem_closure_of_sum_sub U hUB
            obtain ⟨δU, hδU_mem, hδU_eq⟩ := ih hUB hU_mem
            have hu_deriv : ∃ δu : X → FreePreKA X,
                (∀ x : X, δu x ∈ closure) ∧
                  u = boolZeroOne (nullHom u) + ∑ x : X, FreePreKA.of x * δu x := by
              rcases Finset.mem_insert.mp huB with rfl | huT
              · refine ⟨fun _ ↦ 0, fun _ ↦ by
                    simpa using mem_closure_of_sum_sub ∅ (Finset.empty_subset B), ?_⟩
                rw [map_one, bool_one_eq_true, boolZeroOne_true]
                simp
              · obtain ⟨δu, hδu_sub, hδu_eq⟩ := hT u huT
                refine ⟨δu, fun x ↦ ?_, hδu_eq⟩
                obtain ⟨Vx, hVx_sub, hVx_eq⟩ := hδu_sub x
                exact hVx_eq ▸ mem_closure_of_sum_sub Vx hVx_sub
            obtain ⟨δu, hδu_mem, hδu_eq⟩ := hu_deriv
            refine ⟨fun x ↦ δu x + δU x, fun x ↦ add_mem_closure (hδu_mem x) (hδU_mem x), ?_⟩
            rw [Finset.sum_insert hu]
            calc
              u + ∑ v ∈ U, v
                = (boolZeroOne (nullHom u) + ∑ x : X, FreePreKA.of x * δu x) +
                    (boolZeroOne (nullHom (∑ v ∈ U, v)) +
                      ∑ x : X, FreePreKA.of x * δU x) := by
                    conv_lhs => rw [hδu_eq, hδU_eq]
              _ = (boolZeroOne (nullHom u) + boolZeroOne (nullHom (∑ v ∈ U, v))) +
                    ((∑ x : X, FreePreKA.of x * δu x) +
                      (∑ x : X, FreePreKA.of x * δU x)) :=
                    add_four_rearrange _ _ _ _
              _ = boolZeroOne (nullHom (u + ∑ v ∈ U, v)) +
                    ∑ x : X, FreePreKA.of x * (δu x + δU x) := by
                    rw [map_add, boolZeroOne_add, ← Finset.sum_add_distrib]
                    congr 1
                    exact Finset.sum_congr rfl fun x _ ↦ (mul_add _ _ _).symm }

theorem FiniteAutomaton.mem_generated_of_mem {X : CommSet.{u}} [Fintype X]
    [DecidableEq (FreePreKA X)] {T : Finset (FreePreKA X)}
    (hT : ∀ e ∈ T, ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) T, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x)
    {e : FreePreKA X} (he : e ∈ T) :
    e ∈ (FiniteAutomaton.generated T hT).states := by
  change e ∈ (insert (1 : FreePreKA X) T).powerset.image (fun U ↦ ∑ u ∈ U, u)
  refine Finset.mem_image.mpr ⟨({e} : Finset (FreePreKA X)), ?_, ?_⟩
  · exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem he))
  · exact Finset.sum_singleton (f := fun u : FreePreKA X ↦ u) e

/-- `0` is finite-state (`lem:finite-state-closure`). -/
@[simp] theorem isFiniteState_zero {X : CommSet.{u}} [Fintype X] :
    IsFiniteState (0 : FreePreKA X) := by
  classical
  have hT : ∀ e ∈ (∅ : Finset (FreePreKA X)), ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) ∅, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x :=
    fun _ h ↦ (Finset.notMem_empty _ h).elim
  exact ⟨FiniteAutomaton.generated ∅ hT, (FiniteAutomaton.generated ∅ hT).zero_mem⟩

/-- `1` is finite-state (`lem:finite-state-closure`). -/
@[simp] theorem isFiniteState_one {X : CommSet.{u}} [Fintype X] :
    IsFiniteState (1 : FreePreKA X) := by
  classical
  have hT : ∀ e ∈ (∅ : Finset (FreePreKA X)), ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) ∅, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x :=
    fun _ h ↦ (Finset.notMem_empty _ h).elim
  exact ⟨FiniteAutomaton.generated ∅ hT, (FiniteAutomaton.generated ∅ hT).one_mem⟩

/-- Every generator `FreePreKA.of y` is finite-state (`lem:finite-state-closure`). -/
@[simp] theorem isFiniteState_of {X : CommSet.{u}} [Fintype X] (y : X) :
    IsFiniteState (FreePreKA.of y) := by
  classical
  let T : Finset (FreePreKA X) := {FreePreKA.of y}
  have hT : ∀ e ∈ T, ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) T, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    refine ⟨fun x ↦ if x = y then 1 else 0, fun x ↦ ?_, ?_⟩
    · by_cases hxy : x = y
      · refine ⟨{1}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ?_⟩
        simp [hxy]
      · refine ⟨∅, Finset.empty_subset _, ?_⟩
        simp [hxy]
    · rw [nullHom_of, boolZeroOne_false, zero_add]
      have hterm : ∀ x : X,
          FreePreKA.of x * (if x = y then (1 : FreePreKA X) else 0) =
            if x = y then FreePreKA.of y else 0 := fun x ↦ by
        split_ifs with hxy
        · rw [mul_one, hxy]
        · rw [mul_zero]
      simp_rw [hterm]
      symm
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [hxy]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
  exact ⟨FiniteAutomaton.generated T hT,
    FiniteAutomaton.mem_generated_of_mem hT (Finset.mem_singleton_self _)⟩

/-- Sum of finite-state terms is finite-state (`lem:finite-state-closure`). -/
theorem IsFiniteState.add {X : CommSet.{u}} [Fintype X] {e₁ e₂ : FreePreKA X}
    (h₁ : IsFiniteState e₁) (h₂ : IsFiniteState e₂) : IsFiniteState (e₁ + e₂) := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  let pairFn : FreePreKA X × FreePreKA X → FreePreKA X := fun p ↦ p.1 + p.2
  let T : Finset (FreePreKA X) := (A₁.states ×ˢ A₂.states).image pairFn
  have hT : ∀ e ∈ T, ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) T, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    dsimp only at hab
    obtain ⟨δ₁, hδ₁_mem, hδ₁_eq⟩ := A₁.deriv_mem hab.1
    obtain ⟨δ₂, hδ₂_mem, hδ₂_eq⟩ := A₂.deriv_mem hab.2
    refine ⟨fun x ↦ δ₁ x + δ₂ x, fun x ↦ ?_, ?_⟩
    · refine ⟨{δ₁ x + δ₂ x}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ?_),
        (Finset.sum_singleton (f := fun u : FreePreKA X ↦ u) _).symm⟩
      exact Finset.mem_image.mpr ⟨(δ₁ x, δ₂ x), Finset.mem_product.mpr ⟨hδ₁_mem x, hδ₂_mem x⟩, rfl⟩
    · change a + b = boolZeroOne (nullHom (a + b)) + ∑ x : X, FreePreKA.of x * (δ₁ x + δ₂ x)
      calc
        a + b
          = (boolZeroOne (nullHom a) + ∑ x : X, FreePreKA.of x * δ₁ x) +
              (boolZeroOne (nullHom b) + ∑ x : X, FreePreKA.of x * δ₂ x) := by
              conv_lhs => rw [hδ₁_eq, hδ₂_eq]
        _ = (boolZeroOne (nullHom a) + boolZeroOne (nullHom b)) +
              ((∑ x : X, FreePreKA.of x * δ₁ x) + (∑ x : X, FreePreKA.of x * δ₂ x)) :=
              add_four_rearrange _ _ _ _
        _ = boolZeroOne (nullHom (a + b)) +
              ∑ x : X, FreePreKA.of x * (δ₁ x + δ₂ x) := by
              rw [map_add, boolZeroOne_add, ← Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun x _ ↦ (mul_add _ _ _).symm
  refine ⟨FiniteAutomaton.generated T hT, FiniteAutomaton.mem_generated_of_mem hT ?_⟩
  exact Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_product.mpr ⟨hA₁, hA₂⟩, rfl⟩

/-- Product of finite-state terms is finite-state (`lem:finite-state-closure`). -/
theorem IsFiniteState.mul {X : CommSet.{u}} [Fintype X] {e₁ e₂ : FreePreKA X}
    (h₁ : IsFiniteState e₁) (h₂ : IsFiniteState e₂) : IsFiniteState (e₁ * e₂) := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  let pairFn : FreePreKA X × FreePreKA X → FreePreKA X := fun p ↦ p.1 * p.2
  let T : Finset (FreePreKA X) := (A₁.states ×ˢ A₂.states).image pairFn
  have hT : ∀ e ∈ T, ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) T, δ x = ∑ u ∈ U, u) ∧
        e = boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δ x := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product] at hab
    dsimp only at hab
    obtain ⟨δ₁, hδ₁_mem, hδ₁_eq⟩ := A₁.deriv_mem hab.1
    obtain ⟨δ₂, hδ₂_mem, hδ₂_eq⟩ := A₂.deriv_mem hab.2
    let da : X → FreePreKA X := fun x ↦ boolZeroOne (nullHom a) * δ₂ x + δ₁ x * b
    refine ⟨da, fun x ↦ ?_, ?_⟩
    · have hm₁ : boolZeroOne (nullHom a) * δ₂ x ∈ T := Finset.mem_image.mpr
        ⟨(boolZeroOne (nullHom a), δ₂ x),
          Finset.mem_product.mpr ⟨A₁.boolZeroOne_mem (nullHom a), hδ₂_mem x⟩, rfl⟩
      have hm₂ : δ₁ x * b ∈ T := Finset.mem_image.mpr
        ⟨(δ₁ x, b), Finset.mem_product.mpr ⟨hδ₁_mem x, hab.2⟩, rfl⟩
      refine ⟨{boolZeroOne (nullHom a) * δ₂ x, δ₁ x * b}, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_insert_of_mem hm₁
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_insert_of_mem hm₂
      · rw [← finset_sum_insert_idem, Finset.sum_singleton]
    · change a * b = boolZeroOne (nullHom (a * b)) + ∑ x : X, FreePreKA.of x * da x
      calc
        a * b
          = (boolZeroOne (nullHom a) + ∑ x : X, FreePreKA.of x * δ₁ x) * b := by
              conv_lhs => rw [hδ₁_eq]
        _ = boolZeroOne (nullHom a) * b + (∑ x : X, FreePreKA.of x * δ₁ x) * b := add_mul _ _ _
        _ = boolZeroOne (nullHom a) *
              (boolZeroOne (nullHom b) + ∑ x : X, FreePreKA.of x * δ₂ x) +
              ∑ x : X, FreePreKA.of x * (δ₁ x * b) := by
              congr 1
              · conv_lhs => rw [hδ₂_eq]
              · rw [finset_sum_mul_right']
                exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
        _ = boolZeroOne (nullHom (a * b)) +
              ∑ x : X, FreePreKA.of x * da x := by
              rw [mul_add, map_mul, boolZeroOne_mul, add_assoc]
              congr 1
              rw [finset_sum_mul_left', ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [da]
              rw [mul_add, ← mul_assoc, boolZeroOne_mul_comm, mul_assoc]
  refine ⟨FiniteAutomaton.generated T hT, FiniteAutomaton.mem_generated_of_mem hT ?_⟩
  exact Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_product.mpr ⟨hA₁, hA₂⟩, rfl⟩

/-- Kleene star of a finite-state term `e` with `nullHom e = false` is finite-state
(`lem:finite-state-closure`). -/
theorem IsFiniteState.kstar {X : CommSet.{u}} [Fintype X] {e : FreePreKA X}
    (h : IsFiniteState e) (hnull : nullHom e = false) : IsFiniteState (e∗) := by
  classical
  obtain ⟨A, hA⟩ := h
  obtain ⟨δe, hδe_mem, hδe_eq⟩ := A.deriv_mem hA
  let T : Finset (FreePreKA X) := A.states.image (fun a ↦ a * e∗)
  have hT : ∀ t ∈ T, ∃ δ : X → FreePreKA X,
      (∀ x : X, ∃ U ⊆ insert (1 : FreePreKA X) T, δ x = ∑ u ∈ U, u) ∧
        t = boolZeroOne (nullHom t) + ∑ x : X, FreePreKA.of x * δ x := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    obtain ⟨δa, hδa_mem, hδa_eq⟩ := A.deriv_mem ha
    let da : X → FreePreKA X := fun x ↦ (boolZeroOne (nullHom a) * δe x + δa x) * e∗
    refine ⟨da, fun x ↦ ?_, ?_⟩
    · refine ⟨{(boolZeroOne (nullHom a) * δe x + δa x) * e∗},
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ?_),
        (Finset.sum_singleton (f := fun u : FreePreKA X ↦ u) _).symm⟩
      refine Finset.mem_image.mpr ⟨boolZeroOne (nullHom a) * δe x + δa x, ?_, rfl⟩
      cases nullHom a
      · rw [boolZeroOne_false, zero_mul, zero_add]; exact hδa_mem x
      · rw [boolZeroOne_true, one_mul]; exact A.add_mem (hδe_mem x) (hδa_mem x)
    · have hestar : e∗ = 1 + ∑ x : X, FreePreKA.of x * (δe x * e∗) := by
        calc
          e∗ = 1 + e * e∗ := preKstar_eq_one_add_mul e
          _ = 1 + (boolZeroOne (nullHom e) + ∑ x : X, FreePreKA.of x * δe x) * e∗ := by
                conv_lhs => rhs; lhs; rw [hδe_eq]
          _ = 1 + ∑ x : X, FreePreKA.of x * (δe x * e∗) := by
                rw [hnull, boolZeroOne_false, zero_add, finset_sum_mul_right']
                congr 1
                exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
      have hna : nullHom (a * e∗) = nullHom a := by
        rw [nullHom_mul_eq_and, nullHom_kstar, Bool.and_true]
      calc
        a * e∗
          = (boolZeroOne (nullHom a) + ∑ x : X, FreePreKA.of x * δa x) * e∗ := by
              conv_lhs => lhs; rw [hδa_eq]
        _ = boolZeroOne (nullHom a) * e∗ + (∑ x : X, FreePreKA.of x * δa x) * e∗ := add_mul _ _ _
        _ = boolZeroOne (nullHom a) * (1 + ∑ x : X, FreePreKA.of x * (δe x * e∗)) +
              ∑ x : X, FreePreKA.of x * (δa x * e∗) := by
              congr 1
              · conv_lhs => rhs; rw [hestar]
              · rw [finset_sum_mul_right']
                exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
        _ = boolZeroOne (nullHom (a * e∗)) + ∑ x : X, FreePreKA.of x * da x := by
              rw [mul_add, mul_one, hna, add_assoc]
              congr 1
              rw [finset_sum_mul_left', ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [da]
              rw [add_mul, mul_add, ← mul_assoc, boolZeroOne_mul_comm, mul_assoc, mul_assoc]
  refine ⟨FiniteAutomaton.generated T hT, FiniteAutomaton.mem_generated_of_mem hT ?_⟩
  exact Finset.mem_image.mpr ⟨1, A.one_mem, one_mul _⟩

theorem isFiniteState_ofS {X : CommSet.{u}} [Fintype X] (s : TraceMonoid X) :
    IsFiniteState (FreePreKA.ofS s) := by
  classical
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one (TraceMonoid.mk X), map_one]; exact isFiniteState_one
  | of_mul x w ih =>
      rw [map_mul (TraceMonoid.mk X), TraceMonoid.mk_of, map_mul FreePreKA.ofS,
        FreePreKA.ofS_of]
      exact (isFiniteState_of x).mul ih

theorem isFiniteState_finset_sum {X : CommSet.{u}} [Fintype X] {ι : Type*} (s : Finset ι)
    (f : ι → FreePreKA X) (hf : ∀ i ∈ s, IsFiniteState (f i)) :
    IsFiniteState (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, isFiniteState_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `allCharTerm X = ∑ x : X, of x` is finite-state over any finite commutable set `X`. -/
theorem isFiniteState_allCharTerm {X : CommSet.{u}} [Fintype X] :
    IsFiniteState (allCharTerm X) := by
  classical
  rw [allCharTerm_def]
  exact isFiniteState_finset_sum Finset.univ FreePreKA.of fun x _ ↦ isFiniteState_of x

/-- `allTrace X = (∑ x : X, of x)∗` is finite-state over any finite commutable set `X`. -/
theorem isFiniteState_allTrace {X : CommSet.{u}} [Fintype X] :
    IsFiniteState (allTrace X) := by
  rw [allTrace_def]
  refine (isFiniteState_allCharTerm (X := X)).kstar ?_
  classical
  rw [allCharTerm_def]
  induction (Finset.univ : Finset X.carrier) using Finset.induction_on with
  | empty => simp [bool_zero_eq_false]
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, nullHom_add_eq_or, nullHom_of, ih, Bool.false_or]

end FiniteState

/-! ### Prefix Expansion Lemma (`lem:expansion`) -/

section Expansion

/-- Finset of all traces over finite `X` of exact word length `k`. -/
noncomputable def traceFinsetExact (X : CommSet.{u}) [Fintype X] (k : ℕ) :
    Finset (TraceMonoid X) :=
  (TraceMonoid.finite_setOf_wordLength_eq (X := X) k).toFinset

@[simp] theorem mem_traceFinsetExact {X : CommSet.{u}} [Fintype X] {k : ℕ}
    {s : TraceMonoid X} :
    s ∈ traceFinsetExact X k ↔ TraceMonoid.wordLength s = k :=
  Set.Finite.mem_toFinset _

/-- Finset of all traces `s` over finite `X` with `FreePreKA.ofS s ≤ e` and `wordLength s < k`. -/
noncomputable def traceFinsetLeLt {X : CommSet.{u}} [Fintype X]
    (e : FreePreKA X) (k : ℕ) : Finset (TraceMonoid X) :=
  ((TraceMonoid.finite_setOf_wordLength_lt (X := X) k).subset
    (fun (_ : TraceMonoid X) (h : FreePreKA.ofS _ ≤ e ∧ TraceMonoid.wordLength _ < k) ↦ h.2)
    : Set.Finite {s : TraceMonoid X | FreePreKA.ofS s ≤ e ∧
      TraceMonoid.wordLength s < k}).toFinset

@[simp] theorem mem_traceFinsetLeLt {X : CommSet.{u}} [Fintype X]
    {e : FreePreKA X} {k : ℕ} {s : TraceMonoid X} :
    s ∈ traceFinsetLeLt e k ↔ FreePreKA.ofS s ≤ e ∧ TraceMonoid.wordLength s < k :=
  Set.Finite.mem_toFinset _

/-- Finset of pairs `(s', x) : TraceMonoid X × X` with `wordLength s' = k` and
`s' * TraceMonoid.of x = s`. -/
private noncomputable def tracePredecessors {X : CommSet.{u}} [Fintype X]
    (k : ℕ) (s : TraceMonoid X) : Finset (TraceMonoid X × X) := by
  classical
  exact (traceFinsetExact X k ×ˢ (Finset.univ : Finset X)).filter
    fun p ↦ p.1 * TraceMonoid.of p.2 = s

private theorem mem_tracePredecessors {X : CommSet.{u}} [Fintype X] {k : ℕ}
    {s : TraceMonoid X} {p : TraceMonoid X × X} :
    p ∈ tracePredecessors k s ↔
      TraceMonoid.wordLength p.1 = k ∧ p.1 * TraceMonoid.of p.2 = s := by
  simp [tracePredecessors, Finset.mem_filter, Finset.mem_product, mem_traceFinsetExact]

private theorem traceFinsetExact_zero {X : CommSet.{u}} [Fintype X] :
    traceFinsetExact X 0 = {1} := by
  ext s
  simp [mem_traceFinsetExact]

private theorem traceFinsetLeLt_zero {X : CommSet.{u}} [Fintype X] (e : FreePreKA X) :
    traceFinsetLeLt e 0 = ∅ := by
  ext s
  simp [mem_traceFinsetLeLt]

private theorem langHom_finset_sum' {X : CommSet.{u}} {ι : Type*} (s : Finset ι)
    (g : ι → FreePreKA X) :
    langHom (∑ i ∈ s, g i) = ∑ i ∈ s, langHom (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, map_add, ih, Finset.sum_insert hi]

private theorem finset_sum_product' {α β γ : Type*} [AddCommMonoid γ]
    (s : Finset α) (t : Finset β) (f : α → β → γ) :
    ∑ a ∈ s, ∑ b ∈ t, f a b = ∑ p ∈ s ×ˢ t, f p.1 p.2 := by
  classical
  rw [Finset.product_eq_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_image]
    intro b₁ _ b₂ _ h
    exact (Prod.mk.inj h).2
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨b₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private theorem mem_regLang_finset_sum_iff {X : CommSet.{u}} {ι : Type*}
    (U : Finset ι) (f : ι → RegLang X) (s : TraceMonoid X) :
    s ∈ ∑ i ∈ U, f i ↔ ∃ i ∈ U, s ∈ f i := by
  classical
  induction U using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
      exact RegMonoidLang.notMem_zero s
  | insert a U ha ih =>
      rw [Finset.sum_insert ha, RegMonoidLang.mem_add]
      constructor
      · rintro (h | h)
        · exact ⟨a, Finset.mem_insert_self a U, h⟩
        · obtain ⟨i, hi, hsi⟩ := ih.mp h
          exact ⟨i, Finset.mem_insert_of_mem hi, hsi⟩
      · rintro ⟨i, hi, hsi⟩
        rcases Finset.mem_insert.mp hi with rfl | hiU
        · exact Or.inl hsi
        · exact Or.inr (ih.mpr ⟨i, hiU, hsi⟩)

/-- **Prefix Expansion Lemma (`lem:expansion`)**: for any state `e` of a `FiniteAutomaton A` and
any depth `k : ℕ`, there exists a family `res : TraceMonoid X → FreePreKA X` of states in `A.states`
such that `e = (∑ s ∈ traceFinsetLeLt e k, FreePreKA.ofS s) +
  ∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * res s`. -/
theorem expansion_of_finiteAutomaton {X : CommSet.{u}} [Fintype X]
    (A : FiniteAutomaton X) {e : FreePreKA X} (he : e ∈ A.states) (k : ℕ) :
    ∃ res : TraceMonoid X → FreePreKA X,
      (∀ s : TraceMonoid X, res s ∈ A.states) ∧
        e = (∑ s ∈ traceFinsetLeLt e k, FreePreKA.ofS s) +
          ∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * res s := by
  classical
  induction k with
  | zero =>
      refine ⟨fun _ ↦ e, fun _ ↦ he, ?_⟩
      rw [traceFinsetLeLt_zero, traceFinsetExact_zero, Finset.sum_empty, Finset.sum_singleton,
        zero_add, map_one, one_mul]
  | succ k ih =>
      obtain ⟨res, hres_mem, hdecomp⟩ := ih
      choose δ hδ_mem hδ_eq using fun s : TraceMonoid X ↦ A.deriv_mem (hres_mem s)
      have hmid :
          (∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * boolZeroOne (nullHom (res s))) =
            ∑ s ∈ (traceFinsetExact X k).filter (fun s ↦ FreePreKA.ofS s ≤ e),
              FreePreKA.ofS s := by
        have hiff : ∀ s ∈ traceFinsetExact X k,
            nullHom (res s) = true ↔ FreePreKA.ofS s ≤ e := by
          intro s hs
          have hslen : TraceMonoid.wordLength s = k := mem_traceFinsetExact.mp hs
          rw [ofS_le_iff_mem_langHom, hdecomp, map_add,
            langHom_finset_sum', langHom_finset_sum']
          have hnot_lt : s ∉ (∑ t ∈ traceFinsetLeLt e k, langHom (FreePreKA.ofS t)) := by
            intro hmem
            obtain ⟨t, ht, hst⟩ := (mem_regLang_finset_sum_iff _ _ s).mp hmem
            rw [langHom_ofS, RegLang.mem_ofS] at hst
            have htlt := (mem_traceFinsetLeLt.mp ht).2
            rw [← hst, hslen] at htlt
            exact Nat.lt_irrefl k htlt
          have hmem_exact : s ∈ (∑ t ∈ traceFinsetExact X k,
              langHom (FreePreKA.ofS t * res t)) ↔ nullHom (res s) = true := by
            rw [mem_regLang_finset_sum_iff]
            constructor
            · rintro ⟨t, ht, hst⟩
              rw [map_mul, RegMonoidLang.mem_mul] at hst
              obtain ⟨s₁, hs₁, s₂, hs₂, hmul⟩ := hst
              rw [langHom_ofS, RegLang.mem_ofS] at hs₁
              have hlen_t : TraceMonoid.wordLength t = k := mem_traceFinsetExact.mp ht
              have hlen_eq : TraceMonoid.wordLength s₁ + TraceMonoid.wordLength s₂ = k := by
                rw [← TraceMonoid.wordLength_mul, hmul, hslen]
              have hlen_s₁ : TraceMonoid.wordLength s₁ = k := by rw [hs₁, hlen_t]
              have hlen_s₂ : TraceMonoid.wordLength s₂ = 0 := by omega
              have hs₂1 : s₂ = 1 := TraceMonoid.wordLength_eq_zero_iff.mp hlen_s₂
              have hst_eq : t = s := by rw [← hs₁, ← hmul, hs₂1, mul_one]
              rw [hst_eq] at hs₂
              rw [nullHom_eq_true_iff_one_le, ← map_one (FreePreKA.ofS (X := X)), ← hs₂1]
              exact ofS_le_iff_mem_langHom.mpr hs₂
            · intro hnull
              refine ⟨s, hs, ?_⟩
              rw [map_mul, RegMonoidLang.mem_mul]
              refine ⟨s, by rw [langHom_ofS, RegLang.mem_ofS], 1, ?_, mul_one s⟩
              have h1 := nullHom_eq_true_iff_one_le.mp hnull
              rw [← map_one FreePreKA.ofS] at h1
              exact ofS_le_iff_mem_langHom.mp h1
          rw [RegMonoidLang.mem_add]
          constructor
          · intro hnull
            exact Or.inr (hmem_exact.mpr hnull)
          · rintro (hl | hr)
            · exact (hnot_lt hl).elim
            · exact hmem_exact.mp hr
        rw [← Finset.sum_filter_add_sum_filter_not (traceFinsetExact X k)
          (fun s ↦ FreePreKA.ofS s ≤ e)]
        have hpart1 :
            (∑ s ∈ (traceFinsetExact X k).filter (fun s ↦ FreePreKA.ofS s ≤ e),
              FreePreKA.ofS s * boolZeroOne (nullHom (res s))) =
              ∑ s ∈ (traceFinsetExact X k).filter (fun s ↦ FreePreKA.ofS s ≤ e),
                FreePreKA.ofS s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_filter] at hs
          rw [(hiff s hs.1).mpr hs.2, boolZeroOne_true, mul_one]
        have hpart2 :
            (∑ s ∈ (traceFinsetExact X k).filter (fun s ↦ ¬ FreePreKA.ofS s ≤ e),
              FreePreKA.ofS s * boolZeroOne (nullHom (res s))) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_filter] at hs
          have hfalse : nullHom (res s) = false := by
            cases hnb : nullHom (res s)
            · rfl
            · exact (hs.2 ((hiff s hs.1).mp hnb)).elim
          rw [hfalse, boolZeroOne_false, mul_zero]
        rw [hpart1, hpart2, add_zero]
      have hlt_split :
          traceFinsetLeLt e (k + 1) =
            traceFinsetLeLt e k ∪ (traceFinsetExact X k).filter (fun s ↦ FreePreKA.ofS s ≤ e) := by
        ext s
        simp only [mem_traceFinsetLeLt, Finset.mem_union, Finset.mem_filter, mem_traceFinsetExact]
        constructor
        · rintro ⟨hle, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl ⟨hle, hlt'⟩
          · exact Or.inr ⟨heq, hle⟩
        · rintro (⟨hle, hlt'⟩ | ⟨heq, hle⟩)
          · exact ⟨hle, Nat.lt_succ_of_lt hlt'⟩
          · exact ⟨hle, heq ▸ Nat.lt_succ_self k⟩
      have hdisj_lt : Disjoint (traceFinsetLeLt e k)
          ((traceFinsetExact X k).filter (fun s ↦ FreePreKA.ofS s ≤ e)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [mem_traceFinsetLeLt] at hs1
        rw [Finset.mem_filter, mem_traceFinsetExact] at hs2
        omega
      let res' : TraceMonoid X → FreePreKA X :=
        fun s ↦ ∑ p ∈ tracePredecessors k s, δ p.1 p.2
      refine ⟨res', fun s ↦ A.sum_mem _ _ (fun p _ ↦ hδ_mem p.1 p.2), ?_⟩
      have htail :
          (∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * ∑ x : X, FreePreKA.of x * δ s x) =
            ∑ s ∈ traceFinsetExact X (k + 1), FreePreKA.ofS s * res' s := by
        calc
          (∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * ∑ x : X, FreePreKA.of x * δ s x)
            = ∑ s ∈ traceFinsetExact X k, ∑ x : X,
                FreePreKA.ofS (s * TraceMonoid.of x) * δ s x := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [finset_sum_mul_left']
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [map_mul, FreePreKA.ofS_of, mul_assoc]
          _ = ∑ p ∈ traceFinsetExact X k ×ˢ (Finset.univ : Finset X),
                FreePreKA.ofS (p.1 * TraceMonoid.of p.2) * δ p.1 p.2 :=
                finset_sum_product' (traceFinsetExact X k) Finset.univ
                  (fun s x ↦ FreePreKA.ofS (s * TraceMonoid.of x) * δ s x)
          _ = ∑ s ∈ traceFinsetExact X (k + 1), ∑ p ∈ tracePredecessors k s,
                FreePreKA.ofS (p.1 * TraceMonoid.of p.2) * δ p.1 p.2 := by
                rw [← Finset.sum_fiberwise_of_maps_to
                  (g := fun p : TraceMonoid X × X ↦ p.1 * TraceMonoid.of p.2)]
                · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
                  ext p
                  simp [tracePredecessors, Finset.mem_filter, Finset.mem_product]
                · intro p hp
                  rw [Finset.mem_product, mem_traceFinsetExact] at hp
                  rw [mem_traceFinsetExact, TraceMonoid.wordLength_mul, TraceMonoid.wordLength_of,
                    hp.1]
          _ = ∑ s ∈ traceFinsetExact X (k + 1), FreePreKA.ofS s * res' s := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                dsimp only [res']
                rw [finset_sum_mul_left']
                refine Finset.sum_congr rfl fun p hp ↦ ?_
                rw [mem_tracePredecessors] at hp
                rw [hp.2]
      calc
        e = (∑ s ∈ traceFinsetLeLt e k, FreePreKA.ofS s) +
              ∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * res s := hdecomp
        _ = (∑ s ∈ traceFinsetLeLt e k, FreePreKA.ofS s) +
              ∑ s ∈ traceFinsetExact X k,
                FreePreKA.ofS s *
                  (boolZeroOne (nullHom (res s)) + ∑ x : X, FreePreKA.of x * δ s x) := by
              congr 1
              exact Finset.sum_congr rfl fun s _ ↦ congrArg (FreePreKA.ofS s * ·) (hδ_eq s)
        _ = (∑ s ∈ traceFinsetLeLt e k, FreePreKA.ofS s) +
              ((∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * boolZeroOne (nullHom (res s))) +
                ∑ s ∈ traceFinsetExact X k, FreePreKA.ofS s * ∑ x : X, FreePreKA.of x * δ s x) := by
              congr 1
              simp_rw [mul_add, Finset.sum_add_distrib]
        _ = ((∑ s ∈ traceFinsetLeLt e k, FreePreKA.ofS s) +
              ∑ s ∈ (traceFinsetExact X k).filter (fun s ↦ FreePreKA.ofS s ≤ e),
                FreePreKA.ofS s) +
              ∑ s ∈ traceFinsetExact X (k + 1), FreePreKA.ofS s * res' s := by
              rw [hmid, htail, ← add_assoc]
        _ = (∑ s ∈ traceFinsetLeLt e (k + 1), FreePreKA.ofS s) +
              ∑ s ∈ traceFinsetExact X (k + 1), FreePreKA.ofS s * res' s := by
              rw [hlt_split, Finset.sum_union hdisj_lt]

end Expansion

end Papers.arxiv_2411_15979

