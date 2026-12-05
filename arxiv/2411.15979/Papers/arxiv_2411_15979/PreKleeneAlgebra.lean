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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Int.Order.Basic

/-!
# Pre-Kleene Algebras, Star-Continuity, Separating Counterexamples, and Categories

Algebraic foundations of left-biased pre-Kleene algebras, star-idempotent algebras, Kleene
algebras, and star-continuous Kleene algebras under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15979.PreKleeneAlgebra`: idempotent semiring equipped with a unary star
  satisfying left unfolding `1 + a * a∗ = a∗`.
* `Papers.arxiv_2411_15979.kleeneAlgebraOfInduction`: upgrades a `PreKleeneAlgebra` satisfying
  left and right star induction to a `KleeneAlgebra`.
* `Papers.arxiv_2411_15979.IsStarIdempotent`,
  `Papers.arxiv_2411_15979.IsStarContinuousKleeneAlgebra`,
  `Papers.arxiv_2411_15979.kleeneAlgebraOfIsStarContinuous`: star-idempotence property of weak
  Kleene algebras and star-continuity (`p * q∗ * r = ⨆ n, p * q ^ n * r`), together with the proof
  that every star-continuous pre-Kleene algebra is a Kleene algebra.
* `Papers.arxiv_2411_15979.KozenPreKA`: Kozen's tropical pre-Kleene algebra on
  `ℕ ∪ {⊥, ⊤}`, validating left unfolding while refuting `(0∗)∗ = 0∗` and the Kleene induction
  axioms.
* `Papers.arxiv_2411_15979.KozenLexKA`: Kozen's lexicographic Kleene algebra on
  `(ℤ ×ₗ ℤ) ∪ {⊥, ⊤}`, validating all Kleene algebra axioms while failing star-continuity.
* `Papers.arxiv_2411_15979.PreKleeneHom`, `Papers.arxiv_2411_15979.PreKleeneEquiv`,
  `Papers.arxiv_2411_15979.PreKACat`, `Papers.arxiv_2411_15979.KACat`,
  `Papers.arxiv_2411_15979.StarContKACat`: morphisms, isomorphisms, and bundled categories of
  pre-Kleene, Kleene, and star-continuous Kleene algebras, full and faithful inclusion functors,
  strictness witnesses, and initiality of the two-element algebra `Bool` (`bool_zero_eq_false`,
  `bool_one_eq_true`, `bool_add_def`, `bool_mul_def`, `bool_kstar_apply`).

## Source correspondence

* `arXiv:2411.15979v1`, Section 2 (`\label{sec:preliminaries}`, `main.tex` lines 229–261):
  `PreKleeneAlgebra`, `kleeneAlgebraOfInduction`, `IsStarContinuousKleeneAlgebra`,
  `kleeneAlgebraOfIsStarContinuous`.
* `arXiv:2411.15979v1`, Example (`\label{exp:preKA-that-is-not-a-WKA}`, `main.tex` lines 263–314):
  `KozenPreKA`, `IsStarIdempotent`, `kozenPreKA_kstar_kstar_zero_ne`,
  `not_isStarIdempotent_kozenPreKA`, `no_kleeneAlgebra_kozenPreKA`.
* `arXiv:2411.15979v1`, Section 2 (`main.tex` lines 316–336): `PreKleeneHom`, `PreKleeneEquiv`,
  `PreKACat`, `KACat`, `StarContKACat`, `starContKAToKA`, `kaToPreKA`, `KozenLexKA`,
  `not_isStarContinuous_kozenLexKA`, `boolIsInitialKA`, `boolIsInitialStarContKA`,
  `isEmpty_bool_to_kozenPreKA`, `uniqueBoolPreKleeneHomOfKstarOne`.

## Formalization Notes

* In `arXiv:2411.15979v1`, Section 2 (`main.tex` lines 335–336), the prose remarks that the
  two-element Kleene algebra `Bool` (`{0 ≤ 1}` with `b∗ = 1`) is initial in all three categories
  of pre-Kleene algebras, Kleene algebras, and star-continuous Kleene algebras. While `Bool` is
  initial in `KACat` (`boolIsInitialKA`) and `StarContKACat` (`boolIsInitialStarContKA`), no
  morphism `Bool →ₚₖ KozenPreKA` exists in `PreKACat` because `(1 : KozenPreKA)∗ = ⊤ ≠ 1`
  (`isEmpty_bool_to_kozenPreKA`, `isEmpty_isInitial_bool_preKACat`). A unique pre-Kleene morphism
  `Bool →ₚₖ α` exists if and only if `(1 : α)∗ = 1` (`nonempty_bool_preKleeneHom_iff`,
  `uniqueBoolPreKleeneHomOfKstarOne`).
-/

public section

namespace Papers.arxiv_2411_15979

open CategoryTheory
open scoped Computability

universe u v w

/-! ### Left-Biased Pre-Kleene Algebras -/

/-- A left-biased pre-Kleene algebra is an idempotent semiring equipped with a unary star
operation satisfying the left-unfolding law `1 + a * a∗ = a∗`. -/
class PreKleeneAlgebra (α : Type*) extends IdemSemiring α, KStar α where
  /-- Left-unfolding identity `1 + a * a∗ = a∗`. -/
  protected one_add_mul_kstar (a : α) : 1 + a * a∗ = a∗

section PreKleeneBasic

variable {α : Type*} [PreKleeneAlgebra α]

/-- Left-unfolding law `1 + a * a∗ = a∗` in a pre-Kleene algebra. -/
theorem one_add_mul_preKstar (a : α) : 1 + a * a∗ = a∗ :=
  PreKleeneAlgebra.one_add_mul_kstar a

/-- Left-unfolding expansion `a∗ = 1 + a * a∗` in a pre-Kleene algebra. -/
theorem preKstar_eq_one_add_mul (a : α) : a∗ = 1 + a * a∗ :=
  (one_add_mul_preKstar a).symm

/-- Every star element in a pre-Kleene algebra is bounded below by `1`. -/
@[simp]
theorem one_le_preKstar (a : α) : (1 : α) ≤ a∗ := by
  calc
    (1 : α) ≤ 1 + a * a∗ := le_self_add
    _ = a∗ := one_add_mul_preKstar a

/-- Left multiplication by `a` stays below `a∗` in any pre-Kleene algebra. -/
theorem mul_preKstar_le (a : α) : a * a∗ ≤ a∗ := by
  calc
    a * a∗ ≤ 1 + a * a∗ := le_add_self
    _ = a∗ := one_add_mul_preKstar a

/-- Every element of a pre-Kleene algebra is bounded above by its star. -/
@[simp]
theorem self_le_preKstar (a : α) : a ≤ a∗ := by
  calc
    a = a * 1 := (mul_one a).symm
    _ ≤ a * a∗ := mul_right_mono (one_le_preKstar a)
    _ ≤ a∗ := mul_preKstar_le a

/-- Every natural power `a ^ n` is bounded above by `a∗` in a pre-Kleene algebra. -/
@[simp]
theorem pow_le_preKstar (a : α) : ∀ n : ℕ, a ^ n ≤ a∗
  | 0 => by simp
  | n + 1 => by
      calc
        a ^ (n + 1) = a * a ^ n := pow_succ' a n
        _ ≤ a * a∗ := mul_right_mono (pow_le_preKstar a n)
        _ ≤ a∗ := mul_preKstar_le a

/-- Two-sided context monotonicity `p * q ^ n * r ≤ p * q∗ * r` in a pre-Kleene algebra. -/
theorem mul_pow_mul_le_preKstar (p q r : α) (n : ℕ) : p * q ^ n * r ≤ p * q∗ * r :=
  mul_left_mono (mul_right_mono (pow_le_preKstar q n))

/-- In any pre-Kleene algebra, the star of `0` equals `1`. -/
@[simp]
theorem preKstar_zero : (0 : α)∗ = 1 := by
  rw [← one_add_mul_preKstar 0, zero_mul, add_zero]

end PreKleeneBasic

section FinsetIdemSemiring

variable {ι α : Type*} [IdemSemiring α]

/-- A finite sum in an idempotent semiring is bounded above by `b` if and only if each summand is
bounded above by `b`. -/
theorem finset_sum_le_iff {s : Finset ι} {f : ι → α} {b : α} :
    (∑ i ∈ s, f i) ≤ b ↔ ∀ i ∈ s, f i ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_le_iff, ih, Finset.forall_mem_insert]

/-- Each term of a finite sum in an idempotent semiring is bounded above by the sum. -/
theorem le_finset_sum_of_mem {s : Finset ι} {f : ι → α} {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  (finset_sum_le_iff.mp le_rfl) i hi

end FinsetIdemSemiring

/-- Every Kleene algebra is a left-biased pre-Kleene algebra. -/
instance KleeneAlgebra.toPreKleeneAlgebra {α : Type*} [KleeneAlgebra α] : PreKleeneAlgebra α where
  one_add_mul_kstar a := one_add_mul_kstar (a := a)

/-- Construct a `KleeneAlgebra` from a `PreKleeneAlgebra` satisfying left and right star
induction. -/
@[expose, instance_reducible]
def kleeneAlgebraOfInduction {α : Type*} [PreKleeneAlgebra α]
    (hleft : ∀ x y : α, x * y ≤ y → x∗ * y ≤ y)
    (hright : ∀ x y : α, y * x ≤ y → y * x∗ ≤ y) : KleeneAlgebra α where
  one_le_kstar := one_le_preKstar
  mul_kstar_le_kstar := mul_preKstar_le
  kstar_mul_le_kstar a :=
    (mul_right_mono (self_le_preKstar a)).trans (hleft a (a∗) (mul_preKstar_le a))
  mul_kstar_le_self a b h := hright a b h
  kstar_mul_le_self a b h := hleft a b h

/-! ### Star-Idempotence and Star-Continuous Kleene Algebras -/

/-- A star operation is idempotent if `(a∗)∗ = a∗` holds for every element `a`, a property valid
in all weak Kleene algebras and Kleene algebras. -/
class IsStarIdempotent (α : Type*) [KStar α] : Prop where
  /-- Double star collapses to a single star. -/
  kstar_kstar (a : α) : (a∗)∗ = a∗

/-- Every Kleene algebra is star-idempotent. -/
instance KleeneAlgebra.instIsStarIdempotent {α : Type*} [KleeneAlgebra α] :
    IsStarIdempotent α where
  kstar_kstar := kstar_idem

/-- A star-continuous Kleene algebra is a pre-Kleene algebra in which `p * q∗ * r` is the least
upper bound of `{p * q ^ n * r | n : ℕ}` for all `p, q, r`. -/
class IsStarContinuousKleeneAlgebra (α : Type*) [PreKleeneAlgebra α] : Prop where
  /-- Least-upper-bound characterization of `p * q∗ * r`. -/
  isLUB_mul_pow_mul (p q r : α) : IsLUB (Set.range fun n : ℕ ↦ p * q ^ n * r) (p * q∗ * r)

/-- In a star-continuous Kleene algebra, `p * q∗ * r ≤ b` holds if and only if
`p * q ^ n * r ≤ b` holds for every `n : ℕ`. -/
theorem mul_preKstar_mul_le_iff {α : Type*} [PreKleeneAlgebra α]
    [IsStarContinuousKleeneAlgebra α] {p q r b : α} :
    p * q∗ * r ≤ b ↔ ∀ n : ℕ, p * q ^ n * r ≤ b := by
  have hlub := IsStarContinuousKleeneAlgebra.isLUB_mul_pow_mul p q r
  refine ⟨fun h n ↦ (hlub.1 ⟨n, rfl⟩).trans h, fun h ↦ hlub.2 ?_⟩
  rintro _ ⟨n, rfl⟩
  exact h n

/-- Every star-continuous pre-Kleene algebra satisfies left and right star induction and is
therefore a Kleene algebra. -/
@[expose, instance_reducible]
def kleeneAlgebraOfIsStarContinuous {α : Type*} [PreKleeneAlgebra α]
    [IsStarContinuousKleeneAlgebra α] : KleeneAlgebra α :=
  kleeneAlgebraOfInduction
    (fun x y hxy ↦ by
      have h1 : 1 * x∗ * y ≤ y := mul_preKstar_mul_le_iff.mpr fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
            simp only [one_mul] at ih ⊢
            calc
              x ^ (n + 1) * y = x * (x ^ n * y) := by rw [pow_succ', mul_assoc]
              _ ≤ x * y := mul_right_mono ih
              _ ≤ y := hxy
      simpa using h1)
    (fun x y hyx ↦ by
      have h1 : y * x∗ * 1 ≤ y := mul_preKstar_mul_le_iff.mpr fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
            simp only [mul_one] at ih ⊢
            calc
              y * x ^ (n + 1) = y * x ^ n * x := by rw [pow_succ, mul_assoc]
              _ ≤ y * x := mul_left_mono ih
              _ ≤ y := hyx
      simpa using h1)

/-! ### The Two-Element Star-Continuous Kleene Algebra on `Bool` -/

/-- Scoped Kleene algebra structure on `Bool` (`0 = false`, `1 = true`, `+ = ||`, `* = &&`,
`b∗ = true`). -/
scoped instance instKleeneAlgebraBool : KleeneAlgebra Bool where
  zero := false
  one := true
  add := or
  mul := and
  nsmul n a := match n with | 0 => false | _ + 1 => a
  nsmul_zero _ := rfl
  nsmul_succ n a := by cases n <;> cases a <;> rfl
  npow n a := match n with | 0 => true | _ + 1 => a
  npow_zero _ := rfl
  npow_succ n a := by cases n <;> cases a <;> rfl
  natCast n := n != 0
  natCast_zero := rfl
  natCast_succ n := by cases n <;> rfl
  add_assoc := Bool.or_assoc
  zero_add := Bool.false_or
  add_zero := Bool.or_false
  add_comm := Bool.or_comm
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true
  add_eq_sup a b := by cases a <;> cases b <;> rfl
  kstar _ := true
  one_le_kstar _ := le_rfl
  mul_kstar_le_kstar a := by cases a <;> decide
  kstar_mul_le_kstar a := by cases a <;> decide
  mul_kstar_le_self a b h := by cases a <;> cases b <;> revert h <;> decide
  kstar_mul_le_self a b h := by cases a <;> cases b <;> revert h <;> decide

/-- Additive zero on `Bool` evaluates to `false`. -/
theorem bool_zero_eq_false : (0 : Bool) = false := by rfl
/-- Multiplicative unit on `Bool` evaluates to `true`. -/
theorem bool_one_eq_true : (1 : Bool) = true := by rfl
/-- Addition on `Bool` evaluates to boolean disjunction. -/
theorem bool_add_def (a b : Bool) : a + b = (a || b) := by rfl
/-- Multiplication on `Bool` evaluates to boolean conjunction. -/
theorem bool_mul_def (a b : Bool) : a * b = (a && b) := by rfl
/-- Kleene star on `Bool` evaluates identically to `true`. -/
theorem bool_kstar_apply (a : Bool) : a∗ = true := by rfl

scoped[Papers.arxiv_2411_15979] attribute [simp]
  bool_zero_eq_false bool_one_eq_true bool_mul_def bool_kstar_apply

/-- `Bool` is a star-continuous Kleene algebra. -/
scoped instance instIsStarContinuousKleeneAlgebraBool : IsStarContinuousKleeneAlgebra Bool where
  isLUB_mul_pow_mul p q r := by
    refine ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ mul_pow_mul_le_preKstar p q r n, fun b hb ↦ ?_⟩
    have h0 : p * q ^ 0 * r ≤ b := hb ⟨0, rfl⟩
    cases p <;> cases q <;> cases r <;> cases b <;> revert h0 <;> decide

/-! ### Kozen's Pre-Kleene Algebra Counterexample on `ℕ ∪ {⊥, ⊤}` -/

/-- Carrier of Kozen's pre-Kleene algebra on `ℕ ∪ {⊥, ⊤}`, ordered by `⊥ ≤ n ≤ ⊤` with addition
given by `max`, multiplication extending addition on `ℕ` with absorbing `⊥` and `⊤`, and star
sending `⊥ ↦ 1` (`nat 0`) and non-`⊥` elements to `⊤`. -/
inductive KozenPreKA : Type
  /-- Bottom element `⊥` (additive zero). -/
  | bot : KozenPreKA
  /-- Finite natural number element `n : ℕ`. -/
  | nat (n : ℕ) : KozenPreKA
  /-- Top element `⊤`. -/
  | top : KozenPreKA
  deriving DecidableEq

namespace KozenPreKA

/-- Idempotent `max` addition on `KozenPreKA`. -/
def addOp : KozenPreKA → KozenPreKA → KozenPreKA
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .nat m, .nat n => .nat (max m n)

/-- Tropical multiplication on `KozenPreKA`. -/
def mulOp : KozenPreKA → KozenPreKA → KozenPreKA
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, .top => .top
  | .top, .nat _ => .top
  | .nat _, .top => .top
  | .nat m, .nat n => .nat (m + n)

/-- Natural powers under `mulOp` on `KozenPreKA`. -/
def npowOp : ℕ → KozenPreKA → KozenPreKA
  | 0, _ => .nat 0
  | n + 1, a => mulOp (npowOp n a) a

/-- Star operation on `KozenPreKA`: `⊥ ↦ 1` (`nat 0`), non-`⊥` elements `↦ ⊤`. -/
def kstarOp : KozenPreKA → KozenPreKA
  | .bot => .nat 0
  | .nat _ => .top
  | .top => .top

private theorem addOp_idem (a : KozenPreKA) : addOp a a = a := by
  cases a with
  | bot | top => rfl
  | nat m => exact congrArg nat (Nat.max_self m)

private theorem addOp_assoc (a b c : KozenPreKA) : addOp (addOp a b) c = addOp a (addOp b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  exact congrArg nat (Nat.max_assoc _ _ _)

private theorem addOp_comm (a b : KozenPreKA) : addOp a b = addOp b a := by
  cases a <;> cases b <;> try rfl
  exact congrArg nat (Nat.max_comm _ _)

private theorem mulOp_assoc (a b c : KozenPreKA) : mulOp (mulOp a b) c = mulOp a (mulOp b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  exact congrArg nat (Nat.add_assoc _ _ _)

private theorem mulOp_one_left (a : KozenPreKA) : mulOp (.nat 0) a = a := by
  cases a with
  | bot | top => rfl
  | nat m => exact congrArg nat (Nat.zero_add m)

private theorem mulOp_one_right (a : KozenPreKA) : mulOp a (.nat 0) = a := by
  cases a with
  | bot | top => rfl
  | nat m => exact congrArg nat (Nat.add_zero m)

private theorem mulOp_comm (a b : KozenPreKA) : mulOp a b = mulOp b a := by
  cases a <;> cases b <;> try rfl
  exact congrArg nat (Nat.add_comm _ _)

private theorem mulOp_addOp_left (a b c : KozenPreKA) :
    mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  exact congrArg nat (by omega)

/-- Semiring structure on `KozenPreKA` with `max` as addition and extended `ℕ`-addition as
multiplication. -/
instance instSemiring : Semiring KozenPreKA where
  zero := .bot
  one := .nat 0
  add := addOp
  mul := mulOp
  nsmul n a := match n with | 0 => .bot | _ + 1 => a
  nsmul_zero _ := by rfl
  nsmul_succ n a := by
    cases n with
    | zero => cases a <;> rfl
    | succ n => exact (addOp_idem a).symm
  npow := npowOp
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl
  natCast n := if n = 0 then .bot else .nat 0
  natCast_zero := by rfl
  natCast_succ n := by cases n <;> rfl
  add_assoc a b c := by exact addOp_assoc a b c
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by exact addOp_comm a b
  mul_assoc a b c := by exact mulOp_assoc a b c
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by exact mulOp_one_left a
  mul_one a := by exact mulOp_one_right a
  left_distrib a b c := by exact mulOp_addOp_left a b c
  right_distrib a b c := by
    change mulOp (addOp a b) c = addOp (mulOp a c) (mulOp b c)
    rw [mulOp_comm (addOp a b) c, mulOp_comm a c, mulOp_comm b c]
    exact mulOp_addOp_left c a b

/-- Idempotent semiring structure on `KozenPreKA` induced by idempotence of `max`. -/
instance instIdemSemiring : IdemSemiring KozenPreKA :=
  IdemSemiring.ofSemiring fun a ↦ by exact addOp_idem a

/-- Star operation on `KozenPreKA`: `⊥∗ = 1` (`nat 0`) and `x∗ = ⊤` for `x ≠ ⊥`. -/
instance instKStar : KStar KozenPreKA where
  kstar := kstarOp

/-- `KozenPreKA` validates the left-unfolding axiom and forms a `PreKleeneAlgebra`. -/
instance instPreKleeneAlgebra : PreKleeneAlgebra KozenPreKA where
  one_add_mul_kstar a := by cases a <;> rfl

/-- In `KozenPreKA`, `(1 : KozenPreKA)∗` evaluates to `.top`. -/
@[simp]
theorem kstar_one_eq_top : (1 : KozenPreKA)∗ = .top := by rfl

/-- In `KozenPreKA`, `(1 : KozenPreKA)∗ ≠ 1`. -/
theorem kstar_one_ne_one : (1 : KozenPreKA)∗ ≠ 1 := by
  rw [kstar_one_eq_top]
  intro h
  change KozenPreKA.top = KozenPreKA.nat 0 at h
  cases h

end KozenPreKA

/-- In `KozenPreKA`, `((0 : KozenPreKA)∗)∗ = ⊤ ≠ 1 = (0 : KozenPreKA)∗`. -/
theorem kozenPreKA_kstar_kstar_zero_ne : ((0 : KozenPreKA)∗)∗ ≠ (0 : KozenPreKA)∗ := by
  rw [preKstar_zero]
  exact KozenPreKA.kstar_one_ne_one

/-- `KozenPreKA` is not star-idempotent, separating pre-Kleene algebras from weak Kleene algebras
and Kleene algebras. -/
theorem not_isStarIdempotent_kozenPreKA : ¬ IsStarIdempotent KozenPreKA :=
  fun h ↦ kozenPreKA_kstar_kstar_zero_ne (h.kstar_kstar 0)

/-- No `KleeneAlgebra` structure on `KozenPreKA` extends its `IdemSemiring` and `KStar`
instances. -/
theorem no_kleeneAlgebra_kozenPreKA :
    ¬ ∃ inst : KleeneAlgebra KozenPreKA,
      inst.toIdemSemiring = KozenPreKA.instIdemSemiring ∧
        inst.toKStar = KozenPreKA.instKStar := by
  rintro ⟨inst, _, hstar⟩
  have hidem : @KStar.kstar _ inst.toKStar (@KStar.kstar _ inst.toKStar 0) =
      @KStar.kstar _ inst.toKStar 0 := @kstar_idem KozenPreKA inst 0
  rw [hstar] at hidem
  exact kozenPreKA_kstar_kstar_zero_ne hidem

/-! ### Kozen's Non-Star-Continuous Kleene Algebra on `(ℤ ×ₗ ℤ) ∪ {⊥, ⊤}` -/

/-- Carrier of Kozen's Kleene algebra on `(ℤ ×ₗ ℤ) ∪ {⊥, ⊤}`, validating all Kleene algebra
axioms while refuting star-continuity. -/
inductive KozenLexKA : Type
  /-- Bottom element `⊥` (additive zero). -/
  | bot : KozenLexKA
  /-- Finite lexicographic integer pair `p : ℤ ×ₗ ℤ`. -/
  | lex (p : ℤ ×ₗ ℤ) : KozenLexKA
  /-- Top element `⊤`. -/
  | top : KozenLexKA
  deriving DecidableEq

namespace KozenLexKA

/-- Embed an integer pair `(a, b)` into `KozenLexKA`. -/
def ofPair (a b : ℤ) : KozenLexKA := .lex (toLex (a, b))

/-- Idempotent `⊔` addition on `KozenLexKA`. -/
def addOp : KozenLexKA → KozenLexKA → KozenLexKA
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .lex p, .lex q => .lex (p ⊔ q)

/-- Lexicographic multiplication on `KozenLexKA`. -/
def mulOp : KozenLexKA → KozenLexKA → KozenLexKA
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, .top => .top
  | .top, .lex _ => .top
  | .lex _, .top => .top
  | .lex p, .lex q => .lex (toLex ((ofLex p).1 + (ofLex q).1, (ofLex p).2 + (ofLex q).2))

/-- Natural powers under `mulOp` on `KozenLexKA`. -/
def npowOp : ℕ → KozenLexKA → KozenLexKA
  | 0, _ => .lex (toLex (0, 0))
  | n + 1, a => mulOp (npowOp n a) a

/-- Star operation on `KozenLexKA`: `x∗ = 1` if `x ≤ 1`, else `⊤`. -/
def kstarOp : KozenLexKA → KozenLexKA
  | .bot => .lex (toLex (0, 0))
  | .lex p => if p ≤ toLex (0, 0) then .lex (toLex (0, 0)) else .top
  | .top => .top

private theorem lex_add_sup_left (p q r : ℤ ×ₗ ℤ) :
    toLex ((ofLex p).1 + (ofLex (q ⊔ r)).1, (ofLex p).2 + (ofLex (q ⊔ r)).2) =
      toLex ((ofLex p).1 + (ofLex q).1, (ofLex p).2 + (ofLex q).2) ⊔
        toLex ((ofLex p).1 + (ofLex r).1, (ofLex p).2 + (ofLex r).2) := by
  rcases le_total q r with hqr | hrq
  · have hmul : toLex ((ofLex p).1 + (ofLex q).1, (ofLex p).2 + (ofLex q).2) ≤
        toLex ((ofLex p).1 + (ofLex r).1, (ofLex p).2 + (ofLex r).2) := by
      rw [Prod.Lex.le_iff] at hqr
      rw [Prod.Lex.toLex_le_toLex]
      rcases hqr with h1 | ⟨h1, h2⟩
      · left; omega
      · right; exact ⟨by omega, by omega⟩
    rw [sup_of_le_right hqr, sup_of_le_right hmul]
  · have hmul : toLex ((ofLex p).1 + (ofLex r).1, (ofLex p).2 + (ofLex r).2) ≤
        toLex ((ofLex p).1 + (ofLex q).1, (ofLex p).2 + (ofLex q).2) := by
      rw [Prod.Lex.le_iff] at hrq
      rw [Prod.Lex.toLex_le_toLex]
      rcases hrq with h1 | ⟨h1, h2⟩
      · left; omega
      · right; exact ⟨by omega, by omega⟩
    rw [sup_of_le_left hrq, sup_of_le_left hmul]

private theorem addOp_idem (a : KozenLexKA) : addOp a a = a := by
  cases a with
  | bot | top => rfl
  | lex p => exact congrArg lex (sup_idem p)

private theorem addOp_assoc (a b c : KozenLexKA) : addOp (addOp a b) c = addOp a (addOp b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  exact congrArg lex (sup_assoc _ _ _)

private theorem addOp_comm (a b : KozenLexKA) : addOp a b = addOp b a := by
  cases a <;> cases b <;> try rfl
  exact congrArg lex (sup_comm _ _)

private theorem mulOp_comm (a b : KozenLexKA) : mulOp a b = mulOp b a := by
  cases a with
  | bot | top => cases b <;> rfl
  | lex p =>
      cases b with
      | bot | top => rfl
      | lex q =>
          dsimp [mulOp]
          rw [Int.add_comm (ofLex p).1, Int.add_comm (ofLex p).2]

private theorem mulOp_assoc (a b c : KozenLexKA) : mulOp (mulOp a b) c = mulOp a (mulOp b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  dsimp [mulOp]
  rw [Int.add_assoc, Int.add_assoc]

private theorem mulOp_one_left (a : KozenLexKA) : mulOp (.lex (toLex (0, 0))) a = a := by
  cases a with
  | bot | top => rfl
  | lex p =>
      dsimp [mulOp]
      rw [Int.zero_add, Int.zero_add]
      rfl

private theorem mulOp_addOp_left (a b c : KozenLexKA) :
    mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  exact congrArg lex (lex_add_sup_left _ _ _)

/-- Semiring structure on `KozenLexKA`. -/
instance instSemiring : Semiring KozenLexKA where
  zero := .bot
  one := .lex (toLex (0, 0))
  add := addOp
  mul := mulOp
  nsmul n a := match n with | 0 => .bot | _ + 1 => a
  nsmul_zero _ := by rfl
  nsmul_succ n a := by
    cases n with
    | zero => cases a <;> rfl
    | succ n => exact (addOp_idem a).symm
  npow := npowOp
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl
  natCast n := if n = 0 then .bot else .lex (toLex (0, 0))
  natCast_zero := by rfl
  natCast_succ n := by
    cases n with
    | zero => rfl
    | succ n => exact (addOp_idem (.lex (toLex (0, 0)))).symm
  add_assoc a b c := by exact addOp_assoc a b c
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by exact addOp_comm a b
  mul_assoc a b c := by exact mulOp_assoc a b c
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by exact mulOp_one_left a
  mul_one a := by
    change mulOp a (.lex (toLex (0, 0))) = a
    rw [mulOp_comm]
    exact mulOp_one_left a
  left_distrib a b c := by exact mulOp_addOp_left a b c
  right_distrib a b c := by
    change mulOp (addOp a b) c = addOp (mulOp a c) (mulOp b c)
    rw [mulOp_comm (addOp a b) c, mulOp_comm a c, mulOp_comm b c]
    exact mulOp_addOp_left c a b

/-- Idempotent semiring structure on `KozenLexKA`. -/
instance instIdemSemiring : IdemSemiring KozenLexKA :=
  IdemSemiring.ofSemiring fun a ↦ by exact addOp_idem a

/-- Star operation on `KozenLexKA`: `x∗ = 1` if `x ≤ 1`, else `⊤`. -/
instance instKStar : KStar KozenLexKA where
  kstar := kstarOp

private theorem lex_le_lex_iff {p q : ℤ ×ₗ ℤ} :
    (KozenLexKA.lex p ≤ KozenLexKA.lex q) ↔ p ≤ q := by
  change addOp (.lex p) (.lex q) = .lex q ↔ p ≤ q
  simp [addOp, sup_eq_right]

private theorem mul_kstar_le_self_aux (a b : KozenLexKA) (h : b * a ≤ b) : b * a∗ ≤ b := by
  cases a with
  | bot =>
      change mulOp b (.lex (toLex (0, 0))) ≤ b
      exact (mul_one b).le
  | top =>
      cases b with
      | bot => exact le_rfl
      | top => exact le_rfl
      | lex q =>
          change addOp .top (.lex q) = .lex q at h
          cases h
  | lex p =>
      change b * (if p ≤ toLex (0, 0) then .lex (toLex (0, 0)) else .top) ≤ b
      split_ifs with hp
      · exact (mul_one b).le
      · cases b with
        | bot => exact le_rfl
        | top => exact le_rfl
        | lex q =>
            exfalso
            have hp' : toLex (0, 0) < p := lt_of_not_ge hp
            have hle : toLex ((ofLex q).1 + (ofLex p).1, (ofLex q).2 + (ofLex p).2) ≤ q :=
              lex_le_lex_iff.mp h
            rw [Prod.Lex.lt_iff] at hp'
            rw [Prod.Lex.le_iff] at hle
            simp only [ofLex_toLex] at hp' hle
            omega

private theorem one_le_kstar_aux (a : KozenLexKA) : 1 ≤ kstarOp a := by
  cases a with
  | bot => exact le_rfl
  | top => rfl
  | lex p =>
      dsimp [kstarOp]
      split_ifs
      · exact le_rfl
      · rfl

private theorem mul_kstar_le_kstar_aux (a : KozenLexKA) : mulOp a (kstarOp a) ≤ kstarOp a := by
  cases a with
  | bot => exact bot_le
  | top => rfl
  | lex p =>
      dsimp [kstarOp]
      split_ifs with hp
      · change addOp (mulOp (KozenLexKA.lex p) 1) (.lex (toLex (0, 0))) = .lex (toLex (0, 0))
        have h1 : mulOp (KozenLexKA.lex p) 1 = KozenLexKA.lex p := mul_one (KozenLexKA.lex p)
        rw [h1]
        exact lex_le_lex_iff.mpr hp
      · rfl

/-- `KozenLexKA` satisfies all axioms of a `KleeneAlgebra`. -/
instance instKleeneAlgebra : KleeneAlgebra KozenLexKA where
  one_le_kstar a := by exact one_le_kstar_aux a
  mul_kstar_le_kstar a := by exact mul_kstar_le_kstar_aux a
  kstar_mul_le_kstar a := by
    change mulOp (kstarOp a) a ≤ kstarOp a
    rw [mulOp_comm]
    exact mul_kstar_le_kstar_aux a
  mul_kstar_le_self a b h := by exact mul_kstar_le_self_aux a b h
  kstar_mul_le_self a b h := by
    change mulOp (kstarOp a) b ≤ b
    rw [mulOp_comm]
    exact mul_kstar_le_self_aux a b (by change mulOp a b ≤ b at h; rwa [mulOp_comm] at h)

private theorem ofPair_zero_one_pow (n : ℕ) : (ofPair 0 1) ^ n = ofPair 0 (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, ih]
      change mulOp (ofPair 0 (n : ℤ)) (ofPair 0 1) = ofPair 0 ↑(n + 1)
      simp [mulOp, ofPair]

end KozenLexKA

/-- `KozenLexKA` is a Kleene algebra that is not star-continuous, witnessed by `q = (0, 1)`, whose
powers `(0, n)` are all bounded above by `(1, 0) < ⊤ = q∗`. -/
theorem not_isStarContinuous_kozenLexKA : ¬ IsStarContinuousKleeneAlgebra KozenLexKA := by
  intro hsc
  let q : KozenLexKA := KozenLexKA.ofPair 0 1
  have hub : KozenLexKA.ofPair 1 0 ∈ upperBounds (Set.range fun n : ℕ ↦ 1 * q ^ n * 1) := by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [one_mul, mul_one, KozenLexKA.ofPair_zero_one_pow]
    refine KozenLexKA.lex_le_lex_iff.mpr (Prod.Lex.toLex_le_toLex.mpr ?_)
    left; omega
  have hle : 1 * q∗ * 1 ≤ KozenLexKA.ofPair 1 0 := (hsc.isLUB_mul_pow_mul 1 q 1).2 hub
  rw [one_mul, mul_one] at hle
  have hnotle : ¬ (toLex ((0 : ℤ), (1 : ℤ)) ≤ toLex (0, 0)) := by
    rw [Prod.Lex.toLex_le_toLex]; omega
  have hqstar : q∗ = KozenLexKA.top := by
    change (if toLex ((0 : ℤ), (1 : ℤ)) ≤ toLex (0, 0) then
      KozenLexKA.lex (toLex (0, 0)) else KozenLexKA.top) = KozenLexKA.top
    exact ite_eq_right_iff.mpr fun hq ↦ (hnotle hq).elim
  rw [hqstar] at hle
  change KozenLexKA.addOp .top (KozenLexKA.ofPair 1 0) = KozenLexKA.ofPair 1 0 at hle
  cases hle

/-! ### Morphisms, Equivalences, and Categories of (Pre-)Kleene Algebras -/

/-- A morphism of pre-Kleene algebras is a semiring homomorphism preserving the star operation. -/
@[ext]
structure PreKleeneHom (α : Type*) (β : Type*) [PreKleeneAlgebra α] [PreKleeneAlgebra β]
    extends α →+* β where
  /-- Preservation of the Kleene star operation. -/
  map_kstar' : ∀ a : α, toFun (a∗) = (toFun a)∗

/-- Scoped notation `α →ₚₖ β` for morphisms of pre-Kleene algebras. -/
scoped infixr:25 " →ₚₖ " => PreKleeneHom

namespace PreKleeneHom

/-- Identity morphism of a pre-Kleene algebra. -/
protected def id (α : Type*) [PreKleeneAlgebra α] : α →ₚₖ α where
  toRingHom := RingHom.id α
  map_kstar' _ := rfl

section Basic

variable {α β γ δ : Type*} [PreKleeneAlgebra α] [PreKleeneAlgebra β]
  [PreKleeneAlgebra γ] [PreKleeneAlgebra δ]

/-- `FunLike` instance on `PreKleeneHom`. -/
instance instFunLike : FunLike (α →ₚₖ β) α β where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `RingHomClass` instance on `PreKleeneHom`. -/
instance instRingHomClass : RingHomClass (α →ₚₖ β) α β where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
  map_add f := f.map_add'
  map_zero f := f.map_zero'

@[simp]
theorem coe_mk (f : α →+* β) (h : ∀ a, f (a∗) = (f a)∗) :
    ((⟨f, h⟩ : α →ₚₖ β) : α → β) = f := by rfl

@[simp]
theorem toRingHom_eq_coe (f : α →ₚₖ β) : (f.toRingHom : α → β) = f := by rfl

/-- Every pre-Kleene algebra morphism preserves the star operation. -/
@[simp]
theorem map_kstar (f : α →ₚₖ β) (a : α) : f (a∗) = (f a)∗ := f.map_kstar' a

/-- Every pre-Kleene algebra morphism is monotone with respect to `≤`. -/
theorem mono (f : α →ₚₖ β) : Monotone f := fun a b hab ↦ by
  rw [← add_eq_right_iff_le] at hab ⊢
  rw [← map_add, hab]

@[simp]
theorem id_apply (a : α) : PreKleeneHom.id α a = a := by rfl

/-- Composition of pre-Kleene algebra morphisms. -/
def comp (g : β →ₚₖ γ) (f : α →ₚₖ β) : α →ₚₖ γ where
  toRingHom := g.toRingHom.comp f.toRingHom
  map_kstar' a := by simp

@[simp]
theorem comp_apply (g : β →ₚₖ γ) (f : α →ₚₖ β) (a : α) : g.comp f a = g (f a) := by rfl

@[simp]
theorem id_comp (f : α →ₚₖ β) : (PreKleeneHom.id β).comp f = f := by ext; rfl

@[simp]
theorem comp_id (f : α →ₚₖ β) : f.comp (PreKleeneHom.id α) = f := by ext; rfl

/-- Associativity of composition of pre-Kleene algebra morphisms. -/
theorem comp_assoc (h : γ →ₚₖ δ) (g : β →ₚₖ γ) (f : α →ₚₖ β) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end Basic

end PreKleeneHom

/-- An isomorphism of pre-Kleene algebras is a semiring equivalence preserving the star
operation. -/
@[ext]
structure PreKleeneEquiv (α : Type*) (β : Type*) [PreKleeneAlgebra α] [PreKleeneAlgebra β]
    extends α ≃+* β where
  /-- Preservation of the Kleene star operation. -/
  map_kstar' : ∀ a : α, toFun (a∗) = (toFun a)∗

/-- Scoped notation `α ≃ₚₖ β` for isomorphisms of pre-Kleene algebras. -/
scoped infixl:25 " ≃ₚₖ " => PreKleeneEquiv

namespace PreKleeneEquiv

/-- Identity isomorphism on a pre-Kleene algebra. -/
def refl (α : Type*) [PreKleeneAlgebra α] : α ≃ₚₖ α where
  toRingEquiv := RingEquiv.refl α
  map_kstar' _ := rfl

section Basic

variable {α β γ : Type*} [PreKleeneAlgebra α] [PreKleeneAlgebra β] [PreKleeneAlgebra γ]

/-- `EquivLike` instance on `PreKleeneEquiv`. -/
instance instEquivLike : EquivLike (α ≃ₚₖ β) α β where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `RingEquivClass` instance on `PreKleeneEquiv`. -/
instance instRingEquivClass : RingEquivClass (α ≃ₚₖ β) α β where
  map_mul e := e.map_mul'
  map_add e := e.map_add'

@[simp]
theorem toRingEquiv_eq_coe (e : α ≃ₚₖ β) : (e.toRingEquiv : α → β) = e := by rfl

/-- Forward pre-Kleene algebra morphism of a pre-Kleene equivalence. -/
def toPreKleeneHom (e : α ≃ₚₖ β) : α →ₚₖ β where
  toRingHom := e.toRingEquiv.toRingHom
  map_kstar' := e.map_kstar'

@[simp]
theorem toPreKleeneHom_apply (e : α ≃ₚₖ β) (a : α) : e.toPreKleeneHom a = e a := by rfl

@[simp]
theorem map_kstar (e : α ≃ₚₖ β) (a : α) : e (a∗) = (e a)∗ := e.map_kstar' a

@[simp]
theorem symm_apply_apply (e : α ≃ₚₖ β) (a : α) : e.toRingEquiv.symm (e a) = a := e.left_inv a

@[simp]
theorem apply_symm_apply' (e : α ≃ₚₖ β) (b : β) : e (e.toRingEquiv.symm b) = b := e.right_inv b

/-- Inverse isomorphism of a pre-Kleene equivalence. -/
def symm (e : α ≃ₚₖ β) : β ≃ₚₖ α where
  toRingEquiv := e.toRingEquiv.symm
  map_kstar' b := EquivLike.injective e <| by
    change e (e.toRingEquiv.symm (b∗)) = e ((e.toRingEquiv.symm b)∗)
    rw [apply_symm_apply', e.map_kstar, apply_symm_apply']

/-- Composition of pre-Kleene algebra equivalences. -/
def trans (e₁ : α ≃ₚₖ β) (e₂ : β ≃ₚₖ γ) : α ≃ₚₖ γ where
  toRingEquiv := e₁.toRingEquiv.trans e₂.toRingEquiv
  map_kstar' a := by
    change e₂ (e₁ (a∗)) = (e₂ (e₁ a))∗
    rw [e₁.map_kstar, e₂.map_kstar]

@[simp]
theorem symm_apply (e : α ≃ₚₖ β) (a : α) : e.symm (e a) = a := e.left_inv a

@[simp]
theorem apply_symm (e : α ≃ₚₖ β) (b : β) : e (e.symm b) = b := e.right_inv b

/-- Every pre-Kleene algebra equivalence is an order embedding (`e a ≤ e b ↔ a ≤ b`). -/
@[simp]
theorem map_le_map_iff (e : α ≃ₚₖ β) {a b : α} : e a ≤ e b ↔ a ≤ b := by
  rw [← add_eq_right_iff_le, ← add_eq_right_iff_le, ← map_add]
  exact (EquivLike.injective e).eq_iff

/-- Construct a `PreKleeneEquiv` from mutually inverse `PreKleeneHom`s. -/
def ofHomInv (f : α →ₚₖ β) (g : β →ₚₖ α) (hfg : g.comp f = .id α) (hgf : f.comp g = .id β) :
    α ≃ₚₖ β where
  toFun := f
  invFun := g
  left_inv a := DFunLike.congr_fun hfg a
  right_inv b := DFunLike.congr_fun hgf b
  map_mul' := map_mul f
  map_add' := map_add f
  map_kstar' := f.map_kstar

@[simp]
theorem ofHomInv_apply (f : α →ₚₖ β) (g : β →ₚₖ α) (hfg : g.comp f = .id α)
    (hgf : f.comp g = .id β) (a : α) : (ofHomInv f g hfg hgf) a = f a := by rfl

@[simp]
theorem ofHomInv_symm_apply (f : α →ₚₖ β) (g : β →ₚₖ α) (hfg : g.comp f = .id α)
    (hgf : f.comp g = .id β) (b : β) : (ofHomInv f g hfg hgf).symm b = g b := by rfl

end Basic

end PreKleeneEquiv

/-! ### Bundled Categories `StarContKACat ⊂ KACat ⊂ PreKACat` -/

/-- Bundled category of left-biased pre-Kleene algebras in universe `u`. -/
structure PreKACat : Type (u + 1) where
  /-- Construct a bundled `PreKACat` object from a type and instance. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled `PreKleeneAlgebra` instance on `carrier`. -/
  [instPreKA : PreKleeneAlgebra carrier]

/-- Bundled `PreKleeneAlgebra` instance for objects of `PreKACat`. -/
instance instPreKleeneAlgebraPreKACat (X : PreKACat.{u}) : PreKleeneAlgebra X.carrier :=
  X.instPreKA

/-- Coercion from `PreKACat` to its underlying carrier type. -/
instance instCoeSortPreKACat : CoeSort PreKACat.{u} (Type u) := ⟨PreKACat.carrier⟩

/-- Category structure on `PreKACat` with `PreKleeneHom` morphisms. -/
instance instCategoryPreKACat : Category PreKACat.{u} where
  Hom X Y := X →ₚₖ Y
  id X := PreKleeneHom.id X
  comp f g := g.comp f

/-- Bundled category of Kleene algebras in universe `u`. -/
structure KACat : Type (u + 1) where
  /-- Construct a bundled `KACat` object from a type and instance. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled `KleeneAlgebra` instance on `carrier`. -/
  [instKA : KleeneAlgebra carrier]

/-- Bundled `KleeneAlgebra` instance for objects of `KACat`. -/
instance instKleeneAlgebraKACat (X : KACat.{u}) : KleeneAlgebra X.carrier := X.instKA

/-- Coercion from `KACat` to its underlying carrier type. -/
instance instCoeSortKACat : CoeSort KACat.{u} (Type u) := ⟨KACat.carrier⟩

/-- Category structure on `KACat` with `PreKleeneHom` morphisms. -/
instance instCategoryKACat : Category KACat.{u} where
  Hom X Y := X →ₚₖ Y
  id X := PreKleeneHom.id X
  comp f g := g.comp f

/-- Bundled category of star-continuous Kleene algebras in universe `u`. -/
structure StarContKACat : Type (u + 1) where
  /-- Construct a bundled `StarContKACat` object from a type and instances. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Bundled `PreKleeneAlgebra` instance on `carrier`. -/
  [instPreKA : PreKleeneAlgebra carrier]
  /-- Bundled `IsStarContinuousKleeneAlgebra` instance on `carrier`. -/
  [instStarCont : IsStarContinuousKleeneAlgebra carrier]

/-- Bundled `PreKleeneAlgebra` instance for objects of `StarContKACat`. -/
instance instPreKleeneAlgebraStarContKACat (X : StarContKACat.{u}) : PreKleeneAlgebra X.carrier :=
  X.instPreKA

/-- Bundled `IsStarContinuousKleeneAlgebra` instance for objects of `StarContKACat`. -/
instance instIsStarContinuousStarContKACat (X : StarContKACat.{u}) :
    IsStarContinuousKleeneAlgebra X.carrier := X.instStarCont

/-- Coercion from `StarContKACat` to its underlying carrier type. -/
instance instCoeSortStarContKACat : CoeSort StarContKACat.{u} (Type u) :=
  ⟨StarContKACat.carrier⟩

/-- Category structure on `StarContKACat` with `PreKleeneHom` morphisms. -/
instance instCategoryStarContKACat : Category StarContKACat.{u} where
  Hom X Y := X →ₚₖ Y
  id X := PreKleeneHom.id X
  comp f g := g.comp f

/-- Full and faithful inclusion functor from Kleene algebras to pre-Kleene algebras. -/
@[expose] def kaToPreKA : KACat.{u} ⥤ PreKACat.{u} where
  obj X := PreKACat.of X
  map f := f

/-- `kaToPreKA` is full. -/
instance instFullKaToPreKA : kaToPreKA.{u}.Full where map_surjective f := ⟨f, rfl⟩

/-- `kaToPreKA` is faithful. -/
instance instFaithfulKaToPreKA : kaToPreKA.{u}.Faithful where map_injective h := h

/-- Full and faithful inclusion functor from star-continuous Kleene algebras to Kleene
algebras. -/
@[expose] def starContKAToKA : StarContKACat.{u} ⥤ KACat.{u} where
  obj X := @KACat.of X (@kleeneAlgebraOfIsStarContinuous X X.instPreKA X.instStarCont)
  map f := f

/-- `starContKAToKA` is full. -/
instance instFullStarContKAToKA : starContKAToKA.{u}.Full where map_surjective f := ⟨f, rfl⟩

/-- `starContKAToKA` is faithful. -/
instance instFaithfulStarContKAToKA : starContKAToKA.{u}.Faithful where map_injective h := h

/-- Convert a categorical isomorphism in `PreKACat` to a `PreKleeneEquiv`. -/
def PreKACat.isoToEquiv {X Y : PreKACat.{u}} (e : X ≅ Y) : X ≃ₚₖ Y :=
  PreKleeneEquiv.ofHomInv e.hom e.inv e.hom_inv_id e.inv_hom_id

/-- Convert a categorical isomorphism in `KACat` to a `PreKleeneEquiv`. -/
def KACat.isoToEquiv {X Y : KACat.{u}} (e : X ≅ Y) : X ≃ₚₖ Y :=
  PreKleeneEquiv.ofHomInv e.hom e.inv e.hom_inv_id e.inv_hom_id

/-- Strictness of `KACat ⊂ PreKACat`: `PreKACat.of KozenPreKA` is not isomorphic in `PreKACat` to
the image of any Kleene algebra. -/
theorem not_exists_kaCat_iso_kozenPreKA :
    ¬ ∃ X : KACat.{0}, Nonempty (kaToPreKA.obj X ≅ PreKACat.of KozenPreKA) := by
  rintro ⟨X, ⟨iso⟩⟩
  let e : (X : Type) ≃ₚₖ KozenPreKA := PreKACat.isoToEquiv iso
  have h0 : e 0 = 0 := map_zero e
  have hcalc : ((0 : KozenPreKA)∗)∗ = (0 : KozenPreKA)∗ := by
    calc
      ((0 : KozenPreKA)∗)∗ = ((e 0)∗)∗ := by rw [h0]
      _ = e (((0 : X)∗)∗) := by rw [← e.map_kstar, ← e.map_kstar]
      _ = e ((0 : X)∗) := by rw [kstar_idem]
      _ = (0 : KozenPreKA)∗ := by rw [e.map_kstar, h0]
  exact kozenPreKA_kstar_kstar_zero_ne hcalc

/-- Strictness of `StarContKACat ⊂ KACat`: `KACat.of KozenLexKA` is not isomorphic in `KACat` to
the image of any star-continuous Kleene algebra. -/
theorem not_exists_starContKACat_iso_kozenLexKA :
    ¬ ∃ X : StarContKACat.{0}, Nonempty (starContKAToKA.obj X ≅ KACat.of KozenLexKA) := by
  rintro ⟨X, ⟨iso⟩⟩
  let f : (X : Type) →ₚₖ KozenLexKA := iso.hom
  let g : KozenLexKA →ₚₖ (X : Type) := iso.inv
  have hfg_hom : f.comp g = PreKleeneHom.id KozenLexKA := iso.inv_hom_id
  have hfg : ∀ y : KozenLexKA, f (g y) = y := fun y ↦ DFunLike.congr_fun hfg_hom y
  refine not_isStarContinuous_kozenLexKA ⟨fun p q r ↦ ?_⟩
  refine ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ mul_pow_mul_le_preKstar p q r n, fun b hb ↦ ?_⟩
  rw [← hfg (p * q∗ * r), ← hfg b]
  refine f.mono ?_
  have hmap : g (p * q∗ * r) = g p * (g q)∗ * g r := by simp
  rw [hmap, mul_preKstar_mul_le_iff]
  intro n
  have hn : g (p * q ^ n * r) = g p * (g q) ^ n * g r := by simp
  rw [← hn]
  exact g.mono (hb ⟨n, rfl⟩)

/-! ### Initiality of `Bool` in `KACat` and `StarContKACat` (and Sharp Criterion in `PreKACat`) -/

/-- Any two pre-Kleene algebra morphisms out of `Bool` are equal. -/
instance subsingleton_bool_preKleeneHom (α : Type*) [PreKleeneAlgebra α] :
    Subsingleton (Bool →ₚₖ α) where
  allEq f g := by
    ext b
    cases b
    · exact (map_zero f).trans (map_zero g).symm
    · exact (map_one f).trans (map_one g).symm

/-- Construct the canonical pre-Kleene algebra morphism `Bool →ₚₖ α` when `(1 : α)∗ = 1`. -/
def boolPreKleeneHomOfKstarOne {α : Type*} [PreKleeneAlgebra α] (h1 : (1 : α)∗ = 1) :
    Bool →ₚₖ α where
  toFun b := if b then 1 else 0
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> simp
  map_zero' := rfl
  map_add' a b := by cases a <;> cases b <;> simp
  map_kstar' b := by cases b <;> simp [h1]

@[simp]
theorem boolPreKleeneHomOfKstarOne_false {α : Type*} [PreKleeneAlgebra α] (h1 : (1 : α)∗ = 1) :
    boolPreKleeneHomOfKstarOne h1 false = 0 := by rfl

@[simp]
theorem boolPreKleeneHomOfKstarOne_true {α : Type*} [PreKleeneAlgebra α] (h1 : (1 : α)∗ = 1) :
    boolPreKleeneHomOfKstarOne h1 true = 1 := by rfl

/-- A pre-Kleene algebra morphism `Bool →ₚₖ α` exists if and only if `(1 : α)∗ = 1`. -/
theorem nonempty_bool_preKleeneHom_iff (α : Type*) [PreKleeneAlgebra α] :
    Nonempty (Bool →ₚₖ α) ↔ (1 : α)∗ = 1 := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h1 ↦ ⟨boolPreKleeneHomOfKstarOne h1⟩⟩
  calc
    (1 : α)∗ = (f 1)∗ := by rw [map_one]
    _ = f (1∗) := (f.map_kstar 1).symm
    _ = f 1 := by rfl
    _ = 1 := map_one f

/-- Unique pre-Kleene algebra morphism `Bool →ₚₖ α` whenever `(1 : α)∗ = 1`. -/
@[instance_reducible]
def uniqueBoolPreKleeneHomOfKstarOne {α : Type*} [PreKleeneAlgebra α] (h1 : (1 : α)∗ = 1) :
    Unique (Bool →ₚₖ α) where
  default := boolPreKleeneHomOfKstarOne h1
  uniq _ := Subsingleton.elim _ _

/-- Canonical pre-Kleene algebra morphism `Bool →ₚₖ α` into any Kleene algebra `α`. -/
def boolPreKleeneHom (α : Type*) [KleeneAlgebra α] : Bool →ₚₖ α :=
  boolPreKleeneHomOfKstarOne kstar_one

/-- Unique morphism `Bool →ₚₖ α` into any Kleene algebra `α`. -/
@[instance_reducible]
def uniqueBoolPreKleeneHom (α : Type*) [KleeneAlgebra α] : Unique (Bool →ₚₖ α) :=
  uniqueBoolPreKleeneHomOfKstarOne kstar_one

/-- No pre-Kleene algebra morphism `Bool →ₚₖ KozenPreKA` exists because
`(1 : KozenPreKA)∗ = ⊤ ≠ 1`. -/
theorem isEmpty_bool_to_kozenPreKA : IsEmpty (Bool →ₚₖ KozenPreKA) := by
  rw [← not_nonempty_iff, nonempty_bool_preKleeneHom_iff]
  exact fun h ↦ KozenPreKA.kstar_one_ne_one h

/-- `PreKACat.of Bool` is not initial in `PreKACat.{0}`, witnessed by `KozenPreKA`. -/
theorem isEmpty_isInitial_bool_preKACat :
    IsEmpty (Limits.IsInitial (PreKACat.of Bool)) :=
  ⟨fun hinit ↦ isEmpty_bool_to_kozenPreKA.false (hinit.to (PreKACat.of KozenPreKA))⟩

/-- `KACat.of Bool` is an initial object in `KACat.{0}`. -/
noncomputable def boolIsInitialKA : Limits.IsInitial (KACat.of Bool) :=
  Limits.IsInitial.ofUniqueHom (fun Y ↦ boolPreKleeneHom Y)
    (fun Y m ↦ @Subsingleton.elim (Bool →ₚₖ Y) _ m _)

/-- `StarContKACat.of Bool` is an initial object in `StarContKACat.{0}`. -/
noncomputable def boolIsInitialStarContKA : Limits.IsInitial (StarContKACat.of Bool) :=
  Limits.IsInitial.ofUniqueHom
    (fun Y ↦ @boolPreKleeneHom Y (@kleeneAlgebraOfIsStarContinuous Y Y.instPreKA Y.instStarCont))
    (fun Y m ↦ @Subsingleton.elim (Bool →ₚₖ Y) _ m _)

end Papers.arxiv_2411_15979
