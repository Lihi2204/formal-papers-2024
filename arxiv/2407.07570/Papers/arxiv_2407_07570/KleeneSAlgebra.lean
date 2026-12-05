module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.BooleanAlgebra.Defs
public import Papers.arxiv_2407_07570.Semiring

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted Kleene Algebras and Weighted Kleene Algebras With Tests

This module formalizes Section 3 (`sec:WeKAT`) of Igor Sedlár, *Completeness of Finitely Weighted
Kleene Algebra With Tests* (`arXiv:2407.07570`), including:

* Derived Kleene algebra laws (sliding, denesting, uniqueness of `∗`, commutation transfer) on
  Mathlib's `KleeneAlgebra`.
* Definition 1 (`main.tex:144-150`): `KleeneSAlgebra` and `(1 ⊙ s∗) = (1 ⊙ s)∗`.
* Definition 2 (`main.tex:158-161`): `KAExp`, its evaluation `evalKA`, and equational validity
  `KAValid`.
* Definition 3 (`main.tex:182-184`): `KleeneSAlgebraWithTests`, the induced `BooleanAlgebra` on
  its test subalgebra, and the embedding `KleeneSAlgebra.toWithTests`.
* Definition 4 (`main.tex:187-192`): `TestExp`, `KATExp`, `evalKAT`, `KATValid`, Boolean normal
  form translation `katToBNF` / `kaToKAT`, and the weighted program examples (`main.tex:210-221`).

## Main definitions

* `KleeneSAlgebra`: Kleene algebra equipped with a compatible right `S`-semimodule action `⊙`.
* `KleeneSAlgebraWithTests`: Kleene `S`-algebra with a distinguished Boolean subalgebra of tests.
* `KAExp`, `TestExp`, `KATExp`: syntax of `(α, S)`-expressions, `Φ`-tests, and
  `(α, Φ, S)`-expressions.
* `KAValid`, `KATValid`: equational validity in `KA(S)` and `KAT(S)`.
* `Lit`, `katToBNF`, `kaToKAT`: Boolean normal form translation between `KATExp α Φ S` and
  `KAExp (α ⊕ Lit Φ) S`.

## Main results

* `kstar_sliding`, `kstar_add`, `kstar_comm_of_mul_eq`: Kleene algebra equational laws.
* `one_sact_star_eq`: `1 ⊙ s∗ = (1 ⊙ s)∗` (`main.tex:151`).
* `testBooleanAlgebra`: the test subalgebra forms a `BooleanAlgebra`.
* `evalKAT_kaToKAT_katToBNF`: every expression is `KAT(S)`-equivalent to its Boolean normal form.
-/

public section

namespace Papers.arxiv_2407_07570

universe u v w

open scoped Computability

/-! ### Derived Kleene Algebra Laws (`main.tex:142`) -/

section KleeneLaws

variable {X : Type*} [KleeneAlgebra X]

/-- Commutation transfer across Kleene star: `a * x = x * b → a∗ * x = x * b∗`. -/
theorem kstar_comm_of_mul_eq {a b x : X} (h : a * x = x * b) : a∗ * x = x * b∗ := by
  refine le_antisymm ?_ ?_
  · refine kstar_mul_le ?_ ?_
    · simpa only [mul_one] using mul_right_mono (a := x) (one_le_kstar (a := b))
    · calc a * (x * b∗) = (a * x) * b∗ := (mul_assoc a x b∗).symm
        _ = x * (b * b∗) := by rw [h, mul_assoc]
        _ ≤ x * b∗ := mul_right_mono mul_kstar_le_kstar
  · refine mul_kstar_le ?_ ?_
    · simpa only [one_mul] using mul_left_mono (a := x) (one_le_kstar (a := a))
    · calc (a∗ * x) * b = a∗ * (x * b) := mul_assoc a∗ x b
        _ = (a∗ * a) * x := by rw [← h, mul_assoc]
        _ ≤ a∗ * x := mul_left_mono kstar_mul_le_kstar

/-- Sliding law `(a * b)∗ * a = a * (b * a)∗` (`main.tex:142`). -/
theorem kstar_sliding (a b : X) : (a * b)∗ * a = a * (b * a)∗ :=
  kstar_comm_of_mul_eq (mul_assoc a b a)

/-- `a∗ * a = a * a∗` in every Kleene algebra. -/
theorem kstar_mul_self_eq_mul_kstar (a : X) : a∗ * a = a * a∗ :=
  kstar_comm_of_mul_eq rfl

/-- Denesting law `(a + b)∗ = a∗ * (b * a∗)∗` (`main.tex:142`). -/
theorem kstar_add (a b : X) : (a + b)∗ = a∗ * (b * a∗)∗ := by
  refine le_antisymm ?_ ?_
  · refine kstar_le_of_mul_le_right ?_ ?_
    · calc (1 : X) = 1 * 1 := (mul_one 1).symm
        _ ≤ a∗ * (b * a∗)∗ := mul_le_mul' one_le_kstar one_le_kstar
    · rw [add_mul]
      refine add_le ?_ ?_
      · rw [← mul_assoc]
        exact mul_left_mono (mul_kstar_le_kstar (a := a))
      · calc b * (a∗ * (b * a∗)∗) = (b * a∗) * (b * a∗)∗ := (mul_assoc b a∗ _).symm
          _ ≤ (b * a∗)∗ := mul_kstar_le_kstar
          _ = 1 * (b * a∗)∗ := (one_mul _).symm
          _ ≤ a∗ * (b * a∗)∗ := mul_left_mono (one_le_kstar (a := a))
  · have ha : a∗ ≤ (a + b)∗ := kstar_mono le_self_add
    have hb : b * a∗ ≤ (a + b)∗ :=
      (mul_le_mul' le_add_self ha).trans mul_kstar_le_kstar
    have hba : (b * a∗)∗ ≤ (a + b)∗ := (kstar_mono hb).trans_eq (kstar_idem _)
    exact (mul_le_mul' ha hba).trans_eq (kstar_mul_kstar _)

/-- Adding `1` inside a Kleene star leaves it unchanged: `(a + 1)∗ = a∗`. -/
theorem kstar_add_one (a : X) : (a + 1)∗ = a∗ :=
  le_antisymm
    ((kstar_mono (add_le le_kstar one_le_kstar)).trans_eq (kstar_idem a))
    (kstar_mono le_self_add)

/-- Adding any `b ≤ 1` inside a Kleene star leaves it unchanged: `(a + b)∗ = a∗`. -/
theorem kstar_add_of_le_one {a b : X} (hb : b ≤ 1) : (a + b)∗ = a∗ :=
  le_antisymm
    ((kstar_mono (add_le_add_right hb a)).trans_eq (kstar_add_one a))
    (kstar_mono le_self_add)

/-- Uniqueness of the Kleene star on an idempotent semiring. -/
theorem kstar_unique {a b : X} (h1 : 1 ≤ b) (hmul : a * b ≤ b)
    (hleast : ∀ c : X, 1 ≤ c → a * c ≤ c → b ≤ c) : b = a∗ :=
  le_antisymm (hleast a∗ one_le_kstar mul_kstar_le_kstar)
    (kstar_le_of_mul_le_right h1 hmul)

/-- Pointwise inequality lifts to finite sums in an idempotent semiring. -/
theorem idem_sum_le_sum {Y : Type*} [IdemSemiring Y] {ι : Type*} {t : Finset ι} {f g : ι → Y}
    (h : ∀ i ∈ t, f i ≤ g i) : ∑ i ∈ t, f i ≤ ∑ i ∈ t, g i := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, le_refl]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every summand is bounded by the finite sum in an idempotent semiring. -/
theorem idem_single_le_sum {Y : Type*} [IdemSemiring Y] {ι : Type*} {t : Finset ι} {f : ι → Y}
    {i : ι} (hi : i ∈ t) : f i ≤ ∑ j ∈ t, f j := by
  classical
  rw [← Finset.add_sum_erase t f hi]
  exact le_self_add

/-- A finite sum is bounded above by `c` iff every summand is. -/
theorem idem_sum_le {Y : Type*} [IdemSemiring Y] {ι : Type*} {t : Finset ι} {f : ι → Y} {c : Y}
    (h : ∀ i ∈ t, f i ≤ c) : ∑ i ∈ t, f i ≤ c := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_le
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end KleeneLaws

/-! ### Kleene `S`-Algebras (`main.tex:144-164`) -/

/-- A Kleene `S`-algebra (`main.tex:144-150`): a Kleene algebra `X` with a right `S`-semimodule
action `⊙ : X × S → X` commuting with multiplication and satisfying `1 ⊙ s∗ ≤ (1 ⊙ s)∗`. -/
class KleeneSAlgebra (S X : Type*) [CopoSemiring S] [Fintype S] extends KleeneAlgebra X where
  /-- Right scalar weighting action `x ⊙ s`. -/
  sact : X → S → X
  /-- Left additivity of `⊙`. -/
  sact_add_left : ∀ x y : X, ∀ s : S, sact (x + y) s = sact x s + sact y s
  /-- Left zero preservation of `⊙`. -/
  sact_zero_left : ∀ s : S, sact 0 s = 0
  /-- Right additivity of `⊙`. -/
  sact_add_right : ∀ x : X, ∀ s t : S, sact x (s + t) = sact x s + sact x t
  /-- Right zero preservation of `⊙`. -/
  sact_zero_right : ∀ x : X, sact x 0 = 0
  /-- Right identity law of `⊙`. -/
  sact_one : ∀ x : X, sact x 1 = x
  /-- Right associativity of `⊙`. -/
  sact_mul : ∀ x : X, ∀ s t : S, sact x (s * t) = sact (sact x s) t
  /-- Compatibility `(x * y) ⊙ s = x * (y ⊙ s)` (`main.tex:147`). -/
  mul_sact_eq_mul_right : ∀ x y : X, ∀ s : S, sact (x * y) s = x * sact y s
  /-- Compatibility `(x * y) ⊙ s = (x ⊙ s) * y` (`main.tex:147`). -/
  mul_sact_eq_mul_left : ∀ x y : X, ∀ s : S, sact (x * y) s = sact x s * y
  /-- Star compatibility `1 ⊙ s∗ ≤ (1 ⊙ s)∗` (`main.tex:148`). -/
  one_sact_star_le : ∀ s : S, sact 1 (copoStar s) ≤ (sact 1 s)∗

/-- Right scalar weighting notation `x ⊙ s` inside the paper namespace. -/
scoped infixl:70 " ⊙ " => KleeneSAlgebra.sact

/-- Canonical scalar embedding `s ↦ 1 ⊙ s` from `S` into a Kleene `S`-algebra `X`. -/
def embedScalar {S : Type*} [CopoSemiring S] [Fintype S] (X : Type*) [KleeneSAlgebra S X]
    (s : S) : X :=
  (1 : X) ⊙ s

section KleeneSAlgebra

variable {S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]

/-- Monotonicity of `⊙` in its left (`X`) argument. -/
@[gcongr]
theorem sact_mono_left {x y : X} (h : x ≤ y) (s : S) : x ⊙ s ≤ y ⊙ s := by
  have hxy : x + y = y := h.add_eq_right
  rw [← add_eq_right_iff_le, ← KleeneSAlgebra.sact_add_left, hxy]

/-- Monotonicity of `⊙` in its right (`S`) argument when `S` is additively idempotent. -/
theorem sact_mono_right (hidem : ∀ a : S, a + a = a) (x : X) {s t : S} (h : s ≤ t) :
    x ⊙ s ≤ x ⊙ t := by
  have hst : s + t = t := (copo_le_iff_add_eq_right hidem).1 h
  rw [← add_eq_right_iff_le, ← KleeneSAlgebra.sact_add_right, hst]

/-- In a copi-semiring, weighting by any `s ∈ S` is below the unweighted element: `x ⊙ s ≤ x`. -/
theorem sact_le_self_of_copi {S' : Type*} [CopiSemiring S'] [Fintype S'] [KleeneSAlgebra S' X]
    (x : X) (s : S') : x ⊙ s ≤ x := by
  simpa only [KleeneSAlgebra.sact_one] using
    sact_mono_right CopiSemiring.add_idem x (CopiSemiring.le_one s)

/-- `⊙` distributes over finite sums in `X`. -/
theorem sum_sact {ι : Type*} (t : Finset ι) (f : ι → X) (s : S) :
    (∑ i ∈ t, f i) ⊙ s = ∑ i ∈ t, (f i ⊙ s) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, KleeneSAlgebra.sact_zero_left]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, KleeneSAlgebra.sact_add_left, ih]

/-- `⊙` distributes over finite sums in `S`. -/
theorem sact_sum {ι : Type*} (x : X) (t : Finset ι) (f : ι → S) :
    x ⊙ (∑ i ∈ t, f i) = ∑ i ∈ t, (x ⊙ f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, KleeneSAlgebra.sact_zero_right]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, KleeneSAlgebra.sact_add_right, ih]

/-- `embedScalar X 0 = 0`. -/
@[simp]
theorem embedScalar_zero : embedScalar X (0 : S) = 0 :=
  KleeneSAlgebra.sact_zero_right 1

/-- `embedScalar X 1 = 1`. -/
@[simp]
theorem embedScalar_one : embedScalar X (1 : S) = 1 :=
  KleeneSAlgebra.sact_one 1

/-- `embedScalar X` preserves addition. -/
theorem embedScalar_add (s t : S) :
    embedScalar X (s + t) = embedScalar X s + embedScalar X t :=
  KleeneSAlgebra.sact_add_right 1 s t

/-- `embedScalar X` preserves multiplication. -/
theorem embedScalar_mul (s t : S) :
    embedScalar X (s * t) = embedScalar X s * embedScalar X t := by
  unfold embedScalar
  rw [KleeneSAlgebra.sact_mul, ← KleeneSAlgebra.mul_sact_eq_mul_right, mul_one]

/-- `embedScalar X` preserves finite sums. -/
theorem embedScalar_sum {ι : Type*} (t : Finset ι) (f : ι → S) :
    embedScalar X (∑ i ∈ t, f i) = ∑ i ∈ t, embedScalar X (f i) :=
  sact_sum 1 t f

/-- `x ⊙ s = x * embedScalar X s`. -/
theorem sact_eq_mul_embedScalar (x : X) (s : S) : x ⊙ s = x * embedScalar X s := by
  unfold embedScalar
  rw [← KleeneSAlgebra.mul_sact_eq_mul_right, mul_one]

/-- `x ⊙ s = embedScalar X s * x`. -/
theorem sact_eq_embedScalar_mul (x : X) (s : S) : x ⊙ s = embedScalar X s * x := by
  unfold embedScalar
  rw [← KleeneSAlgebra.mul_sact_eq_mul_left, one_mul]

/-- Scalar embeddings are central in `X`. -/
theorem embedScalar_comm (x : X) (s : S) : embedScalar X s * x = x * embedScalar X s := by
  rw [← sact_eq_embedScalar_mul, ← sact_eq_mul_embedScalar]

/-- Equality `(1 ⊙ s∗) = (1 ⊙ s)∗` (`main.tex:151`). -/
theorem one_sact_star_eq (s : S) : (1 : X) ⊙ copoStar s = ((1 : X) ⊙ s)∗ := by
  refine le_antisymm (KleeneSAlgebra.one_sact_star_le s) ?_
  have hunroll : (1 : X) + ((1 : X) ⊙ s) * ((1 : X) ⊙ copoStar s) = (1 : X) ⊙ copoStar s := by
    calc (1 : X) + ((1 : X) ⊙ s) * ((1 : X) ⊙ copoStar s)
        = (1 : X) ⊙ 1 + (1 : X) ⊙ (s * copoStar s) := by
          rw [KleeneSAlgebra.sact_one, ← embedScalar, ← embedScalar, ← embedScalar_mul]
          rfl
      _ = (1 : X) ⊙ (1 + s * copoStar s) := (KleeneSAlgebra.sact_add_right 1 _ _).symm
      _ = (1 : X) ⊙ copoStar s := by rw [← copoStar_eq_one_add_mul]
  have hle : (1 : X) + ((1 : X) ⊙ s) * ((1 : X) ⊙ copoStar s) ≤ (1 : X) ⊙ copoStar s :=
    hunroll.le
  rw [add_le_iff] at hle
  exact kstar_le_of_mul_le_right hle.1 hle.2

/-- `embedScalar X` preserves `copoStar`. -/
theorem embedScalar_copoStar (s : S) :
    embedScalar X (copoStar s) = (embedScalar X s)∗ :=
  one_sact_star_eq s

end KleeneSAlgebra

/-! ### `(α, S)`-Expressions (`main.tex:158-164`) -/

/-- `(α, S)`-expressions `Exp(Σ, S)` (`main.tex:158-161`). -/
inductive KAExp (α S : Type*) where
  /-- Action letter `a ∈ α`. -/
  | char : α → KAExp α S
  /-- Right scalar weighting `e ⊙ s`. -/
  | sact : KAExp α S → S → KAExp α S
  /-- Sum `e + f`. -/
  | add : KAExp α S → KAExp α S → KAExp α S
  /-- Product `e · f`. -/
  | mul : KAExp α S → KAExp α S → KAExp α S
  /-- Kleene star `e∗`. -/
  | star : KAExp α S → KAExp α S
  /-- Zero expression `0`. -/
  | zero : KAExp α S
  /-- Unit expression `1`. -/
  | one : KAExp α S
deriving DecidableEq

/-- Homomorphic evaluation of an `(α, S)`-expression in a Kleene `S`-algebra model `(X, h)`. -/
def evalKA {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) : KAExp α S → X
  | .char a => h a
  | .sact e s => evalKA h e ⊙ s
  | .add e f => evalKA h e + evalKA h f
  | .mul e f => evalKA h e * evalKA h f
  | .star e => (evalKA h e)∗
  | .zero => 0
  | .one => 1

@[simp] theorem evalKA_char {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (a : α) : evalKA h (.char a : KAExp α S) = h a := by rfl
@[simp] theorem evalKA_sact {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (e : KAExp α S) (s : S) : evalKA h (.sact e s) = evalKA h e ⊙ s := by rfl
@[simp] theorem evalKA_add {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (e f : KAExp α S) : evalKA h (.add e f) = evalKA h e + evalKA h f := by rfl
@[simp] theorem evalKA_mul {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (e f : KAExp α S) : evalKA h (.mul e f) = evalKA h e * evalKA h f := by rfl
@[simp] theorem evalKA_star {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (e : KAExp α S) : evalKA h (.star e) = (evalKA h e)∗ := by rfl
@[simp] theorem evalKA_zero {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) : evalKA h (.zero : KAExp α S) = 0 := by rfl
@[simp] theorem evalKA_one {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) : evalKA h (.one : KAExp α S) = 1 := by rfl

/-- Equational validity `KA(S) ⊨ e ≈ f` (`main.tex:163`). -/
@[expose] def KAValid {α : Type u} (S : Type w) [CopoSemiring S] [Fintype S]
    (e f : KAExp α S) : Prop :=
  ∀ (X : Type (max u w)) [KleeneSAlgebra S X] (h : α → X), evalKA h e = evalKA h f

/-- Sum of a list of `KAExp` expressions. -/
def kaSum {α S : Type*} : List (KAExp α S) → KAExp α S
  | [] => .zero
  | e :: es => .add e (kaSum es)

/-- Product of a list of `KAExp` expressions. -/
def kaProd {α S : Type*} : List (KAExp α S) → KAExp α S
  | [] => .one
  | e :: es => .mul e (kaProd es)

/-- Evaluating `kaSum` equals the list sum of evaluations. -/
theorem evalKA_kaSum {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (es : List (KAExp α S)) :
    evalKA h (kaSum es) = (es.map (evalKA h)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [kaSum, evalKA_add, List.map_cons, List.sum_cons, ih]

/-- Evaluating `kaProd` equals the list product of evaluations. -/
theorem evalKA_kaProd {α S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : α → X) (es : List (KAExp α S)) :
    evalKA h (kaProd es) = (es.map (evalKA h)).prod := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [kaProd, evalKA_mul, List.map_cons, List.prod_cons, ih]

/-! ### Kleene `S`-Algebras With Tests (`main.tex:178-196`) -/

/-- A Kleene `S`-algebra with tests (`main.tex:182-184`): a Kleene `S`-algebra `X` together with
a distinguished subalgebra `B = {x | isTest x}` forming a Boolean algebra under `(+, ·, ⁻, 0, 1)`.
-/
class KleeneSAlgebraWithTests (S X : Type*) [CopoSemiring S] [Fintype S]
    extends KleeneSAlgebra S X where
  /-- Predicate picking out the Boolean subalgebra `B ⊆ X` of tests. -/
  isTest : X → Prop
  /-- Boolean complement operation `x ↦ x̄` on tests. -/
  testCompl : X → X
  /-- `0 ∈ B`. -/
  isTest_zero : isTest 0
  /-- `1 ∈ B`. -/
  isTest_one : isTest 1
  /-- `B` is closed under `+`. -/
  isTest_add : ∀ {a b : X}, isTest a → isTest b → isTest (a + b)
  /-- `B` is closed under `·`. -/
  isTest_mul : ∀ {a b : X}, isTest a → isTest b → isTest (a * b)
  /-- `B` is closed under complement. -/
  isTest_compl : ∀ {a : X}, isTest a → isTest (testCompl a)
  /-- Every test satisfies `a ≤ 1`. -/
  test_le_one : ∀ {a : X}, isTest a → a ≤ 1
  /-- Multiplication is idempotent on tests: `a * a = a`. -/
  test_mul_idem : ∀ {a : X}, isTest a → a * a = a
  /-- Complement meet law: `a * ā = 0`. -/
  test_mul_compl : ∀ {a : X}, isTest a → a * testCompl a = 0
  /-- Complement join law: `a + ā = 1`. -/
  test_add_compl : ∀ {a : X}, isTest a → a + testCompl a = 1

section TestLaws

variable {S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebraWithTests S X]

/-- For tests `a, b`, `a * b ≤ a`. -/
theorem test_mul_le_left {a b : X} (_ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (hb : KleeneSAlgebraWithTests.isTest (S := S) b) : a * b ≤ a := by
  simpa only [mul_one] using mul_right_mono (a := a)
    (KleeneSAlgebraWithTests.test_le_one (S := S) hb)

/-- For tests `a, b`, `a * b ≤ b`. -/
theorem test_mul_le_right {a b : X} (ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (_hb : KleeneSAlgebraWithTests.isTest (S := S) b) : a * b ≤ b := by
  simpa only [one_mul] using mul_left_mono (a := b)
    (KleeneSAlgebraWithTests.test_le_one (S := S) ha)

/-- For tests `a, b, c`, `c ≤ a → c ≤ b → c ≤ a * b`. -/
theorem test_le_mul {a b c : X} (hc : KleeneSAlgebraWithTests.isTest (S := S) c)
    (hca : c ≤ a) (hcb : c ≤ b) : c ≤ a * b := by
  calc c = c * c := (KleeneSAlgebraWithTests.test_mul_idem (S := S) hc).symm
    _ ≤ a * b := mul_le_mul' hca hcb

/-- Multiplication is commutative on tests. -/
theorem test_mul_comm {a b : X} (ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (hb : KleeneSAlgebraWithTests.isTest (S := S) b) : a * b = b * a :=
  le_antisymm
    (test_le_mul (S := S) (KleeneSAlgebraWithTests.isTest_mul (S := S) ha hb)
      (test_mul_le_right (S := S) ha hb) (test_mul_le_left (S := S) ha hb))
    (test_le_mul (S := S) (KleeneSAlgebraWithTests.isTest_mul (S := S) hb ha)
      (test_mul_le_right (S := S) hb ha) (test_mul_le_left (S := S) hb ha))

/-- `ā * a = 0` for any test `a`. -/
theorem test_compl_mul {a : X} (ha : KleeneSAlgebraWithTests.isTest (S := S) a) :
    KleeneSAlgebraWithTests.testCompl (S := S) a * a = 0 := by
  rw [test_mul_comm (S := S) (KleeneSAlgebraWithTests.isTest_compl (S := S) ha) ha]
  exact KleeneSAlgebraWithTests.test_mul_compl (S := S) ha

/-- `ā + a = 1` for any test `a`. -/
theorem test_compl_add {a : X} (ha : KleeneSAlgebraWithTests.isTest (S := S) a) :
    KleeneSAlgebraWithTests.testCompl (S := S) a + a = 1 := by
  rw [add_comm]
  exact KleeneSAlgebraWithTests.test_add_compl (S := S) ha

/-- Addition distributes over multiplication on tests. -/
theorem test_add_mul_distrib {a b c : X}
    (ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (hb : KleeneSAlgebraWithTests.isTest (S := S) b)
    (hc : KleeneSAlgebraWithTests.isTest (S := S) c) :
    a + b * c = (a + b) * (a + c) := by
  refine le_antisymm ?_ ?_
  · refine add_le ?_ ?_
    · exact test_le_mul (S := S) ha le_self_add le_self_add
    · exact mul_le_mul' le_add_self le_add_self
  · rw [add_mul, mul_add, mul_add, KleeneSAlgebraWithTests.test_mul_idem (S := S) ha]
    refine add_le (add_le le_self_add ?_) (add_le ?_ le_add_self)
    · exact (test_mul_le_left (S := S) ha hc).trans le_self_add
    · exact (test_mul_le_right (S := S) hb ha).trans le_self_add

/-- Uniqueness of Boolean complements among tests. -/
theorem test_compl_unique {a b : X}
    (ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (hb : KleeneSAlgebraWithTests.isTest (S := S) b)
    (hmul : a * b = 0) (hadd : a + b = 1) :
    b = KleeneSAlgebraWithTests.testCompl (S := S) a := by
  calc b = b * 1 := (mul_one b).symm
    _ = b * (a + KleeneSAlgebraWithTests.testCompl (S := S) a) := by
        rw [KleeneSAlgebraWithTests.test_add_compl (S := S) ha]
    _ = b * a + b * KleeneSAlgebraWithTests.testCompl (S := S) a := mul_add _ _ _
    _ = a * b + b * KleeneSAlgebraWithTests.testCompl (S := S) a := by
        rw [test_mul_comm (S := S) hb ha]
    _ = b * KleeneSAlgebraWithTests.testCompl (S := S) a := by rw [hmul, zero_add]
    _ = (a + b) * KleeneSAlgebraWithTests.testCompl (S := S) a := by
        rw [add_mul, KleeneSAlgebraWithTests.test_mul_compl (S := S) ha, zero_add]
    _ = 1 * KleeneSAlgebraWithTests.testCompl (S := S) a := by rw [hadd]
    _ = KleeneSAlgebraWithTests.testCompl (S := S) a := one_mul _

/-- Double negation law on tests: `ā̄ = a`. -/
theorem test_compl_compl {a : X} (ha : KleeneSAlgebraWithTests.isTest (S := S) a) :
    KleeneSAlgebraWithTests.testCompl (S := S)
      (KleeneSAlgebraWithTests.testCompl (S := S) a) = a :=
  (test_compl_unique (S := S) (KleeneSAlgebraWithTests.isTest_compl (S := S) ha) ha
    (test_compl_mul (S := S) ha) (test_compl_add (S := S) ha)).symm

/-- Complement of `0` is `1`. -/
theorem test_compl_zero :
    KleeneSAlgebraWithTests.testCompl (S := S) (0 : X) = 1 :=
  (test_compl_unique (S := S) (KleeneSAlgebraWithTests.isTest_zero (S := S))
    (KleeneSAlgebraWithTests.isTest_one (S := S)) (zero_mul 1) (zero_add 1)).symm

/-- Complement of `1` is `0`. -/
theorem test_compl_one :
    KleeneSAlgebraWithTests.testCompl (S := S) (1 : X) = 0 :=
  (test_compl_unique (S := S) (KleeneSAlgebraWithTests.isTest_one (S := S))
    (KleeneSAlgebraWithTests.isTest_zero (S := S)) (mul_zero 1) (add_zero 1)).symm

/-- De Morgan law `(a + b)̄ = ā * b̄` on tests. -/
theorem test_compl_add_eq {a b : X}
    (ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (hb : KleeneSAlgebraWithTests.isTest (S := S) b) :
    KleeneSAlgebraWithTests.testCompl (S := S) (a + b) =
      KleeneSAlgebraWithTests.testCompl (S := S) a *
        KleeneSAlgebraWithTests.testCompl (S := S) b := by
  have hac := KleeneSAlgebraWithTests.isTest_compl (S := S) ha
  have hbc := KleeneSAlgebraWithTests.isTest_compl (S := S) hb
  refine (test_compl_unique (S := S)
    (KleeneSAlgebraWithTests.isTest_add (S := S) ha hb)
    (KleeneSAlgebraWithTests.isTest_mul (S := S) hac hbc) ?_ ?_).symm
  · rw [add_mul, ← mul_assoc, KleeneSAlgebraWithTests.test_mul_compl (S := S) ha, zero_mul,
      zero_add, test_mul_comm (S := S) hac hbc, ← mul_assoc,
      KleeneSAlgebraWithTests.test_mul_compl (S := S) hb, zero_mul]
  · rw [test_add_mul_distrib (S := S) (KleeneSAlgebraWithTests.isTest_add (S := S) ha hb) hac hbc]
    have h1 : a + b + KleeneSAlgebraWithTests.testCompl (S := S) a = 1 := by
      rw [add_comm a b, add_assoc, KleeneSAlgebraWithTests.test_add_compl (S := S) ha]
      exact (KleeneSAlgebraWithTests.test_le_one (S := S) hb).add_eq_right
    have h2 : a + b + KleeneSAlgebraWithTests.testCompl (S := S) b = 1 := by
      rw [add_assoc, KleeneSAlgebraWithTests.test_add_compl (S := S) hb]
      exact (KleeneSAlgebraWithTests.test_le_one (S := S) ha).add_eq_right
    rw [h1, h2, mul_one]

/-- De Morgan law `(a * b)̄ = ā + b̄` on tests. -/
theorem test_compl_mul_eq {a b : X}
    (ha : KleeneSAlgebraWithTests.isTest (S := S) a)
    (hb : KleeneSAlgebraWithTests.isTest (S := S) b) :
    KleeneSAlgebraWithTests.testCompl (S := S) (a * b) =
      KleeneSAlgebraWithTests.testCompl (S := S) a +
        KleeneSAlgebraWithTests.testCompl (S := S) b := by
  have hac := KleeneSAlgebraWithTests.isTest_compl (S := S) ha
  have hbc := KleeneSAlgebraWithTests.isTest_compl (S := S) hb
  have h := test_compl_add_eq (S := S) hac hbc
  rw [test_compl_compl (S := S) ha, test_compl_compl (S := S) hb] at h
  calc KleeneSAlgebraWithTests.testCompl (S := S) (a * b)
      = KleeneSAlgebraWithTests.testCompl (S := S)
          (KleeneSAlgebraWithTests.testCompl (S := S)
            (KleeneSAlgebraWithTests.testCompl (S := S) a +
              KleeneSAlgebraWithTests.testCompl (S := S) b)) := by rw [← h]
    _ = KleeneSAlgebraWithTests.testCompl (S := S) a +
          KleeneSAlgebraWithTests.testCompl (S := S) b :=
        test_compl_compl (S := S) (KleeneSAlgebraWithTests.isTest_add (S := S) hac hbc)

/-- The test subalgebra `{x : X // isTest x}` carries a canonical `BooleanAlgebra` structure
matching `main.tex:180`. -/
@[instance_reducible]
def testBooleanAlgebra :
    BooleanAlgebra { x : X // KleeneSAlgebraWithTests.isTest (S := S) x } where
  sup a b := ⟨a.1 + b.1, KleeneSAlgebraWithTests.isTest_add (S := S) a.2 b.2⟩
  inf a b := ⟨a.1 * b.1, KleeneSAlgebraWithTests.isTest_mul (S := S) a.2 b.2⟩
  compl a := ⟨KleeneSAlgebraWithTests.testCompl (S := S) a.1,
    KleeneSAlgebraWithTests.isTest_compl (S := S) a.2⟩
  sdiff a b := ⟨a.1 * KleeneSAlgebraWithTests.testCompl (S := S) b.1,
    KleeneSAlgebraWithTests.isTest_mul (S := S) a.2
      (KleeneSAlgebraWithTests.isTest_compl (S := S) b.2)⟩
  himp a b := ⟨KleeneSAlgebraWithTests.testCompl (S := S) a.1 + b.1,
    KleeneSAlgebraWithTests.isTest_add (S := S)
      (KleeneSAlgebraWithTests.isTest_compl (S := S) a.2) b.2⟩
  top := ⟨1, KleeneSAlgebraWithTests.isTest_one (S := S)⟩
  bot := ⟨0, KleeneSAlgebraWithTests.isTest_zero (S := S)⟩
  le_sup_left a b := le_self_add (a := a.1) (b := b.1)
  le_sup_right a b := le_add_self (a := b.1) (b := a.1)
  sup_le _ _ _ ha hb := add_le ha hb
  inf_le_left a b := test_mul_le_left (S := S) a.2 b.2
  inf_le_right a b := test_mul_le_right (S := S) a.2 b.2
  le_inf c _ _ ha hb := test_le_mul (S := S) c.2 ha hb
  le_sup_inf a b c := by
    change (a.1 + b.1) * (a.1 + c.1) ≤ a.1 + b.1 * c.1
    exact (test_add_mul_distrib (S := S) a.2 b.2 c.2).symm.le
  inf_compl_le_bot a := by
    change a.1 * KleeneSAlgebraWithTests.testCompl (S := S) a.1 ≤ 0
    rw [KleeneSAlgebraWithTests.test_mul_compl (S := S) a.2]
  top_le_sup_compl a := by
    change 1 ≤ a.1 + KleeneSAlgebraWithTests.testCompl (S := S) a.1
    rw [KleeneSAlgebraWithTests.test_add_compl (S := S) a.2]
  le_top a := KleeneSAlgebraWithTests.test_le_one (S := S) a.2
  bot_le _ := zero_le
  sdiff_eq _ _ := rfl
  himp_eq a b := by
    ext
    exact add_comm _ _

/-- Every Kleene `S`-algebra becomes a Kleene `S`-algebra with tests by taking `B = {0, 1}`
(`main.tex:185`). -/
@[instance_reducible]
noncomputable def KleeneSAlgebra.toWithTests {X' : Type*} [KleeneSAlgebra S X'] :
    KleeneSAlgebraWithTests S X' where
  isTest x := x = 0 ∨ x = 1
  testCompl x := by
    classical
    exact if x = 0 then 1 else 0
  isTest_zero := Or.inl rfl
  isTest_one := Or.inr rfl
  isTest_add := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (zero_add 1)
    · exact Or.inr (add_zero 1)
    · exact Or.inr (add_idem 1)
  isTest_mul := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_zero 0)
    · exact Or.inl (zero_mul 1)
    · exact Or.inl (mul_zero 1)
    · exact Or.inr (mul_one 1)
  isTest_compl := by
    intro a _
    classical
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  test_le_one := by
    rintro a (rfl | rfl)
    · exact zero_le
    · exact le_rfl
  test_mul_idem := by
    rintro a (rfl | rfl)
    · exact mul_zero 0
    · exact mul_one 1
  test_mul_compl := by
    rintro a (rfl | rfl)
    · classical simp only [↓reduceIte, zero_mul]
    · classical
      by_cases h : (1 : X') = 0
      · simp only [h, ↓reduceIte, zero_mul]
      · simp only [h, ↓reduceIte, mul_zero]
  test_add_compl := by
    rintro a (rfl | rfl)
    · classical simp only [↓reduceIte, zero_add]
    · classical
      by_cases h : (1 : X') = 0
      · simp only [h, ↓reduceIte, zero_add]
      · simp only [h, ↓reduceIte, add_zero]

end TestLaws

/-! ### `Φ`-Tests, `(α, Φ, S)`-Expressions, and Boolean Normal Form (`main.tex:187-196, 293`) -/

/-- The syntax of `Φ`-tests `Te(Φ)` (`main.tex:188-189`). -/
inductive TestExp (Φ : Type*) where
  /-- Atomic test `p ∈ Φ`. -/
  | atom : Φ → TestExp Φ
  /-- Negated test `b̄`. -/
  | compl : TestExp Φ → TestExp Φ
  /-- Disjunction `b + c`. -/
  | add : TestExp Φ → TestExp Φ → TestExp Φ
  /-- Conjunction `b · c`. -/
  | mul : TestExp Φ → TestExp Φ → TestExp Φ
  /-- False test `0`. -/
  | zero : TestExp Φ
  /-- True test `1`. -/
  | one : TestExp Φ
deriving DecidableEq

/-- The syntax of `(α, Φ, S)`-expressions `Exp(Σ, Φ, S)` (`main.tex:190-191`). -/
inductive KATExp (α Φ S : Type*) where
  /-- Atomic action `a ∈ α`. -/
  | act : α → KATExp α Φ S
  /-- Boolean test `b ∈ Te(Φ)`. -/
  | test : TestExp Φ → KATExp α Φ S
  /-- Right scalar weighting `e ⊙ s`. -/
  | sact : KATExp α Φ S → S → KATExp α Φ S
  /-- Non-deterministic choice `e + f`. -/
  | add : KATExp α Φ S → KATExp α Φ S → KATExp α Φ S
  /-- Sequential composition `e · f`. -/
  | mul : KATExp α Φ S → KATExp α Φ S → KATExp α Φ S
  /-- Iteration `e∗`. -/
  | star : KATExp α Φ S → KATExp α Φ S
deriving DecidableEq

/-- Evaluation of a `Φ`-test in a Kleene `S`-algebra with tests. -/
def evalTest {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) : TestExp Φ → X
  | .atom p => hP p
  | .compl b => KleeneSAlgebraWithTests.testCompl (S := S) (evalTest S hP b)
  | .add b c => evalTest S hP b + evalTest S hP c
  | .mul b c => evalTest S hP b * evalTest S hP c
  | .zero => 0
  | .one => 1

@[simp] theorem evalTest_atom {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (p : Φ) :
    evalTest S hP (.atom p) = hP p := by rfl
@[simp] theorem evalTest_compl {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (b : TestExp Φ) :
    evalTest S hP (.compl b) = KleeneSAlgebraWithTests.testCompl (S := S) (evalTest S hP b) := by
  rfl
@[simp] theorem evalTest_add {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (b c : TestExp Φ) :
    evalTest S hP (.add b c) = evalTest S hP b + evalTest S hP c := by rfl
@[simp] theorem evalTest_mul {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (b c : TestExp Φ) :
    evalTest S hP (.mul b c) = evalTest S hP b * evalTest S hP c := by rfl
@[simp] theorem evalTest_zero {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) :
    evalTest S hP (.zero : TestExp Φ) = 0 := by rfl
@[simp] theorem evalTest_one {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) :
    evalTest S hP (.one : TestExp Φ) = 1 := by rfl

/-- Every evaluated test lies in the test subalgebra `B ⊆ X` when atomic tests do. -/
theorem isTest_evalTest {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (b : TestExp Φ) :
    KleeneSAlgebraWithTests.isTest (S := S) (evalTest S hP b) := by
  induction b with
  | atom p => exact hhP p
  | compl b ih => exact KleeneSAlgebraWithTests.isTest_compl (S := S) ih
  | add b c ihb ihc => exact KleeneSAlgebraWithTests.isTest_add (S := S) ihb ihc
  | mul b c ihb ihc => exact KleeneSAlgebraWithTests.isTest_mul (S := S) ihb ihc
  | zero => exact KleeneSAlgebraWithTests.isTest_zero (S := S)
  | one => exact KleeneSAlgebraWithTests.isTest_one (S := S)

/-- Evaluation of an `(α, Φ, S)`-expression in a `KAT(S)`-model `(X, hA, hP)` (`main.tex:194`). -/
def evalKAT {α Φ S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebraWithTests S X]
    (hA : α → X) (hP : Φ → X) : KATExp α Φ S → X
  | .act a => hA a
  | .test b => evalTest S hP b
  | .sact e s => evalKAT hA hP e ⊙ s
  | .add e f => evalKAT hA hP e + evalKAT hA hP f
  | .mul e f => evalKAT hA hP e * evalKAT hA hP f
  | .star e => (evalKAT hA hP e)∗

@[simp] theorem evalKAT_act {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (a : α) :
    evalKAT hA hP (.act a : KATExp α Φ S) = hA a := by rfl
@[simp] theorem evalKAT_test {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (b : TestExp Φ) :
    evalKAT hA hP (.test b : KATExp α Φ S) = evalTest S hP b := by rfl
@[simp] theorem evalKAT_sact {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (e : KATExp α Φ S) (s : S) :
    evalKAT hA hP (.sact e s) = evalKAT hA hP e ⊙ s := by rfl
@[simp] theorem evalKAT_add {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (e f : KATExp α Φ S) :
    evalKAT hA hP (.add e f) = evalKAT hA hP e + evalKAT hA hP f := by rfl
@[simp] theorem evalKAT_mul {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (e f : KATExp α Φ S) :
    evalKAT hA hP (.mul e f) = evalKAT hA hP e * evalKAT hA hP f := by rfl
@[simp] theorem evalKAT_star {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (e : KATExp α Φ S) :
    evalKAT hA hP (.star e) = (evalKAT hA hP e)∗ := by rfl

/-- Equational validity `KAT(S) ⊨ e ≈ f` (`main.tex:194`). -/
@[expose] def KATValid {α : Type u} {Φ : Type v} (S : Type w) [CopoSemiring S] [Fintype S]
    (e f : KATExp α Φ S) : Prop :=
  ∀ (X : Type (max u v w)) [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X),
    (∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) →
    evalKAT hA hP e = evalKAT hA hP f

/-- Positive and negative propositional literals `Λ = Φ ∪ Φ̄` (`main.tex:230`). -/
inductive Lit (Φ : Type*) where
  /-- Positive literal `p`. -/
  | pos : Φ → Lit Φ
  /-- Negative literal `p̄`. -/
  | neg : Φ → Lit Φ
deriving DecidableEq

instance {Φ : Type*} [Fintype Φ] : Fintype (Lit Φ) :=
  Fintype.ofEquiv (Φ ⊕ Φ)
    { toFun := fun s ↦ match s with | .inl p => .pos p | .inr p => .neg p
      invFun := fun l ↦ match l with | .pos p => .inl p | .neg p => .inr p
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun l ↦ by cases l <;> rfl }

/-- Embedding an `(α ⊕ Lit Φ, S)`-expression (Boolean normal form) into `KATExp α Φ S`. -/
def kaToKAT {α Φ S : Type*} : KAExp (α ⊕ Lit Φ) S → KATExp α Φ S
  | .char (.inl a) => .act a
  | .char (.inr (.pos p)) => .test (.atom p)
  | .char (.inr (.neg p)) => .test (.compl (.atom p))
  | .sact e s => .sact (kaToKAT e) s
  | .add e f => .add (kaToKAT e) (kaToKAT f)
  | .mul e f => .mul (kaToKAT e) (kaToKAT f)
  | .star e => .star (kaToKAT e)
  | .zero => .test .zero
  | .one => .test .one

/-- Converting a `Φ`-test into negation normal form (polarity `true` means negated). -/
def testToBNF {α Φ S : Type*} : Bool → TestExp Φ → KAExp (α ⊕ Lit Φ) S
  | false, .atom p => .char (.inr (.pos p))
  | true, .atom p => .char (.inr (.neg p))
  | neg, .compl b => testToBNF (!neg) b
  | false, .add b c => .add (testToBNF false b) (testToBNF false c)
  | true, .add b c => .mul (testToBNF true b) (testToBNF true c)
  | false, .mul b c => .mul (testToBNF false b) (testToBNF false c)
  | true, .mul b c => .add (testToBNF true b) (testToBNF true c)
  | false, .zero => .zero
  | true, .zero => .one
  | false, .one => .one
  | true, .one => .zero

/-- Converting any `(α, Φ, S)`-expression into Boolean normal form (`main.tex:293`). -/
def katToBNF {α Φ S : Type*} : KATExp α Φ S → KAExp (α ⊕ Lit Φ) S
  | .act a => .char (.inl a)
  | .test b => testToBNF false b
  | .sact e s => .sact (katToBNF e) s
  | .add e f => .add (katToBNF e) (katToBNF f)
  | .mul e f => .mul (katToBNF e) (katToBNF f)
  | .star e => .star (katToBNF e)

@[simp] theorem katToBNF_act {α Φ S : Type*} (a : α) :
    katToBNF (KATExp.act a : KATExp α Φ S) = .char (.inl a) := by rfl

@[simp] theorem katToBNF_star {α Φ S : Type*} (e : KATExp α Φ S) :
    katToBNF (.star e) = .star (katToBNF e) := by rfl

/-- Evaluating `kaToKAT e` in a `KAT(S)`-model equals evaluating `e` as a `KA(S)`-expression on
the extended alphabet `α ⊕ Lit Φ`. -/
theorem evalKAT_kaToKAT {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (e : KAExp (α ⊕ Lit Φ) S) :
    evalKAT hA hP (kaToKAT e) =
      evalKA (fun x : α ⊕ Lit Φ ↦ match x with
        | .inl a => hA a
        | .inr (.pos p) => hP p
        | .inr (.neg p) => KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) e := by
  induction e with
  | char c => cases c with
    | inl a => rfl
    | inr l => cases l <;> rfl
  | sact e s ih => simp only [kaToKAT, evalKAT_sact, evalKA_sact, ih]
  | add e f ihe ihf => simp only [kaToKAT, evalKAT_add, evalKA_add, ihe, ihf]
  | mul e f ihe ihf => simp only [kaToKAT, evalKAT_mul, evalKA_mul, ihe, ihf]
  | star e ih => simp only [kaToKAT, evalKAT_star, evalKA_star, ih]
  | zero => rfl
  | one => rfl

/-- `testToBNF` preserves `KAT(S)`-semantics for both polarities. -/
theorem evalKAT_kaToKAT_testToBNF {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X)
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (b : TestExp Φ) :
    evalKAT hA hP (kaToKAT (testToBNF false b : KAExp (α ⊕ Lit Φ) S)) = evalTest S hP b ∧
    evalKAT hA hP (kaToKAT (testToBNF true b : KAExp (α ⊕ Lit Φ) S)) =
      KleeneSAlgebraWithTests.testCompl (S := S) (evalTest S hP b) := by
  induction b with
  | atom p => exact ⟨rfl, rfl⟩
  | compl b ih =>
    refine ⟨ih.2, ?_⟩
    change evalKAT hA hP (kaToKAT (testToBNF false b : KAExp (α ⊕ Lit Φ) S)) = _
    rw [ih.1, evalTest_compl, test_compl_compl (S := S) (isTest_evalTest S hhP b)]
  | add b c ihb ihc =>
    refine ⟨?_, ?_⟩
    · simp only [testToBNF, kaToKAT, evalKAT_add, ihb.1, ihc.1, evalTest_add]
    · simp only [testToBNF, kaToKAT, evalKAT_mul, ihb.2, ihc.2, evalTest_add]
      exact (test_compl_add_eq (S := S) (isTest_evalTest S hhP b)
        (isTest_evalTest S hhP c)).symm
  | mul b c ihb ihc =>
    refine ⟨?_, ?_⟩
    · simp only [testToBNF, kaToKAT, evalKAT_mul, ihb.1, ihc.1, evalTest_mul]
    · simp only [testToBNF, kaToKAT, evalKAT_add, ihb.2, ihc.2, evalTest_mul]
      exact (test_compl_mul_eq (S := S) (isTest_evalTest S hhP b)
        (isTest_evalTest S hhP c)).symm
  | zero =>
    exact ⟨rfl, (test_compl_zero (S := S) (X := X)).symm⟩
  | one =>
    exact ⟨rfl, (test_compl_one (S := S) (X := X)).symm⟩

/-- Every `(α, Φ, S)`-expression is `KAT(S)`-equivalent to its Boolean normal form
(`main.tex:293`). -/
theorem evalKAT_kaToKAT_katToBNF {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X)
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p))
    (e : KATExp α Φ S) :
    evalKAT hA hP (kaToKAT (katToBNF e)) = evalKAT hA hP e := by
  induction e with
  | act a => rfl
  | test b => exact (evalKAT_kaToKAT_testToBNF hA hP hhP b).1
  | sact e s ih => simp only [katToBNF, kaToKAT, evalKAT_sact, ih]
  | add e f ihe ihf => simp only [katToBNF, kaToKAT, evalKAT_add, ihe, ihf]
  | mul e f ihe ihf => simp only [katToBNF, kaToKAT, evalKAT_mul, ihe, ihf]
  | star e ih => simp only [katToBNF, kaToKAT, evalKAT_star, ih]

/-! ### Weighted Programs Examples (`main.tex:201-221`) -/

/-- `skip` command (`1`) in weighted KAT (`main.tex:201`). -/
def wpSkip {α Φ S : Type*} : KATExp α Φ S := .test .one

/-- `if b then e else f` (`b·e + b̄·f`) in weighted KAT (`main.tex:201`). -/
def wpIte {α Φ S : Type*} (b : TestExp Φ) (e f : KATExp α Φ S) : KATExp α Φ S :=
  .add (.mul (.test b) e) (.mul (.test (.compl b)) f)

/-- `while b do e` (`(b·e)∗·b̄`) in weighted KAT (`main.tex:201`). -/
def wpWhile {α Φ S : Type*} (b : TestExp Φ) (e : KATExp α Φ S) : KATExp α Φ S :=
  .mul (.star (.mul (.test b) e)) (.test (.compl b))

/-- Ski Rental Problem expression `(p · (a ⊙ c₁ + (a ⊙ s) · b))∗ · p̄` (`main.tex:216`). -/
def skiRentalExp {α Φ S : Type*} (p : Φ) (a b : α) (dayCost buyCost : S) : KATExp α Φ S :=
  wpWhile (.atom p) (.add (.sact (.act a) dayCost) (.mul (.sact (.act a) buyCost) (.act b)))

/-- Probabilistic choice expression `(e ⊙ s) + (f ⊙ t)` (`main.tex:220`). -/
def probChoiceExp {α S : Type*} (e f : KAExp α S) (s t : S) : KAExp α S :=
  .add (.sact e s) (.sact f t)

theorem evalKAT_wpSkip {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) :
    evalKAT hA hP (wpSkip : KATExp α Φ S) = 1 := by rfl

theorem evalKAT_wpIte {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X)
    (b : TestExp Φ) (e f : KATExp α Φ S) :
    evalKAT hA hP (wpIte b e f) =
      evalTest S hP b * evalKAT hA hP e +
        KleeneSAlgebraWithTests.testCompl (S := S) (evalTest S hP b) * evalKAT hA hP f := by rfl

theorem evalKAT_wpWhile {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X)
    (b : TestExp Φ) (e : KATExp α Φ S) :
    evalKAT hA hP (wpWhile b e) =
      (evalTest S hP b * evalKAT hA hP e)∗ *
        KleeneSAlgebraWithTests.testCompl (S := S) (evalTest S hP b) := by rfl

theorem evalKAT_skiRentalExp {α Φ S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X)
    (p : Φ) (a b : α) (dayCost buyCost : S) :
    evalKAT hA hP (skiRentalExp p a b dayCost buyCost) =
      (hP p * (hA a ⊙ dayCost + (hA a ⊙ buyCost) * hA b))∗ *
        KleeneSAlgebraWithTests.testCompl (S := S) (hP p) := by rfl

theorem evalKA_probChoiceExp {α S X : Type*} [CopoSemiring S] [Fintype S]
    [KleeneSAlgebra S X] (h : α → X) (e f : KAExp α S) (s t : S) :
    evalKA h (probChoiceExp e f s t) = evalKA h e ⊙ s + evalKA h f ⊙ t := by rfl

end Papers.arxiv_2407_07570
