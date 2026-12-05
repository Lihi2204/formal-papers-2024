module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2407_17692.CyclicFreeMagma

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Substitution Product, Divisibility, and Unique Factorization in the Cyclic Free Magma

This module formalizes the substitution product, external right magma action, left divisibility,
equidivisibility, prime (irreducible) elements, and unique factorization on `FreeAddMagma Unit`
in Section 3 of Carles Cardó, *Arithmetic and
$k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.instMulUnit`, `FreeAddMagma.mul_def`,
  `Papers.arxiv_2407_17692.FreeAddMagma.instLeftDistribClassUnit`,
  `Papers.arxiv_2407_17692.FreeAddMagma.instCancelMonoidUnit`,
  `FreeAddMagma.existsUnique_mul_op`, `FreeAddMagma.length_mul`, `FreeAddMagma.length_pow`,
  `FreeAddMagma.mul_le_mul_left`, `FreeAddMagma.mul_lt_mul_left`, `FreeAddMagma.le_mul_right`
- `Papers.arxiv_2407_17692.AddMagma.rightAct`, `AddMagma.existsUnique_rightAct`,
  `AddMagma.rightAct_mul`, `AddMagma.rightAct_eq_mul`
- `FreeAddMagma.dvd_iff_exists_mul`, `FreeAddMagma.mul_eq_one`, `FreeAddMagma.isUnit_iff`,
  `FreeAddMagma.dvd_one_iff`, `FreeAddMagma.length_dvd_length_of_dvd`,
  `FreeAddMagma.length_le_of_dvd`, `FreeAddMagma.dvd_antisymm`
- `Papers.arxiv_2407_17692.FreeAddMagma.equidivisible`,
  `FreeAddMagma.irreducible_iff`, `FreeAddMagma.irreducible_iff_dvd`,
  `FreeAddMagma.not_irreducible_one`, `FreeAddMagma.irreducible_of_prime_length`,
  `Papers.arxiv_2407_17692.FreeAddMagma.freeMonoidIrreducibleEquiv`,
  `FreeAddMagma.existsUnique_irreducible_prod`

## Source correspondence

- `\label{TheArithmetic}`, `\label{DefProduct}`: `FreeAddMagma.instMulUnit`,
  `FreeAddMagma.instLeftDistribClassUnit`, `FreeAddMagma.instCancelMonoidUnit`,
  `FreeAddMagma.existsUnique_mul_op`, `AddMagma.rightAct`, `FreeAddMagma.equidivisible`,
  `FreeAddMagma.irreducible_iff_dvd`, `FreeAddMagma.freeMonoidIrreducibleEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 1: Substitution product, monotonicity, and external magma action -/

namespace FreeAddMagma
open _root_.FreeAddMagma

section SubstitutionProduct

/-- Substitution product on the cyclic free magma `FreeAddMagma Unit`, substituting `x` for every
leaf `1` in `y`. -/
scoped instance instMulUnit : Mul (FreeAddMagma Unit) where
  mul x y := lift (fun _ : Unit ↦ x) y

theorem mul_def (x y : FreeAddMagma Unit) : x * y = lift (fun _ : Unit ↦ x) y := rfl

/-- Left distributivity `x * (y + z) = x * y + x * z` of the substitution product over magma
addition on `FreeAddMagma Unit`. -/
scoped instance instLeftDistribClassUnit : LeftDistribClass (FreeAddMagma Unit) where
  left_distrib x y z := map_add (lift (fun _ : Unit ↦ x)) y z

private theorem mul_one_aux (x : FreeAddMagma Unit) : x * 1 = x := rfl

private theorem one_mul_aux (x : FreeAddMagma Unit) : 1 * x = x := by
  induction x with
  | ih1 _ => rfl
  | ih2 y z ihy ihz => rw [mul_add, ihy, ihz]

private theorem mul_assoc_aux (x y z : FreeAddMagma Unit) : x * y * z = x * (y * z) := by
  induction z with
  | ih1 _ => rfl
  | ih2 z₁ z₂ ih₁ ih₂ => rw [mul_add, mul_add, mul_add, ih₁, ih₂]

/-- Length is multiplicative with respect to the substitution product on `FreeAddMagma Unit`. -/
@[simp, grind =]
theorem length_mul (x y : FreeAddMagma Unit) : (x * y).length = x.length * y.length := by
  induction y with
  | ih1 _ =>
    change x.length = x.length * 1
    exact (Nat.mul_one x.length).symm
  | ih2 y₁ y₂ ih₁ ih₂ => rw [mul_add, length_add, length_add, ih₁, ih₂, Nat.mul_add]

private theorem mul_right_cancel_aux (a b c : FreeAddMagma Unit) (h : b * a = c * a) : b = c := by
  induction a with
  | ih1 _ => exact h
  | ih2 a₁ a₂ ih₁ _ =>
    rw [mul_add, mul_add, add_inj] at h
    exact ih₁ h.1

private theorem mul_left_cancel_aux (a b c : FreeAddMagma Unit) (h : a * b = a * c) : b = c := by
  induction b generalizing c with
  | ih1 _ =>
    rw [of_unit_eq_one, mul_one_aux] at h
    have hlen : a.length * 1 = a.length * c.length := by
      rw [Nat.mul_one, ← length_mul, ← h]
    have hc : c.length = 1 := Nat.eq_of_mul_eq_mul_left (length_pos a) hlen.symm
    exact (length_eq_one_iff.mp hc).symm
  | ih2 b₁ b₂ ih₁ ih₂ =>
    rcases eq_one_or_exists_add c with rfl | ⟨c₁, c₂, rfl⟩
    · have hlen := congrArg length h
      have ha := length_pos a
      have hb₁ := length_pos b₁
      have hb₂ := length_pos b₂
      simp only [length_mul, length_add, length_one, Nat.mul_one] at hlen
      have hgt : a.length * 1 < a.length * (b₁.length + b₂.length) :=
        Nat.mul_lt_mul_of_pos_left (by omega) ha
      omega
    · rw [mul_add, mul_add, add_inj] at h
      rw [ih₁ c₁ h.1, ih₂ c₂ h.2]

/-- The cyclic free magma `FreeAddMagma Unit` forms a cancellative monoid under the substitution
product with identity `1`. -/
scoped instance instCancelMonoidUnit : CancelMonoid (FreeAddMagma Unit) where
  mul_assoc := by exact mul_assoc_aux
  one_mul := by exact one_mul_aux
  mul_one := by exact mul_one_aux
  mul_left_cancel a _ _ := by exact mul_left_cancel_aux a _ _
  mul_right_cancel a _ _ := by exact mul_right_cancel_aux a _ _

/-- Any binary operation on `FreeAddMagma Unit` satisfying `op x 1 = x` and left distributivity
`op x (y + z) = op x y + op x z` coincides with `(· * ·)`. -/
theorem eq_mul_of_map_one_of_left_distrib
    {op : FreeAddMagma Unit → FreeAddMagma Unit → FreeAddMagma Unit}
    (hone : ∀ x, op x 1 = x)
    (hadd : ∀ x y z, op x (y + z) = op x y + op x z) :
    op = (· * ·) := by
  funext x y
  induction y with
  | ih1 _ =>
    change op x 1 = x * 1
    rw [hone, mul_one]
  | ih2 y₁ y₂ ih₁ ih₂ => rw [hadd, ih₁, ih₂, mul_add]

/-- The substitution product is the unique binary operation on `FreeAddMagma Unit` having `1` as
two-sided identity and distributing on the left over addition. -/
theorem existsUnique_mul_op :
    ∃! op : FreeAddMagma Unit → FreeAddMagma Unit → FreeAddMagma Unit,
      (∀ x, op x 1 = x ∧ op 1 x = x) ∧ ∀ x y z, op x (y + z) = op x y + op x z :=
  ⟨(· * ·), ⟨fun x ↦ ⟨mul_one x, one_mul x⟩, mul_add⟩,
    fun _ ⟨h1, hadd⟩ ↦ eq_mul_of_map_one_of_left_distrib (fun x ↦ (h1 x).1) hadd⟩

/-- Multiplication on `FreeAddMagma Unit` is not right-distributive over addition:
`(1 + two) * two ≠ 1 * two + two * two`. -/
theorem not_rightDistribClassUnit : ¬ RightDistribClass (FreeAddMagma Unit) := by
  intro hR
  have heq : (1 + two) * two = 1 * two + two * two := right_distrib 1 two two
  rw [two_def, mul_add, mul_one, one_mul, mul_add, mul_one, add_inj] at heq
  have hlen := congrArg length heq.1
  simp only [length_add, length_one] at hlen
  omega

/-- Multiplication on `FreeAddMagma Unit` is non-commutative:
`two * rightComb 3 ≠ rightComb 3 * two`. -/
theorem not_mul_comm : ¬ ∀ x y : FreeAddMagma Unit, x * y = y * x := by
  intro hcomm
  have heq : two * rightComb 3 = rightComb 3 * two := hcomm two (rightComb 3)
  have h1 : two * rightComb 3 = two + (two + two) := by
    change two * (1 + (1 + 1)) = two + (two + two)
    rw [mul_add, mul_add, mul_one]
  have h2 : rightComb 3 * two = rightComb 3 + rightComb 3 := by
    rw [two_def, mul_add, mul_one]
  rw [h1, h2, add_inj] at heq
  have hlen := congrArg length heq.1
  rw [length_two, length_rightComb (by omega)] at hlen
  omega

/-- Concrete tree substitution check $2 \cdot 3_+ = 2 + (2 + 2)$. -/
theorem two_mul_rightComb_three : two * rightComb 3 = two + (two + two) := by
  change two * (1 + (1 + 1)) = two + (two + two)
  rw [mul_add, mul_add, mul_one]

/-- Monoid powers of `two` coincide with the full symmetric binary trees `dyadicTree k`. -/
@[simp, grind =]
theorem two_pow_eq_dyadicTree (k : ℕ) : (two : FreeAddMagma Unit) ^ k = dyadicTree k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, two_def, mul_add, mul_one, dyadicTree_succ]

@[simp, grind =]
theorem length_pow (x : FreeAddMagma Unit) (k : ℕ) : (x ^ k).length = x.length ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, length_mul, ih, Nat.pow_succ]

private theorem immChild_mul_left {z z' : FreeAddMagma Unit} (h : ImmChild z z')
    (a : FreeAddMagma Unit) : ImmChild (a * z) (a * z') := by
  rcases h with ⟨x, y, rfl, rfl | rfl⟩
  · rw [mul_add]
    exact immChild_add_left (a * z') (a * y)
  · rw [mul_add]
    exact immChild_add_right (a * x) (a * z')

/-- Left multiplication on `FreeAddMagma Unit` is monotone with respect to the subtree order. -/
theorem mul_le_mul_left {x y : FreeAddMagma Unit} (h : x ≤ y) (a : FreeAddMagma Unit) :
    a * x ≤ a * y := by
  rw [le_iff_reflTransGen_immChild] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (immChild_mul_left hbc a)

/-- Left multiplication on `FreeAddMagma Unit` is strictly monotone with respect to `<`. -/
theorem mul_lt_mul_left {x y : FreeAddMagma Unit} (h : x < y) (a : FreeAddMagma Unit) :
    a * x < a * y :=
  lt_of_le_of_ne (mul_le_mul_left h.le a) fun heq ↦ h.ne (mul_left_cancel heq)

/-- Every element `x` is a subtree of `x * y`. -/
theorem le_mul_right (x y : FreeAddMagma Unit) : x ≤ x * y := by
  simpa only [mul_one] using mul_le_mul_left (one_le y) x

end SubstitutionProduct

end FreeAddMagma

namespace AddMagma

section RightAction

/-- External right action `x ∘ a` of `FreeAddMagma Unit` on any additive magma `M`, substituting
`x` into every leaf of `a`. -/
def rightAct {M : Type*} [Add M] (x : M) (a : FreeAddMagma Unit) : M :=
  FreeAddMagma.lift (fun _ : Unit ↦ x) a

theorem rightAct_def {M : Type*} [Add M] (x : M) (a : FreeAddMagma Unit) :
    rightAct x a = FreeAddMagma.lift (fun _ : Unit ↦ x) a := rfl

@[simp, grind =]
theorem rightAct_one {M : Type*} [Add M] (x : M) : rightAct x 1 = x := rfl

@[simp, grind =]
theorem rightAct_add {M : Type*} [Add M] (x : M) (a b : FreeAddMagma Unit) :
    rightAct x (a + b) = rightAct x a + rightAct x b :=
  map_add (FreeAddMagma.lift (fun _ : Unit ↦ x)) a b

/-- Uniqueness of the external action of `FreeAddMagma Unit` on an additive magma `M`: any
operation `act : M → FreeAddMagma Unit → M` satisfying `act x 1 = x` and
`act x (a + b) = act x a + act x b` equals `AddMagma.rightAct`. -/
theorem eq_rightAct_of_map_one_of_map_add {M : Type*} [Add M]
    {act : M → FreeAddMagma Unit → M}
    (hone : ∀ x, act x 1 = x)
    (hadd : ∀ x a b, act x (a + b) = act x a + act x b) :
    act = rightAct := by
  funext x a
  induction a with
  | ih1 _ => exact hone x
  | ih2 a₁ a₂ ih₁ ih₂ => rw [hadd, ih₁, ih₂, rightAct_add]

/-- Existence and uniqueness of the external right action of `FreeAddMagma Unit` on an additive
magma `M`. -/
theorem existsUnique_rightAct (M : Type*) [Add M] :
    ∃! act : M → FreeAddMagma Unit → M,
      (∀ x, act x 1 = x) ∧ ∀ x a b, act x (a + b) = act x a + act x b :=
  ⟨rightAct, ⟨rightAct_one, rightAct_add⟩,
    fun _ ⟨hone, hadd⟩ ↦ eq_rightAct_of_map_one_of_map_add hone hadd⟩

/-- Module-like associativity `rightAct x (a * b) = rightAct (rightAct x a) b` of the external
action of `FreeAddMagma Unit` on any additive magma `M`. -/
theorem rightAct_mul {M : Type*} [Add M] (x : M) (a b : FreeAddMagma Unit) :
    rightAct x (a * b) = rightAct (rightAct x a) b := by
  induction b with
  | ih1 _ => rw [FreeAddMagma.of_unit_eq_one, mul_one, rightAct_one]
  | ih2 b₁ b₂ ih₁ ih₂ => rw [mul_add, rightAct_add, rightAct_add, ih₁, ih₂]

@[simp]
theorem rightAct_eq_mul (x a : FreeAddMagma Unit) : rightAct x a = x * a := rfl

end RightAction

end AddMagma

/-! ### Part 2: Divisibility, equidivisibility, primes, and unique factorization -/

namespace FreeAddMagma
open _root_.FreeAddMagma

section DivisibilityAndFactorization

/-- Semigroup divisibility `a ∣ x` on `FreeAddMagma Unit` is left divisibility `∃ y, x = a * y`. -/
theorem dvd_iff_exists_mul {a x : FreeAddMagma Unit} : a ∣ x ↔ ∃ y, x = a * y := Iff.rfl

/-- `1` is the unique multiplicative unit of `FreeAddMagma Unit`. -/
scoped instance instUniqueUnitsUnit : Unique (FreeAddMagma Unit)ˣ where
  default := 1
  uniq u := Units.ext <| by
    have hlen : u.val.length * u.inv.length = 1 := by
      rw [← length_mul, u.val_inv, length_one]
    have hle : u.val.length ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨u.inv.length, hlen.symm⟩
    have hpos := length_pos u.val
    exact length_eq_one_iff.mp (by omega)

/-- A product in `FreeAddMagma Unit` equals `1` if and only if both factors equal `1`. -/
theorem mul_eq_one {x y : FreeAddMagma Unit} : x * y = 1 ↔ x = 1 ∧ y = 1 :=
  _root_.mul_eq_one

/-- An element of `FreeAddMagma Unit` is a multiplicative unit if and only if it equals `1`. -/
theorem isUnit_iff {x : FreeAddMagma Unit} : IsUnit x ↔ x = 1 :=
  isUnit_iff_eq_one

@[simp, grind =]
theorem dvd_one_iff {x : FreeAddMagma Unit} : x ∣ 1 ↔ x = 1 :=
  ⟨fun ⟨_, hy⟩ ↦ (mul_eq_one.mp hy.symm).1, fun hx ↦ hx ▸ dvd_rfl⟩

/-- Left divisibility in `FreeAddMagma Unit` implies divisibility of lengths in `ℕ`. -/
theorem length_dvd_length_of_dvd {a x : FreeAddMagma Unit} (h : a ∣ x) :
    a.length ∣ x.length := by
  rcases h with ⟨y, rfl⟩
  exact ⟨y.length, length_mul a y⟩

/-- Left divisibility in `FreeAddMagma Unit` implies inequality of lengths. -/
theorem length_le_of_dvd {a x : FreeAddMagma Unit} (h : a ∣ x) : a.length ≤ x.length :=
  Nat.le_of_dvd (length_pos x) (length_dvd_length_of_dvd h)

/-- Left divisibility on `FreeAddMagma Unit` is antisymmetric. -/
theorem dvd_antisymm {a b : FreeAddMagma Unit} (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  rcases hab with ⟨u, rfl⟩
  rcases hba with ⟨v, hv⟩
  have huv : u * v = 1 := mul_left_cancel (a := a) (by rw [← mul_assoc, ← hv, mul_one])
  rw [(mul_eq_one.mp huv).1, mul_one]

/-- Equidivisibility of the substitution product on `FreeAddMagma Unit`: if `a * b = c * d`, then
either `c = a * u` and `b = u * d` for some `u`, or `a = c * v` and `d = v * b` for some `v`. -/
theorem equidivisible {a b c d : FreeAddMagma Unit} (h : a * b = c * d) :
    (∃ u, c = a * u ∧ b = u * d) ∨ ∃ v, a = c * v ∧ d = v * b := by
  induction b generalizing d with
  | ih1 _ =>
    change a * 1 = c * d at h
    rw [mul_one] at h
    exact Or.inr ⟨d, h, (mul_one d).symm⟩
  | ih2 b₁ b₂ ih₁ _ =>
    rcases eq_one_or_exists_add d with rfl | ⟨d₁, d₂, rfl⟩
    · rw [mul_one] at h
      exact Or.inl ⟨b₁ + b₂, h.symm, (mul_one _).symm⟩
    · rw [mul_add, mul_add, add_inj] at h
      rcases ih₁ h.1 with ⟨u, rfl, hb₁⟩ | ⟨v, rfl, hd₁⟩
      · have hb₂ : b₂ = u * d₂ := mul_left_cancel (a := a) (by rw [← mul_assoc, h.2])
        exact Or.inl ⟨u, rfl, by rw [hb₁, hb₂, ← mul_add]⟩
      · have hd₂ : v * b₂ = d₂ := mul_left_cancel (a := c) (by rw [← mul_assoc, h.2])
        exact Or.inr ⟨v, rfl, by rw [hd₁, ← hd₂, ← mul_add]⟩

/-- If `a * b = c * d` in `FreeAddMagma Unit`, then one of `a` and `c` left-divides the other. -/
theorem dvd_or_dvd_of_mul_eq_mul {a b c d : FreeAddMagma Unit} (h : a * b = c * d) :
    a ∣ c ∨ c ∣ a := by
  rcases equidivisible h with ⟨u, rfl, _⟩ | ⟨v, rfl, _⟩
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inr ⟨v, rfl⟩

/-- Factorization characterization of irreducible (prime) elements in `FreeAddMagma Unit`: `p` is
irreducible if and only if `p ≠ 1` and every factorization `p = a * b` has `a = 1` or `b = 1`. -/
theorem irreducible_iff {p : FreeAddMagma Unit} :
    Irreducible p ↔ p ≠ 1 ∧ ∀ a b : FreeAddMagma Unit, p = a * b → a = 1 ∨ b = 1 := by
  rw [_root_.irreducible_iff]
  simp only [isUnit_iff_eq_one]

/-- Divisor characterization of irreducible (prime) elements in `FreeAddMagma Unit`: `p` is
irreducible if and only if `p ≠ 1` and its only left divisors are `1` and `p`. -/
theorem irreducible_iff_dvd {p : FreeAddMagma Unit} :
    Irreducible p ↔ p ≠ 1 ∧ ∀ a : FreeAddMagma Unit, a ∣ p → a = 1 ∨ a = p := by
  rw [irreducible_iff]
  refine ⟨fun ⟨hp1, hfac⟩ ↦ ⟨hp1, fun a ⟨b, hab⟩ ↦ ?_⟩,
    fun ⟨hp1, hdvd⟩ ↦ ⟨hp1, fun a b hab ↦ ?_⟩⟩
  · exact (hfac a b hab).imp id fun hb ↦ by rw [hab, hb, mul_one]
  · refine (hdvd a ⟨b, hab⟩).imp id fun hap ↦ ?_
    exact (mul_left_cancel (a := a) (by rw [mul_one, ← hab, hap])).symm

/-- `1` is not an irreducible (prime) element of `FreeAddMagma Unit`. -/
theorem not_irreducible_one : ¬ Irreducible (1 : FreeAddMagma Unit) :=
  _root_.not_irreducible_one

/-- Every element of `FreeAddMagma Unit` of prime length is irreducible. -/
theorem irreducible_of_prime_length {x : FreeAddMagma Unit} (hp : Nat.Prime x.length) :
    Irreducible x := by
  rw [irreducible_iff]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rintro rfl
    exact Nat.not_prime_one hp
  · have hlen : x.length = a.length * b.length := by rw [hab, length_mul]
    rcases hp.eq_one_or_self_of_dvd a.length ⟨b.length, hlen⟩ with ha1 | hax
    · exact Or.inl (length_eq_one_iff.mp ha1)
    · rw [hax] at hlen
      have hlen' : x.length * b.length = x.length * 1 := by rw [Nat.mul_one, ← hlen]
      exact Or.inr (length_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left hp.pos hlen'))

/-- The element `two = 1 + 1` is irreducible in `FreeAddMagma Unit`. -/
theorem irreducible_two : Irreducible (two : FreeAddMagma Unit) :=
  irreducible_of_prime_length Nat.prime_two

/-- For every prime natural number `p`, the left-comb tree `leftComb p` is irreducible. -/
theorem irreducible_leftComb_of_prime {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (leftComb p) :=
  irreducible_of_prime_length (by rwa [length_leftComb hp.one_lt.le])

/-- For every prime natural number `p`, the right-comb tree `rightComb p` is irreducible. -/
theorem irreducible_rightComb_of_prime {p : ℕ} (hp : Nat.Prime p) :
    Irreducible (rightComb p) :=
  irreducible_of_prime_length (by rwa [length_rightComb hp.one_lt.le])

/-- There are infinitely many irreducible (prime) elements in `FreeAddMagma Unit`. -/
theorem infinite_setOf_irreducible : {p : FreeAddMagma Unit | Irreducible p}.Infinite := by
  intro hfin
  classical
  let S : Finset ℕ := hfin.toFinset.image length
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hmem : leftComb p ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (irreducible_leftComb_of_prime hp_prime)
  have hplen : p ∈ S := by
    rw [← length_leftComb hp_prime.one_lt.le]
    exact Finset.mem_image_of_mem length hmem
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hplen
  omega

/-- The subtype `{p : FreeAddMagma Unit // Irreducible p}` of prime elements is infinite. -/
scoped instance instInfiniteSubtypeIrreducibleUnit :
    Infinite {p : FreeAddMagma Unit // Irreducible p} :=
  Set.infinite_coe_iff.mpr infinite_setOf_irreducible

/-- Head-prime cancellation: if `p` and `q` are irreducible elements of `FreeAddMagma Unit` and
`p * x = q * y`, then `p = q` and `x = y`. -/
theorem eq_and_eq_of_irreducible_mul_eq_mul {p q x y : FreeAddMagma Unit}
    (hp : Irreducible p) (hq : Irreducible q) (h : p * x = q * y) :
    p = q ∧ x = y := by
  rcases equidivisible h with ⟨u, hq_eq, hx_eq⟩ | ⟨v, hp_eq, hy_eq⟩
  · rcases (irreducible_iff.mp hq).2 p u hq_eq with rfl | rfl
    · exact (hp.ne_one rfl).elim
    · rw [mul_one] at hq_eq
      rw [one_mul] at hx_eq
      exact ⟨hq_eq.symm, hx_eq⟩
  · rcases (irreducible_iff.mp hp).2 q v hp_eq with rfl | rfl
    · exact (hq.ne_one rfl).elim
    · rw [mul_one] at hp_eq
      rw [one_mul] at hy_eq
      exact ⟨hp_eq, hy_eq.symm⟩

private theorem lift_irreducible_surjective :
    Function.Surjective
      (FreeMonoid.lift (Subtype.val : {p : FreeAddMagma Unit // Irreducible p} →
        FreeAddMagma Unit)) := by
  let φ := FreeMonoid.lift
    (Subtype.val : {p : FreeAddMagma Unit // Irreducible p} → FreeAddMagma Unit)
  suffices ∀ n (x : FreeAddMagma Unit), x.length = n → ∃ w, φ w = x from
    fun x ↦ this x.length x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn
    by_cases hx1 : x = 1
    · exact ⟨1, hx1 ▸ map_one φ⟩
    · by_cases hxirr : Irreducible x
      · exact ⟨FreeMonoid.of ⟨x, hxirr⟩, rfl⟩
      · rw [irreducible_iff] at hxirr
        push Not at hxirr
        obtain ⟨a, b, rfl, ha1, hb1⟩ := hxirr hx1
        have ha_len : 2 ≤ a.length := ne_one_iff_two_le_length.mp ha1
        have hb_len : 2 ≤ b.length := ne_one_iff_two_le_length.mp hb1
        have ha_lt : a.length < n := by
          have : a.length * 1 < a.length * b.length :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          rw [length_mul] at hxn
          omega
        have hb_lt : b.length < n := by
          have : 1 * b.length < a.length * b.length :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          rw [length_mul] at hxn
          omega
        obtain ⟨w₁, hw₁⟩ := ih a.length ha_lt a rfl
        obtain ⟨w₂, hw₂⟩ := ih b.length hb_lt b rfl
        exact ⟨w₁ * w₂, by rw [map_mul, hw₁, hw₂]⟩

private theorem lift_irreducible_injective :
    Function.Injective
      (FreeMonoid.lift (Subtype.val : {p : FreeAddMagma Unit // Irreducible p} →
        FreeAddMagma Unit)) := by
  intro w₁ w₂
  induction w₁ using FreeMonoid.inductionOn' generalizing w₂ with
  | one =>
    refine FreeMonoid.mulCasesOn w₂ (fun _ ↦ rfl) fun q w₂' h ↦ ?_
    simp only [map_one, map_mul, FreeMonoid.lift_eval_of] at h
    exact (q.2.ne_one (mul_eq_one.mp h.symm).1).elim
  | of_mul p w₁' ih =>
    refine FreeMonoid.mulCasesOn w₂ (fun h ↦ ?_) fun q w₂' h ↦ ?_
    · simp only [map_one, map_mul, FreeMonoid.lift_eval_of] at h
      exact (p.2.ne_one (mul_eq_one.mp h).1).elim
    · simp only [map_mul, FreeMonoid.lift_eval_of] at h
      obtain ⟨hpq, hw⟩ := eq_and_eq_of_irreducible_mul_eq_mul p.2 q.2 h
      rw [Subtype.ext hpq, ih hw]

/-- Canonical multiplicative isomorphism between the free monoid on irreducible elements
`FreeMonoid {p // Irreducible p}` and `(FreeAddMagma Unit, *)`, expressing unique prime
factorization $(\mathbb{M}; \cdot) \cong (\mathscr{P}^*; \cdot)$. -/
noncomputable def freeMonoidIrreducibleEquiv :
    FreeMonoid {p : FreeAddMagma Unit // Irreducible p} ≃* FreeAddMagma Unit :=
  MulEquiv.ofBijective (FreeMonoid.lift Subtype.val)
    (by exact ⟨lift_irreducible_injective, lift_irreducible_surjective⟩)

theorem freeMonoidIrreducibleEquiv_apply
    (w : FreeMonoid {p : FreeAddMagma Unit // Irreducible p}) :
    freeMonoidIrreducibleEquiv w = FreeMonoid.lift Subtype.val w := rfl

@[simp]
theorem freeMonoidIrreducibleEquiv_of (p : {p : FreeAddMagma Unit // Irreducible p}) :
    freeMonoidIrreducibleEquiv (FreeMonoid.of p) = p.1 := rfl

@[simp]
theorem freeMonoidIrreducibleEquiv_ofList
    (l : List {p : FreeAddMagma Unit // Irreducible p}) :
    freeMonoidIrreducibleEquiv (FreeMonoid.ofList l) = (l.map Subtype.val).prod :=
  FreeMonoid.lift_ofList Subtype.val l

@[simp]
theorem freeMonoidIrreducibleEquiv_symm_coe (p : {p : FreeAddMagma Unit // Irreducible p}) :
    freeMonoidIrreducibleEquiv.symm p.1 = FreeMonoid.of p :=
  freeMonoidIrreducibleEquiv.injective (by simp)

/-- Unique prime factorization in `FreeAddMagma Unit`: every element `x` is the product of a
unique list of irreducible elements. -/
theorem existsUnique_irreducible_prod (x : FreeAddMagma Unit) :
    ∃! l : List {p : FreeAddMagma Unit // Irreducible p}, (l.map Subtype.val).prod = x := by
  refine ⟨(freeMonoidIrreducibleEquiv.symm x).toList, ?_, fun l hl ↦ ?_⟩
  · change ((freeMonoidIrreducibleEquiv.symm x).toList.map Subtype.val).prod = x
    rw [← freeMonoidIrreducibleEquiv_ofList, FreeMonoid.ofList_toList,
      MulEquiv.apply_symm_apply]
  · dsimp only at hl
    have hwl : FreeMonoid.ofList l = freeMonoidIrreducibleEquiv.symm x :=
      (MulEquiv.eq_symm_apply freeMonoidIrreducibleEquiv).mpr
        (by rwa [freeMonoidIrreducibleEquiv_ofList])
    simpa only [FreeMonoid.toList_ofList] using congrArg FreeMonoid.toList hwl

/-- A non-identity element `x ≠ 1` in `FreeAddMagma Unit` is composite (`¬ Irreducible x`) if and
only if `x = p * y` for some irreducible `p` and `y ≠ 1`. -/
theorem not_irreducible_iff_exists_irreducible_mul {x : FreeAddMagma Unit} (hx : x ≠ 1) :
    ¬ Irreducible x ↔
      ∃ p : {p : FreeAddMagma Unit // Irreducible p}, ∃ y : FreeAddMagma Unit,
        y ≠ 1 ∧ x = p.1 * y := by
  refine ⟨fun hcomp ↦ ?_, ?_⟩
  · obtain ⟨l, hl, _⟩ := existsUnique_irreducible_prod x
    match l with
    | [] => exact (hx hl.symm).elim
    | [p] =>
      rw [List.map_singleton, List.prod_singleton] at hl
      exact (hcomp (hl ▸ p.2)).elim
    | p :: q :: rest =>
      refine ⟨p, (q :: rest).map Subtype.val |>.prod, ?_, ?_⟩
      · intro hy1
        have hq1 : q.1 * (rest.map Subtype.val).prod = 1 := by
          simpa only [List.map_cons, List.prod_cons] using hy1
        exact q.2.ne_one (mul_eq_one.mp hq1).1
      · simpa only [List.map_cons, List.prod_cons] using hl.symm
  · rintro ⟨p, y, hy1, rfl⟩ hirr
    rcases (irreducible_iff.mp hirr).2 p.1 y rfl with hp1 | hy1'
    · exact p.2.ne_one hp1
    · exact hy1 hy1'

/-- Every composite element `x ≠ 1` (`¬ Irreducible x`) in `FreeAddMagma Unit` has a unique
irreducible left divisor, and the corresponding cofactor is distinct from `1`. -/
theorem existsUnique_irreducible_mul_of_not_irreducible {x : FreeAddMagma Unit}
    (hx : x ≠ 1) (hcomp : ¬ Irreducible x) :
    ∃! p : {p : FreeAddMagma Unit // Irreducible p},
      ∃ y : FreeAddMagma Unit, y ≠ 1 ∧ x = p.1 * y := by
  obtain ⟨p, y, hy1, hxy⟩ := (not_irreducible_iff_exists_irreducible_mul hx).mp hcomp
  refine ⟨p, ⟨y, hy1, hxy⟩, fun q ⟨z, _, hxz⟩ ↦ ?_⟩
  exact Subtype.ext (eq_and_eq_of_irreducible_mul_eq_mul q.2 p.2 (hxz.symm.trans hxy)).1

/-- Every composite element `x ≠ 1` (`¬ Irreducible x`) in `FreeAddMagma Unit` factors uniquely as
`x = p * y` with `Irreducible p` and `y ≠ 1`. -/
theorem existsUnique_irreducible_prod_of_not_irreducible {x : FreeAddMagma Unit}
    (hx : x ≠ 1) (hcomp : ¬ Irreducible x) :
    ∃! py : {p : FreeAddMagma Unit // Irreducible p} × {y : FreeAddMagma Unit // y ≠ 1},
      x = py.1.1 * py.2.1 := by
  obtain ⟨p, y, hy1, hxy⟩ := (not_irreducible_iff_exists_irreducible_mul hx).mp hcomp
  refine ⟨(p, ⟨y, hy1⟩), hxy, fun ⟨q, z⟩ hqz ↦ ?_⟩
  obtain ⟨hpq, hzy⟩ := eq_and_eq_of_irreducible_mul_eq_mul q.2 p.2 (hqz.symm.trans hxy)
  exact Prod.ext (Subtype.ext hpq) (Subtype.ext hzy)

end DivisibilityAndFactorization


end FreeAddMagma

end Papers.arxiv_2407_17692
