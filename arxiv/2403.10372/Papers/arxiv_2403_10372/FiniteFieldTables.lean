module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10372.Examples

/-!
# Fast Lookup-Table Arithmetic for `GF8` and `GF16`

This module defines enumerated finite-field carrier tables `E8` (isomorphic to `GF8`) and `E16`
(isomorphic to `GF16`) with `O(1)` constructor-dispatch arithmetic (`add`, `mul`, `inv`, `sq`,
`beq`, `blt`), together with kernel-verified field isomorphism lemmas to `GF8` and `GF16`.
These tables enable fast kernel-checked orbit counting in Tables 1 and 2 without `native_decide`.
-/

namespace Papers.arxiv_2403_10372

public section

/-! ### Fast 8-Element Field Table `E8` ($\mathbb{F}_{2^3}$) -/

/-- Enumerated 8-element carrier for $\mathbb{F}_{2^3}$, ordered by 3-bit polynomial index. -/
inductive E8 : Type
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7
  deriving DecidableEq, Repr

/-- Natural-number index of an `E8` element in `{0, ..., 7}`. -/
@[expose] def E8.toNat : E8 → ℕ
  | .e0 => 0 | .e1 => 1 | .e2 => 2 | .e3 => 3
  | .e4 => 4 | .e5 => 5 | .e6 => 6 | .e7 => 7

/-- Canonical list of all `8` elements of `E8`. -/
@[expose] def E8.all : List E8 := [.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7]

/-- Map `E8` to `GF8`. -/
@[expose] def E8.toGF8 : E8 → GF8
  | .e0 => GF8.ofFin 0 | .e1 => GF8.ofFin 1 | .e2 => GF8.ofFin 2 | .e3 => GF8.ofFin 3
  | .e4 => GF8.ofFin 4 | .e5 => GF8.ofFin 5 | .e6 => GF8.ofFin 6 | .e7 => GF8.ofFin 7

/-- Map `GF8` to `E8`. -/
@[expose] def E8.ofGF8 (x : GF8) : E8 :=
  match x.b0, x.b1, x.b2 with
  | false, false, false => .e0 | true, false, false => .e1
  | false, true, false  => .e2 | true, true, false  => .e3
  | false, false, true  => .e4 | true, false, true  => .e5
  | false, true, true   => .e6 | true, true, true   => .e7

/-- Boolean equality on `E8` via constant-time constructor dispatch. -/
@[expose] def E8.beq : E8 → E8 → Bool
  | .e0 => fun
    | .e0 => true | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false
  | .e1 => fun
    | .e0 => false | .e1 => true | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false
  | .e2 => fun
    | .e0 => false | .e1 => false | .e2 => true | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false
  | .e3 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => true | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false
  | .e4 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => true | .e5 => false
    | .e6 => false | .e7 => false
  | .e5 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => true
    | .e6 => false | .e7 => false
  | .e6 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => true | .e7 => false
  | .e7 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => true

/-- Boolean strict order on `E8` via constant-time dispatch. -/
@[expose] def E8.blt : E8 → E8 → Bool
  | .e0 => fun
    | .e0 => false | .e1 => true | .e2 => true | .e3 => true | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true
  | .e1 => fun
    | .e0 => false | .e1 => false | .e2 => true | .e3 => true | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true
  | .e2 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => true | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true
  | .e3 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true
  | .e4 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => true
    | .e6 => true | .e7 => true
  | .e5 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => true | .e7 => true
  | .e6 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => true
  | .e7 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false

/-- Addition (XOR) on `E8`. -/
@[expose] def E8.add : E8 → E8 → E8
  | .e0 => fun
    | .e0 => .e0 | .e1 => .e1 | .e2 => .e2 | .e3 => .e3 | .e4 => .e4 | .e5 => .e5 | .e6 => .e6
    | .e7 => .e7
  | .e1 => fun
    | .e0 => .e1 | .e1 => .e0 | .e2 => .e3 | .e3 => .e2 | .e4 => .e5 | .e5 => .e4 | .e6 => .e7
    | .e7 => .e6
  | .e2 => fun
    | .e0 => .e2 | .e1 => .e3 | .e2 => .e0 | .e3 => .e1 | .e4 => .e6 | .e5 => .e7 | .e6 => .e4
    | .e7 => .e5
  | .e3 => fun
    | .e0 => .e3 | .e1 => .e2 | .e2 => .e1 | .e3 => .e0 | .e4 => .e7 | .e5 => .e6 | .e6 => .e5
    | .e7 => .e4
  | .e4 => fun
    | .e0 => .e4 | .e1 => .e5 | .e2 => .e6 | .e3 => .e7 | .e4 => .e0 | .e5 => .e1 | .e6 => .e2
    | .e7 => .e3
  | .e5 => fun
    | .e0 => .e5 | .e1 => .e4 | .e2 => .e7 | .e3 => .e6 | .e4 => .e1 | .e5 => .e0 | .e6 => .e3
    | .e7 => .e2
  | .e6 => fun
    | .e0 => .e6 | .e1 => .e7 | .e2 => .e4 | .e3 => .e5 | .e4 => .e2 | .e5 => .e3 | .e6 => .e0
    | .e7 => .e1
  | .e7 => fun
    | .e0 => .e7 | .e1 => .e6 | .e2 => .e5 | .e3 => .e4 | .e4 => .e3 | .e5 => .e2 | .e6 => .e1
    | .e7 => .e0

/-- Multiplication on `E8` modulo `x^3 + x + 1`. -/
@[expose] def E8.mul : E8 → E8 → E8
  | .e0 => fun
    | .e0 => .e0 | .e1 => .e0 | .e2 => .e0 | .e3 => .e0 | .e4 => .e0 | .e5 => .e0 | .e6 => .e0
    | .e7 => .e0
  | .e1 => fun
    | .e0 => .e0 | .e1 => .e1 | .e2 => .e2 | .e3 => .e3 | .e4 => .e4 | .e5 => .e5 | .e6 => .e6
    | .e7 => .e7
  | .e2 => fun
    | .e0 => .e0 | .e1 => .e2 | .e2 => .e4 | .e3 => .e6 | .e4 => .e3 | .e5 => .e1 | .e6 => .e7
    | .e7 => .e5
  | .e3 => fun
    | .e0 => .e0 | .e1 => .e3 | .e2 => .e6 | .e3 => .e5 | .e4 => .e7 | .e5 => .e4 | .e6 => .e1
    | .e7 => .e2
  | .e4 => fun
    | .e0 => .e0 | .e1 => .e4 | .e2 => .e3 | .e3 => .e7 | .e4 => .e6 | .e5 => .e2 | .e6 => .e5
    | .e7 => .e1
  | .e5 => fun
    | .e0 => .e0 | .e1 => .e5 | .e2 => .e1 | .e3 => .e4 | .e4 => .e2 | .e5 => .e7 | .e6 => .e3
    | .e7 => .e6
  | .e6 => fun
    | .e0 => .e0 | .e1 => .e6 | .e2 => .e7 | .e3 => .e1 | .e4 => .e5 | .e5 => .e3 | .e6 => .e2
    | .e7 => .e4
  | .e7 => fun
    | .e0 => .e0 | .e1 => .e7 | .e2 => .e5 | .e3 => .e2 | .e4 => .e1 | .e5 => .e6 | .e6 => .e4
    | .e7 => .e3

/-- Multiplicative inverse on `E8` (`0⁻¹ = 0`). -/
@[expose] def E8.inv : E8 → E8
  | .e0 => .e0 | .e1 => .e1 | .e2 => .e5 | .e3 => .e6
  | .e4 => .e7 | .e5 => .e2 | .e6 => .e3 | .e7 => .e4

/-- Frobenius squaring `x ↦ x^2` on `E8`. -/
@[expose] def E8.sq : E8 → E8
  | .e0 => .e0 | .e1 => .e1 | .e2 => .e4 | .e3 => .e5
  | .e4 => .e6 | .e5 => .e7 | .e6 => .e2 | .e7 => .e3

/-- Equivalence `E8 ≃ GF8`. -/
def E8.equivGF8 : E8 ≃ GF8 where
  toFun := E8.toGF8
  invFun := E8.ofGF8
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with ⟨b0, b1, b2⟩
    cases b0 <;> cases b1 <;> cases b2 <;> rfl

instance instFintypeE8 : Fintype E8 := Fintype.ofEquiv GF8 E8.equivGF8.symm

/-- `E8.toGF8` is left-inverse to `E8.ofGF8`. -/
theorem E8.toGF8_ofGF8 (x : GF8) : E8.toGF8 (E8.ofGF8 x) = x :=
  E8.equivGF8.right_inv x

/-- `E8.ofGF8` is left-inverse to `E8.toGF8`. -/
theorem E8.ofGF8_toGF8 (a : E8) : E8.ofGF8 (E8.toGF8 a) = a :=
  E8.equivGF8.left_inv a

/-- `E8.toGF8` is injective. -/
theorem E8.toGF8_injective : Function.Injective E8.toGF8 :=
  E8.equivGF8.injective

/-- Every `E8` element appears in `E8.all`. -/
theorem E8.mem_all (a : E8) : a ∈ E8.all := by
  cases a <;> simp [E8.all]

/-- `E8.all` has no duplicates. -/
theorem E8.nodup_all : E8.all.Nodup := by decide

/-- `E8.beq` reflects equality. -/
theorem E8.beq_eq_true_iff (a b : E8) : E8.beq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- `E8.blt` reflects `<` on `E8.toNat`. -/
theorem E8.blt_eq_true_iff (a b : E8) : E8.blt a b = true ↔ a.toNat < b.toNat := by
  cases a <;> cases b <;> decide

/-- `E8.toGF8` sends `.e0` to `0`. -/
theorem E8.toGF8_e0 : E8.toGF8 .e0 = 0 := rfl

/-- `E8.toGF8` sends `.e1` to `1`. -/
theorem E8.toGF8_e1 : E8.toGF8 .e1 = 1 := rfl

/-- `E8.toGF8` preserves addition. -/
theorem E8.toGF8_add (a b : E8) : E8.toGF8 (E8.add a b) = E8.toGF8 a + E8.toGF8 b := by
  cases a <;> cases b <;> rfl

private lemma gf8_mul_eval (x y : GF8) (hx : x ≠ GF8.zero') (hy : y ≠ GF8.zero') :
    x * y = GF8.exp ⟨((GF8.log x).1 + (GF8.log y).1) % 7, Nat.mod_lt _ (by decide)⟩ := by
  change (if x = GF8.zero' ∨ y = GF8.zero' then GF8.zero' else _) = _
  simp only [hx, hy, or_self, ↓reduceIte]

private lemma gf8_inv_eval (x : GF8) (hx : x ≠ GF8.zero') :
    x⁻¹ = GF8.exp ⟨(7 - (GF8.log x).1) % 7, Nat.mod_lt _ (by decide)⟩ := by
  change (if x = GF8.zero' then GF8.zero' else _) = _
  simp only [hx, ↓reduceIte]

private lemma E8.toGF8_ne_zero : ∀ a : E8, a ≠ .e0 → E8.toGF8 a ≠ GF8.zero' := by
  intro a ha
  cases a
  · exact absurd rfl ha
  all_goals intro h; injection h with h0 h1 h2; simp_all

/-- `E8.toGF8` preserves multiplication. -/
theorem E8.toGF8_mul (a b : E8) : E8.toGF8 (E8.mul a b) = E8.toGF8 a * E8.toGF8 b := by
  by_cases ha : a = .e0
  · subst ha; rw [E8.toGF8_e0, zero_mul]; cases b <;> rfl
  · by_cases hb : b = .e0
    · subst hb; rw [E8.toGF8_e0, mul_zero]; cases a <;> rfl
    · rw [gf8_mul_eval _ _ (E8.toGF8_ne_zero a ha) (E8.toGF8_ne_zero b hb)]
      cases a <;> first | exact absurd rfl ha |
        (cases b <;> first | exact absurd rfl hb | rfl)

/-- `E8.toGF8` preserves multiplicative inverse. -/
theorem E8.toGF8_inv (a : E8) : E8.toGF8 (E8.inv a) = (E8.toGF8 a)⁻¹ := by
  by_cases ha : a = .e0
  · subst ha; rw [E8.toGF8_e0, inv_zero]; rfl
  · rw [gf8_inv_eval _ (E8.toGF8_ne_zero a ha)]
    cases a <;> first | exact absurd rfl ha | rfl

/-- `E8.toGF8` preserves squaring. -/
theorem E8.toGF8_sq (a : E8) : E8.toGF8 (E8.sq a) = (E8.toGF8 a) ^ 2 := by
  rw [_root_.sq, ← E8.toGF8_mul]
  cases a <;> rfl

/-! ### Fast 16-Element Field Table `E16` ($\mathbb{F}_{2^4}$) -/

/-- Enumerated 16-element carrier for $\mathbb{F}_{2^4}$, ordered by 4-bit polynomial index. -/
inductive E16 : Type
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7
  | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15
  deriving DecidableEq, Repr

/-- Natural-number index of an `E16` element in `{0, ..., 15}`. -/
@[expose] def E16.toNat : E16 → ℕ
  | .e0 => 0  | .e1 => 1  | .e2 => 2  | .e3 => 3
  | .e4 => 4  | .e5 => 5  | .e6 => 6  | .e7 => 7
  | .e8 => 8  | .e9 => 9  | .e10 => 10 | .e11 => 11
  | .e12 => 12 | .e13 => 13 | .e14 => 14 | .e15 => 15

/-- Canonical list of all `16` elements of `E16`. -/
@[expose] def E16.all : List E16 :=
  [.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7,
   .e8, .e9, .e10, .e11, .e12, .e13, .e14, .e15]

/-- Map `E16` to `GF16`. -/
@[expose] def E16.toGF16 : E16 → GF16
  | .e0 => GF16.ofFin 0   | .e1 => GF16.ofFin 1   | .e2 => GF16.ofFin 2   | .e3 => GF16.ofFin 3
  | .e4 => GF16.ofFin 4   | .e5 => GF16.ofFin 5   | .e6 => GF16.ofFin 6   | .e7 => GF16.ofFin 7
  | .e8 => GF16.ofFin 8   | .e9 => GF16.ofFin 9   | .e10 => GF16.ofFin 10 | .e11 => GF16.ofFin 11
  | .e12 => GF16.ofFin 12 | .e13 => GF16.ofFin 13 | .e14 => GF16.ofFin 14 | .e15 => GF16.ofFin 15

/-- Map `GF16` to `E16`. -/
@[expose] def E16.ofGF16 (x : GF16) : E16 :=
  match x.b0, x.b1, x.b2, x.b3 with
  | false, false, false, false => .e0  | true, false, false, false => .e1
  | false, true, false, false  => .e2  | true, true, false, false  => .e3
  | false, false, true, false  => .e4  | true, false, true, false  => .e5
  | false, true, true, false   => .e6  | true, true, true, false   => .e7
  | false, false, false, true  => .e8  | true, false, false, true  => .e9
  | false, true, false, true   => .e10 | true, true, false, true   => .e11
  | false, false, true, true   => .e12 | true, false, true, true   => .e13
  | false, true, true, true    => .e14 | true, true, true, true    => .e15

/-- Boolean equality on `E16` via constant-time constructor dispatch. -/
@[expose] def E16.beq : E16 → E16 → Bool
  | .e0 => fun
    | .e0 => true | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e1 => fun
    | .e0 => false | .e1 => true | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e2 => fun
    | .e0 => false | .e1 => false | .e2 => true | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e3 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => true | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e4 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => true | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e5 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => true
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e6 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => true | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e7 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => true | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e8 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => true | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e9 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => true | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e10 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => true | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e11 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => true
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false
  | .e12 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => true | .e13 => false | .e14 => false | .e15 => false
  | .e13 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => true | .e14 => false | .e15 => false
  | .e14 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => true | .e15 => false
  | .e15 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => true

/-- Boolean strict order on `E16` via constant-time dispatch. -/
@[expose] def E16.blt : E16 → E16 → Bool
  | .e0 => fun
    | .e0 => false | .e1 => true | .e2 => true | .e3 => true | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e1 => fun
    | .e0 => false | .e1 => false | .e2 => true | .e3 => true | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e2 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => true | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e3 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => true | .e5 => true
    | .e6 => true | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e4 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => true
    | .e6 => true | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e5 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => true | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e6 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => true | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e7 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => true | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e8 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => true | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e9 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => true | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e10 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => true
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e11 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => true | .e13 => true | .e14 => true | .e15 => true
  | .e12 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => true | .e14 => true | .e15 => true
  | .e13 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => true | .e15 => true
  | .e14 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => true
  | .e15 => fun
    | .e0 => false | .e1 => false | .e2 => false | .e3 => false | .e4 => false | .e5 => false
    | .e6 => false | .e7 => false | .e8 => false | .e9 => false | .e10 => false | .e11 => false
    | .e12 => false | .e13 => false | .e14 => false | .e15 => false

/-- Addition (XOR) on `E16`. -/
@[expose] def E16.add : E16 → E16 → E16
  | .e0 => fun
    | .e0 => .e0 | .e1 => .e1 | .e2 => .e2 | .e3 => .e3 | .e4 => .e4 | .e5 => .e5 | .e6 => .e6
    | .e7 => .e7 | .e8 => .e8 | .e9 => .e9 | .e10 => .e10 | .e11 => .e11 | .e12 => .e12
    | .e13 => .e13 | .e14 => .e14 | .e15 => .e15
  | .e1 => fun
    | .e0 => .e1 | .e1 => .e0 | .e2 => .e3 | .e3 => .e2 | .e4 => .e5 | .e5 => .e4 | .e6 => .e7
    | .e7 => .e6 | .e8 => .e9 | .e9 => .e8 | .e10 => .e11 | .e11 => .e10 | .e12 => .e13
    | .e13 => .e12 | .e14 => .e15 | .e15 => .e14
  | .e2 => fun
    | .e0 => .e2 | .e1 => .e3 | .e2 => .e0 | .e3 => .e1 | .e4 => .e6 | .e5 => .e7 | .e6 => .e4
    | .e7 => .e5 | .e8 => .e10 | .e9 => .e11 | .e10 => .e8 | .e11 => .e9 | .e12 => .e14
    | .e13 => .e15 | .e14 => .e12 | .e15 => .e13
  | .e3 => fun
    | .e0 => .e3 | .e1 => .e2 | .e2 => .e1 | .e3 => .e0 | .e4 => .e7 | .e5 => .e6 | .e6 => .e5
    | .e7 => .e4 | .e8 => .e11 | .e9 => .e10 | .e10 => .e9 | .e11 => .e8 | .e12 => .e15
    | .e13 => .e14 | .e14 => .e13 | .e15 => .e12
  | .e4 => fun
    | .e0 => .e4 | .e1 => .e5 | .e2 => .e6 | .e3 => .e7 | .e4 => .e0 | .e5 => .e1 | .e6 => .e2
    | .e7 => .e3 | .e8 => .e12 | .e9 => .e13 | .e10 => .e14 | .e11 => .e15 | .e12 => .e8
    | .e13 => .e9 | .e14 => .e10 | .e15 => .e11
  | .e5 => fun
    | .e0 => .e5 | .e1 => .e4 | .e2 => .e7 | .e3 => .e6 | .e4 => .e1 | .e5 => .e0 | .e6 => .e3
    | .e7 => .e2 | .e8 => .e13 | .e9 => .e12 | .e10 => .e15 | .e11 => .e14 | .e12 => .e9
    | .e13 => .e8 | .e14 => .e11 | .e15 => .e10
  | .e6 => fun
    | .e0 => .e6 | .e1 => .e7 | .e2 => .e4 | .e3 => .e5 | .e4 => .e2 | .e5 => .e3 | .e6 => .e0
    | .e7 => .e1 | .e8 => .e14 | .e9 => .e15 | .e10 => .e12 | .e11 => .e13 | .e12 => .e10
    | .e13 => .e11 | .e14 => .e8 | .e15 => .e9
  | .e7 => fun
    | .e0 => .e7 | .e1 => .e6 | .e2 => .e5 | .e3 => .e4 | .e4 => .e3 | .e5 => .e2 | .e6 => .e1
    | .e7 => .e0 | .e8 => .e15 | .e9 => .e14 | .e10 => .e13 | .e11 => .e12 | .e12 => .e11
    | .e13 => .e10 | .e14 => .e9 | .e15 => .e8
  | .e8 => fun
    | .e0 => .e8 | .e1 => .e9 | .e2 => .e10 | .e3 => .e11 | .e4 => .e12 | .e5 => .e13
    | .e6 => .e14 | .e7 => .e15 | .e8 => .e0 | .e9 => .e1 | .e10 => .e2 | .e11 => .e3
    | .e12 => .e4 | .e13 => .e5 | .e14 => .e6 | .e15 => .e7
  | .e9 => fun
    | .e0 => .e9 | .e1 => .e8 | .e2 => .e11 | .e3 => .e10 | .e4 => .e13 | .e5 => .e12
    | .e6 => .e15 | .e7 => .e14 | .e8 => .e1 | .e9 => .e0 | .e10 => .e3 | .e11 => .e2
    | .e12 => .e5 | .e13 => .e4 | .e14 => .e7 | .e15 => .e6
  | .e10 => fun
    | .e0 => .e10 | .e1 => .e11 | .e2 => .e8 | .e3 => .e9 | .e4 => .e14 | .e5 => .e15
    | .e6 => .e12 | .e7 => .e13 | .e8 => .e2 | .e9 => .e3 | .e10 => .e0 | .e11 => .e1
    | .e12 => .e6 | .e13 => .e7 | .e14 => .e4 | .e15 => .e5
  | .e11 => fun
    | .e0 => .e11 | .e1 => .e10 | .e2 => .e9 | .e3 => .e8 | .e4 => .e15 | .e5 => .e14
    | .e6 => .e13 | .e7 => .e12 | .e8 => .e3 | .e9 => .e2 | .e10 => .e1 | .e11 => .e0
    | .e12 => .e7 | .e13 => .e6 | .e14 => .e5 | .e15 => .e4
  | .e12 => fun
    | .e0 => .e12 | .e1 => .e13 | .e2 => .e14 | .e3 => .e15 | .e4 => .e8 | .e5 => .e9
    | .e6 => .e10 | .e7 => .e11 | .e8 => .e4 | .e9 => .e5 | .e10 => .e6 | .e11 => .e7
    | .e12 => .e0 | .e13 => .e1 | .e14 => .e2 | .e15 => .e3
  | .e13 => fun
    | .e0 => .e13 | .e1 => .e12 | .e2 => .e15 | .e3 => .e14 | .e4 => .e9 | .e5 => .e8
    | .e6 => .e11 | .e7 => .e10 | .e8 => .e5 | .e9 => .e4 | .e10 => .e7 | .e11 => .e6
    | .e12 => .e1 | .e13 => .e0 | .e14 => .e3 | .e15 => .e2
  | .e14 => fun
    | .e0 => .e14 | .e1 => .e15 | .e2 => .e12 | .e3 => .e13 | .e4 => .e10 | .e5 => .e11
    | .e6 => .e8 | .e7 => .e9 | .e8 => .e6 | .e9 => .e7 | .e10 => .e4 | .e11 => .e5 | .e12 => .e2
    | .e13 => .e3 | .e14 => .e0 | .e15 => .e1
  | .e15 => fun
    | .e0 => .e15 | .e1 => .e14 | .e2 => .e13 | .e3 => .e12 | .e4 => .e11 | .e5 => .e10
    | .e6 => .e9 | .e7 => .e8 | .e8 => .e7 | .e9 => .e6 | .e10 => .e5 | .e11 => .e4 | .e12 => .e3
    | .e13 => .e2 | .e14 => .e1 | .e15 => .e0

/-- Multiplication on `E16` modulo `x^4 + x + 1`. -/
@[expose] def E16.mul : E16 → E16 → E16
  | .e0 => fun
    | .e0 => .e0 | .e1 => .e0 | .e2 => .e0 | .e3 => .e0 | .e4 => .e0 | .e5 => .e0 | .e6 => .e0
    | .e7 => .e0 | .e8 => .e0 | .e9 => .e0 | .e10 => .e0 | .e11 => .e0 | .e12 => .e0
    | .e13 => .e0 | .e14 => .e0 | .e15 => .e0
  | .e1 => fun
    | .e0 => .e0 | .e1 => .e1 | .e2 => .e2 | .e3 => .e3 | .e4 => .e4 | .e5 => .e5 | .e6 => .e6
    | .e7 => .e7 | .e8 => .e8 | .e9 => .e9 | .e10 => .e10 | .e11 => .e11 | .e12 => .e12
    | .e13 => .e13 | .e14 => .e14 | .e15 => .e15
  | .e2 => fun
    | .e0 => .e0 | .e1 => .e2 | .e2 => .e4 | .e3 => .e6 | .e4 => .e8 | .e5 => .e10 | .e6 => .e12
    | .e7 => .e14 | .e8 => .e3 | .e9 => .e1 | .e10 => .e7 | .e11 => .e5 | .e12 => .e11
    | .e13 => .e9 | .e14 => .e15 | .e15 => .e13
  | .e3 => fun
    | .e0 => .e0 | .e1 => .e3 | .e2 => .e6 | .e3 => .e5 | .e4 => .e12 | .e5 => .e15 | .e6 => .e10
    | .e7 => .e9 | .e8 => .e11 | .e9 => .e8 | .e10 => .e13 | .e11 => .e14 | .e12 => .e7
    | .e13 => .e4 | .e14 => .e1 | .e15 => .e2
  | .e4 => fun
    | .e0 => .e0 | .e1 => .e4 | .e2 => .e8 | .e3 => .e12 | .e4 => .e3 | .e5 => .e7 | .e6 => .e11
    | .e7 => .e15 | .e8 => .e6 | .e9 => .e2 | .e10 => .e14 | .e11 => .e10 | .e12 => .e5
    | .e13 => .e1 | .e14 => .e13 | .e15 => .e9
  | .e5 => fun
    | .e0 => .e0 | .e1 => .e5 | .e2 => .e10 | .e3 => .e15 | .e4 => .e7 | .e5 => .e2 | .e6 => .e13
    | .e7 => .e8 | .e8 => .e14 | .e9 => .e11 | .e10 => .e4 | .e11 => .e1 | .e12 => .e9
    | .e13 => .e12 | .e14 => .e3 | .e15 => .e6
  | .e6 => fun
    | .e0 => .e0 | .e1 => .e6 | .e2 => .e12 | .e3 => .e10 | .e4 => .e11 | .e5 => .e13
    | .e6 => .e7 | .e7 => .e1 | .e8 => .e5 | .e9 => .e3 | .e10 => .e9 | .e11 => .e15
    | .e12 => .e14 | .e13 => .e8 | .e14 => .e2 | .e15 => .e4
  | .e7 => fun
    | .e0 => .e0 | .e1 => .e7 | .e2 => .e14 | .e3 => .e9 | .e4 => .e15 | .e5 => .e8 | .e6 => .e1
    | .e7 => .e6 | .e8 => .e13 | .e9 => .e10 | .e10 => .e3 | .e11 => .e4 | .e12 => .e2
    | .e13 => .e5 | .e14 => .e12 | .e15 => .e11
  | .e8 => fun
    | .e0 => .e0 | .e1 => .e8 | .e2 => .e3 | .e3 => .e11 | .e4 => .e6 | .e5 => .e14 | .e6 => .e5
    | .e7 => .e13 | .e8 => .e12 | .e9 => .e4 | .e10 => .e15 | .e11 => .e7 | .e12 => .e10
    | .e13 => .e2 | .e14 => .e9 | .e15 => .e1
  | .e9 => fun
    | .e0 => .e0 | .e1 => .e9 | .e2 => .e1 | .e3 => .e8 | .e4 => .e2 | .e5 => .e11 | .e6 => .e3
    | .e7 => .e10 | .e8 => .e4 | .e9 => .e13 | .e10 => .e5 | .e11 => .e12 | .e12 => .e6
    | .e13 => .e15 | .e14 => .e7 | .e15 => .e14
  | .e10 => fun
    | .e0 => .e0 | .e1 => .e10 | .e2 => .e7 | .e3 => .e13 | .e4 => .e14 | .e5 => .e4 | .e6 => .e9
    | .e7 => .e3 | .e8 => .e15 | .e9 => .e5 | .e10 => .e8 | .e11 => .e2 | .e12 => .e1
    | .e13 => .e11 | .e14 => .e6 | .e15 => .e12
  | .e11 => fun
    | .e0 => .e0 | .e1 => .e11 | .e2 => .e5 | .e3 => .e14 | .e4 => .e10 | .e5 => .e1
    | .e6 => .e15 | .e7 => .e4 | .e8 => .e7 | .e9 => .e12 | .e10 => .e2 | .e11 => .e9
    | .e12 => .e13 | .e13 => .e6 | .e14 => .e8 | .e15 => .e3
  | .e12 => fun
    | .e0 => .e0 | .e1 => .e12 | .e2 => .e11 | .e3 => .e7 | .e4 => .e5 | .e5 => .e9 | .e6 => .e14
    | .e7 => .e2 | .e8 => .e10 | .e9 => .e6 | .e10 => .e1 | .e11 => .e13 | .e12 => .e15
    | .e13 => .e3 | .e14 => .e4 | .e15 => .e8
  | .e13 => fun
    | .e0 => .e0 | .e1 => .e13 | .e2 => .e9 | .e3 => .e4 | .e4 => .e1 | .e5 => .e12 | .e6 => .e8
    | .e7 => .e5 | .e8 => .e2 | .e9 => .e15 | .e10 => .e11 | .e11 => .e6 | .e12 => .e3
    | .e13 => .e14 | .e14 => .e10 | .e15 => .e7
  | .e14 => fun
    | .e0 => .e0 | .e1 => .e14 | .e2 => .e15 | .e3 => .e1 | .e4 => .e13 | .e5 => .e3 | .e6 => .e2
    | .e7 => .e12 | .e8 => .e9 | .e9 => .e7 | .e10 => .e6 | .e11 => .e8 | .e12 => .e4
    | .e13 => .e10 | .e14 => .e11 | .e15 => .e5
  | .e15 => fun
    | .e0 => .e0 | .e1 => .e15 | .e2 => .e13 | .e3 => .e2 | .e4 => .e9 | .e5 => .e6 | .e6 => .e4
    | .e7 => .e11 | .e8 => .e1 | .e9 => .e14 | .e10 => .e12 | .e11 => .e3 | .e12 => .e8
    | .e13 => .e7 | .e14 => .e5 | .e15 => .e10

/-- Multiplicative inverse on `E16` (`0⁻¹ = 0`). -/
@[expose] def E16.inv : E16 → E16
  | .e0 => .e0 | .e1 => .e1 | .e2 => .e9 | .e3 => .e14
  | .e4 => .e13 | .e5 => .e11 | .e6 => .e7 | .e7 => .e6
  | .e8 => .e15 | .e9 => .e2 | .e10 => .e12 | .e11 => .e5
  | .e12 => .e10 | .e13 => .e4 | .e14 => .e3 | .e15 => .e8

/-- Frobenius squaring `x ↦ x^2` on `E16`. -/
@[expose] def E16.sq : E16 → E16
  | .e0 => .e0 | .e1 => .e1 | .e2 => .e4 | .e3 => .e5
  | .e4 => .e3 | .e5 => .e2 | .e6 => .e7 | .e7 => .e6
  | .e8 => .e12 | .e9 => .e13 | .e10 => .e8 | .e11 => .e9
  | .e12 => .e15 | .e13 => .e14 | .e14 => .e11 | .e15 => .e10

/-- Equivalence `E16 ≃ GF16`. -/
def E16.equivGF16 : E16 ≃ GF16 where
  toFun := E16.toGF16
  invFun := E16.ofGF16
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

instance instFintypeE16 : Fintype E16 := Fintype.ofEquiv GF16 E16.equivGF16.symm

/-- `E16.toGF16` is left-inverse to `E16.ofGF16`. -/
theorem E16.toGF16_ofGF16 (x : GF16) : E16.toGF16 (E16.ofGF16 x) = x :=
  E16.equivGF16.right_inv x

/-- `E16.ofGF16` is left-inverse to `E16.toGF16`. -/
theorem E16.ofGF16_toGF16 (a : E16) : E16.ofGF16 (E16.toGF16 a) = a :=
  E16.equivGF16.left_inv a

/-- `E16.toGF16` is injective. -/
theorem E16.toGF16_injective : Function.Injective E16.toGF16 :=
  E16.equivGF16.injective

/-- Every `E16` element appears in `E16.all`. -/
theorem E16.mem_all (a : E16) : a ∈ E16.all := by
  cases a <;> simp [E16.all]

/-- `E16.all` has no duplicates. -/
theorem E16.nodup_all : E16.all.Nodup := by decide

/-- `E16.beq` reflects equality. -/
theorem E16.beq_eq_true_iff (a b : E16) : E16.beq a b = true ↔ a = b := by
  cases a <;> (cases b <;> decide)

/-- `E16.blt` reflects `<` on `E16.toNat`. -/
theorem E16.blt_eq_true_iff (a b : E16) : E16.blt a b = true ↔ a.toNat < b.toNat := by
  cases a <;> (cases b <;> decide)

/-- `E16.toGF16` sends `.e0` to `0`. -/
theorem E16.toGF16_e0 : E16.toGF16 .e0 = 0 := rfl

/-- `E16.toGF16` sends `.e1` to `1`. -/
theorem E16.toGF16_e1 : E16.toGF16 .e1 = 1 := rfl

/-- `E16.toGF16` preserves addition. -/
theorem E16.toGF16_add (a b : E16) : E16.toGF16 (E16.add a b) = E16.toGF16 a + E16.toGF16 b := by
  cases a <;> (cases b <;> rfl)

private lemma gf16_mul_eval (x y : GF16) (hx : x ≠ GF16.zero') (hy : y ≠ GF16.zero') :
    x * y = GF16.exp ⟨((GF16.log x).1 + (GF16.log y).1) % 15, Nat.mod_lt _ (by decide)⟩ := by
  change (if x = GF16.zero' ∨ y = GF16.zero' then GF16.zero' else _) = _
  simp only [hx, hy, or_self, ↓reduceIte]

private lemma gf16_inv_eval (x : GF16) (hx : x ≠ GF16.zero') :
    x⁻¹ = GF16.exp ⟨(15 - (GF16.log x).1) % 15, Nat.mod_lt _ (by decide)⟩ := by
  change (if x = GF16.zero' then GF16.zero' else _) = _
  simp only [hx, ↓reduceIte]

private lemma E16.toGF16_ne_zero : ∀ a : E16, a ≠ .e0 → E16.toGF16 a ≠ GF16.zero' := by
  intro a ha
  cases a
  · exact absurd rfl ha
  all_goals intro h; injection h with h0 h1 h2 h3; simp_all

/-- `E16.toGF16` preserves multiplication. -/
theorem E16.toGF16_mul (a b : E16) : E16.toGF16 (E16.mul a b) = E16.toGF16 a * E16.toGF16 b := by
  by_cases ha : a = .e0
  · subst ha; rw [E16.toGF16_e0, zero_mul]; cases b <;> rfl
  · by_cases hb : b = .e0
    · subst hb; rw [E16.toGF16_e0, mul_zero]; cases a <;> rfl
    · rw [gf16_mul_eval _ _ (E16.toGF16_ne_zero a ha) (E16.toGF16_ne_zero b hb)]
      cases a <;> first | exact absurd rfl ha |
        (cases b <;> first | exact absurd rfl hb | rfl)

/-- `E16.toGF16` preserves multiplicative inverse. -/
theorem E16.toGF16_inv (a : E16) : E16.toGF16 (E16.inv a) = (E16.toGF16 a)⁻¹ := by
  by_cases ha : a = .e0
  · subst ha; rw [E16.toGF16_e0, inv_zero]; rfl
  · rw [gf16_inv_eval _ (E16.toGF16_ne_zero a ha)]
    cases a <;> first | exact absurd rfl ha | rfl

/-- `E16.toGF16` preserves squaring. -/
theorem E16.toGF16_sq (a : E16) : E16.toGF16 (E16.sq a) = (E16.toGF16 a) ^ 2 := by
  rw [_root_.sq, ← E16.toGF16_mul]
  cases a <;> rfl

end

end Papers.arxiv_2403_10372
