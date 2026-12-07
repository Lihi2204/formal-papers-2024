module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Dias, Bruno Dinis,
   "Flasque Meadows", arXiv:2407.08375 (v1), https://arxiv.org/abs/2407.08375.
   Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08375.Flasque

import Mathlib.Algebra.Ring.Units

/-!
# Idempotent-Monoid Product Meadows and Order Equivalence

Formalization of the idempotent commutative monoid with zero construction of common meadows, the
order-theoretic equivalence with bounded meet-semilattices, and the non-idempotent distributivity
correction law from Section 3 of João Dias and Bruno Dinis, *Flasque Meadows* (`arXiv:2407.08375v1`,
lines 589–625):
1. **Idempotent-monoid product meadows (`Proposition 3.10`)**: for any
   commutative ring `R` and idempotent commutative monoid with zero `S`,
   `PreMeadow.MonoidProductMeadow R S := Option (R × {a : S // a ≠ 0})` (`R × (S \ {abf}) ⊔ {abf}`)
   carries a canonical `PreMeadow` instance; whenever `Nontrivial R` (or `Subsingleton S`) it
   carries canonical `PreMeadowWithA` and `CommonMeadow` instances and is flasque, whereas when
   `Subsingleton R` and `Nontrivial S` it fails `PreMeadow.IsPreMeadowWithA`
   (`not_isPreMeadowWithA_of_subsingleton_of_nontrivial`).
2. **Order equivalence and constant-fiber realization (`line 604`)**: equipping `S` with
   `a ≤ b ↔ a * b = a` (`PreMeadow.IdemMonoidWithZeroOrder S`) yields a `SemilatticeInf` with
   `BoundedOrder`, and for `Nontrivial R`, `MonoidProductMeadow R S` is pre-meadow isomorphic to
   the constant-`R` directed ring system over `IdemMonoidWithZeroOrder S`.
3. **Non-idempotent distributivity defect (`lines 621–622`)**: dropping idempotence on `S` yields
   the correction law `(x, a) * ((y, b) + (z, c)) + (0, a) = (x, a) * (y, b) + (x, a) * (z, c)`
   (`PreMeadow.MonoidProductMeadow.mul_add_add_zero_pair`).

## Main declarations
- `PreMeadow.IsIdempotentCommMonoidWithZero`
- `PreMeadow.MonoidProductMeadow`, `PreMeadow.MonoidProductMeadow.instPreMeadow`,
  `PreMeadow.MonoidProductMeadow.instPreMeadowWithA`,
  `PreMeadow.MonoidProductMeadow.instCommonMeadow`,
  `PreMeadow.MonoidProductMeadow.isFlasque`,
  `PreMeadow.MonoidProductMeadow.not_isPreMeadowWithA_of_subsingleton_of_nontrivial`,
  `PreMeadow.MonoidProductMeadow.isPreMeadowWithA_iff_subsingleton_or_nontrivial`
- `PreMeadow.IdemMonoidWithZeroOrder`, `PreMeadow.IdemMonoidWithZeroOrder.semilatticeInf`,
  `PreMeadow.IdemMonoidWithZeroOrder.boundedOrder`,
  `PreMeadow.IdemMonoidWithZeroOrder.commMonoidWithZeroOfBoundedSemilatticeInf`,
  `PreMeadow.IdemMonoidWithZeroOrder.constDirectedRingLattice`,
  `PreMeadow.IdemMonoidWithZeroOrder.prodEquivConstDirectedRingLattice`
- `PreMeadow.MonoidProductMeadow.mul_add_add_zero_pair`,
  `PreMeadow.MonoidProductMeadow.not_left_distrib_of_not_idempotent`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 3, lines 589–625):
- Lines 589–599 (`Proposition 3.10`): `PreMeadow.IsIdempotentCommMonoidWithZero`,
  `PreMeadow.MonoidProductMeadow`, `PreMeadow.MonoidProductMeadow.instPreMeadow`,
  `PreMeadow.MonoidProductMeadow.instPreMeadowWithA`,
  `PreMeadow.MonoidProductMeadow.instCommonMeadow`,
  `PreMeadow.MonoidProductMeadow.isPreMeadowWithA_iff_subsingleton_or_nontrivial`.
- Line 604 (order equivalence `a ≤ b ↔ a * b = a` and constant-`R` directed lattice):
  `PreMeadow.IdemMonoidWithZeroOrder`,
  `PreMeadow.IdemMonoidWithZeroOrder.constDirectedRingLattice`,
  `PreMeadow.IdemMonoidWithZeroOrder.prodEquivConstDirectedRingLattice`.
- Lines 621–622 (non-idempotent distributivity correction identity):
  `PreMeadow.MonoidProductMeadow.mul_add_add_zero_pair`,
  `PreMeadow.MonoidProductMeadow.not_left_distrib_of_not_idempotent`.
-/

public section

universe u v

namespace Papers.arxiv_2407_08375

open _root_.PreMeadow _root_.PreMeadowWithA _root_.CommonMeadow _root_.DirectedRingLattice
  _root_.RingIdealMeadow _root_.SubPreMeadow

namespace PreMeadow

/-! ### Idempotent commutative monoids with zero and product meadows -/

/-- A commutative monoid with absorbing zero `0` in which every element is multiplicatively
idempotent (`a * a = a`). -/
class IsIdempotentCommMonoidWithZero (S : Type v) [CommMonoidWithZero S] : Prop where
  /-- Multiplicative idempotence `a * a = a`. -/
  mul_self : ∀ a : S, a * a = a

/-- Carrier `R × (S \ {0}) ⊔ {abf}` realized as `Option (R × {a : S // a ≠ 0})`, where `none`
represents the absorbent element `abf` and `some (x, a)` represents `(x, a)` with `a ≠ 0`. -/
abbrev MonoidProductMeadow (R : Type u) (S : Type v) [Zero S] : Type max u v :=
  Option (R × {a : S // a ≠ 0})

namespace MonoidProductMeadow

private theorem option_some_prod_ext (R : Type u) (S : Type v) [Zero S]
    (x₁ x₂ : R) (a₁ a₂ : {s : S // s ≠ 0}) (hx : x₁ = x₂) (ha : a₁.1 = a₂.1) :
    (some (x₁, a₁) : MonoidProductMeadow R S) = some (x₂, a₂) := by
  have ha' : a₁ = a₂ := Subtype.ext ha
  rw [hx, ha']

section MagmaOps
variable {R : Type u} {S : Type v} [CommRing R] [CommMonoidWithZero S]

/-- Addition on `MonoidProductMeadow R S`: `(x, a) + (y, b) = (x + y, a * b)` if `a * b ≠ 0` and
`none` (`abf`) otherwise, with `none` absorptive. -/
@[expose] noncomputable def addOp :
    MonoidProductMeadow R S → MonoidProductMeadow R S → MonoidProductMeadow R S
  | none, _ => none
  | _, none => none
  | some p, some q => by
      classical
      exact if h : p.2.1 * q.2.1 = 0 then none else some (p.1 + q.1, ⟨p.2.1 * q.2.1, h⟩)

/-- Multiplication on `MonoidProductMeadow R S`: `(x, a) * (y, b) = (x * y, a * b)` if `a * b ≠ 0`
and `none` (`abf`) otherwise, with `none` absorptive. -/
@[expose] noncomputable def mulOp :
    MonoidProductMeadow R S → MonoidProductMeadow R S → MonoidProductMeadow R S
  | none, _ => none
  | _, none => none
  | some p, some q => by
      classical
      exact if h : p.2.1 * q.2.1 = 0 then none else some (p.1 * q.1, ⟨p.2.1 * q.2.1, h⟩)

/-- Unary negation on `MonoidProductMeadow R S`: `-(x, a) = (-x, a)` and `-none = none`. -/
@[expose] def negOp : MonoidProductMeadow R S → MonoidProductMeadow R S
  | none => none
  | some p => some (-p.1, p.2)

/-- Non-idempotent distributivity correction identity (`main.tex`, line 622): for any commutative
ring `R` and any commutative monoid with zero `S` (not necessarily idempotent),
`(x, a) * ((y, b) + (z, c)) + (0, a) = (x, a) * (y, b) + (x, a) * (z, c)`. -/
theorem mul_add_add_zero_pair (x y z : R) (a b c : {s : S // s ≠ 0}) :
    addOp (mulOp (some (x, a)) (addOp (some (y, b)) (some (z, c)))) (some (0, a)) =
      addOp (mulOp (some (x, a)) (some (y, b))) (mulOp (some (x, a)) (some (z, c))) := by
  classical
  by_cases hbc : b.1 * c.1 = 0
  · have hab : (a.1 * b.1) * (a.1 * c.1) = 0 := by
      calc (a.1 * b.1) * (a.1 * c.1) = (a.1 * a.1) * (b.1 * c.1) := by ac_rfl
        _ = (a.1 * a.1) * 0 := by rw [hbc]
        _ = 0 := mul_zero _
    by_cases hab0 : a.1 * b.1 = 0 <;> by_cases hac0 : a.1 * c.1 = 0 <;>
      simp [addOp, mulOp, hbc, hab, hab0, hac0]
  · by_cases habc : a.1 * (b.1 * c.1) = 0
    · have hab : (a.1 * b.1) * (a.1 * c.1) = 0 := by
        calc (a.1 * b.1) * (a.1 * c.1) = (a.1 * (b.1 * c.1)) * a.1 := by ac_rfl
          _ = 0 * a.1 := by rw [habc]
          _ = 0 := zero_mul _
      by_cases hab0 : a.1 * b.1 = 0 <;> by_cases hac0 : a.1 * c.1 = 0 <;>
        simp [addOp, mulOp, hbc, habc, hab, hab0, hac0]
    · have h_eq : (a.1 * (b.1 * c.1)) * a.1 = (a.1 * b.1) * (a.1 * c.1) := by ac_rfl
      by_cases hab0 : a.1 * b.1 = 0
      · have habca0 : (a.1 * (b.1 * c.1)) * a.1 = 0 := by rw [h_eq, hab0, zero_mul]
        simp [addOp, mulOp, hbc, habc, hab0, habca0]
      · by_cases hac0 : a.1 * c.1 = 0
        · have habca0 : (a.1 * (b.1 * c.1)) * a.1 = 0 := by rw [h_eq, hac0, mul_zero]
          simp [addOp, mulOp, hbc, habc, hab0, hac0, habca0]
        · simp only [addOp, mulOp, hbc, habc, hab0, hac0, ↓reduceDIte]
          by_cases hprod : (a.1 * b.1) * (a.1 * c.1) = 0
          · have habca0 : (a.1 * (b.1 * c.1)) * a.1 = 0 := h_eq.trans hprod
            simp [hprod, habca0]
          · have habca0 : (a.1 * (b.1 * c.1)) * a.1 ≠ 0 := by rwa [h_eq]
            simp only [hprod, habca0, ↓reduceDIte]
            exact option_some_prod_ext R S _ _ _ _ (by ring) h_eq

/-- Whenever `S` has a nonzero non-idempotent element `a` (`a * a ≠ a`), `mulOp` fails to
distribute over `addOp` on `(1, a)`, `(1, 1)`, `(0, 1)` (`lines 621–622`). -/
theorem not_left_distrib_of_not_idempotent [Nontrivial S] (a : {s : S // s ≠ 0})
    (ha : a.1 * a.1 ≠ a.1) :
    mulOp (some ((1 : R), a)) (addOp (some ((1 : R), ⟨1, one_ne_zero⟩))
        (some ((0 : R), ⟨1, one_ne_zero⟩))) ≠
      addOp (mulOp (some ((1 : R), a)) (some ((1 : R), ⟨1, one_ne_zero⟩)))
        (mulOp (some ((1 : R), a)) (some ((0 : R), ⟨1, one_ne_zero⟩))) := by
  classical
  have h1 : (1 : S) ≠ 0 := one_ne_zero
  by_cases ha2 : a.1 * a.1 = 0
  · simp only [addOp, mulOp, one_mul, mul_one, h1, a.2, ha2, ↓reduceDIte, ne_eq, reduceCtorEq,
      not_false_eq_true]
  · simp only [addOp, mulOp, one_mul, mul_one, h1, a.2, ha2, ↓reduceDIte, ne_eq, Option.some.injEq,
      Prod.mk.injEq, Subtype.mk.injEq]
    rintro ⟨_, h_eq⟩
    exact ha h_eq.symm

end MagmaOps

section OpsInstances
variable {R : Type u} {S : Type v} [CommRing R] [CommMonoidWithZero S]

/-- `Add` instance on `MonoidProductMeadow R S`. -/
noncomputable instance instAdd : Add (MonoidProductMeadow R S) := ⟨addOp⟩

/-- `Mul` instance on `MonoidProductMeadow R S`. -/
noncomputable instance instMul : Mul (MonoidProductMeadow R S) := ⟨mulOp⟩

/-- `Neg` instance on `MonoidProductMeadow R S`. -/
instance instNeg : Neg (MonoidProductMeadow R S) := ⟨negOp⟩

/-- `Sub` instance on `MonoidProductMeadow R S`. -/
noncomputable instance instSub : Sub (MonoidProductMeadow R S) := ⟨fun x y ↦ x + -y⟩

/-- Inversion helper on non-absorbent pairs `p : R × {a : S // a ≠ 0}`. -/
noncomputable def invSome (p : R × {a : S // a ≠ 0}) : MonoidProductMeadow R S := by
  classical
  exact if hx : IsUnit p.1 then some (hx.unit⁻¹.val, p.2) else none

/-- Total common-meadow inverse on `MonoidProductMeadow R S`: `(x, a)⁻¹ = (x⁻¹, a)` when `IsUnit x`
and `none` (`abf`) otherwise, with `none⁻¹ = none`. -/
noncomputable instance instInv : Inv (MonoidProductMeadow R S) :=
  ⟨fun z ↦ match z with | none => none | some p => invSome p⟩

@[simp] theorem none_add (z : MonoidProductMeadow R S) :
    (none : MonoidProductMeadow R S) + z = none := rfl
@[simp] theorem add_none (z : MonoidProductMeadow R S) :
    z + (none : MonoidProductMeadow R S) = none := by cases z <;> rfl
@[simp] theorem none_mul (z : MonoidProductMeadow R S) :
    (none : MonoidProductMeadow R S) * z = none := rfl
@[simp] theorem mul_none (z : MonoidProductMeadow R S) :
    z * (none : MonoidProductMeadow R S) = none := by cases z <;> rfl
@[simp] theorem neg_none : -(none : MonoidProductMeadow R S) = none := rfl
@[simp] theorem inv_none : (none : MonoidProductMeadow R S)⁻¹ = none := rfl
@[simp] theorem inv_some (p : R × {a : S // a ≠ 0}) :
    (some p : MonoidProductMeadow R S)⁻¹ = invSome p := rfl

/-- Evaluates `(some p) + (some q)` on non-absorbent pairs when `p.2.1 * q.2.1 = 0`. -/
theorem some_add_some_of_eq_zero {p q : R × {a : S // a ≠ 0}} (h : p.2.1 * q.2.1 = 0) :
    (some p : MonoidProductMeadow R S) + some q = none := by
  change addOp (some p) (some q) = none
  simp only [addOp, h, ↓reduceDIte]

/-- Evaluates `(some p) + (some q)` on non-absorbent pairs when `p.2.1 * q.2.1 ≠ 0`. -/
theorem some_add_some_of_ne_zero {p q : R × {a : S // a ≠ 0}} (h : p.2.1 * q.2.1 ≠ 0) :
    (some p : MonoidProductMeadow R S) + some q = some (p.1 + q.1, ⟨p.2.1 * q.2.1, h⟩) := by
  change addOp (some p) (some q) = _
  simp only [addOp, h, ↓reduceDIte]

/-- Evaluates `(some p) * (some q)` on non-absorbent pairs when `p.2.1 * q.2.1 = 0`. -/
theorem some_mul_some_of_eq_zero {p q : R × {a : S // a ≠ 0}} (h : p.2.1 * q.2.1 = 0) :
    (some p : MonoidProductMeadow R S) * some q = none := by
  change mulOp (some p) (some q) = none
  simp only [mulOp, h, ↓reduceDIte]

/-- Evaluates `(some p) * (some q)` on non-absorbent pairs when `p.2.1 * q.2.1 ≠ 0`. -/
theorem some_mul_some_of_ne_zero {p q : R × {a : S // a ≠ 0}} (h : p.2.1 * q.2.1 ≠ 0) :
    (some p : MonoidProductMeadow R S) * some q = some (p.1 * q.1, ⟨p.2.1 * q.2.1, h⟩) := by
  change mulOp (some p) (some q) = _
  simp only [mulOp, h, ↓reduceDIte]

end OpsInstances

section ZeroOneInstances
variable {R : Type u} {S : Type v} [CommRing R] [CommMonoidWithZero S]

/-- `Zero` instance on `MonoidProductMeadow R S`: `some (0, 1)` when `1 ≠ 0` in `S`, and `none`
(`abf`) when `S` is trivial. -/
noncomputable instance instZero : Zero (MonoidProductMeadow R S) :=
  ⟨@dite _ ((1 : S) ≠ 0) (Classical.propDecidable _)
    (fun h ↦ some (0, ⟨1, h⟩)) (fun _ ↦ none)⟩

/-- `One` instance on `MonoidProductMeadow R S`: `some (1, 1)` when `1 ≠ 0` in `S`, and `none`
(`abf`) when `S` is trivial. -/
noncomputable instance instOne : One (MonoidProductMeadow R S) :=
  ⟨@dite _ ((1 : S) ≠ 0) (Classical.propDecidable _)
    (fun h ↦ some (1, ⟨1, h⟩)) (fun _ ↦ none)⟩

instance instSubsingleton_of_subsingleton [Subsingleton S] :
    Subsingleton (MonoidProductMeadow R S) :=
  ⟨fun a b ↦ by
    cases a with
    | none => cases b with
      | none => rfl
      | some q => exact False.elim (q.2.2 (Subsingleton.elim _ _))
    | some p => exact False.elim (p.2.2 (Subsingleton.elim _ _))⟩

@[simp] theorem zero_def [Nontrivial S] :
    (0 : MonoidProductMeadow R S) = some (0, ⟨1, one_ne_zero⟩) :=
  dite_eq_left (one_ne_zero : (1 : S) ≠ 0)

@[simp] theorem one_def [Nontrivial S] :
    (1 : MonoidProductMeadow R S) = some (1, ⟨1, one_ne_zero⟩) :=
  dite_eq_left (one_ne_zero : (1 : S) ≠ 0)

@[simp] theorem zero_def_of_subsingleton [Subsingleton S] :
    (0 : MonoidProductMeadow R S) = none :=
  Subsingleton.elim _ _

@[simp] theorem one_def_of_subsingleton [Subsingleton S] :
    (1 : MonoidProductMeadow R S) = none :=
  Subsingleton.elim _ _

end ZeroOneInstances

section IdempotentPreMeadow
variable {R : Type u} {S : Type v} [CommRing R]
  [CommMonoidWithZero S] [IsIdempotentCommMonoidWithZero S]

/-- Canonical `PreMeadow` instance on `MonoidProductMeadow R S` (holding without any
nontriviality hypotheses on `R` or `S`). -/
noncomputable instance instPreMeadow : PreMeadow (MonoidProductMeadow R S) where
  add_assoc u v w := by
    classical
    cases u with
    | none => simp
    | some p => cases v with
      | none => simp
      | some q => cases w with
        | none => simp
        | some r =>
          change addOp (addOp (some p) (some q)) (some r) =
            addOp (some p) (addOp (some q) (some r))
          by_cases hpq : p.2.1 * q.2.1 = 0
          · have hpqr : p.2.1 * (q.2.1 * r.2.1) = 0 := by
              rw [← mul_assoc, hpq, zero_mul]
            by_cases hqr : q.2.1 * r.2.1 = 0 <;> simp [addOp, hpq, hpqr, hqr]
          · by_cases hqr : q.2.1 * r.2.1 = 0
            · have hpqr : (p.2.1 * q.2.1) * r.2.1 = 0 := by
                rw [mul_assoc, hqr, mul_zero]
              simp [addOp, hpq, hqr, hpqr]
            · by_cases hpqr : (p.2.1 * q.2.1) * r.2.1 = 0
              · have hpqr' : p.2.1 * (q.2.1 * r.2.1) = 0 := by rwa [← mul_assoc]
                simp [addOp, hpq, hqr, hpqr, hpqr']
              · have hpqr' : p.2.1 * (q.2.1 * r.2.1) ≠ 0 := by rwa [← mul_assoc]
                simp only [addOp, hpq, hqr, hpqr, hpqr', ↓reduceDIte]
                exact option_some_prod_ext R S _ _ _ _
                  (_root_.add_assoc p.1 q.1 r.1) (mul_assoc p.2.1 q.2.1 r.2.1)
  zero_add u := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [zero_def]
      cases u with
      | none => rfl
      | some p =>
        change addOp (some (0, ⟨1, one_ne_zero⟩)) (some p) = some p
        simp only [addOp, one_mul, p.2.2, ↓reduceDIte, _root_.zero_add]
  add_zero u := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [zero_def]
      cases u with
      | none => rfl
      | some p =>
        change addOp (some p) (some (0, ⟨1, one_ne_zero⟩)) = some p
        simp only [addOp, mul_one, p.2.2, ↓reduceDIte, _root_.add_zero]
  nsmul := nsmulRec
  add_comm u v := by
    classical
    cases u with
    | none => simp
    | some p => cases v with
      | none => simp
      | some q =>
        change addOp (some p) (some q) = addOp (some q) (some p)
        by_cases hpq : p.2.1 * q.2.1 = 0
        · have hqp : q.2.1 * p.2.1 = 0 := by rwa [mul_comm]
          simp [addOp, hpq, hqp]
        · have hqp : q.2.1 * p.2.1 ≠ 0 := by rwa [mul_comm]
          simp only [addOp, hpq, hqp, ↓reduceDIte]
          exact option_some_prod_ext R S _ _ _ _ (_root_.add_comm p.1 q.1) (mul_comm p.2.1 q.2.1)
  mul_assoc u v w := by
    classical
    cases u with
    | none => simp
    | some p => cases v with
      | none => simp
      | some q => cases w with
        | none => simp
        | some r =>
          change mulOp (mulOp (some p) (some q)) (some r) =
            mulOp (some p) (mulOp (some q) (some r))
          by_cases hpq : p.2.1 * q.2.1 = 0
          · have hpqr : p.2.1 * (q.2.1 * r.2.1) = 0 := by
              rw [← mul_assoc, hpq, zero_mul]
            by_cases hqr : q.2.1 * r.2.1 = 0 <;> simp [mulOp, hpq, hpqr, hqr]
          · by_cases hqr : q.2.1 * r.2.1 = 0
            · have hpqr : (p.2.1 * q.2.1) * r.2.1 = 0 := by
                rw [mul_assoc, hqr, mul_zero]
              simp [mulOp, hpq, hqr, hpqr]
            · by_cases hpqr : (p.2.1 * q.2.1) * r.2.1 = 0
              · have hpqr' : p.2.1 * (q.2.1 * r.2.1) = 0 := by rwa [← mul_assoc]
                simp [mulOp, hpq, hqr, hpqr, hpqr']
              · have hpqr' : p.2.1 * (q.2.1 * r.2.1) ≠ 0 := by rwa [← mul_assoc]
                simp only [mulOp, hpq, hqr, hpqr, hpqr', ↓reduceDIte]
                exact option_some_prod_ext R S _ _ _ _
                  (_root_.mul_assoc p.1 q.1 r.1) (mul_assoc p.2.1 q.2.1 r.2.1)
  one_mul u := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [one_def]
      cases u with
      | none => rfl
      | some p =>
        change mulOp (some (1, ⟨1, one_ne_zero⟩)) (some p) = some p
        simp only [mulOp, one_mul, p.2.2, ↓reduceDIte, _root_.one_mul]
  mul_one u := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [one_def]
      cases u with
      | none => rfl
      | some p =>
        change mulOp (some p) (some (1, ⟨1, one_ne_zero⟩)) = some p
        simp only [mulOp, mul_one, p.2.2, ↓reduceDIte, _root_.mul_one]
  npow := npowRec
  mul_comm u v := by
    classical
    cases u with
    | none => simp
    | some p => cases v with
      | none => simp
      | some q =>
        change mulOp (some p) (some q) = mulOp (some q) (some p)
        by_cases hpq : p.2.1 * q.2.1 = 0
        · have hqp : q.2.1 * p.2.1 = 0 := by rwa [mul_comm]
          simp [mulOp, hpq, hqp]
        · have hqp : q.2.1 * p.2.1 ≠ 0 := by rwa [mul_comm]
          simp only [mulOp, hpq, hqp, ↓reduceDIte]
          exact option_some_prod_ext R S _ _ _ _ (_root_.mul_comm p.1 q.1) (mul_comm p.2.1 q.2.1)
  neg_neg u := by
    cases u with
    | none => rfl
    | some p =>
      change some (- -p.1, p.2) = some p
      rw [_root_.neg_neg]
  left_distrib u v w := by
    classical
    cases u with
    | none => rfl
    | some p => cases v with
      | none => simp
      | some q => cases w with
        | none => simp
        | some r =>
          change mulOp (some p) (addOp (some q) (some r)) =
            addOp (mulOp (some p) (some q)) (mulOp (some p) (some r))
          have h_id : (p.2.1 * q.2.1) * (p.2.1 * r.2.1) = p.2.1 * (q.2.1 * r.2.1) := by
            calc (p.2.1 * q.2.1) * (p.2.1 * r.2.1) = (p.2.1 * p.2.1) * (q.2.1 * r.2.1) := by ac_rfl
              _ = p.2.1 * (q.2.1 * r.2.1) := by rw [IsIdempotentCommMonoidWithZero.mul_self]
          by_cases hqr : q.2.1 * r.2.1 = 0
          · have hp0 : (p.2.1 * q.2.1) * (p.2.1 * r.2.1) = 0 := by rw [h_id, hqr, mul_zero]
            by_cases hpq : p.2.1 * q.2.1 = 0 <;> by_cases hpr : p.2.1 * r.2.1 = 0 <;>
              simp [addOp, mulOp, hqr, hp0, hpq, hpr]
          · by_cases hpq : p.2.1 * q.2.1 = 0
            · have hp0 : p.2.1 * (q.2.1 * r.2.1) = 0 := by rw [← h_id, hpq, zero_mul]
              simp [addOp, mulOp, hqr, hpq, hp0]
            · by_cases hpr : p.2.1 * r.2.1 = 0
              · have hp0 : p.2.1 * (q.2.1 * r.2.1) = 0 := by rw [← h_id, hpr, mul_zero]
                simp [addOp, mulOp, hqr, hpq, hpr, hp0]
              · by_cases hpne : p.2.1 * (q.2.1 * r.2.1) = 0
                · have hprod : (p.2.1 * q.2.1) * (p.2.1 * r.2.1) = 0 := h_id.trans hpne
                  simp [addOp, mulOp, hqr, hpq, hpr, hpne, hprod]
                · have hprod : (p.2.1 * q.2.1) * (p.2.1 * r.2.1) ≠ 0 := by rwa [h_id]
                  simp only [addOp, mulOp, hqr, hpq, hpr, hpne, hprod, ↓reduceDIte]
                  exact option_some_prod_ext R S _ _ _ _ (mul_add p.1 q.1 r.1) h_id.symm
  right_distrib u v w := by
    classical
    cases u with
    | none => simp
    | some p => cases v with
      | none => simp
      | some q => cases w with
        | none => simp
        | some r =>
          change mulOp (addOp (some p) (some q)) (some r) =
            addOp (mulOp (some p) (some r)) (mulOp (some q) (some r))
          have h_id : (p.2.1 * r.2.1) * (q.2.1 * r.2.1) = (p.2.1 * q.2.1) * r.2.1 := by
            calc (p.2.1 * r.2.1) * (q.2.1 * r.2.1) = (p.2.1 * q.2.1) * (r.2.1 * r.2.1) := by ac_rfl
              _ = (p.2.1 * q.2.1) * r.2.1 := by rw [IsIdempotentCommMonoidWithZero.mul_self]
          by_cases hpq : p.2.1 * q.2.1 = 0
          · have hr0 : (p.2.1 * r.2.1) * (q.2.1 * r.2.1) = 0 := by rw [h_id, hpq, zero_mul]
            by_cases hpr : p.2.1 * r.2.1 = 0 <;> by_cases hqr : q.2.1 * r.2.1 = 0 <;>
              simp [addOp, mulOp, hpq, hr0, hpr, hqr]
          · by_cases hpr : p.2.1 * r.2.1 = 0
            · have hr0 : (p.2.1 * q.2.1) * r.2.1 = 0 := by rw [← h_id, hpr, zero_mul]
              simp [addOp, mulOp, hpq, hpr, hr0]
            · by_cases hqr : q.2.1 * r.2.1 = 0
              · have hr0 : (p.2.1 * q.2.1) * r.2.1 = 0 := by rw [← h_id, hqr, mul_zero]
                simp [addOp, mulOp, hpq, hpr, hqr, hr0]
              · by_cases hrne : (p.2.1 * q.2.1) * r.2.1 = 0
                · have hprod : (p.2.1 * r.2.1) * (q.2.1 * r.2.1) = 0 := h_id.trans hrne
                  simp [addOp, mulOp, hpq, hpr, hqr, hrne, hprod]
                · have hprod : (p.2.1 * r.2.1) * (q.2.1 * r.2.1) ≠ 0 := by rwa [h_id]
                  simp only [addOp, mulOp, hpq, hpr, hqr, hrne, hprod, ↓reduceDIte]
                  exact option_some_prod_ext R S _ _ _ _ (add_mul p.1 q.1 r.1) h_id.symm
  sub_eq_add_neg _ _ := rfl
  add_neg_eq_zero_mul u := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [zero_def]
      cases u with
      | none => rfl
      | some p =>
        change addOp (some p) (some (-p.1, p.2)) = mulOp (some (0, ⟨1, one_ne_zero⟩)) (some p)
        simp only [addOp, mulOp, IsIdempotentCommMonoidWithZero.mul_self p.2.1, p.2.2, ↓reduceDIte,
          one_mul, add_neg_cancel, MulZeroClass.zero_mul]
  zero_mul_add u v := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [zero_def]
      cases u with
      | none => rfl
      | some p => cases v with
        | none => simp
        | some q =>
          change mulOp (some (0, ⟨1, one_ne_zero⟩)) (addOp (some p) (some q)) =
            mulOp (mulOp (some (0, ⟨1, one_ne_zero⟩)) (some p)) (some q)
          by_cases hpq : p.2.1 * q.2.1 = 0
          · simp [addOp, mulOp, one_mul, p.2.2, hpq]
          · simp only [addOp, mulOp, one_mul, p.2.2, hpq, ↓reduceDIte]
            exact option_some_prod_ext R S _ _ _ _ (by simp) rfl

omit [IsIdempotentCommMonoidWithZero S] in
/-- Zero-multiplication formula `0 * some (x, a) = some (0, a)` in `MonoidProductMeadow R S`. -/
theorem zero_mul_some (x : R) (a : {s : S // s ≠ 0}) :
    (0 : MonoidProductMeadow R S) * (some (x, a)) = some (0, a) := by
  classical
  have h1 : (1 : S) ≠ 0 := fun h ↦ a.2 (by rw [← one_mul a.1, h, zero_mul])
  have _ : Nontrivial S := ⟨⟨1, 0, h1⟩⟩
  rw [zero_def]
  change mulOp (some (0, ⟨1, one_ne_zero⟩)) (some (x, a)) = some (0, a)
  simp only [mulOp, one_mul, a.2, ↓reduceDIte, MulZeroClass.zero_mul]

end IdempotentPreMeadow

section IdempotentProduct
variable {R : Type u} {S : Type v} [CommRing R] [Nontrivial R]
  [CommMonoidWithZero S] [IsIdempotentCommMonoidWithZero S]

/-- Canonical `PreMeadowWithA` instance on `MonoidProductMeadow R S` with `abf = none`. -/
noncomputable instance instPreMeadowWithA : PreMeadowWithA (MonoidProductMeadow R S) where
  abf := none
  zero_mul_abf := mul_none 0
  eq_abf_of_zero_mul_eq_abf {x} hx := by
    cases x with
    | none => rfl
    | some p =>
      rw [zero_mul_some] at hx
      cases hx
  eq_abf_of_fiber_subsingleton {z} hz hsub := by
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · cases z with
      | none => rfl
      | some p =>
        exfalso
        rw [zero_mul_some] at hz
        have h0 : (0 : MonoidProductMeadow R S) * some ((0 : R), p.2) = some p :=
          (zero_mul_some (R := R) 0 p.2).trans hz
        have h1 : (0 : MonoidProductMeadow R S) * some ((1 : R), p.2) = some p :=
          (zero_mul_some (R := R) 1 p.2).trans hz
        have h01 := hsub (some ((0 : R), p.2)) (some ((1 : R), p.2)) h0 h1
        exact zero_ne_one (congrArg Prod.fst (Option.some.inj h01))
  add_abf x := add_none x

@[simp] theorem abf_eq_none : (abf : MonoidProductMeadow R S) = none := rfl

/-- `MonoidProductMeadow R S` is always flasque. -/
theorem isFlasque : IsFlasque (MonoidProductMeadow R S) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · intro e₁ e₂ _ y
    exact ⟨⟨e₂.val, e₂.zero_mul_val⟩, Fiber.ext (Subsingleton.elim _ _)⟩
  · rw [isFlasque_iff_surjective_from_top]
    intro e y
    rcases y with ⟨z, hz⟩
    cases z with
    | none =>
      refine ⟨0, Fiber.ext ?_⟩
      change (0 : Fiber (MonoidProductMeadow R S) ⊤).val + e.val = none
      rw [← hz, mul_none, add_none]
    | some p =>
      have heval : e.val = some (0, p.2) := by
        rw [← hz, zero_mul_some]
      refine ⟨⟨some (p.1, ⟨1, one_ne_zero⟩),
        by rw [zero_mul_some, ZeroMul.val_top, zero_def]⟩, Fiber.ext ?_⟩
      change some (p.1, ⟨1, one_ne_zero⟩) + e.val = some p
      rw [heval]
      classical
      change addOp (some (p.1, ⟨1, one_ne_zero⟩)) (some (0, p.2)) = some p
      simp only [addOp, one_mul, p.2.2, ↓reduceDIte, _root_.add_zero]

/-- Canonical `CommonMeadow` instance on `MonoidProductMeadow R S` (`Proposition 3.10`). -/
noncomputable instance instCommonMeadow : CommonMeadow (MonoidProductMeadow R S) where
  inv := Inv.inv
  mul_inv_eq x := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · cases x with
      | none => simp
      | some p =>
        rw [inv_some]
        by_cases hx : IsUnit p.1
        · simp only [invSome, hx, ↓reduceDIte, one_def, zero_def]
          change mulOp (some p) (some (hx.unit⁻¹.val, p.2)) =
            addOp (some (1, ⟨1, one_ne_zero⟩))
              (mulOp (some (0, ⟨1, one_ne_zero⟩)) (some (hx.unit⁻¹.val, p.2)))
          simp only [mulOp, addOp, IsIdempotentCommMonoidWithZero.mul_self p.2.1, one_mul, p.2.2,
            ↓reduceDIte, MulZeroClass.zero_mul, _root_.add_zero]
          exact option_some_prod_ext R S _ _ _ _ hx.mul_val_inv rfl
        · simp only [invSome, hx, ↓reduceDIte, mul_none, add_none]
  mul_inv x y := by
    classical
    cases x with
    | none =>
      cases y <;> simp
    | some p => cases y with
      | none => simp
      | some q =>
        rw [inv_some, inv_some]
        by_cases hpq : p.2.1 * q.2.1 = 0
        · have hmul : (some p : MonoidProductMeadow R S) * some q = none := by
            change mulOp (some p) (some q) = none; simp [mulOp, hpq]
          rw [hmul, inv_none]
          by_cases hx : IsUnit p.1
          · by_cases hy : IsUnit q.1
            · simp only [invSome, hx, hy, ↓reduceDIte]
              change none = (mulOp _ _ : MonoidProductMeadow R S); simp [mulOp, hpq]
            · simp only [invSome, hx, hy, ↓reduceDIte, mul_none]
          · simp only [invSome, hx, ↓reduceDIte, none_mul]
        · have hmul : (some p : MonoidProductMeadow R S) * some q =
              some (p.1 * q.1, ⟨p.2.1 * q.2.1, hpq⟩) := by
            change mulOp (some p) (some q) = _; simp [mulOp, hpq]
          rw [hmul, inv_some]
          by_cases hx : IsUnit p.1
          · by_cases hy : IsUnit q.1
            · have hxy : IsUnit (p.1 * q.1) := hx.mul hy
              simp only [invSome, hx, hy, hxy, ↓reduceDIte]
              change some _ = mulOp _ _
              simp only [mulOp, hpq, ↓reduceDIte]
              refine option_some_prod_ext R S _ _ _ _ ?_ rfl
              have hu : hxy.unit = hx.unit * hy.unit := Units.ext rfl
              rw [hu, _root_.mul_inv, Units.val_mul]
            · have hxy : ¬ IsUnit (p.1 * q.1) := fun h ↦ hy (IsUnit.mul_iff.mp h).2
              simp only [invSome, hx, hy, hxy, ↓reduceDIte, mul_none]
          · have hxy : ¬ IsUnit (p.1 * q.1) := fun h ↦ hx (IsUnit.mul_iff.mp h).1
            simp only [invSome, hx, hxy, ↓reduceDIte, none_mul]
  inv_one_add_zero_mul x := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · cases x with
      | none => simp
      | some p =>
        have h1 : (1 : MonoidProductMeadow R S) + 0 * some p = some (1, p.2) := by
          rw [one_def, zero_def]
          change addOp (some (1, ⟨1, one_ne_zero⟩))
            (mulOp (some (0, ⟨1, one_ne_zero⟩)) (some p)) = some (1, p.2)
          simp only [addOp, mulOp, one_mul, p.2.2, ↓reduceDIte, MulZeroClass.zero_mul,
            _root_.add_zero]
        rw [h1, inv_some]
        simp only [invSome, isUnit_one, ↓reduceDIte]
        refine option_some_prod_ext R S _ _ _ _ ?_ rfl
        have hu : (isUnit_one (M := R)).unit = 1 := Units.ext rfl
        rw [hu, InvOneClass.inv_one, Units.val_one]
  inv_zero_eq_abf := by
    classical
    rcases subsingleton_or_nontrivial S with _ | _
    · exact Subsingleton.elim _ _
    · rw [abf_eq_none, zero_def, inv_some]
      simp only [invSome, isUnit_zero_iff, zero_ne_one, ↓reduceDIte]

end IdempotentProduct

section SubsingletonBase
variable (R : Type u) (S : Type v) [CommRing R]
  [CommMonoidWithZero S] [Subsingleton S] [IsIdempotentCommMonoidWithZero S]

/-- When `S` is trivial (`Subsingleton S`), `MonoidProductMeadow R S = {none}` carries a canonical
`PreMeadowWithA` structure without requiring `Nontrivial R`. -/
@[instance_reducible]
noncomputable def preMeadowWithAOfSubsingleton : PreMeadowWithA (MonoidProductMeadow R S) where
  abf := none
  zero_mul_abf := Subsingleton.elim _ _
  eq_abf_of_zero_mul_eq_abf _ := Subsingleton.elim _ _
  eq_abf_of_fiber_subsingleton _ _ := Subsingleton.elim _ _
  add_abf _ := Subsingleton.elim _ _

/-- When `S` is trivial (`Subsingleton S`), `MonoidProductMeadow R S = {none}` carries a canonical
`CommonMeadow` structure without requiring `Nontrivial R`. -/
@[instance_reducible]
noncomputable def commonMeadowOfSubsingleton : CommonMeadow (MonoidProductMeadow R S) :=
  let _ := preMeadowWithAOfSubsingleton R S
  { inv := Inv.inv
    mul_inv_eq _ := Subsingleton.elim _ _
    mul_inv _ _ := Subsingleton.elim _ _
    inv_one_add_zero_mul _ := Subsingleton.elim _ _
    inv_zero_eq_abf := Subsingleton.elim _ _ }

/-- When `S` is trivial (`Subsingleton S`), `MonoidProductMeadow R S` is a common meadow even if `R`
is the zero ring. -/
theorem isCommonMeadow_of_subsingleton :
    let _ := preMeadowWithAOfSubsingleton R S
    PreMeadowWithA.IsCommonMeadow (MonoidProductMeadow R S) := by
  let _ := commonMeadowOfSubsingleton R S
  exact CommonMeadow.isCommonMeadow

/-- When `S` is trivial (`Subsingleton S`), `MonoidProductMeadow R S` is flasque even if `R` is the
zero ring. -/
theorem isFlasque_of_subsingleton :
    let _ := preMeadowWithAOfSubsingleton R S
    IsFlasque (MonoidProductMeadow R S) := by
  dsimp only
  intro e₁ e₂ _ y
  exact ⟨⟨e₂.val, e₂.zero_mul_val⟩, Fiber.ext (Subsingleton.elim _ _)⟩

end SubsingletonBase

section TrivialRingCounterexample

/-- When `R` is the zero ring (`Subsingleton R`) and `S` is nontrivial (`Nontrivial S`),
`MonoidProductMeadow R S` has `0 = 1 = some (0, 1) ≠ none`, so every element has a singleton
fiber `{y | 0 * y = z} = {z}` and `MonoidProductMeadow R S` fails `PreMeadow.IsPreMeadowWithA`
(and hence cannot carry a `PreMeadowWithA` or `CommonMeadow` structure). -/
theorem not_isPreMeadowWithA_of_subsingleton_of_nontrivial
    (R : Type u) (S : Type v) [CommRing R] [Subsingleton R]
    [CommMonoidWithZero S] [Nontrivial S] [IsIdempotentCommMonoidWithZero S] :
    ¬ _root_.PreMeadow.IsPreMeadowWithA (MonoidProductMeadow R S) := by
  rintro ⟨a, _, _, huniq, _⟩
  have h01 : (0 : MonoidProductMeadow R S) = 1 := by
    rw [zero_def, one_def, Subsingleton.elim (0 : R) 1]
  have hsing : ∀ z : MonoidProductMeadow R S,
      (∃ w : MonoidProductMeadow R S, 0 * w = z) ∧
        ∀ x y : MonoidProductMeadow R S, 0 * x = z → 0 * y = z → x = y := by
    intro z
    refine ⟨⟨z, by rw [h01, one_mul]⟩, fun x y hx hy ↦ ?_⟩
    rw [h01, one_mul] at hx hy
    exact hx.trans hy.symm
  have hnone : (none : MonoidProductMeadow R S) = a :=
    huniq none (hsing none).1 (hsing none).2
  have hzero : (0 : MonoidProductMeadow R S) = a :=
    huniq 0 (hsing 0).1 (hsing 0).2
  rw [zero_def] at hzero
  exact absurd (hnone.trans hzero.symm) nofun

/-- Exact characterization of when `MonoidProductMeadow R S` is a pre-meadow with `abf`:
`IsPreMeadowWithA (MonoidProductMeadow R S) ↔ Subsingleton S ∨ Nontrivial R`. -/
theorem isPreMeadowWithA_iff_subsingleton_or_nontrivial
    (R : Type u) (S : Type v) [CommRing R]
    [CommMonoidWithZero S] [IsIdempotentCommMonoidWithZero S] :
    _root_.PreMeadow.IsPreMeadowWithA (MonoidProductMeadow R S) ↔
      Subsingleton S ∨ Nontrivial R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases subsingleton_or_nontrivial S with hS | _
    · exact Or.inl hS
    · rcases subsingleton_or_nontrivial R with _ | hR
      · exact False.elim (not_isPreMeadowWithA_of_subsingleton_of_nontrivial R S h)
      · exact Or.inr hR
  · rcases h with _ | _
    · let _ := preMeadowWithAOfSubsingleton R S
      exact _root_.PreMeadowWithA.isPreMeadowWithA
    · exact _root_.PreMeadowWithA.isPreMeadowWithA

end TrivialRingCounterexample

end MonoidProductMeadow

/-! ### Order equivalence for idempotent commutative monoids with zero (`line 604`) -/

/-- Type synonym equipping an idempotent commutative monoid with zero `S` with the natural
meet-semilattice partial order `a ≤ b ↔ a * b = a` (`⊤ = 1`, `⊥ = 0`, `a ⊓ b = a * b`). -/
@[expose] def IdemMonoidWithZeroOrder (S : Type v) : Type v := S

namespace IdemMonoidWithZeroOrder

/-- Equivalence between `S` and `IdemMonoidWithZeroOrder S`. -/
@[expose] def equiv (S : Type v) : S ≃ IdemMonoidWithZeroOrder S := Equiv.refl S

/-- Meet-semilattice structure on `IdemMonoidWithZeroOrder S` induced by an idempotent commutative
monoid with zero `(S, *, 1, 0)` (`a ≤ b ↔ a * b = a`, `a ⊓ b = a * b`). -/
@[expose, instance_reducible]
def semilatticeInf (S : Type v) [CommMonoidWithZero S] [IsIdempotentCommMonoidWithZero S] :
    SemilatticeInf (IdemMonoidWithZeroOrder S) where
  le a b := ((equiv S).symm a) * ((equiv S).symm b) = (equiv S).symm a
  inf a b := equiv S (((equiv S).symm a) * ((equiv S).symm b))
  le_refl a := IsIdempotentCommMonoidWithZero.mul_self ((equiv S).symm a)
  le_trans a b c hab hbc := by
    change ((equiv S).symm a) * ((equiv S).symm b) = (equiv S).symm a at hab
    change ((equiv S).symm b) * ((equiv S).symm c) = (equiv S).symm b at hbc
    calc ((equiv S).symm a) * ((equiv S).symm c)
        = (((equiv S).symm a) * ((equiv S).symm b)) * ((equiv S).symm c) := by rw [hab]
      _ = ((equiv S).symm a) * (((equiv S).symm b) * ((equiv S).symm c)) := mul_assoc _ _ _
      _ = ((equiv S).symm a) * ((equiv S).symm b) := by rw [hbc]
      _ = (equiv S).symm a := hab
  le_antisymm a b hab hba := by
    change ((equiv S).symm a) * ((equiv S).symm b) = (equiv S).symm a at hab
    change ((equiv S).symm b) * ((equiv S).symm a) = (equiv S).symm b at hba
    apply (equiv S).symm.injective
    calc (equiv S).symm a = ((equiv S).symm a) * ((equiv S).symm b) := hab.symm
      _ = ((equiv S).symm b) * ((equiv S).symm a) := mul_comm _ _
      _ = (equiv S).symm b := hba
  inf_le_left a b := by
    change (((equiv S).symm a) * ((equiv S).symm b)) * ((equiv S).symm a) =
      ((equiv S).symm a) * ((equiv S).symm b)
    calc (((equiv S).symm a) * ((equiv S).symm b)) * ((equiv S).symm a)
        = (((equiv S).symm a) * ((equiv S).symm a)) * ((equiv S).symm b) := by ac_rfl
      _ = ((equiv S).symm a) * ((equiv S).symm b) := by
          rw [IsIdempotentCommMonoidWithZero.mul_self]
  inf_le_right a b := by
    change (((equiv S).symm a) * ((equiv S).symm b)) * ((equiv S).symm b) =
      ((equiv S).symm a) * ((equiv S).symm b)
    calc (((equiv S).symm a) * ((equiv S).symm b)) * ((equiv S).symm b)
        = ((equiv S).symm a) * (((equiv S).symm b) * ((equiv S).symm b)) := mul_assoc _ _ _
      _ = ((equiv S).symm a) * ((equiv S).symm b) := by
          rw [IsIdempotentCommMonoidWithZero.mul_self]
  le_inf c a b hca hcb := by
    change ((equiv S).symm c) * ((equiv S).symm a) = (equiv S).symm c at hca
    change ((equiv S).symm c) * ((equiv S).symm b) = (equiv S).symm c at hcb
    change ((equiv S).symm c) * (((equiv S).symm a) * ((equiv S).symm b)) = (equiv S).symm c
    calc ((equiv S).symm c) * (((equiv S).symm a) * ((equiv S).symm b))
        = (((equiv S).symm c) * ((equiv S).symm a)) * ((equiv S).symm b) :=
            (mul_assoc _ _ _).symm
      _ = ((equiv S).symm c) * ((equiv S).symm b) := by rw [hca]
      _ = (equiv S).symm c := hcb

/-- Bounded-order structure on `IdemMonoidWithZeroOrder S` (`⊤ = 1`, `⊥ = 0`). -/
@[expose, instance_reducible]
def boundedOrder (S : Type v) [CommMonoidWithZero S] [IsIdempotentCommMonoidWithZero S] :
    let _ := semilatticeInf S
    BoundedOrder (IdemMonoidWithZeroOrder S) :=
  let _ := semilatticeInf S
  { top := equiv S 1
    bot := equiv S 0
    le_top := fun a ↦ mul_one ((equiv S).symm a)
    bot_le := fun a ↦ zero_mul ((equiv S).symm a) }

/-- Conversely, every bounded meet-semilattice `(L, ⊓, ⊤, ⊥)` defines an idempotent commutative
monoid with zero (`Mul := (· ⊓ ·)`, `1 := ⊤`, `0 := ⊥`). -/
@[instance_reducible]
def commMonoidWithZeroOfBoundedSemilatticeInf (L : Type v) [SemilatticeInf L] [BoundedOrder L] :
    CommMonoidWithZero L where
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  one := ⊤
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  zero := ⊥
  zero_mul := bot_inf_eq
  mul_zero := inf_bot_eq

/-- Ideal of `R` equal to `⊤` at `i = ⊥` and `⊥` at `i ≠ ⊥`, so `R ⧸ constIdeal R i` is trivial at
`⊥` and canonically isomorphic to `R` at every `i ≠ ⊥`. -/
@[expose] def constIdeal (R : Type u) [CommRing R] {L : Type v} [Preorder L] [OrderBot L]
    (i : L) : Ideal R where
  carrier := { r : R | i ≠ ⊥ → r = 0 }
  add_mem' {a b} ha hb hi := by rw [ha hi, hb hi, add_zero]
  zero_mem' _ := rfl
  smul_mem' c {a} ha hi := by rw [ha hi, smul_eq_mul, mul_zero]

/-- Constant-`R` directed ring system over a bounded meet-semilattice `L`, placing
`R ⧸ constIdeal R i` at each `i : L` (trivial at `⊥` and canonically `R` for `i ≠ ⊥`) and
canonical quotient transition maps along `j ≤ i` (`line 604`). -/
@[expose] def constDirectedRingLattice (R : Type u) [CommRing R] [Nontrivial R]
    (L : Type v) [SemilatticeInf L] [BoundedOrder L] :
    DirectedRingLattice.{v, u} L where
  ring i := R ⧸ constIdeal R i
  commRing _ := inferInstance
  subsingleton_bot :=
    ⟨fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦
      Ideal.Quotient.eq.mpr fun h ↦ False.elim (h rfl)⟩
  nontrivial_of_ne_bot {_i} hi :=
    ⟨⟨0, 1, fun h01 ↦ one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.mp h01.symm hi)⟩⟩
  hom {j _i} hji :=
    Ideal.Quotient.lift (constIdeal R _i) (Ideal.Quotient.mk (constIdeal R j))
      fun _r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr fun hj ↦
        hr fun hbot ↦ hj (le_bot_iff.mp (hbot ▸ hji))
  hom_refl _ x := Quotient.inductionOn' x fun _ ↦ rfl
  hom_comp _ _ x := Quotient.inductionOn' x fun _ ↦ rfl

private theorem bot_meadow_ext {L : Type v} [SemilatticeInf L] [BoundedOrder L]
    {Γ : DirectedRingLattice.{v, u} L} {q₁ q₂ : Γ.Meadow} (h₁ : q₁.idx = ⊥) (h₂ : q₂.idx = ⊥) :
    q₁ = q₂ := by
  rcases q₁ with ⟨i₁, x₁⟩
  rcases q₂ with ⟨i₂, x₂⟩
  dsimp at h₁ h₂
  subst h₁ h₂
  exact DirectedRingLattice.Meadow.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- `MonoidProductMeadow R S` is isomorphic as a pre-meadow to the constant-`R` directed ring
system over `IdemMonoidWithZeroOrder S` (`line 604`). -/
noncomputable def prodEquivConstDirectedRingLattice {R : Type u} [CommRing R] [Nontrivial R]
    {S : Type v} [CommMonoidWithZero S] [IsIdempotentCommMonoidWithZero S] :
    let _ := semilatticeInf S
    let _ := boundedOrder S
    PreMeadowEquiv (MonoidProductMeadow R S)
      (constDirectedRingLattice R (IdemMonoidWithZeroOrder S)).Meadow := by
  classical
  let _ : SemilatticeInf (IdemMonoidWithZeroOrder S) := semilatticeInf S
  let _ : BoundedOrder (IdemMonoidWithZeroOrder S) := boundedOrder S
  have htop : (⊤ : IdemMonoidWithZeroOrder S) = equiv S 1 := rfl
  refine
    { toFun := fun z ↦ match z with
        | none => ⟨⊥, 0⟩
        | some p =>
          { idx := equiv S p.2.1
            elem := Ideal.Quotient.mk (@constIdeal R _ _ _ (boundedOrder S).toOrderBot _) p.1 }
      invFun := fun q ↦
        if hi : q.idx = ⊥ then none
        else
          let x : R ⧸ @constIdeal R _ _ _ (boundedOrder S).toOrderBot q.idx := q.elem
          let r : R := Quotient.liftOn' x id fun a b hab ↦
            sub_eq_zero.mp
              ((Submodule.quotientRel_def
                (@constIdeal R _ _ _ (boundedOrder S).toOrderBot q.idx)).mp hab hi)
          some (r, ⟨(equiv S).symm q.idx, hi⟩)
      left_inv := fun z ↦ by
        cases z with
        | none => simp only [↓reduceDIte]
        | some p =>
          have hp : equiv S p.2.1 ≠ (⊥ : IdemMonoidWithZeroOrder S) := p.2.2
          simp only [hp, ↓reduceDIte]
          rfl
      right_inv := fun ⟨i, x⟩ ↦ by
        by_cases hi : i = ⊥
        · subst hi
          simp only [↓reduceDIte]
          exact bot_meadow_ext rfl rfl
        · simp only [hi, ↓reduceDIte]
          let x' : R ⧸ @constIdeal R _ _ _ (boundedOrder S).toOrderBot i := x
          refine DirectedRingLattice.Meadow.ext rfl (heq_of_eq ?_)
          change Ideal.Quotient.mk (@constIdeal R _ _ _ (boundedOrder S).toOrderBot i)
            (Quotient.liftOn' x' id _) = x'
          exact Quotient.inductionOn' x' fun _ ↦ rfl
      map_zero' := by
        rcases subsingleton_or_nontrivial S with _ | _
        · rw [MonoidProductMeadow.zero_def_of_subsingleton]
          exact bot_meadow_ext rfl (Subsingleton.elim (1 : S) 0)
        · rw [MonoidProductMeadow.zero_def]
          exact DirectedRingLattice.Meadow.ext htop (heq_of_eq rfl)
      map_one' := by
        rcases subsingleton_or_nontrivial S with _ | _
        · rw [MonoidProductMeadow.one_def_of_subsingleton]
          exact bot_meadow_ext rfl (Subsingleton.elim (1 : S) 0)
        · rw [MonoidProductMeadow.one_def]
          exact DirectedRingLattice.Meadow.ext htop (heq_of_eq rfl)
      map_add' := fun u v ↦ by
        cases u with
        | none =>
          rw [MonoidProductMeadow.none_add]
          cases v with
          | none => exact bot_meadow_ext rfl (bot_inf_eq ⊥)
          | some q => exact bot_meadow_ext rfl (bot_inf_eq _)
        | some p => cases v with
          | none =>
            rw [MonoidProductMeadow.add_none]
            exact bot_meadow_ext rfl (inf_bot_eq _)
          | some q =>
            by_cases hpq : p.2.1 * q.2.1 = 0
            · have hinf : (equiv S p.2.1) ⊓ (equiv S q.2.1) = ⊥ := hpq
              have hadd : some p + some q = (none : MonoidProductMeadow R S) := by
                change MonoidProductMeadow.addOp (some p) (some q) = none
                simp [MonoidProductMeadow.addOp, hpq]
              rw [hadd]
              exact bot_meadow_ext rfl hinf
            · have hinf : (equiv S p.2.1) ⊓ (equiv S q.2.1) ≠ ⊥ := hpq
              have hadd : some p + some q =
                  (some (p.1 + q.1, ⟨p.2.1 * q.2.1, hpq⟩) : MonoidProductMeadow R S) := by
                change MonoidProductMeadow.addOp (some p) (some q) = _
                simp [MonoidProductMeadow.addOp, hpq]
              rw [hadd]
              exact DirectedRingLattice.Meadow.ext rfl (heq_of_eq rfl)
      map_mul' := fun u v ↦ by
        cases u with
        | none =>
          rw [MonoidProductMeadow.none_mul]
          cases v with
          | none => exact bot_meadow_ext rfl (bot_inf_eq ⊥)
          | some q => exact bot_meadow_ext rfl (bot_inf_eq _)
        | some p => cases v with
          | none =>
            rw [MonoidProductMeadow.mul_none]
            exact bot_meadow_ext rfl (inf_bot_eq _)
          | some q =>
            by_cases hpq : p.2.1 * q.2.1 = 0
            · have hinf : (equiv S p.2.1) ⊓ (equiv S q.2.1) = ⊥ := hpq
              have hmul : some p * some q = (none : MonoidProductMeadow R S) := by
                change MonoidProductMeadow.mulOp (some p) (some q) = none
                simp [MonoidProductMeadow.mulOp, hpq]
              rw [hmul]
              exact bot_meadow_ext rfl hinf
            · have hinf : (equiv S p.2.1) ⊓ (equiv S q.2.1) ≠ ⊥ := hpq
              have hmul : some p * some q =
                  (some (p.1 * q.1, ⟨p.2.1 * q.2.1, hpq⟩) : MonoidProductMeadow R S) := by
                change MonoidProductMeadow.mulOp (some p) (some q) = _
                simp [MonoidProductMeadow.mulOp, hpq]
              rw [hmul]
              exact DirectedRingLattice.Meadow.ext rfl (heq_of_eq rfl) }

end IdemMonoidWithZeroOrder

end PreMeadow

end arxiv_2407_08375
end Papers
