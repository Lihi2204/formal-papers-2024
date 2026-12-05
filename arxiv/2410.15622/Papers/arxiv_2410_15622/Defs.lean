module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro García-Sánchez, Salvatore Tringali,
   "Semigroups of ideals and isomorphism problems", arXiv:2410.15622,
   https://arxiv.org/abs/2410.15622, DOI: https://doi.org/10.1090/proc/17122. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Automorphism
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Monoid
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import PaperLib.Algebra.MonoidFactorization.Noncommutative
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic

import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Core Definitions for Semigroups of Ideals and Isomorphism Problems

This module defines the fundamental carriers and predicates used in the formalization of
García-Sánchez and Tringali, *Semigroups of ideals and isomorphism problems* (`arXiv:2410.15622`):
global isomorphism (`GloballyIsomorphic`), unitization (`Unitization`), the ideal semigroup
$\mathfrak{I}(S)$ (`IdealSemigroup`), finitely generated and principal ideal subsemigroups
$\mathfrak{I}_{\mathrm{fin}}(S)$ (`fgIdealSubsemigroup`) and $\mathfrak{P}(S)$
(`principalIdealSubsemigroup`), duo, Archimedean, strongly Archimedean, reduced, and
finitely-generated-up-to-units semigroups/monoids, divisibility and associatedness, the reduced
quotient $S_{\mathrm{red}}$ (`ReducedQuotient`), and divisor-closed subsemigroups and closures
$\llbracket X \rrbracket_S$ (`IsDivisorClosed`, `divisorClosedClosure`). The unit-cancellative
monoid predicate `Monoid.IsUnitCancellativeMonoid` is reused from `PaperLib`.

## Main declarations

- `GloballyIsomorphic`: two semigroups have isomorphic large power semigroups.
- `Unitization`: canonical unitization $\widehat{S}$ of a semigroup $S$, returning a monoid
  isomorphic to $S$ when $S$ already has a two-sided identity and $S^1$ otherwise.
- `IdealSemigroup`: the semigroup (and monoid, for monoids) of non-empty two-sided ideals of $S$.
- `fgIdealSubsemigroup`, `principalIdealSubsemigroup`: $\mathfrak{I}_{\mathrm{fin}}(S)$ and
  $\mathfrak{P}(S)$.
- `IsDuo`, `IsArchimedean`, `IsStronglyArchimedean`, `IsReducedMonoid`, `IsFGUpToUnits`:
  structural semigroup and monoid properties.
- `SemigroupDvd`, `IsAssociated`, `reducedCon`, `ReducedQuotient`: divisibility preorder,
  associatedness, and reduced quotient $S_{\mathrm{red}}$.
- `IsDivisorClosed`, `divisorClosedClosure`: divisor-closed subsemigroups and generated closures.

## Source correspondence

- `main.tex` (arXiv:2410.15622):
  - Section 1: `GloballyIsomorphic`, `IsTwoSidedId`, `IdealSemigroup`,
    `Unitization`, `IsFGTwoSidedIdeal`, `IsPrincipalTwoSidedIdeal`, `fgIdealSubsemigroup`,
    `principalIdealSubsemigroup`, `IsDuo`, `IsArchimedean`, `IsStronglyArchimedean`,
    `IsReducedMonoid`.
  - Section 2 (unlabeled section in `main.tex:234`): `SemigroupDvd`, `IsAssociated`,
    `reducedCon`, `ReducedQuotient`, `IsDivisorClosed`, `divisorClosedClosure` (using
    `Monoid.IsUnitCancellativeMonoid` from
    `PaperLib.Algebra.MonoidFactorization.Noncommutative`).
  - Section 3: `IsFGUpToUnits`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for Remarks 9(5) in `Prelim.lean`.
-/

public section

namespace Papers.arxiv_2410_15622

open scoped Pointwise

/-! ### Global isomorphism and unitization -/

section GlobalAndUnitization

/-- Two semigroups `H` and `K` are *globally isomorphic* if their large power semigroups
`PowerSemigroup H` and `PowerSemigroup K` are isomorphic. -/
def GloballyIsomorphic (H K : Type*) [Mul H] [Mul K] : Prop :=
  Nonempty (PowerSemigroup H ≃* PowerSemigroup K)

theorem globallyIsomorphic_def (H K : Type*) [Mul H] [Mul K] :
    GloballyIsomorphic H K = Nonempty (PowerSemigroup H ≃* PowerSemigroup K) := by rfl

@[simp, grind =] theorem globallyIsomorphic_iff {H K : Type*} [Mul H] [Mul K] :
    GloballyIsomorphic H K ↔ Nonempty (PowerSemigroup H ≃* PowerSemigroup K) := Iff.rfl

/-- An element `e : S` is a *two-sided identity* of `S` if `e * x = x` and `x * e = x` for all
`x : S`. -/
def IsTwoSidedId {S : Type*} [Mul S] (e : S) : Prop :=
  ∀ x : S, e * x = x ∧ x * e = x

theorem isTwoSidedId_def {S : Type*} [Mul S] (e : S) :
    IsTwoSidedId e = ∀ x : S, e * x = x ∧ x * e = x := by rfl

@[simp, grind =] theorem isTwoSidedId_iff {S : Type*} [Mul S] {e : S} :
    IsTwoSidedId e ↔ ∀ x : S, e * x = x ∧ x * e = x := Iff.rfl

theorem IsTwoSidedId.unique {S : Type*} [Mul S] {e₁ e₂ : S}
    (h₁ : IsTwoSidedId e₁) (h₂ : IsTwoSidedId e₂) : e₁ = e₂ :=
  ((h₂ e₁).2).symm.trans (h₁ e₂).1

private def unitizeRel (S : Type*) [Semigroup S] (u v : WithOne S) : Prop :=
  u = v ∨ ∃ e : S, IsTwoSidedId e ∧
    ((u = 1 ∧ v = (e : WithOne S)) ∨ (u = (e : WithOne S) ∧ v = 1))

private lemma unitizeRel_equivalence (S : Type*) [Semigroup S] : Equivalence (unitizeRel S) where
  refl x := Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  trans := by
    rintro x y z (rfl | ⟨e₁, he₁, hxy⟩) (rfl | ⟨e₂, he₂, hyz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e₂, he₂, hyz⟩
    · exact Or.inr ⟨e₁, he₁, hxy⟩
    · have hee : e₁ = e₂ := he₁.unique he₂
      subst hee
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1
      · exact Or.inl h2.symm
      · exact Or.inl h2.symm
      · cases h1

private lemma unitizeRel_mul_aux {S : Type*} [Semigroup S] {e : S} (he : IsTwoSidedId e)
    (w : WithOne S) :
    unitizeRel S (w * 1) (w * (e : WithOne S)) ∧ unitizeRel S (1 * w) ((e : WithOne S) * w) := by
  cases w with
  | one =>
    rw [one_mul, mul_one]
    exact ⟨Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
  | coe s =>
    rw [mul_one, one_mul, ← WithOne.coe_mul, ← WithOne.coe_mul, (he s).2, (he s).1]
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- The congruence on `WithOne S` identifying `1` with any existing two-sided identity of `S`. -/
def unitizeCon (S : Type*) [Semigroup S] : Con (WithOne S) where
  r := unitizeRel S
  iseqv := unitizeRel_equivalence S
  mul' := by
    intro a b c d hab hcd
    have h1 : unitizeRel S (a * c) (b * c) := by
      rcases hab with rfl | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact (unitizeRel_mul_aux he c).2
      · exact (unitizeRel_equivalence S).symm (unitizeRel_mul_aux he c).2
    have h2 : unitizeRel S (b * c) (b * d) := by
      rcases hcd with rfl | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact (unitizeRel_mul_aux he b).1
      · exact (unitizeRel_equivalence S).symm (unitizeRel_mul_aux he b).1
    exact (unitizeRel_equivalence S).trans h1 h2

/-- Canonical unitization $\widehat{S}$ of a semigroup `S`: the quotient of `WithOne S` that
identifies the adjoined identity with an existing two-sided identity of `S` when one exists. -/
@[expose] def Unitization (S : Type*) [Semigroup S] : Type _ :=
  (unitizeCon S).Quotient

namespace Unitization

theorem unitization_def (S : Type*) [Semigroup S] :
    Unitization S = (unitizeCon S).Quotient := by rfl

variable {S : Type*} [Semigroup S]

instance instMonoid : Monoid (Unitization S) :=
  inferInstanceAs (Monoid (unitizeCon S).Quotient)

/-- Canonical embedding `S →ₙ* Unitization S`. -/
def coe : S →ₙ* Unitization S where
  toFun s := ((s : WithOne S) : (unitizeCon S).Quotient)
  map_mul' a b := by
    change (((a * b : S) : WithOne S) : (unitizeCon S).Quotient) =
      ((a : WithOne S) : (unitizeCon S).Quotient) *
        ((b : WithOne S) : (unitizeCon S).Quotient)
    rw [WithOne.coe_mul, Con.coe_mul]

theorem coe_def (s : S) : coe s = ((s : WithOne S) : (unitizeCon S).Quotient) := by rfl

@[simp, grind =] theorem coe_mul (a b : S) : coe (a * b) = coe a * coe b :=
  map_mul coe a b

@[simp, grind =] theorem coe_ppow (a : S) (n : ℕ+) :
    coe (Semigroup.ppow a n) = coe a ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih => rw [PNat.add_coe, PNat.one_coe, Semigroup.ppow_succ, coe_mul, ih, pow_succ]

theorem coe_injective : Function.Injective (coe : S → Unitization S) := by
  intro a b hab
  change ((a : WithOne S) : (unitizeCon S).Quotient) =
    ((b : WithOne S) : (unitizeCon S).Quotient) at hab
  have hr : unitizeRel S (a : WithOne S) (b : WithOne S) := (Con.eq (unitizeCon S)).mp hab
  rcases hr with h | ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact WithOne.coe_inj.mp h
  · exact absurd h1 WithOne.coe_ne_one
  · exact absurd h2 WithOne.coe_ne_one

@[simp, grind =] theorem coe_inj {a b : S} : coe a = coe b ↔ a = b :=
  coe_injective.eq_iff

theorem one_eq_coe_iff {e : S} : (1 : Unitization S) = coe e ↔ IsTwoSidedId e := by
  change ((1 : WithOne S) : (unitizeCon S).Quotient) =
    ((e : WithOne S) : (unitizeCon S).Quotient) ↔ IsTwoSidedId e
  rw [Con.eq]
  constructor
  · rintro (h1 | ⟨e', he', ⟨_, h2⟩ | ⟨h1, _⟩⟩)
    · exact absurd h1 WithOne.one_ne_coe
    · cases WithOne.coe_inj.mp h2; exact he'
    · exact absurd h1.symm WithOne.coe_ne_one
  · intro he
    exact Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem eq_one_or_exists_coe (u : Unitization S) : u = 1 ∨ ∃ s : S, u = coe s := by
  induction u using Con.induction_on with
  | _ x =>
    cases x with
    | one => exact Or.inl Con.coe_one
    | coe s => exact Or.inr ⟨s, rfl⟩

/-- If `H` is already a monoid, `Unitization.coe` upgrades to a monoid isomorphism
`H ≃* Unitization H`. -/
def monoidMulEquiv (H : Type*) [Monoid H] : H ≃* Unitization H where
  toFun := coe
  invFun := Quotient.lift (WithOne.recOneCoe 1 id) fun a b hab ↦ by
    rcases hab with rfl | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · dsimp only [WithOne.recOneCoe, id]; exact (he 1).1.symm.trans (mul_one e)
    · dsimp only [WithOne.recOneCoe, id]; exact ((he 1).1.symm.trans (mul_one e)).symm
  left_inv a := rfl
  right_inv u := by
    rcases eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩
    · symm
      exact one_eq_coe_iff.mpr fun x ↦ ⟨one_mul x, mul_one x⟩
    · rfl
  map_mul' := coe_mul

@[simp, grind =] theorem monoidMulEquiv_apply {H : Type*} [Monoid H] (h : H) :
    monoidMulEquiv H h = coe h := by rfl

@[simp, grind =] theorem monoidMulEquiv_symm_coe {H : Type*} [Monoid H] (h : H) :
    (monoidMulEquiv H).symm (coe h) = h :=
  (monoidMulEquiv H).symm_apply_apply h

@[simp, grind =] theorem monoidMulEquiv_symm_one {H : Type*} [Monoid H] :
    (monoidMulEquiv H).symm 1 = 1 :=
  map_one (monoidMulEquiv H).symm

/-- If `S` has no two-sided identity, `Unitization S` is isomorphic to `WithOne S`. -/
def withOneMulEquiv (hno : ¬ ∃ e : S, IsTwoSidedId e) : WithOne S ≃* Unitization S where
  toFun x := (x : (unitizeCon S).Quotient)
  invFun := Quotient.lift id fun a b hab ↦ by
    rcases hab with rfl | ⟨e, he, _⟩
    · rfl
    · exact absurd ⟨e, he⟩ hno
  left_inv x := rfl
  right_inv u := by
    induction u using Con.induction_on with
    | _ x => rfl
  map_mul' a b := Con.coe_mul a b

@[simp, grind =] theorem withOneMulEquiv_coe (hno : ¬ ∃ e : S, IsTwoSidedId e) (s : S) :
    withOneMulEquiv hno (s : WithOne S) = coe s := by rfl

@[simp, grind =] theorem withOneMulEquiv_symm_coe (hno : ¬ ∃ e : S, IsTwoSidedId e) (s : S) :
    (withOneMulEquiv hno).symm (coe s) = (s : WithOne S) := by rfl

/-- Lifting a semigroup isomorphism `e : S ≃* T` to `Unitization S ≃* Unitization T`. -/
def congr {T : Type*} [Semigroup T] (e : S ≃* T) : Unitization S ≃* Unitization T where
  toFun := Quotient.lift (fun x : WithOne S ↦
      ((WithOne.map e.toMulHom x : WithOne T) : (unitizeCon T).Quotient)) fun a b hab ↦ by
    rcases hab with rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · refine (Con.eq (unitizeCon T)).mpr (Or.inr ⟨e u, fun y ↦ ?_, Or.inl ⟨rfl, rfl⟩⟩)
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, (hu x).1, (hu x).2]
      exact ⟨rfl, rfl⟩
    · refine (Con.eq (unitizeCon T)).mpr (Or.inr ⟨e u, fun y ↦ ?_, Or.inr ⟨rfl, rfl⟩⟩)
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, (hu x).1, (hu x).2]
      exact ⟨rfl, rfl⟩
  invFun := Quotient.lift (fun x : WithOne T ↦
      ((WithOne.map e.symm.toMulHom x : WithOne S) : (unitizeCon S).Quotient))
    fun a b hab ↦ by
      rcases hab with rfl | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · refine (Con.eq (unitizeCon S)).mpr (Or.inr ⟨e.symm u, fun y ↦ ?_, Or.inl ⟨rfl, rfl⟩⟩)
        obtain ⟨x, rfl⟩ := e.symm.surjective y
        rw [← map_mul, ← map_mul, (hu x).1, (hu x).2]
        exact ⟨rfl, rfl⟩
      · refine (Con.eq (unitizeCon S)).mpr (Or.inr ⟨e.symm u, fun y ↦ ?_, Or.inr ⟨rfl, rfl⟩⟩)
        obtain ⟨x, rfl⟩ := e.symm.surjective y
        rw [← map_mul, ← map_mul, (hu x).1, (hu x).2]
        exact ⟨rfl, rfl⟩
  left_inv x := by
    induction x using Con.induction_on with
    | _ w =>
      cases w with
      | one => rfl
      | coe s => change coe (e.symm (e s)) = coe s; simp
  right_inv y := by
    induction y using Con.induction_on with
    | _ w =>
      cases w with
      | one => rfl
      | coe t => change coe (e (e.symm t)) = coe t; simp
  map_mul' x y := by
    induction x using Con.induction_on with
    | _ wx =>
      induction y using Con.induction_on with
      | _ wy =>
        change ((WithOne.map e.toMulHom (wx * wy) : WithOne T) : (unitizeCon T).Quotient) =
          ((WithOne.map e.toMulHom wx : WithOne T) : (unitizeCon T).Quotient) *
            ((WithOne.map e.toMulHom wy : WithOne T) : (unitizeCon T).Quotient)
        cases wx <;> cases wy
        · rw [one_mul]; change (1 : Unitization T) = 1 * 1; rw [one_mul]
        · rw [one_mul]; change coe (e _) = 1 * coe (e _); rw [one_mul]
        · rw [mul_one]; change coe (e _) = coe (e _) * 1; rw [mul_one]
        · rw [← WithOne.coe_mul]; change coe (e _) = coe (e _) * coe (e _); rw [map_mul, coe_mul]

@[simp, grind =] theorem congr_coe {T : Type*} [Semigroup T] (e : S ≃* T) (s : S) :
    congr e (coe s) = coe (e s) := by rfl

@[simp, grind =] theorem congr_symm_coe {T : Type*} [Semigroup T] (e : S ≃* T) (t : T) :
    (congr e).symm (coe t) = coe (e.symm t) := by rfl

private lemma isCancelMul_of_monoid (H : Type*) [Monoid H] [IsCancelMul H] :
    IsCancelMul (Unitization H) :=
  (monoidMulEquiv H).symm.injective.isCancelMul _
    (fun x y ↦ map_mul (monoidMulEquiv H).symm x y)

/-- If `S` is cancellative, then its unitization `Unitization S` is cancellative. -/
theorem isCancelMul [IsCancelMul S] : IsCancelMul (Unitization S) := by
  by_cases h : ∃ e : S, IsTwoSidedId e
  · obtain ⟨e, he⟩ := h
    let m : Monoid S :=
      { one := e
        one_mul := fun x ↦ (he x).1
        mul_one := fun x ↦ (he x).2 }
    exact @isCancelMul_of_monoid S m ‹IsCancelMul S›
  · have hm : IsCancelMul (WithOne S) :=
      { mul_left_cancel := fun a b c hab ↦ by
          dsimp only at hab
          cases a with
          | one => simpa only [one_mul] using hab
          | coe x =>
            cases b with
            | one =>
              cases c with
              | one => rfl
              | coe z =>
                exfalso
                rw [mul_one, ← WithOne.coe_mul] at hab
                have hxz : x = x * z := WithOne.coe_inj.mp hab
                have hzl : ∀ w : S, z * w = w := fun w ↦ by
                  apply mul_left_cancel (a := x)
                  rw [← mul_assoc, ← hxz]
                refine h ⟨z, fun w ↦ ⟨hzl w, ?_⟩⟩
                apply mul_right_cancel (b := z)
                rw [mul_assoc, hzl z]
            | coe y =>
              cases c with
              | one =>
                exfalso
                rw [mul_one, ← WithOne.coe_mul] at hab
                have hxy : x * y = x := WithOne.coe_inj.mp hab
                have hyl : ∀ w : S, y * w = w := fun w ↦ by
                  apply mul_left_cancel (a := x)
                  rw [← mul_assoc, hxy]
                refine h ⟨y, fun w ↦ ⟨hyl w, ?_⟩⟩
                apply mul_right_cancel (b := y)
                rw [mul_assoc, hyl y]
              | coe z =>
                rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hab
                exact congrArg WithOne.coe (mul_left_cancel hab)
        mul_right_cancel := fun a b c hab ↦ by
          dsimp only at hab
          cases a with
          | one => simpa only [mul_one] using hab
          | coe z =>
            cases b with
            | one =>
              cases c with
              | one => rfl
              | coe y =>
                exfalso
                rw [one_mul, ← WithOne.coe_mul] at hab
                have hyz : z = y * z := WithOne.coe_inj.mp hab
                have hyr : ∀ w : S, w * y = w := fun w ↦ by
                  apply mul_right_cancel (b := z)
                  rw [mul_assoc, ← hyz]
                refine h ⟨y, fun w ↦ ⟨?_, hyr w⟩⟩
                apply mul_left_cancel (a := y)
                rw [← mul_assoc, hyr y]
            | coe x =>
              cases c with
              | one =>
                exfalso
                rw [one_mul, ← WithOne.coe_mul] at hab
                have hxz : x * z = z := WithOne.coe_inj.mp hab
                have hxr : ∀ w : S, w * x = w := fun w ↦ by
                  apply mul_right_cancel (b := z)
                  rw [mul_assoc, hxz]
                refine h ⟨x, fun w ↦ ⟨?_, hxr w⟩⟩
                apply mul_left_cancel (a := x)
                rw [← mul_assoc, hxr x]
              | coe y =>
                rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hab
                exact congrArg WithOne.coe (mul_right_cancel hab) }
    exact (withOneMulEquiv h).symm.injective.isCancelMul _
      (fun x y ↦ map_mul (withOneMulEquiv h).symm x y)

end Unitization

end GlobalAndUnitization

/-! ### Semigroup ideals, ideal semigroups, and finitely generated / principal ideals -/

section IdealSemigroup

/-- The ideal semigroup $\mathfrak{I}(S)$ of a semigroup `S`, consisting of all non-empty
two-sided ideals of `S` under setwise multiplication. -/
@[expose] def IdealSemigroup (S : Type*) [Semigroup S] : Type _ :=
  {I : PowerSemigroup S // Semigroup.IsTwoSidedIdeal (I : Set S)}

namespace IdealSemigroup

theorem idealSemigroup_def (S : Type*) [Semigroup S] :
    IdealSemigroup S = {I : PowerSemigroup S // Semigroup.IsTwoSidedIdeal (I : Set S)} := by rfl

variable {S : Type*} [Semigroup S]

/-- Construct an element of `IdealSemigroup S` from a non-empty two-sided ideal. -/
def mk (I : PowerSemigroup S) (hI : Semigroup.IsTwoSidedIdeal (I : Set S)) : IdealSemigroup S :=
  ⟨I, hI⟩

theorem mk_def (I : PowerSemigroup S) (hI : Semigroup.IsTwoSidedIdeal (I : Set S)) :
    mk I hI = ⟨I, hI⟩ := by rfl

/-- Underlying `PowerSemigroup S` element of an ideal. -/
def val (I : IdealSemigroup S) : PowerSemigroup S := I.1

instance instSetLike : SetLike (IdealSemigroup S) S where
  coe I := (I.1 : Set S)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

instance instPartialOrder : PartialOrder (IdealSemigroup S) :=
  .ofSetLike (IdealSemigroup S)

@[ext] theorem ext {I J : IdealSemigroup S} (h : ∀ x : S, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

@[simp, grind =] theorem val_mk (I : PowerSemigroup S)
    (hI : Semigroup.IsTwoSidedIdeal (I : Set S)) : (mk I hI).val = I := by rfl

@[simp, grind =] theorem coe_mk (I : PowerSemigroup S)
    (hI : Semigroup.IsTwoSidedIdeal (I : Set S)) : ((mk I hI : IdealSemigroup S) : Set S) = I :=
  by rfl

@[simp, grind =] theorem mem_mk {I : PowerSemigroup S}
    {hI : Semigroup.IsTwoSidedIdeal (I : Set S)} {x : S} :
    x ∈ mk I hI ↔ x ∈ I := by rfl

@[simp, grind =] theorem coe_val (I : IdealSemigroup S) : (I.val : Set S) = (I : Set S) := by rfl

@[simp, grind =] theorem mem_val {I : IdealSemigroup S} {x : S} : x ∈ I.val ↔ x ∈ I := by rfl

theorem coe_nonempty (I : IdealSemigroup S) : (I : Set S).Nonempty :=
  I.1.coe_nonempty

theorem isTwoSidedIdeal (I : IdealSemigroup S) : Semigroup.IsTwoSidedIdeal (I : Set S) :=
  I.2

theorem mul_mem_left (I : IdealSemigroup S) (s : S) {x : S} (hx : x ∈ I) : s * x ∈ I :=
  I.2.mul_left s hx

theorem mul_mem_right (I : IdealSemigroup S) {x : S} (hx : x ∈ I) (s : S) : x * s ∈ I :=
  I.2.mul_right hx s

instance instNonempty [Nonempty S] : Nonempty (IdealSemigroup S) :=
  ⟨mk ⟨Set.univ, Set.univ_nonempty⟩ Semigroup.isTwoSidedIdeal_univ⟩

instance instMul : Mul (IdealSemigroup S) where
  mul I J := ⟨I.1 * J.1, by
    rw [PowerSemigroup.coe_mul]
    constructor
    · rintro s _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨s * x, I.mul_mem_left s hx, y, hy, mul_assoc s x y⟩
    · rintro _ s ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, y * s, J.mul_mem_right hy s, (mul_assoc x y s).symm⟩⟩

@[simp, grind =] theorem val_mul (I J : IdealSemigroup S) : (I * J).val = I.val * J.val := by rfl

@[simp, grind =] theorem coe_mul (I J : IdealSemigroup S) :
    ((I * J : IdealSemigroup S) : Set S) = (I : Set S) * (J : Set S) := by rfl

@[simp, grind =] theorem mem_mul {I J : IdealSemigroup S} {z : S} :
    z ∈ I * J ↔ ∃ x ∈ I, ∃ y ∈ J, x * y = z := by
  change z ∈ (I : Set S) * (J : Set S) ↔ _
  exact Set.mem_mul

instance instSemigroup : Semigroup (IdealSemigroup S) where
  mul_assoc I J K := SetLike.coe_injective (by simp only [coe_mul, mul_assoc])

instance instCommSemigroup {C : Type*} [CommSemigroup C] :
    CommSemigroup (IdealSemigroup C) where
  mul_comm I J := SetLike.coe_injective (by
    change ((I * J : IdealSemigroup C) : Set C) = ((J * I : IdealSemigroup C) : Set C)
    simp only [coe_mul, mul_comm])

/-- Canonical embedding of `IdealSemigroup S` into `PowerSemigroup S`. -/
def toPowerSemigroup : IdealSemigroup S →ₙ* PowerSemigroup S where
  toFun := val
  map_mul' _ _ := rfl

theorem toPowerSemigroup_def (I : IdealSemigroup S) : toPowerSemigroup I = I.val := by rfl

@[simp, grind =] theorem toPowerSemigroup_apply (I : IdealSemigroup S) :
    toPowerSemigroup I = I.val := by rfl

theorem toPowerSemigroup_injective : Function.Injective (toPowerSemigroup : IdealSemigroup S →
    PowerSemigroup S) :=
  fun _ _ h ↦ Subtype.ext h

/-- The universal ideal `Set.univ` of a semigroup `S`. -/
def topIdeal [Nonempty S] : IdealSemigroup S :=
  mk ⟨Set.univ, Set.univ_nonempty⟩ Semigroup.isTwoSidedIdeal_univ

theorem topIdeal_def [Nonempty S] :
    (topIdeal : IdealSemigroup S) =
      mk ⟨Set.univ, Set.univ_nonempty⟩ Semigroup.isTwoSidedIdeal_univ := by rfl

@[simp, grind =] theorem coe_topIdeal [Nonempty S] :
    ((topIdeal : IdealSemigroup S) : Set S) = Set.univ := by rfl

@[simp] theorem mem_topIdeal [Nonempty S] (x : S) : x ∈ (topIdeal : IdealSemigroup S) := by
  change x ∈ (Set.univ : Set S)
  exact Set.mem_univ x

instance instOne {H : Type*} [Monoid H] : One (IdealSemigroup H) where
  one := topIdeal

@[simp, grind =] theorem coe_one {H : Type*} [Monoid H] :
    ((1 : IdealSemigroup H) : Set H) = Set.univ := by rfl

@[simp] theorem mem_one {H : Type*} [Monoid H] (x : H) : x ∈ (1 : IdealSemigroup H) := by
  change x ∈ (Set.univ : Set H)
  exact Set.mem_univ x

instance instMonoid {H : Type*} [Monoid H] : Monoid (IdealSemigroup H) where
  mul_assoc := mul_assoc
  one_mul I := ext fun x ↦ ⟨fun hx ↦ by
      rcases mem_mul.mp hx with ⟨h, _, y, hy, rfl⟩
      exact I.mul_mem_left h hy,
    fun hx ↦ mem_mul.mpr ⟨1, mem_one 1, x, hx, one_mul x⟩⟩
  mul_one I := ext fun x ↦ ⟨fun hx ↦ by
      rcases mem_mul.mp hx with ⟨y, hy, h, _, rfl⟩
      exact I.mul_mem_right hy h,
    fun hx ↦ mem_mul.mpr ⟨x, hx, 1, mem_one 1, mul_one x⟩⟩

instance instCommMonoid {H : Type*} [CommMonoid H] : CommMonoid (IdealSemigroup H) where
  mul_comm := mul_comm

theorem coe_pow_of_pos {H : Type*} [Monoid H] (I : IdealSemigroup H) {n : ℕ} (hn : 0 < n) :
    ((I ^ n : IdealSemigroup H) : Set H) = (I : Set H) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, pow_one]
  | succ k _ ih =>
    conv_lhs => rw [pow_succ, coe_mul, ih]
    rw [pow_succ]

@[grind =] theorem coe_ppow {H : Type*} [Monoid H] (I : IdealSemigroup H) (n : ℕ+) :
    ((I ^ (n : ℕ) : IdealSemigroup H) : Set H) = (I : Set H) ^ (n : ℕ) :=
  coe_pow_of_pos I n.pos

/-- Functorial isomorphism of ideal semigroups induced by a semigroup isomorphism. -/
def congr {T : Type*} [Semigroup T] (e : S ≃* T) : IdealSemigroup S ≃* IdealSemigroup T where
  toFun I := mk (PowerSemigroup.congr e I.val) (by
    rw [PowerSemigroup.coe_congr]
    constructor
    · rintro t _ ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := e.surjective t
      exact ⟨s * x, I.mul_mem_left s (mem_val.mp hx), map_mul e s x⟩
    · rintro _ t ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := e.surjective t
      exact ⟨x * s, I.mul_mem_right (mem_val.mp hx) s, map_mul e x s⟩)
  invFun J := mk (PowerSemigroup.congr e.symm J.val) (by
    rw [PowerSemigroup.coe_congr]
    constructor
    · rintro s _ ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := e.symm.surjective s
      exact ⟨t * y, J.mul_mem_left t (mem_val.mp hy), map_mul e.symm t y⟩
    · rintro _ s ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := e.symm.surjective s
      exact ⟨y * t, J.mul_mem_right (mem_val.mp hy) t, map_mul e.symm y t⟩)
  left_inv I := Subtype.ext (by
    change (mk (PowerSemigroup.congr e.symm (mk (PowerSemigroup.congr e I.val) _).val) _).val =
      I.val
    rw [val_mk, val_mk, ← PowerSemigroup.congr_symm, MulEquiv.symm_apply_apply])
  right_inv J := Subtype.ext (by
    change (mk (PowerSemigroup.congr e (mk (PowerSemigroup.congr e.symm J.val) _).val) _).val =
      J.val
    rw [val_mk, val_mk, ← PowerSemigroup.congr_symm, MulEquiv.apply_symm_apply])
  map_mul' I₁ I₂ := Subtype.ext (by
    change (mk (PowerSemigroup.congr e (I₁ * I₂).val) _).val =
      (mk (PowerSemigroup.congr e I₁.val) _ * mk (PowerSemigroup.congr e I₂.val) _).val
    simp only [val_mk, val_mul, map_mul])

@[simp, grind =] theorem val_congr {T : Type*} [Semigroup T] (e : S ≃* T) (I : IdealSemigroup S) :
    (congr e I).val = PowerSemigroup.congr e I.val := by rfl

@[simp, grind =] theorem coe_congr {T : Type*} [Semigroup T] (e : S ≃* T) (I : IdealSemigroup S) :
    ((congr e I : IdealSemigroup T) : Set T) = e '' (I : Set S) := by
  rw [← coe_val, val_congr, PowerSemigroup.coe_congr, coe_val]

@[simp, grind =] theorem mem_congr {T : Type*} [Semigroup T] (e : S ≃* T)
    {I : IdealSemigroup S} {y : T} : y ∈ congr e I ↔ ∃ x ∈ I, e x = y := by
  simp [← SetLike.mem_coe]

end IdealSemigroup

/-- The two-sided ideal $\widehat{S} X \widehat{S}$ generated by a non-empty subset `X` of a
semigroup `S`. -/
def idealSpan (S : Type*) [Semigroup S] (X : Set S) (hX : X.Nonempty) : IdealSemigroup S :=
  let P : PowerSemigroup S :=
    ⟨{z : S | ∃ u v : Unitization S, ∃ x ∈ X, (Unitization.coe z : Unitization S) =
        u * Unitization.coe x * v},
      let ⟨x, hx⟩ := hX
      ⟨x, 1, 1, x, hx, by rw [one_mul, mul_one]⟩⟩
  IdealSemigroup.mk P (by
    constructor
    · rintro s _ ⟨u, v, x, hx, hz⟩
      exact ⟨Unitization.coe s * u, v, x, hx, by
        rw [Unitization.coe_mul, hz]
        simp only [mul_assoc]⟩
    · rintro _ s ⟨u, v, x, hx, hz⟩
      exact ⟨u, v * Unitization.coe s, x, hx, by
        rw [Unitization.coe_mul, hz]
        simp only [mul_assoc]⟩)

theorem idealSpan_def (S : Type*) [Semigroup S] (X : Set S) (hX : X.Nonempty) :
    (idealSpan S X hX : Set S) =
      {z : S | ∃ u v : Unitization S, ∃ x ∈ X, (Unitization.coe z : Unitization S) =
        u * Unitization.coe x * v} := by rfl

@[simp, grind =] theorem mem_idealSpan_iff {S : Type*} [Semigroup S] {X : Set S}
    {hX : X.Nonempty} {z : S} :
    z ∈ idealSpan S X hX ↔ ∃ u v : Unitization S, ∃ x ∈ X,
      (Unitization.coe z : Unitization S) = u * Unitization.coe x * v := by rfl

theorem subset_idealSpan {S : Type*} [Semigroup S] {X : Set S} (hX : X.Nonempty) :
    X ⊆ (idealSpan S X hX : Set S) :=
  fun x hx ↦ mem_idealSpan_iff.mpr ⟨1, 1, x, hx, by rw [one_mul, mul_one]⟩

theorem idealSpan_le_iff {S : Type*} [Semigroup S] {X : Set S} {hX : X.Nonempty}
    {I : IdealSemigroup S} : idealSpan S X hX ≤ I ↔ X ⊆ (I : Set S) := by
  constructor
  · intro h
    exact (subset_idealSpan hX).trans h
  · intro hXI z hz
    rw [mem_idealSpan_iff] at hz
    rcases hz with ⟨u, v, x, hx, h⟩
    have hxI : x ∈ I := hXI hx
    rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩ <;>
      rcases Unitization.eq_one_or_exists_coe v with rfl | ⟨t, rfl⟩
    · rw [one_mul, mul_one, Unitization.coe_inj] at h
      simpa only [h] using hxI
    · rw [one_mul, ← Unitization.coe_mul, Unitization.coe_inj] at h
      simpa only [h] using I.mul_mem_right hxI t
    · rw [mul_one, ← Unitization.coe_mul, Unitization.coe_inj] at h
      simpa only [h] using I.mul_mem_left s hxI
    · rw [← Unitization.coe_mul, ← Unitization.coe_mul, Unitization.coe_inj] at h
      simpa only [h] using I.mul_mem_right (I.mul_mem_left s hxI) t

/-- In a monoid `H`, `idealSpan H X hX` consists of all products `u * x * v` with `x ∈ X` and
`u, v : H`. -/
theorem mem_idealSpan_monoid_iff {H : Type*} [Monoid H] {X : Set H} {hX : X.Nonempty} {z : H} :
    z ∈ idealSpan H X hX ↔ ∃ x ∈ X, ∃ u v : H, z = u * x * v := by
  rw [mem_idealSpan_iff]
  constructor
  · rintro ⟨u, v, x, hx, h⟩
    refine ⟨x, hx, (Unitization.monoidMulEquiv H).symm u,
      (Unitization.monoidMulEquiv H).symm v, ?_⟩
    have h' := congrArg (Unitization.monoidMulEquiv H).symm h
    simpa only [Unitization.monoidMulEquiv_symm_coe, map_mul] using h'
  · rintro ⟨x, hx, u, v, rfl⟩
    exact ⟨Unitization.coe u, Unitization.coe v, x, hx, by simp⟩

/-- An ideal `I : IdealSemigroup S` is *finitely generated* if `I = idealSpan S X hX` for some
non-empty finite subset `X` of `S`. -/
def IsFGTwoSidedIdeal (S : Type*) [Semigroup S] (I : IdealSemigroup S) : Prop :=
  ∃ (X : Finset S) (hX : (X : Set S).Nonempty), I = idealSpan S X hX

theorem isFGTwoSidedIdeal_def (S : Type*) [Semigroup S] (I : IdealSemigroup S) :
    IsFGTwoSidedIdeal S I =
      ∃ (X : Finset S) (hX : (X : Set S).Nonempty), I = idealSpan S X hX := by rfl

@[simp, grind =] theorem isFGTwoSidedIdeal_iff {S : Type*} [Semigroup S] {I : IdealSemigroup S} :
    IsFGTwoSidedIdeal S I ↔
      ∃ (X : Finset S) (hX : (X : Set S).Nonempty), I = idealSpan S X hX := Iff.rfl

/-- An ideal `I : IdealSemigroup S` is *principal* if `I = idealSpan S {x} _` for some `x : S`. -/
def IsPrincipalTwoSidedIdeal (S : Type*) [Semigroup S] (I : IdealSemigroup S) : Prop :=
  ∃ x : S, I = idealSpan S {x} (Set.singleton_nonempty x)

theorem isPrincipalTwoSidedIdeal_def (S : Type*) [Semigroup S] (I : IdealSemigroup S) :
    IsPrincipalTwoSidedIdeal S I =
      ∃ x : S, I = idealSpan S {x} (Set.singleton_nonempty x) := by rfl

@[simp, grind =] theorem isPrincipalTwoSidedIdeal_iff {S : Type*} [Semigroup S]
    {I : IdealSemigroup S} :
    IsPrincipalTwoSidedIdeal S I ↔
      ∃ x : S, I = idealSpan S {x} (Set.singleton_nonempty x) := Iff.rfl

theorem IsPrincipalTwoSidedIdeal.isFGTwoSidedIdeal {S : Type*} [Semigroup S]
    {I : IdealSemigroup S} (hI : IsPrincipalTwoSidedIdeal S I) : IsFGTwoSidedIdeal S I := by
  obtain ⟨x, rfl⟩ := hI
  refine ⟨{x}, by simp, ?_⟩
  simp only [Finset.coe_singleton]

/-- The subsemigroup $\mathfrak{I}_{\mathrm{fin}}(S)$ of `IdealSemigroup S` generated by the
finitely generated ideals of `S`. -/
def fgIdealSubsemigroup (S : Type*) [Semigroup S] : Subsemigroup (IdealSemigroup S) :=
  Subsemigroup.closure {I : IdealSemigroup S | IsFGTwoSidedIdeal S I}

theorem fgIdealSubsemigroup_def (S : Type*) [Semigroup S] :
    fgIdealSubsemigroup S = Subsemigroup.closure {I : IdealSemigroup S | IsFGTwoSidedIdeal S I} :=
  by rfl

/-- The subsemigroup $\mathfrak{P}(S)$ of `IdealSemigroup S` generated by the principal ideals
of `S`. -/
def principalIdealSubsemigroup (S : Type*) [Semigroup S] : Subsemigroup (IdealSemigroup S) :=
  Subsemigroup.closure {I : IdealSemigroup S | IsPrincipalTwoSidedIdeal S I}

theorem principalIdealSubsemigroup_def (S : Type*) [Semigroup S] :
    principalIdealSubsemigroup S =
      Subsemigroup.closure {I : IdealSemigroup S | IsPrincipalTwoSidedIdeal S I} := by rfl

theorem principalIdealSubsemigroup_le_fgIdealSubsemigroup (S : Type*) [Semigroup S] :
    principalIdealSubsemigroup S ≤ fgIdealSubsemigroup S :=
  Subsemigroup.closure_mono fun _ hI ↦ hI.isFGTwoSidedIdeal

theorem one_mem_principalIdealSubsemigroup (H : Type*) [Monoid H] :
    (1 : IdealSemigroup H) ∈ principalIdealSubsemigroup H := by
  apply Subsemigroup.subset_closure
  refine ⟨1, IdealSemigroup.ext fun z ↦ ?_⟩
  rw [mem_idealSpan_monoid_iff]
  exact ⟨fun _ ↦ ⟨1, Set.mem_singleton 1, z, 1, by simp⟩,
    fun _ ↦ IdealSemigroup.mem_one z⟩

theorem one_mem_fgIdealSubsemigroup (H : Type*) [Monoid H] :
    (1 : IdealSemigroup H) ∈ fgIdealSubsemigroup H :=
  principalIdealSubsemigroup_le_fgIdealSubsemigroup H (one_mem_principalIdealSubsemigroup H)

/-- The submonoid $\mathfrak{I}_{\mathrm{fin}}(H)$ of `IdealSemigroup H` for a monoid `H`. -/
def fgIdealSubmonoid (H : Type*) [Monoid H] : Submonoid (IdealSemigroup H) where
  carrier := (fgIdealSubsemigroup H : Set (IdealSemigroup H))
  mul_mem' ha hb := (fgIdealSubsemigroup H).mul_mem ha hb
  one_mem' := one_mem_fgIdealSubsemigroup H

/-- The submonoid $\mathfrak{P}(H)$ of `IdealSemigroup H` for a monoid `H`. -/
def principalIdealSubmonoid (H : Type*) [Monoid H] : Submonoid (IdealSemigroup H) where
  carrier := (principalIdealSubsemigroup H : Set (IdealSemigroup H))
  mul_mem' ha hb := (principalIdealSubsemigroup H).mul_mem ha hb
  one_mem' := one_mem_principalIdealSubsemigroup H

@[simp, grind =] theorem mem_fgIdealSubmonoid_iff {H : Type*} [Monoid H] {I : IdealSemigroup H} :
    I ∈ fgIdealSubmonoid H ↔ I ∈ fgIdealSubsemigroup H := by rfl

@[simp, grind =] theorem mem_principalIdealSubmonoid_iff {H : Type*} [Monoid H]
    {I : IdealSemigroup H} :
    I ∈ principalIdealSubmonoid H ↔ I ∈ principalIdealSubsemigroup H := by rfl

private lemma mem_fgIdealSubsemigroup_congr {A B : Type*} [Semigroup A] [Semigroup B] (φ : A ≃* B)
    {J : IdealSemigroup A} (hJ : J ∈ fgIdealSubsemigroup A) :
    IdealSemigroup.congr φ J ∈ fgIdealSubsemigroup B := by
  classical
  induction hJ using Subsemigroup.closure_induction with
  | mem K hK =>
    obtain ⟨X, hX, rfl⟩ := hK
    apply Subsemigroup.subset_closure
    refine ⟨X.image φ, ?_, IdealSemigroup.ext fun y ↦ ?_⟩
    · simpa only [Finset.coe_image] using hX.image φ
    · simp only [IdealSemigroup.mem_congr, mem_idealSpan_iff]
      constructor
      · rintro ⟨z, ⟨u, v, x, hx, hzx⟩, rfl⟩
        refine ⟨Unitization.congr φ u, Unitization.congr φ v, φ x, ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hx)
        · have h' := congrArg (Unitization.congr φ) hzx
          simpa only [Unitization.congr_coe, map_mul] using h'
      · rintro ⟨u, v, y', hy', hyy'⟩
        rw [Finset.coe_image, Set.mem_image] at hy'
        obtain ⟨x, hx, rfl⟩ := hy'
        refine ⟨φ.symm y, ⟨(Unitization.congr φ).symm u, (Unitization.congr φ).symm v, x,
          hx, ?_⟩, φ.apply_symm_apply y⟩
        have h' := congrArg (Unitization.congr φ).symm hyy'
        simpa only [Unitization.congr_symm_coe, map_mul, φ.symm_apply_apply] using h'
  | mul _ _ _ _ h1 h2 =>
    rw [map_mul]
    exact Subsemigroup.mul_mem _ h1 h2

/-- `fgIdealSubsemigroup` is invariant under semigroup isomorphism. -/
theorem congr_mem_fgIdealSubsemigroup_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (I : IdealSemigroup S) :
    IdealSemigroup.congr e I ∈ fgIdealSubsemigroup T ↔ I ∈ fgIdealSubsemigroup S := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_fgIdealSubsemigroup_congr e h⟩
  have hback := mem_fgIdealSubsemigroup_congr e.symm h
  have hid : IdealSemigroup.congr e.symm (IdealSemigroup.congr e I) = I := by
    ext x; simp
  rwa [hid] at hback

end IdealSemigroup

/-! ### Duo, Archimedean, strongly Archimedean, and reduced properties -/

section StructuralProperties

/-- A magma/semigroup `S` is *duo* if `a * S = S * a` for every `a : S`. -/
def IsDuo (S : Type*) [Mul S] : Prop :=
  ∀ a : S, Set.range (a * ·) = Set.range (· * a)

theorem isDuo_def (S : Type*) [Mul S] :
    IsDuo S = ∀ a : S, Set.range (a * ·) = Set.range (· * a) := by rfl

@[simp, grind =] theorem isDuo_iff {S : Type*} [Mul S] :
    IsDuo S ↔ ∀ a b : S, (∃ c : S, a * b = c * a) ∧ (∃ d : S, b * a = a * d) := by
  constructor
  · intro h a b
    have h1 := Set.ext_iff.mp (h a) (a * b)
    have h2 := Set.ext_iff.mp (h a) (b * a)
    obtain ⟨c, hc⟩ := h1.mp ⟨b, rfl⟩
    obtain ⟨d, hd⟩ := h2.mpr ⟨b, rfl⟩
    exact ⟨⟨c, hc.symm⟩, ⟨d, hd.symm⟩⟩
  · intro h a
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨c, hc⟩ := (h a b).1
      exact ⟨c, hc.symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨d, hd⟩ := (h a b).2
      exact ⟨d, hd.symm⟩

theorem IsDuo.of_comm {S : Type*} [CommSemigroup S] : IsDuo S :=
  isDuo_iff.mpr fun a b ↦ ⟨⟨b, mul_comm a b⟩, ⟨b, mul_comm b a⟩⟩

theorem IsDuo.exists_mul_left {S : Type*} [Mul S] (hS : IsDuo S) (a b : S) :
    ∃ c : S, a * b = c * a :=
  (isDuo_iff.mp hS a b).1

theorem IsDuo.exists_mul_right {S : Type*} [Mul S] (hS : IsDuo S) (a b : S) :
    ∃ d : S, b * a = a * d :=
  (isDuo_iff.mp hS a b).2

theorem IsDuo.of_mulEquiv {S T : Type*} [Mul S] [Mul T] (hS : IsDuo S) (e : S ≃* T) :
    IsDuo T := by
  rw [isDuo_iff]
  intro a b
  obtain ⟨a₀, rfl⟩ := e.surjective a
  obtain ⟨b₀, rfl⟩ := e.surjective b
  obtain ⟨c, hc⟩ := hS.exists_mul_left a₀ b₀
  obtain ⟨d, hd⟩ := hS.exists_mul_right a₀ b₀
  exact ⟨⟨e c, by rw [← map_mul, hc, map_mul]⟩, ⟨e d, by rw [← map_mul, hd, map_mul]⟩⟩

/-- Divisibility preorder `a ∣_S b` on a semigroup `S`: `b ∈ \widehat{S} a \widehat{S}`. -/
def SemigroupDvd {S : Type*} [Semigroup S] (a b : S) : Prop :=
  Semigroup.GreenJLE b a

theorem semigroupDvd_def {S : Type*} [Semigroup S] (a b : S) :
    SemigroupDvd a b = Semigroup.GreenJLE b a := by rfl

@[simp, grind =] theorem semigroupDvd_iff_greenJLE {S : Type*} [Semigroup S] {a b : S} :
    SemigroupDvd a b ↔ Semigroup.GreenJLE b a := Iff.rfl

@[refl] theorem SemigroupDvd.refl {S : Type*} [Semigroup S] (a : S) : SemigroupDvd a a :=
  Semigroup.GreenJLE.refl a

theorem SemigroupDvd.trans {S : Type*} [Semigroup S] {a b c : S}
    (hab : SemigroupDvd a b) (hbc : SemigroupDvd b c) : SemigroupDvd a c :=
  Semigroup.GreenJLE.trans hbc hab

theorem semigroupDvd_iff_mem_idealSpan_singleton {S : Type*} [Semigroup S] {a b : S} :
    SemigroupDvd a b ↔ b ∈ idealSpan S {a} (Set.singleton_nonempty a) := by
  rw [mem_idealSpan_iff]
  constructor
  · rintro ⟨u, v, huv⟩
    cases u <;> cases v <;>
      simp only [one_mul, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
    · rw [← huv]; exact ⟨1, 1, a, rfl, by rw [one_mul, mul_one]⟩
    · rename_i t
      refine ⟨1, Unitization.coe t, a, rfl, ?_⟩
      rw [one_mul, ← Unitization.coe_mul, huv]
    · rename_i s
      refine ⟨Unitization.coe s, 1, a, rfl, ?_⟩
      rw [mul_one, ← Unitization.coe_mul, huv]
    · rename_i s t
      refine ⟨Unitization.coe s, Unitization.coe t, a, rfl, ?_⟩
      rw [← Unitization.coe_mul, ← Unitization.coe_mul, huv]
  · rintro ⟨u, v, x, hx, h⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases Unitization.eq_one_or_exists_coe u with rfl | ⟨s, rfl⟩ <;>
      rcases Unitization.eq_one_or_exists_coe v with rfl | ⟨t, rfl⟩
    · rw [one_mul, mul_one, Unitization.coe_inj] at h
      rw [h]
    · rw [one_mul, ← Unitization.coe_mul, Unitization.coe_inj] at h
      rw [h]; exact Semigroup.greenJLE_mul_right x t
    · rw [mul_one, ← Unitization.coe_mul, Unitization.coe_inj] at h
      rw [h]; exact Semigroup.greenJLE_mul_left s x
    · rw [← Unitization.coe_mul, ← Unitization.coe_mul, Unitization.coe_inj] at h
      rw [h]; exact (Semigroup.greenJLE_mul_right (s * x) t).trans (Semigroup.greenJLE_mul_left s x)

theorem semigroupDvd_iff_unitization {S : Type*} [Semigroup S] {a b : S} :
    SemigroupDvd a b ↔ ∃ u v : Unitization S, Unitization.coe b = u * Unitization.coe a * v := by
  rw [semigroupDvd_iff_mem_idealSpan_singleton, mem_idealSpan_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left]

theorem semigroupDvd_monoid_iff {H : Type*} [Monoid H] {a b : H} :
    SemigroupDvd a b ↔ ∃ u v : H, b = u * a * v := by
  rw [semigroupDvd_iff_mem_idealSpan_singleton, mem_idealSpan_monoid_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left]

theorem semigroupDvd_duo_monoid_iff {H : Type*} [Monoid H] (hH : IsDuo H) {a b : H} :
    SemigroupDvd a b ↔ ∃ v : H, b = a * v := by
  rw [semigroupDvd_monoid_iff]
  constructor
  · rintro ⟨u, v, rfl⟩
    obtain ⟨w, hw⟩ := hH.exists_mul_right a u
    exact ⟨w * v, by rw [← mul_assoc, hw]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨1, v, by rw [one_mul]⟩

/-- A semigroup `S` is *Archimedean* if for all `a, b : S` with `Unitization.coe b` a non-unit
in `Unitization S`, there exists `k : ℕ+` with `a ∣_S b ^ k`. -/
def IsArchimedean (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, ¬ IsUnit (Unitization.coe b) → ∃ k : ℕ+, SemigroupDvd a (Semigroup.ppow b k)

theorem isArchimedean_def (S : Type*) [Semigroup S] :
    IsArchimedean S =
      ∀ a b : S, ¬ IsUnit (Unitization.coe b) → ∃ k : ℕ+, SemigroupDvd a (Semigroup.ppow b k) :=
  by rfl

@[simp, grind =] theorem isArchimedean_iff {S : Type*} [Semigroup S] :
    IsArchimedean S ↔
      ∀ a b : S, ¬ IsUnit (Unitization.coe b) →
        ∃ k : ℕ+, SemigroupDvd a (Semigroup.ppow b k) := Iff.rfl

theorem isArchimedean_monoid_iff {H : Type*} [Monoid H] :
    IsArchimedean H ↔
      ∀ a b : H, ¬ IsUnit b → ∃ k : ℕ+, ∃ u v : H, b ^ (k : ℕ) = u * a * v := by
  rw [isArchimedean_iff]
  refine forall₂_congr fun a b ↦ ?_
  have hu : IsUnit (Unitization.coe b) ↔ IsUnit b := by
    rw [← Unitization.monoidMulEquiv_apply b]
    exact MulEquiv.isUnit_map (Unitization.monoidMulEquiv H)
  simp only [hu, semigroupDvd_monoid_iff, Semigroup.ppow_eq_pow]

/-- A semigroup `S` is *strongly Archimedean* if for every `a : S`, there exists `k : ℕ+` such
that `idealSpan S {a}` (in `Unitization S`) contains every product of `k` non-units of
`Unitization S`. -/
def IsStronglyArchimedean (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ k : ℕ+, ∀ l : List (Unitization S),
    l.length = (k : ℕ) → (∀ b ∈ l, ¬ IsUnit b) →
      ∃ u v : Unitization S, l.prod = u * Unitization.coe a * v

theorem isStronglyArchimedean_def (S : Type*) [Semigroup S] :
    IsStronglyArchimedean S =
      ∀ a : S, ∃ k : ℕ+, ∀ l : List (Unitization S),
        l.length = (k : ℕ) → (∀ b ∈ l, ¬ IsUnit b) →
          ∃ u v : Unitization S, l.prod = u * Unitization.coe a * v := by rfl

@[simp, grind =] theorem isStronglyArchimedean_iff {S : Type*} [Semigroup S] :
    IsStronglyArchimedean S ↔
      ∀ a : S, ∃ k : ℕ+, ∀ l : List (Unitization S),
        l.length = (k : ℕ) → (∀ b ∈ l, ¬ IsUnit b) →
          ∃ u v : Unitization S, l.prod = u * Unitization.coe a * v := Iff.rfl

theorem isStronglyArchimedean_monoid_iff {H : Type*} [Monoid H] :
    IsStronglyArchimedean H ↔
      ∀ a : H, ∃ k : ℕ+, ∀ l : List H,
        l.length = (k : ℕ) → (∀ b ∈ l, ¬ IsUnit b) → ∃ u v : H, l.prod = u * a * v := by
  rw [isStronglyArchimedean_iff]
  refine forall_congr' fun a ↦ exists_congr fun k ↦ ?_
  let e := Unitization.monoidMulEquiv H
  constructor
  · intro h l hl hnu
    have hl' : (l.map e).length = (k : ℕ) := by simpa only [List.length_map] using hl
    have hnu' : ∀ x ∈ l.map e, ¬ IsUnit x := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact fun hu ↦ hnu b hb ((MulEquiv.isUnit_map e).mp hu)
    obtain ⟨u, v, huv⟩ := h (l.map e) hl' hnu'
    refine ⟨e.symm u, e.symm v, ?_⟩
    have h1 := congrArg e.symm huv
    rw [map_list_prod] at h1
    dsimp only [e] at h1
    simpa only [List.map_map, Function.comp_def, MulEquiv.symm_apply_apply, List.map_id',
      map_mul, Unitization.monoidMulEquiv_symm_coe] using h1
  · intro h l hl hnu
    have hl' : (l.map e.symm).length = (k : ℕ) := by simpa only [List.length_map] using hl
    have hnu' : ∀ x ∈ l.map e.symm, ¬ IsUnit x := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact fun hu ↦ hnu b hb ((MulEquiv.isUnit_map e.symm).mp hu)
    obtain ⟨u, v, huv⟩ := h (l.map e.symm) hl' hnu'
    refine ⟨Unitization.coe u, Unitization.coe v, ?_⟩
    have h1 := congrArg e huv
    rw [map_list_prod] at h1
    dsimp only [e] at h1
    simpa only [List.map_map, Function.comp_def, MulEquiv.apply_symm_apply, List.map_id',
      map_mul, Unitization.monoidMulEquiv_apply] using h1

/-- Every strongly Archimedean semigroup is Archimedean. -/
theorem IsStronglyArchimedean.isArchimedean {S : Type*} [Semigroup S]
    (hS : IsStronglyArchimedean S) : IsArchimedean S := by
  intro a b hb
  obtain ⟨k, hk⟩ := hS a
  refine ⟨k, semigroupDvd_iff_unitization.mpr ?_⟩
  have hprod : (List.replicate (k : ℕ) (Unitization.coe b)).prod =
      Unitization.coe (Semigroup.ppow b k) := by
    rw [List.prod_replicate, Unitization.coe_ppow]
  rw [← hprod]
  exact hk (List.replicate (k : ℕ) (Unitization.coe b)) (List.length_replicate)
    fun x hx ↦ (List.mem_replicate.mp hx).2 ▸ hb

/-- A monoid `M` is *reduced* if `1` is its only unit. -/
def IsReducedMonoid (M : Type*) [Monoid M] : Prop :=
  Subsingleton Mˣ

theorem isReducedMonoid_def (M : Type*) [Monoid M] :
    IsReducedMonoid M = Subsingleton Mˣ := by rfl

@[simp, grind =] theorem isReducedMonoid_iff {M : Type*} [Monoid M] :
    IsReducedMonoid M ↔ ∀ u : M, IsUnit u → u = 1 := by
  rw [isReducedMonoid_def, subsingleton_iff]
  constructor
  · rintro h u ⟨⟨v, w, hvw, hwv⟩, rfl⟩
    have h1 : (⟨v, w, hvw, hwv⟩ : Mˣ) = 1 := h _ 1
    exact congrArg Units.val h1
  · intro h u v
    ext
    exact (h u.val u.isUnit).trans (h v.val v.isUnit).symm

theorem IsReducedMonoid.eq_one_of_isUnit {M : Type*} [Monoid M]
    (hM : IsReducedMonoid M) {u : M} (hu : IsUnit u) : u = 1 :=
  (isReducedMonoid_iff.mp hM) u hu

/-- A monoid `H` is *finitely generated up to units* if there exists a finite set `A : Finset H`
such that every element of `H` factors as a finite product of elements of `Hˣ * A * Hˣ`. -/
def IsFGUpToUnits (H : Type*) [Monoid H] : Prop :=
  ∃ A : Finset H, ∀ x : H, ∃ l : List H,
    (∀ y ∈ l, ∃ u v : Hˣ, ∃ a ∈ A, y = (u : H) * a * (v : H)) ∧ l.prod = x

theorem isFGUpToUnits_def (H : Type*) [Monoid H] :
    IsFGUpToUnits H = ∃ A : Finset H, ∀ x : H, ∃ l : List H,
      (∀ y ∈ l, ∃ u v : Hˣ, ∃ a ∈ A, y = (u : H) * a * (v : H)) ∧ l.prod = x := by rfl

@[simp, grind =] theorem isFGUpToUnits_iff {H : Type*} [Monoid H] :
    IsFGUpToUnits H ↔ ∃ A : Finset H, ∀ x : H, ∃ l : List H,
      (∀ y ∈ l, ∃ u v : Hˣ, ∃ a ∈ A, y = (u : H) * a * (v : H)) ∧ l.prod = x := Iff.rfl

end StructuralProperties

/-! ### Associatedness and reduced quotient -/

section ReducedQuotient

/-- Associatedness `a ≃_S b` on a semigroup `S`: `a ∣_S b` and `b ∣_S a`. -/
def IsAssociated {S : Type*} [Semigroup S] (a b : S) : Prop :=
  Semigroup.GreenJ a b

theorem isAssociated_def {S : Type*} [Semigroup S] (a b : S) :
    IsAssociated a b = Semigroup.GreenJ a b := by rfl

@[simp, grind =] theorem isAssociated_iff {S : Type*} [Semigroup S] {a b : S} :
    IsAssociated a b ↔ SemigroupDvd a b ∧ SemigroupDvd b a := by
  rw [isAssociated_def, Semigroup.greenJ_iff, and_comm]; rfl

theorem isAssociated_equivalence (S : Type*) [Semigroup S] :
    Equivalence (IsAssociated (S := S)) :=
  Semigroup.greenJ_equivalence

/-- The *reduced congruence* on `S`, defined as the smallest semigroup congruence containing
the relation of associatedness. -/
def reducedCon (S : Type*) [Semigroup S] : Con S :=
  sInf {c : Con S | ∀ a b : S, IsAssociated a b → c a b}

theorem reducedCon_def (S : Type*) [Semigroup S] :
    reducedCon S = sInf {c : Con S | ∀ a b : S, IsAssociated a b → c a b} := by rfl

theorem reducedCon_eq_conGen (S : Type*) [Semigroup S] :
    reducedCon S = conGen (IsAssociated (S := S)) := by
  rw [reducedCon_def, Con.conGen_eq]

theorem le_reducedCon_of_isAssociated {S : Type*} [Semigroup S] {a b : S}
    (h : IsAssociated a b) : reducedCon S a b := by
  rw [reducedCon_eq_conGen]
  exact Con.le_conGen a b h

theorem reducedCon_le_iff {S : Type*} [Semigroup S] {c : Con S} :
    reducedCon S ≤ c ↔ ∀ a b : S, IsAssociated a b → c a b := by
  rw [reducedCon_eq_conGen, Con.conGen_le]
  exact ⟨fun h a b hab ↦ h a b hab, fun h a b hab ↦ h a b hab⟩

/-- The *reduced quotient* $S_{\mathrm{red}}$ of a semigroup `S`. -/
@[expose] def ReducedQuotient (S : Type*) [Semigroup S] : Type _ :=
  (reducedCon S).Quotient

namespace ReducedQuotient

theorem reducedQuotient_def (S : Type*) [Semigroup S] :
    ReducedQuotient S = (reducedCon S).Quotient := by rfl

variable {S : Type*} [Semigroup S]

instance instSemigroup : Semigroup (ReducedQuotient S) :=
  inferInstanceAs (Semigroup (reducedCon S).Quotient)

instance instMonoid {H : Type*} [Monoid H] : Monoid (ReducedQuotient H) :=
  inferInstanceAs (Monoid (reducedCon H).Quotient)

/-- Canonical projection `π : S →ₙ* ReducedQuotient S`. -/
def proj : S →ₙ* ReducedQuotient S :=
  (reducedCon S).mkMulHom

theorem proj_def : (proj : S →ₙ* ReducedQuotient S) = (reducedCon S).mkMulHom := by rfl

theorem proj_surjective : Function.Surjective (proj : S → ReducedQuotient S) :=
  Quotient.mk''_surjective

@[simp, grind =] theorem proj_eq_iff {a b : S} :
    (proj a : ReducedQuotient S) = proj b ↔ reducedCon S a b := by
  change ((a : (reducedCon S).Quotient) = (b : (reducedCon S).Quotient)) ↔ reducedCon S a b
  exact Con.eq (reducedCon S)

theorem proj_one {H : Type*} [Monoid H] : (proj (1 : H) : ReducedQuotient H) = 1 := by rfl

end ReducedQuotient

end ReducedQuotient

/-! ### Divisor-closed subsemigroups and generated closures -/

section DivisorClosed

/-- A subsemigroup `T` of `S` is *divisor-closed* if `x ∣_S y` and `y ∈ T` imply `x ∈ T`. -/
def IsDivisorClosed (S : Type*) [Semigroup S] (T : Subsemigroup S) : Prop :=
  ∀ ⦃x y : S⦄, SemigroupDvd x y → y ∈ T → x ∈ T

theorem isDivisorClosed_def (S : Type*) [Semigroup S] (T : Subsemigroup S) :
    IsDivisorClosed S T = ∀ ⦃x y : S⦄, SemigroupDvd x y → y ∈ T → x ∈ T := by rfl

@[simp, grind =] theorem isDivisorClosed_iff {S : Type*} [Semigroup S] {T : Subsemigroup S} :
    IsDivisorClosed S T ↔ ∀ ⦃x y : S⦄, SemigroupDvd x y → y ∈ T → x ∈ T := Iff.rfl

theorem isDivisorClosed_top (S : Type*) [Semigroup S] :
    IsDivisorClosed S (⊤ : Subsemigroup S) :=
  fun _ _ _ _ ↦ trivial

theorem isDivisorClosed_sInf {S : Type*} [Semigroup S] {𝒞 : Set (Subsemigroup S)}
    (h𝒞 : ∀ T ∈ 𝒞, IsDivisorClosed S T) : IsDivisorClosed S (sInf 𝒞) := by
  intro x y hxy hy
  rw [Subsemigroup.mem_sInf] at hy ⊢
  intro T hT
  exact h𝒞 T hT hxy (hy T hT)

/-- In a monoid `H`, any non-empty divisor-closed subsemigroup contains `Hˣ`, hence contains
`1`. -/
theorem IsDivisorClosed.unit_mem {H : Type*} [Monoid H] {T : Subsemigroup H}
    (hT : IsDivisorClosed H T) (hne : (T : Set H).Nonempty) {u : H} (hu : IsUnit u) :
    u ∈ T := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨u', rfl⟩ := hu
  exact hT (semigroupDvd_monoid_iff.mpr ⟨1, (u'⁻¹ : Hˣ) * y, by simp⟩) hy

theorem IsDivisorClosed.one_mem {H : Type*} [Monoid H] {T : Subsemigroup H}
    (hT : IsDivisorClosed H T) (hne : (T : Set H).Nonempty) : (1 : H) ∈ T :=
  hT.unit_mem hne isUnit_one

/-- The intersection `⟦X⟧_S` of all divisor-closed subsemigroups of `S` containing `X`. -/
def divisorClosedClosure (S : Type*) [Semigroup S] (X : Set S) : Subsemigroup S :=
  sInf {T : Subsemigroup S | X ⊆ T ∧ IsDivisorClosed S T}

theorem divisorClosedClosure_def (S : Type*) [Semigroup S] (X : Set S) :
    divisorClosedClosure S X = sInf {T : Subsemigroup S | X ⊆ T ∧ IsDivisorClosed S T} := by rfl

theorem subset_divisorClosedClosure {S : Type*} [Semigroup S] (X : Set S) :
    X ⊆ (divisorClosedClosure S X : Set S) := by
  intro x hx
  change x ∈ divisorClosedClosure S X
  rw [divisorClosedClosure_def, Subsemigroup.mem_sInf]
  intro T hT
  exact hT.1 hx

theorem isDivisorClosed_divisorClosedClosure {S : Type*} [Semigroup S] (X : Set S) :
    IsDivisorClosed S (divisorClosedClosure S X) :=
  isDivisorClosed_sInf fun _ hT ↦ hT.2

theorem divisorClosedClosure_le_iff {S : Type*} [Semigroup S] {X : Set S}
    {T : Subsemigroup S} (hT : IsDivisorClosed S T) :
    divisorClosedClosure S X ≤ T ↔ X ⊆ (T : Set S) := by
  constructor
  · intro h
    exact (subset_divisorClosedClosure X).trans h
  · intro hXT x hx
    rw [divisorClosedClosure_def, Subsemigroup.mem_sInf] at hx
    exact hx T ⟨hXT, hT⟩

theorem nonempty_divisorClosedClosure {S : Type*} [Semigroup S] {X : Set S}
    (hX : X.Nonempty) : (divisorClosedClosure S X : Set S).Nonempty :=
  let ⟨x, hx⟩ := hX; ⟨x, subset_divisorClosedClosure X hx⟩

end DivisorClosed

end Papers.arxiv_2410_15622
