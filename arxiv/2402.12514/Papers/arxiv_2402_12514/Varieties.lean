module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Luis Castiglioni, Rodolfo
   Ertola-Biraben, "Assume-guarantee contract algebras are dp-algebras", arXiv:2402.12514 (v1),
   https://arxiv.org/abs/2402.12514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.MVAlgebra
public import PaperLib.Order.Lattice.InvolutionLattice
public import PaperLib.Order.Lattice.LukasiewiczAlgebra.Basic
public import Papers.arxiv_2402_12514.DPAlgebras

/-!
# Varieties Term-Equivalent to Centred Three-Valued dp-Algebras

This module formalizes Remark 2.7 and Sections 5.1, 5.2, and 5.3 (`\label{G3D}`) of Castiglioni and
Ertola-Biraben, *Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v1`):

1. **Odd Sugihara monoids (`OddSugiharaMonoid`, `BoundedOddSugiharaMonoid`)**: distributive
   commutative monoids equipped with an order-reversing involution `sInv` (`~x`) satisfying
   `x ≤ x * x`, `~~x = x`, contraposition `z * x ≤ y → z * ~y ≤ ~x`, and `~1 = 1`, together with
   their residuated lattice structure `sImp x y = ~(x * ~y)`, prelinearity, and basic identities.
2. **Bounded three-valued Sugihara monoids (`BoundedThreeValuedSugiharaMonoid`)**: bounded odd
   Sugihara monoids satisfying the three-valued axiom `1 ≤ x ⊔ ~(x * ⊤)` (and its equivalent form
   `(x * (y ⊓ ~y)) ⊓ (y ⊔ ~y) ≤ 1`), idempotence `a * a = a`, the decomposition
   `a * b = (a ⊓ (b * ⊤)) ⊔ ((a * ⊤) ⊓ b)`, and the contract algebra instance on
   `ContractAlgebra B` with reciprocal `(a, b)⁻¹ = (b, a)` and composition `c₁ ‖ c₂`.
3. **Three-valued Łukasiewicz algebras (`ThreeValuedLukasiewiczAlgebra`, `C3LAlgebra`)**: Moisil
   and Monteiro's axiomatization `(A, ⊓, ⊔, ~, ∇, ⊥, ⊤)` via
   `Order.ThreeValuedLukasiewiczAlgebra`, Monteiro's theorem that every three-valued Łukasiewicz
   algebra is a Kleene lattice (`a ⊓ ~a ≤ b ⊔ ~b`), uniqueness of central elements (`~a = a`),
   and centred three-valued Łukasiewicz algebras (`Order.CenteredThreeValuedLukasiewiczAlgebra`).
4. **Centred three-valued MV-algebras (`C3MVAlgebra`)**: MV-algebras satisfying
   `a ⊕ (a ⊕ a) = a ⊕ a` equipped with a central constant `center` satisfying `~center = center`.

## Main declarations

- `Papers.«arxiv-2402.12514».OddSugiharaMonoid`,
  `Papers.«arxiv-2402.12514».BoundedOddSugiharaMonoid`,
  `Papers.«arxiv-2402.12514».BoundedThreeValuedSugiharaMonoid`.
- `Papers.«arxiv-2402.12514».BoundedOddSugiharaMonoid.inf_le_mul`,
  `Papers.«arxiv-2402.12514».BoundedOddSugiharaMonoid.mul_sInv_self_le_one`,
  `Papers.«arxiv-2402.12514».BoundedOddSugiharaMonoid.inf_sInv_mul_top_eq_bot`,
  `Papers.«arxiv-2402.12514».BoundedOddSugiharaMonoid.mul_sInv_inf_mul_sInv_le_one`,
  `Papers.«arxiv-2402.12514».BoundedOddSugiharaMonoid.a6_iff_a6Prime`.
- `Papers.«arxiv-2402.12514».ContractAlgebra.recip`,
  `Papers.«arxiv-2402.12514».ContractAlgebra.comp`,
  `Papers.«arxiv-2402.12514».ContractAlgebra.instBoundedThreeValuedSugiharaMonoid`.
- `Papers.«arxiv-2402.12514».ThreeValuedLukasiewiczAlgebra`,
  `Papers.«arxiv-2402.12514».ThreeValuedLukasiewiczAlgebra.inf_inv_le_sup_inv`,
  `Papers.«arxiv-2402.12514».ThreeValuedLukasiewiczAlgebra.isCenter_unique`,
  `Papers.«arxiv-2402.12514».C3LAlgebra`,
  `Papers.«arxiv-2402.12514».C3LAlgebra.center_unique`,
  `Papers.«arxiv-2402.12514».C3MVAlgebra`.

## Source correspondence

- Remark 2.7 (`AGCs_are_dps.tex:250-262`): `ContractAlgebra.recip`, `ContractAlgebra.comp`,
  `ContractAlgebra.recip_eq_dneg_inf_sup_pneg`, `ContractAlgebra.comp_eq_inf_pneg_pneg_sup`,
  `ContractAlgebra.instBoundedThreeValuedSugiharaMonoid`.
- Definition 5.1 (`\label{OSM}`, `AGCs_are_dps.tex:455`): `OddSugiharaMonoid`,
  `OddSugiharaMonoid.sImp`, `OddSugiharaMonoid.mul_le_iff_le_sImp`.
- Definition 5.2 (`\label{BOSM}`, `AGCs_are_dps.tex:467`): `BoundedOddSugiharaMonoid`.
- Proposition 5.3 (`\label{basicfacts}`, `AGCs_are_dps.tex:477-505`):
  `BoundedOddSugiharaMonoid.inf_le_mul`, `BoundedOddSugiharaMonoid.mul_sInv_self_le_one`,
  `BoundedOddSugiharaMonoid.inf_sInv_mul_top_eq_bot`,
  `BoundedOddSugiharaMonoid.mul_sInv_inf_mul_sInv_le_one`,
  `BoundedOddSugiharaMonoid.one_le_sImp_sup_sImp`.
- Definition 5.4 (`\label{tBOSM}`, `AGCs_are_dps.tex:517`): `BoundedThreeValuedSugiharaMonoid`.
- Remark 5.5 (`AGCs_are_dps.tex:526-533`): `BoundedOddSugiharaMonoid.a6_iff_a6Prime`.
- Definition 5.7 (`AGCs_are_dps.tex:554`) and Monteiro's Kleene property (`AGCs_are_dps.tex:569`):
  `ThreeValuedLukasiewiczAlgebra`, `ThreeValuedLukasiewiczAlgebra.inf_inv_le_sup_inv`,
  `ThreeValuedLukasiewiczAlgebra.toKleeneLattice`.
- Lemma 5.8 (`AGCs_are_dps.tex:576-583`): `ThreeValuedLukasiewiczAlgebra.IsCenter`,
  `ThreeValuedLukasiewiczAlgebra.isCenter_unique`, `C3LAlgebra`,
  `C3LAlgebra.center_unique`.
- Definition 5.9 (`AGCs_are_dps.tex:588`): `C3MVAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

universe u

/-! ### Section 5.1: Odd, Bounded Odd, and Bounded Three-Valued Sugihara Monoids -/

/-- An odd Sugihara monoid is a distributive lattice and commutative monoid `(A, ⊓, ⊔, *, ~, 1)`
equipped with a unary involution `sInv` (`~x`) satisfying `x ≤ x * x` (A2), `~~x = x` (A3),
`z * x ≤ y → z * ~y ≤ ~x` (A4), and `~1 = 1` (A5). -/
@[ext]
class OddSugiharaMonoid (A : Type u) extends DistribLattice A, CommMonoid A where
  /-- De Morgan involution `~x` of an odd Sugihara monoid. -/
  sInv : A → A
  /-- Square-increasing law (A2): `x ≤ x * x`. -/
  le_mul_self : ∀ x : A, x ≤ x * x
  /-- Double involution law (A3): `~~x = x`. -/
  sInv_sInv : ∀ x : A, sInv (sInv x) = x
  /-- Contraposition law (A4): if `z * x ≤ y`, then `z * ~y ≤ ~x`. -/
  mul_sInv_le_sInv : ∀ {x y z : A}, z * x ≤ y → z * sInv y ≤ sInv x
  /-- Neutral fixed-point law (A5): `~1 = 1`. -/
  sInv_one : sInv (1 : A) = 1

attribute [local simp, local grind =] OddSugiharaMonoid.sInv_sInv OddSugiharaMonoid.sInv_one

namespace OddSugiharaMonoid

variable {A : Type u} [OddSugiharaMonoid A]

/-- The involution `sInv` of an odd Sugihara monoid is involutive. -/
theorem sInv_involutive : Function.Involutive (sInv : A → A) := sInv_sInv

/-- The involution `sInv` of an odd Sugihara monoid is injective. -/
theorem sInv_injective : Function.Injective (sInv : A → A) := sInv_involutive.injective

@[simp] theorem sInv_inj {a b : A} : sInv a = sInv b ↔ a = b := sInv_injective.eq_iff

/-- The involution `sInv` is antitone (`x ≤ y → ~y ≤ ~x`). -/
theorem sInv_antitone : Antitone (sInv : A → A) := fun x y hxy ↦ by
  simpa using mul_sInv_le_sInv (z := (1 : A)) (by rwa [one_mul])

@[simp, grind =]
theorem sInv_le_sInv_iff {a b : A} : sInv a ≤ sInv b ↔ b ≤ a :=
  ⟨fun h ↦ by simpa using sInv_antitone h, fun h ↦ sInv_antitone h⟩

theorem sInv_le_iff_le_sInv {a b : A} : sInv a ≤ b ↔ sInv b ≤ a :=
  ⟨fun h ↦ by simpa using sInv_antitone h, fun h ↦ by simpa using sInv_antitone h⟩

theorem le_sInv_iff_sInv_le {a b : A} : a ≤ sInv b ↔ b ≤ sInv a :=
  ⟨fun h ↦ by simpa using sInv_antitone h, fun h ↦ by simpa using sInv_antitone h⟩

/-- Monoid multiplication in an odd Sugihara monoid is monotone in the right argument. -/
theorem mul_mono_right {z x₁ x₂ : A} (h : x₁ ≤ x₂) : z * x₁ ≤ z * x₂ := by
  have h1 : z * sInv (z * x₂) ≤ sInv x₁ := (mul_sInv_le_sInv le_rfl).trans (sInv_antitone h)
  simpa using mul_sInv_le_sInv h1

/-- Monoid multiplication in an odd Sugihara monoid is monotone in the left argument. -/
theorem mul_mono_left {x₁ x₂ z : A} (h : x₁ ≤ x₂) : x₁ * z ≤ x₂ * z := by
  rw [mul_comm x₁ z, mul_comm x₂ z]; exact mul_mono_right h

/-- Monoid multiplication in an odd Sugihara monoid is monotone in both arguments. -/
theorem mul_mono {w x y z : A} (h₁ : w ≤ x) (h₂ : y ≤ z) : w * y ≤ x * z :=
  (mul_mono_left h₁).trans (mul_mono_right h₂)

/-- De Morgan law for join in an odd Sugihara monoid: `~(a ⊔ b) = ~a ⊓ ~b`. -/
@[simp, grind =]
theorem sInv_sup (a b : A) : sInv (a ⊔ b) = sInv a ⊓ sInv b := by
  refine le_antisymm (le_inf (sInv_antitone le_sup_left) (sInv_antitone le_sup_right)) ?_
  rw [le_sInv_iff_sInv_le]
  exact sup_le (le_sInv_iff_sInv_le.mpr inf_le_left) (le_sInv_iff_sInv_le.mpr inf_le_right)

/-- De Morgan law for meet in an odd Sugihara monoid: `~(a ⊓ b) = ~a ⊔ ~b`. -/
@[simp, grind =]
theorem sInv_inf (a b : A) : sInv (a ⊓ b) = sInv a ⊔ sInv b := by
  rw [← sInv_inj, sInv_sup, sInv_sInv, sInv_sInv, sInv_sInv]

/-- The residual implication `a → b := ~(a * ~b)` in an odd Sugihara monoid. -/
def sImp (a b : A) : A := sInv (a * sInv b)

theorem sImp_def (a b : A) : sImp a b = sInv (a * sInv b) := rfl

/-- Residuation law `z * x ≤ y ↔ x ≤ sImp z y` in an odd Sugihara monoid. -/
theorem mul_le_iff_le_sImp {z x y : A} : z * x ≤ y ↔ x ≤ sImp z y := by
  rw [sImp_def, le_sInv_iff_sInv_le]
  exact ⟨mul_sInv_le_sInv, fun h ↦ by simpa using mul_sInv_le_sInv h⟩

/-- Left distributivity of multiplication over join: `z * (x ⊔ y) = z * x ⊔ z * y`. -/
theorem mul_sup (z x y : A) : z * (x ⊔ y) = z * x ⊔ z * y := by
  refine le_antisymm ?_ (sup_le (mul_mono_right le_sup_left) (mul_mono_right le_sup_right))
  rw [mul_le_iff_le_sImp]
  exact sup_le (mul_le_iff_le_sImp.mp le_sup_left) (mul_le_iff_le_sImp.mp le_sup_right)

/-- Right distributivity of multiplication over join: `(x ⊔ y) * z = x * z ⊔ y * z`. -/
theorem sup_mul (x y z : A) : (x ⊔ y) * z = x * z ⊔ y * z := by
  rw [mul_comm, OddSugiharaMonoid.mul_sup, mul_comm z x, mul_comm z y]

end OddSugiharaMonoid

/-- A bounded odd Sugihara monoid is an odd Sugihara monoid whose underlying distributive lattice is
a bounded lattice `(A, ⊓, ⊔, *, ~, ⊥, 1, ⊤)`. -/
@[ext]
class BoundedOddSugiharaMonoid (A : Type u) extends OddSugiharaMonoid A, BoundedOrder A

namespace BoundedOddSugiharaMonoid

variable {A : Type u} [BoundedOddSugiharaMonoid A]

open OddSugiharaMonoid

variable (A) in
/-- The bounded lattice reduct of a bounded odd Sugihara monoid is a De Morgan algebra. -/
@[instance_reducible]
def toDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra A where
  inv := sInv
  inv_antitone _ _ h := sInv_antitone h
  inv_inv := sInv_sInv

@[simp, grind =]
theorem sInv_bot : sInv (⊥ : A) = ⊤ := eq_top_iff.mpr (le_sInv_iff_sInv_le.mpr bot_le)

@[simp, grind =]
theorem sInv_top : sInv (⊤ : A) = ⊥ := eq_bot_iff.mpr (sInv_le_iff_le_sInv.mpr le_top)

@[simp, grind =]
theorem mul_bot (a : A) : a * ⊥ = ⊥ := le_bot_iff.mp (mul_le_iff_le_sImp.mpr bot_le)

@[simp, grind =]
theorem bot_mul (a : A) : ⊥ * a = ⊥ := by rw [mul_comm, mul_bot]

/-- In any bounded odd Sugihara monoid, `a ≤ a * ⊤`. -/
theorem le_mul_top (a : A) : a ≤ a * ⊤ := (le_mul_self a).trans (mul_mono_right le_top)

/-- Multiplying by `⊤` is idempotent: `a * ⊤ * ⊤ = a * ⊤`. -/
@[simp, grind =]
theorem mul_top_mul_top (a : A) : a * ⊤ * ⊤ = a * ⊤ :=
  le_antisymm (by rw [mul_assoc]; exact mul_mono_right le_top) (le_mul_top (a * ⊤))

/-- In any bounded odd Sugihara monoid, `a * ~(a * ⊤) = ⊥`. -/
@[simp, grind =]
theorem mul_sInv_mul_top (a : A) : a * sInv (a * ⊤) = ⊥ := by
  apply le_bot_iff.mp
  have h := mul_sInv_le_sInv (le_rfl : a * ⊤ ≤ a * ⊤)
  rwa [sInv_top] at h

/-- In any bounded odd Sugihara monoid, `~(a * ⊤) * ⊤ = ~(a * ⊤)`. -/
@[simp, grind =]
theorem sInv_mul_top_mul_top (a : A) : sInv (a * ⊤) * ⊤ = sInv (a * ⊤) := by
  refine le_antisymm ?_ (le_mul_top _)
  rw [mul_comm]
  exact mul_sInv_le_sInv (by rw [mul_comm, mul_top_mul_top])

/-- Meet is bounded above by monoid multiplication: `a ⊓ b ≤ a * b`. -/
theorem inf_le_mul (a b : A) : a ⊓ b ≤ a * b :=
  (le_mul_self (a ⊓ b)).trans (mul_mono inf_le_left inf_le_right)

/-- For every element `a`, `a * ~a ≤ 1`. -/
theorem mul_sInv_self_le_one (a : A) : a * sInv a ≤ 1 := by
  simpa using mul_sInv_le_sInv (mul_one a).le

/-- For every element `a`, `a ⊓ ~(a * ⊤) = ⊥`. -/
@[simp, grind =]
theorem inf_sInv_mul_top_eq_bot (a : A) : a ⊓ sInv (a * ⊤) = ⊥ :=
  le_bot_iff.mp ((inf_le_mul a (sInv (a * ⊤))).trans (mul_sInv_mul_top a).le)

/-- Dual join identity `~a ⊔ a * ⊤ = ⊤` in a bounded odd Sugihara monoid. -/
@[simp, grind =]
theorem sInv_sup_mul_top_eq_top (a : A) : sInv a ⊔ a * ⊤ = ⊤ := by
  rw [← sInv_inj, sInv_sup, sInv_sInv, sInv_top, inf_sInv_mul_top_eq_bot]

/-- The element `a * ⊤` is Boolean-complemented by `~(a * ⊤)`: `(a * ⊤) ⊓ ~(a * ⊤) = ⊥`. -/
@[simp, grind =]
theorem mul_top_inf_sInv_mul_top (a : A) : (a * ⊤) ⊓ sInv (a * ⊤) = ⊥ := by
  simpa using inf_sInv_mul_top_eq_bot (a * ⊤)

/-- The element `a * ⊤` is Boolean-complemented by `~(a * ⊤)`: `(a * ⊤) ⊔ ~(a * ⊤) = ⊤`. -/
@[simp, grind =]
theorem mul_top_sup_sInv_mul_top (a : A) : (a * ⊤) ⊔ sInv (a * ⊤) = ⊤ := by
  rw [← sInv_inj, sInv_sup, sInv_sInv, sInv_top, inf_comm, mul_top_inf_sInv_mul_top]

/-- Prelinearity in multiplicative form: `(a * ~b) ⊓ (b * ~a) ≤ 1`. -/
theorem mul_sInv_inf_mul_sInv_le_one (a b : A) : (a * sInv b) ⊓ (b * sInv a) ≤ 1 := by
  calc
    (a * sInv b) ⊓ (b * sInv a) ≤ (a * sInv b) * (b * sInv a) := inf_le_mul _ _
    _ = (a * sInv a) * (b * sInv b) := by ac_rfl
    _ ≤ 1 * 1 := mul_mono (mul_sInv_self_le_one a) (mul_sInv_self_le_one b)
    _ = 1 := mul_one 1

/-- Prelinearity in residual form: `1 ≤ (a → b) ⊔ (b → a)`. -/
theorem one_le_sImp_sup_sImp (a b : A) : 1 ≤ sImp a b ⊔ sImp b a := by
  rw [sImp_def, sImp_def, ← sInv_inf, le_sInv_iff_sInv_le, sInv_one]
  exact mul_sInv_inf_mul_sInv_le_one a b

/-- In any bounded odd Sugihara monoid, `a ⊓ ~a ≤ 1`. -/
theorem inf_sInv_self_le_one (a : A) : a ⊓ sInv a ≤ 1 :=
  (inf_le_mul a (sInv a)).trans (mul_sInv_self_le_one a)

/-- In any bounded odd Sugihara monoid, `1 ≤ a ⊔ ~a`. -/
theorem one_le_sup_sInv_self (a : A) : 1 ≤ a ⊔ sInv a := by
  rw [sup_comm, ← sInv_sInv a, ← sInv_inf, sInv_sInv, le_sInv_iff_sInv_le, sInv_one]
  exact inf_sInv_self_le_one a

/-- In any bounded odd Sugihara monoid, `(a ⊓ 1) * ⊤ = a * ⊤`. -/
theorem inf_one_mul_top (a : A) : (a ⊓ 1) * ⊤ = a * ⊤ := by
  refine le_antisymm (mul_mono_left inf_le_left) ?_
  have h1 : (1 : A) = (a ⊓ 1) ⊔ (sInv a ⊓ 1) := by
    calc
      (1 : A) = (a ⊔ sInv a) ⊓ 1 := (inf_eq_right.mpr (one_le_sup_sInv_self a)).symm
      _ = (a ⊓ 1) ⊔ (sInv a ⊓ 1) := inf_sup_right a (sInv a) 1
  have h2 : a * (a ⊓ 1) ≤ (a ⊓ 1) * ⊤ := mul_comm a (a ⊓ 1) ▸ mul_mono_right le_top
  have h3 : a * (sInv a ⊓ 1) ≤ (a ⊓ 1) * ⊤ := by
    have ha : a * (sInv a ⊓ 1) ≤ a := (mul_mono_right inf_le_right).trans (mul_one a).le
    have hone : a * (sInv a ⊓ 1) ≤ 1 :=
      (mul_mono_right inf_le_left).trans (mul_sInv_self_le_one a)
    exact (le_inf ha hone).trans (le_mul_top (a ⊓ 1))
  have ha_le : a ≤ (a ⊓ 1) * ⊤ := by
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * ((a ⊓ 1) ⊔ (sInv a ⊓ 1)) := congrArg (a * ·) h1
      _ = a * (a ⊓ 1) ⊔ a * (sInv a ⊓ 1) := OddSugiharaMonoid.mul_sup a _ _
      _ ≤ (a ⊓ 1) * ⊤ := sup_le h2 h3
  exact (mul_mono_left ha_le).trans (mul_top_mul_top (a ⊓ 1)).le

end BoundedOddSugiharaMonoid

/-- A bounded three-valued Sugihara monoid is a bounded odd Sugihara monoid satisfying the
three-valued Sugihara axiom `1 ≤ x ⊔ ~(x * ⊤)` (A6). -/
@[ext]
class BoundedThreeValuedSugiharaMonoid (A : Type u) extends BoundedOddSugiharaMonoid A where
  /-- Three-valued Sugihara axiom (A6): `1 ≤ x ⊔ ~(x * ⊤)`. -/
  one_le_sup_sInv_mul_top : ∀ x : A, 1 ≤ x ⊔ sInv (x * ⊤)

namespace BoundedThreeValuedSugiharaMonoid

variable {A : Type u} [BoundedThreeValuedSugiharaMonoid A]

open OddSugiharaMonoid BoundedOddSugiharaMonoid

/-- In a bounded three-valued Sugihara monoid, `(a * ⊤) * ~(a * ⊤) = ⊥`. -/
@[simp, grind =]
theorem mul_top_mul_sInv_mul_top (a : A) : (a * ⊤) * sInv (a * ⊤) = ⊥ := by
  rw [mul_assoc, mul_comm ⊤ (sInv (a * ⊤)), sInv_mul_top_mul_top, mul_sInv_mul_top]

/-- If `u ≤ a * ⊤` in a bounded three-valued Sugihara monoid, then `u ≤ u * a`. -/
theorem le_mul_of_le_mul_top {u a : A} (h : u ≤ a * ⊤) : u ≤ u * a := by
  have hbot : u * sInv (a * ⊤) = ⊥ :=
    le_bot_iff.mp ((mul_mono_left h).trans (mul_top_mul_sInv_mul_top a).le)
  calc
    u = u * 1 := (mul_one u).symm
    _ ≤ u * (a ⊔ sInv (a * ⊤)) := mul_mono_right (one_le_sup_sInv_mul_top a)
    _ = u * a ⊔ u * sInv (a * ⊤) := OddSugiharaMonoid.mul_sup u a (sInv (a * ⊤))
    _ = u * a := by rw [hbot, sup_bot_eq]

/-- In a bounded three-valued Sugihara monoid, `~a ⊓ (a * ⊤) = a ⊓ ~a`. -/
theorem sInv_inf_mul_top (a : A) : sInv a ⊓ (a * ⊤) = a ⊓ sInv a := by
  refine le_antisymm ?_ (le_inf inf_le_right (inf_le_left.trans (le_mul_top a)))
  let u := sInv a ⊓ (a * ⊤)
  have hu_le_mul : u ≤ u * a := le_mul_of_le_mul_top inf_le_right
  have hu_le_one : u ≤ 1 := by
    calc
      u ≤ u * a := hu_le_mul
      _ ≤ sInv a * a := mul_mono_left inf_le_left
      _ = a * sInv a := mul_comm _ _
      _ ≤ 1 := mul_sInv_self_le_one a
  have hu_le_a : u ≤ a :=
    hu_le_mul.trans ((mul_mono_left hu_le_one).trans (one_mul a).le)
  exact le_inf hu_le_a inf_le_left

/-- In a bounded three-valued Sugihara monoid, `a * ~a ≤ ~a`. -/
theorem mul_sInv_self_le_sInv (a : A) : a * sInv a ≤ sInv a := by
  have hle_a (x : A) : x * sInv x ≤ x := by
    have h1 : x * sInv x ≤ x ⊔ sInv x :=
      (mul_sInv_self_le_one x).trans (one_le_sup_sInv_self x)
    calc
      x * sInv x ≤ (x ⊔ sInv x) ⊓ (x * ⊤) := le_inf h1 (mul_mono_right le_top)
      _ = (x ⊓ (x * ⊤)) ⊔ (sInv x ⊓ (x * ⊤)) := inf_sup_right x (sInv x) (x * ⊤)
      _ = x ⊔ (x ⊓ sInv x) := by rw [inf_eq_left.mpr (le_mul_top x), sInv_inf_mul_top]
      _ = x := sup_inf_self
  simpa [mul_comm] using hle_a (sInv a)

/-- Multiplication in a bounded three-valued Sugihara monoid is idempotent: `a * a = a`. -/
@[simp, grind =]
theorem mul_self (a : A) : a * a = a :=
  le_antisymm (by simpa using mul_sInv_le_sInv (mul_sInv_self_le_sInv a)) (le_mul_self a)

/-- In a bounded three-valued Sugihara monoid, `a * b ≤ a ⊔ b`. -/
theorem mul_le_sup (a b : A) : a * b ≤ a ⊔ b :=
  (mul_mono le_sup_left le_sup_right).trans (mul_self (a ⊔ b)).le

/-- Explicit lattice-and-top decomposition of multiplication in a bounded three-valued Sugihara
monoid: `a * b = (a ⊓ (b * ⊤)) ⊔ ((a * ⊤) ⊓ b)`. -/
theorem mul_eq_inf_mul_top_sup (a b : A) :
    a * b = (a ⊓ (b * ⊤)) ⊔ ((a * ⊤) ⊓ b) := by
  refine le_antisymm ?_ ?_
  · have h2 : a * b ≤ (a * ⊤) ⊓ (b * ⊤) :=
      le_inf (mul_mono_right le_top) (mul_comm a b ▸ mul_mono_right le_top)
    calc
      a * b ≤ (a ⊔ b) ⊓ ((a * ⊤) ⊓ (b * ⊤)) := le_inf (mul_le_sup a b) h2
      _ = (a ⊓ ((a * ⊤) ⊓ (b * ⊤))) ⊔ (b ⊓ ((a * ⊤) ⊓ (b * ⊤))) := inf_sup_right a b _
      _ = (a ⊓ (b * ⊤)) ⊔ ((a * ⊤) ⊓ b) := by
        rw [← inf_assoc, inf_eq_left.mpr (le_mul_top a),
          inf_left_comm b (a * ⊤) (b * ⊤), inf_eq_left.mpr (le_mul_top b)]
  · refine sup_le ((le_mul_of_le_mul_top inf_le_right).trans (mul_mono_left inf_le_left)) ?_
    calc
      (a * ⊤) ⊓ b ≤ ((a * ⊤) ⊓ b) * a := le_mul_of_le_mul_top inf_le_left
      _ = a * ((a * ⊤) ⊓ b) := mul_comm _ _
      _ ≤ a * b := mul_mono_right inf_le_right

/-- In a bounded three-valued Sugihara monoid, multiplying by `⊤` distributes over meet:
`(a ⊓ b) * ⊤ = (a * ⊤) ⊓ (b * ⊤)`. -/
theorem inf_mul_top (a b : A) : (a ⊓ b) * ⊤ = (a * ⊤) ⊓ (b * ⊤) := by
  refine le_antisymm (le_inf (mul_mono_left inf_le_left) (mul_mono_left inf_le_right)) ?_
  let u := (a * ⊤) ⊓ (b * ⊤)
  let c := sInv (a * ⊤) ⊔ sInv (b * ⊤)
  have h1 : (1 : A) ≤ (a ⊓ b) ⊔ c := by
    rw [sup_inf_right]
    exact le_inf ((one_le_sup_sInv_mul_top a).trans (sup_le_sup_left le_sup_left a))
      ((one_le_sup_sInv_mul_top b).trans (sup_le_sup_left le_sup_right b))
  have huc : u * c = ⊥ := by
    rw [OddSugiharaMonoid.mul_sup]
    have ha : u * sInv (a * ⊤) = ⊥ :=
      le_bot_iff.mp ((mul_mono_left inf_le_left).trans (mul_top_mul_sInv_mul_top a).le)
    have hb : u * sInv (b * ⊤) = ⊥ :=
      le_bot_iff.mp ((mul_mono_left inf_le_right).trans (mul_top_mul_sInv_mul_top b).le)
    rw [ha, hb, sup_bot_eq]
  calc
    u = u * 1 := (mul_one u).symm
    _ ≤ u * ((a ⊓ b) ⊔ c) := mul_mono_right h1
    _ = u * (a ⊓ b) ⊔ u * c := OddSugiharaMonoid.mul_sup u (a ⊓ b) c
    _ = (a ⊓ b) * u := by rw [huc, sup_bot_eq, mul_comm]
    _ ≤ (a ⊓ b) * ⊤ := mul_mono_right le_top

end BoundedThreeValuedSugiharaMonoid

namespace BoundedOddSugiharaMonoid

variable {A : Type u} [BoundedOddSugiharaMonoid A]

open OddSugiharaMonoid

/-- In any bounded odd Sugihara monoid, the three-valued axiom `1 ≤ x ⊔ ~(x * ⊤)` (`A6`) is
equivalent to `(x * (y ⊓ ~y)) ⊓ (y ⊔ ~y) ≤ 1` (`A6'`). -/
theorem a6_iff_a6Prime :
    (∀ x : A, 1 ≤ x ⊔ sInv (x * ⊤)) ↔
      ∀ x y : A, (x * (y ⊓ sInv y)) ⊓ (y ⊔ sInv y) ≤ 1 := by
  constructor
  · intro hA6 x y
    let inst : BoundedThreeValuedSugiharaMonoid A := { one_le_sup_sInv_mul_top := hA6 }
    let w := y ⊓ sInv y
    have hsw : sInv w = y ⊔ sInv y := by dsimp [w]; rw [sInv_inf, sInv_sInv, sup_comm]
    calc
      (x * w) ⊓ (y ⊔ sInv y) = sInv w ⊓ (w * x) := by rw [← hsw, inf_comm, mul_comm]
      _ ≤ sInv w ⊓ (w * ⊤) := inf_le_inf_left _ (mul_mono_right le_top)
      _ = w ⊓ sInv w := @BoundedThreeValuedSugiharaMonoid.sInv_inf_mul_top A inst w
      _ ≤ 1 := inf_le_left.trans (inf_sInv_self_le_one y)
  · intro hA6' a
    let y := a ⊓ 1
    have hy1 : y ≤ 1 := inf_le_right
    have hy_le : y ≤ sInv y := hy1.trans (sInv_one (A := A) ▸ sInv_antitone hy1)
    have hinf : y ⊓ sInv y = a ⊓ 1 := inf_eq_left.mpr hy_le
    have hsup : y ⊔ sInv y = sInv (a ⊓ 1) := sup_eq_right.mpr hy_le
    have hmul : ⊤ * (y ⊓ sInv y) = a * ⊤ := by rw [hinf, mul_comm, inf_one_mul_top]
    have hle1 : sInv a ⊓ (a * ⊤) ≤ 1 := by
      calc
        sInv a ⊓ (a * ⊤) ≤ (a * ⊤) ⊓ sInv (a ⊓ 1) :=
          inf_comm (sInv a) (a * ⊤) ▸ inf_le_inf_left _ (sInv_antitone inf_le_left)
        _ = (⊤ * (y ⊓ sInv y)) ⊓ (y ⊔ sInv y) := by rw [hmul, hsup]
        _ ≤ 1 := hA6' ⊤ y
    calc
      (1 : A) = sInv 1 := sInv_one.symm
      _ ≤ sInv (sInv a ⊓ (a * ⊤)) := sInv_antitone hle1
      _ = a ⊔ sInv (a * ⊤) := by rw [sInv_inf, sInv_sInv]

/-- Up to term equivalence, equation `A6'` is equation (22) of Moraschini--Raftery--Wannenburg:
`1 ≤ (x → (y ⊔ ~y)) ⊔ (y ⊓ ~y)`. -/
theorem a6Prime_iff_eq22 (x y : A) :
    (x * (y ⊓ sInv y)) ⊓ (y ⊔ sInv y) ≤ 1 ↔
      1 ≤ sImp x (y ⊔ sInv y) ⊔ (y ⊓ sInv y) := by
  rw [← sInv_le_sInv_iff, sInv_one, sInv_inf, sInv_sup, sInv_sInv, sImp_def, sInv_sup,
    sInv_sInv, inf_comm (sInv y) y]

/-- In any bounded odd Sugihara monoid, axiom `A6` holds if and only if equation (22)
`1 ≤ (x → (y ⊔ ~y)) ⊔ (y ⊓ ~y)` holds for all `x, y : A`. -/
theorem a6_iff_eq22 :
    (∀ x : A, 1 ≤ x ⊔ sInv (x * ⊤)) ↔
      ∀ x y : A, 1 ≤ sImp x (y ⊔ sInv y) ⊔ (y ⊓ sInv y) :=
  a6_iff_a6Prime.trans (forall₂_congr fun x y ↦ a6Prime_iff_eq22 x y)

end BoundedOddSugiharaMonoid

/-! ### Remark 2.7: Contract Algebras as Bounded Three-Valued Sugihara Monoids -/

namespace ContractAlgebra

variable {B : Type u} [BooleanAlgebra B]

/-- The reciprocal `(a, b)⁻¹ = (b, a)` of a saturated contract in `ContractAlgebra B`. -/
def recip (c : ContractAlgebra B) : ContractAlgebra B :=
  ⟨c.guarantee, c.assumption, sup_comm c.assumption c.guarantee ▸ c.sup_eq_top⟩

@[simp, grind =] lemma recip_assumption (c : ContractAlgebra B) :
    c.recip.assumption = c.guarantee := rfl

@[simp, grind =] lemma recip_guarantee (c : ContractAlgebra B) :
    c.recip.guarantee = c.assumption := rfl

/-- Parallel composition `(a₁, g₁) ‖ (a₂, g₂) = ((a₁ ⊓ a₂) ⊔ (g₁ ⊓ g₂)ᶜ, g₁ ⊓ g₂)` on
`ContractAlgebra B`. -/
def comp (c₁ c₂ : ContractAlgebra B) : ContractAlgebra B where
  assumption := (c₁.assumption ⊓ c₂.assumption) ⊔ (c₁.guarantee ⊓ c₂.guarantee)ᶜ
  guarantee := c₁.guarantee ⊓ c₂.guarantee
  sup_eq_top := by rw [sup_assoc, compl_sup_eq_top, sup_top_eq]

@[simp, grind =]
lemma comp_assumption (c₁ c₂ : ContractAlgebra B) :
    (c₁.comp c₂).assumption =
      (c₁.assumption ⊓ c₂.assumption) ⊔ (c₁.guarantee ⊓ c₂.guarantee)ᶜ := rfl

@[simp, grind =]
lemma comp_guarantee (c₁ c₂ : ContractAlgebra B) :
    (c₁.comp c₂).guarantee = c₁.guarantee ⊓ c₂.guarantee := rfl

/-- Term-definability of contract reciprocal in terms of `pneg` and `dneg`:
`c⁻¹ = Dc ⊓ (c ⊔ ¬c)`. -/
theorem recip_eq_dneg_inf_sup_pneg (c : ContractAlgebra B) :
    c.recip = c.dneg ⊓ (c ⊔ c.pneg) := by
  ext
  · simp only [recip_assumption, inf_assumption, dneg_assumption, sup_assumption, pneg_assumption]
    rw [sup_inf_left, compl_sup_eq_top, top_inf_eq,
      sup_eq_right.mpr c.compl_assumption_le_guarantee]
  · simp [recip_guarantee, inf_guarantee, dneg_guarantee, sup_guarantee, pneg_guarantee]

/-- Term-definability of contract composition in terms of `pneg`:
`c₁ ‖ c₂ = (c₁ ⊓ ¬¬c₂) ⊔ (¬¬c₁ ⊓ c₂)`. -/
theorem comp_eq_inf_pneg_pneg_sup (c₁ c₂ : ContractAlgebra B) :
    c₁.comp c₂ = (c₁ ⊓ c₂.pneg.pneg) ⊔ (c₁.pneg.pneg ⊓ c₂) := by
  ext
  · simp only [comp_assumption, sup_assumption, inf_assumption, pneg_assumption, pneg_guarantee]
    rw [compl_inf, sup_inf_right, ← sup_assoc,
      sup_eq_left.mpr c₁.compl_guarantee_le_assumption,
      sup_left_comm c₂.assumption c₁.guaranteeᶜ c₂.guaranteeᶜ,
      sup_eq_left.mpr c₂.compl_guarantee_le_assumption]
  · simp [comp_guarantee, sup_guarantee, inf_guarantee, pneg_guarantee]

/-- Parallel composition `c₁ * c₂ = c₁.comp c₂` as multiplication on `ContractAlgebra B`. -/
instance instMul : Mul (ContractAlgebra B) where
  mul := comp

/-- Central contract `1 = center = (⊤, ⊤)` as multiplicative identity on `ContractAlgebra B`. -/
instance instOne : One (ContractAlgebra B) where
  one := center

@[simp, grind =]
lemma mul_assumption (c₁ c₂ : ContractAlgebra B) :
    (c₁ * c₂).assumption =
      (c₁.assumption ⊓ c₂.assumption) ⊔ (c₁.guarantee ⊓ c₂.guarantee)ᶜ := rfl

@[simp, grind =]
lemma mul_guarantee (c₁ c₂ : ContractAlgebra B) :
    (c₁ * c₂).guarantee = c₁.guarantee ⊓ c₂.guarantee := rfl

@[simp, grind =] lemma one_assumption : (1 : ContractAlgebra B).assumption = ⊤ := rfl

@[simp, grind =] lemma one_guarantee : (1 : ContractAlgebra B).guarantee = ⊤ := rfl

/-- Equipped with reciprocal `recip`, composition `comp`, and multiplicative identity `center`,
`ContractAlgebra B` is a bounded three-valued Sugihara monoid. -/
instance instBoundedThreeValuedSugiharaMonoid :
    BoundedThreeValuedSugiharaMonoid (ContractAlgebra B) where
  sInv := recip
  mul_assoc c₁ c₂ c₃ := by
    ext
    · simp only [mul_assumption, mul_guarantee]
      rw [inf_sup_right, sup_assoc,
        sup_eq_right.mpr (inf_le_left.trans (compl_le_compl inf_le_left)),
        inf_sup_left, sup_assoc,
        sup_eq_right.mpr (inf_le_right.trans (compl_le_compl inf_le_right)),
        inf_assoc, inf_assoc]
    · simp [inf_assoc]
  one_mul c := by
    ext
    · simp [sup_eq_left.mpr c.compl_guarantee_le_assumption]
    · simp
  mul_comm c₁ c₂ := by
    ext <;> simp [inf_comm]
  mul_one c := by
    ext
    · simp [sup_eq_left.mpr c.compl_guarantee_le_assumption]
    · simp
  le_mul_self c := by
    rw [le_iff]
    simp [sup_eq_left.mpr c.compl_guarantee_le_assumption]
  sInv_sInv c := by ext <;> rfl
  mul_sInv_le_sInv {x y z} h := by
    rw [le_iff] at h ⊢
    rcases h with ⟨hya, hyg⟩
    simp only [mul_assumption, mul_guarantee, recip_assumption, recip_guarantee,
      compl_inf] at hya hyg ⊢
    have hzy : z.guarantee ⊓ y.assumption ≤ x.assumption := by
      calc
        z.guarantee ⊓ y.assumption
          ≤ z.guarantee ⊓ ((z.assumption ⊓ x.assumption) ⊔ (z.guaranteeᶜ ⊔ x.guaranteeᶜ)) :=
          inf_le_inf_left _ hya
        _ ≤ x.assumption := by
          rw [inf_sup_left, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
          exact sup_le (inf_le_right.trans inf_le_right)
            (inf_le_right.trans x.compl_guarantee_le_assumption)
    refine ⟨?_, hzy⟩
    have hzx : x.guarantee ⊓ z.assumptionᶜ ≤ y.assumptionᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      apply le_bot_iff.mp
      calc
        x.guarantee ⊓ z.assumptionᶜ ⊓ y.assumption
          ≤ x.guarantee ⊓ z.assumptionᶜ ⊓
              ((z.assumption ⊓ x.assumption) ⊔ (z.guaranteeᶜ ⊔ x.guaranteeᶜ)) :=
          inf_le_inf_left _ hya
        _ = ⊥ := by
          have hza : z.assumptionᶜ ⊓ z.guaranteeᶜ = ⊥ := by
            rw [← compl_sup, z.sup_eq_top, compl_top]
          rw [inf_sup_left, inf_sup_left]
          refine sup_eq_bot_iff.mpr ⟨?_, sup_eq_bot_iff.mpr ⟨?_, ?_⟩⟩
          · rw [inf_assoc x.guarantee, ← inf_assoc z.assumptionᶜ, compl_inf_eq_bot,
              bot_inf_eq, inf_bot_eq]
          · rw [inf_assoc, hza, inf_bot_eq]
          · rw [inf_right_comm, inf_compl_eq_bot, bot_inf_eq]
    calc
      x.guarantee = x.guarantee ⊓ (z.assumption ⊔ z.assumptionᶜ) ⊓
          (z.guarantee ⊔ z.guaranteeᶜ) := by
        rw [sup_compl_eq_top, inf_top_eq, sup_compl_eq_top, inf_top_eq]
      _ ≤ (z.assumption ⊓ y.guarantee) ⊔ (z.guaranteeᶜ ⊔ y.assumptionᶜ) := by
        rw [inf_sup_left, inf_sup_left, inf_sup_right]
        refine sup_le (sup_le ?_ ?_) ?_
        · calc
            x.guarantee ⊓ z.assumption ⊓ z.guarantee
              = z.assumption ⊓ (z.guarantee ⊓ x.guarantee) := by ac_rfl
            _ ≤ z.assumption ⊓ y.guarantee := inf_le_inf_left _ hyg
            _ ≤ (z.assumption ⊓ y.guarantee) ⊔ (z.guaranteeᶜ ⊔ y.assumptionᶜ) := le_sup_left
        · exact (inf_le_left.trans hzx).trans (le_sup_right.trans le_sup_right)
        · exact inf_le_right.trans (le_sup_left.trans le_sup_right)
  sInv_one := by ext <;> rfl
  one_le_sup_sInv_mul_top c := by
    rw [le_iff]
    simp

end ContractAlgebra

/-! ### Section 5.2: Three-Valued and Centred Three-Valued Łukasiewicz Algebras -/

/-- A three-valued Łukasiewicz algebra (`3Ł`-algebra) in the sense of Moisil and Monteiro,
reusing the canonical carrier `Order.ThreeValuedLukasiewiczAlgebra`. -/
abbrev ThreeValuedLukasiewiczAlgebra := Order.ThreeValuedLukasiewiczAlgebra

namespace ThreeValuedLukasiewiczAlgebra

variable {A : Type u} [ThreeValuedLukasiewiczAlgebra A]

variable (A) in
/-- Monteiro's theorem: every three-valued Łukasiewicz algebra is canonically a Kleene
lattice. -/
@[instance_reducible]
def toKleeneLattice : KleeneLattice A :=
  Order.ThreeValuedLukasiewiczAlgebra.toKleeneLattice A

/-- Monteiro's theorem: every three-valued Łukasiewicz algebra satisfies the Kleene inequality
`a ⊓ ~a ≤ b ⊔ ~b`. -/
theorem inf_inv_le_sup_inv (a b : A) :
    a ⊓ InvolutionLattice.inv a ≤ b ⊔ InvolutionLattice.inv b :=
  let _ : KleeneLattice A := toKleeneLattice A
  PseudoKleeneAlgebra.inf_inv_le_sup_inv a b

/-- An element `a` of a three-valued Łukasiewicz algebra is central if `~a = a`. -/
abbrev IsCenter := @Order.ThreeValuedLukasiewiczAlgebra.IsCenter

/-- Lemma 5.8: any three-valued Łukasiewicz algebra has at most one central element. -/
theorem isCenter_unique {a b : A} (ha : IsCenter a) (hb : IsCenter b) : a = b :=
  Order.ThreeValuedLukasiewiczAlgebra.IsCenter.unique ha hb

end ThreeValuedLukasiewiczAlgebra

/-- A centred three-valued Łukasiewicz algebra (`c3Ł`-algebra) in the sense of Moisil and Monteiro,
reusing the canonical carrier `Order.CenteredThreeValuedLukasiewiczAlgebra`. -/
abbrev C3LAlgebra := Order.CenteredThreeValuedLukasiewiczAlgebra

namespace C3LAlgebra

variable {A : Type u} [C3LAlgebra A]

open ThreeValuedLukasiewiczAlgebra

/-- The distinguished constant `center` of a `C3LAlgebra` is central. -/
theorem isCenter_center : IsCenter (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) :=
  Order.CenteredThreeValuedLukasiewiczAlgebra.isCenter_center

/-- Lemma 5.8: in a `C3LAlgebra`, any central element equals `center`. -/
theorem center_unique {a : A} (ha : IsCenter a) :
    a = (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) :=
  Order.CenteredThreeValuedLukasiewiczAlgebra.center_unique ha

/-- In a `C3LAlgebra`, an element is central if and only if it equals `center`. -/
@[grind =]
theorem isCenter_iff_eq_center (a : A) :
    IsCenter a ↔ a = (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) :=
  ⟨fun ha ↦ center_unique ha, fun h ↦ h ▸ isCenter_center⟩

@[simp, grind =]
theorem nabla_center :
    Order.ThreeValuedLukasiewiczAlgebra.nabla
      (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) = ⊤ :=
  isCenter_center.nabla_eq_top

theorem inf_inv_le_center (a : A) :
    a ⊓ InvolutionLattice.inv a ≤ (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) := by
  calc
    a ⊓ InvolutionLattice.inv a
      ≤ (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) ⊔
          InvolutionLattice.inv (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) :=
        ThreeValuedLukasiewiczAlgebra.inf_inv_le_sup_inv a _
    _ = Order.CenteredThreeValuedLukasiewiczAlgebra.center := by
        rw [Order.CenteredThreeValuedLukasiewiczAlgebra.inv_center, sup_idem]

theorem center_le_sup_inv (a : A) :
    (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) ≤ a ⊔ InvolutionLattice.inv a := by
  calc
    (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A)
      = (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) ⊓
          InvolutionLattice.inv (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A) := by
        rw [Order.CenteredThreeValuedLukasiewiczAlgebra.inv_center, inf_idem]
    _ ≤ a ⊔ InvolutionLattice.inv a :=
        ThreeValuedLukasiewiczAlgebra.inf_inv_le_sup_inv _ a

end C3LAlgebra

/-! ### Section 5.3: Centred Three-Valued MV-Algebras -/

/-- A centred three-valued MV-algebra (`MV₃`-algebra) is an MV-algebra `(A, ⊕, ~, 0)` satisfying
the three-valued Grigolia equation `a ⊕ (a ⊕ a) = a ⊕ a` equipped with a distinguished central
constant `center` (`c`) satisfying `~c = c`. -/
@[ext]
class C3MVAlgebra (A : Type u) extends MVAlgebra A where
  /-- Three-valued MV-algebra equation: `a ⊕ (a ⊕ a) = a ⊕ a`. -/
  mvAdd_three_eq_two : ∀ a : A, mvAdd a (mvAdd a a) = mvAdd a a
  /-- The distinguished central constant `c` of a centred three-valued MV-algebra. -/
  center : A
  /-- Centrality equation `~c = c`. -/
  mvNeg_center : mvNeg center = center

namespace C3MVAlgebra

variable {A : Type u} [C3MVAlgebra A]

open MVAlgebra

attribute [local simp, local grind =] mvAdd_three_eq_two mvNeg_center

@[simp, grind =]
theorem mvAdd_two_add_self (a : A) : mvAdd (mvAdd a a) a = mvAdd a a := by
  rw [mvAdd_comm, mvAdd_three_eq_two]

@[simp, grind =]
theorem mvMul_three_eq_two (a : A) : mvMul a (mvMul a a) = mvMul a a := by
  simp [mvMul_def]

end C3MVAlgebra

end Papers.arxiv_2402_12514
