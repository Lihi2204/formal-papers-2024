module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi,
   "Jordan left $\alpha$-centralizer on certain algebras", arXiv:2410.02553,
   https://arxiv.org/abs/2410.02553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/abs/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Tactic.NoncommRing

/-!
# Jordan Left $\alpha$-Centralizers on Algebras and Rings

This module formalizes Sections 1 and 2 (through Corollary 2.3) of Eisaei, Mehdipour, and Moghimi,
*Jordan left $\alpha$-centralizer on certain algebras* (`arXiv:2410.02553`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2410_02553.IsLeftAlphaCentralizer`,
  `Papers.arxiv_2410_02553.IsJordanLeftAlphaCentralizer`: left $\alpha$-centralizers and Jordan
  left $\alpha$-centralizers, with `@[simp, grind =]` characterizations and bridging equivalences
  to `Ring.IsLeftCentralizer` and `Ring.IsJordanLeftCentralizer` when $\alpha = \mathrm{id}$.
- `Papers.arxiv_2410_02553.IsJordanLeftAlphaCentralizer.map_mul_add_mul`,
  `Papers.arxiv_2410_02553.IsJordanLeftAlphaCentralizer.map_mul_assoc`: Zalar-type
  anticommutator and triple-product identities.
- `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id`,
  `Papers.arxiv_2410_02553.isTwoTorsionFree_of_module_field`,
  `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra`:
  every Jordan left $\alpha$-centralizer on a 2-torsion-free ring or algebra over a field with
  $2 \ne 0$ possessing a right identity is a left $\alpha$-centralizer.
- `Papers.arxiv_2410_02553.eq_mul_of_isJordanLeftAlphaCentralizer_unital_ring`,
  `Papers.arxiv_2410_02553.eq_mul_of_isJordanLeftAlphaCentralizer_unital`: explicit formula
  `T x = T 1 * α x` in the unital setting.
- `Papers.arxiv_2410_02553.continuous_of_isJordanLeftAlphaCentralizer_of_unital_normedAlgebra`,
  `Papers.arxiv_2410_02553.norm_apply_le_of_isJordanLeftAlphaCentralizer_unital`: continuity
  and operator norm bound `‖T x‖ ≤ ‖T 1‖ * ‖α‖ * ‖x‖` on unital normed algebras.
- `Papers.arxiv_2410_02553.RightIdWitnessAlg`: non-unital `ℝ`-algebra with a right identity and
  no left identity, witnessing non-trivial $\alpha$ and $T$.

## Source correspondence

- `main.tex`:
  - Section 1 (pp. 1–2): `IsLeftAlphaCentralizer`, `IsJordanLeftAlphaCentralizer`,
    `isLeftAlphaCentralizer_id_iff`, `isJordanLeftAlphaCentralizer_id_iff`.
  - Section 2, Theorem 2.1, Equations,,,: `IsJordanLeftAlphaCentralizer.map_mul_add_mul`,
    `IsJordanLeftAlphaCentralizer.map_mul_assoc`,
    `isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id`,
    `isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra`.
  - Section 2, Remark 2.2(i)–(ii):
    `isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id`,
    `eq_mul_of_isJordanLeftAlphaCentralizer_unital_ring`,
    `eq_mul_of_isJordanLeftAlphaCentralizer_unital`.
  - Section 2, Corollary 2.3:
    `continuous_of_isJordanLeftAlphaCentralizer_of_unital_normedAlgebra`,
    `norm_apply_le_of_isJordanLeftAlphaCentralizer_unital`.

## Formalization Notes

- Theorem 2.1, Remark 2.2(ii), and Corollary 2.3 require `2 ≠ 0` in the base field
  (`[NeZero (2 : 𝕜)]`), and Remark 2.2(i) requires 2-torsion-freeness (`IsTwoTorsionFree R`)
  rather than `char(R) ≠ 2`.
- In the proof of Theorem 2.1 in `main.tex`, display writes `T(x)\alpha(x)` for
  `T(x)\alpha(y)`, writes `\alpha(x)\alpha(x)` for `\alpha(x)\alpha(u)`, line 194
  writes `\alpha(x)` for `\alpha(u)`, and omits the outer `T` and `\alpha(u+r)`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02553

namespace Ring

/-- An additive endomorphism `T : R →+ R` is a classical *left centralizer* if
`T (x * y) = T x * y` for all `x, y : R`. -/
def IsLeftCentralizer {R : Type*} [AddZeroClass R] [Mul R] (T : R →+ R) : Prop :=
  ∀ x y : R, T (x * y) = T x * y

/-- An additive endomorphism `T : R →+ R` is a classical *Jordan left centralizer* if
`T (x * x) = T x * x` for all `x : R`. -/
def IsJordanLeftCentralizer {R : Type*} [AddZeroClass R] [Mul R] (T : R →+ R) : Prop :=
  ∀ x : R, T (x * x) = T x * x

end Ring

/-- Typeclass asserting that an additive monoid has no nonzero `2`-torsion. -/
class IsTwoTorsionFree (R : Type*) [AddMonoid R] : Prop where
  /-- If `2 • x = 0`, then `x = 0`. -/
  eq_zero_of_two_nsmul_eq_zero : ∀ {x : R}, 2 • x = 0 → x = 0

export IsTwoTorsionFree (eq_zero_of_two_nsmul_eq_zero)

/-- Cancellation of `2 • ·` in a `2`-torsion-free additive commutative group. -/
theorem eq_of_two_nsmul_eq {R : Type*} [AddCommGroup R] [IsTwoTorsionFree R] {x y : R}
    (h : 2 • x = 2 • y) : x = y := by
  apply sub_eq_zero.mp
  apply IsTwoTorsionFree.eq_zero_of_two_nsmul_eq_zero
  rw [two_nsmul, sub_add_sub_comm, ← two_nsmul, ← two_nsmul, h, sub_self]

/-! ### 1. Definitions and classical centralizer bridges -/

section Definitions

variable {R : Type*} [AddZeroClass R] [Mul R]

/-- An additive endomorphism `T : R →+ R` is a *left `α`-centralizer* if
`T (x * y) = T x * α y` for all `x, y : R`. -/
def IsLeftAlphaCentralizer (α : R → R) (T : R →+ R) : Prop :=
  ∀ x y : R, T (x * y) = T x * α y

/-- Characterization of `IsLeftAlphaCentralizer`. -/
@[simp, grind =]
theorem isLeftAlphaCentralizer_iff (α : R → R) (T : R →+ R) :
    IsLeftAlphaCentralizer α T ↔ ∀ x y : R, T (x * y) = T x * α y :=
  Iff.rfl

/-- A left `id`-centralizer is the same as a classical left centralizer
`Ring.IsLeftCentralizer`. -/
theorem isLeftAlphaCentralizer_id_iff (T : R →+ R) :
    IsLeftAlphaCentralizer id T ↔ Ring.IsLeftCentralizer T :=
  Iff.rfl

/-- An additive endomorphism `T : R →+ R` is a *Jordan left `α`-centralizer* if
`T (x * x) = T x * α x` for all `x : R`. -/
def IsJordanLeftAlphaCentralizer (α : R → R) (T : R →+ R) : Prop :=
  ∀ x : R, T (x * x) = T x * α x

/-- Characterization of `IsJordanLeftAlphaCentralizer`. -/
@[simp, grind =]
theorem isJordanLeftAlphaCentralizer_iff (α : R → R) (T : R →+ R) :
    IsJordanLeftAlphaCentralizer α T ↔ ∀ x : R, T (x * x) = T x * α x :=
  Iff.rfl

/-- A Jordan left `id`-centralizer is the same as a classical Jordan left centralizer
`Ring.IsJordanLeftCentralizer`. -/
theorem isJordanLeftAlphaCentralizer_id_iff (T : R →+ R) :
    IsJordanLeftAlphaCentralizer id T ↔ Ring.IsJordanLeftCentralizer T :=
  Iff.rfl

/-- Every left `α`-centralizer is a Jordan left `α`-centralizer. -/
theorem IsLeftAlphaCentralizer.toIsJordanLeftAlphaCentralizer {α : R → R} {T : R →+ R}
    (hT : IsLeftAlphaCentralizer α T) : IsJordanLeftAlphaCentralizer α T :=
  fun x ↦ hT x x

end Definitions

/-! ### 2. Zalar-type identities for Jordan left $\alpha$-centralizers -/

section ZalarIdentities

/-- Anticommutator identity for Jordan left `α`-centralizers:
`T (x * y + y * x) = T x * α y + T y * α x` for all `x, y : R`. -/
theorem IsJordanLeftAlphaCentralizer.map_mul_add_mul {R : Type*} [NonUnitalRing R]
    {α : R →ₙ+* R} {T : R →+ R} (hT : IsJordanLeftAlphaCentralizer α T) (x y : R) :
    T (x * y + y * x) = T x * α y + T y * α x := by
  have hxy := hT (x + y)
  have hlhs : T ((x + y) * (x + y)) = T (x * x) + T (x * y + y * x) + T (y * y) := by
    have hmul : (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by noncomm_ring
    rw [hmul, map_add, map_add]
  have hrhs : T (x + y) * α (x + y) =
      T x * α x + (T x * α y + T y * α x) + T y * α y := by
    rw [map_add, map_add]
    noncomm_ring
  rw [hlhs, hrhs, hT x, hT y] at hxy
  exact add_left_cancel (add_right_cancel hxy)

/-- Triple-product identity for Jordan left `α`-centralizers over a 2-torsion-free associative
ring: `T (x * y * x) = T x * α y * α x` for all `x, y : R`. -/
theorem IsJordanLeftAlphaCentralizer.map_mul_assoc {R : Type*} [NonUnitalRing R]
    [IsTwoTorsionFree R] {α : R →ₙ+* R} {T : R →+ R}
    (hT : IsJordanLeftAlphaCentralizer α T) (x y : R) :
    T (x * y * x) = T x * α y * α x := by
  have h1 := hT.map_mul_add_mul x (x * y + y * x)
  have hlhs : T (x * (x * y + y * x) + (x * y + y * x) * x) =
      T x * α x * α y + T y * α x * α x + 2 • T (x * y * x) := by
    have hmul : x * (x * y + y * x) + (x * y + y * x) * x =
        (x * x * y + y * (x * x)) + 2 • (x * y * x) := by
      rw [two_nsmul]
      noncomm_ring
    rw [hmul, map_add, hT.map_mul_add_mul (x * x) y, hT x, map_nsmul, map_mul, mul_assoc,
      ← mul_assoc (T y) (α x) (α x)]
  have hrhs : T x * α (x * y + y * x) + T (x * y + y * x) * α x =
      T x * α x * α y + T y * α x * α x + 2 • (T x * α y * α x) := by
    rw [map_add, map_mul, map_mul, hT.map_mul_add_mul x y, two_nsmul]
    noncomm_ring
  rw [hlhs, hrhs] at h1
  exact eq_of_two_nsmul_eq (add_left_cancel h1)

end ZalarIdentities

/-! ### 3. Right-identity theorem, unital formula, and normed continuity -/

section MainTheorems

/-- On a 2-torsion-free non-unital ring `R` with a right identity `u`, every Jordan left
`α`-centralizer for a ring endomorphism `α : R →ₙ+* R` is a left `α`-centralizer. -/
theorem isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id
    {R : Type*} [NonUnitalRing R] [IsTwoTorsionFree R] {α : R →ₙ+* R} {T : R →+ R}
    (hT : IsJordanLeftAlphaCentralizer α T) {u : R} (hu : ∀ x : R, x * u = x) :
    IsLeftAlphaCentralizer α T := by
  have hux (z : R) : T (u * z) = T u * α z := by
    calc
      T (u * z) = T (u * z * u) := by rw [mul_assoc, hu z]
      _ = T u * α z * α u := hT.map_mul_assoc u z
      _ = T u * (α z * α u) := mul_assoc _ _ _
      _ = T u * α (z * u) := by rw [map_mul]
      _ = T u * α z := by rw [hu z]
  intro x y
  let r : R := x - u * x
  have hzr (z : R) : z * r = 0 := by
    dsimp [r]
    rw [mul_sub, ← mul_assoc, hu z, sub_self]
  have hmul_ur : (u + r) * y * (u + r) = u * y + r * y := by
    calc
      (u + r) * y * (u + r) = (u + r) * y * u + (u + r) * y * r := mul_add _ _ _
      _ = (u + r) * y + 0 := by rw [hu ((u + r) * y), mul_assoc, hzr y, mul_zero]
      _ = u * y + r * y := by rw [add_zero, add_mul]
  have hrhs_ur : α y * α (u + r) = α y := by
    rw [← map_mul, mul_add, hu y, hzr y, add_zero]
  have hry_eq : T (u * y) + T (r * y) = T u * α y + T r * α y := by
    calc
      T (u * y) + T (r * y) = T (u * y + r * y) := (map_add T _ _).symm
      _ = T ((u + r) * y * (u + r)) := by rw [hmul_ur]
      _ = T (u + r) * α y * α (u + r) := hT.map_mul_assoc (u + r) y
      _ = T (u + r) * (α y * α (u + r)) := mul_assoc _ _ _
      _ = T (u + r) * α y := by rw [hrhs_ur]
      _ = T u * α y + T r * α y := by rw [map_add, add_mul]
  have hry : T (r * y) = T r * α y := by
    rw [hux y] at hry_eq
    exact add_left_cancel hry_eq
  calc
    T (x * y) = T (r * y + u * (x * y)) := by
      dsimp [r]
      have hdecomp : (x - u * x) * y + u * (x * y) = x * y := by noncomm_ring
      rw [hdecomp]
    _ = T (r * y) + T (u * (x * y)) := map_add T _ _
    _ = T r * α y + T u * α (x * y) := by rw [hry, hux (x * y)]
    _ = (T x - T (u * x)) * α y + (T u * α x) * α y := by
      dsimp [r]
      rw [map_sub, map_mul α, mul_assoc]
    _ = T x * α y - T (u * x) * α y + T (u * x) * α y := by rw [sub_mul, hux x]
    _ = T x * α y := sub_add_cancel _ _

/-- Any module over a field of characteristic not equal to `2` is 2-torsion-free. -/
theorem isTwoTorsionFree_of_module_field {𝕜 R : Type*} [Field 𝕜] [NeZero (2 : 𝕜)]
    [AddCommGroup R] [Module 𝕜 R] : IsTwoTorsionFree R where
  eq_zero_of_two_nsmul_eq_zero {x} hx := by
    have hx' : (2 : 𝕜) • x = 0 := by simpa [two_nsmul, two_smul] using hx
    exact (smul_eq_zero.mp hx').resolve_left (NeZero.ne 2)

/-- On a non-unital ring `A` equipped with a `𝕜`-module structure over a field `𝕜` with
`2 ≠ 0` and possessing a right identity `u`, every Jordan left `α`-centralizer for
`α : A →ₙₐ[𝕜] A` is a left `α`-centralizer. -/
theorem isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra
    {𝕜 A : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] [NonUnitalRing A] [Module 𝕜 A]
    {α : A →ₙₐ[𝕜] A} {T : A →+ A} (hT : IsJordanLeftAlphaCentralizer α T) {u : A}
    (hu : ∀ x : A, x * u = x) : IsLeftAlphaCentralizer α T := by
  have : IsTwoTorsionFree A := isTwoTorsionFree_of_module_field (𝕜 := 𝕜)
  exact isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id
    (α := (α : A →ₙ+* A)) hT hu

/-- On a 2-torsion-free unital ring `R`, every Jordan left `α`-centralizer satisfies
`T x = T 1 * α x` for all `x : R`. -/
theorem eq_mul_of_isJordanLeftAlphaCentralizer_unital_ring
    {R : Type*} [Ring R] [IsTwoTorsionFree R] {α : R →ₙ+* R} {T : R →+ R}
    (hT : IsJordanLeftAlphaCentralizer α T) (x : R) : T x = T 1 * α x := by
  have hL := isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_of_right_id hT mul_one
  calc
    T x = T (1 * x) := by rw [one_mul]
    _ = T 1 * α x := hL 1 x

/-- On a unital algebra `A` over a field `𝕜` with `2 ≠ 0`, every Jordan left `α`-centralizer
satisfies `T x = T 1 * α x` for all `x : A`. -/
theorem eq_mul_of_isJordanLeftAlphaCentralizer_unital
    {𝕜 A : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] [Ring A] [Algebra 𝕜 A] {α : A →ₙₐ[𝕜] A}
    {T : A →+ A} (hT : IsJordanLeftAlphaCentralizer α T) (x : A) : T x = T 1 * α x := by
  have hL := isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra hT mul_one
  calc
    T x = T (1 * x) := by rw [one_mul]
    _ = T 1 * α x := hL 1 x

/-- Explicit operator-norm bound `‖T x‖ ≤ ‖T 1‖ * ‖α‖ * ‖x‖` for a Jordan left `α`-centralizer
with respect to a multiplicative bounded linear operator `α : A →L[𝕜] A` on a unital normed
algebra over a nontrivially normed field with `2 ≠ 0`. -/
theorem norm_apply_le_of_isJordanLeftAlphaCentralizer_unital
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)] [NormedRing A]
    [NormedAlgebra 𝕜 A] {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →+ A} (hT : IsJordanLeftAlphaCentralizer α T) (x : A) :
    ‖T x‖ ≤ ‖T 1‖ * ‖α‖ * ‖x‖ := by
  let αAlg : A →ₙₐ[𝕜] A :=
    { toFun := α
      map_zero' := α.map_zero
      map_add' := α.map_add
      map_smul' := α.map_smul
      map_mul' := hα }
  have hT' : IsJordanLeftAlphaCentralizer αAlg T := fun y ↦ hT y
  have hTx : T x = T 1 * α x := eq_mul_of_isJordanLeftAlphaCentralizer_unital hT' x
  calc
    ‖T x‖ = ‖T 1 * α x‖ := by rw [hTx]
    _ ≤ ‖T 1‖ * ‖α x‖ := norm_mul_le (T 1) (α x)
    _ ≤ ‖T 1‖ * (‖α‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (α.le_opNorm x) (norm_nonneg (T 1))
    _ = ‖T 1‖ * ‖α‖ * ‖x‖ := (mul_assoc _ _ _).symm

/-- On a unital normed algebra `A` over a nontrivially normed field `𝕜` with `2 ≠ 0`, every
Jordan left `α`-centralizer for a continuous algebra endomorphism `α : A →ₙₐ[𝕜] A` is
continuous. -/
theorem continuous_of_isJordanLeftAlphaCentralizer_of_unital_normedAlgebra
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)] [NormedRing A]
    [NormedAlgebra 𝕜 A] {α : A →ₙₐ[𝕜] A} (hα : Continuous α) {T : A →+ A}
    (hT : IsJordanLeftAlphaCentralizer α T) : Continuous T := by
  let αL : A →L[𝕜] A :=
    { toFun := α
      map_add' := map_add α
      map_smul' := map_smul α
      cont := hα }
  have hbound : ∀ x : A, ‖T x‖ ≤ (‖T 1‖ * ‖αL‖) * ‖x‖ :=
    norm_apply_le_of_isJordanLeftAlphaCentralizer_unital (fun x y ↦ map_mul α x y) hT
  exact AddMonoidHomClass.continuous_of_bound T (‖T 1‖ * ‖αL‖) hbound

end MainTheorems

/-! ### 4. Non-vacuity witness: non-unital right-identity algebra -/

section NonVacuityWitness

/-- Two-dimensional non-unital `ℝ`-algebra with multiplication `(a, b) * (c, d) = (a * c, b * c)`,
possessing right identities `(1, t)` and no left identity. -/
@[ext]
structure RightIdWitnessAlg where
  /-- First coordinate. -/
  fst : ℝ
  /-- Second coordinate. -/
  snd : ℝ

namespace RightIdWitnessAlg

instance instZero : Zero RightIdWitnessAlg := ⟨⟨0, 0⟩⟩

@[simp, grind =]
theorem zero_fst : (0 : RightIdWitnessAlg).fst = 0 := rfl

@[simp, grind =]
theorem zero_snd : (0 : RightIdWitnessAlg).snd = 0 := rfl

instance instAdd : Add RightIdWitnessAlg :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

@[simp, grind =]
theorem add_fst (x y : RightIdWitnessAlg) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =]
theorem add_snd (x y : RightIdWitnessAlg) : (x + y).snd = x.snd + y.snd := rfl

instance instNeg : Neg RightIdWitnessAlg := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

@[simp, grind =]
theorem neg_fst (x : RightIdWitnessAlg) : (-x).fst = -x.fst := rfl

@[simp, grind =]
theorem neg_snd (x : RightIdWitnessAlg) : (-x).snd = -x.snd := rfl

instance instSub : Sub RightIdWitnessAlg :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp, grind =]
theorem sub_fst (x y : RightIdWitnessAlg) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =]
theorem sub_snd (x y : RightIdWitnessAlg) : (x - y).snd = x.snd - y.snd := rfl

instance instMul : Mul RightIdWitnessAlg :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.fst⟩⟩

@[simp, grind =]
theorem mul_fst (x y : RightIdWitnessAlg) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =]
theorem mul_snd (x y : RightIdWitnessAlg) : (x * y).snd = x.snd * y.fst := rfl

instance instSMulReal : SMul ℝ RightIdWitnessAlg :=
  ⟨fun c x ↦ ⟨c * x.fst, c * x.snd⟩⟩

@[simp, grind =]
theorem smul_fst (c : ℝ) (x : RightIdWitnessAlg) : (c • x).fst = c * x.fst := rfl

@[simp, grind =]
theorem smul_snd (c : ℝ) (x : RightIdWitnessAlg) : (c • x).snd = c * x.snd := rfl

instance instNonUnitalRing : NonUnitalRing RightIdWitnessAlg where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp [mul_add]
  right_distrib a b c := by ext <;> simp [add_mul]

instance instModuleReal : Module ℝ RightIdWitnessAlg where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance instIsScalarTowerReal : IsScalarTower ℝ RightIdWitnessAlg RightIdWitnessAlg where
  smul_assoc c x y := by ext <;> simp [mul_assoc]

instance instSMulCommClassReal : SMulCommClass ℝ RightIdWitnessAlg RightIdWitnessAlg where
  smul_comm c x y := by ext <;> simp [mul_left_comm]

end RightIdWitnessAlg

/-- Distinguished right identity `(1, 0)` of `RightIdWitnessAlg`. -/
def rightIdWitnessUnit : RightIdWitnessAlg := ⟨1, 0⟩

@[simp, grind =]
theorem rightIdWitnessUnit_fst : rightIdWitnessUnit.fst = 1 := rfl

@[simp, grind =]
theorem rightIdWitnessUnit_snd : rightIdWitnessUnit.snd = 0 := rfl

/-- `rightIdWitnessUnit` is a right identity on `RightIdWitnessAlg`. -/
theorem rightIdWitnessUnit_mul_right (x : RightIdWitnessAlg) :
    x * rightIdWitnessUnit = x := by
  ext <;> simp

/-- `RightIdWitnessAlg` has no left identity and is therefore genuinely non-unital. -/
theorem rightIdWitnessAlg_no_left_id :
    ¬ ∃ e : RightIdWitnessAlg, ∀ x : RightIdWitnessAlg, e * x = x := by
  rintro ⟨e, he⟩
  have h := congrArg RightIdWitnessAlg.snd (he ⟨0, 1⟩)
  simp at h

/-- Non-trivial `ℝ`-algebra endomorphism `α(a, b) = (a, -b)` on `RightIdWitnessAlg`. -/
def witnessAlpha : RightIdWitnessAlg →ₙₐ[ℝ] RightIdWitnessAlg where
  toFun x := ⟨x.fst, -x.snd⟩
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp, grind =]
theorem witnessAlpha_apply (x : RightIdWitnessAlg) :
    witnessAlpha x = ⟨x.fst, -x.snd⟩ := rfl

/-- `witnessAlpha` is distinct from the identity endomorphism. -/
theorem witnessAlpha_ne_id :
    witnessAlpha ≠ NonUnitalAlgHom.id ℝ RightIdWitnessAlg := by
  intro h
  have h1 := congrArg RightIdWitnessAlg.snd (DFunLike.congr_fun h ⟨0, 1⟩)
  norm_num at h1

/-- `witnessAlpha` is nonzero. -/
theorem witnessAlpha_ne_zero : witnessAlpha ≠ 0 := by
  intro h
  have h1 := congrArg RightIdWitnessAlg.fst (DFunLike.congr_fun h ⟨1, 0⟩)
  norm_num at h1

/-- Non-trivial additive map `T(a, b) = (b, a)` on `RightIdWitnessAlg`. -/
def witnessCentralizer : RightIdWitnessAlg →+ RightIdWitnessAlg where
  toFun x := ⟨x.snd, x.fst⟩
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp, grind =]
theorem witnessCentralizer_apply (x : RightIdWitnessAlg) :
    witnessCentralizer x = ⟨x.snd, x.fst⟩ := rfl

/-- `witnessCentralizer` is a Jordan left `witnessAlpha`-centralizer on `RightIdWitnessAlg`. -/
theorem witnessCentralizer_isJordan :
    IsJordanLeftAlphaCentralizer witnessAlpha witnessCentralizer := by
  intro x
  ext <;> simp

/-- `witnessCentralizer` is a left `witnessAlpha`-centralizer, verified via the right-identity
algebra theorem. -/
theorem witnessCentralizer_isLeft :
    IsLeftAlphaCentralizer witnessAlpha witnessCentralizer :=
  isLeftAlphaCentralizer_of_isJordanLeftAlphaCentralizer_algebra
    witnessCentralizer_isJordan rightIdWitnessUnit_mul_right

/-- `witnessCentralizer` is nonzero and is not given by left multiplication `x ↦ m * α x`. -/
theorem witnessCentralizer_nontrivial :
    witnessCentralizer ≠ 0 ∧
      ∀ m : RightIdWitnessAlg, ∃ x : RightIdWitnessAlg,
        witnessCentralizer x ≠ m * witnessAlpha x := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := congrArg RightIdWitnessAlg.fst (DFunLike.congr_fun h ⟨0, 1⟩)
    norm_num at h1
  · intro m
    refine ⟨⟨0, 1⟩, ?_⟩
    intro h
    have h1 := congrArg RightIdWitnessAlg.fst h
    norm_num at h1

end NonVacuityWitness

end Papers.arxiv_2410_02553
