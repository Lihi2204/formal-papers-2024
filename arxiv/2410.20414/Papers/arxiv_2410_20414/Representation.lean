module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Xiong, "Skew-Hom-Lie algebras in
   Semi-Euclidean spaces", arXiv:2410.20414 (v1), https://arxiv.org/abs/2410.20414. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20414.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Representations and Pseudo-Adjoint Action of Skew-Hom-Lie Algebras

Formalization of Section 2 (Proposition 2.5, Remark 2.6 expansion, Definition 2.7, Theorem 2.8,
Definition 2.9, Remark 2.10, and Proposition 2.11) of Zhen Xiong, *"Skew-Hom-Lie algebras in
Semi-Euclidean spaces"* (`arXiv:2410.20414v1`).

## Main declarations

- `Papers.arxiv_2410_20414.adAlpha`, `Papers.arxiv_2410_20414.adAlpha_adAlpha`,
  `Papers.arxiv_2410_20414.glSkewBracket`, `Papers.arxiv_2410_20414.glSkewHomLieAlgebra`,
  `Papers.arxiv_2410_20414.instIsRegularGlSkewHomLieAlgebra`: equips `Module.End R V` with the
  regular skew-Hom-Lie structure `([A, B]_α = α A α B α - α B α A α, Ad_α(B) = α B α)` whenever
  `α * α = -1`.
- `Papers.arxiv_2410_20414.glSkewBracket_adAlpha_sq`: cyclic-summand expansion of
  `[[A, B]_α, Ad_α^2(C)]_α` when `α * α = -1`.
- `Papers.arxiv_2410_20414.SkewHomLieRep`: representations `ρ : 𝔤 →ₗ[R] Module.End R V` of a
  skew-Hom-Lie algebra `(𝔤, [·, ·], β)` on `V` with respect to `φ : Module.End R V`.
- `Papers.arxiv_2410_20414.SkewHomLieRep.toSkewHomLieAlgebraHom`,
  `Papers.arxiv_2410_20414.SkewHomLieRep.ofSkewHomLieAlgebraHom`,
  `Papers.arxiv_2410_20414.SkewHomLieRep.equivSkewHomLieAlgebraHom`,
  `Papers.arxiv_2410_20414.isRep_iff_isSkewHomLieAlgebraHom`: equivalence between
  representations with respect to `α` (`α * α = -1`) and morphisms into `(𝔤𝔩(V), [·, ·]_α, Ad_α)`.
- `Papers.arxiv_2410_20414.endTwistEquiv`, `Papers.arxiv_2410_20414.endSkewHomLieRep`: the
  linear automorphism `V ≃ₗ[R] V` induced by `α * α = -1` and tautological representation of
  `glSkewHomLieAlgebra α hα` on `V`.
- `Papers.arxiv_2410_20414.pseudoAdjoint`, `Papers.arxiv_2410_20414.pseudoAdjoint_homJacobi`,
  `Papers.arxiv_2410_20414.pseudoAdjointHom`, `Papers.arxiv_2410_20414.pseudoAdjointRep`:
  the pseudo-adjoint map `ad^*_x y = -[x, y]`, its Hom-Jacobi identity, and its morphism and
  representation structures when `β * β = -1`.

## Source correspondence

- `main.tex` (`arXiv:2410.20414v1`):
  - Section 2, Proposition 2.5 (L379–406) & Section 4 (L571) — `adAlpha`, `adAlpha_adAlpha`,
    `glSkewBracket`, `glSkewHomLieAlgebra`, `instIsRegularGlSkewHomLieAlgebra`
  - Section 2, Remark 2.6 (L407–416) — `glSkewBracket_adAlpha_sq` (and dimension analysis in
    `Papers/arxiv_2410_20414/ErrataCounterexamples.lean`)
  - Section 2, Definition 2.7 (L418–428) — `SkewHomLieRep`
  - Section 2, Theorem 2.8 (L430–455) — `SkewHomLieRep.toSkewHomLieAlgebraHom`,
    `SkewHomLieRep.ofSkewHomLieAlgebraHom`, `SkewHomLieRep.equivSkewHomLieAlgebraHom`,
    `isRep_iff_isSkewHomLieAlgebraHom`
  - Section 2, Definition 2.9 (L456–458) — `pseudoAdjoint`
  - Section 2, Remark 2.10 (L459–465) — `pseudoAdjoint_homJacobi`
  - Section 2, Proposition 2.11 (L466–482) — `pseudoAdjointHom`, `pseudoAdjointRep`,
    `SkewHomLieAlgebra.two_nsmul_bracket_eq_zero_of_twist_sq_eq_neg_one`
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2410_20414

private theorem end_mul_apply {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl

/-! ### 1. Skew-Hom-Lie Structure on `𝔤𝔩(V)` -/

section EndomorphismAlgebra

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- The conjugation-like twisting map `Ad_α(B) = α ∘ B ∘ α` on `Module.End R V`. -/
def adAlpha (α : Module.End R V) : Module.End R (Module.End R V) where
  toFun B := α * B * α
  map_add' B₁ B₂ := by noncomm_ring
  map_smul' r B := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Evaluation of `adAlpha α`. -/
@[simp, grind =]
theorem adAlpha_apply (α B : Module.End R V) : adAlpha α B = α * B * α := rfl

/-- The `α`-twisted commutator bracket `[A, B]_α = α A α B α - α B α A α` on `Module.End R V`. -/
def glSkewBracket (α : Module.End R V) :
    Module.End R V →ₗ[R] Module.End R V →ₗ[R] Module.End R V where
  toFun A :=
    { toFun B := α * A * α * B * α - α * B * α * A * α
      map_add' B₁ B₂ := by noncomm_ring
      map_smul' r B := by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
  map_add' A₁ A₂ := LinearMap.ext fun B ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    noncomm_ring
  map_smul' r A := LinearMap.ext fun B ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

/-- Evaluation of `glSkewBracket α`. -/
@[simp, grind =]
theorem glSkewBracket_apply (α A B : Module.End R V) :
    glSkewBracket α A B = α * A * α * B * α - α * B * α * A * α := rfl

/-- For any `α : Module.End R V` satisfying `α * α = -1`, `(Module.End R V, [·, ·]_α, Ad_α)` is a
skew-Hom-Lie algebra. -/
def glSkewHomLieAlgebra (α : Module.End R V) (hα : α * α = -1) :
    SkewHomLieAlgebra R (Module.End R V) where
  twist := adAlpha α
  bracket := glSkewBracket α
  bracket_self' A := sub_self _
  map_bracket' A B := by
    have h1 : adAlpha α (glSkewBracket α A B) = A * α * B - B * α * A := by
      simp only [adAlpha_apply, glSkewBracket_apply]
      calc α * (α * A * α * B * α - α * B * α * A * α) * α
          = (α * α) * A * α * B * (α * α) - (α * α) * B * α * A * (α * α) := by noncomm_ring
        _ = (-1) * A * α * B * (-1) - (-1) * B * α * A * (-1) := by rw [hα]
        _ = A * α * B - B * α * A := by noncomm_ring
    have h2 : glSkewBracket α (adAlpha α A) (adAlpha α B) = -(A * α * B - B * α * A) := by
      simp only [adAlpha_apply, glSkewBracket_apply]
      calc α * (α * A * α) * α * (α * B * α) * α - α * (α * B * α) * α * (α * A * α) * α
          = (α * α) * A * (α * α) * (α * B) * (α * α) -
              (α * α) * B * (α * α) * (α * A) * (α * α) := by noncomm_ring
        _ = (-1) * A * (-1) * (α * B) * (-1) - (-1) * B * (-1) * (α * A) * (-1) := by rw [hα]
        _ = -(A * α * B - B * α * A) := by noncomm_ring
    rw [h1, h2, neg_neg]
  hom_jacobi' A B C := by
    have hterm (X Y Z : Module.End R V) :
        glSkewBracket α (glSkewBracket α Y Z) (adAlpha α X) =
          -Y * α * Z * α * X + Z * α * Y * α * X + X * α * Y * α * Z - X * α * Z * α * Y := by
      simp only [adAlpha_apply, glSkewBracket_apply]
      calc α * (α * Y * α * Z * α - α * Z * α * Y * α) * α * (α * X * α) * α -
              α * (α * X * α) * α * (α * Y * α * Z * α - α * Z * α * Y * α) * α
          = (α * α) * Y * α * Z * (α * α) * (α * X) * (α * α) -
              (α * α) * Z * α * Y * (α * α) * (α * X) * (α * α) -
              (α * α) * X * (α * α) * (α * Y) * α * Z * (α * α) +
              (α * α) * X * (α * α) * (α * Z) * α * Y * (α * α) := by noncomm_ring
        _ = (-1) * Y * α * Z * (-1) * (α * X) * (-1) -
              (-1) * Z * α * Y * (-1) * (α * X) * (-1) -
              (-1) * X * (-1) * (α * Y) * α * Z * (-1) +
              (-1) * X * (-1) * (α * Z) * α * Y * (-1) := by rw [hα]
        _ = -Y * α * Z * α * X + Z * α * Y * α * X + X * α * Y * α * Z - X * α * Z * α * Y := by
            noncomm_ring
    rw [hterm A B C, hterm B C A, hterm C A B]
    noncomm_ring

/-- The twisting map of `glSkewHomLieAlgebra α hα` is `adAlpha α`. -/
@[simp, grind =]
theorem glSkewHomLieAlgebra_twist (α : Module.End R V) (hα : α * α = -1) :
    (glSkewHomLieAlgebra α hα).twist = adAlpha α := rfl

/-- The bracket of `glSkewHomLieAlgebra α hα` is `glSkewBracket α`. -/
@[simp, grind =]
theorem glSkewHomLieAlgebra_bracket (α : Module.End R V) (hα : α * α = -1) :
    (glSkewHomLieAlgebra α hα).bracket = glSkewBracket α := rfl

/-- When `α * α = -1`, `Ad_α` is an involution on `Module.End R V`: `Ad_α (Ad_α B) = B`. -/
theorem adAlpha_adAlpha {α : Module.End R V} (hα : α * α = -1) (B : Module.End R V) :
    adAlpha α (adAlpha α B) = B := by
  simp only [adAlpha_apply]
  calc α * (α * B * α) * α = (α * α) * B * (α * α) := by noncomm_ring
    _ = (-1) * B * (-1) := by rw [hα]
    _ = B := by noncomm_ring

/-- Because `Ad_α` is an involution when `α * α = -1`, `glSkewHomLieAlgebra α hα` is a regular
skew-Hom-Lie algebra. -/
instance instIsRegularGlSkewHomLieAlgebra (α : Module.End R V) (hα : α * α = -1) :
    (glSkewHomLieAlgebra α hα).IsRegular where
  bijective_twist := Function.Involutive.bijective (adAlpha_adAlpha hα)

/-- Cyclic-summand expansion for `[[A, B]_α, Ad_α^2(C)]_α` when `α * α = -1`:
`[[A, B]_α, Ad_α^2(C)]_α = A α B C α - α C A α B - B α A C α + α C B α A`. -/
theorem glSkewBracket_adAlpha_sq {α : Module.End R V} (hα : α * α = -1)
    (A B C : Module.End R V) :
    glSkewBracket α (glSkewBracket α A B) (adAlpha α (adAlpha α C)) =
      A * α * B * C * α - α * C * A * α * B - B * α * A * C * α + α * C * B * α * A := by
  rw [adAlpha_adAlpha hα C, glSkewBracket_apply, glSkewBracket_apply]
  calc α * (α * A * α * B * α - α * B * α * A * α) * α * C * α -
          α * C * α * (α * A * α * B * α - α * B * α * A * α) * α
      = (α * α) * A * α * B * (α * α) * C * α - (α * α) * B * α * A * (α * α) * C * α -
          α * C * (α * α) * A * α * B * (α * α) +
          α * C * (α * α) * B * α * A * (α * α) := by noncomm_ring
    _ = (-1) * A * α * B * (-1) * C * α - (-1) * B * α * A * (-1) * C * α -
          α * C * (-1) * A * α * B * (-1) + α * C * (-1) * B * α * A * (-1) := by rw [hα]
    _ = A * α * B * C * α - α * C * A * α * B - B * α * A * C * α + α * C * B * α * A := by
        noncomm_ring

/-- Any `α : Module.End R V` satisfying `α * α = -1` is invertible with inverse `-α`, inducing an
`R`-linear automorphism `V ≃ₗ[R] V`. -/
def endTwistEquiv (α : Module.End R V) (hα : α * α = -1) : V ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap α (-α)
    (by ext v; have h := congrArg (· v) hα; simpa [end_mul_apply] using neg_eq_iff_eq_neg.mpr h)
    (by ext v; have h := congrArg (· v) hα; simpa [end_mul_apply] using neg_eq_iff_eq_neg.mpr h)

/-- Coercion of `endTwistEquiv α hα` to `Module.End R V` is `α`. -/
@[simp, grind =]
theorem coe_endTwistEquiv (α : Module.End R V) (hα : α * α = -1) :
    (endTwistEquiv α hα : Module.End R V) = α := rfl

/-- Evaluation of `endTwistEquiv α hα` matches `α`. -/
@[simp, grind =]
theorem endTwistEquiv_apply (α : Module.End R V) (hα : α * α = -1) (v : V) :
    endTwistEquiv α hα v = α v := rfl

/-- Evaluation of `(endTwistEquiv α hα).symm` equals `-α`. -/
@[simp, grind =]
theorem endTwistEquiv_symm_apply (α : Module.End R V) (hα : α * α = -1) (v : V) :
    (endTwistEquiv α hα).symm v = -α v := rfl

end EndomorphismAlgebra

/-! ### 2. Representations of Skew-Hom-Lie Algebras -/

section Representation

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- A *representation* of a skew-Hom-Lie algebra `(𝔤, [·, ·], β)` on an `R`-module `V` with
respect to `φ : Module.End R V` is an `R`-linear map `ρ : L →ₗ[R] Module.End R V` satisfying
`ρ(β(x)) ∘ φ = -φ ∘ ρ(x)` and `ρ([x, y]) ∘ φ = ρ(β(x)) ∘ ρ(y) - ρ(β(y)) ∘ ρ(x)`. -/
@[ext]
structure SkewHomLieRep (𝔤 : SkewHomLieAlgebra R L) (V : Type w) [AddCommGroup V] [Module R V]
    (φ : Module.End R V) where
  /-- The underlying `R`-linear action map `L →ₗ[R] Module.End R V`. -/
  toLinearMap : L →ₗ[R] Module.End R V
  /-- Compatibility with the twists: `ρ(β(x)) ∘ φ = -φ ∘ ρ(x)`. -/
  map_twist' : ∀ x : L, toLinearMap (𝔤.twist x) * φ = -(φ * toLinearMap x)
  /-- Skew-Hom-Lie representation bracket law:
  `ρ([x, y]) ∘ φ = ρ(β(x)) ∘ ρ(y) - ρ(β(y)) ∘ ρ(x)`. -/
  map_bracket' : ∀ x y : L,
    toLinearMap (𝔤.bracket x y) * φ =
      toLinearMap (𝔤.twist x) * toLinearMap y - toLinearMap (𝔤.twist y) * toLinearMap x

namespace SkewHomLieRep

variable {𝔤 : SkewHomLieAlgebra R L} {V : Type w} [AddCommGroup V] [Module R V]
variable {φ : Module.End R V}

/-- Coercion of a `SkewHomLieRep` to a function `L → Module.End R V`. -/
instance instCoeFun : CoeFun (SkewHomLieRep 𝔤 V φ) fun _ ↦ L → Module.End R V where
  coe ρ := ρ.toLinearMap

/-- Evaluation coercion agrees with `toLinearMap`. -/
@[simp, grind =]
theorem coe_toLinearMap (ρ : SkewHomLieRep 𝔤 V φ) (x : L) : ρ.toLinearMap x = ρ x := rfl

/-- Compatibility with the twists: `ρ(β(x)) ∘ φ = -φ ∘ ρ(x)`. -/
@[simp, grind =]
theorem map_twist (ρ : SkewHomLieRep 𝔤 V φ) (x : L) :
    ρ (𝔤.twist x) * φ = -(φ * ρ x) :=
  ρ.map_twist' x

/-- Pointwise twist compatibility: `ρ(β(x)) (φ v) = -φ (ρ x v)`. -/
theorem map_twist_apply (ρ : SkewHomLieRep 𝔤 V φ) (x : L) (v : V) :
    ρ (𝔤.twist x) (φ v) = -φ (ρ x v) := by
  have h := congrArg (· v) (ρ.map_twist x)
  change (ρ (𝔤.twist x) * φ) v = (-(φ * ρ x)) v at h
  rw [end_mul_apply, LinearMap.neg_apply, end_mul_apply] at h
  exact h

/-- Skew-Hom-Lie representation bracket law:
`ρ([x, y]) ∘ φ = ρ(β(x)) ∘ ρ(y) - ρ(β(y)) ∘ ρ(x)`. -/
theorem map_bracket (ρ : SkewHomLieRep 𝔤 V φ) (x y : L) :
    ρ (𝔤.bracket x y) * φ = ρ (𝔤.twist x) * ρ y - ρ (𝔤.twist y) * ρ x :=
  ρ.map_bracket' x y

/-- Pointwise bracket law: `ρ([x, y]) (φ v) = ρ(β(x)) (ρ y v) - ρ(β(y)) (ρ x v)`. -/
theorem map_bracket_apply (ρ : SkewHomLieRep 𝔤 V φ) (x y : L) (v : V) :
    ρ (𝔤.bracket x y) (φ v) = ρ (𝔤.twist x) (ρ y v) - ρ (𝔤.twist y) (ρ x v) := by
  have h := congrArg (· v) (ρ.map_bracket x y)
  change (ρ (𝔤.bracket x y) * φ) v = (ρ (𝔤.twist x) * ρ y - ρ (𝔤.twist y) * ρ x) v at h
  rw [end_mul_apply, LinearMap.sub_apply, end_mul_apply, end_mul_apply] at h
  exact h

/-- When `φ * φ = -1`, every representation of `𝔤` on `V` with respect to `φ` induces a morphism
of skew-Hom-Lie algebras `(𝔤, [·, ·], β) → (𝔤𝔩(V), [·, ·]_φ, Ad_φ)`. -/
def toSkewHomLieAlgebraHom (ρ : SkewHomLieRep 𝔤 V φ) (hφ : φ * φ = -1) :
    SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra φ hφ) where
  toLinearMap := ρ.toLinearMap
  map_twist' x := by
    have ht : ρ (𝔤.twist x) * φ = -(φ * ρ x) := ρ.map_twist x
    have hmul := congrArg (· * φ) ht
    rw [mul_assoc, hφ, mul_neg, mul_one, neg_mul, neg_inj] at hmul
    exact hmul
  map_bracket' x y := by
    have ht1 : ρ (𝔤.twist x) = φ * ρ x * φ := by
      have h := congrArg (· * φ) (ρ.map_twist x)
      rwa [mul_assoc, hφ, mul_neg, mul_one, neg_mul, neg_inj] at h
    have ht2 : ρ (𝔤.twist y) = φ * ρ y * φ := by
      have h := congrArg (· * φ) (ρ.map_twist y)
      rwa [mul_assoc, hφ, mul_neg, mul_one, neg_mul, neg_inj] at h
    have hb := congrArg (· * φ) (ρ.map_bracket x y)
    rw [mul_assoc, hφ, mul_neg, mul_one, ht1, ht2] at hb
    simp only [glSkewHomLieAlgebra_bracket, glSkewBracket_apply]
    calc ρ (𝔤.bracket x y)
        = -(-ρ (𝔤.bracket x y)) := (neg_neg _).symm
      _ = -((φ * ρ x * φ * ρ y - φ * ρ y * φ * ρ x) * φ) := by rw [hb]
      _ = -(φ * ρ x * φ * ρ y * φ - φ * ρ y * φ * ρ x * φ) := by noncomm_ring

/-- Underlying linear map of `ρ.toSkewHomLieAlgebraHom hφ`. -/
@[simp, grind =]
theorem toSkewHomLieAlgebraHom_toLinearMap (ρ : SkewHomLieRep 𝔤 V φ) (hφ : φ * φ = -1) :
    (ρ.toSkewHomLieAlgebraHom hφ).toLinearMap = ρ.toLinearMap := rfl

/-- When `φ * φ = -1`, any morphism of skew-Hom-Lie algebras
`(𝔤, [·, ·], β) → (𝔤𝔩(V), [·, ·]_φ, Ad_φ)` defines a representation of `𝔤` on `V` with respect to
`φ`. -/
def ofSkewHomLieAlgebraHom (hφ : φ * φ = -1)
    (f : SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra φ hφ)) :
    SkewHomLieRep 𝔤 V φ where
  toLinearMap := f.toLinearMap
  map_twist' x := by
    have ht : f (𝔤.twist x) = φ * f x * φ := f.map_twist x
    calc f (𝔤.twist x) * φ = φ * f x * (φ * φ) := by rw [ht]; noncomm_ring
      _ = φ * f x * (-1) := by rw [hφ]
      _ = -(φ * f x) := by noncomm_ring
  map_bracket' x y := by
    have ht1 : f (𝔤.twist x) = φ * f x * φ := f.map_twist x
    have ht2 : f (𝔤.twist y) = φ * f y * φ := f.map_twist y
    have hb : f (𝔤.bracket x y) = -(φ * f x * φ * f y * φ - φ * f y * φ * f x * φ) :=
      f.map_bracket x y
    calc f (𝔤.bracket x y) * φ
        = -(φ * f x * φ * f y * (φ * φ) - φ * f y * φ * f x * (φ * φ)) := by
            rw [hb]; noncomm_ring
      _ = -(φ * f x * φ * f y * (-1) - φ * f y * φ * f x * (-1)) := by rw [hφ]
      _ = (φ * f x * φ) * f y - (φ * f y * φ) * f x := by noncomm_ring
      _ = f (𝔤.twist x) * f y - f (𝔤.twist y) * f x := by rw [ht1, ht2]

/-- Underlying linear map of `ofSkewHomLieAlgebraHom hφ f`. -/
@[simp, grind =]
theorem ofSkewHomLieAlgebraHom_toLinearMap (hφ : φ * φ = -1)
    (f : SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra φ hφ)) :
    (ofSkewHomLieAlgebraHom hφ f).toLinearMap = f.toLinearMap := rfl

/-- Canonical equivalence between representations of `𝔤` on `V` with respect to `φ` (`φ * φ = -1`)
and morphisms of skew-Hom-Lie algebras `𝔤 → (𝔤𝔩(V), [·, ·]_φ, Ad_φ)`. -/
def equivSkewHomLieAlgebraHom (hφ : φ * φ = -1) :
    SkewHomLieRep 𝔤 V φ ≃ SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra φ hφ) where
  toFun ρ := ρ.toSkewHomLieAlgebraHom hφ
  invFun f := ofSkewHomLieAlgebraHom hφ f
  left_inv ρ := by ext; rfl
  right_inv f := by ext; rfl

/-- Forward direction of `equivSkewHomLieAlgebraHom hφ`. -/
@[simp, grind =]
theorem equivSkewHomLieAlgebraHom_apply (hφ : φ * φ = -1) (ρ : SkewHomLieRep 𝔤 V φ) :
    equivSkewHomLieAlgebraHom hφ ρ = ρ.toSkewHomLieAlgebraHom hφ := rfl

/-- Inverse direction of `equivSkewHomLieAlgebraHom hφ`. -/
@[simp, grind =]
theorem equivSkewHomLieAlgebraHom_symm_apply (hφ : φ * φ = -1)
    (f : SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra φ hφ)) :
    (equivSkewHomLieAlgebraHom hφ).symm f = ofSkewHomLieAlgebraHom hφ f := rfl

end SkewHomLieRep

/-- For a skew-Hom-Lie algebra `(𝔤, [·, ·], β)` and `α : Module.End R V` with `α * α = -1`, an
`R`-linear map `ρ : L →ₗ[R] Module.End R V` is a representation of `𝔤` on `V` with respect to `α`
if and only if it is a morphism of skew-Hom-Lie algebras
`(𝔤, [·, ·], β) → (𝔤𝔩(V), [·, ·]_α, Ad_α)`. -/
theorem isRep_iff_isSkewHomLieAlgebraHom (𝔤 : SkewHomLieAlgebra R L)
    {V : Type w} [AddCommGroup V] [Module R V] (α : Module.End R V) (hα : α * α = -1)
    (ρ : L →ₗ[R] Module.End R V) :
    (∃ r : SkewHomLieRep 𝔤 V α, r.toLinearMap = ρ) ↔
      ∃ f : SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra α hα), f.toLinearMap = ρ :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r.toSkewHomLieAlgebraHom hα, hr⟩,
   fun ⟨f, hf⟩ ↦ ⟨SkewHomLieRep.ofSkewHomLieAlgebraHom hα f, hf⟩⟩

end Representation

section EndRepresentation

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- For any `α : Module.End R V` with `α * α = -1`, negation `-id : 𝔤𝔩(V) → 𝔤𝔩(V)` defines a
representation of `glSkewHomLieAlgebra α hα` on `V` with respect to `α`. -/
def endSkewHomLieRep (α : Module.End R V) (hα : α * α = -1) :
    SkewHomLieRep (glSkewHomLieAlgebra α hα) V α :=
  SkewHomLieRep.ofSkewHomLieAlgebraHom hα
    { toLinearMap := -LinearMap.id
      map_twist' A := by simp
      map_bracket' A B := by simp; abel }

/-- Evaluation of `endSkewHomLieRep α hα`. -/
@[simp, grind =]
theorem endSkewHomLieRep_apply (α : Module.End R V) (hα : α * α = -1) (A : Module.End R V) :
    endSkewHomLieRep α hα A = -A := rfl

end EndRepresentation

/-! ### 3. Pseudo-Adjoint Map -/

section PseudoAdjoint

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- The *pseudo-adjoint* map `ad^* : 𝔤 →ₗ[R] Module.End R 𝔤` of a skew-Hom-Lie algebra
`(𝔤, [·, ·], β)`, defined by `ad^*_x y = -[x, y]`. -/
def pseudoAdjoint (𝔤 : SkewHomLieAlgebra R L) : L →ₗ[R] Module.End R L :=
  -𝔤.bracket

/-- Evaluation of `pseudoAdjoint 𝔤`: `ad^*_x y = -[x, y]`. -/
@[simp, grind =]
theorem pseudoAdjoint_apply (𝔤 : SkewHomLieAlgebra R L) (x y : L) :
    pseudoAdjoint 𝔤 x y = -𝔤.bracket x y := rfl

/-- In any skew-Hom-Lie algebra `(𝔤, [·, ·], β)`, the pseudo-adjoint map satisfies
`ad^*_{[x, y]}(β z) = -ad^*_{β x}(ad^*_y z) + ad^*_{β y}(ad^*_x z)`. -/
theorem pseudoAdjoint_homJacobi (𝔤 : SkewHomLieAlgebra R L) (x y z : L) :
    pseudoAdjoint 𝔤 (𝔤.bracket x y) (𝔤.twist z) =
      -pseudoAdjoint 𝔤 (𝔤.twist x) (pseudoAdjoint 𝔤 y z) +
        pseudoAdjoint 𝔤 (𝔤.twist y) (pseudoAdjoint 𝔤 x z) := by
  simp only [pseudoAdjoint_apply, map_neg, neg_neg]
  have hj := 𝔤.hom_jacobi x y z
  rw [𝔤.bracket_skew (𝔤.bracket y z) (𝔤.twist x), 𝔤.bracket_skew (𝔤.bracket z x) (𝔤.twist y)]
    at hj
  calc -𝔤.bracket (𝔤.bracket x y) (𝔤.twist z)
      = (-𝔤.bracket (𝔤.twist x) (𝔤.bracket y z) + -𝔤.bracket (𝔤.twist y) (𝔤.bracket z x) +
          𝔤.bracket (𝔤.bracket x y) (𝔤.twist z)) -
          𝔤.bracket (𝔤.bracket x y) (𝔤.twist z) := by rw [hj, zero_sub]
    _ = -𝔤.bracket (𝔤.twist x) (𝔤.bracket y z) + 𝔤.bracket (𝔤.twist y) (𝔤.bracket x z) := by
          rw [𝔤.bracket_skew z x, map_neg]
          abel

/-- When `β * β = -1`, the pseudo-adjoint map `ad^*` is a morphism of skew-Hom-Lie algebras
`(𝔤, [·, ·], β) → (𝔤𝔩(𝔤), [·, ·]_β, Ad_β)`. -/
def pseudoAdjointHom (𝔤 : SkewHomLieAlgebra R L) (hβ : 𝔤.twist * 𝔤.twist = -1) :
    SkewHomLieAlgebraHom 𝔤 (glSkewHomLieAlgebra 𝔤.twist hβ) where
  toLinearMap := pseudoAdjoint 𝔤
  map_twist' x := by
    ext y
    have hβ2 : 𝔤.twist (𝔤.twist y) = -y := by
      have h := congrArg (· y) hβ
      simpa [end_mul_apply] using h
    simp only [pseudoAdjoint_apply, glSkewHomLieAlgebra_twist, adAlpha_apply, end_mul_apply,
      𝔤.map_bracket, hβ2, map_neg, neg_neg]
  map_bracket' x y := by
    ext z
    have hβ2 : ∀ w : L, 𝔤.twist (𝔤.twist w) = -w := fun w ↦ by
      have h := congrArg (· w) hβ
      simpa [end_mul_apply] using h
    have h1 : pseudoAdjoint 𝔤 (𝔤.bracket x y) z =
        𝔤.bracket (𝔤.twist x) (𝔤.bracket y (𝔤.twist z)) -
          𝔤.bracket (𝔤.twist y) (𝔤.bracket x (𝔤.twist z)) := by
      have hj := 𝔤.hom_jacobi x y (𝔤.twist z)
      rw [hβ2 z, map_neg, 𝔤.bracket_skew (𝔤.bracket y (𝔤.twist z)) (𝔤.twist x),
        𝔤.bracket_skew (𝔤.bracket (𝔤.twist z) x) (𝔤.twist y),
        𝔤.bracket_skew (𝔤.twist z) x, map_neg] at hj
      simp only [pseudoAdjoint_apply]
      calc -𝔤.bracket (𝔤.bracket x y) z
          = (-𝔤.bracket (𝔤.twist x) (𝔤.bracket y (𝔤.twist z)) +
              - -𝔤.bracket (𝔤.twist y) (𝔤.bracket x (𝔤.twist z)) +
              -𝔤.bracket (𝔤.bracket x y) z) -
              (-𝔤.bracket (𝔤.twist x) (𝔤.bracket y (𝔤.twist z)) +
                - -𝔤.bracket (𝔤.twist y) (𝔤.bracket x (𝔤.twist z))) := by abel
        _ = 0 - (-𝔤.bracket (𝔤.twist x) (𝔤.bracket y (𝔤.twist z)) +
              - -𝔤.bracket (𝔤.twist y) (𝔤.bracket x (𝔤.twist z))) := by rw [hj]
        _ = 𝔤.bracket (𝔤.twist x) (𝔤.bracket y (𝔤.twist z)) -
              𝔤.bracket (𝔤.twist y) (𝔤.bracket x (𝔤.twist z)) := by abel
    have h2 : (𝔤.twist * pseudoAdjoint 𝔤 x * 𝔤.twist * pseudoAdjoint 𝔤 y * 𝔤.twist) z =
        -𝔤.bracket (𝔤.twist x) (𝔤.bracket y (𝔤.twist z)) := by
      simp only [pseudoAdjoint_apply, end_mul_apply, LinearMap.neg_apply,
        𝔤.map_bracket, hβ2, map_neg, neg_neg]
    have h3 : (𝔤.twist * pseudoAdjoint 𝔤 y * 𝔤.twist * pseudoAdjoint 𝔤 x * 𝔤.twist) z =
        -𝔤.bracket (𝔤.twist y) (𝔤.bracket x (𝔤.twist z)) := by
      simp only [pseudoAdjoint_apply, end_mul_apply, LinearMap.neg_apply,
        𝔤.map_bracket, hβ2, map_neg, neg_neg]
    simp only [glSkewHomLieAlgebra_bracket, glSkewBracket_apply, LinearMap.neg_apply,
      LinearMap.sub_apply]
    rw [h1, h2, h3]
    abel

/-- Underlying linear map of `pseudoAdjointHom 𝔤 hβ`. -/
@[simp, grind =]
theorem pseudoAdjointHom_toLinearMap (𝔤 : SkewHomLieAlgebra R L) (hβ : 𝔤.twist * 𝔤.twist = -1) :
    (pseudoAdjointHom 𝔤 hβ).toLinearMap = pseudoAdjoint 𝔤 := rfl

/-- When `β * β = -1`, the pseudo-adjoint map `ad^*` defines a representation of `𝔤` on itself with
respect to `β`. -/
def pseudoAdjointRep (𝔤 : SkewHomLieAlgebra R L) (hβ : 𝔤.twist * 𝔤.twist = -1) :
    SkewHomLieRep 𝔤 L 𝔤.twist :=
  SkewHomLieRep.ofSkewHomLieAlgebraHom hβ (pseudoAdjointHom 𝔤 hβ)

/-- Evaluation of `pseudoAdjointRep 𝔤 hβ` matches `pseudoAdjoint 𝔤`. -/
@[simp, grind =]
theorem pseudoAdjointRep_apply (𝔤 : SkewHomLieAlgebra R L) (hβ : 𝔤.twist * 𝔤.twist = -1)
    (x y : L) : pseudoAdjointRep 𝔤 hβ x y = -𝔤.bracket x y := rfl

/-- Structural consequence of `β * β = -1` on a skew-Hom-Lie algebra: since
`β^2 [x, y] = [β^2 x, β^2 y] = [-x, -y] = [x, y]` while `β^2 [x, y] = -[x, y]`, every bracket
satisfies `2 • [x, y] = 0`. -/
theorem SkewHomLieAlgebra.two_nsmul_bracket_eq_zero_of_twist_sq_eq_neg_one
    (𝔤 : SkewHomLieAlgebra R L) (hβ : 𝔤.twist * 𝔤.twist = -1) (x y : L) :
    2 • 𝔤.bracket x y = 0 := by
  have hβ2 : ∀ w : L, 𝔤.twist (𝔤.twist w) = -w := fun w ↦ by
    have h := congrArg (· w) hβ
    simpa [end_mul_apply] using h
  have h1 : 𝔤.twistPow 2 (𝔤.bracket x y) = 𝔤.bracket x y := by
    rw [𝔤.map_twistPow_even_bracket 1 x y]
    change 𝔤.bracket (𝔤.twist (𝔤.twist x)) (𝔤.twist (𝔤.twist y)) = 𝔤.bracket x y
    simp only [hβ2, map_neg, LinearMap.neg_apply, neg_neg]
  have h2 : 𝔤.twistPow 2 (𝔤.bracket x y) = -𝔤.bracket x y :=
    hβ2 (𝔤.bracket x y)
  rw [h1] at h2
  rw [two_nsmul, ← sub_neg_eq_add, sub_eq_zero]
  exact h2

end PseudoAdjoint

end Papers.arxiv_2410_20414
