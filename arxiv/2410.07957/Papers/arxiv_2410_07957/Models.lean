module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.Method
public import Papers.arxiv_2410_07957.CommAssoc4Defs
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Complex Poisson Algebra Models ($\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$)

This module constructs all 71 four-dimensional complex Poisson algebra models $\mathcal{P}_{4,1}$
through $\mathcal{P}_{4,71}$ from Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`),
in Lean with standard axioms, together with the unified model index `PoissonModel4` and
cross-base non-isomorphism corollaries.

## Main declarations

* `Papers.«arxiv-2410.07957».vec4SkewBilin` and `Papers.«arxiv-2410.07957».vec4ExtForm`:
  coordinate `ℂ`-bilinear skew-map constructor on `CommAssoc4Vec t`, bridged to `mkCocycle4`
  and `deltaForm` via `vec4SkewBilin_eq_mkCocycle4` and `eq_vec4SkewBilin_of_map_self`.
* `Papers.«arxiv-2410.07957».isPoissonCocycle_vec4SkewBilin`: finite-basis criterion for
  `IsPoissonCocycle ℂ (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄)`.
* `Papers.«arxiv-2410.07957».cocycleP4_1`–`Papers.«arxiv-2410.07957».cocycleP4_71` and
  `Papers.«arxiv-2410.07957».P4_1`–`Papers.«arxiv-2410.07957».P4_71`: all 71 Poisson $2$-cocycles
  and corresponding `4`-dimensional complex Poisson algebras (`WithPoissonBracket`).
* `Papers.«arxiv-2410.07957».PoissonModel4`, `PoissonModel4.baseIndex`, `PoissonModel4.toAlg`,
  `PoissonModel4.finrank_eq`, and `PoissonModel4.nonUnitalAlgEquiv_base`: unified index of the
  71 non-Lie models and their underlying canonical associative bases.
* `Papers.«arxiv-2410.07957».poissonModel4_baseIndex_eq_of_equiv` and
  `Papers.«arxiv-2410.07957».not_poissonAlgEquiv_zeroMulPoisson_poissonModel4`: cross-base and
  Lie-vs-non-Lie Poisson non-isomorphism theorems.

## Source correspondence

* Theorem 3.2 (`\label{main}`, lines 387–796 of `Poisson_algebras.tex`) ↔ `cocycleP4_1`–
  `cocycleP4_71`, `P4_1`–`P4_71`, `PoissonModel4`, `PoissonModel4.toAlg`.
* Remark 2.2 (lines 267–270) applied to Theorem 3.1 & Theorem 3.2 ↔
  `PoissonModel4.nonUnitalAlgEquiv_base`, `poissonModel4_baseIndex_eq_of_equiv`,
  `isEmpty_poissonAlgEquiv_of_baseIndex_ne`, `not_poissonAlgEquiv_zeroMulPoisson_poissonModel4`.

## Formalization notes

None in the definitions of the 71 Poisson algebra models $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$
(each verified to satisfy `IsPoissonCocycle`). The isomorphism condition for
$\mathcal{P}_{4,20}^\alpha$ is addressed in the orbit classification module.
-/

@[expose] public section

namespace Papers.arxiv_2410_07957

/-! ### 1. Canonical associative tags and basis coordinate lemmas -/

/-- Canonical `Fin 30` model index associated to each `CommAssoc4Tag` (mapping `.a05Prime ↦ 4`
and `.a07Prime ↦ 6`). -/
def CommAssoc4Tag.toCanonicalIndex : CommAssoc4Tag → Fin 30
  | .a01 => 0 | .a02 => 1 | .a03 => 2 | .a04 => 3 | .a05 => 4 | .a05Prime => 4
  | .a06 => 5 | .a07 => 6 | .a07Prime => 6 | .a08 => 7 | .a09 => 8 | .a10 => 9
  | .a11 => 10 | .a12 => 11 | .a13 => 12 | .a14 => 13 | .a15 => 14 | .a16 => 15
  | .a17 => 16 | .a18 => 17 | .a19 => 18 | .a20 => 19 | .a21 => 20 | .a22 => 21
  | .a23 => 22 | .a24 => 23 | .a25 => 24 | .a26 => 25 | .a27 => 26 | .a28 => 27
  | .a29 => 28 | .a30 => 29

/-- Non-unital complex algebra isomorphism from `CommAssoc4Vec t` to its canonical model
`CommAssoc4Model t.toCanonicalIndex`. -/
noncomputable def CommAssoc4Tag.equivCanonicalModel :
    (t : CommAssoc4Tag) → CommAssoc4Vec t ≃ₙₐ[ℂ] CommAssoc4Model t.toCanonicalIndex
  | .a01 => NonUnitalAlgEquiv.refl ℂ _ | .a02 => NonUnitalAlgEquiv.refl ℂ _
  | .a03 => NonUnitalAlgEquiv.refl ℂ _ | .a04 => NonUnitalAlgEquiv.refl ℂ _
  | .a05 => NonUnitalAlgEquiv.refl ℂ _ | .a05Prime => a05EquivA05Prime.symm
  | .a06 => NonUnitalAlgEquiv.refl ℂ _ | .a07 => NonUnitalAlgEquiv.refl ℂ _
  | .a07Prime => a07EquivA07Prime.symm | .a08 => NonUnitalAlgEquiv.refl ℂ _
  | .a09 => NonUnitalAlgEquiv.refl ℂ _ | .a10 => NonUnitalAlgEquiv.refl ℂ _
  | .a11 => NonUnitalAlgEquiv.refl ℂ _ | .a12 => NonUnitalAlgEquiv.refl ℂ _
  | .a13 => NonUnitalAlgEquiv.refl ℂ _ | .a14 => NonUnitalAlgEquiv.refl ℂ _
  | .a15 => NonUnitalAlgEquiv.refl ℂ _ | .a16 => NonUnitalAlgEquiv.refl ℂ _
  | .a17 => NonUnitalAlgEquiv.refl ℂ _ | .a18 => NonUnitalAlgEquiv.refl ℂ _
  | .a19 => NonUnitalAlgEquiv.refl ℂ _ | .a20 => NonUnitalAlgEquiv.refl ℂ _
  | .a21 => NonUnitalAlgEquiv.refl ℂ _ | .a22 => NonUnitalAlgEquiv.refl ℂ _
  | .a23 => NonUnitalAlgEquiv.refl ℂ _ | .a24 => NonUnitalAlgEquiv.refl ℂ _
  | .a25 => NonUnitalAlgEquiv.refl ℂ _ | .a26 => NonUnitalAlgEquiv.refl ℂ _
  | .a27 => NonUnitalAlgEquiv.refl ℂ _ | .a28 => NonUnitalAlgEquiv.refl ℂ _
  | .a29 => NonUnitalAlgEquiv.refl ℂ _ | .a30 => NonUnitalAlgEquiv.refl ℂ _

instance WithPoissonBracket.instModuleFinite {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [SMulCommClass R P P] [IsScalarTower R P P] [Module.Finite R P]
    (θ : poissonTwoCocycles R P) : Module.Finite R (WithPoissonBracket θ) :=
  Module.Finite.equiv
    (NonAssocAlgebra.toLinearEquiv (WithPoissonBracket.toNonUnitalAlgEquiv θ)).symm

namespace CommAssoc4Vec

private theorem basis_repr_eq (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).repr x =
      x.x₁ • Finsupp.single 0 1 + x.x₂ • Finsupp.single 1 1 +
      x.x₃ • Finsupp.single 2 1 + x.x₄ • Finsupp.single 3 1 := by
  conv_lhs =>
    rw [eq_sum_basis x, ← basis_zero t, ← basis_one t, ← basis_two t, ← basis_three t]
  simp only [map_add, map_smul, Module.Basis.repr_self]

@[simp, grind =] theorem basis_repr_zero (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).repr x 0 = x.x₁ := by rw [basis_repr_eq]; simp
@[simp, grind =] theorem basis_repr_one (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).repr x 1 = x.x₂ := by rw [basis_repr_eq]; simp
@[simp, grind =] theorem basis_repr_two (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).repr x 2 = x.x₃ := by rw [basis_repr_eq]; simp
@[simp, grind =] theorem basis_repr_three (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).repr x 3 = x.x₄ := by rw [basis_repr_eq]; simp

@[grind =] theorem basis_coord_zero (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).coord 0 x = x.x₁ := basis_repr_zero t x
@[grind =] theorem basis_coord_one (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).coord 1 x = x.x₂ := basis_repr_one t x
@[grind =] theorem basis_coord_two (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).coord 2 x = x.x₃ := basis_repr_two t x
@[grind =] theorem basis_coord_three (t : CommAssoc4Tag) (x : CommAssoc4Vec t) :
    (basis t).coord 3 x = x.x₄ := basis_repr_three t x

@[simp, grind =] theorem mul_a01 (x y : A01) : x * y = 0 := rfl
@[simp, grind =] theorem mul_a02 (x y : A02) : x * y = ⟨0, x.x₁ * y.x₁, 0, 0⟩ := rfl
@[simp, grind =] theorem mul_a03 (x y : A03) :
    x * y = ⟨0, 0, x.x₁ * y.x₁ + x.x₂ * y.x₂, 0⟩ := rfl
@[simp, grind =] theorem mul_a04 (x y : A04) :
    x * y = ⟨0, x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, 0⟩ := rfl
@[simp, grind =] theorem mul_a05 (x y : A05) :
    x * y = ⟨0, 0, -(x.x₁ * y.x₁) + x.x₂ * y.x₂, x.x₁ * y.x₂ + x.x₂ * y.x₁⟩ := rfl
@[simp, grind =] theorem mul_a05Prime (x y : A05Prime) :
    x * y = ⟨0, 0, x.x₁ * y.x₁, x.x₂ * y.x₂⟩ := rfl
@[simp, grind =] theorem mul_a06 (x y : A06) :
    x * y = ⟨0, 0, x.x₂ * y.x₂, x.x₁ * y.x₂ + x.x₂ * y.x₁⟩ := rfl
@[simp, grind =] theorem mul_a07 (x y : A07) :
    x * y = ⟨0, 0, 0, x.x₁ * y.x₁ + x.x₂ * y.x₂ + x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a07Prime (x y : A07Prime) :
    x * y = ⟨0, 0, 0, (x.x₁ * y.x₂ + x.x₂ * y.x₁) + x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a08 (x y : A08) :
    x * y = ⟨0, x.x₁ * y.x₁, 0, (x.x₁ * y.x₂ + x.x₂ * y.x₁) + x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a09 (x y : A09) :
    x * y = ⟨0, x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
      (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂⟩ := rfl
@[simp, grind =] theorem mul_a10 (x y : A10) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₃ * y.x₃, x.x₄ * y.x₄⟩ := rfl
@[simp, grind =] theorem mul_a11 (x y : A11) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₃ * y.x₃, x.x₃ * y.x₄ + x.x₄ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a12 (x y : A12) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₃ * y.x₃,
      x.x₃ * y.x₄ + x.x₄ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a13 (x y : A13) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂,
      x.x₂ * y.x₄ + x.x₄ * y.x₂⟩ := rfl
@[simp, grind =] theorem mul_a14 (x y : A14) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂,
      (x.x₂ * y.x₄ + x.x₄ * y.x₂) + x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a15 (x y : A15) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₁ * y.x₃ + x.x₃ * y.x₁,
      x.x₁ * y.x₄ + x.x₄ * y.x₁⟩ := rfl
@[simp, grind =] theorem mul_a16 (x y : A16) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
      (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂, x.x₁ * y.x₄ + x.x₄ * y.x₁⟩ := rfl
@[simp, grind =] theorem mul_a17 (x y : A17) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
      (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂,
      (x.x₁ * y.x₄ + x.x₄ * y.x₁) + (x.x₂ * y.x₃ + x.x₃ * y.x₂)⟩ := rfl
@[simp, grind =] theorem mul_a18 (x y : A18) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₁ * y.x₃ + x.x₃ * y.x₁,
      (x.x₁ * y.x₄ + x.x₄ * y.x₁) + x.x₂ * y.x₂ + x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a19 (x y : A19) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₃ * y.x₃, 0⟩ := rfl
@[simp, grind =] theorem mul_a20 (x y : A20) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂, 0⟩ := rfl
@[simp, grind =] theorem mul_a21 (x y : A21) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, x.x₁ * y.x₃ + x.x₃ * y.x₁, 0⟩ := rfl
@[simp, grind =] theorem mul_a22 (x y : A22) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁,
      (x.x₁ * y.x₃ + x.x₃ * y.x₁) + x.x₂ * y.x₂, 0⟩ := rfl
@[simp, grind =] theorem mul_a23 (x y : A23) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, 0, 0⟩ := rfl
@[simp, grind =] theorem mul_a24 (x y : A24) :
    x * y = ⟨x.x₁ * y.x₁, x.x₂ * y.x₂, 0, x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a25 (x y : A25) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, 0, 0⟩ := rfl
@[simp, grind =] theorem mul_a26 (x y : A26) :
    x * y = ⟨x.x₁ * y.x₁, x.x₁ * y.x₂ + x.x₂ * y.x₁, 0, x.x₃ * y.x₃⟩ := rfl
@[simp, grind =] theorem mul_a27 (x y : A27) : x * y = ⟨x.x₁ * y.x₁, 0, 0, 0⟩ := rfl
@[simp, grind =] theorem mul_a28 (x y : A28) :
    x * y = ⟨x.x₁ * y.x₁, 0, 0, x.x₂ * y.x₃ + x.x₃ * y.x₂⟩ := rfl
@[simp, grind =] theorem mul_a29 (x y : A29) : x * y = ⟨x.x₁ * y.x₁, 0, x.x₂ * y.x₂, 0⟩ := rfl
@[simp, grind =] theorem mul_a30 (x y : A30) :
    x * y = ⟨x.x₁ * y.x₁, 0, x.x₂ * y.x₂, x.x₂ * y.x₃ + x.x₃ * y.x₂⟩ := rfl

end CommAssoc4Vec

/-! ### 2. Coordinate skew-bilinear engine and bridge to `mkCocycle4` / `deltaForm` -/

/-- Skew-symmetric `ℂ`-bilinear map on `CommAssoc4Vec t` determined by the six upper-triangular
basis brackets `b₁₂ = ⁅e₁, e₂⁆`, `b₁₃ = ⁅e₁, e₃⁆`, `b₁₄ = ⁅e₁, e₄⁆`, `b₂₃ = ⁅e₂, e₃⁆`,
`b₂₄ = ⁅e₂, e₄⁆`, and `b₃₄ = ⁅e₃, e₄⁆`. -/
def vec4SkewBilin (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t) :
    CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t :=
  LinearMap.mk₂ ℂ
    (fun x y ↦
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) • b₁₂ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) • b₁₃ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) • b₁₄ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) • b₂₃ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) • b₂₄ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) • b₃₄)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring)

theorem vec4SkewBilin_apply (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) • b₁₂ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) • b₁₃ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) • b₁₄ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) • b₂₃ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) • b₂₄ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) • b₃₄ := rfl

@[simp, grind =] theorem vec4SkewBilin_x₁ (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y : CommAssoc4Vec t) :
    (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y).x₁ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * b₁₂.x₁ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * b₁₃.x₁ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * b₁₄.x₁ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) * b₂₃.x₁ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * b₂₄.x₁ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * b₃₄.x₁ := rfl

@[simp, grind =] theorem vec4SkewBilin_x₂ (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y : CommAssoc4Vec t) :
    (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y).x₂ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * b₁₂.x₂ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * b₁₃.x₂ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * b₁₄.x₂ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) * b₂₃.x₂ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * b₂₄.x₂ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * b₃₄.x₂ := rfl

@[simp, grind =] theorem vec4SkewBilin_x₃ (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y : CommAssoc4Vec t) :
    (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y).x₃ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * b₁₂.x₃ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * b₁₃.x₃ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * b₁₄.x₃ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) * b₂₃.x₃ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * b₂₄.x₃ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * b₃₄.x₃ := rfl

@[simp, grind =] theorem vec4SkewBilin_x₄ (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y : CommAssoc4Vec t) :
    (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y).x₄ =
      (x.x₁ * y.x₂ - x.x₂ * y.x₁) * b₁₂.x₄ +
      (x.x₁ * y.x₃ - x.x₃ * y.x₁) * b₁₃.x₄ +
      (x.x₁ * y.x₄ - x.x₄ * y.x₁) * b₁₄.x₄ +
      (x.x₂ * y.x₃ - x.x₃ * y.x₂) * b₂₃.x₄ +
      (x.x₂ * y.x₄ - x.x₄ * y.x₂) * b₂₄.x₄ +
      (x.x₃ * y.x₄ - x.x₄ * y.x₃) * b₃₄.x₄ := rfl

@[simp, grind =] theorem vec4SkewBilin_zero (t : CommAssoc4Tag) :
    vec4SkewBilin t 0 0 0 0 0 0 = 0 := by
  ext x y <;> simp

@[simp, grind =] theorem vec4SkewBilin_self (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x x = 0 := by
  ext <;> simp <;> ring

theorem vec4SkewBilin_skew (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y =
      -vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ y x := by
  ext <;> simp <;> ring

theorem vec4SkewBilin_right_e₁ {t : CommAssoc4Tag}
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u CommAssoc4Vec.e₁ =
      -(u.x₂ • b₁₂ + u.x₃ • b₁₃ + u.x₄ • b₁₄) := by
  ext <;> simp <;> ring

theorem vec4SkewBilin_right_e₂ {t : CommAssoc4Tag}
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u CommAssoc4Vec.e₂ =
      u.x₁ • b₁₂ - u.x₃ • b₂₃ - u.x₄ • b₂₄ := by
  ext <;> simp <;> ring

theorem vec4SkewBilin_right_e₃ {t : CommAssoc4Tag}
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u CommAssoc4Vec.e₃ =
      u.x₁ • b₁₃ + u.x₂ • b₂₃ - u.x₄ • b₃₄ := by
  ext <;> simp <;> ring

theorem vec4SkewBilin_right_e₄ {t : CommAssoc4Tag}
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ u CommAssoc4Vec.e₄ =
      u.x₁ • b₁₄ + u.x₂ • b₂₄ + u.x₃ • b₃₄ := by
  ext <;> simp

section BasisEval
variable (t : CommAssoc4Tag) (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t)
@[simp, grind =] theorem vec4SkewBilin_e₁_e₂ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂ = b₁₂ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₁_e₃ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃ = b₁₃ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₁_e₄ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄ = b₁₄ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₂_e₃ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃ = b₂₃ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₂_e₄ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = b₂₄ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₃_e₄ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄ = b₃₄ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₂_e₁ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₂ CommAssoc4Vec.e₁ = -b₁₂ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₃_e₁ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₃ CommAssoc4Vec.e₁ = -b₁₃ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₄_e₁ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₄ CommAssoc4Vec.e₁ = -b₁₄ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₃_e₂ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₃ CommAssoc4Vec.e₂ = -b₂₃ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₄_e₂ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₄ CommAssoc4Vec.e₂ = -b₂₄ := by
  ext <;> simp
@[simp, grind =] theorem vec4SkewBilin_e₄_e₃ :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ CommAssoc4Vec.e₄ CommAssoc4Vec.e₃ = -b₃₄ := by
  ext <;> simp
end BasisEval

/-- Linear combination `c₁₂ Δ₀₁ + c₁₃ Δ₀₂ + c₁₄ Δ₀₃ + c₂₃ Δ₁₂ + c₂₄ Δ₁₃ + c₃₄ Δ₂₃` of the six
elementary skew-symmetric forms with respect to `CommAssoc4Vec.basis t`. -/
noncomputable def vec4ExtForm (t : CommAssoc4Tag) (c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ) :
    CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t →ₗ[ℂ] ℂ :=
  c₁₂ • deltaForm (CommAssoc4Vec.basis t) 0 1 +
  c₁₃ • deltaForm (CommAssoc4Vec.basis t) 0 2 +
  c₁₄ • deltaForm (CommAssoc4Vec.basis t) 0 3 +
  c₂₃ • deltaForm (CommAssoc4Vec.basis t) 1 2 +
  c₂₄ • deltaForm (CommAssoc4Vec.basis t) 1 3 +
  c₃₄ • deltaForm (CommAssoc4Vec.basis t) 2 3

@[simp, grind =] theorem vec4ExtForm_apply (t : CommAssoc4Tag) (c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ)
    (x y : CommAssoc4Vec t) :
    vec4ExtForm t c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ x y =
      c₁₂ * (x.x₁ * y.x₂ - x.x₂ * y.x₁) +
      c₁₃ * (x.x₁ * y.x₃ - x.x₃ * y.x₁) +
      c₁₄ * (x.x₁ * y.x₄ - x.x₄ * y.x₁) +
      c₂₃ * (x.x₂ * y.x₃ - x.x₃ * y.x₂) +
      c₂₄ * (x.x₂ * y.x₄ - x.x₄ * y.x₂) +
      c₃₄ * (x.x₃ * y.x₄ - x.x₄ * y.x₃) := by
  simp [vec4ExtForm]

theorem vec4ExtForm_mem_extFormsSpan (t : CommAssoc4Tag) (c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℂ) :
    vec4ExtForm t c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ ∈ extFormsSpan (CommAssoc4Vec.basis t) := by
  rw [mem_extFormsSpan_iff_forall_self_eq_zero]
  intro x
  simp; ring

/-- Bridge expressing `vec4SkewBilin` as `mkCocycle4` over `CommAssoc4Vec.basis t` with
`deltaForm`-combination coordinate forms. -/
theorem vec4SkewBilin_eq_mkCocycle4 (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t) :
    vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ =
      mkCocycle4 (CommAssoc4Vec.basis t)
        (vec4ExtForm t b₁₂.x₁ b₁₃.x₁ b₁₄.x₁ b₂₃.x₁ b₂₄.x₁ b₃₄.x₁)
        (vec4ExtForm t b₁₂.x₂ b₁₃.x₂ b₁₄.x₂ b₂₃.x₂ b₂₄.x₂ b₃₄.x₂)
        (vec4ExtForm t b₁₂.x₃ b₁₃.x₃ b₁₄.x₃ b₂₃.x₃ b₂₄.x₃ b₃₄.x₃)
        (vec4ExtForm t b₁₂.x₄ b₁₃.x₄ b₁₄.x₄ b₂₃.x₄ b₂₄.x₄ b₃₄.x₄) := by
  refine LinearMap.ext₂ fun x y ↦ ?_
  rw [mkCocycle4_apply]
  ext <;> simp <;> ring

@[simp, grind =] theorem coordForm_vec4SkewBilin_zero (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t) :
    coordForm (CommAssoc4Vec.basis t) (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄) 0 =
      vec4ExtForm t b₁₂.x₁ b₁₃.x₁ b₁₄.x₁ b₂₃.x₁ b₂₄.x₁ b₃₄.x₁ := by
  rw [vec4SkewBilin_eq_mkCocycle4, coordForm_mkCocycle4_zero]

@[simp, grind =] theorem coordForm_vec4SkewBilin_one (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t) :
    coordForm (CommAssoc4Vec.basis t) (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄) 1 =
      vec4ExtForm t b₁₂.x₂ b₁₃.x₂ b₁₄.x₂ b₂₃.x₂ b₂₄.x₂ b₃₄.x₂ := by
  rw [vec4SkewBilin_eq_mkCocycle4, coordForm_mkCocycle4_one]

@[simp, grind =] theorem coordForm_vec4SkewBilin_two (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t) :
    coordForm (CommAssoc4Vec.basis t) (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄) 2 =
      vec4ExtForm t b₁₂.x₃ b₁₃.x₃ b₁₄.x₃ b₂₃.x₃ b₂₄.x₃ b₃₄.x₃ := by
  rw [vec4SkewBilin_eq_mkCocycle4, coordForm_mkCocycle4_two]

@[simp, grind =] theorem coordForm_vec4SkewBilin_three (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t) :
    coordForm (CommAssoc4Vec.basis t) (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄) 3 =
      vec4ExtForm t b₁₂.x₄ b₁₃.x₄ b₁₄.x₄ b₂₃.x₄ b₂₄.x₄ b₃₄.x₄ := by
  rw [vec4SkewBilin_eq_mkCocycle4, coordForm_mkCocycle4_three]

/-- Every alternating `ℂ`-bilinear map on `CommAssoc4Vec t` equals `vec4SkewBilin` evaluated at
its six upper-triangular basis values. -/
theorem eq_vec4SkewBilin_of_map_self {t : CommAssoc4Tag}
    (θ : CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t)
    (hself : ∀ x, θ x x = 0) :
    θ = vec4SkewBilin t
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂)
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃)
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄)
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃)
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄)
      (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄) := by
  have hskew : ∀ x y, θ x y = -θ y x := (skew_iff_forall_self_eq_zero two_ne_zero θ).mpr hself
  refine LinearMap.ext₂ fun x y ↦ ?_
  conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x, CommAssoc4Vec.eq_sum_basis y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself,
    hskew CommAssoc4Vec.e₂ CommAssoc4Vec.e₁, hskew CommAssoc4Vec.e₃ CommAssoc4Vec.e₁,
    hskew CommAssoc4Vec.e₄ CommAssoc4Vec.e₁, hskew CommAssoc4Vec.e₃ CommAssoc4Vec.e₂,
    hskew CommAssoc4Vec.e₄ CommAssoc4Vec.e₂, hskew CommAssoc4Vec.e₄ CommAssoc4Vec.e₃]
  ext <;> simp <;> ring

/-- Every Poisson $2$-cocycle on `CommAssoc4Vec t` decomposes as `vec4SkewBilin` of its six
upper-triangular basis brackets. -/
theorem IsPoissonCocycle.eq_vec4SkewBilin {t : CommAssoc4Tag}
    {θ : CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t}
    (hθ : IsPoissonCocycle ℂ θ) :
    θ = vec4SkewBilin t
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₂)
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₃)
      (θ CommAssoc4Vec.e₁ CommAssoc4Vec.e₄)
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₃)
      (θ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄)
      (θ CommAssoc4Vec.e₃ CommAssoc4Vec.e₄) :=
  eq_vec4SkewBilin_of_map_self θ hθ.map_self

private def minor123 {t : CommAssoc4Tag} (x y z : CommAssoc4Vec t) : ℂ :=
  x.x₁ * (y.x₂ * z.x₃ - y.x₃ * z.x₂) - x.x₂ * (y.x₁ * z.x₃ - y.x₃ * z.x₁) +
    x.x₃ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)

private def minor124 {t : CommAssoc4Tag} (x y z : CommAssoc4Vec t) : ℂ :=
  x.x₁ * (y.x₂ * z.x₄ - y.x₄ * z.x₂) - x.x₂ * (y.x₁ * z.x₄ - y.x₄ * z.x₁) +
    x.x₄ * (y.x₁ * z.x₂ - y.x₂ * z.x₁)

private def minor134 {t : CommAssoc4Tag} (x y z : CommAssoc4Vec t) : ℂ :=
  x.x₁ * (y.x₃ * z.x₄ - y.x₄ * z.x₃) - x.x₃ * (y.x₁ * z.x₄ - y.x₄ * z.x₁) +
    x.x₄ * (y.x₁ * z.x₃ - y.x₃ * z.x₁)

private def minor234 {t : CommAssoc4Tag} (x y z : CommAssoc4Vec t) : ℂ :=
  x.x₂ * (y.x₃ * z.x₄ - y.x₄ * z.x₃) - x.x₃ * (y.x₂ * z.x₄ - y.x₄ * z.x₂) +
    x.x₄ * (y.x₂ * z.x₃ - y.x₃ * z.x₂)

private theorem vec4SkewBilin_jacobi_eq (t : CommAssoc4Tag)
    (b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x y z : CommAssoc4Vec t) :
    let θ := vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄
    θ (θ x y) z + θ (θ y z) x + θ (θ z x) y =
      minor123 x y z • (θ b₁₂ CommAssoc4Vec.e₃ + θ b₂₃ CommAssoc4Vec.e₁ -
        θ b₁₃ CommAssoc4Vec.e₂) +
      minor124 x y z • (θ b₁₂ CommAssoc4Vec.e₄ + θ b₂₄ CommAssoc4Vec.e₁ -
        θ b₁₄ CommAssoc4Vec.e₂) +
      minor134 x y z • (θ b₁₃ CommAssoc4Vec.e₄ + θ b₃₄ CommAssoc4Vec.e₁ -
        θ b₁₄ CommAssoc4Vec.e₃) +
      minor234 x y z • (θ b₂₃ CommAssoc4Vec.e₄ + θ b₃₄ CommAssoc4Vec.e₂ -
        θ b₂₄ CommAssoc4Vec.e₃) := by
  dsimp only
  ext <;> simp [minor123, minor124, minor134, minor234] <;> ring

/-- Finite-basis criterion for `vec4SkewBilin` to be a Poisson $2$-cocycle: Jacobi on the four
basis triples $(e_1, e_2, e_3)$, $(e_1, e_2, e_4)$, $(e_1, e_3, e_4)$, $(e_2, e_3, e_4)$ together
with the derivation identity against the four basis elements $e_1, e_2, e_3, e_4$. -/
theorem isPoissonCocycle_vec4SkewBilin {t : CommAssoc4Tag}
    {b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t}
    (hj₁₂₃ :
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₁₂ CommAssoc4Vec.e₃ +
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₂₃ CommAssoc4Vec.e₁ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₁₃ CommAssoc4Vec.e₂ = 0)
    (hj₁₂₄ :
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₁₂ CommAssoc4Vec.e₄ +
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₂₄ CommAssoc4Vec.e₁ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₁₄ CommAssoc4Vec.e₂ = 0)
    (hj₁₃₄ :
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₁₃ CommAssoc4Vec.e₄ +
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₃₄ CommAssoc4Vec.e₁ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₁₄ CommAssoc4Vec.e₃ = 0)
    (hj₂₃₄ :
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₂₃ CommAssoc4Vec.e₄ +
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₃₄ CommAssoc4Vec.e₂ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ b₂₄ CommAssoc4Vec.e₃ = 0)
    (hl₁ : ∀ x y : CommAssoc4Vec t,
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ (x * y) CommAssoc4Vec.e₁ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x CommAssoc4Vec.e₁ * y -
      x * vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ y CommAssoc4Vec.e₁ = 0)
    (hl₂ : ∀ x y : CommAssoc4Vec t,
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ (x * y) CommAssoc4Vec.e₂ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x CommAssoc4Vec.e₂ * y -
      x * vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ y CommAssoc4Vec.e₂ = 0)
    (hl₃ : ∀ x y : CommAssoc4Vec t,
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ (x * y) CommAssoc4Vec.e₃ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x CommAssoc4Vec.e₃ * y -
      x * vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ y CommAssoc4Vec.e₃ = 0)
    (hl₄ : ∀ x y : CommAssoc4Vec t,
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ (x * y) CommAssoc4Vec.e₄ -
      vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ x CommAssoc4Vec.e₄ * y -
      x * vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ y CommAssoc4Vec.e₄ = 0) :
    IsPoissonCocycle ℂ (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄) where
  map_self := vec4SkewBilin_self t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄
  skew := vec4SkewBilin_skew t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄
  jacobi x y z := by
    rw [vec4SkewBilin_jacobi_eq, hj₁₂₃, hj₁₂₄, hj₁₃₄, hj₂₃₄]
    simp
  leibniz x y z := by
    let θ := vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄
    let L : CommAssoc4Vec t →ₗ[ℂ] CommAssoc4Vec t :=
      θ (x * y) - LinearMap.mulRight ℂ y ∘ₗ θ x - LinearMap.mulLeft ℂ x ∘ₗ θ y
    change L z = 0
    rw [CommAssoc4Vec.eq_sum_basis z]
    simp only [map_add, map_smul]
    have h1 : L CommAssoc4Vec.e₁ = 0 := hl₁ x y
    have h2 : L CommAssoc4Vec.e₂ = 0 := hl₂ x y
    have h3 : L CommAssoc4Vec.e₃ = 0 := hl₃ x y
    have h4 : L CommAssoc4Vec.e₄ = 0 := hl₄ x y
    rw [h1, h2, h3, h4]
    simp

/-- Trivial Poisson $2$-cocycle `0 ∈ poissonTwoCocycles ℂ (CommAssoc4Vec t)`. -/
def zeroVec4Cocycle (t : CommAssoc4Tag) : poissonTwoCocycles ℂ (CommAssoc4Vec t) :=
  ⟨0, by exact zero_mem_poissonTwoCocycles⟩

private theorem mkVec4Cocycle {t : CommAssoc4Tag}
    {b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄ : CommAssoc4Vec t}
    (hj₁₂₃ :
      (b₁₂.x₁ • b₁₃ + b₁₂.x₂ • b₂₃ - b₁₂.x₄ • b₃₄) +
      -(b₂₃.x₂ • b₁₂ + b₂₃.x₃ • b₁₃ + b₂₃.x₄ • b₁₄) -
      (b₁₃.x₁ • b₁₂ - b₁₃.x₃ • b₂₃ - b₁₃.x₄ • b₂₄) = 0)
    (hj₁₂₄ :
      (b₁₂.x₁ • b₁₄ + b₁₂.x₂ • b₂₄ + b₁₂.x₃ • b₃₄) +
      -(b₂₄.x₂ • b₁₂ + b₂₄.x₃ • b₁₃ + b₂₄.x₄ • b₁₄) -
      (b₁₄.x₁ • b₁₂ - b₁₄.x₃ • b₂₃ - b₁₄.x₄ • b₂₄) = 0)
    (hj₁₃₄ :
      (b₁₃.x₁ • b₁₄ + b₁₃.x₂ • b₂₄ + b₁₃.x₃ • b₃₄) +
      -(b₃₄.x₂ • b₁₂ + b₃₄.x₃ • b₁₃ + b₃₄.x₄ • b₁₄) -
      (b₁₄.x₁ • b₁₃ + b₁₄.x₂ • b₂₃ - b₁₄.x₄ • b₃₄) = 0)
    (hj₂₃₄ :
      (b₂₃.x₁ • b₁₄ + b₂₃.x₂ • b₂₄ + b₂₃.x₃ • b₃₄) +
      (b₃₄.x₁ • b₁₂ - b₃₄.x₃ • b₂₃ - b₃₄.x₄ • b₂₄) -
      (b₂₄.x₁ • b₁₃ + b₂₄.x₂ • b₂₃ - b₂₄.x₄ • b₃₄) = 0)
    (hl₁ : ∀ x y : CommAssoc4Vec t,
      -((x * y).x₂ • b₁₂ + (x * y).x₃ • b₁₃ + (x * y).x₄ • b₁₄) -
      -(x.x₂ • b₁₂ + x.x₃ • b₁₃ + x.x₄ • b₁₄) * y -
      x * -(y.x₂ • b₁₂ + y.x₃ • b₁₃ + y.x₄ • b₁₄) = 0)
    (hl₂ : ∀ x y : CommAssoc4Vec t,
      ((x * y).x₁ • b₁₂ - (x * y).x₃ • b₂₃ - (x * y).x₄ • b₂₄) -
      (x.x₁ • b₁₂ - x.x₃ • b₂₃ - x.x₄ • b₂₄) * y -
      x * (y.x₁ • b₁₂ - y.x₃ • b₂₃ - y.x₄ • b₂₄) = 0)
    (hl₃ : ∀ x y : CommAssoc4Vec t,
      ((x * y).x₁ • b₁₃ + (x * y).x₂ • b₂₃ - (x * y).x₄ • b₃₄) -
      (x.x₁ • b₁₃ + x.x₂ • b₂₃ - x.x₄ • b₃₄) * y -
      x * (y.x₁ • b₁₃ + y.x₂ • b₂₃ - y.x₄ • b₃₄) = 0)
    (hl₄ : ∀ x y : CommAssoc4Vec t,
      ((x * y).x₁ • b₁₄ + (x * y).x₂ • b₂₄ + (x * y).x₃ • b₃₄) -
      (x.x₁ • b₁₄ + x.x₂ • b₂₄ + x.x₃ • b₃₄) * y -
      x * (y.x₁ • b₁₄ + y.x₂ • b₂₄ + y.x₃ • b₃₄) = 0) :
    IsPoissonCocycle ℂ (vec4SkewBilin t b₁₂ b₁₃ b₁₄ b₂₃ b₂₄ b₃₄) := by
  refine isPoissonCocycle_vec4SkewBilin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [vec4SkewBilin_right_e₁, vec4SkewBilin_right_e₂,
      vec4SkewBilin_right_e₃, vec4SkewBilin_right_e₄]
  · exact hj₁₂₃
  · exact hj₁₂₄
  · exact hj₁₃₄
  · exact hj₂₃₄
  · exact hl₁
  · exact hl₂
  · exact hl₃
  · exact hl₄

/-! ### 3. The 71 complex Poisson algebras $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$ -/

section PoissonModels

open CommAssoc4Vec (e₁ e₂ e₃ e₄)

/-! #### Models over $\mathcal{A}_{02}$ ($e_1^2 = e_2$): $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,12}$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,1}$ on $\mathcal{A}_{02}$ (trivial bracket). -/
def cocycleP4_1 : poissonTwoCocycles ℂ A02 := zeroVec4Cocycle .a02
@[simp, grind =] theorem cocycleP4_1_val : cocycleP4_1.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,1}$ ($e_1^2 = e_2$). -/
abbrev P4_1 : Type := WithPoissonBracket cocycleP4_1

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,2}$ on $\mathcal{A}_{02}$ ($[e_1, e_3] = e_2$). -/
def cocycleP4_2 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 e₂ 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_2_val : cocycleP4_2.1 = vec4SkewBilin .a02 0 e₂ 0 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,2}$. -/
abbrev P4_2 : Type := WithPoissonBracket cocycleP4_2

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,3}$ on $\mathcal{A}_{02}$ ($[e_3, e_4] = e_2$). -/
def cocycleP4_3 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 0 0 0 0 e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_3_val : cocycleP4_3.1 = vec4SkewBilin .a02 0 0 0 0 0 e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,3}$. -/
abbrev P4_3 : Type := WithPoissonBracket cocycleP4_3

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,4}^\alpha$ on $\mathcal{A}_{02}$
($[e_1, e_3] = e_3, [e_1, e_4] = \alpha e_4$). -/
def cocycleP4_4 (α : ℂ) : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 e₃ (α • e₄) 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_4_val (α : ℂ) :
    (cocycleP4_4 α).1 = vec4SkewBilin .a02 0 e₃ (α • e₄) 0 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,4}^\alpha$. -/
abbrev P4_4 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_4 α)

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,5}$ on $\mathcal{A}_{02}$
($[e_1, e_4] = e_2, [e_1, e_3] = e_3$). -/
def cocycleP4_5 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 e₃ e₂ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_5_val : cocycleP4_5.1 = vec4SkewBilin .a02 0 e₃ e₂ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,5}$. -/
abbrev P4_5 : Type := WithPoissonBracket cocycleP4_5

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,6}$ on $\mathcal{A}_{02}$
($[e_3, e_4] = e_2, [e_1, e_3] = e_3, [e_1, e_4] = -e_4$). -/
def cocycleP4_6 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 e₃ (-e₄) 0 0 e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_6_val :
    cocycleP4_6.1 = vec4SkewBilin .a02 0 e₃ (-e₄) 0 0 e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,6}$. -/
abbrev P4_6 : Type := WithPoissonBracket cocycleP4_6

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,7}$ on $\mathcal{A}_{02}$
($[e_1, e_3] = e_3, [e_1, e_4] = e_3 + e_4$). -/
def cocycleP4_7 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 e₃ (e₃ + e₄) 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_7_val :
    cocycleP4_7.1 = vec4SkewBilin .a02 0 e₃ (e₃ + e₄) 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,7}$. -/
abbrev P4_7 : Type := WithPoissonBracket cocycleP4_7

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,8}$ on $\mathcal{A}_{02}$ ($[e_1, e_4] = e_3$). -/
def cocycleP4_8 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 0 e₃ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_8_val : cocycleP4_8.1 = vec4SkewBilin .a02 0 0 e₃ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,8}$. -/
abbrev P4_8 : Type := WithPoissonBracket cocycleP4_8

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,9}$ on $\mathcal{A}_{02}$
($[e_1, e_3] = e_2, [e_1, e_4] = e_3$). -/
def cocycleP4_9 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 e₂ e₃ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_9_val : cocycleP4_9.1 = vec4SkewBilin .a02 0 e₂ e₃ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,9}$. -/
abbrev P4_9 : Type := WithPoissonBracket cocycleP4_9

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,10}$ on $\mathcal{A}_{02}$
($[e_3, e_4] = e_2, [e_1, e_4] = e_3$). -/
def cocycleP4_10 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 0 e₃ 0 0 e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_10_val : cocycleP4_10.1 = vec4SkewBilin .a02 0 0 e₃ 0 0 e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,10}$. -/
abbrev P4_10 : Type := WithPoissonBracket cocycleP4_10

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,11}$ on $\mathcal{A}_{02}$ ($[e_3, e_4] = e_3$). -/
def cocycleP4_11 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 0 0 0 0 e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_11_val : cocycleP4_11.1 = vec4SkewBilin .a02 0 0 0 0 0 e₃ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,11}$. -/
abbrev P4_11 : Type := WithPoissonBracket cocycleP4_11

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,12}$ on $\mathcal{A}_{02}$
($[e_1, e_4] = e_2, [e_3, e_4] = e_3$). -/
def cocycleP4_12 : poissonTwoCocycles ℂ A02 :=
  ⟨vec4SkewBilin .a02 0 0 e₂ 0 0 e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_12_val : cocycleP4_12.1 = vec4SkewBilin .a02 0 0 e₂ 0 0 e₃ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,12}$. -/
abbrev P4_12 : Type := WithPoissonBracket cocycleP4_12

/-! #### Models over $\mathcal{A}_{03}$: $\mathcal{P}_{4,13}^\alpha$–$\mathcal{P}_{4,20}^\alpha$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,13}^\alpha$ on $\mathcal{A}_{03}$
($[e_1, e_2] = \alpha e_3, [e_1, e_4] = e_4$). -/
def cocycleP4_13 (α : ℂ) : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 (α • e₃) 0 e₄ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_13_val (α : ℂ) :
    (cocycleP4_13 α).1 = vec4SkewBilin .a03 (α • e₃) 0 e₄ 0 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,13}^\alpha$. -/
abbrev P4_13 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_13 α)

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,14}$ on $\mathcal{A}_{03}$ ($[e_1, e_4] = e_3$). -/
def cocycleP4_14 : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 0 0 e₃ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_14_val : cocycleP4_14.1 = vec4SkewBilin .a03 0 0 e₃ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,14}$. -/
abbrev P4_14 : Type := WithPoissonBracket cocycleP4_14

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,15}$ on $\mathcal{A}_{03}$
($[e_1, e_4] = e_3, [e_1, e_2] = e_4$). -/
def cocycleP4_15 : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 e₄ 0 e₃ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_15_val : cocycleP4_15.1 = vec4SkewBilin .a03 e₄ 0 e₃ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,15}$. -/
abbrev P4_15 : Type := WithPoissonBracket cocycleP4_15

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,16}^\alpha$ on $\mathcal{A}_{03}$
($[e_1, e_2] = \alpha e_3$). -/
def cocycleP4_16 (α : ℂ) : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 (α • e₃) 0 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_16_val (α : ℂ) :
    (cocycleP4_16 α).1 = vec4SkewBilin .a03 (α • e₃) 0 0 0 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,16}^\alpha$. -/
abbrev P4_16 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_16 α)

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,17}$ on $\mathcal{A}_{03}$ ($[e_1, e_2] = e_4$). -/
def cocycleP4_17 : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 e₄ 0 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_17_val : cocycleP4_17.1 = vec4SkewBilin .a03 e₄ 0 0 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,17}$. -/
abbrev P4_17 : Type := WithPoissonBracket cocycleP4_17

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,18}$ on $\mathcal{A}_{03}$
($[e_1, e_4] = e_3, [e_2, e_4] = i e_3$). -/
def cocycleP4_18 : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 0 0 e₃ 0 (Complex.I • e₃) 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_18_val :
    cocycleP4_18.1 = vec4SkewBilin .a03 0 0 e₃ 0 (Complex.I • e₃) 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,18}$. -/
abbrev P4_18 : Type := WithPoissonBracket cocycleP4_18

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,19}$ on $\mathcal{A}_{03}$
($[e_1, e_4] = e_3, [e_2, e_4] = i e_3, [e_1, e_2] = e_4$). -/
def cocycleP4_19 : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 e₄ 0 e₃ 0 (Complex.I • e₃) 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_19_val :
    cocycleP4_19.1 = vec4SkewBilin .a03 e₄ 0 e₃ 0 (Complex.I • e₃) 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,19}$. -/
abbrev P4_19 : Type := WithPoissonBracket cocycleP4_19

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,20}^\alpha$ on $\mathcal{A}_{03}$
($[e_1, e_2] = \alpha e_3, [e_1, e_4] = e_4, [e_2, e_4] = i e_4$). -/
def cocycleP4_20 (α : ℂ) : poissonTwoCocycles ℂ A03 :=
  ⟨vec4SkewBilin .a03 (α • e₃) 0 e₄ 0 (Complex.I • e₄) 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_20_val (α : ℂ) :
    (cocycleP4_20 α).1 = vec4SkewBilin .a03 (α • e₃) 0 e₄ 0 (Complex.I • e₄) 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,20}^\alpha$. -/
abbrev P4_20 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_20 α)

/-! #### Models over $\mathcal{A}_{04}$: $\mathcal{P}_{4,21}$–$\mathcal{P}_{4,23}$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,21}$ on $\mathcal{A}_{04}$ (trivial bracket). -/
def cocycleP4_21 : poissonTwoCocycles ℂ A04 := zeroVec4Cocycle .a04
@[simp, grind =] theorem cocycleP4_21_val : cocycleP4_21.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,21}$. -/
abbrev P4_21 : Type := WithPoissonBracket cocycleP4_21

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,22}$ on $\mathcal{A}_{04}$ ($[e_1, e_4] = e_4$). -/
def cocycleP4_22 : poissonTwoCocycles ℂ A04 :=
  ⟨vec4SkewBilin .a04 0 0 e₄ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_22_val : cocycleP4_22.1 = vec4SkewBilin .a04 0 0 e₄ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,22}$. -/
abbrev P4_22 : Type := WithPoissonBracket cocycleP4_22

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,23}$ on $\mathcal{A}_{04}$ ($[e_1, e_4] = e_3$). -/
def cocycleP4_23 : poissonTwoCocycles ℂ A04 :=
  ⟨vec4SkewBilin .a04 0 0 e₃ 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_23_val : cocycleP4_23.1 = vec4SkewBilin .a04 0 0 e₃ 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,23}$. -/
abbrev P4_23 : Type := WithPoissonBracket cocycleP4_23

/-! #### Models over $\mathcal{A}_{05}'$: $\mathcal{P}_{4,24}$–$\mathcal{P}_{4,25}^\alpha$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,24}$ on $\mathcal{A}_{05}'$ (trivial bracket). -/
def cocycleP4_24 : poissonTwoCocycles ℂ A05Prime := zeroVec4Cocycle .a05Prime
@[simp, grind =] theorem cocycleP4_24_val : cocycleP4_24.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,24}$. -/
abbrev P4_24 : Type := WithPoissonBracket cocycleP4_24

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,25}^\alpha$ on $\mathcal{A}_{05}'$
($[e_1, e_2] = e_3 + \alpha e_4$). -/
def cocycleP4_25 (α : ℂ) : poissonTwoCocycles ℂ A05Prime :=
  ⟨vec4SkewBilin .a05Prime (e₃ + α • e₄) 0 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_25_val (α : ℂ) :
    (cocycleP4_25 α).1 = vec4SkewBilin .a05Prime (e₃ + α • e₄) 0 0 0 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,25}^\alpha$. -/
abbrev P4_25 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_25 α)

/-! #### Models over $\mathcal{A}_{06}$: $\mathcal{P}_{4,26}$–$\mathcal{P}_{4,28}^\alpha$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,26}$ on $\mathcal{A}_{06}$
($[e_1, e_2] = e_1, [e_1, e_3] = 2 e_4, [e_2, e_4] = -e_4$). -/
def cocycleP4_26 : poissonTwoCocycles ℂ A06 :=
  ⟨vec4SkewBilin .a06 e₁ ((2 : ℂ) • e₄) 0 0 (-e₄) 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        <;> (intros; ext <;> first | (simp; done) | (simp; ring))⟩
@[simp, grind =] theorem cocycleP4_26_val :
    cocycleP4_26.1 = vec4SkewBilin .a06 e₁ ((2 : ℂ) • e₄) 0 0 (-e₄) 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,26}$. -/
abbrev P4_26 : Type := WithPoissonBracket cocycleP4_26

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,27}$ on $\mathcal{A}_{06}$ ($[e_1, e_2] = e_3$). -/
def cocycleP4_27 : poissonTwoCocycles ℂ A06 :=
  ⟨vec4SkewBilin .a06 e₃ 0 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_27_val : cocycleP4_27.1 = vec4SkewBilin .a06 e₃ 0 0 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,27}$. -/
abbrev P4_27 : Type := WithPoissonBracket cocycleP4_27

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,28}^\alpha$ on $\mathcal{A}_{06}$
($[e_1, e_2] = \alpha e_4$). -/
def cocycleP4_28 (α : ℂ) : poissonTwoCocycles ℂ A06 :=
  ⟨vec4SkewBilin .a06 (α • e₄) 0 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_28_val (α : ℂ) :
    (cocycleP4_28 α).1 = vec4SkewBilin .a06 (α • e₄) 0 0 0 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,28}^\alpha$. -/
abbrev P4_28 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_28 α)

/-! #### Models over $\mathcal{A}_{07}'$: $\mathcal{P}_{4,29}$–$\mathcal{P}_{4,31}^\alpha$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,29}$ on $\mathcal{A}_{07}'$
($[e_1, e_3] = -e_1, [e_2, e_3] = e_2, [e_1, e_2] = e_3$). -/
def cocycleP4_29 : poissonTwoCocycles ℂ A07Prime :=
  ⟨vec4SkewBilin .a07Prime e₃ (-e₁) 0 e₂ 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        <;> (intros; ext <;> first | (simp; done) | (simp; ring))⟩
@[simp, grind =] theorem cocycleP4_29_val :
    cocycleP4_29.1 = vec4SkewBilin .a07Prime e₃ (-e₁) 0 e₂ 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,29}$. -/
abbrev P4_29 : Type := WithPoissonBracket cocycleP4_29

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,30}$ on $\mathcal{A}_{07}'$ ($[e_1, e_3] = e_4$). -/
def cocycleP4_30 : poissonTwoCocycles ℂ A07Prime :=
  ⟨vec4SkewBilin .a07Prime 0 e₄ 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_30_val :
    cocycleP4_30.1 = vec4SkewBilin .a07Prime 0 e₄ 0 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,30}$. -/
abbrev P4_30 : Type := WithPoissonBracket cocycleP4_30

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,31}^\alpha$ on $\mathcal{A}_{07}'$
($[e_1, e_2] = \alpha e_4$). -/
def cocycleP4_31 (α : ℂ) : poissonTwoCocycles ℂ A07Prime :=
  ⟨vec4SkewBilin .a07Prime (α • e₄) 0 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_31_val (α : ℂ) :
    (cocycleP4_31 α).1 = vec4SkewBilin .a07Prime (α • e₄) 0 0 0 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,31}^\alpha$. -/
abbrev P4_31 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_31 α)

/-! #### Models over $\mathcal{A}_{08}$–$\mathcal{A}_{14}$:
$\mathcal{P}_{4,32}$–$\mathcal{P}_{4,40}$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,32}$ on $\mathcal{A}_{08}$ (trivial bracket). -/
def cocycleP4_32 : poissonTwoCocycles ℂ A08 := zeroVec4Cocycle .a08
@[simp, grind =] theorem cocycleP4_32_val : cocycleP4_32.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,32}$. -/
abbrev P4_32 : Type := WithPoissonBracket cocycleP4_32

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,33}$ on $\mathcal{A}_{08}$ ($[e_1, e_3] = e_4$). -/
def cocycleP4_33 : poissonTwoCocycles ℂ A08 :=
  ⟨vec4SkewBilin .a08 0 e₄ 0 0 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_33_val : cocycleP4_33.1 = vec4SkewBilin .a08 0 e₄ 0 0 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,33}$. -/
abbrev P4_33 : Type := WithPoissonBracket cocycleP4_33

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,34}$ on $\mathcal{A}_{09}$ (trivial bracket). -/
def cocycleP4_34 : poissonTwoCocycles ℂ A09 := zeroVec4Cocycle .a09
@[simp, grind =] theorem cocycleP4_34_val : cocycleP4_34.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,34}$. -/
abbrev P4_34 : Type := WithPoissonBracket cocycleP4_34

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,35}$ on $\mathcal{A}_{10}$ (trivial bracket). -/
def cocycleP4_35 : poissonTwoCocycles ℂ A10 := zeroVec4Cocycle .a10
@[simp, grind =] theorem cocycleP4_35_val : cocycleP4_35.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,35}$. -/
abbrev P4_35 : Type := WithPoissonBracket cocycleP4_35

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,36}$ on $\mathcal{A}_{11}$ (trivial bracket). -/
def cocycleP4_36 : poissonTwoCocycles ℂ A11 := zeroVec4Cocycle .a11
@[simp, grind =] theorem cocycleP4_36_val : cocycleP4_36.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,36}$. -/
abbrev P4_36 : Type := WithPoissonBracket cocycleP4_36

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,37}$ on $\mathcal{A}_{12}$ (trivial bracket). -/
def cocycleP4_37 : poissonTwoCocycles ℂ A12 := zeroVec4Cocycle .a12
@[simp, grind =] theorem cocycleP4_37_val : cocycleP4_37.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,37}$. -/
abbrev P4_37 : Type := WithPoissonBracket cocycleP4_37

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,38}$ on $\mathcal{A}_{13}$ (trivial bracket). -/
def cocycleP4_38 : poissonTwoCocycles ℂ A13 := zeroVec4Cocycle .a13
@[simp, grind =] theorem cocycleP4_38_val : cocycleP4_38.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,38}$. -/
abbrev P4_38 : Type := WithPoissonBracket cocycleP4_38

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,39}$ on $\mathcal{A}_{13}$ ($[e_3, e_4] = e_3$). -/
def cocycleP4_39 : poissonTwoCocycles ℂ A13 :=
  ⟨vec4SkewBilin .a13 0 0 0 0 0 e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_39_val : cocycleP4_39.1 = vec4SkewBilin .a13 0 0 0 0 0 e₃ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,39}$. -/
abbrev P4_39 : Type := WithPoissonBracket cocycleP4_39

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,40}$ on $\mathcal{A}_{14}$ (trivial bracket). -/
def cocycleP4_40 : poissonTwoCocycles ℂ A14 := zeroVec4Cocycle .a14
@[simp, grind =] theorem cocycleP4_40_val : cocycleP4_40.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,40}$. -/
abbrev P4_40 : Type := WithPoissonBracket cocycleP4_40

/-! #### Models over $\mathcal{A}_{15}$–$\mathcal{A}_{18}$:
$\mathcal{P}_{4,41}^\alpha$–$\mathcal{P}_{4,50}^\alpha$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,41}^\alpha$ on $\mathcal{A}_{15}$
($[e_2, e_4] = \alpha e_2, [e_3, e_4] = e_3$). -/
def cocycleP4_41 (α : ℂ) : poissonTwoCocycles ℂ A15 :=
  ⟨vec4SkewBilin .a15 0 0 0 0 (α • e₂) e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        <;> (intros; ext <;> first | (simp; done) | (simp; ring))⟩
@[simp, grind =] theorem cocycleP4_41_val (α : ℂ) :
    (cocycleP4_41 α).1 = vec4SkewBilin .a15 0 0 0 0 (α • e₂) e₃ := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,41}^\alpha$. -/
abbrev P4_41 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_41 α)

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,42}$ on $\mathcal{A}_{15}$
($[e_2, e_4] = e_2, [e_3, e_4] = e_2 + e_3$). -/
def cocycleP4_42 : poissonTwoCocycles ℂ A15 :=
  ⟨vec4SkewBilin .a15 0 0 0 0 e₂ (e₂ + e₃),
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        <;> (intros; ext <;> first | (simp; done) | (simp; ring))⟩
@[simp, grind =] theorem cocycleP4_42_val :
    cocycleP4_42.1 = vec4SkewBilin .a15 0 0 0 0 e₂ (e₂ + e₃) := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,42}$. -/
abbrev P4_42 : Type := WithPoissonBracket cocycleP4_42

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,43}$ on $\mathcal{A}_{15}$ (trivial bracket). -/
def cocycleP4_43 : poissonTwoCocycles ℂ A15 := zeroVec4Cocycle .a15
@[simp, grind =] theorem cocycleP4_43_val : cocycleP4_43.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,43}$. -/
abbrev P4_43 : Type := WithPoissonBracket cocycleP4_43

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,44}$ on $\mathcal{A}_{15}$ ($[e_3, e_4] = e_2$). -/
def cocycleP4_44 : poissonTwoCocycles ℂ A15 :=
  ⟨vec4SkewBilin .a15 0 0 0 0 0 e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_44_val : cocycleP4_44.1 = vec4SkewBilin .a15 0 0 0 0 0 e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,44}$. -/
abbrev P4_44 : Type := WithPoissonBracket cocycleP4_44

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,45}$ on $\mathcal{A}_{15}$
($[e_3, e_4] = e_2, [e_2, e_3] = e_3, [e_2, e_4] = -e_4$). -/
def cocycleP4_45 : poissonTwoCocycles ℂ A15 :=
  ⟨vec4SkewBilin .a15 0 0 0 e₃ (-e₄) e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_45_val :
    cocycleP4_45.1 = vec4SkewBilin .a15 0 0 0 e₃ (-e₄) e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,45}$. -/
abbrev P4_45 : Type := WithPoissonBracket cocycleP4_45

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,46}$ on $\mathcal{A}_{16}$ (trivial bracket). -/
def cocycleP4_46 : poissonTwoCocycles ℂ A16 := zeroVec4Cocycle .a16
@[simp, grind =] theorem cocycleP4_46_val : cocycleP4_46.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,46}$. -/
abbrev P4_46 : Type := WithPoissonBracket cocycleP4_46

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,47}$ on $\mathcal{A}_{16}$ ($[e_2, e_4] = e_4$). -/
def cocycleP4_47 : poissonTwoCocycles ℂ A16 :=
  ⟨vec4SkewBilin .a16 0 0 0 0 e₄ 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_47_val : cocycleP4_47.1 = vec4SkewBilin .a16 0 0 0 0 e₄ 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,47}$. -/
abbrev P4_47 : Type := WithPoissonBracket cocycleP4_47

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,48}$ on $\mathcal{A}_{16}$ ($[e_2, e_4] = e_3$). -/
def cocycleP4_48 : poissonTwoCocycles ℂ A16 :=
  ⟨vec4SkewBilin .a16 0 0 0 0 e₃ 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_48_val : cocycleP4_48.1 = vec4SkewBilin .a16 0 0 0 0 e₃ 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,48}$. -/
abbrev P4_48 : Type := WithPoissonBracket cocycleP4_48

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,49}$ on $\mathcal{A}_{17}$ (trivial bracket). -/
def cocycleP4_49 : poissonTwoCocycles ℂ A17 := zeroVec4Cocycle .a17
@[simp, grind =] theorem cocycleP4_49_val : cocycleP4_49.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,49}$. -/
abbrev P4_49 : Type := WithPoissonBracket cocycleP4_49

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,50}^\alpha$ on $\mathcal{A}_{18}$
($[e_2, e_3] = \alpha e_4$). -/
def cocycleP4_50 (α : ℂ) : poissonTwoCocycles ℂ A18 :=
  ⟨vec4SkewBilin .a18 0 0 0 (α • e₄) 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        <;> (intros; ext <;> first | (simp; done) | (simp; ring))⟩
@[simp, grind =] theorem cocycleP4_50_val (α : ℂ) :
    (cocycleP4_50 α).1 = vec4SkewBilin .a18 0 0 0 (α • e₄) 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,50}^\alpha$. -/
abbrev P4_50 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_50 α)

/-! #### Models over $\mathcal{A}_{19}$–$\mathcal{A}_{26}$:
$\mathcal{P}_{4,51}$–$\mathcal{P}_{4,61}$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,51}$ on $\mathcal{A}_{19}$ (trivial bracket). -/
def cocycleP4_51 : poissonTwoCocycles ℂ A19 := zeroVec4Cocycle .a19
@[simp, grind =] theorem cocycleP4_51_val : cocycleP4_51.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,51}$. -/
abbrev P4_51 : Type := WithPoissonBracket cocycleP4_51

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,52}$ on $\mathcal{A}_{20}$ (trivial bracket). -/
def cocycleP4_52 : poissonTwoCocycles ℂ A20 := zeroVec4Cocycle .a20
@[simp, grind =] theorem cocycleP4_52_val : cocycleP4_52.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,52}$. -/
abbrev P4_52 : Type := WithPoissonBracket cocycleP4_52

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,53}$ on $\mathcal{A}_{21}$ (trivial bracket). -/
def cocycleP4_53 : poissonTwoCocycles ℂ A21 := zeroVec4Cocycle .a21
@[simp, grind =] theorem cocycleP4_53_val : cocycleP4_53.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,53}$. -/
abbrev P4_53 : Type := WithPoissonBracket cocycleP4_53

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,54}$ on $\mathcal{A}_{21}$ ($[e_2, e_3] = e_2$). -/
def cocycleP4_54 : poissonTwoCocycles ℂ A21 :=
  ⟨vec4SkewBilin .a21 0 0 0 e₂ 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_54_val : cocycleP4_54.1 = vec4SkewBilin .a21 0 0 0 e₂ 0 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,54}$. -/
abbrev P4_54 : Type := WithPoissonBracket cocycleP4_54

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,55}$ on $\mathcal{A}_{22}$ (trivial bracket). -/
def cocycleP4_55 : poissonTwoCocycles ℂ A22 := zeroVec4Cocycle .a22
@[simp, grind =] theorem cocycleP4_55_val : cocycleP4_55.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,55}$. -/
abbrev P4_55 : Type := WithPoissonBracket cocycleP4_55

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,56}$ on $\mathcal{A}_{23}$ (trivial bracket). -/
def cocycleP4_56 : poissonTwoCocycles ℂ A23 := zeroVec4Cocycle .a23
@[simp, grind =] theorem cocycleP4_56_val : cocycleP4_56.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,56}$. -/
abbrev P4_56 : Type := WithPoissonBracket cocycleP4_56

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,57}$ on $\mathcal{A}_{23}$ ($[e_3, e_4] = e_3$). -/
def cocycleP4_57 : poissonTwoCocycles ℂ A23 :=
  ⟨vec4SkewBilin .a23 0 0 0 0 0 e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_57_val : cocycleP4_57.1 = vec4SkewBilin .a23 0 0 0 0 0 e₃ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,57}$. -/
abbrev P4_57 : Type := WithPoissonBracket cocycleP4_57

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,58}$ on $\mathcal{A}_{24}$ (trivial bracket). -/
def cocycleP4_58 : poissonTwoCocycles ℂ A24 := zeroVec4Cocycle .a24
@[simp, grind =] theorem cocycleP4_58_val : cocycleP4_58.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,58}$. -/
abbrev P4_58 : Type := WithPoissonBracket cocycleP4_58

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,59}$ on $\mathcal{A}_{25}$ (trivial bracket). -/
def cocycleP4_59 : poissonTwoCocycles ℂ A25 := zeroVec4Cocycle .a25
@[simp, grind =] theorem cocycleP4_59_val : cocycleP4_59.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,59}$. -/
abbrev P4_59 : Type := WithPoissonBracket cocycleP4_59

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,60}$ on $\mathcal{A}_{25}$ ($[e_3, e_4] = e_3$). -/
def cocycleP4_60 : poissonTwoCocycles ℂ A25 :=
  ⟨vec4SkewBilin .a25 0 0 0 0 0 e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_60_val : cocycleP4_60.1 = vec4SkewBilin .a25 0 0 0 0 0 e₃ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,60}$. -/
abbrev P4_60 : Type := WithPoissonBracket cocycleP4_60

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,61}$ on $\mathcal{A}_{26}$ (trivial bracket). -/
def cocycleP4_61 : poissonTwoCocycles ℂ A26 := zeroVec4Cocycle .a26
@[simp, grind =] theorem cocycleP4_61_val : cocycleP4_61.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,61}$. -/
abbrev P4_61 : Type := WithPoissonBracket cocycleP4_61

/-! #### Models over $\mathcal{A}_{27}$–$\mathcal{A}_{30}$:
$\mathcal{P}_{4,62}^\alpha$–$\mathcal{P}_{4,71}$ -/

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,62}^\alpha$ on $\mathcal{A}_{27}$
($[e_2, e_4] = \alpha e_2, [e_3, e_4] = e_3$). -/
def cocycleP4_62 (α : ℂ) : poissonTwoCocycles ℂ A27 :=
  ⟨vec4SkewBilin .a27 0 0 0 0 (α • e₂) e₃,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_62_val (α : ℂ) :
    (cocycleP4_62 α).1 = vec4SkewBilin .a27 0 0 0 0 (α • e₂) e₃ := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,62}^\alpha$. -/
abbrev P4_62 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_62 α)

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,63}$ on $\mathcal{A}_{27}$
($[e_2, e_4] = e_2, [e_3, e_4] = e_2 + e_3$). -/
def cocycleP4_63 : poissonTwoCocycles ℂ A27 :=
  ⟨vec4SkewBilin .a27 0 0 0 0 e₂ (e₂ + e₃),
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_63_val :
    cocycleP4_63.1 = vec4SkewBilin .a27 0 0 0 0 e₂ (e₂ + e₃) := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,63}$. -/
abbrev P4_63 : Type := WithPoissonBracket cocycleP4_63

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,64}$ on $\mathcal{A}_{27}$ (trivial bracket). -/
def cocycleP4_64 : poissonTwoCocycles ℂ A27 := zeroVec4Cocycle .a27
@[simp, grind =] theorem cocycleP4_64_val : cocycleP4_64.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,64}$. -/
abbrev P4_64 : Type := WithPoissonBracket cocycleP4_64

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,65}$ on $\mathcal{A}_{27}$ ($[e_3, e_4] = e_2$). -/
def cocycleP4_65 : poissonTwoCocycles ℂ A27 :=
  ⟨vec4SkewBilin .a27 0 0 0 0 0 e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_65_val : cocycleP4_65.1 = vec4SkewBilin .a27 0 0 0 0 0 e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,65}$. -/
abbrev P4_65 : Type := WithPoissonBracket cocycleP4_65

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,66}$ on $\mathcal{A}_{27}$
($[e_3, e_4] = e_2, [e_2, e_3] = e_3, [e_2, e_4] = -e_4$). -/
def cocycleP4_66 : poissonTwoCocycles ℂ A27 :=
  ⟨vec4SkewBilin .a27 0 0 0 e₃ (-e₄) e₂,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_66_val :
    cocycleP4_66.1 = vec4SkewBilin .a27 0 0 0 e₃ (-e₄) e₂ := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,66}$. -/
abbrev P4_66 : Type := WithPoissonBracket cocycleP4_66

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,67}^\alpha$ on $\mathcal{A}_{28}$
($[e_2, e_3] = \alpha e_4$). -/
def cocycleP4_67 (α : ℂ) : poissonTwoCocycles ℂ A28 :=
  ⟨vec4SkewBilin .a28 0 0 0 (α • e₄) 0 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_67_val (α : ℂ) :
    (cocycleP4_67 α).1 = vec4SkewBilin .a28 0 0 0 (α • e₄) 0 0 := rfl
/-- Parameterized four-dimensional complex Poisson algebra $\mathcal{P}_{4,67}^\alpha$. -/
abbrev P4_67 (α : ℂ) : Type := WithPoissonBracket (cocycleP4_67 α)

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,68}$ on $\mathcal{A}_{29}$ ($[e_2, e_4] = e_4$). -/
def cocycleP4_68 : poissonTwoCocycles ℂ A29 :=
  ⟨vec4SkewBilin .a29 0 0 0 0 e₄ 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_68_val : cocycleP4_68.1 = vec4SkewBilin .a29 0 0 0 0 e₄ 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,68}$. -/
abbrev P4_68 : Type := WithPoissonBracket cocycleP4_68

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,69}$ on $\mathcal{A}_{29}$ ($[e_2, e_4] = e_3$). -/
def cocycleP4_69 : poissonTwoCocycles ℂ A29 :=
  ⟨vec4SkewBilin .a29 0 0 0 0 e₃ 0,
    by refine mkVec4Cocycle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; ext <;> simp)⟩
@[simp, grind =] theorem cocycleP4_69_val : cocycleP4_69.1 = vec4SkewBilin .a29 0 0 0 0 e₃ 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,69}$. -/
abbrev P4_69 : Type := WithPoissonBracket cocycleP4_69

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,70}$ on $\mathcal{A}_{29}$ (trivial bracket). -/
def cocycleP4_70 : poissonTwoCocycles ℂ A29 := zeroVec4Cocycle .a29
@[simp, grind =] theorem cocycleP4_70_val : cocycleP4_70.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,70}$. -/
abbrev P4_70 : Type := WithPoissonBracket cocycleP4_70

/-- Poisson $2$-cocycle for $\mathcal{P}_{4,71}$ on $\mathcal{A}_{30}$ (trivial bracket). -/
def cocycleP4_71 : poissonTwoCocycles ℂ A30 := zeroVec4Cocycle .a30
@[simp, grind =] theorem cocycleP4_71_val : cocycleP4_71.1 = 0 := rfl
/-- Four-dimensional complex Poisson algebra $\mathcal{P}_{4,71}$. -/
abbrev P4_71 : Type := WithPoissonBracket cocycleP4_71

end PoissonModels

/-! ### 4. Unified `PoissonModel4` index and cross-base non-isomorphism theorems -/

/-- Index enumerating all 71 four-dimensional complex Poisson algebra families
$\mathcal{P}_{4,1}$ through $\mathcal{P}_{4,71}$ with non-trivial associative multiplication. -/
inductive PoissonModel4 : Type
  | p4_1 | p4_2 | p4_3 | p4_4 (α : ℂ) | p4_5 | p4_6 | p4_7 | p4_8 | p4_9 | p4_10 | p4_11 | p4_12
  | p4_13 (α : ℂ) | p4_14 | p4_15 | p4_16 (α : ℂ) | p4_17 | p4_18 | p4_19 | p4_20 (α : ℂ)
  | p4_21 | p4_22 | p4_23
  | p4_24 | p4_25 (α : ℂ)
  | p4_26 | p4_27 | p4_28 (α : ℂ)
  | p4_29 | p4_30 | p4_31 (α : ℂ)
  | p4_32 | p4_33 | p4_34 | p4_35 | p4_36 | p4_37 | p4_38 | p4_39 | p4_40
  | p4_41 (α : ℂ) | p4_42 | p4_43 | p4_44 | p4_45
  | p4_46 | p4_47 | p4_48 | p4_49 | p4_50 (α : ℂ)
  | p4_51 | p4_52 | p4_53 | p4_54 | p4_55 | p4_56 | p4_57 | p4_58 | p4_59 | p4_60 | p4_61
  | p4_62 (α : ℂ) | p4_63 | p4_64 | p4_65 | p4_66
  | p4_67 (α : ℂ) | p4_68 | p4_69 | p4_70 | p4_71

namespace PoissonModel4

/-- Underlying `CommAssoc4Tag` carrier of a `PoissonModel4` representative. -/
def baseTag : PoissonModel4 → CommAssoc4Tag
  | .p4_1 | .p4_2 | .p4_3 | .p4_4 _ | .p4_5 | .p4_6 | .p4_7 | .p4_8 | .p4_9
  | .p4_10 | .p4_11 | .p4_12 => .a02
  | .p4_13 _ | .p4_14 | .p4_15 | .p4_16 _ | .p4_17 | .p4_18 | .p4_19 | .p4_20 _ => .a03
  | .p4_21 | .p4_22 | .p4_23 => .a04
  | .p4_24 | .p4_25 _ => .a05Prime
  | .p4_26 | .p4_27 | .p4_28 _ => .a06
  | .p4_29 | .p4_30 | .p4_31 _ => .a07Prime
  | .p4_32 | .p4_33 => .a08
  | .p4_34 => .a09
  | .p4_35 => .a10
  | .p4_36 => .a11
  | .p4_37 => .a12
  | .p4_38 | .p4_39 => .a13
  | .p4_40 => .a14
  | .p4_41 _ | .p4_42 | .p4_43 | .p4_44 | .p4_45 => .a15
  | .p4_46 | .p4_47 | .p4_48 => .a16
  | .p4_49 => .a17
  | .p4_50 _ => .a18
  | .p4_51 => .a19
  | .p4_52 => .a20
  | .p4_53 | .p4_54 => .a21
  | .p4_55 => .a22
  | .p4_56 | .p4_57 => .a23
  | .p4_58 => .a24
  | .p4_59 | .p4_60 => .a25
  | .p4_61 => .a26
  | .p4_62 _ | .p4_63 | .p4_64 | .p4_65 | .p4_66 => .a27
  | .p4_67 _ => .a28
  | .p4_68 | .p4_69 | .p4_70 => .a29
  | .p4_71 => .a30

/-- Canonical `Fin 30` associative-algebra index (`1` for $\mathcal{A}_{02}$ through `29` for
$\mathcal{A}_{30}$) of `m : PoissonModel4`. -/
def baseIndex (m : PoissonModel4) : Fin 30 :=
  m.baseTag.toCanonicalIndex

/-- Every `PoissonModel4` has non-zero canonical associative base index (`m.baseIndex ≠ 0`, i.e.,
its associative product is not the trivial algebra $\mathcal{A}_{01}$). -/
theorem baseIndex_ne_zero (m : PoissonModel4) : m.baseIndex ≠ 0 := by
  cases m <;> intro h <;> cases h

/-- Associated Poisson $2$-cocycle `m.cocycle ∈ poissonTwoCocycles ℂ (CommAssoc4Vec m.baseTag)`. -/
def cocycle : (m : PoissonModel4) → poissonTwoCocycles ℂ (CommAssoc4Vec m.baseTag)
  | .p4_1 => cocycleP4_1 | .p4_2 => cocycleP4_2 | .p4_3 => cocycleP4_3
  | .p4_4 α => cocycleP4_4 α | .p4_5 => cocycleP4_5 | .p4_6 => cocycleP4_6
  | .p4_7 => cocycleP4_7 | .p4_8 => cocycleP4_8 | .p4_9 => cocycleP4_9
  | .p4_10 => cocycleP4_10 | .p4_11 => cocycleP4_11 | .p4_12 => cocycleP4_12
  | .p4_13 α => cocycleP4_13 α | .p4_14 => cocycleP4_14 | .p4_15 => cocycleP4_15
  | .p4_16 α => cocycleP4_16 α | .p4_17 => cocycleP4_17 | .p4_18 => cocycleP4_18
  | .p4_19 => cocycleP4_19 | .p4_20 α => cocycleP4_20 α
  | .p4_21 => cocycleP4_21 | .p4_22 => cocycleP4_22 | .p4_23 => cocycleP4_23
  | .p4_24 => cocycleP4_24 | .p4_25 α => cocycleP4_25 α
  | .p4_26 => cocycleP4_26 | .p4_27 => cocycleP4_27 | .p4_28 α => cocycleP4_28 α
  | .p4_29 => cocycleP4_29 | .p4_30 => cocycleP4_30 | .p4_31 α => cocycleP4_31 α
  | .p4_32 => cocycleP4_32 | .p4_33 => cocycleP4_33 | .p4_34 => cocycleP4_34
  | .p4_35 => cocycleP4_35 | .p4_36 => cocycleP4_36 | .p4_37 => cocycleP4_37
  | .p4_38 => cocycleP4_38 | .p4_39 => cocycleP4_39 | .p4_40 => cocycleP4_40
  | .p4_41 α => cocycleP4_41 α | .p4_42 => cocycleP4_42 | .p4_43 => cocycleP4_43
  | .p4_44 => cocycleP4_44 | .p4_45 => cocycleP4_45
  | .p4_46 => cocycleP4_46 | .p4_47 => cocycleP4_47 | .p4_48 => cocycleP4_48
  | .p4_49 => cocycleP4_49 | .p4_50 α => cocycleP4_50 α
  | .p4_51 => cocycleP4_51 | .p4_52 => cocycleP4_52 | .p4_53 => cocycleP4_53
  | .p4_54 => cocycleP4_54 | .p4_55 => cocycleP4_55 | .p4_56 => cocycleP4_56
  | .p4_57 => cocycleP4_57 | .p4_58 => cocycleP4_58 | .p4_59 => cocycleP4_59
  | .p4_60 => cocycleP4_60 | .p4_61 => cocycleP4_61
  | .p4_62 α => cocycleP4_62 α | .p4_63 => cocycleP4_63 | .p4_64 => cocycleP4_64
  | .p4_65 => cocycleP4_65 | .p4_66 => cocycleP4_66
  | .p4_67 α => cocycleP4_67 α | .p4_68 => cocycleP4_68 | .p4_69 => cocycleP4_69
  | .p4_70 => cocycleP4_70 | .p4_71 => cocycleP4_71

/-- The four-dimensional complex Poisson algebra `WithPoissonBracket m.cocycle` corresponding to
`m : PoissonModel4` (definitionally equal to `P4_1`..`P4_71` on each constructor). -/
abbrev toAlg (m : PoissonModel4) : Type :=
  WithPoissonBracket m.cocycle

/-- Every `m.toAlg` has complex dimension $4$. -/
theorem finrank_eq (m : PoissonModel4) :
    Module.finrank ℂ m.toAlg = 4 := by
  rw [WithPoissonBracket.finrank_eq, CommAssoc4Vec.finrank_eq_four]

/-- Explicit non-unital complex algebra equivalence between `m.toAlg` and its canonical
associative model `CommAssoc4Model m.baseIndex`. -/
noncomputable def equivBase (m : PoissonModel4) :
    m.toAlg ≃ₙₐ[ℂ] CommAssoc4Model m.baseIndex :=
  (WithPoissonBracket.toNonUnitalAlgEquiv m.cocycle).trans m.baseTag.equivCanonicalModel

/-- Every `m.toAlg` is isomorphic as a non-unital complex algebra to
`CommAssoc4Model m.baseIndex`. -/
theorem nonUnitalAlgEquiv_base (m : PoissonModel4) :
    Nonempty (m.toAlg ≃ₙₐ[ℂ] CommAssoc4Model m.baseIndex) :=
  ⟨m.equivBase⟩

end PoissonModel4

/-- If `m₁.toAlg` and `m₂.toAlg` are isomorphic as complex Poisson algebras, then their canonical
commutative associative base indices coincide (`m₁.baseIndex = m₂.baseIndex`). -/
theorem poissonModel4_baseIndex_eq_of_equiv {m₁ m₂ : PoissonModel4}
    (h : Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg)) :
    m₁.baseIndex = m₂.baseIndex := by
  rcases h with ⟨e⟩
  exact (commAssoc4Model_nonempty_equiv_iff m₁.baseIndex m₂.baseIndex).mp
    ⟨m₁.equivBase.symm.trans (e.toNonUnitalAlgEquiv.trans m₂.equivBase)⟩

/-- Models over distinct canonical associative bases cannot be isomorphic as Poisson algebras. -/
theorem isEmpty_poissonAlgEquiv_of_baseIndex_ne {m₁ m₂ : PoissonModel4}
    (hne : m₁.baseIndex ≠ m₂.baseIndex) :
    IsEmpty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) :=
  ⟨fun e ↦ hne (poissonModel4_baseIndex_eq_of_equiv ⟨e⟩)⟩

/-- No Poisson algebra with identically zero associative product is isomorphic to any of the 71
non-trivial-product models `m.toAlg`. -/
theorem not_poissonAlgEquiv_of_mul_eq_zero_poissonModel4 {P : Type*}
    [PoissonRing P] [PoissonAlgebra ℂ P] (hzero : ∀ x y : P, x * y = 0) (m : PoissonModel4) :
    IsEmpty (P ≃ₚₐ[ℂ] m.toAlg) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : P ≃ₙₐ[ℂ] CommAssoc4Model m.baseIndex := e.toNonUnitalAlgEquiv.trans m.equivBase
  have hBzero : ∀ u v : CommAssoc4Model m.baseIndex, u * v = 0 := fun u v ↦ by
    rw [← φ.apply_symm_apply u, ← φ.apply_symm_apply v, ← map_mul, hzero, map_zero]
  let ψ : CommAssoc4Model m.baseIndex ≃ₗ[ℂ] A01 :=
    (CommAssoc4Vec.toFin4LinearEquiv _).trans (CommAssoc4Vec.toFin4LinearEquiv .a01).symm
  have hψmul : ∀ u v : CommAssoc4Model m.baseIndex, ψ (u * v) = ψ u * ψ v := fun u v ↦ by
    have h0 : ψ u * ψ v = 0 := rfl
    rw [hBzero u v, map_zero, h0]
  exact (commAssoc4Model_not_equiv_of_ne (j := m.baseIndex) (k := 0) m.baseIndex_ne_zero).false
    (nonUnitalAlgEquivOfLinearEquiv ψ hψmul)

/-- For any complex Lie algebra `L` and any `m : PoissonModel4`, `ZeroMulPoisson L` is not
isomorphic as a complex Poisson algebra to `m.toAlg`. -/
theorem not_poissonAlgEquiv_zeroMulPoisson_poissonModel4 (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (m : PoissonModel4) :
    IsEmpty (ZeroMulPoisson L ≃ₚₐ[ℂ] m.toAlg) :=
  not_poissonAlgEquiv_of_mul_eq_zero_poissonModel4 ZeroMulPoisson.mul_eq_zero m

/-- Symmetric form: no `m.toAlg` is isomorphic as a complex Poisson algebra to `ZeroMulPoisson L`.
-/
theorem not_poissonAlgEquiv_poissonModel4_zeroMulPoisson (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (m : PoissonModel4) :
    IsEmpty (m.toAlg ≃ₚₐ[ℂ] ZeroMulPoisson L) :=
  ⟨fun e ↦ (not_poissonAlgEquiv_zeroMulPoisson_poissonModel4 L m).false e.symm⟩

end Papers.arxiv_2410_07957
