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

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Skew-Hom-Lie Algebras, Subalgebras, Morphisms, and the 3D Cross-Product Example

Core definitions and basic structural properties of Hom-Lie algebras and skew-Hom-Lie algebras
from Section 2 of Zhen Xiong, *Skew-Hom-Lie algebras in Semi-Euclidean spaces*
(`arXiv:2410.20414v1`).

## Main declarations

- `Papers.arxiv_2410_20414.HomModule`, `Papers.arxiv_2410_20414.HomModuleHom`,
  `Papers.arxiv_2410_20414.HomLieAlgebra`, `Papers.arxiv_2410_20414.HomLieAlgebra.IsRegular`,
  `Papers.arxiv_2410_20414.HomLieAlgebra.map_twistPow_bracket`,
  `Papers.arxiv_2410_20414.HomLieSubalgebra`, `Papers.arxiv_2410_20414.HomLieAlgebraHom`:
  multiplicative Hom-Lie algebras, subalgebras, and morphisms.
- `Papers.arxiv_2410_20414.SkewHomLieAlgebra`: skew-Hom-Lie algebra `(𝔤, [·, ·], β)` with
  alternating bilinear bracket, skew-multiplicativity `β [x, y] = -[β x, β y]`, and the
  Hom-Jacobi identity `[[y, z], β x] + [[z, x], β y] + [[x, y], β z] = 0`.
- `Papers.arxiv_2410_20414.SkewHomLieAlgebra.IsRegular`: bijectivity of the twisting map `β`.
- `Papers.arxiv_2410_20414.SkewHomLieSubalgebra`: submodule closed under `β` and `[·, ·]`.
- `Papers.arxiv_2410_20414.SkewHomLieAlgebraHom`: linear map satisfying
  `f [x, y] = -[f x, f y]` and `f ∘ β = λ ∘ f`.
- `Papers.arxiv_2410_20414.homLie_jacobi_of_twist_eq_id`,
  `Papers.arxiv_2410_20414.exists_lieAlgebra_of_homLie_twist_eq_id`,
  `Papers.arxiv_2410_20414.SkewHomLieAlgebra.two_nsmul_bracket_eq_zero_of_twist_eq_id`,
  `Papers.arxiv_2410_20414.SkewHomLieAlgebra.twist_ne_id_of_bracket_ne_zero`,
  `Papers.arxiv_2410_20414.not_exists_skewHomLieAlgebra_twist_eq_id_of_lie_ne_zero`,
  `Papers.arxiv_2410_20414.exists_skewHomLieAlgebra_twist_eq_id`: Hom-Lie algebras with `γ = id`
  are Lie algebras, whereas skew-Hom-Lie algebras with `β = id` satisfy `2 • [x, y] = 0` (so no
  non-abelian `2`-torsion-free Lie algebra has `β = id`, with `ZMod 2` sharpness witness).
- `Papers.arxiv_2410_20414.SkewHomLieAlgebra.ofHomLieNegTwist`,
  `Papers.arxiv_2410_20414.SkewHomLieAlgebra.toHomLieNegTwist`: negating the twist switches
  between Hom-Lie algebras and skew-Hom-Lie algebras.
- `Papers.arxiv_2410_20414.SkewHomLieAlgebra.map_twistPow_even_bracket`,
  `Papers.arxiv_2410_20414.SkewHomLieAlgebra.map_twistPow_odd_bracket`, and
  `Papers.arxiv_2410_20414.SkewHomLieAlgebra.map_twistPow_two_mul_sub_one_bracket`: parity
  formulas for `β^(2k)`, `β^(2k+1)`, and `β^(2k-1)` (`k ≥ 1`).
- `Papers.arxiv_2410_20414.dotProduct_crossProduct_eq_det`,
  `Papers.arxiv_2410_20414.cross3HomLieOfDetOne`,
  `Papers.arxiv_2410_20414.cross3SkewHomLieOfDetNegOne`, and
  `Papers.arxiv_2410_20414.exists_cross3SkewHomLie_bracket_ne_zero`: the 3D cross-product
  bracket `[x, y]_1 = A (x × y)` on `Fin 3 → ℝ` for an orthogonal `3 × 3` matrix `A` is a Hom-Lie
  algebra when `det A = 1` and a skew-Hom-Lie algebra when `det A = -1`.

## Source correspondence

- `main.tex` (`arXiv:2410.20414v1`):
  - Section 2, Definition 2.1 (L276–302) & L303 — `HomLieAlgebra`, `HomLieAlgebra.IsRegular`,
    `HomLieSubalgebra`, `HomLieAlgebraHom`, `HomLieAlgebra.map_twistPow_bracket`.
  - Section 2, Definition 2.2 (L304–328) — `SkewHomLieAlgebra`, `SkewHomLieAlgebra.IsRegular`,
    `SkewHomLieSubalgebra`, `SkewHomLieAlgebraHom`.
  - Section 2, Remark 2.3 (L329–339) — `homLie_jacobi_of_twist_eq_id`,
    `exists_lieAlgebra_of_homLie_twist_eq_id`, `two_nsmul_bracket_eq_zero_of_twist_eq_id`,
    `twist_ne_id_of_bracket_ne_zero`,
    `not_exists_skewHomLieAlgebra_twist_eq_id_of_lie_ne_zero`, `ofHomLieNegTwist`,
    `toHomLieNegTwist`, `map_twistPow_even_bracket`, `map_twistPow_odd_bracket`,
    `map_twistPow_two_mul_sub_one_bracket`.
  - Section 2, Example 2.4 (L340–378) — `dotProduct_crossProduct_eq_det`,
    `dotProduct_mulVec_crossProduct`,
    `dotProduct_crossProduct_mulVec_of_mul_transpose_eq_one`,
    `mulVec_crossProduct_of_mul_transpose_eq_one`, `cross3HomLieOfDetOne`,
    `cross3SkewHomLieOfDetNegOne`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2410_20414

universe u v w

/-! ### 0. Hom-Modules and Multiplicative Hom-Lie Algebras -/

/-- A *Hom-module* over a commutative ring `R` is an `R`-module `M` equipped with an `R`-linear
twisting endomorphism `twist : M →ₗ[R] M`. -/
@[ext]
structure HomModule (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The twisting `R`-linear endomorphism `M →ₗ[R] M`. -/
  twist : M →ₗ[R] M

namespace HomModule

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The `k`-th iterate `twist^k : M →ₗ[R] M` of the twisting endomorphism. -/
def twistPow (A : HomModule R M) : ℕ → (M →ₗ[R] M)
  | 0 => LinearMap.id
  | k + 1 => A.twist.comp (A.twistPow k)

/-- The `0`-th iterate of the twisting endomorphism is `LinearMap.id`. -/
@[simp, grind =]
theorem twistPow_zero (A : HomModule R M) : A.twistPow 0 = LinearMap.id := rfl

/-- The `(k + 1)`-th iterate of the twisting endomorphism is `twist ∘ₗ twist^k`. -/
@[simp, grind =]
theorem twistPow_succ (A : HomModule R M) (k : ℕ) :
    A.twistPow (k + 1) = A.twist.comp (A.twistPow k) := rfl

/-- Pointwise evaluation of `twistPow (k + 1)`. -/
@[simp, grind =]
theorem twistPow_succ_apply (A : HomModule R M) (k : ℕ) (x : M) :
    A.twistPow (k + 1) x = A.twist (A.twistPow k x) := rfl

end HomModule

/-- A *morphism of Hom-modules* `f : (M, α) → (N, β)` is an `R`-linear map commuting with the
twisting endomorphisms: `f ∘ α = β ∘ f`. -/
@[ext]
structure HomModuleHom {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (A : HomModule R M) (B : HomModule R N) where
  /-- The underlying `R`-linear map `M →ₗ[R] N`. -/
  toLinearMap : M →ₗ[R] N
  /-- Intertwining with the twisting maps: `f (A.twist x) = B.twist (f x)`. -/
  map_twist' : ∀ x : M, toLinearMap (A.twist x) = B.twist (toLinearMap x)

/-- A (multiplicative) *Hom-Lie algebra* over a commutative ring `R` is an `R`-module `𝔞`
equipped with a twisting `R`-linear endomorphism `twist : 𝔞 →ₗ[R] 𝔞` and an alternating
`R`-bilinear bracket `bracket : 𝔞 →ₗ[R] 𝔞 →ₗ[R] 𝔞` satisfying multiplicativity
`twist (bracket x y) = bracket (twist x) (twist y)` and the Hom-Jacobi identity
`[[y, z], γ x] + [[z, x], γ y] + [[x, y], γ z] = 0`. -/
@[ext]
structure HomLieAlgebra (R : Type u) (𝔞 : Type v) [CommRing R] [AddCommGroup 𝔞] [Module R 𝔞]
    extends HomModule R 𝔞 where
  /-- The `R`-bilinear bracket `𝔞 × 𝔞 → 𝔞`. -/
  bracket : 𝔞 →ₗ[R] 𝔞 →ₗ[R] 𝔞
  /-- Alternativity: `[x, x] = 0`. -/
  bracket_self' : ∀ x : 𝔞, bracket x x = 0
  /-- Multiplicativity: `γ [x, y] = [γ x, γ y]`. -/
  map_bracket' : ∀ x y : 𝔞, twist (bracket x y) = bracket (twist x) (twist y)
  /-- The Hom-Jacobi identity `[[y, z], γ x] + [[z, x], γ y] + [[x, y], γ z] = 0`. -/
  hom_jacobi' : ∀ x y z : 𝔞,
    bracket (bracket y z) (twist x) + bracket (bracket z x) (twist y) +
      bracket (bracket x y) (twist z) = 0

namespace HomLieAlgebra

variable {R : Type u} [CommRing R] {𝔞 : Type v} [AddCommGroup 𝔞] [Module R 𝔞]

/-- Alternativity `[x, x] = 0` of the Hom-Lie bracket. -/
@[simp, grind =]
theorem bracket_self (A : HomLieAlgebra R 𝔞) (x : 𝔞) : A.bracket x x = 0 :=
  A.bracket_self' x

/-- Skew-symmetry `[x, y] = -[y, x]` of the Hom-Lie bracket. -/
theorem bracket_skew (A : HomLieAlgebra R 𝔞) (x y : 𝔞) : A.bracket x y = -A.bracket y x := by
  have h := A.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, A.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Multiplicativity `γ [x, y] = [γ x, γ y]`. -/
@[simp, grind =]
theorem map_bracket (A : HomLieAlgebra R 𝔞) (x y : 𝔞) :
    A.twist (A.bracket x y) = A.bracket (A.twist x) (A.twist y) :=
  A.map_bracket' x y

/-- The Hom-Jacobi identity `[[y, z], γ x] + [[z, x], γ y] + [[x, y], γ z] = 0`. -/
theorem hom_jacobi (A : HomLieAlgebra R 𝔞) (x y z : 𝔞) :
    A.bracket (A.bracket y z) (A.twist x) + A.bracket (A.bracket z x) (A.twist y) +
      A.bracket (A.bracket x y) (A.twist z) = 0 :=
  A.hom_jacobi' x y z

/-- A Hom-Lie algebra `A` is *regular* if its twisting map `A.twist` is bijective. -/
class IsRegular (A : HomLieAlgebra R 𝔞) : Prop where
  /-- Bijectivity of the twisting endomorphism. -/
  bijective_twist : Function.Bijective A.twist

/-- Iterates of the twisting map of a multiplicative Hom-Lie algebra preserve the bracket:
`γ^k [x, y] = [γ^k x, γ^k y]` for every `k : ℕ`. -/
@[simp, grind =]
theorem map_twistPow_bracket (A : HomLieAlgebra R 𝔞) (k : ℕ) (x y : 𝔞) :
    A.twistPow k (A.bracket x y) = A.bracket (A.twistPow k x) (A.twistPow k y) := by
  induction k with
  | zero => simp
  | succ n ih =>
    simp only [HomModule.twistPow_succ_apply, ih, A.map_bracket]

end HomLieAlgebra

/-- A *Hom-Lie subalgebra* of `(𝔞, [·, ·], γ)` is an `R`-submodule `𝔟 ≤ 𝔞` closed under `γ`
and under `[·, ·]`. -/
structure HomLieSubalgebra {R : Type u} [CommRing R] {𝔞 : Type v} [AddCommGroup 𝔞] [Module R 𝔞]
    (A : HomLieAlgebra R 𝔞) extends Submodule R 𝔞 where
  /-- Closure under the twisting endomorphism: `γ(𝔟) ⊆ 𝔟`. -/
  twist_mem' : ∀ {x : 𝔞}, x ∈ carrier → A.twist x ∈ carrier
  /-- Closure under the bracket: `x, y ∈ 𝔟 → [x, y] ∈ 𝔟`. -/
  bracket_mem' : ∀ {x y : 𝔞}, x ∈ carrier → y ∈ carrier → A.bracket x y ∈ carrier

/-- A *morphism of Hom-Lie algebras* `ψ : (𝔞, [·, ·]_𝔞, γ) → (𝔟, [·, ·]_𝔟, δ)` is an
`R`-linear map `ψ : 𝔞 →ₗ[R] 𝔟` satisfying `ψ ([x, y]_𝔞) = [ψ x, ψ y]_𝔟` and
`ψ ∘ γ = δ ∘ ψ`. -/
@[ext]
structure HomLieAlgebraHom {R : Type u} [CommRing R]
    {𝔞 : Type v} [AddCommGroup 𝔞] [Module R 𝔞]
    {𝔟 : Type w} [AddCommGroup 𝔟] [Module R 𝔟]
    (A : HomLieAlgebra R 𝔞) (B : HomLieAlgebra R 𝔟) extends
    HomModuleHom A.toHomModule B.toHomModule where
  /-- Preservation of the bracket: `ψ [x, y]_𝔞 = [ψ x, ψ y]_𝔟`. -/
  map_bracket' : ∀ x y : 𝔞,
    toLinearMap (A.bracket x y) = B.bracket (toLinearMap x) (toLinearMap y)

/-! ### 1. Skew-Hom-Lie Algebras -/

/-- A *skew-Hom-Lie algebra* over a commutative ring `R` is an `R`-module `𝔤` equipped with a
twisting `R`-linear endomorphism `twist : 𝔤 →ₗ[R] 𝔤` and an alternating `R`-bilinear bracket
`bracket : 𝔤 →ₗ[R] 𝔤 →ₗ[R] 𝔤` satisfying skew-multiplicativity
`twist (bracket x y) = -bracket (twist x) (twist y)` and the Hom-Jacobi identity
`[[y, z], β x] + [[z, x], β y] + [[x, y], β z] = 0`. -/
@[ext]
structure SkewHomLieAlgebra (R : Type u) (𝔤 : Type v) [CommRing R] [AddCommGroup 𝔤] [Module R 𝔤]
    extends HomModule R 𝔤 where
  /-- The `R`-bilinear bracket `𝔤 × 𝔤 → 𝔤`. -/
  bracket : 𝔤 →ₗ[R] 𝔤 →ₗ[R] 𝔤
  /-- Alternativity: `[x, x] = 0`. -/
  bracket_self' : ∀ x : 𝔤, bracket x x = 0
  /-- Skew-multiplicativity: `β [x, y] = -[β x, β y]`. -/
  map_bracket' : ∀ x y : 𝔤, twist (bracket x y) = -bracket (twist x) (twist y)
  /-- The Hom-Jacobi identity `[[y, z], β x] + [[z, x], β y] + [[x, y], β z] = 0`. -/
  hom_jacobi' : ∀ x y z : 𝔤,
    bracket (bracket y z) (twist x) + bracket (bracket z x) (twist y) +
      bracket (bracket x y) (twist z) = 0

namespace SkewHomLieAlgebra

variable {R : Type u} [CommRing R]
variable {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]

/-- Alternativity `[x, x] = 0` of the skew-Hom-Lie bracket. -/
@[simp, grind =]
theorem bracket_self (A : SkewHomLieAlgebra R 𝔤) (x : 𝔤) : A.bracket x x = 0 :=
  A.bracket_self' x

/-- Skew-symmetry `[x, y] = -[y, x]` of the skew-Hom-Lie bracket. -/
theorem bracket_skew (A : SkewHomLieAlgebra R 𝔤) (x y : 𝔤) : A.bracket x y = -A.bracket y x := by
  have h := A.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, A.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Anticommutativity `[x, y] + [y, x] = 0` of the skew-Hom-Lie bracket. -/
theorem bracket_add_symm (A : SkewHomLieAlgebra R 𝔤) (x y : 𝔤) :
    A.bracket x y + A.bracket y x = 0 := by
  rw [A.bracket_skew x y, neg_add_cancel]

/-- Skew-multiplicativity `β [x, y] = -[β x, β y]`. -/
@[simp, grind =]
theorem map_bracket (A : SkewHomLieAlgebra R 𝔤) (x y : 𝔤) :
    A.twist (A.bracket x y) = -A.bracket (A.twist x) (A.twist y) :=
  A.map_bracket' x y

/-- The Hom-Jacobi identity `[[y, z], β x] + [[z, x], β y] + [[x, y], β z] = 0`. -/
theorem hom_jacobi (A : SkewHomLieAlgebra R 𝔤) (x y z : 𝔤) :
    A.bracket (A.bracket y z) (A.twist x) + A.bracket (A.bracket z x) (A.twist y) +
      A.bracket (A.bracket x y) (A.twist z) = 0 :=
  A.hom_jacobi' x y z

/-- View the bracket of a skew-Hom-Lie algebra as a `2`-variable alternating map. -/
def toAlternatingMap (A : SkewHomLieAlgebra R 𝔤) : 𝔤 [⋀^Fin 2]→ₗ[R] 𝔤 where
  toFun v := A.bracket (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; rw [hv, A.bracket_self]
    · dsimp at hv; rw [hv, A.bracket_self]
    · exact absurd rfl hij

/-- Evaluation of `toAlternatingMap` on `![x, y]`. -/
@[simp, grind =]
theorem toAlternatingMap_apply (A : SkewHomLieAlgebra R 𝔤) (x y : 𝔤) :
    A.toAlternatingMap ![x, y] = A.bracket x y := rfl

variable (R 𝔤) in
/-- The abelian (zero-bracket) skew-Hom-Lie algebra on `𝔤` with identity twist. -/
def zero : SkewHomLieAlgebra R 𝔤 where
  twist := LinearMap.id
  bracket := 0
  bracket_self' _ := rfl
  map_bracket' _ _ := by simp
  hom_jacobi' _ _ _ := by simp

/-- Evaluation of the twist map on `SkewHomLieAlgebra.zero`. -/
@[simp, grind =]
theorem zero_twist (x : 𝔤) : (SkewHomLieAlgebra.zero R 𝔤).twist x = x := rfl

/-- Evaluation of the bracket on `SkewHomLieAlgebra.zero`. -/
@[simp, grind =]
theorem zero_bracket_apply (x y : 𝔤) : (SkewHomLieAlgebra.zero R 𝔤).bracket x y = 0 := rfl

/-- Inhabited instance on `SkewHomLieAlgebra R 𝔤`. -/
instance instInhabited : Inhabited (SkewHomLieAlgebra R 𝔤) := ⟨SkewHomLieAlgebra.zero R 𝔤⟩

/-- A skew-Hom-Lie algebra `A` is *regular* if its twisting map `A.twist` is bijective. -/
class IsRegular (A : SkewHomLieAlgebra R 𝔤) : Prop where
  /-- Bijectivity of the twisting endomorphism. -/
  bijective_twist : Function.Bijective A.twist

/-- Characterization of `SkewHomLieAlgebra.IsRegular` via `Function.Bijective A.twist`. -/
@[simp, grind =]
theorem isRegular_iff (A : SkewHomLieAlgebra R 𝔤) :
    A.IsRegular ↔ Function.Bijective A.twist :=
  ⟨fun h ↦ h.bijective_twist, fun h ↦ ⟨h⟩⟩

/-- Bundle the twisting endomorphism of a regular skew-Hom-Lie algebra as a linear equivalence. -/
noncomputable def IsRegular.twistEquiv (A : SkewHomLieAlgebra R 𝔤) [A.IsRegular] : 𝔤 ≃ₗ[R] 𝔤 :=
  LinearEquiv.ofBijective A.twist IsRegular.bijective_twist

/-- Evaluation of `IsRegular.twistEquiv` matches `A.twist`. -/
@[simp, grind =]
theorem IsRegular.twistEquiv_apply (A : SkewHomLieAlgebra R 𝔤) [A.IsRegular] (x : 𝔤) :
    IsRegular.twistEquiv A x = A.twist x := rfl

end SkewHomLieAlgebra

/-! ### 2. Skew-Hom-Lie Subalgebras and Morphisms -/

/-- A *skew-Hom-Lie subalgebra* of `(𝔤, [·, ·], β)` is an `R`-submodule `𝔥 ≤ 𝔤` closed under `β`
and under `[·, ·]`. -/
structure SkewHomLieSubalgebra {R : Type u} [CommRing R] {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]
    (A : SkewHomLieAlgebra R 𝔤) extends Submodule R 𝔤 where
  /-- Closure under the twisting endomorphism: `β(𝔥) ⊆ 𝔥`. -/
  twist_mem' : ∀ {x : 𝔤}, x ∈ carrier → A.twist x ∈ carrier
  /-- Closure under the bracket: `x, y ∈ 𝔥 → [x, y] ∈ 𝔥`. -/
  bracket_mem' : ∀ {x y : 𝔤}, x ∈ carrier → y ∈ carrier → A.bracket x y ∈ carrier

namespace SkewHomLieSubalgebra

variable {R : Type u} [CommRing R] {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]
variable {A : SkewHomLieAlgebra R 𝔤}

/-- `SetLike` instance on `SkewHomLieSubalgebra A`. -/
instance instSetLike : SetLike (SkewHomLieSubalgebra A) 𝔤 where
  coe 𝔥 := 𝔥.carrier
  coe_injective 𝔥₁ 𝔥₂ h := by
    rcases 𝔥₁ with ⟨⟨⟩, _, _⟩
    rcases 𝔥₂ with ⟨⟨⟩, _, _⟩
    congr
    exact SetLike.coe_injective h

/-- `AddSubmonoidClass` instance on `SkewHomLieSubalgebra A`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (SkewHomLieSubalgebra A) 𝔤 where
  zero_mem 𝔥 := 𝔥.zero_mem'
  add_mem {𝔥} := 𝔥.add_mem'

/-- `SMulMemClass` instance on `SkewHomLieSubalgebra A`. -/
instance instSMulMemClass : SMulMemClass (SkewHomLieSubalgebra A) R 𝔤 where
  smul_mem {𝔥} := 𝔥.smul_mem'

/-- Coercion from a `SkewHomLieSubalgebra` to its underlying `Submodule`. -/
instance instCoeOutSubmodule : CoeOut (SkewHomLieSubalgebra A) (Submodule R 𝔤) :=
  ⟨SkewHomLieSubalgebra.toSubmodule⟩

/-- Extensionality for `SkewHomLieSubalgebra`. -/
@[ext]
theorem ext {𝔥₁ 𝔥₂ : SkewHomLieSubalgebra A} (h : ∀ x : 𝔤, x ∈ 𝔥₁ ↔ x ∈ 𝔥₂) : 𝔥₁ = 𝔥₂ :=
  SetLike.ext h

/-- A skew-Hom-Lie subalgebra is closed under `A.twist`. -/
theorem twist_mem (𝔥 : SkewHomLieSubalgebra A) {x : 𝔤} (hx : x ∈ 𝔥) : A.twist x ∈ 𝔥 :=
  𝔥.twist_mem' hx

/-- A skew-Hom-Lie subalgebra is closed under `A.bracket`. -/
theorem bracket_mem (𝔥 : SkewHomLieSubalgebra A) {x y : 𝔤} (hx : x ∈ 𝔥) (hy : y ∈ 𝔥) :
    A.bracket x y ∈ 𝔥 :=
  𝔥.bracket_mem' hx hy

/-- Restrict the skew-Hom-Lie algebra structure of `A` to a skew-Hom-Lie subalgebra `𝔥`. -/
def toSkewHomLieAlgebra (𝔥 : SkewHomLieSubalgebra A) : SkewHomLieAlgebra R 𝔥.toSubmodule where
  twist :=
    { toFun := fun x ↦ ⟨A.twist x.1, 𝔥.twist_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add A.twist x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul A.twist r x.1) }
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨A.bracket x.1 y.1, 𝔥.bracket_mem x.2 y.2⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (A.bracket x.1) y₁.1 y₂.1)
          map_smul' := fun r y ↦ Subtype.ext (map_smul (A.bracket x.1) r y.1) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp)
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ Subtype.ext (by simp) }
  bracket_self' x := Subtype.ext (A.bracket_self x.1)
  map_bracket' x y := Subtype.ext (A.map_bracket x.1 y.1)
  hom_jacobi' x y z := Subtype.ext (A.hom_jacobi x.1 y.1 z.1)

/-- The top skew-Hom-Lie subalgebra `⊤`. -/
instance instTop : Top (SkewHomLieSubalgebra A) where
  top :=
    { (⊤ : Submodule R 𝔤) with
      twist_mem' := fun _ ↦ trivial
      bracket_mem' := fun _ _ ↦ trivial }

/-- The bottom skew-Hom-Lie subalgebra `⊥`. -/
instance instBot : Bot (SkewHomLieSubalgebra A) where
  bot :=
    { (⊥ : Submodule R 𝔤) with
      twist_mem' := fun {x} hx ↦ by
        have hx0 : x = 0 := hx
        subst hx0
        simp
      bracket_mem' := fun {x _} hx _ ↦ by
        have hx0 : x = 0 := hx
        subst hx0
        simp }

/-- Inhabited instance on `SkewHomLieSubalgebra A`. -/
instance instInhabited : Inhabited (SkewHomLieSubalgebra A) := ⟨⊤⟩

end SkewHomLieSubalgebra

/-- A *morphism of skew-Hom-Lie algebras* `f : (𝔤, [·, ·]_𝔤, β) → (𝔥, [·, ·]_𝔥, λ)` is an
`R`-linear map `f : 𝔤 →ₗ[R] 𝔥` satisfying `f ([x, y]_𝔤) = -[f x, f y]_𝔥` and
`f ∘ β = λ ∘ f`. -/
@[ext]
structure SkewHomLieAlgebraHom {R : Type u} [CommRing R]
    {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]
    {𝔥 : Type w} [AddCommGroup 𝔥] [Module R 𝔥]
    (A : SkewHomLieAlgebra R 𝔤) (B : SkewHomLieAlgebra R 𝔥) extends
    HomModuleHom A.toHomModule B.toHomModule where
  /-- Skew-preservation of the bracket: `f [x, y]_𝔤 = -[f x, f y]_𝔥`. -/
  map_bracket' : ∀ x y : 𝔤,
    toLinearMap (A.bracket x y) = -B.bracket (toLinearMap x) (toLinearMap y)

namespace SkewHomLieAlgebraHom

variable {R : Type u} [CommRing R]
variable {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]
variable {𝔥 : Type w} [AddCommGroup 𝔥] [Module R 𝔥]
variable {A : SkewHomLieAlgebra R 𝔤} {B : SkewHomLieAlgebra R 𝔥}

/-- Coercion of a skew-Hom-Lie morphism to a function `𝔤 → 𝔥`. -/
instance : FunLike (SkewHomLieAlgebraHom A B) 𝔤 𝔥 where
  coe f := f.toLinearMap
  coe_injective f₁ f₂ h := by
    cases f₁; cases f₂
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- A skew-Hom-Lie morphism preserves addition. -/
@[simp]
theorem map_add (f : SkewHomLieAlgebraHom A B) (x y : 𝔤) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

/-- A skew-Hom-Lie morphism preserves zero. -/
@[simp]
theorem map_zero (f : SkewHomLieAlgebraHom A B) : f 0 = 0 := f.toLinearMap.map_zero

/-- A skew-Hom-Lie morphism preserves negation. -/
@[simp]
theorem map_neg (f : SkewHomLieAlgebraHom A B) (x : 𝔤) : f (-x) = -f x := f.toLinearMap.map_neg x

/-- A skew-Hom-Lie morphism preserves subtraction. -/
@[simp]
theorem map_sub (f : SkewHomLieAlgebraHom A B) (x y : 𝔤) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

/-- A skew-Hom-Lie morphism preserves scalar multiplication. -/
@[simp]
theorem map_smul (f : SkewHomLieAlgebraHom A B) (r : R) (x : 𝔤) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- A skew-Hom-Lie morphism commutes with twisting maps: `f (β x) = λ (f x)`. -/
@[simp, grind =]
theorem map_twist (f : SkewHomLieAlgebraHom A B) (x : 𝔤) : f (A.twist x) = B.twist (f x) :=
  f.map_twist' x

/-- Composition form of `map_twist`: `f ∘ β = λ ∘ f`. -/
theorem comp_twist (f : SkewHomLieAlgebraHom A B) :
    f.toLinearMap.comp A.twist = B.twist.comp f.toLinearMap :=
  LinearMap.ext fun x ↦ f.map_twist x

/-- A skew-Hom-Lie morphism satisfies `f [x, y]_𝔤 = -[f x, f y]_𝔥`. -/
@[simp, grind =]
theorem map_bracket (f : SkewHomLieAlgebraHom A B) (x y : 𝔤) :
    f (A.bracket x y) = -B.bracket (f x) (f y) :=
  f.map_bracket' x y

end SkewHomLieAlgebraHom

/-! ### 3. Properties of Skew-Hom-Lie Algebras -/

section HomLieIdentityTwist

variable {R : Type u} [CommRing R] {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]

/-- Any multiplicative Hom-Lie algebra `(𝔞, [·, ·], γ)` whose twisting map is `LinearMap.id`
satisfies the ordinary Jacobi identity `[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`. -/
theorem homLie_jacobi_of_twist_eq_id (𝔞 : HomLieAlgebra R 𝔤) (hid : 𝔞.twist = LinearMap.id)
    (x y z : 𝔤) :
    𝔞.bracket x (𝔞.bracket y z) + 𝔞.bracket y (𝔞.bracket z x) +
      𝔞.bracket z (𝔞.bracket x y) = 0 := by
  have hj := 𝔞.hom_jacobi x y z
  rw [hid] at hj
  simp only [LinearMap.id_coe, id_eq] at hj
  rw [𝔞.bracket_skew x (𝔞.bracket y z), 𝔞.bracket_skew y (𝔞.bracket z x),
    𝔞.bracket_skew z (𝔞.bracket x y), ← neg_add, ← neg_add, neg_eq_zero]
  exact hj

/-- Any multiplicative Hom-Lie algebra `(𝔞, [·, ·], γ)` with `γ = id` equips its underlying
module `𝔤` with an `R`-Lie algebra structure whose Lie bracket is `𝔞.bracket`. -/
theorem exists_lieAlgebra_of_homLie_twist_eq_id (𝔞 : HomLieAlgebra R 𝔤)
    (hid : 𝔞.twist = LinearMap.id) :
    ∃ (hR : LieRing 𝔤), ∃ (_ : @LieAlgebra R 𝔤 _ hR),
      ∀ x y : 𝔤, hR.bracket x y = 𝔞.bracket x y := by
  let hR : LieRing 𝔤 :=
    { bracket := fun x y ↦ 𝔞.bracket x y
      add_lie := fun x y z ↦ by simp
      lie_add := fun x y z ↦ by simp
      lie_self := 𝔞.bracket_self
      leibniz_lie := fun x y z ↦ by
        have hj := homLie_jacobi_of_twist_eq_id 𝔞 hid x y z
        change 𝔞.bracket x (𝔞.bracket y z) =
          𝔞.bracket (𝔞.bracket x y) z + 𝔞.bracket y (𝔞.bracket x z)
        rw [𝔞.bracket_skew (𝔞.bracket x y) z, 𝔞.bracket_skew x z, map_neg]
        calc 𝔞.bracket x (𝔞.bracket y z)
            = (𝔞.bracket x (𝔞.bracket y z) + 𝔞.bracket y (𝔞.bracket z x) +
                𝔞.bracket z (𝔞.bracket x y)) -
              (𝔞.bracket y (𝔞.bracket z x) + 𝔞.bracket z (𝔞.bracket x y)) := by abel
          _ = 0 - (𝔞.bracket y (𝔞.bracket z x) + 𝔞.bracket z (𝔞.bracket x y)) := by rw [hj]
          _ = -𝔞.bracket z (𝔞.bracket x y) + -𝔞.bracket y (𝔞.bracket z x) := by abel }
  refine ⟨hR, ?_, fun _ _ ↦ rfl⟩
  exact @LieAlgebra.mk R 𝔤 _ hR _ (fun r x y ↦ map_smul (𝔞.bracket x) r y)

end HomLieIdentityTwist

namespace SkewHomLieAlgebra

section Properties

variable {R : Type u} [CommRing R] {𝔤 : Type v} [AddCommGroup 𝔤] [Module R 𝔤]

/-- If a skew-Hom-Lie algebra `(𝔤, [·, ·], β)` has `β = id`, then `2 • [x, y] = 0` for all
`x, y ∈ 𝔤`. Over a `2`-torsion-free module such as a real vector space, `[x, y] = 0`, so no
non-abelian Lie algebra is a skew-Hom-Lie algebra with identity twist. -/
theorem two_nsmul_bracket_eq_zero_of_twist_eq_id (A : SkewHomLieAlgebra R 𝔤)
    (hid : A.twist = LinearMap.id) (x y : 𝔤) : 2 • A.bracket x y = 0 := by
  have h := A.map_bracket x y
  rw [hid] at h
  simp only [LinearMap.id_coe, id_eq] at h
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr h

/-- Over a `2`-torsion-free module, if a skew-Hom-Lie algebra has a nonzero bracket `[x, y] ≠ 0`,
then its twisting map satisfies `β ≠ id`. -/
theorem twist_ne_id_of_bracket_ne_zero [IsAddTorsionFree 𝔤] (A : SkewHomLieAlgebra R 𝔤)
    {x y : 𝔤} (hxy : A.bracket x y ≠ 0) : A.twist ≠ LinearMap.id := by
  intro hid
  have h2 := A.two_nsmul_bracket_eq_zero_of_twist_eq_id hid x y
  have h0 : A.bracket x y = 0 := (nsmul_eq_zero_iff.mp h2).resolve_right (by norm_num)
  exact hxy h0

/-- Negating the twisting map of a multiplicative Hom-Lie algebra `(𝔞, [·, ·], γ)` yields a
skew-Hom-Lie algebra `(𝔞, [·, ·], -γ)`. -/
def ofHomLieNegTwist (𝔞 : HomLieAlgebra R 𝔤) : SkewHomLieAlgebra R 𝔤 where
  twist := -𝔞.twist
  bracket := 𝔞.bracket
  bracket_self' := 𝔞.bracket_self'
  map_bracket' x y := by
    simp only [LinearMap.neg_apply, 𝔞.map_bracket, map_neg, neg_neg]
  hom_jacobi' x y z := by
    simp only [LinearMap.neg_apply, map_neg, ← neg_add, 𝔞.hom_jacobi, neg_zero]

/-- The twisting map of `ofHomLieNegTwist 𝔞` is `-𝔞.twist`. -/
@[simp, grind =]
theorem ofHomLieNegTwist_twist (𝔞 : HomLieAlgebra R 𝔤) :
    (ofHomLieNegTwist 𝔞).twist = -𝔞.twist := rfl

/-- The bracket of `ofHomLieNegTwist 𝔞` is `𝔞.bracket`. -/
@[simp, grind =]
theorem ofHomLieNegTwist_bracket (𝔞 : HomLieAlgebra R 𝔤) :
    (ofHomLieNegTwist 𝔞).bracket = 𝔞.bracket := rfl

/-- Negating the twisting map of a skew-Hom-Lie algebra `(𝔤, [·, ·], β)` yields a multiplicative
Hom-Lie algebra `(𝔤, [·, ·], -β)`. -/
def toHomLieNegTwist (A : SkewHomLieAlgebra R 𝔤) : HomLieAlgebra R 𝔤 where
  twist := -A.twist
  bracket := A.bracket
  bracket_self' := A.bracket_self'
  map_bracket' x y := by
    simp only [LinearMap.neg_apply, A.map_bracket, map_neg, neg_neg]
  hom_jacobi' x y z := by
    simp only [LinearMap.neg_apply, map_neg, ← neg_add, A.hom_jacobi, neg_zero]

/-- The twisting map of `toHomLieNegTwist A` is `-A.twist`. -/
@[simp, grind =]
theorem toHomLieNegTwist_twist (A : SkewHomLieAlgebra R 𝔤) :
    (toHomLieNegTwist A).twist = -A.twist := rfl

/-- The bracket of `toHomLieNegTwist A` is `A.bracket`. -/
@[simp, grind =]
theorem toHomLieNegTwist_bracket (A : SkewHomLieAlgebra R 𝔤) :
    (toHomLieNegTwist A).bracket = A.bracket := rfl

/-- Even iterates of the twisting map of a skew-Hom-Lie algebra preserve the bracket:
`β^(2k) [x, y] = [β^(2k) x, β^(2k) y]` for every `k : ℕ`. -/
@[simp, grind =]
theorem map_twistPow_even_bracket (A : SkewHomLieAlgebra R 𝔤) (k : ℕ) (x y : 𝔤) :
    A.twistPow (2 * k) (A.bracket x y) =
      A.bracket (A.twistPow (2 * k) x) (A.twistPow (2 * k) y) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h1]
    simp only [HomModule.twistPow_succ_apply, ih, A.map_bracket, map_neg, neg_neg]

/-- Odd iterates `2k + 1` of the twisting map of a skew-Hom-Lie algebra skew-preserve the bracket:
`β^(2k + 1) [x, y] = -[β^(2k + 1) x, β^(2k + 1) y]` for every `k : ℕ`. -/
theorem map_twistPow_odd_bracket (A : SkewHomLieAlgebra R 𝔤) (k : ℕ) (x y : 𝔤) :
    A.twistPow (2 * k + 1) (A.bracket x y) =
      -A.bracket (A.twistPow (2 * k + 1) x) (A.twistPow (2 * k + 1) y) := by
  simp only [HomModule.twistPow_succ_apply, A.map_twistPow_even_bracket, A.map_bracket]

/-- Odd iterates `2k - 1` (`1 ≤ k`) of the twisting map of a skew-Hom-Lie algebra skew-preserve
the bracket: `β^(2k - 1) [x, y] = -[β^(2k - 1) x, β^(2k - 1) y]`. -/
theorem map_twistPow_two_mul_sub_one_bracket (A : SkewHomLieAlgebra R 𝔤) {k : ℕ} (hk : 1 ≤ k)
    (x y : 𝔤) :
    A.twistPow (2 * k - 1) (A.bracket x y) =
      -A.bracket (A.twistPow (2 * k - 1) x) (A.twistPow (2 * k - 1) y) := by
  have hk' : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hk', A.map_twistPow_odd_bracket]

end Properties

end SkewHomLieAlgebra

/-- Over a `2`-torsion-free `R`-Lie algebra `L` with a nonzero Lie bracket `⁅x, y⁆ ≠ 0`, no
skew-Hom-Lie algebra structure on `L` has bracket `⁅·, ·⁆` and identity twisting map. -/
theorem not_exists_skewHomLieAlgebra_twist_eq_id_of_lie_ne_zero {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [LieAlgebra R L] [IsAddTorsionFree L]
    {x y : L} (hxy : ⁅x, y⁆ ≠ 0) :
    ¬ ∃ A : SkewHomLieAlgebra R L,
      A.twist = LinearMap.id ∧ ∀ u v : L, A.bracket u v = ⁅u, v⁆ := by
  rintro ⟨A, hid, hbr⟩
  exact A.twist_ne_id_of_bracket_ne_zero (by rwa [hbr]) hid

private def zmod2Bracket :
    (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x :=
    { toFun y := ![0, 0, x 0 * y 1 - x 1 * y 0]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp; ring
      map_smul' c y := by ext i; fin_cases i <;> simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring

/-- Sharpness of `[IsAddTorsionFree 𝔤]` in `SkewHomLieAlgebra.twist_ne_id_of_bracket_ne_zero`:
over `ZMod 2`, there exists a skew-Hom-Lie algebra with nonzero bracket and identity twist. -/
theorem exists_skewHomLieAlgebra_twist_eq_id :
    ∃ 𝔤 : SkewHomLieAlgebra (ZMod 2) (Fin 3 → ZMod 2),
      𝔤.twist = LinearMap.id ∧ 𝔤.bracket ≠ 0 := by
  refine ⟨
    { twist := LinearMap.id
      bracket := zmod2Bracket
      bracket_self' x := by ext i; fin_cases i <;> simp [zmod2Bracket]; ring
      map_bracket' x y := by
        have h2 : (2 : ZMod 2) = 0 := rfl
        ext i
        fin_cases i <;> simp [zmod2Bracket]
        linear_combination (x 0 * y 1 - x 1 * y 0) * h2
      hom_jacobi' x y z := by ext i; fin_cases i <;> simp [zmod2Bracket] },
    rfl, ?_⟩
  intro h
  have h01 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0, 0]) ![0, 1, 0]) 2
  simp [zmod2Bracket] at h01

/-! ### 4. Orthogonal Twists of the 3D Cross Product on `ℝ³` -/

section CrossProduct3D

/-- Determinant characterization of the 3D cross product:
`⟨x ⨯₃ y, z⟩ = det [xᵀ, yᵀ, zᵀ]`. -/
theorem dotProduct_crossProduct_eq_det {R : Type u} [CommRing R]
    (x y z : Fin 3 → R) :
    (x ⨯₃ y) ⬝ᵥ z = Matrix.det (Matrix.of ![x, y, z]) := by
  simp only [dotProduct, cross_apply, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three]
  simp
  ring

/-- Adjointness of `mulVec` for the Euclidean dot product on `Fin 3 → R`:
`⟨A *ᵥ (x ⨯₃ y), z⟩ = ⟨x ⨯₃ y, Aᵀ *ᵥ z⟩`. -/
theorem dotProduct_mulVec_crossProduct {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (x y z : Fin 3 → R) :
    (A *ᵥ (x ⨯₃ y)) ⬝ᵥ z = (x ⨯₃ y) ⬝ᵥ (Aᵀ *ᵥ z) := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- For any `3 × 3` matrix `A` over a commutative ring `R` satisfying `A * Aᵀ = 1` and all
`x, y : Fin 3 → R`, `A *ᵥ (x ⨯₃ y) = A.det • ((A *ᵥ x) ⨯₃ (A *ᵥ y))`. -/
theorem mulVec_crossProduct_of_mul_transpose_eq_one {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (hA : A * Aᵀ = 1) (x y : Fin 3 → R) :
    A *ᵥ (x ⨯₃ y) = A.det • ((A *ᵥ x) ⨯₃ (A *ᵥ y)) := by
  let adjT : Matrix (Fin 3) (Fin 3) R :=
    ![![A 1 1 * A 2 2 - A 1 2 * A 2 1,
        A 1 2 * A 2 0 - A 1 0 * A 2 2,
        A 1 0 * A 2 1 - A 1 1 * A 2 0],
      ![A 0 2 * A 2 1 - A 0 1 * A 2 2,
        A 0 0 * A 2 2 - A 0 2 * A 2 0,
        A 0 1 * A 2 0 - A 0 0 * A 2 1],
      ![A 0 1 * A 1 2 - A 0 2 * A 1 1,
        A 0 2 * A 1 0 - A 0 0 * A 1 2,
        A 0 0 * A 1 1 - A 0 1 * A 1 0]]
  have hadj_cross : (A *ᵥ x) ⨯₃ (A *ᵥ y) = adjT *ᵥ (x ⨯₃ y) := by
    refine funext fun i ↦ ?_
    fin_cases i <;>
      · simp only [mulVec, dotProduct, cross_apply, Fin.sum_univ_three]
        dsimp only [adjT]
        simp
        ring
  have hadj_mul : adjT * Aᵀ = A.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.det_fin_three, Fin.sum_univ_three, smul_eq_mul]
        dsimp only [adjT]
        simp
        ring
  have hAt : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  have hadjT : adjT = A.det • A := by
    have h := congrArg (· * A) hadj_mul
    simpa [Matrix.mul_assoc, hAt] using h
  have hdet2 : A.det * A.det = 1 := by
    have h := congrArg Matrix.det hA
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  rw [hadj_cross, hadjT, Matrix.smul_mulVec, smul_smul, hdet2, one_smul]

/-- Inner-product form of orthogonal equivariance of the 3D cross product: when `A * Aᵀ = 1`,
`⟨(A *ᵥ x) ⨯₃ (A *ᵥ y), z⟩ = det A * ⟨A *ᵥ (x ⨯₃ y), z⟩`. -/
theorem dotProduct_crossProduct_mulVec_of_mul_transpose_eq_one {R : Type u} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (hA : A * Aᵀ = 1) (x y z : Fin 3 → R) :
    ((A *ᵥ x) ⨯₃ (A *ᵥ y)) ⬝ᵥ z = A.det * ((A *ᵥ (x ⨯₃ y)) ⬝ᵥ z) := by
  have hdet2 : A.det * A.det = 1 := by
    have h := congrArg Matrix.det hA
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  rw [mulVec_crossProduct_of_mul_transpose_eq_one A hA x y, smul_dotProduct, smul_eq_mul,
    ← mul_assoc, hdet2, one_mul]

/-- Left multiplication by a `3 × 3` real matrix `A` as an `ℝ`-linear self-map on `Fin 3 → ℝ`. -/
def mulVecLinear3 (A : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := A.mulVec
  map_add' := Matrix.mulVec_add A
  map_smul' r x := Matrix.mulVec_smul A r x

/-- Evaluation of `mulVecLinear3 A`. -/
@[simp, grind =]
theorem mulVecLinear3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    mulVecLinear3 A x = A *ᵥ x := rfl

/-- The twisted 3D cross-product bracket `[x, y]_1 = A *ᵥ (x ⨯₃ y)` as an `ℝ`-bilinear map on
`Fin 3 → ℝ`. -/
def cross3Bracket (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := (mulVecLinear3 A).comp (crossProduct x)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [Matrix.mulVec_add]
  map_smul' r x := LinearMap.ext fun y ↦ by simp

/-- Evaluation of `cross3Bracket A`. -/
@[simp, grind =]
theorem cross3Bracket_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    cross3Bracket A x y = A *ᵥ (x ⨯₃ y) := rfl

/-- For any orthogonal `3 × 3` real matrix `A` (`A * Aᵀ = 1`) with `det A = 1`, `(ℝ³, [·, ·]_1, A)`
with `[x, y]_1 = A *ᵥ (x ⨯₃ y)` is a multiplicative Hom-Lie algebra. -/
def cross3HomLieOfDetOne (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1) (hdet : A.det = 1) :
    HomLieAlgebra ℝ (Fin 3 → ℝ) where
  twist := mulVecLinear3 A
  bracket := cross3Bracket A
  bracket_self' x := by simp [cross_self]
  map_bracket' x y := by
    simp only [cross3Bracket_apply, mulVecLinear3_apply]
    have h := mulVec_crossProduct_of_mul_transpose_eq_one A hA x y
    rw [hdet, one_smul] at h
    exact congrArg (A *ᵥ ·) h
  hom_jacobi' x y z := by
    have hmul : ∀ u v : Fin 3 → ℝ, A *ᵥ (u ⨯₃ v) = (A *ᵥ u) ⨯₃ (A *ᵥ v) := fun u v ↦ by
      have h := mulVec_crossProduct_of_mul_transpose_eq_one A hA u v
      rwa [hdet, one_smul] at h
    have hj : ∀ u v w : Fin 3 → ℝ, (v ⨯₃ w) ⨯₃ u + (w ⨯₃ u) ⨯₃ v + (u ⨯₃ v) ⨯₃ w = 0 :=
      fun u v w ↦ by
        rw [← cross_anticomm u (v ⨯₃ w), ← cross_anticomm v (w ⨯₃ u), ← cross_anticomm w (u ⨯₃ v),
          ← neg_add, ← neg_add, neg_eq_zero, jacobi_cross]
    simp only [cross3Bracket_apply, mulVecLinear3_apply, hmul]
    exact hj _ _ _

/-- The twisting map of `cross3HomLieOfDetOne A hA hdet` is `mulVecLinear3 A`. -/
@[simp, grind =]
theorem cross3HomLieOfDetOne_twist (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) :
    (cross3HomLieOfDetOne A hA hdet).twist = mulVecLinear3 A := rfl

/-- The bracket of `cross3HomLieOfDetOne A hA hdet` is `cross3Bracket A`. -/
@[simp, grind =]
theorem cross3HomLieOfDetOne_bracket (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) :
    (cross3HomLieOfDetOne A hA hdet).bracket = cross3Bracket A := rfl

/-- For any orthogonal `3 × 3` real matrix `A` (`A * Aᵀ = 1`) with `det A = -1`,
`(ℝ³, [·, ·]_1, A)` with `[x, y]_1 = A *ᵥ (x ⨯₃ y)` is a skew-Hom-Lie algebra. -/
def cross3SkewHomLieOfDetNegOne (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1)
    (hdet : A.det = -1) : SkewHomLieAlgebra ℝ (Fin 3 → ℝ) where
  twist := mulVecLinear3 A
  bracket := cross3Bracket A
  bracket_self' x := by simp [cross_self]
  map_bracket' x y := by
    simp only [cross3Bracket_apply, mulVecLinear3_apply]
    have h := mulVec_crossProduct_of_mul_transpose_eq_one A hA x y
    rw [hdet, neg_one_smul] at h
    rw [h, mulVec_neg]
  hom_jacobi' x y z := by
    have hmul : ∀ u v : Fin 3 → ℝ, A *ᵥ (u ⨯₃ v) = -((A *ᵥ u) ⨯₃ (A *ᵥ v)) := fun u v ↦ by
      have h := mulVec_crossProduct_of_mul_transpose_eq_one A hA u v
      rwa [hdet, neg_one_smul] at h
    have hj : ∀ u v w : Fin 3 → ℝ, (v ⨯₃ w) ⨯₃ u + (w ⨯₃ u) ⨯₃ v + (u ⨯₃ v) ⨯₃ w = 0 :=
      fun u v w ↦ by
        rw [← cross_anticomm u (v ⨯₃ w), ← cross_anticomm v (w ⨯₃ u), ← cross_anticomm w (u ⨯₃ v),
          ← neg_add, ← neg_add, neg_eq_zero, jacobi_cross]
    simp only [cross3Bracket_apply, mulVecLinear3_apply, hmul, map_neg, LinearMap.neg_apply,
      neg_neg]
    rw [← neg_add, ← neg_add, neg_eq_zero]
    exact hj _ _ _

/-- The twisting map of `cross3SkewHomLieOfDetNegOne A hA hdet` is `mulVecLinear3 A`. -/
@[simp, grind =]
theorem cross3SkewHomLieOfDetNegOne_twist (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1)
    (hdet : A.det = -1) :
    (cross3SkewHomLieOfDetNegOne A hA hdet).twist = mulVecLinear3 A := rfl

/-- The bracket of `cross3SkewHomLieOfDetNegOne A hA hdet` is `cross3Bracket A`. -/
@[simp, grind =]
theorem cross3SkewHomLieOfDetNegOne_bracket (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1)
    (hdet : A.det = -1) :
    (cross3SkewHomLieOfDetNegOne A hA hdet).bracket = cross3Bracket A := rfl

/-- Non-vacuity witness on `ℝ³`: `A = -1` satisfies `A * Aᵀ = 1` and `det A = -1`, and yields a
non-abelian skew-Hom-Lie algebra `cross3SkewHomLieOfDetNegOne A` with nonzero bracket. -/
theorem exists_cross3SkewHomLie_bracket_ne_zero :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Aᵀ = 1) (hdet : A.det = -1),
      (cross3SkewHomLieOfDetNegOne A hA hdet).bracket ≠ 0 := by
  refine ⟨-1, by simp, by norm_num [Matrix.det_neg, Fintype.card_fin], ?_⟩
  intro h
  have h01 := congrFun
    (LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0, 0]) ![0, 1, 0]) 2
  simp [cross3SkewHomLieOfDetNegOne_bracket, cross3Bracket_apply, cross_apply,
    Matrix.neg_mulVec, Matrix.one_mulVec] at h01

end CrossProduct3D

end Papers.arxiv_2410_20414
