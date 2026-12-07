module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Chen, Chuangchuang Kang, Jiafeng Lü,
   "Universal enveloping algebras of weighted differential Poisson algebras", arXiv:2411.03046
   (v1), https://arxiv.org/abs/2411.03046. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.Algebra.TransposedPoisson.Gerstenhaber
public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.RotaBaxter.Basic

/-!
# Weighted and Modified Differential Poisson Algebras: Core Definitions

This module defines the fundamental algebraic structures introduced in Sections 1 and 2.1 of
`arXiv:2411.03046v1`, built on the canonical Poisson algebra predicates
`LinearMap.IsPoissonBracket` (`PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra`),
`LinearMap.IsPoissonSubalgebra` (`PaperLib.RingTheory.Poisson.Basic.Subalgebra`),
`TauCeti.IsGradedPoissonAlgebra` (`PaperLib.Algebra.TransposedPoisson.Gerstenhaber`), and
`IsRotaBaxterOperator` (`PaperLib.RingTheory.RotaBaxter.Basic`):

- Weighted (`λ`-differential) and modified `λ`-differential operators on algebras and Lie algebras
  (plus the Section 1 modified Rota–Baxter and differential graded Poisson definitions).
- `λ`-differential Poisson (`λ`-DP) and modified `λ`-differential Poisson (`λ`-mDP) algebras,
  their subalgebras, ideals, simplicity, and homomorphisms (monomorphisms, epimorphisms,
  isomorphisms), together with the non-commutative associative variant used in Example 2.2, proved
  under standard Lean axioms.
- Tensor-product differential operators `tensorLambdaDiffMap` and `tensorModLambdaDiffMap` on
  `M ⊗[R] N`, together with preservation of `IsLambdaDiffOp` and `IsModLambdaDiffOp` on tensor
  products of associative `R`-algebras.

## Main declarations

- `IsNonUnitalLambdaDiffOp`, `IsLambdaDiffOp`, `IsDiffOp`, `IsModLambdaDiffOp`,
  `IsModLambdaDiffOp.map_one`, `isModLambdaDiffOp_iff_add_smul_id`,
  `IsLambdaDiffOp.sub_smul_id_isModLambdaDiffOp`
- `IsLambdaDiffLie`, `IsModLambdaDiffLie`, `IsLambdaDiffBracket`, `IsModLambdaDiffBracket`,
  `isModLambdaDiffBracket_iff_add_smul_id`
- `IsModRotaBaxterOp`, `isModRotaBaxterOp_of_rotaBaxter`, `IsGradedPoisson`, `IsDiffGradedPoisson`
- `IsLambdaDP`, `IsModLambdaDP`, `isModLambdaDP_iff_add_smul_id`,
  `IsNonCommLambdaDP`, `IsNonCommModLambdaDP`
- `IsLambdaDPSubalgebra`, `IsLambdaDPSubalgebra.restrictDiff`, `IsLambdaDPIdeal`,
  `IsLambdaDPIdeal.quotientDiff`, `IsSimpleLambdaDP`, `IsLambdaDiffAlgHom`, `IsLambdaDPHom`,
  `IsLambdaDPMono`, `IsLambdaDPEpi`, `IsLambdaDPIso`
- `tensorLambdaDiffMap`, `tensorModLambdaDiffMap`, `IsLambdaDiffOp.tensor`,
  `IsModLambdaDiffOp.tensor`

## Source correspondence

From `main.tex` (`arXiv:2411.03046v1`):
- Section 1 (`main.tex:390-490`): Definitions of differential algebra, `λ`-differential algebra,
  `λ`-DL algebra, modified `λ`-Rota–Baxter
  identity, modified `λ`-differential algebra,
  graded Poisson algebra, and differential graded Poisson algebra.
- Section 2.1 (`main.tex:584-660`): Definition 2.1 (`λ`-DP and `λ`-mDP algebras),
  subalgebra, ideal, simplicity, and homomorphism definitions.

## Formalization Notes

See `README.md#formalization-notes`. In particular, `IsLambdaDP` and `IsModLambdaDP` require
`CommRing A` (matching `LinearMap.IsPoissonBracket` and required by the tensor-product and
universal-enveloping theorems), while `IsNonCommLambdaDP` and `IsNonCommModLambdaDP` record the
non-commutative associative form relevant to Example 2.2.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2411_03046

/-! ### 1. Weighted and modified differential operators on algebras and Lie algebras -/

section DiffOperators

variable {R A : Type*} [CommRing R]

/-- A `λ`-differential operator on a (not necessarily unital or associative) `R`-algebra `A`:
an `R`-linear map `d : A →ₗ[R] A` satisfying the weighted Leibniz rule
`d (x * y) = d x * y + x * d y + lam • (d x * d y)`. -/
def IsNonUnitalLambdaDiffOp [NonUnitalNonAssocRing A] [Module R A]
    (lam : R) (d : A →ₗ[R] A) : Prop :=
  ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (d x * d y)

/-- Definitional unfolding of `IsNonUnitalLambdaDiffOp`. -/
theorem isNonUnitalLambdaDiffOp_def [NonUnitalNonAssocRing A] [Module R A]
    (lam : R) (d : A →ₗ[R] A) :
    IsNonUnitalLambdaDiffOp lam d =
      (∀ x y : A, d (x * y) = d x * y + x * d y + lam • (d x * d y)) := by rfl

/-- Characterization of `IsNonUnitalLambdaDiffOp`. -/
@[simp, grind =]
theorem isNonUnitalLambdaDiffOp_iff [NonUnitalNonAssocRing A] [Module R A]
    (lam : R) (d : A →ₗ[R] A) :
    IsNonUnitalLambdaDiffOp lam d ↔
      ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (d x * d y) := by rfl

/-- A `λ`-differential operator on a unital associative `R`-algebra `A`: an `R`-linear map
`d : A →ₗ[R] A` satisfying `d 1 = 0` and the weighted Leibniz rule
`d (x * y) = d x * y + x * d y + lam • (d x * d y)`. -/
def IsLambdaDiffOp [Ring A] [Algebra R A] (lam : R) (d : A →ₗ[R] A) : Prop :=
  d 1 = 0 ∧ ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (d x * d y)

/-- Definitional unfolding of `IsLambdaDiffOp`. -/
theorem isLambdaDiffOp_def [Ring A] [Algebra R A] (lam : R) (d : A →ₗ[R] A) :
    IsLambdaDiffOp lam d =
      (d 1 = 0 ∧ ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (d x * d y)) := by rfl

/-- Characterization of `IsLambdaDiffOp`. -/
@[simp, grind =]
theorem isLambdaDiffOp_iff [Ring A] [Algebra R A] (lam : R) (d : A →ₗ[R] A) :
    IsLambdaDiffOp lam d ↔
      d 1 = 0 ∧ ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (d x * d y) := by rfl

/-- A classical differential operator (`λ = 0`) on a unital associative `R`-algebra `A`. -/
def IsDiffOp [Ring A] [Algebra R A] (d : A →ₗ[R] A) : Prop :=
  IsLambdaDiffOp (0 : R) d

/-- Definitional unfolding of `IsDiffOp`. -/
theorem isDiffOp_def [Ring A] [Algebra R A] (d : A →ₗ[R] A) :
    IsDiffOp d = IsLambdaDiffOp (0 : R) d := by rfl

/-- Characterization of `IsDiffOp` as the Leibniz rule (which automatically forces `d 1 = 0`). -/
@[simp, grind =]
theorem isDiffOp_iff [Ring A] [Algebra R A] (d : A →ₗ[R] A) :
    IsDiffOp d ↔ ∀ x y : A, d (x * y) = d x * y + x * d y := by
  refine ⟨fun h x y ↦ by simpa using h.2 x y, fun h ↦ ⟨?_, fun x y ↦ by simpa using h x y⟩⟩
  have h1 := h 1 1
  simp only [mul_one, one_mul] at h1
  calc d 1 = (d 1 + d 1) - d 1 := by abel
    _ = d 1 - d 1 := by rw [← h1]
    _ = 0 := sub_self _

/-- Every `λ`-differential operator satisfies `d 1 = 0`. -/
theorem IsLambdaDiffOp.map_one [Ring A] [Algebra R A] {lam : R} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) : d 1 = 0 := hd.1

/-- Every `λ`-differential operator satisfies the weighted Leibniz rule. -/
theorem IsLambdaDiffOp.map_mul [Ring A] [Algebra R A] {lam : R} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) (x y : A) :
    d (x * y) = d x * y + x * d y + lam • (d x * d y) := hd.2 x y

/-- Every `λ`-differential operator vanishes on scalar multiples of `1`. -/
theorem IsLambdaDiffOp.map_algebraMap [Ring A] [Algebra R A] {lam : R} {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp lam d) (r : R) : d (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.map_one, smul_zero]

/-- The zero linear map is a `λ`-differential operator for any weight `lam`. -/
theorem isLambdaDiffOp_zero [Ring A] [Algebra R A] (lam : R) :
    IsLambdaDiffOp lam (0 : A →ₗ[R] A) :=
  ⟨rfl, fun _ _ ↦ by simp⟩

/-- A modified `λ`-differential operator on an `R`-algebra `A`: an `R`-linear map `d : A →ₗ[R] A`
satisfying `d (x * y) = d x * y + x * d y + lam • (x * y)`. -/
def IsModLambdaDiffOp [NonUnitalNonAssocRing A] [Module R A]
    (lam : R) (d : A →ₗ[R] A) : Prop :=
  ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (x * y)

/-- Definitional unfolding of `IsModLambdaDiffOp`. -/
theorem isModLambdaDiffOp_def [NonUnitalNonAssocRing A] [Module R A]
    (lam : R) (d : A →ₗ[R] A) :
    IsModLambdaDiffOp lam d =
      (∀ x y : A, d (x * y) = d x * y + x * d y + lam • (x * y)) := by rfl

/-- Characterization of `IsModLambdaDiffOp`. -/
@[simp, grind =]
theorem isModLambdaDiffOp_iff [NonUnitalNonAssocRing A] [Module R A]
    (lam : R) (d : A →ₗ[R] A) :
    IsModLambdaDiffOp lam d ↔
      ∀ x y : A, d (x * y) = d x * y + x * d y + lam • (x * y) := by rfl

/-- Modified weighted Leibniz rule for `IsModLambdaDiffOp`. -/
theorem IsModLambdaDiffOp.map_mul [NonUnitalNonAssocRing A] [Module R A] {lam : R}
    {d : A →ₗ[R] A} (hd : IsModLambdaDiffOp lam d) (x y : A) :
    d (x * y) = d x * y + x * d y + lam • (x * y) := hd x y

/-- On a unital associative `R`-algebra, any modified `λ`-differential operator automatically
satisfies `d 1 = -(lam • 1)`. -/
theorem IsModLambdaDiffOp.map_one [Ring A] [Algebra R A] {lam : R} {d : A →ₗ[R] A}
    (hd : IsModLambdaDiffOp lam d) : d 1 = -(lam • (1 : A)) := by
  have h1 := hd 1 1
  simp only [mul_one, one_mul] at h1
  calc d 1 = (d 1 + d 1 + lam • (1 : A)) - d 1 - lam • (1 : A) := by abel
    _ = d 1 - d 1 - lam • (1 : A) := by rw [← h1]
    _ = -(lam • (1 : A)) := by abel

/-- On a unital associative `R`-algebra, any modified `λ`-differential operator satisfies
`d (algebraMap R A r) = -(lam • algebraMap R A r)`. -/
theorem IsModLambdaDiffOp.map_algebraMap [Ring A] [Algebra R A] {lam : R} {d : A →ₗ[R] A}
    (hd : IsModLambdaDiffOp lam d) (r : R) :
    d (algebraMap R A r) = -(lam • algebraMap R A r) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.map_one, smul_neg, smul_comm]

/-- A linear map `d` on a unital associative `R`-algebra is a modified `λ`-differential operator
if and only if `d + lam • id` is an ordinary (`0`-)differential operator. -/
theorem isModLambdaDiffOp_iff_add_smul_id [Ring A] [Algebra R A] (lam : R) (d : A →ₗ[R] A) :
    IsModLambdaDiffOp lam d ↔ IsLambdaDiffOp (0 : R) (d + lam • LinearMap.id) := by
  rw [← isDiffOp_def, isDiffOp_iff, isModLambdaDiffOp_iff]
  constructor
  · intro hd x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hd x y,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  · intro hd x y
    have h := hd x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at h
    calc d (x * y) = (d (x * y) + lam • (x * y)) - lam • (x * y) := by abel
      _ = d x * y + x * d y + lam • (x * y) := by rw [h]; abel

/-- If `d` is a classical differential operator (`λ = 0`), then `d - lam • id` is a modified
`λ`-differential operator. -/
theorem IsLambdaDiffOp.sub_smul_id_isModLambdaDiffOp [Ring A] [Algebra R A] {d : A →ₗ[R] A}
    (hd : IsLambdaDiffOp (0 : R) d) (lam : R) :
    IsModLambdaDiffOp lam (d - lam • LinearMap.id) := by
  rw [isModLambdaDiffOp_iff_add_smul_id, sub_add_cancel]
  exact hd

/-- The scalar operator `-(lam • id)` is a modified `λ`-differential operator on any algebra. -/
theorem isModLambdaDiffOp_neg_smul_id [Ring A] [Algebra R A] (lam : R) :
    IsModLambdaDiffOp lam (-(lam • (LinearMap.id : A →ₗ[R] A))) := by
  rw [isModLambdaDiffOp_iff_add_smul_id, neg_add_cancel]
  exact isLambdaDiffOp_zero 0

end DiffOperators

section DiffLieOperators

variable {R L A : Type*} [CommRing R]

/-- A `λ`-differential Lie (`λ`-DL) operator on a Lie `R`-algebra `L`: an `R`-linear map
`d : L →ₗ[R] L` satisfying `d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅d x, d y⁆`. -/
def IsLambdaDiffLie [LieRing L] [LieAlgebra R L] (lam : R) (d : L →ₗ[R] L) : Prop :=
  ∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅d x, d y⁆

/-- Definitional unfolding of `IsLambdaDiffLie`. -/
theorem isLambdaDiffLie_def [LieRing L] [LieAlgebra R L] (lam : R) (d : L →ₗ[R] L) :
    IsLambdaDiffLie lam d =
      (∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅d x, d y⁆) := by rfl

/-- Characterization of `IsLambdaDiffLie`. -/
@[simp, grind =]
theorem isLambdaDiffLie_iff [LieRing L] [LieAlgebra R L] (lam : R) (d : L →ₗ[R] L) :
    IsLambdaDiffLie lam d ↔
      ∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅d x, d y⁆ := by rfl

/-- A modified `λ`-differential Lie (`λ`-mDL) operator on a Lie `R`-algebra `L`: an `R`-linear map
`d : L →ₗ[R] L` satisfying `d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅x, y⁆`. -/
def IsModLambdaDiffLie [LieRing L] [LieAlgebra R L] (lam : R) (d : L →ₗ[R] L) : Prop :=
  ∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅x, y⁆

/-- Definitional unfolding of `IsModLambdaDiffLie`. -/
theorem isModLambdaDiffLie_def [LieRing L] [LieAlgebra R L] (lam : R) (d : L →ₗ[R] L) :
    IsModLambdaDiffLie lam d =
      (∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅x, y⁆) := by rfl

/-- Characterization of `IsModLambdaDiffLie`. -/
@[simp, grind =]
theorem isModLambdaDiffLie_iff [LieRing L] [LieAlgebra R L] (lam : R) (d : L →ₗ[R] L) :
    IsModLambdaDiffLie lam d ↔
      ∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ + lam • ⁅x, y⁆ := by rfl

/-- `λ`-differential compatibility of `d : A →ₗ[R] A` with an `R`-bilinear bracket
`B : A →ₗ[R] A →ₗ[R] A`. -/
def IsLambdaDiffBracket [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  ∀ x y : A, d (B x y) = B (d x) y + B x (d y) + lam • B (d x) (d y)

/-- Definitional unfolding of `IsLambdaDiffBracket`. -/
theorem isLambdaDiffBracket_def [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsLambdaDiffBracket lam B d =
      (∀ x y : A, d (B x y) = B (d x) y + B x (d y) + lam • B (d x) (d y)) := by rfl

/-- Characterization of `IsLambdaDiffBracket`. -/
@[simp, grind =]
theorem isLambdaDiffBracket_iff [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsLambdaDiffBracket lam B d ↔
      ∀ x y : A, d (B x y) = B (d x) y + B x (d y) + lam • B (d x) (d y) := by rfl

/-- Modified `λ`-differential compatibility of `d : A →ₗ[R] A` with an `R`-bilinear bracket
`B : A →ₗ[R] A →ₗ[R] A`. -/
def IsModLambdaDiffBracket [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  ∀ x y : A, d (B x y) = B (d x) y + B x (d y) + lam • B x y

/-- Definitional unfolding of `IsModLambdaDiffBracket`. -/
theorem isModLambdaDiffBracket_def [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsModLambdaDiffBracket lam B d =
      (∀ x y : A, d (B x y) = B (d x) y + B x (d y) + lam • B x y) := by rfl

/-- Characterization of `IsModLambdaDiffBracket`. -/
@[simp, grind =]
theorem isModLambdaDiffBracket_iff [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsModLambdaDiffBracket lam B d ↔
      ∀ x y : A, d (B x y) = B (d x) y + B x (d y) + lam • B x y := by rfl

/-- A linear map `d` satisfies `IsModLambdaDiffBracket lam B d` if and only if
`d + lam • id` satisfies the unweighted (`0`-)differential bracket identity. -/
theorem isModLambdaDiffBracket_iff_add_smul_id [AddCommGroup A] [Module R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsModLambdaDiffBracket lam B d ↔
      IsLambdaDiffBracket (0 : R) B (d + lam • LinearMap.id) := by
  simp only [isModLambdaDiffBracket_iff, isLambdaDiffBracket_iff, zero_smul, add_zero,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]
  constructor
  · intro h x y
    rw [h x y]
    abel
  · intro h x y
    have hxy := h x y
    calc d (B x y) = (d (B x y) + lam • B x y) - lam • B x y := by abel
      _ = B (d x) y + B x (d y) + lam • B x y := by rw [hxy]; abel

end DiffLieOperators

/-! ### 2. Section 1 background: modified Rota–Baxter and differential graded Poisson algebras -/

section BackgroundDefs

variable {R A : Type*} [CommRing R]

/-- A modified Rota–Baxter operator of weight `w` on an associative `R`-algebra `A`:
an `R`-linear map `P' : A →ₗ[R] A` satisfying
`P' x * P' y = P' (P' x * y + x * P' y) + w • (x * y)`. -/
def IsModRotaBaxterOp [NonUnitalRing A] [Module R A] (w : R) (P' : A →ₗ[R] A) : Prop :=
  ∀ x y : A, P' x * P' y = P' (P' x * y + x * P' y) + w • (x * y)

/-- Definitional unfolding of `IsModRotaBaxterOp`. -/
theorem isModRotaBaxterOp_def [NonUnitalRing A] [Module R A] (w : R) (P' : A →ₗ[R] A) :
    IsModRotaBaxterOp w P' =
      (∀ x y : A, P' x * P' y = P' (P' x * y + x * P' y) + w • (x * y)) := by rfl

/-- Characterization of `IsModRotaBaxterOp`. -/
@[simp, grind =]
theorem isModRotaBaxterOp_iff [NonUnitalRing A] [Module R A] (w : R) (P' : A →ₗ[R] A) :
    IsModRotaBaxterOp w P' ↔
      ∀ x y : A, P' x * P' y = P' (P' x * y + x * P' y) + w • (x * y) := by rfl

/-- If `P` is a Rota–Baxter operator of weight `lam`, then `P' = -2 • P - lam • id` is a
modified Rota–Baxter operator of weight `-(lam * lam)`. -/
theorem isModRotaBaxterOp_of_rotaBaxter [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {lam : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator lam P) :
    IsModRotaBaxterOp (-(lam * lam)) ((-(2 : R)) • P - lam • LinearMap.id) := by
  intro x y
  have hxy := hP x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply,
    sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, map_add, map_sub,
    map_neg, map_smul, smul_add, smul_sub, smul_neg, smul_smul, neg_smul, hxy]
  have h4 : (2 : R) * (2 * lam) = 2 * lam + 2 * lam := by ring
  have h2 : lam * 2 = 2 * lam := by ring
  rw [h4, add_smul, h2]
  abel

/-- A graded Poisson algebra structure of bracket degree `p` with respect to a `ℤ`-grading
`𝒜 : ℤ → Submodule R A` on an `R`-algebra `A`: `B` satisfies `TauCeti.IsGradedPoissonAlgebra 𝒜 p B`
and multiplication satisfies Koszul graded commutativity `TauCeti.IsGradedCommutative 𝒜`. -/
def IsGradedPoisson [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (p : ℤ)
    (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  TauCeti.IsGradedPoissonAlgebra 𝒜 p B ∧ TauCeti.IsGradedCommutative 𝒜

/-- Definitional unfolding of `IsGradedPoisson`. -/
theorem isGradedPoisson_def [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
    (p : ℤ) (B : A →ₗ[R] A →ₗ[R] A) :
    IsGradedPoisson 𝒜 p B =
      (TauCeti.IsGradedPoissonAlgebra 𝒜 p B ∧ TauCeti.IsGradedCommutative 𝒜) := by rfl

/-- Characterization of `IsGradedPoisson`. -/
@[simp, grind =]
theorem isGradedPoisson_iff [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
    (p : ℤ) (B : A →ₗ[R] A →ₗ[R] A) :
    IsGradedPoisson 𝒜 p B ↔
      TauCeti.IsGradedPoissonAlgebra 𝒜 p B ∧ TauCeti.IsGradedCommutative 𝒜 := by rfl

/-- A differential graded Poisson algebra structure of bracket degree `p` on an internally
`ℤ`-graded `R`-algebra `(A, 𝒜)` (`[GradedAlgebra 𝒜]`) equipped with a bracket `B` and a degree-`1`
differential `d`, combining `TauCeti.IsGradedPoissonAlgebra 𝒜 p B`, `TauCeti.IsCommDGAlgebra 𝒜 d`,
and `TauCeti.IsDGLieAlgebra 𝒜 p B d`. -/
def IsDiffGradedPoisson [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (p : ℤ)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  TauCeti.IsGradedPoissonAlgebra 𝒜 p B ∧
    TauCeti.IsCommDGAlgebra 𝒜 d ∧
    TauCeti.IsDGLieAlgebra 𝒜 p B d

/-- Definitional unfolding of `IsDiffGradedPoisson`. -/
theorem isDiffGradedPoisson_def [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (p : ℤ) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsDiffGradedPoisson 𝒜 p B d =
      (TauCeti.IsGradedPoissonAlgebra 𝒜 p B ∧
        TauCeti.IsCommDGAlgebra 𝒜 d ∧
        TauCeti.IsDGLieAlgebra 𝒜 p B d) := by rfl

/-- Characterization of `IsDiffGradedPoisson`. -/
@[simp, grind =]
theorem isDiffGradedPoisson_iff [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (p : ℤ) (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsDiffGradedPoisson 𝒜 p B d ↔
      TauCeti.IsGradedPoissonAlgebra 𝒜 p B ∧
        TauCeti.IsCommDGAlgebra 𝒜 d ∧
        TauCeti.IsDGLieAlgebra 𝒜 p B d := by rfl

end BackgroundDefs

/-! ### 3. `λ`-DP and `λ`-mDP algebras, subalgebras, ideals, and homomorphisms -/

section DPAlgebras

variable {R A B' : Type*} [CommRing R]

/-- A `λ`-differential Poisson (`λ`-DP) algebra structure on a commutative `R`-algebra `A`:
a Poisson bracket `B` (`LinearMap.IsPoissonBracket B`) together with an `R`-linear operator `d`
that is simultaneously a `λ`-differential operator on `(A, *)` and a `λ`-differential Lie
operator on `(A, B)`. -/
def IsLambdaDP [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  B.IsPoissonBracket ∧ IsLambdaDiffOp lam d ∧ IsLambdaDiffBracket lam B d

/-- Definitional unfolding of `IsLambdaDP`. -/
theorem isLambdaDP_def [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsLambdaDP lam B d =
      (B.IsPoissonBracket ∧ IsLambdaDiffOp lam d ∧ IsLambdaDiffBracket lam B d) := by rfl

/-- Characterization of `IsLambdaDP`. -/
@[simp, grind =]
theorem isLambdaDP_iff [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsLambdaDP lam B d ↔
      B.IsPoissonBracket ∧ IsLambdaDiffOp lam d ∧ IsLambdaDiffBracket lam B d := by rfl

/-- A modified `λ`-differential Poisson (`λ`-mDP) algebra structure on a commutative `R`-algebra
`A`: a Poisson bracket `B` together with a modified `λ`-differential operator `d` compatible with
both multiplication and `B`. -/
def IsModLambdaDP [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  B.IsPoissonBracket ∧ IsModLambdaDiffOp lam d ∧ IsModLambdaDiffBracket lam B d

/-- Definitional unfolding of `IsModLambdaDP`. -/
theorem isModLambdaDP_def [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsModLambdaDP lam B d =
      (B.IsPoissonBracket ∧ IsModLambdaDiffOp lam d ∧ IsModLambdaDiffBracket lam B d) := by rfl

/-- Characterization of `IsModLambdaDP`. -/
@[simp, grind =]
theorem isModLambdaDP_iff [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsModLambdaDP lam B d ↔
      B.IsPoissonBracket ∧ IsModLambdaDiffOp lam d ∧ IsModLambdaDiffBracket lam B d := by rfl

/-- Shifting a modified `λ`-DP operator by `+ lam • id` gives an equivalent `0`-DP structure. -/
theorem isModLambdaDP_iff_add_smul_id [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsModLambdaDP lam B d ↔ IsLambdaDP (0 : R) B (d + lam • LinearMap.id) := by
  simp only [isModLambdaDP_iff, isLambdaDP_iff, isModLambdaDiffOp_iff_add_smul_id,
    isModLambdaDiffBracket_iff_add_smul_id]

/-- Non-commutative associative variant of a `λ`-DP algebra, matching the unassumed commutativity
formulation used for the commutator-bracket algebra structure. -/
def IsNonCommLambdaDP [Ring A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  (∀ x : A, B x x = 0) ∧
    (∀ x y z : A, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
    (∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧
    IsLambdaDiffOp lam d ∧ IsLambdaDiffBracket lam B d

/-- Definitional unfolding of `IsNonCommLambdaDP`. -/
theorem isNonCommLambdaDP_def [Ring A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsNonCommLambdaDP lam B d =
      ((∀ x : A, B x x = 0) ∧
        (∀ x y z : A, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
        (∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧
        IsLambdaDiffOp lam d ∧ IsLambdaDiffBracket lam B d) := by rfl

/-- Characterization of `IsNonCommLambdaDP`. -/
@[simp, grind =]
theorem isNonCommLambdaDP_iff [Ring A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsNonCommLambdaDP lam B d ↔
      (∀ x : A, B x x = 0) ∧
        (∀ x y z : A, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
        (∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧
        IsLambdaDiffOp lam d ∧ IsLambdaDiffBracket lam B d := by rfl

/-- Non-commutative associative variant of a `λ`-mDP algebra, matching the unassumed commutativity
formulation used for the modified commutator-bracket algebra structure. -/
def IsNonCommModLambdaDP [Ring A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  (∀ x : A, B x x = 0) ∧
    (∀ x y z : A, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
    (∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧
    IsModLambdaDiffOp lam d ∧ IsModLambdaDiffBracket lam B d

/-- Definitional unfolding of `IsNonCommModLambdaDP`. -/
theorem isNonCommModLambdaDP_def [Ring A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsNonCommModLambdaDP lam B d =
      ((∀ x : A, B x x = 0) ∧
        (∀ x y z : A, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
        (∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧
        IsModLambdaDiffOp lam d ∧ IsModLambdaDiffBracket lam B d) := by rfl

/-- Characterization of `IsNonCommModLambdaDP`. -/
@[simp, grind =]
theorem isNonCommModLambdaDP_iff [Ring A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsNonCommModLambdaDP lam B d ↔
      (∀ x : A, B x x = 0) ∧
        (∀ x y z : A, B x (B y z) + B y (B z x) + B z (B x y) = 0) ∧
        (∀ x y z : A, B x (y * z) = B x y * z + y * B x z) ∧
        IsModLambdaDiffOp lam d ∧ IsModLambdaDiffBracket lam B d := by rfl

/-- Over a commutative `R`-algebra, `IsNonCommLambdaDP` coincides with `IsLambdaDP`. -/
theorem isNonCommLambdaDP_iff_isLambdaDP [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsNonCommLambdaDP lam B d ↔ IsLambdaDP lam B d := by
  simp only [isNonCommLambdaDP_iff, isLambdaDP_iff, LinearMap.isPoissonBracket_iff, and_assoc]

/-- Over a commutative `R`-algebra, `IsNonCommModLambdaDP` coincides with `IsModLambdaDP`. -/
theorem isNonCommModLambdaDP_iff_isModLambdaDP [CommRing A] [Algebra R A] (lam : R)
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsNonCommModLambdaDP lam B d ↔ IsModLambdaDP lam B d := by
  simp only [isNonCommModLambdaDP_iff, isModLambdaDP_iff, LinearMap.isPoissonBracket_iff,
    and_assoc]

/-- A `λ`-DP (or `λ`-mDP) subalgebra of `(A, B, d)` is a Poisson subalgebra `S : Subalgebra R A`
invariant under `d`. -/
def IsLambdaDPSubalgebra [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) (S : Subalgebra R A) : Prop :=
  B.IsPoissonSubalgebra S ∧ ∀ x ∈ S, d x ∈ S

/-- Definitional unfolding of `IsLambdaDPSubalgebra`. -/
theorem isLambdaDPSubalgebra_def [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) (S : Subalgebra R A) :
    IsLambdaDPSubalgebra B d S = (B.IsPoissonSubalgebra S ∧ ∀ x ∈ S, d x ∈ S) := by rfl

/-- Characterization of `IsLambdaDPSubalgebra`. -/
@[simp, grind =]
theorem isLambdaDPSubalgebra_iff [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) (S : Subalgebra R A) :
    IsLambdaDPSubalgebra B d S ↔ B.IsPoissonSubalgebra S ∧ ∀ x ∈ S, d x ∈ S := by rfl

/-- Restricted `R`-linear differential operator on a `λ`-DP (or `λ`-mDP) subalgebra `S`. -/
def IsLambdaDPSubalgebra.restrictDiff [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A} {S : Subalgebra R A}
    (hS : IsLambdaDPSubalgebra B d S) : S →ₗ[R] S where
  toFun x := ⟨d x.1, hS.2 x.1 x.2⟩
  map_add' x y := Subtype.ext (map_add d x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul d r x.1)

@[simp, grind =]
theorem IsLambdaDPSubalgebra.coe_restrictDiff_apply [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A} {S : Subalgebra R A}
    (hS : IsLambdaDPSubalgebra B d S) (x : S) :
    (hS.restrictDiff x : A) = d x.1 := by rfl

/-- A `λ`-DP (or `λ`-mDP) ideal of `(A, B, d)` is a Poisson ideal `I : Ideal A` invariant under
`d`. -/
def IsLambdaDPIdeal [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) (I : Ideal A) : Prop :=
  B.IsPoissonIdeal I ∧ ∀ x ∈ I, d x ∈ I

/-- Definitional unfolding of `IsLambdaDPIdeal`. -/
theorem isLambdaDPIdeal_def [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) (I : Ideal A) :
    IsLambdaDPIdeal B d I = (B.IsPoissonIdeal I ∧ ∀ x ∈ I, d x ∈ I) := by rfl

/-- Characterization of `IsLambdaDPIdeal`. -/
@[simp, grind =]
theorem isLambdaDPIdeal_iff [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) (I : Ideal A) :
    IsLambdaDPIdeal B d I ↔ B.IsPoissonIdeal I ∧ ∀ x ∈ I, d x ∈ I := by rfl

/-- Induced `R`-linear differential operator on the quotient algebra `A ⧸ I` modulo a `λ`-DP
(or `λ`-mDP) ideal `I`. -/
def IsLambdaDPIdeal.quotientDiff [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A} {I : Ideal A}
    (hI : IsLambdaDPIdeal B d I) : (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  (Submodule.Quotient.restrictScalarsEquiv R I).toLinearMap ∘ₗ
    (I.restrictScalars R).mapQ (I.restrictScalars R) d (fun x hx ↦ hI.2 x hx) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap

@[simp, grind =]
theorem IsLambdaDPIdeal.quotientDiff_mk [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} {d : A →ₗ[R] A} {I : Ideal A}
    (hI : IsLambdaDPIdeal B d I) (a : A) :
    hI.quotientDiff (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (d a) := by rfl

/-- The zero ideal `⊥` is always a `λ`-DP (or `λ`-mDP) ideal. -/
theorem isLambdaDPIdeal_bot [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : IsLambdaDPIdeal B d ⊥ :=
  ⟨LinearMap.isPoissonIdeal_bot B, fun x hx ↦ by
    rw [Ideal.mem_bot] at hx ⊢; rw [hx, map_zero]⟩

/-- The whole algebra `⊤` is always a `λ`-DP (or `λ`-mDP) ideal. -/
theorem isLambdaDPIdeal_top [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : IsLambdaDPIdeal B d ⊤ :=
  ⟨(LinearMap.isPoissonIdeal_iff B ⊤).mpr fun _ _ _ ↦ Submodule.mem_top,
    fun _ _ ↦ Submodule.mem_top⟩

/-- A `λ`-DP (or `λ`-mDP) algebra `(A, B, d)` is simple if `A` is nontrivial and its only
`λ`-DP (or `λ`-mDP) ideals are `⊥` and `⊤`. -/
def IsSimpleLambdaDP [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) : Prop :=
  Nontrivial A ∧ ∀ I : Ideal A, IsLambdaDPIdeal B d I → I = ⊥ ∨ I = ⊤

/-- Characterization of `IsSimpleLambdaDP`. -/
@[simp, grind =]
theorem isSimpleLambdaDP_iff [CommRing A] [Algebra R A]
    (B : A →ₗ[R] A →ₗ[R] A) (d : A →ₗ[R] A) :
    IsSimpleLambdaDP B d ↔
      Nontrivial A ∧ ∀ I : Ideal A, IsLambdaDPIdeal B d I → I = ⊥ ∨ I = ⊤ := by rfl

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B'` between (not necessarily commutative)
associative `R`-algebras is a (modified) `λ`-differential algebra homomorphism if
`f ∘ dA = dB ∘ f`. -/
def IsLambdaDiffAlgHom [Ring A] [Algebra R A] [Ring B'] [Algebra R B']
    (dA : A →ₗ[R] A) (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') : Prop :=
  ∀ a : A, f (dA a) = dB (f a)

/-- Definitional unfolding of `IsLambdaDiffAlgHom`. -/
theorem isLambdaDiffAlgHom_def [Ring A] [Algebra R A] [Ring B'] [Algebra R B']
    (dA : A →ₗ[R] A) (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDiffAlgHom dA dB f = (∀ a : A, f (dA a) = dB (f a)) := by rfl

/-- Characterization of `IsLambdaDiffAlgHom`. -/
@[simp, grind =]
theorem isLambdaDiffAlgHom_iff [Ring A] [Algebra R A] [Ring B'] [Algebra R B']
    (dA : A →ₗ[R] A) (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDiffAlgHom dA dB f ↔ ∀ a : A, f (dA a) = dB (f a) := by rfl

/-- Composition of (modified) `λ`-differential algebra homomorphisms. -/
theorem IsLambdaDiffAlgHom.comp {C : Type*} [Ring A] [Algebra R A] [Ring B'] [Algebra R B']
    [Ring C] [Algebra R C] {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'} {dC : C →ₗ[R] C}
    {g : B' →ₐ[R] C} {f : A →ₐ[R] B'}
    (hg : IsLambdaDiffAlgHom dB dC g) (hf : IsLambdaDiffAlgHom dA dB f) :
    IsLambdaDiffAlgHom dA dC (g.comp f) := fun a ↦ by
  simp only [AlgHom.comp_apply, hf a, hg (f a)]

/-- The inverse of a (modified) `λ`-differential algebra equivalence is again a (modified)
`λ`-differential algebra homomorphism. -/
theorem IsLambdaDiffAlgHom.symm_of_algEquiv [Ring A] [Algebra R A] [Ring B'] [Algebra R B']
    {dA : A →ₗ[R] A} {dB : B' →ₗ[R] B'} {e : A ≃ₐ[R] B'}
    (he : IsLambdaDiffAlgHom dA dB e.toAlgHom) :
    IsLambdaDiffAlgHom dB dA e.symm.toAlgHom := fun b ↦ by
  apply e.injective
  have h := he (e.symm b)
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h ⊢
  exact h.symm

/-- A `λ`-DP (or `λ`-mDP) algebra homomorphism `f : A →ₐ[R] B'` preserves both the Poisson bracket
and the differential operator. -/
def IsLambdaDPHom [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') : Prop :=
  LinearMap.IsPoissonAlgHom BA BB f ∧ IsLambdaDiffAlgHom dA dB f

/-- Definitional unfolding of `IsLambdaDPHom`. -/
theorem isLambdaDPHom_def [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDPHom BA dA BB dB f =
      (LinearMap.IsPoissonAlgHom BA BB f ∧ IsLambdaDiffAlgHom dA dB f) := by rfl

/-- Characterization of `IsLambdaDPHom`. -/
@[simp, grind =]
theorem isLambdaDPHom_iff [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDPHom BA dA BB dB f ↔
      LinearMap.IsPoissonAlgHom BA BB f ∧ IsLambdaDiffAlgHom dA dB f := by rfl

/-- A `λ`-DP (or `λ`-mDP) algebra monomorphism is a `λ`-DP homomorphism with trivial kernel. -/
def IsLambdaDPMono [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') : Prop :=
  IsLambdaDPHom BA dA BB dB f ∧ RingHom.ker f.toRingHom = ⊥

/-- Characterization of `IsLambdaDPMono` in terms of injectivity. -/
theorem isLambdaDPMono_iff_injective [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDPMono BA dA BB dB f ↔
      IsLambdaDPHom BA dA BB dB f ∧ Function.Injective f := by
  simp only [IsLambdaDPMono, RingHom.ker_eq_bot_iff_eq_zero, injective_iff_map_eq_zero]
  rfl

/-- A `λ`-DP (or `λ`-mDP) algebra epimorphism is a `λ`-DP homomorphism with full image. -/
def IsLambdaDPEpi [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') : Prop :=
  IsLambdaDPHom BA dA BB dB f ∧ f.range = ⊤

/-- Characterization of `IsLambdaDPEpi` in terms of surjectivity. -/
theorem isLambdaDPEpi_iff_surjective [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDPEpi BA dA BB dB f ↔
      IsLambdaDPHom BA dA BB dB f ∧ Function.Surjective f := by
  simp only [IsLambdaDPEpi, AlgHom.range_eq_top]

/-- A `λ`-DP (or `λ`-mDP) algebra isomorphism is a bijective `λ`-DP homomorphism. -/
def IsLambdaDPIso [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') : Prop :=
  IsLambdaDPHom BA dA BB dB f ∧ Function.Bijective f

/-- Characterization of `IsLambdaDPIso`. -/
@[simp, grind =]
theorem isLambdaDPIso_iff [CommRing A] [Algebra R A] [CommRing B'] [Algebra R B']
    (BA : A →ₗ[R] A →ₗ[R] A) (dA : A →ₗ[R] A)
    (BB : B' →ₗ[R] B' →ₗ[R] B') (dB : B' →ₗ[R] B') (f : A →ₐ[R] B') :
    IsLambdaDPIso BA dA BB dB f ↔
      IsLambdaDPHom BA dA BB dB f ∧ Function.Bijective f := by rfl

end DPAlgebras

/-! ### 4. Tensor-product differential operators on `M ⊗[R] N` -/

section TensorDiffMaps

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Tensor-product `λ`-differential operator on `M ⊗[R] N`, sending
`m ⊗ₜ n ↦ dM m ⊗ₜ n + m ⊗ₜ dN n + lam • (dM m ⊗ₜ dN n)`. -/
def tensorLambdaDiffMap (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    (M ⊗[R] N) →ₗ[R] (M ⊗[R] N) :=
  TensorProduct.map dM LinearMap.id + TensorProduct.map LinearMap.id dN +
    lam • TensorProduct.map dM dN

/-- Definitional unfolding of `tensorLambdaDiffMap`. -/
theorem tensorLambdaDiffMap_def (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    tensorLambdaDiffMap lam dM dN =
      TensorProduct.map dM LinearMap.id + TensorProduct.map LinearMap.id dN +
        lam • TensorProduct.map dM dN := by rfl

/-- Evaluation of `tensorLambdaDiffMap` on pure tensors. -/
@[simp, grind =]
theorem tensorLambdaDiffMap_tmul (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (m : M) (n : N) :
    tensorLambdaDiffMap lam dM dN (m ⊗ₜ[R] n) =
      dM m ⊗ₜ[R] n + m ⊗ₜ[R] dN n + lam • (dM m ⊗ₜ[R] dN n) := by rfl

/-- Tensor-product modified `λ`-differential operator on `M ⊗[R] N`, sending
`m ⊗ₜ n ↦ dM m ⊗ₜ n + m ⊗ₜ dN n + lam • (m ⊗ₜ n)`. -/
def tensorModLambdaDiffMap (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    (M ⊗[R] N) →ₗ[R] (M ⊗[R] N) :=
  TensorProduct.map dM LinearMap.id + TensorProduct.map LinearMap.id dN + lam • LinearMap.id

/-- Definitional unfolding of `tensorModLambdaDiffMap`. -/
theorem tensorModLambdaDiffMap_def (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    tensorModLambdaDiffMap lam dM dN =
      TensorProduct.map dM LinearMap.id + TensorProduct.map LinearMap.id dN +
        lam • LinearMap.id := by rfl

/-- Evaluation of `tensorModLambdaDiffMap` on pure tensors. -/
@[simp, grind =]
theorem tensorModLambdaDiffMap_tmul (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N)
    (m : M) (n : N) :
    tensorModLambdaDiffMap lam dM dN (m ⊗ₜ[R] n) =
      dM m ⊗ₜ[R] n + m ⊗ₜ[R] dN n + lam • (m ⊗ₜ[R] n) := by rfl

/-- Shifting `tensorModLambdaDiffMap lam dM dN` by `+ lam • id` equals the unweighted tensor
differential of the shifted operators `dM + lam • id` and `dN + lam • id`. -/
theorem tensorModLambdaDiffMap_add_smul_id (lam : R) (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    tensorModLambdaDiffMap lam dM dN + lam • LinearMap.id =
      tensorLambdaDiffMap (0 : R) (dM + lam • LinearMap.id) (dN + lam • LinearMap.id) := by
  apply TensorProduct.ext'
  intro m n
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    tensorModLambdaDiffMap_tmul, tensorLambdaDiffMap_tmul, zero_smul, add_zero,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  abel

end TensorDiffMaps

section TensorDiffAlgebras

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The tensor-product `λ`-differential operator `tensorLambdaDiffMap lam dA dB` on `A ⊗[R] B`
preserves `IsLambdaDiffOp` for any (not necessarily commutative) associative `R`-algebras `A, B`. -/
theorem IsLambdaDiffOp.tensor {lam : R} {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    (hdA : IsLambdaDiffOp lam dA) (hdB : IsLambdaDiffOp lam dB) :
    IsLambdaDiffOp lam (tensorLambdaDiffMap lam dA dB) := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · change tensorLambdaDiffMap lam dA dB (1 ⊗ₜ[R] 1) = 0
    simp [hdA.map_one, hdB.map_one]
  · induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorLambdaDiffMap_tmul,
          hdA.map_mul, hdB.map_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_mul, mul_add,
          smul_add, smul_smul, smul_mul_assoc, mul_smul_comm]
        have h2 : lam * (lam * lam) = lam * lam * lam := by ring
        simp only [h2]
        abel
      | add y₁ y₂ ihy₁ ihy₂ =>
        simp only [mul_add, map_add, ihy₁, ihy₂, smul_add]
        abel
    | add x₁ x₂ ihx₁ ihx₂ =>
      simp only [add_mul, map_add, ihx₁, ihx₂, smul_add]
      abel

/-- The tensor-product modified `λ`-differential operator `tensorModLambdaDiffMap lam dA dB` on
`A ⊗[R] B` preserves `IsModLambdaDiffOp` for any associative `R`-algebras `A, B`. -/
theorem IsModLambdaDiffOp.tensor {lam : R} {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    (hdA : IsModLambdaDiffOp lam dA) (hdB : IsModLambdaDiffOp lam dB) :
    IsModLambdaDiffOp lam (tensorModLambdaDiffMap lam dA dB) := by
  rw [isModLambdaDiffOp_iff_add_smul_id, tensorModLambdaDiffMap_add_smul_id]
  exact ((isModLambdaDiffOp_iff_add_smul_id lam dA).mp hdA).tensor
    ((isModLambdaDiffOp_iff_add_smul_id lam dB).mp hdB)

end TensorDiffAlgebras

end Papers.arxiv_2411_03046

