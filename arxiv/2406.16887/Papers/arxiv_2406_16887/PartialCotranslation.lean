module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2406_16887.GroupoidCotranslation

/-!
# Partial Cotranslations, Invariant Projectors, and Completion to Cotranslations

This module formalizes Section 5 (*Partial cotranslations*) of Néstor Jara and Emir Molina,
*Generalized nonautonomous dynamics through groupoid morphisms* (`arXiv:2406.16887`).

## Main declarations

- `IsPartialCotranslation`, `MutuallyOrthogonalPartialCotranslation`,
  `IsCotranslation.isPartialCotranslation`: partial cotranslations `W : G → G → (X →L[𝕜] X)`
  and mutual orthogonality.
- `IsPartialCotranslation.apply_one_mul_self`, `IsPartialCotranslation.ker_eq`,
  `IsPartialCotranslation.finrank_range_eq`, `partialCotranslationRank`: idempotence at `1`,
  kernel invariance, rank constancy, and rank of a partial cotranslation.
- `IsProjector`, `IsInvariantProjector`, `MutuallyOrthogonalProjector`, `unitsSpaceProjector`:
  projectors, invariant projectors, complements, the units space projector `W g 1`, sums of
  mutually orthogonal partial cotranslations, and additive transition operators.
- `AreConjugatedPartialCotranslations`, `AreContinuouslyConjugatedPartialCotranslations`,
  `AreBoundedlyConjugatedPartialCotranslations`,
  `AreContinuouslyAndBoundedlyConjugatedPartialCotranslations`, `conjugatePartialCotranslation`:
  algebraic, continuous, and bounded conjugation, rank invariance, and orthogonality preservation.
- `euclideanOrthogonalProj`, `IsPartialCotranslation.exists_conjugated_euclideanOrthogonalProj`,
  `IsProjector.exists_bounded_euclideanOrthogonalProj`,
  `IsPartialCotranslation.exists_boundedlyConjugated_euclideanOrthogonalProj`: block-diagonal
  normal form on `EuclideanSpace 𝕜 (Fin d)` and uniform operator-norm bounds.
- `ContinuousProjectorOrthonormalDiagonalizationConjecture`,
  `IsPartialCotranslation.exists_continuouslyConjugated_euclideanOrthogonalProj`,
  `IsPartialCotranslation.exists_continuouslyAndBoundedlyConjugated_euclideanOrthogonalProj`:
  continuous orthonormal diagonalization conjecture and conditional kinematic similarity.
- `IsPartialCotranslation.exists_completion_cotranslation`,
  `IsPartialCotranslation.exists_continuous_completion_cotranslation`,
  `IsPartialCotranslation.exists_cotranslation_mul_invariantProjector`,
  `IsPartialCotranslation.exists_continuous_cotranslation_mul_invariantProjector`: completion to a
  cotranslation and factorization as a cotranslation times an invariant projector.

## Formalization notes

See `Papers/arxiv_2406_16887/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open Filter Set Topology TopologicalSpace

/-! ### 1. Partial cotranslations, idempotence, kernels, and rank -/

section SemiringBanach
variable {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- A map `W : G → G → (X →L[𝕜] X)` is a **partial cotranslation** if
`W g (k * h) = W (h * g) k * W g h` for all `g, h, k : G`. -/
def IsPartialCotranslation (W : G → G → (X →L[𝕜] X)) : Prop :=
  ∀ g h k : G, W g (k * h) = W (h * g) k * W g h

/-- Definitional unfolding of `IsPartialCotranslation`. -/
theorem isPartialCotranslation_def {W : G → G → (X →L[𝕜] X)} :
    IsPartialCotranslation W ↔ ∀ g h k : G, W g (k * h) = W (h * g) k * W g h := Iff.rfl

/-- Two partial cotranslations `W, V : G → G → (X →L[𝕜] X)` are **mutually orthogonal** if
`W (h * g) k * V g h = 0` and `V (h * g) k * W g h = 0` for all `g, h, k : G`. -/
def MutuallyOrthogonalPartialCotranslation (W V : G → G → (X →L[𝕜] X)) : Prop :=
  ∀ g h k : G, W (h * g) k * V g h = 0 ∧ V (h * g) k * W g h = 0

/-- Definitional unfolding of `MutuallyOrthogonalPartialCotranslation`. -/
theorem mutuallyOrthogonalPartialCotranslation_def {W V : G → G → (X →L[𝕜] X)} :
    MutuallyOrthogonalPartialCotranslation W V ↔
      ∀ g h k : G, W (h * g) k * V g h = 0 ∧ V (h * g) k * W g h = 0 := Iff.rfl

/-- Mutual orthogonality of partial cotranslations is symmetric. -/
theorem MutuallyOrthogonalPartialCotranslation.symm {W V : G → G → (X →L[𝕜] X)}
    (h : MutuallyOrthogonalPartialCotranslation W V) :
    MutuallyOrthogonalPartialCotranslation V W :=
  fun g h' k ↦ ⟨(h g h' k).2, (h g h' k).1⟩

/-- Every cotranslation `Z : G → G → (X →L[𝕜] X)ˣ` induces a partial cotranslation via the
inclusion of units `(X →L[𝕜] X)ˣ → (X →L[𝕜] X)`. -/
theorem IsCotranslation.isPartialCotranslation {Z : G → G → (X →L[𝕜] X)ˣ} (hZ : IsCotranslation Z) :
    IsPartialCotranslation (fun g h ↦ (Z g h : X →L[𝕜] X)) :=
  fun g h k ↦ congrArg Units.val (hZ g h k)

/-- If `W : G → G → (X →L[𝕜] X)` is a partial cotranslation, then `W g 1` is idempotent for all
`g : G`. -/
theorem IsPartialCotranslation.apply_one_mul_self {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g : G) : W g 1 * W g 1 = W g 1 := by
  have h1 := hW g 1 1; rw [one_mul, one_mul] at h1; exact h1.symm

/-- `W g 1` satisfies `IsIdempotentElem` for every `g : G`. -/
theorem IsPartialCotranslation.isIdempotentElem_apply_one {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g : G) : IsIdempotentElem (W g 1) :=
  hW.apply_one_mul_self g

end SemiringBanach

/-- If `W : G → G → (X →L[𝕜] X)` is a partial cotranslation, then `ker (W h g) = ker (W h k)` for
all `g, h, k : G`. -/
theorem IsPartialCotranslation.ker_eq {𝕜 G X : Type*} [Group G] [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g h k : G) :
    LinearMap.ker (W h g).toLinearMap = LinearMap.ker (W h k).toLinearMap := by
  have hle : ∀ a b : G,
      LinearMap.ker (W h a).toLinearMap ≤ LinearMap.ker (W h b).toLinearMap := by
    intro a b x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hfac : W h b = W (a * h) (b * a⁻¹) * W h a := by
      have h1 := hW h a (b * a⁻¹); rwa [inv_mul_cancel_right] at h1
    rw [hfac]; change W (a * h) (b * a⁻¹) (W h a x) = 0; rw [hx, map_zero]
  exact le_antisymm (hle g k) (hle k g)

/-- If `A, B : X →L[𝕜] X` on a finite-dimensional space satisfy `ker (A * B) = ker B`, then
`finrank (ker A) ≤ finrank (ker B)`. -/
theorem finrank_ker_le_of_ker_mul_eq {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [FiniteDimensional 𝕜 X] {A B : X →L[𝕜] X}
    (hker : LinearMap.ker (A * B).toLinearMap = LinearMap.ker B.toLinearMap) :
    Module.finrank 𝕜 (LinearMap.ker A.toLinearMap) ≤
      Module.finrank 𝕜 (LinearMap.ker B.toLinearMap) := by
  have hdisj : LinearMap.range B.toLinearMap ⊓ LinearMap.ker A.toLinearMap = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hyA⟩; rw [Submodule.mem_bot]
    have hxAB : x ∈ LinearMap.ker (A * B).toLinearMap := hyA
    rw [hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hxAB; exact hxAB
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range B.toLinearMap) (LinearMap.ker A.toLinearMap)
  rw [hdisj, finrank_bot, add_zero] at hsup
  have hle : Module.finrank 𝕜
      (LinearMap.range B.toLinearMap ⊔ LinearMap.ker A.toLinearMap : Submodule 𝕜 X) ≤
      Module.finrank 𝕜 X := Submodule.finrank_le _
  have hrk := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
  omega

section FieldBanach
variable {𝕜 G X : Type*} [Field 𝕜] [Group G] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- In finite dimensions, `rank (W h g) = rank (W h k)` for all `g, h, k : G`. -/
theorem IsPartialCotranslation.finrank_range_eq_right [FiniteDimensional 𝕜 X]
    {W : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W) (g h k : G) :
    Module.finrank 𝕜 (LinearMap.range (W h g).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (W h k).toLinearMap) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (W h g).toLinearMap
  have h2 := LinearMap.finrank_range_add_finrank_ker (W h k).toLinearMap
  rw [hW.ker_eq g h k] at h1; omega

/-- For a partial cotranslation `W : G → G → (X →L[𝕜] X)` on a finite-dimensional space `X`,
`rank (W g h) = rank (W k l)` for all `g, h, k, l : G`. -/
theorem IsPartialCotranslation.finrank_range_eq [FiniteDimensional 𝕜 X]
    {W : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W) (g h k l : G) :
    Module.finrank 𝕜 (LinearMap.range (W g h).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (W k l).toLinearMap) := by
  have hstep : ∀ a b : G,
      Module.finrank 𝕜 (LinearMap.range (W (b * a) b⁻¹).toLinearMap) =
        Module.finrank 𝕜 (LinearMap.range (W a b).toLinearMap) := by
    intro a b
    have hmul₁ : W (b * a) b⁻¹ * W a b = W a 1 := by
      have h1 := (hW a b b⁻¹).symm; rwa [inv_mul_cancel] at h1
    have hmul₂ : W a b * W (b * a) b⁻¹ = W (b * a) 1 := by
      have h1 := (hW (b * a) b⁻¹ b).symm; rwa [mul_inv_cancel, inv_mul_cancel_left] at h1
    have hle₁ : Module.finrank 𝕜 (LinearMap.ker (W (b * a) b⁻¹).toLinearMap) ≤
        Module.finrank 𝕜 (LinearMap.ker (W a b).toLinearMap) :=
      finrank_ker_le_of_ker_mul_eq (hmul₁ ▸ hW.ker_eq 1 a b)
    have hle₂ : Module.finrank 𝕜 (LinearMap.ker (W a b).toLinearMap) ≤
        Module.finrank 𝕜 (LinearMap.ker (W (b * a) b⁻¹).toLinearMap) :=
      finrank_ker_le_of_ker_mul_eq (hmul₂ ▸ hW.ker_eq 1 (b * a) b⁻¹)
    have hker_eq : Module.finrank 𝕜 (LinearMap.ker (W (b * a) b⁻¹).toLinearMap) =
        Module.finrank 𝕜 (LinearMap.ker (W a b).toLinearMap) := le_antisymm hle₁ hle₂
    have hrk₁ := LinearMap.finrank_range_add_finrank_ker (W (b * a) b⁻¹).toLinearMap
    have hrk₂ := LinearMap.finrank_range_add_finrank_ker (W a b).toLinearMap
    omega
  have hmid := hstep g (k * g⁻¹)
  rw [inv_mul_cancel_right, mul_inv_rev, inv_inv] at hmid
  exact (hW.finrank_range_eq_right h g (k * g⁻¹)).trans
    (hmid.symm.trans (hW.finrank_range_eq_right (g * k⁻¹) k l))

/-- The **rank** of a partial cotranslation `W : G → G → (X →L[𝕜] X)` on a finite-dimensional
space `X`, defined as `finrank 𝕜 (range (W 1 1))`. -/
noncomputable def partialCotranslationRank (W : G → G → (X →L[𝕜] X)) : ℕ :=
  Module.finrank 𝕜 (LinearMap.range (W 1 1).toLinearMap)

/-- The rank of a partial cotranslation `W` equals `finrank 𝕜 (range (W g h))` for every
`g, h : G`. -/
theorem partialCotranslationRank_eq [FiniteDimensional 𝕜 X] {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (g h : G) :
    partialCotranslationRank W = Module.finrank 𝕜 (LinearMap.range (W g h).toLinearMap) :=
  hW.finrank_range_eq 1 1 g h

/-- The rank of a partial cotranslation on `X` is at most `Module.finrank 𝕜 X`. -/
theorem partialCotranslationRank_le_finrank [FiniteDimensional 𝕜 X] (W : G → G → (X →L[𝕜] X)) :
    partialCotranslationRank W ≤ Module.finrank 𝕜 X :=
  Submodule.finrank_le _

end FieldBanach

/-! ### 2. Projectors, invariant projectors, and orthogonality -/

/-- A family `P : G → (X →L[𝕜] X)` is a **projector** if `P g * P g = P g` for every `g : G`. -/
def IsProjector {𝕜 G X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (P : G → (X →L[𝕜] X)) : Prop :=
  ∀ g : G, P g * P g = P g

/-- Definitional unfolding of `IsProjector`. -/
theorem isProjector_def {𝕜 G X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {P : G → (X →L[𝕜] X)} :
    IsProjector P ↔ ∀ g : G, P g * P g = P g := Iff.rfl

/-- A family `P : G → (X →L[𝕜] X)` is an **invariant projector** associated to `V` if it is a
projector and `P (h * g) * V g h = V g h * P g` for all `g, h : G`. -/
def IsInvariantProjector {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (V : G → G → (X →L[𝕜] X))
    (P : G → (X →L[𝕜] X)) : Prop :=
  IsProjector P ∧ ∀ g h : G, P (h * g) * V g h = V g h * P g

/-- Definitional unfolding of `IsInvariantProjector`. -/
theorem isInvariantProjector_def {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {V : G → G → (X →L[𝕜] X)} {P : G → (X →L[𝕜] X)} :
    IsInvariantProjector V P ↔
      IsProjector P ∧ ∀ g h : G, P (h * g) * V g h = V g h * P g := Iff.rfl

/-- Two projectors `P, Q : G → (X →L[𝕜] X)` are **mutually orthogonal** if
`P g * Q g = 0` and `Q g * P g = 0` for every `g : G`. -/
def MutuallyOrthogonalProjector {𝕜 G X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (P Q : G → (X →L[𝕜] X)) : Prop :=
  ∀ g : G, P g * Q g = 0 ∧ Q g * P g = 0

/-- Definitional unfolding of `MutuallyOrthogonalProjector`. -/
theorem mutuallyOrthogonalProjector_def {𝕜 G X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {P Q : G → (X →L[𝕜] X)} :
    MutuallyOrthogonalProjector P Q ↔ ∀ g : G, P g * Q g = 0 ∧ Q g * P g = 0 := Iff.rfl

/-- Mutual orthogonality of projectors is symmetric. -/
theorem MutuallyOrthogonalProjector.symm {𝕜 G X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {P Q : G → (X →L[𝕜] X)}
    (h : MutuallyOrthogonalProjector P Q) :
    MutuallyOrthogonalProjector Q P :=
  fun g ↦ ⟨(h g).2, (h g).1⟩

/-- If `P` is a projector, then `fun g ↦ 1 - P g` is also a projector. -/
theorem IsProjector.one_sub {𝕜 G X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] {P : G → (X →L[𝕜] X)} (hP : IsProjector P) :
    IsProjector (fun g ↦ 1 - P g) := fun g ↦ by
  dsimp only
  rw [mul_sub (1 - P g) 1 (P g), mul_one, sub_mul (1 : X →L[𝕜] X) (P g) (P g), one_mul, hP g,
    sub_self, sub_zero]

/-- If `P` is an invariant projector for `V`, then `fun g ↦ 1 - P g` is also invariant for `V`. -/
theorem IsInvariantProjector.one_sub {𝕜 G X : Type*} [Group G] [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {V : G → G → (X →L[𝕜] X)} {P : G → (X →L[𝕜] X)} (hP : IsInvariantProjector V P) :
    IsInvariantProjector V (fun g ↦ 1 - P g) :=
  ⟨IsProjector.one_sub hP.1, fun g h ↦ by
    dsimp only
    rw [sub_mul (1 : X →L[𝕜] X) (P (h * g)) (V g h),
      mul_sub (V g h) (1 : X →L[𝕜] X) (P g), one_mul, mul_one, hP.2 g h]⟩

/-- A projector `P` and its complement `fun g ↦ 1 - P g` are mutually orthogonal. -/
theorem IsProjector.mutuallyOrthogonal_one_sub {𝕜 G X : Type*} [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {P : G → (X →L[𝕜] X)} (hP : IsProjector P) :
    MutuallyOrthogonalProjector P (fun g ↦ 1 - P g) := fun g ↦
  ⟨by dsimp only; rw [mul_sub (P g) (1 : X →L[𝕜] X) (P g), mul_one, hP g, sub_self],
   by dsimp only; rw [sub_mul (1 : X →L[𝕜] X) (P g) (P g), one_mul, hP g, sub_self]⟩

/-- The **projector of the units space** `g ↦ W g 1` associated to a partial cotranslation `W`. -/
def unitsSpaceProjector {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (W : G → G → (X →L[𝕜] X)) (g : G) : X →L[𝕜] X :=
  W g 1

/-- Definitional application of `unitsSpaceProjector`. -/
@[simp, grind =]
theorem unitsSpaceProjector_apply {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (W : G → G → (X →L[𝕜] X)) (g : G) :
    unitsSpaceProjector W g = W g 1 := rfl

/-- Composing `unitsSpaceProjector W (h * g)` on the left with `W g h` yields `W g h`. -/
theorem IsPartialCotranslation.unitsSpaceProjector_mul_apply {𝕜 G X : Type*} [Group G]
    [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {W : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W) (g h : G) :
    unitsSpaceProjector W (h * g) * W g h = W g h := by
  have h1 := hW g h 1; rw [one_mul] at h1; exact h1.symm

/-- Composing `W g h` on the right with `unitsSpaceProjector W g` yields `W g h`. -/
theorem IsPartialCotranslation.apply_mul_unitsSpaceProjector {𝕜 G X : Type*} [Group G]
    [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {W : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W) (g h : G) :
    W g h * unitsSpaceProjector W g = W g h := by
  have h1 := hW g 1 h; rw [mul_one, one_mul] at h1; exact h1.symm

/-- For any partial cotranslation `W`, `unitsSpaceProjector W` is an invariant projector
associated to `W`. -/
theorem IsPartialCotranslation.isInvariantProjector_unitsSpaceProjector
    {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {W : G → G → (X →L[𝕜] X)} (hW : IsPartialCotranslation W) :
    IsInvariantProjector W (unitsSpaceProjector W) :=
  ⟨hW.apply_one_mul_self, fun g h ↦
    (hW.unitsSpaceProjector_mul_apply g h).trans (hW.apply_mul_unitsSpaceProjector g h).symm⟩

/-- If `Function.uncurry W` is continuous, then `unitsSpaceProjector W` is continuous. -/
theorem continuous_unitsSpaceProjector {𝕜 G X : Type*} [Group G] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace G]
    {W : G → G → (X →L[𝕜] X)} (hcont : Continuous (Function.uncurry W)) :
    Continuous (unitsSpaceProjector W) :=
  hcont.comp (continuous_id.prodMk continuous_const)

/-- Multiplying a partial cotranslation `V` on the right by an invariant projector `P` produces a
partial cotranslation `fun g h ↦ V g h * P g`. -/
theorem IsPartialCotranslation.mul_invariantProjector {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {V : G → G → (X →L[𝕜] X)}
    {P : G → (X →L[𝕜] X)} (hV : IsPartialCotranslation V) (hP : IsInvariantProjector V P) :
    IsPartialCotranslation (fun g h ↦ V g h * P g) := by
  intro g h k
  calc
    V g (k * h) * P g = V g (k * h) * (P g * P g) := by rw [hP.1 g]
    _ = (V (h * g) k * V g h) * (P g * P g) := by rw [hV g h k]
    _ = V (h * g) k * (P (h * g) * V g h) * P g := by simp only [mul_assoc, hP.2 g h]
    _ = (V (h * g) k * P (h * g)) * (V g h * P g) := by simp only [mul_assoc]

/-- Continuity of `fun g h ↦ V g h * P g` when `V` and `P` are continuous. -/
theorem continuous_mul_invariantProjector {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace G]
    {V : G → G → (X →L[𝕜] X)} {P : G → (X →L[𝕜] X)}
    (hVcont : Continuous (Function.uncurry V)) (hPcont : Continuous P) :
    Continuous (Function.uncurry fun g h ↦ V g h * P g) :=
  hVcont.mul (hPcont.comp continuous_fst)

/-- For a continuous cotranslation `Z : Multiplicative ℝ → Multiplicative ℝ → (X →L[𝕜] X)ˣ`
(representing the flow of a linear nonautonomous differential equation) and a continuous invariant
projector `P`, `fun s t ↦ (Z s t : X →L[𝕜] X) * P s` is a continuous partial cotranslation. -/
theorem IsCotranslation.additive_mul_invariantProjector {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Z : Multiplicative ℝ → Multiplicative ℝ → (X →L[𝕜] X)ˣ}
    {P : Multiplicative ℝ → (X →L[𝕜] X)}
    (hZ : IsCotranslation Z)
    (hP : IsInvariantProjector (fun s t ↦ (Z s t : X →L[𝕜] X)) P)
    (hZcont : Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ ↦ (Z p.1 p.2 : X →L[𝕜] X)))
    (hPcont : Continuous P) :
    IsPartialCotranslation (fun s t ↦ (Z s t : X →L[𝕜] X) * P s) ∧
      Continuous (Function.uncurry fun s t ↦ (Z s t : X →L[𝕜] X) * P s) :=
  ⟨hZ.isPartialCotranslation.mul_invariantProjector hP,
    continuous_mul_invariantProjector hZcont hPcont⟩

/-- An invariant projector `P` for an additive cotranslation `Z` on `Multiplicative ℝ` commutes
with the two-parameter transition operator
`Φ t s := (Z (Multiplicative.ofAdd s) (Multiplicative.ofAdd (t - s)) : _)` in the sense
`P (Multiplicative.ofAdd t) * Φ t s = Φ t s * P (Multiplicative.ofAdd s)`. -/
theorem IsInvariantProjector.additive_transition_comm {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {Z : Multiplicative ℝ → Multiplicative ℝ → (X →L[𝕜] X)ˣ}
    {P : Multiplicative ℝ → (X →L[𝕜] X)}
    (hP : IsInvariantProjector (fun s t ↦ (Z s t : X →L[𝕜] X)) P) (t s : ℝ) :
    P (Multiplicative.ofAdd t) *
        (Z (Multiplicative.ofAdd s) (Multiplicative.ofAdd (t - s)) : X →L[𝕜] X) =
      (Z (Multiplicative.ofAdd s) (Multiplicative.ofAdd (t - s)) : X →L[𝕜] X) *
        P (Multiplicative.ofAdd s) := by
  have hmul : Multiplicative.ofAdd (t - s) * Multiplicative.ofAdd s = Multiplicative.ofAdd t := by
    change Multiplicative.ofAdd ((t - s) + s) = Multiplicative.ofAdd t; rw [sub_add_cancel]
  rw [← hmul]; exact hP.2 (Multiplicative.ofAdd s) (Multiplicative.ofAdd (t - s))

/-- The sum `fun g h ↦ W g h + V g h` of two mutually orthogonal partial cotranslations is a
partial cotranslation. -/
theorem IsPartialCotranslation.add_of_mutuallyOrthogonal {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    {W V : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (hV : IsPartialCotranslation V)
    (horth : MutuallyOrthogonalPartialCotranslation W V) :
    IsPartialCotranslation (fun g h ↦ W g h + V g h) := by
  intro g h k
  obtain ⟨hWV, hVW⟩ := horth g h k
  calc
    W g (k * h) + V g (k * h) = W (h * g) k * W g h + V (h * g) k * V g h := by
      rw [hW g h k, hV g h k]
    _ = W (h * g) k * W g h + W (h * g) k * V g h +
          (V (h * g) k * W g h + V (h * g) k * V g h) := by
      rw [hWV, hVW, add_zero, zero_add]
    _ = (W (h * g) k + V (h * g) k) * (W g h + V g h) := by
      rw [← mul_add, ← mul_add, ← add_mul]

/-- Continuity of the sum `fun g h ↦ W g h + V g h` of two continuous partial cotranslations. -/
theorem continuous_add_partialCotranslation {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace G]
    {W V : G → G → (X →L[𝕜] X)}
    (hWcont : Continuous (Function.uncurry W)) (hVcont : Continuous (Function.uncurry V)) :
    Continuous (Function.uncurry fun g h ↦ W g h + V g h) :=
  hWcont.add hVcont

/-- If `W` and `V` are mutually orthogonal partial cotranslations, then `unitsSpaceProjector W` is
an invariant projector for `fun g h ↦ W g h + V g h`. -/
theorem isInvariantProjector_unitsSpaceProjector_add {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    {W V : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (horth : MutuallyOrthogonalPartialCotranslation W V) :
    IsInvariantProjector (fun g h ↦ W g h + V g h) (unitsSpaceProjector W) := by
  refine ⟨hW.apply_one_mul_self, fun g h ↦ ?_⟩
  have h1 : W (h * g) 1 * V g h = 0 := (horth g h 1).1
  have h2 : V g h * W g 1 = 0 := by have h0 := (horth g 1 h).2; rwa [one_mul] at h0
  calc
    unitsSpaceProjector W (h * g) * (W g h + V g h) =
        unitsSpaceProjector W (h * g) * W g h + W (h * g) 1 * V g h := by
      rw [mul_add, unitsSpaceProjector_apply]
    _ = W g h * unitsSpaceProjector W g + V g h * W g 1 := by
      rw [h1, h2, add_zero, add_zero, hW.unitsSpaceProjector_mul_apply g h,
        hW.apply_mul_unitsSpaceProjector g h]
    _ = (W g h + V g h) * unitsSpaceProjector W g := by
      rw [add_mul, unitsSpaceProjector_apply]

/-- If `W` and `V` are mutually orthogonal partial cotranslations, then multiplying `W + V` on the
right by `unitsSpaceProjector W` recovers `W`. -/
theorem add_mul_unitsSpaceProjector_eq {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    {W V : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (horth : MutuallyOrthogonalPartialCotranslation W V)
    (g h : G) :
    (W g h + V g h) * unitsSpaceProjector W g = W g h := by
  have h2 : V (1 * g) h * W g 1 = 0 := (horth g 1 h).2
  rw [one_mul] at h2
  simp only [unitsSpaceProjector_apply, add_mul, h2, add_zero]
  exact hW.apply_mul_unitsSpaceProjector g h

/-- If `P` and `Q` are mutually orthogonal invariant projectors for a partial cotranslation `V`,
then `fun g h ↦ V g h * P g` and `fun g h ↦ V g h * Q g` are mutually orthogonal partial
cotranslations. -/
theorem MutuallyOrthogonalProjector.mul_partialCotranslation {𝕜 G X : Type*} [Group G]
    [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    {V : G → G → (X →L[𝕜] X)} {P Q : G → (X →L[𝕜] X)}
    (hP : IsInvariantProjector V P) (hQ : IsInvariantProjector V Q)
    (horth : MutuallyOrthogonalProjector P Q) :
    MutuallyOrthogonalPartialCotranslation (fun g h ↦ V g h * P g) (fun g h ↦ V g h * Q g) := by
  intro g h k
  obtain ⟨hPQ, hQP⟩ := horth g
  refine ⟨?_, ?_⟩
  · calc
      (V (h * g) k * P (h * g)) * (V g h * Q g) =
          V (h * g) k * (P (h * g) * V g h) * Q g := by simp only [mul_assoc]
      _ = V (h * g) k * V g h * (P g * Q g) := by simp only [hP.2 g h, mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero]
  · calc
      (V (h * g) k * Q (h * g)) * (V g h * P g) =
          V (h * g) k * (Q (h * g) * V g h) * P g := by simp only [mul_assoc]
      _ = V (h * g) k * V g h * (Q g * P g) := by simp only [hQ.2 g h, mul_assoc]
      _ = 0 := by rw [hQP, mul_zero]

/-! ### 3. Conjugation of partial cotranslations -/

/-- Two partial cotranslations `W, V : G → G → (X →L[𝕜] X)` are **conjugated** if there exists
`T : G → (X →L[𝕜] X)ˣ` such that `(T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)`
for all `g, h : G`. -/
def AreConjugatedPartialCotranslations {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    (W V : G → G → (X →L[𝕜] X)) : Prop :=
  ∃ T : G → (X →L[𝕜] X)ˣ, ∀ g h : G,
    (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)

/-- Two partial cotranslations `W, V : G → G → (X →L[𝕜] X)` are **continuously conjugated** if
they are continuous and conjugated by a map `T : G → (X →L[𝕜] X)ˣ` with both `T` and `T⁻¹`
continuous into `X →L[𝕜] X`. -/
def AreContinuouslyConjugatedPartialCotranslations {𝕜 G X : Type*} [Group G]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace G]
    (W V : G → G → (X →L[𝕜] X)) : Prop :=
  Continuous (Function.uncurry W) ∧ Continuous (Function.uncurry V) ∧
    ∃ T : G → (X →L[𝕜] X)ˣ,
      Continuous (fun g ↦ (T g : X →L[𝕜] X)) ∧
      Continuous (fun g ↦ (↑(T g)⁻¹ : X →L[𝕜] X)) ∧
      ∀ g h : G, (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)

/-- Two partial cotranslations `W, V : G → G → (X →L[𝕜] X)` are **boundedly conjugated** if they
are conjugated by a map `T : G → (X →L[𝕜] X)ˣ` with uniformly bounded operator norms
`‖(T g : X →L[𝕜] X)‖ ≤ C` and `‖(↑(T g)⁻¹ : X →L[𝕜] X)‖ ≤ C`. -/
def AreBoundedlyConjugatedPartialCotranslations {𝕜 G X : Type*} [Group G]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (W V : G → G → (X →L[𝕜] X)) : Prop :=
  ∃ T : G → (X →L[𝕜] X)ˣ,
    (∃ C : ℝ, ∀ g : G, ‖(T g : X →L[𝕜] X)‖ ≤ C ∧ ‖(↑(T g)⁻¹ : X →L[𝕜] X)‖ ≤ C) ∧
    ∀ g h : G, (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)

/-- Two partial cotranslations `W, V : G → G → (X →L[𝕜] X)` are **continuously and boundedly
conjugated** if there is a single conjugation `T` witnessing both continuous and bounded
conjugation. -/
def AreContinuouslyAndBoundedlyConjugatedPartialCotranslations {𝕜 G X : Type*} [Group G]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [TopologicalSpace G]
    (W V : G → G → (X →L[𝕜] X)) : Prop :=
  Continuous (Function.uncurry W) ∧ Continuous (Function.uncurry V) ∧
    ∃ T : G → (X →L[𝕜] X)ˣ,
      Continuous (fun g ↦ (T g : X →L[𝕜] X)) ∧
      Continuous (fun g ↦ (↑(T g)⁻¹ : X →L[𝕜] X)) ∧
      (∃ C : ℝ, ∀ g : G, ‖(T g : X →L[𝕜] X)‖ ≤ C ∧ ‖(↑(T g)⁻¹ : X →L[𝕜] X)‖ ≤ C) ∧
      ∀ g h : G, (T (h * g) : X →L[𝕜] X) * V g h = W g h * (T g : X →L[𝕜] X)

/-- Conjugating a map `W : G → G → (X →L[𝕜] X)` by `T : G → (X →L[𝕜] X)ˣ`:
`W_T g h = ↑(T (h * g))⁻¹ * W g h * T g`. -/
def conjugatePartialCotranslation {𝕜 G X : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) (g h : G) : X →L[𝕜] X :=
  (↑(T (h * g))⁻¹ : X →L[𝕜] X) * W g h * (T g : X →L[𝕜] X)

/-- Definitional application of `conjugatePartialCotranslation`. -/
@[simp, grind =]
theorem conjugatePartialCotranslation_apply {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) (g h : G) :
    conjugatePartialCotranslation W T g h =
      (↑(T (h * g))⁻¹ : X →L[𝕜] X) * W g h * (T g : X →L[𝕜] X) := rfl

/-- Conjugating by `fun g ↦ (T g)⁻¹` inverts `conjugatePartialCotranslation W T`. -/
theorem conjugatePartialCotranslation_inv {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) :
    conjugatePartialCotranslation (conjugatePartialCotranslation W T) (fun g ↦ (T g)⁻¹) = W := by
  ext g h
  simp only [conjugatePartialCotranslation_apply, inv_inv, mul_assoc, Units.mul_inv, mul_one]
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- If `W` is a partial cotranslation and `T : G → (X →L[𝕜] X)ˣ`, then
`conjugatePartialCotranslation W T` is a partial cotranslation. -/
theorem IsPartialCotranslation.conjugate {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {W : G → G → (X →L[𝕜] X)}
    (hW : IsPartialCotranslation W) (T : G → (X →L[𝕜] X)ˣ) :
    IsPartialCotranslation (conjugatePartialCotranslation W T) := fun g h k ↦ by
  simp only [conjugatePartialCotranslation_apply, mul_assoc k h g, hW g h k, mul_assoc]
  rw [← mul_assoc (T (h * g) : X →L[𝕜] X), Units.mul_inv, one_mul]

/-- `W` is conjugated to `conjugatePartialCotranslation W T` via `T`. -/
theorem areConjugatedPartialCotranslations_conjugate {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] (W : G → G → (X →L[𝕜] X))
    (T : G → (X →L[𝕜] X)ˣ) :
    AreConjugatedPartialCotranslations W (conjugatePartialCotranslation W T) :=
  ⟨T, fun g h ↦ by simp only [conjugatePartialCotranslation_apply, ← mul_assoc, Units.mul_inv,
    one_mul]⟩

/-- Multiplying on the left and right by units preserves `Module.finrank 𝕜 (LinearMap.range _)`. -/
private theorem finrank_range_unit_mul_mul_unit {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X]
    (u v : (X →L[𝕜] X)ˣ) (A : X →L[𝕜] X) :
    Module.finrank 𝕜 (LinearMap.range ((u : X →L[𝕜] X) * A * (v : X →L[𝕜] X)).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range A.toLinearMap) := by
  have hbij : ∀ w : (X →L[𝕜] X)ˣ, Function.Bijective (w : X →L[𝕜] X).toLinearMap := fun w ↦
    ⟨fun x y hxy ↦ by
      have h1 : ((w⁻¹ * w : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) x =
          ((w⁻¹ * w : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) y := congrArg (↑w⁻¹ : X →L[𝕜] X) hxy
      simpa using h1,
    fun y ↦ ⟨(↑w⁻¹ : X →L[𝕜] X) y, by
      have h1 : ((w * w⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) y = y := by simp
      exact h1⟩⟩
  let eu : X ≃ₗ[𝕜] X := LinearEquiv.ofBijective (u : X →L[𝕜] X).toLinearMap (hbij u)
  have hrange : LinearMap.range ((u : X →L[𝕜] X) * A * (v : X →L[𝕜] X)).toLinearMap =
      (LinearMap.range A.toLinearMap).map eu.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map,
      LinearEquiv.coe_coe, eu, LinearEquiv.ofBijective_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨A ((v : X →L[𝕜] X) x), ⟨(v : X →L[𝕜] X) x, rfl⟩, hx⟩, ?_⟩
    rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (hbij v).2 x
    exact ⟨z, rfl⟩
  rw [hrange]; exact eu.finrank_map_eq (LinearMap.range A.toLinearMap)

/-- Conjugation preserves `partialCotranslationRank`. -/
theorem partialCotranslationRank_conjugate {𝕜 G X : Type*} [Field 𝕜] [Group G] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X]
    (W : G → G → (X →L[𝕜] X)) (T : G → (X →L[𝕜] X)ˣ) :
    partialCotranslationRank (conjugatePartialCotranslation W T) = partialCotranslationRank W := by
  simp only [partialCotranslationRank, conjugatePartialCotranslation_apply]
  exact (congrArg
    (fun a ↦ Module.finrank 𝕜
      (LinearMap.range ((↑(T a)⁻¹ : X →L[𝕜] X) * W 1 1 * (T 1 : X →L[𝕜] X)).toLinearMap))
    (one_mul (1 : G))).trans (finrank_range_unit_mul_mul_unit (T 1)⁻¹ (T 1) (W 1 1))

/-- Continuity of `conjugatePartialCotranslation W T` when `W`, `T`, and `T⁻¹` are continuous. -/
theorem continuous_conjugatePartialCotranslation {𝕜 G X : Type*} [Group G]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {W : G → G → (X →L[𝕜] X)} {T : G → (X →L[𝕜] X)ˣ}
    (hWcont : Continuous (Function.uncurry W))
    (hTcont : Continuous (fun g ↦ (T g : X →L[𝕜] X)))
    (hTinv : Continuous (fun g ↦ (↑(T g)⁻¹ : X →L[𝕜] X))) :
    Continuous (Function.uncurry (conjugatePartialCotranslation W T)) := by
  change Continuous (fun p : G × G ↦
    ((↑(T (p.2 * p.1))⁻¹ : X →L[𝕜] X) * Function.uncurry W p) * (T p.1 : X →L[𝕜] X))
  exact ((hTinv.comp (continuous_snd.mul continuous_fst)).mul hWcont).mul
    (hTcont.comp continuous_fst)

/-- Conjugation preserves mutual orthogonality of partial cotranslations. -/
theorem MutuallyOrthogonalPartialCotranslation.conjugate {𝕜 G X : Type*} [Group G] [Semiring 𝕜]
    [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X] {W V : G → G → (X →L[𝕜] X)}
    (horth : MutuallyOrthogonalPartialCotranslation W V) (T : G → (X →L[𝕜] X)ˣ) :
    MutuallyOrthogonalPartialCotranslation
      (conjugatePartialCotranslation W T) (conjugatePartialCotranslation V T) := fun g h k ↦ by
  obtain ⟨hWV, hVW⟩ := horth g h k
  refine ⟨?_, ?_⟩
  · simp only [conjugatePartialCotranslation_apply, mul_assoc]
    rw [← mul_assoc (T (h * g) : X →L[𝕜] X), Units.mul_inv, one_mul,
      ← mul_assoc (W (h * g) k), hWV, zero_mul, mul_zero]
  · simp only [conjugatePartialCotranslation_apply, mul_assoc]
    rw [← mul_assoc (T (h * g) : X →L[𝕜] X), Units.mul_inv, one_mul,
      ← mul_assoc (V (h * g) k), hVW, zero_mul, mul_zero]

/-! ### 4. Euclidean normal form, uniform bounds, continuous diagonalization, and completion -/

/-- The orthogonal block-diagonal projector `diag(Id_r, 0)` on `EuclideanSpace 𝕜 (Fin d)`,
preserving the first `r` standard coordinates and annihilating the remaining coordinates. -/
noncomputable def euclideanOrthogonalProj (𝕜 : Type*) [RCLike 𝕜] (d r : ℕ) :
    EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < r then v i else 0)
      map_add' := fun u v ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

section EuclideanSpace

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical algebra equivalence between bounded operators on `EuclideanSpace 𝕜 (Fin d)` and
`Matrix (Fin d) (Fin d) 𝕜` with respect to the standard orthonormal basis. -/
noncomputable def euclideanCLMAlgEquivMatrix (d : ℕ) :
    (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ≃ₐ[𝕜]
      Matrix (Fin d) (Fin d) 𝕜 :=
  (Module.End.toContinuousLinearMap (𝕜 := 𝕜) (EuclideanSpace 𝕜 (Fin d))).symm.trans
    (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis)

/-- Canonical group isomorphism between `(EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ`
and `Matrix.GeneralLinearGroup (Fin d) 𝕜`. -/
noncomputable def euclideanCLMUnitsMulEquivGL (d : ℕ) :
    (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ ≃*
      Matrix.GeneralLinearGroup (Fin d) 𝕜 :=
  Units.mapEquiv (euclideanCLMAlgEquivMatrix (𝕜 := 𝕜) d).toMulEquiv

/-- Coordinate formula for `euclideanOrthogonalProj`. -/
@[simp, grind =]
theorem euclideanOrthogonalProj_apply_coord (d r : ℕ) (v : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) :
    (euclideanOrthogonalProj 𝕜 d r v) i = if i.1 < r then v i else 0 := rfl

/-- Action of `euclideanOrthogonalProj 𝕜 d r` on the `j`-th standard basis vector. -/
@[simp, grind =]
theorem euclideanOrthogonalProj_single (d r : ℕ) (j : Fin d) :
    euclideanOrthogonalProj 𝕜 d r (EuclideanSpace.single j 1) =
      if j.1 < r then EuclideanSpace.single j 1 else 0 := by
  ext i
  simp only [euclideanOrthogonalProj_apply_coord]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · have h0 : (EuclideanSpace.single j (1 : 𝕜)) i = 0 := by
      simp [EuclideanSpace.single, hij]
    simp only [h0, ite_self]; split_ifs
    · exact h0.symm
    · rfl

/-- `euclideanOrthogonalProj 𝕜 d r` is idempotent. -/
theorem euclideanOrthogonalProj_mul_self (d r : ℕ) :
    euclideanOrthogonalProj 𝕜 d r * euclideanOrthogonalProj 𝕜 d r =
      euclideanOrthogonalProj 𝕜 d r := by
  ext v i
  change (euclideanOrthogonalProj 𝕜 d r (euclideanOrthogonalProj 𝕜 d r v)) i =
    (euclideanOrthogonalProj 𝕜 d r v) i
  simp only [euclideanOrthogonalProj_apply_coord]
  split_ifs <;> rfl

/-- `euclideanOrthogonalProj 𝕜 d 0 = 0`. -/
@[simp]
theorem euclideanOrthogonalProj_zero (d : ℕ) :
    euclideanOrthogonalProj 𝕜 d 0 = 0 := by
  ext v i; simp

/-- When `d ≤ r`, `euclideanOrthogonalProj 𝕜 d r = 1`. -/
theorem euclideanOrthogonalProj_of_le {d r : ℕ} (hdr : d ≤ r) :
    euclideanOrthogonalProj 𝕜 d r = 1 := by
  ext v i; simp [Nat.lt_of_lt_of_le i.2 hdr]

/-- `euclideanOrthogonalProj 𝕜 d r` and `1 - euclideanOrthogonalProj 𝕜 d r` multiply to `0`. -/
theorem euclideanOrthogonalProj_mul_one_sub (d r : ℕ) :
    euclideanOrthogonalProj 𝕜 d r * (1 - euclideanOrthogonalProj 𝕜 d r) = 0 ∧
      (1 - euclideanOrthogonalProj 𝕜 d r) * euclideanOrthogonalProj 𝕜 d r = 0 := by
  constructor <;> simp [mul_sub, sub_mul, euclideanOrthogonalProj_mul_self]

/-- The range of `euclideanOrthogonalProj 𝕜 d r` has `finrank` equal to `min r d`. -/
theorem finrank_range_euclideanOrthogonalProj (d r : ℕ) :
    Module.finrank 𝕜 (LinearMap.range (euclideanOrthogonalProj 𝕜 d r).toLinearMap) = min r d := by
  let S : Set (Fin d) := {i : Fin d | i.1 < r}
  have hrange : LinearMap.range (euclideanOrthogonalProj 𝕜 d r).toLinearMap =
      Submodule.span 𝕜 (Set.range fun j : S ↦ EuclideanSpace.single j.1 (1 : 𝕜)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hexp : euclideanOrthogonalProj 𝕜 d r v =
          ∑ j : S, v j.1 • EuclideanSpace.single j.1 (1 : 𝕜) := by
        ext i
        rw [euclideanOrthogonalProj_apply_coord, WithLp.ofLp_sum, Finset.sum_apply]
        simp only [EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change (if i.1 < r then v i else 0) =
          ∑ b : S, v b.1 * Pi.single (M := fun _ ↦ 𝕜) b.1 (1 : 𝕜) i
        simp only [Pi.single_apply]
        by_cases hi : i.1 < r
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro b _ hb; simp [show i ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro b _; simp [show i ≠ b.1 from fun h ↦ hi (h ▸ b.2)]
      change (euclideanOrthogonalProj 𝕜 d r) v ∈ _
      rw [hexp]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨EuclideanSpace.single j.1 1,
        by simp [euclideanOrthogonalProj_single, show j.1.1 < r from j.2]⟩
  have hli : LinearIndependent 𝕜 (fun j : S ↦ EuclideanSpace.single j.1 (1 : 𝕜)) :=
    (EuclideanSpace.orthonormal_single.comp Subtype.val Subtype.val_injective).linearIndependent
  have hcard : Fintype.card S = (Finset.univ.filter (fun i : Fin d ↦ i.1 < r)).card := by simp [S]
  have hbij : (Finset.univ.filter (fun i : Fin d ↦ i.1 < r)).map Fin.valEmbedding =
      Finset.range (min r d) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ ⟨hi, i.2⟩, fun ⟨hmr, hmd⟩ ↦ ⟨⟨m, hmd⟩, hmr, rfl⟩⟩
  rw [hrange, finrank_span_eq_card hli, hcard, ← Finset.card_map Fin.valEmbedding, hbij,
    Finset.card_range]

/-- When `r ≤ d`, `euclideanOrthogonalProj 𝕜 d r` has rank `r`. -/
theorem finrank_range_euclideanOrthogonalProj_of_le {d r : ℕ} (hrd : r ≤ d) :
    Module.finrank 𝕜 (LinearMap.range (euclideanOrthogonalProj 𝕜 d r).toLinearMap) = r := by
  rw [finrank_range_euclideanOrthogonalProj (𝕜 := 𝕜), min_eq_left hrd]

/-- For an idempotent operator `A : X →L[𝕜] X`, `range A` and `ker A` are complementary. -/
private theorem isCompl_range_ker_of_mul_self {𝕜₀ X : Type*} [Ring 𝕜₀] [AddCommGroup X]
    [Module 𝕜₀ X] [TopologicalSpace X] {A : X →L[𝕜₀] X} (hA : A * A = A) :
    IsCompl (LinearMap.range A.toLinearMap) (LinearMap.ker A.toLinearMap) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨⟨x, rfl⟩, hy⟩
    rw [Submodule.mem_bot]
    have hy' : (A * A) x = 0 := hy
    rwa [hA] at hy'
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← add_sub_cancel (A x) x]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hx' : A x - (A * A) x = 0 := by rw [hA, sub_self]
    exact hx'

/-- Turn a `LinearEquiv` on a finite-dimensional normed space into a unit of `E →L[𝕜₀] E`. -/
private noncomputable def linearEquivToCLMUnit {𝕜₀ E : Type*} [NontriviallyNormedField 𝕜₀]
    [CompleteSpace 𝕜₀] [NormedAddCommGroup E] [NormedSpace 𝕜₀ E] [FiniteDimensional 𝕜₀ E]
    (e : E ≃ₗ[𝕜₀] E) : (E →L[𝕜₀] E)ˣ where
  val := e.toContinuousLinearEquiv.toContinuousLinearMap
  inv := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  val_inv := by ext x; exact e.apply_symm_apply x
  inv_val := by ext x; exact e.symm_apply_apply x

/-- Combine a basis `b₁` of `range A` (of size `n`) and a basis `b₂` of `ker A` (of size `d - n`)
for an idempotent `A` into a basis of `EuclideanSpace 𝕜 (Fin d)`. -/
private noncomputable def combineIdempotentBases {d n : ℕ}
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hA : A * A = A)
    (hn : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = n)
    (b₁ : Module.Basis (Fin n) 𝕜 (LinearMap.range A.toLinearMap))
    (b₂ : Module.Basis (Fin (d - n)) 𝕜 (LinearMap.ker A.toLinearMap)) :
    Module.Basis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
  have hcompl := isCompl_range_ker_of_mul_self hA
  have hn_le : n ≤ d := by
    have := Submodule.finrank_le (LinearMap.range A.toLinearMap)
    rw [hn, finrank_euclideanSpace_fin] at this; omega
  let v : Fin d → EuclideanSpace 𝕜 (Fin d) := fun i ↦
    if hi : i.1 < n then (b₁ ⟨i.1, hi⟩ : EuclideanSpace 𝕜 (Fin d))
    else (b₂ ⟨i.1 - n, by omega⟩ : EuclideanSpace 𝕜 (Fin d))
  have hli : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let s₁ := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < n), c i • v i
    let s₂ := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < n), c i • v i
    have hs₁_mem : s₁ ∈ LinearMap.range A.toLinearMap :=
      Submodule.sum_mem _ fun i hi ↦ by
        rw [Finset.mem_filter] at hi; simp only [v, hi.2, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (b₁ ⟨i.1, hi.2⟩).2
    have hs₂_mem : s₂ ∈ LinearMap.ker A.toLinearMap :=
      Submodule.sum_mem _ fun i hi ↦ by
        rw [Finset.mem_filter] at hi; simp only [v, hi.2, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (b₂ ⟨i.1 - n, by omega⟩).2
    have hsum : s₁ + s₂ = 0 := by rw [Finset.sum_filter_add_sum_filter_not]; exact hc
    have hs₁_zero : s₁ = 0 := by
      have hmem : s₁ ∈ LinearMap.range A.toLinearMap ⊓ LinearMap.ker A.toLinearMap :=
        ⟨hs₁_mem, by rw [eq_neg_of_add_eq_zero_left hsum]; exact Submodule.neg_mem _ hs₂_mem⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hs₂_zero : s₂ = 0 := by rwa [hs₁_zero, zero_add] at hsum
    have hc₁ : ∀ j : Fin n, c ⟨j.1, by omega⟩ = 0 := by
      refine Fintype.linearIndependent_iff.mp b₁.linearIndependent _ (Subtype.ext ?_)
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]; simp only [Submodule.coe_smul]
      have heq : (∑ j : Fin n, c ⟨j.1, by omega⟩ • (b₁ j : EuclideanSpace 𝕜 (Fin d))) = s₁ :=
        Finset.sum_nbij (fun j : Fin n ↦ (⟨j.1, by omega⟩ : Fin d))
          (fun j _ ↦ by simp [j.2]) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i hi ↦ by
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            exact ⟨⟨i.1, hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun j _ ↦ by simp [v, j.2])
      rw [heq, hs₁_zero]
    have hc₂ : ∀ k : Fin (d - n), c ⟨n + k.1, by omega⟩ = 0 := by
      refine Fintype.linearIndependent_iff.mp b₂.linearIndependent _ (Subtype.ext ?_)
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]; simp only [Submodule.coe_smul]
      have heq :
          (∑ k : Fin (d - n), c ⟨n + k.1, by omega⟩ • (b₂ k : EuclideanSpace 𝕜 (Fin d))) = s₂ :=
        Finset.sum_nbij (fun k : Fin (d - n) ↦ (⟨n + k.1, by omega⟩ : Fin d))
          (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
          (fun i hi ↦ by
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            have := i.2; have hi2 := hi.2
            exact ⟨⟨i.1 - n, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
              by ext; dsimp; omega⟩)
          (fun k _ ↦ by
            have hnot : ¬ n + k.1 < n := by omega
            have hk : (⟨n + k.1 - n, by omega⟩ : Fin (d - n)) = k :=
              Fin.ext (Nat.add_sub_cancel_left n k.1)
            simp only [v, hnot, ↓reduceDIte, hk])
      rw [heq, hs₂_zero]
    intro i; have := i.2; by_cases hi : i.1 < n
    · exact hc₁ ⟨i.1, hi⟩
    · have heq : i = ⟨n + (i.1 - n), by omega⟩ := by ext; dsimp; omega
      rw [heq]; exact hc₂ ⟨i.1 - n, by omega⟩
  exact basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)

/-- Diagonalizing an idempotent `A` using bases `b₁` of `range A` and `b₂` of `ker A`. -/
private noncomputable def unitOfIdempotentBases {d n : ℕ}
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hA : A * A = A) (hn : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = n)
    (b₁ : Module.Basis (Fin n) 𝕜 (LinearMap.range A.toLinearMap))
    (b₂ : Module.Basis (Fin (d - n)) 𝕜 (LinearMap.ker A.toLinearMap)) :
    (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ :=
  let b := combineIdempotentBases hA hn b₁ b₂
  linearEquivToCLMUnit ((EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.equiv b (Equiv.refl (Fin d)))

private theorem unitOfIdempotentBases_apply_single {d n : ℕ}
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hA : A * A = A) (hn : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = n)
    (b₁ : Module.Basis (Fin n) 𝕜 (LinearMap.range A.toLinearMap))
    (b₂ : Module.Basis (Fin (d - n)) 𝕜 (LinearMap.ker A.toLinearMap)) (i : Fin d) :
    (unitOfIdempotentBases hA hn b₁ b₂ :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (EuclideanSpace.single i 1) =
      if hi : i.1 < n then (b₁ ⟨i.1, hi⟩ : EuclideanSpace 𝕜 (Fin d))
      else (b₂ ⟨i.1 - n, by
        have := Submodule.finrank_le (LinearMap.range A.toLinearMap)
        rw [hn, finrank_euclideanSpace_fin] at this; omega⟩ : EuclideanSpace 𝕜 (Fin d)) := by
  have h1 : (unitOfIdempotentBases hA hn b₁ b₂ :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (EuclideanSpace.single i 1) =
    ((EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.equiv
      (combineIdempotentBases hA hn b₁ b₂) (Equiv.refl (Fin d)))
      (EuclideanSpace.single i 1) :=
    congrFun (LinearEquiv.coe_toContinuousLinearEquiv' _) (EuclideanSpace.single i 1)
  rw [h1, ← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis,
    Module.Basis.equiv_apply, Equiv.refl_apply]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ (by simp)) i

private theorem unitOfIdempotentBases_inv_apply_basis {d n : ℕ}
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hA : A * A = A) (hn : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = n)
    (b₁ : Module.Basis (Fin n) 𝕜 (LinearMap.range A.toLinearMap))
    (b₂ : Module.Basis (Fin (d - n)) 𝕜 (LinearMap.ker A.toLinearMap)) (i : Fin d) :
    (↑(unitOfIdempotentBases hA hn b₁ b₂)⁻¹ :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      ((unitOfIdempotentBases hA hn b₁ b₂ :
          EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single i 1)) = EuclideanSpace.single i 1 := by
  let u := unitOfIdempotentBases hA hn b₁ b₂
  have h1 : (↑(u⁻¹ * u) : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) = 1 := by
    rw [inv_mul_cancel, Units.val_one]
  exact (congrArg (fun T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) ↦
    T (EuclideanSpace.single i 1)) h1)

private theorem unitOfIdempotentBases_conj_eq {d n : ℕ}
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hA : A * A = A) (hn : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = n)
    (b₁ : Module.Basis (Fin n) 𝕜 (LinearMap.range A.toLinearMap))
    (b₂ : Module.Basis (Fin (d - n)) 𝕜 (LinearMap.ker A.toLinearMap)) :
    (↑(unitOfIdempotentBases hA hn b₁ b₂)⁻¹ :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) * A *
        (unitOfIdempotentBases hA hn b₁ b₂ :
          EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
      euclideanOrthogonalProj 𝕜 d n := by
  let u := unitOfIdempotentBases hA hn b₁ b₂
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.ext; intro i
  change (↑u⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (A ((u : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        ((EuclideanSpace.basisFun (Fin d) 𝕜).toBasis i))) =
    (euclideanOrthogonalProj 𝕜 d n) ((EuclideanSpace.basisFun (Fin d) 𝕜).toBasis i)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, euclideanOrthogonalProj_single]
  have hsingle := unitOfIdempotentBases_apply_single hA hn b₁ b₂ i
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceIte]
    have hmem : (u : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single i 1) ∈ LinearMap.range A.toLinearMap := by
      simp only [u, hsingle, hi, ↓reduceDIte]; exact (b₁ ⟨i.1, hi⟩).2
    rcases hmem with ⟨z, hz⟩
    have hfix : A ((u : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single i 1)) =
        (u : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
          (EuclideanSpace.single i 1) := by
      have hA2 : (A * A) z = A z := by rw [hA]
      rw [← hz]; exact hA2
    rw [hfix]; exact unitOfIdempotentBases_inv_apply_basis hA hn b₁ b₂ i
  · simp only [hi, ↓reduceIte]
    have hker : A ((u : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single i 1)) = 0 := by
      simp only [u, hsingle, hi, ↓reduceDIte]; exact (b₂ _).2
    rw [hker, map_zero]

/-- Every partial cotranslation
`W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))` is conjugated to a
partial cotranslation whose projector of the units space is constantly
`euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)`. -/
theorem IsPartialCotranslation.exists_conjugated_euclideanOrthogonalProj {G : Type*} [Group G]
    {d : ℕ} {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
      ∀ g : G, unitsSpaceProjector (conjugatePartialCotranslation W T) g =
        euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W) := by
  let r := partialCotranslationRank W
  have hr_eq : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (W g 1).toLinearMap) = r :=
    fun g ↦ (partialCotranslationRank_eq hW g 1).symm
  have hker_eq : ∀ g : G, Module.finrank 𝕜 (LinearMap.ker (W g 1).toLinearMap) = d - r := fun g ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker (W g 1).toLinearMap
    rw [hr_eq g, finrank_euclideanSpace_fin] at hrk; omega
  let T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦
    unitOfIdempotentBases (hW.apply_one_mul_self g) (hr_eq g)
      ((stdOrthonormalBasis 𝕜 (LinearMap.range (W g 1).toLinearMap)).reindex
        (finCongr (hr_eq g))).toBasis
      ((stdOrthonormalBasis 𝕜 (LinearMap.ker (W g 1).toLinearMap)).reindex
        (finCongr (hker_eq g))).toBasis
  refine ⟨T, fun g ↦ ?_⟩
  simp only [unitsSpaceProjector_apply, conjugatePartialCotranslation_apply, one_mul]
  exact unitOfIdempotentBases_conj_eq (hW.apply_one_mul_self g) (hr_eq g) _ _

/-- Operator-norm bounds `‖T‖ ≤ d` and `‖T⁻¹‖ ≤ d * M` for orthonormal-basis diagonalization. -/
private theorem norm_unitOfOrthonormalBases_le {d n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hA : A * A = A) (hn : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = n)
    (hAM : ‖A‖ ≤ M) (h1AM : ‖1 - A‖ ≤ M)
    (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range A.toLinearMap))
    (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker A.toLinearMap)) :
    ‖(unitOfIdempotentBases hA hn b₁.toBasis b₂.toBasis :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) ∧
      ‖(↑(unitOfIdempotentBases hA hn b₁.toBasis b₂.toBasis)⁻¹ :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M := by
  let T := unitOfIdempotentBases hA hn b₁.toBasis b₂.toBasis
  have hn_le : n ≤ d := by
    have := Submodule.finrank_le (LinearMap.range A.toLinearMap)
    rw [hn, finrank_euclideanSpace_fin] at this; omega
  have hsingle_norm : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : 𝕜)‖ = 1 :=
    fun i ↦ EuclideanSpace.orthonormal_single.1 i
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d)
    intro ζ
    have hζ_decomp : ζ = ∑ i : Fin d, ζ.ofLp i • EuclideanSpace.single i (1 : 𝕜) := by
      ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]
    have hcoord_le : ∀ i : Fin d, ‖ζ.ofLp i‖ ≤ ‖ζ‖ := fun i ↦ by
      have hinner : ⟪EuclideanSpace.single i (1 : 𝕜), ζ⟫_𝕜 = ζ.ofLp i := by
        rw [EuclideanSpace.inner_single_left]; simp
      calc ‖ζ.ofLp i‖ = ‖⟪EuclideanSpace.single i (1 : 𝕜), ζ⟫_𝕜‖ := by rw [hinner]
        _ ≤ ‖EuclideanSpace.single i (1 : 𝕜)‖ * ‖ζ‖ := norm_inner_le_norm _ _
        _ = ‖ζ‖ := by rw [hsingle_norm i, one_mul]
    have hT_single_norm : ∀ i : Fin d,
        ‖(T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
          (EuclideanSpace.single i 1)‖ = 1 := fun i ↦ by
      rw [unitOfIdempotentBases_apply_single]; split_ifs with hi
      · exact b₁.orthonormal.1 ⟨i.1, hi⟩
      · exact b₂.orthonormal.1 _
    calc ‖(T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ‖ =
          ‖∑ i : Fin d, ζ.ofLp i • (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
            (EuclideanSpace.single i 1)‖ := by
          conv_lhs => rw [hζ_decomp, map_sum]
          simp only [map_smul]
      _ ≤ ∑ i : Fin d, ‖ζ.ofLp i • (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
            (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖ζ.ofLp i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, hT_single_norm i, mul_one]
      _ ≤ ∑ _i : Fin d, ‖ζ‖ := Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = (d : ℝ) * ‖ζ‖ := by simp
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) (by linarith))
    intro ζ
    have h1Aζ_mem : (1 - A) ζ ∈ LinearMap.ker A.toLinearMap := by
      change A ((1 - A) ζ) = 0
      rw [sub_apply, one_apply_eq_self, map_sub]
      have hA2 : A ζ - (A * A) ζ = 0 := by rw [hA, sub_self]
      exact hA2
    let x₁ : LinearMap.range A.toLinearMap := ⟨A ζ, ⟨ζ, rfl⟩⟩
    let x₂ : LinearMap.ker A.toLinearMap := ⟨(1 - A) ζ, h1Aζ_mem⟩
    have hζ_split : ζ = (x₁ : EuclideanSpace 𝕜 (Fin d)) + (x₂ : EuclideanSpace 𝕜 (Fin d)) := by
      simp [x₁, x₂]
    have hx₁_sum : (x₁ : EuclideanSpace 𝕜 (Fin d)) =
        ∑ j : Fin n, b₁.repr x₁ j • (b₁ j : EuclideanSpace 𝕜 (Fin d)) := by
      conv_lhs => rw [← b₁.sum_repr x₁]
      rw [Submodule.coe_sum]; rfl
    have hx₂_sum : (x₂ : EuclideanSpace 𝕜 (Fin d)) =
        ∑ k : Fin (d - n), b₂.repr x₂ k • (b₂ k : EuclideanSpace 𝕜 (Fin d)) := by
      conv_lhs => rw [← b₂.sum_repr x₂]
      rw [Submodule.coe_sum]; rfl
    have hTinv_b₁ : ∀ j : Fin n,
        (↑T⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
          (b₁ j : EuclideanSpace 𝕜 (Fin d)) =
          EuclideanSpace.single (⟨j.1, by omega⟩ : Fin d) (1 : 𝕜) := by
      intro j
      have hsingle := unitOfIdempotentBases_apply_single hA hn b₁.toBasis b₂.toBasis ⟨j.1, by omega⟩
      simp only [j.2, ↓reduceDIte, OrthonormalBasis.coe_toBasis] at hsingle
      rw [← hsingle]
      exact unitOfIdempotentBases_inv_apply_basis hA hn b₁.toBasis b₂.toBasis ⟨j.1, by omega⟩
    have hTinv_b₂ : ∀ k : Fin (d - n),
        (↑T⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
          (b₂ k : EuclideanSpace 𝕜 (Fin d)) =
          EuclideanSpace.single (⟨n + k.1, by omega⟩ : Fin d) (1 : 𝕜) := by
      intro k
      have hnot : ¬ n + k.1 < n := by omega
      have hsingle := unitOfIdempotentBases_apply_single hA hn b₁.toBasis b₂.toBasis
        ⟨n + k.1, by omega⟩
      simp only [hnot, ↓reduceDIte, OrthonormalBasis.coe_toBasis] at hsingle
      have hk_eq : (⟨(n + k.1) - n, by omega⟩ : Fin (d - n)) = k := by ext; dsimp; omega
      rw [hk_eq] at hsingle; rw [← hsingle]
      exact unitOfIdempotentBases_inv_apply_basis hA hn b₁.toBasis b₂.toBasis ⟨n + k.1, by omega⟩
    have hcoeff₁ : ∀ j : Fin n, ‖b₁.repr x₁ j‖ ≤ M * ‖ζ‖ := fun j ↦ by
      rw [OrthonormalBasis.repr_apply_apply]
      calc ‖⟪b₁ j, x₁⟫_𝕜‖ ≤ ‖b₁ j‖ * ‖x₁‖ := norm_inner_le_norm _ _
        _ ≤ ‖A‖ * ‖ζ‖ := by rw [b₁.orthonormal.1 j, one_mul]; exact A.le_opNorm ζ
        _ ≤ M * ‖ζ‖ := mul_le_mul_of_nonneg_right hAM (norm_nonneg ζ)
    have hcoeff₂ : ∀ k : Fin (d - n), ‖b₂.repr x₂ k‖ ≤ M * ‖ζ‖ := fun k ↦ by
      rw [OrthonormalBasis.repr_apply_apply]
      calc ‖⟪b₂ k, x₂⟫_𝕜‖ ≤ ‖b₂ k‖ * ‖x₂‖ := norm_inner_le_norm _ _
        _ ≤ ‖1 - A‖ * ‖ζ‖ := by rw [b₂.orthonormal.1 k, one_mul]; exact (1 - A).le_opNorm ζ
        _ ≤ M * ‖ζ‖ := mul_le_mul_of_nonneg_right h1AM (norm_nonneg ζ)
    let u₁ : EuclideanSpace 𝕜 (Fin d) :=
      ∑ j : Fin n, b₁.repr x₁ j • EuclideanSpace.single (⟨j.1, by omega⟩ : Fin d) (1 : 𝕜)
    let u₂ : EuclideanSpace 𝕜 (Fin d) :=
      ∑ k : Fin (d - n), b₂.repr x₂ k • EuclideanSpace.single (⟨n + k.1, by omega⟩ : Fin d) (1 : 𝕜)
    have hTinv_expand :
        (↑T⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ = u₁ + u₂ := by
      dsimp only [u₁, u₂]
      conv_lhs => rw [hζ_split, map_add, hx₁_sum, hx₂_sum, map_sum, map_sum]
      simp only [map_smul, hTinv_b₁, hTinv_b₂]
    calc ‖(↑T⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ‖ = ‖u₁ + u₂‖ := by
          rw [hTinv_expand]
      _ ≤ (∑ j : Fin n, ‖b₁.repr x₁ j • EuclideanSpace.single (⟨j.1, by omega⟩ : Fin d) (1 : 𝕜)‖) +
            (∑ k : Fin (d - n),
              ‖b₂.repr x₂ k • EuclideanSpace.single (⟨n + k.1, by omega⟩ : Fin d) (1 : 𝕜)‖) :=
          le_trans (norm_add_le u₁ u₂) (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ = (∑ j : Fin n, ‖b₁.repr x₁ j‖) + (∑ k : Fin (d - n), ‖b₂.repr x₂ k‖) := by
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_smul, hsingle_norm, mul_one]
      _ ≤ (∑ _j : Fin n, M * ‖ζ‖) + (∑ _k : Fin (d - n), M * ‖ζ‖) :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hcoeff₁ j)
            (Finset.sum_le_sum fun k _ ↦ hcoeff₂ k)
      _ = ((n : ℝ) + ((d - n : ℕ) : ℝ)) * (M * ‖ζ‖) := by simp [add_mul]
      _ = ((d : ℝ) * M) * ‖ζ‖ := by
          have hd_eq : (n : ℝ) + ((d - n : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast Nat.add_sub_of_le hn_le
          rw [hd_eq, mul_assoc]

/-- If `P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))` is a projector of
constant rank `n` and `M ≥ 1` satisfies `‖P g‖ ≤ M` and `‖1 - P g‖ ≤ M` for all `g : G`, then
there exists `T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ` diagonalizing
`P g` to `euclideanOrthogonalProj 𝕜 d n` with `‖(T g : _)‖ ≤ d` and `‖(↑(T g)⁻¹ : _)‖ ≤ d * M`. -/
theorem IsProjector.exists_bounded_euclideanOrthogonalProj {G : Type*} {d n : ℕ} {M : ℝ}
    (hM : 1 ≤ M) {P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hP : IsProjector P) (hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n)
    (hbound : ∀ g : G, ‖P g‖ ≤ M ∧ ‖1 - P g‖ ≤ M) :
    ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
      (∀ g : G, (↑(T g)⁻¹ : _) * P g * (T g : _) = euclideanOrthogonalProj 𝕜 d n) ∧
      (∀ g : G, ‖(T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) ∧
        ‖(↑(T g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M) := by
  have hker_eq : ∀ g : G, Module.finrank 𝕜 (LinearMap.ker (P g).toLinearMap) = d - n := fun g ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker (P g).toLinearMap
    rw [hn g, finrank_euclideanSpace_fin] at hrk; omega
  let b₁ : ∀ g : G, OrthonormalBasis (Fin n) 𝕜 (LinearMap.range (P g).toLinearMap) := fun g ↦
    (stdOrthonormalBasis 𝕜 (LinearMap.range (P g).toLinearMap)).reindex (finCongr (hn g))
  let b₂ : ∀ g : G, OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker (P g).toLinearMap) := fun g ↦
    (stdOrthonormalBasis 𝕜 (LinearMap.ker (P g).toLinearMap)).reindex (finCongr (hker_eq g))
  let T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦
    unitOfIdempotentBases (hP g) (hn g) (b₁ g).toBasis (b₂ g).toBasis
  exact ⟨T, fun g ↦ unitOfIdempotentBases_conj_eq (hP g) (hn g) _ _, fun g ↦
    norm_unitOfOrthonormalBases_le hM (hP g) (hn g) (hbound g).1 (hbound g).2 (b₁ g) (b₂ g)⟩

/-- If a partial cotranslation `W` on `EuclideanSpace 𝕜 (Fin d)` has uniformly bounded units space
projector `W g 1` and complement `1 - W g 1`, then `W` is boundedly conjugated to a partial
cotranslation whose units space projector is constantly
`euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)`. -/
theorem IsPartialCotranslation.exists_boundedlyConjugated_euclideanOrthogonalProj
    {G : Type*} [Group G] {d : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hbound : ∀ g : G, ‖W g 1‖ ≤ M ∧ ‖1 - W g 1‖ ≤ M) :
    ∃ W' : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsPartialCotranslation W' ∧ AreBoundedlyConjugatedPartialCotranslations W W' ∧
      ∀ g : G, unitsSpaceProjector W' g =
        euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W) := by
  have hP : IsProjector (unitsSpaceProjector W) := hW.apply_one_mul_self
  have hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (unitsSpaceProjector W g).toLinearMap) =
      partialCotranslationRank W := fun g ↦ (partialCotranslationRank_eq hW g 1).symm
  obtain ⟨T, hTconj, hTnorm⟩ := hP.exists_bounded_euclideanOrthogonalProj hM hn hbound
  refine ⟨conjugatePartialCotranslation W T, hW.conjugate T, ?_, fun g ↦ ?_⟩
  · refine ⟨T, ⟨max (d : ℝ) ((d : ℝ) * M), fun g ↦ ?_⟩, fun g h ↦ ?_⟩
    · exact ⟨le_trans (hTnorm g).1 (le_max_left _ _), le_trans (hTnorm g).2 (le_max_right _ _)⟩
    · simp only [conjugatePartialCotranslation_apply, ← mul_assoc, Units.mul_inv, one_mul]
  · simp only [unitsSpaceProjector_apply, conjugatePartialCotranslation_apply, one_mul]
    exact hTconj g

end EuclideanSpace

/-- Diagonalization of `P` to `euclideanOrthogonalProj 𝕜 d n` via orthonormal bases of
`range (P g)` and `ker (P g)`. -/
def IsOrthonormalDiagonalizingMap (𝕜 : Type*) [RCLike 𝕜] {d n : ℕ} {G : Type*}
    (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))
    (hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n)
    (T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) : Prop :=
  (∀ g : G, (↑(T g)⁻¹ : _) * P g * (T g : _) = euclideanOrthogonalProj 𝕜 d n) ∧
  (∀ g : G,
    ∃ (b₁ : OrthonormalBasis (Fin n) 𝕜 (LinearMap.range (P g).toLinearMap))
      (b₂ : OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker (P g).toLinearMap)),
      ∀ i : Fin d, (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single i 1) =
        if hi : i.1 < n then (b₁ ⟨i.1, hi⟩ : EuclideanSpace 𝕜 (Fin d))
        else (b₂ ⟨i.1 - n, by
          have := Submodule.finrank_le (LinearMap.range (P g).toLinearMap)
          rw [hn g, finrank_euclideanSpace_fin] at this; omega⟩ : EuclideanSpace 𝕜 (Fin d)))

/-- Conjecture on continuous orthonormal diagonalization: for every continuous projector
`P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))` of constant rank `n`, there
exists a continuous map `T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ`
(with continuous inverse) diagonalizing `P g` to `euclideanOrthogonalProj 𝕜 d n` via orthonormal
bases of `range (P g)` and `ker (P g)`. -/
def ContinuousProjectorOrthonormalDiagonalizationConjecture
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (G : Type*) [TopologicalSpace G] : Prop :=
  ∀ (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))
    (_hP : IsProjector P) (_hPcont : Continuous P) (n : ℕ)
    (hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n),
    ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
      Continuous (fun g ↦ (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
      Continuous (fun g ↦ (↑(T g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
      IsOrthonormalDiagonalizingMap 𝕜 P hn T

/-- Definitional unfolding of `ContinuousProjectorOrthonormalDiagonalizationConjecture`. -/
theorem continuousProjectorOrthonormalDiagonalizationConjecture_def
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (G : Type*) [TopologicalSpace G] :
    ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G ↔
      ∀ (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))
        (_hP : IsProjector P) (_hPcont : Continuous P) (n : ℕ)
        (hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n),
        ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
          Continuous (fun g ↦ (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
          Continuous
            (fun g ↦ (↑(T g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
          IsOrthonormalDiagonalizingMap 𝕜 P hn T := Iff.rfl

/-- Characterization of `ContinuousProjectorOrthonormalDiagonalizationConjecture` in terms of
continuity of `T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ`. -/
theorem continuousProjectorOrthonormalDiagonalizationConjecture_iff
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (G : Type*) [TopologicalSpace G] :
    ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G ↔
      ∀ (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))
        (_hP : IsProjector P) (_hPcont : Continuous P) (n : ℕ)
        (hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (P g).toLinearMap) = n),
        ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
          Continuous T ∧ IsOrthonormalDiagonalizingMap 𝕜 P hn T := by
  refine ⟨fun h P hP hPcont n hn ↦ ?_, fun h P hP hPcont n hn ↦ ?_⟩
  · obtain ⟨T, h1, h2, h3⟩ := h P hP hPcont n hn; exact ⟨T, Units.continuous_iff.mpr ⟨h1, h2⟩, h3⟩
  · obtain ⟨T, hT, h3⟩ := h P hP hPcont n hn
    exact ⟨T, (Units.continuous_iff.mp hT).1, (Units.continuous_iff.mp hT).2, h3⟩

/-- For any discrete topological space `G`,
`ContinuousProjectorOrthonormalDiagonalizationConjecture` holds unconditionally since continuity is
automatic (Section 5, Remark 5.21 / line 1525). -/
theorem continuousProjectorOrthonormalDiagonalizationConjecture_of_discreteTopology
    (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G := by
  intro P hP _ n hn
  have hker : ∀ g : G, Module.finrank 𝕜 (LinearMap.ker (P g).toLinearMap) = d - n := fun g ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker (P g).toLinearMap
    rw [hn g, finrank_euclideanSpace_fin] at hrk; omega
  let b₁ : ∀ g : G, OrthonormalBasis (Fin n) 𝕜 (LinearMap.range (P g).toLinearMap) := fun g ↦
    (stdOrthonormalBasis 𝕜 (LinearMap.range (P g).toLinearMap)).reindex (finCongr (hn g))
  let b₂ : ∀ g : G, OrthonormalBasis (Fin (d - n)) 𝕜 (LinearMap.ker (P g).toLinearMap) := fun g ↦
    (stdOrthonormalBasis 𝕜 (LinearMap.ker (P g).toLinearMap)).reindex (finCongr (hker g))
  let T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦
    unitOfIdempotentBases (hP g) (hn g) (b₁ g).toBasis (b₂ g).toBasis
  exact ⟨T, continuous_of_discreteTopology, continuous_of_discreteTopology,
    fun g ↦ unitOfIdempotentBases_conj_eq (hP g) (hn g) _ _,
    fun g ↦ ⟨b₁ g, b₂ g, fun i ↦ by
      simpa [T] using unitOfIdempotentBases_apply_single (hP g) (hn g) (b₁ g).toBasis (b₂ g).toBasis
        i⟩⟩

section EuclideanSpace

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Conditional on `ContinuousProjectorOrthonormalDiagonalizationConjecture`, every continuous
partial cotranslation on `EuclideanSpace 𝕜 (Fin d)` is continuously conjugated to a partial
cotranslation whose units space projector is constantly
`euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)`. -/
theorem IsPartialCotranslation.exists_continuouslyConjugated_euclideanOrthogonalProj
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (hConj : ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G)
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W)) :
    ∃ T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ,
      Continuous (fun g ↦ (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
      Continuous (fun g ↦ (↑(T g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
      AreContinuouslyConjugatedPartialCotranslations W (conjugatePartialCotranslation W T) ∧
      ∀ g : G, unitsSpaceProjector (conjugatePartialCotranslation W T) g =
        euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W) := by
  have hPcont : Continuous (unitsSpaceProjector W) :=
    continuous_unitsSpaceProjector (W := W) hWcont
  obtain ⟨T, hTcont, hTinv, hTdiag, _⟩ := hConj (unitsSpaceProjector W) hW.apply_one_mul_self
    hPcont (partialCotranslationRank W) (fun g ↦ (partialCotranslationRank_eq hW g 1).symm)
  refine ⟨T, hTcont, hTinv,
    ⟨hWcont, continuous_conjugatePartialCotranslation hWcont hTcont hTinv, T, hTcont, hTinv,
      fun g h ↦ by simp only [conjugatePartialCotranslation_apply, ← mul_assoc, Units.mul_inv,
        one_mul]⟩,
    fun g ↦ by
      simp only [unitsSpaceProjector_apply, conjugatePartialCotranslation_apply, one_mul]
      exact hTdiag g⟩

/-- Conditional on `ContinuousProjectorOrthonormalDiagonalizationConjecture`, if the units space
projector of a continuous partial cotranslation `W` and its complement are uniformly bounded, then
`W` is continuously and boundedly conjugated to a partial cotranslation whose units space
projector is constantly `euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)`. -/
theorem IsPartialCotranslation.exists_continuouslyAndBoundedlyConjugated_euclideanOrthogonalProj
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hConj : ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G)
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W))
    (hbound : ∀ g : G, ‖W g 1‖ ≤ M ∧ ‖1 - W g 1‖ ≤ M) :
    ∃ W' : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsPartialCotranslation W' ∧ AreContinuouslyAndBoundedlyConjugatedPartialCotranslations W W' ∧
      ∀ g : G, unitsSpaceProjector W' g =
        euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W) := by
  let r := partialCotranslationRank W
  have hP : IsProjector (unitsSpaceProjector W) := hW.apply_one_mul_self
  have hPcont : Continuous (unitsSpaceProjector W) :=
    continuous_unitsSpaceProjector (W := W) hWcont
  have hn : ∀ g : G, Module.finrank 𝕜 (LinearMap.range (unitsSpaceProjector W g).toLinearMap) = r :=
    fun g ↦ (partialCotranslationRank_eq hW g 1).symm
  obtain ⟨T, hTcont, hTinv, hTdiag, hTbases⟩ := hConj (unitsSpaceProjector W) hP hPcont r hn
  have hTnorm : ∀ g : G,
      ‖(T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) ∧
      ‖(↑(T g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M := by
    intro g; obtain ⟨b₁, b₂, hb⟩ := hTbases g
    have hTeq : T g = unitOfIdempotentBases (hP g) (hn g) b₁.toBasis b₂.toBasis := by
      apply Units.ext; apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.ext; intro i
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      change (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
          (EuclideanSpace.single i 1) =
        (unitOfIdempotentBases (hP g) (hn g) b₁.toBasis b₂.toBasis :
          EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) (EuclideanSpace.single i 1)
      rw [hb i, unitOfIdempotentBases_apply_single]; rfl
    simpa [hTeq] using norm_unitOfOrthonormalBases_le hM (hP g) (hn g)
      (hbound g).1 (hbound g).2 b₁ b₂
  refine ⟨conjugatePartialCotranslation W T, hW.conjugate T,
    ⟨hWcont, continuous_conjugatePartialCotranslation hWcont hTcont hTinv, T, hTcont, hTinv,
      ⟨max (d : ℝ) ((d : ℝ) * M), fun g ↦
        ⟨le_trans (hTnorm g).1 (le_max_left _ _), le_trans (hTnorm g).2 (le_max_right _ _)⟩⟩,
      fun g h ↦ by simp only [conjugatePartialCotranslation_apply, ← mul_assoc, Units.mul_inv,
        one_mul]⟩,
    fun g ↦ by
      simp only [unitsSpaceProjector_apply, conjugatePartialCotranslation_apply, one_mul]
      exact hTdiag g⟩

/-- Helper: pulling back the orthogonal block-diagonal complement `1 - euclideanOrthogonalProj`
along `T⁻¹` produces a mutually orthogonal complement `V` with
`partialCotranslationRank (W + V) = d`. -/
private theorem completion_data_of_euclideanOrthogonalProj {G : Type*} [Group G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W)
    (T : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
    (hproj : ∀ g : G, unitsSpaceProjector (conjugatePartialCotranslation W T) g =
      euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)) :
    let V := conjugatePartialCotranslation
      (fun _ _ ↦ 1 - euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)) (fun g ↦ (T g)⁻¹)
    IsPartialCotranslation V ∧ MutuallyOrthogonalPartialCotranslation W V ∧
      partialCotranslationRank (fun g h ↦ W g h + V g h) = d := by
  intro V
  let r := partialCotranslationRank W
  let W' : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) :=
    conjugatePartialCotranslation W T
  let V' : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) :=
    fun _ _ ↦ 1 - euclideanOrthogonalProj 𝕜 d r
  let Tinv : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦ (T g)⁻¹
  have hW' : IsPartialCotranslation W' := hW.conjugate T
  have hP0 : (1 - euclideanOrthogonalProj 𝕜 d r) * (1 - euclideanOrthogonalProj 𝕜 d r) =
      1 - euclideanOrthogonalProj 𝕜 d r := by
    simp [sub_mul, mul_sub, euclideanOrthogonalProj_mul_self]
  have hV' : IsPartialCotranslation V' := fun _ _ _ ↦ hP0.symm
  have horth' : MutuallyOrthogonalPartialCotranslation W' V' := by
    intro g h k
    obtain ⟨h01, h10⟩ := euclideanOrthogonalProj_mul_one_sub (𝕜 := 𝕜) d r
    refine ⟨?_, ?_⟩
    · calc W' (h * g) k * V' g h =
            (W' (h * g) k * unitsSpaceProjector W' (h * g)) *
              (1 - euclideanOrthogonalProj 𝕜 d r) := by
            rw [hW'.apply_mul_unitsSpaceProjector (h * g) k]
        _ = W' (h * g) k * (euclideanOrthogonalProj 𝕜 d r *
              (1 - euclideanOrthogonalProj 𝕜 d r)) := by rw [hproj (h * g), mul_assoc]
        _ = 0 := by rw [h01, mul_zero]
    · calc V' (h * g) k * W' g h =
            (1 - euclideanOrthogonalProj 𝕜 d r) *
              (unitsSpaceProjector W' (h * g) * W' g h) := by
            rw [hW'.unitsSpaceProjector_mul_apply g h]
        _ = ((1 - euclideanOrthogonalProj 𝕜 d r) *
              euclideanOrthogonalProj 𝕜 d r) * W' g h := by rw [hproj (h * g), ← mul_assoc]
        _ = 0 := by rw [h10, zero_mul]
  have hW_recover : conjugatePartialCotranslation W' Tinv = W :=
    conjugatePartialCotranslation_inv W T
  have hsum_eq : (fun g h ↦ W g h + V g h) =
      conjugatePartialCotranslation (fun g h ↦ W' g h + V' g h) Tinv := by
    ext g h
    have hW_gh : W g h = conjugatePartialCotranslation W' Tinv g h :=
      congrFun (congrFun hW_recover.symm g) h
    rw [hW_gh]; simp only [V, V', Tinv, r, conjugatePartialCotranslation_apply, mul_add, add_mul]
  have hrank' : partialCotranslationRank (fun g h ↦ W' g h + V' g h) = d := by
    have h1 : W' 1 1 + V' 1 1 = 1 := by
      change unitsSpaceProjector W' 1 + (1 - euclideanOrthogonalProj 𝕜 d r) = 1
      rw [hproj 1, add_sub_cancel]
    unfold partialCotranslationRank
    rw [show (fun g h ↦ W' g h + V' g h) 1 1 = W' 1 1 + V' 1 1 from rfl, h1,
      ContinuousLinearMap.toLinearMap_one, LinearMap.range_eq_top.mpr Function.surjective_id,
      finrank_top, finrank_euclideanSpace_fin]
  refine ⟨hV'.conjugate Tinv, ?_, ?_⟩
  · rw [← hW_recover]; exact horth'.conjugate Tinv
  · rw [hsum_eq, partialCotranslationRank_conjugate, hrank']

/-- Turn a rank-`d` partial cotranslation `S` on `EuclideanSpace 𝕜 (Fin d)` into a genuine
cotranslation `Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ`. -/
private noncomputable def cotranslationOfFullRank {G : Type*} [Group G] {d : ℕ}
    {S : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hS : IsPartialCotranslation S) (hrank : partialCotranslationRank S = d) :
    {Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ //
      IsCotranslation Z ∧ ∀ g h : G, (Z g h : _) = S g h} := by
  have hbij : ∀ g h : G, Function.Bijective (S g h).toLinearMap := fun g h ↦ by
    have hfin : Module.finrank 𝕜 (LinearMap.range (S g h).toLinearMap) =
        Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
      rw [← partialCotranslationRank_eq hS g h, hrank, finrank_euclideanSpace_fin]
    have hsurj : Function.Surjective (S g h).toLinearMap :=
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g h ↦
    linearEquivToCLMUnit (LinearEquiv.ofBijective (S g h).toLinearMap (hbij g h))
  have hZval : ∀ g h : G,
      (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) = S g h := by
    intro g h; apply ContinuousLinearMap.ext; intro x
    exact congrFun (LinearEquiv.coe_toContinuousLinearEquiv'
      (LinearEquiv.ofBijective (S g h).toLinearMap (hbij g h))) x
  refine ⟨Z, fun g h k ↦ ?_, hZval⟩
  apply Units.ext; rw [Units.val_mul, hZval, hZval, hZval, hS g h k]

/-- Every partial cotranslation
`W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))` is completable to a
cotranslation `Z` via a mutually orthogonal complement `V`. -/
theorem IsPartialCotranslation.exists_completion_cotranslation {G : Type*} [Group G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ (V : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))
      (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ),
      IsPartialCotranslation V ∧ MutuallyOrthogonalPartialCotranslation W V ∧
      partialCotranslationRank (fun g h ↦ W g h + V g h) = d ∧
      IsCotranslation Z ∧ ∀ g h : G, (Z g h : _) = W g h + V g h := by
  obtain ⟨T, hTproj⟩ := hW.exists_conjugated_euclideanOrthogonalProj
  obtain ⟨hV, horth, hrank⟩ := completion_data_of_euclideanOrthogonalProj hW T hTproj
  obtain ⟨Z, hZ, hZval⟩ := cotranslationOfFullRank (hW.add_of_mutuallyOrthogonal hV horth) hrank
  exact ⟨_, Z, hV, horth, hrank, hZ, hZval⟩

/-- Continuous completion of a continuous partial cotranslation `W` on `EuclideanSpace 𝕜 (Fin d)`
to a continuous cotranslation `Z`, conditional on
`ContinuousProjectorOrthonormalDiagonalizationConjecture`. -/
theorem IsPartialCotranslation.exists_continuous_completion_cotranslation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (hConj : ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G)
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W)) :
    ∃ (V : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))
      (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ),
      IsPartialCotranslation V ∧ Continuous (Function.uncurry V) ∧
      MutuallyOrthogonalPartialCotranslation W V ∧
      partialCotranslationRank (fun g h ↦ W g h + V g h) = d ∧ IsCotranslation Z ∧
      Continuous (fun p : G × G ↦
        (Z p.1 p.2 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
      ∀ g h : G, (Z g h : _) = W g h + V g h := by
  obtain ⟨T, hTcont, hTinv, _, hTproj⟩ :=
    hW.exists_continuouslyConjugated_euclideanOrthogonalProj hConj hWcont
  obtain ⟨hV, horth, hrank⟩ := completion_data_of_euclideanOrthogonalProj hW T hTproj
  let V' : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) :=
    fun _ _ ↦ 1 - euclideanOrthogonalProj 𝕜 d (partialCotranslationRank W)
  let Tinv : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦ (T g)⁻¹
  have hVcont : Continuous (Function.uncurry (conjugatePartialCotranslation V' Tinv)) := by
    have hTinv_inv : Continuous (fun g ↦
        (↑(Tinv g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) := by
      have heq : (fun g ↦ (↑(Tinv g)⁻¹ : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) =
          fun g ↦ (T g : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) :=
        funext fun g ↦ by simp [Tinv]
      rw [heq]; exact hTcont
    exact continuous_conjugatePartialCotranslation
      (continuous_const : Continuous (Function.uncurry V')) hTinv hTinv_inv
  obtain ⟨Z, hZ, hZval⟩ := cotranslationOfFullRank (hW.add_of_mutuallyOrthogonal hV horth) hrank
  have hZcont : Continuous (fun p : G × G ↦
      (Z p.1 p.2 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) := by
    have heq :
        (fun p : G × G ↦ (Z p.1 p.2 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) =
          fun p : G × G ↦ W p.1 p.2 + conjugatePartialCotranslation V' Tinv p.1 p.2 :=
      funext fun p ↦ hZval p.1 p.2
    rw [heq]; exact hWcont.add hVcont
  exact ⟨conjugatePartialCotranslation V' Tinv, Z, hV, hVcont, horth, hrank, hZ, hZcont, hZval⟩

/-- Helper deriving invariant-projector factorization from an orthogonal completion. -/
private theorem factor_of_completion {G : Type*} [Group G] {d : ℕ}
    {W V : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    {Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ}
    (hW : IsPartialCotranslation W) (horth : MutuallyOrthogonalPartialCotranslation W V)
    (hZval : ∀ g h : G, (Z g h : _) = W g h + V g h) :
    IsInvariantProjector (fun g h ↦ (Z g h : _)) (unitsSpaceProjector W) ∧
      ∀ g h : G, W g h = (Z g h : _) * unitsSpaceProjector W g := by
  have heq :
      (fun g h ↦ (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) =
        (fun g h ↦ W g h + V g h) := by funext g h; exact hZval g h
  refine ⟨?_, fun g h ↦ by rw [hZval g h, add_mul_unitsSpaceProjector_eq hW horth g h]⟩
  rw [heq]; exact isInvariantProjector_unitsSpaceProjector_add hW horth

/-- Every partial cotranslation `W` on `EuclideanSpace 𝕜 (Fin d)` factors as
`W g h = (Z g h : _) * P g` for a cotranslation `Z` and an invariant projector `P`. -/
theorem IsPartialCotranslation.exists_cotranslation_mul_invariantProjector
    {G : Type*} [Group G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
      (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
      IsCotranslation Z ∧ IsInvariantProjector (fun g h ↦ (Z g h : _)) P ∧
      ∀ g h : G, W g h = (Z g h : _) * P g := by
  obtain ⟨_, Z, _, horth, _, hZ, hZval⟩ := hW.exists_completion_cotranslation
  obtain ⟨hinv, hfac⟩ := factor_of_completion hW horth hZval
  exact ⟨Z, unitsSpaceProjector W, hZ, hinv, hfac⟩

/-- Continuous factorization of a continuous partial cotranslation `W` on `EuclideanSpace 𝕜 (Fin d)`
as `W g h = (Z g h : _) * P g`, conditional on
`ContinuousProjectorOrthonormalDiagonalizationConjecture`. -/
theorem IsPartialCotranslation.exists_continuous_cotranslation_mul_invariantProjector
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (hConj : ContinuousProjectorOrthonormalDiagonalizationConjecture 𝕜 d G)
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W)) :
    ∃ (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
      (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
      IsCotranslation Z ∧
      Continuous (fun p : G × G ↦
        (Z p.1 p.2 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) ∧
      IsInvariantProjector (fun g h ↦ (Z g h : _)) P ∧ Continuous P ∧
      ∀ g h : G, W g h = (Z g h : _) * P g := by
  obtain ⟨_, Z, _, _, horth, _, hZ, hZcont, hZval⟩ :=
    hW.exists_continuous_completion_cotranslation hConj hWcont
  obtain ⟨hinv, hfac⟩ := factor_of_completion hW horth hZval
  exact ⟨Z, unitsSpaceProjector W, hZ, hZcont, hinv,
    continuous_unitsSpaceProjector (W := W) hWcont, hfac⟩

end EuclideanSpace

end Papers.arxiv_2406_16887
