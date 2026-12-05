module

/- Source paper attribution (adapted work):
   Adapted from Hans G Feichtinger (https://arxiv.org/abs/2410.04437v1); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2410_04437/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans G. Feichtinger,
"Upcoming Terminology in the World of Function Spaces", arXiv:2410.04437 (v1),
https://arxiv.org/abs/2410.04437v1.
Original paper copyright (c) 2024 Hans G. Feichtinger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2410_04437/README.md.
-/

public import PaperLib.Analysis.SequenceSpace.BKSpace
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# BK-Spaces, Solid Sequence Spaces, and Fourier Coefficient Spaces

This module formalizes Section 3 ("BK-spaces") of Hans G. Feichtinger,
*"Upcoming Terminology in the World of Function Spaces"*, `arXiv:2410.04437v1`.

A **BK-space** (*Banach coordinate space* / *Köthe sequence space*) over an arbitrary discrete index
domain `I` is a Banach space `B` over `𝕜` equipped with an injective linear coordinate map
`ι : B →ₗ[𝕜] (I → 𝕜)` such that each coordinate evaluation `x ↦ ι x i` satisfies a norm bound
`‖ι x i‖ ≤ C_i ‖x‖`. We establish the equivalence with coordinatewise continuity, bridge the `ℕ`
case to `SequenceSpace.IsBKSpace`, formalize **solid** BK-spaces and weighted `ℓ^p` spaces
`WeightedEllP 𝕜 I w p` (`1 ≤ p ≤ ∞`), prove automatic continuity of set-theoretic inclusions between
BK-spaces via the Closed Graph Theorem, and construct the Banach spaces `FourierCoeffLp p`
(`ℱL^p(𝕋)`, `1 ≤ p ≤ ∞`) of Fourier coefficients on `UnitAddCircle`, proving that `ℱL^p(𝕋)` is a
BK-space for every `1 ≤ p ≤ ∞` and is solid if and only if `p = 2`.

## Main declarations

* **Indexed BK-spaces**: `Papers.arxiv_2410_04437.IsIndexedBKSpace`,
  `isIndexedBKSpace_def`, `IsIndexedBKSpace.coordCLM`,
  `isIndexedBKSpace_iff_continuous_coord`, `isIndexedBKSpace_nat_iff_isBKSpace`.
* **Solid BK-spaces and weighted `ℓ^p` spaces**: `IsSolidIndexedBKSpace`,
  `isSolidIndexedBKSpace_iff`, `WeightedEllP`, `weightedEllPLinearIsometryEquiv`,
  `weightedEllPToSeqLM`, `range_weightedEllPToSeqLM`, `isIndexedBKSpace_weightedEllP`,
  `isSolidIndexedBKSpace_weightedEllP`.
* **Closed Graph Theorem for BK-space inclusions**: `bkInclusionCLM`, `map_bkInclusionCLM`,
  `bkInclusionCLM_injective`, `bkInclusionCLM_unique`,
  `exists_pos_norm_le_of_isIndexedBKSpace_subset`.
* **Fourier coefficient BK-spaces `ℱL^p(𝕋)` on `UnitAddCircle`**: `FourierCoeffLp`,
  `fourierCoeffLpLinearIsometryEquiv`, `fourierCoeffToSeqLM`, `fourierCoeffToSeqLM_injective`,
  `isIndexedBKSpace_fourierCoeffLp`, `fourierCoeffLpTwoEquiv`,
  `isSolidIndexedBKSpace_fourierCoeffLp_two`, `not_isSolidIndexedBKSpace_fourierCoeffLp_of_ne_two`,
  `isSolidIndexedBKSpace_fourierCoeffLp_iff`.

## Source correspondence

* Section 3, lines 304–316 (BK-spaces over discrete domains `I` and coordinate norm bounds):
  `Papers.arxiv_2410_04437.IsIndexedBKSpace`,
  `Papers.arxiv_2410_04437.isIndexedBKSpace_iff_continuous_coord`,
  `Papers.arxiv_2410_04437.IsIndexedBKSpace.coordCLM`,
  `Papers.arxiv_2410_04437.isIndexedBKSpace_nat_iff_isBKSpace`.
* Section 3, lines 317–322 (solidity and weighted `ℓ^p` spaces):
  `Papers.arxiv_2410_04437.IsSolidIndexedBKSpace`, `Papers.arxiv_2410_04437.WeightedEllP`,
  `Papers.arxiv_2410_04437.weightedEllPToSeqLM`,
  `Papers.arxiv_2410_04437.isSolidIndexedBKSpace_weightedEllP`.
* Section 3, lines 323–326 (`ℱL^p(𝕋)` as a BK-space and failure of solidity for `p ≠ 2`):
  `Papers.arxiv_2410_04437.FourierCoeffLp`, `Papers.arxiv_2410_04437.fourierCoeffToSeqLM`,
  `Papers.arxiv_2410_04437.isIndexedBKSpace_fourierCoeffLp`,
  `Papers.arxiv_2410_04437.isSolidIndexedBKSpace_fourierCoeffLp_two`,
  `Papers.arxiv_2410_04437.not_isSolidIndexedBKSpace_fourierCoeffLp_of_ne_two`,
  `Papers.arxiv_2410_04437.isSolidIndexedBKSpace_fourierCoeffLp_iff`.
* Section 3, lines 328–334 (Closed Graph Theorem for inclusions `B¹ ⊆ B²` between BK-spaces):
  `Papers.arxiv_2410_04437.bkInclusionCLM`,
  `Papers.arxiv_2410_04437.exists_pos_norm_le_of_isIndexedBKSpace_subset`.

## Formalization Notes

None.
-/

public section

noncomputable section

open AddCircle Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2410_04437

/-! ### 1. Indexed BK-spaces over arbitrary discrete domains -/

/-- A Banach space `B` over `𝕜` equipped with a linear coordinate map `ι : B →ₗ[𝕜] (I → 𝕜)` over a
discrete index domain `I` is an **indexed BK-space** (*Banach coordinate space* / *Köthe sequence
space*) if `ι` is injective and every coordinate functional `x ↦ ι x i` is bounded by a positive
multiple of the norm on `B`. -/
structure IsIndexedBKSpace (𝕜 : Type*) [NontriviallyNormedField 𝕜] {I B : Type*}
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
    (ι : B →ₗ[𝕜] (I → 𝕜)) : Prop where
  /-- Distinct vectors in `B` have distinct coordinate families over `I`. -/
  injective : Function.Injective ι
  /-- Each coordinate evaluation `x ↦ ι x i` satisfies `‖ι x i‖ ≤ C * ‖x‖` for some `C > 0`. -/
  exists_coord_bound (i : I) : ∃ C > 0, ∀ x : B, ‖ι x i‖ ≤ C * ‖x‖

section IndexedBKSpace

variable {𝕜 I B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]

/-- Definitional unfolding of `IsIndexedBKSpace`. -/
theorem isIndexedBKSpace_def (ι : B →ₗ[𝕜] (I → 𝕜)) :
    IsIndexedBKSpace 𝕜 ι ↔
      Function.Injective ι ∧ ∀ i : I, ∃ C > 0, ∀ x : B, ‖ι x i‖ ≤ C * ‖x‖ :=
  ⟨fun h ↦ ⟨h.injective, h.exists_coord_bound⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every coordinate evaluation `x ↦ ι x i` on an indexed BK-space is continuous. -/
theorem IsIndexedBKSpace.continuous_coord {ι : B →ₗ[𝕜] (I → 𝕜)}
    (hB : IsIndexedBKSpace 𝕜 ι) (i : I) : Continuous (fun x : B ↦ ι x i) := by
  obtain ⟨C, _, hC⟩ := hB.exists_coord_bound i
  exact (((LinearMap.proj i).comp ι).mkContinuous C hC).continuous

/-- The `i`-th continuous linear coordinate functional `x ↦ ι x i` in `StrongDual 𝕜 B`. -/
def IsIndexedBKSpace.coordCLM {ι : B →ₗ[𝕜] (I → 𝕜)}
    (hB : IsIndexedBKSpace 𝕜 ι) (i : I) : StrongDual 𝕜 B where
  toLinearMap := (LinearMap.proj i).comp ι
  cont := hB.continuous_coord i

theorem IsIndexedBKSpace.coordCLM_def {ι : B →ₗ[𝕜] (I → 𝕜)}
    (hB : IsIndexedBKSpace 𝕜 ι) (i : I) :
    (hB.coordCLM i : B →ₗ[𝕜] 𝕜) = (LinearMap.proj i).comp ι := by
  rfl

@[simp, grind =]
theorem IsIndexedBKSpace.coordCLM_apply {ι : B →ₗ[𝕜] (I → 𝕜)}
    (hB : IsIndexedBKSpace 𝕜 ι) (i : I) (x : B) :
    hB.coordCLM i x = ι x i := by
  rfl

/-- Characterization of `IsIndexedBKSpace` by injectivity of `ι` and continuity of every coordinate
functional `x ↦ ι x i`. -/
theorem isIndexedBKSpace_iff_continuous_coord {ι : B →ₗ[𝕜] (I → 𝕜)} :
    IsIndexedBKSpace 𝕜 ι ↔
      Function.Injective ι ∧ ∀ i : I, Continuous (fun x : B ↦ ι x i) := by
  refine ⟨fun h ↦ ⟨h.injective, h.continuous_coord⟩, fun ⟨hinj, hcont⟩ ↦ ⟨hinj, fun i ↦ ?_⟩⟩
  let φ : StrongDual 𝕜 B :=
    { toLinearMap := (LinearMap.proj i).comp ι
      cont := hcont i }
  refine ⟨‖φ‖ + 1, by positivity, fun x ↦ ?_⟩
  calc
    ‖ι x i‖ = ‖φ x‖ := rfl
    _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
    _ ≤ (‖φ‖ + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)

/-- Over `I = ℕ`, `IsIndexedBKSpace 𝕜 ι` coincides with `SequenceSpace.IsBKSpace ι`. -/
@[simp, grind =]
theorem isIndexedBKSpace_nat_iff_isBKSpace {ι : B →ₗ[𝕜] (ℕ → 𝕜)} :
    IsIndexedBKSpace 𝕜 ι ↔ SequenceSpace.IsBKSpace ι := by
  rw [isIndexedBKSpace_iff_continuous_coord]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.injective, h.continuous_coord⟩⟩

end IndexedBKSpace

/-! ### 2. Solid BK-spaces and weighted `ℓ^p` spaces -/

/-- An indexed BK-space `(B, ι)` is **solid** if whenever `x : B` and `y : I → 𝕜` satisfy
`‖y i‖ ≤ ‖ι x i‖` for every `i : I`, the family `y` lies in `B` (via some `y' : B` with
`ι y' = y`) with norm `‖y'‖ ≤ ‖x‖`. -/
structure IsSolidIndexedBKSpace (𝕜 : Type*) [NontriviallyNormedField 𝕜] {I B : Type*}
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
    (ι : B →ₗ[𝕜] (I → 𝕜)) : Prop extends IsIndexedBKSpace 𝕜 ι where
  /-- Pointwise modulus domination `‖y i‖ ≤ ‖ι x i‖` implies membership in `B` with `‖y'‖ ≤ ‖x‖`. -/
  solid (x : B) (y : I → 𝕜) : (∀ i : I, ‖y i‖ ≤ ‖ι x i‖) → ∃ y' : B, ι y' = y ∧ ‖y'‖ ≤ ‖x‖

section SolidBKSpace

variable {𝕜 I B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]

/-- Definitional unfolding of `IsSolidIndexedBKSpace`. -/
theorem isSolidIndexedBKSpace_def (ι : B →ₗ[𝕜] (I → 𝕜)) :
    IsSolidIndexedBKSpace 𝕜 ι ↔
      IsIndexedBKSpace 𝕜 ι ∧
        ∀ (x : B) (y : I → 𝕜), (∀ i : I, ‖y i‖ ≤ ‖ι x i‖) → ∃ y' : B, ι y' = y ∧ ‖y'‖ ≤ ‖x‖ :=
  ⟨fun h ↦ ⟨h.toIsIndexedBKSpace, h.solid⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =]
theorem isSolidIndexedBKSpace_iff (ι : B →ₗ[𝕜] (I → 𝕜)) :
    IsSolidIndexedBKSpace 𝕜 ι ↔
      IsIndexedBKSpace 𝕜 ι ∧
        ∀ (x : B) (y : I → 𝕜), (∀ i : I, ‖y i‖ ≤ ‖ι x i‖) → ∃ y' : B, ι y' = y ∧ ‖y'‖ ≤ ‖x‖ :=
  isSolidIndexedBKSpace_def ι

end SolidBKSpace

/-- The weighted sequence space `ℓ^p_w(I, 𝕜)` for exponent `p : ℝ≥0∞` and weight `w : I → ℝ`,
realized via its weighted `ℓ^p`-vector `toLp : lp (fun _ : I ↦ 𝕜) p` so that for positive weights
`w i > 0` the coordinate sequence `x_i = w_i⁻¹ (toLp i)` has norm `‖(w_i x_i)_{i ∈ I}‖_{ℓ^p}`. -/
@[ext]
structure WeightedEllP (𝕜 I : Type*) [RCLike 𝕜] (w : I → ℝ) (p : ℝ≥0∞) where
  /-- The underlying unweighted `ℓ^p(I, 𝕜)` family `(w_i x_i)_{i ∈ I}`. -/
  toLp : lp (fun _ : I ↦ 𝕜) p

namespace WeightedEllP

section Algebra

variable {𝕜 I : Type*} [RCLike 𝕜] {w : I → ℝ} {p : ℝ≥0∞}

/-- Zero element of `WeightedEllP 𝕜 I w p`. -/
instance instZero : Zero (WeightedEllP 𝕜 I w p) := ⟨⟨0⟩⟩

/-- Addition on `WeightedEllP 𝕜 I w p`. -/
instance instAdd : Add (WeightedEllP 𝕜 I w p) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩

/-- Negation on `WeightedEllP 𝕜 I w p`. -/
instance instNeg : Neg (WeightedEllP 𝕜 I w p) := ⟨fun x ↦ ⟨-x.toLp⟩⟩

/-- Subtraction on `WeightedEllP 𝕜 I w p`. -/
instance instSub : Sub (WeightedEllP 𝕜 I w p) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩

/-- Scalar multiplication by `ℕ` on `WeightedEllP 𝕜 I w p`. -/
instance instNSMul : SMul ℕ (WeightedEllP 𝕜 I w p) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Scalar multiplication by `ℤ` on `WeightedEllP 𝕜 I w p`. -/
instance instZSMul : SMul ℤ (WeightedEllP 𝕜 I w p) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Scalar multiplication by `𝕜` on `WeightedEllP 𝕜 I w p`. -/
instance instSMul : SMul 𝕜 (WeightedEllP 𝕜 I w p) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩

/-- `AddCommGroup` structure on `WeightedEllP 𝕜 I w p`. -/
instance instAddCommGroup : AddCommGroup (WeightedEllP 𝕜 I w p) :=
  Function.Injective.addCommGroup WeightedEllP.toLp (fun _ _ h ↦ WeightedEllP.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module 𝕜` structure on `WeightedEllP 𝕜 I w p`. -/
instance instModule : Module 𝕜 (WeightedEllP 𝕜 I w p) :=
  Function.Injective.module 𝕜
    { toFun := WeightedEllP.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedEllP.ext h) (fun _ _ ↦ rfl)

/-- `Norm` on `WeightedEllP 𝕜 I w p` given by `‖x.toLp‖`. -/
instance instNorm : Norm (WeightedEllP 𝕜 I w p) := ⟨fun x ↦ ‖x.toLp‖⟩

theorem norm_def (x : WeightedEllP 𝕜 I w p) : ‖x‖ = ‖x.toLp‖ := by rfl
@[simp, grind =] theorem norm_mk (v : lp (fun _ : I ↦ 𝕜) p) :
    ‖(⟨v⟩ : WeightedEllP 𝕜 I w p)‖ = ‖v‖ := by rfl
@[simp, grind =] theorem toLp_zero : (0 : WeightedEllP 𝕜 I w p).toLp = 0 := by rfl
@[simp, grind =] theorem toLp_add (x y : WeightedEllP 𝕜 I w p) :
    (x + y).toLp = x.toLp + y.toLp := by rfl
@[simp, grind =] theorem toLp_neg (x : WeightedEllP 𝕜 I w p) : (-x).toLp = -x.toLp := by rfl
@[simp, grind =] theorem toLp_sub (x y : WeightedEllP 𝕜 I w p) :
    (x - y).toLp = x.toLp - y.toLp := by rfl
@[simp, grind =] theorem toLp_smul (c : 𝕜) (x : WeightedEllP 𝕜 I w p) :
    (c • x).toLp = c • x.toLp := by rfl

end Algebra

section Normed

variable {𝕜 I : Type*} [RCLike 𝕜] {w : I → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `MetricSpace` structure on `WeightedEllP 𝕜 I w p` induced from `lp (fun _ : I ↦ 𝕜) p`. -/
instance instMetricSpace : MetricSpace (WeightedEllP 𝕜 I w p) :=
  MetricSpace.induced WeightedEllP.toLp (fun _ _ h ↦ WeightedEllP.ext h) inferInstance

/-- `NormedAddCommGroup` structure on `WeightedEllP 𝕜 I w p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedEllP 𝕜 I w p) where
  dist_eq x y := dist_eq_norm_neg_add x.toLp y.toLp

/-- `NormedSpace 𝕜` structure on `WeightedEllP 𝕜 I w p`. -/
instance instNormedSpace : NormedSpace 𝕜 (WeightedEllP 𝕜 I w p) where
  norm_smul_le c x := norm_smul_le c x.toLp

/-- `CompleteSpace` structure on `WeightedEllP 𝕜 I w p`. -/
instance instCompleteSpace : CompleteSpace (WeightedEllP 𝕜 I w p) :=
  let e : WeightedEllP 𝕜 I w p ≃ᵢ lp (fun _ : I ↦ 𝕜) p :=
    { toFun := WeightedEllP.toLp
      invFun := WeightedEllP.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.2 inferInstance

end Normed

end WeightedEllP

section WeightedEllPAPI

variable {𝕜 I : Type*} [RCLike 𝕜]

/-- Canonical isometric linear equivalence between `WeightedEllP 𝕜 I w p` and
`lp (fun _ : I ↦ 𝕜) p`. -/
def weightedEllPLinearIsometryEquiv (w : I → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WeightedEllP 𝕜 I w p ≃ₗᵢ[𝕜] lp (fun _ : I ↦ 𝕜) p where
  toFun := WeightedEllP.toLp
  invFun := WeightedEllP.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem weightedEllPLinearIsometryEquiv_apply (w : I → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : WeightedEllP 𝕜 I w p) :
    weightedEllPLinearIsometryEquiv w p x = x.toLp := by
  rfl

@[simp, grind =]
theorem weightedEllPLinearIsometryEquiv_symm_apply (w : I → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : lp (fun _ : I ↦ 𝕜) p) :
    (weightedEllPLinearIsometryEquiv w p).symm v = ⟨v⟩ := by
  rfl

/-- Canonical linear coordinate map `WeightedEllP 𝕜 I w p →ₗ[𝕜] (I → 𝕜)` sending `x` to
`i ↦ (w i : 𝕜)⁻¹ * x.toLp i`. -/
def weightedEllPToSeqLM (w : I → ℝ) (p : ℝ≥0∞) :
    WeightedEllP 𝕜 I w p →ₗ[𝕜] (I → 𝕜) where
  toFun x i := (w i : 𝕜)⁻¹ * x.toLp i
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]

theorem weightedEllPToSeqLM_def (w : I → ℝ) (p : ℝ≥0∞) (x : WeightedEllP 𝕜 I w p) :
    weightedEllPToSeqLM w p x = fun i ↦ (w i : 𝕜)⁻¹ * x.toLp i := by
  rfl

@[simp, grind =]
theorem weightedEllPToSeqLM_apply (w : I → ℝ) (p : ℝ≥0∞) (x : WeightedEllP 𝕜 I w p) (i : I) :
    weightedEllPToSeqLM w p x i = (w i : 𝕜)⁻¹ * x.toLp i := by
  rfl

/-- For positive weights `w i > 0`, `weightedEllPToSeqLM w p` is injective. -/
theorem weightedEllPToSeqLM_injective {w : I → ℝ} (hw : ∀ i : I, 0 < w i) (p : ℝ≥0∞) :
    Function.Injective (weightedEllPToSeqLM (𝕜 := 𝕜) w p) := by
  intro x y hxy
  ext i
  have hi := congr_fun hxy i
  simp only [weightedEllPToSeqLM_apply] at hi
  have hwi : (w i : 𝕜)⁻¹ ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr (hw i).ne')
  exact mul_left_cancel₀ hwi hi

/-- For positive weights `w i > 0`, the coordinate range of `WeightedEllP 𝕜 I w p` is precisely
the set of families `x : I → 𝕜` such that `(w_i x_i)_{i ∈ I} ∈ ℓ^p(I, 𝕜)`. -/
theorem range_weightedEllPToSeqLM {w : I → ℝ} (hw : ∀ i : I, 0 < w i) (p : ℝ≥0∞) :
    Set.range (weightedEllPToSeqLM (𝕜 := 𝕜) w p) =
      {x : I → 𝕜 | Memℓp (fun i ↦ (w i : 𝕜) * x i) p} := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hmul : (fun i ↦ (w i : 𝕜) * ((w i : 𝕜)⁻¹ * v.toLp i)) = v.toLp := by
      ext i
      have hwi : (w i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hwi, one_mul]
    simpa [hmul] using lp.memℓp v.toLp
  · intro hx
    refine ⟨⟨⟨fun i ↦ (w i : 𝕜) * x i, hx⟩⟩, ?_⟩
    ext i
    have hwi : (w i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
    simp [← mul_assoc, inv_mul_cancel₀ hwi]

/-- Every positively weighted `ℓ^p` space (`1 ≤ p ≤ ∞`) is an indexed BK-space. -/
theorem isIndexedBKSpace_weightedEllP {w : I → ℝ} (hw : ∀ i : I, 0 < w i)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsIndexedBKSpace 𝕜 (weightedEllPToSeqLM (𝕜 := 𝕜) w p) where
  injective := weightedEllPToSeqLM_injective hw p
  exists_coord_bound i := by
    refine ⟨(w i)⁻¹, inv_pos.mpr (hw i), fun x ↦ ?_⟩
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    calc
      ‖weightedEllPToSeqLM w p x i‖
          = ‖(w i : 𝕜)⁻¹‖ * ‖x.toLp i‖ := by rw [weightedEllPToSeqLM_apply, norm_mul]
      _ = (w i)⁻¹ * ‖x.toLp i‖ := by
          rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (hw i)]
      _ ≤ (w i)⁻¹ * ‖x.toLp‖ :=
          mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x.toLp i) (inv_nonneg.mpr (hw i).le)
      _ = (w i)⁻¹ * ‖x‖ := rfl

/-- Every positively weighted `ℓ^p` space (`1 ≤ p ≤ ∞`) is a **solid** indexed BK-space. -/
theorem isSolidIndexedBKSpace_weightedEllP {w : I → ℝ} (hw : ∀ i : I, 0 < w i)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsSolidIndexedBKSpace 𝕜 (weightedEllPToSeqLM (𝕜 := 𝕜) w p) where
  toIsIndexedBKSpace := isIndexedBKSpace_weightedEllP hw p
  solid x y hy := by
    have hdom (i : I) : ‖(w i : 𝕜) * y i‖ ≤ ‖x.toLp i‖ := by
      have hi := hy i
      rw [weightedEllPToSeqLM_apply, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos (hw i)] at hi
      calc
        ‖(w i : 𝕜) * y i‖ = w i * ‖y i‖ := by
            rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw i)]
        _ ≤ w i * ((w i)⁻¹ * ‖x.toLp i‖) :=
            mul_le_mul_of_nonneg_left hi (hw i).le
        _ = ‖x.toLp i‖ := by
            rw [← mul_assoc, mul_inv_cancel₀ (hw i).ne', one_mul]
    have hz : Memℓp (fun i ↦ (w i : 𝕜) * y i) p := (lp.memℓp x.toLp).mono' hdom
    let v : lp (fun _ : I ↦ 𝕜) p := ⟨fun i ↦ (w i : 𝕜) * y i, hz⟩
    refine ⟨⟨v⟩, ?_, ?_⟩
    · ext i
      have hwi : (w i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
      simp [v, ← mul_assoc, inv_mul_cancel₀ hwi]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      exact lp.norm_mono hp0 hdom

end WeightedEllPAPI

/-! ### 3. Closed Graph Theorem for BK-space inclusions -/

section BKInclusionAlgebra

variable {𝕜 I B₁ B₂ : Type*} [Semiring 𝕜]
  [AddCommMonoid B₁] [Module 𝕜 B₁]
  [AddCommMonoid B₂] [Module 𝕜 B₂]

/-- Underlying algebraic linear map of an inclusion `Set.range ι₁ ⊆ Set.range ι₂` into a space
with injective coordinate map `ι₂`. -/
private def bkInclusionLM {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (hinj₂ : Function.Injective ι₂) (hsub : Set.range ι₁ ⊆ Set.range ι₂) :
    B₁ →ₗ[𝕜] B₂ :=
  let pick : B₁ → B₂ := fun x ↦ (hsub ⟨x, rfl⟩).choose
  have hpick : ∀ x : B₁, ι₂ (pick x) = ι₁ x := fun x ↦ (hsub ⟨x, rfl⟩).choose_spec
  { toFun := pick
    map_add' := fun x y ↦ hinj₂ (by rw [map_add, hpick, hpick, hpick, map_add])
    map_smul' := fun c x ↦ hinj₂ (by rw [map_smul, hpick, hpick, map_smul, RingHom.id_apply]) }

private theorem map_bkInclusionLM {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (hinj₂ : Function.Injective ι₂) (hsub : Set.range ι₁ ⊆ Set.range ι₂) (x : B₁) :
    ι₂ (bkInclusionLM hinj₂ hsub x) = ι₁ x :=
  (hsub ⟨x, rfl⟩).choose_spec

end BKInclusionAlgebra

section BKInclusion

variable {𝕜 I B₁ B₂ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B₁] [NormedSpace 𝕜 B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₂] [NormedSpace 𝕜 B₂] [CompleteSpace B₂]

/-- **Closed Graph Theorem for BK-space inclusions**: if `(B₁, ι₁)` and `(B₂, ι₂)` are indexed
BK-spaces over the same domain `I` with `Set.range ι₁ ⊆ Set.range ι₂`, then the canonical inclusion
`B₁ → B₂` intertwining `ι₁` and `ι₂` is a continuous linear map. -/
def bkInclusionCLM {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (h₁ : IsIndexedBKSpace 𝕜 ι₁) (h₂ : IsIndexedBKSpace 𝕜 ι₂)
    (hsub : Set.range ι₁ ⊆ Set.range ι₂) :
    B₁ →L[𝕜] B₂ :=
  ContinuousLinearMap.ofIsClosedGraph (g := bkInclusionLM h₂.injective hsub) <| by
    have hgraph : ((bkInclusionLM h₂.injective hsub).graph : Set (B₁ × B₂)) =
        ⋂ i : I, {p : B₁ × B₂ | ι₁ p.1 i = ι₂ p.2 i} := by
      ext ⟨x, y⟩
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter]
      constructor
      · intro hy i
        change ι₁ x i = ι₂ y i
        dsimp only at hy
        rw [hy, map_bkInclusionLM]
      · intro hcoord
        apply h₂.injective
        rw [map_bkInclusionLM]
        ext i
        exact (hcoord i).symm
    rw [hgraph]
    exact isClosed_iInter fun i ↦
      isClosed_eq ((h₁.continuous_coord i).comp continuous_fst)
        ((h₂.continuous_coord i).comp continuous_snd)

/-- `bkInclusionCLM` intertwines the sequence embeddings `ι₁` and `ι₂`. -/
@[simp, grind =]
theorem map_bkInclusionCLM {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (h₁ : IsIndexedBKSpace 𝕜 ι₁) (h₂ : IsIndexedBKSpace 𝕜 ι₂)
    (hsub : Set.range ι₁ ⊆ Set.range ι₂) (x : B₁) :
    ι₂ (bkInclusionCLM h₁ h₂ hsub x) = ι₁ x :=
  map_bkInclusionLM h₂.injective hsub x

/-- The continuous inclusion map `bkInclusionCLM` between indexed BK-spaces is injective. -/
theorem bkInclusionCLM_injective {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (h₁ : IsIndexedBKSpace 𝕜 ι₁) (h₂ : IsIndexedBKSpace 𝕜 ι₂)
    (hsub : Set.range ι₁ ⊆ Set.range ι₂) :
    Function.Injective (bkInclusionCLM h₁ h₂ hsub) := by
  intro x y hxy
  apply h₁.injective
  rw [← map_bkInclusionCLM h₁ h₂ hsub x, ← map_bkInclusionCLM h₁ h₂ hsub y, hxy]

/-- Uniqueness of `bkInclusionCLM` among continuous linear maps intertwining `ι₁` and `ι₂`. -/
theorem bkInclusionCLM_unique {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (h₁ : IsIndexedBKSpace 𝕜 ι₁) (h₂ : IsIndexedBKSpace 𝕜 ι₂)
    (hsub : Set.range ι₁ ⊆ Set.range ι₂) {T : B₁ →L[𝕜] B₂}
    (hT : ∀ x : B₁, ι₂ (T x) = ι₁ x) :
    T = bkInclusionCLM h₁ h₂ hsub := by
  ext x
  apply h₂.injective
  rw [hT x, map_bkInclusionCLM]

/-- **Automatic boundedness of BK-space inclusions**: if `(B₁, ι₁)` and `(B₂, ι₂)` are indexed
BK-spaces over `I` with `Set.range ι₁ ⊆ Set.range ι₂`, then there exists `C > 0` such that
`‖bkInclusionCLM h₁ h₂ hsub f‖ ≤ C * ‖f‖` for every `f : B₁`. -/
theorem exists_pos_norm_le_of_isIndexedBKSpace_subset
    {ι₁ : B₁ →ₗ[𝕜] (I → 𝕜)} {ι₂ : B₂ →ₗ[𝕜] (I → 𝕜)}
    (h₁ : IsIndexedBKSpace 𝕜 ι₁) (h₂ : IsIndexedBKSpace 𝕜 ι₂)
    (hsub : Set.range ι₁ ⊆ Set.range ι₂) :
    ∃ C > 0, ∀ f : B₁, ‖bkInclusionCLM h₁ h₂ hsub f‖ ≤ C * ‖f‖ := by
  let T := bkInclusionCLM h₁ h₂ hsub
  refine ⟨‖T‖ + 1, by positivity, fun f ↦ ?_⟩
  calc
    ‖T f‖ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
    _ ≤ (‖T‖ + 1) * ‖f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

end BKInclusion

/-! ### 4. Fourier coefficient spaces `ℱL^p(𝕋)` on `UnitAddCircle` (`1 ≤ p ≤ ∞`) -/

section FourierCoeffLp

/-- The Banach space `ℱL^p(𝕋)` (`1 ≤ p ≤ ∞`) of Fourier coefficient sequences of functions in
`Lp ℂ p (haarAddCircle : Measure UnitAddCircle)`, equipped with the transferred norm
`‖f̂‖_{ℱL^p} = ‖f‖_{L^p(𝕋)}`. -/
@[ext]
structure FourierCoeffLp (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The underlying `L^p(𝕋)` element on `UnitAddCircle` with normalized Haar measure. -/
  ofLp : Lp ℂ p (haarAddCircle : Measure UnitAddCircle)

namespace FourierCoeffLp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Zero element of `FourierCoeffLp p`. -/
instance instZero : Zero (FourierCoeffLp p) := ⟨⟨0⟩⟩

/-- Addition on `FourierCoeffLp p`. -/
instance instAdd : Add (FourierCoeffLp p) := ⟨fun f g ↦ ⟨f.ofLp + g.ofLp⟩⟩

/-- Negation on `FourierCoeffLp p`. -/
instance instNeg : Neg (FourierCoeffLp p) := ⟨fun f ↦ ⟨-f.ofLp⟩⟩

/-- Subtraction on `FourierCoeffLp p`. -/
instance instSub : Sub (FourierCoeffLp p) := ⟨fun f g ↦ ⟨f.ofLp - g.ofLp⟩⟩

/-- Scalar multiplication by `ℕ` on `FourierCoeffLp p`. -/
instance instNSMul : SMul ℕ (FourierCoeffLp p) := ⟨fun n f ↦ ⟨n • f.ofLp⟩⟩

/-- Scalar multiplication by `ℤ` on `FourierCoeffLp p`. -/
instance instZSMul : SMul ℤ (FourierCoeffLp p) := ⟨fun n f ↦ ⟨n • f.ofLp⟩⟩

/-- Scalar multiplication by `ℂ` on `FourierCoeffLp p`. -/
instance instSMul : SMul ℂ (FourierCoeffLp p) := ⟨fun c f ↦ ⟨c • f.ofLp⟩⟩

/-- `AddCommGroup` structure on `FourierCoeffLp p`. -/
instance instAddCommGroup : AddCommGroup (FourierCoeffLp p) :=
  Function.Injective.addCommGroup FourierCoeffLp.ofLp (fun _ _ h ↦ FourierCoeffLp.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module ℂ` structure on `FourierCoeffLp p`. -/
instance instModule : Module ℂ (FourierCoeffLp p) :=
  Function.Injective.module ℂ
    { toFun := FourierCoeffLp.ofLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ FourierCoeffLp.ext h) (fun _ _ ↦ rfl)

@[simp, grind =] theorem ofLp_zero : (0 : FourierCoeffLp p).ofLp = 0 := by rfl
@[simp, grind =] theorem ofLp_add (f g : FourierCoeffLp p) :
    (f + g).ofLp = f.ofLp + g.ofLp := by rfl
@[simp, grind =] theorem ofLp_neg (f : FourierCoeffLp p) : (-f).ofLp = -f.ofLp := by rfl
@[simp, grind =] theorem ofLp_sub (f g : FourierCoeffLp p) :
    (f - g).ofLp = f.ofLp - g.ofLp := by rfl
@[simp, grind =] theorem ofLp_smul (c : ℂ) (f : FourierCoeffLp p) :
    (c • f).ofLp = c • f.ofLp := by rfl

/-- `MetricSpace` structure on `FourierCoeffLp p` induced from `Lp ℂ p haarAddCircle`. -/
instance instMetricSpace : MetricSpace (FourierCoeffLp p) :=
  MetricSpace.induced FourierCoeffLp.ofLp (fun _ _ h ↦ FourierCoeffLp.ext h) inferInstance

/-- `Norm` on `FourierCoeffLp p` given by `‖f̂‖_{ℱL^p} = ‖f.ofLp‖_{L^p(𝕋)}`. -/
instance instNorm : Norm (FourierCoeffLp p) := ⟨fun f ↦ ‖f.ofLp‖⟩

theorem norm_def (f : FourierCoeffLp p) : ‖f‖ = ‖f.ofLp‖ := by rfl

@[simp, grind =]
theorem norm_mk (g : Lp ℂ p (haarAddCircle : Measure UnitAddCircle)) :
    ‖(⟨g⟩ : FourierCoeffLp p)‖ = ‖g‖ := by rfl

/-- `NormedAddCommGroup` structure on `FourierCoeffLp p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FourierCoeffLp p) where
  dist_eq f g := dist_eq_norm_neg_add f.ofLp g.ofLp

/-- `NormedSpace ℂ` structure on `FourierCoeffLp p`. -/
instance instNormedSpace : NormedSpace ℂ (FourierCoeffLp p) where
  norm_smul_le c f := norm_smul_le c f.ofLp

/-- `CompleteSpace` structure on `FourierCoeffLp p`. -/
instance instCompleteSpace : CompleteSpace (FourierCoeffLp p) :=
  let e : FourierCoeffLp p ≃ᵢ Lp ℂ p (haarAddCircle : Measure UnitAddCircle) :=
    { toFun := FourierCoeffLp.ofLp
      invFun := FourierCoeffLp.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.2 inferInstance

end FourierCoeffLp

/-- Canonical isometric linear equivalence `FourierCoeffLp p ≃ₗᵢ[ℂ] Lp ℂ p haarAddCircle`. -/
def fourierCoeffLpLinearIsometryEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FourierCoeffLp p ≃ₗᵢ[ℂ] Lp ℂ p (haarAddCircle : Measure UnitAddCircle) where
  toFun := FourierCoeffLp.ofLp
  invFun := FourierCoeffLp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem fourierCoeffLpLinearIsometryEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : FourierCoeffLp p) :
    fourierCoeffLpLinearIsometryEquiv p f = f.ofLp := by
  rfl

@[simp, grind =]
theorem fourierCoeffLpLinearIsometryEquiv_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (haarAddCircle : Measure UnitAddCircle)) :
    (fourierCoeffLpLinearIsometryEquiv p).symm g = ⟨g⟩ := by
  rfl

/-- Canonical linear Fourier-coefficient embedding `FourierCoeffLp p →ₗ[ℂ] (ℤ → ℂ)` sending `f` to
`n ↦ fourierCoeff (f.ofLp : UnitAddCircle → ℂ) n`. -/
def fourierCoeffToSeqLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    FourierCoeffLp p →ₗ[ℂ] (ℤ → ℂ) where
  toFun f n := fourierCoeff (f.ofLp : UnitAddCircle → ℂ) n
  map_add' f g := by
    have hae := Lp.coeFn_add f.ofLp g.ofLp
    have hf : Integrable (f.ofLp : UnitAddCircle → ℂ) haarAddCircle :=
      (Lp.memLp f.ofLp).integrable Fact.out
    have hg : Integrable (g.ofLp : UnitAddCircle → ℂ) haarAddCircle :=
      (Lp.memLp g.ofLp).integrable Fact.out
    change fourierCoeff (((f + g).ofLp : UnitAddCircle → ℂ)) =
      fourierCoeff (f.ofLp : UnitAddCircle → ℂ) + fourierCoeff (g.ofLp : UnitAddCircle → ℂ)
    rw [FourierCoeffLp.ofLp_add, fourierCoeff_congr_ae hae, fourierCoeff.add hf hg]
  map_smul' c f := by
    have hae := Lp.coeFn_smul c f.ofLp
    ext n
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [FourierCoeffLp.ofLp_smul, fourierCoeff_congr_ae hae, fourierCoeff.const_smul]

theorem fourierCoeffToSeqLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : FourierCoeffLp p) :
    fourierCoeffToSeqLM p f = fun n : ℤ ↦ fourierCoeff (f.ofLp : UnitAddCircle → ℂ) n := by
  rfl

@[simp, grind =]
theorem fourierCoeffToSeqLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : FourierCoeffLp p) (n : ℤ) :
    fourierCoeffToSeqLM p f n = fourierCoeff (f.ofLp : UnitAddCircle → ℂ) n := by
  rfl

/-- Uniqueness of Fourier coefficients on `FourierCoeffLp p` (`1 ≤ p ≤ ∞`): the sequence map
`fourierCoeffToSeqLM p` is injective. -/
theorem fourierCoeffToSeqLM_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (fourierCoeffToSeqLM p) := by
  intro f g hfg
  have hf : Integrable (f.ofLp : UnitAddCircle → ℂ) haarAddCircle :=
    (Lp.memLp f.ofLp).integrable Fact.out
  have hg : Integrable (g.ofLp : UnitAddCircle → ℂ) haarAddCircle :=
    (Lp.memLp g.ofLp).integrable Fact.out
  have hae : (f.ofLp : UnitAddCircle → ℂ) =ᵐ[haarAddCircle] (g.ofLp : UnitAddCircle → ℂ) :=
    hf.ae_eq_of_forall_fourierCoeff_eq hg fun n ↦ congr_fun hfg n
  exact FourierCoeffLp.ext (Lp.ext hae)

/-- Uniform Hausdorff–Young / `L¹` bound `‖f̂(n)‖ ≤ ‖f‖_{ℱL^p}` for all `1 ≤ p ≤ ∞` and `n : ℤ`. -/
theorem norm_fourierCoeffToSeqLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : FourierCoeffLp p) (n : ℤ) :
    ‖fourierCoeffToSeqLM p f n‖ ≤ ‖f‖ := by
  calc
    ‖fourierCoeffToSeqLM p f n‖
        = ‖∫ t : UnitAddCircle, fourier (-n) t • (f.ofLp : UnitAddCircle → ℂ) t ∂haarAddCircle‖ :=
          rfl
    _ ≤ ∫ t : UnitAddCircle,
          ‖fourier (-n) t • (f.ofLp : UnitAddCircle → ℂ) t‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
    _ = ∫ t : UnitAddCircle, ‖(f.ofLp : UnitAddCircle → ℂ) t‖ ∂haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    _ = lpNorm (f.ofLp : UnitAddCircle → ℂ) 1 haarAddCircle :=
        (lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f.ofLp)).symm
    _ ≤ (eLpNorm (f.ofLp : UnitAddCircle → ℂ) p haarAddCircle).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top f.ofLp)
          (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)
    _ = ‖f‖ := (Lp.norm_def f.ofLp).symm

/-- For every `1 ≤ p ≤ ∞`, `FourierCoeffLp p` (`ℱL^p(𝕋)`) is an indexed BK-space over `ℤ`. -/
theorem isIndexedBKSpace_fourierCoeffLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsIndexedBKSpace ℂ (fourierCoeffToSeqLM p) where
  injective := fourierCoeffToSeqLM_injective p
  exists_coord_bound n :=
    ⟨1, zero_lt_one, fun f ↦ by simpa only [one_mul] using norm_fourierCoeffToSeqLM_le p f n⟩

/-- Plancherel / Parseval isometric linear equivalence `FourierCoeffLp 2 ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)`. -/
def fourierCoeffLpTwoEquiv :
    FourierCoeffLp 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (fourierCoeffLpLinearIsometryEquiv 2).trans fourierBasis.repr

@[simp, grind =]
theorem fourierCoeffLpTwoEquiv_apply (f : FourierCoeffLp 2) (n : ℤ) :
    fourierCoeffLpTwoEquiv f n = fourierCoeffToSeqLM 2 f n := by
  change fourierBasis.repr f.ofLp n = fourierCoeff (f.ofLp : UnitAddCircle → ℂ) n
  exact fourierBasis_repr f.ofLp n

@[simp, grind =]
theorem fourierCoeffLpTwoEquiv_symm_apply (c : lp (fun _ : ℤ ↦ ℂ) 2) :
    fourierCoeffLpTwoEquiv.symm c = ⟨fourierBasis.repr.symm c⟩ := by
  rfl

/-- At `p = 2`, `FourierCoeffLp 2` (`ℱL²(𝕋) ≅ ℓ²(ℤ)`) is a **solid** indexed BK-space. -/
theorem isSolidIndexedBKSpace_fourierCoeffLp_two :
    IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM 2) where
  toIsIndexedBKSpace := isIndexedBKSpace_fourierCoeffLp 2
  solid x y hy := by
    have hdom (n : ℤ) : ‖y n‖ ≤ ‖fourierCoeffLpTwoEquiv x n‖ := by
      simpa only [fourierCoeffLpTwoEquiv_apply] using hy n
    have hy_mem : Memℓp y 2 := (lp.memℓp (fourierCoeffLpTwoEquiv x)).mono' hdom
    let y_lp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨y, hy_mem⟩
    refine ⟨fourierCoeffLpTwoEquiv.symm y_lp, ?_, ?_⟩
    · ext n
      rw [← fourierCoeffLpTwoEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
    · calc
        ‖fourierCoeffLpTwoEquiv.symm y_lp‖ = ‖y_lp‖ :=
          fourierCoeffLpTwoEquiv.symm.norm_map y_lp
        _ ≤ ‖fourierCoeffLpTwoEquiv x‖ := lp.norm_mono two_ne_zero hdom
        _ = ‖x‖ := fourierCoeffLpTwoEquiv.norm_map x

/-! #### Non-solidity of `ℱL^p(𝕋)` for `p ≠ 2` -/

section NonSolid

private theorem integrable_haarUnit {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Factored 4-term trigonometric polynomial
`P_{a, b}(t) = (1 + a e^{2π i t})(1 + b e^{4π i t})` on `UnitAddCircle`. -/
private def trigPolyPair (a b : ℝ) : C(UnitAddCircle, ℂ) :=
  (1 + (a : ℂ) • fourier 1) * (1 + (b : ℂ) • fourier 2)

private theorem trigPolyPair_apply (a b : ℝ) (t : UnitAddCircle) :
    trigPolyPair a b t = (1 + (a : ℂ) * fourier 1 t) * (1 + (b : ℂ) * fourier 2 t) := by
  simp only [trigPolyPair, ContinuousMap.mul_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]

private theorem fourierCoeff_const_mul_fourier (c : ℂ) (k n : ℤ) :
    fourierCoeff (fun t : UnitAddCircle ↦ c * fourier k t) n = if n = k then c else 0 := by
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp

private theorem fourierCoeff_trigPolyPair (a b : ℝ) (n : ℤ) :
    fourierCoeff (trigPolyPair a b) n =
      (if n = 0 then 1 else 0) + (if n = 1 then (a : ℂ) else 0) +
        (if n = 2 then (b : ℂ) else 0) + (if n = 3 then (a : ℂ) * (b : ℂ) else 0) := by
  let f₀ : UnitAddCircle → ℂ := fun t ↦ (1 : ℂ) * fourier 0 t
  let f₁ : UnitAddCircle → ℂ := fun t ↦ (a : ℂ) * fourier 1 t
  let f₂ : UnitAddCircle → ℂ := fun t ↦ (b : ℂ) * fourier 2 t
  let f₃ : UnitAddCircle → ℂ := fun t ↦ ((a : ℂ) * (b : ℂ)) * fourier 3 t
  have hexp : (trigPolyPair a b : UnitAddCircle → ℂ) = f₀ + f₁ + f₂ + f₃ := by
    ext t
    simp only [trigPolyPair_apply, Pi.add_apply, f₀, f₁, f₂, f₃]
    have h0 : fourier 0 t = 1 := fourier_zero
    have h12 : fourier 1 t * fourier 2 t = fourier 3 t := by
      simpa using (fourier_add (T := (1 : ℝ)) (m := 1) (n := 2) (x := t)).symm
    rw [h0, ← h12]
    ring
  have hi₀ : Integrable f₀ haarAddCircle :=
    integrable_haarUnit (continuous_const.mul (fourier 0).continuous)
  have hi₁ : Integrable f₁ haarAddCircle :=
    integrable_haarUnit (continuous_const.mul (fourier 1).continuous)
  have hi₂ : Integrable f₂ haarAddCircle :=
    integrable_haarUnit (continuous_const.mul (fourier 2).continuous)
  have hi₃ : Integrable f₃ haarAddCircle :=
    integrable_haarUnit (continuous_const.mul (fourier 3).continuous)
  have hsum : fourierCoeff (f₀ + f₁ + f₂ + f₃) n =
      fourierCoeff f₀ n + fourierCoeff f₁ n + fourierCoeff f₂ n + fourierCoeff f₃ n := by
    rw [fourierCoeff.add ((hi₀.add hi₁).add hi₂) hi₃,
      fourierCoeff.add (hi₀.add hi₁) hi₂, fourierCoeff.add hi₀ hi₁]
    rfl
  rw [hexp, hsum]
  simp only [f₀, f₁, f₂, f₃, fourierCoeff_const_mul_fourier]

/-- `trigPolyPair r r` and `trigPolyPair r (-r)` have Fourier coefficients of identical modulus at
every frequency `n : ℤ`. -/
private theorem norm_fourierCoeff_trigPolyPair_eq (r : ℝ) (n : ℤ) :
    ‖fourierCoeff (trigPolyPair r r) n‖ = ‖fourierCoeff (trigPolyPair r (-r)) n‖ := by
  rw [fourierCoeff_trigPolyPair, fourierCoeff_trigPolyPair]
  by_cases h0 : n = 0
  · subst h0; norm_num
  by_cases h1 : n = 1
  · subst h1; norm_num
  by_cases h2 : n = 2
  · subst h2; simp
  by_cases h3 : n = 3
  · subst h3; simp
  simp [h0, h1, h2, h3]

/-- If `FourierCoeffLp p` is solid, then `trigPolyPair r r` and `trigPolyPair r (-r)` have
identical `L^p(𝕋)` norms for every `r : ℝ`. -/
private theorem norm_toLp_trigPolyPair_eq_of_solid {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hS : IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM p)) (r : ℝ) :
    ‖ContinuousMap.toLp (E := ℂ) p haarAddCircle ℂ (trigPolyPair r r)‖ =
      ‖ContinuousMap.toLp (E := ℂ) p haarAddCircle ℂ (trigPolyPair r (-r))‖ := by
  let u : FourierCoeffLp p := ⟨ContinuousMap.toLp (E := ℂ) p haarAddCircle ℂ (trigPolyPair r r)⟩
  let v : FourierCoeffLp p :=
    ⟨ContinuousMap.toLp (E := ℂ) p haarAddCircle ℂ (trigPolyPair r (-r))⟩
  have hu_seq (n : ℤ) : fourierCoeffToSeqLM p u n = fourierCoeff (trigPolyPair r r) n := by
    rw [fourierCoeffToSeqLM_apply,
      fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle (trigPolyPair r r))]
  have hv_seq (n : ℤ) : fourierCoeffToSeqLM p v n = fourierCoeff (trigPolyPair r (-r)) n := by
    rw [fourierCoeffToSeqLM_apply,
      fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle (trigPolyPair r (-r)))]
  obtain ⟨u', hu'_eq, hu'_le⟩ := hS.solid v (fourierCoeffToSeqLM p u) fun n ↦ by
    rw [hu_seq, hv_seq, norm_fourierCoeff_trigPolyPair_eq]
  obtain ⟨v', hv'_eq, hv'_le⟩ := hS.solid u (fourierCoeffToSeqLM p v) fun n ↦ by
    rw [hu_seq, hv_seq, norm_fourierCoeff_trigPolyPair_eq]
  have hu' : u' = u := hS.injective hu'_eq
  have hv' : v' = v := hS.injective hv'_eq
  rw [hu'] at hu'_le
  rw [hv'] at hv'_le
  exact le_antisymm hu'_le hv'_le

/-- Pointwise bound `‖trigPolyPair 1 (-1) t‖ ≤ 7 / 2` on `UnitAddCircle`, strictly below
`‖trigPolyPair 1 1 0‖ = 4`. -/
private theorem norm_trigPolyPair_one_neg_one_le (t : UnitAddCircle) :
    ‖trigPolyPair 1 (-1) t‖ ≤ 7 / 2 := by
  induction t using QuotientAddGroup.induction_on with | H x =>
  have hz2 : fourier 2 (x : UnitAddCircle) = fourier 1 (x : UnitAddCircle) ^ 2 := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, fourier_add, sq]
  set z : ℂ := fourier 1 (x : UnitAddCircle)
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [hz_norm, one_pow] at h2
    nlinarith
  have hre_ge : -1 ≤ z.re := by
    have h := Complex.abs_re_le_norm z
    rw [hz_norm] at h
    exact (abs_le.mp h).1
  have hval : trigPolyPair 1 (-1) (x : UnitAddCircle) = (1 + z) ^ 2 * (1 - z) := by
    rw [trigPolyPair_apply, hz2]
    push_cast
    ring
  have h1p : ‖1 + z‖ ^ 2 = 2 * (1 + z.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  have h1m : ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith
  have hsq_le : ‖trigPolyPair 1 (-1) (x : UnitAddCircle)‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
    rw [hval, norm_mul, norm_pow, mul_pow]
    calc
      (‖1 + z‖ ^ 2) ^ 2 * ‖1 - z‖ ^ 2
          = (2 * (1 + z.re)) ^ 2 * (2 * (1 - z.re)) := by rw [h1p, h1m]
      _ = 256 / 27 - 8 * (3 * z.re - 1) ^ 2 * (3 * z.re + 5) / 27 := by ring
      _ ≤ (7 / 2 : ℝ) ^ 2 := by
          have hnonneg : 0 ≤ (3 * z.re - 1) ^ 2 * (3 * z.re + 5) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
  nlinarith [norm_nonneg (trigPolyPair 1 (-1) (x : UnitAddCircle))]

/-- Non-solidity of `FourierCoeffLp ∞` (`ℱL^∞(𝕋)`). -/
private theorem not_isSolidIndexedBKSpace_fourierCoeffLp_top :
    ¬ IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM ∞) := by
  intro hS
  have heq := norm_toLp_trigPolyPair_eq_of_solid hS 1
  set uL := ContinuousMap.toLp (E := ℂ) ∞ haarAddCircle ℂ (trigPolyPair 1 1)
  set vL := ContinuousMap.toLp (E := ℂ) ∞ haarAddCircle ℂ (trigPolyPair 1 (-1))
  have hv_le : ‖vL‖ ≤ 7 / 2 := by
    have hae : ∀ᵐ t ∂(haarAddCircle : Measure UnitAddCircle),
        ‖(vL : UnitAddCircle → ℂ) t‖ ≤ 7 / 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) haarAddCircle
        (trigPolyPair 1 (-1))] with t ht
      rw [ht]
      exact norm_trigPolyPair_one_neg_one_le t
    simpa [ENNReal.toReal_top] using Lp.norm_le_of_ae_bound (by norm_num) hae
  have hu_ge : (4 : ℝ) ≤ ‖uL‖ := by
    have hae : ∀ᵐ t ∂(haarAddCircle : Measure UnitAddCircle),
        ‖trigPolyPair 1 1 t‖ ≤ ‖uL‖ := by
      have htop := ae_le_lpNorm_exponent_top
        (ContinuousMap.memLp (E := ℂ) (p := ∞) (μ := (haarAddCircle : Measure UnitAddCircle))
          ℂ (trigPolyPair 1 1))
      have hnorm : lpNorm (trigPolyPair 1 1) ∞ (haarAddCircle : Measure UnitAddCircle) = ‖uL‖ := by
        rw [← toReal_eLpNorm, Lp.norm_def,
          eLpNorm_congr_ae
            (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) haarAddCircle (trigPolyPair 1 1))]
      rwa [hnorm] at htop
    by_contra! hlt
    let U : Set UnitAddCircle := {t : UnitAddCircle | ‖uL‖ < ‖trigPolyPair 1 1 t‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const (trigPolyPair 1 1).continuous.norm
    have h0_val : ‖trigPolyPair 1 1 (0 : UnitAddCircle)‖ = 4 := by
      rw [trigPolyPair_apply, fourier_eval_zero, fourier_eval_zero]
      norm_num
    have hU_nonempty : U.Nonempty := ⟨0, by simp [U, h0_val, hlt]⟩
    have hU_pos : (haarAddCircle : Measure UnitAddCircle) U ≠ 0 :=
      hU_open.measure_ne_zero haarAddCircle hU_nonempty
    have hU_zero : (haarAddCircle : Measure UnitAddCircle) U = 0 := by
      rw [ae_iff] at hae
      simpa [U, not_le] using hae
    exact hU_pos hU_zero
  linarith

/-- One-dimensional Mean-Value power bound on `[-R, R]`: if `f 0 = 0` and `|f'(x)| ≤ C * |x|^k`
on `[-R, R]`, then `|f(x)| ≤ C * |x|^(k + 1)` on `[-R, R]`. -/
private theorem abs_le_mul_abs_pow_succ_of_hasDerivAt {f f' : ℝ → ℝ} {R C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Icc (-R) R, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc (-R) R, |f' x| ≤ C * |x| ^ k)
    {x : ℝ} (hx : x ∈ Icc (-R) R) :
    |f x| ≤ C * |x| ^ (k + 1) := by
  let S : Set ℝ := Icc (-|x|) |x|
  have hS_sub : S ⊆ Icc (-R) R := by
    have hxR : |x| ≤ R := abs_le.mpr hx
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h0S : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hxS : x ∈ S := ⟨neg_abs_le x, le_abs_self x⟩
  have hconv : Convex ℝ S := convex_Icc (-|x|) |x|
  have hbound (u : ℝ) (hu : u ∈ S) : ‖f' u‖ ≤ C * |x| ^ k := by
    rw [Real.norm_eq_abs]
    have hu_abs : |u| ≤ |x| := abs_le.mpr hu
    exact (hb u (hS_sub hu)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_abs k) hC)
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hd u (hS_sub hu)).hasDerivWithinAt) hbound h0S hxS
  simpa [hf0, Real.norm_eq_abs, pow_succ, mul_assoc] using hmvt

/-- Third-order Taylor remainder bound for `s ↦ (1 + s)^α` on `[-(3/4), 3/4]`. -/
private theorem exists_rpow_one_add_taylor_bound (α : ℝ) :
    ∃ M ≥ 0, ∀ s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4),
      |(1 + s) ^ α - 1 - α * s - α * (α - 1) / 2 * s ^ 2| ≤ M * |s| ^ 3 := by
  let φ : ℝ → ℝ := fun s ↦ (1 + s) ^ α
  let φ₁ : ℝ → ℝ := fun s ↦ α * (1 + s) ^ (α - 1)
  let φ₂ : ℝ → ℝ := fun s ↦ α * (α - 1) * (1 + s) ^ (α - 2)
  let φ₃ : ℝ → ℝ := fun s ↦ α * (α - 1) * (α - 2) * (1 + s) ^ (α - 3)
  have hpos (s : ℝ) (hs : s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) : 0 < 1 + s := by linarith [hs.1]
  have hd₀ (s : ℝ) (hs : s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) : HasDerivAt φ (φ₁ s) s := by
    simpa [φ, φ₁, one_mul, mul_comm] using
      ((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const (Or.inl (hpos s hs).ne')
  have hd₁ (s : ℝ) (hs : s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) : HasDerivAt φ₁ (φ₂ s) s := by
    have h := (((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const
      (p := α - 1) (Or.inl (hpos s hs).ne')).const_mul α
    have heq : α * (1 * (α - 1) * (1 + id s) ^ (α - 1 - 1)) = φ₂ s := by
      dsimp only [φ₂, id_eq]
      rw [show α - 1 - 1 = α - 2 by ring]
      ring
    rwa [heq] at h
  have hd₂ (s : ℝ) (hs : s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) : HasDerivAt φ₂ (φ₃ s) s := by
    have h := (((hasDerivAt_id s).const_add (1 : ℝ)).rpow_const
      (p := α - 2) (Or.inl (hpos s hs).ne')).const_mul (α * (α - 1))
    have heq : α * (α - 1) * (1 * (α - 2) * (1 + id s) ^ (α - 2 - 1)) = φ₃ s := by
      dsimp only [φ₃, id_eq]
      rw [show α - 2 - 1 = α - 3 by ring]
      ring
    rwa [heq] at h
  have hcont₃ : ContinuousOn φ₃ (Icc (-(3 / 4 : ℝ)) (3 / 4)) := fun s hs ↦
    (continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (hpos s hs).ne'))).continuousWithinAt
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₃
  let M : ℝ := max C₃ 0
  have hM : 0 ≤ M := le_max_right C₃ 0
  have hb₂ (s : ℝ) (hs : s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) :
      |φ₂ s - α * (α - 1)| ≤ M * |s| ^ 1 := by
    refine abs_le_mul_abs_pow_succ_of_hasDerivAt (f := fun x ↦ φ₂ x - α * (α - 1))
      (f' := φ₃) (R := 3 / 4) (k := 0) hM (by simp [φ₂])
      (fun u hu ↦ (hd₂ u hu).sub_const _) (fun u hu ↦ ?_) hs
    have huC := hC₃ u hu
    rw [Real.norm_eq_abs] at huC
    rw [pow_zero, mul_one]
    exact huC.trans (le_max_left C₃ 0)
  have hb₁ (s : ℝ) (hs : s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) :
      |φ₁ s - α - α * (α - 1) * s| ≤ M * |s| ^ 2 := by
    refine abs_le_mul_abs_pow_succ_of_hasDerivAt
      (f := fun x ↦ φ₁ x - α - α * (α - 1) * x)
      (f' := fun x ↦ φ₂ x - α * (α - 1)) (R := 3 / 4) (k := 1) hM (by simp [φ₁])
      (fun u hu ↦ ?_) hb₂ hs
    have hlin : HasDerivAt (fun x : ℝ ↦ α * (α - 1) * x) (α * (α - 1)) u := by
      simpa using (hasDerivAt_id u).const_mul (α * (α - 1))
    exact ((hd₁ u hu).sub_const α).sub hlin
  refine ⟨M, hM, fun s hs ↦ ?_⟩
  refine abs_le_mul_abs_pow_succ_of_hasDerivAt
    (f := fun x ↦ φ x - 1 - α * x - α * (α - 1) / 2 * x ^ 2)
    (f' := fun x ↦ φ₁ x - α - α * (α - 1) * x) (R := 3 / 4) (k := 2) hM (by simp [φ])
    (fun u hu ↦ ?_) hb₁ hs
  have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α u := by
    simpa using (hasDerivAt_id u).const_mul α
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    have hm := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    change HasDerivAt (fun x : ℝ ↦ x * x) (1 * u + u * 1) u at hm
    simp_rw [← sq] at hm
    rwa [show 1 * u + u * 1 = 2 * u by ring] at hm
  have hquad : HasDerivAt (fun x : ℝ ↦ α * (α - 1) / 2 * x ^ 2) (α * (α - 1) * u) u :=
    (show α * (α - 1) / 2 * (2 * u) = α * (α - 1) * u by ring) ▸
      hpow.const_mul (α * (α - 1) / 2)
  exact (((hd₀ u hu).sub_const 1).sub hlin).sub hquad

/-- Norm-power identity `‖1 + r * fourier k t‖^q = (1 + 2 * r * re(fourier k t) + r^2)^(q / 2)`
on `UnitAddCircle`. -/
private theorem norm_one_add_mul_fourier_rpow (r q : ℝ) (k : ℤ) (t : UnitAddCircle) :
    ‖1 + (r : ℂ) * fourier k t‖ ^ q =
      (1 + (2 * r * (fourier k t).re + r ^ 2)) ^ (q / 2) := by
  set z : ℂ := fourier k t
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [hz_norm, one_pow] at h2
    nlinarith
  have hw_sq : ‖1 + (r : ℂ) * z‖ ^ 2 = 1 + (2 * r * z.re + r ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_add]
    nlinarith
  calc
    ‖1 + (r : ℂ) * z‖ ^ q
        = ‖1 + (r : ℂ) * z‖ ^ ((2 : ℝ) * (q / 2)) := by ring_nf
    _ = (‖1 + (r : ℂ) * z‖ ^ (2 : ℝ)) ^ (q / 2) :=
        Real.rpow_mul (norm_nonneg _) 2 (q / 2)
    _ = (‖1 + (r : ℂ) * z‖ ^ 2) ^ (q / 2) := by rw [Real.rpow_two]
    _ = (1 + (2 * r * z.re + r ^ 2)) ^ (q / 2) := by rw [hw_sq]

private theorem abs_two_mul_add_sq_le {r c : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 1 / 4) (hc : |c| ≤ 1) :
    |2 * r * c + r ^ 2| ≤ 3 * r ∧ 2 * r * c + r ^ 2 ∈ Icc (-(3 / 4 : ℝ)) (3 / 4) := by
  have habs : |2 * r * c + r ^ 2| ≤ 3 * r := by
    calc
      |2 * r * c + r ^ 2| ≤ |2 * r * c| + |r ^ 2| := abs_add_le _ _
      _ = 2 * r * |c| + r * r := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_pos hr0, sq, abs_mul, abs_of_pos hr0]
      _ ≤ 2 * r * 1 + 1 * r := by nlinarith
      _ = 3 * r := by ring
  have h34 : |2 * r * c + r ^ 2| ≤ 3 / 4 := habs.trans (by linarith)
  exact ⟨habs, abs_le.mp h34⟩

/-- Exact Haar integral `∫ t, fourier k t ∂haarAddCircle = if k = 0 then 1 else 0` on
`UnitAddCircle`. -/
private theorem integral_fourier_unitAddCircle (k : ℤ) :
    ∫ t : UnitAddCircle, fourier k t ∂haarAddCircle = if k = 0 then 1 else 0 := by
  have hc := congr_fun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-k)
  simp only [fourierCoeff, neg_neg, smul_eq_mul, mul_one, Pi.single_apply, neg_eq_zero] at hc
  exact hc

/-- Exact Haar integral `∫ t : UnitAddCircle, re(fourier 2 t) ∂haarAddCircle = 0`. -/
private theorem integral_re_fourier_two :
    ∫ t : UnitAddCircle, (fourier 2 t).re ∂haarAddCircle = 0 := by
  set a₂ : UnitAddCircle := ↑((1 : ℝ) / 2 / (2 : ℤ))
  have hshift (t : UnitAddCircle) : (fourier 2 (t + a₂)).re = -(fourier 2 t).re := by
    rw [fourier_add_half_inv_index (by decide : (2 : ℤ) ≠ 0) zero_lt_one t, Complex.neg_re]
  exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle) hshift

private theorem integral_re_fourier_one_sq_mul_re_fourier_two :
    ∫ t : UnitAddCircle, (fourier 1 t).re ^ 2 * (fourier 2 t).re ∂haarAddCircle = 1 / 4 := by
  have hmul (m n : ℤ) (t : UnitAddCircle) : fourier m t * fourier n t = fourier (m + n) t :=
    (fourier_add (T := (1 : ℝ)) (m := m) (n := n) (x := t)).symm
  have hre (k : ℤ) (t : UnitAddCircle) :
      (((fourier k t).re : ℝ) : ℂ) = (fourier k t + fourier (-k) t) / 2 := by
    rw [fourier_neg]; apply Complex.ext <;> simp
  have hprod (t : UnitAddCircle) :
      (((fourier 1 t).re ^ 2 * (fourier 2 t).re : ℝ) : ℂ) =
        (1 / 4 : ℂ) * fourier 0 t + (1 / 8 : ℂ) * fourier 4 t +
          (1 / 8 : ℂ) * fourier (-4) t + (1 / 4 : ℂ) * fourier 2 t +
          (1 / 4 : ℂ) * fourier (-2) t := by
    push_cast
    rw [hre 1 t, hre 2 t, show ((fourier 1 t + fourier (-1) t) / 2) ^ 2 =
      (fourier 1 t * fourier 1 t + 2 * (fourier 1 t * fourier (-1) t) +
        fourier (-1) t * fourier (-1) t) / 4 by ring,
      hmul 1 1 t, hmul 1 (-1) t, hmul (-1) (-1) t]
    change (fourier 2 t + 2 * fourier 0 t + fourier (-2) t) / 4 *
      ((fourier 2 t + fourier (-2) t) / 2) = _
    rw [show (fourier 2 t + 2 * fourier 0 t + fourier (-2) t) / 4 *
        ((fourier 2 t + fourier (-2) t) / 2) =
      (fourier 2 t * fourier 2 t + fourier 2 t * fourier (-2) t +
        2 * (fourier 0 t * fourier 2 t) + 2 * (fourier 0 t * fourier (-2) t) +
        fourier (-2) t * fourier 2 t + fourier (-2) t * fourier (-2) t) / 8 by ring,
      hmul 2 2 t, hmul 2 (-2) t, hmul 0 2 t, hmul 0 (-2) t, hmul (-2) 2 t, hmul (-2) (-2) t]
    change (fourier 4 t + fourier 0 t + 2 * fourier 2 t + 2 * fourier (-2) t +
      fourier 0 t + fourier (-4) t) / 8 = _
    ring
  have hint_real : Integrable
      (fun t : UnitAddCircle ↦ (fourier 1 t).re ^ 2 * (fourier 2 t).re) haarAddCircle :=
    integrable_haarUnit (((Complex.continuous_re.comp (fourier 1).continuous).pow 2).mul
      (Complex.continuous_re.comp (fourier 2).continuous))
  let g₀ : UnitAddCircle → ℂ := fun t ↦ (1 / 4 : ℂ) * fourier 0 t
  let g₁ : UnitAddCircle → ℂ := fun t ↦ (1 / 8 : ℂ) * fourier 4 t
  let g₂ : UnitAddCircle → ℂ := fun t ↦ (1 / 8 : ℂ) * fourier (-4) t
  let g₃ : UnitAddCircle → ℂ := fun t ↦ (1 / 4 : ℂ) * fourier 2 t
  let g₄ : UnitAddCircle → ℂ := fun t ↦ (1 / 4 : ℂ) * fourier (-2) t
  have hi (c : ℂ) (k : ℤ) :
      Integrable (fun t : UnitAddCircle ↦ c * fourier k t) haarAddCircle :=
    integrable_haarUnit (continuous_const.mul (fourier k).continuous)
  have hcast : ((∫ t : UnitAddCircle,
      (fourier 1 t).re ^ 2 * (fourier 2 t).re ∂haarAddCircle : ℝ) : ℂ) = (1 / 4 : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
    change ∫ t : UnitAddCircle,
      (((fourier 1 t).re ^ 2 * (fourier 2 t).re : ℝ) : ℂ) ∂haarAddCircle =
        ((∫ t : UnitAddCircle,
          (fourier 1 t).re ^ 2 * (fourier 2 t).re ∂haarAddCircle : ℝ) : ℂ) at hcomm
    rw [← hcomm]; simp_rw [hprod]
    change ∫ t : UnitAddCircle, (((g₀ + g₁ + g₂ + g₃) t) + g₄ t) ∂haarAddCircle = 1 / 4
    rw [integral_add (((hi _ _).add (hi _ _)).add (hi _ _) |>.add (hi _ _)) (hi _ _)]
    change (∫ t : UnitAddCircle, ((g₀ + g₁ + g₂) t + g₃ t) ∂haarAddCircle) + _ = 1 / 4
    rw [integral_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _)]
    change ((∫ t : UnitAddCircle, ((g₀ + g₁) t + g₂ t) ∂haarAddCircle) + _) + _ = 1 / 4
    rw [integral_add ((hi _ _).add (hi _ _)) (hi _ _)]
    change (((∫ t : UnitAddCircle, (g₀ t + g₁ t) ∂haarAddCircle) + _) + _) + _ = 1 / 4
    rw [integral_add (hi _ _) (hi _ _)]
    simp only [integral_const_mul, integral_fourier_unitAddCircle]
    norm_num
  exact Complex.ofReal_injective (by simpa using hcast)

private def rescaledFactorP (q r : ℝ) (t : UnitAddCircle) : ℝ :=
  (‖1 + (r : ℂ) * fourier 1 t‖ ^ q - 1 - q * r * (fourier 1 t).re) / r ^ 2

private def rescaledFactorQ (q r : ℝ) (t : UnitAddCircle) : ℝ :=
  (‖1 + (r : ℂ) * fourier 2 t‖ ^ q - ‖1 - (r : ℂ) * fourier 2 t‖ ^ q) / r

/-- If `FourierCoeffLp p` (`1 ≤ p < ∞`) is solid, then for every `r > 0` the rescaled integral
`∫ P(q, r, t) * Q(q, r, t) ∂haarAddCircle` vanishes by translation symmetry on `UnitAddCircle`. -/
private theorem integral_rescaledFactor_mul_eq_zero_of_solid
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hS : IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM p)) {r : ℝ} (hr : 0 < r) :
    ∫ t : UnitAddCircle,
      rescaledFactorP p.toReal r t * rescaledFactorQ p.toReal r t ∂haarAddCircle = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set q : ℝ := p.toReal
  have hq_pos : 0 < q :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p))
  let g : UnitAddCircle → ℝ := fun t ↦ ‖1 + (r : ℂ) * fourier 1 t‖ ^ q
  let h : UnitAddCircle → ℝ := fun t ↦
    ‖1 + (r : ℂ) * fourier 2 t‖ ^ q - ‖1 - (r : ℂ) * fourier 2 t‖ ^ q
  have hcont_g : Continuous g :=
    (continuous_const.add (continuous_const.mul (fourier 1).continuous)).norm.rpow_const
      fun _ ↦ Or.inr hq_pos.le
  have hcont_h : Continuous h :=
    ((continuous_const.add (continuous_const.mul (fourier 2).continuous)).norm.rpow_const
      fun _ ↦ Or.inr hq_pos.le).sub
    ((continuous_const.sub (continuous_const.mul (fourier 2).continuous)).norm.rpow_const
      fun _ ↦ Or.inr hq_pos.le)
  have hcont_re : Continuous (fun t : UnitAddCircle ↦ (fourier 1 t).re) :=
    Complex.continuous_re.comp (fourier 1).continuous
  have hD_zero : ∫ t : UnitAddCircle, g t * h t ∂haarAddCircle = 0 := by
    have hnorm_eq := norm_toLp_trigPolyPair_eq_of_solid hS r
    have hLp_eq (F : C(UnitAddCircle, ℂ)) :
        ‖ContinuousMap.toLp (E := ℂ) p haarAddCircle ℂ F‖ ^ q =
          ∫ t : UnitAddCircle, ‖F t‖ ^ q ∂haarAddCircle := by
      have hlp : ‖ContinuousMap.toLp (E := ℂ) p haarAddCircle ℂ F‖ =
          lpNorm F p haarAddCircle := by
        rw [← toReal_eLpNorm, Lp.norm_def,
          eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle F)]
      rw [hlp, lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top F.continuous.aestronglyMeasurable]
      exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hq_pos.ne'
    have hint_u : Integrable (fun t : UnitAddCircle ↦ ‖trigPolyPair r r t‖ ^ q) haarAddCircle :=
      integrable_haarUnit ((trigPolyPair r r).continuous.norm.rpow_const fun _ ↦ Or.inr hq_pos.le)
    have hint_v : Integrable (fun t : UnitAddCircle ↦ ‖trigPolyPair r (-r) t‖ ^ q) haarAddCircle :=
      integrable_haarUnit
        ((trigPolyPair r (-r)).continuous.norm.rpow_const fun _ ↦ Or.inr hq_pos.le)
    have hsub_zero :
        ∫ t : UnitAddCircle,
          (‖trigPolyPair r r t‖ ^ q - ‖trigPolyPair r (-r) t‖ ^ q) ∂haarAddCircle = 0 := by
      rw [integral_sub hint_u hint_v, ← hLp_eq (trigPolyPair r r),
        ← hLp_eq (trigPolyPair r (-r)), hnorm_eq, sub_self]
    have hfact (t : UnitAddCircle) :
        g t * h t = ‖trigPolyPair r r t‖ ^ q - ‖trigPolyPair r (-r) t‖ ^ q := by
      have hneg : (1 : ℂ) + ((-r : ℝ) : ℂ) * fourier 2 t = 1 - (r : ℂ) * fourier 2 t := by
        push_cast; ring
      simp only [g, h, trigPolyPair_apply, hneg, norm_mul]
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_sub]
    simpa only [hfact] using hsub_zero
  have hint_h_zero : ∫ t : UnitAddCircle, h t ∂haarAddCircle = 0 := by
    set a₂ : UnitAddCircle := ↑((1 : ℝ) / 2 / (2 : ℤ))
    have hshift (t : UnitAddCircle) : h (t + a₂) = -h t := by
      simp only [h]
      rw [fourier_add_half_inv_index (by decide : (2 : ℤ) ≠ 0) zero_lt_one t]
      have h1 : (1 : ℂ) + (r : ℂ) * -fourier 2 t = 1 - (r : ℂ) * fourier 2 t := by ring
      have h2 : (1 : ℂ) - (r : ℂ) * -fourier 2 t = 1 + (r : ℂ) * fourier 2 t := by ring
      rw [h1, h2, neg_sub]
    exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle) hshift
  have hint_re_h_zero : ∫ t : UnitAddCircle, (fourier 1 t).re * h t ∂haarAddCircle = 0 := by
    set a₁ : UnitAddCircle := ↑((1 : ℝ) / 2 / (1 : ℤ))
    have hshift (t : UnitAddCircle) :
        (fourier 1 (t + a₁)).re * h (t + a₁) = -((fourier 1 t).re * h t) := by
      have hf1 : fourier 1 (t + a₁) = -fourier 1 t :=
        fourier_add_half_inv_index one_ne_zero zero_lt_one t
      have hf2 : fourier 2 (t + a₁) = fourier 2 t := by
        rw [show (2 : ℤ) = 1 + 1 by rfl, fourier_add, hf1, neg_mul_neg, ← fourier_add]
      simp only [h, hf1, hf2, Complex.neg_re, neg_mul]
    exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle) hshift
  let f₁ : UnitAddCircle → ℝ := fun t ↦ (r ^ 3)⁻¹ * (g t * h t)
  let f₂ : UnitAddCircle → ℝ := fun t ↦ (r ^ 3)⁻¹ * h t
  let f₃ : UnitAddCircle → ℝ := fun t ↦ ((r ^ 3)⁻¹ * (q * r)) * ((fourier 1 t).re * h t)
  have hsplit (t : UnitAddCircle) :
      rescaledFactorP q r t * rescaledFactorQ q r t = (f₁ - f₂) t - f₃ t := by
    simp only [rescaledFactorP, rescaledFactorQ, g, h, f₁, f₂, f₃, Pi.sub_apply]
    field_simp [hr.ne']
  have hi₁ : Integrable f₁ haarAddCircle :=
    (integrable_haarUnit (hcont_g.mul hcont_h)).const_mul _
  have hi₂ : Integrable f₂ haarAddCircle := (integrable_haarUnit hcont_h).const_mul _
  have hi₃ : Integrable f₃ haarAddCircle :=
    (integrable_haarUnit (hcont_re.mul hcont_h)).const_mul _
  simp_rw [hsplit]
  rw [integral_sub (hi₁.sub hi₂) hi₃]
  change (∫ t : UnitAddCircle, f₁ t - f₂ t ∂haarAddCircle) - _ = 0
  rw [integral_sub hi₁ hi₂]
  simp only [f₁, f₂, f₃, integral_const_mul, hD_zero, hint_h_zero, hint_re_h_zero, mul_zero,
    sub_zero]

private theorem abs_rescaledFactorP_sub_le {q M r : ℝ} (hM : 0 ≤ M)
    (hTay : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4),
      |(1 + s) ^ (q / 2) - 1 - (q / 2) * s - (q / 2) * (q / 2 - 1) / 2 * s ^ 2| ≤ M * |s| ^ 3)
    (hr0 : 0 < r) (hr4 : r ≤ 1 / 4) (t : UnitAddCircle) :
    |rescaledFactorP q r t -
        (q / 2 + 2 * (q / 2) * (q / 2 - 1) * (fourier 1 t).re ^ 2)| ≤
      (5 * |(q / 2) * (q / 2 - 1)| / 2 + 27 * M) * r := by
  set α : ℝ := q / 2
  have hq : q = 2 * α := by simp only [α]; ring
  set c₁ : ℝ := (fourier 1 t).re
  have hc₁ : |c₁| ≤ 1 := by
    have h1 := Complex.abs_re_le_norm (fourier 1 t)
    rwa [fourier_apply, Circle.norm_coe] at h1
  obtain ⟨hs_abs, hsK⟩ := abs_two_mul_add_sq_le hr0 hr4 hc₁
  set s : ℝ := 2 * r * c₁ + r ^ 2
  have hg_eq : ‖1 + (r : ℂ) * fourier 1 t‖ ^ q = (1 + s) ^ α :=
    norm_one_add_mul_fourier_rpow r q 1 t
  set R₂ : ℝ := (1 + s) ^ α - 1 - α * s - α * (α - 1) / 2 * s ^ 2
  have hR₂ : |R₂| ≤ 27 * M * r ^ 3 :=
    ((hTay s hsK).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) hs_abs 3) hM)).trans_eq (by ring)
  have hP_decomp : rescaledFactorP q r t - (α + 2 * α * (α - 1) * c₁ ^ 2) =
      α * (α - 1) / 2 * (4 * c₁ + r) * r + R₂ / r ^ 2 := by
    rw [rescaledFactorP, hg_eq]; simp only [R₂, hq, s, c₁]; field_simp [hr0.ne']; ring
  have h4c : |4 * c₁ + r| ≤ 5 := abs_le.mpr ⟨by linarith [(abs_le.mp hc₁).1],
    by linarith [(abs_le.mp hc₁).2]⟩
  have h1 : |α * (α - 1)| / 2 * |4 * c₁ + r| ≤ 5 * |α * (α - 1)| / 2 := by
    nlinarith [abs_nonneg (α * (α - 1))]
  have hterm1 : |α * (α - 1) / 2 * (4 * c₁ + r) * r| ≤ 5 * |α * (α - 1)| / 2 * r := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_right h1 hr0.le
  have hterm2 : |R₂ / r ^ 2| ≤ 27 * M * r := by
    rw [abs_div, abs_of_pos (pow_pos hr0 2), div_le_iff₀ (pow_pos hr0 2)]; linarith
  rw [hP_decomp]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private theorem abs_rescaledFactorQ_sub_le {q M r : ℝ} (hM : 0 ≤ M)
    (hTay : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (3 / 4),
      |(1 + s) ^ (q / 2) - 1 - (q / 2) * s - (q / 2) * (q / 2 - 1) / 2 * s ^ 2| ≤ M * |s| ^ 3)
    (hr0 : 0 < r) (hr4 : r ≤ 1 / 4) (t : UnitAddCircle) :
    |rescaledFactorQ q r t - 4 * (q / 2) * (fourier 2 t).re| ≤
      (9 * |(q / 2) * (q / 2 - 1)| + 54 * M) * r := by
  set α : ℝ := q / 2
  set c₂ : ℝ := (fourier 2 t).re
  have hc₂ : |c₂| ≤ 1 := by
    have h1 := Complex.abs_re_le_norm (fourier 2 t)
    rwa [fourier_apply, Circle.norm_coe] at h1
  obtain ⟨hsp_abs, hspK⟩ := abs_two_mul_add_sq_le hr0 hr4 hc₂
  obtain ⟨hsm_abs, hsmK⟩ := abs_two_mul_add_sq_le hr0 hr4 (c := -c₂) (by simpa using hc₂)
  set sp : ℝ := 2 * r * c₂ + r ^ 2
  set sm : ℝ := 2 * r * (-c₂) + r ^ 2
  have hminus : ‖1 - (r : ℂ) * fourier 2 t‖ ^ q = (1 + sm) ^ α := by
    have hsub : (1 : ℂ) - (r : ℂ) * fourier 2 t = 1 + ((-r : ℝ) : ℂ) * fourier 2 t := by
      push_cast; ring
    rw [hsub, norm_one_add_mul_fourier_rpow (-r) q 2 t]
    congr 1
    simp only [sm, c₂]
    ring
  have hrem1 (u : ℝ) (huK : u ∈ Icc (-(3 / 4 : ℝ)) (3 / 4)) (hu3 : |u| ≤ 3 * r) :
      |(1 + u) ^ α - 1 - α * u| ≤ (9 * |α * (α - 1)| / 2 + 27 * M) * r ^ 2 := by
    set Ru : ℝ := (1 + u) ^ α - 1 - α * u - α * (α - 1) / 2 * u ^ 2
    have hpow3 : |u| ^ 3 ≤ (3 * r) ^ 2 := by
      rw [show |u| ^ 3 = |u| ^ 2 * |u| by ring, ← mul_one ((3 * r) ^ 2)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu3 2) (hu3.trans (by linarith))
        (abs_nonneg u) (by positivity)
    have hRu : |Ru| ≤ 27 * M * r ^ 2 :=
      ((hTay u huK).trans (mul_le_mul_of_nonneg_left hpow3 hM)).trans (by nlinarith)
    have hu2 : u ^ 2 ≤ (3 * r) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu3 2
    have hquad : |α * (α - 1) / 2 * u ^ 2| ≤ 9 * |α * (α - 1)| / 2 * r ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg u)]
      nlinarith [abs_nonneg (α * (α - 1))]
    rw [show (1 + u) ^ α - 1 - α * u = α * (α - 1) / 2 * u ^ 2 + Ru by simp only [Ru]; ring]
    exact (abs_add_le _ _).trans ((add_le_add hquad hRu).trans_eq (by ring))
  have hplus : ‖1 + (r : ℂ) * fourier 2 t‖ ^ q = (1 + sp) ^ α :=
    norm_one_add_mul_fourier_rpow r q 2 t
  have hQ_decomp : rescaledFactorQ q r t - 4 * α * c₂ =
      (((1 + sp) ^ α - 1 - α * sp) - ((1 + sm) ^ α - 1 - α * sm)) / r := by
    rw [rescaledFactorQ, hplus, hminus]; simp only [sp, sm, c₂]; field_simp [hr0.ne']; ring
  rw [hQ_decomp, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
  exact (abs_sub _ _).trans
    ((add_le_add (hrem1 sp hspK hsp_abs) (hrem1 sm hsmK hsm_abs)).trans_eq (by ring))

/-- Uniform `O(r)` Taylor approximation of `rescaledFactorP q r * rescaledFactorQ q r` on
`UnitAddCircle` for `0 < r ≤ 1 / 4`. -/
private theorem exists_rescaledFactor_mul_approx (q : ℝ) :
    let α := q / 2
    ∃ K > 0, ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 → ∀ t : UnitAddCircle,
      |((α + 2 * α * (α - 1) * (fourier 1 t).re ^ 2) * (4 * α * (fourier 2 t).re)) -
          rescaledFactorP q r t * rescaledFactorQ q r t| ≤ K * r := by
  set α : ℝ := q / 2
  obtain ⟨M, hM, hTay⟩ := exists_rpow_one_add_taylor_bound α
  let A : UnitAddCircle → ℝ := fun t ↦ α + 2 * α * (α - 1) * (fourier 1 t).re ^ 2
  let B : UnitAddCircle → ℝ := fun t ↦ 4 * α * (fourier 2 t).re
  let CA : ℝ := 5 * |α * (α - 1)| / 2 + 27 * M
  let CB : ℝ := 9 * |α * (α - 1)| + 54 * M
  let MA : ℝ := |α| + 2 * |α * (α - 1)|
  let MB : ℝ := 4 * |α| + CB
  let K : ℝ := CA * MB + MA * CB + 1
  have hCA_nonneg : 0 ≤ CA := by simp only [CA]; positivity
  have hCB_nonneg : 0 ≤ CB := by simp only [CB]; positivity
  have hK_pos : 0 < K := by simp only [K, MA, MB]; positivity
  refine ⟨K, hK_pos, fun {r} hr0 hr4 t ↦ ?_⟩
  set c₁ : ℝ := (fourier 1 t).re
  set c₂ : ℝ := (fourier 2 t).re
  have hc₁ : |c₁| ≤ 1 := by
    have h1 := Complex.abs_re_le_norm (fourier 1 t)
    rwa [fourier_apply, Circle.norm_coe] at h1
  have hc₂ : |c₂| ≤ 1 := by
    have h1 := Complex.abs_re_le_norm (fourier 2 t)
    rwa [fourier_apply, Circle.norm_coe] at h1
  have hP_err : |rescaledFactorP q r t - A t| ≤ CA * r :=
    abs_rescaledFactorP_sub_le hM hTay hr0 hr4 t
  have hQ_err : |rescaledFactorQ q r t - B t| ≤ CB * r :=
    abs_rescaledFactorQ_sub_le hM hTay hr0 hr4 t
  have hA_le : |A t| ≤ MA := by
    simp only [A, MA]
    have hsq1 : c₁ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc₁ 2
    calc
      |α + 2 * α * (α - 1) * c₁ ^ 2|
          ≤ |α| + |2 * α * (α - 1) * c₁ ^ 2| := abs_add_le _ _
      _ = |α| + 2 * |α * (α - 1)| * c₁ ^ 2 := by
          congr 1
          rw [show 2 * α * (α - 1) * c₁ ^ 2 = 2 * (α * (α - 1)) * c₁ ^ 2 by ring,
            abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg c₁)]
      _ ≤ |α| + 2 * |α * (α - 1)| * 1 := by gcongr
      _ = |α| + 2 * |α * (α - 1)| := by ring
  have hB_le : |B t| ≤ 4 * |α| := by
    simp only [B]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    nlinarith [abs_nonneg α]
  have hQ_le : |rescaledFactorQ q r t| ≤ MB := by
    have hr1 : r ≤ 1 := hr4.trans (by norm_num)
    rw [show rescaledFactorQ q r t = (rescaledFactorQ q r t - B t) + B t by ring]
    exact (abs_add_le _ _).trans ((add_le_add hQ_err hB_le).trans (by simp only [MB]; nlinarith))
  rw [show A t * B t - rescaledFactorP q r t * rescaledFactorQ q r t =
    (A t - rescaledFactorP q r t) * rescaledFactorQ q r t +
      A t * (B t - rescaledFactorQ q r t) by ring]
  calc
    |(A t - rescaledFactorP q r t) * rescaledFactorQ q r t +
        A t * (B t - rescaledFactorQ q r t)|
        ≤ |rescaledFactorP q r t - A t| * |rescaledFactorQ q r t| +
            |A t| * |rescaledFactorQ q r t - B t| := by
        rw [abs_sub_comm (rescaledFactorP q r t), abs_sub_comm (rescaledFactorQ q r t),
          ← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ (CA * r) * MB + MA * (CB * r) := by gcongr
    _ ≤ K * r := by simp only [K]; nlinarith

/-- Non-solidity of `FourierCoeffLp p` for finite exponents `1 ≤ p < ∞` with `p ≠ 2`. -/
private theorem not_isSolidIndexedBKSpace_fourierCoeffLp_of_ne_top_of_ne_two
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    ¬ IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM p) := by
  intro hS
  set q : ℝ := p.toReal
  have hq_ge_one : 1 ≤ q := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    apply hp2
    have h2 : p.toReal = (2 : ℝ≥0∞).toReal := by simpa [q] using hq2
    exact (ENNReal.toReal_eq_toReal_iff' hp_top (by simp)).mp h2
  set α : ℝ := q / 2
  have hα_pos : 0 < α := by positivity
  have hα_ne_one : α ≠ 1 := by
    intro hα1
    apply hq_ne_two
    linarith [show α = q / 2 from rfl]
  let A : UnitAddCircle → ℝ := fun t ↦ α + 2 * α * (α - 1) * (fourier 1 t).re ^ 2
  let B : UnitAddCircle → ℝ := fun t ↦ 4 * α * (fourier 2 t).re
  have hL_val : ∫ t : UnitAddCircle, A t * B t ∂haarAddCircle = 2 * α ^ 2 * (α - 1) := by
    have hexp (t : UnitAddCircle) :
        A t * B t =
          (4 * α ^ 2) * (fourier 2 t).re +
            (8 * α ^ 2 * (α - 1)) * ((fourier 1 t).re ^ 2 * (fourier 2 t).re) := by
      simp only [A, B]; ring
    have hint1 : Integrable (fun t : UnitAddCircle ↦ (fourier 2 t).re) haarAddCircle :=
      integrable_haarUnit (Complex.continuous_re.comp (fourier 2).continuous)
    have hint2 : Integrable
        (fun t : UnitAddCircle ↦ (fourier 1 t).re ^ 2 * (fourier 2 t).re) haarAddCircle :=
      integrable_haarUnit (((Complex.continuous_re.comp (fourier 1).continuous).pow 2).mul
        (Complex.continuous_re.comp (fourier 2).continuous))
    simp_rw [hexp]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_re_fourier_two, integral_re_fourier_one_sq_mul_re_fourier_two]
    ring
  set L : ℝ := ∫ t : UnitAddCircle, A t * B t ∂haarAddCircle
  have hL_ne : L ≠ 0 := by
    rw [hL_val]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hα_pos.ne'))
      (sub_ne_zero.mpr hα_ne_one)
  have hL_abs_pos : 0 < |L| := abs_pos.mpr hL_ne
  obtain ⟨K, hK_pos, happrox⟩ := exists_rescaledFactor_mul_approx q
  let r₀ : ℝ := min (1 / 4) (|L| / (2 * K))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_le4 : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr₀_leL : r₀ ≤ |L| / (2 * K) := min_le_right _ _
  have hint_AB : Integrable (fun t : UnitAddCircle ↦ A t * B t) haarAddCircle :=
    integrable_haarUnit <|
      (continuous_const.add (continuous_const.mul
        ((Complex.continuous_re.comp (fourier 1).continuous).pow 2))).mul
      (continuous_const.mul (Complex.continuous_re.comp (fourier 2).continuous))
  have hint_PQ : Integrable
      (fun t : UnitAddCircle ↦ rescaledFactorP q r₀ t * rescaledFactorQ q r₀ t)
      haarAddCircle := by
    have hcontP : Continuous (rescaledFactorP q r₀) :=
      ((((continuous_const.add (continuous_const.mul (fourier 1).continuous)).norm.rpow_const
        fun _ ↦ Or.inr hq_pos.le).sub continuous_const).sub
        (continuous_const.mul (Complex.continuous_re.comp (fourier 1).continuous))).div_const _
    have hcontQ : Continuous (rescaledFactorQ q r₀) :=
      (((continuous_const.add (continuous_const.mul (fourier 2).continuous)).norm.rpow_const
        fun _ ↦ Or.inr hq_pos.le).sub
      ((continuous_const.sub (continuous_const.mul (fourier 2).continuous)).norm.rpow_const
        fun _ ↦ Or.inr hq_pos.le)).div_const _
    exact integrable_haarUnit (hcontP.mul hcontQ)
  have hL_le : |L| ≤ K * r₀ := by
    have hL_eq : L = ∫ t : UnitAddCircle,
        (A t * B t - rescaledFactorP q r₀ t * rescaledFactorQ q r₀ t) ∂haarAddCircle := by
      rw [integral_sub hint_AB hint_PQ,
        integral_rescaledFactor_mul_eq_zero_of_solid hp_top hS hr₀_pos, sub_zero]
    rw [hL_eq, ← Real.norm_eq_abs]
    calc
      ‖∫ t : UnitAddCircle,
          (A t * B t - rescaledFactorP q r₀ t * rescaledFactorQ q r₀ t) ∂haarAddCircle‖
          ≤ ∫ t : UnitAddCircle,
              ‖A t * B t - rescaledFactorP q r₀ t * rescaledFactorQ q r₀ t‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _t : UnitAddCircle, K * r₀ ∂haarAddCircle := by
        refine integral_mono_ae (hint_AB.sub hint_PQ).norm (integrable_const _)
          (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact happrox hr₀_pos hr₀_le4 t
      _ = K * r₀ := by simp [integral_const, measureReal_def, measure_univ]
  have hK_mul : K * r₀ ≤ |L| / 2 := by
    calc
      K * r₀ ≤ K * (|L| / (2 * K)) := mul_le_mul_of_nonneg_left hr₀_leL hK_pos.le
      _ = |L| / 2 := by field_simp [hK_pos.ne']
  linarith

end NonSolid

/-- **Failure of solidity for `ℱL^p(𝕋)` when `p ≠ 2`**: for every exponent `1 ≤ p ≤ ∞` with
`p ≠ 2`, the Fourier coefficient BK-space `FourierCoeffLp p` on `UnitAddCircle` is **not** solid. -/
theorem not_isSolidIndexedBKSpace_fourierCoeffLp_of_ne_two
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 2) :
    ¬ IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM p) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact not_isSolidIndexedBKSpace_fourierCoeffLp_top
  · exact not_isSolidIndexedBKSpace_fourierCoeffLp_of_ne_top_of_ne_two hp_top hp

/-- **Sharp characterization of solidity for `ℱL^p(𝕋)` (`1 ≤ p ≤ ∞`)**: `FourierCoeffLp p` is a
solid indexed BK-space if and only if `p = 2`. -/
theorem isSolidIndexedBKSpace_fourierCoeffLp_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsSolidIndexedBKSpace ℂ (fourierCoeffToSeqLM p) ↔ p = 2 := by
  constructor
  · intro hS
    by_contra hp
    exact not_isSolidIndexedBKSpace_fourierCoeffLp_of_ne_two hp hS
  · rintro rfl
    exact isSolidIndexedBKSpace_fourierCoeffLp_two

end FourierCoeffLp

end Papers.arxiv_2410_04437

end
