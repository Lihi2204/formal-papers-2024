module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.MbodjeDiffusiveODE
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Augmented Energy Space for the Abstract Fractional Rao–Nakra System

Defines `FractionalDampedSpace V H α hα0 hα1` modeling the augmented Hilbert space
`V × H × L²(ℝ; H)` for the abstract fractional damped system `\eqref{abstract}` in Section 3 of
Ammari, Komornik, Sepúlveda, and Vera (`arXiv:2405.18619v1`).

## Main declarations

- `Papers.arxiv_2405_18619.FractionalDampedSpace`: augmented complex Hilbert space
  `V × H × L²(ℝ; H)` with the weighted Mbodje energy inner product, norm, completeness, and
  component norm bounds (`norm_pos_le`, `norm_vel_le`, `mbodjeConstant_mul_norm_diff_sq_le`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_18619

/-! ### Section 1: Augmented Hilbert space `FractionalDampedSpace` -/

section AugmentedSpace

/-- The augmented Hilbert space `V × H × L²(ℝ; H)` for the Mbodje diffusive reformulation of
`Z'' + A Z + ∂_t^{α,η} Z = 0`, equipped with the weighted energy inner product
`⟪X, Y⟫ = ⟪X.pos, Y.pos⟫_V + ⟪X.vel, Y.vel⟫_H + μ(α) ⟪X.diff, Y.diff⟫_{L²}`. -/
structure FractionalDampedSpace (V H : Type*) [NormedAddCommGroup H]
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) where
  /-- Position component in `V`. -/
  pos : V
  /-- Velocity component in `H`. -/
  vel : H
  /-- Diffusive auxiliary component in `L²(ℝ; H)`. -/
  diff : Lp H 2 (volume : Measure ℝ)

@[ext]
theorem FractionalDampedSpace.ext {V H : Type*} [NormedAddCommGroup H]
    {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {X Y : FractionalDampedSpace V H α hα0 hα1}
    (hpos : X.pos = Y.pos) (hvel : X.vel = Y.vel) (hdiff : X.diff = Y.diff) : X = Y := by
  cases X; cases Y; congr

section BasicOps

variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
  {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}

/-- Componentwise zero on `FractionalDampedSpace`. -/
instance instZeroFractionalDampedSpace : Zero (FractionalDampedSpace V H α hα0 hα1) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `FractionalDampedSpace`. -/
instance instAddFractionalDampedSpace : Add (FractionalDampedSpace V H α hα0 hα1) :=
  ⟨fun X Y ↦ ⟨X.pos + Y.pos, X.vel + Y.vel, X.diff + Y.diff⟩⟩
/-- Componentwise negation on `FractionalDampedSpace`. -/
instance instNegFractionalDampedSpace :
    Neg (FractionalDampedSpace V H α hα0 hα1) := ⟨fun X ↦ ⟨-X.pos, -X.vel, -X.diff⟩⟩
/-- Componentwise subtraction on `FractionalDampedSpace`. -/
instance instSubFractionalDampedSpace : Sub (FractionalDampedSpace V H α hα0 hα1) :=
  ⟨fun X Y ↦ ⟨X.pos - Y.pos, X.vel - Y.vel, X.diff - Y.diff⟩⟩
/-- Componentwise natural scalar multiplication on `FractionalDampedSpace`. -/
instance instSMulNatFractionalDampedSpace : SMul ℕ (FractionalDampedSpace V H α hα0 hα1) :=
  ⟨fun n X ↦ ⟨n • X.pos, n • X.vel, n • X.diff⟩⟩
/-- Componentwise integer scalar multiplication on `FractionalDampedSpace`. -/
instance instSMulIntFractionalDampedSpace : SMul ℤ (FractionalDampedSpace V H α hα0 hα1) :=
  ⟨fun n X ↦ ⟨n • X.pos, n • X.vel, n • X.diff⟩⟩

@[simp, grind =] theorem FractionalDampedSpace.zero_pos :
    (0 : FractionalDampedSpace V H α hα0 hα1).pos = 0 := rfl
@[simp, grind =] theorem FractionalDampedSpace.zero_vel :
    (0 : FractionalDampedSpace V H α hα0 hα1).vel = 0 := rfl
@[simp, grind =] theorem FractionalDampedSpace.zero_diff :
    (0 : FractionalDampedSpace V H α hα0 hα1).diff = 0 := rfl
@[simp, grind =] theorem FractionalDampedSpace.add_pos
    (X Y : FractionalDampedSpace V H α hα0 hα1) : (X + Y).pos = X.pos + Y.pos := rfl
@[simp, grind =] theorem FractionalDampedSpace.add_vel
    (X Y : FractionalDampedSpace V H α hα0 hα1) : (X + Y).vel = X.vel + Y.vel := rfl
@[simp, grind =] theorem FractionalDampedSpace.add_diff
    (X Y : FractionalDampedSpace V H α hα0 hα1) : (X + Y).diff = X.diff + Y.diff := rfl
@[simp, grind =] theorem FractionalDampedSpace.neg_pos
    (X : FractionalDampedSpace V H α hα0 hα1) : (-X).pos = -X.pos := rfl
@[simp, grind =] theorem FractionalDampedSpace.neg_vel
    (X : FractionalDampedSpace V H α hα0 hα1) : (-X).vel = -X.vel := rfl
@[simp, grind =] theorem FractionalDampedSpace.neg_diff
    (X : FractionalDampedSpace V H α hα0 hα1) : (-X).diff = -X.diff := rfl
@[simp, grind =] theorem FractionalDampedSpace.sub_pos
    (X Y : FractionalDampedSpace V H α hα0 hα1) : (X - Y).pos = X.pos - Y.pos := rfl
@[simp, grind =] theorem FractionalDampedSpace.sub_vel
    (X Y : FractionalDampedSpace V H α hα0 hα1) : (X - Y).vel = X.vel - Y.vel := rfl
@[simp, grind =] theorem FractionalDampedSpace.sub_diff
    (X Y : FractionalDampedSpace V H α hα0 hα1) : (X - Y).diff = X.diff - Y.diff := rfl

/-- Additive commutative group structure on `FractionalDampedSpace`. -/
instance instAddCommGroupFractionalDampedSpace :
    AddCommGroup (FractionalDampedSpace V H α hα0 hα1) :=
  Function.Injective.addCommGroup
    (fun X : FractionalDampedSpace V H α hα0 hα1 ↦ ((X.pos, X.vel), X.diff))
    (fun _ _ h ↦ FractionalDampedSpace.ext (congrArg (·.1.1) h) (congrArg (·.1.2) h)
      (congrArg (·.2) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end BasicOps

section HilbertStructure

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}

/-- Componentwise real scalar multiplication on `FractionalDampedSpace`. -/
instance instSMulRealFractionalDampedSpace : SMul ℝ (FractionalDampedSpace V H α hα0 hα1) :=
  ⟨fun r X ↦ ⟨r • X.pos, r • X.vel, r • X.diff⟩⟩
/-- Componentwise complex scalar multiplication on `FractionalDampedSpace`. -/
instance instSMulComplexFractionalDampedSpace : SMul ℂ (FractionalDampedSpace V H α hα0 hα1) :=
  ⟨fun c X ↦ ⟨c • X.pos, c • X.vel, c • X.diff⟩⟩

@[simp, grind =] theorem FractionalDampedSpace.smul_real_pos (r : ℝ)
    (X : FractionalDampedSpace V H α hα0 hα1) : (r • X).pos = r • X.pos := rfl
@[simp, grind =] theorem FractionalDampedSpace.smul_real_vel (r : ℝ)
    (X : FractionalDampedSpace V H α hα0 hα1) : (r • X).vel = r • X.vel := rfl
@[simp, grind =] theorem FractionalDampedSpace.smul_real_diff (r : ℝ)
    (X : FractionalDampedSpace V H α hα0 hα1) : (r • X).diff = r • X.diff := rfl
@[simp, grind =] theorem FractionalDampedSpace.smul_pos (c : ℂ)
    (X : FractionalDampedSpace V H α hα0 hα1) : (c • X).pos = c • X.pos := rfl
@[simp, grind =] theorem FractionalDampedSpace.smul_vel (c : ℂ)
    (X : FractionalDampedSpace V H α hα0 hα1) : (c • X).vel = c • X.vel := rfl
@[simp, grind =] theorem FractionalDampedSpace.smul_diff (c : ℂ)
    (X : FractionalDampedSpace V H α hα0 hα1) : (c • X).diff = c • X.diff := rfl

/-- Complex vector space structure on `FractionalDampedSpace`. -/
instance instModuleComplexFractionalDampedSpace :
    Module ℂ (FractionalDampedSpace V H α hα0 hα1) where
  one_smul _ := FractionalDampedSpace.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := FractionalDampedSpace.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := FractionalDampedSpace.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := FractionalDampedSpace.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := FractionalDampedSpace.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := FractionalDampedSpace.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

/-- Real vector space structure on `FractionalDampedSpace`. -/
instance instModuleRealFractionalDampedSpace : Module ℝ (FractionalDampedSpace V H α hα0 hα1) where
  one_smul _ := FractionalDampedSpace.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := FractionalDampedSpace.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := FractionalDampedSpace.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := FractionalDampedSpace.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := FractionalDampedSpace.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := FractionalDampedSpace.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

/-- Compatibility of real and complex scalar actions on `FractionalDampedSpace`. -/
instance instIsScalarTowerRealComplexFractionalDampedSpace :
    IsScalarTower ℝ ℂ (FractionalDampedSpace V H α hα0 hα1) where
  smul_assoc r c X :=
    FractionalDampedSpace.ext (smul_assoc r c X.pos) (smul_assoc r c X.vel) (smul_assoc r c X.diff)

/-- Forward map to the unweighted product Hilbert space, scaling `diff` by `√(μ(α))`. -/
@[expose]
def FractionalDampedSpace.toModel (X : FractionalDampedSpace V H α hα0 hα1) :
    WithLp 2 (WithLp 2 (V × H) × Lp H 2 (volume : Measure ℝ)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (X.pos, X.vel), (Real.sqrt (mbodjeConstant α) : ℝ) • X.diff)

/-- Complex linear equivalence between `FractionalDampedSpace` and the unweighted product space. -/
def FractionalDampedSpace.toModelLinearEquiv :
    FractionalDampedSpace V H α hα0 hα1 ≃ₗ[ℂ]
      WithLp 2 (WithLp 2 (V × H) × Lp H 2 (volume : Measure ℝ)) where
  toFun := FractionalDampedSpace.toModel
  invFun Y := ⟨(WithLp.ofLp (WithLp.ofLp Y).1).1, (WithLp.ofLp (WithLp.ofLp Y).1).2,
    (Real.sqrt (mbodjeConstant α))⁻¹ • (WithLp.ofLp Y).2⟩
  left_inv X := FractionalDampedSpace.ext rfl rfl (by
    have hs : 0 < Real.sqrt (mbodjeConstant α) := Real.sqrt_pos.mpr (mbodjeConstant_pos hα0 hα1)
    change (Real.sqrt (mbodjeConstant α))⁻¹ • ((Real.sqrt (mbodjeConstant α) : ℝ) • X.diff) = _
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul])
  right_inv Y := WithLp.ofLp_injective 2 <|
    Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)) <| by
      have hs : 0 < Real.sqrt (mbodjeConstant α) := Real.sqrt_pos.mpr (mbodjeConstant_pos hα0 hα1)
      change (Real.sqrt (mbodjeConstant α) : ℝ) •
        ((Real.sqrt (mbodjeConstant α))⁻¹ • (WithLp.ofLp Y).2) = _
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  map_add' X Y := WithLp.ofLp_injective 2 <|
    Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)) (smul_add _ X.diff Y.diff)
  map_smul' c X := WithLp.ofLp_injective 2 <|
    Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)) (smul_comm _ c X.diff)

/-- The inner-product core on `FractionalDampedSpace` pulled back from the unweighted product. -/
@[expose, instance_reducible]
def FractionalDampedSpace.innerCore :
    InnerProductSpace.Core ℂ (FractionalDampedSpace V H α hα0 hα1) where
  inner X Y := ⟪FractionalDampedSpace.toModel X, FractionalDampedSpace.toModel Y⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left X Y Z := by
    change ⟪FractionalDampedSpace.toModelLinearEquiv (X + Y),
      FractionalDampedSpace.toModelLinearEquiv Z⟫_ℂ = _
    rw [map_add, inner_add_left]; rfl
  smul_left X Y c := by
    change ⟪FractionalDampedSpace.toModelLinearEquiv (c • X),
      FractionalDampedSpace.toModelLinearEquiv Y⟫_ℂ = _
    rw [map_smul, inner_smul_left]; rfl
  definite X hX := by
    have h0 : FractionalDampedSpace.toModelLinearEquiv X = 0 := inner_self_eq_zero.mp hX
    exact FractionalDampedSpace.toModelLinearEquiv.injective (h0.trans (map_zero _).symm)

/-- Normed additive commutative group structure on `FractionalDampedSpace`. -/
instance instNormedAddCommGroupFractionalDampedSpace :
    NormedAddCommGroup (FractionalDampedSpace V H α hα0 hα1) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _
    (FractionalDampedSpace.innerCore (hα0 := hα0) (hα1 := hα1))

/-- Complex inner-product space structure on `FractionalDampedSpace`. -/
instance instInnerProductSpaceComplexFractionalDampedSpace :
    InnerProductSpace ℂ (FractionalDampedSpace V H α hα0 hα1) :=
  InnerProductSpace.ofCore (FractionalDampedSpace.innerCore (hα0 := hα0) (hα1 := hα1)).toCore

/-- Real normed space structure on `FractionalDampedSpace`, extending the `Module ℝ` instance. -/
instance instNormedSpaceRealFractionalDampedSpace :
    NormedSpace ℝ (FractionalDampedSpace V H α hα0 hα1) where
  norm_smul_le r X := by
    have h1 : r • X = (r : ℂ) • X := FractionalDampedSpace.ext
      (Complex.coe_smul r X.pos).symm (Complex.coe_smul r X.vel).symm
      (Complex.coe_smul r X.diff).symm
    rw [h1, norm_smul, Complex.norm_real]

/-- Explicit weighted inner-product formula on `FractionalDampedSpace`. -/
@[simp, grind =]
theorem FractionalDampedSpace.inner_apply (X Y : FractionalDampedSpace V H α hα0 hα1) :
    ⟪X, Y⟫_ℂ = ⟪X.pos, Y.pos⟫_ℂ + ⟪X.vel, Y.vel⟫_ℂ +
      ((mbodjeConstant α : ℝ) : ℂ) * ⟪X.diff, Y.diff⟫_ℂ := by
  have hdef : ⟪X, Y⟫_ℂ = ⟪FractionalDampedSpace.toModel X, FractionalDampedSpace.toModel Y⟫_ℂ := rfl
  rw [hdef, FractionalDampedSpace.toModel, FractionalDampedSpace.toModel,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪X.pos, Y.pos⟫_ℂ + ⟪X.vel, Y.vel⟫_ℂ +
      ⟪(Real.sqrt (mbodjeConstant α) : ℝ) • X.diff,
        (Real.sqrt (mbodjeConstant α) : ℝ) • Y.diff⟫_ℂ = _
  have hsmul : ∀ f : Lp H 2 (volume : Measure ℝ),
      (Real.sqrt (mbodjeConstant α) : ℝ) • f = ((Real.sqrt (mbodjeConstant α) : ℝ) : ℂ) • f :=
    fun f ↦ (Complex.coe_smul (Real.sqrt (mbodjeConstant α)) f).symm
  rw [hsmul X.diff, hsmul Y.diff, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (mbodjeConstant_pos hα0 hα1).le]

/-- Exact weighted norm-squared formula on `FractionalDampedSpace`. -/
@[simp, grind =]
theorem FractionalDampedSpace.norm_sq_eq (X : FractionalDampedSpace V H α hα0 hα1) :
    ‖X‖ ^ 2 = ‖X.pos‖ ^ 2 + ‖X.vel‖ ^ 2 + mbodjeConstant α * ‖X.diff‖ ^ 2 := by
  have hX : (⟪X, X⟫_ℂ).re = ‖X‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X
  have hp : (⟪X.pos, X.pos⟫_ℂ).re = ‖X.pos‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.pos
  have hv : (⟪X.vel, X.vel⟫_ℂ).re = ‖X.vel‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.vel
  have hd : (⟪X.diff, X.diff⟫_ℂ).re = ‖X.diff‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) X.diff
  rw [← hX, FractionalDampedSpace.inner_apply, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, hp, hv, hd]

/-- Isometric linear equivalence between `FractionalDampedSpace V H α hα0 hα1` and the unweighted
product Hilbert space `WithLp 2 (WithLp 2 (V × H) × Lp H 2 volume)`. -/
def FractionalDampedSpace.toModelLinearIsometryEquiv :
    FractionalDampedSpace V H α hα0 hα1 ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (V × H) × Lp H 2 (volume : Measure ℝ)) where
  toLinearEquiv := FractionalDampedSpace.toModelLinearEquiv
  norm_map' X := by
    have hsq : ‖FractionalDampedSpace.toModel X‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [FractionalDampedSpace.toModel, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, FractionalDampedSpace.norm_sq_eq]
      change ‖X.pos‖ ^ 2 + ‖X.vel‖ ^ 2 + ‖(Real.sqrt (mbodjeConstant α) : ℝ) • X.diff‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mbodjeConstant_pos hα0 hα1).le]
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.symm.le)

/-- Completeness of `FractionalDampedSpace` when `V` and `H` are complete. -/
instance instCompleteSpaceFractionalDampedSpace [CompleteSpace V] [CompleteSpace H] :
    CompleteSpace (FractionalDampedSpace V H α hα0 hα1) :=
  (Equiv.toUniformEquivOfIsUniformInducing
    (FractionalDampedSpace.toModelLinearIsometryEquiv (V := V) (H := H) (α := α) (hα0 := hα0)
      (hα1 := hα1)).toEquiv
    (FractionalDampedSpace.toModelLinearIsometryEquiv (V := V) (H := H) (α := α) (hα0 := hα0)
      (hα1 := hα1)).isometry.isUniformInducing).completeSpace_iff.mpr inferInstance

/-- Component norm domination `‖X.pos‖ ≤ ‖X‖`. -/
theorem FractionalDampedSpace.norm_pos_le (X : FractionalDampedSpace V H α hα0 hα1) :
    ‖X.pos‖ ≤ ‖X‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
    rw [FractionalDampedSpace.norm_sq_eq]
    have hμ := (mbodjeConstant_pos hα0 hα1).le
    nlinarith [sq_nonneg ‖X.vel‖, sq_nonneg ‖X.diff‖]

/-- Component norm domination `‖X.vel‖ ≤ ‖X‖`. -/
theorem FractionalDampedSpace.norm_vel_le (X : FractionalDampedSpace V H α hα0 hα1) :
    ‖X.vel‖ ≤ ‖X‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
    rw [FractionalDampedSpace.norm_sq_eq]
    have hμ := (mbodjeConstant_pos hα0 hα1).le
    nlinarith [sq_nonneg ‖X.pos‖, sq_nonneg ‖X.diff‖]

/-- Weighted diffusive norm domination `mbodjeConstant α * ‖X.diff‖ ^ 2 ≤ ‖X‖ ^ 2`. -/
theorem FractionalDampedSpace.mbodjeConstant_mul_norm_diff_sq_le
    (X : FractionalDampedSpace V H α hα0 hα1) :
    mbodjeConstant α * ‖X.diff‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  rw [FractionalDampedSpace.norm_sq_eq]
  nlinarith [sq_nonneg ‖X.pos‖, sq_nonneg ‖X.vel‖]

end HilbertStructure

end AugmentedSpace

end Papers.arxiv_2405_18619

end
