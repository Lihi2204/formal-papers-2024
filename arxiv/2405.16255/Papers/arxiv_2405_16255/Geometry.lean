module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Eleh, Masuzyo Mwanza, Ekene
   Aguegboh, Hans-Werner van Wyk, "GeoAdaLer: Geometric Insights into Adaptive Stochastic
   Gradient Descent Algorithms", arXiv:2405.16255 (v2), https://arxiv.org/abs/2405.16255.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.FirstOrder.SmoothUnitNormalization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Geometric Formulation of GeoAdaLer and GeoAdaMax

This module formalizes the geometric setup, annealing factor properties, algorithmic update rules,
and second-moment comparisons from Sections 3, 4, and 6.4 of Chinedu Eleh, Masuzyo Mwanza, Ekene
Aguegboh, and Hans-Werner van Wyk, *"GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient
Descent Algorithms"* (`arXiv:2405.16255v2`), under standard Lean axioms, delegating smooth unit
normalization and Adam state transitions to
`PaperLib.Optimization.FirstOrder.SmoothUnitNormalization` and
`PaperLib.Optimization.FirstOrder.Adam`.

## Main declarations

* `Papers.arxiv_2405_16255.unitDir`, `vanillaGdUpdate`, `vanillaGdStep`: unit vector decomposition
  of the vanilla gradient descent update.
* `Papers.arxiv_2405_16255.graphNormalVec`, `horizDescentVec`: the normal vector
  `[-g, 1]^T` to the tangent hyperplane of the graph of `f` and the horizontal descent direction
  `[-g, 0]^T` in the `L²` product space `WithLp 2 (E × ℝ)`.
* `Papers.arxiv_2405_16255.inner_graphNormalVec_tangent_eq_zero`,
  `inner_graphNormalVec_gradient_tangent_eq_zero`: orthogonality of `[-∇f(x), 1]^T` to displacements
  on the tangent hyperplane.
* `Papers.arxiv_2405_16255.geoAngle`, `geoAnnealingFactor`, `normedVec`: the acute angle `θ`,
  geometric annealing factor `‖g‖ / √(‖g‖² + 1)`, and normalized gradient vector
  `Optimization.unitNormalize g`.
* `Papers.arxiv_2405_16255.cos_geoAngle`, `cos_geoAngle_gradient`,
  `cos_geoAngle_hasGradientAt`: the Geohess identity `cos θ = ‖∇f(x)‖ / √(‖∇f(x)‖² + 1)`.
* `Papers.arxiv_2405_16255.geoUpdate`, `graphNormalVecEps`, `geoAngleEps`, `cos_geoAngleEps`,
  `geoUpdateEps`, `geoUpdateEps_eq_cos_geoAngleEps`: the GeoAdaLer update step and its
  `ε`-parameterized normal-plane vector, angle, and cosine decomposition.
* `Papers.arxiv_2405_16255.tendsto_div_sqrt_sq_add_one_atTop`,
  `tendsto_geoAnnealingFactor_of_tendsto_norm_atTop`,
  `tendsto_geoAnnealingFactor_comap_norm_atTop`,
  `tendsto_geoAnnealingFactor_nhds_zero`,
  `tendsto_geoAnnealingFactor_of_tendsto_zero`: asymptotic limits of the GeoAdaLer annealing
  factor as `‖g‖ → ∞` and as `g → 0`.
* `Papers.arxiv_2405_16255.emaStep`, `geoAdaLerMomentum`, `geoAdaLerParamStep`,
  `geoAdaLerTrajectory`: exponential moving average and Algorithm 1 (`GeoAdaLer`).
* `Papers.arxiv_2405_16255.geoAdaMaxU`, `geoAdaMaxU_eq_sup'_add_one`, `geoAdaMaxCos`,
  `geoAdaMaxAngle`, `geoAdaMaxUpdate`, `geoAdaMaxParamStep`, `geoAdaMaxTrajectory`,
  `geoAngle_le_geoAdaMaxAngle`, `reddiCounterexampleLoss`: Algorithm 2 (`GeoAdaMax`), closed-loop
  rollout, angle monotonicity `θ ≤ θ̂`, and Reddi's periodic loss example.
* `Papers.arxiv_2405_16255.adaGradAccum`, `rmsPropStep`, `adaGradRmsPropStep`,
  `sq_ema_le_rmsPropStep`, `norm_sq_emaStep_le`, `norm_sq_geoAdaLerMomentum_le`,
  `adamStep_firstMoment_eq_emaStep`, `adamStep_secondMoment_eq_rmsPropStep`,
  `adamStep_params_eq_hat`, `adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq`:
  AdaGrad/RMSProp/Adam accumulators, bridges to `Optimization.adamStep`/`Optimization.adamRollout`,
  and Jensen's inequality comparing `‖m_t‖²` with the second-moment EMA.

## Source correspondence

* Section 3.1, Equations (1)–(2): `unitDir`, `vanillaGdUpdate`, `vanillaGdStep`,
  `vanillaGdUpdate_eq_smul_unitDir`.
* Section 3.1, Theorem 1 (Geohess): `graphNormalVec`, `horizDescentVec`,
  `inner_graphNormalVec_tangent_eq_zero`, `inner_graphNormalVec_gradient_tangent_eq_zero`,
  `cos_geoAngle`, `cos_geoAngle_gradient`, `cos_geoAngle_hasGradientAt`.
* Section 3.1, Equation (5): `geoUpdate`,
  `geoUpdate_eq_annealing_smul_unitDir`, `geoUpdate_zero`, `geoUpdate_eq_neg_div_sqrt_smul`.
* Section 3.2, Properties 1 and 2:
  `tendsto_div_sqrt_sq_add_one_atTop`, `tendsto_geoAnnealingFactor_of_tendsto_norm_atTop`,
  `tendsto_geoAnnealingFactor_comap_norm_atTop`, `tendsto_geoAnnealingFactor_nhds_zero`,
  `tendsto_geoAnnealingFactor_of_tendsto_zero`.
* Section 3.3, Equation (6) and Algorithm 1 (`GeoAdaLer`): `emaStep`,
  `geoAdaLerMomentum`, `geoAdaLerParamStep`, `geoAdaLerTrajectory`.
* Section 3.3.1, Theorem 2 and Algorithm 2 (`GeoAdaMax`): `geoAdaMaxU`,
  `geoAdaMaxU_eq_sup'_add_one`, `geoAdaMaxCos`, `geoAdaMaxAngle`,
  `geoAdaMaxCos_le_geoAnnealingFactor`, `geoAngle_le_geoAdaMaxAngle`,
  `geoAdaMaxUpdate`, `geoAdaMaxTrajectory`, `norm_geoAdaMaxUpdate_le_norm_geoUpdate`,
  `reddiCounterexampleLoss`.
* Section 4 and Section 4.1(d): `adaGradAccum`, `rmsPropStep`, `adaGradRmsPropStep`,
  `sq_ema_le_rmsPropStep`, `norm_sq_emaStep_le`, `norm_sq_geoAdaLerMomentum_le`,
  `adamStep_firstMoment_eq_emaStep`, `adamStep_secondMoment_eq_rmsPropStep`,
  `adamStep_params_eq_hat`, `adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq`.
* Section 6.4: `graphNormalVecEps`, `geoAngleEps`, `cos_geoAngleEps`, `geoUpdateEps`,
  `geoUpdateEps_one`, `geoUpdateEps_eq_cos_geoAngleEps`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16255

variable {E : Type*}

/-! ### Section 3.1: Vanilla Gradient Descent and Unit-Vector Decomposition -/

section VanillaGD

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit direction vector `‖g‖⁻¹ • g` associated with a vector `g : E` (evaluating to `0` when
`g = 0`). -/
@[expose] def unitDir (g : E) : E :=
  ‖g‖⁻¹ • g

theorem unitDir_def (g : E) : unitDir g = ‖g‖⁻¹ • g :=
  rfl

@[simp, grind =]
theorem unitDir_zero : unitDir (0 : E) = 0 := by
  simp [unitDir]

/-- For any nonzero vector `g`, `unitDir g` has unit norm. -/
theorem norm_unitDir_of_ne_zero {g : E} (hg : g ≠ 0) : ‖unitDir g‖ = 1 := by
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

/-- The norm of `unitDir g` is at most `1` for every vector `g : E`. -/
theorem norm_unitDir_le_one (g : E) : ‖unitDir g‖ ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [norm_unitDir_of_ne_zero hg]

/-- Rescaling `unitDir g` by `‖g‖` recovers `g` for every `g : E`. -/
@[simp, grind =]
theorem norm_smul_unitDir (g : E) : ‖g‖ • unitDir g = g := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [unitDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_smul]

/-- The vanilla gradient descent update vector `δx = -γ g`. -/
@[expose] def vanillaGdUpdate (γ : ℝ) (g : E) : E :=
  -(γ • g)

theorem vanillaGdUpdate_def (γ : ℝ) (g : E) : vanillaGdUpdate γ g = -(γ • g) :=
  rfl

@[simp, grind =]
theorem vanillaGdUpdate_zero (γ : ℝ) : vanillaGdUpdate γ (0 : E) = 0 := by
  simp [vanillaGdUpdate]

@[simp, grind =]
theorem vanillaGdUpdate_zero_left (g : E) : vanillaGdUpdate 0 g = 0 := by
  simp [vanillaGdUpdate]

/-- Decomposition of the vanilla gradient descent update into learning rate `γ`, magnitude
annealing factor `‖g‖`, and unit descent direction `-unitDir g`. -/
theorem vanillaGdUpdate_eq_smul_unitDir (γ : ℝ) (g : E) :
    vanillaGdUpdate γ g = (-(γ * ‖g‖)) • unitDir g := by
  rw [neg_smul, ← smul_smul, norm_smul_unitDir, vanillaGdUpdate]

end VanillaGD

section VanillaGDStep

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of vanilla gradient descent `x ↦ x + δx = x - γ • ∇f(x)` on an objective
`f : E → ℝ`. -/
@[expose] def vanillaGdStep (γ : ℝ) (f : E → ℝ) (x : E) : E :=
  x + vanillaGdUpdate γ (gradient f x)

theorem vanillaGdStep_def (γ : ℝ) (f : E → ℝ) (x : E) :
    vanillaGdStep γ f x = x + vanillaGdUpdate γ (gradient f x) :=
  rfl

theorem vanillaGdStep_eq_sub (γ : ℝ) (f : E → ℝ) (x : E) :
    vanillaGdStep γ f x = x - γ • gradient f x := by
  simp [vanillaGdStep, vanillaGdUpdate, sub_eq_add_neg]

end VanillaGDStep

/-! ### Section 3.1: Tangent Hyperplane Normal and the Geohess Theorem -/

section GraphVectors

variable [NormedAddCommGroup E]

/-- The upward normal vector `[-g, 1]^T` in the `L²` graph space `WithLp 2 (E × ℝ)` to the tangent
hyperplane of an objective function with gradient `g`. -/
@[expose] def graphNormalVec (g : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (-g, (1 : ℝ))

theorem graphNormalVec_def (g : E) :
    graphNormalVec g = WithLp.toLp 2 (-g, (1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem graphNormalVec_fst (g : E) : (graphNormalVec g).fst = -g :=
  rfl

@[simp, grind =]
theorem graphNormalVec_snd (g : E) : (graphNormalVec g).snd = 1 :=
  rfl

/-- The horizontal descent vector `[-g, 0]^T` in the `L²` graph space `WithLp 2 (E × ℝ)`. -/
@[expose] def horizDescentVec (g : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (-g, (0 : ℝ))

theorem horizDescentVec_def (g : E) :
    horizDescentVec g = WithLp.toLp 2 (-g, (0 : ℝ)) :=
  rfl

@[simp, grind =]
theorem horizDescentVec_fst (g : E) : (horizDescentVec g).fst = -g :=
  rfl

@[simp, grind =]
theorem horizDescentVec_snd (g : E) : (horizDescentVec g).snd = 0 :=
  rfl

/-- The squared `L²` norm of `graphNormalVec g = [-g, 1]^T` is `‖g‖² + 1`. -/
@[simp, grind =]
theorem norm_sq_graphNormalVec (g : E) : ‖graphNormalVec g‖ ^ 2 = ‖g‖ ^ 2 + 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- The `L²` norm of `graphNormalVec g = [-g, 1]^T` is `√(‖g‖² + 1)`. -/
theorem norm_graphNormalVec (g : E) : ‖graphNormalVec g‖ = Real.sqrt (‖g‖ ^ 2 + 1) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

/-- The normal vector `graphNormalVec g` always has strictly positive norm. -/
theorem norm_graphNormalVec_pos (g : E) : 0 < ‖graphNormalVec g‖ := by
  rw [norm_graphNormalVec]
  positivity

theorem norm_graphNormalVec_ne_zero (g : E) : ‖graphNormalVec g‖ ≠ 0 :=
  (norm_graphNormalVec_pos g).ne'

/-- The `L²` norm of `horizDescentVec g = [-g, 0]^T` is `‖g‖`. -/
@[simp, grind =]
theorem norm_horizDescentVec (g : E) : ‖horizDescentVec g‖ = ‖g‖ := by
  simp [horizDescentVec]

/-- The `ε`-parameterized normal-plane vector `[-g, √ε]^T` in the `L²` graph space
`WithLp 2 (E × ℝ)` from Section 6.4. -/
@[expose] def graphNormalVecEps (ε : ℝ) (g : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (-g, Real.sqrt ε)

theorem graphNormalVecEps_def (ε : ℝ) (g : E) :
    graphNormalVecEps ε g = WithLp.toLp 2 (-g, Real.sqrt ε) :=
  rfl

@[simp, grind =]
theorem graphNormalVecEps_fst (ε : ℝ) (g : E) : (graphNormalVecEps ε g).fst = -g :=
  rfl

@[simp, grind =]
theorem graphNormalVecEps_snd (ε : ℝ) (g : E) :
    (graphNormalVecEps ε g).snd = Real.sqrt ε :=
  rfl

/-- Setting `ε = 1` in `graphNormalVecEps` recovers `graphNormalVec`. -/
@[simp, grind =]
theorem graphNormalVecEps_one (g : E) : graphNormalVecEps 1 g = graphNormalVec g := by
  simp [graphNormalVecEps, graphNormalVec]

/-- For `0 ≤ ε`, the squared `L²` norm of `graphNormalVecEps ε g = [-g, √ε]^T` is `‖g‖² + ε`. -/
theorem norm_sq_graphNormalVecEps {ε : ℝ} (hε : 0 ≤ ε) (g : E) :
    ‖graphNormalVecEps ε g‖ ^ 2 = ‖g‖ ^ 2 + ε := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [graphNormalVecEps, Real.sq_sqrt hε]

/-- For `0 ≤ ε`, the `L²` norm of `graphNormalVecEps ε g = [-g, √ε]^T` is `√(‖g‖² + ε)`. -/
theorem norm_graphNormalVecEps {ε : ℝ} (hε : 0 ≤ ε) (g : E) :
    ‖graphNormalVecEps ε g‖ = Real.sqrt (‖g‖ ^ 2 + ε) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [graphNormalVecEps, Real.sq_sqrt hε]

/-- The GeoAdaLer annealing factor `‖g‖ / √(‖g‖² + 1)`. -/
@[expose] def geoAnnealingFactor (g : E) : ℝ :=
  ‖g‖ / Real.sqrt (‖g‖ ^ 2 + 1)

theorem geoAnnealingFactor_def (g : E) :
    geoAnnealingFactor g = ‖g‖ / Real.sqrt (‖g‖ ^ 2 + 1) :=
  rfl

@[simp, grind =]
theorem geoAnnealingFactor_zero : geoAnnealingFactor (0 : E) = 0 := by
  simp [geoAnnealingFactor]

@[simp, grind =]
theorem geoAnnealingFactor_neg (g : E) : geoAnnealingFactor (-g) = geoAnnealingFactor g := by
  simp [geoAnnealingFactor]

/-- The GeoAdaLer annealing factor is always nonnegative. -/
theorem geoAnnealingFactor_nonneg (g : E) : 0 ≤ geoAnnealingFactor g := by
  unfold geoAnnealingFactor
  positivity

/-- The GeoAdaLer annealing factor is strictly less than `1` for every vector `g : E`. -/
theorem geoAnnealingFactor_lt_one (g : E) : geoAnnealingFactor g < 1 := by
  rw [geoAnnealingFactor, div_lt_one (by positivity)]
  have hlt : ‖g‖ ^ 2 < ‖g‖ ^ 2 + 1 := lt_add_one (‖g‖ ^ 2)
  calc
    ‖g‖ = Real.sqrt (‖g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg g)).symm
    _ < Real.sqrt (‖g‖ ^ 2 + 1) := Real.sqrt_lt_sqrt (sq_nonneg ‖g‖) hlt

theorem geoAnnealingFactor_le_one (g : E) : geoAnnealingFactor g ≤ 1 :=
  (geoAnnealingFactor_lt_one g).le

/-- The GeoAdaLer annealing factor vanishes if and only if `g = 0`. -/
@[simp, grind =]
theorem geoAnnealingFactor_eq_zero_iff (g : E) : geoAnnealingFactor g = 0 ↔ g = 0 := by
  rw [geoAnnealingFactor, div_eq_zero_iff, norm_eq_zero]
  have hpos : Real.sqrt (‖g‖ ^ 2 + 1) ≠ 0 := by positivity
  tauto

/-- The GeoAdaLer annealing factor is strictly positive if and only if `g ≠ 0`. -/
theorem geoAnnealingFactor_pos_iff (g : E) : 0 < geoAnnealingFactor g ↔ g ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (geoAnnealingFactor_nonneg g), ne_comm, Ne,
    geoAnnealingFactor_eq_zero_iff]

end GraphVectors

section NormedVec

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The geometrically normalized vector `(1 / √(‖g‖² + 1)) • g`, delegating directly to the
canonical operator `Optimization.unitNormalize`. -/
abbrev normedVec (g : E) : E :=
  Optimization.unitNormalize g

theorem normedVec_def (g : E) :
    normedVec g = (1 / Real.sqrt (‖g‖ ^ 2 + 1)) • g :=
  rfl

theorem normedVec_zero : normedVec (0 : E) = 0 :=
  Optimization.unitNormalize_zero

theorem normedVec_neg (g : E) : normedVec (-g) = -normedVec g :=
  Optimization.unitNormalize_neg g

/-- The norm of `normedVec g` equals `geoAnnealingFactor g`. -/
theorem norm_normedVec (g : E) : ‖normedVec g‖ = geoAnnealingFactor g :=
  Optimization.norm_unitNormalize g

/-- The norm of `normedVec g` is strictly less than `1` for every `g : E`. -/
theorem norm_normedVec_lt_one (g : E) : ‖normedVec g‖ < 1 :=
  Optimization.norm_unitNormalize_lt_one g

/-- The norm of `normedVec g` is at most `‖g‖`. -/
theorem norm_normedVec_le_norm (g : E) : ‖normedVec g‖ ≤ ‖g‖ :=
  Optimization.norm_unitNormalize_le_norm g

/-- Multiplying `unitDir g` by `geoAnnealingFactor g` yields `normedVec g`. -/
theorem geoAnnealingFactor_smul_unitDir (g : E) :
    geoAnnealingFactor g • unitDir g = normedVec g := by
  by_cases hg : g = 0
  · simp [hg]
  · have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    rw [geoAnnealingFactor, unitDir, smul_smul, div_mul_eq_mul_div,
      mul_inv_cancel₀ hnorm, normedVec, Optimization.unitNormalize_def]

end NormedVec

section Geohess

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of `[-g, 1]^T` and `[-g, 0]^T` in `WithLp 2 (E × ℝ)` equals `‖g‖²`. -/
@[grind =]
theorem inner_graphNormalVec_horizDescentVec (g : E) :
    ⟪graphNormalVec g, horizDescentVec g⟫_ℝ = ‖g‖ ^ 2 := by
  rw [WithLp.prod_inner_apply]
  simp

/-- The vector `[-g, 1]^T` is orthogonal in `WithLp 2 (E × ℝ)` to any tangent displacement
`[z - x, y - f(x)]^T` satisfying the tangent hyperplane equation `y - f(x) = ⟪g, z - x⟫`. -/
theorem inner_graphNormalVec_tangent_eq_zero {g x z : E} {fx y : ℝ}
    (hy : y - fx = ⟪g, z - x⟫_ℝ) :
    ⟪graphNormalVec g, WithLp.toLp 2 (z - x, y - fx)⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  simp [hy]

/-- For any objective `f : E → ℝ` differentiable at `x`, the graph normal vector `[-∇f(x), 1]^T`
is orthogonal to every displacement `[z - x, y - f(x)]^T` lying on the tangent hyperplane
`y - f(x) = fderiv ℝ f x (z - x)`. -/
theorem inner_graphNormalVec_gradient_tangent_eq_zero [CompleteSpace E] {f : E → ℝ} {x z : E}
    {y : ℝ} (hf : DifferentiableAt ℝ f x) (hy : y - f x = fderiv ℝ f x (z - x)) :
    ⟪graphNormalVec (gradient f x), WithLp.toLp 2 (z - x, y - f x)⟫_ℝ = 0 := by
  apply inner_graphNormalVec_tangent_eq_zero
  rw [hy, hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

/-- When `f` has gradient `g` at `x` (`HasGradientAt f g x`), the vector `[-g, 1]^T` is orthogonal
to every displacement `[z - x, y - f(x)]^T` on the tangent hyperplane
`y - f(x) = fderiv ℝ f x (z - x)`. -/
theorem inner_graphNormalVec_hasGradientAt_tangent_eq_zero [CompleteSpace E] {f : E → ℝ}
    {g x z : E} {y : ℝ} (hf : HasGradientAt f g x) (hy : y - f x = fderiv ℝ f x (z - x)) :
    ⟪graphNormalVec g, WithLp.toLp 2 (z - x, y - f x)⟫_ℝ = 0 := by
  rw [← hf.gradient]
  exact inner_graphNormalVec_gradient_tangent_eq_zero hf.differentiableAt hy

/-- The angle `θ` between the tangent-hyperplane normal `[-g, 1]^T` and the horizontal descent
vector `[-g, 0]^T` in `WithLp 2 (E × ℝ)`. -/
@[expose] def geoAngle (g : E) : ℝ :=
  InnerProductGeometry.angle (graphNormalVec g) (horizDescentVec g)

theorem geoAngle_def (g : E) :
    geoAngle g = InnerProductGeometry.angle (graphNormalVec g) (horizDescentVec g) :=
  rfl

/-- **Geohess Theorem** (vector form): the cosine of the angle `θ` between the tangent-hyperplane
normal `[-g, 1]^T` and the horizontal descent vector `[-g, 0]^T` equals `‖g‖ / √(‖g‖² + 1)`. -/
theorem cos_geoAngle (g : E) : Real.cos (geoAngle g) = geoAnnealingFactor g := by
  rw [geoAngle, InnerProductGeometry.cos_angle, inner_graphNormalVec_horizDescentVec,
    norm_graphNormalVec, norm_horizDescentVec, geoAnnealingFactor]
  by_cases hg : g = 0
  · simp [hg]
  · have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    rw [sq, mul_div_mul_right ‖g‖ (Real.sqrt (‖g‖ * ‖g‖ + 1)) hnorm]

/-- Unpacked form of the Geohess identity in terms of `InnerProductGeometry.angle`. -/
theorem cos_angle_graphNormalVec_horizDescentVec (g : E) :
    Real.cos (InnerProductGeometry.angle (graphNormalVec g) (horizDescentVec g)) =
      ‖g‖ / Real.sqrt (‖g‖ ^ 2 + 1) :=
  cos_geoAngle g

/-- **Geohess Theorem** for a function `f : E → ℝ` admitting gradient `g` at `x`
(`HasGradientAt f g x`). -/
theorem cos_geoAngle_hasGradientAt [CompleteSpace E] {f : E → ℝ} {x g : E}
    (hf : HasGradientAt f g x) :
    Real.cos (geoAngle (gradient f x)) = ‖g‖ / Real.sqrt (‖g‖ ^ 2 + 1) := by
  rw [hf.gradient]
  exact cos_geoAngle g

/-- **Geohess Theorem** for the gradient `∇f(x)` of an objective function `f : E → ℝ`
differentiable at `x`: `cos θ = ‖∇f(x)‖ / √(‖∇f(x)‖² + 1)`. -/
theorem cos_geoAngle_gradient [CompleteSpace E] (f : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) :
    Real.cos (geoAngle (gradient f x)) =
      ‖gradient f x‖ / Real.sqrt (‖gradient f x‖ ^ 2 + 1) :=
  cos_geoAngle_hasGradientAt hf.hasGradientAt

/-- The angle `geoAngle g` is given explicitly by `arccos (geoAnnealingFactor g)`. -/
theorem geoAngle_eq_arccos (g : E) : geoAngle g = Real.arccos (geoAnnealingFactor g) := by
  rw [← cos_geoAngle, geoAngle,
    Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]

/-- The geometric angle `geoAngle g` is nonnegative. -/
theorem geoAngle_nonneg (g : E) : 0 ≤ geoAngle g :=
  InnerProductGeometry.angle_nonneg _ _

/-- The geometric angle `geoAngle g` is always at most `π / 2`. -/
theorem geoAngle_le_pi_div_two (g : E) : geoAngle g ≤ Real.pi / 2 := by
  rw [geoAngle_eq_arccos, Real.arccos_le_pi_div_two]
  exact geoAnnealingFactor_nonneg g

/-- The geometric angle `geoAngle g` is strictly positive for all `g : E`. -/
theorem geoAngle_pos (g : E) : 0 < geoAngle g := by
  rw [geoAngle_eq_arccos, Real.arccos_pos]
  exact geoAnnealingFactor_lt_one g

/-- The geometric angle `geoAngle g` is strictly acute (`< π / 2`) if and only if `g ≠ 0`. -/
theorem geoAngle_lt_pi_div_two_iff (g : E) : geoAngle g < Real.pi / 2 ↔ g ≠ 0 := by
  rw [geoAngle_eq_arccos, Real.arccos_lt_pi_div_two, geoAnnealingFactor_pos_iff]

@[simp, grind =]
theorem geoAngle_zero : geoAngle (0 : E) = Real.pi / 2 := by
  rw [geoAngle_eq_arccos]
  simp

/-! ### Section 3.1 & 6.4: GeoAdaLer Update Rule and `ε`-Variant -/

/-- The GeoAdaLer parameter update vector `δx = -(γ cos θ) • unitDir g`. -/
@[expose] def geoUpdate (γ : ℝ) (g : E) : E :=
  -(γ * Real.cos (geoAngle g)) • unitDir g

theorem geoUpdate_def (γ : ℝ) (g : E) :
    geoUpdate γ g = -(γ * Real.cos (geoAngle g)) • unitDir g :=
  rfl

/-- Substitution of the Geohess theorem into the GeoAdaLer update step:
`δx = -(γ * (‖g‖ / √(‖g‖² + 1))) • unitDir g`. -/
theorem geoUpdate_eq_annealing_smul_unitDir (γ : ℝ) (g : E) :
    geoUpdate γ g = -(γ * geoAnnealingFactor g) • unitDir g := by
  rw [geoUpdate, cos_geoAngle]

/-- When `g = 0`, the GeoAdaLer update step is `0`. -/
@[simp, grind =]
theorem geoUpdate_zero (γ : ℝ) : geoUpdate γ (0 : E) = 0 := by
  simp [geoUpdate]

@[simp, grind =]
theorem geoUpdate_zero_left (g : E) : geoUpdate 0 g = 0 := by
  simp [geoUpdate]

/-- Reduction of the GeoAdaLer update step to `-γ • normedVec g` (valid for all `g : E`). -/
theorem geoUpdate_eq_neg_smul_normedVec (γ : ℝ) (g : E) :
    geoUpdate γ g = -(γ • normedVec g) := by
  rw [geoUpdate_eq_annealing_smul_unitDir, neg_smul, mul_smul,
    geoAnnealingFactor_smul_unitDir]

/-- Reduction of the GeoAdaLer update step to `-(γ / √(‖g‖² + 1)) • g`. -/
theorem geoUpdate_eq_neg_div_sqrt_smul (γ : ℝ) (g : E) :
    geoUpdate γ g = -(γ / Real.sqrt (‖g‖ ^ 2 + 1)) • g := by
  rw [geoUpdate_eq_neg_smul_normedVec, normedVec_def, smul_smul, mul_one_div, neg_smul]

/-- The norm of the GeoAdaLer update step is `|γ| * geoAnnealingFactor g`. -/
theorem norm_geoUpdate (γ : ℝ) (g : E) :
    ‖geoUpdate γ g‖ = |γ| * geoAnnealingFactor g := by
  rw [geoUpdate_eq_neg_smul_normedVec, norm_neg, norm_smul, Real.norm_eq_abs, norm_normedVec]

/-- The `ε`-parameterized normal-plane update vector `-(γ / √(‖g‖² + ε)) • g`. -/
@[expose] def geoUpdateEps (γ ε : ℝ) (g : E) : E :=
  -(γ / Real.sqrt (‖g‖ ^ 2 + ε)) • g

theorem geoUpdateEps_def (γ ε : ℝ) (g : E) :
    geoUpdateEps γ ε g = -(γ / Real.sqrt (‖g‖ ^ 2 + ε)) • g :=
  rfl

/-- Setting `ε = 1` in `geoUpdateEps` recovers the standard GeoAdaLer update `geoUpdate`. -/
@[simp, grind =]
theorem geoUpdateEps_one (γ : ℝ) (g : E) :
    geoUpdateEps γ 1 g = geoUpdate γ g := by
  rw [geoUpdateEps, geoUpdate_eq_neg_div_sqrt_smul]

@[simp, grind =]
theorem geoUpdateEps_zero (γ ε : ℝ) :
    geoUpdateEps γ ε (0 : E) = 0 := by
  simp [geoUpdateEps]

/-- The inner product of `[-g, √ε]^T` and `[-g, 0]^T` in `WithLp 2 (E × ℝ)` equals `‖g‖²`. -/
@[grind =]
theorem inner_graphNormalVecEps_horizDescentVec (ε : ℝ) (g : E) :
    ⟪graphNormalVecEps ε g, horizDescentVec g⟫_ℝ = ‖g‖ ^ 2 := by
  rw [WithLp.prod_inner_apply]
  simp

/-- The angle `θ_ε` between the `ε`-parameterized normal-plane vector `[-g, √ε]^T` and the
horizontal descent vector `[-g, 0]^T` in `WithLp 2 (E × ℝ)`. -/
@[expose] def geoAngleEps (ε : ℝ) (g : E) : ℝ :=
  InnerProductGeometry.angle (graphNormalVecEps ε g) (horizDescentVec g)

theorem geoAngleEps_def (ε : ℝ) (g : E) :
    geoAngleEps ε g = InnerProductGeometry.angle (graphNormalVecEps ε g) (horizDescentVec g) :=
  rfl

/-- Setting `ε = 1` in `geoAngleEps` recovers `geoAngle`. -/
@[simp, grind =]
theorem geoAngleEps_one (g : E) : geoAngleEps 1 g = geoAngle g := by
  rw [geoAngleEps, graphNormalVecEps_one, geoAngle]

/-- For all `0 ≤ ε` and `g : E`, the cosine of `geoAngleEps ε g` equals
`‖g‖ / √(‖g‖² + ε)`. -/
theorem cos_geoAngleEps {ε : ℝ} (hε : 0 ≤ ε) (g : E) :
    Real.cos (geoAngleEps ε g) = ‖g‖ / Real.sqrt (‖g‖ ^ 2 + ε) := by
  rw [geoAngleEps, InnerProductGeometry.cos_angle, inner_graphNormalVecEps_horizDescentVec,
    norm_graphNormalVecEps hε, norm_horizDescentVec]
  by_cases hg : g = 0
  · simp [hg]
  · have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    rw [sq, mul_div_mul_right ‖g‖ (Real.sqrt (‖g‖ * ‖g‖ + ε)) hnorm]

/-- For `0 ≤ ε`, the angle `geoAngleEps ε g` equals `arccos (‖g‖ / √(‖g‖² + ε))`. -/
theorem geoAngleEps_eq_arccos {ε : ℝ} (hε : 0 ≤ ε) (g : E) :
    geoAngleEps ε g = Real.arccos (‖g‖ / Real.sqrt (‖g‖ ^ 2 + ε)) := by
  rw [← cos_geoAngleEps hε, geoAngleEps,
    Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)]

/-- Varying `ε ≥ 0` varies `geoAngleEps ε g` monotonically relative to the horizontal plane:
`0 ≤ ε₁ ≤ ε₂` implies `geoAngleEps ε₁ g ≤ geoAngleEps ε₂ g`. -/
theorem geoAngleEps_le_of_le {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (g : E) :
    geoAngleEps ε₁ g ≤ geoAngleEps ε₂ g := by
  rw [geoAngleEps_eq_arccos hε₁, geoAngleEps_eq_arccos (hε₁.trans hε)]
  apply Real.arccos_le_arccos
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have hpos : 0 < Real.sqrt (‖g‖ ^ 2 + ε₁) :=
      Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hg)) hε₁)
    exact div_le_div_of_nonneg_left (norm_nonneg g) hpos (Real.sqrt_le_sqrt (by linarith))

/-- For `0 ≤ ε`, the `ε`-parameterized Section 6.4 update `geoUpdateEps` decomposes in angle form
as `-(γ * cos (geoAngleEps ε g)) • unitDir g`. -/
theorem geoUpdateEps_eq_cos_geoAngleEps {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ) (g : E) :
    geoUpdateEps γ ε g = -(γ * Real.cos (geoAngleEps ε g)) • unitDir g := by
  rw [cos_geoAngleEps hε, geoUpdateEps_def]
  have hmul : γ * (‖g‖ / Real.sqrt (‖g‖ ^ 2 + ε)) =
      (γ / Real.sqrt (‖g‖ ^ 2 + ε)) * ‖g‖ := by ring
  rw [neg_smul, neg_smul, hmul, mul_smul, norm_smul_unitDir]

end Geohess

/-! ### Section 3.2: Asymptotic Properties of the GeoAdaLer Annealing Factor -/

section AnnealingLimits

variable [NormedAddCommGroup E]

/-- Scalar asymptotic limit of the GeoAdaLer annealing factor:
`r / √(r² + 1) → 1` as `r → ∞`. -/
theorem tendsto_div_sqrt_sq_add_one_atTop :
    Tendsto (fun r : ℝ ↦ r / Real.sqrt (r ^ 2 + 1)) atTop (𝓝 1) := by
  have h_lower : Tendsto (fun r : ℝ ↦ 1 - (r + 1)⁻¹) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun r : ℝ ↦ (r + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    simpa using tendsto_const_nhds.sub h_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hr1 : 0 < r + 1 := by linarith
    have hsqrt_pos : 0 < Real.sqrt (r ^ 2 + 1) := by positivity
    have hsqrt_le : Real.sqrt (r ^ 2 + 1) ≤ r + 1 :=
      Real.sqrt_le_iff.mpr ⟨hr1.le, by nlinarith⟩
    have h_eq : 1 - (r + 1)⁻¹ = r / (r + 1) := by
      field_simp [hr1.ne']
      ring
    rw [h_eq]
    exact div_le_div_of_nonneg_left hr hsqrt_pos hsqrt_le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hsqrt_pos : 0 < Real.sqrt (r ^ 2 + 1) := by positivity
    have hle : r ≤ Real.sqrt (r ^ 2 + 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    exact div_le_one_of_le₀ hle hsqrt_pos.le

/-- Large-gradient limit (sequence form): if `‖g_t‖ → ∞` as `t → ∞`, then
`geoAnnealingFactor (g_t) = ‖g_t‖ / √(‖g_t‖² + 1) → 1`. -/
theorem tendsto_geoAnnealingFactor_of_tendsto_norm_atTop {g : ℕ → E}
    (hg : Tendsto (fun t ↦ ‖g t‖) atTop atTop) :
    Tendsto (fun t ↦ geoAnnealingFactor (g t)) atTop (𝓝 1) :=
  tendsto_div_sqrt_sq_add_one_atTop.comp hg

/-- Large-gradient limit (filter form): `geoAnnealingFactor g → 1` along
`Filter.comap norm atTop`. -/
theorem tendsto_geoAnnealingFactor_comap_norm_atTop :
    Tendsto (geoAnnealingFactor : E → ℝ) (Filter.comap norm atTop) (𝓝 1) :=
  tendsto_div_sqrt_sq_add_one_atTop.comp tendsto_comap

/-- Continuity of the GeoAdaLer annealing factor `g ↦ ‖g‖ / √(‖g‖² + 1)`. -/
@[continuity, fun_prop]
theorem continuous_geoAnnealingFactor : Continuous (geoAnnealingFactor : E → ℝ) := by
  unfold geoAnnealingFactor
  refine continuous_norm.div ?_ (fun g ↦ by positivity)
  exact Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)

/-- Vanishing-gradient limit (neighborhood form): `geoAnnealingFactor g → 0` as `g → 0`. -/
theorem tendsto_geoAnnealingFactor_nhds_zero :
    Tendsto (geoAnnealingFactor : E → ℝ) (𝓝 0) (𝓝 0) := by
  simpa [geoAnnealingFactor_zero] using continuous_geoAnnealingFactor.tendsto (0 : E)

/-- Vanishing-gradient limit (sequence form): if `g_t → 0` as `t → ∞`, then
`geoAnnealingFactor (g_t) → 0`. -/
theorem tendsto_geoAnnealingFactor_of_tendsto_zero {g : ℕ → E}
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ geoAnnealingFactor (g t)) atTop (𝓝 0) :=
  tendsto_geoAnnealingFactor_nhds_zero.comp hg

end AnnealingLimits

/-! ### Section 3.3: Stochastic Optimization, EMA, and Algorithm 1 (GeoAdaLer) -/

section GeoAdaLerAlgorithm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the exponential moving average (EMA) `β • m + (1 - β) • g`. -/
@[expose] def emaStep (β : ℝ) (m g : E) : E :=
  β • m + (1 - β) • g

theorem emaStep_def (β : ℝ) (m g : E) :
    emaStep β m g = β • m + (1 - β) • g :=
  rfl

/-- Setting `β = 0` in the EMA update recovers the instantaneous gradient `g` (the deterministic
setting). -/
@[simp, grind =]
theorem emaStep_zero_left (m g : E) : emaStep 0 m g = g := by
  simp [emaStep]

@[simp, grind =]
theorem emaStep_one_left (m g : E) : emaStep 1 m g = m := by
  simp [emaStep]

@[simp, grind =]
theorem emaStep_self (β : ℝ) (g : E) : emaStep β g g = g := by
  rw [emaStep, ← add_smul, add_sub_cancel, one_smul]

@[grind =]
theorem emaStep_zero_zero (β : ℝ) : emaStep β (0 : E) (0 : E) = 0 :=
  emaStep_self β 0

/-- The momentum sequence `m_t` generated by `GeoAdaLer` and `GeoAdaMax` from a gradient sequence
`g : ℕ → E`: `m_0 = g_0` and `m_{t+1} = β • m_t + (1 - β) • g_{t+1}`. -/
def geoAdaLerMomentum (β : ℝ) (g : ℕ → E) : ℕ → E
  | 0 => g 0
  | t + 1 => emaStep β (geoAdaLerMomentum β g t) (g (t + 1))

@[simp, grind =]
theorem geoAdaLerMomentum_zero (β : ℝ) (g : ℕ → E) :
    geoAdaLerMomentum β g 0 = g 0 := by
  rw [geoAdaLerMomentum]

@[simp, grind =]
theorem geoAdaLerMomentum_succ (β : ℝ) (g : ℕ → E) (t : ℕ) :
    geoAdaLerMomentum β g (t + 1) = emaStep β (geoAdaLerMomentum β g t) (g (t + 1)) := by
  rw [geoAdaLerMomentum]

/-- When `β = 0`, the momentum sequence coincides with the instantaneous gradient sequence `g_t`
at every step `t`. -/
@[simp, grind =]
theorem geoAdaLerMomentum_zero_left (g : ℕ → E) (t : ℕ) :
    geoAdaLerMomentum 0 g t = g t := by
  cases t <;> simp

/-- One parameter update step of `GeoAdaLer`:
`x_{t+1} = x_t - (γ / √(‖m_t‖² + 1)) • m_t`. -/
@[expose] def geoAdaLerParamStep (γ : ℝ) (x m : E) : E :=
  x - (γ / Real.sqrt (‖m‖ ^ 2 + 1)) • m

theorem geoAdaLerParamStep_def (γ : ℝ) (x m : E) :
    geoAdaLerParamStep γ x m = x - (γ / Real.sqrt (‖m‖ ^ 2 + 1)) • m :=
  rfl

@[simp, grind =]
theorem geoAdaLerParamStep_zero_right (γ : ℝ) (x : E) :
    geoAdaLerParamStep γ x 0 = x := by
  simp [geoAdaLerParamStep]

end GeoAdaLerAlgorithm

section GeoAdaLerTrajectory

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `GeoAdaLer` parameter update step equals `x + geoUpdate γ m`. -/
theorem geoAdaLerParamStep_eq_add_geoUpdate (γ : ℝ) (x m : E) :
    geoAdaLerParamStep γ x m = x + geoUpdate γ m := by
  rw [geoAdaLerParamStep, geoUpdate_eq_neg_div_sqrt_smul, neg_smul, sub_eq_add_neg]

/-- Closed-loop state trajectory `(x_t, m_t)` of `GeoAdaLer` on a sequence of
stochastic objectives `f : ℕ → E → ℝ` starting from `x₀ : E`. At step `0`,
`x_0 = x₀` and `m_0 = ∇f_0(x_0)`; at step `t + 1`, `x_{t+1} = geoAdaLerParamStep γ x_t m_t`
and `m_{t+1} = emaStep β m_t (∇f_{t+1}(x_{t+1}))`. -/
def geoAdaLerTrajectory [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, gradient (f 0) x₀)
  | t + 1 =>
    let xm := geoAdaLerTrajectory γ β f x₀ t
    let xNext := geoAdaLerParamStep γ xm.1 xm.2
    (xNext, emaStep β xm.2 (gradient (f (t + 1)) xNext))

@[simp, grind =]
theorem geoAdaLerTrajectory_zero [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) :
    geoAdaLerTrajectory γ β f x₀ 0 = (x₀, gradient (f 0) x₀) := by
  rw [geoAdaLerTrajectory]

@[simp, grind =]
theorem geoAdaLerTrajectory_succ_fst [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E)
    (t : ℕ) :
    (geoAdaLerTrajectory γ β f x₀ (t + 1)).1 =
      geoAdaLerParamStep γ (geoAdaLerTrajectory γ β f x₀ t).1
        (geoAdaLerTrajectory γ β f x₀ t).2 := by
  rw [geoAdaLerTrajectory]

@[simp, grind =]
theorem geoAdaLerTrajectory_succ_snd [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E)
    (t : ℕ) :
    (geoAdaLerTrajectory γ β f x₀ (t + 1)).2 =
      emaStep β (geoAdaLerTrajectory γ β f x₀ t).2
        (gradient (f (t + 1)) (geoAdaLerTrajectory γ β f x₀ (t + 1)).1) := by
  rw [geoAdaLerTrajectory]

end GeoAdaLerTrajectory

/-! ### Section 3.3.1: Algorithm 2 (GeoAdaMax) and Theorem 2 -/

section GeoAdaMaxDenom

variable [NormedAddCommGroup E]

/-- The recursive maximum denominator sequence `u_t` in `GeoAdaMax`, initialized with
`u_0 = max(‖m_0‖² + 1, 0) = ‖m_0‖² + 1` and updated via `u_{t+1} = max(‖m_{t+1}‖² + 1, u_t)`. -/
def geoAdaMaxU (m : ℕ → E) : ℕ → ℝ
  | 0 => ‖m 0‖ ^ 2 + 1
  | t + 1 => max (‖m (t + 1)‖ ^ 2 + 1) (geoAdaMaxU m t)

@[simp, grind =]
theorem geoAdaMaxU_zero (m : ℕ → E) :
    geoAdaMaxU m 0 = ‖m 0‖ ^ 2 + 1 := by
  rw [geoAdaMaxU]

@[simp, grind =]
theorem geoAdaMaxU_succ (m : ℕ → E) (t : ℕ) :
    geoAdaMaxU m (t + 1) = max (‖m (t + 1)‖ ^ 2 + 1) (geoAdaMaxU m t) := by
  rw [geoAdaMaxU]

/-- At step `0`, `max(‖m_0‖² + 1, 0) = ‖m_0‖² + 1`, matching the initialization `u ← 0` in
`GeoAdaMax`. -/
theorem geoAdaMaxU_zero_eq_max (m : ℕ → E) :
    geoAdaMaxU m 0 = max (‖m 0‖ ^ 2 + 1) 0 := by
  rw [geoAdaMaxU_zero, max_eq_left (by positivity)]

/-- For every iteration `t`, `‖m_t‖² + 1 ≤ u_t`. -/
theorem norm_sq_add_one_le_geoAdaMaxU (m : ℕ → E) (t : ℕ) :
    ‖m t‖ ^ 2 + 1 ≤ geoAdaMaxU m t := by
  cases t with
  | zero => rw [geoAdaMaxU_zero]
  | succ t => rw [geoAdaMaxU_succ]; exact le_max_left _ _

/-- The sequence `u_t = geoAdaMaxU m t` is bounded below by `1` at every iteration `t`. -/
theorem one_le_geoAdaMaxU (m : ℕ → E) (t : ℕ) : 1 ≤ geoAdaMaxU m t :=
  (le_add_of_nonneg_left (sq_nonneg ‖m t‖)).trans (norm_sq_add_one_le_geoAdaMaxU m t)

theorem geoAdaMaxU_pos (m : ℕ → E) (t : ℕ) : 0 < geoAdaMaxU m t :=
  zero_lt_one.trans_le (one_le_geoAdaMaxU m t)

/-- The denominator sequence `u_t = geoAdaMaxU m t` is monotone non-decreasing in `t`. -/
theorem geoAdaMaxU_mono (m : ℕ → E) : Monotone (geoAdaMaxU m) :=
  monotone_nat_of_le_succ fun t ↦ by rw [geoAdaMaxU_succ]; exact le_max_right _ _

/-- For all `s ≤ t`, `‖m_s‖² + 1 ≤ geoAdaMaxU m t`. -/
theorem norm_sq_add_one_le_geoAdaMaxU_of_le (m : ℕ → E) {s t : ℕ} (hst : s ≤ t) :
    ‖m s‖ ^ 2 + 1 ≤ geoAdaMaxU m t :=
  (norm_sq_add_one_le_geoAdaMaxU m s).trans (geoAdaMaxU_mono m hst)

/-- Closed-form identity connecting the recursive denominator `u_t` of `GeoAdaMax` to the running
maximum `max_{s ≤ t} ‖m_s‖² + 1`. -/
theorem geoAdaMaxU_eq_sup'_add_one (m : ℕ → E) (t : ℕ) :
    geoAdaMaxU m t =
      (Finset.Iic t).sup' Finset.nonempty_Iic (fun s ↦ ‖m s‖ ^ 2) + 1 := by
  induction t with
  | zero =>
    have hIic : Finset.Iic (0 : ℕ) = {0} := rfl
    simp [hIic]
  | succ t ih =>
    rw [geoAdaMaxU_succ, ih]
    apply le_antisymm
    · refine max_le ?_ ?_
      · exact add_le_add_left
          (Finset.le_sup' (fun s ↦ ‖m s‖ ^ 2) (Finset.mem_Iic.mpr le_rfl)) 1
      · exact add_le_add_left
          (Finset.sup'_mono (fun s ↦ ‖m s‖ ^ 2)
            (Finset.Iic_subset_Iic.mpr (Nat.le_succ t)) Finset.nonempty_Iic) 1
    · have h_sup :
          (Finset.Iic (t + 1)).sup' Finset.nonempty_Iic (fun s ↦ ‖m s‖ ^ 2) ≤
            max (‖m (t + 1)‖ ^ 2)
              ((Finset.Iic t).sup' Finset.nonempty_Iic (fun s ↦ ‖m s‖ ^ 2)) := by
        rw [Finset.sup'_le_iff]
        intro s hs
        rw [Finset.mem_Iic] at hs
        rcases Nat.of_le_succ hs with hst | rfl
        · exact le_max_of_le_right
            (Finset.le_sup' (fun i ↦ ‖m i‖ ^ 2) (Finset.mem_Iic.mpr hst))
        · exact le_max_left _ _
      rcases le_total (‖m (t + 1)‖ ^ 2)
        ((Finset.Iic t).sup' Finset.nonempty_Iic (fun s ↦ ‖m s‖ ^ 2)) with hle | hle
      · rw [max_eq_right hle] at h_sup
        exact (add_le_add_left h_sup 1).trans (le_max_right _ _)
      · rw [max_eq_left hle] at h_sup
        exact (add_le_add_left h_sup 1).trans (le_max_left _ _)

/-- The effective cosine factor `cos θ̂ = ‖m_t‖ / √u_t = ‖m_t‖ / √(max_{s ≤ t} ‖m_s‖² + 1)` in
GeoAdaMax. -/
@[expose] def geoAdaMaxCos (m : ℕ → E) (t : ℕ) : ℝ :=
  ‖m t‖ / Real.sqrt (geoAdaMaxU m t)

theorem geoAdaMaxCos_def (m : ℕ → E) (t : ℕ) :
    geoAdaMaxCos m t = ‖m t‖ / Real.sqrt (geoAdaMaxU m t) :=
  rfl

/-- The effective acute angle `θ̂ = arccos (‖m_t‖ / √u_t)` in GeoAdaMax. -/
@[expose] def geoAdaMaxAngle (m : ℕ → E) (t : ℕ) : ℝ :=
  Real.arccos (geoAdaMaxCos m t)

theorem geoAdaMaxAngle_def (m : ℕ → E) (t : ℕ) :
    geoAdaMaxAngle m t = Real.arccos (geoAdaMaxCos m t) :=
  rfl

/-- The GeoAdaMax cosine factor `geoAdaMaxCos m t` is always nonnegative. -/
theorem geoAdaMaxCos_nonneg (m : ℕ → E) (t : ℕ) : 0 ≤ geoAdaMaxCos m t := by
  rw [geoAdaMaxCos]
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- In GeoAdaMax, `cos θ̂ ≤ cos θ`: the historical-maximum denominator decreases (or preserves)
the effective cosine annealing factor relative to GeoAdaLer. -/
theorem geoAdaMaxCos_le_geoAnnealingFactor (m : ℕ → E) (t : ℕ) :
    geoAdaMaxCos m t ≤ geoAnnealingFactor (m t) := by
  rw [geoAdaMaxCos, geoAnnealingFactor]
  exact div_le_div_of_nonneg_left (norm_nonneg (m t)) (by positivity)
    (Real.sqrt_le_sqrt (norm_sq_add_one_le_geoAdaMaxU m t))

/-- Strict decrease of the effective cosine factor in GeoAdaMax whenever `‖m_t‖² + 1 < u_t` and
`m_t ≠ 0`. -/
theorem geoAdaMaxCos_lt_geoAnnealingFactor {m : ℕ → E} {t : ℕ}
    (hm : m t ≠ 0) (hu : ‖m t‖ ^ 2 + 1 < geoAdaMaxU m t) :
    geoAdaMaxCos m t < geoAnnealingFactor (m t) := by
  rw [geoAdaMaxCos, geoAnnealingFactor]
  exact div_lt_div_of_pos_left (norm_pos_iff.mpr hm) (by positivity)
    (Real.sqrt_lt_sqrt (by positivity) hu)

theorem geoAdaMaxCos_lt_one (m : ℕ → E) (t : ℕ) : geoAdaMaxCos m t < 1 :=
  (geoAdaMaxCos_le_geoAnnealingFactor m t).trans_lt (geoAnnealingFactor_lt_one (m t))

theorem geoAdaMaxCos_le_one (m : ℕ → E) (t : ℕ) : geoAdaMaxCos m t ≤ 1 :=
  (geoAdaMaxCos_lt_one m t).le

@[simp, grind =]
theorem cos_geoAdaMaxAngle (m : ℕ → E) (t : ℕ) :
    Real.cos (geoAdaMaxAngle m t) = geoAdaMaxCos m t :=
  Real.cos_arccos (by linarith [geoAdaMaxCos_nonneg m t]) (geoAdaMaxCos_le_one m t)

theorem geoAdaMaxAngle_nonneg (m : ℕ → E) (t : ℕ) : 0 ≤ geoAdaMaxAngle m t :=
  Real.arccos_nonneg _

theorem geoAdaMaxAngle_le_pi_div_two (m : ℕ → E) (t : ℕ) :
    geoAdaMaxAngle m t ≤ Real.pi / 2 := by
  rw [geoAdaMaxAngle, Real.arccos_le_pi_div_two]
  exact geoAdaMaxCos_nonneg m t

end GeoAdaMaxDenom

section GeoAdaMaxUpdate

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The GeoAdaMax update vector `δx_t = -(γ / √u_t) • m_t`. -/
@[expose] def geoAdaMaxUpdate (γ : ℝ) (m : ℕ → E) (t : ℕ) : E :=
  -(γ / Real.sqrt (geoAdaMaxU m t)) • m t

theorem geoAdaMaxUpdate_def (γ : ℝ) (m : ℕ → E) (t : ℕ) :
    geoAdaMaxUpdate γ m t = -(γ / Real.sqrt (geoAdaMaxU m t)) • m t :=
  rfl

/-- One parameter update step of `GeoAdaMax`:
`x_{t+1} = x_t - (γ / √u_t) • m_t`. -/
@[expose] def geoAdaMaxParamStep (γ : ℝ) (x : E) (m : ℕ → E) (t : ℕ) : E :=
  x + geoAdaMaxUpdate γ m t

theorem geoAdaMaxParamStep_def (γ : ℝ) (x : E) (m : ℕ → E) (t : ℕ) :
    geoAdaMaxParamStep γ x m t = x + geoAdaMaxUpdate γ m t :=
  rfl

/-- The norm of the GeoAdaMax update step is `|γ| * geoAdaMaxCos m t`. -/
theorem norm_geoAdaMaxUpdate (γ : ℝ) (m : ℕ → E) (t : ℕ) :
    ‖geoAdaMaxUpdate γ m t‖ = |γ| * geoAdaMaxCos m t := by
  have hsqrt : 0 ≤ Real.sqrt (geoAdaMaxU m t) := Real.sqrt_nonneg _
  rw [geoAdaMaxUpdate, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_nonneg hsqrt, geoAdaMaxCos]
  ring

end GeoAdaMaxUpdate

section GeoAdaMaxTheorem2

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **GeoAdaMax Angle Inequality**: at every iteration `t`, the acute angle `θ` of
GeoAdaLer is at most the effective acute angle `θ̂` of GeoAdaMax (`θ ≤ θ̂`). -/
theorem geoAngle_le_geoAdaMaxAngle (m : ℕ → E) (t : ℕ) :
    geoAngle (m t) ≤ geoAdaMaxAngle m t := by
  rw [geoAngle_eq_arccos, geoAdaMaxAngle]
  exact Real.arccos_le_arccos (geoAdaMaxCos_le_geoAnnealingFactor m t)

/-- Strict GeoAdaMax angle inequality: whenever `m_t ≠ 0` and a strictly larger momentum norm has
occurred prior to step `t` (`‖m_t‖² + 1 < u_t`), the effective angle strictly increases
(`θ < θ̂`). -/
theorem geoAngle_lt_geoAdaMaxAngle {m : ℕ → E} {t : ℕ}
    (hm : m t ≠ 0) (hu : ‖m t‖ ^ 2 + 1 < geoAdaMaxU m t) :
    geoAngle (m t) < geoAdaMaxAngle m t := by
  rw [geoAngle_eq_arccos, geoAdaMaxAngle]
  exact Real.arccos_lt_arccos (by linarith [geoAdaMaxCos_nonneg m t])
    (geoAdaMaxCos_lt_geoAnnealingFactor hm hu) (geoAnnealingFactor_le_one (m t))

/-- Increasing the acute angle from `θ` to `θ̂` in GeoAdaMax yields step sizes no larger than the
corresponding GeoAdaLer update step at `m_t`. -/
theorem norm_geoAdaMaxUpdate_le_norm_geoUpdate (γ : ℝ) (m : ℕ → E) (t : ℕ) :
    ‖geoAdaMaxUpdate γ m t‖ ≤ ‖geoUpdate γ (m t)‖ := by
  rw [norm_geoAdaMaxUpdate, norm_geoUpdate]
  exact mul_le_mul_of_nonneg_left (geoAdaMaxCos_le_geoAnnealingFactor m t) (abs_nonneg γ)

/-- Closed-loop state trajectory `(x_t, m_t, u_t)` of Algorithm 2 (`GeoAdaMax`) on a sequence of
stochastic objectives `f : ℕ → E → ℝ` starting from `x₀ : E`:
at step `0`, `x_0 = x₀`, `m_0 = ∇f_0(x_0)`, `u_0 = ‖m_0‖² + 1`;
at step `t + 1`, `x_{t+1} = x_t - (γ / √u_t) • m_t`,
`m_{t+1} = emaStep β m_t (∇f_{t+1}(x_{t+1}))`, and `u_{t+1} = max(‖m_{t+1}‖² + 1, u_t)`. -/
def geoAdaMaxTrajectory [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) :
    ℕ → E × E × ℝ
  | 0 =>
    let m₀ := gradient (f 0) x₀
    (x₀, m₀, ‖m₀‖ ^ 2 + 1)
  | t + 1 =>
    let st := geoAdaMaxTrajectory γ β f x₀ t
    let xNext := st.1 - (γ / Real.sqrt st.2.2) • st.2.1
    let mNext := emaStep β st.2.1 (gradient (f (t + 1)) xNext)
    (xNext, mNext, max (‖mNext‖ ^ 2 + 1) st.2.2)

@[simp, grind =]
theorem geoAdaMaxTrajectory_zero [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) :
    geoAdaMaxTrajectory γ β f x₀ 0 = (x₀, gradient (f 0) x₀, ‖gradient (f 0) x₀‖ ^ 2 + 1) := by
  rw [geoAdaMaxTrajectory]

@[simp, grind =]
theorem geoAdaMaxTrajectory_succ [CompleteSpace E] (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E)
    (t : ℕ) :
    geoAdaMaxTrajectory γ β f x₀ (t + 1) =
      let st := geoAdaMaxTrajectory γ β f x₀ t
      let xNext := st.1 - (γ / Real.sqrt st.2.2) • st.2.1
      let mNext := emaStep β st.2.1 (gradient (f (t + 1)) xNext)
      (xNext, mNext, max (‖mNext‖ ^ 2 + 1) st.2.2) := by
  rw [geoAdaMaxTrajectory]

/-- Along any closed-loop `geoAdaMaxTrajectory`, the tracked denominator coordinate `u_t` equals
`geoAdaMaxU` evaluated on the trajectory's momentum sequence
`k ↦ (geoAdaMaxTrajectory ... k).2.1`. -/
theorem geoAdaMaxTrajectory_u_eq_geoAdaMaxU [CompleteSpace E]
    (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) (t : ℕ) :
    (geoAdaMaxTrajectory γ β f x₀ t).2.2 =
      geoAdaMaxU (fun k ↦ (geoAdaMaxTrajectory γ β f x₀ k).2.1) t := by
  induction t with
  | zero => simp [geoAdaMaxU_zero]
  | succ t ih => simp [geoAdaMaxU_succ, ih]

/-- Each parameter transition of `geoAdaMaxTrajectory` matches `geoAdaMaxParamStep` applied to the
trajectory's momentum sequence. -/
theorem geoAdaMaxTrajectory_succ_fst_eq_paramStep [CompleteSpace E]
    (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) (t : ℕ) :
    (geoAdaMaxTrajectory γ β f x₀ (t + 1)).1 =
      geoAdaMaxParamStep γ (geoAdaMaxTrajectory γ β f x₀ t).1
        (fun k ↦ (geoAdaMaxTrajectory γ β f x₀ k).2.1) t := by
  rw [geoAdaMaxTrajectory_succ]
  dsimp only
  rw [geoAdaMaxParamStep_def, geoAdaMaxUpdate_def, geoAdaMaxTrajectory_u_eq_geoAdaMaxU,
    sub_eq_add_neg, neg_smul]

/-- Closed-loop Theorem 2 along `geoAdaMaxTrajectory`: at every step `t`, the GeoAdaLer angle
is bounded above by the effective GeoAdaMax angle `θ_t ≤ θ̂_t`. -/
theorem geoAdaMaxTrajectory_geoAngle_le [CompleteSpace E]
    (γ β : ℝ) (f : ℕ → E → ℝ) (x₀ : E) (t : ℕ) :
    geoAngle (geoAdaMaxTrajectory γ β f x₀ t).2.1 ≤
      geoAdaMaxAngle (fun k ↦ (geoAdaMaxTrajectory γ β f x₀ k).2.1) t :=
  geoAngle_le_geoAdaMaxAngle (fun k ↦ (geoAdaMaxTrajectory γ β f x₀ k).2.1) t

end GeoAdaMaxTheorem2

section ReddiExample

/-- The periodic convex linear loss sequence from Section 3.3.1 (citing Reddi et al.):
`f_t(x) = C x` if `t % 3 = 1` and `f_t(x) = -x` otherwise. -/
@[expose] def reddiCounterexampleLoss (C : ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  if t % 3 = 1 then C * x else -x

theorem reddiCounterexampleLoss_def (C : ℝ) (t : ℕ) (x : ℝ) :
    reddiCounterexampleLoss C t x = if t % 3 = 1 then C * x else -x :=
  rfl

theorem convexOn_reddiCounterexampleLoss (C : ℝ) (t : ℕ) :
    ConvexOn ℝ Set.univ (reddiCounterexampleLoss C t) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  by_cases h : t % 3 = 1
  · simp [reddiCounterexampleLoss, h, smul_eq_mul]; linarith
  · simp [reddiCounterexampleLoss, h, smul_eq_mul]

theorem hasGradientAt_reddiCounterexampleLoss (C : ℝ) (t : ℕ) (x : ℝ) :
    HasGradientAt (reddiCounterexampleLoss C t) (if t % 3 = 1 then C else -1) x := by
  apply HasDerivAt.hasGradientAt'
  by_cases h : t % 3 = 1
  · have h_eq : reddiCounterexampleLoss C t = fun z : ℝ ↦ C * z := by
      ext z; simp [reddiCounterexampleLoss, h]
    rw [h_eq]; simp only [h, ite_true]
    simpa using (hasDerivAt_id x).const_mul C
  · have h_eq : reddiCounterexampleLoss C t = fun z : ℝ ↦ -z := by
      ext z; simp [reddiCounterexampleLoss, h]
    rw [h_eq]; simp only [h, ite_false]
    exact (hasDerivAt_id x).neg

@[simp, grind =]
theorem gradient_reddiCounterexampleLoss (C : ℝ) (t : ℕ) (x : ℝ) :
    gradient (reddiCounterexampleLoss C t) x = if t % 3 = 1 then C else -1 :=
  (hasGradientAt_reddiCounterexampleLoss C t x).gradient

/-- On Reddi's loss sequence with `1 < |C|` and `β = 0`, at step `t = 2` (after the spike gradient
`C` at `t = 1`), GeoAdaMax strictly increases the acute angle (`θ < θ̂`). -/
theorem geoAngle_lt_geoAdaMaxAngle_reddiCounterexampleLoss {C : ℝ} (hC : 1 < |C|)
    (x : ℕ → ℝ) :
    let m := geoAdaLerMomentum 0 (fun t ↦ gradient (reddiCounterexampleLoss C t) (x t))
    geoAngle (m 2) < geoAdaMaxAngle m 2 := by
  dsimp only
  set m := geoAdaLerMomentum 0 (fun t ↦ gradient (reddiCounterexampleLoss C t) (x t))
  have hm1 : m 1 = C := by
    simp [m]
  have hm2 : m 2 = -1 := by
    simp [m]
  have hm2_ne : m 2 ≠ 0 := by rw [hm2]; norm_num
  have h1_lt : ‖m 2‖ ^ 2 + 1 < geoAdaMaxU m 2 := by
    have h_u1 : ‖m 1‖ ^ 2 + 1 ≤ geoAdaMaxU m 2 :=
      norm_sq_add_one_le_geoAdaMaxU_of_le m (s := 1) (t := 2) (by decide)
    have hsq1 : ‖m 2‖ ^ 2 = 1 := by rw [hm2]; norm_num
    have hsqC : 1 < ‖m 1‖ ^ 2 := by
      rw [hm1, Real.norm_eq_abs]
      nlinarith
    linarith
  exact geoAngle_lt_geoAdaMaxAngle hm2_ne h1_lt

end ReddiExample

/-! ### Section 4: Relationship to the AdaGrad Family, Adam Bridge, and Jensen's Inequality -/

/-- The scalar AdaGrad squared-gradient accumulator `G_t = ∑_{i=1}^t g_i²`. -/
@[expose] def adaGradAccum (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, (g i) ^ 2

theorem adaGradAccum_def (g : ℕ → ℝ) (t : ℕ) :
    adaGradAccum g t = ∑ i ∈ Finset.Icc 1 t, (g i) ^ 2 :=
  rfl

@[simp, grind =]
theorem adaGradAccum_zero (g : ℕ → ℝ) : adaGradAccum g 0 = 0 := by
  simp [adaGradAccum]

theorem adaGradAccum_nonneg (g : ℕ → ℝ) (t : ℕ) : 0 ≤ adaGradAccum g t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem adaGradAccum_mono (g : ℕ → ℝ) : Monotone (adaGradAccum g) := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
    fun _ _ _ ↦ sq_nonneg _

/-- One step of the RMSProp / Adam second-moment exponential moving average
`G_t = β G_{t-1} + (1 - β) g_t²`. -/
@[expose] def rmsPropStep (β G g : ℝ) : ℝ :=
  β * G + (1 - β) * g ^ 2

theorem rmsPropStep_def (β G g : ℝ) :
    rmsPropStep β G g = β * G + (1 - β) * g ^ 2 :=
  rfl

/-- Parameter update rule shared by AdaGrad and RMSProp:
`x_{t+1} = x_t - (γ / √(G_t + ε)) • g_t`. -/
@[expose] def adaGradRmsPropStep [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ ε G : ℝ) (g x : E) : E :=
  x - (γ / Real.sqrt (G + ε)) • g

theorem adaGradRmsPropStep_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ ε G : ℝ) (g x : E) :
    adaGradRmsPropStep γ ε G g x = x - (γ / Real.sqrt (G + ε)) • g :=
  rfl

/-- Scalar Jensen inequality comparing the squared exponential moving average with the
second-moment exponential moving average: for any `β ∈ [0, 1]` and `m, g : ℝ`,
`(β m + (1 - β) g)² ≤ β m² + (1 - β) g²`. -/
theorem sq_ema_le_rmsPropStep {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m g : ℝ) :
    (β * m + (1 - β) * g) ^ 2 ≤ β * m ^ 2 + (1 - β) * g ^ 2 := by
  have hdiff :
      (β * m ^ 2 + (1 - β) * g ^ 2) - (β * m + (1 - β) * g) ^ 2 =
        β * (1 - β) * (m - g) ^ 2 := by
    ring
  have hnonneg : 0 ≤ β * (1 - β) * (m - g) ^ 2 :=
    mul_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hβ1)) (sq_nonneg (m - g))
  linarith

/-- Strict scalar Jensen inequality for `0 < β < 1` and `m ≠ g`. -/
theorem sq_ema_lt_rmsPropStep {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {m g : ℝ} (hmg : m ≠ g) :
    (β * m + (1 - β) * g) ^ 2 < β * m ^ 2 + (1 - β) * g ^ 2 := by
  have hdiff :
      (β * m ^ 2 + (1 - β) * g ^ 2) - (β * m + (1 - β) * g) ^ 2 =
        β * (1 - β) * (m - g) ^ 2 := by
    ring
  have hpos : 0 < β * (1 - β) * (m - g) ^ 2 :=
    mul_pos (mul_pos hβ0 (sub_pos.mpr hβ1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hmg))
  linarith

section AdamBridge

variable {ι : Type*}

/-- Coordinate-wise bridge identifying the first-moment update of `Optimization.adamStep`
with `emaStep cfg.beta1`. -/
theorem adamStep_firstMoment_eq_emaStep (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (Optimization.adamStep cfg st g).firstMoment i =
      emaStep cfg.beta1 (st.firstMoment i) (g i) := by
  rw [Optimization.adamStep_firstMoment, emaStep_def, smul_eq_mul, smul_eq_mul]

/-- Coordinate-wise bridge identifying the second-moment update of `Optimization.adamStep`
with `rmsPropStep cfg.beta2`. -/
theorem adamStep_secondMoment_eq_rmsPropStep (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (Optimization.adamStep cfg st g).secondMoment i =
      rmsPropStep cfg.beta2 (st.secondMoment i) (g i) := by
  rw [Optimization.adamStep_secondMoment, rmsPropStep_def]

/-- Bias-corrected parameter update identity of `Optimization.adamStep` from Section 4:
`x_{t+1}(i) = x_t(i) - γ * m̂_{t+1}(i) / (√(v̂_{t+1}(i)) + ε)`. -/
theorem adamStep_params_eq_hat (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (Optimization.adamStep cfg st g).params i = st.params i - cfg.lr *
      (Optimization.adamFirstMomentHat cfg (Optimization.adamStep cfg st g) i /
        (Real.sqrt (Optimization.adamSecondMomentHat cfg (Optimization.adamStep cfg st g) i) +
          cfg.eps)) :=
  Optimization.adamStep_params_eq_hat cfg st g i

/-- Bias-corrected Section 4.1(d) comparison for `Optimization.adamRollout` when
`cfg.beta1 = cfg.beta2`: `(m̂_t(i))² ≤ v̂_t(i)`, delegated directly to `PaperLib`'s
Adam library. -/
theorem adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq
    (cfg : Optimization.AdamParams) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (θ₀ : ι → ℝ)
    (i : ι) (hcfg : cfg.IsAdmissible) (hβ : cfg.beta1 = cfg.beta2) (hn : n ≠ 0) :
    (Optimization.adamFirstMomentHat cfg
        (Optimization.adamRollout cfg grad n (Optimization.AdamState.init θ₀)) i) ^ 2 ≤
      Optimization.adamSecondMomentHat cfg
        (Optimization.adamRollout cfg grad n (Optimization.AdamState.init θ₀)) i :=
  Optimization.adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq cfg grad n θ₀ i hcfg hβ hn

end AdamBridge

section AdamSecondMoment

variable [NormedAddCommGroup E]

/-- The RMSProp / Adam second-moment accumulator sequence `G_t` initialized at `G_0 = ‖g_0‖²` and
updated via `G_{t+1} = β G_t + (1 - β) ‖g_{t+1}‖²`. -/
def adamSecondMoment (β : ℝ) (g : ℕ → E) : ℕ → ℝ
  | 0 => ‖g 0‖ ^ 2
  | t + 1 => rmsPropStep β (adamSecondMoment β g t) ‖g (t + 1)‖

@[simp, grind =]
theorem adamSecondMoment_zero (β : ℝ) (g : ℕ → E) :
    adamSecondMoment β g 0 = ‖g 0‖ ^ 2 := by
  rw [adamSecondMoment]

@[simp, grind =]
theorem adamSecondMoment_succ (β : ℝ) (g : ℕ → E) (t : ℕ) :
    adamSecondMoment β g (t + 1) =
      rmsPropStep β (adamSecondMoment β g t) ‖g (t + 1)‖ := by
  rw [adamSecondMoment]

end AdamSecondMoment

section VectorJensen

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vector-norm Jensen inequality in a normed space `E`:
for any `β ∈ [0, 1]` and `m, g : E`, `‖β • m + (1 - β) • g‖² ≤ β ‖m‖² + (1 - β) ‖g‖²`. -/
theorem norm_sq_emaStep_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m g : E) :
    ‖emaStep β m g‖ ^ 2 ≤ β * ‖m‖ ^ 2 + (1 - β) * ‖g‖ ^ 2 := by
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  calc
    ‖emaStep β m g‖ ^ 2 ≤ (‖β • m‖ + ‖(1 - β) • g‖) ^ 2 := by
      gcongr
      exact norm_add_le (β • m) ((1 - β) • g)
    _ = (β * ‖m‖ + (1 - β) * ‖g‖) ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg h1]
    _ ≤ β * ‖m‖ ^ 2 + (1 - β) * ‖g‖ ^ 2 :=
      sq_ema_le_rmsPropStep hβ0 hβ1 ‖m‖ ‖g‖

/-- Multi-step inductive comparison between GeoAdaLer's squared EMA norm `‖m_t‖²` and Adam's
second-moment EMA `G_t`: for all `β ∈ [0, 1]` and all `t : ℕ`,
`‖geoAdaLerMomentum β g t‖² ≤ adamSecondMoment β g t`. -/
theorem norm_sq_geoAdaLerMomentum_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (g : ℕ → E) (t : ℕ) :
    ‖geoAdaLerMomentum β g t‖ ^ 2 ≤ adamSecondMoment β g t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [geoAdaLerMomentum_succ, adamSecondMoment_succ, rmsPropStep]
    exact (norm_sq_emaStep_le hβ0 hβ1 _ _).trans (by gcongr)

end VectorJensen

/-! ### Concrete Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete 2D Euclidean vector `(2, 0)` used to witness strict GeoAdaMax angle increase. -/
@[expose] def benchmarkVec0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 0]

/-- Concrete 2D Euclidean vector `(1, 0)` used to witness strict GeoAdaMax angle increase. -/
@[expose] def benchmarkVec1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

@[simp, grind =]
theorem norm_sq_benchmarkVec0 : ‖benchmarkVec0‖ ^ 2 = 4 := by
  rw [benchmarkVec0, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
  norm_num

@[simp, grind =]
theorem norm_sq_benchmarkVec1 : ‖benchmarkVec1‖ ^ 2 = 1 := by
  rw [benchmarkVec1, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem benchmarkVec1_ne_zero : benchmarkVec1 ≠ 0 := by
  intro h
  have hsq : ‖benchmarkVec1‖ ^ 2 = 0 := by simp [h]
  linarith [norm_sq_benchmarkVec1]

/-- A concrete two-step momentum sequence on `EuclideanSpace ℝ (Fin 2)` with `‖m 0‖² = 4` and
`‖m 1‖² = 1`, witnessing strict angle increase `geoAngle (m 1) < geoAdaMaxAngle m 1`
and strict Jensen inequality `‖emaStep (1/2) (m 0) (m 1)‖² < (1/2) ‖m 0‖² + (1/2) ‖m 1‖²`. -/
def benchmarkMomentumSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => benchmarkVec0
  | _ + 1 => benchmarkVec1

theorem benchmark_geoAngle_lt_geoAdaMaxAngle :
    geoAngle (benchmarkMomentumSeq 1) < geoAdaMaxAngle benchmarkMomentumSeq 1 := by
  apply geoAngle_lt_geoAdaMaxAngle benchmarkVec1_ne_zero
  simp [benchmarkMomentumSeq, geoAdaMaxU]

theorem benchmark_strict_jensen :
    ‖emaStep (1 / 2 : ℝ) benchmarkVec0 benchmarkVec1‖ ^ 2 <
      (1 / 2 : ℝ) * ‖benchmarkVec0‖ ^ 2 + (1 / 2 : ℝ) * ‖benchmarkVec1‖ ^ 2 := by
  have h1 : ‖emaStep (1 / 2 : ℝ) benchmarkVec0 benchmarkVec1‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖benchmarkVec0‖ + (1 - 1 / 2 : ℝ) * ‖benchmarkVec1‖) ^ 2 := by
    have hle : ‖emaStep (1 / 2 : ℝ) benchmarkVec0 benchmarkVec1‖ ≤
        (1 / 2 : ℝ) * ‖benchmarkVec0‖ + (1 - 1 / 2 : ℝ) * ‖benchmarkVec1‖ := by
      calc
        ‖emaStep (1 / 2 : ℝ) benchmarkVec0 benchmarkVec1‖ ≤
            ‖(1 / 2 : ℝ) • benchmarkVec0‖ + ‖(1 - 1 / 2 : ℝ) • benchmarkVec1‖ :=
          norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖benchmarkVec0‖ + (1 - 1 / 2 : ℝ) * ‖benchmarkVec1‖ := by
          rw [norm_smul, norm_smul]
          norm_num
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hne : ‖benchmarkVec0‖ ≠ ‖benchmarkVec1‖ := by
    intro h
    have hsq : ‖benchmarkVec0‖ ^ 2 = ‖benchmarkVec1‖ ^ 2 := by rw [h]
    linarith [norm_sq_benchmarkVec0, norm_sq_benchmarkVec1]
  have h2 :
      ((1 / 2 : ℝ) * ‖benchmarkVec0‖ + (1 - 1 / 2 : ℝ) * ‖benchmarkVec1‖) ^ 2 <
        (1 / 2 : ℝ) * ‖benchmarkVec0‖ ^ 2 + (1 - 1 / 2 : ℝ) * ‖benchmarkVec1‖ ^ 2 :=
    sq_ema_lt_rmsPropStep (by norm_num) (by norm_num) hne
  linarith

end Papers.arxiv_2405_16255
