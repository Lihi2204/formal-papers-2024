module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spaces, Rescaling Maps, and Finite-Index Isometries for tIPLA

Joint parameter-particle spaces, full `N`-particle state spaces, particle-rescaling operators,
gradient block splitting, and canonical finite-dimensional Euclidean isometry bridges for Tim
Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin
Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`):

1. Joint pair space `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)` (`tIplaPair*`, CLMs, norm/inner-product
   decompositions, regularity, and gradient splitting `tIplaPairTheta_gradient`,
   `tIplaPairX_gradient`).
2. Full `N`-particle state space `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))` (`tIplaState*`,
   `tIplaRescale`, `tIplaUnrescale`, `norm_sq_tIplaRescale`, `norm_sq_tIplaRescale_eq_mean_pair`).
3. Canonical linear isometry equivalences `tIplaPairEquivFin` and `tIplaStateEquivFin` to
   `EuclideanSpace ℝ (Fin D)`, preserving `volume`, `ContDiff`, `HasGradientAt`, and `gradient`.

## Main declarations

* `Papers.arxiv_2403_19587.tIplaPair`, `Papers.arxiv_2403_19587.tIplaPairTheta`,
  `Papers.arxiv_2403_19587.tIplaPairX`, `Papers.arxiv_2403_19587.tIplaPairThetaCLM`,
  `Papers.arxiv_2403_19587.tIplaPairXCLM`, `Papers.arxiv_2403_19587.tIplaPairCLM`,
  `Papers.arxiv_2403_19587.tIplaPairTheta_gradient`,
  `Papers.arxiv_2403_19587.tIplaPairX_gradient`.
* `Papers.arxiv_2403_19587.tIplaState`, `Papers.arxiv_2403_19587.tIplaStateTheta`,
  `Papers.arxiv_2403_19587.tIplaStateParticle`, `Papers.arxiv_2403_19587.tIplaStatePair`,
  `Papers.arxiv_2403_19587.tIplaStateThetaCLM`,
  `Papers.arxiv_2403_19587.tIplaStateParticleCLM`,
  `Papers.arxiv_2403_19587.tIplaStatePairCLM`,
  `Papers.arxiv_2403_19587.tIplaRescale`, `Papers.arxiv_2403_19587.tIplaUnrescale`,
  `Papers.arxiv_2403_19587.norm_sq_tIplaRescale`,
  `Papers.arxiv_2403_19587.norm_sq_tIplaRescale_eq_mean_pair`.
* `Papers.arxiv_2403_19587.tIplaPairEquivFin`,
  `Papers.arxiv_2403_19587.tIplaStateEquivFin`,
  `Papers.arxiv_2403_19587.measurePreserving_tIplaPairEquivFin`,
  `Papers.arxiv_2403_19587.measurePreserving_tIplaStateEquivFin`,
  `Papers.arxiv_2403_19587.gradient_comp_linearIsometryEquiv`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 1.1 & 2.1 (lines 124–143): `tIplaPair*`, `tIplaPairTheta_gradient`,
    `tIplaPairX_gradient`.
  * Section 2.3 (`\label{essential}`, `\eqref{eq:001}`, lines 198, 866): `tIplaState*`,
    `tIplaRescale`, `tIplaUnrescale`, `norm_sq_tIplaRescale*`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2403_19587

/-! ### Part 1: Joint pair space -/

section PairSpace

variable {dθ dx : ℕ}

/-- Combine `θ` and `x` into a joint Euclidean pair in `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)`. -/
def tIplaPair (θ : EuclideanSpace ℝ (Fin dθ)) (x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ θ i) (fun j ↦ x j))

/-- Extract the parameter component `θ` from a joint Euclidean pair `v`. -/
def tIplaPairTheta (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) : EuclideanSpace ℝ (Fin dθ) :=
  WithLp.toLp 2 (fun i ↦ v (Sum.inl i))

/-- Extract the particle component `x` from a joint Euclidean pair `v`. -/
def tIplaPairX (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  WithLp.toLp 2 (fun j ↦ v (Sum.inr j))

/-- Definitional formula for `tIplaPair`. -/
theorem tIplaPair_def (θ : EuclideanSpace ℝ (Fin dθ)) (x : EuclideanSpace ℝ (Fin dx)) :
    tIplaPair θ x = WithLp.toLp 2 (Sum.elim (fun i ↦ θ i) (fun j ↦ x j)) := rfl

/-- Definitional formula for `tIplaPairTheta`. -/
theorem tIplaPairTheta_def (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta v = WithLp.toLp 2 (fun i ↦ v (Sum.inl i)) := rfl

/-- Definitional formula for `tIplaPairX`. -/
theorem tIplaPairX_def (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX v = WithLp.toLp 2 (fun j ↦ v (Sum.inr j)) := rfl

/-- Parameter-block coordinate evaluation of `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_apply_inl (θ : EuclideanSpace ℝ (Fin dθ))
    (x : EuclideanSpace ℝ (Fin dx)) (i : Fin dθ) : tIplaPair θ x (Sum.inl i) = θ i := rfl

/-- Particle-block coordinate evaluation of `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_apply_inr (θ : EuclideanSpace ℝ (Fin dθ))
    (x : EuclideanSpace ℝ (Fin dx)) (j : Fin dx) : tIplaPair θ x (Sum.inr j) = x j := rfl

/-- Coordinate evaluation of `tIplaPairTheta`. -/
@[simp, grind =] theorem tIplaPairTheta_apply (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx))
    (i : Fin dθ) : tIplaPairTheta v i = v (Sum.inl i) := rfl

/-- Coordinate evaluation of `tIplaPairX`. -/
@[simp, grind =] theorem tIplaPairX_apply (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx))
    (j : Fin dx) : tIplaPairX v j = v (Sum.inr j) := rfl

/-- Projecting the parameter block of `tIplaPair θ x` recovers `θ`. -/
@[simp, grind =] theorem tIplaPairTheta_tIplaPair (θ : EuclideanSpace ℝ (Fin dθ))
    (x : EuclideanSpace ℝ (Fin dx)) : tIplaPairTheta (tIplaPair θ x) = θ := by ext i; rfl

/-- Projecting the particle block of `tIplaPair θ x` recovers `x`. -/
@[simp, grind =] theorem tIplaPairX_tIplaPair (θ : EuclideanSpace ℝ (Fin dθ))
    (x : EuclideanSpace ℝ (Fin dx)) : tIplaPairX (tIplaPair θ x) = x := by ext j; rfl

/-- Reconstructing a joint pair from its two block projections recovers `v`. -/
@[simp, grind =] theorem tIplaPair_tIplaPairTheta_tIplaPairX
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPair (tIplaPairTheta v) (tIplaPairX v) = v := by ext p; rcases p with i | j <;> rfl

/-- Zero preservation for `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_zero : tIplaPair (0 : EuclideanSpace ℝ (Fin dθ))
    (0 : EuclideanSpace ℝ (Fin dx)) = 0 := by ext p; rcases p with i | j <;> rfl

/-- Zero preservation for `tIplaPairTheta`. -/
@[simp, grind =] theorem tIplaPairTheta_zero :
    tIplaPairTheta (0 : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) = 0 := by ext i; rfl

/-- Zero preservation for `tIplaPairX`. -/
@[simp, grind =] theorem tIplaPairX_zero :
    tIplaPairX (0 : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) = 0 := by ext j; rfl

/-- Additivity of `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_add (θ₁ θ₂ : EuclideanSpace ℝ (Fin dθ))
    (x₁ x₂ : EuclideanSpace ℝ (Fin dx)) : tIplaPair (θ₁ + θ₂) (x₁ + x₂) =
    tIplaPair θ₁ x₁ + tIplaPair θ₂ x₂ := by ext p; rcases p with i | j <;> rfl

/-- Additivity of `tIplaPairTheta`. -/
@[simp, grind =] theorem tIplaPairTheta_add (v w : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta (v + w) = tIplaPairTheta v + tIplaPairTheta w := by ext i; rfl

/-- Additivity of `tIplaPairX`. -/
@[simp, grind =] theorem tIplaPairX_add (v w : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX (v + w) = tIplaPairX v + tIplaPairX w := by ext j; rfl

/-- Subtraction preservation for `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_sub (θ₁ θ₂ : EuclideanSpace ℝ (Fin dθ))
    (x₁ x₂ : EuclideanSpace ℝ (Fin dx)) : tIplaPair (θ₁ - θ₂) (x₁ - x₂) =
    tIplaPair θ₁ x₁ - tIplaPair θ₂ x₂ := by ext p; rcases p with i | j <;> rfl

/-- Subtraction preservation for `tIplaPairTheta`. -/
@[simp, grind =] theorem tIplaPairTheta_sub (v w : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta (v - w) = tIplaPairTheta v - tIplaPairTheta w := by ext i; rfl

/-- Subtraction preservation for `tIplaPairX`. -/
@[simp, grind =] theorem tIplaPairX_sub (v w : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX (v - w) = tIplaPairX v - tIplaPairX w := by ext j; rfl

/-- Negation preservation for `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_neg (θ : EuclideanSpace ℝ (Fin dθ))
    (x : EuclideanSpace ℝ (Fin dx)) : tIplaPair (-θ) (-x) = -tIplaPair θ x := by
  ext p; rcases p with i | j <;> rfl

/-- Negation preservation for `tIplaPairTheta`. -/
@[simp, grind =] theorem tIplaPairTheta_neg (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta (-v) = -tIplaPairTheta v := by ext i; rfl

/-- Negation preservation for `tIplaPairX`. -/
@[simp, grind =] theorem tIplaPairX_neg (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX (-v) = -tIplaPairX v := by ext j; rfl

/-- Scalar homogeneity of `tIplaPair`. -/
@[simp, grind =] theorem tIplaPair_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin dθ))
    (x : EuclideanSpace ℝ (Fin dx)) : tIplaPair (c • θ) (c • x) = c • tIplaPair θ x := by
  ext p; rcases p with i | j <;> rfl

/-- Scalar homogeneity of `tIplaPairTheta`. -/
@[simp, grind =] theorem tIplaPairTheta_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta (c • v) = c • tIplaPairTheta v := by ext i; rfl

/-- Scalar homogeneity of `tIplaPairX`. -/
@[simp, grind =] theorem tIplaPairX_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX (c • v) = c • tIplaPairX v := by ext j; rfl

/-- Squared Euclidean norm decomposition for `tIplaPair θ x`. -/
theorem norm_sq_tIplaPair (θ : EuclideanSpace ℝ (Fin dθ)) (x : EuclideanSpace ℝ (Fin dx)) :
    ‖tIplaPair θ x‖ ^ 2 = ‖θ‖ ^ 2 + ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, tIplaPair_apply_inl,
    tIplaPair_apply_inr]

/-- Squared Euclidean norm decomposition for any joint pair `v`. -/
theorem norm_sq_eq_tIplaPairTheta_add_tIplaPairX (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖v‖ ^ 2 = ‖tIplaPairTheta v‖ ^ 2 + ‖tIplaPairX v‖ ^ 2 := by
  conv_lhs => rw [← tIplaPair_tIplaPairTheta_tIplaPairX v]
  exact norm_sq_tIplaPair (tIplaPairTheta v) (tIplaPairX v)

/-- Inner product decomposition for joint pairs `v, w`. -/
theorem inner_eq_tIplaPairTheta_add_tIplaPairX (v w : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ⟪v, w⟫_ℝ = ⟪tIplaPairTheta v, tIplaPairTheta w⟫_ℝ + ⟪tIplaPairX v, tIplaPairX w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, tIplaPairTheta_apply, tIplaPairX_apply]

/-- Inner product decomposition on explicit `tIplaPair` constructors. -/
theorem inner_tIplaPair (θ₁ θ₂ : EuclideanSpace ℝ (Fin dθ)) (x₁ x₂ : EuclideanSpace ℝ (Fin dx)) :
    ⟪tIplaPair θ₁ x₁, tIplaPair θ₂ x₂⟫_ℝ = ⟪θ₁, θ₂⟫_ℝ + ⟪x₁, x₂⟫_ℝ := by
  rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
    tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair]

variable (dθ dx) in
/-- Parameter projection on `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)` as a continuous linear map. -/
def tIplaPairThetaCLM : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dθ) :=
  LinearMap.toContinuousLinearMap
    { toFun := tIplaPairTheta, map_add' := tIplaPairTheta_add, map_smul' := tIplaPairTheta_smul }

variable (dθ dx) in
/-- Particle projection on `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)` as a continuous linear map. -/
def tIplaPairXCLM : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
  LinearMap.toContinuousLinearMap
    { toFun := tIplaPairX, map_add' := tIplaPairX_add, map_smul' := tIplaPairX_smul }

variable (dθ dx) in
/-- Joint pair assembly `(θ, x) ↦ tIplaPair θ x` as a continuous linear map. -/
def tIplaPairCLM : EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx) →L[ℝ]
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ tIplaPair p.1 p.2,
      map_add' := fun p q ↦ tIplaPair_add p.1 q.1 p.2 q.2,
      map_smul' := fun c p ↦ tIplaPair_smul c p.1 p.2 }

/-- Evaluation of `tIplaPairThetaCLM`. -/
@[simp, grind =] theorem tIplaPairThetaCLM_apply (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairThetaCLM dθ dx v = tIplaPairTheta v := rfl

/-- Evaluation of `tIplaPairXCLM`. -/
@[simp, grind =] theorem tIplaPairXCLM_apply (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairXCLM dθ dx v = tIplaPairX v := rfl

/-- Evaluation of `tIplaPairCLM`. -/
@[simp, grind =] theorem tIplaPairCLM_apply
    (p : EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx)) :
    tIplaPairCLM dθ dx p = tIplaPair p.1 p.2 := rfl

/-- Continuity of `(θ, x) ↦ tIplaPair θ x` on the product space. -/
theorem continuous_tIplaPair_prod : Continuous (fun p :
    EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx) ↦ tIplaPair p.1 p.2) :=
  (tIplaPairCLM dθ dx).continuous

/-- Measurability of `(θ, x) ↦ tIplaPair θ x` on the product space. -/
theorem measurable_tIplaPair_prod : Measurable (fun p :
    EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx) ↦ tIplaPair p.1 p.2) :=
  continuous_tIplaPair_prod.measurable

/-- Smoothness of `(θ, x) ↦ tIplaPair θ x` on the product space. -/
theorem contDiff_tIplaPair_prod {n : WithTop ℕ∞} : ContDiff ℝ n (fun p :
    EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dx) ↦ tIplaPair p.1 p.2) :=
  (tIplaPairCLM dθ dx).contDiff

/-- Continuity of `tIplaPairTheta`. -/
theorem continuous_tIplaPairTheta : Continuous
    (tIplaPairTheta : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → EuclideanSpace ℝ (Fin dθ)) :=
  (tIplaPairThetaCLM dθ dx).continuous

/-- Measurability of `tIplaPairTheta`. -/
theorem measurable_tIplaPairTheta : Measurable
    (tIplaPairTheta : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → EuclideanSpace ℝ (Fin dθ)) :=
  continuous_tIplaPairTheta.measurable

/-- Smoothness of `tIplaPairTheta`. -/
theorem contDiff_tIplaPairTheta {n : WithTop ℕ∞} : ContDiff ℝ n
    (tIplaPairTheta : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → EuclideanSpace ℝ (Fin dθ)) :=
  (tIplaPairThetaCLM dθ dx).contDiff

/-- Continuity of `tIplaPairX`. -/
theorem continuous_tIplaPairX : Continuous
    (tIplaPairX : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → EuclideanSpace ℝ (Fin dx)) :=
  (tIplaPairXCLM dθ dx).continuous

/-- Measurability of `tIplaPairX`. -/
theorem measurable_tIplaPairX : Measurable
    (tIplaPairX : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → EuclideanSpace ℝ (Fin dx)) :=
  continuous_tIplaPairX.measurable

/-- Smoothness of `tIplaPairX`. -/
theorem contDiff_tIplaPairX {n : WithTop ℕ∞} : ContDiff ℝ n
    (tIplaPairX : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → EuclideanSpace ℝ (Fin dx)) :=
  (tIplaPairXCLM dθ dx).contDiff

/-- Continuity of `tIplaPair · x` for fixed `x`. -/
theorem continuous_tIplaPair_left (x : EuclideanSpace ℝ (Fin dx)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin dθ) ↦ tIplaPair θ x) :=
  continuous_tIplaPair_prod.comp (continuous_id.prodMk continuous_const)

/-- Measurability of `tIplaPair · x` for fixed `x`. -/
theorem measurable_tIplaPair_left (x : EuclideanSpace ℝ (Fin dx)) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin dθ) ↦ tIplaPair θ x) :=
  (continuous_tIplaPair_left x).measurable

/-- Smoothness of `tIplaPair · x` for fixed `x`. -/
theorem contDiff_tIplaPair_left {n : WithTop ℕ∞} (x : EuclideanSpace ℝ (Fin dx)) :
    ContDiff ℝ n (fun θ : EuclideanSpace ℝ (Fin dθ) ↦ tIplaPair θ x) :=
  contDiff_tIplaPair_prod.comp (contDiff_id.prodMk contDiff_const)

/-- Continuity of `tIplaPair θ ·` for fixed `θ`. -/
theorem continuous_tIplaPair_right (θ : EuclideanSpace ℝ (Fin dθ)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin dx) ↦ tIplaPair θ x) :=
  continuous_tIplaPair_prod.comp (continuous_const.prodMk continuous_id)

/-- Measurability of `tIplaPair θ ·` for fixed `θ`. -/
theorem measurable_tIplaPair_right (θ : EuclideanSpace ℝ (Fin dθ)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin dx) ↦ tIplaPair θ x) :=
  (continuous_tIplaPair_right θ).measurable

/-- Smoothness of `tIplaPair θ ·` for fixed `θ`. -/
theorem contDiff_tIplaPair_right {n : WithTop ℕ∞} (θ : EuclideanSpace ℝ (Fin dθ)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin dx) ↦ tIplaPair θ x) :=
  contDiff_tIplaPair_prod.comp (contDiff_const.prodMk contDiff_id)

/-- The parameter-block projection of the full gradient equals the partial gradient in `θ`. -/
theorem tIplaPairTheta_gradient {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    {θ : EuclideanSpace ℝ (Fin dθ)} {x : EuclideanSpace ℝ (Fin dx)}
    (hU : DifferentiableAt ℝ U (tIplaPair θ x)) :
    tIplaPairTheta (gradient U (tIplaPair θ x)) = gradient (fun θ' ↦ U (tIplaPair θ' x)) θ := by
  let L := (tIplaPairCLM dθ dx).comp (ContinuousLinearMap.inl ℝ _ _)
  have hpath : HasFDerivAt (fun θ' ↦ tIplaPair θ' x) L θ := by
    rw [show (fun θ' ↦ tIplaPair θ' x) = fun θ' ↦ L θ' + tIplaPair 0 x from
      funext fun θ' ↦ by ext p; rcases p with i | j <;> simp [L]]
    exact L.hasFDerivAt.add_const (tIplaPair 0 x)
  refine (HasGradientAt.gradient ?_).symm
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hU.hasGradientAt.hasFDerivAt.comp θ hpath).congr_fderiv ?_
  ext d; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change ⟪gradient U (tIplaPair θ x), tIplaPair d 0⟫_ℝ =
    ⟪tIplaPairTheta (gradient U (tIplaPair θ x)), d⟫_ℝ
  rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
    inner_zero_right, add_zero]

/-- The particle-block projection of the full gradient equals the partial gradient in `x`. -/
theorem tIplaPairX_gradient {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    {θ : EuclideanSpace ℝ (Fin dθ)} {x : EuclideanSpace ℝ (Fin dx)}
    (hU : DifferentiableAt ℝ U (tIplaPair θ x)) :
    tIplaPairX (gradient U (tIplaPair θ x)) = gradient (fun x' ↦ U (tIplaPair θ x')) x := by
  let R := (tIplaPairCLM dθ dx).comp (ContinuousLinearMap.inr ℝ _ _)
  have hpath : HasFDerivAt (fun x' ↦ tIplaPair θ x') R x := by
    rw [show (fun x' ↦ tIplaPair θ x') = fun x' ↦ R x' + tIplaPair θ 0 from
      funext fun x' ↦ by ext p; rcases p with i | j <;> simp [R]]
    exact R.hasFDerivAt.add_const (tIplaPair θ 0)
  refine (HasGradientAt.gradient ?_).symm
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hU.hasGradientAt.hasFDerivAt.comp x hpath).congr_fderiv ?_
  ext d; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change ⟪gradient U (tIplaPair θ x), tIplaPair 0 d⟫_ℝ =
    ⟪tIplaPairX (gradient U (tIplaPair θ x)), d⟫_ℝ
  rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
    inner_zero_right, zero_add]

end PairSpace

/-! ### Part 2: Full `N`-particle state space and rescaling -/

section ParticleStateSpace

variable {dθ dx N : ℕ}

/-- Assemble `θ` and `X i` into `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))`. -/
def tIplaState (θ : EuclideanSpace ℝ (Fin dθ)) (X : Fin N → EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) :=
  WithLp.toLp 2 (Sum.elim (fun k ↦ θ k) (fun p ↦ X p.1 p.2))

/-- Extract the parameter component from a full particle state vector `z`. -/
def tIplaStateTheta (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    EuclideanSpace ℝ (Fin dθ) := WithLp.toLp 2 (fun k ↦ z (Sum.inl k))

/-- Extract the `i`-th particle component from a full particle state vector `z`. -/
def tIplaStateParticle (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    EuclideanSpace ℝ (Fin dx) := WithLp.toLp 2 (fun j ↦ z (Sum.inr (i, j)))

/-- Extract the joint parameter-particle pair `(θ, x^i)` for particle `i` from state `z`. -/
def tIplaStatePair (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) :=
  tIplaPair (tIplaStateTheta z) (tIplaStateParticle z i)

/-- Definitional formula for `tIplaState`. -/
theorem tIplaState_def (θ : EuclideanSpace ℝ (Fin dθ)) (X : Fin N → EuclideanSpace ℝ (Fin dx)) :
    tIplaState θ X = WithLp.toLp 2 (Sum.elim (fun k ↦ θ k) (fun p ↦ X p.1 p.2)) := rfl

/-- Definitional formula for `tIplaStateTheta`. -/
theorem tIplaStateTheta_def (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta z = WithLp.toLp 2 (fun k ↦ z (Sum.inl k)) := rfl

/-- Definitional formula for `tIplaStateParticle`. -/
theorem tIplaStateParticle_def (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStateParticle z i = WithLp.toLp 2 (fun j ↦ z (Sum.inr (i, j))) := rfl

/-- Definitional formula for `tIplaStatePair`. -/
theorem tIplaStatePair_def (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStatePair z i = tIplaPair (tIplaStateTheta z) (tIplaStateParticle z i) := rfl

/-- Parameter-block coordinate evaluation of `tIplaState`. -/
@[simp, grind =] theorem tIplaState_apply_inl (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) (k : Fin dθ) :
    tIplaState θ X (Sum.inl k) = θ k := rfl

/-- Particle-block coordinate evaluation of `tIplaState`. -/
@[simp, grind =] theorem tIplaState_apply_inr (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) (i : Fin N) (j : Fin dx) :
    tIplaState θ X (Sum.inr (i, j)) = X i j := rfl

/-- Coordinate evaluation of `tIplaStateTheta`. -/
@[simp, grind =] theorem tIplaStateTheta_apply (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)))
    (k : Fin dθ) : tIplaStateTheta z k = z (Sum.inl k) := rfl

/-- Coordinate evaluation of `tIplaStateParticle`. -/
@[simp, grind =] theorem tIplaStateParticle_apply
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) (j : Fin dx) :
    tIplaStateParticle z i j = z (Sum.inr (i, j)) := rfl

/-- Projecting the parameter block of `tIplaState θ X` recovers `θ`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaState (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) : tIplaStateTheta (tIplaState θ X) = θ := by ext k; rfl

/-- Projecting particle `i` of `tIplaState θ X` recovers `X i`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaState (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) (i : Fin N) :
    tIplaStateParticle (tIplaState θ X) i = X i := by ext j; rfl

/-- Reconstructing a full state vector from its parameter and particle projections recovers `z`. -/
@[simp, grind =] theorem tIplaState_tIplaStateTheta_tIplaStateParticle
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaState (tIplaStateTheta z) (tIplaStateParticle z) = z := by
  ext p; rcases p with k | ⟨i, j⟩ <;> rfl

/-- Extracting pair `i` of `tIplaState θ X` yields `tIplaPair θ (X i)`. -/
@[simp, grind =] theorem tIplaStatePair_tIplaState (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) (i : Fin N) :
    tIplaStatePair (tIplaState θ X) i = tIplaPair θ (X i) := by simp [tIplaStatePair_def]

/-- Parameter projection of `tIplaStatePair z i` equals `tIplaStateTheta z`. -/
@[simp, grind =] theorem tIplaPairTheta_tIplaStatePair
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaPairTheta (tIplaStatePair z i) = tIplaStateTheta z := by simp [tIplaStatePair_def]

/-- Particle projection of `tIplaStatePair z i` equals `tIplaStateParticle z i`. -/
@[simp, grind =] theorem tIplaPairX_tIplaStatePair
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaPairX (tIplaStatePair z i) = tIplaStateParticle z i := by simp [tIplaStatePair_def]

/-- Zero preservation for `tIplaState`. -/
@[simp, grind =] theorem tIplaState_zero : tIplaState (0 : EuclideanSpace ℝ (Fin dθ))
    (0 : Fin N → EuclideanSpace ℝ (Fin dx)) = 0 := by ext p; rcases p with k | ⟨i, j⟩ <;> rfl

/-- Zero preservation for `tIplaStateTheta`. -/
@[simp, grind =] theorem tIplaStateTheta_zero :
    tIplaStateTheta (0 : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) = 0 := by ext k; rfl

/-- Zero preservation for `tIplaStateParticle`. -/
@[simp, grind =] theorem tIplaStateParticle_zero (i : Fin N) :
    tIplaStateParticle (0 : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) i = 0 := by ext j; rfl

/-- Zero preservation for `tIplaStatePair`. -/
@[simp, grind =] theorem tIplaStatePair_zero (i : Fin N) : tIplaStatePair
    (0 : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) i = 0 := by simp [tIplaStatePair_def]

/-- Additivity of `tIplaState`. -/
@[simp, grind =] theorem tIplaState_add (θ₁ θ₂ : EuclideanSpace ℝ (Fin dθ))
    (X₁ X₂ : Fin N → EuclideanSpace ℝ (Fin dx)) : tIplaState (θ₁ + θ₂) (X₁ + X₂) =
    tIplaState θ₁ X₁ + tIplaState θ₂ X₂ := by ext p; rcases p with k | ⟨i, j⟩ <;> rfl

/-- Additivity of `tIplaStateTheta`. -/
@[simp, grind =] theorem tIplaStateTheta_add
    (z₁ z₂ : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta (z₁ + z₂) = tIplaStateTheta z₁ + tIplaStateTheta z₂ := by ext k; rfl

/-- Additivity of `tIplaStateParticle`. -/
@[simp, grind =] theorem tIplaStateParticle_add (z₁ z₂ :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) : tIplaStateParticle (z₁ + z₂) i =
    tIplaStateParticle z₁ i + tIplaStateParticle z₂ i := by ext j; rfl

/-- Additivity of `tIplaStatePair`. -/
@[simp, grind =] theorem tIplaStatePair_add (z₁ z₂ :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) : tIplaStatePair (z₁ + z₂) i =
    tIplaStatePair z₁ i + tIplaStatePair z₂ i := by simp [tIplaStatePair_def]

/-- Subtraction preservation for `tIplaState`. -/
@[simp, grind =] theorem tIplaState_sub (θ₁ θ₂ : EuclideanSpace ℝ (Fin dθ))
    (X₁ X₂ : Fin N → EuclideanSpace ℝ (Fin dx)) : tIplaState (θ₁ - θ₂) (X₁ - X₂) =
    tIplaState θ₁ X₁ - tIplaState θ₂ X₂ := by ext p; rcases p with k | ⟨i, j⟩ <;> rfl

/-- Subtraction preservation for `tIplaStateTheta`. -/
@[simp, grind =] theorem tIplaStateTheta_sub
    (z₁ z₂ : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta (z₁ - z₂) = tIplaStateTheta z₁ - tIplaStateTheta z₂ := by ext k; rfl

/-- Subtraction preservation for `tIplaStateParticle`. -/
@[simp, grind =] theorem tIplaStateParticle_sub (z₁ z₂ :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) : tIplaStateParticle (z₁ - z₂) i =
    tIplaStateParticle z₁ i - tIplaStateParticle z₂ i := by ext j; rfl

/-- Subtraction preservation for `tIplaStatePair`. -/
@[simp, grind =] theorem tIplaStatePair_sub (z₁ z₂ :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) : tIplaStatePair (z₁ - z₂) i =
    tIplaStatePair z₁ i - tIplaStatePair z₂ i := by simp [tIplaStatePair_def]

/-- Negation preservation for `tIplaState`. -/
@[simp, grind =] theorem tIplaState_neg (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) : tIplaState (-θ) (-X) = -tIplaState θ X := by
  ext p; rcases p with k | ⟨i, j⟩ <;> rfl

/-- Negation preservation for `tIplaStateTheta`. -/
@[simp, grind =] theorem tIplaStateTheta_neg (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta (-z) = -tIplaStateTheta z := by ext k; rfl

/-- Negation preservation for `tIplaStateParticle`. -/
@[simp, grind =] theorem tIplaStateParticle_neg (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)))
    (i : Fin N) : tIplaStateParticle (-z) i = -tIplaStateParticle z i := by ext j; rfl

/-- Negation preservation for `tIplaStatePair`. -/
@[simp, grind =] theorem tIplaStatePair_neg (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)))
    (i : Fin N) : tIplaStatePair (-z) i = -tIplaStatePair z i := by simp [tIplaStatePair_def]

/-- Scalar homogeneity of `tIplaState`. -/
@[simp, grind =] theorem tIplaState_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin dθ))
    (X : Fin N → EuclideanSpace ℝ (Fin dx)) :
    tIplaState (c • θ) (c • X) = c • tIplaState θ X := by
  ext p; rcases p with k | ⟨i, j⟩ <;> rfl

/-- Scalar homogeneity of `tIplaStateTheta`. -/
@[simp, grind =] theorem tIplaStateTheta_smul (c : ℝ)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta (c • z) = c • tIplaStateTheta z := by ext k; rfl

/-- Scalar homogeneity of `tIplaStateParticle`. -/
@[simp, grind =] theorem tIplaStateParticle_smul (c : ℝ)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStateParticle (c • z) i = c • tIplaStateParticle z i := by ext j; rfl

/-- Scalar homogeneity of `tIplaStatePair`. -/
@[simp, grind =] theorem tIplaStatePair_smul (c : ℝ)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStatePair (c • z) i = c • tIplaStatePair z i := by simp [tIplaStatePair_def]

variable (dθ dx N) in
/-- Parameter projection on `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))` as a CLM. -/
def tIplaStateThetaCLM : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) →L[ℝ]
    EuclideanSpace ℝ (Fin dθ) :=
  LinearMap.toContinuousLinearMap
    { toFun := tIplaStateTheta, map_add' := tIplaStateTheta_add, map_smul' := tIplaStateTheta_smul }

variable (dθ dx N) in
/-- Particle `i` projection on `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))` as a CLM. -/
def tIplaStateParticleCLM (i : Fin N) : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) →L[ℝ]
    EuclideanSpace ℝ (Fin dx) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ tIplaStateParticle z i,
      map_add' := fun z₁ z₂ ↦ tIplaStateParticle_add z₁ z₂ i,
      map_smul' := fun c z ↦ tIplaStateParticle_smul c z i }

variable (dθ dx N) in
/-- Pair `i` extraction on `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))` as a CLM. -/
def tIplaStatePairCLM (i : Fin N) : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) →L[ℝ]
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ tIplaStatePair z i,
      map_add' := fun z₁ z₂ ↦ tIplaStatePair_add z₁ z₂ i,
      map_smul' := fun c z ↦ tIplaStatePair_smul c z i }

/-- Evaluation of `tIplaStateThetaCLM`. -/
@[simp, grind =] theorem tIplaStateThetaCLM_apply
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateThetaCLM dθ dx N z = tIplaStateTheta z := rfl

/-- Evaluation of `tIplaStateParticleCLM`. -/
@[simp, grind =] theorem tIplaStateParticleCLM_apply
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStateParticleCLM dθ dx N i z = tIplaStateParticle z i := rfl

/-- Evaluation of `tIplaStatePairCLM`. -/
@[simp, grind =] theorem tIplaStatePairCLM_apply
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStatePairCLM dθ dx N i z = tIplaStatePair z i := rfl

/-- Continuity of `tIplaStateTheta`. -/
theorem continuous_tIplaStateTheta : Continuous
    (tIplaStateTheta : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) → EuclideanSpace ℝ (Fin dθ)) :=
  (tIplaStateThetaCLM dθ dx N).continuous

/-- Measurability of `tIplaStateTheta`. -/
theorem measurable_tIplaStateTheta : Measurable
    (tIplaStateTheta : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) → EuclideanSpace ℝ (Fin dθ)) :=
  continuous_tIplaStateTheta.measurable

/-- Operator norm bound `‖tIplaStateTheta z‖ ≤ ‖z‖`. -/
theorem norm_tIplaStateTheta_le (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    ‖tIplaStateTheta z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, tIplaStateTheta_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Euclidean norm decomposition of a full state vector `z`. -/
theorem norm_sq_tIplaState_eq (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    ‖z‖ ^ 2 = ‖tIplaStateTheta z‖ ^ 2 + ∑ i : Fin N, ‖tIplaStateParticle z i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    tIplaStateTheta_apply, tIplaStateParticle_apply]

/-- Inner product decomposition of two full state vectors `z₁, z₂`. -/
theorem inner_tIplaState_eq (z₁ z₂ : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    ⟪z₁, z₂⟫_ℝ = ⟪tIplaStateTheta z₁, tIplaStateTheta z₂⟫_ℝ +
        ∑ i : Fin N, ⟪tIplaStateParticle z₁ i, tIplaStateParticle z₂ i⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    tIplaStateTheta_apply, tIplaStateParticle_apply]

omit N in
/-- Rescaling map `tIplaRescale N` sending `(θ, x^1, ..., x^N)` to
`(θ, N^{-1/2} x^1, ..., N^{-1/2} x^N)` on `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))`. -/
def tIplaRescale (N : ℕ) : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) →L[ℝ]
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s ↦ tIplaState (tIplaStateTheta s)
        (fun i ↦ (Real.sqrt N)⁻¹ • tIplaStateParticle s i),
      map_add' := fun _ _ ↦ by
        ext p; rcases p with k | ⟨i, j⟩ <;> simp [tIplaState_apply_inl, tIplaState_apply_inr],
      map_smul' := fun c s ↦ by
        ext p; rcases p with k | ⟨i, j⟩
        · simp [tIplaState_apply_inl]
        · simp only [tIplaState_apply_inr, tIplaStateParticle_smul, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }

omit N in
/-- Inverse rescaling map `tIplaUnrescale N` sending `(θ, z^1, ..., z^N)` to
`(θ, N^{1/2} z^1, ..., N^{1/2} z^N)` on `EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))`. -/
def tIplaUnrescale (N : ℕ) : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) →L[ℝ]
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ tIplaState (tIplaStateTheta z)
        (fun i ↦ Real.sqrt N • tIplaStateParticle z i),
      map_add' := fun _ _ ↦ by
        ext p; rcases p with k | ⟨i, j⟩ <;> simp [tIplaState_apply_inl, tIplaState_apply_inr],
      map_smul' := fun c z ↦ by
        ext p; rcases p with k | ⟨i, j⟩
        · simp [tIplaState_apply_inl]
        · simp only [tIplaState_apply_inr, tIplaStateParticle_smul, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }

/-- Parameter-block coordinate evaluation of `tIplaRescale N s`. -/
@[simp, grind =] theorem tIplaRescale_apply_inl
    (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (k : Fin dθ) :
    tIplaRescale N s (Sum.inl k) = s (Sum.inl k) := rfl

/-- Particle-block coordinate evaluation of `tIplaRescale N s`. -/
@[simp, grind =] theorem tIplaRescale_apply_inr
    (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) (j : Fin dx) :
    tIplaRescale N s (Sum.inr (i, j)) = (Real.sqrt N)⁻¹ * s (Sum.inr (i, j)) := rfl

/-- Parameter-block projection of `tIplaRescale N s`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaRescale
    (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta (tIplaRescale N s) = tIplaStateTheta s := by ext k; rfl

/-- Particle `i` projection of `tIplaRescale N s`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaRescale
    (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStateParticle (tIplaRescale N s) i = (Real.sqrt N)⁻¹ • tIplaStateParticle s i := by
  ext j; rfl

/-- Parameter-block coordinate evaluation of `tIplaUnrescale N z`. -/
@[simp, grind =] theorem tIplaUnrescale_apply_inl
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (k : Fin dθ) :
    tIplaUnrescale N z (Sum.inl k) = z (Sum.inl k) := rfl

/-- Particle-block coordinate evaluation of `tIplaUnrescale N z`. -/
@[simp, grind =] theorem tIplaUnrescale_apply_inr
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) (j : Fin dx) :
    tIplaUnrescale N z (Sum.inr (i, j)) = Real.sqrt N * z (Sum.inr (i, j)) := rfl

/-- Parameter-block projection of `tIplaUnrescale N z`. -/
@[simp, grind =] theorem tIplaStateTheta_tIplaUnrescale
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaStateTheta (tIplaUnrescale N z) = tIplaStateTheta z := by ext k; rfl

/-- Particle `i` projection of `tIplaUnrescale N z`. -/
@[simp, grind =] theorem tIplaStateParticle_tIplaUnrescale
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) (i : Fin N) :
    tIplaStateParticle (tIplaUnrescale N z) i = Real.sqrt N • tIplaStateParticle z i := by
  ext j; rfl

/-- `tIplaRescale N` is a left inverse to `tIplaUnrescale N` when `0 < N`. -/
@[simp, grind =] theorem tIplaRescale_tIplaUnrescale (hN : 0 < N)
    (z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaRescale N (tIplaUnrescale N z) = z := by
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  ext p; rcases p with k | ⟨i, j⟩ <;> simp [inv_mul_cancel_left₀ hsqrt]

/-- `tIplaUnrescale N` is a left inverse to `tIplaRescale N` when `0 < N`. -/
@[simp, grind =] theorem tIplaUnrescale_tIplaRescale (hN : 0 < N)
    (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    tIplaUnrescale N (tIplaRescale N s) = s := by
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  ext p; rcases p with k | ⟨i, j⟩ <;> simp [mul_inv_cancel_left₀ hsqrt]

/-- Rescaled squared norm identity in terms of parameter and particle norms. -/
theorem norm_sq_tIplaRescale (N : ℕ) (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    ‖tIplaRescale N s‖ ^ 2 =
      ‖tIplaStateTheta s‖ ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStateParticle s i‖ ^ 2 := by
  rw [norm_sq_tIplaState_eq, tIplaStateTheta_tIplaRescale]
  have hsqrt_sq : ((Real.sqrt N)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [show ∑ i : Fin N, ‖tIplaStateParticle (tIplaRescale N s) i‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStateParticle s i‖ ^ 2 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tIplaStateParticle_tIplaRescale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsqrt_sq]]

/-- Critical rescaled squared norm identity equating the rescaled norm squared to the mean squared
norm of the joint particle pairs `tIplaStatePair s i`. -/
theorem norm_sq_tIplaRescale_eq_mean_pair (hN : 0 < N)
    (s : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    ‖tIplaRescale N s‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStatePair s i‖ ^ 2 := by
  rw [norm_sq_tIplaRescale N s]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpair : ∑ i : Fin N, ‖tIplaStatePair s i‖ ^ 2 =
      (N : ℝ) * ‖tIplaStateTheta s‖ ^ 2 + ∑ i : Fin N, ‖tIplaStateParticle s i‖ ^ 2 := by
    have hpt (i : Fin N) : ‖tIplaStatePair s i‖ ^ 2 =
        ‖tIplaStateTheta s‖ ^ 2 + ‖tIplaStateParticle s i‖ ^ 2 := by
      simpa [tIplaStatePair_def] using
        norm_sq_tIplaPair (tIplaStateTheta s) (tIplaStateParticle s i)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hpair, mul_add, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

end ParticleStateSpace

/-! ### Part 3: Canonical finite-index Euclidean isometries -/

section FiniteIndexEquivalences

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)` with
`EuclideanSpace ℝ (Fin (dθ + dx))`. -/
def tIplaPairEquivFin (dθ dx : ℕ) :
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (dθ + dx)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv

/-- Canonical index bijection identifying `Fin dθ ⊕ (Fin N × Fin dx)` with
`Fin (dθ + N * dx)`. -/
def tIplaStateFinEquiv (dθ dx N : ℕ) : Fin dθ ⊕ (Fin N × Fin dx) ≃ Fin (dθ + N * dx) :=
  ((Equiv.refl (Fin dθ)).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Canonical linear isometry equivalence identifying
`EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))` with `EuclideanSpace ℝ (Fin (dθ + N * dx))`. -/
def tIplaStateEquivFin (dθ dx N : ℕ) :
    EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (dθ + N * dx)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (tIplaStateFinEquiv dθ dx N)

/-- `tIplaPairEquivFin dθ dx` preserves Lebesgue/Haar `volume`. -/
theorem measurePreserving_tIplaPairEquivFin (dθ dx : ℕ) :
    MeasurePreserving (tIplaPairEquivFin dθ dx) volume volume :=
  (tIplaPairEquivFin dθ dx).measurePreserving

/-- `tIplaStateEquivFin dθ dx N` preserves Lebesgue/Haar `volume`. -/
theorem measurePreserving_tIplaStateEquivFin (dθ dx N : ℕ) :
    MeasurePreserving (tIplaStateEquivFin dθ dx N) volume volume :=
  (tIplaStateEquivFin dθ dx N).measurePreserving

/-- `HasGradientAt` transport under a linear isometry equivalence between Hilbert spaces. -/
theorem hasGradientAt_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {f : F → ℝ} {g : F} {x : E}
    (hf : HasGradientAt f g (e x)) : HasGradientAt (fun y ↦ f (e y)) (e.symm g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.comp x e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  simpa using e.inner_map_map (e.symm g) h

/-- `gradient` transport under a linear isometry equivalence between Hilbert spaces. -/
theorem gradient_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {f : F → ℝ} {x : E} (hf : DifferentiableAt ℝ f (e x)) :
    gradient (fun y ↦ f (e y)) x = e.symm (gradient f (e x)) :=
  (hasGradientAt_comp_linearIsometryEquiv e hf.hasGradientAt).gradient

end FiniteIndexEquivalences

end Papers.arxiv_2403_19587

end
end
