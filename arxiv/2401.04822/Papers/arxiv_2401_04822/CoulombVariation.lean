module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otis Chodosh, Ian Ruohoniemi, "On
   minimizers in the liquid drop model", arXiv:2401.04822, https://arxiv.org/abs/2401.04822.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04822.SantaloEstimates

import PaperLib.Analysis.Calculus.LiquidDrop.RegularityExistence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# First Variation of the Three-Dimensional Coulomb Self-Energy

Standard Lean axioms variational calculus for the three-dimensional repulsive Coulomb self-energy
`PaperLib.LiquidDrop.coulombEnergyReal` along smooth ambient deformations `x ↦ x + t • X x` of
compact
smooth-boundary domains `Ω ⊆ ℝ³`, supplying the nonlocal first-variation input used in Section 5
(Lemma `\ref{lemm:first-var}`, lines 560–586) of O. Chodosh and I. Ruohoniemi,
*On minimizers in the liquid drop model* (`arXiv:2401.04822`):

1. **Boundary surface integrability**: for any compact smooth-boundary domain `Ω ⊆ ℝ³` and vector
   field `X : ℝ³ → ℝ³` continuous along `frontier Ω`, the weighted boundary potential
   `x ↦ newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ` is integrable with respect
   to `surfaceMeasure (interior Ω)`.
2. **First variation along ambient `C¹` deformations**: for any compact smooth-boundary domain
   `Ω ⊆ ℝ³` and `C¹` vector field `X : ℝ³ → ℝ³`, the deformed Coulomb energy
   `t ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω)` has derivative
   `∫ x, newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ`
   `∂surfaceMeasure (interior Ω)` at `t = 0`, proved without singular-integral machinery via
   compact-support cutoff, small-time Jacobian pullback onto `Ω ×ˢ Ω`, dominated differentiation
   under the double integral, and smoothed-kernel (`(‖z‖ ^ 2 + ε ^ 2) ^ (-1 / 2)`) Gauss–Green.
3. **Normal-speed, rescaled-flow, and Pohozaev–Coulomb consequences**: outward unit-normal
   extensions yielding `boundaryCoulombInteraction Ω`, differentiation of volume-rescaled
   deformations `η t • ((fun x ↦ x + t • X x) '' Ω)`, the radial Pohozaev–Coulomb boundary identity
   `∫_{∂Ω} v_Ω(x) ⟪x, ν_out(x)⟫ dσ = 5 * coulombEnergyReal Ω`, and closed-ball evaluation.

## Main declarations

* `Papers.arxiv_2401_04822.integrable_newtonianPotential_mul_inner_surfaceMeasure`
* `Papers.arxiv_2401_04822.hasDerivAt_coulombEnergyReal_deformation`,
  `Papers.arxiv_2401_04822.deriv_coulombEnergyReal_deformation`
* `Papers.arxiv_2401_04822.hasDerivAt_coulombEnergyReal_of_eq_outwardUnitNormal`,
  `Papers.arxiv_2401_04822.deriv_coulombEnergyReal_of_eq_outwardUnitNormal`,
  `Papers.arxiv_2401_04822.hasDerivAt_coulombEnergyReal_smul_deformation`
* `Papers.arxiv_2401_04822.integral_newtonianPotential_mul_inner_self`,
  `Papers.arxiv_2401_04822.integral_newtonianPotential_mul_inner_self_closedBall`

## Source correspondence

* `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`:
  - Section `\ref{sec:first-var}`, Lemma `\ref{lemm:first-var}` (lines 560–586):
    first variation of the Coulomb self-energy under smooth ambient, unit outward normal, and
    rescaled deformations (`integrable_newtonianPotential_mul_inner_surfaceMeasure`,
    `hasDerivAt_coulombEnergyReal_deformation`, `deriv_coulombEnergyReal_deformation`,
    `hasDerivAt_coulombEnergyReal_of_eq_outwardUnitNormal`,
    `deriv_coulombEnergyReal_of_eq_outwardUnitNormal`,
    `hasDerivAt_coulombEnergyReal_smul_deformation`,
    `integral_newtonianPotential_mul_inner_self`,
    `integral_newtonianPotential_mul_inner_self_closedBall`).

-/

public section

noncomputable section

namespace Papers.arxiv_2401_04822

open Bornology Filter Function MeasureTheory Metric Module PaperLib.LiquidDrop Set TauCeti
  TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Boundary Surface Integrability of Weighted Newtonian Potentials -/

section SurfaceIntegrability

/-- For any compact smooth-boundary domain `Ω ⊆ ℝ³` and ambient vector field `X : ℝ³ → ℝ³`
continuous on `frontier Ω`, `x ↦ newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ`
is integrable with respect to `surfaceMeasure (interior Ω)`. -/
theorem integrable_newtonianPotential_mul_inner_surfaceMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContinuousOn X (frontier Ω)) :
    Integrable (fun x ↦ newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure (interior Ω)) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hcont : ContinuousOn
      (fun x ↦ newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ) (frontier Ω) :=
    (continuous_newtonianPotential hfin).continuousOn.mul
      (hX.inner (hΩ.continuousOn_boundaryOutwardUnitNormal (by decide)))
  have hcpt : IsCompact (frontier Ω) :=
    hΩ.isCompact.of_isClosed_subset isClosed_frontier hΩ.frontier_subset
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
  rw [hΩ.surfaceMeasure_interior]
  have haesm : AEStronglyMeasurable
      (fun x ↦ newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ)
      (surfaceMeasure Ω) := by
    rw [surfaceMeasure_def]; exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
  refine Integrable.of_bound haesm C ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx; exact hC x hx

end SurfaceIntegrability

/-! ### 2. Three-Dimensional Jacobian Cubic Expansion and Pullback Differentiation -/

section PullbackDifferentiation

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def clmMatrix3 (A : E3 →L[ℝ] E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap

private lemma clmMatrix3_apply (A : E3 →L[ℝ] E3) (i j : Fin 3) :
    clmMatrix3 A i j =
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, A (EuclideanSpace.basisFun (Fin 3) ℝ j)⟫_ℝ := by
  simp [clmMatrix3, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private lemma abs_clmMatrix3_apply_le (A : E3 →L[ℝ] E3) (i j : Fin 3) :
    |clmMatrix3 A i j| ≤ ‖A‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [clmMatrix3_apply, ← Real.norm_eq_abs]
  calc ‖⟪b i, A (b j)⟫_ℝ‖ ≤ ‖b i‖ * ‖A (b j)‖ := norm_inner_le_norm _ _
    _ = ‖A (b j)‖ := by rw [b.orthonormal.1 i, one_mul]
    _ ≤ ‖A‖ * ‖b j‖ := A.le_opNorm (b j)
    _ = ‖A‖ := by rw [b.orthonormal.1 j, mul_one]

private def jacCoeff1 (A : E3 →L[ℝ] E3) : ℝ :=
  clmMatrix3 A 0 0 + clmMatrix3 A 1 1 + clmMatrix3 A 2 2

private def jacCoeff2 (A : E3 →L[ℝ] E3) : ℝ :=
  clmMatrix3 A 0 0 * clmMatrix3 A 1 1 - clmMatrix3 A 0 1 * clmMatrix3 A 1 0 +
  clmMatrix3 A 0 0 * clmMatrix3 A 2 2 - clmMatrix3 A 0 2 * clmMatrix3 A 2 0 +
  clmMatrix3 A 1 1 * clmMatrix3 A 2 2 - clmMatrix3 A 1 2 * clmMatrix3 A 2 1

private def jacCoeff3 (A : E3 →L[ℝ] E3) : ℝ := (clmMatrix3 A).det

private lemma det_id_add_smul_eq_cubic (A : E3 →L[ℝ] E3) (t : ℝ) :
    (ContinuousLinearMap.id ℝ E3 + t • A).det =
      1 + jacCoeff1 A * t + jacCoeff2 A * t ^ 2 + jacCoeff3 A * t ^ 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E3 + t • A).toLinearMap =
      1 + t • clmMatrix3 A := by
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, map_add, map_smul, LinearMap.toMatrix_id]; rfl
  change LinearMap.det (ContinuousLinearMap.id ℝ E3 + t • A).toLinearMap = _
  rw [← LinearMap.det_toMatrix b, hmat]
  simp only [jacCoeff1, jacCoeff2, jacCoeff3, Matrix.det_fin_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num; ring

private lemma jacCoeff1_fderiv_eq_divVec (X : E3 → E3) (x : E3) :
    jacCoeff1 (fderiv ℝ X x) = divVec X x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [divVec_eq_sum_orthonormalBasis b X x, Fin.sum_univ_three, jacCoeff1,
    clmMatrix3_apply, clmMatrix3_apply, clmMatrix3_apply]
  simp only [b, real_inner_comm]

private lemma abs_jacCoeff1_le {A : E3 →L[ℝ] E3} {K : ℝ} (hA : ‖A‖ ≤ K) :
    |jacCoeff1 A| ≤ 3 * K := by
  have h0 := (abs_clmMatrix3_apply_le A 0 0).trans hA
  have h1 := (abs_clmMatrix3_apply_le A 1 1).trans hA
  have h2 := (abs_clmMatrix3_apply_le A 2 2).trans hA
  have ht1 := abs_add_le (clmMatrix3 A 0 0 + clmMatrix3 A 1 1) (clmMatrix3 A 2 2)
  have ht2 := abs_add_le (clmMatrix3 A 0 0) (clmMatrix3 A 1 1)
  change |clmMatrix3 A 0 0 + clmMatrix3 A 1 1 + clmMatrix3 A 2 2| ≤ 3 * K; linarith

private lemma abs_mul_clmMatrix3_le {A : E3 →L[ℝ] E3} {K : ℝ} (hA : ‖A‖ ≤ K)
    (i₁ j₁ i₂ j₂ : Fin 3) : |clmMatrix3 A i₁ j₁ * clmMatrix3 A i₂ j₂| ≤ K ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ((abs_clmMatrix3_apply_le A i₁ j₁).trans hA)
    ((abs_clmMatrix3_apply_le A i₂ j₂).trans hA) (abs_nonneg _) ((norm_nonneg A).trans hA)

private lemma abs_mul3_clmMatrix3_le {A : E3 →L[ℝ] E3} {K : ℝ} (hA : ‖A‖ ≤ K)
    (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3) :
    |clmMatrix3 A i₁ j₁ * clmMatrix3 A i₂ j₂ * clmMatrix3 A i₃ j₃| ≤ K ^ 3 := by
  rw [abs_mul, show K ^ 3 = K ^ 2 * K by ring]
  exact mul_le_mul (abs_mul_clmMatrix3_le hA i₁ j₁ i₂ j₂)
    ((abs_clmMatrix3_apply_le A i₃ j₃).trans hA) (abs_nonneg _) (sq_nonneg K)

private lemma abs_jacCoeff2_le {A : E3 →L[ℝ] E3} {K : ℝ} (hA : ‖A‖ ≤ K) :
    |jacCoeff2 A| ≤ 6 * K ^ 2 := by
  have b1 := abs_mul_clmMatrix3_le hA 0 0 1 1; have b2 := abs_mul_clmMatrix3_le hA 0 1 1 0
  have b3 := abs_mul_clmMatrix3_le hA 0 0 2 2; have b4 := abs_mul_clmMatrix3_le hA 0 2 2 0
  have b5 := abs_mul_clmMatrix3_le hA 1 1 2 2; have b6 := abs_mul_clmMatrix3_le hA 1 2 2 1
  rw [jacCoeff2, abs_le]; rw [abs_le] at b1 b2 b3 b4 b5 b6; constructor <;> linarith

private lemma abs_jacCoeff3_le {A : E3 →L[ℝ] E3} {K : ℝ} (hA : ‖A‖ ≤ K) :
    |jacCoeff3 A| ≤ 6 * K ^ 3 := by
  have b1 := abs_mul3_clmMatrix3_le hA 0 0 1 1 2 2; have b2 := abs_mul3_clmMatrix3_le hA 0 0 1 2 2 1
  have b3 := abs_mul3_clmMatrix3_le hA 0 1 1 0 2 2; have b4 := abs_mul3_clmMatrix3_le hA 0 1 1 2 2 0
  have b5 := abs_mul3_clmMatrix3_le hA 0 2 1 0 2 1; have b6 := abs_mul3_clmMatrix3_le hA 0 2 1 1 2 0
  rw [jacCoeff3, Matrix.det_fin_three, abs_le]; rw [abs_le] at b1 b2 b3 b4 b5 b6
  constructor <;> linarith

private def jacDet (X : E3 → E3) (t : ℝ) (x : E3) : ℝ :=
  (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ X x).det

private def jacDetDeriv (X : E3 → E3) (t : ℝ) (x : E3) : ℝ :=
  jacCoeff1 (fderiv ℝ X x) + 2 * jacCoeff2 (fderiv ℝ X x) * t +
    3 * jacCoeff3 (fderiv ℝ X x) * t ^ 2

private lemma jacDet_zero (X : E3 → E3) (x : E3) : jacDet X 0 x = 1 := by
  rw [jacDet, det_id_add_smul_eq_cubic]; simp

private lemma jacDetDeriv_zero (X : E3 → E3) (x : E3) : jacDetDeriv X 0 x = divVec X x := by
  simp [jacDetDeriv, jacCoeff1_fderiv_eq_divVec]

private lemma hasDerivAt_jacDet (X : E3 → E3) (x : E3) (t : ℝ) :
    HasDerivAt (fun s ↦ jacDet X s x) (jacDetDeriv X t x) t := by
  have heq : (fun s ↦ jacDet X s x) = fun s ↦
      1 + jacCoeff1 (fderiv ℝ X x) * s + jacCoeff2 (fderiv ℝ X x) * s ^ 2 +
        jacCoeff3 (fderiv ℝ X x) * s ^ 3 :=
    funext fun s ↦ det_id_add_smul_eq_cubic (fderiv ℝ X x) s
  rw [heq]
  refine ((((hasDerivAt_const t (1 : ℝ)).add
    ((hasDerivAt_id t).const_mul (jacCoeff1 (fderiv ℝ X x)))).add
    ((hasDerivAt_pow 2 t).const_mul (jacCoeff2 (fderiv ℝ X x)))).add
    ((hasDerivAt_pow 3 t).const_mul (jacCoeff3 (fderiv ℝ X x)))).congr_deriv ?_
  simp only [jacDetDeriv, Nat.cast_ofNat]; ring

private lemma jacDet_bounds {X : E3 → E3} {K t : ℝ} {x : E3}
    (hfderiv : ‖fderiv ℝ X x‖ ≤ K) (ht : K * |t| ≤ 1 / 20) :
    (1 / 2 : ℝ) ≤ jacDet X t x ∧ jacDet X t x ≤ 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hfderiv
  have h1 : |jacCoeff1 (fderiv ℝ X x) * t| ≤ 3 / 20 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_jacCoeff1_le hfderiv) (abs_nonneg t)).trans (by linarith)
  have h2 : |jacCoeff2 (fderiv ℝ X x) * t ^ 2| ≤ 6 / 400 := by
    rw [abs_mul, abs_pow]
    have hsq := pow_le_pow_left₀ (mul_nonneg hK (abs_nonneg t)) ht 2
    exact (mul_le_mul_of_nonneg_right (abs_jacCoeff2_le hfderiv) (sq_nonneg _)).trans (by linarith)
  have h3 : |jacCoeff3 (fderiv ℝ X x) * t ^ 3| ≤ 6 / 8000 := by
    rw [abs_mul, abs_pow]
    have hcb := pow_le_pow_left₀ (mul_nonneg hK (abs_nonneg t)) ht 3
    exact (mul_le_mul_of_nonneg_right (abs_jacCoeff3_le hfderiv)
      (pow_nonneg (abs_nonneg t) 3)).trans (by linarith)
  rw [jacDet, det_id_add_smul_eq_cubic]; rw [abs_le] at h1 h2 h3; constructor <;> linarith

private lemma abs_jacDetDeriv_le {X : E3 → E3} {K t : ℝ} {x : E3}
    (hfderiv : ‖fderiv ℝ X x‖ ≤ K) (ht : K * |t| ≤ 1 / 20) :
    |jacDetDeriv X t x| ≤ 5 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hfderiv
  have h1 : |jacCoeff1 (fderiv ℝ X x)| ≤ 3 * K := abs_jacCoeff1_le hfderiv
  have h2 : |2 * jacCoeff2 (fderiv ℝ X x) * t| ≤ K := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_jacCoeff2_le hfderiv) (by norm_num : (0 : ℝ) ≤ 2))
      (abs_nonneg t)
    have hkt := mul_le_mul_of_nonneg_left ht (show 0 ≤ 12 * K by positivity)
    linarith
  have h3 : |3 * jacCoeff3 (fderiv ℝ X x) * t ^ 2| ≤ K := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
    have hsq := pow_le_pow_left₀ (mul_nonneg hK (abs_nonneg t)) ht 2
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_jacCoeff3_le hfderiv) (by norm_num : (0 : ℝ) ≤ 3))
      (sq_nonneg |t|)
    have hkt := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 18 * K by positivity)
    linarith
  rw [jacDetDeriv, abs_le]; rw [abs_le] at h1 h2 h3; constructor <;> linarith

private lemma continuous_jacDet {X : E3 → E3} (hX : ContDiff ℝ 1 X) (t : ℝ) :
    Continuous (jacDet X t) := by
  have hm : ∀ i j : Fin 3, Continuous fun x ↦ clmMatrix3 (fderiv ℝ X x) i j := fun i j ↦ by
    simp_rw [clmMatrix3_apply]
    exact continuous_const.inner ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have heq : jacDet X t = fun x ↦
      1 + jacCoeff1 (fderiv ℝ X x) * t + jacCoeff2 (fderiv ℝ X x) * t ^ 2 +
        jacCoeff3 (fderiv ℝ X x) * t ^ 3 :=
    funext fun x ↦ det_id_add_smul_eq_cubic (fderiv ℝ X x) t
  rw [heq]; simp only [jacCoeff1, jacCoeff2, jacCoeff3, Matrix.det_fin_three]; fun_prop

private lemma hasDerivAt_inv_norm_add_smul {u v : E3} {t : ℝ} (hpos : 0 < ‖u + t • v‖) :
    HasDerivAt (fun s : ℝ ↦ ‖u + s • v‖⁻¹) (-⟪u + t • v, v⟫_ℝ / ‖u + t • v‖ ^ 3) t := by
  have hsq_eq : (fun s : ℝ ↦ ‖u + s • v‖ ^ 2) =
      fun s : ℝ ↦ ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ * s + ‖v‖ ^ 2 * s ^ 2 := by
    ext s
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsq_deriv : HasDerivAt (fun s : ℝ ↦ ‖u + s • v‖ ^ 2) (2 * ⟪u + t • v, v⟫_ℝ) t := by
    rw [hsq_eq]
    refine (((hasDerivAt_const t (‖u‖ ^ 2)).add
      ((hasDerivAt_id t).const_mul (2 * ⟪u, v⟫_ℝ))).add
      ((hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2))).congr_deriv ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [Nat.cast_ofNat]; ring
  have hnorm_deriv : HasDerivAt (fun s : ℝ ↦ ‖u + s • v‖) (⟪u + t • v, v⟫_ℝ / ‖u + t • v‖) t := by
    have hsqrt := hsq_deriv.sqrt (pow_pos hpos 2).ne'
    have hfun : (fun s : ℝ ↦ Real.sqrt (‖u + s • v‖ ^ 2)) = fun s : ℝ ↦ ‖u + s • v‖ :=
      funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfun, Real.sqrt_sq hpos.le] at hsqrt
    exact hsqrt.congr_deriv (by field_simp [hpos.ne'])
  exact (hnorm_deriv.inv hpos.ne').congr_deriv (by ring)

private lemma ae_ne_prod_e3 : ∀ᵐ p : E3 × E3 ∂volume, p.1 ≠ p.2 := by
  rw [ae_iff]
  have hd : {p : E3 × E3 | ¬p.1 ≠ p.2} = {p : E3 × E3 | p.1 = p.2} := by ext p; simp
  rw [hd]
  change Measure.prod volume volume {p : E3 × E3 | p.1 = p.2} = 0
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have hpre : ∀ x : E3, Prod.mk x ⁻¹' {p : E3 × E3 | p.1 = p.2} = {x} := fun x ↦ by
    ext y; simp [eq_comm]
  simp [hpre]

private lemma integrableOn_inv_norm_sub_prod {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω) :
    IntegrableOn (fun p : E3 × E3 ↦ ‖p.1 - p.2‖⁻¹) (Ω ×ˢ Ω) volume := by
  have hm : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  refine ⟨(measurable_fst.sub measurable_snd).norm.inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
  have hle : (∫⁻ p in Ω ×ˢ Ω, ENNReal.ofReal ‖p.1 - p.2‖⁻¹) ≤
      ∫⁻ p in Ω ×ˢ Ω, (‖p.1 - p.2‖ₑ)⁻¹ := lintegral_mono fun p ↦ by
    rcases eq_or_ne ‖p.1 - p.2‖ 0 with h0 | hne
    · simp [h0]
    · rw [ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)), ofReal_norm]
  have hprod : (∫⁻ p in Ω ×ˢ Ω, (‖p.1 - p.2‖ₑ)⁻¹) = coulombInteraction Ω Ω := by
    change ∫⁻ p, (‖p.1 - p.2‖ₑ)⁻¹ ∂(Measure.prod volume volume).restrict (Ω ×ˢ Ω) = _
    rw [← Measure.prod_restrict, lintegral_prod (fun p : E3 × E3 ↦ (‖p.1 - p.2‖ₑ)⁻¹)
      ((measurable_fst.sub measurable_snd).eNorm.inv.aemeasurable), ← coulombInteraction_def]
  exact hle.trans_lt (hprod.trans_lt (coulombInteraction_ne_top hm hfin hm hfin).lt_top)

private lemma half_norm_sub_le_norm_deform_sub {X : E3 → E3} {K t : ℝ}
    (hLip : ∀ x y, ‖X x - X y‖ ≤ K * ‖x - y‖) (ht : K * |t| ≤ 1 / 20) (x y : E3) :
    (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖(x + t • X x) - (y + t • X y)‖ := by
  have hdiff : (x - y) - ((x + t • X x) - (y + t • X y)) = -(t • (X x - X y)) := by
    rw [smul_sub]; abel
  have hrem : ‖-(t • (X x - X y))‖ ≤ (1 / 20 : ℝ) * ‖x - y‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left (hLip x y) (abs_nonneg t)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have htri : ‖x - y‖ ≤
      ‖(x + t • X x) - (y + t • X y)‖ + ‖(x - y) - ((x + t • X x) - (y + t • X y))‖ := by
    simpa [sub_add_cancel] using
      norm_add_le ((x + t • X x) - (y + t • X y)) ((x - y) - ((x + t • X x) - (y + t • X y)))
  rw [hdiff] at htri; linarith [norm_nonneg (x - y)]

private lemma coulombEnergyReal_image_deform_eq {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    {X : E3 → E3} (hX : ContDiff ℝ 1 X) {K t : ℝ}
    (hLip : ∀ x y, ‖X x - X y‖ ≤ K * ‖x - y‖) (hfderiv : ∀ x, ‖fderiv ℝ X x‖ ≤ K)
    (ht : K * |t| ≤ 1 / 20) :
    coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω) = (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω,
      jacDet X t p.1 * jacDet X t p.2 * ‖(p.1 + t • X p.1) - (p.2 + t • X p.2)‖⁻¹ := by
  have hm : MeasurableSet Ω := hΩ.isClosed.measurableSet
  let Φ : E3 → E3 := fun x ↦ x + t • X x
  let Φ' : E3 → (E3 →L[ℝ] E3) := fun x ↦ ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ X x
  have hΦ_fd : ∀ x ∈ Ω, HasFDerivWithinAt Φ (Φ' x) Ω x := fun x _ ↦
    ((hasFDerivAt_id x).add
      (((hX.differentiable one_ne_zero x).hasFDerivAt).const_smul t)).hasFDerivWithinAt
  have hΦ_inj : InjOn Φ Ω := fun x _ y _ hxy ↦ by
    have hle := half_norm_sub_le_norm_deform_sub hLip ht x y
    rw [show (x + t • X x) - (y + t • X y) = Φ x - Φ y from rfl, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (x - y)]))
  have hJ_pos : ∀ x, 0 ≤ jacDet X t x := fun x ↦
    le_trans (by norm_num) (jacDet_bounds (hfderiv x) ht).1
  have hJ_abs : ∀ x, |(Φ' x).det| = jacDet X t x := fun x ↦ abs_of_nonneg (hJ_pos x)
  let F : E3 × E3 → ℝ := fun p ↦ jacDet X t p.1 * jacDet X t p.2 * ‖Φ p.1 - Φ p.2‖⁻¹
  have hΦ_cont : Continuous Φ := continuous_id.add (hX.continuous.const_smul t)
  have hF_meas : Measurable F :=
    (((continuous_jacDet hX t).comp continuous_fst).mul
      ((continuous_jacDet hX t).comp continuous_snd)).measurable.mul
      (((hΦ_cont.comp continuous_fst).sub (hΦ_cont.comp continuous_snd)).norm.measurable.inv)
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦
    mul_nonneg (mul_nonneg (hJ_pos p.1) (hJ_pos p.2)) (inv_nonneg.mpr (norm_nonneg _))
  have hF_int : IntegrableOn F (Ω ×ˢ Ω) volume := by
    refine ((integrableOn_inv_norm_sub_prod hΩ).const_mul 8).mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ae_ne_prod_e3] with p hp
    have hp_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hinv_le : ‖Φ p.1 - Φ p.2‖⁻¹ ≤ 2 * ‖p.1 - p.2‖⁻¹ := by
      have h1 := inv_anti₀ (mul_pos (by norm_num) hp_pos)
        (half_norm_sub_le_norm_deform_sub hLip ht p.1 p.2)
      rwa [mul_inv, inv_div, div_one] at h1
    rw [Real.norm_of_nonneg (hF_nn p)]
    exact (mul_le_mul (mul_le_mul (jacDet_bounds (hfderiv p.1) ht).2
      (jacDet_bounds (hfderiv p.2) ht).2 (hJ_pos p.2) (by norm_num))
      hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)).trans_eq (by ring)
  have hpull_outer := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hΦ_fd hΦ_inj
    (fun u ↦ ∫⁻ v in Φ '' Ω, (‖u - v‖ₑ)⁻¹)
  have hpull_inner : ∀ x : E3, ∫⁻ v in Φ '' Ω, (‖Φ x - v‖ₑ)⁻¹ =
      ∫⁻ y in Ω, ENNReal.ofReal (jacDet X t y) * (‖Φ x - Φ y‖ₑ)⁻¹ := fun x ↦ by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hΦ_fd hΦ_inj
      (fun v ↦ (‖Φ x - v‖ₑ)⁻¹)]; simp_rw [hJ_abs]
  simp_rw [hpull_inner, hJ_abs] at hpull_outer
  have hm_prod : Measurable (fun p : E3 × E3 ↦
      ENNReal.ofReal (jacDet X t p.1) *
        (ENNReal.ofReal (jacDet X t p.2) * (‖Φ p.1 - Φ p.2‖ₑ)⁻¹)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_jacDet hX t).comp continuous_fst).measurable).mul
      ((ENNReal.measurable_ofReal.comp
        ((continuous_jacDet hX t).comp continuous_snd).measurable).mul
        (((hΦ_cont.comp continuous_fst).sub (hΦ_cont.comp continuous_snd)).eNorm.measurable.inv))
  have hpull_prod : ∫⁻ u in Φ '' Ω, ∫⁻ v in Φ '' Ω, (‖u - v‖ₑ)⁻¹ =
      ENNReal.ofReal (∫ p in Ω ×ˢ Ω, F p) := by
    rw [hpull_outer]
    have hpull_in : ∀ x : E3, ENNReal.ofReal (jacDet X t x) *
        (∫⁻ y in Ω, ENNReal.ofReal (jacDet X t y) * (‖Φ x - Φ y‖ₑ)⁻¹) =
        ∫⁻ y in Ω, ENNReal.ofReal (jacDet X t x) *
          (ENNReal.ofReal (jacDet X t y) * (‖Φ x - Φ y‖ₑ)⁻¹) := fun x ↦
      (lintegral_const_mul (ENNReal.ofReal (jacDet X t x))
        ((ENNReal.measurable_ofReal.comp (continuous_jacDet hX t).measurable).mul
          ((measurable_const.sub hΦ_cont.measurable).eNorm.inv))).symm
    simp_rw [hpull_in]
    rw [← lintegral_prod _ hm_prod.aemeasurable, Measure.prod_restrict,
      ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nn)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ae_ne_prod_e3] with p hp
    have hΦ_pos : 0 < ‖Φ p.1 - Φ p.2‖ :=
      lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hp)))
        (half_norm_sub_le_norm_deform_sub hLip ht p.1 p.2)
    rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hΦ_pos,
      ← ENNReal.ofReal_mul (hJ_pos p.2), ← ENNReal.ofReal_mul (hJ_pos p.1)]
    simp [F, mul_assoc]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [coulombEnergyReal_def, coulombEnergy_def, hpull_prod, hhalf,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg hF_nn))

private lemma norm_pullbackDeriv_le {X : E3 → E3} {K t : ℝ} {p : E3 × E3} (hp : p.1 ≠ p.2)
    (hLip : ∀ x y, ‖X x - X y‖ ≤ K * ‖x - y‖) (hfderiv : ∀ x, ‖fderiv ℝ X x‖ ≤ K)
    (hKt : K * |t| ≤ 1 / 20) :
    ‖(jacDetDeriv X t p.1 * jacDet X t p.2 + jacDet X t p.1 * jacDetDeriv X t p.2) *
        ‖(p.1 + t • X p.1) - (p.2 + t • X p.2)‖⁻¹ +
      jacDet X t p.1 * jacDet X t p.2 *
        (-⟪(p.1 + t • X p.1) - (p.2 + t • X p.2), X p.1 - X p.2⟫_ℝ /
          ‖(p.1 + t • X p.1) - (p.2 + t • X p.2)‖ ^ 3)‖ ≤ (56 * K) * ‖p.1 - p.2‖⁻¹ := by
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hfderiv p.1)
  have hp_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  let w : E3 := (p.1 + t • X p.1) - (p.2 + t • X p.2)
  have hw_ge := half_norm_sub_le_norm_deform_sub hLip hKt p.1 p.2
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_ge
  have hinv_le : ‖w‖⁻¹ ≤ 2 * ‖p.1 - p.2‖⁻¹ := by
    have h1 := inv_anti₀ (by positivity) hw_ge; rwa [mul_inv, inv_div, div_one] at h1
  have hJ1 := jacDet_bounds (hfderiv p.1) hKt; have hJ2 := jacDet_bounds (hfderiv p.2) hKt
  have hJ1_abs : |jacDet X t p.1| ≤ 2 :=
    (abs_of_nonneg (le_trans (by norm_num) hJ1.1)).trans_le hJ1.2
  have hJ2_abs : |jacDet X t p.2| ≤ 2 :=
    (abs_of_nonneg (le_trans (by norm_num) hJ2.1)).trans_le hJ2.2
  have hterm1 :
      |(jacDetDeriv X t p.1 * jacDet X t p.2 + jacDet X t p.1 * jacDetDeriv X t p.2) * ‖w‖⁻¹| ≤
        40 * K * ‖p.1 - p.2‖⁻¹ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hsum : |jacDetDeriv X t p.1 * jacDet X t p.2 + jacDet X t p.1 * jacDetDeriv X t p.2| ≤
        20 * K := ((abs_add_le _ _).trans_eq (by simp [abs_mul])).trans
      ((add_le_add
        (mul_le_mul (abs_jacDetDeriv_le (hfderiv p.1) hKt) hJ2_abs (abs_nonneg _) (by positivity))
        (mul_le_mul hJ1_abs (abs_jacDetDeriv_le (hfderiv p.2) hKt)
          (abs_nonneg _) (by norm_num))).trans_eq (by ring))
    exact (mul_le_mul hsum hinv_le (inv_nonneg.mpr (norm_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hker_le : |-⟪w, X p.1 - X p.2⟫_ℝ / ‖w‖ ^ 3| ≤ 4 * K * ‖p.1 - p.2‖⁻¹ := by
    rw [abs_div, abs_neg, abs_pow, abs_of_pos hw_pos, ← Real.norm_eq_abs]
    have hcs : ‖⟪w, X p.1 - X p.2⟫_ℝ‖ ≤ ‖w‖ * (K * ‖p.1 - p.2‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hLip p.1 p.2) (norm_nonneg w))
    have hsq_ge : (1 / 4 : ℝ) * ‖p.1 - p.2‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      (by ring : (1 / 4 : ℝ) * ‖p.1 - p.2‖ ^ 2 = ((1 / 2 : ℝ) * ‖p.1 - p.2‖) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) hw_ge 2)
    calc ‖⟪w, X p.1 - X p.2⟫_ℝ‖ / ‖w‖ ^ 3
        ≤ (‖w‖ * (K * ‖p.1 - p.2‖)) / ‖w‖ ^ 3 := div_le_div_of_nonneg_right hcs (by positivity)
      _ = (K * ‖p.1 - p.2‖) / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']
      _ ≤ (K * ‖p.1 - p.2‖) / ((1 / 4 : ℝ) * ‖p.1 - p.2‖ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
      _ = 4 * K * ‖p.1 - p.2‖⁻¹ := by field_simp [hp_pos.ne']
  have hterm2 :
      |jacDet X t p.1 * jacDet X t p.2 * (-⟪w, X p.1 - X p.2⟫_ℝ / ‖w‖ ^ 3)| ≤
        16 * K * ‖p.1 - p.2‖⁻¹ := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hJ1_abs hJ2_abs (abs_nonneg _) (by norm_num))
      hker_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma hasDerivAt_coulombEnergyReal_of_hasCompactSupport
    {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    {X : E3 → E3} (hX : ContDiff ℝ 1 X) (hX_supp : HasCompactSupport X) :
    HasDerivAt (fun t : ℝ ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω))
      ((1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, ((divVec X p.1 + divVec X p.2) * ‖p.1 - p.2‖⁻¹ -
        ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 3)) 0 := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hX_supp hX one_ne_zero
  let K : ℝ := L
  have hK_nn : 0 ≤ K := L.coe_nonneg
  have hLip : ∀ x y, ‖X x - X y‖ ≤ K * ‖x - y‖ := fun x y ↦ by
    simpa [K, dist_eq_norm] using hL.dist_le_mul x y
  have hfderiv : ∀ x, ‖fderiv ℝ X x‖ ≤ K := fun x ↦ norm_fderiv_le_of_lipschitz ℝ hL
  let δ : ℝ := 1 / (20 * (K + 1))
  have hδ_pos : 0 < δ := by positivity
  have ht_le : ∀ t ∈ ball (0 : ℝ) δ, K * |t| ≤ 1 / 20 := fun t ht ↦ by
    have habs : |t| < δ := by simpa [mem_ball, Real.dist_eq] using ht
    exact (mul_le_mul (by linarith : K ≤ K + 1) habs.le (abs_nonneg t)
      (by positivity)).trans_eq (by dsimp only [δ]; field_simp [show K + 1 ≠ 0 by positivity])
  let Φ : ℝ → E3 → E3 := fun t x ↦ x + t • X x
  let F : ℝ → E3 × E3 → ℝ := fun t p ↦ jacDet X t p.1 * jacDet X t p.2 * ‖Φ t p.1 - Φ t p.2‖⁻¹
  let F' : ℝ → E3 × E3 → ℝ := fun t p ↦
    (jacDetDeriv X t p.1 * jacDet X t p.2 + jacDet X t p.1 * jacDetDeriv X t p.2) *
      ‖Φ t p.1 - Φ t p.2‖⁻¹ +
    jacDet X t p.1 * jacDet X t p.2 *
      (-⟪Φ t p.1 - Φ t p.2, X p.1 - X p.2⟫_ℝ / ‖Φ t p.1 - Φ t p.2‖ ^ 3)
  have hF_meas : ∀ t : ℝ, Measurable (F t) := fun t ↦ by
    have hΦc : Continuous (Φ t) := continuous_id.add (hX.continuous.const_smul t)
    exact (((continuous_jacDet hX t).comp continuous_fst).mul
      ((continuous_jacDet hX t).comp continuous_snd)).measurable.mul
      (((hΦc.comp continuous_fst).sub (hΦc.comp continuous_snd)).norm.measurable.inv)
  have hF'0_eq : F' 0 = fun p ↦ (divVec X p.1 + divVec X p.2) * ‖p.1 - p.2‖⁻¹ -
      ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 3 := by
    ext p; simp only [F', Φ, jacDet_zero, jacDetDeriv_zero, zero_smul, add_zero]; ring
  have hF'0_meas : Measurable (F' 0) := by
    rw [hF'0_eq]; have hdiv := continuous_divVec hX
    have hsubX := (hX.continuous.comp continuous_fst).sub (hX.continuous.comp continuous_snd)
    exact ((((hdiv.comp continuous_fst).add (hdiv.comp continuous_snd)).measurable).mul
      ((continuous_fst.sub continuous_snd).norm.measurable.inv)).sub
      (((continuous_fst.sub continuous_snd).inner hsubX).measurable.div
        (((continuous_fst.sub continuous_snd).norm.pow 3).measurable))
  have hF0_int : Integrable (F 0) (volume.restrict (Ω ×ˢ Ω)) := by
    have hF0 : F 0 = fun p ↦ ‖p.1 - p.2‖⁻¹ := by ext p; simp [F, Φ, jacDet_zero]
    rw [hF0]; exact integrableOn_inv_norm_sub_prod hΩ
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ω ×ˢ Ω)) (s := ball (0 : ℝ) δ)
    (bound := fun p : E3 × E3 ↦ (56 * K) * ‖p.1 - p.2‖⁻¹) (ball_mem_nhds 0 hδ_pos)
    (Eventually.of_forall fun t ↦ (hF_meas t).aestronglyMeasurable)
    hF0_int hF'0_meas.aestronglyMeasurable ?_
    ((integrableOn_inv_norm_sub_prod hΩ).const_mul (56 * K)) ?_
  · have hderiv := hmain.2.const_mul (1 / 2 : ℝ); rw [hF'0_eq] at hderiv
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds 0 hδ_pos] with t ht
    exact coulombEnergyReal_image_deform_eq hΩ hX hLip hfderiv (ht_le t ht)
  · filter_upwards [ae_restrict_of_ae ae_ne_prod_e3] with p hp t ht
    exact norm_pullbackDeriv_le hp hLip hfderiv (ht_le t ht)
  · filter_upwards [ae_restrict_of_ae ae_ne_prod_e3] with p hp t ht
    have hKt := ht_le t ht
    have hp_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hΦ_pos : 0 < ‖(p.1 - p.2) + t • (X p.1 - X p.2)‖ := by
      rw [show (p.1 - p.2) + t • (X p.1 - X p.2) = Φ t p.1 - Φ t p.2 by simp [Φ, smul_sub]; abel]
      exact lt_of_lt_of_le (by positivity) (half_norm_sub_le_norm_deform_sub hLip hKt p.1 p.2)
    have hker : HasDerivAt (fun s ↦ ‖Φ s p.1 - Φ s p.2‖⁻¹)
        (-⟪Φ t p.1 - Φ t p.2, X p.1 - X p.2⟫_ℝ / ‖Φ t p.1 - Φ t p.2‖ ^ 3) t := by
      have hrew : ∀ s : ℝ, Φ s p.1 - Φ s p.2 = (p.1 - p.2) + s • (X p.1 - X p.2) := fun s ↦ by
        simp only [Φ, smul_sub]; abel
      simp_rw [hrew]; exact hasDerivAt_inv_norm_add_smul hΦ_pos
    exact ((hasDerivAt_jacDet X p.1 t).mul (hasDerivAt_jacDet X p.2 t)).mul hker

/-! ### 3. Smoothed-Kernel Gauss–Green Symmetrization Identity -/

private def sKernel (ε : ℝ) (z : E3) : ℝ := Real.sqrt (‖z‖ ^ 2 + ε ^ 2)
private def φKernel (ε : ℝ) (z : E3) : ℝ := (sKernel ε z)⁻¹

private lemma sKernel_pos {ε : ℝ} (hε : 0 < ε) (z : E3) : 0 < sKernel ε z :=
  Real.sqrt_pos.mpr (by positivity)

private lemma eps_le_sKernel {ε : ℝ} (hε : 0 < ε) (z : E3) : ε ≤ sKernel ε z :=
  (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖z‖)))

private lemma norm_le_sKernel (ε : ℝ) (z : E3) : ‖z‖ ≤ sKernel ε z :=
  (Real.sqrt_sq (norm_nonneg z)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))

private lemma φKernel_nonneg (ε : ℝ) (z : E3) : 0 ≤ φKernel ε z :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private lemma φKernel_le_inv_eps {ε : ℝ} (hε : 0 < ε) (z : E3) : φKernel ε z ≤ ε⁻¹ :=
  inv_anti₀ hε (eps_le_sKernel hε z)

private lemma φKernel_le_inv_norm (ε : ℝ) {z : E3} (hz : z ≠ 0) : φKernel ε z ≤ ‖z‖⁻¹ :=
  inv_anti₀ (norm_pos_iff.mpr hz) (norm_le_sKernel ε z)

private lemma continuous_sKernel_sub {α : Type*} [TopologicalSpace α]
    {f g : α → E3} (hf : Continuous f) (hg : Continuous g) (ε : ℝ) :
    Continuous fun a ↦ sKernel ε (f a - g a) :=
  (((hf.sub hg).norm.pow 2).add continuous_const).sqrt

private lemma continuous_φKernel_sub {α : Type*} [TopologicalSpace α]
    {f g : α → E3} (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun a ↦ φKernel ε (f a - g a) :=
  (continuous_sKernel_sub hf hg ε).inv₀ fun a ↦ (sKernel_pos hε (f a - g a)).ne'

private lemma contDiff_φKernel_sub {ε : ℝ} (hε : 0 < ε) (y : E3) :
    ContDiff ℝ ∞ (fun x : E3 ↦ φKernel ε (x - y)) := by
  have hrad : ContDiff ℝ ∞ (fun x : E3 ↦ ‖x - y‖ ^ 2 + ε ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact (hrad.sqrt fun x ↦ (by positivity : 0 < ‖x - y‖ ^ 2 + ε ^ 2).ne').inv
    fun x ↦ (sKernel_pos hε (x - y)).ne'

private lemma gradient_φKernel_sub {ε : ℝ} (hε : 0 < ε) (y x : E3) :
    gradient (fun w : E3 ↦ φKernel ε (w - y)) x = (-(sKernel ε (x - y) ^ 3)⁻¹) • (x - y) := by
  have h2 : HasFDerivAt (fun z : E3 ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 (x - y)) (x - y) :=
    ((hasFDerivAt_id (x - y)).norm_sq).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])
  have hsq : HasFDerivAt (fun w : E3 ↦ ‖w - y‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 (x - y)) x :=
    ((h2.comp x ((hasFDerivAt_id x).sub_const y)).add_const (ε ^ 2)).congr_fderiv (by ext v; simp)
  have hu_pos : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := by positivity
  have hs_pos : 0 < sKernel ε (x - y) := sKernel_pos hε (x - y)
  have hscalar : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹)
      (-(1 / (2 * sKernel ε (x - y) ^ 3))) (‖x - y‖ ^ 2 + ε ^ 2) :=
    ((Real.hasDerivAt_sqrt hu_pos.ne').inv hs_pos.ne').congr_deriv
      (by dsimp only [sKernel]; field_simp [hs_pos.ne'])
  have hcomp : HasFDerivAt (fun w : E3 ↦ φKernel ε (w - y))
      (InnerProductSpace.toDual ℝ E3 ((-(sKernel ε (x - y) ^ 3)⁻¹) • (x - y))) x := by
    refine (hscalar.comp_hasFDerivAt x hsq).congr_fderiv ?_
    rw [map_smul, smul_smul]; congr 1; field_simp [hs_pos.ne']
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private def smoothedBulkTerm (X : E3 → E3) (ε : ℝ) (x y : E3) : ℝ :=
  φKernel ε (x - y) * divVec X x - ⟪x - y, X x⟫_ℝ / sKernel ε (x - y) ^ 3

private lemma continuous_smoothedBulkTerm_comp {X : E3 → E3} (hX : ContDiff ℝ 1 X)
    {ε : ℝ} (hε : 0 < ε) {f g : E3 × E3 → E3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p : E3 × E3 ↦ smoothedBulkTerm X ε (f p) (g p) :=
  ((continuous_φKernel_sub hf hg hε).mul ((continuous_divVec hX).comp hf)).sub
    (((hf.sub hg).inner (hX.continuous.comp hf)).div
      ((continuous_sKernel_sub hf hg ε).pow 3)
      fun p ↦ pow_ne_zero 3 (sKernel_pos hε (f p - g p)).ne')

private lemma smoothed_gaussGreen_symmetrized {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    {X : E3 → E3} (hX : ContDiff ℝ 1 X) (hX_supp : HasCompactSupport X) {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, ((divVec X p.1 + divVec X p.2) * φKernel ε (p.1 - p.2) -
        ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel ε (p.1 - p.2) ^ 3) =
      ∫ x, (∫ y in Ω, φKernel ε (x - y)) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
  have hgg_slice : ∀ y : E3, ∫ x in Ω, smoothedBulkTerm X ε x y =
      ∫ x, φKernel ε (x - y) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) := fun y ↦ by
    let W : E3 → E3 := fun x ↦ φKernel ε (x - y) • X x
    have hW_cd : ContDiff ℝ 1 W := ((contDiff_φKernel_sub hε y).of_le (by simp)).smul hX
    have hdiv_W : ∀ x : E3, divVec W x = smoothedBulkTerm X ε x y := fun x ↦ by
      rw [divVec_smul_fun ((contDiff_φKernel_sub hε y).differentiable (by simp) x)
        (hX.differentiable one_ne_zero x), gradient_φKernel_sub hε y x, real_inner_smul_left]
      dsimp only [smoothedBulkTerm]; ring
    have hgg := gaussGreen_outward (by decide : 2 ≤ 3) hΩ isOpen_univ (subset_univ Ω)
      hW_cd.contDiffOn
    simp_rw [hdiv_W] at hgg; rw [hgg, ← hΩ.surfaceMeasure_interior]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [W, real_inner_smul_left])
  have hcpt_prod : IsCompact (Ω ×ˢ Ω) := hΩ.isCompact.prod hΩ.isCompact
  have hA1_int : IntegrableOn (fun p : E3 × E3 ↦ smoothedBulkTerm X ε p.1 p.2) (Ω ×ˢ Ω) volume :=
    (continuous_smoothedBulkTerm_comp hX hε continuous_fst
      continuous_snd).continuousOn.integrableOn_compact hcpt_prod
  have hA2_int : IntegrableOn (fun p : E3 × E3 ↦ smoothedBulkTerm X ε p.2 p.1) (Ω ×ˢ Ω) volume :=
    (continuous_smoothedBulkTerm_comp hX hε continuous_snd
      continuous_fst).continuousOn.integrableOn_compact hcpt_prod
  have hprod_eq1 : ∫ p in Ω ×ˢ Ω, smoothedBulkTerm X ε p.1 p.2 =
      ∫ y in Ω, ∫ x in Ω, smoothedBulkTerm X ε x y := by
    change ∫ p, smoothedBulkTerm X ε p.1 p.2 ∂(Measure.prod volume volume).restrict (Ω ×ˢ Ω) = _
    rw [← Measure.prod_restrict, integral_prod_symm _ (by rwa [Measure.prod_restrict])]
  have hprod_eq2 : ∫ p in Ω ×ˢ Ω, smoothedBulkTerm X ε p.2 p.1 =
      ∫ y in Ω, ∫ x in Ω, smoothedBulkTerm X ε x y := by
    change ∫ p, smoothedBulkTerm X ε p.2 p.1 ∂(Measure.prod volume volume).restrict (Ω ×ˢ Ω) = _
    rw [← Measure.prod_restrict, integral_prod _ (by rwa [Measure.prod_restrict])]
  have hsymm_pt : ∀ p : E3 × E3, smoothedBulkTerm X ε p.1 p.2 + smoothedBulkTerm X ε p.2 p.1 =
      (divVec X p.1 + divVec X p.2) * φKernel ε (p.1 - p.2) -
        ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel ε (p.1 - p.2) ^ 3 := fun p ↦ by
    have hneg : p.2 - p.1 = -(p.1 - p.2) := by abel
    simp only [smoothedBulkTerm, φKernel, sKernel, hneg, norm_neg, inner_neg_left, inner_sub_right]
    ring
  have hlhs : (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω,
      ((divVec X p.1 + divVec X p.2) * φKernel ε (p.1 - p.2) -
        ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel ε (p.1 - p.2) ^ 3) =
      ∫ y in Ω, ∫ x in Ω, smoothedBulkTerm X ε x y := by
    simp_rw [← hsymm_pt]; rw [integral_add hA1_int hA2_int, hprod_eq1, hprod_eq2]; ring
  rw [hlhs]; simp_rw [hgg_slice]
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.isBounded.measure_lt_top]⟩
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  obtain ⟨N, hN_cd, _, hN_le, hN_eq⟩ :=
    exists_smoothOutwardNormalExtension (by decide : 2 ≤ 3) hΩ.isSmoothBoundedDomain_interior
  obtain ⟨M_X, hM_X⟩ := hX_supp.exists_bound_of_continuous hX.continuous
  let B : E3 × E3 → ℝ := fun q ↦ φKernel ε (q.2 - q.1) * ⟪X q.2, N q.2⟫_ℝ
  have hB_cont : Continuous B :=
    (continuous_φKernel_sub continuous_snd continuous_fst hε).mul
      ((hX.continuous.comp continuous_snd).inner (hN_cd.continuous.comp continuous_snd))
  have hB_int : Integrable B ((volume.restrict Ω).prod (surfaceMeasure (interior Ω))) := by
    refine Integrable.of_bound hB_cont.measurable.aestronglyMeasurable (ε⁻¹ * max M_X 0)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φKernel_nonneg ε _), ← Real.norm_eq_abs]
    have hinner : ‖⟪X q.2, N q.2⟫_ℝ‖ ≤ max M_X 0 :=
      (norm_inner_le_norm _ _).trans ((mul_le_mul ((hM_X q.2).trans (le_max_left _ _))
        (hN_le q.2) (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _))
    exact mul_le_mul (φKernel_le_inv_eps hε _) hinner (norm_nonneg _) (by positivity)
  have hrhs1 : (∫ y in Ω, ∫ x, φKernel ε (x - y) *
      ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) =
      ∫ y in Ω, ∫ x, B (y, x) ∂surfaceMeasure (interior Ω) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ integral_congr_ae ?_)
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx; simp [B, hN_eq x hx]
  rw [hrhs1, ← integral_prod B hB_int, integral_prod_symm B hB_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  simp only [B, hN_eq x hx, integral_mul_const]

private lemma continuous_setIntegral_φKernel {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    {ε : ℝ} (hε : 0 < ε) : Continuous fun x : E3 ↦ ∫ y in Ω, φKernel ε (x - y) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.isBounded.measure_lt_top]⟩
  rw [continuous_iff_continuousAt]; intro x₀
  refine continuousAt_of_dominated (bound := fun _ ↦ ε⁻¹)
    (Eventually.of_forall fun x ↦
      (continuous_φKernel_sub continuous_const continuous_id hε).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (φKernel_nonneg ε (x - y))]; exact φKernel_le_inv_eps hε (x - y))
    (integrable_const ε⁻¹)
    (Eventually.of_forall fun y ↦
      (continuous_φKernel_sub continuous_id continuous_const hε).continuousAt)

private lemma tendsto_sKernel_inv_nat (z : E3) :
    Tendsto (fun k : ℕ ↦ sKernel ((k : ℝ) + 1)⁻¹ z) atTop (𝓝 ‖z‖) := by
  have hε_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp
    (tendsto_const_nhds.add (hε_lim.pow 2) :
      Tendsto (fun k : ℕ ↦ ‖z‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (‖z‖ ^ 2 + 0 ^ 2)))
  dsimp only [Function.comp_def] at hsqrt
  rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg z)] at hsqrt

private lemma tendsto_and_bounds_setIntegral_φKernel {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    (x : E3) :
    Tendsto (fun k : ℕ ↦ ∫ y in Ω, φKernel ((k : ℝ) + 1)⁻¹ (x - y)) atTop
        (𝓝 (newtonianPotential Ω x)) ∧
      ∀ k : ℕ, 0 ≤ (∫ y in Ω, φKernel ((k : ℝ) + 1)⁻¹ (x - y)) ∧
        (∫ y in Ω, φKernel ((k : ℝ) + 1)⁻¹ (x - y)) ≤ newtonianPotential Ω x := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hm : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ.isBounded.measure_lt_top]⟩
  refine ⟨?_, fun k ↦ ⟨integral_nonneg fun y ↦ φKernel_nonneg (ε k) (x - y), ?_⟩⟩
  · rw [newtonianPotential_def]
    refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ ‖x - y‖⁻¹)
      (fun k ↦ (continuous_φKernel_sub continuous_const continuous_id
        (hε_pos k)).measurable.aestronglyMeasurable)
      (integrableOn_inv_norm_sub_of_volume_ne_top hm hfin x) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hy
      rw [Real.norm_of_nonneg (φKernel_nonneg (ε k) (x - y))]
      exact φKernel_le_inv_norm (ε k) (sub_ne_zero.mpr hy.symm)
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
      exact (tendsto_sKernel_inv_nat (x - y)).inv₀ (norm_pos_iff.mpr hne).ne'
  · rw [newtonianPotential_def]
    have hint_φ : IntegrableOn (fun y : E3 ↦ φKernel (ε k) (x - y)) Ω volume :=
      Integrable.of_bound
        (continuous_φKernel_sub continuous_const continuous_id
          (hε_pos k)).measurable.aestronglyMeasurable
        (ε k)⁻¹ (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (φKernel_nonneg _ _)]; exact φKernel_le_inv_eps (hε_pos k) _)
    refine integral_mono_ae hint_φ (integrableOn_inv_norm_sub_of_volume_ne_top hm hfin x) ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with y hy
    exact φKernel_le_inv_norm (ε k) (sub_ne_zero.mpr hy.symm)

private lemma bulk_variation_eq_boundary_integral {Ω : Set E3} (hΩ : IsCompactSmoothDomain Ω)
    {X : E3 → E3} (hX : ContDiff ℝ 1 X) (hX_supp : HasCompactSupport X) :
    (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, ((divVec X p.1 + divVec X p.2) * ‖p.1 - p.2‖⁻¹ -
        ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 3) =
      ∫ x, newtonianPotential Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hm : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
    isFiniteMeasure_surfaceMeasure (by decide) hΩ.isSmoothBoundedDomain_interior
  obtain ⟨M_X, hM_X⟩ := hX_supp.exists_bound_of_continuous hX.continuous
  let C_pot : ℝ := 2 * Real.pi * ballRadiusOfVolume (volume.real Ω) ^ 2
  have hrhs_tendsto : Tendsto
      (fun k : ℕ ↦ ∫ x, (∫ y in Ω, φKernel (ε k) (x - y)) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) atTop
      (𝓝 (∫ x, newtonianPotential Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω))) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ C_pot * max M_X 0)
      (fun k ↦ ?_) (integrable_const (C_pot * max M_X 0)) (fun k ↦ ?_)
      (Eventually.of_forall fun x ↦
        (tendsto_and_bounds_setIntegral_φKernel hΩ x).1.mul tendsto_const_nhds)
    · rw [hΩ.surfaceMeasure_interior, surfaceMeasure_def]
      exact ((continuous_setIntegral_φKernel hΩ (hε_pos k)).continuousOn.mul
        (hX.continuous.continuousOn.inner (hΩ.continuousOn_boundaryOutwardUnitNormal
          (by decide)))).aestronglyMeasurable isClosed_frontier.measurableSet
    · filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
      rcases (tendsto_and_bounds_setIntegral_φKernel hΩ x).2 k with ⟨hnn, hle⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, ← Real.norm_eq_abs]
      have hpot_le := hle.trans (newtonianPotential_le_two_pi_mul_ballRadiusOfVolume_sq hm hfin x)
      have hinner_le : ‖⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ‖ ≤ max M_X 0 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_boundaryOutwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hx,
          mul_one]
        exact (hM_X x).trans (le_max_left _ _)
      exact mul_le_mul hpot_le hinner_le (norm_nonneg _) (by positivity)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hX_supp hX one_ne_zero
  let K : ℝ := L; have hK_nn : 0 ≤ K := L.coe_nonneg
  have hLip : ∀ x y, ‖X x - X y‖ ≤ K * ‖x - y‖ := fun x y ↦ by
    simpa [K, dist_eq_norm] using hL.dist_le_mul x y
  obtain ⟨M_div0, hM_div0⟩ :=
    hΩ.isCompact.exists_bound_of_continuousOn (continuous_divVec hX).continuousOn
  let M_div : ℝ := max M_div0 0; have hM_div_nn : 0 ≤ M_div := le_max_right _ _
  have hlhs_tendsto : Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω,
        ((divVec X p.1 + divVec X p.2) * φKernel (ε k) (p.1 - p.2) -
          ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel (ε k) (p.1 - p.2) ^ 3)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, ((divVec X p.1 + divVec X p.2) * ‖p.1 - p.2‖⁻¹ -
        ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / ‖p.1 - p.2‖ ^ 3))) := by
    refine (tendsto_integral_of_dominated_convergence
      (bound := fun p : E3 × E3 ↦ (2 * M_div + K) * ‖p.1 - p.2‖⁻¹) (fun k ↦ ?_)
      ((integrableOn_inv_norm_sub_prod hΩ).const_mul (2 * M_div + K))
      (fun k ↦ ?_) ?_).const_mul (1 / 2 : ℝ)
    · have hdiv_c := continuous_divVec hX
      have hcont_k : Continuous fun p : E3 × E3 ↦
          (divVec X p.1 + divVec X p.2) * φKernel (ε k) (p.1 - p.2) -
            ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel (ε k) (p.1 - p.2) ^ 3 :=
        (((hdiv_c.comp continuous_fst).add (hdiv_c.comp continuous_snd)).mul
          (continuous_φKernel_sub continuous_fst continuous_snd (hε_pos k))).sub
          (((continuous_fst.sub continuous_snd).inner
            ((hX.continuous.comp continuous_fst).sub (hX.continuous.comp continuous_snd))).div
            ((continuous_sKernel_sub continuous_fst continuous_snd (ε k)).pow 3)
            fun p ↦ pow_ne_zero 3 (sKernel_pos (hε_pos k) (p.1 - p.2)).ne')
      exact hcont_k.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hΩ.isClosed.measurableSet.prod hΩ.isClosed.measurableSet),
        ae_restrict_of_ae ae_ne_prod_e3] with p hp_mem hp_ne
      have hp_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
      have hs_ge := norm_le_sKernel (ε k) (p.1 - p.2)
      have hs_pos := sKernel_pos (hε_pos k) (p.1 - p.2)
      have hd1 : |divVec X p.1| ≤ M_div :=
        (Real.norm_eq_abs _ ▸ hM_div0 p.1 hp_mem.1).trans (le_max_left _ _)
      have hd2 : |divVec X p.2| ≤ M_div :=
        (Real.norm_eq_abs _ ▸ hM_div0 p.2 hp_mem.2).trans (le_max_left _ _)
      have ht1 : |(divVec X p.1 + divVec X p.2) * φKernel (ε k) (p.1 - p.2)| ≤
          2 * M_div * ‖p.1 - p.2‖⁻¹ := by
        rw [abs_mul, abs_of_nonneg (φKernel_nonneg _ _)]
        have hsum : |divVec X p.1 + divVec X p.2| ≤ 2 * M_div := by
          linarith [abs_add_le (divVec X p.1) (divVec X p.2)]
        exact (mul_le_mul hsum (φKernel_le_inv_norm (ε k) (sub_ne_zero.mpr hp_ne))
          (φKernel_nonneg _ _) (by positivity)).trans_eq (by ring)
      have ht2 : |⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel (ε k) (p.1 - p.2) ^ 3| ≤
          K * ‖p.1 - p.2‖⁻¹ := by
        rw [abs_div, abs_pow, abs_of_pos hs_pos, ← Real.norm_eq_abs]
        have hcs : ‖⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ‖ ≤ K * ‖p.1 - p.2‖ ^ 2 :=
          ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hLip p.1 p.2) (norm_nonneg _))).trans_eq (by ring)
        calc ‖⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ‖ / sKernel (ε k) (p.1 - p.2) ^ 3
            ≤ (K * ‖p.1 - p.2‖ ^ 2) / sKernel (ε k) (p.1 - p.2) ^ 3 :=
              div_le_div_of_nonneg_right hcs (by positivity)
          _ ≤ (K * ‖p.1 - p.2‖ ^ 2) / ‖p.1 - p.2‖ ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ hp_pos.le hs_ge 3)
          _ = K * ‖p.1 - p.2‖⁻¹ := by field_simp [hp_pos.ne']
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    · filter_upwards [ae_restrict_of_ae ae_ne_prod_e3] with p hp_ne
      have hp_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
      exact (tendsto_const_nhds.mul ((tendsto_sKernel_inv_nat (p.1 - p.2)).inv₀ hp_pos.ne')).sub
        (tendsto_const_nhds.div ((tendsto_sKernel_inv_nat (p.1 - p.2)).pow 3)
          (pow_ne_zero 3 hp_pos.ne'))
  have heq_seq : (fun k : ℕ ↦ (1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω,
        ((divVec X p.1 + divVec X p.2) * φKernel (ε k) (p.1 - p.2) -
          ⟪p.1 - p.2, X p.1 - X p.2⟫_ℝ / sKernel (ε k) (p.1 - p.2) ^ 3)) =
      fun k : ℕ ↦ ∫ x, (∫ y in Ω, φKernel (ε k) (x - y)) *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) :=
    funext fun k ↦ smoothed_gaussGreen_symmetrized hΩ hX hX_supp (hε_pos k)
  rw [heq_seq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

end PullbackDifferentiation

/-! ### 4. First Variation of `coulombEnergyReal` and Pohozaev–Coulomb Identity -/

section MainVariationTheorems

/-- **First variation of the three-dimensional Coulomb self-energy along a `C¹` deformation.**
For any compact smooth-boundary domain `Ω ⊆ ℝ³` and ambient `C¹` vector field `X : ℝ³ → ℝ³`,
the deformed Coulomb self-energy `t ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω)` has
derivative `∫ x, newtonianPotential Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ`
`∂surfaceMeasure (interior Ω)` at `t = 0`. -/
theorem hasDerivAt_coulombEnergyReal_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 1 X) :
    HasDerivAt (fun t : ℝ ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω))
      (∫ x, newtonianPotential Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) 0 := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 3))).mp
    hΩ.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hΩ_ball : Ω ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨R, 2 * R, hR_pos, by linarith⟩
  let Y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ bump x • X x
  have hY_cd : ContDiff ℝ 1 Y := (bump.contDiff (n := 1)).smul hX
  have hY_supp : HasCompactSupport Y := bump.hasCompactSupport.smul_right
  have hYX : ∀ x ∈ Ω, Y x = X x := fun x hx ↦ by
    simp [Y, bump.one_of_mem_closedBall (ball_subset_closedBall (hΩ_ball hx))]
  have himg : ∀ t : ℝ, ((fun x ↦ x + t • X x) '' Ω) = ((fun x ↦ x + t • Y x) '' Ω) := fun t ↦
    image_congr fun x hx ↦ by simp [hYX x hx]
  have hbdry :
      (∫ x, newtonianPotential Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) =
      ∫ x, newtonianPotential Ω x *
        ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
    rw [hYX x (hΩ.frontier_subset (hΩ.frontier_interior ▸ hx))]
  simp_rw [himg]
  rw [hbdry, ← bulk_variation_eq_boundary_integral hΩ hY_cd hY_supp]
  exact hasDerivAt_coulombEnergyReal_of_hasCompactSupport hΩ hY_cd hY_supp

/-- Derivative formula `deriv (fun t ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0` for any
compact smooth-boundary domain `Ω ⊆ ℝ³` and ambient `C¹` vector field `X : ℝ³ → ℝ³`. -/
theorem deriv_coulombEnergyReal_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 1 X) :
    deriv (fun t : ℝ ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0 =
      ∫ x, newtonianPotential Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) :=
  (hasDerivAt_coulombEnergyReal_deformation hΩ hX).deriv

/-- **First variation of `coulombEnergyReal` along a unit outward-normal extension**: if `X` is a
`C¹` vector field agreeing with `boundaryOutwardUnitNormal Ω` on `frontier Ω`, then the derivative
of `t ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω)` at `t = 0` equals
`boundaryCoulombInteraction Ω = ∫_{∂Ω} v_Ω dσ`. -/
theorem hasDerivAt_coulombEnergyReal_of_eq_outwardUnitNormal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 1 X)
    (hX_bdry : ∀ x ∈ frontier Ω, X x = boundaryOutwardUnitNormal Ω x) :
    HasDerivAt (fun t : ℝ ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω))
      (boundaryCoulombInteraction Ω) 0 := by
  refine (hasDerivAt_coulombEnergyReal_deformation hΩ hX).congr_deriv ?_
  rw [boundaryCoulombInteraction_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with x hx
  rw [hX_bdry x (hΩ.frontier_interior ▸ hx), real_inner_self_eq_norm_sq,
    norm_boundaryOutwardUnitNormal (by decide) hΩ.isSmoothBoundedDomain_interior hx,
    one_pow, mul_one]

/-- Derivative form of `hasDerivAt_coulombEnergyReal_of_eq_outwardUnitNormal`. -/
theorem deriv_coulombEnergyReal_of_eq_outwardUnitNormal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 1 X)
    (hX_bdry : ∀ x ∈ frontier Ω, X x = boundaryOutwardUnitNormal Ω x) :
    deriv (fun t : ℝ ↦ coulombEnergyReal ((fun x ↦ x + t • X x) '' Ω)) 0 =
      boundaryCoulombInteraction Ω :=
  (hasDerivAt_coulombEnergyReal_of_eq_outwardUnitNormal hΩ hX hX_bdry).deriv

/-- **First variation of `coulombEnergyReal` under a rescaled ambient deformation**
`t ↦ η t • ((fun x ↦ x + t • X x) '' Ω)` with `η 0 = 1` and `HasDerivAt η η' 0`. -/
theorem hasDerivAt_coulombEnergyReal_smul_deformation
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hX : ContDiff ℝ 1 X)
    {η : ℝ → ℝ} {η' : ℝ} (hη0 : η 0 = 1) (hη : HasDerivAt η η' 0) :
    HasDerivAt (fun t : ℝ ↦ coulombEnergyReal (η t • ((fun x ↦ x + t • X x) '' Ω)))
      (5 * η' * coulombEnergyReal Ω + ∫ x, newtonianPotential Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω)) 0 := by
  have hη_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < η t :=
    hη.continuousAt.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < η 0))
  have hd_deform := hasDerivAt_coulombEnergyReal_deformation hΩ hX
  have hd_pow : HasDerivAt (fun t : ℝ ↦ η t ^ 5) (5 * η') 0 := by
    convert hη.pow 5 using 1; rw [hη0]; ring
  have hd_prod := hd_pow.mul hd_deform
  have h0_img : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x + (0 : ℝ) • X x) '' Ω) = Ω := by simp
  rw [h0_img, hη0, one_pow, one_mul] at hd_prod
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [hη_pos] with t ht
  have hscale := coulombEnergyReal_smul (E := EuclideanSpace ℝ (Fin 3)) ht
    ((fun x ↦ x + t • X x) '' Ω)
  rwa [finrank_euclideanSpace_fin] at hscale

/-- **Pohozaev–Coulomb radial dilation boundary identity**: for any compact smooth-boundary domain
`Ω ⊆ ℝ³`, integrating `newtonianPotential Ω x * ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ` over
`surfaceMeasure (interior Ω)` yields `5 * coulombEnergyReal Ω`. -/
theorem integral_newtonianPotential_mul_inner_self
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsCompactSmoothDomain Ω) :
    ∫ x, newtonianPotential Ω x *
        ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure (interior Ω) =
      5 * coulombEnergyReal Ω := by
  have hd1 := hasDerivAt_coulombEnergyReal_deformation hΩ contDiff_id
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ coulombEnergyReal ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x + t • x) '' Ω))
      (5 * coulombEnergyReal Ω) 0 := by
    let α : ℝ → ℝ := fun t ↦ 1 + t
    have hα : HasDerivAt α 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hpoly : HasDerivAt (fun t : ℝ ↦ α t ^ 5 * coulombEnergyReal Ω)
        (5 * coulombEnergyReal Ω) 0 := by
      refine (hα.pow 5 |>.mul_const (coulombEnergyReal Ω)).congr_deriv ?_; simp [α]
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have ht_pos : 0 < 1 + t := by rw [mem_Ioi] at ht; linarith
    have himg : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x + t • x) '' Ω) = (1 + t) • Ω := by
      ext y; simp only [mem_image, mem_smul_set]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_smul, one_smul]⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_smul, one_smul]⟩⟩
    rw [himg]
    have hscale := coulombEnergyReal_smul (E := EuclideanSpace ℝ (Fin 3)) ht_pos Ω
    rwa [finrank_euclideanSpace_fin] at hscale
  exact hd1.unique hd2

/-- **Closed-ball evaluation of the Pohozaev–Coulomb boundary integral**: for any `c ∈ ℝ³` and
`R > 0`, `∫_{∂B(c, R)} v_{B(c, R)}(x) ⟪x, ν_out(x)⟫ dσ = 16 * π ^ 2 / 3 * R ^ 5`. -/
theorem integral_newtonianPotential_mul_inner_self_closedBall
    (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    ∫ x, newtonianPotential (closedBall c R) x *
        ⟪x, boundaryOutwardUnitNormal (closedBall c R) x⟫_ℝ
        ∂surfaceMeasure (interior (closedBall c R)) =
      16 * Real.pi ^ 2 / 3 * R ^ 5 := by
  rw [integral_newtonianPotential_mul_inner_self (isCompactSmoothDomain_closedBall c hR),
    coulombEnergyReal_closedBall c hR.le]; ring

end MainVariationTheorems

end Papers.arxiv_2401_04822
