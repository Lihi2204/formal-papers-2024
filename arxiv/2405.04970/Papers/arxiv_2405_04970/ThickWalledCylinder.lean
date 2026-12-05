module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2405_04970.PlaneStrainElasticity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Thick-Walled Cylinder Benchmarks and Hill Elasto-Plasticity

Formalization of Sections 4–4.2 of Strniša, Jančič, and Kosec (`arXiv:2405.04970v1`):

1. **Quarter-cylinder benchmark domain and polar kinematics**: radii $a = 100\text{ mm}$,
   $b = 200\text{ mm}$, load pressures, `quarterAnnulusDomain`, boundary walls, polar orthonormal
   frame (`radialUnitVec2D`, `tangentialUnitVec2D`), and outward unit normals.
2. **Closed-form Lamé linear-elastic solution**: 1D equilibrium, $C^2$ regularity away from $0$,
   exact 2D Cartesian Navier–Cauchy PDE (`navierCauchyOp_lameElasticDisp2D`), principal
   eigenvectors of `planeStrainStress3D`, traction and roller boundary conditions, and strict von
   Mises admissibility at $p = 0.05\text{ GPa}$ (`lameElastic_benchmark_admissible`).
3. **Perfectly-plastic cylinder**: verbatim printed formulas (`printedTresca*`), three source
   errata counterexamples, and the repaired Hill solution (`hill*`) with 1D equilibrium, $C^0$
   interface continuity at $r = c$, boundary conditions, Tresca–von Mises algebraic gap, unique
   front solvability (`existsUnique_hillPressure_eq`), and rational enclosures for the limit load
   and benchmark table values.

## Main declarations

- `cylinderInnerRadius`, `cylinderOuterRadius`, `elasticBenchmarkPressure`,
  `perfectPlasticBenchmarkPressure`, `linearHardeningBenchmarkPressure`, `benchmarkSegmentCount`.
- `quarterAnnulusDomain`, `quarterAnnulusInnerWall`, `quarterAnnulusOuterWall`,
  `quarterAnnulusLeftWall`, `quarterAnnulusBottomWall`, `radialUnitVec2D`, `tangentialUnitVec2D`.
- `lameElasticSigmaR`, `lameElasticSigmaTheta`, `lameElasticSigmaZ`, `lameElasticDispR`,
  `lameElasticDisp2D`, `navierCauchyOp_lameElasticDisp2D`, `lameElastic_benchmark_admissible`.
- `printedTrescaSigmaR`, `printedTrescaSigmaTheta`, `printedTrescaSigmaZ`, `printedTrescaDispR`,
  `printedTrescaPressure`, `printedTrescaPressure_no_root_on_benchmark`,
  `printedTrescaSigmaR_eq_two_mul_hillSigmaR`, `printedTrescaDispR_eq_two_mul_hillDispR`,
  `printedTrescaSigma_diff_at_interface`, `printedTrescaSigma_not_equilibrium`,
  `printedTrescaSigmaZ_discontinuous_at_interface`.
- `hillSigmaR`, `hillSigmaTheta`, `hillSigmaZ`, `hillDispR`, `hillPressure`,
  `hillInitYieldPressure`, `hillLimitPressure`, `hill_radial_equilibrium_plastic`,
  `hill_radial_equilibrium_elastic`, `hill_continuousAt_interface`,
  `vonMisesStress_sq_sub_sq_of_planeStrain_tresca`, `existsUnique_hillPressure_eq`,
  `hillLimitPressure_benchmark_bounds`, `hillPressure_benchmark_front_bounds`,
  `hill_benchmark_table2_bounds`.

## Source correspondence

- `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`):
  - Section 4, lines 512–535, and Section 4.2.3, lines 736, 743: `cylinderInnerRadius`,
    `cylinderOuterRadius`, benchmark pressures, `benchmarkSegmentCount`, `quarterAnnulusDomain`,
    boundary walls, and outward unit normals.
  - Section 4.1, `\label{eq: analytical l-elastic}` (lines 536–585; minor typo `e` for `E` on
    line 548): `lameElastic*`, `navierCauchyOp_lameElasticDisp2D`, traction/roller BCs, and
    `lameElastic_benchmark_admissible`.
  - Section 4.2, Footnote 2 (line 591), `\label{eq: analytical tresca}` (lines 595–622),
    `\label{eq: c determine}` (lines 624–627), and `\label{tb: res perfect}` (lines 709–731):
    `printedTresca*`, `hill*`, `existsUnique_hillPressure_eq`,
    `hillLimitPressure_benchmark_bounds`, `hillPressure_benchmark_front_bounds`, and
    `hill_benchmark_table2_bounds`.

## Formalization Notes

Three discrepancies appear in the printed Section 4.2 formulas (`arXiv:2405.04970v1`,
`paper_plasticity_2d.tex`, `\label{eq: analytical tresca}` and `\label{eq: c determine}`,
lines 595–627), whereas Table 2 (`182.89`, `0.2060`, `0.3546`, `0.2008`) matches Hill's solution:

1. **Extra factor of $2$ in stresses, displacement, and pressure**: `\label{eq: analytical tresca}`
   (lines 601–603, 612–614, 620) and `\label{eq: c determine}` (line 626) write $2\sigma_y/\sqrt{3}$
   in place of $\sigma_y/\sqrt{3}$, doubling $\sigma_r$, $\sigma_\theta$, elastic $\sigma_z$,
   $u_r$, and $p(c)$ (`printedTrescaSigmaR_eq_two_mul_hillSigmaR`,
   `printedTrescaDispR_eq_two_mul_hillDispR`, `printedTrescaSigma_diff_at_interface`). As
   verified by `printedTrescaPressure_no_root_on_benchmark`, at $a = 100$, $b = 200$, and
   $\sigma_y = 0.24\text{ GPa}$, `printedTrescaPressure` exceeds $0.19\text{ GPa}$ on all of
   $[100, 200]$ (and exceeds $0.38\text{ GPa}$ at $c = 200$).
2. **Sign of $\ln(c^2/r^2)$ in plastic-zone $\sigma_\theta$**: `\label{eq: analytical tresca}`
   (line 613) prints $+\ln(c^2/r^2)$ instead of $-\ln(c^2/r^2)$. As verified by
   `printedTrescaSigma_not_equilibrium`, this violates 1D radial equilibrium on $(a, c)$ by
   $-(4\sigma_y / \sqrt{3})\ln(c^2/r^2) < 0$.
3. **Extraneous $c^2$ factor in plastic-zone $\sigma_z$**: `\label{eq: analytical tresca}`
   (line 614) includes an extra factor $c^2$ in plastic $\sigma_z$. As verified by
   `printedTrescaSigmaZ_discontinuous_at_interface`, this creates a jump discontinuity at $r = c$
   for every $c \in (100, 200)$, whereas `hillSigmaZ` is continuous at $r = c$.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2405_04970
open Filter InnerProductSpace Laplacian Matrix Metric Set PaperLib.Analysis.PDE Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### 1. Quarter-Cylinder Benchmark Domain and Polar Kinematics -/

section BenchmarkDomain

/-- Inner radius $a = 100\text{ mm}$. -/
def cylinderInnerRadius : ℝ := 100
/-- Outer radius $b = 200\text{ mm}$. -/
def cylinderOuterRadius : ℝ := 200
/-- Internal pressure $p = 0.05\text{ GPa}$ (linear-elastic benchmark). -/
def elasticBenchmarkPressure : ℝ := 5 / 100
/-- Internal pressure $p = 0.19\text{ GPa}$ (perfectly-plastic benchmark). -/
def perfectPlasticBenchmarkPressure : ℝ := 19 / 100
/-- Internal pressure $p = 0.175\text{ GPa}$ (linear isotropic hardening benchmark). -/
def linearHardeningBenchmarkPressure : ℝ := 175 / 1000
/-- Number of equal angular segments $N_{\mathrm{seg}} = 20$. -/
def benchmarkSegmentCount : ℕ := 20
theorem cylinderInnerRadius_def : cylinderInnerRadius = 100 := rfl
theorem cylinderOuterRadius_def : cylinderOuterRadius = 200 := rfl
theorem elasticBenchmarkPressure_def : elasticBenchmarkPressure = 5 / 100 := rfl
theorem perfectPlasticBenchmarkPressure_def : perfectPlasticBenchmarkPressure = 19 / 100 := rfl
theorem linearHardeningBenchmarkPressure_def :
    linearHardeningBenchmarkPressure = 175 / 1000 := rfl
theorem benchmarkSegmentCount_def : benchmarkSegmentCount = 20 := rfl
private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]; simp only [star_trivial]; ring
private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_fin_two]; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq

/-- Quarter-annulus $\Omega = \{x \in \mathbb{R}^2 \mid x_0 \ge 0,\ x_1 \ge 0,\
a^2 \le \|x\|^2 \le b^2\}$. -/
def quarterAnnulusDomain (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ a ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b ^ 2}
theorem mem_quarterAnnulusDomain_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulusDomain a b ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ a ^ 2 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ b ^ 2 := Iff.rfl
/-- Norm characterization of `quarterAnnulusDomain a b` for $a, b \ge 0$. -/
theorem mem_quarterAnnulusDomain_iff_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulusDomain a b ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
  have h1 : a ^ 2 ≤ ‖x‖ ^ 2 ↔ a ≤ ‖x‖ := by
    simpa only [abs_of_nonneg ha, abs_of_nonneg (norm_nonneg x)] using
      (sq_le_sq : a ^ 2 ≤ ‖x‖ ^ 2 ↔ |a| ≤ |‖x‖|)
  have h2 : ‖x‖ ^ 2 ≤ b ^ 2 ↔ ‖x‖ ≤ b := by
    simpa only [abs_of_nonneg (norm_nonneg x), abs_of_nonneg hb] using
      (sq_le_sq : ‖x‖ ^ 2 ≤ b ^ 2 ↔ |‖x‖| ≤ |b|)
  rw [mem_quarterAnnulusDomain_iff, h1, h2]
/-- Every point in `quarterAnnulusDomain a b` with $a > 0$ is nonzero. -/
theorem ne_zero_of_mem_quarterAnnulusDomain {a b : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ quarterAnnulusDomain a b) : x ≠ 0 := fun h0 ↦ by
  rw [mem_quarterAnnulusDomain_iff, h0, norm_zero] at hx; nlinarith [hx.2.2.1]
/-- `quarterAnnulusDomain a b` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_quarterAnnulusDomain (a b : ℝ) : IsClosed (quarterAnnulusDomain a b) := by
  rw [show quarterAnnulusDomain a b = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ {x | 0 ≤ x 1} ∩
      {x | a ^ 2 ≤ ‖x‖ ^ 2} ∩ {x | ‖x‖ ^ 2 ≤ b ^ 2} by ext x; simp [mem_quarterAnnulusDomain_iff,
      and_assoc]]
  exact (((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).inter
    (isClosed_le continuous_const (continuous_norm.pow 2))).inter
    (isClosed_le (continuous_norm.pow 2) continuous_const)
/-- The strict open quarter annulus lies inside `interior (quarterAnnulusDomain a b)`. -/
theorem openQuarterAnnulus_subset_interior {a b : ℝ} :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ a ^ 2 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < b ^ 2} ⊆
      interior (quarterAnnulusDomain a b) := by
  rw [show {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ a ^ 2 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < b ^ 2} =
      {x | 0 < x 0} ∩ {x | 0 < x 1} ∩ {x | a ^ 2 < ‖x‖ ^ 2} ∩ {x | ‖x‖ ^ 2 < b ^ 2} by
    ext x; simp [and_assoc]]
  exact interior_maximal (fun _ hx ↦ ⟨hx.1.1.1.le, hx.1.1.2.le, hx.1.2.le, hx.2.le⟩)
    ((((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).inter
      (isOpen_lt continuous_const (continuous_norm.pow 2))).inter
      (isOpen_lt (continuous_norm.pow 2) continuous_const))

/-- Inner wall $\Gamma_{\mathrm{in}} = \{x \in \Omega \mid \|x\| = a\}$. -/
def quarterAnnulusInnerWall (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ quarterAnnulusDomain a b | ‖x‖ = a}
/-- Outer wall $\Gamma_{\mathrm{out}} = \{x \in \Omega \mid \|x\| = b\}$. -/
def quarterAnnulusOuterWall (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ quarterAnnulusDomain a b | ‖x‖ = b}
/-- Left symmetry wall $\Gamma_{\mathrm{left}} = \{x \in \Omega \mid x_0 = 0\}$. -/
def quarterAnnulusLeftWall (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ quarterAnnulusDomain a b | x 0 = 0}
/-- Bottom symmetry wall $\Gamma_{\mathrm{bot}} = \{x \in \Omega \mid x_1 = 0\}$. -/
def quarterAnnulusBottomWall (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ quarterAnnulusDomain a b | x 1 = 0}
theorem mem_quarterAnnulusInnerWall_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulusInnerWall a b ↔ x ∈ quarterAnnulusDomain a b ∧ ‖x‖ = a := Iff.rfl
theorem mem_quarterAnnulusOuterWall_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulusOuterWall a b ↔ x ∈ quarterAnnulusDomain a b ∧ ‖x‖ = b := Iff.rfl
theorem mem_quarterAnnulusLeftWall_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulusLeftWall a b ↔ x ∈ quarterAnnulusDomain a b ∧ x 0 = 0 := Iff.rfl
theorem mem_quarterAnnulusBottomWall_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quarterAnnulusBottomWall a b ↔ x ∈ quarterAnnulusDomain a b ∧ x 1 = 0 := Iff.rfl

/-- Unit radial vector $\mathbf{e}_r(x) = x / \|x\|$. -/
def radialUnitVec2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := (‖x‖⁻¹) • x
/-- Unit hoop vector $\mathbf{e}_\theta(x) = (-x_1, x_0) / \|x\|$. -/
def tangentialUnitVec2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖x‖⁻¹) • !₂[-x 1, x 0]
theorem radialUnitVec2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    radialUnitVec2D x = (‖x‖⁻¹) • x := rfl
theorem tangentialUnitVec2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialUnitVec2D x = (‖x‖⁻¹) • !₂[-x 1, x 0] := rfl
/-- `radialUnitVec2D x` has unit Euclidean norm for $x \ne 0$. -/
theorem norm_radialUnitVec2D {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖radialUnitVec2D x‖ = 1 := by
  rw [radialUnitVec2D_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
    (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
/-- `tangentialUnitVec2D x` has unit Euclidean norm for $x \ne 0$. -/
theorem norm_tangentialUnitVec2D {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖tangentialUnitVec2D x‖ = 1 := by
  have hv : ‖!₂[-x 1, x 0]‖ = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), norm_sq_fin_two,
      norm_sq_fin_two]; congr 1; simp; ring
  rw [tangentialUnitVec2D_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), hv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
/-- `tangentialUnitVec2D x` is orthogonal to `x`. -/
theorem inner_self_tangentialUnitVec2D (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, tangentialUnitVec2D x⟫_ℝ = 0 := by
  rw [tangentialUnitVec2D_def, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- `radialUnitVec2D x` and `tangentialUnitVec2D x` are orthogonal. -/
theorem inner_radialUnitVec2D_tangentialUnitVec2D (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪radialUnitVec2D x, tangentialUnitVec2D x⟫_ℝ = 0 := by
  rw [radialUnitVec2D_def, real_inner_smul_left, inner_self_tangentialUnitVec2D, mul_zero]

/-- Outward unit normal on $\Gamma_{\mathrm{in}}$: $-x / \|x\|$. -/
def quarterAnnulusInnerNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -radialUnitVec2D x
/-- Outward unit normal on $\Gamma_{\mathrm{out}}$: $x / \|x\|$. -/
def quarterAnnulusOuterNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  radialUnitVec2D x
/-- Outward unit normal on $\Gamma_{\mathrm{left}}$: $(-1, 0)$. -/
def quarterAnnulusLeftNormal : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
/-- Outward unit normal on $\Gamma_{\mathrm{bot}}$: $(0, -1)$. -/
def quarterAnnulusBottomNormal : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
/-- `quarterAnnulusInnerNormal x` has unit norm for $x \ne 0$. -/
theorem norm_quarterAnnulusInnerNormal {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖quarterAnnulusInnerNormal x‖ = 1 := by
  rw [quarterAnnulusInnerNormal, norm_neg, norm_radialUnitVec2D hx]
/-- `quarterAnnulusOuterNormal x` has unit norm for $x \ne 0$. -/
theorem norm_quarterAnnulusOuterNormal {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖quarterAnnulusOuterNormal x‖ = 1 := norm_radialUnitVec2D hx
/-- `quarterAnnulusLeftNormal` has unit norm. -/
theorem norm_quarterAnnulusLeftNormal : ‖quarterAnnulusLeftNormal‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two, quarterAnnulusLeftNormal]; norm_num
/-- `quarterAnnulusBottomNormal` has unit norm. -/
theorem norm_quarterAnnulusBottomNormal : ‖quarterAnnulusBottomNormal‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fin_two, quarterAnnulusBottomNormal]; norm_num

end BenchmarkDomain

/-! ### 2. Closed-Form Lamé Linear-Elastic Solution -/

section LameElasticSolution

/-- Lamé radial stress $\sigma_r(r) = -\frac{b^2/r^2 - 1}{b^2/a^2 - 1} p$. -/
def lameElasticSigmaR (a b p r : ℝ) : ℝ := -((b ^ 2 / r ^ 2 - 1) / (b ^ 2 / a ^ 2 - 1)) * p
/-- Lamé hoop stress $\sigma_\theta(r) = \frac{b^2/r^2 + 1}{b^2/a^2 - 1} p$. -/
def lameElasticSigmaTheta (a b p r : ℝ) : ℝ := ((b ^ 2 / r ^ 2 + 1) / (b ^ 2 / a ^ 2 - 1)) * p
/-- Lamé plane-strain axial stress $\sigma_z = \frac{2\nu}{b^2/a^2 - 1} p$. -/
def lameElasticSigmaZ (a b p ν : ℝ) : ℝ := (2 * ν / (b ^ 2 / a ^ 2 - 1)) * p
/-- Lamé radial displacement $u_r(r)$. -/
def lameElasticDispR (a b p E ν r : ℝ) : ℝ :=
  (p / E) * (((1 + ν) * (1 - 2 * ν) * r + (1 + ν) * (b ^ 2 / r)) / (b ^ 2 / a ^ 2 - 1))
/-- 2D Cartesian Lamé displacement field $\mathbf{u}(x) = (u_r(\|x\|)/\|x\|)\,x$. -/
def lameElasticDisp2D (a b p E ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (lameElasticDispR a b p E ν ‖x‖ / ‖x‖) • x
theorem lameElasticSigmaR_def (a b p r : ℝ) :
    lameElasticSigmaR a b p r = -((b ^ 2 / r ^ 2 - 1) / (b ^ 2 / a ^ 2 - 1)) * p := rfl
theorem lameElasticSigmaTheta_def (a b p r : ℝ) :
    lameElasticSigmaTheta a b p r = ((b ^ 2 / r ^ 2 + 1) / (b ^ 2 / a ^ 2 - 1)) * p := rfl
theorem lameElasticSigmaZ_def (a b p ν : ℝ) :
    lameElasticSigmaZ a b p ν = (2 * ν / (b ^ 2 / a ^ 2 - 1)) * p := rfl
theorem lameElasticDispR_def (a b p E ν r : ℝ) : lameElasticDispR a b p E ν r =
    (p / E) * (((1 + ν) * (1 - 2 * ν) * r + (1 + ν) * (b ^ 2 / r)) / (b ^ 2 / a ^ 2 - 1)) := rfl
theorem lameElasticDisp2D_def (a b p E ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lameElasticDisp2D a b p E ν x = (lameElasticDispR a b p E ν ‖x‖ / ‖x‖) • x := rfl
@[simp] theorem lameElasticSigmaR_inner {a b p : ℝ} (hab : b ^ 2 / a ^ 2 - 1 ≠ 0) :
    lameElasticSigmaR a b p a = -p := by rw [lameElasticSigmaR_def, div_self hab]; ring
@[simp] theorem lameElasticSigmaR_outer {a b p : ℝ} (hb : b ≠ 0) :
    lameElasticSigmaR a b p b = 0 := by
  rw [lameElasticSigmaR_def, div_self (pow_ne_zero 2 hb), sub_self, zero_div, neg_zero, zero_mul]
/-- Plane-strain axial stress relation $\sigma_z = \nu(\sigma_r + \sigma_\theta)$. -/
theorem lameElasticSigmaZ_eq_poisson_mul_sum (a b p ν r : ℝ) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    (hr : r ≠ 0) : lameElasticSigmaZ a b p ν =
      ν * (lameElasticSigmaR a b p r + lameElasticSigmaTheta a b p r) := by
  rw [lameElasticSigmaZ_def, lameElasticSigmaR_def, lameElasticSigmaTheta_def]
  field_simp [hden, pow_ne_zero 2 hr]; ring

/-- Exact 1D axisymmetric radial equilibrium for the Lamé linear-elastic solution. -/
theorem radial_equilibrium_lameElasticSigmaR (a b p : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * deriv (lameElasticSigmaR a b p) r + lameElasticSigmaR a b p r -
      lameElasticSigmaTheta a b p r = 0 := by
  let k := p / (b ^ 2 / a ^ 2 - 1)
  have hfun : lameElasticSigmaR a b p = fun t ↦ k * (1 - b ^ 2 * (t ^ 2)⁻¹) := funext fun t ↦ by
    rw [lameElasticSigmaR_def, div_eq_mul_inv]; dsimp only [k]; ring
  have hder : HasDerivAt (fun t : ℝ ↦ k * (1 - b ^ 2 * (t ^ 2)⁻¹)) _ r :=
    ((hasDerivAt_const r 1).sub (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul
      (b ^ 2))).const_mul k
  rw [hfun, hder.deriv, lameElasticSigmaTheta_def]; dsimp only [k]
  by_cases hden : b ^ 2 / a ^ 2 - 1 = 0; · simp [hden]
  · field_simp [hr, hden]; ring
private def invNormSqMulId (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2)⁻¹ • x
private lemma lameElasticDisp2D_eq_linear_add_inv (a b p E ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lameElasticDisp2D a b p E ν x =
      (p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1))) • x +
        (p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))) • invNormSqMulId x := by
  by_cases hx : x = 0; · simp [hx, lameElasticDisp2D_def, invNormSqMulId]
  rw [lameElasticDisp2D_def, lameElasticDispR_def, invNormSqMulId, smul_smul, ← add_smul]; congr 1
  by_cases hE : E = 0; · simp [hE]
  by_cases hden : b ^ 2 / a ^ 2 - 1 = 0; · simp [hden]
  field_simp [norm_ne_zero_iff.mpr hx, hE, hden]
private lemma contDiffAt_invNormSqMulId {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ invNormSqMulId x :=
  (((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul
    contDiffAt_id)
private lemma hasFDerivAt_invNormSqMulId {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt invNormSqMulId ((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 2)) - (2 * ((‖x‖ ^ 2) ^ 2)⁻¹) • (innerSL ℝ x).smulRight x) x := by
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹)
      ((-2 * ((‖x‖ ^ 2) ^ 2)⁻¹) • innerSL ℝ x) x :=
    ((hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv (by ext v; simp [nsmul_eq_mul]; ring)
  refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv ?_; ext v i
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
private lemma laplacian_invNormSqMulId {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ invNormSqMulId x = 0 := by
  have hlog : ContDiffAt ℝ 3 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) = fun y ↦ Real.log (‖y‖ ^ 2) / 2
      from funext fun y ↦ by rw [Real.log_pow]; ring]
    exact ((Real.contDiffAt_log.2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
      (contDiff_norm_sq ℝ).contDiffAt).div_const 2
  have hg : spatialGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) =ᶠ[𝓝 x]
      invNormSqMulId := by
    filter_upwards [eventually_ne_nhds hx] with y hy; ext i
    rw [spatialGrad_apply, partialDeriv_apply, (TauCeti.hasFDerivAt_log_norm_of_ne hy).fderiv]
    simp only [invNormSqMulId, PiLp.smul_apply, smul_eq_mul, smul_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hl : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [TauCeti.laplacian_log_norm_of_ne hy, finrank_euclideanSpace_fin]; norm_num
  rw [← (laplacian_congr_nhds hg).eq_of_nhds, ← spatialGrad_laplacian hlog]
  ext i; rw [spatialGrad_apply, partialDeriv_congr_nhds i hl]; simp
private lemma partialDeriv_lameElasticDisp2D (a b p E ν : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (i j : Fin 2) :
    partialDeriv j (fun y ↦ lameElasticDisp2D a b p E ν y i) x =
      (p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1)) +
          p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1)) * (‖x‖ ^ 2)⁻¹) *
          (if i = j then 1 else 0) - 2 * (p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))) *
          ((‖x‖ ^ 2) ^ 2)⁻¹ * (x i * x j) := by
  let c₁ := p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1))
  let c₂ := p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))
  have hd_u : HasFDerivAt (lameElasticDisp2D a b p E ν)
      (c₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + c₂ • ((‖x‖ ^ 2)⁻¹ •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (2 * ((‖x‖ ^ 2) ^ 2)⁻¹) • (innerSL ℝ x).smulRight x)) x := by
    rw [show lameElasticDisp2D a b p E ν = fun y ↦ c₁ • y + c₂ • invNormSqMulId y from
      funext (lameElasticDisp2D_eq_linear_add_inv a b p E ν)]
    exact ((hasFDerivAt_id x).const_smul c₁).fun_add ((hasFDerivAt_invNormSqMulId hx).const_smul c₂)
  change partialDeriv j (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ lameElasticDisp2D a b p E ν) x = _
  rw [partialDeriv_apply, ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd_u).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, map_add, map_sub, map_smul,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.proj, EuclideanSpace.single] <;> ring
private lemma spatialDiv_lameElasticDisp2D (a b p E ν : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : spatialDiv (lameElasticDisp2D a b p E ν) x =
      2 * (p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1))) := by
  have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [spatialDiv_apply, Fin.sum_univ_two, partialDeriv_lameElasticDisp2D a b p E ν hx 0 0,
    partialDeriv_lameElasticDisp2D a b p E ν hx 1 1]; simp only [ite_true]
  field_simp [hne]; linear_combination -2 *
    (p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))) * (norm_sq_fin_two x).symm

/-- Away from the origin ($x \ne 0$), the 2D Lamé displacement field is $C^2$. -/
theorem contDiffAt_lameElasticDisp2D (a b p E ν : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (lameElasticDisp2D a b p E ν) x := by
  rw [show lameElasticDisp2D a b p E ν = fun y ↦
      (p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1))) • y +
        (p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))) • invNormSqMulId y from
    funext (lameElasticDisp2D_eq_linear_add_inv a b p E ν)]
  exact ((contDiffAt_id.const_smul _).add ((contDiffAt_invNormSqMulId hx).const_smul _)).of_le
    le_top

/-- **Exact 2D Cartesian Navier–Cauchy PDE**: $\mathcal{N}_{\lambda,\mu}(u)(x) = 0$ for $x \ne 0$.
-/
theorem navierCauchyOp_lameElasticDisp2D (lam μ a b p E ν : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    navierCauchyOp lam μ (lameElasticDisp2D a b p E ν) x = 0 := by
  let c₁ := p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1))
  let c₂ := p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))
  have hev : spatialDiv (lameElasticDisp2D a b p E ν) =ᶠ[𝓝 x] fun _ ↦ 2 * c₁ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact spatialDiv_lameElasticDisp2D a b p E ν hy
  have hgd : spatialGrad (spatialDiv (lameElasticDisp2D a b p E ν)) x = 0 := by
    ext i; rw [spatialGrad_apply, partialDeriv_congr_nhds i hev]; simp
  have hcd_inv : ContDiffAt ℝ 2 invNormSqMulId x := (contDiffAt_invNormSqMulId hx).of_le le_top
  have hcd1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₁ • y) x :=
    contDiffAt_id.const_smul c₁
  have hlap1 : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₁ • y) x = 0 := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcd1, Fin.sum_univ_two]
    have hpd (i : Fin 2) : partialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₁ • y) =
        fun _ ↦ c₁ • EuclideanSpace.single i 1 := funext fun y ↦ by
      have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c₁ • z)
          (c₁ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
        (hasFDerivAt_id y).const_smul c₁
      rw [partialDeriv_apply, hd.fderiv]; simp
    rw [hpd 0, hpd 1, partialDeriv_const, partialDeriv_const, add_zero]
  have hlap : Δ (lameElasticDisp2D a b p E ν) x = 0 := by
    rw [show lameElasticDisp2D a b p E ν = (fun y ↦ c₁ • y) + (fun y ↦ c₂ • invNormSqMulId y)
        from funext (lameElasticDisp2D_eq_linear_add_inv a b p E ν),
      hcd1.laplacian_add (hcd_inv.const_smul c₂), hlap1,
      show Δ (fun y ↦ c₂ • invNormSqMulId y) x = 0 by
        change Δ (c₂ • invNormSqMulId) x = 0
        rw [laplacian_smul c₂ hcd_inv, laplacian_invNormSqMulId hx, smul_zero], add_zero]
  rw [navierCauchyOp_def, hgd, hlap, smul_zero, smul_zero, add_zero]
/-- Divergence-free Hooke stress field for the 2D Lamé displacement away from $0$. -/
theorem divMatrix_hookeStressField_lameElasticDisp2D (lam μ a b p E ν : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    divMatrix (Elasticity.hookeStressField lam μ (lameElasticDisp2D a b p E ν)) x = 0 := by
  rw [divMatrix_hookeStressField_eq_navierCauchyOp lam μ
      (contDiffAt_lameElasticDisp2D a b p E ν hx),
    navierCauchyOp_lameElasticDisp2D lam μ a b p E ν hx]
/-- Vanishing $x$-component of the 2D Navier–Cauchy operator on `lameElasticDisp2D`. -/
theorem navierCauchy2DX_lameElasticDisp2D (lam μ a b p E ν : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    navierCauchy2DX lam μ (lameElasticDisp2D a b p E ν) x = 0 := by
  rw [← navierCauchyOp_fin_two_zero lam μ (contDiffAt_lameElasticDisp2D a b p E ν hx),
    navierCauchyOp_lameElasticDisp2D lam μ a b p E ν hx]; rfl
/-- Vanishing $y$-component of the 2D Navier–Cauchy operator on `lameElasticDisp2D`. -/
theorem navierCauchy2DY_lameElasticDisp2D (lam μ a b p E ν : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    navierCauchy2DY lam μ (lameElasticDisp2D a b p E ν) x = 0 := by
  rw [← navierCauchyOp_fin_two_one lam μ (contDiffAt_lameElasticDisp2D a b p E ν hx),
    navierCauchyOp_lameElasticDisp2D lam μ a b p E ν hx]; rfl
private lemma symmGrad_lameElasticDisp2D_apply (a b p E ν : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (i j : Fin 2) :
    symmGrad (lameElasticDisp2D a b p E ν) x i j =
      (p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1)) +
          p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1)) * (‖x‖ ^ 2)⁻¹) *
          (if i = j then 1 else 0) - 2 * (p * (1 + ν) * b ^ 2 / (E * (b ^ 2 / a ^ 2 - 1))) *
          ((‖x‖ ^ 2) ^ 2)⁻¹ * (x i * x j) := by
  rw [symmGrad_apply, partialDeriv_lameElasticDisp2D a b p E ν hx i j,
    partialDeriv_lameElasticDisp2D a b p E ν hx j i]; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma trace_symmGrad_lameElasticDisp2D (a b p E ν : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : (symmGrad (lameElasticDisp2D a b p E ν) x).trace =
      2 * (p * (1 + ν) * (1 - 2 * ν) / (E * (b ^ 2 / a ^ 2 - 1))) := by
  rw [← spatialDiv_lameElasticDisp2D a b p E ν hx, Matrix.trace, Fin.sum_univ_two,
    spatialDiv_apply, Fin.sum_univ_two]; simp only [Matrix.diag_apply, symmGrad_apply]; ring
/-- Closed-form Cartesian Hooke stress entries of `lameElasticDisp2D` away from $0$. -/
theorem hookeStressField_lameElasticDisp2D_apply {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (i j : Fin 2) :
    Elasticity.hookeStressField (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (lameElasticDisp2D a b p E ν) x i j =
      (p / (b ^ 2 / a ^ 2 - 1)) * ((1 + b ^ 2 / ‖x‖ ^ 2) * (if i = j then 1 else 0) -
        2 * (b ^ 2 / ‖x‖ ^ 4) * (x i * x j)) := by
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [Elasticity.hookeStressField_def, Elasticity.hookeStress_apply,
    Elasticity.lameFirstParam_def, Elasticity.shearModulus_def,
    symmGrad_lameElasticDisp2D_apply a b p E ν hx i j,
    trace_symmGrad_lameElasticDisp2D a b p E ν hx,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = if i = j then 1 else 0 by
      fin_cases i <;> fin_cases j <;> simp]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hE, hν1, hν2, hden, hne] <;> ring
private lemma hookeStressField_lameElasticDisp2D_mulVec {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    (Elasticity.hookeStressField (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (lameElasticDisp2D a b p E ν) x).toEuclideanLin v = (p / (b ^ 2 / a ^ 2 - 1)) •
      ((1 + b ^ 2 / ‖x‖ ^ 2) • v - (2 * (b ^ 2 / ‖x‖ ^ 4) * ⟪x, v⟫_ℝ) • x) := by
  ext i; change ((Elasticity.hookeStressField _ _ _ x).mulVec v.ofLp) i = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hookeStressField_lameElasticDisp2D_apply hE hν1 hν2 hden hx i 0,
    hookeStressField_lameElasticDisp2D_apply hE hν1 hν2 hden hx i 1,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring
private lemma planeStrainStress3D_toEuclideanLin_planeLiftCLM (lam μ : ℝ)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hv : (Elasticity.hookeStress lam μ ε).toEuclideanLin v = c • v) :
    (planeStrainStress3D lam μ ε).toEuclideanLin (planeLiftCLM v) = c • planeLiftCLM v := by
  have hsub := planeStrainStress3D_submatrix_castSucc lam μ ε
  have h00 : planeStrainStress3D lam μ ε 0 0 = _ := congrFun (congrFun hsub 0) 0
  have h01 : planeStrainStress3D lam μ ε 0 1 = _ := congrFun (congrFun hsub 0) 1
  have h10 : planeStrainStress3D lam μ ε 1 0 = _ := congrFun (congrFun hsub 1) 0
  have h11 : planeStrainStress3D lam μ ε 1 1 = _ := congrFun (congrFun hsub 1) 1
  ext k; change ((planeStrainStress3D lam μ ε).mulVec (planeLiftCLM v).ofLp) k = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fin_cases k <;> dsimp
  · have h0 : ((Elasticity.hookeStress lam μ ε).mulVec v.ofLp) 0 = c * v 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    rw [planeStrainStress3D_02, mul_zero, add_zero, h00, h01]; exact h0
  · have h1 : ((Elasticity.hookeStress lam μ ε).mulVec v.ofLp) 1 = c * v 1 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    rw [planeStrainStress3D_12, mul_zero, add_zero, h10, h11]; exact h1
  · simp [planeStrainStress3D_20, planeStrainStress3D_21]

/-- **Cartesian-to-cylindrical stress identity (radial direction)**. -/
theorem planeStrainStress3D_lameElasticDisp2D_mulVec_radial {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (planeStrainStress3D (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (symmGrad (lameElasticDisp2D a b p E ν) x)).toEuclideanLin
        (planeLiftCLM (radialUnitVec2D x)) =
      lameElasticSigmaR a b p ‖x‖ • planeLiftCLM (radialUnitVec2D x) := by
  refine planeStrainStress3D_toEuclideanLin_planeLiftCLM _ _ _ _ _ ?_
  rw [← Elasticity.hookeStressField_def,
    hookeStressField_lameElasticDisp2D_mulVec hE hν1 hν2 hden hx, radialUnitVec2D_def,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul, lameElasticSigmaR_def]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx, hden]; ring

/-- **Cartesian-to-cylindrical stress identity (hoop direction)**. -/
theorem planeStrainStress3D_lameElasticDisp2D_mulVec_orth {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hxv : ⟪x, v⟫_ℝ = 0) :
    (planeStrainStress3D (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (symmGrad (lameElasticDisp2D a b p E ν) x)).toEuclideanLin (planeLiftCLM v) =
      lameElasticSigmaTheta a b p ‖x‖ • planeLiftCLM v := by
  refine planeStrainStress3D_toEuclideanLin_planeLiftCLM _ _ _ _ _ ?_
  rw [← Elasticity.hookeStressField_def,
    hookeStressField_lameElasticDisp2D_mulVec hE hν1 hν2 hden hx, hxv, mul_zero, zero_smul,
    sub_zero, smul_smul, lameElasticSigmaTheta_def]; congr 1; ring
/-- Principal eigenvector property of `planeStrainStress3D` in the hoop direction. -/
theorem planeStrainStress3D_lameElasticDisp2D_mulVec_tan {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (planeStrainStress3D (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (symmGrad (lameElasticDisp2D a b p E ν) x)).toEuclideanLin
        (planeLiftCLM (tangentialUnitVec2D x)) =
      lameElasticSigmaTheta a b p ‖x‖ • planeLiftCLM (tangentialUnitVec2D x) :=
  planeStrainStress3D_lameElasticDisp2D_mulVec_orth hE hν1 hν2 hden hx
    (inner_self_tangentialUnitVec2D x)

/-- **Cartesian-to-cylindrical stress identity (axial direction)**. -/
theorem planeStrainStress3D_lameElasticDisp2D_22 {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    planeStrainStress3D (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (symmGrad (lameElasticDisp2D a b p E ν) x) 2 2 = lameElasticSigmaZ a b p ν := by
  have hν2' : 1 - ν * 2 ≠ 0 := by intro h; exact hν2 (by linarith)
  rw [planeStrainStress3D_22, trace_symmGrad_lameElasticDisp2D a b p E ν hx,
    Elasticity.lameFirstParam_def, lameElasticSigmaZ_def]; field_simp [hE, hν1, hν2, hν2', hden]
/-- Principal eigenvector property of `planeStrainStress3D` in the axial direction. -/
theorem planeStrainStress3D_lameElasticDisp2D_mulVec_axial {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (planeStrainStress3D (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (symmGrad (lameElasticDisp2D a b p E ν) x)).toEuclideanLin (EuclideanSpace.single 2 1) =
      lameElasticSigmaZ a b p ν • EuclideanSpace.single 2 1 := by
  ext k; change ((planeStrainStress3D _ _ _).mulVec
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp) k = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fin_cases k
  · simp [planeStrainStress3D_02, EuclideanSpace.single]
  · simp [planeStrainStress3D_12, EuclideanSpace.single]
  · simp [EuclideanSpace.single, planeStrainStress3D_lameElasticDisp2D_22 hE hν1 hν2 hden hx]

/-- **Inner wall traction boundary condition** ($\|x\| = a$): outward traction equals $(p/a) x$. -/
theorem lameElastic_inner_traction {a b p E ν : ℝ} (ha : 0 < a) (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = a) :
    tractionVector (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (lameElasticDisp2D a b p E ν) (-(1 / a) • x) x = (p / a) • x := by
  have hxne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact ha.ne')
  have hba : -a ^ 2 + b ^ 2 ≠ 0 := fun h ↦ hden (by
    rw [show b ^ 2 = a ^ 2 by linarith, div_self (pow_ne_zero 2 ha.ne'), sub_self])
  rw [tractionVector_def, map_smul,
    hookeStressField_lameElasticDisp2D_mulVec hE hν1 hν2 hden hxne x,
    real_inner_self_eq_norm_sq, hx]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [ha.ne', hden]
  ring_nf; rw [show -(p * x i * a ^ 2 * (-a ^ 2 + b ^ 2)⁻¹) +
    p * x i * b ^ 2 * (-a ^ 2 + b ^ 2)⁻¹ = p * x i * ((-a ^ 2 + b ^ 2) * (-a ^ 2 + b ^ 2)⁻¹) by
    ring, mul_inv_cancel₀ hba, mul_one]
/-- `IsTractionBC` witness on the inner wall $\|x\| = a$ under internal pressure $p$. -/
theorem isTractionBC_lameElastic_inner {a b p E ν : ℝ} (ha : 0 < a) (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0) :
    IsTractionBC (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
      (lameElasticDisp2D a b p E ν) quarterAnnulusInnerNormal
      (fun x ↦ (-p) • quarterAnnulusInnerNormal x) (quarterAnnulusInnerWall a b) := by
  intro x hx; rw [mem_quarterAnnulusInnerWall_iff] at hx; dsimp only
  rw [show quarterAnnulusInnerNormal x = -(1 / a) • x by
      rw [quarterAnnulusInnerNormal, radialUnitVec2D_def, hx.2, one_div, neg_smul],
    lameElastic_inner_traction ha hE hν1 hν2 hden hx.2, smul_smul]; congr 1; ring

/-- **Outer wall traction-free boundary condition** ($\|x\| = b$): $\sigma(u)\mathbf{n} = 0$. -/
theorem lameElastic_outer_traction {a b p E ν : ℝ} (hb : 0 < b) (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = b) :
    tractionVector (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (lameElasticDisp2D a b p E ν) ((1 / b) • x) x = 0 := by
  have hxne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact hb.ne')
  rw [tractionVector_def, map_smul,
    hookeStressField_lameElasticDisp2D_mulVec hE hν1 hν2 hden hxne x,
    real_inner_self_eq_norm_sq, hx]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
  field_simp [hb.ne', hden]; ring
/-- `IsTractionBC` witness for the traction-free outer wall $\|x\| = b$. -/
theorem isTractionBC_lameElastic_outer {a b p E ν : ℝ} (hb : 0 < b) (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0) :
    IsTractionBC (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
      (lameElasticDisp2D a b p E ν) quarterAnnulusOuterNormal 0 (quarterAnnulusOuterWall a b) := by
  intro x hx; rw [mem_quarterAnnulusOuterWall_iff] at hx
  rw [show quarterAnnulusOuterNormal x = (1 / b) • x by
      rw [quarterAnnulusOuterNormal, radialUnitVec2D_def, hx.2, one_div],
    lameElastic_outer_traction hb hE hν1 hν2 hden hx.2]; rfl

/-- **Left roller symmetry boundary condition** ($x \ne 0$, $x_0 = 0$). -/
theorem lameElastic_left_roller_bc {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hx0 : x 0 = 0) :
    lameElasticDisp2D a b p E ν x 0 = 0 ∧
      tractionVector (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (lameElasticDisp2D a b p E ν) quarterAnnulusLeftNormal x 1 = 0 :=
  ⟨by rw [lameElasticDisp2D_def, PiLp.smul_apply, hx0, smul_zero], by
    rw [tractionVector_def, hookeStressField_lameElasticDisp2D_mulVec hE hν1 hν2 hden hx]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hx0,
      quarterAnnulusLeftNormal]⟩

/-- **Bottom roller symmetry boundary condition** ($x \ne 0$, $x_1 = 0$). -/
theorem lameElastic_bottom_roller_bc {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hx1 : x 1 = 0) :
    lameElasticDisp2D a b p E ν x 1 = 0 ∧
      tractionVector (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν)
        (lameElasticDisp2D a b p E ν) quarterAnnulusBottomNormal x 0 = 0 :=
  ⟨by rw [lameElasticDisp2D_def, PiLp.smul_apply, hx1, smul_zero], by
    rw [tractionVector_def, hookeStressField_lameElasticDisp2D_mulVec hE hν1 hν2 hden hx]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hx1,
      quarterAnnulusBottomNormal]⟩
/-- Exact von Mises equivalent stress of the 2D Lamé linear-elastic solution. -/
theorem vonMisesStress_lameElasticDisp2D {a b p E ν : ℝ} (hE : E ≠ 0)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (hden : b ^ 2 / a ^ 2 - 1 ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    vonMisesStress (planeStrainStress3D (Elasticity.lameFirstParam E ν)
        (Elasticity.shearModulus E ν) (symmGrad (lameElasticDisp2D a b p E ν) x)) =
      |p / (b ^ 2 / a ^ 2 - 1)| * Real.sqrt (3 * (b ^ 2 / ‖x‖ ^ 2) ^ 2 + (1 - 2 * ν) ^ 2) := by
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := norm_sq_fin_two x
  have h4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [← hsq]; ring
  have hsub := planeStrainStress3D_submatrix_castSucc (Elasticity.lameFirstParam E ν)
    (Elasticity.shearModulus E ν) (symmGrad (lameElasticDisp2D a b p E ν) x)
  have hij (i j : Fin 2) : planeStrainStress3D (Elasticity.lameFirstParam E ν)
      (Elasticity.shearModulus E ν) (symmGrad (lameElasticDisp2D a b p E ν) x)
      i.castSucc j.castSucc = (p / (b ^ 2 / a ^ 2 - 1)) * ((1 + b ^ 2 / ‖x‖ ^ 2) *
        (if i = j then 1 else 0) - 2 * (b ^ 2 / ‖x‖ ^ 4) * (x i * x j)) := by
    have ha := hookeStressField_lameElasticDisp2D_apply (a := a) (b := b) (p := p)
      hE hν1 hν2 hden hx i j
    rw [Elasticity.hookeStressField_def] at ha; exact (congrFun (congrFun hsub i) j).trans ha
  have h00 : planeStrainStress3D _ _ _ 0 0 = _ := hij 0 0
  have h11 : planeStrainStress3D _ _ _ 1 1 = _ := hij 1 1
  have h01 : planeStrainStress3D _ _ _ 0 1 = _ := hij 0 1
  have h22 := planeStrainStress3D_lameElasticDisp2D_22 (a := a) (b := b) (p := p) hE hν1 hν2 hden hx
  rw [vonMisesStress_def, h00, h11, h01, h22, planeStrainStress3D_12, planeStrainStress3D_02,
    lameElasticSigmaZ_def]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]; congr 1
  have hne' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [hsq, h4]; field_simp [hden, hne']; ring

/-- **Benchmark strict elastic admissibility** ($a = 100, b = 200, p = 0.05$). -/
theorem lameElastic_benchmark_admissible :
    ∀ x ∈ quarterAnnulusDomain cylinderInnerRadius cylinderOuterRadius,
      vonMisesYield (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus
          (symmGrad (lameElasticDisp2D cylinderInnerRadius cylinderOuterRadius
            elasticBenchmarkPressure benchmarkYoungModulus benchmarkPoissonRatio) x))
          benchmarkYieldStress < 0 ∧
        IsElasticAdmissible (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus
            (symmGrad (lameElasticDisp2D cylinderInnerRadius cylinderOuterRadius
              elasticBenchmarkPressure benchmarkYoungModulus benchmarkPoissonRatio) x))
          benchmarkYieldStress := fun x hx ↦ by
  have hxne := ne_zero_of_mem_quarterAnnulusDomain (by rw [cylinderInnerRadius_def]; norm_num) hx
  have hrad : 3 * ((200 : ℝ) ^ 2 / ‖x‖ ^ 2) ^ 2 + (1 - 2 * (3 / 10)) ^ 2 ≤ 1204 / 25 := by
    have h1 : 0 ≤ (200 : ℝ) ^ 2 / ‖x‖ ^ 2 := by positivity
    have h2 : (200 : ℝ) ^ 2 / ‖x‖ ^ 2 ≤ 4 := (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hxne) 2)).mpr
      (by have h := hx.2.2.1; rw [cylinderInnerRadius_def] at h; linarith); nlinarith
  have hvms := vonMisesStress_lameElasticDisp2D (a := 100) (b := 200) (p := 5 / 100)
    (E := 210) (ν := 3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxne
  suffices h : vonMisesYield (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus
      (symmGrad (lameElasticDisp2D cylinderInnerRadius cylinderOuterRadius
        elasticBenchmarkPressure benchmarkYoungModulus benchmarkPoissonRatio) x))
      benchmarkYieldStress < 0 by exact ⟨h, h.le⟩
  rw [vonMisesYield_def, sub_lt_zero, cylinderInnerRadius_def, cylinderOuterRadius_def,
    elasticBenchmarkPressure_def, show benchmarkYoungModulus = 210 from rfl,
    show benchmarkPoissonRatio = 3 / 10 from rfl, show benchmarkYieldStress = 24 / 100 from rfl,
    show benchmarkLameFirst = Elasticity.lameFirstParam 210 (3 / 10) from rfl,
    show benchmarkShearModulus = Elasticity.shearModulus 210 (3 / 10) from rfl, hvms,
    show |(5 / 100 : ℝ) / (200 ^ 2 / 100 ^ 2 - 1)| = 1 / 60 by norm_num]
  linarith [Real.sqrt_lt' (by norm_num) |>.mpr (by linarith :
    3 * (200 ^ 2 / ‖x‖ ^ 2) ^ 2 + (1 - 2 * (3 / 10 : ℝ)) ^ 2 < (60 * (24 / 100)) ^ 2)]

end LameElasticSolution

/-! ### 3. Perfectly-Plastic Cylinder: Printed Formulas, Errata, and Repaired Hill Solution -/

section PerfectlyPlasticCylinder

/-- Verbatim printed radial stress. -/
def printedTrescaSigmaR (b σy c r : ℝ) : ℝ :=
  if r ≤ c then -(2 / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / r ^ 2)) * σy
  else -(2 * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * (b ^ 2 / r ^ 2 - 1) * σy
/-- Verbatim printed hoop stress. -/
def printedTrescaSigmaTheta (b σy c r : ℝ) : ℝ :=
  if r ≤ c then (2 / Real.sqrt 3) * (1 + c ^ 2 / b ^ 2 + Real.log (c ^ 2 / r ^ 2)) * σy
  else (2 * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * (b ^ 2 / r ^ 2 + 1) * σy
/-- Verbatim printed plastic-branch axial stress. -/
def printedTrescaSigmaZPlastic (b ν σy c r : ℝ) : ℝ :=
  (4 * ν * c ^ 2 / Real.sqrt 3) * (c ^ 2 / b ^ 2 - Real.log (c ^ 2 / r ^ 2)) * σy
/-- Verbatim printed elastic-branch axial stress. -/
def printedTrescaSigmaZElastic (b ν σy c : ℝ) : ℝ := (4 * ν * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * σy
/-- Verbatim printed axial stress. -/
def printedTrescaSigmaZ (b ν σy c r : ℝ) : ℝ :=
  if r ≤ c then printedTrescaSigmaZPlastic b ν σy c r else printedTrescaSigmaZElastic b ν σy c
/-- Verbatim printed radial displacement. -/
def printedTrescaDispR (b ν μ σy c r : ℝ) : ℝ :=
  (1 - ν) * (2 * σy * c ^ 2 / (Real.sqrt 3 * μ * r)) +
    (1 - 2 * ν) * (printedTrescaSigmaR b σy c r * r / (2 * μ))
/-- Verbatim printed internal-pressure relation $p(c)$. -/
def printedTrescaPressure (a b σy c : ℝ) : ℝ :=
  (2 * σy / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / a ^ 2))
theorem printedTrescaSigmaR_def (b σy c r : ℝ) : printedTrescaSigmaR b σy c r =
    if r ≤ c then -(2 / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / r ^ 2)) * σy
    else -(2 * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * (b ^ 2 / r ^ 2 - 1) * σy := rfl
theorem printedTrescaSigmaTheta_def (b σy c r : ℝ) : printedTrescaSigmaTheta b σy c r =
    if r ≤ c then (2 / Real.sqrt 3) * (1 + c ^ 2 / b ^ 2 + Real.log (c ^ 2 / r ^ 2)) * σy
    else (2 * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * (b ^ 2 / r ^ 2 + 1) * σy := rfl
theorem printedTrescaPressure_def (a b σy c : ℝ) : printedTrescaPressure a b σy c =
    (2 * σy / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / a ^ 2)) := rfl

/-- Repaired Hill plastic-zone radial stress ($k = \sigma_y / \sqrt{3}$). -/
def hillSigmaRPlastic (b σy c r : ℝ) : ℝ :=
  -(σy / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / r ^ 2))
/-- Repaired Hill elastic-zone radial stress ($k = \sigma_y / \sqrt{3}$). -/
def hillSigmaRElastic (b σy c r : ℝ) : ℝ :=
  -(σy * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * (b ^ 2 / r ^ 2 - 1)
/-- Repaired Hill radial stress $\sigma_r(r)$. -/
def hillSigmaR (b σy c r : ℝ) : ℝ :=
  if r ≤ c then hillSigmaRPlastic b σy c r else hillSigmaRElastic b σy c r
/-- Repaired Hill plastic-zone hoop stress. -/
def hillSigmaThetaPlastic (b σy c r : ℝ) : ℝ :=
  (σy / Real.sqrt 3) * (1 + c ^ 2 / b ^ 2 - Real.log (c ^ 2 / r ^ 2))
/-- Repaired Hill elastic-zone hoop stress. -/
def hillSigmaThetaElastic (b σy c r : ℝ) : ℝ :=
  (σy * c ^ 2 / (Real.sqrt 3 * b ^ 2)) * (b ^ 2 / r ^ 2 + 1)
/-- Repaired Hill hoop stress $\sigma_\theta(r)$. -/
def hillSigmaTheta (b σy c r : ℝ) : ℝ :=
  if r ≤ c then hillSigmaThetaPlastic b σy c r else hillSigmaThetaElastic b σy c r
/-- Repaired Hill plastic-zone axial stress. -/
def hillSigmaZPlastic (b ν σy c r : ℝ) : ℝ :=
  (2 * ν * σy / Real.sqrt 3) * (c ^ 2 / b ^ 2 - Real.log (c ^ 2 / r ^ 2))
/-- Repaired Hill elastic-zone axial stress. -/
def hillSigmaZElastic (b ν σy c : ℝ) : ℝ := 2 * ν * σy * c ^ 2 / (Real.sqrt 3 * b ^ 2)
/-- Repaired Hill axial stress $\sigma_z(r)$. -/
def hillSigmaZ (b ν σy c r : ℝ) : ℝ :=
  if r ≤ c then hillSigmaZPlastic b ν σy c r else hillSigmaZElastic b ν σy c
/-- Repaired Hill radial displacement $u_r(r)$. -/
def hillDispR (b ν μ σy c r : ℝ) : ℝ :=
  (1 - ν) * (σy * c ^ 2 / (Real.sqrt 3 * μ * r)) + (1 - 2 * ν) * (hillSigmaR b σy c r * r / (2 * μ))
/-- Repaired Hill pressure–front relation $p(c)$. -/
def hillPressure (a b σy c : ℝ) : ℝ :=
  (σy / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / a ^ 2))
/-- Initial yielding internal pressure $p_{\mathrm{init}} = p(a)$. -/
def hillInitYieldPressure (a b σy : ℝ) : ℝ := hillPressure a b σy a
/-- Limit load pressure $p_{\mathrm{lim}} = p(b)$. -/
def hillLimitPressure (a b σy : ℝ) : ℝ := hillPressure a b σy b
theorem hillSigmaR_def (b σy c r : ℝ) : hillSigmaR b σy c r =
    if r ≤ c then hillSigmaRPlastic b σy c r else hillSigmaRElastic b σy c r := rfl
theorem hillSigmaTheta_def (b σy c r : ℝ) : hillSigmaTheta b σy c r =
    if r ≤ c then hillSigmaThetaPlastic b σy c r else hillSigmaThetaElastic b σy c r := rfl
theorem hillSigmaZ_def (b ν σy c r : ℝ) : hillSigmaZ b ν σy c r =
    if r ≤ c then hillSigmaZPlastic b ν σy c r else hillSigmaZElastic b ν σy c := rfl
theorem hillDispR_def (b ν μ σy c r : ℝ) : hillDispR b ν μ σy c r =
    (1 - ν) * (σy * c ^ 2 / (Real.sqrt 3 * μ * r)) +
      (1 - 2 * ν) * (hillSigmaR b σy c r * r / (2 * μ)) := rfl
theorem hillPressure_def (a b σy c : ℝ) : hillPressure a b σy c =
    (σy / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / a ^ 2)) := rfl
/-- Initial yielding pressure $p_{\mathrm{init}} = (\sigma_y / \sqrt{3})(1 - a^2/b^2)$. -/
theorem hillInitYieldPressure_eq {a b σy : ℝ} (ha : a ≠ 0) :
    hillInitYieldPressure a b σy = (σy / Real.sqrt 3) * (1 - a ^ 2 / b ^ 2) := by
  rw [hillInitYieldPressure, hillPressure_def, div_self (pow_ne_zero 2 ha), Real.log_one, add_zero]
/-- Closed-form limit load pressure $p_{\mathrm{lim}} = (2\sigma_y / \sqrt{3})\ln(b/a)$. -/
theorem hillLimitPressure_eq {a b σy : ℝ} (hb : b ≠ 0) :
    hillLimitPressure a b σy = (2 * σy / Real.sqrt 3) * Real.log (b / a) := by
  rw [hillLimitPressure, hillPressure_def, div_self (pow_ne_zero 2 hb), sub_self, zero_add,
    ← div_pow, Real.log_pow]; ring
private lemma continuousAt_if_le {f g : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (hfg : f c = g c) :
    ContinuousAt (fun t ↦ if t ≤ c then f t else g t) c := by
  rw [Metric.continuousAt_iff] at hf hg ⊢; intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hfδ⟩; rcases hg ε hε with ⟨δ₂, hδ₂, hgδ⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x} hx ↦ ?_⟩; simp only [le_refl, ↓reduceIte]
  by_cases hxc : x ≤ c
  · simp only [hxc, ↓reduceIte]; exact hfδ (lt_of_lt_of_le hx (min_le_left _ _))
  · simp only [hxc, ↓reduceIte]; rw [hfg]; exact hgδ (lt_of_lt_of_le hx (min_le_right _ _))
private lemma hasDerivAt_log_sq_div_sq {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (c ^ 2 / t ^ 2)) (-2 / r) r := by
  have hpow : HasDerivAt (fun t : ℝ ↦ c ^ 2 * (t ^ 2)⁻¹) (c ^ 2 * (-(2 * r) / (r ^ 2) ^ 2)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (c ^ 2) |>.congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  rw [show (fun t : ℝ ↦ Real.log (c ^ 2 / t ^ 2)) = fun t ↦ Real.log (c ^ 2 * (t ^ 2)⁻¹) from
    funext fun t ↦ by rw [div_eq_mul_inv]]
  refine (hpow.log (mul_ne_zero (pow_ne_zero 2 hc) (inv_ne_zero (pow_ne_zero 2 hr)))).congr_deriv ?_
  field_simp [hr, hc]

/-- Exact 1D radial equilibrium of the repaired Hill stress in the plastic zone $(a, c)$. -/
theorem hill_radial_equilibrium_plastic {a b σy c r : ℝ} (ha : 0 < a) (har : a < r)
    (hrc : r < c) :
    r * deriv (hillSigmaR b σy c) r + hillSigmaR b σy c r - hillSigmaTheta b σy c r = 0 := by
  have hr : 0 < r := ha.trans har; have hc : 0 < c := hr.trans hrc
  have hev : hillSigmaR b σy c =ᶠ[𝓝 r] hillSigmaRPlastic b σy c := by
    filter_upwards [Iio_mem_nhds hrc] with t ht; simp [hillSigmaR_def, ht.le]
  have hder : HasDerivAt (hillSigmaRPlastic b σy c) (-(σy / Real.sqrt 3) * (-2 / r)) r := by
    change HasDerivAt (fun t ↦ -(σy / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / t ^ 2)))
      (-(σy / Real.sqrt 3) * (-2 / r)) r
    simpa only [zero_add] using (((hasDerivAt_const r (1 - c ^ 2 / b ^ 2)).fun_add
      (hasDerivAt_log_sq_div_sq hc.ne' hr.ne')).const_mul (-(σy / Real.sqrt 3)))
  rw [hev.deriv_eq, hder.deriv, hillSigmaR_def, hillSigmaTheta_def]
  simp only [hrc.le, ↓reduceIte, hillSigmaRPlastic, hillSigmaThetaPlastic]
  field_simp [hr.ne']; ring

/-- Exact 1D radial equilibrium of the repaired Hill stress in the elastic zone $(c, b)$. -/
theorem hill_radial_equilibrium_elastic {a b σy c r : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hcr : c < r) :
    r * deriv (hillSigmaR b σy c) r + hillSigmaR b σy c r - hillSigmaTheta b σy c r = 0 := by
  have hr : 0 < r := (ha.trans_le hac).trans hcr
  have hev : hillSigmaR b σy c =ᶠ[𝓝 r] hillSigmaRElastic b σy c := by
    filter_upwards [Ioi_mem_nhds hcr] with t ht; simp [hillSigmaR_def, ht.not_ge]
  have hpow : HasDerivAt (fun t : ℝ ↦ b ^ 2 / t ^ 2 - 1) (b ^ 2 * (-(2 * r) / (r ^ 2) ^ 2)) r := by
    rw [show (fun t : ℝ ↦ b ^ 2 / t ^ 2 - 1) = fun t ↦ b ^ 2 * (t ^ 2)⁻¹ - 1 from
      funext fun t ↦ by rw [div_eq_mul_inv]]
    exact (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul (b ^ 2) |>.sub_const
      1).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hder : HasDerivAt (hillSigmaRElastic b σy c) _ r := hpow.const_mul _
  rw [hev.deriv_eq, hder.deriv, hillSigmaR_def, hillSigmaTheta_def]
  simp only [not_le.mpr hcr, ↓reduceIte, hillSigmaRElastic, hillSigmaThetaElastic]
  by_cases hb : b = 0; · simp [hb]
  · field_simp [hr.ne', hb]; ring

/-- Full branch-matching and topological continuity of the repaired Hill fields at $r = c$. -/
theorem hill_continuousAt_interface {b ν μ σy c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    hillSigmaRPlastic b σy c c = hillSigmaRElastic b σy c c ∧
    hillSigmaThetaPlastic b σy c c = hillSigmaThetaElastic b σy c c ∧
    hillSigmaZPlastic b ν σy c c = hillSigmaZElastic b ν σy c ∧
    ContinuousAt (hillSigmaR b σy c) c ∧ ContinuousAt (hillSigmaTheta b σy c) c ∧
    ContinuousAt (hillSigmaZ b ν σy c) c ∧ ContinuousAt (hillDispR b ν μ σy c) c := by
  have hcc : c ^ 2 / c ^ 2 = 1 := div_self (pow_ne_zero 2 hc.ne')
  have hr_eq : hillSigmaRPlastic b σy c c = hillSigmaRElastic b σy c c := by
    rw [hillSigmaRPlastic, hillSigmaRElastic, hcc, Real.log_one, add_zero]; field_simp [hb, hc.ne']
  have ht_eq : hillSigmaThetaPlastic b σy c c = hillSigmaThetaElastic b σy c c := by
    rw [hillSigmaThetaPlastic, hillSigmaThetaElastic, hcc, Real.log_one, sub_zero]
    field_simp [hb, hc.ne']
  have hz_eq : hillSigmaZPlastic b ν σy c c = hillSigmaZElastic b ν σy c := by
    rw [hillSigmaZPlastic, hillSigmaZElastic, hcc, Real.log_one, sub_zero]; field_simp [hb]
  have hbinv : ContinuousAt (fun t : ℝ ↦ b ^ 2 / t ^ 2) c :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hc.ne')
  have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (c ^ 2 / t ^ 2)) c := (Real.continuousAt_log
    (by rw [hcc]; exact one_ne_zero)).comp (continuousAt_const.div (continuousAt_id.pow 2)
    (pow_ne_zero 2 hc.ne'))
  have hcontR := continuousAt_if_le (continuousAt_const.mul (continuousAt_const.add hlog))
    (continuousAt_const.mul (hbinv.sub continuousAt_const)) hr_eq
  refine ⟨hr_eq, ht_eq, hz_eq, hcontR, continuousAt_if_le (continuousAt_const.mul
    (continuousAt_const.sub hlog)) (continuousAt_const.mul (hbinv.add continuousAt_const)) ht_eq,
    continuousAt_if_le (continuousAt_const.mul (continuousAt_const.sub hlog))
    continuousAt_const hz_eq, ?_⟩
  by_cases hμ : μ = 0
  · rw [show hillDispR b ν μ σy c = fun _ ↦ 0 from funext fun t ↦ by simp [hillDispR_def, hμ]]
    exact continuousAt_const
  · exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hμ) hc.ne'))).add
      (continuousAt_const.mul ((hcontR.mul continuousAt_id).div_const (2 * μ)))
/-- Outer traction-free and inner internal-pressure boundary conditions for `hillSigmaR`. -/
theorem hillSigmaR_boundary_conditions {a b σy c : ℝ} (ha : a ≤ c) (hcb : c ≤ b) (hb : b ≠ 0) :
    hillSigmaR b σy c b = 0 ∧ hillSigmaR b σy c a = -hillPressure a b σy c := by
  refine ⟨?_, by rw [hillSigmaR_def]; simp only [ha, ↓reduceIte, hillSigmaRPlastic,
    hillPressure_def]; ring⟩
  rw [hillSigmaR_def]; split_ifs with hbc
  · rw [hillSigmaRPlastic, le_antisymm hcb hbc, div_self (pow_ne_zero 2 hb), Real.log_one]; ring
  · rw [hillSigmaRElastic, div_self (pow_ne_zero 2 hb), sub_self, mul_zero]
/-- Exact Tresca yield condition $\sigma_\theta - \sigma_r = 2\sigma_y / \sqrt{3}$ on $(a, c]$. -/
theorem hill_plastic_tresca_yield (b σy c r : ℝ) (hrc : r ≤ c) :
    hillSigmaTheta b σy c r - hillSigmaR b σy c r = 2 * σy / Real.sqrt 3 := by
  rw [hillSigmaTheta_def, hillSigmaR_def]
  simp only [hrc, ↓reduceIte, hillSigmaThetaPlastic, hillSigmaRPlastic]; ring
/-- Plane-strain axial relation $\sigma_z = \nu(\sigma_r + \sigma_\theta)$ for Hill fields. -/
theorem hill_planeStrain_axial_eq (b ν σy c r : ℝ) :
    hillSigmaZ b ν σy c r = ν * (hillSigmaR b σy c r + hillSigmaTheta b σy c r) := by
  rw [hillSigmaZ_def, hillSigmaR_def, hillSigmaTheta_def]; split_ifs
  · rw [hillSigmaZPlastic, hillSigmaRPlastic, hillSigmaThetaPlastic]; ring
  · rw [hillSigmaZElastic, hillSigmaRElastic, hillSigmaThetaElastic]; ring

/-- **Exact Tresca–von Mises plane-strain algebraic gap**:
$\sigma_{\mathrm{VMS}}^2 - \sigma_y^2 = \frac{1}{4}(1 - 2\nu)^2(\sigma_r + \sigma_\theta)^2$.
-/
theorem vonMisesStress_sq_sub_sq_of_planeStrain_tresca {σr σθ σy ν : ℝ}
    (htr : σθ - σr = 2 * σy / Real.sqrt 3) :
    vonMisesStress (Matrix.diagonal ![σr, σθ, ν * (σr + σθ)]) ^ 2 - σy ^ 2 =
      (1 / 4 : ℝ) * (1 - 2 * ν) ^ 2 * (σr + σθ) ^ 2 := by
  rw [vonMisesStress_diagonal, Real.sq_sqrt (by positivity)]
  have hsq : (σr - σθ) ^ 2 = 4 / 3 * σy ^ 2 := by
    rw [show σr - σθ = -(2 * σy / Real.sqrt 3) by linarith, neg_sq, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]; ring
  linear_combination 3 / 4 * hsq
/-- Squared von Mises stress in the Hill plastic zone $r \le c$. -/
theorem hill_plasticZone_vonMisesStress_sq {b ν σy c r : ℝ} (hrc : r ≤ c) :
    vonMisesStress (Matrix.diagonal ![hillSigmaR b σy c r, hillSigmaTheta b σy c r,
        hillSigmaZ b ν σy c r]) ^ 2 = σy ^ 2 + (1 / 4 : ℝ) * (1 - 2 * ν) ^ 2 *
      (hillSigmaR b σy c r + hillSigmaTheta b σy c r) ^ 2 := by
  rw [hill_planeStrain_axial_eq b ν σy c r]
  linarith [vonMisesStress_sq_sub_sq_of_planeStrain_tresca (ν := ν)
    (hill_plastic_tresca_yield b σy c r hrc)]
private lemma continuousOn_hillPressure {a b σy : ℝ} (ha : 0 < a) :
    ContinuousOn (hillPressure a b σy) (Set.Icc a b) :=
  ContinuousOn.mul continuousOn_const ((continuousOn_const.sub
    ((continuousOn_id.pow 2).div_const _)).add (ContinuousOn.log ((continuousOn_id.pow 2).div_const
      _) fun _ hx ↦ div_ne_zero (pow_ne_zero 2 (ha.trans_le hx.1).ne') (pow_ne_zero 2 ha.ne')))

/-- Strict monotonicity of `hillPressure a b σy` on `[a, b]` for `0 < a < b` and `0 < σy`. -/
theorem strictMonoOn_hillPressure {a b σy : ℝ} (ha : 0 < a) (hab : a < b) (hσy : 0 < σy) :
    StrictMonoOn (hillPressure a b σy) (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_hillPressure ha) fun c hc ↦ ?_
  rw [interior_Icc] at hc; have hc0 : 0 < c := ha.trans hc.1; have hb0 : 0 < b := ha.trans hab
  have hpow : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / b ^ 2) (-(2 * c / b ^ 2)) c := by
    simpa using (hasDerivAt_const c 1).fun_sub ((hasDerivAt_pow 2 c).div_const (b ^ 2))
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 / a ^ 2)) (2 / c) c := by
    refine (((hasDerivAt_pow 2 c).div_const (a ^ 2)).log (div_ne_zero (pow_ne_zero 2 hc0.ne')
      (pow_ne_zero 2 ha.ne'))).congr_deriv ?_; simp only [Nat.cast_ofNat]; field_simp [hc0.ne',
      ha.ne']; ring
  have hd : HasDerivAt (hillPressure a b σy) _ c := (hpow.fun_add hlog).const_mul _
  rw [hd.deriv, show -(2 * c / b ^ 2) + 2 / c = 2 * (b ^ 2 - c ^ 2) / (b ^ 2 * c) by
    field_simp [hb0.ne', hc0.ne']; ring]
  exact mul_pos (div_pos hσy (Real.sqrt_pos.mpr (by norm_num)))
    (div_pos (mul_pos (by norm_num) (sub_pos.mpr (sq_lt_sq' (by linarith) hc.2))) (by positivity))

/-- Existence and uniqueness of the plastic front $c \in [a, b]$ solving $p(c) = p$. -/
theorem existsUnique_hillPressure_eq {a b σy p : ℝ} (ha : 0 < a) (hab : a < b) (hσy : 0 < σy)
    (hp₁ : hillInitYieldPressure a b σy ≤ p) (hp₂ : p ≤ hillLimitPressure a b σy) :
    ∃! c, c ∈ Set.Icc a b ∧ hillPressure a b σy c = p := by
  rcases intermediate_value_Icc hab.le (continuousOn_hillPressure ha) ⟨hp₁, hp₂⟩ with ⟨c, hc, hcp⟩
  exact ⟨c, ⟨hc, hcp⟩, fun d ⟨hd, hdp⟩ ↦
    (strictMonoOn_hillPressure ha hab hσy).injOn hd hc (hdp.trans hcp.symm)⟩
/-- Strict monotonicity of `printedTrescaPressure a b σy` on `[a, b]`. -/
theorem strictMonoOn_printedTrescaPressure {a b σy : ℝ} (ha : 0 < a) (hab : a < b) (hσy : 0 < σy) :
    StrictMonoOn (printedTrescaPressure a b σy) (Set.Icc a b) := fun x hx y hy hxy ↦ by
  have h := strictMonoOn_hillPressure ha hab hσy hx hy hxy
  simp only [hillPressure_def, printedTrescaPressure_def] at h ⊢; linarith [
    show 2 * σy / Real.sqrt 3 * (1 - x ^ 2 / b ^ 2 + Real.log (x ^ 2 / a ^ 2)) =
      2 * (σy / Real.sqrt 3 * (1 - x ^ 2 / b ^ 2 + Real.log (x ^ 2 / a ^ 2))) by ring,
    show 2 * σy / Real.sqrt 3 * (1 - y ^ 2 / b ^ 2 + Real.log (y ^ 2 / a ^ 2)) =
      2 * (σy / Real.sqrt 3 * (1 - y ^ 2 / b ^ 2 + Real.log (y ^ 2 / a ^ 2))) by ring]
private lemma sqrt_three_gt : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt] <;> norm_num
private lemma sqrt_three_lt : Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma log_ge_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3) ≤ Real.log y := by
  let u := (y - 1) / (y + 1)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have h := Real.sum_range_le_log_div hu0 hu1 2
  rw [show (1 + u) / (1 - u) = y by dsimp [u]; field_simp [show y + 1 ≠ 0 by linarith]; ring,
    Finset.sum_range_succ, Finset.sum_range_one] at h; norm_num at h; change _ ≤ _; linarith
private lemma log_le_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 +
      ((y - 1) / (y + 1)) ^ 5 / (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  let u := (y - 1) / (y + 1)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have h := Real.log_div_le_sum_range_add hu0 hu1 2
  rw [show (1 + u) / (1 - u) = y by dsimp [u]; field_simp [show y + 1 ≠ 0 by linarith]; ring,
    Finset.sum_range_succ, Finset.sum_range_one] at h; norm_num at h; change _ ≤ _; linarith

/-- **Erratum 1 counterexample**: extra factor of `2` in `printedTrescaPressure` leaves no root
in `[100, 200]` at $p = 0.19\text{ GPa}$ and exceeds $0.38\text{ GPa}$ at $c = 200$. -/
theorem printedTrescaPressure_no_root_on_benchmark :
    (∀ c ∈ Set.Icc cylinderInnerRadius cylinderOuterRadius,
      perfectPlasticBenchmarkPressure < printedTrescaPressure
        cylinderInnerRadius cylinderOuterRadius benchmarkYieldStress c) ∧
    (38 / 100 : ℝ) < printedTrescaPressure cylinderInnerRadius cylinderOuterRadius
      benchmarkYieldStress cylinderOuterRadius := by
  have hs := sqrt_three_lt; have hl := Real.log_two_gt_d9
  have h100 : (19 / 100 : ℝ) < printedTrescaPressure 100 200 (24 / 100) 100 := by
    rw [printedTrescaPressure_def, div_self (by norm_num), Real.log_one,
      show (2 * (24 / 100 : ℝ) / Real.sqrt 3) * (1 - 100 ^ 2 / 200 ^ 2 + 0) =
        (36 / 100) / Real.sqrt 3 by ring, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · rw [cylinderInnerRadius_def, cylinderOuterRadius_def] at hc
    rw [cylinderInnerRadius_def, cylinderOuterRadius_def, perfectPlasticBenchmarkPressure_def,
      show benchmarkYieldStress = 24 / 100 from rfl]
    exact lt_of_lt_of_le h100 ((strictMonoOn_printedTrescaPressure (by norm_num) (by norm_num)
      (by norm_num)).monotoneOn ⟨le_rfl, by norm_num⟩ hc hc.1)
  · rw [cylinderInnerRadius_def, cylinderOuterRadius_def, show benchmarkYieldStress = 24 / 100 from
      rfl, printedTrescaPressure_def, div_self (by norm_num), sub_self, zero_add,
      show (200 : ℝ) ^ 2 / 100 ^ 2 = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    rw [show (2 * (24 / 100 : ℝ) / Real.sqrt 3) * (2 * Real.log 2) =
      (24 / 25 * Real.log 2) / Real.sqrt 3 by ring, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith

/-- **Erratum 1 corollary**: `printedTrescaSigmaR` equals twice `hillSigmaR`. -/
theorem printedTrescaSigmaR_eq_two_mul_hillSigmaR (b σy c r : ℝ) :
    printedTrescaSigmaR b σy c r = 2 * hillSigmaR b σy c r := by
  rw [printedTrescaSigmaR_def, hillSigmaR_def]; split_ifs
  · rw [hillSigmaRPlastic]; ring
  · rw [hillSigmaRElastic]; ring

/-- **Erratum 1 corollary**: `printedTrescaDispR` equals twice `hillDispR`. -/
theorem printedTrescaDispR_eq_two_mul_hillDispR (b ν μ σy c r : ℝ) :
    printedTrescaDispR b ν μ σy c r = 2 * hillDispR b ν μ σy c r := by
  rw [printedTrescaDispR, hillDispR_def, printedTrescaSigmaR_eq_two_mul_hillSigmaR]; ring

/-- **Erratum 1 corollary**: at $r = c$, the printed Tresca stress difference equals
$4\sigma_y / \sqrt{3}$, twice `hill_plastic_tresca_yield`. -/
theorem printedTrescaSigma_diff_at_interface (b σy c : ℝ) :
    printedTrescaSigmaTheta b σy c c - printedTrescaSigmaR b σy c c = 4 * σy / Real.sqrt 3 := by
  rw [printedTrescaSigmaTheta_def, printedTrescaSigmaR_def]; simp only [le_rfl, ↓reduceIte]
  have hlog : Real.log (c ^ 2 / c ^ 2) = 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · rw [div_self (pow_ne_zero 2 hc), Real.log_one]
  rw [hlog]; ring

/-- **Erratum 2 counterexample**: `+ ln(c^2/r^2)` in printed plastic $\sigma_\theta$ violates
1D radial equilibrium on `(a, c)`. -/
theorem printedTrescaSigma_not_equilibrium {a b σy c r : ℝ} (ha : 0 < a) (har : a < r)
    (hrc : r < c) (hσy : 0 < σy) :
    r * deriv (printedTrescaSigmaR b σy c) r + printedTrescaSigmaR b σy c r -
        printedTrescaSigmaTheta b σy c r = -(4 * σy / Real.sqrt 3) * Real.log (c ^ 2 / r ^ 2) ∧
    r * deriv (printedTrescaSigmaR b σy c) r + printedTrescaSigmaR b σy c r -
        printedTrescaSigmaTheta b σy c r < 0 := by
  have hr : 0 < r := ha.trans har; have hc : 0 < c := hr.trans hrc
  have hev : printedTrescaSigmaR b σy c =ᶠ[𝓝 r]
      fun t ↦ -(2 / Real.sqrt 3) * (1 - c ^ 2 / b ^ 2 + Real.log (c ^ 2 / t ^ 2)) * σy := by
    filter_upwards [Iio_mem_nhds hrc] with t ht; simp [printedTrescaSigmaR_def, ht.le]
  have hder := (((hasDerivAt_const r (1 - c ^ 2 / b ^ 2)).fun_add (hasDerivAt_log_sq_div_sq hc.ne'
    hr.ne')).const_mul (-(2 / Real.sqrt 3))).mul_const σy
  have heq : r * deriv (printedTrescaSigmaR b σy c) r + printedTrescaSigmaR b σy c r -
      printedTrescaSigmaTheta b σy c r = -(4 * σy / Real.sqrt 3) * Real.log (c ^ 2 / r ^ 2) := by
    rw [hev.deriv_eq, hder.deriv, printedTrescaSigmaR_def, printedTrescaSigmaTheta_def]
    simp only [hrc.le, ↓reduceIte]; field_simp [hr.ne']; ring
  have hlog := Real.log_pos ((one_lt_div (pow_pos hr 2)).mpr (sq_lt_sq' (by linarith) hrc))
  exact ⟨heq, by rw [heq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hlog⟩

/-- **Erratum 3 counterexample**: extraneous $c^2$ in printed plastic $\sigma_z$ causes a jump
discontinuity at $r = c$ for $c \in (100, 200)$. -/
theorem printedTrescaSigmaZ_discontinuous_at_interface {c : ℝ}
    (hc : c ∈ Set.Ioo cylinderInnerRadius cylinderOuterRadius) :
    printedTrescaSigmaZPlastic cylinderOuterRadius benchmarkPoissonRatio benchmarkYieldStress
        c c ≠
      printedTrescaSigmaZElastic cylinderOuterRadius benchmarkPoissonRatio benchmarkYieldStress c ∧
    ¬ ContinuousAt (printedTrescaSigmaZ cylinderOuterRadius benchmarkPoissonRatio
        benchmarkYieldStress c) c := by
  have hne : printedTrescaSigmaZPlastic 200 (3 / 10) (24 / 100) c c ≠
      printedTrescaSigmaZElastic 200 (3 / 10) (24 / 100) c := by
    have hc0 : 100 < c := hc.1
    rw [printedTrescaSigmaZPlastic, printedTrescaSigmaZElastic, div_self (by positivity),
      Real.log_one, sub_zero]; intro h
    rcases mul_eq_zero.mp (show (4 * (3 / 10) * c ^ 2 * (24 / 100) / (Real.sqrt 3 * 200 ^ 2)) *
        (c ^ 2 - 1) = 0 by linear_combination h) with h1 | h2
    · have : 0 < 4 * (3 / 10 : ℝ) * c ^ 2 * (24 / 100) / (Real.sqrt 3 * 200 ^ 2) := by positivity
      linarith
    · nlinarith
  refine ⟨hne, fun hcont ↦ hne (tendsto_nhds_unique (f := printedTrescaSigmaZ 200 (3 / 10)
      (24 / 100) c) (l := 𝓝[>] c) ?_ ?_)⟩
  · rw [← show printedTrescaSigmaZ 200 (3 / 10) (24 / 100) c c =
        printedTrescaSigmaZPlastic 200 (3 / 10) (24 / 100) c c by simp [printedTrescaSigmaZ]]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : c < t)
      simp [printedTrescaSigmaZ, ht.not_ge])

/-- Benchmark limit load enclosure ($p_{\mathrm{lim}} \approx 0.19209\text{ GPa}$). -/
theorem hillLimitPressure_benchmark_bounds :
    (1920 / 10000 : ℝ) <
        hillLimitPressure cylinderInnerRadius cylinderOuterRadius benchmarkYieldStress ∧
      hillLimitPressure cylinderInnerRadius cylinderOuterRadius benchmarkYieldStress <
        (1922 / 10000 : ℝ) := by
  rw [cylinderInnerRadius_def, cylinderOuterRadius_def, show benchmarkYieldStress = 24 / 100 from
    rfl, hillLimitPressure_eq (by norm_num)]; norm_num
  have hs1 := sqrt_three_gt; have hs2 := sqrt_three_lt
  have hl1 := Real.log_two_gt_d9; have hl2 := Real.log_two_lt_d9
  exact ⟨by rw [div_mul_eq_mul_div, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith,
    by rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith⟩
private lemma hillPressure_benchmark_log_split {c : ℝ} (hc : 0 < c) :
    Real.log (c ^ 2 / 100 ^ 2) = 2 * (Real.log 2 - Real.log (200 / c)) := by
  rw [show c ^ 2 / 100 ^ 2 = (2 / (200 / c)) ^ 2 by field_simp [hc.ne']; ring, Real.log_pow,
    Real.log_div (by norm_num) (by positivity)]; ring

/-- **Benchmark plastic front enclosure** ($p = 0.19\text{ GPa}$): $182.88 < c^* < 182.90$. -/
theorem hillPressure_benchmark_front_bounds :
    ∃! c, c ∈ Set.Icc cylinderInnerRadius cylinderOuterRadius ∧
      hillPressure cylinderInnerRadius cylinderOuterRadius benchmarkYieldStress c =
        perfectPlasticBenchmarkPressure ∧ (18288 / 100 : ℝ) < c ∧ c < (18290 / 100 : ℝ) := by
  have hs1 := sqrt_three_gt; have hs2 := sqrt_three_lt
  have hl1 := Real.log_two_gt_d9; have hl2 := Real.log_two_lt_d9
  rcases @existsUnique_hillPressure_eq cylinderInnerRadius cylinderOuterRadius benchmarkYieldStress
      perfectPlasticBenchmarkPressure (by rw [cylinderInnerRadius_def]; norm_num)
    (by rw [cylinderInnerRadius_def, cylinderOuterRadius_def]; norm_num)
    (by change (0 : ℝ) < 24 / 100; norm_num) (by
      rw [cylinderInnerRadius_def, cylinderOuterRadius_def, perfectPlasticBenchmarkPressure_def,
        show benchmarkYieldStress = 24 / 100 from rfl, hillInitYieldPressure_eq (by norm_num),
        div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      norm_num; linarith only [hs1])
    (by have hlim := hillLimitPressure_benchmark_bounds.1; rw [perfectPlasticBenchmarkPressure_def]
        linarith only [hlim]) with ⟨c, ⟨hcab, hcp⟩, huniq⟩
  have hmono := strictMonoOn_hillPressure (a := 100) (b := 200) (σy := 24 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  have h_lt : hillPressure 100 200 (24 / 100) (18288 / 100) < 19 / 100 := by
    have hge := log_ge_of_one_le (y := 200 / (18288 / 100)) (by norm_num); norm_num at hge
    rw [hillPressure_def, hillPressure_benchmark_log_split (by norm_num), div_mul_eq_mul_div,
      div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    norm_num; generalize Real.log (1250 / 1143) = L at hge ⊢; linarith only [hs1, hl2, hge]
  have h_gt : 19 / 100 < hillPressure 100 200 (24 / 100) (18290 / 100) := by
    have hle := log_le_of_one_le (y := 200 / (18290 / 100)) (by norm_num); norm_num at hle
    rw [hillPressure_def, hillPressure_benchmark_log_split (by norm_num), div_mul_eq_mul_div,
      lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    norm_num; generalize Real.log (2000 / 1829) = L at hle ⊢; linarith only [hs2, hl1, hle]
  have hcp' : hillPressure 100 200 (24 / 100) c = 19 / 100 := hcp
  refine ⟨c, ⟨hcab, hcp, ?_, ?_⟩, fun d ⟨hd1, hd2, _, _⟩ ↦ huniq d ⟨hd1, hd2⟩⟩ <;>
    (by_contra h; first
      | have hle := hmono.monotoneOn hcab (by norm_num) (not_lt.mp h)
        linarith only [hle, h_lt, hcp']
      | have hle := hmono.monotoneOn (by norm_num) hcab (not_lt.mp h)
        linarith only [hle, h_gt, hcp'])

/-- Quantitative benchmark verification at $c^* \in (182.88, 182.90)$ ($p = 0.19\text{ GPa}$). -/
theorem hill_benchmark_table2_bounds {c : ℝ} (hlo : 18288 / 100 < c) (hhi : c < 18290 / 100)
    (hcp : hillPressure 100 200 (24 / 100) c = 19 / 100) :
    ((2059 / 10000 : ℝ) < vonMisesStress (Matrix.diagonal ![hillSigmaR 200 (24 / 100) c 200,
        hillSigmaTheta 200 (24 / 100) c 200, hillSigmaZ 200 (3 / 10) (24 / 100) c 200]) ∧
      vonMisesStress (Matrix.diagonal ![hillSigmaR 200 (24 / 100) c 200,
        hillSigmaTheta 200 (24 / 100) c 200, hillSigmaZ 200 (3 / 10) (24 / 100) c 200]) <
        (2061 / 10000 : ℝ)) ∧
    ((3545 / 10000 : ℝ) < hillDispR 200 (3 / 10) benchmarkShearModulus (24 / 100) c 100 ∧
      hillDispR 200 (3 / 10) benchmarkShearModulus (24 / 100) c 100 < (3548 / 10000 : ℝ)) ∧
    ((2007 / 10000 : ℝ) < hillDispR 200 (3 / 10) benchmarkShearModulus (24 / 100) c 200 ∧
      hillDispR 200 (3 / 10) benchmarkShearModulus (24 / 100) c 200 < (2010 / 10000 : ℝ)) := by
  have hinv_s : (100000 / 173206 : ℝ) < (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ < 100000 / 173205 :=
    ⟨(inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr sqrt_three_lt |>.trans_eq'
      (by norm_num), (inv_lt_inv₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr
        sqrt_three_gt |>.trans_eq (by norm_num)⟩
  have hq : (18288 / 100 : ℝ) ^ 2 * (100000 / 173206) < c ^ 2 * (Real.sqrt 3)⁻¹ ∧
      c ^ 2 * (Real.sqrt 3)⁻¹ < (18290 / 100 : ℝ) ^ 2 * (100000 / 173205) :=
    ⟨by nlinarith [show (18288 / 100 : ℝ) ^ 2 < c ^ 2 by nlinarith],
     by nlinarith [show c ^ 2 < (18290 / 100 : ℝ) ^ 2 by nlinarith]⟩
  have hsr200 : hillSigmaR 200 (24 / 100) c 200 = 0 := by
    rw [hillSigmaR_def]; simp [not_le.mpr (by linarith : c < 200), hillSigmaRElastic]
  have hsr100 : hillSigmaR 200 (24 / 100) c 100 = -(19 / 100) := by
    rw [(hillSigmaR_boundary_conditions (by linarith) (by linarith) (by norm_num)).2, hcp]
  have hvms_eq : vonMisesStress (Matrix.diagonal ![hillSigmaR 200 (24 / 100) c 200,
      hillSigmaTheta 200 (24 / 100) c 200, hillSigmaZ 200 (3 / 10) (24 / 100) c 200]) ^ 2 =
      ((24 / 100 : ℝ) / 20000 * (c ^ 2 * (Real.sqrt 3)⁻¹)) ^ 2 * (79 / 100) := by
    rw [vonMisesStress_diagonal, Real.sq_sqrt (by positivity), hsr200, hillSigmaTheta_def,
      hillSigmaZ_def]
    simp only [not_le.mpr (by linarith : c < 200), ↓reduceIte, hillSigmaThetaElastic,
      hillSigmaZElastic, div_eq_mul_inv]; ring
  have hvms_nn : 0 ≤ vonMisesStress (Matrix.diagonal ![hillSigmaR 200 (24 / 100) c 200,
      hillSigmaTheta 200 (24 / 100) c 200, hillSigmaZ 200 (3 / 10) (24 / 100) c 200]) :=
    by rw [vonMisesStress_diagonal]; exact Real.sqrt_nonneg _
  have hur100 : hillDispR 200 (3 / 10) benchmarkShearModulus (24 / 100) c 100 = (7 / 10) *
      ((24 / 100) / ((1050 / 13) * 100)) * (c ^ 2 * (Real.sqrt 3)⁻¹) - 247 / 5250 := by
    rw [hillDispR_def, benchmarkShearModulus_eq, hsr100, div_eq_mul_inv]; ring
  have hur200 : hillDispR 200 (3 / 10) benchmarkShearModulus (24 / 100) c 200 = (7 / 10) *
      ((24 / 100) / ((1050 / 13) * 200)) * (c ^ 2 * (Real.sqrt 3)⁻¹) := by
    rw [hillDispR_def, benchmarkShearModulus_eq, hsr200, div_eq_mul_inv]; ring
  exact ⟨⟨by nlinarith [hvms_eq, hvms_nn], by nlinarith [hvms_eq, hvms_nn]⟩,
    ⟨by rw [hur100]; linarith, by rw [hur100]; linarith⟩,
    ⟨by rw [hur200]; linarith, by rw [hur200]; linarith⟩⟩

end PerfectlyPlasticCylinder
end Papers.arxiv_2405_04970
end
