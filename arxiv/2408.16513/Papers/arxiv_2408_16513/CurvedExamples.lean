module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v1), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.ChartMetrics
public import Papers.arxiv_2408_16513.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Gödel Spacetime Observer and Non-Foliation Example (Section 4.2)

This module formalizes Gödel's rotating cosmological spacetime and its comoving fluid observer in
Section 4.2 of Blixt, Jiménez Cano, and Wojnar, *Foliation-generating observers under Lorentz
transformations* (`arXiv:2408.16513v1`), using `TauCeti.Manifold.ContMDiffNondegenerateMetric`,
`TauCeti.Manifold.IsLorentzianMetric`, `ObserverField`, and `chartMetricOfMatrix` under standard
Lean axioms.

## Main declarations

* `godelDomain`, `godelMatrix`, `godelMetric`, `isLorentzianMetric_godelMetric`: Gödel's metric in
  cylindrical coordinates `(t, r, z, φ)` for `r > 0` and `Ω ≠ 0`, its determinant, Lorentzian
  `(3, 1)` signature, closed timelike `φ`-direction in the outer region `1 < sinh²(Ω r / √2)`, and
  flat cylindrical limit `Ω → 0`.
* `godelComovingObs`: the comoving observer `u = (1, 0, 0, 0)` with vanishing acceleration,
  extrinsic curvature, expansion, and shear, nonvanishing vorticity `ω_{rφ}` (Eq. (507)), and
  non-integrability of its spatial distribution on every nonempty open subset.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v1`), Section 4.2, Eqs. (500)–(509):
  `godelMatrix`, `godelMetric`, `godelMatrix_tendsto_zero`,
  `isTimelikeVector_godelMetric_phi_of_one_lt_sinh_sq`, `exists_godelDomain_closed_timelike_phi`,
  `godelComovingObs`, `godelComovingObs_accel`, `godelComovingObs_expansion`,
  `godelComovingObs_shear`, `godelComovingObs_vorticity_basis`, `godelComovingObs_vorticity_r_phi`,
  `godelComovingObs_not_isDistFoliation`, `godelComovingObs_not_isInvolutiveDistributionOn`.

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

private theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

/-! ### 1. Gödel's Spacetime (Section 4.2) -/

section Godel

/-- The open cylindrical coordinate chart domain `{x : Fin 4 → ℝ | 0 < x 1}` (`r > 0`) for Gödel's
spacetime with coordinates `(t, r, z, φ) = (x 0, x 1, x 2, x 3)`. -/
def godelDomain : TopologicalSpace.Opens (Fin 4 → ℝ) :=
  ⟨{x | 0 < x 1}, isOpen_lt continuous_const (continuous_apply 1)⟩

@[simp]
theorem mem_godelDomain {x : Fin 4 → ℝ} : x ∈ godelDomain ↔ 0 < x 1 := Iff.rfl

/-- The Gödel coordinate domain `{r > 0}` is nonempty. -/
theorem godelDomain_nonempty : (godelDomain : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![0, 1, 0, 0], by simp⟩

/-- The `4 × 4` symmetric coordinate matrix of Gödel's metric with parameter `Ω` in cylindrical
coordinates `(t, r, z, φ) = (x 0, x 1, x 2, x 3)`. -/
def godelMatrix (Ω : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-1, 0, 0, (2 / Ω) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![(2 / Ω) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2, 0, 0,
        (1 / (2 * Ω ^ 2)) *
          (Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 -
            8 * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 4)]]

theorem godelMatrix_def (Ω : ℝ) (x : Fin 4 → ℝ) :
    godelMatrix Ω x =
      Matrix.of
        ![![-1, 0, 0, (2 / Ω) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2],
          ![0, 1, 0, 0],
          ![0, 0, 1, 0],
          ![(2 / Ω) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2, 0, 0,
            (1 / (2 * Ω ^ 2)) *
              (Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 -
                8 * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 4)]] := by
  rfl

/-- Factored hyperbolic identity for the `(φ, φ)` component of `godelMatrix`:
`G_{33} = (2 / Ω²) sinh²(Ω r / √2) (1 - sinh²(Ω r / √2))`. -/
theorem godelMatrix_33_eq (Ω : ℝ) (x : Fin 4 → ℝ) :
    godelMatrix Ω x 3 3 =
      (2 / Ω ^ 2) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2 *
        (1 - Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2) := by
  let a : ℝ := Ω * x 1 / Real.sqrt 2
  have h2a : Real.sqrt 2 * Ω * x 1 = 2 * a := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    dsimp [a]
    field_simp [hne]
    rw [hsq]
    ring
  have hcosh : Real.cosh a ^ 2 = 1 + Real.sinh a ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq a]
  change (1 / (2 * Ω ^ 2)) * (Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 - 8 * Real.sinh a ^ 4) =
    (2 / Ω ^ 2) * Real.sinh a ^ 2 * (1 - Real.sinh a ^ 2)
  rw [h2a, Real.sinh_two_mul]
  calc (1 / (2 * Ω ^ 2)) * ((2 * Real.sinh a * Real.cosh a) ^ 2 - 8 * Real.sinh a ^ 4)
      = (1 / (2 * Ω ^ 2)) * (4 * Real.sinh a ^ 2 * Real.cosh a ^ 2 - 8 * Real.sinh a ^ 4) := by
        ring
    _ = (1 / (2 * Ω ^ 2)) *
          (4 * Real.sinh a ^ 2 * (1 + Real.sinh a ^ 2) - 8 * Real.sinh a ^ 4) := by rw [hcosh]
    _ = (2 / Ω ^ 2) * Real.sinh a ^ 2 * (1 - Real.sinh a ^ 2) := by ring

/-- The Gödel metric matrix is symmetric for all `Ω` and `x`. -/
theorem godelMatrix_isSymm (Ω : ℝ) (x : Fin 4 → ℝ) : (godelMatrix Ω x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Key algebraic identity `G_{33} + G_{03}² = sinh²(√2 Ω r) / (2 Ω²)` for `godelMatrix`. -/
theorem godelMatrix_33_add_03_sq (Ω : ℝ) (x : Fin 4 → ℝ) :
    godelMatrix Ω x 3 3 + (godelMatrix Ω x 0 3) ^ 2 =
      Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 / (2 * Ω ^ 2) := by
  change (1 / (2 * Ω ^ 2)) *
      (Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 - 8 * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 4) +
      ((2 / Ω) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2) ^ 2 =
    Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 / (2 * Ω ^ 2)
  by_cases hΩ : Ω = 0
  · subst hΩ; simp
  · field_simp [hΩ]; ring

/-- Determinant of the Gödel metric matrix: `det G = -sinh²(√2 Ω r) / (2 Ω²)`. -/
theorem godelMatrix_det (Ω : ℝ) (x : Fin 4 → ℝ) :
    (godelMatrix Ω x).det = -Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 / (2 * Ω ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h1 : godelMatrix Ω x 0 1 = 0 := rfl
  have h2 : godelMatrix Ω x 0 2 = 0 := rfl
  rw [h1, h2, mul_zero, mul_zero]
  simp_rw [Matrix.det_fin_three]
  simp only [godelMatrix_def, Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc_lt_iff_succ_le,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val]
  norm_num
  by_cases hΩ : Ω = 0
  · subst hΩ; simp
  · field_simp [hΩ]; ring

/-- On `godelDomain` (`r > 0`) with `Ω ≠ 0`, `det(godelMatrix Ω x) < 0`. -/
theorem godelMatrix_det_lt_zero {Ω : ℝ} (hΩ : Ω ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ godelDomain) :
    (godelMatrix Ω x).det < 0 := by
  rw [godelMatrix_det]
  have hr : 0 < x 1 := hx
  have harg : Real.sqrt 2 * Ω * x 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hΩ) hr.ne'
  have hsinh : Real.sinh (Real.sqrt 2 * Ω * x 1) ≠ 0 := mt Real.sinh_eq_zero.mp harg
  have hpos : 0 < Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2 / (2 * Ω ^ 2) :=
    div_pos (sq_pos_of_ne_zero hsinh) (mul_pos (by norm_num) (sq_pos_of_ne_zero hΩ))
  linarith [neg_div (2 * Ω ^ 2) (Real.sinh (Real.sqrt 2 * Ω * x 1) ^ 2)]

private def sinhDiv (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sinh u / u

private theorem sinh_eq_mul_sinhDiv (u : ℝ) : Real.sinh u = u * sinhDiv u := by
  by_cases hu : u = 0
  · simp [hu]
  · simp [sinhDiv, hu, mul_div_cancel₀]

private theorem tendsto_sinhDiv_zero : Tendsto sinhDiv (𝓝 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  have hne : Tendsto sinhDiv (𝓝[≠] 0) (𝓝 1) := by
    refine hd.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    simp [sinhDiv, slope_def_field, hu]
  rw [tendsto_nhds]
  intro s hs h1
  have hmem := mem_nhdsWithin_iff_eventually.mp (hne (hs.mem_nhds h1))
  filter_upwards [hmem] with u hu
  by_cases hu0 : u = 0
  · simpa [sinhDiv, hu0] using h1
  · exact hu hu0

/-- In the zero-vorticity limit `Ω → 0` (`Ω ≠ 0`), `godelMatrix Ω x` converges to the flat
4D Minkowski metric `diag(-1, 1, 1, r²)` in cylindrical coordinates `(t, r, z, φ)`. -/
theorem godelMatrix_tendsto_zero (x : Fin 4 → ℝ) :
    Tendsto (fun Ω ↦ godelMatrix Ω x) (𝓝[≠] 0) (𝓝 (Matrix.diagonal ![-1, 1, 1, x 1 ^ 2])) := by
  change Tendsto (fun Ω (i j : Fin 4) ↦ godelMatrix Ω x i j) (𝓝[≠] 0)
    (𝓝 (fun i j : Fin 4 ↦ Matrix.diagonal ![-1, 1, 1, x 1 ^ 2] i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hu : Tendsto (fun Ω : ℝ ↦ Ω * x 1 / Real.sqrt 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun Ω : ℝ ↦ Ω * x 1 / Real.sqrt 2) (𝓝 0) (𝓝 (0 * x 1 / Real.sqrt 2)) :=
      ((continuous_id.mul continuous_const).div_const _).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hsd : Tendsto (fun Ω : ℝ ↦ sinhDiv (Ω * x 1 / Real.sqrt 2)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_sinhDiv_zero.comp hu
  have hsh : Tendsto (fun Ω : ℝ ↦ Real.sinh (Ω * x 1 / Real.sqrt 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hsh0 : Tendsto (fun Ω : ℝ ↦ Real.sinh (Ω * x 1 / Real.sqrt 2))
        (𝓝[≠] 0) (𝓝 (Real.sinh 0)) := (Real.continuous_sinh.tendsto 0).comp hu
    rwa [Real.sinh_zero] at hsh0
  have h03 : Tendsto (fun Ω : ℝ ↦ (2 / Ω) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hid : Tendsto (fun Ω : ℝ ↦ Ω * x 1 ^ 2 * sinhDiv (Ω * x 1 / Real.sqrt 2) ^ 2)
        (𝓝[≠] 0) (𝓝 (0 * x 1 ^ 2 * 1 ^ 2)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).mul (hsd.pow 2)
    simp only [zero_mul] at hid
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Ω (hΩ : Ω ≠ 0)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [sinh_eq_mul_sinhDiv]
    field_simp [hΩ, hne2]
    rw [hsq2]
    ring
  have h33 : Tendsto (fun Ω : ℝ ↦ godelMatrix Ω x 3 3) (𝓝[≠] 0) (𝓝 (x 1 ^ 2)) := by
    have hid : Tendsto
        (fun Ω : ℝ ↦ x 1 ^ 2 * sinhDiv (Ω * x 1 / Real.sqrt 2) ^ 2 *
          (1 - Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2))
        (𝓝[≠] 0) (𝓝 (x 1 ^ 2 * 1 ^ 2 * (1 - 0 ^ 2))) :=
      (tendsto_const_nhds.mul (hsd.pow 2)).mul (tendsto_const_nhds.sub (hsh.pow 2))
    have hid' : Tendsto
        (fun Ω : ℝ ↦ x 1 ^ 2 * sinhDiv (Ω * x 1 / Real.sqrt 2) ^ 2 *
          (1 - Real.sinh (Ω * x 1 / Real.sqrt 2) ^ 2))
        (𝓝[≠] 0) (𝓝 (x 1 ^ 2)) := by
      convert hid using 2; ring
    refine hid'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Ω (hΩ : Ω ≠ 0)
    rw [godelMatrix_33_eq, sinh_eq_mul_sinhDiv (Ω * x 1 / Real.sqrt 2)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hΩ, hne2]
    rw [hsq2]
    ring
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact h03
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact h03
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact h33

private theorem contDiff_godelMatrix (Ω : ℝ) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun x ↦ godelMatrix Ω x i j) := by
  have hx1 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) := contDiff_coord 1
  have hs1 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sinh (Ω * x 1 / Real.sqrt 2)) :=
    Real.contDiff_sinh.comp ((contDiff_const.mul hx1).div_const _)
  have hs2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sinh (Real.sqrt 2 * Ω * x 1)) :=
    Real.contDiff_sinh.comp (contDiff_const.mul hx1)
  fin_cases i <;> fin_cases j
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.mul (hs1.pow 2)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.mul (hs1.pow 2)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.mul ((hs2.pow 2).sub (contDiff_const.mul (hs1.pow 4)))

private theorem contDiffOn_godelMatrix (Ω : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ godelMatrix Ω x i j) godelDomain :=
  (contDiff_godelMatrix Ω i j).contDiffOn

private theorem isSymm_godelMatrix_on (Ω : ℝ) :
    ∀ x ∈ godelDomain, (godelMatrix Ω x).IsSymm :=
  fun x _ ↦ godelMatrix_isSymm Ω x

private theorem det_ne_zero_godelMatrix_on {Ω : ℝ} (hΩ : Ω ≠ 0) :
    ∀ x ∈ godelDomain, (godelMatrix Ω x).det ≠ 0 :=
  fun _ hx ↦ (godelMatrix_det_lt_zero hΩ hx).ne

/-- Gödel's smooth nondegenerate metric on `godelDomain` (`r > 0`) for `Ω ≠ 0`. -/
def godelMetric (Ω : ℝ) (hΩ : Ω ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := godelDomain) :=
  chartMetricOfMatrix godelDomain (godelMatrix Ω) (contDiffOn_godelMatrix Ω)
    (isSymm_godelMatrix_on Ω) (det_ne_zero_godelMatrix_on hΩ)

/-- Evaluation of `godelMetric` on coordinate basis vectors recovers `godelMatrix`. -/
theorem godelMetric_apply_basis (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) (μ ν : Fin 4) :
    godelMetric Ω hΩ x (chartCoordBasis godelDomain x μ) (chartCoordBasis godelDomain x ν) =
      godelMatrix Ω x.1 μ ν :=
  chartMetricOfMatrix_apply_basis godelDomain (godelMatrix Ω) (contDiffOn_godelMatrix Ω)
    (isSymm_godelMatrix_on Ω) (det_ne_zero_godelMatrix_on hΩ) x μ ν

/-- Gödel's metric has Lorentzian signature `(3, 1)` everywhere on `godelDomain` for `Ω ≠ 0`. -/
theorem isLorentzianMetric_godelMetric (Ω : ℝ) (hΩ : Ω ≠ 0) :
    IsLorentzianMetric 3 (godelMetric Ω hΩ) := by
  refine isLorentzianMetric_of_frame (godelMetric Ω hΩ) fun x ↦ ?_
  let b := chartCoordBasis godelDomain x
  let c := godelMatrix Ω x.1 0 3
  let e : Fin 3 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    fun i ↦ if i = 0 then b 1 else if i = 1 then b 2 else c • b 0 + b 3
  refine ⟨b 0, e, ?_, ?_, ?_⟩
  · rw [godelMetric_apply_basis]; norm_num [godelMatrix]
  · intro i
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · change 0 < godelMetric Ω hΩ x (b 1) (b 1)
      rw [godelMetric_apply_basis]; norm_num [godelMatrix]
    · change 0 < godelMetric Ω hΩ x (b 2) (b 2)
      rw [godelMetric_apply_basis]; norm_num [godelMatrix]
    · change 0 < godelMetric Ω hΩ x (c • b 0 + b 3) (c • b 0 + b 3)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, b,
        godelMetric_apply_basis]
      have h00 : godelMatrix Ω x.1 0 0 = -1 := rfl
      have h30 : godelMatrix Ω x.1 3 0 = c := rfl
      have h03 : godelMatrix Ω x.1 0 3 = c := rfl
      rw [h00, h30, h03]
      have hsum : c * (c * (-1) + c) + (c * c + godelMatrix Ω x.1 3 3) =
          godelMatrix Ω x.1 3 3 + c ^ 2 := by ring
      rw [hsum, godelMatrix_33_add_03_sq]
      have hr : 0 < x.1 1 := x.2
      have harg : Real.sqrt 2 * Ω * x.1 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hΩ) hr.ne'
      have hsinh : Real.sinh (Real.sqrt 2 * Ω * x.1 1) ≠ 0 := mt Real.sinh_eq_zero.mp harg
      exact div_pos (sq_pos_of_ne_zero hsinh) (mul_pos (by norm_num) (sq_pos_of_ne_zero hΩ))
    · omega
  · intro i j hij
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact (hij rfl).elim
    · change godelMetric Ω hΩ x (b 1) (b 2) = 0
      rw [godelMetric_apply_basis]; rfl
    · change godelMetric Ω hΩ x (b 1) (c • b 0 + b 3) = 0
      simp only [map_add, map_smul, smul_eq_mul, b, godelMetric_apply_basis]
      norm_num [godelMatrix]
    · omega
    · change godelMetric Ω hΩ x (b 2) (b 1) = 0
      rw [godelMetric_apply_basis]; rfl
    · exact (hij rfl).elim
    · change godelMetric Ω hΩ x (b 2) (c • b 0 + b 3) = 0
      simp only [map_add, map_smul, smul_eq_mul, b, godelMetric_apply_basis]
      norm_num [godelMatrix]
    · omega
    · change godelMetric Ω hΩ x (c • b 0 + b 3) (b 1) = 0
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, b, godelMetric_apply_basis]
      norm_num [godelMatrix]
    · change godelMetric Ω hΩ x (c • b 0 + b 3) (b 2) = 0
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, b, godelMetric_apply_basis]
      norm_num [godelMatrix]
    · exact (hij rfl).elim
    · omega
    · omega
    · omega
    · omega
    · omega

/-- In the outer Gödel region `1 < sinh²(Ω r / √2)`, the angular coordinate basis vector `∂_φ` is
timelike (`g(∂_φ, ∂_φ) < 0`), reflecting the presence of closed timelike `φ`-orbits when `φ` is
periodic. -/
theorem isTimelikeVector_godelMetric_phi_of_one_lt_sinh_sq {Ω : ℝ} (hΩ : Ω ≠ 0)
    {x : godelDomain} (hx : 1 < Real.sinh (Ω * x.1 1 / Real.sqrt 2) ^ 2) :
    IsTimelikeVector (godelMetric Ω hΩ) x (chartCoordBasis godelDomain x 3) := by
  rw [isTimelikeVector_iff, godelMetric_apply_basis, godelMatrix_33_eq]
  have h1 : 0 < (2 / Ω ^ 2) * Real.sinh (Ω * x.1 1 / Real.sqrt 2) ^ 2 :=
    mul_pos (div_pos (by norm_num) (sq_pos_of_ne_zero hΩ)) (by linarith)
  nlinarith

/-- Non-vacuity of the outer Gödel region: for every `Ω ≠ 0`, there exists a point `x` in
`godelDomain` with `1 < sinh²(Ω r / √2)` where `∂_φ` is timelike. -/
theorem exists_godelDomain_closed_timelike_phi (Ω : ℝ) (hΩ : Ω ≠ 0) :
    ∃ x : godelDomain,
      1 < Real.sinh (Ω * x.1 1 / Real.sqrt 2) ^ 2 ∧
        IsTimelikeVector (godelMetric Ω hΩ) x (chartCoordBasis godelDomain x 3) := by
  have hΩ_abs : 0 < |Ω| := abs_pos.mpr hΩ
  have hr : 0 < 2 * Real.sqrt 2 / |Ω| := by positivity
  let x : godelDomain := ⟨![0, 2 * Real.sqrt 2 / |Ω|, 0, 0], hr⟩
  have hsinh2 : 1 < Real.sinh 2 := by
    rw [Real.sinh_eq]
    have hexp2 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hexp_neg2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hsq : 1 < Real.sinh (Ω * x.1 1 / Real.sqrt 2) ^ 2 := by
    have hx1 : x.1 1 = 2 * Real.sqrt 2 / |Ω| := rfl
    rw [hx1]
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have harg : Ω * (2 * Real.sqrt 2 / |Ω|) / Real.sqrt 2 = 2 * (Ω / |Ω|) := by
      field_simp [hne2, hΩ_abs.ne']
    rw [harg]
    rcases lt_or_gt_of_ne hΩ with hlt | hgt
    · rw [abs_of_neg hlt, div_neg, div_self hΩ, mul_neg_one, Real.sinh_neg, neg_sq]
      nlinarith
    · rw [abs_of_pos hgt, div_self hΩ, mul_one]
      nlinarith
  exact ⟨x, hsq, isTimelikeVector_godelMetric_phi_of_one_lt_sinh_sq hΩ hsq⟩

private def godelComovingVec : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ ↦ ![1, 0, 0, 0]

private theorem contDiffOn_godelComovingVec (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ godelComovingVec x i) godelDomain :=
  contDiffOn_const

/-- The comoving fluid observer `u = (1, 0, 0, 0) = ∂_t` in Gödel's spacetime. -/
def godelComovingObs (Ω : ℝ) (hΩ : Ω ≠ 0) : ObserverField (godelMetric Ω hΩ) where
  toContMDiffSection := chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec
  norm_sq x := by
    change godelMetric Ω hΩ x
        (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec x)
        (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec x) = -1
    rw [godelMetric, chartMetricOfMatrix_apply, chartTangentEquiv_chartVecSection]
    simp [Fin.sum_univ_four, godelComovingVec, godelMatrix]

@[simp]
theorem godelComovingObs_coords (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    chartTangentEquiv godelDomain x (godelComovingObs Ω hΩ x) = ![1, 0, 0, 0] :=
  chartTangentEquiv_chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec x

theorem godelComovingObs_eq_basis_zero (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    godelComovingObs Ω hΩ x = chartCoordBasis godelDomain x 0 := by
  apply (chartTangentEquiv godelDomain x).injective
  rw [godelComovingObs_coords, chartTangentEquiv_chartCoordBasis]
  ext i; fin_cases i <;> simp

private theorem partialDeriv_godelMatrix_ne_one (Ω : ℝ) {μ ν α : Fin 4} (hα : α ≠ 1)
    (x : Fin 4 → ℝ) :
    partialDeriv (fun y ↦ godelMatrix Ω y μ ν) α x = 0 := by
  have hd : DifferentiableAt ℝ (fun y ↦ godelMatrix Ω y μ ν) x :=
    (contDiff_godelMatrix Ω μ ν).differentiable (by simp) x
  refine partialDeriv_eq_zero_of_independent hd (Filter.Eventually.of_forall fun t ↦ ?_)
  have hup : Function.update x α t 1 = x 1 := Function.update_of_ne hα.symm t x
  fin_cases μ <;> fin_cases ν <;>
    simp [godelMatrix_def, hup]

/-- The comoving observer in Gödel's spacetime has vanishing acceleration (is geodesic). -/
@[simp]
theorem godelComovingObs_accel (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    (godelComovingObs Ω hΩ).accel x = 0 := by
  refine ((godelMetric Ω hΩ).nondegenerate x).1 _ fun w ↦ ?_
  change godelMetric Ω hΩ x ((godelComovingObs Ω hΩ).accel x) w = 0
  rw [tangent_eq_sum_chartCoordBasis godelDomain x w, map_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_eq_zero]
  right
  rw [ObserverField.accel_def, godelComovingObs_eq_basis_zero]
  change (godelMetric Ω hΩ) x
      ((godelMetric Ω hΩ).leviCivitaConnection
        (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec) x
        (chartCoordBasis godelDomain x 0))
      (chartCoordBasis godelDomain x μ) = 0
  rw [godelMetric, chartMetricOfMatrix_covDeriv_basis]
  have hpG0 (α : Fin 4) : partialDeriv (fun y ↦ godelMatrix Ω y μ α) 0 x.1 = 0 :=
    partialDeriv_godelMatrix_ne_one Ω (by decide) x.1
  have hp00 : partialDeriv (fun y ↦ godelMatrix Ω y 0 0) μ x.1 = 0 :=
    partialDeriv_const (-1) μ x.1
  simp [Fin.sum_univ_four, godelComovingVec, hpG0, hp00]

/-- The comoving observer in Gödel's spacetime has vanishing extrinsic curvature tensor `K = 0`. -/
@[simp]
theorem godelComovingObs_extrinsicCurv (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    (godelComovingObs Ω hΩ).extrinsicCurv x = 0 := by
  refine LinearMap.BilinForm.ext_basis (chartCoordBasis godelDomain x) fun μ ν ↦ ?_
  rw [LinearMap.zero_apply, LinearMap.zero_apply, ObserverField.extrinsicCurv_apply]
  simp only [godelComovingObs_accel, map_zero, zero_apply, zero_mul, add_zero]
  change (2⁻¹ : ℝ) *
      ((godelMetric Ω hΩ) x
          ((godelMetric Ω hΩ).leviCivitaConnection
            (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec) x
            (chartCoordBasis godelDomain x ν))
          (chartCoordBasis godelDomain x μ) +
        (godelMetric Ω hΩ) x
          ((godelMetric Ω hΩ).leviCivitaConnection
            (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec) x
            (chartCoordBasis godelDomain x μ))
          (chartCoordBasis godelDomain x ν)) = 0
  rw [godelMetric, chartMetricOfMatrix_covDeriv_add_comm]
  have hpG0 : partialDeriv (fun y ↦ godelMatrix Ω y μ ν) 0 x.1 = 0 :=
    partialDeriv_godelMatrix_ne_one Ω (by decide) x.1
  simp [Fin.sum_univ_four, godelComovingVec, hpG0]

/-- The comoving observer in Gödel's spacetime is expansion-free (`Θ = 0`). -/
@[simp]
theorem godelComovingObs_expansion (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    (godelComovingObs Ω hΩ).expansion x = 0 := by
  rw [← (godelComovingObs Ω hΩ).metricTrace_extrinsicCurv x, godelComovingObs_extrinsicCurv,
    LinearMap.BilinForm.metricTrace_zero]

/-- The comoving observer in Gödel's spacetime is shear-free (`σ = 0`). -/
@[simp]
theorem godelComovingObs_shear (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    (godelComovingObs Ω hΩ).shear x = 0 := by
  ext v w
  rw [ObserverField.shear_apply, ← ObserverField.extrinsicCurv_apply,
    godelComovingObs_extrinsicCurv, godelComovingObs_expansion]
  simp

/-- The spatial distribution of the comoving observer in Gödel's spacetime is geodesic (`S = 0`). -/
theorem godelComovingObs_isDistGeodesic (Ω : ℝ) (hΩ : Ω ≠ 0) :
    (godelComovingObs Ω hΩ).almostProduct.IsDistGeodesic :=
  ((godelComovingObs Ω hΩ).spatialDist_isDistGeodesic_iff).mpr
    ⟨godelComovingObs_shear Ω hΩ, godelComovingObs_expansion Ω hΩ⟩

private theorem partialDeriv_godelMatrix_30_one {Ω : ℝ} (hΩ : Ω ≠ 0) (x : Fin 4 → ℝ) :
    partialDeriv (fun y ↦ (2 / Ω) * Real.sinh (Ω * y 1 / Real.sqrt 2) ^ 2) 1 x =
      Real.sqrt 2 * Real.sinh (Real.sqrt 2 * Ω * x 1) := by
  let φ : ℝ → ℝ := fun r ↦ (2 / Ω) * Real.sinh (Ω * r / Real.sqrt 2) ^ 2
  have hlin : HasDerivAt (fun r : ℝ ↦ Ω * r / Real.sqrt 2) (Ω / Real.sqrt 2) (x 1) := by
    simpa [mul_one] using ((hasDerivAt_id (x 1)).const_mul Ω).div_const (Real.sqrt 2)
  have hsh : HasDerivAt (fun r : ℝ ↦ Real.sinh (Ω * r / Real.sqrt 2))
      (Real.cosh (Ω * x 1 / Real.sqrt 2) * (Ω / Real.sqrt 2)) (x 1) :=
    (Real.hasDerivAt_sinh _).comp (x 1) hlin
  have hsq : HasDerivAt (fun r : ℝ ↦ Real.sinh (Ω * r / Real.sqrt 2) ^ 2)
      ((2 : ℕ) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ (2 - 1) *
        (Real.cosh (Ω * x 1 / Real.sqrt 2) * (Ω / Real.sqrt 2))) (x 1) :=
    hsh.pow 2
  have hφ : HasDerivAt φ
      ((2 / Ω) * ((2 : ℕ) * Real.sinh (Ω * x 1 / Real.sqrt 2) ^ (2 - 1) *
        (Real.cosh (Ω * x 1 / Real.sqrt 2) * (Ω / Real.sqrt 2)))) (x 1) :=
    hsq.const_mul (2 / Ω)
  have hp : partialDeriv (fun y : Fin 4 → ℝ ↦ φ (y 1)) 1 x = deriv φ (x 1) := by
    simpa using partialDeriv_comp_proj (ν := (1 : Fin 4)) (μ := (1 : Fin 4)) (x := x)
      hφ.differentiableAt
  rw [hp, hφ.deriv]
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2a : Real.sqrt 2 * Ω * x 1 = 2 * (Ω * x 1 / Real.sqrt 2) := by
    field_simp [hne2]
    rw [hsq2]
    ring
  rw [h2a, Real.sinh_two_mul]
  field_simp [hΩ, hne2]
  rw [hsq2]
  ring

/-- Full coordinate basis evaluation of the vorticity tensor `ω_{μν}` of `godelComovingObs`:
`ω_{13} = -sinh(√2 Ω r) / √2`, `ω_{31} = sinh(√2 Ω r) / √2`, and all other pairs vanish. -/
theorem godelComovingObs_vorticity_basis (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) (μ ν : Fin 4) :
    (godelComovingObs Ω hΩ).vorticity x
        (chartCoordBasis godelDomain x μ) (chartCoordBasis godelDomain x ν) =
      if μ = 1 ∧ ν = 3 then -Real.sinh (Real.sqrt 2 * Ω * x.1 1) / Real.sqrt 2
      else if μ = 3 ∧ ν = 1 then Real.sinh (Real.sqrt 2 * Ω * x.1 1) / Real.sqrt 2
      else 0 := by
  rw [ObserverField.vorticity_apply]
  simp only [godelComovingObs_accel, map_zero, zero_apply, zero_mul, add_zero, sub_zero]
  change (2⁻¹ : ℝ) *
      ((godelMetric Ω hΩ) x
          ((godelMetric Ω hΩ).leviCivitaConnection
            (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec) x
            (chartCoordBasis godelDomain x ν))
          (chartCoordBasis godelDomain x μ) -
        (godelMetric Ω hΩ) x
          ((godelMetric Ω hΩ).leviCivitaConnection
            (chartVecSection godelDomain godelComovingVec contDiffOn_godelComovingVec) x
            (chartCoordBasis godelDomain x μ))
          (chartCoordBasis godelDomain x ν)) = _
  rw [godelMetric, chartMetricOfMatrix_covDeriv_sub_comm]
  have hlow (α : Fin 4) : lowerVec (godelMatrix Ω) godelComovingVec α =
      fun y ↦ godelMatrix Ω y α 0 := by
    funext y
    simp [lowerVec_apply, Fin.sum_univ_four, godelComovingVec]
  rw [hlow μ, hlow ν]
  have hd30 : partialDeriv (fun y ↦ godelMatrix Ω y 3 0) 1 x.1 =
      Real.sqrt 2 * Real.sinh (Real.sqrt 2 * Ω * x.1 1) :=
    partialDeriv_godelMatrix_30_one hΩ x.1
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne1 (α β γ : Fin 4) (hγ : γ ≠ 1) :
      partialDeriv (fun y ↦ godelMatrix Ω y α β) γ x.1 = 0 :=
    partialDeriv_godelMatrix_ne_one Ω hγ x.1
  fin_cases μ <;> fin_cases ν <;> dsimp only
  · simp [godelMatrix_def]
  · simp [godelMatrix_def]
  · simp [godelMatrix_def]
  · simp [hne1]
  · simp [godelMatrix_def]
  · simp [godelMatrix_def]
  · simp [godelMatrix_def]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, and_self, ↓reduceIte]
    rw [hne1 _ 0 _ (by decide), hd30]
    field_simp [hne2]
    linear_combination -Real.sinh (Real.sqrt 2 * Ω * x.1 1) * hmul2
  · simp [godelMatrix_def]
  · simp [godelMatrix_def]
  · simp [godelMatrix_def]
  · simp [hne1]
  · simp [hne1]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self]
    rw [hd30, hne1 _ 0 _ (by decide)]
    field_simp [hne2]
    linear_combination Real.sinh (Real.sqrt 2 * Ω * x.1 1) * hmul2
  · simp [hne1]
  · simp [godelMatrix_def]

/-- Nonvanishing `(r, φ)` component of the vorticity tensor of `godelComovingObs`:
`ω_{rφ} = -sinh(√2 Ω r) / √2`. -/
theorem godelComovingObs_vorticity_r_phi (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    (godelComovingObs Ω hΩ).vorticity x
        (chartCoordBasis godelDomain x 1) (chartCoordBasis godelDomain x 3) =
      -Real.sinh (Real.sqrt 2 * Ω * x.1 1) / Real.sqrt 2 := by
  rw [godelComovingObs_vorticity_basis]
  simp

/-- At every point `x` of `godelDomain` (`r > 0`) with `Ω ≠ 0`, the vorticity tensor of
`godelComovingObs` is nonzero. -/
theorem godelComovingObs_vorticity_ne_zero (Ω : ℝ) (hΩ : Ω ≠ 0) (x : godelDomain) :
    (godelComovingObs Ω hΩ).vorticity x ≠ 0 := by
  intro h0
  have hval := congrArg
    (fun B ↦ B (chartCoordBasis godelDomain x 1) (chartCoordBasis godelDomain x 3)) h0
  rw [godelComovingObs_vorticity_r_phi, LinearMap.zero_apply, LinearMap.zero_apply,
    div_eq_zero_iff, neg_eq_zero, Real.sinh_eq_zero] at hval
  have hr : 0 < x.1 1 := x.2
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : Real.sqrt 2 * Ω * x.1 1 ≠ 0 := mul_ne_zero (mul_ne_zero hne2 hΩ) hr.ne'
  exact hval.elim harg hne2

/-- The spatial distribution of `godelComovingObs` does not define a foliation (`A ≠ 0`). -/
theorem godelComovingObs_not_isDistFoliation (Ω : ℝ) (hΩ : Ω ≠ 0) :
    ¬ (godelComovingObs Ω hΩ).almostProduct.IsDistFoliation := by
  rw [(godelComovingObs Ω hΩ).spatialDist_isDistFoliation_iff]
  intro h
  exact godelComovingObs_vorticity_ne_zero Ω hΩ ⟨![0, 1, 0, 0], by simp⟩ (h _)

/-- The spatial distribution of `godelComovingObs` is not involutive on `godelDomain`. -/
theorem godelComovingObs_not_isInvolutiveDistribution (Ω : ℝ) (hΩ : Ω ≠ 0) :
    ¬ IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (godelComovingObs Ω hΩ).spatialDist := by
  rw [(godelComovingObs Ω hΩ).spatialDist_isInvolutiveDistribution_iff]
  intro h
  exact godelComovingObs_vorticity_ne_zero Ω hΩ ⟨![0, 1, 0, 0], by simp⟩ (h _)

/-- Pairing of an observer `u` with the Lie bracket of two differentiable spatial vector fields
recovers twice the vorticity `2 ω(V, W)`. -/
private theorem metric_mlieBracket_eq_two_vorticity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (u : ObserverField g) {V W : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVD : ∀ y, V y ∈ u.spatialDist y) (hWD : ∀ y, W y ∈ u.spatialDist y) :
    g x (u x) (mlieBracket I V W x) = 2 * u.vorticity x (V x) (W x) := by
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hbr : mlieBracket I V W x =
      g.leviCivitaConnection W x (V x) - g.leviCivitaConnection V x (W x) :=
    ((CovariantDerivative.isTorsionFree_iff _).mp ht hV hW).symm
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hdW := hmc.mvfderiv_eq (u.mdifferentiableAt x) hW (V x)
  have hdV := hmc.mvfderiv_eq (u.mdifferentiableAt x) hV (W x)
  have hW0 : (fun y ↦ g y (u y) (W y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ (u.mem_spatialDist_iff).mp (hWD y)
  have hV0 : (fun y ↦ g y (u y) (V y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ (u.mem_spatialDist_iff).mp (hVD y)
  rw [hW0, mvfderiv_const, zero_apply] at hdW
  rw [hV0, mvfderiv_const, zero_apply] at hdV
  have huV : g x (u x) (V x) = 0 := (u.mem_spatialDist_iff).mp (hVD x)
  have huW : g x (u x) (W x) = 0 := (u.mem_spatialDist_iff).mp (hWD x)
  rw [hbr, map_sub, u.vorticity_apply, huV, huW]
  linarith

/-- Even locally on **any** nonempty open subset `U ⊆ godelDomain`, the spatial distribution of
`godelComovingObs` fails to be involutive (`¬ IsInvolutiveDistributionOn`). -/
theorem godelComovingObs_not_isInvolutiveDistributionOn (Ω : ℝ) (hΩ : Ω ≠ 0)
    {U : Set godelDomain} (hU : IsOpen U) (hUne : U.Nonempty) :
    ¬ IsInvolutiveDistributionOn 𝓘(ℝ, Fin 4 → ℝ) (godelComovingObs Ω hΩ).spatialDist U := by
  intro hinv
  obtain ⟨x, hxU⟩ := hUne
  let V := chartCoordSection godelDomain 1
  let Wvec : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ ![godelMatrix Ω y 0 3, 0, 0, 1]
  have hW_cd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun y ↦ Wvec y i) godelDomain := by
    intro i
    fin_cases i
    · exact contDiffOn_godelMatrix Ω 0 3
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
  let W := chartVecSection godelDomain Wvec hW_cd
  have hVD : ∀ y : godelDomain, V y ∈ (godelComovingObs Ω hΩ).spatialDist y := by
    intro y
    rw [ObserverField.mem_spatialDist_iff, godelComovingObs_eq_basis_zero,
      chartCoordSection_apply, godelMetric_apply_basis]
    rfl
  have hWD : ∀ y : godelDomain, W y ∈ (godelComovingObs Ω hΩ).spatialDist y := by
    intro y
    rw [ObserverField.mem_spatialDist_iff, godelComovingObs_eq_basis_zero]
    rw [godelMetric, chartMetricOfMatrix_apply, chartTangentEquiv_chartCoordBasis,
      chartTangentEquiv_chartVecSection]
    simp only [Fin.sum_univ_four, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      Wvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, godelMatrix_def,
      Matrix.of_apply]
    ring
  have hV_on : MDifferentiableOn 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
      (fun y : godelDomain ↦ TotalSpace.mk' (Fin 4 → ℝ) y (V y)) U :=
    fun y _ ↦ (mdifferentiableAt_chartCoordSection godelDomain 1 y).mdifferentiableWithinAt
  have hW_on : MDifferentiableOn 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ))
      (fun y : godelDomain ↦ TotalSpace.mk' (Fin 4 → ℝ) y (W y)) U :=
    fun y _ ↦ (mdifferentiableAt_chartVecSection godelDomain Wvec hW_cd y).mdifferentiableWithinAt
  have hmem := hinv.mlieBracket_mem hU Subset.rfl hV_on hW_on (fun y _ ↦ hVD y) (fun y _ ↦ hWD y)
    hxU
  have hpair0 : godelMetric Ω hΩ x (godelComovingObs Ω hΩ x)
      (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) V W x) = 0 :=
    ((godelComovingObs Ω hΩ).mem_spatialDist_iff).mp hmem
  rw [metric_mlieBracket_eq_two_vorticity (godelComovingObs Ω hΩ)
    (mdifferentiableAt_chartCoordSection godelDomain 1 x)
    (mdifferentiableAt_chartVecSection godelDomain Wvec hW_cd x) hVD hWD] at hpair0
  have hWx : W x = godelMatrix Ω x.1 0 3 • godelComovingObs Ω hΩ x +
      chartCoordBasis godelDomain x 3 := by
    apply (chartTangentEquiv godelDomain x).injective
    rw [chartTangentEquiv_chartVecSection, map_add, map_smul, godelComovingObs_coords,
      chartTangentEquiv_chartCoordBasis]
    ext i; fin_cases i <;> simp [Wvec]
  rw [chartCoordSection_apply, hWx, map_add, map_smul, smul_eq_mul,
    (godelComovingObs Ω hΩ).vorticity_apply_self_right, mul_zero, zero_add,
    godelComovingObs_vorticity_r_phi] at hpair0
  have hr : 0 < x.1 1 := x.2
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : Real.sqrt 2 * Ω * x.1 1 ≠ 0 := mul_ne_zero (mul_ne_zero hne2 hΩ) hr.ne'
  have hsinh : Real.sinh (Real.sqrt 2 * Ω * x.1 1) ≠ 0 := mt Real.sinh_eq_zero.mp harg
  have hne : 2 * (-Real.sinh (Real.sqrt 2 * Ω * x.1 1) / Real.sqrt 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.mpr hsinh) hne2)
  exact hne hpair0

end Godel

end Papers.arxiv_2408_16513
