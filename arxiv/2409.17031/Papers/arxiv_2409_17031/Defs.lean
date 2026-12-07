module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v2), https://arxiv.org/abs/2409.17031v2, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Black Hole with Weakly Coupled Global Monopole Charge: Core Definitions

Core parameter space, metric functions, cubic polynomials, gravitational effective potential, and
angular orbital polynomials for the black hole with weakly nonminimally coupled global monopole
charge.

## Main declarations

- `MonopoleBHParams`, `typicalMonopoleParams`, `schwarzschildParams`: parameter space and
  canonical monopole and Schwarzschild instances.
- `MonopoleBHParams.schwarzschildRadius`, `MonopoleBHParams.delta`,
  `MonopoleBHParams.charRadius`, `MonopoleBHParams.deltaCrit`, `MonopoleBHParams.alphaStar`,
  `MonopoleBHParams.alphaSBH`: derived physical parameters.
- `MonopoleBHParams.invMetricA`, `MonopoleBHParams.metricA`, `MonopoleBHParams.lapseB`:
  static spherically symmetric metric functions and their radial derivatives.
- `MonopoleBHParams.horizonCubic`, `MonopoleBHParams.redshiftCubic`,
  `MonopoleBHParams.photonCubic`: cubic polynomials for horizons, infinite-redshift surfaces,
  and the photon sphere.
- `MonopoleBHParams.effectivePotential`, `MonopoleBHParams.nullEffectivePotential`,
  `MonopoleBHParams.orbitalPolyEight`, `MonopoleBHParams.orbitalPolyFour`: effective potentials
  and angular orbital polynomials.

## Source correspondence

Formalized from `arXiv:2409.17031v2` (`Article_main.tex`, `sec:overview`, `sec:dynamics`,
`subsec:angular`): metric functions (`eq:A(r)`, `eq:B(r)`), effective potential (`eq:V(r)_0`,
`eq:drdphi_0`), and orbital polynomials (`eq:drdphi_1`).

## Formalization Notes

In `arXiv:2409.17031v2` (`subsec:angular`, `\bar{a}_3` of `\mathcal{P}_4(r)`), the cubic
coefficient is printed as `15 r_s \alpha b^2 (1 - \delta)` instead of `-r_s b^2`.
`MonopoleBHParams.orbitalPolyFour` uses `-p.schwarzschildRadius * b ^ 2` so that
`\mathcal{P}_4(r) = b^2 r^4 B(r)` holds identically.
-/

public section

namespace Papers.arxiv_2409_17031

open Polynomial

noncomputable section

/-- Parameters for a static spherically symmetric black hole with weakly nonminimally coupled
global monopole charge: `mass > 0`, deficit solid angle `deficit ∈ [0, 1)`, and coupling
`coupling`. -/
@[ext]
structure MonopoleBHParams where
  /-- Black hole mass parameter. -/
  mass : ℝ
  /-- Deficit solid angle parameter (`0 ≤ deficit < 1`). -/
  deficit : ℝ
  /-- Nonminimal matter-curvature coupling constant. -/
  coupling : ℝ
  /-- Positivity of the black hole mass. -/
  mass_pos : 0 < mass
  /-- Nonnegativity of the deficit solid angle. -/
  deficit_nonneg : 0 ≤ deficit
  /-- Sub-Planckian deficit bound ensuring `0 < 1 - deficit`. -/
  deficit_lt_one : deficit < 1

/-- Canonical non-degenerate monopole black hole parameters (`M = 1`, `Δ = 3/10`, `α = 1/5`). -/
def typicalMonopoleParams : MonopoleBHParams where
  mass := 1
  deficit := 3 / 10
  coupling := 1 / 5
  mass_pos := one_pos
  deficit_nonneg := by norm_num
  deficit_lt_one := by norm_num

theorem typicalMonopoleParams_def :
    typicalMonopoleParams = ⟨1, 3 / 10, 1 / 5, one_pos, by norm_num, by norm_num⟩ := by rfl
@[simp] theorem typicalMonopoleParams_mass : typicalMonopoleParams.mass = 1 := by rfl
@[simp] theorem typicalMonopoleParams_deficit : typicalMonopoleParams.deficit = 3 / 10 := by rfl
@[simp] theorem typicalMonopoleParams_coupling : typicalMonopoleParams.coupling = 1 / 5 := by rfl

/-- Schwarzschild black hole limit (`deficit = 0`, `coupling = 0`) for any positive mass. -/
def schwarzschildParams (M : ℝ) (hM : 0 < M) : MonopoleBHParams where
  mass := M
  deficit := 0
  coupling := 0
  mass_pos := hM
  deficit_nonneg := le_rfl
  deficit_lt_one := zero_lt_one

theorem schwarzschildParams_def (M : ℝ) (hM : 0 < M) :
    schwarzschildParams M hM = ⟨M, 0, 0, hM, le_rfl, zero_lt_one⟩ := by rfl
@[simp] theorem schwarzschildParams_mass (M : ℝ) (hM : 0 < M) :
    (schwarzschildParams M hM).mass = M := by rfl
@[simp] theorem schwarzschildParams_deficit (M : ℝ) (hM : 0 < M) :
    (schwarzschildParams M hM).deficit = 0 := by rfl
@[simp] theorem schwarzschildParams_coupling (M : ℝ) (hM : 0 < M) :
    (schwarzschildParams M hM).coupling = 0 := by rfl

namespace MonopoleBHParams

/-- Schwarzschild radius `2 * M`. -/
def schwarzschildRadius (p : MonopoleBHParams) : ℝ := 2 * p.mass
theorem schwarzschildRadius_def :
    MonopoleBHParams.schwarzschildRadius = fun p ↦ 2 * p.mass := by rfl
@[simp] theorem schwarzschildRadius_apply (p : MonopoleBHParams) :
    p.schwarzschildRadius = 2 * p.mass := by rfl

/-- Positivity of the Schwarzschild radius. -/
theorem schwarzschildRadius_pos (p : MonopoleBHParams) : 0 < p.schwarzschildRadius := by
  simpa [schwarzschildRadius_apply] using mul_pos two_pos p.mass_pos

/-- Non-vanishing of the Schwarzschild radius. -/
theorem schwarzschildRadius_ne_zero (p : MonopoleBHParams) : p.schwarzschildRadius ≠ 0 :=
  p.schwarzschildRadius_pos.ne'

/-- Dimensionless deficit factor `1 - deficit`. -/
def delta (p : MonopoleBHParams) : ℝ := 1 - p.deficit
theorem delta_def : MonopoleBHParams.delta = fun p ↦ 1 - p.deficit := by rfl
@[simp] theorem delta_apply (p : MonopoleBHParams) : p.delta = 1 - p.deficit := by rfl

/-- Positivity of the dimensionless deficit factor. -/
theorem delta_pos (p : MonopoleBHParams) : 0 < p.delta := by
  rw [delta_apply]; linarith [p.deficit_lt_one]

/-- Non-vanishing of the dimensionless deficit factor. -/
theorem delta_ne_zero (p : MonopoleBHParams) : p.delta ≠ 0 := p.delta_pos.ne'

/-- Upper bound `delta ≤ 1`. -/
theorem delta_le_one (p : MonopoleBHParams) : p.delta ≤ 1 := by
  rw [delta_apply]; linarith [p.deficit_nonneg]

/-- Identity `1 - delta = deficit`. -/
theorem one_sub_delta (p : MonopoleBHParams) : 1 - p.delta = p.deficit := by
  rw [delta_apply]; ring

/-- Characterization of the Schwarzschild deficit value `delta = 1`. -/
theorem delta_eq_one_iff (p : MonopoleBHParams) : p.delta = 1 ↔ p.deficit = 0 := by
  rw [delta_apply]; constructor <;> intro h <;> linarith

/-- Characteristic coupling length scale `sqrt (42 * |coupling| * (1 - delta) * delta)`. -/
def charRadius (p : MonopoleBHParams) : ℝ :=
  Real.sqrt (42 * |p.coupling| * (1 - p.delta) * p.delta)
theorem charRadius_def :
    MonopoleBHParams.charRadius =
      fun p ↦ Real.sqrt (42 * |p.coupling| * (1 - p.delta) * p.delta) := by rfl
@[simp] theorem charRadius_apply (p : MonopoleBHParams) :
    p.charRadius = Real.sqrt (42 * |p.coupling| * (1 - p.delta) * p.delta) := by rfl

/-- Nonnegativity of the characteristic length scale. -/
theorem charRadius_nonneg (p : MonopoleBHParams) : 0 ≤ p.charRadius := Real.sqrt_nonneg _

/-- Squared characteristic coupling length scale. -/
theorem charRadius_sq (p : MonopoleBHParams) :
    p.charRadius ^ 2 = 42 * |p.coupling| * (1 - p.delta) * p.delta := by
  rw [charRadius_apply]
  refine Real.sq_sqrt ?_
  have h1 : 0 ≤ 1 - p.delta := by rw [p.one_sub_delta]; exact p.deficit_nonneg
  have h2 : 0 ≤ p.delta := p.delta_pos.le
  positivity

/-- Critical dimensionless deficit parameter `14 / 27`. -/
def deltaCrit : ℝ := 14 / 27
theorem deltaCrit_def : deltaCrit = 14 / 27 := by rfl
@[simp] theorem deltaCrit_eq : deltaCrit = 14 / 27 := by rfl

/-- Critical coupling `4 * M^2 / 5` where the horizon radius matches `2 * M`. -/
def alphaStar (p : MonopoleBHParams) : ℝ := 4 * p.mass ^ 2 / 5
theorem alphaStar_def : MonopoleBHParams.alphaStar = fun p ↦ 4 * p.mass ^ 2 / 5 := by rfl
@[simp] theorem alphaStar_apply (p : MonopoleBHParams) :
    p.alphaStar = 4 * p.mass ^ 2 / 5 := by rfl

/-- Positivity of `alphaStar`. -/
theorem alphaStar_pos (p : MonopoleBHParams) : 0 < p.alphaStar := by
  rw [alphaStar_apply]; have := p.mass_pos; positivity

/-- Critical coupling `3 * M^2 / 5` where the photon sphere radius matches `3 * M`. -/
def alphaSBH (p : MonopoleBHParams) : ℝ := 3 * p.mass ^ 2 / 5
theorem alphaSBH_def : MonopoleBHParams.alphaSBH = fun p ↦ 3 * p.mass ^ 2 / 5 := by rfl
@[simp] theorem alphaSBH_apply (p : MonopoleBHParams) :
    p.alphaSBH = 3 * p.mass ^ 2 / 5 := by rfl

/-- Positivity of `alphaSBH`. -/
theorem alphaSBH_pos (p : MonopoleBHParams) : 0 < p.alphaSBH := by
  rw [alphaSBH_apply]; have := p.mass_pos; positivity

/-- Inverse radial metric component `g^{rr} = A(r)^{-1}` in the weak-coupling regime. -/
def invMetricA (p : MonopoleBHParams) (r : ℝ) : ℝ :=
  p.delta - p.schwarzschildRadius / r + 14 * p.coupling * p.deficit / r ^ 2 -
    18 * p.coupling * p.deficit * p.mass / r ^ 3
theorem invMetricA_def :
    MonopoleBHParams.invMetricA = fun p r ↦
      p.delta - p.schwarzschildRadius / r + 14 * p.coupling * p.deficit / r ^ 2 -
        18 * p.coupling * p.deficit * p.mass / r ^ 3 := by rfl
@[simp] theorem invMetricA_apply (p : MonopoleBHParams) (r : ℝ) :
    p.invMetricA r =
      p.delta - p.schwarzschildRadius / r + 14 * p.coupling * p.deficit / r ^ 2 -
        18 * p.coupling * p.deficit * p.mass / r ^ 3 := by rfl

/-- Radial metric component `A(r) = (A(r)^{-1})^{-1}`. -/
def metricA (p : MonopoleBHParams) (r : ℝ) : ℝ := (p.invMetricA r)⁻¹
theorem metricA_def : MonopoleBHParams.metricA = fun p r ↦ (p.invMetricA r)⁻¹ := by rfl
@[simp] theorem metricA_apply (p : MonopoleBHParams) (r : ℝ) :
    p.metricA r = (p.invMetricA r)⁻¹ := by rfl

/-- Temporal lapse function `B(r) = -g_{tt}` in the weak-coupling regime. -/
def lapseB (p : MonopoleBHParams) (r : ℝ) : ℝ :=
  p.delta - p.schwarzschildRadius / r + 20 * p.coupling * p.deficit / r ^ 2 -
    30 * p.coupling * p.deficit * p.mass / r ^ 3
theorem lapseB_def :
    MonopoleBHParams.lapseB = fun p r ↦
      p.delta - p.schwarzschildRadius / r + 20 * p.coupling * p.deficit / r ^ 2 -
        30 * p.coupling * p.deficit * p.mass / r ^ 3 := by rfl
@[simp] theorem lapseB_apply (p : MonopoleBHParams) (r : ℝ) :
    p.lapseB r =
      p.delta - p.schwarzschildRadius / r + 20 * p.coupling * p.deficit / r ^ 2 -
        30 * p.coupling * p.deficit * p.mass / r ^ 3 := by rfl

/-- Equivalence of `invMetricA` with the `charRadius` form for nonnegative coupling. -/
theorem invMetricA_eq_rc_pos (p : MonopoleBHParams) (hα : 0 ≤ p.coupling) (r : ℝ) :
    p.invMetricA r =
      p.delta - p.schwarzschildRadius / r + p.charRadius ^ 2 / (3 * p.delta * r ^ 2) -
        3 * p.charRadius ^ 2 * p.schwarzschildRadius / (14 * p.delta * r ^ 3) := by
  have hrc : p.charRadius ^ 2 = 42 * p.coupling * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonneg hα, p.one_sub_delta]
  have hδ := p.delta_ne_zero
  rw [invMetricA_apply, hrc, p.schwarzschildRadius_apply]; field_simp; ring

/-- Equivalence of `invMetricA` with the `charRadius` form for nonpositive coupling. -/
theorem invMetricA_eq_rc_neg (p : MonopoleBHParams) (hα : p.coupling ≤ 0) (r : ℝ) :
    p.invMetricA r =
      p.delta - p.schwarzschildRadius / r - p.charRadius ^ 2 / (3 * p.delta * r ^ 2) +
        3 * p.charRadius ^ 2 * p.schwarzschildRadius / (14 * p.delta * r ^ 3) := by
  have hrc : p.charRadius ^ 2 = 42 * (-p.coupling) * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]
  have hδ := p.delta_ne_zero
  rw [invMetricA_apply, hrc, p.schwarzschildRadius_apply]; field_simp; ring

/-- Equivalence of `lapseB` with the `charRadius` form for nonnegative coupling. -/
theorem lapseB_eq_rc_pos (p : MonopoleBHParams) (hα : 0 ≤ p.coupling) (r : ℝ) :
    p.lapseB r =
      p.delta - p.schwarzschildRadius / r + 10 * p.charRadius ^ 2 / (21 * p.delta * r ^ 2) -
        5 * p.charRadius ^ 2 * p.schwarzschildRadius / (14 * p.delta * r ^ 3) := by
  have hrc : p.charRadius ^ 2 = 42 * p.coupling * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonneg hα, p.one_sub_delta]
  have hδ := p.delta_ne_zero
  rw [lapseB_apply, hrc, p.schwarzschildRadius_apply]; field_simp; ring

/-- Equivalence of `lapseB` with the `charRadius` form for nonpositive coupling. -/
theorem lapseB_eq_rc_neg (p : MonopoleBHParams) (hα : p.coupling ≤ 0) (r : ℝ) :
    p.lapseB r =
      p.delta - p.schwarzschildRadius / r - 10 * p.charRadius ^ 2 / (21 * p.delta * r ^ 2) +
        5 * p.charRadius ^ 2 * p.schwarzschildRadius / (14 * p.delta * r ^ 3) := by
  have hrc : p.charRadius ^ 2 = 42 * (-p.coupling) * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]
  have hδ := p.delta_ne_zero
  rw [lapseB_apply, hrc, p.schwarzschildRadius_apply]; field_simp; ring

/-- Schwarzschild limit of `invMetricA` when `deficit = 0`. -/
theorem invMetricA_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) (r : ℝ) :
    p.invMetricA r = 1 - 2 * p.mass / r := by simp [hΔ]

/-- Schwarzschild limit of `lapseB` when `deficit = 0`. -/
theorem lapseB_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) (r : ℝ) :
    p.lapseB r = 1 - 2 * p.mass / r := by simp [hΔ]

/-- Exact value of `invMetricA` on `schwarzschildParams`. -/
theorem invMetricA_schwarzschildParams (M : ℝ) (hM : 0 < M) (r : ℝ) :
    (schwarzschildParams M hM).invMetricA r = 1 - 2 * M / r := by simp

/-- Exact value of `lapseB` on `schwarzschildParams`. -/
theorem lapseB_schwarzschildParams (M : ℝ) (hM : 0 < M) (r : ℝ) :
    (schwarzschildParams M hM).lapseB r = 1 - 2 * M / r := by simp

/-- Value of `invMetricA` at the Schwarzschild radius `2 * M`. -/
theorem invMetricA_schwarzschildRadius_eq (p : MonopoleBHParams) :
    p.invMetricA p.schwarzschildRadius =
      p.deficit * (5 * p.coupling / (4 * p.mass ^ 2) - 1) := by
  have hm := p.mass_pos.ne'
  simp only [invMetricA_apply, delta_apply, schwarzschildRadius_apply]; field_simp; ring

/-- Vanishing of `invMetricA` at the Schwarzschild radius when `coupling = alphaStar`. -/
theorem invMetricA_schwarzschildRadius_of_alphaStar (p : MonopoleBHParams)
    (hα : p.coupling = p.alphaStar) : p.invMetricA p.schwarzschildRadius = 0 := by
  have hm := p.mass_pos.ne'
  rw [p.invMetricA_schwarzschildRadius_eq, hα, p.alphaStar_apply]; field_simp; ring

private lemma hasDerivAt_rationalCubic (c0 c1 c2 c3 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c0 - c1 / x + c2 / x ^ 2 - c3 / x ^ 3)
      (c1 / r ^ 2 - 2 * c2 / r ^ 3 + 3 * c3 / r ^ 4) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c1 / x) ((0 * r - c1 * 1) / r ^ 2) r :=
    (hasDerivAt_const r c1).fun_div (hasDerivAt_id r) hr
  have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ 1) r := by simpa using hasDerivAt_pow 2 r
  have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  have h2 := (hasDerivAt_const r c2).fun_div hp2 (pow_ne_zero 2 hr)
  have h3 := (hasDerivAt_const r c3).fun_div hp3 (pow_ne_zero 3 hr)
  refine ((((hasDerivAt_const r c0).fun_sub h1).fun_add h2).fun_sub h3).congr_deriv ?_
  field_simp; ring

/-- Derivative of `invMetricA` at any nonzero radius. -/
theorem hasDerivAt_invMetricA (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt p.invMetricA (p.schwarzschildRadius / r ^ 2 -
      28 * p.coupling * p.deficit / r ^ 3 + 54 * p.coupling * p.deficit * p.mass / r ^ 4) r := by
  have h := hasDerivAt_rationalCubic p.delta p.schwarzschildRadius
    (14 * p.coupling * p.deficit) (18 * p.coupling * p.deficit * p.mass) hr
  have hfn : p.invMetricA =
      fun x : ℝ ↦ p.delta - p.schwarzschildRadius / x + 14 * p.coupling * p.deficit / x ^ 2 -
        18 * p.coupling * p.deficit * p.mass / x ^ 3 := funext p.invMetricA_apply
  rw [hfn]; refine h.congr_deriv ?_; ring

/-- Derivative of `lapseB` at any nonzero radius. -/
theorem hasDerivAt_lapseB (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt p.lapseB (p.schwarzschildRadius / r ^ 2 -
      40 * p.coupling * p.deficit / r ^ 3 + 90 * p.coupling * p.deficit * p.mass / r ^ 4) r := by
  have h := hasDerivAt_rationalCubic p.delta p.schwarzschildRadius
    (20 * p.coupling * p.deficit) (30 * p.coupling * p.deficit * p.mass) hr
  have hfn : p.lapseB =
      fun x : ℝ ↦ p.delta - p.schwarzschildRadius / x + 20 * p.coupling * p.deficit / x ^ 2 -
        30 * p.coupling * p.deficit * p.mass / x ^ 3 := funext p.lapseB_apply
  rw [hfn]; refine h.congr_deriv ?_; ring

/-- Cubic polynomial `r^3 * invMetricA(r)` governing black hole horizons. -/
def horizonCubic (p : MonopoleBHParams) : Cubic ℝ :=
  ⟨p.delta, -p.schwarzschildRadius, 14 * p.coupling * p.deficit,
    -9 * p.coupling * p.deficit * p.schwarzschildRadius⟩
theorem horizonCubic_def : MonopoleBHParams.horizonCubic = fun p ↦ ⟨p.delta,
    -p.schwarzschildRadius, 14 * p.coupling * p.deficit,
    -9 * p.coupling * p.deficit * p.schwarzschildRadius⟩ := by rfl
theorem horizonCubic_apply (p : MonopoleBHParams) : p.horizonCubic = ⟨p.delta,
    -p.schwarzschildRadius, 14 * p.coupling * p.deficit,
    -9 * p.coupling * p.deficit * p.schwarzschildRadius⟩ := by rfl
@[simp] theorem horizonCubic_a (p : MonopoleBHParams) : p.horizonCubic.a = p.delta := by rfl
@[simp] theorem horizonCubic_b (p : MonopoleBHParams) :
    p.horizonCubic.b = -p.schwarzschildRadius := by rfl
@[simp] theorem horizonCubic_c (p : MonopoleBHParams) :
    p.horizonCubic.c = 14 * p.coupling * p.deficit := by rfl
@[simp] theorem horizonCubic_d (p : MonopoleBHParams) :
    p.horizonCubic.d = -9 * p.coupling * p.deficit * p.schwarzschildRadius := by rfl

/-- Evaluation of `horizonCubic` equals `r^3 * invMetricA(r)` for nonzero `r`. -/
theorem horizonCubic_toPoly_eval (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    p.horizonCubic.toPoly.eval r = r ^ 3 * p.invMetricA r := by
  simp only [Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow, horizonCubic_a,
    horizonCubic_b, horizonCubic_c, horizonCubic_d, invMetricA_apply, schwarzschildRadius_apply]
  field_simp; ring

/-- Cubic polynomial `r^3 * lapseB(r)` governing surfaces of infinite gravitational redshift. -/
def redshiftCubic (p : MonopoleBHParams) : Cubic ℝ :=
  ⟨p.delta, -p.schwarzschildRadius, 20 * p.coupling * p.deficit,
    -15 * p.coupling * p.deficit * p.schwarzschildRadius⟩
theorem redshiftCubic_def : MonopoleBHParams.redshiftCubic = fun p ↦ ⟨p.delta,
    -p.schwarzschildRadius, 20 * p.coupling * p.deficit,
    -15 * p.coupling * p.deficit * p.schwarzschildRadius⟩ := by rfl
theorem redshiftCubic_apply (p : MonopoleBHParams) : p.redshiftCubic = ⟨p.delta,
    -p.schwarzschildRadius, 20 * p.coupling * p.deficit,
    -15 * p.coupling * p.deficit * p.schwarzschildRadius⟩ := by rfl
@[simp] theorem redshiftCubic_a (p : MonopoleBHParams) : p.redshiftCubic.a = p.delta := by rfl
@[simp] theorem redshiftCubic_b (p : MonopoleBHParams) :
    p.redshiftCubic.b = -p.schwarzschildRadius := by rfl
@[simp] theorem redshiftCubic_c (p : MonopoleBHParams) :
    p.redshiftCubic.c = 20 * p.coupling * p.deficit := by rfl
@[simp] theorem redshiftCubic_d (p : MonopoleBHParams) :
    p.redshiftCubic.d = -15 * p.coupling * p.deficit * p.schwarzschildRadius := by rfl

/-- Evaluation of `redshiftCubic` equals `r^3 * lapseB(r)` for nonzero `r`. -/
theorem redshiftCubic_toPoly_eval (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    p.redshiftCubic.toPoly.eval r = r ^ 3 * p.lapseB r := by
  simp only [Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow, redshiftCubic_a,
    redshiftCubic_b, redshiftCubic_c, redshiftCubic_d, lapseB_apply, schwarzschildRadius_apply]
  field_simp; ring

/-- Cubic polynomial whose roots are the critical circular null orbit radii. -/
def photonCubic (p : MonopoleBHParams) : Cubic ℝ :=
  ⟨2 * p.delta, -3 * p.schwarzschildRadius, 80 * p.coupling * p.deficit,
    -75 * p.coupling * p.deficit * p.schwarzschildRadius⟩
theorem photonCubic_def : MonopoleBHParams.photonCubic = fun p ↦ ⟨2 * p.delta,
    -3 * p.schwarzschildRadius, 80 * p.coupling * p.deficit,
    -75 * p.coupling * p.deficit * p.schwarzschildRadius⟩ := by rfl
theorem photonCubic_apply (p : MonopoleBHParams) : p.photonCubic = ⟨2 * p.delta,
    -3 * p.schwarzschildRadius, 80 * p.coupling * p.deficit,
    -75 * p.coupling * p.deficit * p.schwarzschildRadius⟩ := by rfl
@[simp] theorem photonCubic_a (p : MonopoleBHParams) : p.photonCubic.a = 2 * p.delta := by rfl
@[simp] theorem photonCubic_b (p : MonopoleBHParams) :
    p.photonCubic.b = -3 * p.schwarzschildRadius := by rfl
@[simp] theorem photonCubic_c (p : MonopoleBHParams) :
    p.photonCubic.c = 80 * p.coupling * p.deficit := by rfl
@[simp] theorem photonCubic_d (p : MonopoleBHParams) :
    p.photonCubic.d = -75 * p.coupling * p.deficit * p.schwarzschildRadius := by rfl

/-- Expanded evaluation formula for `photonCubic`. -/
theorem photonCubic_toPoly_eval (p : MonopoleBHParams) (r : ℝ) :
    p.photonCubic.toPoly.eval r =
      2 * p.delta * r ^ 3 - 3 * p.schwarzschildRadius * r ^ 2 +
        80 * p.coupling * p.deficit * r -
        75 * p.coupling * p.deficit * p.schwarzschildRadius := by
  simp only [Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    photonCubic_a, photonCubic_b, photonCubic_c, photonCubic_d]; ring

/-- When `coupling = alphaSBH`, `3 * mass` is a root of `photonCubic`. -/
theorem photonCubic_eval_three_mass_of_alphaSBH (p : MonopoleBHParams)
    (hα : p.coupling = p.alphaSBH) : p.photonCubic.toPoly.eval (3 * p.mass) = 0 := by
  rw [p.photonCubic_toPoly_eval, hα, p.alphaSBH_apply, p.delta_apply, p.schwarzschildRadius_apply]
  ring

/-- Gravitational effective potential `B(r) * (ε + L^2 / r^2)`. -/
def effectivePotential (p : MonopoleBHParams) (ε L r : ℝ) : ℝ :=
  p.lapseB r * (ε + L ^ 2 / r ^ 2)
theorem effectivePotential_def : MonopoleBHParams.effectivePotential =
    fun p ε L r ↦ p.lapseB r * (ε + L ^ 2 / r ^ 2) := by rfl
@[simp] theorem effectivePotential_apply (p : MonopoleBHParams) (ε L r : ℝ) :
    p.effectivePotential ε L r = p.lapseB r * (ε + L ^ 2 / r ^ 2) := by rfl

/-- Unit-angular-momentum null effective potential `B(r) / r^2`. -/
def nullEffectivePotential (p : MonopoleBHParams) (r : ℝ) : ℝ := p.lapseB r / r ^ 2
theorem nullEffectivePotential_def :
    MonopoleBHParams.nullEffectivePotential = fun p r ↦ p.lapseB r / r ^ 2 := by rfl
@[simp] theorem nullEffectivePotential_apply (p : MonopoleBHParams) (r : ℝ) :
    p.nullEffectivePotential r = p.lapseB r / r ^ 2 := by rfl

/-- Specialization of `effectivePotential` to null geodesics (`ε = 0`). -/
theorem effectivePotential_zero_eq (p : MonopoleBHParams) (L r : ℝ) :
    p.effectivePotential 0 L r = L ^ 2 * p.nullEffectivePotential r := by
  simp [effectivePotential_apply, nullEffectivePotential_apply]; ring

/-- Derivative of `nullEffectivePotential` in terms of `photonCubic`. -/
theorem hasDerivAt_nullEffectivePotential (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt p.nullEffectivePotential (-(p.photonCubic.toPoly.eval r) / r ^ 6) r := by
  have hr2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ 1) r := by simpa using hasDerivAt_pow 2 r
  have hdiv := (p.hasDerivAt_lapseB hr).fun_div hr2 (pow_ne_zero 2 hr)
  have hfn : p.nullEffectivePotential = fun x ↦ p.lapseB x / x ^ 2 :=
    funext p.nullEffectivePotential_apply
  rw [hfn]; refine hdiv.congr_deriv ?_
  rw [p.photonCubic_toPoly_eval, p.lapseB_apply, p.schwarzschildRadius_apply]; field_simp; ring

/-- Value of `deriv p.nullEffectivePotential r` at nonzero `r`. -/
theorem deriv_nullEffectivePotential (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    deriv p.nullEffectivePotential r = -(p.photonCubic.toPoly.eval r) / r ^ 6 :=
  (p.hasDerivAt_nullEffectivePotential hr).deriv

/-- Critical points of `nullEffectivePotential` coincide with roots of `photonCubic`. -/
theorem deriv_nullEffectivePotential_eq_zero_iff (p : MonopoleBHParams) {r : ℝ} (hr : r ≠ 0) :
    deriv p.nullEffectivePotential r = 0 ↔ p.photonCubic.toPoly.eval r = 0 := by
  rw [p.deriv_nullEffectivePotential hr, div_eq_zero_iff, neg_eq_zero]; simp [pow_ne_zero 6 hr]

private lemma coeff_polySum {m : ℕ} (c : Fin m → ℝ) (j : Fin m) :
    (∑ k : Fin m, C (c k) * X ^ (k : ℕ)).coeff j = c j := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Fin.val_inj.ne.mpr hk.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma coeff_polySum_of_ge {m : ℕ} (c : Fin m → ℝ) {n : ℕ} (hn : m ≤ n) :
    (∑ k : Fin m, C (c k) * X ^ (k : ℕ)).coeff n = 0 := by
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : (k : ℕ) ≠ n := by omega
  simp [hk.symm]

/-- Coefficients `a_0, …, a_8` of the degree-8 orbital numerator polynomial `orbitalPolyEight`. -/
def orbitalPolyEightCoeff (p : MonopoleBHParams) (b : ℝ) : Fin 9 → ℝ
  | 0 => -135 * p.schwarzschildRadius ^ 2 * p.coupling ^ 2 * p.deficit ^ 2 * b ^ 2
  | 1 => 390 * p.schwarzschildRadius * p.coupling ^ 2 * p.deficit ^ 2 * b ^ 2
  | 2 => -280 * p.coupling ^ 2 * b ^ 2 * p.deficit ^ 2 -
      24 * p.schwarzschildRadius ^ 2 * p.coupling * b ^ 2 * p.deficit
  | 3 => 34 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit +
      24 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * p.delta
  | 4 => -34 * p.coupling * b ^ 2 * p.deficit * p.delta - p.schwarzschildRadius ^ 2 * b ^ 2
  | 5 => 2 * p.schwarzschildRadius * b ^ 2 * p.delta -
      9 * p.schwarzschildRadius * p.coupling * p.deficit
  | 6 => 14 * p.coupling * p.deficit - b ^ 2 * p.delta ^ 2
  | 7 => -p.schwarzschildRadius
  | 8 => p.delta

theorem orbitalPolyEightCoeff_def :
    MonopoleBHParams.orbitalPolyEightCoeff = fun p b (j : Fin 9) ↦ match j with
      | 0 => -135 * p.schwarzschildRadius ^ 2 * p.coupling ^ 2 * p.deficit ^ 2 * b ^ 2
      | 1 => 390 * p.schwarzschildRadius * p.coupling ^ 2 * p.deficit ^ 2 * b ^ 2
      | 2 => -280 * p.coupling ^ 2 * b ^ 2 * p.deficit ^ 2 -
          24 * p.schwarzschildRadius ^ 2 * p.coupling * b ^ 2 * p.deficit
      | 3 => 34 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit +
          24 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * p.delta
      | 4 => -34 * p.coupling * b ^ 2 * p.deficit * p.delta - p.schwarzschildRadius ^ 2 * b ^ 2
      | 5 => 2 * p.schwarzschildRadius * b ^ 2 * p.delta -
          9 * p.schwarzschildRadius * p.coupling * p.deficit
      | 6 => 14 * p.coupling * p.deficit - b ^ 2 * p.delta ^ 2
      | 7 => -p.schwarzschildRadius
      | 8 => p.delta := by rfl
@[simp] theorem orbitalPolyEightCoeff_0 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 0 =
      -135 * p.schwarzschildRadius ^ 2 * p.coupling ^ 2 * p.deficit ^ 2 * b ^ 2 := by rfl
@[simp] theorem orbitalPolyEightCoeff_1 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 1 =
      390 * p.schwarzschildRadius * p.coupling ^ 2 * p.deficit ^ 2 * b ^ 2 := by rfl
@[simp] theorem orbitalPolyEightCoeff_2 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 2 = -280 * p.coupling ^ 2 * b ^ 2 * p.deficit ^ 2 -
      24 * p.schwarzschildRadius ^ 2 * p.coupling * b ^ 2 * p.deficit := by rfl
@[simp] theorem orbitalPolyEightCoeff_3 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 3 = 34 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit +
      24 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit * p.delta := by rfl
@[simp] theorem orbitalPolyEightCoeff_4 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 4 =
      -34 * p.coupling * b ^ 2 * p.deficit * p.delta - p.schwarzschildRadius ^ 2 * b ^ 2 := by rfl
@[simp] theorem orbitalPolyEightCoeff_5 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 5 = 2 * p.schwarzschildRadius * b ^ 2 * p.delta -
      9 * p.schwarzschildRadius * p.coupling * p.deficit := by rfl
@[simp] theorem orbitalPolyEightCoeff_6 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 6 = 14 * p.coupling * p.deficit - b ^ 2 * p.delta ^ 2 := by rfl
@[simp] theorem orbitalPolyEightCoeff_7 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 7 = -p.schwarzschildRadius := by rfl
@[simp] theorem orbitalPolyEightCoeff_8 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEightCoeff b 8 = p.delta := by rfl

/-- Degree-8 numerator polynomial `P_8(r)` of the angular null geodesic equation. -/
def orbitalPolyEight (p : MonopoleBHParams) (b : ℝ) : ℝ[X] :=
  ∑ j : Fin 9, C (p.orbitalPolyEightCoeff b j) * X ^ (j : ℕ)
theorem orbitalPolyEight_def : MonopoleBHParams.orbitalPolyEight =
    fun p b ↦ ∑ j : Fin 9, C (p.orbitalPolyEightCoeff b j) * X ^ (j : ℕ) := by rfl
theorem orbitalPolyEight_eq_sum (p : MonopoleBHParams) (b : ℝ) : p.orbitalPolyEight b =
    ∑ j : Fin 9, C (p.orbitalPolyEightCoeff b j) * X ^ (j : ℕ) := by rfl

@[simp] theorem coeff_orbitalPolyEight (p : MonopoleBHParams) (b : ℝ) (j : Fin 9) :
    (p.orbitalPolyEight b).coeff j = p.orbitalPolyEightCoeff b j := by
  rw [orbitalPolyEight_eq_sum, coeff_polySum]

@[simp] theorem coeff_orbitalPolyEight_of_gt (p : MonopoleBHParams) (b : ℝ) {n : ℕ}
    (hn : 8 < n) : (p.orbitalPolyEight b).coeff n = 0 := by
  rw [orbitalPolyEight_eq_sum, coeff_polySum_of_ge _ (by omega)]

private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ j : Fin 9, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [← add_assoc]; rfl

/-- Exact polynomial identity `P_8 = X^5 * horizonCubic - b^2 * horizonCubic * redshiftCubic`. -/
theorem orbitalPolyEight_eq (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEight b =
      X ^ 5 * p.horizonCubic.toPoly -
        C (b ^ 2) * p.horizonCubic.toPoly * p.redshiftCubic.toPoly := by
  rw [orbitalPolyEight_eq_sum, sum_fin9]
  simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, orbitalPolyEightCoeff_0, orbitalPolyEightCoeff_1,
    orbitalPolyEightCoeff_2, orbitalPolyEightCoeff_3, orbitalPolyEightCoeff_4,
    orbitalPolyEightCoeff_5, orbitalPolyEightCoeff_6, orbitalPolyEightCoeff_7,
    orbitalPolyEightCoeff_8, Cubic.toPoly, horizonCubic_a, horizonCubic_b, horizonCubic_c,
    horizonCubic_d, redshiftCubic_a, redshiftCubic_b, redshiftCubic_c, redshiftCubic_d,
    delta_apply, schwarzschildRadius_apply, map_sub, map_add, map_mul, map_neg, map_pow,
    map_ofNat]
  ring

/-- Evaluation of `orbitalPolyEight` at nonzero `r`. -/
theorem eval_orbitalPolyEight_eq (p : MonopoleBHParams) (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (p.orbitalPolyEight b).eval r =
      r ^ 8 * p.invMetricA r - b ^ 2 * (r ^ 3 * p.invMetricA r) * (r ^ 3 * p.lapseB r) := by
  rw [p.orbitalPolyEight_eq b]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    p.horizonCubic_toPoly_eval hr, p.redshiftCubic_toPoly_eval hr]
  ring

@[simp] theorem natDegree_orbitalPolyEight (p : MonopoleBHParams) (b : ℝ) :
    (p.orbitalPolyEight b).natDegree = 8 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ p.coeff_orbitalPolyEight_of_gt b hn) ?_
  have h8 : (p.orbitalPolyEight b).coeff 8 = p.delta := by
    simpa using p.coeff_orbitalPolyEight b 8
  rw [h8]; exact p.delta_ne_zero

@[simp] theorem orbitalPolyEight_ne_zero (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEight b ≠ 0 := by
  intro h
  have h8 : (p.orbitalPolyEight b).coeff 8 = p.delta := by
    simpa using p.coeff_orbitalPolyEight b 8
  rw [h, coeff_zero] at h8; exact p.delta_ne_zero h8.symm

@[simp] theorem leadingCoeff_orbitalPolyEight (p : MonopoleBHParams) (b : ℝ) :
    (p.orbitalPolyEight b).leadingCoeff = p.delta := by
  rw [leadingCoeff, p.natDegree_orbitalPolyEight b]; simpa using p.coeff_orbitalPolyEight b 8

/-- Corrected coefficients `\bar{a}_0, …, \bar{a}_4` of `orbitalPolyFour` (`-r_s b^2` at `X^3`).
-/
def orbitalPolyFourCoeff (p : MonopoleBHParams) (b : ℝ) : Fin 5 → ℝ
  | 0 => 0
  | 1 => -15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit
  | 2 => 20 * p.coupling * b ^ 2 * p.deficit
  | 3 => -p.schwarzschildRadius * b ^ 2
  | 4 => b ^ 2 * p.delta

theorem orbitalPolyFourCoeff_def :
    MonopoleBHParams.orbitalPolyFourCoeff = fun p b (j : Fin 5) ↦ match j with
      | 0 => 0
      | 1 => -15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit
      | 2 => 20 * p.coupling * b ^ 2 * p.deficit
      | 3 => -p.schwarzschildRadius * b ^ 2
      | 4 => b ^ 2 * p.delta := by rfl
@[simp] theorem orbitalPolyFourCoeff_0 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyFourCoeff b 0 = 0 := by rfl
@[simp] theorem orbitalPolyFourCoeff_1 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyFourCoeff b 1 =
      -15 * p.schwarzschildRadius * p.coupling * b ^ 2 * p.deficit := by rfl
@[simp] theorem orbitalPolyFourCoeff_2 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyFourCoeff b 2 = 20 * p.coupling * b ^ 2 * p.deficit := by rfl
@[simp] theorem orbitalPolyFourCoeff_3 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyFourCoeff b 3 = -p.schwarzschildRadius * b ^ 2 := by rfl
@[simp] theorem orbitalPolyFourCoeff_4 (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyFourCoeff b 4 = b ^ 2 * p.delta := by rfl

/-- Repaired degree-4 denominator polynomial `P_4(r)` of the angular null geodesic equation. -/
def orbitalPolyFour (p : MonopoleBHParams) (b : ℝ) : ℝ[X] :=
  ∑ j : Fin 5, C (p.orbitalPolyFourCoeff b j) * X ^ (j : ℕ)
theorem orbitalPolyFour_def : MonopoleBHParams.orbitalPolyFour =
    fun p b ↦ ∑ j : Fin 5, C (p.orbitalPolyFourCoeff b j) * X ^ (j : ℕ) := by rfl
theorem orbitalPolyFour_eq_sum (p : MonopoleBHParams) (b : ℝ) : p.orbitalPolyFour b =
    ∑ j : Fin 5, C (p.orbitalPolyFourCoeff b j) * X ^ (j : ℕ) := by rfl

@[simp] theorem coeff_orbitalPolyFour (p : MonopoleBHParams) (b : ℝ) (j : Fin 5) :
    (p.orbitalPolyFour b).coeff j = p.orbitalPolyFourCoeff b j := by
  rw [orbitalPolyFour_eq_sum, coeff_polySum]

@[simp] theorem coeff_orbitalPolyFour_of_gt (p : MonopoleBHParams) (b : ℝ) {n : ℕ}
    (hn : 4 < n) : (p.orbitalPolyFour b).coeff n = 0 := by
  rw [orbitalPolyFour_eq_sum, coeff_polySum_of_ge _ (by omega)]

private lemma sum_fin5 {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ j : Fin 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [← add_assoc]; rfl

/-- Exact polynomial factorization `P_4 = C (b^2) * X * redshiftCubic`. -/
theorem orbitalPolyFour_eq_X_mul_redshiftCubic (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyFour b = C (b ^ 2) * X * p.redshiftCubic.toPoly := by
  rw [orbitalPolyFour_eq_sum, sum_fin5]
  simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, orbitalPolyFourCoeff_0, orbitalPolyFourCoeff_1,
    orbitalPolyFourCoeff_2, orbitalPolyFourCoeff_3, orbitalPolyFourCoeff_4, Cubic.toPoly,
    redshiftCubic_a, redshiftCubic_b, redshiftCubic_c, redshiftCubic_d, delta_apply,
    schwarzschildRadius_apply, map_zero, zero_mul, zero_add, map_sub, map_mul, map_neg,
    map_pow, map_ofNat]
  ring

/-- Evaluation of `orbitalPolyFour` at nonzero `r`. -/
theorem eval_orbitalPolyFour_eq (p : MonopoleBHParams) (b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (p.orbitalPolyFour b).eval r = b ^ 2 * r ^ 4 * p.lapseB r := by
  rw [p.orbitalPolyFour_eq_X_mul_redshiftCubic b]
  simp only [eval_mul, eval_C, eval_X, p.redshiftCubic_toPoly_eval hr]; ring

/-- Degree of `orbitalPolyFour` for nonzero impact parameter. -/
theorem natDegree_orbitalPolyFour (p : MonopoleBHParams) {b : ℝ} (hb : b ≠ 0) :
    (p.orbitalPolyFour b).natDegree = 4 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ p.coeff_orbitalPolyFour_of_gt b hn) ?_
  have h4 : (p.orbitalPolyFour b).coeff 4 = b ^ 2 * p.delta := by
    simpa using p.coeff_orbitalPolyFour b 4
  rw [h4]; exact mul_ne_zero (pow_ne_zero 2 hb) p.delta_ne_zero

/-- Non-vanishing of `orbitalPolyFour` for nonzero impact parameter. -/
theorem orbitalPolyFour_ne_zero (p : MonopoleBHParams) {b : ℝ} (hb : b ≠ 0) :
    p.orbitalPolyFour b ≠ 0 := by
  intro h
  have h4 : (p.orbitalPolyFour b).coeff 4 = b ^ 2 * p.delta := by
    simpa using p.coeff_orbitalPolyFour b 4
  rw [h, coeff_zero] at h4; exact mul_ne_zero (pow_ne_zero 2 hb) p.delta_ne_zero h4.symm

/-- Leading coefficient of `orbitalPolyFour` for nonzero impact parameter. -/
theorem leadingCoeff_orbitalPolyFour (p : MonopoleBHParams) {b : ℝ} (hb : b ≠ 0) :
    (p.orbitalPolyFour b).leadingCoeff = b ^ 2 * p.delta := by
  rw [leadingCoeff, p.natDegree_orbitalPolyFour hb]; simpa using p.coeff_orbitalPolyFour b 4

/-- Exact angular null geodesic ODE ratio identity `P_8(r) / P_4(r)`. -/
theorem orbitalPoly_ratio_eq (p : MonopoleBHParams) {b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0)
    (hA : p.invMetricA r ≠ 0) (hB : p.lapseB r ≠ 0) :
    (p.orbitalPolyEight b).eval r / (p.orbitalPolyFour b).eval r =
      r ^ 4 / (b ^ 2 * p.metricA r * p.lapseB r) * (1 - b ^ 2 * p.nullEffectivePotential r) := by
  rw [p.eval_orbitalPolyEight_eq b hr, p.eval_orbitalPolyFour_eq b hr, p.metricA_apply,
    p.nullEffectivePotential_apply]
  field_simp

end MonopoleBHParams

end

end Papers.arxiv_2409_17031
