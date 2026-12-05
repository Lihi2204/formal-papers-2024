module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Stefanescu, "The atmospheric Ekman
   spiral for piecewise-uniform eddy viscosity", arXiv:2409.04052,
   https://arxiv.org/abs/2409.04052v1, DOI: https://doi.org/10.1088/1402-4896/ad6d1b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04052.GoverningEquations
public import Papers.arxiv_2409_04052.TransferMatrices

/-!
# Exact Solution for One-Jump Piecewise-Constant Eddy Viscosity

This module constructs and characterizes the exact complex Ekman wind velocity profile for a
non-dimensional piecewise-constant eddy viscosity with a single jump at height $h > 0$,
$$K(z) = \mathbb{I}_{[0, h)}(z) + l^2 \mathbb{I}_{(h, \infty)}(z), \qquad l > 0,$$
following Eduard Stefanescu, *The atmospheric Ekman spiral for piecewise-uniform eddy viscosity*
(`arXiv:2409.04052v1`).

Solving the constant-layer Ekman equations below and above $z = h$ and imposing the bottom no-slip
condition $\psi(0) = 0$, high-altitude geostrophic convergence $\lim_{z \to \infty} \psi(z) =
\psi_g$, continuity at $z = h$, and the weak-formulation diffusive flux condition
$-\psi_-'(h) + l^2 \psi_+'(h) = 0$ yields a uniquely solvable $4 \times 4$ linear system for the
layer amplitudes $(A, B, C, D)$. We establish the closed-form solution, relate its denominator and
amplitudes to the $2 \times 2$ transfer-matrix coefficients of Section 3.2.1, prove classical
piecewise solvability, surface and interface derivative formulas, and prove full existence and
uniqueness of the weak boundary-value problem together with the classical constant-viscosity
reduction at $l = 1$.

## Main declarations

* `EkmanSpiral.oneJumpViscosity`: one-jump non-dimensional eddy viscosity profile
  $K(z) = \mathbb{I}_{[0, h)}(z) + l^2 \mathbb{I}_{(h, \infty)}(z)$.
* `EkmanSpiral.oneJumpDenom`, `EkmanSpiral.oneJumpDenom_ne_zero`,
  `EkmanSpiral.oneJumpLambda00_add_oneJumpLambda01_eq_oneJumpDenom`: closed-form denominator
  $1 + e^{(2+2i)h} - l + e^{(2+2i)h} l$, its non-vanishing for $h > 0$, $l > 0$, and its exact
  factorization via the single-jump transfer sum $\lambda_{0,0} + \lambda_{0,1}$.
* `EkmanSpiral.oneJumpA`, `EkmanSpiral.oneJumpB`, `EkmanSpiral.oneJumpC`, `EkmanSpiral.oneJumpD`,
  `EkmanSpiral.oneJump_linear_system_iff`: closed-form amplitudes $(A, B, C, D)$ and equivalence
  with the $4 \times 4$ boundary and interface linear system.
* `EkmanSpiral.oneJumpPiecewiseAnsatz`, `EkmanSpiral.oneJumpPsi`: general two-layer Ekman ansatz
  and exact one-jump velocity profile, with boundary conditions
  `EkmanSpiral.hasEkmanBoundaryConditions_oneJumpPsi`, global continuity
  `EkmanSpiral.continuous_oneJumpPsi`, and classical layer solvability
  `EkmanSpiral.isConstantLayerSolutionOn_oneJumpPsi_lower` and
  `EkmanSpiral.isConstantLayerSolutionOn_oneJumpPsi_upper`.
* `EkmanSpiral.deriv_oneJumpPsi_zero`, `EkmanSpiral.derivWithin_oneJumpPsi_Iio`,
  `EkmanSpiral.derivWithin_oneJumpPsi_Ioi`, `EkmanSpiral.flux_jump_oneJumpPsi`: surface shear
  derivative at $z = 0$, one-sided derivatives at $z = h$, and vanishing of the diffusive flux jump
  $-\psi_-'(h) + l^2 \psi_+'(h) = 0$.
* `EkmanSpiral.isWeakEkmanSolution_oneJumpPsi`,
  `EkmanSpiral.isWeakEkmanSolution_oneJumpPiecewiseAnsatz_iff`,
  `EkmanSpiral.eq_oneJumpPsi_of_isWeakEkmanSolution`, `EkmanSpiral.oneJumpPsi_one`: weak
  boundary-value problem solvability, amplitude characterization, global uniqueness on
  $[0, \infty)$, and reduction to the classical Ekman spiral when $l = 1$.

## Source correspondence

* `arXiv:2409.04052v1`, Section 3.1, line 283 and `\label{8}`:
  `EkmanSpiral.oneJumpViscosity`, `EkmanSpiral.isConstantLayerSolutionOn_oneJumpPsi_lower`,
  `EkmanSpiral.isComplexEkmanSolutionOn_oneJumpPsi_lower`,
  `EkmanSpiral.isConstantLayerSolutionOn_oneJumpPsi_upper`,
  `EkmanSpiral.isComplexEkmanSolutionOn_oneJumpPsi_upper`.
* `arXiv:2409.04052v1`, Section 3.1, `\label{38}` (lines 292–313):
  `EkmanSpiral.oneJumpPiecewiseAnsatz`, `EkmanSpiral.oneJumpDenom`, `EkmanSpiral.oneJumpA`,
  `EkmanSpiral.oneJumpB`, `EkmanSpiral.oneJumpC`, `EkmanSpiral.oneJumpD`,
  `EkmanSpiral.oneJump_linear_system_iff`, `EkmanSpiral.oneJumpPsi`,
  `EkmanSpiral.hasEkmanBoundaryConditions_oneJumpPsi`, `EkmanSpiral.flux_jump_oneJumpPsi`,
  `EkmanSpiral.isWeakEkmanSolution_oneJumpPsi`,
  `EkmanSpiral.isWeakEkmanSolution_oneJumpPiecewiseAnsatz_iff`,
  `EkmanSpiral.eq_oneJumpPsi_of_isWeakEkmanSolution`.
* `arXiv:2409.04052v1`, Section 3.2.1 (`\label{4x4}`, lines 425–428):
  `EkmanSpiral.oneJumpLambda00_add_oneJumpLambda01_eq_oneJumpDenom`,
  `EkmanSpiral.oneJumpD_eq_neg_div_lambda_sum`,
  `EkmanSpiral.oneJumpA_eq_oneJumpLambda00_mul_oneJumpD`,
  `EkmanSpiral.oneJumpB_eq_oneJumpLambda01_mul_oneJumpD`.

## Formalization Notes

None.
-/

public section

namespace EkmanSpiral

/-! ### One-jump eddy viscosity and closed-form constants -/

/-- Non-dimensional eddy viscosity step profile
$K(z) = \mathbb{I}_{[0, h)}(z) + l^2 \mathbb{I}_{(h, \infty)}(z)$ with a single jump at height $h$
and upper-layer viscosity parameter $l$. -/
noncomputable def oneJumpViscosity (h l z : ℝ) : ℝ :=
  Set.indicator (Set.Ico 0 h) (fun _ ↦ (1 : ℝ)) z +
    Set.indicator (Set.Ioi h) (fun _ ↦ l ^ 2) z

/-- Definitional unfolding of `oneJumpViscosity`. -/
theorem oneJumpViscosity_def (h l z : ℝ) :
    oneJumpViscosity h l z =
      Set.indicator (Set.Ico 0 h) (fun _ ↦ (1 : ℝ)) z +
        Set.indicator (Set.Ioi h) (fun _ ↦ l ^ 2) z := by rfl

/-- On the lower layer $[0, h)$, `oneJumpViscosity h l z` equals $1$. -/
@[simp, grind =]
theorem oneJumpViscosity_of_mem_Ico {h l z : ℝ} (hz : z ∈ Set.Ico 0 h) :
    oneJumpViscosity h l z = 1 := by
  have hnot : z ∉ Set.Ioi h := not_lt_of_ge hz.2.le
  rw [oneJumpViscosity_def, Set.indicator_of_mem hz, Set.indicator_of_notMem hnot, add_zero]

/-- Above the jump height ($z > h$), `oneJumpViscosity h l z` equals $l^2$. -/
@[simp, grind =]
theorem oneJumpViscosity_of_gt {h l z : ℝ} (hz : h < z) :
    oneJumpViscosity h l z = l ^ 2 := by
  have hnot : z ∉ Set.Ico 0 h := fun hmem ↦ not_lt_of_ge hz.le hmem.2
  rw [oneJumpViscosity_def, Set.indicator_of_notMem hnot, Set.indicator_of_mem hz, zero_add]

/-- At the interface point $z = h$, the open/half-open step indicator `oneJumpViscosity h l h`
evaluates to $0$. -/
@[simp, grind =]
theorem oneJumpViscosity_self (h l : ℝ) : oneJumpViscosity h l h = 0 := by
  have hnot1 : h ∉ Set.Ico 0 h := fun hmem ↦ lt_irrefl h hmem.2
  have hnot2 : h ∉ Set.Ioi h := lt_irrefl h
  rw [oneJumpViscosity_def, Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero]

/-- Closed-form complex denominator $1 + e^{(2 + 2i)h} - l + e^{(2 + 2i)h} l$ governing the
one-jump Ekman amplitude system. -/
noncomputable def oneJumpDenom (h l : ℝ) : ℂ :=
  1 + Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) - (l : ℂ) +
    Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * (l : ℂ)

/-- Definitional unfolding of `oneJumpDenom`. -/
theorem oneJumpDenom_def (h l : ℝ) :
    oneJumpDenom h l =
      1 + Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) - (l : ℂ) +
        Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * (l : ℂ) := by rfl

/-- At jump height $h = 0$, `oneJumpDenom 0 l` evaluates to $2$. -/
@[simp, grind =]
theorem oneJumpDenom_zero_left (l : ℝ) : oneJumpDenom 0 l = 2 := by
  rw [oneJumpDenom_def]
  simp
  ring

/-- For unit upper-layer viscosity parameter $l = 1$, `oneJumpDenom h 1` simplifies to
$2 \exp((2 + 2i)h)$. -/
@[simp, grind =]
theorem oneJumpDenom_one (h : ℝ) :
    oneJumpDenom h 1 = 2 * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) := by
  rw [oneJumpDenom_def, Complex.ofReal_one]
  ring

/-- Exact factorization relating the single-jump transfer-matrix column sum
`oneJumpLambda00 h 1 l + oneJumpLambda01 h 1 l` to `oneJumpDenom h l` whenever $l \neq 0$. -/
theorem oneJumpLambda00_add_oneJumpLambda01_eq_oneJumpDenom {l : ℝ} (hl : l ≠ 0) (h : ℝ) :
    oneJumpLambda00 h 1 l + oneJumpLambda01 h 1 l =
      (Complex.exp (-((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) / 2) *
        oneJumpDenom h l := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  rw [oneJumpLambda00_eq_exp one_ne_zero hl h, oneJumpLambda01_eq_exp one_ne_zero hl h,
    oneJumpDenom_def, Complex.ofReal_one]
  have hexp1 :
      Complex.exp ((-(1 + Complex.I) * (h : ℂ) * ((l : ℂ) + 1)) / ((l : ℂ) * 1)) =
        Complex.exp (-((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) := by
    congr 1; field_simp
  have hexp2 :
      Complex.exp (((1 + Complex.I) * (h : ℂ) * ((l : ℂ) - 1)) / ((l : ℂ) * 1)) =
        Complex.exp (-((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) *
          Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [hexp1, hexp2]; ring

/-- For positive jump height $h > 0$ and positive upper-layer viscosity parameter $l > 0$, the
one-jump denominator `oneJumpDenom h l` is nonzero. -/
theorem oneJumpDenom_ne_zero {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    oneJumpDenom h l ≠ 0 := by
  have hsum := oneJumpLambda00_add_oneJumpLambda01_ne_zero hh zero_lt_one hl
  rw [oneJumpLambda00_add_oneJumpLambda01_eq_oneJumpDenom hl.ne' h] at hsum
  exact right_ne_zero_of_mul hsum

/-- Closed-form growing-mode amplitude $A$ in the lower layer $[0, h)$ for the one-jump Ekman
system. -/
noncomputable def oneJumpA (h l : ℝ) (ψ_g : ℂ) : ℂ :=
  ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l

/-- Definitional unfolding of `oneJumpA`. -/
theorem oneJumpA_def (h l : ℝ) (ψ_g : ℂ) :
    oneJumpA h l ψ_g = ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l := by rfl

/-- At zero geostrophic wind $\psi_g = 0$, `oneJumpA h l 0` vanishes. -/
@[simp, grind =]
theorem oneJumpA_zero_right (h l : ℝ) : oneJumpA h l 0 = 0 := by simp [oneJumpA_def]

/-- For unit upper-layer viscosity $l = 1$, the lower growing-mode amplitude `oneJumpA h 1 ψ_g`
vanishes. -/
@[simp, grind =]
theorem oneJumpA_one (h : ℝ) (ψ_g : ℂ) : oneJumpA h 1 ψ_g = 0 := by simp [oneJumpA_def]

/-- Closed-form decaying-mode amplitude $B$ in the lower layer $[0, h)$ for the one-jump Ekman
system. -/
noncomputable def oneJumpB (h l : ℝ) (ψ_g : ℂ) : ℂ :=
  -(ψ_g * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1)) / oneJumpDenom h l

/-- Definitional unfolding of `oneJumpB`. -/
theorem oneJumpB_def (h l : ℝ) (ψ_g : ℂ) :
    oneJumpB h l ψ_g =
      -(ψ_g * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1)) /
        oneJumpDenom h l := by rfl

/-- At zero geostrophic wind $\psi_g = 0$, `oneJumpB h l 0` vanishes. -/
@[simp, grind =]
theorem oneJumpB_zero_right (h l : ℝ) : oneJumpB h l 0 = 0 := by simp [oneJumpB_def]

/-- For unit upper-layer viscosity $l = 1$, `oneJumpB h 1 ψ_g` reduces to $-\psi_g$. -/
@[simp, grind =]
theorem oneJumpB_one (h : ℝ) (ψ_g : ℂ) : oneJumpB h 1 ψ_g = -ψ_g := by
  have hexp_ne : Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [oneJumpB_def, oneJumpDenom_one, Complex.ofReal_one]
  field_simp; ring

/-- Closed-form growing-mode amplitude $C = 0$ in the upper layer $(h, \infty)$ forced by high
altitude boundedness. -/
def oneJumpC : ℂ := 0

/-- Definitional unfolding of `oneJumpC`. -/
theorem oneJumpC_def : oneJumpC = 0 := by rfl

/-- Simp evaluation `oneJumpC = 0`. -/
@[simp, grind =]
theorem oneJumpC_eq_zero : oneJumpC = 0 := by rfl

/-- Closed-form decaying-mode amplitude $D$ in the upper layer $(h, \infty)$ for the one-jump Ekman
system. -/
noncomputable def oneJumpD (h l : ℝ) (ψ_g : ℂ) : ℂ :=
  -(2 * ψ_g * Complex.exp ((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) /
    oneJumpDenom h l

/-- Definitional unfolding of `oneJumpD`. -/
theorem oneJumpD_def (h l : ℝ) (ψ_g : ℂ) :
    oneJumpD h l ψ_g =
      -(2 * ψ_g *
          Complex.exp ((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) /
        oneJumpDenom h l := by rfl

/-- At zero geostrophic wind $\psi_g = 0$, `oneJumpD h l 0` vanishes. -/
@[simp, grind =]
theorem oneJumpD_zero_right (h l : ℝ) : oneJumpD h l 0 = 0 := by simp [oneJumpD_def]

/-- For unit upper-layer viscosity $l = 1$, `oneJumpD h 1 ψ_g` reduces to $-\psi_g$. -/
@[simp, grind =]
theorem oneJumpD_one (h : ℝ) (ψ_g : ℂ) : oneJumpD h 1 ψ_g = -ψ_g := by
  have hexp_ne : Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_eq :
      Complex.exp ((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (1 : ℂ)) =
        Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) := by congr 1; ring
  rw [oneJumpD_def, oneJumpDenom_one, Complex.ofReal_one, hexp_eq]
  field_simp

/-- Identity expressing the upper-layer decaying amplitude `oneJumpD h l ψ_g` as
$-\psi_g / (\lambda_{0,0} + \lambda_{0,1})$ via the single-jump transfer coefficients for
$h > 0$ and $l > 0$. -/
theorem oneJumpD_eq_neg_div_lambda_sum {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    oneJumpD h l ψ_g = -ψ_g / (oneJumpLambda00 h 1 l + oneJumpLambda01 h 1 l) := by
  have hden_ne : oneJumpDenom h l ≠ 0 := oneJumpDenom_ne_zero hh hl
  let w : ℂ := (1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ)
  have hw_pos : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  rw [oneJumpLambda00_add_oneJumpLambda01_eq_oneJumpDenom hl.ne' h, oneJumpD_def]
  change -(2 * ψ_g * Complex.exp w) / oneJumpDenom h l =
    -ψ_g / ((Complex.exp (-w) / 2) * oneJumpDenom h l)
  rw [Complex.exp_neg]
  field_simp

/-- Transfer-coefficient relation `oneJumpA h l ψ_g = oneJumpLambda00 h 1 l * oneJumpD h l ψ_g` for
$l \neq 0$. -/
theorem oneJumpA_eq_oneJumpLambda00_mul_oneJumpD {l : ℝ} (hl : l ≠ 0) (h : ℝ) (ψ_g : ℂ) :
    oneJumpA h l ψ_g = oneJumpLambda00 h 1 l * oneJumpD h l ψ_g := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  let w : ℂ := (1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ)
  have hexp1 :
      Complex.exp ((-(1 + Complex.I) * (h : ℂ) * ((l : ℂ) + 1)) / ((l : ℂ) * 1)) =
        Complex.exp (-w) := by
    dsimp [w]; congr 1; field_simp
  have hw_mul : Complex.exp (-w) * Complex.exp w = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [oneJumpLambda00_eq_exp one_ne_zero hl h, Complex.ofReal_one, hexp1, oneJumpA_def,
    oneJumpD_def]
  change ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l =
    (Complex.exp (-w) * (-(l : ℂ) + 1) / (2 * 1)) * (-(2 * ψ_g * Complex.exp w) / oneJumpDenom h l)
  calc
    ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l =
        (Complex.exp (-w) * Complex.exp w) * ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l := by
      rw [hw_mul, one_mul]
    _ = (Complex.exp (-w) * (-(l : ℂ) + 1) / (2 * 1)) *
          (-(2 * ψ_g * Complex.exp w) / oneJumpDenom h l) := by ring

/-- Transfer-coefficient relation `oneJumpB h l ψ_g = oneJumpLambda01 h 1 l * oneJumpD h l ψ_g` for
$l \neq 0$. -/
theorem oneJumpB_eq_oneJumpLambda01_mul_oneJumpD {l : ℝ} (hl : l ≠ 0) (h : ℝ) (ψ_g : ℂ) :
    oneJumpB h l ψ_g = oneJumpLambda01 h 1 l * oneJumpD h l ψ_g := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  let w : ℂ := (1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ)
  have hexp2 :
      Complex.exp (((1 + Complex.I) * (h : ℂ) * ((l : ℂ) - 1)) / ((l : ℂ) * 1)) =
        Complex.exp (-w) * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) := by
    dsimp [w]; rw [← Complex.exp_add]; congr 1; field_simp; ring
  have hw_mul : Complex.exp (-w) * Complex.exp w = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [oneJumpLambda01_eq_exp one_ne_zero hl h, Complex.ofReal_one, hexp2, oneJumpB_def,
    oneJumpD_def]
  change -(ψ_g * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1)) / oneJumpDenom h l =
    (Complex.exp (-w) * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1) / (2 * 1)) *
      (-(2 * ψ_g * Complex.exp w) / oneJumpDenom h l)
  calc
    -(ψ_g * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1)) / oneJumpDenom h l =
        -((Complex.exp (-w) * Complex.exp w) * ψ_g *
          Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1)) / oneJumpDenom h l := by
      rw [hw_mul, one_mul]
    _ = (Complex.exp (-w) * Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) *
          ((l : ℂ) + 1) / (2 * 1)) * (-(2 * ψ_g * Complex.exp w) / oneJumpDenom h l) := by ring

/-- Complete algebraic characterization of the $4 \times 4$ boundary and interface linear system for
the one-jump Ekman layer constants $(A, B, C, D)$ when $h > 0$ and $l > 0$. -/
theorem oneJump_linear_system_iff {h l : ℝ} (hh : 0 < h) (hl : 0 < l) {A B C D ψ_g : ℂ} :
    C = 0 ∧ A + B + ψ_g = 0 ∧
      A * Complex.exp ((1 + Complex.I) * (h : ℂ)) +
        B * Complex.exp (-(1 + Complex.I) * (h : ℂ)) =
          D * Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) ∧
      A * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
        B * Complex.exp (-(1 + Complex.I) * (h : ℂ)) =
          -(l : ℂ) * D * Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) ↔
    A = oneJumpA h l ψ_g ∧ B = oneJumpB h l ψ_g ∧ C = oneJumpC ∧ D = oneJumpD h l ψ_g := by
  have hden_ne : oneJumpDenom h l ≠ 0 := oneJumpDenom_ne_zero hh hl
  let e₁ : ℂ := Complex.exp ((1 + Complex.I) * (h : ℂ))
  let e₁_inv : ℂ := Complex.exp (-(1 + Complex.I) * (h : ℂ))
  let e₂ : ℂ := Complex.exp ((2 + 2 * Complex.I) * (h : ℂ))
  let e_l : ℂ := Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ)))
  let E_D : ℂ := Complex.exp ((1 + Complex.I) * (h : ℂ) + ((1 + Complex.I) * (h : ℂ)) / (l : ℂ))
  have he₁_mul : e₁ * e₁_inv = 1 := by
    dsimp [e₁, e₁_inv]; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
  have he₂_eq : e₂ * e₁_inv = e₁ := by
    dsimp [e₂, e₁_inv, e₁]; rw [← Complex.exp_add]; congr 1; ring
  have he₁_eq : e₁ * e₁ = e₂ := by
    dsimp [e₁, e₂]; rw [← Complex.exp_add]; congr 1; ring
  have hED_el : E_D * e_l = e₁ := by
    dsimp [E_D, e_l, e₁]; rw [← Complex.exp_add]; congr 1; ring
  have hED_inv : E_D * (e_l * e₁_inv) = 1 := by
    rw [← mul_assoc, hED_el, he₁_mul]
  constructor
  · rintro ⟨hC, hAB, hcont, hflux⟩
    have h2A : 2 * A = (1 - (l : ℂ)) * D * (e_l * e₁_inv) := by
      have hsum : 2 * A * e₁ = (1 - (l : ℂ)) * D * e_l := by linear_combination hcont + hflux
      calc
        2 * A = (2 * A) * (e₁ * e₁_inv) := by rw [he₁_mul, mul_one]
        _ = (2 * A * e₁) * e₁_inv := by ring
        _ = (1 - (l : ℂ)) * D * (e_l * e₁_inv) := by rw [hsum]; ring
    have h2B : 2 * B = (1 + (l : ℂ)) * D * (e_l * e₁_inv) * e₂ := by
      have hdiff : 2 * B * e₁_inv = (1 + (l : ℂ)) * D * e_l := by linear_combination hcont - hflux
      calc
        2 * B = (2 * B) * (e₁ * e₁_inv) := by rw [he₁_mul, mul_one]
        _ = (2 * B * e₁_inv) * e₁ := by ring
        _ = (1 + (l : ℂ)) * D * e_l * (e₁ * 1) := by rw [hdiff]; ring
        _ = (1 + (l : ℂ)) * D * e_l * (e₁ * (e₁ * e₁_inv)) := by rw [he₁_mul]
        _ = (1 + (l : ℂ)) * D * e_l * ((e₁ * e₁) * e₁_inv) := by ring
        _ = (1 + (l : ℂ)) * D * (e_l * e₁_inv) * e₂ := by rw [he₁_eq]; ring
    have hD_rel : D * (e_l * e₁_inv) * oneJumpDenom h l = -2 * ψ_g := by
      rw [show oneJumpDenom h l = 1 + e₂ - (l : ℂ) + e₂ * (l : ℂ) from oneJumpDenom_def h l]
      linear_combination 2 * hAB - h2A - h2B
    have hD_prod : D * (e_l * e₁_inv) = -2 * ψ_g / oneJumpDenom h l := by
      apply mul_right_cancel₀ hden_ne; rwa [div_mul_cancel₀ _ hden_ne]
    have hD_eq : D = oneJumpD h l ψ_g := by
      rw [oneJumpD_def]; change D = -(2 * ψ_g * E_D) / oneJumpDenom h l
      calc
        D = E_D * (D * (e_l * e₁_inv)) := by
          calc D = D * (E_D * (e_l * e₁_inv)) := by rw [hED_inv, mul_one]
          _ = E_D * (D * (e_l * e₁_inv)) := by ring
        _ = -(2 * ψ_g * E_D) / oneJumpDenom h l := by rw [hD_prod]; ring
    have hA_eq : A = oneJumpA h l ψ_g := by
      apply mul_left_cancel₀ (two_ne_zero' ℂ); rw [oneJumpA_def]
      calc
        2 * A = (1 - (l : ℂ)) * (D * (e_l * e₁_inv)) := by rw [h2A]; ring
        _ = 2 * (ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l) := by rw [hD_prod]; ring
    have hB_eq : B = oneJumpB h l ψ_g := by
      apply mul_left_cancel₀ (two_ne_zero' ℂ); rw [oneJumpB_def]
      change 2 * B = 2 * (-(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l)
      calc
        2 * B = (1 + (l : ℂ)) * (D * (e_l * e₁_inv)) * e₂ := by rw [h2B]; ring
        _ = 2 * (-(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l) := by rw [hD_prod]; ring
    exact ⟨hA_eq, hB_eq, hC.trans oneJumpC_def.symm, hD_eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨oneJumpC_def, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hden_ne
      rw [zero_mul, oneJumpA_def, oneJumpB_def]
      have hden_val : oneJumpDenom h l = 1 + e₂ - (l : ℂ) + e₂ * (l : ℂ) := oneJumpDenom_def h l
      change (ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l +
          -(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l + ψ_g) * oneJumpDenom h l = 0
      rw [add_mul, add_mul, div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne, hden_val]
      ring
    · apply mul_right_cancel₀ hden_ne
      rw [oneJumpA_def, oneJumpB_def, oneJumpD_def]
      change (ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l * e₁ +
          -(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l * e₁_inv) * oneJumpDenom h l =
        -(2 * ψ_g * E_D) / oneJumpDenom h l * e_l * oneJumpDenom h l
      have hlhs :
          (ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l * e₁ +
              -(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l * e₁_inv) * oneJumpDenom h l =
            ψ_g * ((l : ℂ) - 1) * e₁ - ψ_g * ((l : ℂ) + 1) * (e₂ * e₁_inv) := by
        field_simp; ring
      have hrhs :
          -(2 * ψ_g * E_D) / oneJumpDenom h l * e_l * oneJumpDenom h l =
            -2 * ψ_g * (E_D * e_l) := by field_simp
      rw [hlhs, hrhs, he₂_eq, hED_el]; ring
    · apply mul_right_cancel₀ hden_ne
      rw [oneJumpA_def, oneJumpB_def, oneJumpD_def]
      change (ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l * e₁ -
          -(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l * e₁_inv) * oneJumpDenom h l =
        -(l : ℂ) * (-(2 * ψ_g * E_D) / oneJumpDenom h l) * e_l * oneJumpDenom h l
      have hlhs :
          (ψ_g * ((l : ℂ) - 1) / oneJumpDenom h l * e₁ -
              -(ψ_g * e₂ * ((l : ℂ) + 1)) / oneJumpDenom h l * e₁_inv) * oneJumpDenom h l =
            ψ_g * ((l : ℂ) - 1) * e₁ + ψ_g * ((l : ℂ) + 1) * (e₂ * e₁_inv) := by
        field_simp; ring
      have hrhs :
          -(l : ℂ) * (-(2 * ψ_g * E_D) / oneJumpDenom h l) * e_l * oneJumpDenom h l =
            2 * (l : ℂ) * ψ_g * (E_D * e_l) := by field_simp
      rw [hlhs, hrhs, he₂_eq, hED_el]; ring

/-- Surface-layer sum identity `oneJumpA h l ψ_g + oneJumpB h l ψ_g = -ψ_g` for $h > 0$ and
$l > 0$, encoding the bottom no-slip condition $A + B + \psi_g = 0$. -/
theorem oneJumpA_add_oneJumpB {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    oneJumpA h l ψ_g + oneJumpB h l ψ_g = -ψ_g := by
  have hsys := (oneJump_linear_system_iff hh hl (ψ_g := ψ_g)).mpr ⟨rfl, rfl, rfl, rfl⟩
  linear_combination hsys.2.1

/-- Surface-layer difference identity expressing `oneJumpA h l ψ_g - oneJumpB h l ψ_g` over the
nonzero denominator `oneJumpDenom h l` for $h > 0$ and $l > 0$. -/
theorem oneJumpA_sub_oneJumpB {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    oneJumpA h l ψ_g - oneJumpB h l ψ_g =
      ψ_g * (((l : ℂ) - 1) + Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1)) /
        oneJumpDenom h l := by
  have hden_ne : oneJumpDenom h l ≠ 0 := oneJumpDenom_ne_zero hh hl
  apply mul_right_cancel₀ hden_ne
  rw [sub_mul, oneJumpA_def, oneJumpB_def, div_mul_cancel₀ _ hden_ne, div_mul_cancel₀ _ hden_ne,
    div_mul_cancel₀ _ hden_ne]
  ring

/-! ### Piecewise velocity profile and classical layer properties -/

/-- General two-layer piecewise Ekman velocity ansatz equal to `ekmanLayerAnsatz 1 A B ψ_g z` for
$z < h$ and `ekmanLayerAnsatz l C D ψ_g z` for $z \ge h$. -/
noncomputable def oneJumpPiecewiseAnsatz (h l : ℝ) (A B C D ψ_g : ℂ) (z : ℝ) : ℂ :=
  if z < h then ekmanLayerAnsatz 1 A B ψ_g z else ekmanLayerAnsatz l C D ψ_g z

/-- Definitional unfolding of `oneJumpPiecewiseAnsatz`. -/
theorem oneJumpPiecewiseAnsatz_def (h l : ℝ) (A B C D ψ_g : ℂ) (z : ℝ) :
    oneJumpPiecewiseAnsatz h l A B C D ψ_g z =
      if z < h then ekmanLayerAnsatz 1 A B ψ_g z else ekmanLayerAnsatz l C D ψ_g z := by rfl

/-- Evaluation of `oneJumpPiecewiseAnsatz` below the jump height ($z < h$). -/
@[simp, grind =]
theorem oneJumpPiecewiseAnsatz_of_lt {h l z : ℝ} {A B C D ψ_g : ℂ} (hz : z < h) :
    oneJumpPiecewiseAnsatz h l A B C D ψ_g z = ekmanLayerAnsatz 1 A B ψ_g z := by
  rw [oneJumpPiecewiseAnsatz_def]
  simp [hz]

/-- Evaluation of `oneJumpPiecewiseAnsatz` at and above the jump height ($h \le z$). -/
@[simp, grind =]
theorem oneJumpPiecewiseAnsatz_of_ge {h l z : ℝ} {A B C D ψ_g : ℂ} (hz : h ≤ z) :
    oneJumpPiecewiseAnsatz h l A B C D ψ_g z = ekmanLayerAnsatz l C D ψ_g z := by
  have hnot : ¬ z < h := not_lt_of_ge hz
  rw [oneJumpPiecewiseAnsatz_def]
  simp [hnot]

/-- Exact complex Ekman wind velocity profile $\psi(z)$ for the one-jump eddy viscosity profile
`oneJumpViscosity h l` with geostrophic wind $\psi_g$. -/
noncomputable def oneJumpPsi (h l : ℝ) (ψ_g : ℂ) (z : ℝ) : ℂ :=
  oneJumpPiecewiseAnsatz h l (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) oneJumpC
    (oneJumpD h l ψ_g) ψ_g z

/-- Definitional unfolding of `oneJumpPsi`. -/
theorem oneJumpPsi_def (h l : ℝ) (ψ_g : ℂ) (z : ℝ) :
    oneJumpPsi h l ψ_g z =
      oneJumpPiecewiseAnsatz h l (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) oneJumpC
        (oneJumpD h l ψ_g) ψ_g z := by rfl

/-- Evaluation of `oneJumpPsi` in the lower layer ($z < h$). -/
@[simp, grind =]
theorem oneJumpPsi_of_lt {h l z : ℝ} {ψ_g : ℂ} (hz : z < h) :
    oneJumpPsi h l ψ_g z =
      ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g z := by
  rw [oneJumpPsi_def, oneJumpPiecewiseAnsatz_of_lt hz]

/-- Evaluation of `oneJumpPsi` at and above the jump height ($h \le z$). -/
@[simp, grind =]
theorem oneJumpPsi_of_ge {h l z : ℝ} {ψ_g : ℂ} (hz : h ≤ z) :
    oneJumpPsi h l ψ_g z =
      ekmanLayerAnsatz l 0 (oneJumpD h l ψ_g) ψ_g z := by
  rw [oneJumpPsi_def, oneJumpPiecewiseAnsatz_of_ge hz, oneJumpC_eq_zero]

private lemma ekmanMode_one_neg (z : ℝ) :
    ekmanMode 1 (-z) = Complex.exp (-(1 + Complex.I) * (z : ℂ)) := by
  rw [ekmanMode_one, Complex.ofReal_neg]
  congr 1; ring

private lemma ekmanMode_neg_apply (l z : ℝ) :
    ekmanMode l (-z) = Complex.exp (-(((1 + Complex.I) * (z : ℂ)) / (l : ℂ))) := by
  rw [ekmanMode_def, Complex.ofReal_neg]
  congr 1; ring

/-- Interface matching formula at $z = h$: for $h > 0$ and $l > 0$, `oneJumpPsi h l ψ_g h` agrees
with the lower-layer profile `ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g h`. -/
theorem oneJumpPsi_at_jump {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    oneJumpPsi h l ψ_g h =
      ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g h := by
  have hsys := (oneJump_linear_system_iff hh hl (ψ_g := ψ_g)).mpr ⟨rfl, rfl, rfl, rfl⟩
  rw [oneJumpPsi_of_ge le_rfl, ekmanLayerAnsatz_def, ekmanLayerAnsatz_def, ekmanMode_one,
    ekmanMode_one_neg, ekmanMode_neg_apply, zero_mul, zero_add, hsys.2.2.1]

/-- Bottom no-slip boundary condition `oneJumpPsi h l ψ_g 0 = 0` for $h > 0$ and $l > 0$. -/
theorem oneJumpPsi_zero {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    oneJumpPsi h l ψ_g 0 = 0 := by
  rw [oneJumpPsi_of_lt hh, ekmanLayerAnsatz_zero, oneJumpA_add_oneJumpB hh hl ψ_g, neg_add_cancel]

/-- High-altitude geostrophic convergence $\lim_{z \to \infty} \mathrm{oneJumpPsi}(h, l, \psi_g)(z)
= \psi_g$ for any jump height $h$ and $l > 0$. -/
theorem tendsto_oneJumpPsi_atTop {h l : ℝ} (hl : 0 < l) (ψ_g : ℂ) :
    Filter.Tendsto (oneJumpPsi h l ψ_g) Filter.atTop (nhds ψ_g) := by
  have hev : ekmanLayerAnsatz l 0 (oneJumpD h l ψ_g) ψ_g =ᶠ[Filter.atTop] oneJumpPsi h l ψ_g := by
    filter_upwards [Filter.eventually_ge_atTop h] with z hz using (oneJumpPsi_of_ge hz).symm
  exact ((tendsto_ekmanLayerAnsatz_atTop_iff hl 0 (oneJumpD h l ψ_g) ψ_g).mpr rfl).congr' hev

/-- For $h > 0$ and $l > 0$, `oneJumpPsi h l ψ_g` satisfies both Ekman boundary conditions
$\psi(0) = 0$ and $\lim_{z \to \infty} \psi(z) = \psi_g$. -/
theorem hasEkmanBoundaryConditions_oneJumpPsi {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    HasEkmanBoundaryConditions ψ_g (oneJumpPsi h l ψ_g) := by
  rw [hasEkmanBoundaryConditions_iff]
  exact ⟨oneJumpPsi_zero hh hl ψ_g, tendsto_oneJumpPsi_atTop hl ψ_g⟩

private lemma continuous_oneJumpPiecewiseAnsatz_of_match {h l : ℝ} {A B C D ψ_g : ℂ}
    (hmatch : ekmanLayerAnsatz 1 A B ψ_g h = ekmanLayerAnsatz l C D ψ_g h) :
    Continuous (oneJumpPiecewiseAnsatz h l A B C D ψ_g) := by
  have hfun :
      oneJumpPiecewiseAnsatz h l A B C D ψ_g = fun z ↦
        if h ≤ z then ekmanLayerAnsatz l C D ψ_g z else ekmanLayerAnsatz 1 A B ψ_g z := by
    ext z
    rcases lt_or_ge z h with hlt | hge
    · rw [oneJumpPiecewiseAnsatz_of_lt hlt]; simp [not_le_of_gt hlt]
    · rw [oneJumpPiecewiseAnsatz_of_ge hge]; simp [hge]
  rw [hfun]
  exact Continuous.if_le
    (continuous_ekmanLayerAnsatz l C D ψ_g) (continuous_ekmanLayerAnsatz 1 A B ψ_g)
    continuous_const continuous_id fun z hz ↦ hz ▸ hmatch.symm

/-- Global continuity of `oneJumpPsi h l ψ_g` on $\mathbb{R}$ for $h > 0$ and $l > 0$. -/
theorem continuous_oneJumpPsi {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    Continuous (oneJumpPsi h l ψ_g) := by
  rw [funext (oneJumpPsi_def h l ψ_g)]
  refine continuous_oneJumpPiecewiseAnsatz_of_match ?_
  rw [oneJumpC_eq_zero, ← oneJumpPsi_of_ge le_rfl, oneJumpPsi_at_jump hh hl ψ_g]

/-- Continuity of `oneJumpPsi h l ψ_g` on $[0, \infty)$ for $h > 0$ and $l > 0$. -/
theorem continuousOn_oneJumpPsi {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    ContinuousOn (oneJumpPsi h l ψ_g) (Set.Ici 0) :=
  (continuous_oneJumpPsi hh hl ψ_g).continuousOn

/-- Below the jump height on $(-\infty, h)$, `oneJumpPsi h l ψ_g` solves the constant-layer ODE
$\psi'' - 2i(\psi - \psi_g) = 0$. -/
theorem isConstantLayerSolutionOn_oneJumpPsi_lower (h l : ℝ) (ψ_g : ℂ) :
    IsConstantLayerSolutionOn 1 ψ_g (oneJumpPsi h l ψ_g) (Set.Iio h) :=
  (isConstantLayerSolutionOn_ekmanLayerAnsatz one_ne_zero (oneJumpA h l ψ_g) (oneJumpB h l ψ_g)
    ψ_g (Set.Iio h)).congr isOpen_Iio fun _ hz ↦ (oneJumpPsi_of_lt hz).symm

/-- On the lower physical layer $(0, h)$, `oneJumpPsi h l ψ_g` solves
$\psi'' - 2i(\psi - \psi_g) = 0$. -/
theorem isConstantLayerSolutionOn_oneJumpPsi_Ioo (h l : ℝ) (ψ_g : ℂ) :
    IsConstantLayerSolutionOn 1 ψ_g (oneJumpPsi h l ψ_g) (Set.Ioo 0 h) :=
  (isConstantLayerSolutionOn_oneJumpPsi_lower h l ψ_g).mono Set.Ioo_subset_Iio_self

/-- On $(0, h)$, `oneJumpPsi h l ψ_g` is a classical solution of the non-dimensional Ekman equation
with eddy viscosity `oneJumpViscosity h l`. -/
theorem isComplexEkmanSolutionOn_oneJumpPsi_lower (h l : ℝ) (ψ_g : ℂ) :
    IsComplexEkmanSolutionOn (oneJumpViscosity h l) ψ_g (oneJumpPsi h l ψ_g) (Set.Ioo 0 h) := by
  refine (isConstantLayerSolutionOn_iff_isComplexEkmanSolutionOn isOpen_Ioo one_ne_zero ?_).mp
    (isConstantLayerSolutionOn_oneJumpPsi_Ioo h l ψ_g)
  intro z hz
  rw [oneJumpViscosity_of_mem_Ico ⟨hz.1.le, hz.2⟩, one_pow]

/-- Above the jump height on $(h, \infty)$, for $l > 0$, `oneJumpPsi h l ψ_g` solves the
constant-layer ODE $l^2 \psi'' - 2i(\psi - \psi_g) = 0$. -/
theorem isConstantLayerSolutionOn_oneJumpPsi_upper {h l : ℝ} (hl : 0 < l) (ψ_g : ℂ) :
    IsConstantLayerSolutionOn l ψ_g (oneJumpPsi h l ψ_g) (Set.Ioi h) :=
  (isConstantLayerSolutionOn_ekmanLayerAnsatz hl.ne' 0 (oneJumpD h l ψ_g) ψ_g
    (Set.Ioi h)).congr isOpen_Ioi fun _ hz ↦ (oneJumpPsi_of_ge hz.le).symm

/-- Above the jump height on $(h, \infty)$, for $l > 0$, `oneJumpPsi h l ψ_g` is a classical
solution of the non-dimensional Ekman equation with eddy viscosity `oneJumpViscosity h l`. -/
theorem isComplexEkmanSolutionOn_oneJumpPsi_upper {h l : ℝ} (hl : 0 < l) (ψ_g : ℂ) :
    IsComplexEkmanSolutionOn (oneJumpViscosity h l) ψ_g (oneJumpPsi h l ψ_g) (Set.Ioi h) :=
  (isConstantLayerSolutionOn_iff_isComplexEkmanSolutionOn isOpen_Ioi hl.ne'
    fun _ hz ↦ oneJumpViscosity_of_gt hz).mp (isConstantLayerSolutionOn_oneJumpPsi_upper hl ψ_g)

/-! ### Surface and interface derivatives -/

/-- Exact derivative of `oneJumpPsi h l ψ_g` at any altitude $z < h$. -/
theorem hasDerivAt_oneJumpPsi_of_lt {h l z : ℝ} {ψ_g : ℂ} (hz : z < h) :
    HasDerivAt (oneJumpPsi h l ψ_g)
      (((1 + Complex.I) : ℂ) *
        (oneJumpA h l ψ_g * ekmanMode 1 z - oneJumpB h l ψ_g * ekmanMode 1 (-z))) z := by
  have hnhds :
      ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g =ᶠ[nhds z]
        oneJumpPsi h l ψ_g := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with w hw using (oneJumpPsi_of_lt hw).symm
  have hd := (hasDerivAt_ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g
    z).congr_of_eventuallyEq hnhds.symm
  simpa using hd

/-- First derivative formula for `oneJumpPsi h l ψ_g` at any altitude $z < h$. -/
@[simp, grind =]
theorem deriv_oneJumpPsi_of_lt {h l z : ℝ} {ψ_g : ℂ} (hz : z < h) :
    deriv (oneJumpPsi h l ψ_g) z =
      (1 + Complex.I) *
        (oneJumpA h l ψ_g * ekmanMode 1 z - oneJumpB h l ψ_g * ekmanMode 1 (-z)) :=
  (hasDerivAt_oneJumpPsi_of_lt hz).deriv

/-- Exact surface shear derivative of `oneJumpPsi h l ψ_g` at $z = 0$ when $h > 0$. -/
theorem hasDerivAt_oneJumpPsi_zero {h l : ℝ} (hh : 0 < h) (ψ_g : ℂ) :
    HasDerivAt (oneJumpPsi h l ψ_g)
      ((1 + Complex.I) * (oneJumpA h l ψ_g - oneJumpB h l ψ_g)) 0 := by
  simpa using hasDerivAt_oneJumpPsi_of_lt (l := l) (ψ_g := ψ_g) hh

/-- Surface derivative formula $\psi'(0) = (1 + i)(A - B)$ for `oneJumpPsi h l ψ_g` when $h > 0$. -/
theorem deriv_oneJumpPsi_zero {h l : ℝ} (hh : 0 < h) (ψ_g : ℂ) :
    deriv (oneJumpPsi h l ψ_g) 0 =
      (1 + Complex.I) * (oneJumpA h l ψ_g - oneJumpB h l ψ_g) :=
  (hasDerivAt_oneJumpPsi_zero hh ψ_g).deriv

private lemma uniqueDiffWithinAt_Iio_self (h : ℝ) : UniqueDiffWithinAt ℝ (Set.Iio h) h := by
  refine uniqueDiffWithinAt_convex (convex_Iio h) ?_ ?_
  · rw [isOpen_Iio.interior_eq]; exact ⟨h - 1, sub_lt_self h zero_lt_one⟩
  · rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl

private lemma uniqueDiffWithinAt_Ioi_self (h : ℝ) : UniqueDiffWithinAt ℝ (Set.Ioi h) h := by
  refine uniqueDiffWithinAt_convex (convex_Ioi h) ?_ ?_
  · rw [isOpen_Ioi.interior_eq]; exact ⟨h + 1, lt_add_one h⟩
  · rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl

/-- Left-hand `HasDerivWithinAt` of `oneJumpPsi h l ψ_g` at the jump interface $z = h$ for $h > 0$
and $l > 0$. -/
theorem hasDerivWithinAt_oneJumpPsi_Iio {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    HasDerivWithinAt (oneJumpPsi h l ψ_g)
      ((1 + Complex.I) *
        (oneJumpA h l ψ_g * ekmanMode 1 h - oneJumpB h l ψ_g * ekmanMode 1 (-h)))
      (Set.Iio h) h := by
  have hd : HasDerivWithinAt (ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g)
      ((1 + Complex.I) *
        (oneJumpA h l ψ_g * ekmanMode 1 h - oneJumpB h l ψ_g * ekmanMode 1 (-h)))
      (Set.Iio h) h := by
    simpa using
      (hasDerivAt_ekmanLayerAnsatz 1 (oneJumpA h l ψ_g) (oneJumpB h l ψ_g) ψ_g h).hasDerivWithinAt
  exact hd.congr (fun _ hz ↦ oneJumpPsi_of_lt hz) (oneJumpPsi_at_jump hh hl ψ_g)

/-- Left-hand derivative $\psi_-'(h)$ of `oneJumpPsi h l ψ_g` at the jump height $z = h$ for
$h > 0$ and $l > 0$. -/
theorem derivWithin_oneJumpPsi_Iio {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    derivWithin (oneJumpPsi h l ψ_g) (Set.Iio h) h =
      (1 + Complex.I) *
        (oneJumpA h l ψ_g * ekmanMode 1 h - oneJumpB h l ψ_g * ekmanMode 1 (-h)) :=
  (hasDerivWithinAt_oneJumpPsi_Iio hh hl ψ_g).derivWithin (uniqueDiffWithinAt_Iio_self h)

/-- Right-hand `HasDerivWithinAt` of `oneJumpPsi h l ψ_g` at the jump interface $z = h$. -/
theorem hasDerivWithinAt_oneJumpPsi_Ioi (h l : ℝ) (ψ_g : ℂ) :
    HasDerivWithinAt (oneJumpPsi h l ψ_g)
      (-(((1 + Complex.I) / (l : ℂ)) * (oneJumpD h l ψ_g * ekmanMode l (-h))))
      (Set.Ioi h) h := by
  have hd : HasDerivWithinAt (ekmanLayerAnsatz l 0 (oneJumpD h l ψ_g) ψ_g)
      (-(((1 + Complex.I) / (l : ℂ)) * (oneJumpD h l ψ_g * ekmanMode l (-h))))
      (Set.Ioi h) h := by
    convert (hasDerivAt_ekmanLayerAnsatz l 0 (oneJumpD h l ψ_g) ψ_g h).hasDerivWithinAt using 1
    ring
  exact hd.congr (fun _ hz ↦ oneJumpPsi_of_ge hz.le) (oneJumpPsi_of_ge le_rfl)

/-- Right-hand derivative $\psi_+'(h)$ of `oneJumpPsi h l ψ_g` at the jump height $z = h$. -/
theorem derivWithin_oneJumpPsi_Ioi (h l : ℝ) (ψ_g : ℂ) :
    derivWithin (oneJumpPsi h l ψ_g) (Set.Ioi h) h =
      -(((1 + Complex.I) / (l : ℂ)) * (oneJumpD h l ψ_g * ekmanMode l (-h))) :=
  (hasDerivWithinAt_oneJumpPsi_Ioi h l ψ_g).derivWithin (uniqueDiffWithinAt_Ioi_self h)

/-- Interface diffusive flux continuity $-\psi_-'(h) + l^2 \psi_+'(h) = 0$ for `oneJumpPsi h l ψ_g`
at $z = h$ when $h > 0$ and $l > 0$. -/
theorem flux_jump_oneJumpPsi {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    -derivWithin (oneJumpPsi h l ψ_g) (Set.Iio h) h +
      (l : ℂ) ^ 2 * derivWithin (oneJumpPsi h l ψ_g) (Set.Ioi h) h = 0 := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hsys := (oneJump_linear_system_iff hh hl (ψ_g := ψ_g)).mpr ⟨rfl, rfl, rfl, rfl⟩
  rw [derivWithin_oneJumpPsi_Iio hh hl ψ_g, derivWithin_oneJumpPsi_Ioi h l ψ_g, ekmanMode_one,
    ekmanMode_one_neg, ekmanMode_neg_apply]
  have hflux :
      oneJumpA h l ψ_g * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
          oneJumpB h l ψ_g * Complex.exp (-(1 + Complex.I) * (h : ℂ)) +
        (l : ℂ) * oneJumpD h l ψ_g *
          Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) = 0 := by
    linear_combination hsys.2.2.2
  calc
    -((1 + Complex.I) *
          (oneJumpA h l ψ_g * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
            oneJumpB h l ψ_g * Complex.exp (-(1 + Complex.I) * (h : ℂ)))) +
        (l : ℂ) ^ 2 *
          -(((1 + Complex.I) / (l : ℂ)) *
            (oneJumpD h l ψ_g * Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ))))) =
      -(1 + Complex.I) *
        (oneJumpA h l ψ_g * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
          oneJumpB h l ψ_g * Complex.exp (-(1 + Complex.I) * (h : ℂ)) +
          (l : ℂ) * oneJumpD h l ψ_g *
            Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ)))) := by
      field_simp; ring
    _ = 0 := by rw [hflux, mul_zero]

/-! ### Weak BVP characterization, uniqueness, and constant-viscosity reduction -/

private lemma weakPairing_oneJumpPiecewiseAnsatz {h l : ℝ} (hh : 0 < h) (hl : 0 < l)
    (A B C D ψ_g : ℂ) {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    MeasureTheory.IntegrableOn
      (fun z ↦
        (oneJumpViscosity h l z : ℂ) * deriv (oneJumpPiecewiseAnsatz h l A B C D ψ_g) z *
            deriv φ z +
          2 * Complex.I * (oneJumpPiecewiseAnsatz h l A B C D ψ_g z - ψ_g) * φ z)
      (Set.Ioi 0) ∧
    (∫ z in Set.Ioi 0,
      ((oneJumpViscosity h l z : ℂ) * deriv (oneJumpPiecewiseAnsatz h l A B C D ψ_g) z *
          deriv φ z +
        2 * Complex.I * (oneJumpPiecewiseAnsatz h l A B C D ψ_g z - ψ_g) * φ z)) =
      (deriv (ekmanLayerAnsatz 1 A B ψ_g) h -
        (l : ℂ) ^ 2 * deriv (ekmanLayerAnsatz l C D ψ_g) h) * φ h := by
  let ψ := oneJumpPiecewiseAnsatz h l A B C D ψ_g
  let f₁ := ekmanLayerAnsatz 1 A B ψ_g
  let f₂ := ekmanLayerAnsatz l C D ψ_g
  let g : ℝ → ℂ := fun z ↦
    (oneJumpViscosity h l z : ℂ) * deriv ψ z * deriv φ z +
      2 * Complex.I * (ψ z - ψ_g) * φ z
  let g₁ : ℝ → ℂ := fun z ↦
    (((1 : ℝ) : ℂ) ^ 2) * deriv f₁ z * deriv φ z + 2 * Complex.I * (f₁ z - ψ_g) * φ z
  let g₂ : ℝ → ℂ := fun z ↦
    ((l : ℂ) ^ 2) * deriv f₂ z * deriv φ z + 2 * Complex.I * (f₂ z - ψ_g) * φ z
  obtain ⟨R₀, _, hvanish, hcutoff⟩ := hφ.exists_cutoff
  let R : ℝ := max R₀ (h + 1)
  have hR₀ : R₀ ≤ R := le_max_left R₀ (h + 1)
  have hhR : h ≤ R := (lt_add_one h).le.trans (le_max_right R₀ (h + 1))
  have hφ0 : φ 0 = 0 := hφ.eval_zero
  have hφR : φ R = 0 := (hvanish R hR₀).1
  obtain ⟨hφ_diff, hφ'_cont⟩ := contDiff_one_iff_deriv.mp hφ.contDiff
  have hdf₁_cont : Continuous (deriv f₁) :=
    Differentiable.continuous fun z ↦
      (hasDerivAt_deriv_ekmanLayerAnsatz 1 A B ψ_g z).differentiableAt
  have hdf₂_cont : Continuous (deriv f₂) :=
    Differentiable.continuous fun z ↦
      (hasDerivAt_deriv_ekmanLayerAnsatz l C D ψ_g z).differentiableAt
  have hg₁_cont : Continuous g₁ :=
    ((continuous_const.mul hdf₁_cont).mul hφ'_cont).add
      ((continuous_const.mul ((continuous_ekmanLayerAnsatz 1 A B ψ_g).sub continuous_const)).mul
        hφ_diff.continuous)
  have hg₂_cont : Continuous g₂ :=
    ((continuous_const.mul hdf₂_cont).mul hφ'_cont).add
      ((continuous_const.mul ((continuous_ekmanLayerAnsatz l C D ψ_g).sub continuous_const)).mul
        hφ_diff.continuous)
  have hg_eq_Ioo : ∀ z ∈ Set.Ioo 0 h, g z = g₁ z := fun z hz ↦ by
    have hnhds : ψ =ᶠ[nhds z] f₁ := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw using oneJumpPiecewiseAnsatz_of_lt hw.2
    have hK : oneJumpViscosity h l z = 1 := oneJumpViscosity_of_mem_Ico ⟨hz.1.le, hz.2⟩
    dsimp [g, g₁]
    rw [hnhds.deriv_eq, show ψ z = f₁ z from oneJumpPiecewiseAnsatz_of_lt hz.2, hK,
      Complex.ofReal_one, one_pow]
  have hg_eq_Ioi : ∀ z ∈ Set.Ioi h, g z = g₂ z := fun z hz ↦ by
    have hnhds : ψ =ᶠ[nhds z] f₂ := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw using oneJumpPiecewiseAnsatz_of_ge hw.le
    have hK : oneJumpViscosity h l z = l ^ 2 := oneJumpViscosity_of_gt hz
    dsimp [g, g₂]
    rw [hnhds.deriv_eq, show ψ z = f₂ z from oneJumpPiecewiseAnsatz_of_ge hz.le, hK,
      Complex.ofReal_pow]
  have hae_ne_h : ∀ᵐ z : ℝ ∂MeasureTheory.volume, z ≠ h := by rw [MeasureTheory.ae_iff]; simp
  have hae_g₁_restrict : g₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 h)] g := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hae_ne_h] with z hne hz
    exact (hg_eq_Ioo z ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩).symm
  have hint_g_lower : MeasureTheory.IntegrableOn g (Set.Ioc 0 h) :=
    hg₁_cont.integrableOn_Ioc.congr_fun_ae hae_g₁_restrict
  have hint_g_upper : MeasureTheory.IntegrableOn g (Set.Ioc h R) :=
    hg₂_cont.integrableOn_Ioc.congr_fun (fun z hz ↦ (hg_eq_Ioi z hz.1).symm) measurableSet_Ioc
  have hint_g_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc 0 R) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hh.le hhR]
    exact hint_g_lower.union hint_g_upper
  obtain ⟨hint_iff, hint_val⟩ :=
    hcutoff hR₀ (fun z ↦ (oneJumpViscosity h l z : ℂ) * deriv ψ z)
      (fun z ↦ 2 * Complex.I * (ψ z - ψ_g))
  refine ⟨hint_iff.mpr hint_g_Ioc, ?_⟩
  rw [hint_val]
  change (∫ z in (0 : ℝ)..R, g z) = _
  have h_ivl_lower : IntervalIntegrable g MeasureTheory.volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr hint_g_lower
  have h_ivl_upper : IntervalIntegrable g MeasureTheory.volume h R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hhR).mpr hint_g_upper
  rw [← intervalIntegral.integral_add_adjacent_intervals h_ivl_lower h_ivl_upper]
  have hcongr1 : (∫ z in (0 : ℝ)..h, g z) = ∫ z in (0 : ℝ)..h, g₁ z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne_h] with z hne hz
    rw [Set.uIoc_of_le hh.le] at hz
    exact hg_eq_Ioo z ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩
  have hcongr2 : (∫ z in h..R, g z) = ∫ z in h..R, g₂ z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with z hz
    rw [Set.uIoc_of_le hhR] at hz
    exact hg_eq_Ioi z hz.1
  rw [hcongr1, hcongr2]
  have hibp1 := intervalIntegral_ekmanLayerAnsatz_ibp (l := 1) one_ne_zero A B ψ_g hφ.contDiff hh.le
  have hibp2 := intervalIntegral_ekmanLayerAnsatz_ibp hl.ne' C D ψ_g hφ.contDiff hhR
  simp only [Complex.ofReal_one] at hibp1
  dsimp [g₁, g₂, f₁, f₂]
  rw [hibp1, hibp2, hφ0, hφR]
  ring

private lemma continuousOn_oneJumpPiecewiseAnsatz_iff {h l : ℝ} (hh : 0 < h)
    {A B C D ψ_g : ℂ} :
    ContinuousOn (oneJumpPiecewiseAnsatz h l A B C D ψ_g) (Set.Ici 0) ↔
      ekmanLayerAnsatz 1 A B ψ_g h = ekmanLayerAnsatz l C D ψ_g h := by
  let ψ := oneJumpPiecewiseAnsatz h l A B C D ψ_g
  let f₁ := ekmanLayerAnsatz 1 A B ψ_g
  let f₂ := ekmanLayerAnsatz l C D ψ_g
  constructor
  · intro hcont
    have hcont_at : ContinuousAt ψ h := hcont.continuousAt (Ici_mem_nhds hh)
    have htend_ψ : Filter.Tendsto ψ (nhdsWithin h (Set.Iio h)) (nhds (ψ h)) :=
      hcont_at.continuousWithinAt
    have hev : ψ =ᶠ[nhdsWithin h (Set.Iio h)] f₁ := by
      filter_upwards [self_mem_nhdsWithin] with z hz using oneJumpPiecewiseAnsatz_of_lt hz
    have htend_f₁ : Filter.Tendsto f₁ (nhdsWithin h (Set.Iio h)) (nhds (ψ h)) :=
      htend_ψ.congr' hev
    have htend_f₁' : Filter.Tendsto f₁ (nhdsWithin h (Set.Iio h)) (nhds (f₁ h)) :=
      (continuous_ekmanLayerAnsatz 1 A B ψ_g).continuousAt.continuousWithinAt
    have hne : (nhdsWithin h (Set.Iio h)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
    have heq : f₁ h = ψ h := tendsto_nhds_unique htend_f₁' htend_f₁
    exact heq.trans (oneJumpPiecewiseAnsatz_of_ge le_rfl)
  · exact fun hmatch ↦ (continuous_oneJumpPiecewiseAnsatz_of_match hmatch).continuousOn

/-- Full weak boundary-value characterization of `oneJumpPiecewiseAnsatz`: for $h > 0$ and
$l > 0$, the piecewise layer profile satisfies `HasEkmanBoundaryConditions` and
`IsWeakEkmanSolution (oneJumpViscosity h l)` if and only if $(A, B, C, D)$ equals the closed-form
tuple `(oneJumpA h l ψ_g, oneJumpB h l ψ_g, oneJumpC, oneJumpD h l ψ_g)`. -/
theorem isWeakEkmanSolution_oneJumpPiecewiseAnsatz_iff {h l : ℝ} (hh : 0 < h) (hl : 0 < l)
    {A B C D ψ_g : ℂ} :
    HasEkmanBoundaryConditions ψ_g (oneJumpPiecewiseAnsatz h l A B C D ψ_g) ∧
      IsWeakEkmanSolution (oneJumpViscosity h l) ψ_g (oneJumpPiecewiseAnsatz h l A B C D ψ_g) ↔
    A = oneJumpA h l ψ_g ∧ B = oneJumpB h l ψ_g ∧ C = oneJumpC ∧ D = oneJumpD h l ψ_g := by
  rw [← oneJump_linear_system_iff hh hl, hasEkmanBoundaryConditions_iff, isWeakEkmanSolution_iff]
  have hzero_iff : oneJumpPiecewiseAnsatz h l A B C D ψ_g 0 = 0 ↔ A + B + ψ_g = 0 := by
    rw [oneJumpPiecewiseAnsatz_of_lt hh, ekmanLayerAnsatz_zero]
  have htend_iff :
      Filter.Tendsto (oneJumpPiecewiseAnsatz h l A B C D ψ_g) Filter.atTop (nhds ψ_g) ↔ C = 0 := by
    have hev :
        oneJumpPiecewiseAnsatz h l A B C D ψ_g =ᶠ[Filter.atTop] ekmanLayerAnsatz l C D ψ_g := by
      filter_upwards [Filter.eventually_ge_atTop h] with z hz using
        oneJumpPiecewiseAnsatz_of_ge hz
    rw [Filter.tendsto_congr' hev, tendsto_ekmanLayerAnsatz_atTop_iff hl C D ψ_g]
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; norm_num at hre
  constructor
  · rintro ⟨⟨h0, htend⟩, ⟨hcont, hweak⟩⟩
    have hC : C = 0 := htend_iff.mp htend
    have hAB : A + B + ψ_g = 0 := hzero_iff.mp h0
    have hmatch := (continuousOn_oneJumpPiecewiseAnsatz_iff hh).mp hcont
    rw [hC, ekmanLayerAnsatz_def, ekmanLayerAnsatz_def, zero_mul, zero_add, add_left_inj,
      ekmanMode_one, ekmanMode_one_neg, ekmanMode_neg_apply] at hmatch
    have htest : IsEkmanTestFunction (quarticBump h (h / 2)) :=
      isEkmanTestFunction_quarticBump (half_pos hh) (half_lt_self hh)
    have hint_zero := (hweak (quarticBump h (h / 2)) htest).2
    rw [(weakPairing_oneJumpPiecewiseAnsatz hh hl A B C D ψ_g htest).2,
      quarticBump_self (half_pos hh), mul_one] at hint_zero
    rw [hC, deriv_ekmanLayerAnsatz, sq_mul_deriv_ekmanLayerAnsatz hl.ne', Complex.ofReal_one,
      div_one, zero_mul, zero_sub, ekmanMode_one, ekmanMode_one_neg,
      ekmanMode_neg_apply] at hint_zero
    have hflux_factor :
        (1 + Complex.I) *
          ((A * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
              B * Complex.exp (-(1 + Complex.I) * (h : ℂ))) -
            (-(l : ℂ) * D * Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ))))) = 0 := by
      linear_combination hint_zero
    have hflux :
        A * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
          B * Complex.exp (-(1 + Complex.I) * (h : ℂ)) =
        -(l : ℂ) * D * Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ))) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hflux_factor).resolve_left h1I_ne)
    exact ⟨hC, hAB, hmatch, hflux⟩
  · rintro ⟨hC, hAB, hmatch, hflux⟩
    refine ⟨⟨hzero_iff.mpr hAB, htend_iff.mpr hC⟩, ⟨?_, fun φ hφ ↦ ?_⟩⟩
    · rw [continuousOn_oneJumpPiecewiseAnsatz_iff hh, hC, ekmanLayerAnsatz_def,
        ekmanLayerAnsatz_def, zero_mul, zero_add, add_left_inj, ekmanMode_one, ekmanMode_one_neg,
        ekmanMode_neg_apply]
      exact hmatch
    · obtain ⟨hint_on, hint_val⟩ := weakPairing_oneJumpPiecewiseAnsatz hh hl A B C D ψ_g hφ
      refine ⟨hint_on, ?_⟩
      rw [hint_val, hC, deriv_ekmanLayerAnsatz, sq_mul_deriv_ekmanLayerAnsatz hl.ne',
        Complex.ofReal_one, div_one, zero_mul, zero_sub, ekmanMode_one, ekmanMode_one_neg,
        ekmanMode_neg_apply]
      have hdiff_zero :
          (1 + Complex.I) *
              (A * Complex.exp ((1 + Complex.I) * (h : ℂ)) -
                B * Complex.exp (-(1 + Complex.I) * (h : ℂ))) -
            (1 + Complex.I) * (l : ℂ) *
              -(D * Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / (l : ℂ)))) = 0 := by
        linear_combination (1 + Complex.I) * hflux
      rw [hdiff_zero, zero_mul]

/-- For $h > 0$ and $l > 0$, `oneJumpPsi h l ψ_g` is a weak solution of the non-dimensional Ekman
equation with eddy viscosity `oneJumpViscosity h l`. -/
theorem isWeakEkmanSolution_oneJumpPsi {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (ψ_g : ℂ) :
    IsWeakEkmanSolution (oneJumpViscosity h l) ψ_g (oneJumpPsi h l ψ_g) := by
  rw [funext (oneJumpPsi_def h l ψ_g)]
  exact ((isWeakEkmanSolution_oneJumpPiecewiseAnsatz_iff hh hl).mpr ⟨rfl, rfl, rfl, rfl⟩).2

private lemma eq_ansatz_at_closure_point {s : Set ℝ} {ψ f : ℝ → ℂ} {x₀ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hf_cont : Continuous f)
    (hs_sub : s ⊆ Set.Ici 0) (hx₀_nonneg : 0 ≤ x₀) (hx₀_cl : x₀ ∈ closure s)
    (heq : ∀ z ∈ s, ψ z = f z) : ψ x₀ = f x₀ := by
  have hne : (nhdsWithin x₀ s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx₀_cl
  have hev : ψ =ᶠ[nhdsWithin x₀ s] f := by
    filter_upwards [self_mem_nhdsWithin] with z hz using heq z hz
  exact tendsto_nhds_unique ((hψ_cont x₀ hx₀_nonneg).mono hs_sub)
    (hf_cont.continuousAt.continuousWithinAt.congr' hev.symm)

/-- Global uniqueness on $[0, \infty)$ for the one-jump Ekman weak boundary-value problem: for
$h > 0$ and $l > 0$, any profile $\psi : \mathbb{R} \to \mathbb{C}$ satisfying
`HasEkmanBoundaryConditions`, `IsWeakEkmanSolution (oneJumpViscosity h l)`, and the classical
constant-layer ODEs on $(0, h)$ and $(h, \infty)$ coincides with `oneJumpPsi h l ψ_g` at every
altitude $z \ge 0$. -/
theorem eq_oneJumpPsi_of_isWeakEkmanSolution {h l : ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (hh : 0 < h) (hl : 0 < l) (hbc : HasEkmanBoundaryConditions ψ_g ψ)
    (hweak : IsWeakEkmanSolution (oneJumpViscosity h l) ψ_g ψ)
    (hlow : IsConstantLayerSolutionOn 1 ψ_g ψ (Set.Ioo 0 h))
    (hupp : IsConstantLayerSolutionOn l ψ_g ψ (Set.Ioi h)) :
    ∀ z ≥ 0, ψ z = oneJumpPsi h l ψ_g z := by
  obtain ⟨⟨A, B⟩, hAB, _⟩ := (isConstantLayerSolutionOn_iff_existsUnique_ansatz zero_lt_one ψ_g
    isOpen_Ioo (convex_Ioo 0 h) ⟨h / 2, half_pos hh, half_lt_self hh⟩).mp hlow
  obtain ⟨⟨C, D⟩, hCD, _⟩ := (isConstantLayerSolutionOn_iff_existsUnique_ansatz hl ψ_g
    isOpen_Ioi (convex_Ioi h) ⟨h + 1, lt_add_one h⟩).mp hupp
  let ψ_ans := oneJumpPiecewiseAnsatz h l A B C D ψ_g
  have hψ0 : ψ 0 = ekmanLayerAnsatz 1 A B ψ_g 0 :=
    eq_ansatz_at_closure_point (s := Set.Ioo 0 h) hweak.continuousOn
      (continuous_ekmanLayerAnsatz 1 A B ψ_g) (fun _ hz ↦ hz.1.le) le_rfl
      (by rw [closure_Ioo hh.ne]; exact Set.left_mem_Icc.mpr hh.le) hAB
  have hψh : ψ h = ekmanLayerAnsatz l C D ψ_g h :=
    eq_ansatz_at_closure_point (s := Set.Ioi h) hweak.continuousOn
      (continuous_ekmanLayerAnsatz l C D ψ_g) (fun _ hz ↦ hh.le.trans hz.le) hh.le
      (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl) hCD
  have heq_Ici : ∀ z ∈ Set.Ici 0, ψ z = ψ_ans z := fun z hz ↦ by
    rcases lt_or_ge z h with hlt | hge
    · rw [show ψ_ans z = ekmanLayerAnsatz 1 A B ψ_g z from oneJumpPiecewiseAnsatz_of_lt hlt]
      rcases eq_or_lt_of_le hz with rfl | hpos
      · exact hψ0
      · exact hAB z ⟨hpos, hlt⟩
    · rw [show ψ_ans z = ekmanLayerAnsatz l C D ψ_g z from oneJumpPiecewiseAnsatz_of_ge hge]
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hψh
      · exact hCD z hgt
  have hbc_ans : HasEkmanBoundaryConditions ψ_g ψ_ans := by
    rw [hasEkmanBoundaryConditions_iff]
    refine ⟨(heq_Ici 0 (Set.mem_Ici.mpr le_rfl)).symm.trans hbc.eval_zero, ?_⟩
    refine hbc.tendsto_atTop.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz using heq_Ici z hz
  have hweak_ans : IsWeakEkmanSolution (oneJumpViscosity h l) ψ_g ψ_ans := by
    rw [isWeakEkmanSolution_iff]
    refine ⟨hweak.continuousOn.congr fun z hz ↦ (heq_Ici z hz).symm, fun φ hφ ↦ ?_⟩
    have hfun_eq : Set.EqOn
        (fun z ↦ (oneJumpViscosity h l z : ℂ) * deriv ψ z * deriv φ z +
          2 * Complex.I * (ψ z - ψ_g) * φ z)
        (fun z ↦ (oneJumpViscosity h l z : ℂ) * deriv ψ_ans z * deriv φ z +
          2 * Complex.I * (ψ_ans z - ψ_g) * φ z) (Set.Ioi 0) := fun z hz ↦ by
      have hnhds : ψ =ᶠ[nhds z] ψ_ans := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw using heq_Ici w hw.le
      dsimp; rw [hnhds.deriv_eq, heq_Ici z hz.le]
    exact ⟨(hweak.integrableOn hφ).congr_fun hfun_eq measurableSet_Ioi,
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun_eq).symm.trans
        (hweak.integral_eq_zero hφ)⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    (isWeakEkmanSolution_oneJumpPiecewiseAnsatz_iff hh hl).mp ⟨hbc_ans, hweak_ans⟩
  exact fun z hz ↦ (heq_Ici z hz).trans (oneJumpPsi_def h l ψ_g z).symm

/-- Classical constant-viscosity Ekman reduction: when $l = 1$ and $h > 0$, the one-jump profile
`oneJumpPsi h 1 ψ_g` reduces globally to $\psi_g (1 - e^{-(1 + i)z})$. -/
theorem oneJumpPsi_one {h : ℝ} (hh : 0 < h) (ψ_g : ℂ) (z : ℝ) :
    oneJumpPsi h 1 ψ_g z = ψ_g * (1 - ekmanMode 1 (-z)) := by
  have hexp_eq :
      Complex.exp (-(1 + Complex.I) * (h : ℂ)) =
        Complex.exp (-(((1 + Complex.I) * (h : ℂ)) / ((1 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_one, div_one]; congr 1; ring
  have hsys :
      0 = oneJumpA h 1 ψ_g ∧ -ψ_g = oneJumpB h 1 ψ_g ∧
        0 = oneJumpC ∧ -ψ_g = oneJumpD h 1 ψ_g := by
    refine (oneJump_linear_system_iff hh zero_lt_one).mp ⟨rfl, by ring, ?_, ?_⟩
    · rw [hexp_eq]; ring
    · rw [hexp_eq, Complex.ofReal_one]; ring
  rcases lt_or_ge z h with hlt | hge
  · rw [oneJumpPsi_of_lt hlt, ← hsys.1, ← hsys.2.1, ekmanLayerAnsatz_def]; ring
  · rw [oneJumpPsi_of_ge hge, ← hsys.2.2.2, ekmanLayerAnsatz_def]; ring

end EkmanSpiral

end
