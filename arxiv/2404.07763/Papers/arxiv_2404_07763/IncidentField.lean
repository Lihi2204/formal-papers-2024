module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jue Wang, Yujie Wang, Lei Zhang, Enxi
   Zheng, "Near-field reconstruction of periodic structures with superimposed illumination",
   arXiv:2404.07763 (v1), https://arxiv.org/abs/2404.07763. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07763.Geometry
public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicGratingBVP
public import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Superposition Incident Field, Helmholtz Erratum across `y = H`, and DtN Boundary Datum

Section 2 of *Near-field reconstruction of periodic structures with superimposed illumination*
(`arXiv:2404.07763v1`):

1. **Incident fields and quasi-periodicity**: `incidentPlaneWave` (`u^{inc}`),
   `incidentEvanescentWave` (`\widetilde{u^{inc}}`), and `superposedIncidentWave` (`u^I`), with
   global continuity and `α`-quasi-periodicity (`α = κ sin θ`).
2. **Sharp Helmholtz repair away from `y = H`**: `ContDiffOn ℝ ⊤` and pointwise Helmholtz on
   `{p | p 1 ≠ H}` and `{p | p 1 < H}`, plus `IsWeakHelmholtzOn` on `belowHeightOpens H`,
   `PeriodicGrating.gratingSlabOpens`, and `PeriodicGrating.gratingCellOpens` for `h < H`.
3. **Helmholtz erratum in `Ω_f`**: non-differentiability along `{y = H}` (vertical jump
   `-2 √(α̃² - κ²) exp(i α̃ x) ≠ 0`), failure of `IsWeakHelmholtzOn` on
   `gratingCellOmegaFOpens` and `PeriodicGrating.gratingUpperStripOpens`, and witness
   `exists_superposedIncident_erratum_witness`.
4. **DtN boundary datum**: `incidentBoundaryMismatch` (`ρ = ∂_y u^I - T u^I`) and its exact mode
   formula `coeff_incidentBoundaryMismatch`.

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07763

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open Elasticity (planarRealVecMk planarPartial)
open scoped Distributions Laplacian Topology

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma continuous_coord_inc (j : Fin 2) : Continuous (fun p : E₂ ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma planarRealVecMk_eq_linComb_inc (x y : ℝ) :
    planarRealVecMk x y = x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma continuous_horiz_slice_inc (y : ℝ) :
    Continuous (fun x : ℝ ↦ planarRealVecMk x y) := by
  simp_rw [planarRealVecMk_eq_linComb_inc]; fun_prop

private lemma continuous_vert_slice_inc (x : ℝ) :
    Continuous (fun y : ℝ ↦ planarRealVecMk x y) := by
  simp_rw [planarRealVecMk_eq_linComb_inc]; fun_prop

private lemma hasDerivAt_vert_planarRealVecMk (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarRealVecMk x s) (Elasticity.planarBasis 1) y := by
  simp_rw [planarRealVecMk_eq_linComb_inc]
  exact (((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
    (x • Elasticity.planarBasis 0)).congr_deriv (one_smul ℝ _)

/-! ### 1. Incident Plane, Evanescent, and Superposed Fields -/

/-- Time-harmonic incident plane wave `u^{inc}(x, y) = exp(i α x - i β y)` with
`α = κ sin θ` and `β = κ cos θ`. -/
def incidentPlaneWave (κ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * (p 0 : ℂ) -
    Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) * (p 1 : ℂ))

/-- Unapplied definitional equality for `incidentPlaneWave`. -/
theorem incidentPlaneWave_def (κ θ : ℝ) :
    incidentPlaneWave κ θ = fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * (p 0 : ℂ) -
        Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) * (p 1 : ℂ)) := by rfl

/-- Pointwise evaluation of `incidentPlaneWave`. -/
@[simp, grind =]
theorem incidentPlaneWave_apply (κ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave κ θ p =
      Complex.exp (Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * (p 0 : ℂ) -
        Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) * (p 1 : ℂ)) := by rfl

/-- Evanescent incident wave `\widetilde{u^{inc}}(x, y) = exp(i α̃ x + i β̃ |y - H|)` anchored at
height `y = H` with tangential wavenumber `α̃ = α + (2π / Λ) n₀` and vertical wavenumber `β̃`. -/
def incidentEvanescentWave (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (p 0 : ℂ) +
    Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ * ((|p 1 - H| : ℝ) : ℂ))

/-- Unapplied definitional equality for `incidentEvanescentWave`. -/
theorem incidentEvanescentWave_def (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    incidentEvanescentWave Λ κ θ n₀ H = fun p : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          ((|p 1 - H| : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `incidentEvanescentWave`. -/
@[simp, grind =]
theorem incidentEvanescentWave_apply (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    incidentEvanescentWave Λ κ θ n₀ H p =
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          ((|p 1 - H| : ℝ) : ℂ)) := by rfl

/-- On an evanescent order `κ < |α̃|` (`κ ≥ 0`), `i β̃ |y - H| = -√(α̃² - κ²) |y - H|`. -/
theorem incidentEvanescentWave_eq_of_evanescent {Λ κ θ : ℝ} {n₀ : ℤ} (hκ : 0 ≤ κ)
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|)
    (H : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    incidentEvanescentWave Λ κ θ n₀ H p =
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (p 0 : ℂ) -
        ((Real.sqrt (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ ^ 2 - κ ^ 2) *
          |p 1 - H| : ℝ) : ℂ)) := by
  rw [incidentEvanescentWave_apply, PeriodicGrating.rayleighBeta_of_lt hκ hevan]
  congr 1; simp only [Complex.ofReal_mul]; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]; ring

/-- Evaluation of `incidentEvanescentWave` below `y = H`. -/
theorem incidentEvanescentWave_of_lt (Λ κ θ : ℝ) (n₀ : ℤ) {H : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 < H) :
    incidentEvanescentWave Λ κ θ n₀ H p =
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          ((H - p 1 : ℝ) : ℂ)) := by
  rw [incidentEvanescentWave_apply, abs_of_neg (sub_neg.mpr hp), neg_sub]

/-- Evaluation of `incidentEvanescentWave` above `y = H`. -/
theorem incidentEvanescentWave_of_gt (Λ κ θ : ℝ) (n₀ : ℤ) {H : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : H < p 1) :
    incidentEvanescentWave Λ κ θ n₀ H p =
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (p 0 : ℂ) +
        Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          ((p 1 - H : ℝ) : ℂ)) := by
  rw [incidentEvanescentWave_apply, abs_of_pos (sub_pos.mpr hp)]

/-- Superposition incident field `u^I = u^{inc} + \widetilde{u^{inc}}`. -/
def superposedIncidentWave (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  incidentPlaneWave κ θ p + incidentEvanescentWave Λ κ θ n₀ H p

/-- Unapplied definitional equality for `superposedIncidentWave`. -/
theorem superposedIncidentWave_def (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    superposedIncidentWave Λ κ θ n₀ H = fun p : EuclideanSpace ℝ (Fin 2) ↦
      incidentPlaneWave κ θ p + incidentEvanescentWave Λ κ θ n₀ H p := by rfl

/-- Pointwise evaluation of `superposedIncidentWave`. -/
@[simp, grind =]
theorem superposedIncidentWave_apply (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    superposedIncidentWave Λ κ θ n₀ H p =
      incidentPlaneWave κ θ p + incidentEvanescentWave Λ κ θ n₀ H p := by rfl

/-- Continuity of `incidentPlaneWave` on `ℝ²`. -/
theorem continuous_incidentPlaneWave (κ θ : ℝ) : Continuous (incidentPlaneWave κ θ) := by
  rw [incidentPlaneWave_def]; fun_prop

/-- Continuity of `incidentEvanescentWave` on `ℝ²` (including across `y = H`). -/
theorem continuous_incidentEvanescentWave (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    Continuous (incidentEvanescentWave Λ κ θ n₀ H) := by
  rw [incidentEvanescentWave_def]; fun_prop

/-- Continuity of `superposedIncidentWave` on `ℝ²`. -/
theorem continuous_superposedIncidentWave (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    Continuous (superposedIncidentWave Λ κ θ n₀ H) :=
  (continuous_incidentPlaneWave κ θ).add (continuous_incidentEvanescentWave Λ κ θ n₀ H)

/-- Global `α`-quasi-periodicity (`α = κ sin θ`) of the incident plane wave `u^{inc}`. -/
theorem incidentPlaneWave_quasiPeriodic (κ θ Λ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    incidentPlaneWave κ θ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * (((κ * Real.sin θ) * Λ : ℝ) : ℂ)) * incidentPlaneWave κ θ p := by
  simp only [incidentPlaneWave_apply, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring

/-- Global `α`-quasi-periodicity (`α = κ sin θ`) of the evanescent incident wave
`\widetilde{u^{inc}}` for `Λ ≠ 0`. -/
theorem incidentEvanescentWave_quasiPeriodic {Λ : ℝ} (hΛ : Λ ≠ 0) (κ θ : ℝ) (n₀ : ℤ)
    (H : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    incidentEvanescentWave Λ κ θ n₀ H (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * (((κ * Real.sin θ) * Λ : ℝ) : ℂ)) *
        incidentEvanescentWave Λ κ θ n₀ H p := by
  simp only [incidentEvanescentWave_apply, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  have hp : (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ * Λ : ℂ) =
      ((κ * Real.sin θ * Λ : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * (n₀ : ℂ) := by
    exact_mod_cast PeriodicGrating.quasiFreq_period hΛ (κ * Real.sin θ) n₀
  conv_rhs => rw [← Complex.exp_add, ← mul_one (Complex.exp _),
    ← Complex.exp_int_mul_two_pi_mul_I n₀, ← Complex.exp_add]
  congr 1; simp only [Complex.ofReal_add, Complex.ofReal_mul]
  simp only [Complex.ofReal_mul] at hp; linear_combination Complex.I * hp

/-- Global `α`-quasi-periodicity (`α = κ sin θ`) of the superposed incident wave `u^I`
everywhere on `ℝ²`. -/
theorem superposedIncidentWave_quasiPeriodic {Λ : ℝ} (hΛ : Λ ≠ 0) (κ θ : ℝ) (n₀ : ℤ)
    (H : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    superposedIncidentWave Λ κ θ n₀ H (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * (((κ * Real.sin θ) * Λ : ℝ) : ℂ)) *
        superposedIncidentWave Λ κ θ n₀ H p := by
  rw [superposedIncidentWave_apply, incidentPlaneWave_quasiPeriodic,
    incidentEvanescentWave_quasiPeriodic hΛ, ← mul_add, ← superposedIncidentWave_apply]

/-! ### 2. Smoothness and Helmholtz Repair Away from `y = H` -/

/-- The open lower half-plane `{p ∈ ℝ² | p₁ < H}` is open. -/
theorem isOpen_belowHeightSet (H : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 1 < H} :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

/-- Open lower half-plane `{p ∈ ℝ² | p₁ < H}` lying strictly below the evanescent interface
`y = H`. -/
def belowHeightOpens (H : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | p 1 < H}, isOpen_belowHeightSet H⟩

/-- Unapplied definitional equality for `belowHeightOpens`. -/
theorem belowHeightOpens_def (H : ℝ) :
    belowHeightOpens H =
      ⟨{p : EuclideanSpace ℝ (Fin 2) | p 1 < H}, isOpen_belowHeightSet H⟩ := by rfl

/-- Underlying set of `belowHeightOpens H`. -/
@[simp, grind =]
theorem coe_belowHeightOpens (H : ℝ) :
    (belowHeightOpens H : Set (EuclideanSpace ℝ (Fin 2))) =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 < H} := by rfl

/-- Membership characterization for `belowHeightOpens H`. -/
@[simp, grind =]
theorem mem_belowHeightOpens_iff {H : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ belowHeightOpens H ↔ p 1 < H := by rfl

private lemma contDiff_exp_affine (c₀ c₁ c₂ : ℂ) :
    ContDiff ℝ ⊤ (fun p : E₂ ↦ Complex.exp (c₀ * (p 0 : ℂ) + c₁ * (p 1 : ℂ) + c₂)) := by
  let L0 : E₂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 0)
  let L1 : E₂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 1)
  exact Complex.contDiff_exp.comp
    (((contDiff_const.mul L0.contDiff).add (contDiff_const.mul L1.contDiff)).add contDiff_const)

private lemma planarPartial_exp_affine (c₀ c₁ c₂ : ℂ) (p : E₂) :
    planarPartial 0 (fun q : E₂ ↦ Complex.exp (c₀ * (q 0 : ℂ) + c₁ * (q 1 : ℂ) + c₂)) p =
      c₀ * Complex.exp (c₀ * (p 0 : ℂ) + c₁ * (p 1 : ℂ) + c₂) ∧
    planarPartial 1 (fun q : E₂ ↦ Complex.exp (c₀ * (q 0 : ℂ) + c₁ * (q 1 : ℂ) + c₂)) p =
      c₁ * Complex.exp (c₀ * (p 0 : ℂ) + c₁ * (p 1 : ℂ) + c₂) := by
  let F : E₂ →L[ℝ] ℂ := c₀ • (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
    c₁ • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
  have hd_arg : HasFDerivAt (fun q : E₂ ↦ c₀ * (q 0 : ℂ) + c₁ * (q 1 : ℂ) + c₂) F p := by
    simp_rw [show ∀ q : E₂, c₀ * (q 0 : ℂ) + c₁ * (q 1 : ℂ) + c₂ = F q + c₂ from
      fun q ↦ by simp [F, smul_eq_mul]]
    simpa [add_zero] using F.hasFDerivAt.fun_add (hasFDerivAt_const c₂ p)
  have hd_exp : HasFDerivAt (fun q : E₂ ↦ Complex.exp (c₀ * (q 0 : ℂ) + c₁ * (q 1 : ℂ) + c₂))
      (Complex.exp (c₀ * (p 0 : ℂ) + c₁ * (p 1 : ℂ) + c₂) • F) p :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt p hd_arg
  exact ⟨by rw [hd_exp.planarPartial 0]; simp [F, smul_eq_mul, mul_comm],
    by rw [hd_exp.planarPartial 1]; simp [F, smul_eq_mul, mul_comm]⟩

private lemma planarScalarLaplacian_exp_affine (c₀ c₁ c₂ : ℂ) (p : E₂) :
    Elasticity.planarScalarLaplacian
        (fun q : E₂ ↦ Complex.exp (c₀ * (q 0 : ℂ) + c₁ * (q 1 : ℂ) + c₂)) p =
      (c₀ ^ 2 + c₁ ^ 2) * Complex.exp (c₀ * (p 0 : ℂ) + c₁ * (p 1 : ℂ) + c₂) := by
  have h0 := funext fun q ↦ (planarPartial_exp_affine c₀ c₁ c₂ q).1
  have h1 := funext fun q ↦ (planarPartial_exp_affine c₀ c₁ c₂ q).2
  rw [Elasticity.planarScalarLaplacian_def, h0, h1, Elasticity.planarPartial_const_mul,
    Elasticity.planarPartial_const_mul, (planarPartial_exp_affine c₀ c₁ c₂ p).1,
    (planarPartial_exp_affine c₀ c₁ c₂ p).2]; ring

private lemma incidentPlaneWave_eq_exp_affine (κ θ : ℝ) :
    incidentPlaneWave κ θ = fun q : E₂ ↦
      Complex.exp ((Complex.I * ((κ * Real.sin θ : ℝ) : ℂ)) * (q 0 : ℂ) +
        (-(Complex.I * ((κ * Real.cos θ : ℝ) : ℂ))) * (q 1 : ℂ) + 0) := by
  ext q; rw [incidentPlaneWave_apply]; ring_nf

/-- The incident plane wave `incidentPlaneWave` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ²`. -/
theorem contDiff_incidentPlaneWave (κ θ : ℝ) : ContDiff ℝ ⊤ (incidentPlaneWave κ θ) := by
  rw [incidentPlaneWave_eq_exp_affine]; exact contDiff_exp_affine _ _ _

/-- Pointwise Helmholtz equation for `incidentPlaneWave` everywhere on `ℝ²`. -/
theorem incidentPlaneWave_helmholtz (κ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (incidentPlaneWave κ θ) p +
      (κ : ℂ) ^ 2 * incidentPlaneWave κ θ p = 0 := by
  rw [incidentPlaneWave_eq_exp_affine, planarScalarLaplacian_exp_affine]
  have hs : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  simp only [Complex.ofReal_mul]
  calc _ = (Complex.I ^ 2 * (κ : ℂ) ^ 2 * ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) +
          (κ : ℂ) ^ 2) * Complex.exp _ := by ring
    _ = 0 := by rw [hs, Complex.I_sq]; ring

/-- The incident plane wave is a weak Helmholtz solution on every open subset `Ω ⊆ ℝ²`. -/
theorem isWeakHelmholtzOn_incidentPlaneWave (κ θ : ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) Ω (incidentPlaneWave κ θ) := by
  have hc2 : ContDiff ℝ 2 (incidentPlaneWave κ θ) :=
    (contDiff_incidentPlaneWave κ θ).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  refine Elasticity.IsWeakHelmholtzOn.of_contDiffOn hc2.contDiffOn fun p _ ↦ ?_
  rw [Elasticity.laplacian_eq_planarScalarLaplacian hc2.contDiffAt,
    Complex.real_smul, Complex.ofReal_pow, incidentPlaneWave_helmholtz]

private lemma evan_eqOn_side (Λ κ θ : ℝ) (n₀ : ℤ) (H sg : ℝ) (S : Set E₂)
    (hs : ∀ p ∈ S, |p 1 - H| = sg * (p 1 - H)) :
    EqOn (incidentEvanescentWave Λ κ θ n₀ H) (fun p : E₂ ↦ Complex.exp
      ((Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ)) * (p 0 : ℂ) +
        ((sg : ℂ) * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀) *
          (p 1 : ℂ) +
        (-((sg : ℂ) * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          (H : ℂ))))) S := fun p hp ↦ by
  rw [incidentEvanescentWave_apply, hs p hp]; congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring

private lemma evan_eventuallyEq_of_ne {Λ κ θ : ℝ} {n₀ : ℤ} {H : ℝ} {p : E₂} (hp : p 1 ≠ H) :
    ∃ sg : ℝ, sg ^ 2 = 1 ∧ incidentEvanescentWave Λ κ θ n₀ H =ᶠ[𝓝 p] fun q : E₂ ↦ Complex.exp
      ((Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ)) * (q 0 : ℂ) +
        ((sg : ℂ) * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀) *
          (q 1 : ℂ) +
        (-((sg : ℂ) * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          (H : ℂ)))) := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact ⟨-1, by norm_num, Filter.eventually_of_mem ((isOpen_belowHeightSet H).mem_nhds hlt)
      (evan_eqOn_side Λ κ θ n₀ H (-1) _ fun _ hq ↦ by rw [abs_of_neg (sub_neg.mpr hq)]; ring)⟩
  · exact ⟨1, by norm_num, Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_coord_inc 1)).mem_nhds hgt)
      (evan_eqOn_side Λ κ θ n₀ H 1 _ fun _ hq ↦ by rw [abs_of_pos (sub_pos.mpr hq), one_mul])⟩

private lemma planarScalarLaplacian_congr_nhds {u v : E₂ → ℂ} {p : E₂} (h : u =ᶠ[𝓝 p] v) :
    Elasticity.planarScalarLaplacian u p = Elasticity.planarScalarLaplacian v p := by
  rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def,
    Elasticity.planarPartial_congr_nhds 0 (h.eventually_nhds.mono fun _ hq ↦
      Elasticity.planarPartial_congr_nhds 0 hq), Elasticity.planarPartial_congr_nhds 1
      (h.eventually_nhds.mono fun _ hq ↦ Elasticity.planarPartial_congr_nhds 1 hq)]

/-- Away from `{y = H}`, `incidentEvanescentWave` is real-analytic (`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_incidentEvanescentWave_ne_H (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    ContDiffOn ℝ ⊤ (incidentEvanescentWave Λ κ θ n₀ H)
      {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ H} := fun _ hp ↦ by
  obtain ⟨_, _, heq⟩ := evan_eventuallyEq_of_ne hp
  exact ((contDiff_exp_affine _ _ _).contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Pointwise Helmholtz equation for `incidentEvanescentWave` away from `{y = H}`. -/
theorem incidentEvanescentWave_helmholtz_ne_H {Λ κ θ : ℝ} {n₀ : ℤ} {H : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ≠ H) :
    Elasticity.planarScalarLaplacian (incidentEvanescentWave Λ κ θ n₀ H) p +
      (κ : ℂ) ^ 2 * incidentEvanescentWave Λ κ θ n₀ H p = 0 := by
  obtain ⟨sg, hsg, heq⟩ := evan_eventuallyEq_of_ne (Λ := Λ) (κ := κ) (θ := θ) (n₀ := n₀) hp
  rw [planarScalarLaplacian_congr_nhds heq, heq.self_of_nhds, planarScalarLaplacian_exp_affine]
  have hdisp : (Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ)) ^ 2 +
      ((sg : ℂ) * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀) ^ 2 +
      (κ : ℂ) ^ 2 = 0 := by
    rw [mul_pow, mul_pow, mul_pow, show (sg : ℂ) ^ 2 = 1 by exact_mod_cast hsg, one_mul,
      PeriodicGrating.rayleighBeta_sq, Complex.I_sq]; ring
  linear_combination hdisp * Complex.exp _

/-- **Sharp regularity repair on `{y ≠ H}`**: `superposedIncidentWave` is `ContDiffOn ℝ ⊤` on
`{p ∈ ℝ² | p₁ ≠ H}`. -/
theorem contDiffOn_superposedIncidentWave_ne_H (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    ContDiffOn ℝ ⊤ (superposedIncidentWave Λ κ θ n₀ H)
      {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ H} := by
  rw [superposedIncidentWave_def]
  exact (contDiff_incidentPlaneWave κ θ).contDiffOn.add
    (contDiffOn_incidentEvanescentWave_ne_H Λ κ θ n₀ H)

/-- **Sharp pointwise Helmholtz repair on `{y ≠ H}`**: `Δ u^I + κ² u^I = 0` at every point with
`p₁ ≠ H`. -/
theorem superposedIncidentWave_helmholtz_ne_H {Λ κ θ : ℝ} {n₀ : ℤ} {H : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ≠ H) :
    Elasticity.planarScalarLaplacian (superposedIncidentWave Λ κ θ n₀ H) p +
      (κ : ℂ) ^ 2 * superposedIncidentWave Λ κ θ n₀ H p = 0 := by
  have ho : IsOpen {q : E₂ | q 1 ≠ H} := isOpen_ne.preimage (continuous_coord_inc 1)
  have hc2_inc : ContDiffAt ℝ 2 (incidentPlaneWave κ θ) p :=
    ((contDiff_incidentPlaneWave κ θ).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
  have hc2_ev : ContDiffAt ℝ 2 (incidentEvanescentWave Λ κ θ n₀ H) p :=
    ((contDiffOn_incidentEvanescentWave_ne_H Λ κ θ n₀ H).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt (ho.mem_nhds hp)
  have hd_add (j : Fin 2) : planarPartial j (superposedIncidentWave Λ κ θ n₀ H) =ᶠ[𝓝 p]
      fun q ↦ planarPartial j (incidentPlaneWave κ θ) q +
        planarPartial j (incidentEvanescentWave Λ κ θ n₀ H) q :=
    Filter.eventually_of_mem (ho.mem_nhds hp) fun q hq ↦ by
      rw [superposedIncidentWave_def]
      exact Elasticity.planarPartial_add j
        ((contDiff_incidentPlaneWave κ θ).differentiable (by simp) q)
        (((contDiffOn_incidentEvanescentWave_ne_H Λ κ θ n₀ H).differentiableOn
          (by simp)).differentiableAt (ho.mem_nhds hq))
  rw [Elasticity.planarScalarLaplacian_def, Elasticity.planarPartial_congr_nhds 0 (hd_add 0),
    Elasticity.planarPartial_congr_nhds 1 (hd_add 1),
    Elasticity.planarPartial_add 0 (hc2_inc.differentiableAt_planarPartial 0)
      (hc2_ev.differentiableAt_planarPartial 0),
    Elasticity.planarPartial_add 1 (hc2_inc.differentiableAt_planarPartial 1)
      (hc2_ev.differentiableAt_planarPartial 1), superposedIncidentWave_apply]
  have h1 := incidentPlaneWave_helmholtz κ θ p
  have h2 := incidentEvanescentWave_helmholtz_ne_H hp (Λ := Λ) (κ := κ) (θ := θ) (n₀ := n₀)
  rw [Elasticity.planarScalarLaplacian_def] at h1 h2; linear_combination h1 + h2

/-- **Sharp regularity repair below `y = H`**: `superposedIncidentWave` is `ContDiffOn ℝ ⊤` on
`{p ∈ ℝ² | p₁ < H}`. -/
theorem contDiffOn_superposedIncidentWave_lt_H (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    ContDiffOn ℝ ⊤ (superposedIncidentWave Λ κ θ n₀ H)
      {p : EuclideanSpace ℝ (Fin 2) | p 1 < H} :=
  (contDiffOn_superposedIncidentWave_ne_H Λ κ θ n₀ H).mono fun _ hp ↦ ne_of_lt hp

/-- **Sharp weak Helmholtz repair on `{y < H}`**: `superposedIncidentWave` satisfies
`IsWeakHelmholtzOn (κ²)` on `belowHeightOpens H`. -/
theorem isWeakHelmholtzOn_superposedIncidentWave_lt_H (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) (belowHeightOpens H)
      (superposedIncidentWave Λ κ θ n₀ H) := by
  have hc2 : ContDiffOn ℝ 2 (superposedIncidentWave Λ κ θ n₀ H) (belowHeightOpens H) :=
    (contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)
  refine Elasticity.IsWeakHelmholtzOn.of_contDiffOn hc2 fun p hp ↦ ?_
  rw [Elasticity.laplacian_eq_planarScalarLaplacian
    (hc2.contDiffAt ((belowHeightOpens H).isOpen.mem_nhds hp)), Complex.real_smul,
    Complex.ofReal_pow, superposedIncidentWave_helmholtz_ne_H (ne_of_lt hp)]

/-- **Sharp weak Helmholtz repair on the slab `{f(x) < y < H}`**: `superposedIncidentWave`
satisfies `IsWeakHelmholtzOn (κ²)` on `PeriodicGrating.gratingSlabOpens hf H`. -/
theorem isWeakHelmholtzOn_superposedIncidentWave_gratingSlab {f : ℝ → ℝ} (hf : Continuous f)
    (Λ κ θ : ℝ) (n₀ : ℤ) (H : ℝ) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) (PeriodicGrating.gratingSlabOpens hf H)
      (superposedIncidentWave Λ κ θ n₀ H) :=
  (isWeakHelmholtzOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).mono fun _ hp ↦ by
    rw [← SetLike.mem_coe, PeriodicGrating.coe_gratingSlabOpens,
      PeriodicGrating.mem_gratingSlab_iff] at hp; exact hp.2

/-- When `h < H`, the closure of `PeriodicGrating.gratingCell f Λ h` lies in `{p | p₁ < H}`. -/
private lemma closure_gratingCell_subset_lt_H {f : ℝ → ℝ} {Λ h H : ℝ} (hhH : h < H) :
    closure (PeriodicGrating.gratingCell f Λ h) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 1 < H} :=
  PeriodicGrating.closure_gratingCell_subset Λ h fun _ hp ↦ hp.trans_lt hhH

/-- When `h < H`, `superposedIncidentWave` satisfies `IsWeakHelmholtzOn (κ²)` on the bounded
grating cell `PeriodicGrating.gratingCellOpens hf Λ h`. -/
theorem isWeakHelmholtzOn_superposedIncidentWave_gratingCell {f : ℝ → ℝ} (hf : Continuous f)
    {Λ h H : ℝ} (hhH : h < H) (κ θ : ℝ) (n₀ : ℤ) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) (PeriodicGrating.gratingCellOpens hf Λ h)
      (superposedIncidentWave Λ κ θ n₀ H) :=
  (isWeakHelmholtzOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).mono fun _ hp ↦
    (PeriodicGrating.mem_gratingCell_iff.mp
      ((PeriodicGrating.mem_gratingCellOpens_iff hf Λ h).mp hp)).2.2.2.trans hhH

/-! ### 3. Erratum Across `{y = H}`: Pointwise and Distributional Failure -/

private lemma hasDerivAt_planeWave_vert (κ θ x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ incidentPlaneWave κ θ (planarRealVecMk x s))
      (-Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) *
        incidentPlaneWave κ θ (planarRealVecMk x y)) y := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((κ * Real.sin θ : ℝ) : ℂ) * (x : ℂ) -
        Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) * (s : ℂ))
      (-Complex.I * ((κ * Real.cos θ : ℝ) : ℂ)) y :=
    (((hasDerivAt_id y).ofReal_comp.const_mul (Complex.I * ((κ * Real.cos θ : ℝ) : ℂ))).const_sub
      _).congr_deriv (by simp [Complex.ofReal_mul])
  exact (harg.cexp.congr_deriv (by simp; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp)

private lemma hasDerivWithinAt_evan_vert_side (Λ κ θ : ℝ) (n₀ : ℤ) (H x sg : ℝ) {S : Set ℝ}
    (hs : ∀ s ∈ S, |s - H| = sg * (s - H)) :
    HasDerivWithinAt
      (fun s : ℝ ↦ incidentEvanescentWave Λ κ θ n₀ H (planarRealVecMk x s))
      ((sg : ℂ) * (Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
        incidentEvanescentWave Λ κ θ n₀ H (planarRealVecMk x H))) S H := by
  let aC := Complex.I * (PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀ : ℂ) * (x : ℂ)
  let bC := Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀
  have harg : HasDerivAt (fun s : ℝ ↦ aC + bC * ((sg * (s - H) : ℝ) : ℂ)) (bC * (sg : ℂ)) H :=
    ((((hasDerivAt_id H).sub_const H).const_mul sg).ofReal_comp.const_mul bC |>.const_add
      aC).congr_deriv (by simp)
  exact (harg.cexp.congr_deriv (by simp [aC, bC]; ring)).hasDerivWithinAt.congr
    (fun s hsm ↦ by simp [aC, bC, hs s hsm]) (by simp [aC, bC])

/-- Right-hand vertical derivative of `superposedIncidentWave` at `(x, H)` along `[H, ∞)`. -/
theorem hasDerivWithinAt_superposedIncidentWave_vert_Ici (Λ κ θ : ℝ) (n₀ : ℤ) (H x : ℝ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ superposedIncidentWave Λ κ θ n₀ H (Elasticity.planarRealVecMk x s))
      (-Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) *
          incidentPlaneWave κ θ (Elasticity.planarRealVecMk x H) +
        Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          incidentEvanescentWave Λ κ θ n₀ H (Elasticity.planarRealVecMk x H))
      (Ici H) H := by
  simpa [superposedIncidentWave_def] using
    (hasDerivAt_planeWave_vert κ θ x H).hasDerivWithinAt.fun_add
      (hasDerivWithinAt_evan_vert_side Λ κ θ n₀ H x 1 fun s hs ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hs), one_mul])

/-- Left-hand vertical derivative of `superposedIncidentWave` at `(x, H)` along `(-∞, H]`. -/
theorem hasDerivWithinAt_superposedIncidentWave_vert_Iic (Λ κ θ : ℝ) (n₀ : ℤ) (H x : ℝ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ superposedIncidentWave Λ κ θ n₀ H (Elasticity.planarRealVecMk x s))
      (-Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) *
          incidentPlaneWave κ θ (Elasticity.planarRealVecMk x H) -
        Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          incidentEvanescentWave Λ κ θ n₀ H (Elasticity.planarRealVecMk x H))
      (Iic H) H := by
  simpa [superposedIncidentWave_def, sub_eq_add_neg] using
    (hasDerivAt_planeWave_vert κ θ x H).hasDerivWithinAt.fun_add
      (hasDerivWithinAt_evan_vert_side Λ κ θ n₀ H x (-1) fun s hs ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr hs)]; ring)

/-- **Erratum (pointwise failure along `{y = H}` inside `Ω_f`)**: under all standing hypotheses,
every point `(x, H)` lies inside `PeriodicGrating.gratingUpperStrip f`, yet
`superposedIncidentWave` fails to be differentiable at `(x, H)` because the one-sided vertical
derivatives have non-zero jump `-2 √(α̃² - κ²) exp(i α̃ x) ≠ 0`. -/
theorem not_differentiableAt_superposedIncidentWave_at_H
    {Λ h H κ θ : ℝ} {n₀ : ℤ} {f : ℝ → ℝ}
    (_hΛ : 0 < Λ) (_hf : IsGratingProfile Λ f) (hfh : ∀ x : ℝ, f x < h) (hhH : h < H)
    (hκ : 0 < κ) (_hθ : |θ| < Real.pi / 2) (_hn₀ : 0 < n₀)
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) (x : ℝ) :
    Elasticity.planarRealVecMk x H ∈ PeriodicGrating.gratingUpperStrip f ∧
      ¬ DifferentiableAt ℝ (superposedIncidentWave Λ κ θ n₀ H)
        (Elasticity.planarRealVecMk x H) := by
  refine ⟨by simp [(hfh x).trans hhH], fun hdiff ↦ ?_⟩
  have hvert : HasDerivAt (fun s : ℝ ↦ superposedIncidentWave Λ κ θ n₀ H (planarRealVecMk x s))
      (fderiv ℝ (superposedIncidentWave Λ κ θ n₀ H) (planarRealVecMk x H)
        (Elasticity.planarBasis 1)) H := by
    simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      hdiff.hasFDerivAt.comp_hasDerivAt H (hasDerivAt_vert_planarRealVecMk x H)
  have hR := (uniqueDiffWithinAt_Ici H).eq_deriv (Ici H)
    (hasDerivWithinAt_superposedIncidentWave_vert_Ici Λ κ θ n₀ H x) hvert.hasDerivWithinAt
  have hL := (uniqueDiffWithinAt_Iic H).eq_deriv (Iic H)
    (hasDerivWithinAt_superposedIncidentWave_vert_Iic Λ κ θ n₀ H x) hvert.hasDerivWithinAt
  have hjump : 2 * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
      incidentEvanescentWave Λ κ θ n₀ H (planarRealVecMk x H) = 0 := by linear_combination hR - hL
  exact absurd hjump (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by
    rw [PeriodicGrating.rayleighBeta_of_lt hκ.le hevan]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hκ])))).ne'))) (by simp))

private def planarToProdEquiv_inc : E₂ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_planarToProdEquiv_inc_symm :
    MeasurePreserving planarToProdEquiv_inc.symm (volume.prod volume) volume :=
  (show MeasurePreserving planarToProdEquiv_inc volume (volume.prod volume) by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    ).symm planarToProdEquiv_inc

private lemma contDiff_planarPartial_inc {k : ℕ} {φ : E₂ → ℂ} (hφ : ContDiff ℝ (k + 1 : ℕ) φ)
    (j : Fin 2) : ContDiff ℝ (k : ℕ) (planarPartial j φ) :=
  (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp
    (hφ.fderiv_right (by norm_cast))

private lemma planarPartial_eq_zero_of_notMem_closedBall {φ : E₂ → ℂ} {p₀ p : E₂} {r : ℝ}
    (hzero : ∀ q, q ∉ closedBall p₀ r → φ q = 0) (hp : p ∉ closedBall p₀ r) (j : Fin 2) :
    planarPartial j φ p = 0 := by
  rw [Elasticity.planarPartial_congr_nhds j
    (Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hp) hzero)]
  exact Elasticity.planarPartial_zero j p

private lemma hasDerivAt_horiz_slice {F : E₂ → ℂ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (planarRealVecMk s y))
      (planarPartial 0 F (planarRealVecMk x y)) x :=
  (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x (show HasDerivAt
    (fun s : ℝ ↦ planarRealVecMk s y) (Elasticity.planarBasis 0) x from by
      simp_rw [planarRealVecMk_eq_linComb_inc]
      exact (((hasDerivAt_id x).smul_const (Elasticity.planarBasis 0)).add_const
        (y • Elasticity.planarBasis 1)).congr_deriv (one_smul ℝ _))

private lemma hasDerivAt_vert_slice {F : E₂ → ℂ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (planarRealVecMk x s))
      (planarPartial 1 F (planarRealVecMk x y)) y :=
  (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_vert_planarRealVecMk x y)

private lemma intervalIntegral_eq_integral_of_vanish {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℂ} (hvan : ∀ t, t ∉ Ioo a b → g t = 0) : ∫ t : ℝ, g t = ∫ t in a..b, g t := by
  have hind : g = (Ioc a b).indicator g := funext fun t ↦ by
    by_cases ht : t ∈ Ioc a b
    · simp [ht]
    · simp [ht, hvan t fun hm ↦ ht (Ioo_subset_Ioc_self hm)]
  conv_lhs => rw [hind, integral_indicator measurableSet_Ioc]
  exact (intervalIntegral.integral_of_le hab).symm

private lemma ibp_secondDeriv_exp {ψ ψ' ψ'' : ℝ → ℂ}
    (h1 : ∀ t, HasDerivAt ψ (ψ' t) t) (h2 : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (hc : Continuous ψ'') (hc0 : Continuous ψ) (c : ℂ) {a b : ℝ} :
    ∫ t in a..b, (ψ'' t - c ^ 2 * ψ t) * Complex.exp (c * (t : ℂ)) =
      (ψ' b - c * ψ b) * Complex.exp (c * (b : ℂ)) -
      (ψ' a - c * ψ a) * Complex.exp (c * (a : ℂ)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
    (((h2 t).fun_sub ((h1 t).const_mul c)).fun_mul
      (((hasDerivAt_id' t).ofReal_comp.const_mul c).cexp)).congr_deriv
      (by simp only [Complex.ofReal_one, mul_one]; ring))
    (((hc.sub (continuous_const.mul hc0)).mul (by fun_prop)).intervalIntegrable a b)

private lemma not_isWeakHelmholtzOn_evan_of_mem {Ω : Opens E₂} {x₀ H : ℝ}
    (hp₀ : planarRealVecMk x₀ H ∈ (Ω : Set E₂)) {Λ κ θ : ℝ} {n₀ : ℤ} (hκ : 0 ≤ κ)
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) :
    ¬ Elasticity.IsWeakHelmholtzOn (κ ^ 2) Ω (incidentEvanescentWave Λ κ θ n₀ H) := by
  intro hweak
  let p₀ : E₂ := planarRealVecMk x₀ H
  let aT : ℝ := PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀
  let γ : ℝ := Real.sqrt (aT ^ 2 - κ ^ 2)
  have hevan_abs : |κ| < |aT| := by rwa [abs_of_nonneg hκ]
  have hγ : 0 < γ := Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr hevan_abs))
  have hγ_sq : γ ^ 2 = aT ^ 2 - κ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr hevan_abs.le))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hp₀)
  let r : ℝ := min r₀ (Real.pi / (3 * (|aT| + 1)))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hr_pi : |aT| * r ≤ Real.pi / 3 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (abs_nonneg _)).trans <| by
    rw [show |aT| * (Real.pi / (3 * (|aT| + 1))) = |aT| / (|aT| + 1) * (Real.pi / 3) by
      field_simp]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  let β : ContDiffBump p₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : 𝓓(Ω, ℝ) := ⟨β, β.contDiff, β.hasCompactSupport, by
    rw [β.tsupport_eq]; exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball⟩
  have h0 := hweak.integral_eq_zero φ
  let φC : E₂ → ℂ := fun p ↦ ((φ : E₂ → ℝ) p : ℂ)
  have hφC_cd : ContDiff ℝ 2 φC := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
  have hd_cd (j : Fin 2) : ContDiff ℝ 1 (planarPartial j φC) :=
    contDiff_planarPartial_inc hφC_cd j
  let R : ℝ := r + 1
  have hφ0 : ∀ q ∉ closedBall p₀ r, φC q = 0 := fun q hq ↦ by
    simp [φC, φ, β.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hq)).le]
  have h1p (j : Fin 2) {q : E₂} (hq : q ∉ closedBall p₀ r) : planarPartial j φC q = 0 :=
    planarPartial_eq_zero_of_notMem_closedBall hφ0 hq j
  have h2p (j : Fin 2) {q : E₂} (hq : q ∉ closedBall p₀ r) :
      planarPartial j (planarPartial j φC) q = 0 :=
    planarPartial_eq_zero_of_notMem_closedBall (fun _ h ↦ h1p j h) hq j
  have hnot_ball (x y : ℝ) (hxy : r < |x - x₀| ∨ r < |y - H|) :
      planarRealVecMk x y ∉ closedBall p₀ r := fun hm ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hm
    have hle (j : Fin 2) : |(planarRealVecMk x y - p₀) j| ≤ r := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (planarRealVecMk x y - p₀) j).trans hm
    rcases hxy with h | h <;>
      [exact h.not_ge (by simpa [p₀] using hle 0); exact h.not_ge (by simpa [p₀] using hle 1)]
  have hnot_oo {c t : ℝ} (ht : t ∉ Ioo (c - R) (c + R)) : r < |t - c| := lt_of_not_ge fun hle ↦
    ht (by rcases abs_le.mp hle with ⟨_, _⟩; exact ⟨by linarith, by linarith⟩)
  let uEv : E₂ → ℂ := incidentEvanescentWave Λ κ θ n₀ H
  have huEv_eq (x y : ℝ) : uEv (planarRealVecMk x y) =
      Complex.exp (Complex.I * (aT : ℂ) * (x : ℂ) - ((γ * |y - H| : ℝ) : ℂ)) := by
    simpa only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      using incidentEvanescentWave_eq_of_evanescent hκ hevan H (planarRealVecMk x y)
  let J (j : Fin 2) (c : ℂ) (p : E₂) : ℂ :=
    (planarPartial j (planarPartial j φC) p + c * φC p) * uEv p
  let I₀ : ℝ × ℝ → ℂ := fun q ↦ J 0 ((aT : ℂ) ^ 2) (planarRealVecMk q.1 q.2)
  let I₁ : ℝ × ℝ → ℂ := fun q ↦ J 1 (-((γ : ℂ) ^ 2)) (planarRealVecMk q.1 q.2)
  have hJ_cont (j : Fin 2) (c : ℂ) : Continuous (J j c) :=
    ((contDiff_planarPartial_inc (k := 0) (hd_cd j) j).continuous.add
      (continuous_const.mul hφC_cd.continuous)).mul
        (continuous_incidentEvanescentWave Λ κ θ n₀ H)
  let K : Set (ℝ × ℝ) := Icc (x₀ - R) (x₀ + R) ×ˢ Icc (H - R) (H + R)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hI_int (j : Fin 2) (c : ℂ) :
      Integrable (fun q : ℝ × ℝ ↦ J j c (planarRealVecMk q.1 q.2)) (volume.prod volume) := by
    have hmk : Continuous fun q : ℝ × ℝ ↦ planarRealVecMk q.1 q.2 := by
      simp_rw [planarRealVecMk_eq_linComb_inc]; fun_prop
    exact ((((hJ_cont j c).comp hmk).continuousOn.integrableOn_compact hK).integrable_indicator
      hK.measurableSet).congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by
        by_cases hq : (x, y) ∈ K
        · simp [hq]
        · have hm := hnot_ball x y ((not_and_or.mp hq).imp
            (fun h ↦ hnot_oo fun hm ↦ h (Ioo_subset_Icc_self hm))
            (fun h ↦ hnot_oo fun hm ↦ h (Ioo_subset_Icc_self hm)))
          simp [hq, J, hφ0 _ hm, h2p j hm])
  have hI₀_int : Integrable I₀ (volume.prod volume) := hI_int 0 _
  have hI₁_int : Integrable I₁ (volume.prod volume) := hI_int 1 _
  have hprod_eq : ∫ p : E₂, (Δ (φ : E₂ → ℝ) p + κ ^ 2 * φ p) • uEv p =
      ∫ q : ℝ × ℝ, I₀ q ∂(volume.prod volume) + ∫ q : ℝ × ℝ, I₁ q ∂(volume.prod volume) := by
    rw [← measurePreserving_planarToProdEquiv_inc_symm.integral_comp
      planarToProdEquiv_inc.symm.measurableEmbedding _]
    have hγ_eq : (aT : ℂ) ^ 2 - (γ : ℂ) ^ 2 = (κ : ℂ) ^ 2 := by
      exact_mod_cast (by linarith [hγ_sq] : aT ^ 2 - γ ^ 2 = κ ^ 2)
    rw [show (fun q : ℝ × ℝ ↦ (Δ (φ : E₂ → ℝ) (planarToProdEquiv_inc.symm q) +
          κ ^ 2 * φ (planarToProdEquiv_inc.symm q)) • uEv (planarToProdEquiv_inc.symm q)) =
        fun q ↦ I₀ q + I₁ q from funext fun ⟨x, y⟩ ↦ by
      have hp_eq : planarToProdEquiv_inc.symm (x, y) = planarRealVecMk x y := by
        apply Elasticity.euclideanRealFinTwo_ext <;> rfl
      rw [hp_eq, Complex.real_smul]; push_cast; dsimp only [I₀, I₁, J, φC]
      rw [← Elasticity.planarScalarLaplacian_testFunction_eq_laplacian φ (planarRealVecMk x y),
        Elasticity.planarScalarLaplacian_def]
      linear_combination (-hγ_eq) * ((φ (planarRealVecMk x y) : ℝ) : ℂ) *
        uEv (planarRealVecMk x y), integral_add hI₀_int hI₁_int]
  have hI₀_zero : ∫ q : ℝ × ℝ, I₀ q ∂(volume.prod volume) = 0 := by
    rw [integral_prod_symm _ hI₀_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_); change ∫ x : ℝ, I₀ (x, y) = 0
    rw [intervalIntegral_eq_integral_of_vanish (by linarith : x₀ - R ≤ x₀ + R) fun x hx ↦ by
      have hm := hnot_ball x y (Or.inl (hnot_oo hx)); simp [I₀, J, hφ0 _ hm, h2p 0 hm]]
    rw [show (fun x : ℝ ↦ I₀ (x, y)) = fun x ↦ Complex.exp (-((γ * |y - H| : ℝ) : ℂ)) *
          ((planarPartial 0 (planarPartial 0 φC) (planarRealVecMk x y) -
            (Complex.I * (aT : ℂ)) ^ 2 * φC (planarRealVecMk x y)) *
            Complex.exp ((Complex.I * (aT : ℂ)) * (x : ℂ))) from funext fun x ↦ by
        dsimp only [I₀, J]; rw [huEv_eq x y, sub_eq_add_neg, Complex.exp_add, mul_pow,
          Complex.I_sq]; ring,
      intervalIntegral.integral_const_mul, ibp_secondDeriv_exp
        (fun x ↦ hasDerivAt_horiz_slice (hφC_cd.of_le (by norm_num)) x y)
        (fun x ↦ hasDerivAt_horiz_slice (hd_cd 0) x y)
        ((contDiff_planarPartial_inc (k := 0) (hd_cd 0) 0).continuous.comp
          (continuous_horiz_slice_inc y))
        (hφC_cd.continuous.comp (continuous_horiz_slice_inc y)) (Complex.I * (aT : ℂ))]
    have hp1 := hnot_ball (x₀ + R) y (Or.inl (hnot_oo fun hm ↦ lt_irrefl _ hm.2))
    have hm1 := hnot_ball (x₀ - R) y (Or.inl (hnot_oo fun hm ↦ lt_irrefl _ hm.1))
    rw [hφ0 _ hp1, h1p 0 hp1, hφ0 _ hm1, h1p 0 hm1]; ring
  have hI₁_eq : ∫ q : ℝ × ℝ, I₁ q ∂(volume.prod volume) = (-2 * (γ : ℂ)) *
      ∫ x : ℝ, φC (planarRealVecMk x H) * Complex.exp (Complex.I * (aT : ℂ) * (x : ℂ)) := by
    rw [integral_prod _ hI₁_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [intervalIntegral_eq_integral_of_vanish (by linarith : H - R ≤ H + R) fun y hy ↦ by
      have hm := hnot_ball x y (Or.inr (hnot_oo hy)); simp [I₁, J, hφ0 _ hm, h2p 1 hm]]
    have hI₁_cy : Continuous fun y : ℝ ↦ I₁ (x, y) :=
      (hJ_cont 1 _).comp (continuous_vert_slice_inc x)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hI₁_cy.intervalIntegrable (H - R) H) (hI₁_cy.intervalIntegrable H (H + R))]
    let ex : ℂ := Complex.exp (Complex.I * (aT : ℂ) * (x : ℂ))
    have hibp (sg a b : ℝ) (hsg : sg ^ 2 = 1) (hS : ∀ y ∈ uIcc a b, -|y - H| = sg * (y - H)) :
        let c : ℂ := (sg : ℂ) * (γ : ℂ)
        ∫ y in a..b, I₁ (x, y) = (ex * Complex.exp (-(c * (H : ℂ)))) *
          ((planarPartial 1 φC (planarRealVecMk x b) - c * φC (planarRealVecMk x b)) *
              Complex.exp (c * (b : ℂ)) -
            (planarPartial 1 φC (planarRealVecMk x a) - c * φC (planarRealVecMk x a)) *
              Complex.exp (c * (a : ℂ))) := by
      intro c
      rw [show ∫ y in a..b, I₁ (x, y) = ∫ y in a..b, (ex * Complex.exp (-(c * (H : ℂ)))) *
          ((planarPartial 1 (planarPartial 1 φC) (planarRealVecMk x y) -
            c ^ 2 * φC (planarRealVecMk x y)) * Complex.exp (c * (y : ℂ))) from
        intervalIntegral.integral_congr fun y hy ↦ by
          have hexp : uEv (planarRealVecMk x y) =
              ex * Complex.exp (-(c * (H : ℂ))) * Complex.exp (c * (y : ℂ)) := by
            rw [huEv_eq x y, sub_eq_add_neg, ← Complex.ofReal_neg, ← mul_neg,
              show ((γ * (-|y - H|) : ℝ) : ℂ) = c * ((y : ℂ) - (H : ℂ)) by
                rw [hS y hy]; simp only [c]; push_cast; ring]
            simp_rw [ex, ← Complex.exp_add]; congr 1; ring
          dsimp only [I₁, J]; rw [hexp, show c ^ 2 = (γ : ℂ) ^ 2 by
            simp only [c, mul_pow, ← Complex.ofReal_pow, hsg, Complex.ofReal_one, one_mul]]; ring,
        intervalIntegral.integral_const_mul,
        ibp_secondDeriv_exp (fun y ↦ hasDerivAt_vert_slice (hφC_cd.of_le (by norm_num)) x y)
          (fun y ↦ hasDerivAt_vert_slice (hd_cd 1) x y)
          ((contDiff_planarPartial_inc (k := 0) (hd_cd 1) 1).continuous.comp
            (continuous_vert_slice_inc x))
          (hφC_cd.continuous.comp (continuous_vert_slice_inc x)) c]
    have hp1 := hnot_ball x (H + R) (Or.inr (hnot_oo fun hm ↦ lt_irrefl _ hm.2))
    have hm1 := hnot_ball x (H - R) (Or.inr (hnot_oo fun hm ↦ lt_irrefl _ hm.1))
    rw [hibp 1 (H - R) H (by norm_num) fun y hy ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (uIcc_of_le (by linarith : H - R ≤ H) ▸ hy).2)]; ring,
      hibp (-1) H (H + R) (by norm_num) fun y hy ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (uIcc_of_le (by linarith : H ≤ H + R) ▸ hy).1)]; ring,
      hφ0 _ hm1, h1p 1 hm1, hφ0 _ hp1, h1p 1 hp1]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, mul_zero, sub_zero,
      zero_mul, sub_neg_eq_add, neg_neg]
    have hce : Complex.exp ((γ : ℂ) * (H : ℂ)) * Complex.exp (-((γ : ℂ) * (H : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination ex * (planarPartial 1 φC (planarRealVecMk x H) -
        (γ : ℂ) * φC (planarRealVecMk x H)) * hce -
      ex * (planarPartial 1 φC (planarRealVecMk x H) + (γ : ℂ) * φC (planarRealVecMk x H)) * hce
  have h1d0 : (∫ x : ℝ, φC (planarRealVecMk x H) *
      Complex.exp (Complex.I * (aT : ℂ) * (x : ℂ))) = 0 :=
    (mul_eq_zero.mp (by rwa [hprod_eq, hI₀_zero, zero_add, hI₁_eq] at h0)).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (Complex.ofReal_ne_zero.mpr hγ.ne'))
  have h1d_shift : (∫ x : ℝ, φC (planarRealVecMk x H) *
      Complex.exp (((aT * (x - x₀) : ℝ) : ℂ) * Complex.I)) = 0 := by
    have hs0 := congrArg (Complex.exp (-Complex.I * (aT : ℂ) * (x₀ : ℂ)) * ·) h1d0
    rw [mul_zero, ← integral_const_mul] at hs0
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm.trans hs0
    rw [← mul_left_comm, ← Complex.exp_add]; congr 2
    simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
  have hφH_supp : HasCompactSupport (fun x : ℝ ↦ (φ : E₂ → ℝ) (planarRealVecMk x H)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - R) (b := x₀ + R))
      fun x hx ↦ by_contra fun hm ↦ hx <| by
        simpa [φC] using hφ0 _
          (hnot_ball x H (Or.inl (hnot_oo fun h ↦ hm (Ioo_subset_Icc_self h))))
  let g : ℝ → ℝ := fun x ↦ (φ : E₂ → ℝ) (planarRealVecMk x H) * Real.cos (aT * (x - x₀))
  have hg_zero : ∫ x : ℝ, g x = 0 := by
    have hint : Integrable (fun x : ℝ ↦ φC (planarRealVecMk x H) *
        Complex.exp (((aT * (x - x₀) : ℝ) : ℂ) * Complex.I)) :=
      ((hφC_cd.continuous.comp (continuous_horiz_slice_inc H)).mul
        (by fun_prop)).integrable_of_hasCompactSupport
          (hφH_supp.comp_left Complex.ofReal_zero).mul_right
    have hre := congrArg Complex.re h1d_shift
    rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hre
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Complex.reCLM_apply, φC, g, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero])).symm.trans hre
  have hg_nonneg : 0 ≤ g := fun x ↦ by
    by_cases hxr : |x - x₀| ≤ r
    · have hcos : 1 / 2 ≤ Real.cos (aT * (x - x₀)) := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs (aT * (x - x₀))]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          ((abs_mul aT (x - x₀)).symm ▸
            (mul_le_mul_of_nonneg_left hxr (abs_nonneg _)).trans hr_pi)
      exact mul_nonneg (β.nonneg (x := planarRealVecMk x H)) (by linarith)
    · simp [g, show (φ : E₂ → ℝ) (planarRealVecMk x H) = 0 by
        simpa [φC] using hφ0 _ (hnot_ball x H (Or.inl (lt_of_not_ge hxr)))]
  exact absurd hg_zero (((φ.contDiff.continuous.comp (continuous_horiz_slice_inc H)).mul
    (by fun_prop)).integral_pos_of_hasCompactSupport_nonneg_ne_zero hφH_supp.mul_right hg_nonneg
      (x := x₀) (by simp [φ, show planarRealVecMk x₀ H = p₀ from rfl,
        β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))])).ne'

/-- **Erratum (distributional failure on `gratingCellOmegaF` = `Ω_f`)**: under all standing
hypotheses, `superposedIncidentWave` is NOT a weak Helmholtz solution on
`gratingCellOmegaFOpens hf.continuous Λ`. -/
theorem not_isWeakHelmholtzOn_superposedIncidentWave_cell
    {Λ h H κ θ : ℝ} {n₀ : ℤ} {f : ℝ → ℝ}
    (hΛ : 0 < Λ) (hf : IsGratingProfile Λ f) (hfh : ∀ x : ℝ, f x < h) (hhH : h < H)
    (hκ : 0 < κ) (_hθ : |θ| < Real.pi / 2) (_hn₀ : 0 < n₀)
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) :
    ¬ Elasticity.IsWeakHelmholtzOn (κ ^ 2) (gratingCellOmegaFOpens hf.continuous Λ)
      (superposedIncidentWave Λ κ θ n₀ H) := fun hweak ↦ by
  have hsub := hweak.sub (isWeakHelmholtzOn_incidentPlaneWave κ θ _)
  rw [show superposedIncidentWave Λ κ θ n₀ H - incidentPlaneWave κ θ =
      incidentEvanescentWave Λ κ θ n₀ H from funext fun p ↦ by
        simp [superposedIncidentWave_apply]] at hsub
  exact not_isWeakHelmholtzOn_evan_of_mem (x₀ := Λ / 2) (by
    rw [coe_gratingCellOmegaFOpens, mem_gratingCellOmegaF_iff]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
    exact ⟨by linarith, by linarith, (hfh (Λ / 2)).trans hhH⟩) hκ.le hevan hsub

/-- **Erratum (distributional failure on the upper grating strip `Ω_f`)**: under all standing
hypotheses, `superposedIncidentWave` is NOT a weak Helmholtz solution on
`PeriodicGrating.gratingUpperStripOpens hf.continuous`. -/
theorem not_isWeakHelmholtzOn_superposedIncidentWave
    {Λ h H κ θ : ℝ} {n₀ : ℤ} {f : ℝ → ℝ}
    (hΛ : 0 < Λ) (hf : IsGratingProfile Λ f) (hfh : ∀ x : ℝ, f x < h) (hhH : h < H)
    (hκ : 0 < κ) (hθ : |θ| < Real.pi / 2) (hn₀ : 0 < n₀)
    (hevan : κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀|) :
    ¬ Elasticity.IsWeakHelmholtzOn (κ ^ 2) (PeriodicGrating.gratingUpperStripOpens hf.continuous)
      (superposedIncidentWave Λ κ θ n₀ H) :=
  fun hweak ↦ not_isWeakHelmholtzOn_superposedIncidentWave_cell hΛ hf hfh hhH hκ hθ hn₀ hevan
    (hweak.mono fun _ hp ↦ by
      rw [← SetLike.mem_coe, PeriodicGrating.coe_gratingUpperStripOpens]
      exact gratingCellOmegaF_subset_gratingUpperStrip f Λ
        ((coe_gratingCellOmegaFOpens hf.continuous Λ) ▸ hp))

/-- **Non-vacuity witness for the Helmholtz erratum**: `Λ = 2π`, `f(x) = (1/5) cos x`, `h = 1`,
`H = 2`, `κ = 1/2`, `θ = 0`, `n₀ = 1` jointly satisfy every standing assumption while failing both
pointwise differentiability at `(π, 2)` and weak Helmholtz solvability on `Ω_f`. -/
theorem exists_superposedIncident_erratum_witness :
    ∃ (Λ h H κ θ : ℝ) (n₀ : ℤ) (f : ℝ → ℝ) (hf : IsGratingProfile Λ f),
      0 < Λ ∧ (∀ x : ℝ, f x < h) ∧ h < H ∧ 0 < κ ∧ |θ| < Real.pi / 2 ∧ 0 < n₀ ∧
        κ < |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) n₀| ∧
        Elasticity.planarRealVecMk (Λ / 2) H ∈ gratingCellOmegaF f Λ ∧
        Elasticity.planarRealVecMk (Λ / 2) H ∈ PeriodicGrating.gratingUpperStrip f ∧
        ¬ DifferentiableAt ℝ (superposedIncidentWave Λ κ θ n₀ H)
          (Elasticity.planarRealVecMk (Λ / 2) H) ∧
        ¬ Elasticity.IsWeakHelmholtzOn (κ ^ 2)
          (PeriodicGrating.gratingUpperStripOpens hf.continuous)
          (superposedIncidentWave Λ κ θ n₀ H) := by
  let Λ : ℝ := 2 * Real.pi; let f : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.cos x
  have hΛ : 0 < Λ := by positivity
  have hf : IsGratingProfile Λ f := isGratingProfile_iff.mpr
    ⟨(contDiff_const (c := (1 / 5 : ℝ))).mul Real.contDiff_cos,
      fun x ↦ by dsimp only [f, Λ]; rw [Real.cos_periodic x]⟩
  have hfh : ∀ x : ℝ, f x < 1 := fun x ↦ by dsimp only [f]; linarith [Real.cos_le_one x]
  have hevan : (1 / 2 : ℝ) < |PeriodicGrating.quasiFreq Λ ((1 / 2) * Real.sin 0) 1| := by
    rw [PeriodicGrating.quasiFreq_apply]; simp [Λ]; norm_num
  have hpt := not_differentiableAt_superposedIncidentWave_at_H hΛ hf hfh
    (by norm_num : (1 : ℝ) < 2) (by norm_num) (by simp [Real.pi_pos]) (by norm_num) hevan (Λ / 2)
  exact ⟨Λ, 1, 2, 1 / 2, 0, 1, f, hf, hΛ, hfh, by norm_num, by norm_num, by simp [Real.pi_pos],
    by norm_num, hevan, mem_gratingCellOmegaF_iff.mpr (by
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      exact ⟨by linarith, by linarith, (hfh _).trans (by norm_num)⟩),
    hpt.1, hpt.2, not_isWeakHelmholtzOn_superposedIncidentWave hΛ hf hfh (by norm_num)
      (by norm_num) (by simp [Real.pi_pos]) (by norm_num) hevan⟩

/-! ### 4. Transparent Boundary Condition (DtN) Datum along `y = h` -/

/-- Top-boundary Dirichlet-to-Neumann mismatch `ρ = ∂_y u^I - T u^I ∈ H^{-1/2}` of the
superposition incident field `u^I` along `y = h < H`. -/
def incidentBoundaryMismatch {Λ : ℝ} (hΛ : 0 < Λ) (κ θ : ℝ) (n₀ : ℤ) {h H : ℝ}
    (hhH : h < H) : TauCeti.CircleSobolev (-1 / 2) ℂ :=
  PeriodicGrating.smoothBoundaryMismatch hΛ (κ * Real.sin θ) κ h
    (isOpen_belowHeightSet H) (fun _ ↦ by simpa using hhH)
    ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
    fun x ↦ by
      simpa only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
        using superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H
          (Elasticity.planarRealVecMk x h)

/-- Unapplied definitional equality for `incidentBoundaryMismatch`. -/
theorem incidentBoundaryMismatch_def {Λ : ℝ} (hΛ : 0 < Λ) (κ θ : ℝ) (n₀ : ℤ) {h H : ℝ}
    (hhH : h < H) :
    incidentBoundaryMismatch hΛ κ θ n₀ hhH =
      PeriodicGrating.smoothBoundaryMismatch hΛ (κ * Real.sin θ) κ h
        (isOpen_belowHeightSet H) (fun _ ↦ by simpa using hhH)
        ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
        fun x ↦ by
          simpa only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
            using superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H
              (Elasticity.planarRealVecMk x h) := by rfl

private lemma integral_exp_quasiFreq_sub {Λ : ℝ} (hΛ : 0 < Λ) (α : ℝ) (m n : ℤ) :
    (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
      Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α m : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ)) =
      if n = m then 1 else 0 := by
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  by_cases hnm : n = m
  · subst hnm
    rw [show (fun x : ℝ ↦
          Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))) =
        fun _ ↦ (1 : ℂ) from funext fun x ↦ by
          rw [← Complex.exp_add, show _ + _ = (0 : ℂ) by ring, Complex.exp_zero],
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one,
      inv_mul_cancel₀ hΛc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · let freq : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((m - n : ℤ) : ℂ) / (Λ : ℂ)
    have hfreq : freq ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hnm)))) hΛc
    rw [show (fun x : ℝ ↦
          Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α m : ℂ) * (x : ℂ)) *
            Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (freq * (x : ℂ)) from funext fun x ↦ by
          rw [← Complex.exp_add]; congr 1
          simp only [freq, PeriodicGrating.quasiFreq_apply, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast,
            Int.cast_sub]
          field_simp [hΛc]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ freq⁻¹ *
        Complex.exp (freq * (s : ℂ))) (fun x _ ↦ ((((hasDerivAt_id x).ofReal_comp.const_mul
          freq).cexp).const_mul freq⁻¹).congr_deriv (by simp [mul_left_comm, hfreq]))
        (Continuous.intervalIntegrable (by fun_prop) 0 Λ),
      show freq * (Λ : ℂ) = ((m - n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [freq]; field_simp [hΛc],
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnm]

private lemma planarPartial_one_superposed_lt_H {Λ κ θ : ℝ} {n₀ : ℤ} {H : ℝ}
    {p : E₂} (hp : p 1 < H) :
    planarPartial 1 (superposedIncidentWave Λ κ θ n₀ H) p =
      (-Complex.I * ((κ * Real.cos θ : ℝ) : ℂ)) * incidentPlaneWave κ θ p +
        (-Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀) *
          incidentEvanescentWave Λ κ θ n₀ H p := by
  have h1 : planarPartial 1 (incidentPlaneWave κ θ) p =
      (-Complex.I * ((κ * Real.cos θ : ℝ) : ℂ)) * incidentPlaneWave κ θ p := by
    rw [incidentPlaneWave_eq_exp_affine, (planarPartial_exp_affine _ _ _ p).2]; ring
  have h2 : planarPartial 1 (incidentEvanescentWave Λ κ θ n₀ H) p =
      (-Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀) *
        incidentEvanescentWave Λ κ θ n₀ H p := by
    have heq := Filter.eventually_of_mem ((isOpen_belowHeightSet H).mem_nhds hp)
      (evan_eqOn_side Λ κ θ n₀ H (-1) {q : E₂ | q 1 < H} fun _ hq ↦ by
        rw [abs_of_neg (sub_neg.mpr hq)]; ring)
    rw [Elasticity.planarPartial_congr_nhds 1 heq]; dsimp only at heq
    rw [heq.self_of_nhds, (planarPartial_exp_affine _ _ _ p).2, ← heq.self_of_nhds]
    simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
  rw [superposedIncidentWave_def, Elasticity.planarPartial_add 1
    ((contDiff_incidentPlaneWave κ θ).differentiable (by simp) p)
    (((contDiffOn_incidentEvanescentWave_ne_H Λ κ θ n₀ H).differentiableOn
      (by simp)).differentiableAt
      ((isOpen_ne.preimage (continuous_coord_inc 1)).mem_nhds hp.ne)), h1, h2]

private lemma rayleighBeta_zero_eq {Λ κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : |θ| ≤ Real.pi / 2) :
    PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ 0 = ((κ * Real.cos θ : ℝ) : ℂ) := by
  have hle : |PeriodicGrating.quasiFreq Λ (κ * Real.sin θ) 0| ≤ κ := by
    rw [PeriodicGrating.quasiFreq_zero, abs_mul, abs_of_nonneg hκ]
    exact mul_le_of_le_one_right hκ (Real.abs_sin_le_one θ)
  rw [PeriodicGrating.rayleighBeta_of_le hle, PeriodicGrating.quasiFreq_zero,
    show κ ^ 2 - (κ * Real.sin θ) ^ 2 = (κ * Real.cos θ) ^ 2 by
      linear_combination -κ ^ 2 * Real.sin_sq_add_cos_sq θ,
    Real.sqrt_sq (mul_nonneg hκ (Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)))]

private lemma smoothTopCoeff_mode {Λ : ℝ} (hΛ : 0 < Λ) (α h : ℝ) (m n : ℤ) (C : ℂ)
    {F : E₂ → ℂ} (hF : ∀ x : ℝ, F (planarRealVecMk x h) =
      C * Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α m : ℂ) * (x : ℂ))) :
    PeriodicGrating.smoothTopCoeff Λ α h F n = C * (if n = m then 1 else 0) := by
  rw [PeriodicGrating.smoothTopCoeff_apply,
    show (fun x : ℝ ↦ F (planarRealVecMk x h) * Complex.exp (-Complex.I *
        (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))) = fun x : ℝ ↦ C *
      (Complex.exp (Complex.I * (PeriodicGrating.quasiFreq Λ α m : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))) from
      funext fun x ↦ by rw [hF x, mul_assoc],
    intervalIntegral.integral_const_mul, mul_left_comm, integral_exp_quasiFreq_sub hΛ α m n]

private lemma smoothTopCoeff_comb (Λ α h : ℝ) (n : ℤ) (c₁ c₂ : ℂ) {F G₁ G₂ : E₂ → ℂ}
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂) (hF : ∀ x : ℝ, F (planarRealVecMk x h) =
      c₁ * G₁ (planarRealVecMk x h) + c₂ * G₂ (planarRealVecMk x h)) :
    PeriodicGrating.smoothTopCoeff Λ α h F n =
      c₁ * PeriodicGrating.smoothTopCoeff Λ α h G₁ n +
      c₂ * PeriodicGrating.smoothTopCoeff Λ α h G₂ n := by
  let E_n : ℝ → ℂ := fun x ↦
    Complex.exp (-Complex.I * (PeriodicGrating.quasiFreq Λ α n : ℂ) * (x : ℂ))
  have hi {G : E₂ → ℂ} (hG : Continuous G) :
      IntervalIntegrable (fun x ↦ G (planarRealVecMk x h) * E_n x) volume 0 Λ :=
    ((hG.comp (continuous_horiz_slice_inc h)).mul
      (by fun_prop : Continuous E_n)).intervalIntegrable 0 Λ
  simp only [PeriodicGrating.smoothTopCoeff_apply]
  rw [show (fun x : ℝ ↦ F (planarRealVecMk x h) * E_n x) = fun x ↦ c₁ *
        (G₁ (planarRealVecMk x h) * E_n x) + c₂ * (G₂ (planarRealVecMk x h) * E_n x) from
      funext fun x ↦ by rw [hF x]; ring,
    intervalIntegral.integral_add ((hi hG₁).const_mul _) ((hi hG₂).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- **Exact closed-form Fourier coefficients of the DtN boundary datum `ρ`** on `y = h < H`
for any `κ ≥ 0` and `|θ| ≤ π / 2`: all modes `n ∉ {0, n₀}` vanish identically, while the
`0`-th and `n₀`-th modes equal `-2 i β exp(-i β h)` and `-2 i β_{n₀} exp(i β_{n₀} (H - h))`
respectively (summing if `n₀ = 0`). -/
@[simp, grind =]
theorem coeff_incidentBoundaryMismatch {Λ : ℝ} (hΛ : 0 < Λ) {κ : ℝ} (hκ : 0 ≤ κ)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) (n₀ : ℤ) {h H : ℝ} (hhH : h < H) (n : ℤ) :
    (incidentBoundaryMismatch hΛ κ θ n₀ hhH).coeff n =
      (if n = 0 then
        -2 * Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((κ * Real.cos θ * h : ℝ) : ℂ))
      else 0) +
      (if n = n₀ then
        -2 * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
            ((H - h : ℝ) : ℂ))
      else 0) := by
  let α : ℝ := κ * Real.sin θ; let β : ℝ := κ * Real.cos θ
  let β₀ : ℂ := PeriodicGrating.rayleighBeta Λ α κ n₀
  have hc_inc : PeriodicGrating.smoothTopCoeff Λ α h (incidentPlaneWave κ θ) n =
      Complex.exp (-Complex.I * ((β * h : ℝ) : ℂ)) * (if n = 0 then 1 else 0) :=
    smoothTopCoeff_mode hΛ α h 0 n _ fun x ↦ by
      simp only [incidentPlaneWave_apply, Elasticity.planarRealVecMk_zero_apply,
        Elasticity.planarRealVecMk_one_apply, PeriodicGrating.quasiFreq_zero, α, β]
      rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_mul]; ring
  have hc_ev : PeriodicGrating.smoothTopCoeff Λ α h (incidentEvanescentWave Λ κ θ n₀ H) n =
      Complex.exp (Complex.I * β₀ * ((H - h : ℝ) : ℂ)) * (if n = n₀ then 1 else 0) :=
    smoothTopCoeff_mode hΛ α h n₀ n _ fun x ↦ by
      rw [incidentEvanescentWave_of_lt Λ κ θ n₀ (by simpa using hhH)]
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, β₀]
      rw [← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
  have hc_u := smoothTopCoeff_comb Λ α h n 1 1 (continuous_incidentPlaneWave κ θ)
    (continuous_incidentEvanescentWave Λ κ θ n₀ H) (F := superposedIncidentWave Λ κ θ n₀ H)
    fun x ↦ by rw [superposedIncidentWave_apply, one_mul, one_mul]
  have hc_du := smoothTopCoeff_comb Λ α h n (-Complex.I * (β : ℂ)) (-Complex.I * β₀)
    (continuous_incidentPlaneWave κ θ) (continuous_incidentEvanescentWave Λ κ θ n₀ H)
    (F := planarPartial 1 (superposedIncidentWave Λ κ θ n₀ H))
    fun x ↦ planarPartial_one_superposed_lt_H (by simpa using hhH)
  rw [incidentBoundaryMismatch_def, PeriodicGrating.coeff_smoothBoundaryMismatch,
    show PeriodicGrating.smoothTopCoeff Λ α h _ n = _ from hc_du,
    show PeriodicGrating.smoothTopCoeff Λ α h _ n = _ from hc_u, hc_inc, hc_ev]
  have hβ_zero := rayleighBeta_zero_eq (Λ := Λ) hκ hθ
  by_cases hn0 : n = 0 <;> by_cases hnn0 : n = n₀
  · subst hn0; subst hnn0; simp [hβ_zero, α, β, β₀]; ring
  · subst hn0; simp [hnn0, hβ_zero, α, β, β₀]; ring
  · subst hnn0; simp [hn0, α, β, β₀]; ring
  · simp [hn0, hnn0, α, β, β₀]

/-- Value of `incidentBoundaryMismatch` at the `0`-th diffraction mode when `n₀ ≠ 0`. -/
theorem coeff_incidentBoundaryMismatch_zero {Λ : ℝ} (hΛ : 0 < Λ) {κ : ℝ} (hκ : 0 ≤ κ)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) {h H : ℝ} (hhH : h < H) :
    (incidentBoundaryMismatch hΛ κ θ n₀ hhH).coeff 0 =
      -2 * Complex.I * ((κ * Real.cos θ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((κ * Real.cos θ * h : ℝ) : ℂ)) := by
  rw [coeff_incidentBoundaryMismatch hΛ hκ hθ n₀ hhH 0]; simp [hn₀.symm]

/-- Value of `incidentBoundaryMismatch` at the evanescent diffraction mode `n₀ ≠ 0`. -/
theorem coeff_incidentBoundaryMismatch_mode {Λ : ℝ} (hΛ : 0 < Λ) {κ : ℝ} (hκ : 0 ≤ κ)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) {n₀ : ℤ} (hn₀ : n₀ ≠ 0) {h H : ℝ} (hhH : h < H) :
    (incidentBoundaryMismatch hΛ κ θ n₀ hhH).coeff n₀ =
      -2 * Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
        Complex.exp (Complex.I * PeriodicGrating.rayleighBeta Λ (κ * Real.sin θ) κ n₀ *
          ((H - h : ℝ) : ℂ)) := by
  rw [coeff_incidentBoundaryMismatch hΛ hκ hθ n₀ hhH n₀]; simp [hn₀]

/-- Vanishing of `incidentBoundaryMismatch` on every diffraction mode `n ∉ {0, n₀}`. -/
theorem coeff_incidentBoundaryMismatch_of_ne {Λ : ℝ} (hΛ : 0 < Λ) {κ : ℝ} (hκ : 0 ≤ κ)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) {n₀ n : ℤ} (hn0 : n ≠ 0) (hn_n0 : n ≠ n₀)
    {h H : ℝ} (hhH : h < H) :
    (incidentBoundaryMismatch hΛ κ θ n₀ hhH).coeff n = 0 := by
  rw [coeff_incidentBoundaryMismatch hΛ hκ hθ n₀ hhH n]; simp [hn0, hn_n0]

/-- Variational Green identity pairing the `H^1` restriction of `superposedIncidentWave` on `Ω_h`
with any `v : QuasiPeriodicGratingH1` via `incidentBoundaryMismatch` (`h < H`). -/
theorem gratingCellFullForm_superposedIncidentWave {f : ℝ → ℝ} (hf : Continuous f)
    {Λ : ℝ} (hΛ : 0 < Λ) {h H : ℝ} (hfh : ∀ x : ℝ, f x < h) (hhH : h < H)
    (κ θ : ℝ) (n₀ : ℤ) (v : PeriodicGrating.QuasiPeriodicGratingH1 hf Λ h (κ * Real.sin θ)) :
    PeriodicGrating.gratingCellFullForm hf hΛ h (κ * Real.sin θ) κ
      (PeriodicGrating.ofContDiffQuasiPeriodicCell hf Λ h (κ * Real.sin θ)
        (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
        ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ⊤)))
      (PeriodicGrating.smoothTopTrace hΛ (κ * Real.sin θ) h
        (isOpen_belowHeightSet H) (fun _ ↦ by simpa using hhH)
        ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ⊤))
        fun x ↦ by
          simpa only [Elasticity.planarRealVecMk_zero_apply,
            Elasticity.planarRealVecMk_one_apply] using
            superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H
              (Elasticity.planarRealVecMk x h)) v =
      PeriodicGrating.gratingBoundaryRhs hf hΛ h (κ * Real.sin θ)
        (incidentBoundaryMismatch hΛ κ θ n₀ hhH) v :=
  PeriodicGrating.gratingCellFullForm_ofContDiffQuasiPeriodicCell hf hΛ hfh
    (κ * Real.sin θ) κ (isOpen_belowHeightSet H) (fun _ hp ↦ hp.trans_lt hhH)
    ((contDiffOn_superposedIncidentWave_lt_H Λ κ θ n₀ H).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤))
    (fun p _ ↦ superposedIncidentWave_quasiPeriodic hΛ.ne' κ θ n₀ H p)
    (fun _ hp ↦ superposedIncidentWave_helmholtz_ne_H
      ((PeriodicGrating.mem_gratingCell_iff.mp hp).2.2.2.trans hhH).ne) v

end Papers.arxiv_2404_07763

end
