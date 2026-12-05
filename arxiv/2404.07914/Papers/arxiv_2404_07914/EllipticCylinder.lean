module
/- Source paper attribution (adapted work):
   Adapted from: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis,
   "Convergence, divergence, and inherent oscillations in MFS solutions of
   two-dimensional Laplace-Neumann problems", arXiv:2404.07914 (2024-04-11),
   https://arxiv.org/abs/2404.07914. Copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2404_07914.ExteriorMASBounded
public import Papers.arxiv_2404_07914.ExteriorProblem
public import Papers.arxiv_2404_07914.PoissonIntegrals
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Exterior Elliptic Cylinder Problem & Exact Solution (`arXiv:2404.07914`, Sec. 7.2 & App. C)
Formalization of Section 7.2 (`\label{noncircular_external_problem}`, lines 529–560) and
Appendix C (`\label{appendix-elliptic cylinder exact solution}`, lines 737–795) of
G. D. Kolezas, G. Fikioris, and J. A. Roumeliotis (`arXiv:2404.07914v1`).
## Source correspondence
* Sec. 7.2: `ellipticEccentricity`, `ellipticPolarRadius`, `ellipticTradMASPotential`,
  `polarToComplex_ellipticPolarRadius_mem_ellipse`, `ellipticBoundedMASPotential`,
  `ellipticTradMASPotential_polar`, `ellipticSingularityXi`, `ellipticCylinder_witness`.
* App. C: `ellipticFocalHalfDist`, `ellipticToComplex`, `ellipticToComplex_mem_ellipse`,
  `ellipticScaleFactor`, `ellipticBoundaryXi`, `ellipticFilamentXi`, `ellipticW1`, `ellipticW2`,
  `extIncidentPotential_elliptic`, `deriv_xi_extIncidentPotential_boundary`,
  `ellipticSelfConsistency_eq_zero`, `ellipticFourierCoeff`, `ellipticFourierCoeff_eq`,
  `ellipticExactScatteredPotential`, `hasSum_ellipticExactScatteredPotential`,
  `tendsto_ellipticExactScatteredPotential_atTop`, `ellipticExactScatteredPotential_neumannBC`,
  `ellipticJoukowskyInv`, `ellipticExteriorDomain`, `ellipticExactScatteredPotentialCartesian`,
  `harmonicOnNhd_ellipticExactScatteredPotentialCartesian`,
  `laplacian_ellipticExactScatteredPotentialCartesian`.
## Formalization Notes
* Section 7.2 (Figure 3 caption, line 548): The printed values `a / d_ref = 6`, `b / d_ref = 3`,
  `a_aux / d_ref = 5.2222`, `b_aux / d_ref = 0.5205` satisfy `6 ^ 2 - 3 ^ 2 = 27` whereas
  `5.2222 ^ 2 - 0.5205 ^ 2 = 27.00045259` (4-decimal rounding of a confocal ellipse).
  `ellipticCylinder_witness` uses an exact confocal auxiliary ellipse with `c = √27` and
  `ξ_aux < 2 * ξ₀ - ξ_fil`.
-/
@[expose] public section
namespace Papers.arxiv_2404_07914
open scoped BigOperators Interval Laplacian Real Topology
open Complex Filter InnerProductSpace MeasureTheory
/-! ### Section 1: Elliptic Geometry and Coordinate Map (`\eqref{elliptic_coord}`) -/
section EllipticGeometry
/-- Half focal distance `c = √(a ^ 2 - b ^ 2)` of an ellipse with semi-axes `a > b > 0`. -/
noncomputable def ellipticFocalHalfDist (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
@[simp, grind =] theorem ellipticFocalHalfDist_apply (a b : ℝ) :
    ellipticFocalHalfDist a b = Real.sqrt (a ^ 2 - b ^ 2) := rfl
/-- Positivity of `ellipticFocalHalfDist a b` for `0 < b < a`. -/
theorem ellipticFocalHalfDist_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    0 < ellipticFocalHalfDist a b := Real.sqrt_pos.mpr (by nlinarith)
/-- Square of `ellipticFocalHalfDist a b` for `0 ≤ b ≤ a`. -/
theorem sq_ellipticFocalHalfDist {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (ellipticFocalHalfDist a b) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
/-- `ellipticFocalHalfDist a b < a` for `0 < b < a`. -/
theorem ellipticFocalHalfDist_lt_left {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ellipticFocalHalfDist a b < a := by
  rw [ellipticFocalHalfDist_apply, Real.sqrt_lt' (by linarith)]; nlinarith
/-- Eccentricity `h = √(1 - b ^ 2 / a ^ 2)` of an ellipse with semi-axes `a > b > 0` (line 536). -/
noncomputable def ellipticEccentricity (a b : ℝ) : ℝ := Real.sqrt (1 - b ^ 2 / a ^ 2)
@[simp, grind =] theorem ellipticEccentricity_apply (a b : ℝ) :
    ellipticEccentricity a b = Real.sqrt (1 - b ^ 2 / a ^ 2) := rfl
/-- Square of `ellipticEccentricity a b` for `0 < b ≤ a`. -/
theorem sq_ellipticEccentricity {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (ellipticEccentricity a b) ^ 2 = 1 - b ^ 2 / a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr
  ((div_le_one (sq_pos_of_pos (lt_of_lt_of_le hb hba))).mpr (by nlinarith)))
/-- Polar radius `ρ(φ) = b / √(1 - h ^ 2 * cos φ ^ 2)` on `(x/a)^2 + (y/b)^2 = 1` (line 536). -/
noncomputable def ellipticPolarRadius (a b φ : ℝ) : ℝ :=
  b / Real.sqrt (1 - (ellipticEccentricity a b) ^ 2 * Real.cos φ ^ 2)
@[simp, grind =] theorem ellipticPolarRadius_apply (a b φ : ℝ) :
    ellipticPolarRadius a b φ =
      b / Real.sqrt (1 - (ellipticEccentricity a b) ^ 2 * Real.cos φ ^ 2) := rfl
private lemma one_sub_sq_eccentricity_mul_cos_sq_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) (φ : ℝ) :
    1 - (ellipticEccentricity a b) ^ 2 * Real.cos φ ^ 2 =
      Real.sin φ ^ 2 + (b ^ 2 / a ^ 2) * Real.cos φ ^ 2 ∧
      0 < 1 - (ellipticEccentricity a b) ^ 2 * Real.cos φ ^ 2 := by
  have heq : 1 - (ellipticEccentricity a b) ^ 2 * Real.cos φ ^ 2 =
      Real.sin φ ^ 2 + (b ^ 2 / a ^ 2) * Real.cos φ ^ 2 := by
    rw [sq_ellipticEccentricity hb hba.le]; have := Real.sin_sq_add_cos_sq φ; nlinarith
  refine ⟨heq, heq ▸ ?_⟩
  have : 0 < b ^ 2 / a ^ 2 := div_pos (sq_pos_of_pos hb) (sq_pos_of_pos (lt_trans hb hba))
  nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)]
/-- Positivity of `ellipticPolarRadius a b φ` for `0 < b < a`. -/
theorem ellipticPolarRadius_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) (φ : ℝ) :
    0 < ellipticPolarRadius a b φ :=
  div_pos hb (Real.sqrt_pos.mpr (one_sub_sq_eccentricity_mul_cos_sq_pos hb hba φ).2)
/-- Polar check (line 536): `polarToComplex (ellipticPolarRadius a b φ) φ` lies on the ellipse. -/
theorem polarToComplex_ellipticPolarRadius_mem_ellipse {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (φ : ℝ) :
    ((polarToComplex (ellipticPolarRadius a b φ) φ).re / a) ^ 2 +
      ((polarToComplex (ellipticPolarRadius a b φ) φ).im / b) ^ 2 = 1 := by
  have ha : 0 < a := lt_trans hb hba
  have ⟨heq, hden⟩ := one_sub_sq_eccentricity_mul_cos_sq_pos hb hba φ
  set D := Real.sqrt (1 - (ellipticEccentricity a b) ^ 2 * Real.cos φ ^ 2)
  rw [polarToComplex_apply, ellipticPolarRadius_apply]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, sub_zero, Complex.mul_im, Complex.exp_ofReal_mul_I_im, add_zero]
  rw [show (b / D * Real.cos φ / a) ^ 2 + (b / D * Real.sin φ / b) ^ 2 =
      (Real.sin φ ^ 2 + (b ^ 2 / a ^ 2) * Real.cos φ ^ 2) / D ^ 2 by
      field_simp [ha.ne', hb.ne', (Real.sqrt_pos.mpr hden).ne']; ring,
    Real.sq_sqrt hden.le, heq, div_self (heq ▸ hden).ne']
/-- Elliptic map `\eqref{elliptic_coord}` (`x = c cosh ξ cos η`, `y = c sinh ξ sin η`). -/
noncomputable def ellipticToComplex (c ξ η : ℝ) : ℂ :=
  ⟨c * Real.cosh ξ * Real.cos η, c * Real.sinh ξ * Real.sin η⟩
@[simp, grind =] theorem ellipticToComplex_apply (c ξ η : ℝ) :
    ellipticToComplex c ξ η = ⟨c * Real.cosh ξ * Real.cos η, c * Real.sinh ξ * Real.sin η⟩ := rfl
/-- Complex hyperbolic identity `ellipticToComplex c ξ η = c * Complex.cosh (ξ + η * I)`. -/
theorem ellipticToComplex_eq_ofReal_mul_cosh (c ξ η : ℝ) :
    ellipticToComplex c ξ η = (c : ℂ) * Complex.cosh ((ξ : ℂ) + (η : ℂ) * Complex.I) := by
  rw [ellipticToComplex_apply, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cosh_ofReal_re, Complex.sinh_ofReal_re, mul_assoc]
/-- Any confocal curve `ξ > 0` lies on the ellipse `(x / (c cosh ξ)) ^ 2 + (y / (c sinh ξ)) ^ 2 = 1`
(line 745). -/
theorem ellipticToComplex_mem_ellipse {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (η : ℝ) :
    ((ellipticToComplex c ξ η).re / (c * Real.cosh ξ)) ^ 2 +
      ((ellipticToComplex c ξ η).im / (c * Real.sinh ξ)) ^ 2 = 1 := by
  rw [ellipticToComplex_apply, mul_div_cancel_left₀ _ (mul_pos hc (Real.cosh_pos ξ)).ne',
    mul_div_cancel_left₀ _ (mul_pos hc (Real.sinh_pos_iff.mpr hξ)).ne']
  exact Real.cos_sq_add_sin_sq η
/-- Elliptic metric scale factor `h_ξ = c * √(cosh ξ ^ 2 - cos η ^ 2)` (line 752). -/
noncomputable def ellipticScaleFactor (c ξ η : ℝ) : ℝ :=
  c * Real.sqrt (Real.cosh ξ ^ 2 - Real.cos η ^ 2)
@[simp, grind =] theorem ellipticScaleFactor_apply (c ξ η : ℝ) :
    ellipticScaleFactor c ξ η = c * Real.sqrt (Real.cosh ξ ^ 2 - Real.cos η ^ 2) := rfl
/-- Positivity of `ellipticScaleFactor c ξ η` for `0 < c` and `0 < ξ`. -/
theorem ellipticScaleFactor_pos {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (η : ℝ) :
    0 < ellipticScaleFactor c ξ η :=
  mul_pos hc (Real.sqrt_pos.mpr (by have := Real.one_lt_cosh.mpr hξ.ne'
                                    have := Real.cos_sq_le_one η; nlinarith))
/-- Boundary elliptic coordinate `ξ₀ = arsinh (b / c)` of the elliptic cylinder (line 747). -/
noncomputable def ellipticBoundaryXi (a b : ℝ) : ℝ := Real.arsinh (b / ellipticFocalHalfDist a b)
@[simp, grind =] theorem ellipticBoundaryXi_apply (a b : ℝ) :
    ellipticBoundaryXi a b = Real.arsinh (b / ellipticFocalHalfDist a b) := rfl
/-- `c * sinh ξ₀ = b` for `0 < b < a` (line 747). -/
theorem ellipticFocalHalfDist_mul_sinh_ellipticBoundaryXi {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ellipticFocalHalfDist a b * Real.sinh (ellipticBoundaryXi a b) = b := by
  rw [ellipticBoundaryXi_apply, Real.sinh_arsinh,
    mul_div_cancel₀ _ (ellipticFocalHalfDist_pos hb hba).ne']
/-- `c * cosh ξ₀ = a` for `0 < b < a` (line 747). -/
theorem ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ellipticFocalHalfDist a b * Real.cosh (ellipticBoundaryXi a b) = a := by
  have ha : 0 < a := lt_trans hb hba; have hc := ellipticFocalHalfDist_pos hb hba
  have := sq_ellipticFocalHalfDist hb.le hba.le
  rw [ellipticBoundaryXi_apply, Real.cosh_arsinh, show 1 + (b / ellipticFocalHalfDist a b) ^ 2 =
      (a / ellipticFocalHalfDist a b) ^ 2 by field_simp [hc.ne']; linarith,
    Real.sqrt_sq (div_nonneg ha.le hc.le), mul_div_cancel₀ _ hc.ne']
/-- Positivity of `ellipticBoundaryXi a b` for `0 < b < a`. -/
theorem ellipticBoundaryXi_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) : 0 < ellipticBoundaryXi a b :=
  Real.arsinh_pos_iff.mpr (div_pos hb (ellipticFocalHalfDist_pos hb hba))
/-- Filament elliptic coordinate `ξ_fil = arcosh (rfil / c)` (line 747). -/
noncomputable def ellipticFilamentXi (a b rfil : ℝ) : ℝ :=
  Real.arcosh (rfil / ellipticFocalHalfDist a b)
@[simp, grind =] theorem ellipticFilamentXi_apply (a b rfil : ℝ) :
    ellipticFilamentXi a b rfil = Real.arcosh (rfil / ellipticFocalHalfDist a b) := rfl
/-- `c * cosh ξ_fil = rfil` for `0 < b < a < rfil` (line 747). -/
theorem ellipticFocalHalfDist_mul_cosh_ellipticFilamentXi {a b rfil : ℝ} (hb : 0 < b)
    (hba : b < a) (hafil : a < rfil) :
    ellipticFocalHalfDist a b * Real.cosh (ellipticFilamentXi a b rfil) = rfil := by
  have hc := ellipticFocalHalfDist_pos hb hba; have := ellipticFocalHalfDist_lt_left hb hba
  rw [ellipticFilamentXi_apply, Real.cosh_arcosh (by rw [one_le_div hc]; linarith),
    mul_div_cancel₀ _ hc.ne']
/-- The filament position `(ξ_fil, 0)` maps to `(rfil : ℂ)` (line 747). -/
theorem ellipticToComplex_ellipticFilamentXi_zero {a b rfil : ℝ} (hb : 0 < b) (hba : b < a)
    (hafil : a < rfil) :
    ellipticToComplex (ellipticFocalHalfDist a b) (ellipticFilamentXi a b rfil) 0 = (rfil : ℂ) := by
  rw [ellipticToComplex_apply, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    ellipticFocalHalfDist_mul_cosh_ellipticFilamentXi hb hba hafil]; rfl
/-- Strict ordering `ξ₀ < ξ_fil` when `0 < b < a < rfil` (line 747). -/
theorem ellipticBoundaryXi_lt_ellipticFilamentXi {a b rfil : ℝ} (hb : 0 < b) (hba : b < a)
    (hafil : a < rfil) : ellipticBoundaryXi a b < ellipticFilamentXi a b rfil := by
  have hc := ellipticFocalHalfDist_pos hb hba; have := ellipticFocalHalfDist_lt_left hb hba
  have hxifil : 0 < ellipticFilamentXi a b rfil :=
    Real.arcosh_pos (by rw [one_lt_div hc]; linarith : 1 < rfil / _)
  rw [← abs_of_pos (ellipticBoundaryXi_pos hb hba), ← abs_of_pos hxifil, ← Real.cosh_lt_cosh]
  have := ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba
  have := ellipticFocalHalfDist_mul_cosh_ellipticFilamentXi hb hba hafil; nlinarith
private lemma exp_pm_ellipticBoundaryXi {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Real.exp (ellipticBoundaryXi a b) = (a + b) / ellipticFocalHalfDist a b ∧
      Real.exp (-ellipticBoundaryXi a b) = (a - b) / ellipticFocalHalfDist a b := by
  have hc := ellipticFocalHalfDist_pos hb hba; have := sq_ellipticFocalHalfDist hb.le hba.le
  have := ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba
  have := ellipticFocalHalfDist_mul_sinh_ellipticBoundaryXi hb hba
  have hexp : Real.exp (ellipticBoundaryXi a b) = (a + b) / ellipticFocalHalfDist a b := by
    rw [← Real.cosh_add_sinh]; field_simp [hc.ne']; linarith
  refine ⟨hexp, ?_⟩; rw [Real.exp_neg, hexp, inv_div]
  field_simp [hc.ne', (show a + b ≠ 0 by linarith)]; nlinarith
private lemma exp_pm_ellipticFilamentXi {a b rfil : ℝ} (hb : 0 < b) (hba : b < a)
    (hafil : a < rfil) :
    Real.exp (ellipticFilamentXi a b rfil) =
        (rfil + Real.sqrt (rfil ^ 2 - a ^ 2 + b ^ 2)) / ellipticFocalHalfDist a b ∧
      Real.exp (-ellipticFilamentXi a b rfil) =
        (rfil - Real.sqrt (rfil ^ 2 - a ^ 2 + b ^ 2)) / ellipticFocalHalfDist a b := by
  have hc := ellipticFocalHalfDist_pos hb hba; have := sq_ellipticFocalHalfDist hb.le hba.le
  have := ellipticFocalHalfDist_lt_left hb hba
  have hexp : Real.exp (ellipticFilamentXi a b rfil) =
      (rfil + Real.sqrt (rfil ^ 2 - a ^ 2 + b ^ 2)) / ellipticFocalHalfDist a b := by
    rw [ellipticFilamentXi_apply, Real.exp_arcosh (by rw [one_le_div hc]; linarith),
      show (rfil / ellipticFocalHalfDist a b) ^ 2 - 1 =
        (rfil ^ 2 - a ^ 2 + b ^ 2) / (ellipticFocalHalfDist a b) ^ 2 by
        field_simp [hc.ne']; linarith, Real.sqrt_div (by nlinarith), Real.sqrt_sq hc.le, add_div]
  refine ⟨hexp, ?_⟩; have := Real.sq_sqrt (by nlinarith : 0 ≤ rfil ^ 2 - a ^ 2 + b ^ 2)
  have hsum : 0 < rfil + Real.sqrt (rfil ^ 2 - a ^ 2 + b ^ 2) := by
    linarith [Real.sqrt_nonneg (rfil ^ 2 - a ^ 2 + b ^ 2)]
  rw [Real.exp_neg, hexp, inv_div]; field_simp [hc.ne', hsum.ne']; nlinarith
end EllipticGeometry
/-! ### Section 2: Incident Potential in Elliptic Coordinates & Self-Consistency -/
section IncidentAndSelfConsistency
/-- Incident vector potential in elliptic coordinates `\eqref{Azinc_elliptic_coords}` (line 757). -/
theorem extIncidentPotential_elliptic {μ₀ I rfil dref c ξ η : ℝ} (hdref : 0 < dref)
    (hne : ellipticToComplex c ξ η ≠ (rfil : ℂ)) :
    extIncidentPotential μ₀ I rfil dref (ellipticToComplex c ξ η) =
      -(μ₀ * I / (2 * Real.pi)) *
        Real.log (Real.sqrt ((c * Real.cosh ξ * Real.cos η - rfil) ^ 2 +
          c ^ 2 * Real.sinh ξ ^ 2 * Real.sin η ^ 2) / dref) := by
  have hpos : 0 < ‖ellipticToComplex c ξ η - (rfil : ℂ)‖ := norm_sub_pos_iff.mpr hne
  have hnorm : ‖ellipticToComplex c ξ η - (rfil : ℂ)‖ =
      Real.sqrt ((c * Real.cosh ξ * Real.cos η - rfil) ^ 2 +
        c ^ 2 * Real.sinh ξ ^ 2 * Real.sin η ^ 2) := by
    rw [← Real.sqrt_sq hpos.le, Complex.sq_norm, Complex.normSq_apply, ellipticToComplex_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    congr 1; ring
  rw [extIncidentPotential_def, TauCeti.planarNewtonianKernel_def, hnorm,
    Real.log_div (hnorm ▸ hpos.ne') hdref.ne', div_eq_mul_inv]; ring
private lemma hasDerivAt_ellipticToComplex_xi (c ξ η : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ellipticToComplex c t η)
      ⟨c * Real.sinh ξ * Real.cos η, c * Real.cosh ξ * Real.sin η⟩ ξ := by
  convert ((((Real.hasDerivAt_cosh ξ).const_mul c).mul_const (Real.cos η)).ofReal_comp).add
    (((((Real.hasDerivAt_sinh ξ).const_mul c).mul_const (Real.sin η)).ofReal_comp).mul_const
      Complex.I) using 1 <;> (try ext t) <;> apply Complex.ext <;> simp [Complex.cos_ofReal_re,
    Complex.sin_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re, mul_assoc]
private lemma ellipticToComplex_boundary_ne_rfil {a b rfil : ℝ} (hb : 0 < b) (hba : b < a)
    (hafil : a < rfil) (η : ℝ) :
    ellipticToComplex (ellipticFocalHalfDist a b) (ellipticBoundaryXi a b) η ≠ (rfil : ℂ) := by
  intro h; have hre := congrArg Complex.re h
  rw [ellipticToComplex_apply, ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba] at hre
  simp only [Complex.ofReal_re] at hre
  linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one η) (by linarith : 0 ≤ a)]
private lemma norm_sq_ellipticBoundary_sub_rfil {a b : ℝ} (rfil : ℝ) (hb : 0 < b) (hba : b < a)
    (η : ℝ) :
    ‖ellipticToComplex (ellipticFocalHalfDist a b) (ellipticBoundaryXi a b) η -
        (rfil : ℂ)‖ ^ 2 =
      a ^ 2 * ((b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
        2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ellipticToComplex_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  rw [ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba,
    ellipticFocalHalfDist_mul_sinh_ellipticBoundaryXi hb hba]
  have := Real.sin_sq_add_cos_sq η; field_simp [(lt_trans hb hba).ne']; nlinarith
/-- Normal `ξ`-derivative of `A_z^{inc}` on the cylinder boundary `ξ = ξ₀`
(`\eqref{neumann-external-elliptic}`, lines 750–759). -/
theorem deriv_xi_extIncidentPotential_boundary {μ₀ I a b rfil dref : ℝ} (hb : 0 < b)
    (hba : b < a) (hafil : a < rfil) (η : ℝ) :
    deriv (fun ξ : ℝ ↦ extIncidentPotential μ₀ I rfil dref
        (ellipticToComplex (ellipticFocalHalfDist a b) ξ η)) (ellipticBoundaryXi a b) =
      -(μ₀ * I / (2 * Real.pi)) * (b / a) *
        ((1 - (rfil / a) * Real.cos η) /
          ((b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
            2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2)) := by
  have ha : 0 < a := lt_trans hb hba; have hne := ellipticToComplex_boundary_ne_rfil hb hba hafil η
  have hf := hasFDerivAt_extIncidentPotential (μ₀ := μ₀) (I := I) (dref := dref) hne
  have hnorm := norm_sq_ellipticBoundary_sub_rfil rfil hb hba η
  have hden_ne : (b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
      2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hnorm
    exact sub_ne_zero.mpr hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  change deriv (extIncidentPotential μ₀ I rfil dref ∘
    fun t : ℝ ↦ ellipticToComplex (ellipticFocalHalfDist a b) t η) (ellipticBoundaryXi a b) = _
  rw [(hf.comp_hasDerivAt (ellipticBoundaryXi a b)
    (hasDerivAt_ellipticToComplex_xi (ellipticFocalHalfDist a b) (ellipticBoundaryXi a b) η)).deriv,
    hnorm]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Complex.inner, ellipticToComplex_apply,
    ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba,
    ellipticFocalHalfDist_mul_sinh_ellipticBoundaryXi hb hba]
  simp only [mul_inv_rev, neg_mul, map_sub, conj_ofReal, mul_re, sub_re, conj_re, ofReal_re,
    sub_im, conj_im, ofReal_im, sub_zero, mul_neg, sub_neg_eq_add, neg_inj]
  rw [show b * Real.cos η * (a * Real.cos η - rfil) + a * Real.sin η * (b * Real.sin η) =
    a * b - b * rfil * Real.cos η by linear_combination a * b * Real.sin_sq_add_cos_sq η]
  field_simp [ha.ne', hden_ne]
/-- Neumann self-consistency condition on the elliptic cylinder boundary (line 759):
the integral around `η ∈ [-π, π]` vanishes via `mfsIntegral_eq` at `m = 0, x = rfil / a,
y = b / a`. -/
theorem ellipticSelfConsistency_eq_zero {μ₀ I a b rfil dref : ℝ} (hb : 0 < b)
    (hba : b < a) (hafil : a < rfil) :
    ∫ η in (-Real.pi)..Real.pi,
      (-deriv (fun ξ : ℝ ↦ extIncidentPotential μ₀ I rfil dref
        (ellipticToComplex (ellipticFocalHalfDist a b) ξ η)) (ellipticBoundaryXi a b)) = 0 := by
  have ha : 0 < a := lt_trans hb hba
  have hm0 := mfsIntegral_eq (m := 0) (x := rfil / a) (y := b / a)
    (div_pos hb ha) ((div_le_one ha).mpr hba.le) ((one_lt_div ha).mpr hafil)
  rw [show (fun η : ℝ ↦ -deriv (fun ξ : ℝ ↦ extIncidentPotential μ₀ I rfil dref
        (ellipticToComplex (ellipticFocalHalfDist a b) ξ η)) (ellipticBoundaryXi a b)) =
      fun η : ℝ ↦ ((μ₀ * I / (2 * Real.pi)) * (b / a)) *
        (((1 - (rfil / a) * Real.cos η) * Real.cos (((0 : ℕ) : ℝ) * η)) /
          ((b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
            2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2)) by
      ext η; rw [deriv_xi_extIncidentPotential_boundary hb hba hafil η]; simp,
    intervalIntegral.integral_const_mul, ← mfsIntegral_def, hm0]; simp
end IncidentAndSelfConsistency
/-! ### Section 3: Fourier Cosine Coefficients and Closed-Form Scattered Potential -/
section ExactScatteredPotential
/-- Fourier cosine expansion coefficient `C_m` (`\eqref{series-coefficients}`, line 770). -/
noncomputable def ellipticFourierCoeff (a b rfil : ℝ) (m : ℕ) : ℝ :=
  (Real.exp ((m : ℝ) * ellipticBoundaryXi a b) / ((m : ℝ) * Real.pi)) * (b / a) *
    mfsIntegral m (rfil / a) (b / a)
@[simp, grind =] theorem ellipticFourierCoeff_apply (a b rfil : ℝ) (m : ℕ) :
    ellipticFourierCoeff a b rfil m =
      (Real.exp ((m : ℝ) * ellipticBoundaryXi a b) / ((m : ℝ) * Real.pi)) * (b / a) *
        mfsIntegral m (rfil / a) (b / a) := rfl
/-- Closed-form evaluation of `C_m` (`\eqref{Cm_coeff}`, line 775) for `0 < b < a < rfil` and
`1 ≤ m`. -/
theorem ellipticFourierCoeff_eq {a b rfil : ℝ} (hb : 0 < b) (hba : b < a) (hafil : a < rfil)
    {m : ℕ} (hm : 1 ≤ m) :
    ellipticFourierCoeff a b rfil m =
      (Real.exp (-(m : ℝ) * ellipticFilamentXi a b rfil) -
        Real.exp ((m : ℝ) * (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil))) /
        (m : ℝ) := by
  have ha : 0 < a := lt_trans hb hba; have hc := ellipticFocalHalfDist_pos hb hba
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ellipticFourierCoeff_apply,
    mfsIntegral_eq (div_pos hb ha) ((div_le_one ha).mpr hba.le) ((one_lt_div ha).mpr hafil),
    show rfil / a + Real.sqrt ((rfil / a) ^ 2 + (b / a) ^ 2 - 1) =
      ellipticFocalHalfDist a b / a * Real.exp (ellipticFilamentXi a b rfil) by
      rw [show (rfil / a) ^ 2 + (b / a) ^ 2 - 1 = (rfil ^ 2 - a ^ 2 + b ^ 2) / a ^ 2 by
        field_simp [ha.ne']; ring, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le,
        (exp_pm_ellipticFilamentXi hb hba hafil).1]; field_simp [ha.ne', hc.ne'],
    show 1 - b / a = ellipticFocalHalfDist a b / a * Real.exp (-ellipticBoundaryXi a b) by
      rw [(exp_pm_ellipticBoundaryXi hb hba).2]; field_simp [ha.ne', hc.ne'],
    show 1 + b / a = ellipticFocalHalfDist a b / a * Real.exp (ellipticBoundaryXi a b) by
      rw [(exp_pm_ellipticBoundaryXi hb hba).1]; field_simp [ha.ne', hc.ne'],
    mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
  set c := ellipticFocalHalfDist a b; set ξ₀ := ellipticBoundaryXi a b
  set xifil := ellipticFilamentXi a b rfil
  have h1 : Real.exp ((m : ℝ) * ξ₀) * Real.exp ((m : ℝ) * -ξ₀) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp ((m : ℝ) * ξ₀) * Real.exp ((m : ℝ) * ξ₀) =
      Real.exp ((m : ℝ) * (2 * ξ₀ - xifil)) * Real.exp ((m : ℝ) * xifil) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(m : ℝ) * xifil) * Real.exp ((m : ℝ) * xifil) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  field_simp [hm_ne, Real.pi_ne_zero, div_ne_zero hb.ne' ha.ne',
    pow_ne_zero m (div_ne_zero hc.ne' ha.ne'), Real.exp_ne_zero]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← mul_neg, ← neg_mul]
  ring_nf at h1 h2 h3 ⊢; linear_combination h1 - h2 - h3
/-- Geometric series parameter `w₁ = exp (2 * ξ₀ - ξ_fil - ξ)` (line 779). -/
noncomputable def ellipticW1 (a b rfil ξ : ℝ) : ℝ :=
  Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil - ξ)
@[simp, grind =] theorem ellipticW1_apply (a b rfil ξ : ℝ) :
    ellipticW1 a b rfil ξ =
      Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil - ξ) := rfl
/-- Geometric series parameter `w₂ = exp (-ξ_fil - ξ)` (line 779). -/
noncomputable def ellipticW2 (a b rfil ξ : ℝ) : ℝ :=
  Real.exp (-ellipticFilamentXi a b rfil - ξ)
@[simp, grind =] theorem ellipticW2_apply (a b rfil ξ : ℝ) :
    ellipticW2 a b rfil ξ = Real.exp (-ellipticFilamentXi a b rfil - ξ) := rfl
private lemma ellipticW1_lt_one_of_gt {a b rfil ξ : ℝ}
    (hξ : 2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil < ξ) :
    ellipticW1 a b rfil ξ < 1 := by rw [ellipticW1_apply, Real.exp_lt_one_iff]; linarith
private lemma ellipticW2_lt_one_of_gt {a b rfil ξ : ℝ}
    (hξ : -ellipticFilamentXi a b rfil < ξ) :
    ellipticW2 a b rfil ξ < 1 := by rw [ellipticW2_apply, Real.exp_lt_one_iff]; linarith
/-- Closed-form exact scattered vector potential `A_z^{sc}(ξ, η)` (`\eqref{seriesforaz2}`,
line 793). -/
noncomputable def ellipticExactScatteredPotential (μ₀ I a b rfil ξ η : ℝ) : ℝ :=
  -(μ₀ * I / (4 * Real.pi)) *
    Real.log ((1 - 2 * ellipticW1 a b rfil ξ * Real.cos η + (ellipticW1 a b rfil ξ) ^ 2) /
      (1 - 2 * ellipticW2 a b rfil ξ * Real.cos η + (ellipticW2 a b rfil ξ) ^ 2))
@[simp, grind =] theorem ellipticExactScatteredPotential_apply (μ₀ I a b rfil ξ η : ℝ) :
    ellipticExactScatteredPotential μ₀ I a b rfil ξ η =
      -(μ₀ * I / (4 * Real.pi)) *
        Real.log ((1 - 2 * ellipticW1 a b rfil ξ * Real.cos η + (ellipticW1 a b rfil ξ) ^ 2) /
          (1 - 2 * ellipticW2 a b rfil ξ * Real.cos η + (ellipticW2 a b rfil ξ) ^ 2)) := rfl
private lemma trig_quad_pos_of_lt_one {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (η : ℝ) :
    0 < 1 - 2 * w * Real.cos η + w ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one η) (by positivity : 0 ≤ 2 * w),
    sq_pos_of_pos (sub_pos.mpr hw1)]
/-- Fourier series convergence (`\eqref{seriesforaz}`–`\eqref{seriesforaz2}`, lines 764–794) for
`0 < b < a < rfil` and `max 0 (2 * ξ₀ - ξ_fil) < ξ` (in particular for all `ξ ≥ ξ₀`). -/
theorem hasSum_ellipticExactScatteredPotential {μ₀ I a b rfil ξ : ℝ} (hb : 0 < b) (hba : b < a)
    (hafil : a < rfil) (hξ : max 0 (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil) < ξ)
    (η : ℝ) :
    HasSum
      (fun m : ℕ ↦ -(μ₀ * I / (2 * Real.pi)) *
        (Real.exp (-((m : ℝ) + 1) * ξ) * ellipticFourierCoeff a b rfil (m + 1) *
          Real.cos (((m : ℝ) + 1) * η)))
      (ellipticExactScatteredPotential μ₀ I a b rfil ξ η) := by
  have hxifil := lt_trans (ellipticBoundaryXi_pos hb hba)
    (ellipticBoundaryXi_lt_ellipticFilamentXi hb hba hafil)
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (le_max_left _ _) hξ
  set w₁ := ellipticW1 a b rfil ξ; set w₂ := ellipticW2 a b rfil ξ
  have hw1 := ellipticW1_lt_one_of_gt (lt_of_le_of_lt (le_max_right _ _) hξ)
  have hw2 := ellipticW2_lt_one_of_gt (by linarith : -ellipticFilamentXi a b rfil < ξ)
  have hq1 : 0 < 1 - 2 * w₁ * Real.cos η + w₁ ^ 2 :=
    trig_quad_pos_of_lt_one (by rw [ellipticW1_apply]; exact (Real.exp_pos _).le) hw1 η
  have hq2 : 0 < 1 - 2 * w₂ * Real.cos η + w₂ ^ 2 :=
    trig_quad_pos_of_lt_one (by rw [ellipticW2_apply]; exact (Real.exp_pos _).le) hw2 η
  have hdiff := ((hasSum_log_one_sub_mul_cos (w := w₂) (η := η) (by
      rw [show w₂ = Real.exp (-ellipticFilamentXi a b rfil - ξ) from rfl,
        abs_of_pos (Real.exp_pos _)]; exact hw2)).sub
    (hasSum_log_one_sub_mul_cos (w := w₁) (η := η) (by
      rw [show w₁ = Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil - ξ)
        from rfl, abs_of_pos (Real.exp_pos _)]; exact hw1))).mul_left (-(μ₀ * I / (2 * Real.pi)))
  rw [show -(μ₀ * I / (2 * Real.pi)) * (-Real.log (Real.sqrt (1 - 2 * w₂ * Real.cos η + w₂ ^ 2)) -
      -Real.log (Real.sqrt (1 - 2 * w₁ * Real.cos η + w₁ ^ 2))) =
    ellipticExactScatteredPotential μ₀ I a b rfil ξ η by
    rw [ellipticExactScatteredPotential_apply, Real.log_sqrt hq1.le, Real.log_sqrt hq2.le,
      Real.log_div hq1.ne' hq2.ne']; ring] at hdiff
  refine hdiff.congr_fun fun m ↦ ?_
  dsimp only [w₁, w₂]
  rw [ellipticFourierCoeff_eq hb hba hafil (Nat.succ_pos m), ellipticW1_apply, ellipticW2_apply,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast
  simp only [sub_div, mul_sub, mul_div_assoc', mul_div_assoc', ← Real.exp_add]; ring_nf
/-- Decay at infinity `A_z^{sc}(ξ, η) → 0` as `ξ → ∞` (line 767). -/
theorem tendsto_ellipticExactScatteredPotential_atTop (μ₀ I a b rfil η : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ellipticExactScatteredPotential μ₀ I a b rfil ξ η) atTop (𝓝 0) := by
  have hlim : ∀ d : ℝ,
      Tendsto (fun ξ : ℝ ↦ 1 - 2 * Real.exp (d - ξ) * Real.cos η + Real.exp (d - ξ) ^ 2)
        atTop (𝓝 1) := fun d ↦ by
    have hw : Tendsto (fun ξ : ℝ ↦ Real.exp (d - ξ)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg, Real.exp_add] using (tendsto_const_nhds (x := Real.exp d)).mul
        (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
    simpa using (tendsto_const_nhds.sub ((tendsto_const_nhds.mul hw).mul_const (Real.cos η))).add
      (hw.pow 2)
  have hdiv := (hlim (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil)).div
    (hlim (-ellipticFilamentXi a b rfil)) one_ne_zero
  rw [div_one] at hdiv
  simpa [ellipticExactScatteredPotential_apply, ellipticW1_apply, ellipticW2_apply] using
    (tendsto_const_nhds (x := -(μ₀ * I / (4 * Real.pi)))).mul
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv)
private lemma deriv_ellipticExactScatteredPotential_xi {μ₀ I a b rfil ξ : ℝ}
    (hw1 : ellipticW1 a b rfil ξ < 1) (hw2 : ellipticW2 a b rfil ξ < 1) (η : ℝ) :
    deriv (fun t : ℝ ↦ ellipticExactScatteredPotential μ₀ I a b rfil t η) ξ =
      -(μ₀ * I / (2 * Real.pi)) *
        (ellipticW1 a b rfil ξ * (Real.cos η - ellipticW1 a b rfil ξ) /
            (1 - 2 * ellipticW1 a b rfil ξ * Real.cos η + (ellipticW1 a b rfil ξ) ^ 2) -
          ellipticW2 a b rfil ξ * (Real.cos η - ellipticW2 a b rfil ξ) /
            (1 - 2 * ellipticW2 a b rfil ξ * Real.cos η + (ellipticW2 a b rfil ξ) ^ 2)) := by
  have hq1 := trig_quad_pos_of_lt_one (by rw [ellipticW1_apply]; exact (Real.exp_pos _).le) hw1 η
  have hq2 := trig_quad_pos_of_lt_one (by rw [ellipticW2_apply]; exact (Real.exp_pos _).le) hw2 η
  have hd : ∀ d : ℝ, HasDerivAt
      (fun t : ℝ ↦ 1 - 2 * Real.exp (d - t) * Real.cos η + Real.exp (d - t) ^ 2)
      (2 * Real.exp (d - ξ) * (Real.cos η - Real.exp (d - ξ))) ξ := fun d ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (d - t)) (-Real.exp (d - ξ)) ξ := by
      simpa using ((hasDerivAt_id ξ).const_sub d).exp
    convert (((he.const_mul 2).mul_const (Real.cos η)).const_sub 1).add (he.pow 2) using 1; ring
  have hder := ((((hd (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil)).div
    (hd (-ellipticFilamentXi a b rfil)) hq2.ne').log
    (div_pos hq1 hq2).ne').const_mul (-(μ₀ * I / (4 * Real.pi)))).deriv
  simp only [Pi.div_apply] at hder
  change deriv (fun t : ℝ ↦ -(μ₀ * I / (4 * Real.pi)) *
    Real.log ((1 - 2 * Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil - t) *
        Real.cos η + Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil - t) ^ 2) /
      (1 - 2 * Real.exp (-ellipticFilamentXi a b rfil - t) * Real.cos η +
        Real.exp (-ellipticFilamentXi a b rfil - t) ^ 2))) ξ = _
  rw [hder]; simp only [← ellipticW1_apply, ← ellipticW2_apply] at hq1 hq2 ⊢
  rw [div_div, sq (1 - 2 * ellipticW2 a b rfil ξ * Real.cos η + ellipticW2 a b rfil ξ ^ 2),
    mul_assoc (1 - 2 * ellipticW2 a b rfil ξ * Real.cos η + ellipticW2 a b rfil ξ ^ 2),
    mul_div_cancel₀ _ hq2.ne', div_sub_div _ _ hq1.ne' hq2.ne',
    mul_comm (1 - 2 * ellipticW2 a b rfil ξ * Real.cos η + ellipticW2 a b rfil ξ ^ 2),
    ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero hq1.ne' hq2.ne') (mul_ne_zero hq1.ne' hq2.ne')]
  field_simp [Real.pi_ne_zero]; ring
private lemma ellipticBoundary_w_rational_id {a b rfil S_fil η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) (hS_sq : S_fil ^ 2 = rfil ^ 2 - a ^ 2 + b ^ 2)
    (hd1 : 0 < 1 - 2 * ((rfil - S_fil) / (a - b)) * Real.cos η +
      ((rfil - S_fil) / (a - b)) ^ 2)
    (hd2 : 0 < 1 - 2 * ((rfil - S_fil) / (a + b)) * Real.cos η +
      ((rfil - S_fil) / (a + b)) ^ 2)
    (hden : (b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
      2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2 ≠ 0) :
    ((rfil - S_fil) / (a - b)) * (Real.cos η - (rfil - S_fil) / (a - b)) /
        (1 - 2 * ((rfil - S_fil) / (a - b)) * Real.cos η + ((rfil - S_fil) / (a - b)) ^ 2) -
      ((rfil - S_fil) / (a + b)) * (Real.cos η - (rfil - S_fil) / (a + b)) /
        (1 - 2 * ((rfil - S_fil) / (a + b)) * Real.cos η + ((rfil - S_fil) / (a + b)) ^ 2) =
      -(b / a) * ((1 - (rfil / a) * Real.cos η) /
        ((b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
          2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2)) := by
  have ⟨hab1, hab2⟩ : a - b ≠ 0 ∧ a + b ≠ 0 := ⟨by linarith, by linarith⟩
  rw [div_sub_div _ _ hd1.ne' hd2.ne', ← mul_div_assoc (-(b / a)),
    div_eq_div_iff (mul_ne_zero hd1.ne' hd2.ne') hden]
  field_simp [ha.ne', hab1, hab2]; ring_nf
  rw [show S_fil ^ 4 = (S_fil ^ 2) ^ 2 by ring,
    show S_fil ^ 3 = S_fil * S_fil ^ 2 by ring, hS_sq]; ring
/-- Neumann boundary condition `\eqref{neumann-external-elliptic}` (line 750) at `ξ = ξ₀`:
`(1 / h_ξ) ∂A_z^{sc}/∂ξ = -(1 / h_ξ) ∂A_z^{inc}/∂ξ`. -/
theorem ellipticExactScatteredPotential_neumannBC {μ₀ I a b rfil dref : ℝ} (hb : 0 < b)
    (hba : b < a) (hafil : a < rfil) (η : ℝ) :
    (ellipticScaleFactor (ellipticFocalHalfDist a b) (ellipticBoundaryXi a b) η)⁻¹ *
        deriv (fun ξ : ℝ ↦ ellipticExactScatteredPotential μ₀ I a b rfil ξ η)
          (ellipticBoundaryXi a b) =
      -(ellipticScaleFactor (ellipticFocalHalfDist a b) (ellipticBoundaryXi a b) η)⁻¹ *
        deriv (fun ξ : ℝ ↦ extIncidentPotential μ₀ I rfil dref
          (ellipticToComplex (ellipticFocalHalfDist a b) ξ η)) (ellipticBoundaryXi a b) := by
  have ha : 0 < a := lt_trans hb hba; have hc := ellipticFocalHalfDist_pos hb hba
  have hξ₀ := ellipticBoundaryXi_pos hb hba
  have hlt := ellipticBoundaryXi_lt_ellipticFilamentXi hb hba hafil
  have hw1 := ellipticW1_lt_one_of_gt (by linarith : 2 * ellipticBoundaryXi a b -
    ellipticFilamentXi a b rfil < ellipticBoundaryXi a b)
  have hw2 := ellipticW2_lt_one_of_gt (by linarith : -ellipticFilamentXi a b rfil <
    ellipticBoundaryXi a b)
  set S_fil := Real.sqrt (rfil ^ 2 - a ^ 2 + b ^ 2)
  have ⟨hab1, hab2⟩ : a - b ≠ 0 ∧ a + b ≠ 0 := ⟨by linarith, by linarith⟩
  have hw1_eq : ellipticW1 a b rfil (ellipticBoundaryXi a b) = (rfil - S_fil) / (a - b) := by
    rw [ellipticW1_apply, show 2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil -
      ellipticBoundaryXi a b = ellipticBoundaryXi a b + -ellipticFilamentXi a b rfil by ring,
      Real.exp_add, (exp_pm_ellipticBoundaryXi hb hba).1,
      (exp_pm_ellipticFilamentXi hb hba hafil).2]
    field_simp [hc.ne', hab1]
    linear_combination -(rfil - S_fil) * sq_ellipticFocalHalfDist hb.le hba.le
  have hw2_eq : ellipticW2 a b rfil (ellipticBoundaryXi a b) = (rfil - S_fil) / (a + b) := by
    rw [ellipticW2_apply, sub_eq_add_neg, add_comm, Real.exp_add,
      (exp_pm_ellipticBoundaryXi hb hba).2, (exp_pm_ellipticFilamentXi hb hba hafil).2]
    field_simp [hc.ne', hab2]
    linear_combination -(rfil - S_fil) * sq_ellipticFocalHalfDist hb.le hba.le
  have hd1 := trig_quad_pos_of_lt_one (w := (rfil - S_fil) / (a - b))
    (by rw [← hw1_eq, ellipticW1_apply]; exact (Real.exp_pos _).le) (hw1_eq ▸ hw1) η
  have hd2 := trig_quad_pos_of_lt_one (w := (rfil - S_fil) / (a + b))
    (by rw [← hw2_eq, ellipticW2_apply]; exact (Real.exp_pos _).le) (hw2_eq ▸ hw2) η
  have hden_ne : (b / a) ^ 2 + (1 - (b / a) ^ 2) * Real.cos η ^ 2 -
      2 * (rfil / a) * Real.cos η + (rfil / a) ^ 2 ≠ 0 := fun h0 ↦ by
    have hnorm := norm_sq_ellipticBoundary_sub_rfil rfil hb hba η; rw [h0, mul_zero] at hnorm
    exact sub_ne_zero.mpr (ellipticToComplex_boundary_ne_rfil hb hba hafil η)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  rw [deriv_ellipticExactScatteredPotential_xi hw1 hw2 η,
    deriv_xi_extIncidentPotential_boundary hb hba hafil η, hw1_eq, hw2_eq,
    ellipticBoundary_w_rational_id ha hb hba (Real.sq_sqrt (by nlinarith)) hd1 hd2 hden_ne]; ring
/-! #### Conformal Joukowsky Inverse and 2D Cartesian Harmonicity -/
/-- Exterior Joukowsky inverse map `ζ(z)` sending `z = c * cosh(ξ + i η)` (`ξ > 0`) to
`exp(-(ξ + i η))` on `ℂ \ [-c, c]`. -/
noncomputable def ellipticJoukowskyInv (c : ℝ) (z : ℂ) : ℂ :=
  let u := Complex.exp (((1 / 2 : ℂ)) * Complex.log ((z - (c : ℂ)) / (z + (c : ℂ))));
  (1 - u) / (1 + u)
private lemma add_ofReal_ne_zero_of_not_focalSegment {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : ¬(z.im = 0 ∧ |z.re| ≤ c)) : z + (c : ℂ) ≠ 0 := fun h0 ↦ hz
  ⟨by simpa using congrArg Complex.im h0, by
    have := congrArg Complex.re h0; simp at this
    rw [show z.re = -c by linarith, abs_neg, abs_of_pos hc]⟩
private lemma ellipticToComplex_not_focalSegment {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (η : ℝ) :
    ¬((ellipticToComplex c ξ η).im = 0 ∧ |(ellipticToComplex c ξ η).re| ≤ c) := by
  rintro ⟨him, hre⟩; rw [ellipticToComplex_apply] at him hre; simp only at him hre
  have hsin0 : Real.sin η = 0 := (mul_eq_zero.mp him).resolve_left
    (by linarith [mul_pos hc (Real.sinh_pos_iff.mpr hξ)])
  have hcos_abs : |Real.cos η| = 1 := by
    rw [abs_eq zero_le_one, ← sq_eq_one_iff]; nlinarith [Real.sin_sq_add_cos_sq η]
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.cosh_pos ξ), hcos_abs, mul_one] at hre
  have := Real.one_lt_cosh.mpr hξ.ne'; nlinarith
private lemma div_sub_add_mem_slitPlane {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : ¬(z.im = 0 ∧ |z.re| ≤ c)) : (z - (c : ℂ)) / (z + (c : ℂ)) ∈ Complex.slitPlane := by
  by_contra hnot; rw [Complex.mem_slitPlane_iff] at hnot; push Not at hnot
  rcases hnot with ⟨hq_re, hq_im⟩; have hzc := add_ofReal_ne_zero_of_not_focalSegment hc hz
  set q := (z - (c : ℂ)) / (z + (c : ℂ)); have h1qR : 1 - q.re ≠ 0 := by linarith
  have hmul : z - (c : ℂ) = (q.re : ℂ) * (z + (c : ℂ)) := by
    rw [← show q = (q.re : ℂ) from Complex.ext rfl hq_im, div_mul_cancel₀ _ hzc]
  have hz_eq : z = (((1 + q.re) / (1 - q.re) * c : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h1qR)
    have : ((1 - q.re : ℝ) : ℂ) * z = (((1 + q.re) * c : ℝ) : ℂ) := by
      push_cast; linear_combination hmul
    rw [this, ← Complex.ofReal_mul]; congr 1; field_simp [h1qR]
  refine hz ⟨by rw [hz_eq]; exact Complex.ofReal_im _, ?_⟩
  rw [hz_eq, Complex.ofReal_re, abs_mul, abs_div, abs_of_pos (show 0 < 1 - q.re by linarith),
    abs_of_pos hc, div_mul_eq_mul_div, div_le_iff₀ (show 0 < 1 - q.re by linarith), mul_comm c]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hc.le
private lemma half_sqrt_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (Complex.exp ((1 / 2 : ℂ) * Complex.log w)).re := by
  rw [Complex.exp_re, show ((1 / 2 : ℂ) * Complex.log w).im = (1 / 2 : ℝ) * w.arg by
    simp [Complex.log_im] ]
  have := (Complex.mem_slitPlane_iff_arg.mp hw).1.lt_of_le (Complex.arg_le_pi w)
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩)
private lemma analyticAt_ellipticJoukowskyInv {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : ¬(z.im = 0 ∧ |z.re| ≤ c)) : AnalyticAt ℂ (ellipticJoukowskyInv c) z := by
  have hslit := div_sub_add_mem_slitPlane hc hz
  have hu : AnalyticAt ℂ (fun w : ℂ ↦
      Complex.exp ((1 / 2 : ℂ) * Complex.log ((w - (c : ℂ)) / (w + (c : ℂ))))) z :=
    (analyticAt_const.mul ((analyticAt_clog hslit).comp
      (f := fun w : ℂ ↦ (w - (c : ℂ)) / (w + (c : ℂ)))
      ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
      (add_ofReal_ne_zero_of_not_focalSegment hc hz)))).cexp
  refine (analyticAt_const.sub hu).div (analyticAt_const.add hu) fun h0 ↦ ?_
  have hre := congrArg Complex.re h0; simp at hre; linarith [half_sqrt_re_pos hslit]
private lemma ellipticJoukowskyInv_ellipticToComplex {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (η : ℝ) :
    ellipticJoukowskyInv c (ellipticToComplex c ξ η) =
      Complex.exp (-((ξ : ℂ) + (η : ℂ) * Complex.I)) := by
  have hz_not := ellipticToComplex_not_focalSegment hc hξ η
  have hzc := add_ofReal_ne_zero_of_not_focalSegment hc hz_not
  set z := ellipticToComplex c ξ η; have hslit := div_sub_add_mem_slitPlane hc hz_not
  set u := Complex.exp ((1 / 2 : ℂ) * Complex.log ((z - (c : ℂ)) / (z + (c : ℂ))))
  have hu_sq : u ^ 2 = (z - (c : ℂ)) / (z + (c : ℂ)) := by
    rw [sq, ← Complex.exp_add, ← two_mul, ← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
      one_mul, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
  have hu_re := half_sqrt_re_pos hslit
  have h1pu : 1 + u ≠ 0 := fun h0 ↦ by have h := congrArg Complex.re h0; simp at h; linarith
  have h1mu : 1 - u ≠ 0 := fun h0 ↦ hc.ne' (Complex.ofReal_eq_zero.mp (by
    have hq1 : (z - (c : ℂ)) / (z + (c : ℂ)) = 1 := by
      rw [← hu_sq, ← sub_eq_zero.mp h0]; ring
    have := (div_eq_one_iff_eq hzc).mp hq1; linear_combination -this / 2))
  set ζ := ellipticJoukowskyInv c z; have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  set ζ₀ := Complex.exp (-((ξ : ℂ) + (η : ℂ) * Complex.I))
  have hζ_eq : ζ + ζ⁻¹ = 2 * z / (c : ℂ) := by
    have h1 : ζ + ζ⁻¹ = 2 * (1 + u ^ 2) / (1 - u ^ 2) := by
      change (1 - u) / (1 + u) + ((1 - u) / (1 + u))⁻¹ = _
      field_simp [h1pu, h1mu, show 1 - u ^ 2 ≠ 0 by
        rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]; exact mul_ne_zero h1mu h1pu]; ring
    rw [h1, hu_sq]; field_simp [hzc, hcC]; ring
  have hζ₀_eq : ζ₀ + ζ₀⁻¹ = 2 * z / (c : ℂ) := by
    change ζ₀ + ζ₀⁻¹ = 2 * ellipticToComplex c ξ η / (c : ℂ)
    rw [ellipticToComplex_eq_ofReal_mul_cosh c ξ η, Complex.cosh]
    dsimp only [ζ₀]; rw [← Complex.exp_neg, neg_neg]; field_simp [hcC]; ring
  have hinv : ζ * ζ⁻¹ = 1 ∧ ζ₀ * ζ₀⁻¹ = 1 :=
    ⟨mul_inv_cancel₀ (div_ne_zero h1mu h1pu), mul_inv_cancel₀ (Complex.exp_ne_zero _)⟩
  have hprod : (ζ - ζ₀) * (ζ * ζ₀ - 1) = 0 := by
    rw [show (ζ - ζ₀) * (ζ * ζ₀ - 1) = (ζ + ζ⁻¹ - (ζ₀ + ζ₀⁻¹)) * (ζ * ζ₀) by
      linear_combination -(ζ₀ * hinv.1 - ζ * hinv.2), hζ_eq, hζ₀_eq, sub_self, zero_mul]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact sub_eq_zero.mp h1
  · have hζ_lt : ‖ζ‖ < 1 := by
      rw [show ζ = (1 - u) / (1 + u) from rfl, norm_div, div_lt_one (norm_pos_iff.mpr h1pu),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
    have h2' : ‖ζ₀‖ < 1 := by rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hξ]
    have h3 : ‖ζ * ζ₀‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg ζ, norm_nonneg ζ₀]
    rw [sub_eq_zero.mp h2, norm_one] at h3; linarith

/-- Open exterior domain `{z : ℂ | z ∉ [-c, c] ∧ ‖ζ(z)‖ < exp(-ξ₀)}` outside the elliptic
cylinder. -/
def ellipticExteriorDomain (a b : ℝ) : Set ℂ :=
  {z : ℂ | ¬(z.im = 0 ∧ |z.re| ≤ ellipticFocalHalfDist a b) ∧
    ‖ellipticJoukowskyInv (ellipticFocalHalfDist a b) z‖ < Real.exp (-ellipticBoundaryXi a b)}
@[simp, grind =] theorem mem_ellipticExteriorDomain_iff (a b : ℝ) (z : ℂ) :
    z ∈ ellipticExteriorDomain a b ↔ ¬(z.im = 0 ∧ |z.re| ≤ ellipticFocalHalfDist a b) ∧
      ‖ellipticJoukowskyInv (ellipticFocalHalfDist a b) z‖ <
        Real.exp (-ellipticBoundaryXi a b) := Iff.rfl
/-- Every exterior elliptic coordinate point `ξ > ξ₀` lies in `ellipticExteriorDomain a b`. -/
theorem ellipticToComplex_mem_ellipticExteriorDomain {a b ξ : ℝ} (hb : 0 < b) (hba : b < a)
    (hξ : ellipticBoundaryXi a b < ξ) (η : ℝ) :
    ellipticToComplex (ellipticFocalHalfDist a b) ξ η ∈ ellipticExteriorDomain a b := by
  have hc := ellipticFocalHalfDist_pos hb hba
  have hξ_pos : 0 < ξ := lt_trans (ellipticBoundaryXi_pos hb hba) hξ
  refine ⟨ellipticToComplex_not_focalSegment hc hξ_pos η, ?_⟩
  rw [ellipticJoukowskyInv_ellipticToComplex hc hξ_pos η, Complex.norm_exp]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Real.exp_lt_exp]
  linarith
/-- Cartesian representation of the exact scattered vector potential `A_z^{sc}(z)` on `ℂ`. -/
noncomputable def ellipticExactScatteredPotentialCartesian (μ₀ I a b rfil : ℝ) (z : ℂ) : ℝ :=
  -(μ₀ * I / (2 * Real.pi)) *
    (Complex.log (1 - (Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil) : ℂ) *
        ellipticJoukowskyInv (ellipticFocalHalfDist a b) z) -
      Complex.log (1 - (Real.exp (-ellipticFilamentXi a b rfil) : ℂ) *
        ellipticJoukowskyInv (ellipticFocalHalfDist a b) z)).re
@[simp, grind =] theorem ellipticExactScatteredPotentialCartesian_apply (μ₀ I a b rfil : ℝ)
    (z : ℂ) : ellipticExactScatteredPotentialCartesian μ₀ I a b rfil z =
      -(μ₀ * I / (2 * Real.pi)) * (Complex.log (1 -
          (Real.exp (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil) : ℂ) *
            ellipticJoukowskyInv (ellipticFocalHalfDist a b) z) -
        Complex.log (1 - (Real.exp (-ellipticFilamentXi a b rfil) : ℂ) *
          ellipticJoukowskyInv (ellipticFocalHalfDist a b) z)).re := rfl
private lemma normSq_one_sub_ofReal_mul_exp_neg (w η : ℝ) :
    Complex.normSq (1 - (w : ℂ) * Complex.exp (-((η : ℂ) * Complex.I))) =
      1 - 2 * w * Real.cos η + w ^ 2 := by
  rw [show -((η : ℂ) * Complex.I) = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have := Real.sin_sq_add_cos_sq η; nlinarith
/-- Equivalence between `ellipticExactScatteredPotentialCartesian` and
`ellipticExactScatteredPotential` for `0 < b < a < rfil` and
`max 0 (2 * ξ₀ - ξ_fil) < ξ` (in particular for all `ξ ≥ ξ₀`). -/
theorem ellipticExactScatteredPotentialCartesian_eq {μ₀ I a b rfil ξ : ℝ} (hb : 0 < b)
    (hba : b < a) (hafil : a < rfil)
    (hξ : max 0 (2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil) < ξ) (η : ℝ) :
    ellipticExactScatteredPotentialCartesian μ₀ I a b rfil
        (ellipticToComplex (ellipticFocalHalfDist a b) ξ η) =
      ellipticExactScatteredPotential μ₀ I a b rfil ξ η := by
  have hc := ellipticFocalHalfDist_pos hb hba
  have hxifil := lt_trans (ellipticBoundaryXi_pos hb hba)
    (ellipticBoundaryXi_lt_ellipticFilamentXi hb hba hafil)
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (le_max_left _ _) hξ
  have hq1 := trig_quad_pos_of_lt_one (by rw [ellipticW1_apply]; exact (Real.exp_pos _).le)
    (ellipticW1_lt_one_of_gt (lt_of_le_of_lt (le_max_right _ _) hξ)) η
  have hq2 := trig_quad_pos_of_lt_one (by rw [ellipticW2_apply]; exact (Real.exp_pos _).le)
    (ellipticW2_lt_one_of_gt (by linarith : -ellipticFilamentXi a b rfil < ξ)) η
  have hrw : ∀ d : ℝ, (Real.exp d : ℂ) * Complex.exp (-((ξ : ℂ) + (η : ℂ) * Complex.I)) =
      (Real.exp (d - ξ) : ℂ) * Complex.exp (-((η : ℂ) * Complex.I)) := fun d ↦ by
    rw [neg_add, Complex.exp_add, ← mul_assoc, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg]
  have hne : ∀ w : ℝ, 0 < 1 - 2 * w * Real.cos η + w ^ 2 →
      ‖1 - (w : ℂ) * Complex.exp (-((η : ℂ) * Complex.I))‖ ^ 2 ≠ 0 := fun w hw ↦ by
    rw [Complex.sq_norm, normSq_one_sub_ofReal_mul_exp_neg]; exact hw.ne'
  rw [ellipticExactScatteredPotentialCartesian_apply, ellipticExactScatteredPotential_apply,
    ellipticJoukowskyInv_ellipticToComplex hc hξ_pos η,
    hrw _, hrw _, ← ellipticW1_apply, ← ellipticW2_apply, Complex.sub_re, Complex.log_re,
    Complex.log_re, ← normSq_one_sub_ofReal_mul_exp_neg, ← normSq_one_sub_ofReal_mul_exp_neg,
    ← Complex.sq_norm, ← Complex.sq_norm, Real.log_div (hne _ hq1) (hne _ hq2),
    Real.log_pow, Real.log_pow]; push_cast; ring
/-- 2D Cartesian harmonicity of `ellipticExactScatteredPotentialCartesian` on
`ellipticExteriorDomain a b` (`Δ A_z^{sc} = 0`, line 747) via conformal Joukowsky equivalence. -/
theorem harmonicOnNhd_ellipticExactScatteredPotentialCartesian {μ₀ I a b rfil : ℝ}
    (hb : 0 < b) (hba : b < a) (hafil : a < rfil) :
    HarmonicOnNhd (ellipticExactScatteredPotentialCartesian μ₀ I a b rfil)
      (ellipticExteriorDomain a b) := by
  intro z hz; rw [mem_ellipticExteriorDomain_iff] at hz
  have hc := ellipticFocalHalfDist_pos hb hba; have hξ₀ := ellipticBoundaryXi_pos hb hba
  have hlt := ellipticBoundaryXi_lt_ellipticFilamentXi hb hba hafil
  set c := ellipticFocalHalfDist a b; set ξ₀ := ellipticBoundaryXi a b
  set xifil := ellipticFilamentXi a b rfil
  have hslit : ∀ d : ℝ, Real.exp d * Real.exp (-ξ₀) < 1 → AnalyticAt ℂ
      (fun w : ℂ ↦ Complex.log (1 - (Real.exp d : ℂ) * ellipticJoukowskyInv c w)) z := fun d hr ↦ by
    have hmem : 1 - (Real.exp d : ℂ) * ellipticJoukowskyInv c z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; simp only [Complex.sub_re, Complex.one_re]
      have h1 : ‖(Real.exp d : ℂ) * ellipticJoukowskyInv c z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos d)]
        linarith [mul_le_mul_of_nonneg_left hz.2.le (Real.exp_pos d).le]
      linarith [Complex.re_le_norm ((Real.exp d : ℂ) * ellipticJoukowskyInv c z)]
    exact (analyticAt_clog hmem).comp (f := fun w : ℂ ↦ 1 - (Real.exp d : ℂ) *
      ellipticJoukowskyInv c w) (analyticAt_const.sub (analyticAt_const.mul
      (analyticAt_ellipticJoukowskyInv hc hz.1)))
  rw [(show ellipticExactScatteredPotentialCartesian μ₀ I a b rfil = fun w : ℂ ↦
      (-((μ₀ * I / (2 * Real.pi) : ℝ) : ℂ) *
        (Complex.log (1 - (Real.exp (2 * ξ₀ - xifil) : ℂ) * ellipticJoukowskyInv c w) -
          Complex.log (1 - (Real.exp (-xifil) : ℂ) * ellipticJoukowskyInv c w))).re by
      ext w; dsimp only [xifil, ξ₀, c]; rw [ellipticExactScatteredPotentialCartesian_apply]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, neg_mul])]
  exact (analyticAt_const.mul
    ((hslit _ (by rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith)).sub
      (hslit _ (by rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith)))).harmonicAt_re
/-- Pointwise 2D Laplacian `Δ A_z^{sc} = 0` at `ellipticToComplex c ξ η` (`ξ₀ < ξ`, line 747). -/
theorem laplacian_ellipticExactScatteredPotentialCartesian {μ₀ I a b rfil ξ : ℝ}
    (hb : 0 < b) (hba : b < a) (hafil : a < rfil) (hξ : ellipticBoundaryXi a b < ξ) (η : ℝ) :
    Δ (ellipticExactScatteredPotentialCartesian μ₀ I a b rfil)
      (ellipticToComplex (ellipticFocalHalfDist a b) ξ η) = 0 :=
  (harmonicOnNhd_ellipticExactScatteredPotentialCartesian (μ₀ := μ₀) (I := I) (rfil := rfil)
    hb hba hafil _ (ellipticToComplex_mem_ellipticExteriorDomain hb hba hξ η)).2.self_of_nhds
end ExactScatteredPotential
/-! ### Section 4: Confocal Elliptic MAS Setup (`\eqref{Rl_elliptic}`) & Witness -/
section ConfocalEllipticMAS
/-- Traditional MAS scattered potential (`\eqref{Asc3}`, `\eqref{Rl_elliptic}`, lines 538–542). -/
noncomputable def ellipticTradMASPotential (N : ℕ) (μ₀ c ξaux dref : ℝ) (Ivec : Fin N → ℝ)
    (z : ℂ) : ℝ :=
  μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (TauCeti.planarNewtonianKernel
    (z - ellipticToComplex c ξaux (masAngle N ℓ)) + (2 * Real.pi)⁻¹ * Real.log dref)
@[simp, grind =] theorem ellipticTradMASPotential_apply (N : ℕ) (μ₀ c ξaux dref : ℝ)
    (Ivec : Fin N → ℝ) (z : ℂ) : ellipticTradMASPotential N μ₀ c ξaux dref Ivec z =
      μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (TauCeti.planarNewtonianKernel
        (z - ellipticToComplex c ξaux (masAngle N ℓ)) + (2 * Real.pi)⁻¹ * Real.log dref) := rfl
/-- Bounded-fundamental-solution MAS potential (`\eqref{Asc1}` + `\eqref{Rl_elliptic}`, 538–542). -/
noncomputable def ellipticBoundedMASPotential (N : ℕ) (μ₀ c ξaux : ℝ) (Ivec : Fin N → ℝ)
    (z : ℂ) : ℝ :=
  μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (TauCeti.planarNewtonianKernel
    (z - ellipticToComplex c ξaux (masAngle N ℓ)) - TauCeti.planarNewtonianKernel z)
@[simp, grind =] theorem ellipticBoundedMASPotential_apply (N : ℕ) (μ₀ c ξaux : ℝ)
    (Ivec : Fin N → ℝ) (z : ℂ) : ellipticBoundedMASPotential N μ₀ c ξaux Ivec z =
      μ₀ * ∑ ℓ : Fin N, Ivec ℓ * (TauCeti.planarNewtonianKernel
        (z - ellipticToComplex c ξaux (masAngle N ℓ)) - TauCeti.planarNewtonianKernel z) := rfl
/-- Polar-distance formula `\eqref{Rl_elliptic}` (line 541) for `ellipticTradMASPotential`. -/
theorem ellipticTradMASPotential_polar {N : ℕ} {μ₀ c ξaux dref ρ φ : ℝ}
    {ρℓ φℓ : Fin N → ℝ} {Ivec : Fin N → ℝ} (hdref : 0 < dref)
    (hsrc : ∀ ℓ : Fin N, ellipticToComplex c ξaux (masAngle N ℓ) = polarToComplex (ρℓ ℓ) (φℓ ℓ))
    (hne : ∀ ℓ : Fin N, polarToComplex ρ φ ≠ polarToComplex (ρℓ ℓ) (φℓ ℓ)) :
    ellipticTradMASPotential N μ₀ c ξaux dref Ivec (polarToComplex ρ φ) =
      -(μ₀ / (2 * Real.pi)) * ∑ ℓ : Fin N, Ivec ℓ *
        Real.log (Real.sqrt (ρ ^ 2 + (ρℓ ℓ) ^ 2 -
          2 * ρ * (ρℓ ℓ) * Real.cos (φ - φℓ ℓ)) / dref) := by
  rw [ellipticTradMASPotential_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hd : 0 < ‖polarToComplex ρ φ - polarToComplex (ρℓ ℓ) (φℓ ℓ)‖ :=
    norm_sub_pos_iff.mpr (hne ℓ)
  rw [norm_polarToComplex_sub_polarToComplex] at hd
  rw [hsrc ℓ, TauCeti.planarNewtonianKernel_def, norm_polarToComplex_sub_polarToComplex,
    Real.log_div hd.ne' hdref.ne']; ring
/-- Interior singularity coordinate `ξ_sing = 2 * ξ₀ - ξ_fil` where `w₁(ξ_sing) = 1` (line 559). -/
noncomputable def ellipticSingularityXi (a b rfil : ℝ) : ℝ :=
  2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil
@[simp, grind =] theorem ellipticSingularityXi_apply (a b rfil : ℝ) :
    ellipticSingularityXi a b rfil = 2 * ellipticBoundaryXi a b - ellipticFilamentXi a b rfil := rfl
/-- At `ξ = ellipticSingularityXi a b rfil`, `w₁ = 1` (line 559). -/
theorem ellipticW1_ellipticSingularityXi (a b rfil : ℝ) :
    ellipticW1 a b rfil (ellipticSingularityXi a b rfil) = 1 := by
  rw [ellipticW1_apply, ellipticSingularityXi_apply, sub_self, Real.exp_zero]
/-- Intended-domain witness (`a = 6`, `b = 3`, `rfil = 7.5`) for Sec. 7.2 & App. C. -/
theorem ellipticCylinder_witness :
    let a : ℝ := 6; let b : ℝ := 3; let rfil : ℝ := 7.5
    let c := ellipticFocalHalfDist a b; let ξ₀ := ellipticBoundaryXi a b
    let xifil := ellipticFilamentXi a b rfil; let ξsing := ellipticSingularityXi a b rfil
    let ξaux := (1 / 2 : ℝ) * ξsing
    let a_aux := c * Real.cosh ξaux; let b_aux := c * Real.sinh ξaux
    0 < b ∧ b < a ∧ a < rfil ∧ 0 < ξsing ∧ ξsing < ξ₀ ∧ ξ₀ < xifil ∧
    0 < ξaux ∧ ξaux < ξsing ∧ a_aux ^ 2 - b_aux ^ 2 = a ^ 2 - b ^ 2 ∧
    0 < b_aux ∧ b_aux < a_aux ∧ a_aux < a ∧ b_aux < b ∧ 1 < ellipticW1 a b rfil ξaux ∧
    HarmonicOnNhd (ellipticExactScatteredPotentialCartesian 1 1 a b rfil)
      (ellipticExteriorDomain a b) ∧
    Tendsto (fun ξ : ℝ ↦ ellipticExactScatteredPotential 1 1 a b rfil ξ 0) atTop (𝓝 0) ∧
    (∫ η in (-Real.pi)..Real.pi,
      (-deriv (fun ξ : ℝ ↦ extIncidentPotential 1 1 rfil 1 (ellipticToComplex c ξ η)) ξ₀)) = 0 ∧
    (∀ η : ℝ, (ellipticScaleFactor c ξ₀ η)⁻¹ *
        deriv (fun ξ : ℝ ↦ ellipticExactScatteredPotential 1 1 a b rfil ξ η) ξ₀ =
      -(ellipticScaleFactor c ξ₀ η)⁻¹ *
        deriv (fun ξ : ℝ ↦ extIncidentPotential 1 1 rfil 1 (ellipticToComplex c ξ η)) ξ₀) := by
  dsimp only; have ⟨hb, hba, hafil⟩ : (0 : ℝ) < 3 ∧ (3 : ℝ) < 6 ∧ (6 : ℝ) < 7.5 := by norm_num
  set c := ellipticFocalHalfDist 6 3; set ξ₀ := ellipticBoundaryXi 6 3
  set xifil := ellipticFilamentXi 6 3 7.5; set ξsing := ellipticSingularityXi 6 3 7.5
  set ξaux := (1 / 2 : ℝ) * ξsing; have hc := ellipticFocalHalfDist_pos hb hba
  have hξ₀ : 0 < ξ₀ := ellipticBoundaryXi_pos hb hba
  have hlt : ξ₀ < xifil := ellipticBoundaryXi_lt_ellipticFilamentXi hb hba hafil
  have hsing_pos : 0 < ξsing := by
    change 0 < 2 * ξ₀ - xifil
    rw [sub_pos, ← abs_of_pos (lt_trans hξ₀ hlt), ← abs_of_pos (by linarith : 0 < 2 * ξ₀),
      ← Real.cosh_lt_cosh, two_mul, Real.cosh_add, ← sq, ← sq]
    have hc_sq : c ^ 2 = 27 := by rw [sq_ellipticFocalHalfDist hb.le hba.le]; norm_num
    have h0 : c * Real.cosh ξ₀ = 6 := ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba
    have h1 : c * Real.cosh xifil = 7.5 :=
      ellipticFocalHalfDist_mul_cosh_ellipticFilamentXi hb hba hafil
    have h2 : c ^ 2 * (Real.cosh ξ₀ ^ 2 + Real.sinh ξ₀ ^ 2) = 2 * (c * Real.cosh ξ₀) ^ 2 - c ^ 2 :=
      by linear_combination -c ^ 2 * Real.cosh_sq_sub_sinh_sq ξ₀
    have hcmp : c ^ 2 * Real.cosh xifil < c ^ 2 * (Real.cosh ξ₀ ^ 2 + Real.sinh ξ₀ ^ 2) := by
      have : c * 7.5 < 45 := by nlinarith
      rw [show c ^ 2 * Real.cosh xifil = c * (c * Real.cosh xifil) by ring]; nlinarith
    exact lt_of_mul_lt_mul_left hcmp (sq_nonneg c)
  have haux_pos : 0 < ξaux := by dsimp only [ξaux]; linarith
  have haux_lt : ξaux < ξ₀ := by dsimp only [ξaux]; change (1 / 2) * (2 * ξ₀ - xifil) < ξ₀; linarith
  refine ⟨hb, hba, hafil, hsing_pos, by change 2 * ξ₀ - xifil < ξ₀; linarith, hlt, haux_pos,
    by dsimp only [ξaux]; linarith, by
      rw [show (c * Real.cosh ξaux) ^ 2 - (c * Real.sinh ξaux) ^ 2 =
          c ^ 2 * (Real.cosh ξaux ^ 2 - Real.sinh ξaux ^ 2) by ring, Real.cosh_sq_sub_sinh_sq,
        sq_ellipticFocalHalfDist hb.le hba.le]; norm_num,
    mul_pos hc (Real.sinh_pos_iff.mpr haux_pos), mul_lt_mul_of_pos_left (Real.sinh_lt_cosh ξaux) hc,
    (mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.mpr (by
      rw [abs_of_pos haux_pos, abs_of_pos hξ₀]; exact haux_lt)) hc).trans_eq
      (ellipticFocalHalfDist_mul_cosh_ellipticBoundaryXi hb hba),
    (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr haux_lt) hc).trans_eq
      (ellipticFocalHalfDist_mul_sinh_ellipticBoundaryXi hb hba),
    by rw [ellipticW1_apply, Real.one_lt_exp_iff]; dsimp only [ξaux, ξsing]
       have hsing : 0 < 2 * ellipticBoundaryXi 6 3 - ellipticFilamentXi 6 3 7.5 := hsing_pos
       rw [ellipticSingularityXi_apply]; linarith,
    harmonicOnNhd_ellipticExactScatteredPotentialCartesian hb hba hafil,
    tendsto_ellipticExactScatteredPotential_atTop 1 1 6 3 7.5 0,
    ellipticSelfConsistency_eq_zero hb hba hafil,
    fun η ↦ ellipticExactScatteredPotential_neumannBC hb hba hafil η⟩
end ConfocalEllipticMAS
end Papers.arxiv_2404_07914
