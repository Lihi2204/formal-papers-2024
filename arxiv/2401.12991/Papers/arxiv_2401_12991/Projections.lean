module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Akhukov, Vasiliy A. Es'kin,
   Mikhail E. Smorkalov, "Catenary and Mercator projection", arXiv:2401.12991,
   https://arxiv.org/abs/2401.12991v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Gudermannian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Central Cylindrical and Mercator Map Projections, Gudermannian Relations, and Loxodromes

This module formalizes the map-projection formulas, Gudermannian identities, loxodrome
straightening property, and planar Euclidean constructions from Sections 1–2 of Mikhail A.
Akhukov, Vasiliy A. Es'kin, and Mikhail E. Smorkalov, *Catenary and Mercator projection*
(`arXiv:2401.12991v1`).

## Main declarations

* `Papers.arxiv_2401_12991.centralCylindricalY`,
  `Papers.arxiv_2401_12991.mercatorY`,
  `Papers.arxiv_2401_12991.centralCylindricalProj`,
  `Papers.arxiv_2401_12991.mercatorProj`: vertical coordinates and planar maps on a sphere of
  radius $R$ in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2401_12991.hasDerivAt_mercatorY_unit`,
  `Papers.arxiv_2401_12991.mercatorY_unit_eq_integral`,
  `Papers.arxiv_2401_12991.mercatorY_unit_eq_log_tan`: equal-scale differential equation
  $\mathrm{d}\psi/\mathrm{d}\varphi = (\cos \varphi)^{-1}$ and the secant-integral and
  logarithmic half-angle formulas $\psi = \int_0^\varphi \frac{\mathrm{d}t}{\cos t} =
  \ln(\tan(\varphi/2 + \pi/4))$.
* `Papers.arxiv_2401_12991.mercator_equal_scale_factors`,
  `Papers.arxiv_2401_12991.loxodromeLongitude`,
  `Papers.arxiv_2401_12991.hasDerivAt_loxodromeLongitude`,
  `Papers.arxiv_2401_12991.mercatorProj_loxodrome_collinear`: conformality (equal longitudinal
  and latitudinal scale factors) and straight-line image of loxodromes (rhumb lines) under the
  Mercator projection.
* `Papers.arxiv_2401_12991.tan_eq_sinh_mercatorY_unit`,
  `Papers.arxiv_2401_12991.inv_cos_eq_cosh_mercatorY_unit`,
  `Papers.arxiv_2401_12991.tan_half_add_pi_div_two_eq_one_add_sin_div_cos`,
  `Papers.arxiv_2401_12991.tan_half_add_pi_div_two_eq_sec_add_sqrt`,
  `Papers.arxiv_2401_12991.mercatorY_unit_eq_arcosh_inv_cos`: trigonometric and hyperbolic
  relations linking $\varphi$ and $\psi = \mathrm{gd}^{-1}(\varphi)$ via $\tan$, $\sinh$,
  $\sec$, $\cosh$, and $\mathrm{arcosh}$.
* `Papers.arxiv_2401_12991.originPt`, `Papers.arxiv_2401_12991.equatorPt`,
  `Papers.arxiv_2401_12991.circlePt`, `Papers.arxiv_2401_12991.centralProjPt`,
  `Papers.arxiv_2401_12991.mercatorPt`, `Papers.arxiv_2401_12991.hyperbolaPt`,
  `Papers.arxiv_2401_12991.hyperbolaFootPt`,
  `Papers.arxiv_2401_12991.dist_equatorPt_centralProjPt_eq_dist_hyperbola`,
  `Papers.arxiv_2401_12991.dist_originPt_centralProjPt_eq_dist_hyperbolaFoot`: planar Euclidean
  constructions on the unit circle and unit hyperbola and segment-length equalities
  $|AB| = \tan \varphi = \sinh \psi = |MP|$ and $|OB| = (\cos \varphi)^{-1} = \cosh \psi = |OP|$.

## Source correspondence

* `article.tex` (`arXiv:2401.12991v1`):
  -  (lines 104–117): `mercator_equal_scale_factors`, `loxodromeLongitude`,
    `hasDerivAt_loxodromeLongitude`, `mercatorProj_loxodrome_collinear`.
  -  (lines 122–132): `originPt`, `equatorPt`, `circlePt`,
    `centralProjPt`, `mercatorPt`, `dist_circlePt_origin`, `centralProjPt_eq_smul_circlePt`,
    `mercatorPt_strict_between`.
  - ,  (lines 135–163): `centralCylindricalY`, `mercatorY`,
    `centralCylindricalProj`, `mercatorProj`, `hasDerivAt_mercatorY_unit`,
    `mercatorY_unit_eq_integral`, `mercatorY_unit_eq_log_tan`.
  - , ,  (lines 168–190):
    `hyperbolaPt`, `hyperbolaFootPt`, `hyperbolaPt_on_unit_hyperbola`,
    `tan_eq_sinh_mercatorY_unit`, `inv_cos_eq_cosh_mercatorY_unit`,
    `dist_equatorPt_centralProjPt_eq_dist_hyperbola`,
    `dist_originPt_centralProjPt_eq_dist_hyperbolaFoot`.
  - ,  (lines 191–216):
    `tan_half_add_pi_div_two_eq_one_add_sin_div_cos`,
    `tan_half_add_pi_div_two_eq_sec_add_sqrt`, `mercatorY_unit_eq_arcosh_inv_cos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2401_12991

/-! ### Central cylindrical and Mercator map projections -/

/-- Vertical coordinate $L = R \tan \varphi$ of the central cylindrical projection on a sphere of
radius $R$ at latitude $\varphi \in (-\pi / 2, \pi / 2)$. -/
def centralCylindricalY (R φ : ℝ) : ℝ :=
  R * Real.tan φ

/-- Vertical coordinate $\psi = R\,\mathrm{gd}^{-1}(\varphi)$ of the Mercator projection on a
sphere of radius $R$ at latitude $\varphi \in (-\pi / 2, \pi / 2)$. -/
def mercatorY (R φ : ℝ) : ℝ :=
  R * Real.invGudermannian φ

/-- Central cylindrical projection $(\lambda, \varphi) \mapsto (R\lambda, R\tan\varphi)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def centralCylindricalProj (R lam φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * lam, centralCylindricalY R φ]

/-- Mercator projection $(\lambda, \varphi) \mapsto (R\lambda, R\,\mathrm{gd}^{-1}(\varphi))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def mercatorProj (R lam φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * lam, mercatorY R φ]

/-- Definitional unfolding of `centralCylindricalY`. -/
theorem centralCylindricalY_def (R φ : ℝ) : centralCylindricalY R φ = R * Real.tan φ :=
  rfl

/-- Definitional unfolding of `mercatorY`. -/
theorem mercatorY_def (R φ : ℝ) : mercatorY R φ = R * Real.invGudermannian φ :=
  rfl

/-- Horizontal coordinate of `centralCylindricalProj`. -/
@[simp, grind =]
theorem centralCylindricalProj_apply_zero (R lam φ : ℝ) :
    centralCylindricalProj R lam φ 0 = R * lam :=
  rfl

/-- Vertical coordinate of `centralCylindricalProj`. -/
@[simp, grind =]
theorem centralCylindricalProj_apply_one (R lam φ : ℝ) :
    centralCylindricalProj R lam φ 1 = centralCylindricalY R φ :=
  rfl

/-- Horizontal coordinate of `mercatorProj`. -/
@[simp, grind =]
theorem mercatorProj_apply_zero (R lam φ : ℝ) :
    mercatorProj R lam φ 0 = R * lam :=
  rfl

/-- Vertical coordinate of `mercatorProj`. -/
@[simp, grind =]
theorem mercatorProj_apply_one (R lam φ : ℝ) :
    mercatorProj R lam φ 1 = mercatorY R φ :=
  rfl

/-- Equal-scale differential equation $\mathrm{d}\psi/\mathrm{d}\varphi = (\cos\varphi)^{-1}$
for the unit-sphere Mercator vertical coordinate on $(-\pi / 2, \pi / 2)$. -/
theorem hasDerivAt_mercatorY_unit {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (mercatorY 1) (1 / Real.cos φ) φ := by
  have h1 : mercatorY 1 = Real.invGudermannian := by
    ext x
    simp [mercatorY]
  rw [h1, one_div]
  exact Real.hasDerivAt_invGudermannian hφ

/-- Secant-integral representation `\eqref{eq:psi_ln}` on the unit sphere:
$\psi(\varphi) = \int_0^\varphi \frac{\mathrm{d}t}{\cos t}$ on $(-\pi / 2, \pi / 2)$. -/
theorem mercatorY_unit_eq_integral {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    mercatorY 1 φ = ∫ t in (0 : ℝ)..φ, 1 / Real.cos t := by
  simp only [mercatorY, one_mul, one_div]
  exact Real.invGudermannian_eq_integral_inv_cos hφ

/-- Logarithmic tangent representation `\eqref{eq:psi_ln}` on the unit sphere:
$\psi(\varphi) = \ln(\tan(\varphi/2 + \pi/4))$ for $\varphi \in (-\pi / 2, \pi / 2)$. -/
theorem mercatorY_unit_eq_log_tan {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    mercatorY 1 φ = Real.log (Real.tan (φ / 2 + Real.pi / 4)) := by
  simp only [mercatorY, one_mul]
  exact Real.invGudermannian_eq_log_tan hφ

/-! ### Conformality (equal scale factors) and loxodrome straightening -/

/-- Conformality of the Mercator projection on a sphere of radius $R \neq 0$: the squared
longitudinal scale factor $(\partial x/\partial \lambda)^2 / (R\cos\varphi)^2$ equals the squared
latitudinal scale factor $(\partial y/\partial \varphi)^2 / R^2 = (\cos\varphi)^{-2}$. -/
theorem mercator_equal_scale_factors {R φ : ℝ} (hR : R ≠ 0)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (R / (R * Real.cos φ)) ^ 2 = (1 / Real.cos φ) ^ 2 ∧
      ((R / Real.cos φ) / R) ^ 2 = (1 / Real.cos φ) ^ 2 := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  refine ⟨?_, ?_⟩
  · congr 1
    field_simp [hR, hcos]
  · congr 1
    field_simp [hR, hcos]

/-- Longitude function $\lambda(\varphi) = \lambda_0 + \tan\beta \cdot \mathrm{gd}^{-1}(\varphi)$
of a spherical loxodrome (rhumb line) with initial equatorial longitude $\lambda_0$ and constant
compass bearing $\beta$. -/
def loxodromeLongitude (lam₀ β φ : ℝ) : ℝ :=
  lam₀ + Real.tan β * Real.invGudermannian φ

/-- A loxodrome satisfies the constant-bearing differential equation
$\frac{\mathrm{d}\lambda}{\mathrm{d}\varphi} = \frac{\tan\beta}{\cos\varphi}$ on
$(-\pi / 2, \pi / 2)$. -/
theorem hasDerivAt_loxodromeLongitude (lam₀ β : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (loxodromeLongitude lam₀ β) (Real.tan β / Real.cos φ) φ := by
  have h1 : HasDerivAt (fun t ↦ lam₀ + Real.tan β * Real.invGudermannian t)
      (Real.tan β * (Real.cos φ)⁻¹) φ :=
    ((Real.hasDerivAt_invGudermannian hφ).const_mul (Real.tan β)).const_add lam₀
  rwa [← div_eq_mul_inv] at h1

/-- Straightening of loxodromes under the Mercator projection: for any radius $R$, initial
longitude $\lambda_0$, and compass bearing $\beta$, the Mercator image of the loxodrome lies on
the straight line $x - R\lambda_0 = (\tan\beta) y$. -/
theorem mercatorProj_loxodrome_collinear (R lam₀ β φ : ℝ) :
    mercatorProj R (loxodromeLongitude lam₀ β φ) φ 0 - R * lam₀ =
      Real.tan β * mercatorProj R (loxodromeLongitude lam₀ β φ) φ 1 := by
  simp only [mercatorProj_apply_zero, mercatorProj_apply_one, loxodromeLongitude, mercatorY]
  ring

/-! ### Trigonometric-hyperbolic and inverse-hyperbolic-cosine identities -/

/-- Equation `\eqref{eq:tan_sinh}`: $\tan \varphi = \sinh \psi$ for $\psi = \psi(\varphi)$. -/
theorem tan_eq_sinh_mercatorY_unit (φ : ℝ) :
    Real.tan φ = Real.sinh (mercatorY 1 φ) := by
  simp only [mercatorY, one_mul]
  exact (Real.sinh_invGudermannian φ).symm

/-- Equation `\eqref{eq:sec_cosh}`: $(\cos \varphi)^{-1} = \cosh \psi$ on $(-\pi / 2, \pi / 2)$. -/
theorem inv_cos_eq_cosh_mercatorY_unit {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    1 / Real.cos φ = Real.cosh (mercatorY 1 φ) := by
  simp only [mercatorY, one_mul, one_div]
  exact (Real.cosh_invGudermannian hφ).symm

/-- First equality of `\eqref{eq:tan_phi_2}` on $(-\pi / 2, \pi / 2)$:
$\tan\bigl(\frac{\varphi + \pi / 2}{2}\bigr) = \frac{1 + \sin \varphi}{\cos \varphi}$. -/
theorem tan_half_add_pi_div_two_eq_one_add_sin_div_cos {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.tan ((φ + Real.pi / 2) / 2) = (1 + Real.sin φ) / Real.cos φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hcos_ne : Real.cos φ ≠ 0 := hcos_pos.ne'
  have harg : (φ + Real.pi / 2) / 2 = φ / 2 + Real.pi / 4 := by ring
  have hpos_tan : 0 < Real.tan (φ / 2 + Real.pi / 4) := by
    have hu1 : 0 < Real.sin (φ / 2 + Real.pi / 4) :=
      Real.sin_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hu2 : 0 < Real.cos (φ / 2 + Real.pi / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hu1 hu2
  rw [harg, ← Real.exp_log hpos_tan, ← Real.invGudermannian_eq_log_tan hφ,
    Real.invGudermannian_def, Real.exp_arsinh, Real.tan_eq_sin_div_cos]
  have hsq : √(1 + (Real.sin φ / Real.cos φ) ^ 2) = (Real.cos φ)⁻¹ := by
    have hid : 1 + (Real.sin φ / Real.cos φ) ^ 2 = (Real.cos φ)⁻¹ ^ 2 := by
      field_simp [hcos_ne]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [hid, Real.sqrt_sq (inv_nonneg.mpr hcos_pos.le)]
  rw [hsq]
  field_simp [hcos_ne]
  ring

/-- Second equality of `\eqref{eq:tan_phi_2}` on $[0, \pi / 2)$:
$\tan\bigl(\frac{\varphi + \pi / 2}{2}\bigr) = \frac{1}{\cos \varphi} +
\sqrt{\frac{1}{\cos^2 \varphi} - 1}$. -/
theorem tan_half_add_pi_div_two_eq_sec_add_sqrt {φ : ℝ} (hφ : φ ∈ Ico 0 (Real.pi / 2)) :
    Real.tan ((φ + Real.pi / 2) / 2) =
      1 / Real.cos φ + √(1 / Real.cos φ ^ 2 - 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ_ioo : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hφ.1], hφ.2⟩
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ_ioo
  have hcos_ne : Real.cos φ ≠ 0 := hcos_pos.ne'
  have hsin_nonneg : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
  rw [tan_half_add_pi_div_two_eq_one_add_sin_div_cos hφ_ioo]
  have hsqrt : √(1 / Real.cos φ ^ 2 - 1) = Real.sin φ / Real.cos φ := by
    have hid : 1 / Real.cos φ ^ 2 - 1 = (Real.sin φ / Real.cos φ) ^ 2 := by
      field_simp [hcos_ne]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [hid, Real.sqrt_sq (div_nonneg hsin_nonneg hcos_pos.le)]
  rw [hsqrt]
  ring

/-- Equation `\eqref{eq:psi_ln_arcosh}` on $[0, \pi / 2)$:
$\ln\bigl(\tan\bigl(\frac{\varphi}{2} + \frac{\pi}{4}\bigr)\bigr) =
\mathrm{arcosh}\bigl(\frac{1}{\cos \varphi}\bigr)$. -/
theorem mercatorY_unit_eq_arcosh_inv_cos {φ : ℝ} (hφ : φ ∈ Ico 0 (Real.pi / 2)) :
    Real.log (Real.tan (φ / 2 + Real.pi / 4)) = Real.arcosh (1 / Real.cos φ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ_ioo : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hφ.1], hφ.2⟩
  rw [← Real.invGudermannian_eq_log_tan hφ_ioo, Real.invGudermannian_eq_arcosh_inv_cos hφ,
    one_div]

/-! ### Geometric constructions on the unit circle and unit hyperbola -/

/-- Origin $O = (0, 0)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def originPt : EuclideanSpace ℝ (Fin 2) :=
  0

/-- Equatorial base point $A = (1, 0)$ where the vertical line $x = 1$, unit circle, unit
hyperbola, and unit catenary meet. -/
def equatorPt : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 0]

/-- Point $N = (\cos\varphi, \sin\varphi)$ on the unit circle at latitude $\varphi$. -/
def circlePt (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ, Real.sin φ]

/-- Central cylindrical projection point $B = (1, \tan\varphi)$ on the vertical tangent line
$x = 1$. -/
def centralProjPt (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, Real.tan φ]

/-- Mercator projection point $Q = (1, \psi(\varphi))$ on the vertical tangent line $x = 1$. -/
def mercatorPt (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, mercatorY 1 φ]

/-- Point $M = (\cosh\psi, \sinh\psi)$ on the right branch of the unit hyperbola $x^2 - y^2 = 1$. -/
def hyperbolaPt (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cosh ψ, Real.sinh ψ]

/-- Foot $P = (\cosh\psi, 0)$ of the perpendicular from $M$ to the horizontal axis. -/
def hyperbolaFootPt (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cosh ψ, 0]

/-- First coordinate of `equatorPt`. -/
@[simp, grind =]
theorem equatorPt_apply_zero : equatorPt 0 = 1 :=
  rfl

/-- Second coordinate of `equatorPt`. -/
@[simp, grind =]
theorem equatorPt_apply_one : equatorPt 1 = 0 :=
  rfl

/-- First coordinate of `hyperbolaPt`. -/
@[simp, grind =]
theorem hyperbolaPt_apply_zero (ψ : ℝ) : hyperbolaPt ψ 0 = Real.cosh ψ :=
  rfl

/-- Second coordinate of `hyperbolaPt`. -/
@[simp, grind =]
theorem hyperbolaPt_apply_one (ψ : ℝ) : hyperbolaPt ψ 1 = Real.sinh ψ :=
  rfl

/-- The point $N = (\cos\varphi, \sin\varphi)$ lies on the unit circle:
$\mathrm{dist}(N, O) = 1$. -/
theorem dist_circlePt_origin (φ : ℝ) : dist (circlePt φ) originPt = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [circlePt, originPt, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sub_zero, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The point $M = (\cosh\psi, \sinh\psi)$ lies on the unit hyperbola $x^2 - y^2 = 1$. -/
theorem hyperbolaPt_on_unit_hyperbola (ψ : ℝ) :
    hyperbolaPt ψ 0 ^ 2 - hyperbolaPt ψ 1 ^ 2 = 1 := by
  simp only [hyperbolaPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact Real.cosh_sq_sub_sinh_sq ψ

/-- Central radial projection from $O$ maps $N = (\cos\varphi, \sin\varphi)$ onto
$B = (1, \tan\varphi)$ for $\varphi \in (-\pi / 2, \pi / 2)$. -/
theorem centralProjPt_eq_smul_circlePt {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    centralProjPt φ = (1 / Real.cos φ) • circlePt φ := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  ext i
  fin_cases i
  · simp [centralProjPt, circlePt, hcos]
  · simp [centralProjPt, circlePt, Real.tan_eq_sin_div_cos, div_eq_inv_mul]

/-- For positive northern latitudes $\varphi \in (0, \pi / 2)$, the Mercator point $Q = (1, \psi)$
lies strictly below $B = (1, \tan\varphi)$ and strictly above $(1, \varphi)$:
$\varphi < \psi(\varphi) < \tan\varphi$. -/
theorem mercatorPt_strict_between {φ : ℝ} (hφ : φ ∈ Ioo 0 (Real.pi / 2)) :
    φ < mercatorPt φ 1 ∧ mercatorPt φ 1 < centralProjPt φ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hφ_ioo : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hφ.1], hφ.2⟩
  simp only [mercatorPt, centralProjPt, mercatorY, one_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine ⟨?_, ?_⟩
  · have hmono : StrictMonoOn (fun t ↦ Real.invGudermannian t - t) (Icc 0 φ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 φ) ?_ ?_
      · intro t ht
        have ht_ioo : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [ht.1, hφ.1], lt_of_le_of_lt ht.2 hφ.2⟩
        exact ((Real.hasDerivAt_invGudermannian ht_ioo).continuousAt.sub
          continuousAt_id).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_ioo : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [ht.1], lt_trans ht.2 hφ.2⟩
        have h1 : HasDerivAt (fun u ↦ Real.invGudermannian u - u) ((Real.cos t)⁻¹ - 1) t :=
          (Real.hasDerivAt_invGudermannian ht_ioo).sub (hasDerivAt_id t)
        rw [h1.deriv]
        have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht_ioo
        have hsin_pos : 0 < Real.sin t :=
          Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, hφ.2]⟩
        have hcos_lt : Real.cos t < 1 := by
          nlinarith [Real.sin_sq_add_cos_sq t]
        rw [sub_pos, one_lt_inv₀ hcos_pos]
        exact hcos_lt
    have hgt := hmono ⟨le_refl 0, hφ.1.le⟩ ⟨hφ.1.le, le_refl φ⟩ hφ.1
    simp only [Real.invGudermannian_zero, sub_zero, sub_pos] at hgt
    exact hgt
  · rw [← Real.sinh_invGudermannian φ]
    have hpos : 0 < Real.invGudermannian φ := by
      have h0 : Real.invGudermannian 0 < Real.invGudermannian φ :=
        Real.strictMonoOn_invGudermannian ⟨by linarith, by linarith⟩ hφ_ioo hφ.1
      simpa using h0
    have hmono_sinh : StrictMonoOn (fun u ↦ Real.sinh u - u) (Icc 0 (Real.invGudermannian φ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.invGudermannian φ)) ?_ ?_
      · intro u _
        exact ((Real.hasDerivAt_sinh u).continuousAt.sub continuousAt_id).continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hd : HasDerivAt (fun w ↦ Real.sinh w - w) (Real.cosh u - 1) u :=
          (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
        rw [hd.deriv, sub_pos]
        have he1 := Real.add_one_lt_exp hu.1.ne'
        have he2 := Real.add_one_lt_exp (neg_ne_zero.mpr hu.1.ne')
        rw [Real.cosh_eq]
        linarith
    have hgt := hmono_sinh ⟨le_refl 0, hpos.le⟩ ⟨hpos.le, le_refl _⟩ hpos
    simpa using hgt

/-- Geometric length identity `\eqref{eq:tan_sinh}`: $|AB| = |MP|$ for $\psi = \psi(\varphi)$. -/
theorem dist_equatorPt_centralProjPt_eq_dist_hyperbola (φ : ℝ) :
    dist equatorPt (centralProjPt φ) =
      dist (hyperbolaPt (mercatorY 1 φ)) (hyperbolaFootPt (mercatorY 1 φ)) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [equatorPt, centralProjPt, hyperbolaPt, hyperbolaFootPt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq, sub_self, sub_zero, zero_sub,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_abs]
  rw [tan_eq_sinh_mercatorY_unit φ]
  ring_nf

/-- Geometric length identity `\eqref{eq:sec_cosh}`: $|OB| = |OP|$ on $(-\pi / 2, \pi / 2)$ for
$\psi = \psi(\varphi)$. -/
theorem dist_originPt_centralProjPt_eq_dist_hyperbolaFoot {φ : ℝ}
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    dist originPt (centralProjPt φ) = dist originPt (hyperbolaFootPt (mercatorY 1 φ)) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [originPt, centralProjPt, hyperbolaFootPt, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq, zero_sub, sq_abs]
  have hsec : 1 ^ 2 + Real.tan φ ^ 2 = Real.cosh (mercatorY 1 φ) ^ 2 := by
    rw [← inv_cos_eq_cosh_mercatorY_unit hφ, Real.tan_eq_sin_div_cos]
    have hcos_ne : Real.cos φ ≠ 0 := hcos.ne'
    field_simp [hcos_ne]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  congr 1
  linarith

end Papers.arxiv_2401_12991
