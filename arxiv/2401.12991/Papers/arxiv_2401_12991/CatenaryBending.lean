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

public import Papers.arxiv_2401_12991.Projections

/-!
# Catenary Arc Length, Isometric Bending Equivalence, and Bending Parameters

This module formalizes the catenary arc-length computation, the isometric bending equivalence
between the central cylindrical and Mercator projections, the straightening of loxodromes under
catenary bending, and the exact physical bending parameters from Section 2 (including
Subsection 2.1) and Section 3 of Mikhail A. Akhukov, Vasiliy A. Es'kin, and Mikhail E.
Smorkalov, *Catenary and Mercator projection* (`arXiv:2401.12991v1`).

## Main declarations

* `Papers.arxiv_2401_12991.catenaryCurve`,
  `Papers.arxiv_2401_12991.unitCatenaryArcLength`,
  `Papers.arxiv_2401_12991.catenaryArcLength`: planar catenary profile
  $t \mapsto (R\cosh(t/R), t)$ and its arc length from the vertex $(R, 0)$.
* `Papers.arxiv_2401_12991.catenary_vertex_touches_hyperbola`: the vertex $(1, 0)$ of the unit
  catenary $x = \cosh t$ coincides with the vertex of the unit hyperbola $x^2 - y^2 = 1$.
* `Papers.arxiv_2401_12991.unitCatenaryArcLength_eq_integral_sqrt_one_add_sinh_sq`,
  `Papers.arxiv_2401_12991.unitCatenaryArcLength_eq_integral_cosh`,
  `Papers.arxiv_2401_12991.unitCatenaryArcLength_eq_sinh`: step-by-step evaluation
  $$L_{\mathrm{catenary}}(\psi) = \int_0^\psi \sqrt{1 + (\cosh' t)^2}\,\mathrm{d}t
    = \int_0^\psi \sqrt{1 + \sinh^2 t}\,\mathrm{d}t
    = \int_0^\psi \cosh t\,\mathrm{d}t = \sinh \psi.$$
* `Papers.arxiv_2401_12991.catenary_arcLength_eq_centralCylindrical_height`,
  `Papers.arxiv_2401_12991.catenaryArcLength_eq_centralCylindricalY`: equality of the catenary
  arc length up to Mercator height $\psi(\varphi)$ and the central cylindrical vertical height
  $L = \tan \varphi$ (and $R \tan \varphi$ on a sphere of radius $R > 0$).
* `Papers.arxiv_2401_12991.catenaryBentSheet`,
  `Papers.arxiv_2401_12991.orthoProjXZ`,
  `Papers.arxiv_2401_12991.catenaryBentSheet_meridian_isometric`,
  `Papers.arxiv_2401_12991.orthoProjXZ_catenaryBentSheet_eq_mercatorProj`,
  `Papers.arxiv_2401_12991.loxodrome_orthoProj_catenaryBentSheet_collinear`: isometric bending
  (unit meridional speed) of a central cylindrical map into a catenary surface in
  `EuclideanSpace ℝ (Fin 3)` whose orthogonal projection onto the edge plane yields the Mercator
  projection and straightens loxodromes.
* `Papers.arxiv_2401_12991.unitSphereEdgeDistance`,
  `Papers.arxiv_2401_12991.sphereRadiusOfMapHeight`,
  `Papers.arxiv_2401_12991.bendingEdgeDistance`,
  `Papers.arxiv_2401_12991.sphereRadiusOfMapHeight_pos`,
  `Papers.arxiv_2401_12991.centralCylindrical_span_eq_mapHeight`,
  `Papers.arxiv_2401_12991.bendingEdgeDistance_eq_radius_mul_unitSphere`,
  `Papers.arxiv_2401_12991.mercator_span_eq_bendingEdgeDistance`,
  `Papers.arxiv_2401_12991.catenary_totalArcLength_eq_mapHeight`: exact sphere radius
  $R = \frac{H}{2\tan\alpha}$, planar edge separation
  $D = \frac{H}{\tan\alpha}\,\mathrm{arsinh}(\tan\alpha)$, and conservation of total map height $H$
  under catenary bending.

## Source correspondence

* `article.tex` (`arXiv:2401.12991v1`):
  - Abstract &  (lines 76–90, 213–233, 249–254): `catenaryCurve`,
    `catenary_vertex_touches_hyperbola`, `catenary_arcLength_eq_centralCylindrical_height`,
    `catenaryArcLength_eq_centralCylindricalY`, `catenaryBentSheet`, `orthoProjXZ`,
    `catenaryBentSheet_meridian_isometric`, `orthoProjXZ_catenaryBentSheet_eq_mercatorProj`.
  -  (lines 235–248): `unitCatenaryArcLength`,
    `unitCatenaryArcLength_eq_integral_sqrt_one_add_sinh_sq`,
    `unitCatenaryArcLength_eq_integral_cosh`, `unitCatenaryArcLength_eq_sinh`.
  - Subsection 2.1, ,  (lines 263–291): `unitSphereEdgeDistance`,
    `sphereRadiusOfMapHeight`, `bendingEdgeDistance`, `sphereRadiusOfMapHeight_pos`,
    `centralCylindrical_span_eq_mapHeight`, `bendingEdgeDistance_eq_radius_mul_unitSphere`,
    `mercator_span_eq_bendingEdgeDistance`, `catenary_totalArcLength_eq_mapHeight`.
  - Section 3 Conclusion (lines 294–311): `loxodrome_orthoProj_catenaryBentSheet_collinear`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2401_12991

/-! ### Catenary curve and arc-length calculation `\eqref{eq:L_catenary_psi}` -/

/-- Horizontally oriented catenary curve $t \mapsto (R \cosh(t / R), t)$ in
`EuclideanSpace ℝ (Fin 2)` with scale parameter $R$. -/
def catenaryCurve (R t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cosh (t / R), t]

/-- Signed arc length
$L_{\mathrm{catenary}}(\psi) = \int_0^\psi \sqrt{1 + (\cosh' t)^2}\,\mathrm{d}t$
along the unit catenary $x = \cosh t$ from its vertex $(1, 0)$ to $(\cosh\psi, \psi)$. -/
def unitCatenaryArcLength (ψ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ψ, √(1 + deriv Real.cosh t ^ 2)

/-- Signed arc length along the scaled catenary $t \mapsto (R\cosh(t/R), t)$ from its vertex
$(R, 0)$ to $(R\cosh(y/R), y)$. -/
def catenaryArcLength (R y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, √(1 + deriv (fun u ↦ R * Real.cosh (u / R)) t ^ 2)

private lemma deriv_scaled_cosh {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    deriv (fun u ↦ R * Real.cosh (u / R)) t = Real.sinh (t / R) := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / R) (1 / R) t := (hasDerivAt_id' t).div_const R
  have hd2 : HasDerivAt (Real.cosh ∘ fun u : ℝ ↦ u / R) (Real.sinh (t / R) * (1 / R)) t :=
    (Real.hasDerivAt_cosh (t / R)).comp t hd1
  have hd3 : HasDerivAt (fun u : ℝ ↦ R * Real.cosh (u / R))
      (R * (Real.sinh (t / R) * (1 / R))) t := hd2.const_mul R
  have hsimp : R * (Real.sinh (t / R) * (1 / R)) = Real.sinh (t / R) := by
    field_simp [hR]
  rw [hsimp] at hd3
  exact hd3.deriv

private lemma hasDerivAt_scaled_sinh {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ R * Real.sinh (u / R)) (Real.cosh (t / R)) t := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / R) (1 / R) t := (hasDerivAt_id' t).div_const R
  have hd2 : HasDerivAt (Real.sinh ∘ fun u : ℝ ↦ u / R) (Real.cosh (t / R) * (1 / R)) t :=
    (Real.hasDerivAt_sinh (t / R)).comp t hd1
  have hd3 : HasDerivAt (fun u : ℝ ↦ R * Real.sinh (u / R))
      (R * (Real.cosh (t / R) * (1 / R))) t := hd2.const_mul R
  have hsimp : R * (Real.cosh (t / R) * (1 / R)) = Real.cosh (t / R) := by
    field_simp [hR]
  rwa [hsimp] at hd3

/-- At $t = 0$, the unit catenary $x = \cosh t$ touches the vertex $A = (1, 0)$ of the unit
hyperbola $x^2 - y^2 = 1$. -/
theorem catenary_vertex_touches_hyperbola :
    catenaryCurve 1 0 = equatorPt ∧ hyperbolaPt 0 = equatorPt := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [catenaryCurve]
  · ext i
    fin_cases i <;> simp

/-- First step of `\eqref{eq:L_catenary_psi}`: substituting $\frac{\mathrm{d}\cosh t}{\mathrm{d}t}
= \sinh t$ gives $L_{\mathrm{catenary}}(\psi) = \int_0^\psi \sqrt{1 + \sinh^2 t}\,\mathrm{d}t$. -/
theorem unitCatenaryArcLength_eq_integral_sqrt_one_add_sinh_sq (ψ : ℝ) :
    unitCatenaryArcLength ψ = ∫ t in (0 : ℝ)..ψ, √(1 + Real.sinh t ^ 2) := by
  simp only [unitCatenaryArcLength, Real.deriv_cosh]

/-- Second step of `\eqref{eq:L_catenary_psi}`: using $1 + \sinh^2 t = \cosh^2 t$ and $\cosh t > 0$
gives $L_{\mathrm{catenary}}(\psi) = \int_0^\psi \cosh t\,\mathrm{d}t$. -/
theorem unitCatenaryArcLength_eq_integral_cosh (ψ : ℝ) :
    unitCatenaryArcLength ψ = ∫ t in (0 : ℝ)..ψ, Real.cosh t := by
  rw [unitCatenaryArcLength_eq_integral_sqrt_one_add_sinh_sq]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 by nlinarith [Real.cosh_sq_sub_sinh_sq t],
    Real.sqrt_sq (Real.cosh_pos t).le]

/-- Final step of `\eqref{eq:L_catenary_psi}`: $L_{\mathrm{catenary}}(\psi) = \sinh \psi$. -/
theorem unitCatenaryArcLength_eq_sinh (ψ : ℝ) :
    unitCatenaryArcLength ψ = Real.sinh ψ := by
  rw [unitCatenaryArcLength_eq_integral_cosh]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ Real.hasDerivAt_sinh t) (Real.continuous_cosh.intervalIntegrable 0 ψ)
  simpa using hint

/-- Arc length of the scaled catenary $t \mapsto (R\cosh(t/R), t)$ for $R > 0$:
`catenaryArcLength R y = R * Real.sinh (y / R)`. -/
theorem catenaryArcLength_eq_mul_sinh {R : ℝ} (hR : 0 < R) (y : ℝ) :
    catenaryArcLength R y = R * Real.sinh (y / R) := by
  have hR_ne : R ≠ 0 := hR.ne'
  simp only [catenaryArcLength, deriv_scaled_cosh hR_ne]
  have hcongr : (∫ t in (0 : ℝ)..y, √(1 + Real.sinh (t / R) ^ 2)) =
      ∫ t in (0 : ℝ)..y, Real.cosh (t / R) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 + Real.sinh (t / R) ^ 2 = Real.cosh (t / R) ^ 2 by
      nlinarith [Real.cosh_sq_sub_sinh_sq (t / R)], Real.sqrt_sq (Real.cosh_pos _).le]
  rw [hcongr]
  have hcont : Continuous (fun t : ℝ ↦ Real.cosh (t / R)) :=
    Real.continuous_cosh.comp (continuous_id.div_const R)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_scaled_sinh hR_ne t) (hcont.intervalIntegrable 0 y)
  simpa using hint

/-! ### Central-cylindrical-to-Mercator catenary bending equivalence -/

/-- Main equality of Section 2 (Figure `\ref{fig:catenary}`): on the unit sphere, the catenary arc
length up to the Mercator coordinate $\psi = \psi(\varphi)$ equals the vertical coordinate
$L = \tan\varphi$ of the central cylindrical projection. -/
theorem catenary_arcLength_eq_centralCylindrical_height (φ : ℝ) :
    unitCatenaryArcLength (mercatorY 1 φ) = Real.tan φ := by
  rw [unitCatenaryArcLength_eq_sinh, ← tan_eq_sinh_mercatorY_unit]

/-- Scaled equality on a sphere of radius $R > 0$: the catenary arc length up to Mercator height
$\psi_R(\varphi) = R\,\mathrm{gd}^{-1}(\varphi)$ equals the central cylindrical height
$R \tan \varphi$. -/
theorem catenaryArcLength_eq_centralCylindricalY {R : ℝ} (hR : 0 < R) (φ : ℝ) :
    catenaryArcLength R (mercatorY R φ) = centralCylindricalY R φ := by
  have hR_ne : R ≠ 0 := hR.ne'
  rw [catenaryArcLength_eq_mul_sinh hR, mercatorY_def, centralCylindricalY_def,
    mul_div_cancel_left₀ _ hR_ne, Real.sinh_invGudermannian]

/-- Embedding of the central cylindrical map $(\lambda, \varphi)$ bent into the horizontal catenary
cylinder in `EuclideanSpace ℝ (Fin 3)` with scale radius $R$:
$(x, y_{\mathrm{sag}}, z) =
(R\lambda, R\cosh(\mathrm{gd}^{-1}(\varphi)), R\,\mathrm{gd}^{-1}(\varphi))$. -/
def catenaryBentSheet (R lam φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R * lam, R * Real.cosh (mercatorY R φ / R), mercatorY R φ]

/-- Orthogonal projection $(x, y_{\mathrm{sag}}, z) \mapsto (x, z)$ from `EuclideanSpace ℝ (Fin 3)`
onto the edge plane `EuclideanSpace ℝ (Fin 2)`. -/
def orthoProjXZ (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0, p 2]

/-- Meridional tangent vector along the catenary bent sheet parameterized by flat central
cylindrical arc-length coordinate $s = R \tan\varphi$. -/
def catenaryMeridianTangent (R s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, Real.tanh (Real.arsinh (s / R)), (Real.cosh (Real.arsinh (s / R)))⁻¹]

/-- Isometric bending property: when parameterized by the flat central cylindrical vertical
coordinate $s = R\tan\varphi$ (so $\varphi = \arctan(s/R)$), the meridional velocity vector of
`catenaryBentSheet` has Euclidean norm $1$ everywhere ($R > 0$). -/
theorem catenaryBentSheet_meridian_isometric {R : ℝ} (hR : 0 < R) (lam s : ℝ) :
    HasDerivAt (fun u ↦ catenaryBentSheet R lam (Real.arctan (u / R)))
      (catenaryMeridianTangent R s) s ∧ ‖catenaryMeridianTangent R s‖ = 1 := by
  have hR_ne : R ≠ 0 := hR.ne'
  have hsimp_fun : (fun u ↦ catenaryBentSheet R lam (Real.arctan (u / R))) =
      fun u ↦ !₂[R * lam, R * Real.cosh (Real.arsinh (u / R)), R * Real.arsinh (u / R)] := by
    ext u i
    fin_cases i
    · simp [catenaryBentSheet]
    · simp [catenaryBentSheet, mercatorY_def, Real.invGudermannian_def, Real.tan_arctan,
        mul_div_cancel_left₀ _ hR_ne]
    · simp [catenaryBentSheet, mercatorY_def, Real.invGudermannian_def, Real.tan_arctan]
  refine ⟨?_, ?_⟩
  · rw [hsimp_fun]
    have h0 : HasDerivAt (fun _ : ℝ ↦ R * lam) 0 s := hasDerivAt_const s (R * lam)
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / R) (1 / R) s := (hasDerivAt_id' s).div_const R
    have harg : HasDerivAt (fun u : ℝ ↦ Real.arsinh (u / R))
        ((√(1 + (s / R) ^ 2))⁻¹ * (1 / R)) s := by
      simpa [smul_eq_mul] using hdiv.arsinh
    have hcosh_arg : HasDerivAt (Real.cosh ∘ fun u : ℝ ↦ Real.arsinh (u / R))
        (Real.sinh (Real.arsinh (s / R)) * ((√(1 + (s / R) ^ 2))⁻¹ * (1 / R))) s :=
      (Real.hasDerivAt_cosh (Real.arsinh (s / R))).comp s harg
    have h1_raw : HasDerivAt (fun u : ℝ ↦ R * Real.cosh (Real.arsinh (u / R)))
        (R * (Real.sinh (Real.arsinh (s / R)) * ((√(1 + (s / R) ^ 2))⁻¹ * (1 / R)))) s :=
      hcosh_arg.const_mul R
    have hsqrt_eq : √(1 + (s / R) ^ 2) = Real.cosh (Real.arsinh (s / R)) :=
      (Real.cosh_arsinh (s / R)).symm
    have h1_val : R * (Real.sinh (Real.arsinh (s / R)) * ((√(1 + (s / R) ^ 2))⁻¹ * (1 / R))) =
        Real.tanh (Real.arsinh (s / R)) := by
      rw [hsqrt_eq, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
      field_simp [hR_ne]
    have h2_raw : HasDerivAt (fun u : ℝ ↦ R * Real.arsinh (u / R))
        (R * ((√(1 + (s / R) ^ 2))⁻¹ * (1 / R))) s := harg.const_mul R
    have h2_val : R * ((√(1 + (s / R) ^ 2))⁻¹ * (1 / R)) =
        (Real.cosh (Real.arsinh (s / R)))⁻¹ := by
      rw [hsqrt_eq]
      field_simp [hR_ne]
    rw [h1_val] at h1_raw
    rw [h2_val] at h2_raw
    have hd0 := h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hd1 := h1_raw.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    have hd2 := h2_raw.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hd_sum : HasDerivAt
        (fun u : ℝ ↦ (R * lam) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ((R * Real.cosh (Real.arsinh (u / R))) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (R * Real.arsinh (u / R)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        ((0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (Real.tanh (Real.arsinh (s / R)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (Real.cosh (Real.arsinh (s / R)))⁻¹ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) s :=
      hd0.add (hd1.add hd2)
    have hfun_eq :
        (fun u : ℝ ↦ (R * lam) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ((R * Real.cosh (Real.arsinh (u / R))) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (R * Real.arsinh (u / R)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        fun u ↦ !₂[R * lam, R * Real.cosh (Real.arsinh (u / R)), R * Real.arsinh (u / R)] := by
      ext u i
      fin_cases i <;> simp
    have hvec_eq :
        (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (Real.tanh (Real.arsinh (s / R)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            (Real.cosh (Real.arsinh (s / R)))⁻¹ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        catenaryMeridianTangent R s := by
      ext i
      fin_cases i <;> simp [catenaryMeridianTangent]
    rw [hfun_eq, hvec_eq] at hd_sum
    exact hd_sum
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [catenaryMeridianTangent, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    set w : ℝ := Real.arsinh (s / R)
    have hcosh_ne : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
    have hid : Real.tanh w ^ 2 + (Real.cosh w)⁻¹ ^ 2 = 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_ne]
      nlinarith [Real.cosh_sq_sub_sinh_sq w]
    rw [hid, Real.sqrt_one]

/-- Main geometric theorem of the paper: orthogonally projecting the central cylindrical map after
bending it into the catenary profile yields the exact Mercator projection. -/
theorem orthoProjXZ_catenaryBentSheet_eq_mercatorProj (R lam φ : ℝ) :
    orthoProjXZ (catenaryBentSheet R lam φ) = mercatorProj R lam φ := by
  ext i
  fin_cases i
  · simp [orthoProjXZ, catenaryBentSheet]
  · simp [orthoProjXZ, catenaryBentSheet]

/-- Loxodrome straightening under physical catenary bending (Section 2.1 & Conclusion): a loxodrome
of initial longitude $\lambda_0$ and constant compass bearing $\beta$ drawn on the central
cylindrical sheet projects onto the straight line $x - R\lambda_0 = (\tan\beta) z$ once the sheet
hangs in a catenary profile. -/
theorem loxodrome_orthoProj_catenaryBentSheet_collinear (R lam₀ β φ : ℝ) :
    orthoProjXZ (catenaryBentSheet R (loxodromeLongitude lam₀ β φ) φ) 0 - R * lam₀ =
      Real.tan β * orthoProjXZ (catenaryBentSheet R (loxodromeLongitude lam₀ β φ) φ) 1 := by
  rw [orthoProjXZ_catenaryBentSheet_eq_mercatorProj]
  exact mercatorProj_loxodrome_collinear R lam₀ β φ

/-! ### Bending parameters in Subsection 2.1 `\eqref{eq:R}` and `\eqref{eq:D}` -/

/-- Planar separation $D_{\mathrm{unit\,sphere}} = 2\,\mathrm{arsinh}(\tan\alpha)$ between the
north and south edges of a symmetric unit-sphere map spanning latitudes $[-\alpha, \alpha]$. -/
def unitSphereEdgeDistance (α : ℝ) : ℝ :=
  2 * Real.arsinh (Real.tan α)

/-- Sphere radius $R = \frac{H}{2\tan\alpha}$ `\eqref{eq:R}` determined by the physical height $H$
of a symmetric central cylindrical map spanning latitudes $[-\alpha, \alpha]$. -/
def sphereRadiusOfMapHeight (H α : ℝ) : ℝ :=
  H / (2 * Real.tan α)

/-- Exact planar separation $D = \frac{H}{\tan\alpha}\,\mathrm{arsinh}(\tan\alpha)$
`\eqref{eq:D}` between the parallel north and south edges of a central cylindrical map of height
$H$ and bounding latitude $\alpha$ required to form the catenary profile producing the Mercator
projection. -/
def bendingEdgeDistance (H α : ℝ) : ℝ :=
  (H / Real.tan α) * Real.arsinh (Real.tan α)

/-- For $0 < H$ and $0 < \alpha < \pi / 2$, the inferred sphere radius
$R = \frac{H}{2\tan\alpha}$ is strictly positive. -/
theorem sphereRadiusOfMapHeight_pos {H α : ℝ} (hH : 0 < H) (hα0 : 0 < α)
    (hα1 : α < Real.pi / 2) :
    0 < sphereRadiusOfMapHeight H α := by
  have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1
  exact div_pos hH (mul_pos two_pos htan)

/-- Verification of `\eqref{eq:R}`: with $R = \frac{H}{2\tan\alpha}$, the central cylindrical
vertical span between latitudes $-\alpha$ and $+\alpha$ equals the physical map height $H$. -/
theorem centralCylindrical_span_eq_mapHeight {H α : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi / 2) :
    centralCylindricalY (sphereRadiusOfMapHeight H α) α -
      centralCylindricalY (sphereRadiusOfMapHeight H α) (-α) = H := by
  have htan_ne : Real.tan α ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1).ne'
  rw [centralCylindricalY_def, centralCylindricalY_def]
  simp only [sphereRadiusOfMapHeight, Real.tan_neg]
  field_simp [htan_ne]
  ring

/-- Rescaling identity `\eqref{eq:D}`: $D = R \cdot D_{\mathrm{unit\,sphere}}$. -/
theorem bendingEdgeDistance_eq_radius_mul_unitSphere (H α : ℝ) :
    bendingEdgeDistance H α = sphereRadiusOfMapHeight H α * unitSphereEdgeDistance α := by
  simp only [bendingEdgeDistance, sphereRadiusOfMapHeight, unitSphereEdgeDistance]
  ring

/-- With $R = \frac{H}{2\tan\alpha}$, the Mercator vertical span between latitudes $-\alpha$ and
$+\alpha$ equals the edge separation $D$. -/
theorem mercator_span_eq_bendingEdgeDistance (H α : ℝ) :
    mercatorY (sphereRadiusOfMapHeight H α) α -
      mercatorY (sphereRadiusOfMapHeight H α) (-α) = bendingEdgeDistance H α := by
  rw [mercatorY_def, mercatorY_def]
  simp only [sphereRadiusOfMapHeight, bendingEdgeDistance, Real.invGudermannian_neg]
  rw [Real.invGudermannian_def]
  ring

/-- Total arc length of the catenary profile of radius $R = \frac{H}{2\tan\alpha}$ between its
north and south edges $t = \pm D / 2$ equals the physical map height $H$ ($0 < H$,
$0 < \alpha < \pi / 2$). -/
theorem catenary_totalArcLength_eq_mapHeight {H α : ℝ} (hH : 0 < H) (hα0 : 0 < α)
    (hα1 : α < Real.pi / 2) :
    (∫ t in (-(bendingEdgeDistance H α / 2))..(bendingEdgeDistance H α / 2),
      √(1 + deriv (fun u ↦ sphereRadiusOfMapHeight H α *
        Real.cosh (u / sphereRadiusOfMapHeight H α)) t ^ 2)) = H := by
  set R : ℝ := sphereRadiusOfMapHeight H α
  set D : ℝ := bendingEdgeDistance H α
  have hR : 0 < R := sphereRadiusOfMapHeight_pos hH hα0 hα1
  have hR_ne : R ≠ 0 := hR.ne'
  have htan_ne : Real.tan α ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1).ne'
  have heq : (fun t ↦ √(1 + deriv (fun u ↦ R * Real.cosh (u / R)) t ^ 2)) =
      fun t ↦ Real.cosh (t / R) := by
    ext t
    rw [deriv_scaled_cosh hR_ne t,
      show 1 + Real.sinh (t / R) ^ 2 = Real.cosh (t / R) ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq (t / R)],
      Real.sqrt_sq (Real.cosh_pos _).le]
  rw [heq]
  have hcont : Continuous (fun t : ℝ ↦ Real.cosh (t / R)) :=
    Real.continuous_cosh.comp (continuous_id.div_const R)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_scaled_sinh hR_ne t)
    (hcont.intervalIntegrable (-(D / 2)) (D / 2))
  rw [hint]
  have hD_div : (D / 2) / R = Real.arsinh (Real.tan α) := by
    simp only [D, R, bendingEdgeDistance, sphereRadiusOfMapHeight]
    field_simp [hR_ne, htan_ne]
  have hD_neg : -(D / 2) / R = -Real.arsinh (Real.tan α) := by
    rw [neg_div, hD_div]
  rw [hD_div, hD_neg, Real.sinh_neg, Real.sinh_arsinh]
  simp only [R, sphereRadiusOfMapHeight]
  field_simp [htan_ne]
  ring

end Papers.arxiv_2401_12991
