module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Bozanis, Dimitrios Tyrovolas,
   Vasilis K. Papanikolaou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos,
   Robert Schober, George K. Karagiannidis, "Location-Driven Programmable Wireless Environments
   through Light-emitting RIS (LeRIS)", arXiv:2412.04989 (v1), https://arxiv.org/abs/2412.04989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2412_04989.BeamSteering
public import Papers.arxiv_2412_04989.Localization
public import Papers.arxiv_2412_04989.OpticalChannel
public import Papers.arxiv_2412_04989.PlanarLocalization
public import Papers.arxiv_2412_04989.Proposition1Analysis

/-!
# LATC-Based RIS Configuration and Programmable Wireless Environment Benchmarks

This module formalizes under standard Lean axioms the localization-aware wireless transmission
control (LATC) reconfigurable intelligent surface (RIS) phase configuration, its three-dimensional
right-triangle spherical-to-Cartesian trigonometry, end-to-end beam-steering optimality under
exact coordinate estimation, and the concrete indoor programmable wireless environment (PWE)
benchmark parameters and non-vacuity properties from the paper *"Location-Driven Programmable
Wireless Environments through Light-emitting RIS (LeRIS)"* by D. Bozanis et al.
(`arXiv:2412.04989v1`).

## Main declarations

* `horizontalProjPoint`, `xAxisProjPoint`, `horizontalProjDist`: Horizontal projection
  $(\hat{x}_u, \hat{y}_u, z_c)$ onto the plane $z = z_c$, $x$-axis projection
  $(\hat{x}_u, 0, z_c)$, and horizontal projection distance $\sqrt{(\hat{x}_u - x_c)^2 +
  \hat{y}_u^2}$ from the RIS center $O = (x_c, 0, z_c)$ in `Point3D = EuclideanSpace ℝ (Fin 3)`,
  together with right-triangle orthogonality `inner_horizontalProj_sub_risCenter` and
  `inner_xAxisProj_sub_risCenter` and leg-length identities.
* `estimatedElevationAngle`, `estimatedAzimuthAngle`, `latc_angles_unique_of_spherical_direction`:
  Estimated elevation angle $\hat{\theta}_r$ and azimuth angle $\hat{\phi}_r$ between the RIS
  center $O$ and the estimated UE location $\hat{U}$, tangent identities, angular range bounds,
  right-triangle sine and cosine evaluations, and uniqueness of $(\hat{\theta}_r, \hat{\phi}_r)$
  from the 3D spherical-to-Cartesian direction equations.
* `latcInducedPhaseShift`, `proposition_3_latc_induced_phase_shift`,
  `latcInducedPhaseShift_cartesian_eq`: LATC induced phase shift $\hat{\Phi}_{mn}$ for the
  $(m, n)$-th reflecting element, its explicit arctangent expansion, and its algebraic Cartesian
  right-triangle form.
* `latcElementTotalPhase_aligned`, `latcFarFieldSteered`, `norm_latcFarFieldSteered_aligned`,
  `normSq_latcFarFieldSteered_aligned`, `latcRisGainUE`, `latcRisGainUE_le_aligned`,
  `latcSpectralEfficiency_le_aligned`, `latcEndToEnd_rss_to_beamSteering`: End-to-end coherent
  phase alignment, maximum far-field magnitude $\lvert F(\theta_u, \phi_u)\rvert = M N$, maximum
  directional RIS gain $G(\theta_u, \phi_u)$, and maximum achievable spectral efficiency $R$ when
  the UE coordinates are recovered from four planar LED RSS equations.
* `ceilingLED1`..`ceilingLED4`, `table1LerisCenter`, `lerisLED1`..`lerisLED4`,
  `ceilingPlaneNormal`, `lerisPlaneNormal`, `inner_ceiling_leris_normals`,
  `remark_1_equidistant_degeneracy`, `remark_2_no_plane_parallel_to_both_ceiling_and_leris`:
  Three-dimensional node coordinates of the four ceiling LEDs, the LeRIS center, and the four LeRIS
  LEDs, equidistant bisecting-plane degeneracy (Remark 1), and spatial diversity and orthogonality
  of the ceiling and LeRIS LED deployment planes (Remark 2).
* `table2Wavelength`..`table2DefaultLambertianOrder`, `benchmarkUE`,
  `pwe_intended_domain_nonvacuity`, `planar_rss_localization_intended_domain_nonvacuity`: Physical
  RF and optical simulation parameters and joint intended-domain non-vacuity verification for a
  concrete user equipment location inside the PWE service region across the $10 \times 10$,
  $25 \times 25$, and $40 \times 40$ LeRIS configurations and full four-LED LoS RSS localization
  to beam-steering optimality.

## Source correspondence

* Section IV-B, Remark 1 (lines 372–374): Equidistant bisecting-plane degeneracy on $y = 0$
  (`remark_1_equidistant_degeneracy`).
* Section IV-B, Remark 2 (lines 375–377): Spatial diversity of ceiling LEDs ($z = 3$) and LeRIS
  wall LEDs ($y = 0$) on orthogonal planes so that no UE plane is simultaneously parallel to both
  deployment planes (`ceilingPlaneNormal`, `lerisPlaneNormal`, `inner_ceiling_leris_normals`,
  `remark_2_no_plane_parallel_to_both_ceiling_and_leris`).
* Section IV-C, Proposition 3 and Eqs. (21)–(22) (`\label{theta_r}`, lines 590–605): LATC-based
  RIS beam-steering phase configuration and 3D
  right-triangle derivation (`horizontalProjPoint`, `xAxisProjPoint`, `horizontalProjDist`,
  `inner_horizontalProj_sub_risCenter`, `inner_xAxisProj_sub_risCenter`, `estimatedElevationAngle`,
  `estimatedAzimuthAngle`, `latc_angles_unique_of_spherical_direction`, `latcInducedPhaseShift`,
  `proposition_3_latc_induced_phase_shift`, `sin_estimatedElevationAngle`,
  `cos_estimatedElevationAngle`, `sin_estimatedAzimuthAngle`, `cos_estimatedAzimuthAngle`,
  `latcElementTotalPhase_aligned`).
* Section V, Table I (`\label{PWE_char}`, lines 606–635): Indoor PWE node coordinates and service
  region (`ceilingLED1`..`ceilingLED4`, `table1LerisCenter`, `lerisLED1`..`lerisLED4`,
  `inPweServiceRegion`).
* Section V, Table II (`\label{Sim_res}`, lines 607, 637–670, 744–750, 922–923): Physical RF and
  optical channel parameters, $K_{\mathrm{PWE}} \in [50, 100]$ localization error behavior, and
  array sizes $M \times N \in \{10 \times 10, 25 \times 25, 40 \times 40\}$ (`table2Wavelength`,
  `table2RisEfficiency`, `table2ElementSize`, `table2ElementGain`, `table2RefDistance`,
  `table2ApRisDistance`, `table2RfNoisePower`, `table2RfTransmitPower`,
  `table2OpticalTransmitPower`, `table2OpticalNoisePower`, `table2OpticalFilterGain`,
  `table2PdArea`, `table2PdRefractiveIndex`, `table2HalfFovAngle`,
  `table2DefaultLambertianOrder`, `pwe_intended_domain_nonvacuity`,
  `planar_rss_localization_intended_domain_nonvacuity`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2412_04989

/-! ### Section 1: Right-Triangle Projections and 3D Spherical/Cartesian Geometry -/

/-- Helper identity expressing $\sqrt{1 + (a / b)^2}$ as $\sqrt{b^2 + a^2} / b$ for $b > 0$. -/
private theorem sqrt_one_add_div_sq {a b : ℝ} (hb : 0 < b) :
    Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (b ^ 2 + a ^ 2) / b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hrew : 1 + (a / b) ^ 2 = (b ^ 2 + a ^ 2) / b ^ 2 := by field_simp
  rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hb)]

/-- Right-triangle evaluation of $\sin(\arctan(a / b))$ for $b > 0$. -/
private theorem sin_arctan_div {a b : ℝ} (hb : 0 < b) :
    Real.sin (Real.arctan (a / b)) = a / Real.sqrt (b ^ 2 + a ^ 2) := by
  rw [Real.sin_arctan, sqrt_one_add_div_sq hb]; exact div_div_div_cancel_right₀ (ne_of_gt hb) _ _

/-- Right-triangle evaluation of $\cos(\arctan(a / b))$ for $b > 0$. -/
private theorem cos_arctan_div {a b : ℝ} (hb : 0 < b) :
    Real.cos (Real.arctan (a / b)) = b / Real.sqrt (b ^ 2 + a ^ 2) := by
  rw [Real.cos_arctan, sqrt_one_add_div_sq hb, one_div_div]

/-- Orthogonal projection $P_{xy} = (\hat{x}_u, \hat{y}_u, z_c)$ of the estimated UE position
$\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$ onto the horizontal plane $z = z_c$ passing through
the RIS center $O = (x_c, 0, z_c)$. -/
noncomputable def horizontalProjPoint (x_u_hat y_u_hat z_c : ℝ) : Point3D :=
  point3D x_u_hat y_u_hat z_c

theorem horizontalProjPoint_def (x_u_hat y_u_hat z_c : ℝ) :
    horizontalProjPoint x_u_hat y_u_hat z_c = point3D x_u_hat y_u_hat z_c := by rfl

@[simp, grind =]
theorem horizontalProjPoint_x (x_u_hat y_u_hat z_c : ℝ) :
    horizontalProjPoint x_u_hat y_u_hat z_c 0 = x_u_hat := by simp [horizontalProjPoint]

@[simp, grind =]
theorem horizontalProjPoint_y (x_u_hat y_u_hat z_c : ℝ) :
    horizontalProjPoint x_u_hat y_u_hat z_c 1 = y_u_hat := by simp [horizontalProjPoint]

@[simp, grind =]
theorem horizontalProjPoint_z (x_u_hat y_u_hat z_c : ℝ) :
    horizontalProjPoint x_u_hat y_u_hat z_c 2 = z_c := by simp [horizontalProjPoint]

/-- Orthogonal projection $P_x = (\hat{x}_u, 0, z_c)$ of $P_{xy} = (\hat{x}_u, \hat{y}_u, z_c)$
onto the line through $O = (x_c, 0, z_c)$ parallel to the $x$-axis. -/
noncomputable def xAxisProjPoint (x_u_hat z_c : ℝ) : Point3D :=
  point3D x_u_hat 0 z_c

theorem xAxisProjPoint_def (x_u_hat z_c : ℝ) :
    xAxisProjPoint x_u_hat z_c = point3D x_u_hat 0 z_c := by rfl

@[simp, grind =]
theorem xAxisProjPoint_x (x_u_hat z_c : ℝ) :
    xAxisProjPoint x_u_hat z_c 0 = x_u_hat := by simp [xAxisProjPoint]

@[simp, grind =]
theorem xAxisProjPoint_y (x_u_hat z_c : ℝ) :
    xAxisProjPoint x_u_hat z_c 1 = 0 := by simp [xAxisProjPoint]

@[simp, grind =]
theorem xAxisProjPoint_z (x_u_hat z_c : ℝ) :
    xAxisProjPoint x_u_hat z_c 2 = z_c := by simp [xAxisProjPoint]

/-- The horizontal projection distance $\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2}$ between the RIS
center $O = (x_c, 0, z_c)$ and the projection $P_{xy} = (\hat{x}_u, \hat{y}_u, z_c)$ of the
estimated UE position $\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$ onto $z = z_c$. -/
noncomputable def horizontalProjDist (x_u_hat y_u_hat x_c : ℝ) : ℝ :=
  Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2)

theorem horizontalProjDist_def (x_u_hat y_u_hat x_c : ℝ) :
    horizontalProjDist x_u_hat y_u_hat x_c = Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) := by
  rfl

/-- The horizontal projection distance is always non-negative. -/
theorem horizontalProjDist_nonneg (x_u_hat y_u_hat x_c : ℝ) :
    0 ≤ horizontalProjDist x_u_hat y_u_hat x_c := Real.sqrt_nonneg _

/-- Squaring `horizontalProjDist` recovers $(\hat{x}_u - x_c)^2 + \hat{y}_u^2$. -/
@[simp, grind =]
theorem sq_horizontalProjDist (x_u_hat y_u_hat x_c : ℝ) :
    horizontalProjDist x_u_hat y_u_hat x_c ^ 2 = (x_u_hat - x_c) ^ 2 + y_u_hat ^ 2 := by
  rw [horizontalProjDist_def]; exact Real.sq_sqrt (by positivity)

/-- The horizontal projection distance vanishes if and only if $\hat{x}_u = x_c$ and
$\hat{y}_u = 0$. -/
theorem horizontalProjDist_eq_zero_iff (x_u_hat y_u_hat x_c : ℝ) :
    horizontalProjDist x_u_hat y_u_hat x_c = 0 ↔ x_u_hat = x_c ∧ y_u_hat = 0 := by
  rw [horizontalProjDist_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have hx : (x_u_hat - x_c) ^ 2 = 0 := by nlinarith [sq_nonneg (x_u_hat - x_c), sq_nonneg y_u_hat]
    have hy : y_u_hat ^ 2 = 0 := by nlinarith [sq_nonneg (x_u_hat - x_c), sq_nonneg y_u_hat]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx), sq_eq_zero_iff.mp hy⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- The horizontal projection distance is strictly positive whenever $\hat{x}_u \ne x_c$. -/
theorem horizontalProjDist_pos_of_x_ne {x_u_hat x_c : ℝ} (hx : x_u_hat ≠ x_c) (y_u_hat : ℝ) :
    0 < horizontalProjDist x_u_hat y_u_hat x_c := by
  rw [horizontalProjDist_def]; apply Real.sqrt_pos.mpr
  have hx2 : 0 < (x_u_hat - x_c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  linarith [sq_nonneg y_u_hat]

/-- The horizontal projection distance is strictly positive whenever $\hat{y}_u \ne 0$. -/
theorem horizontalProjDist_pos_of_y_ne_zero (x_u_hat : ℝ) {y_u_hat : ℝ} (hy : y_u_hat ≠ 0)
    (x_c : ℝ) : 0 < horizontalProjDist x_u_hat y_u_hat x_c := by
  rw [horizontalProjDist_def]; apply Real.sqrt_pos.mpr
  have hy2 : 0 < y_u_hat ^ 2 := sq_pos_of_ne_zero hy
  linarith [sq_nonneg (x_u_hat - x_c)]

/-- **Vertical Right-Triangle Orthogonality**: the vertical displacement $\hat{U} - P_{xy}$ is
orthogonal to the horizontal displacement $P_{xy} - O$ in $\mathbb{R}^3$. -/
theorem inner_horizontalProj_sub_risCenter (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    inner ℝ (point3D x_u_hat y_u_hat z_u_hat - horizontalProjPoint x_u_hat y_u_hat z_c)
      (horizontalProjPoint x_u_hat y_u_hat z_c - risCenter x_c z_c) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, star_trivial, point3D_apply_zero, point3D_apply_one,
    point3D_apply_two, horizontalProjPoint_x, horizontalProjPoint_y, horizontalProjPoint_z,
    risCenter_x, risCenter_y, risCenter_z]
  ring

/-- **Horizontal Azimuthal Right-Triangle Orthogonality**: the $y$-displacement $P_{xy} - P_x$ is
orthogonal to the $x$-displacement $P_x - O$ in $\mathbb{R}^3$. -/
theorem inner_xAxisProj_sub_risCenter (x_u_hat y_u_hat x_c z_c : ℝ) :
    inner ℝ (horizontalProjPoint x_u_hat y_u_hat z_c - xAxisProjPoint x_u_hat z_c)
      (xAxisProjPoint x_u_hat z_c - risCenter x_c z_c) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, star_trivial, horizontalProjPoint_x, horizontalProjPoint_y,
    horizontalProjPoint_z, xAxisProjPoint_x, xAxisProjPoint_y, xAxisProjPoint_z,
    risCenter_x, risCenter_y, risCenter_z]
  ring

/-- The Euclidean distance from the RIS center $O = (x_c, 0, z_c)$ to the horizontal projection
$P_{xy} = (\hat{x}_u, \hat{y}_u, z_c)$ equals `horizontalProjDist x_u_hat y_u_hat x_c`. -/
theorem euclideanDist_risCenter_horizontalProj (x_u_hat y_u_hat x_c z_c : ℝ) :
    euclideanDist (risCenter x_c z_c) (horizontalProjPoint x_u_hat y_u_hat z_c) =
      horizontalProjDist x_u_hat y_u_hat x_c := by
  rw [euclideanDist_eq_sqrt, horizontalProjDist_def]
  simp only [risCenter_x, risCenter_y, risCenter_z, horizontalProjPoint_x,
    horizontalProjPoint_y, horizontalProjPoint_z]
  congr 1; ring

/-- The Euclidean distance from $P_{xy} = (\hat{x}_u, \hat{y}_u, z_c)$ to
$\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$ equals $\lvert \hat{z}_u - z_c\rvert$. -/
theorem euclideanDist_horizontalProj_point3D (x_u_hat y_u_hat z_u_hat z_c : ℝ) :
    euclideanDist (horizontalProjPoint x_u_hat y_u_hat z_c)
      (point3D x_u_hat y_u_hat z_u_hat) = |z_u_hat - z_c| := by
  rw [euclideanDist_eq_sqrt]
  simp only [horizontalProjPoint_x, horizontalProjPoint_y, horizontalProjPoint_z,
    point3D_apply_zero, point3D_apply_one, point3D_apply_two]
  have h : (x_u_hat - x_u_hat) ^ 2 + (y_u_hat - y_u_hat) ^ 2 + (z_c - z_u_hat) ^ 2 =
      (z_u_hat - z_c) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- The Euclidean distance from the RIS center $O = (x_c, 0, z_c)$ to the $x$-axis projection
$P_x = (\hat{x}_u, 0, z_c)$ equals $\lvert \hat{x}_u - x_c\rvert$. -/
theorem euclideanDist_risCenter_xAxisProj (x_u_hat x_c z_c : ℝ) :
    euclideanDist (risCenter x_c z_c) (xAxisProjPoint x_u_hat z_c) = |x_u_hat - x_c| := by
  rw [euclideanDist_eq_sqrt]
  simp only [risCenter_x, risCenter_y, risCenter_z, xAxisProjPoint_x, xAxisProjPoint_y,
    xAxisProjPoint_z]
  have h : (x_c - x_u_hat) ^ 2 + (0 - 0) ^ 2 + (z_c - z_c) ^ 2 = (x_u_hat - x_c) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- The Euclidean distance from $P_x = (\hat{x}_u, 0, z_c)$ to
$P_{xy} = (\hat{x}_u, \hat{y}_u, z_c)$ equals $\lvert \hat{y}_u\rvert$. -/
theorem euclideanDist_xAxisProj_horizontalProj (x_u_hat y_u_hat z_c : ℝ) :
    euclideanDist (xAxisProjPoint x_u_hat z_c) (horizontalProjPoint x_u_hat y_u_hat z_c) =
      |y_u_hat| := by
  rw [euclideanDist_eq_sqrt]
  simp only [xAxisProjPoint_x, xAxisProjPoint_y, xAxisProjPoint_z, horizontalProjPoint_x,
    horizontalProjPoint_y, horizontalProjPoint_z]
  have h : (x_u_hat - x_u_hat) ^ 2 + (0 - y_u_hat) ^ 2 + (z_c - z_c) ^ 2 = y_u_hat ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- Pythagorean decomposition relating the horizontal projection distance and vertical offset
$\hat{z}_u - z_c$ to the three-dimensional Euclidean distance from the RIS center
$O = (x_c, 0, z_c)$ to $\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$. -/
theorem sq_horizontalProjDist_add_sq_z (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    horizontalProjDist x_u_hat y_u_hat x_c ^ 2 + (z_u_hat - z_c) ^ 2 =
      euclideanDist (point3D x_u_hat y_u_hat z_u_hat) (risCenter x_c z_c) ^ 2 := by
  rw [sq_horizontalProjDist, sq_euclideanDist]
  simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two,
    risCenter_x, risCenter_y, risCenter_z]
  ring

/-- Estimated elevation angle $\hat{\theta}_r$ between the RIS center $O = (x_c, 0, z_c)$ and the
estimated UE position $\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$:
$$\hat{\theta}_r = \arctan\left(\frac{\hat{z}_u - z_c}
  {\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2}}\right).$$ -/
noncomputable def estimatedElevationAngle (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) : ℝ :=
  Real.arctan ((z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2))

theorem estimatedElevationAngle_def (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c =
      Real.arctan ((z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2)) := by rfl

/-- `estimatedElevationAngle` expressed in terms of `horizontalProjDist`. -/
theorem estimatedElevationAngle_eq_arctan_div_horizontalProjDist
    (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c =
      Real.arctan ((z_u_hat - z_c) / horizontalProjDist x_u_hat y_u_hat x_c) := by rfl

/-- When the estimated UE height equals the RIS center height ($\hat{z}_u = z_c$), the estimated
elevation angle vanishes. -/
@[simp, grind =]
theorem estimatedElevationAngle_same_height (x_u_hat y_u_hat x_c z_c : ℝ) :
    estimatedElevationAngle x_u_hat y_u_hat z_c x_c z_c = 0 := by simp [estimatedElevationAngle]

/-- The tangent of the estimated elevation angle $\hat{\theta}_r$ recovers the
vertical-to-horizontal ratio $(\hat{z}_u - z_c) / \sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2}$. -/
@[simp, grind =]
theorem tan_estimatedElevationAngle (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    Real.tan (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c) =
      (z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) := Real.tan_arctan _

/-- Geometric right-triangle interpretation of $\tan(\hat{\theta}_r)$ as the ratio of the signed
vertical leg $\hat{z}_u - z_c$ to the adjacent horizontal distance $\mathrm{dist}(O, P_{xy})$. -/
theorem tan_estimatedElevationAngle_eq_dist_ratio (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    Real.tan (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c) =
      (z_u_hat - z_c) /
        euclideanDist (risCenter x_c z_c) (horizontalProjPoint x_u_hat y_u_hat z_c) := by
  rw [tan_estimatedElevationAngle, euclideanDist_risCenter_horizontalProj, horizontalProjDist_def]

/-- The estimated elevation angle $\hat{\theta}_r$ always lies strictly within the interval
$(-\pi/2, \pi/2)$. -/
theorem estimatedElevationAngle_mem_Ioo (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo _

/-- The cosine of the estimated elevation angle $\hat{\theta}_r$ is always strictly positive. -/
theorem cos_estimatedElevationAngle_pos (x_u_hat y_u_hat z_u_hat x_c z_c : ℝ) :
    0 < Real.cos (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c) := Real.cos_arctan_pos _

/-- Right-triangle evaluation of $\sin(\hat{\theta}_r)$ when the horizontal projection distance is
strictly positive:
$$\sin(\hat{\theta}_r) = \frac{\hat{z}_u - z_c}
  {\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2 + (\hat{z}_u - z_c)^2}}.$$ -/
theorem sin_estimatedElevationAngle {x_u_hat y_u_hat x_c : ℝ} (z_u_hat z_c : ℝ)
    (hproj : 0 < Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2)) :
    Real.sin (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c) =
      (z_u_hat - z_c) /
        Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_c) ^ 2) := by
  rw [estimatedElevationAngle_def, sin_arctan_div hproj, Real.sq_sqrt (by positivity)]

/-- Right-triangle evaluation of $\cos(\hat{\theta}_r)$ when the horizontal projection distance is
strictly positive:
$$\cos(\hat{\theta}_r) = \frac{\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2}}
  {\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2 + (\hat{z}_u - z_c)^2}}.$$ -/
theorem cos_estimatedElevationAngle {x_u_hat y_u_hat x_c : ℝ} (z_u_hat z_c : ℝ)
    (hproj : 0 < Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2)) :
    Real.cos (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c) =
      Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) /
        Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_c) ^ 2) := by
  rw [estimatedElevationAngle_def, cos_arctan_div hproj, Real.sq_sqrt (by positivity)]

/-- Estimated azimuth angle $\hat{\phi}_r$ between the RIS center $O = (x_c, 0, z_c)$ and the
estimated UE position $\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$:
$$\hat{\phi}_r = \arctan\left(\frac{\hat{y}_u}{\hat{x}_u - x_c}\right).$$ -/
noncomputable def estimatedAzimuthAngle (x_u_hat y_u_hat x_c : ℝ) : ℝ :=
  Real.arctan (y_u_hat / (x_u_hat - x_c))

theorem estimatedAzimuthAngle_def (x_u_hat y_u_hat x_c : ℝ) :
    estimatedAzimuthAngle x_u_hat y_u_hat x_c = Real.arctan (y_u_hat / (x_u_hat - x_c)) := by rfl

/-- When $\hat{y}_u = 0$, the estimated azimuth angle vanishes. -/
@[simp, grind =]
theorem estimatedAzimuthAngle_zero_y (x_u_hat x_c : ℝ) :
    estimatedAzimuthAngle x_u_hat 0 x_c = 0 := by simp [estimatedAzimuthAngle]

/-- The tangent of the estimated azimuth angle $\hat{\phi}_r$ recovers the horizontal coordinate
ratio $\hat{y}_u / (\hat{x}_u - x_c)$. -/
@[simp, grind =]
theorem tan_estimatedAzimuthAngle (x_u_hat y_u_hat x_c : ℝ) :
    Real.tan (estimatedAzimuthAngle x_u_hat y_u_hat x_c) = y_u_hat / (x_u_hat - x_c) :=
  Real.tan_arctan _

/-- Geometric right-triangle interpretation of $\tan(\hat{\phi}_r)$ when $\hat{x}_u - x_c > 0$:
the ratio of the signed $y$-leg $\hat{y}_u$ to the adjacent $x$-axis leg $\mathrm{dist}(O, P_x)$. -/
theorem tan_estimatedAzimuthAngle_eq_dist_ratio {x_u_hat x_c : ℝ} (y_u_hat z_c : ℝ)
    (hx : 0 < x_u_hat - x_c) :
    Real.tan (estimatedAzimuthAngle x_u_hat y_u_hat x_c) =
      y_u_hat / euclideanDist (risCenter x_c z_c) (xAxisProjPoint x_u_hat z_c) := by
  rw [tan_estimatedAzimuthAngle, euclideanDist_risCenter_xAxisProj, abs_of_pos hx]

/-- The estimated azimuth angle $\hat{\phi}_r$ always lies strictly within the interval
$(-\pi/2, \pi/2)$. -/
theorem estimatedAzimuthAngle_mem_Ioo (x_u_hat y_u_hat x_c : ℝ) :
    estimatedAzimuthAngle x_u_hat y_u_hat x_c ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

/-- The cosine of the estimated azimuth angle $\hat{\phi}_r$ is always strictly positive. -/
theorem cos_estimatedAzimuthAngle_pos (x_u_hat y_u_hat x_c : ℝ) :
    0 < Real.cos (estimatedAzimuthAngle x_u_hat y_u_hat x_c) := Real.cos_arctan_pos _

/-- Right-triangle evaluation of $\sin(\hat{\phi}_r)$ when $\hat{x}_u - x_c > 0$:
$$\sin(\hat{\phi}_r) = \frac{\hat{y}_u}{\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2}}.$$ -/
theorem sin_estimatedAzimuthAngle {x_u_hat x_c : ℝ} (y_u_hat : ℝ) (hx : 0 < x_u_hat - x_c) :
    Real.sin (estimatedAzimuthAngle x_u_hat y_u_hat x_c) =
      y_u_hat / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) := by
  rw [estimatedAzimuthAngle_def]; exact sin_arctan_div hx

/-- Right-triangle evaluation of $\cos(\hat{\phi}_r)$ when $\hat{x}_u - x_c > 0$:
$$\cos(\hat{\phi}_r) = \frac{\hat{x}_u - x_c}{\sqrt{(\hat{x}_u - x_c)^2 + \hat{y}_u^2}}.$$ -/
theorem cos_estimatedAzimuthAngle {x_u_hat x_c : ℝ} (y_u_hat : ℝ) (hx : 0 < x_u_hat - x_c) :
    Real.cos (estimatedAzimuthAngle x_u_hat y_u_hat x_c) =
      (x_u_hat - x_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) := by
  rw [estimatedAzimuthAngle_def]; exact cos_arctan_div hx

/-- **Uniqueness of Spherical Elevation and Azimuth Angles (Equations `\label{theta_r}` and
`\label{phi_r}`)**: if $(\theta_r, \varphi_r) \in (-\pi/2, \pi/2) \times (-\pi/2, \pi/2)$ and
$d_2 > 0$ satisfy the three-dimensional spherical-to-Cartesian direction equations
$\hat{x}_u - x_c = d_2 \cos\theta_r \cos\varphi_r$,
$\hat{y}_u = d_2 \cos\theta_r \sin\varphi_r$, and
$\hat{z}_u - z_c = d_2 \sin\theta_r$ with $d_2 > 0$, then
$\theta_r = \mathrm{estimatedElevationAngle}(\hat{x}_u, \hat{y}_u, \hat{z}_u, x_c, z_c)$ and
$\varphi_r = \mathrm{estimatedAzimuthAngle}(\hat{x}_u, \hat{y}_u, x_c)$. -/
theorem latc_angles_unique_of_spherical_direction
    {x_u_hat y_u_hat z_u_hat x_c z_c d_2 θ_r φ_r : ℝ}
    (hθ : θ_r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ_r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hd2 : 0 < d_2)
    (hx : x_u_hat - x_c = d_2 * Real.cos θ_r * Real.cos φ_r)
    (hy : y_u_hat = d_2 * Real.cos θ_r * Real.sin φ_r)
    (hz : z_u_hat - z_c = d_2 * Real.sin θ_r) :
    θ_r = estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c ∧
      φ_r = estimatedAzimuthAngle x_u_hat y_u_hat x_c := by
  have hcosθ : 0 < Real.cos θ_r := Real.cos_pos_of_mem_Ioo hθ
  have hcosφ : 0 < Real.cos φ_r := Real.cos_pos_of_mem_Ioo hφ
  have hφ_eq : φ_r = estimatedAzimuthAngle x_u_hat y_u_hat x_c := by
    rw [estimatedAzimuthAngle_def]
    have hdiv : y_u_hat / (x_u_hat - x_c) = Real.tan φ_r := by
      rw [hy, hx, Real.tan_eq_sin_div_cos]
      have hd2_ne : d_2 ≠ 0 := ne_of_gt hd2
      have hcosθ_ne : Real.cos θ_r ≠ 0 := ne_of_gt hcosθ
      have hcosφ_ne : Real.cos φ_r ≠ 0 := ne_of_gt hcosφ
      field_simp
    rw [hdiv, Real.arctan_tan hφ.1 hφ.2]
  have hxy_sq : (x_u_hat - x_c) ^ 2 + y_u_hat ^ 2 = (d_2 * Real.cos θ_r) ^ 2 := by
    rw [hx, hy]
    calc
      (d_2 * Real.cos θ_r * Real.cos φ_r) ^ 2 + (d_2 * Real.cos θ_r * Real.sin φ_r) ^ 2
        = (d_2 * Real.cos θ_r) ^ 2 * (Real.cos φ_r ^ 2 + Real.sin φ_r ^ 2) := by ring
      _ = (d_2 * Real.cos θ_r) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (d_2 * Real.cos θ_r) ^ 2 := by ring
  have hxy_sqrt : Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) = d_2 * Real.cos θ_r := by
    rw [hxy_sq, Real.sqrt_sq (mul_nonneg (le_of_lt hd2) (le_of_lt hcosθ))]
  have hθ_eq : θ_r = estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c := by
    rw [estimatedElevationAngle_def, hxy_sqrt, hz]
    have hdiv : d_2 * Real.sin θ_r / (d_2 * Real.cos θ_r) = Real.tan θ_r := by
      rw [Real.tan_eq_sin_div_cos]
      exact mul_div_mul_left _ _ (ne_of_gt hd2)
    rw [hdiv, Real.arctan_tan hθ.1 hθ.2]
  exact ⟨hθ_eq, hφ_eq⟩

/-! ### Section 2: LATC-Based RIS Beam-Steering Configuration and Coherent Alignment -/

/-- The LATC-based induced phase shift $\hat{\Phi}_{mn}$ of the $(m, n)$-th reflecting element
when the RIS performs beam steering toward the optical RSS-estimated UE location
$\hat{U} = (\hat{x}_u, \hat{y}_u, \hat{z}_u)$ relative to the RIS center $O = (x_c, 0, z_c)$:
$$\hat{\Phi}_{mn} = -k_0 D \left(m \cos\hat{\phi}_r \sin\hat{\theta}_r +
  n \sin\hat{\phi}_r \sin\hat{\theta}_r\right) - \omega_{mn} - \tilde{\theta}_{\mathrm{hw}},$$
where $\hat{\theta}_r = \mathrm{estimatedElevationAngle}(\hat{x}_u, \hat{y}_u, \hat{z}_u, x_c, z_c)$
and $\hat{\phi}_r = \mathrm{estimatedAzimuthAngle}(\hat{x}_u, \hat{y}_u, x_c)$. -/
noncomputable def latcInducedPhaseShift
    (k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n : ℝ) : ℝ :=
  inducedPhaseShift k_0 D
    (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c)
    (estimatedAzimuthAngle x_u_hat y_u_hat x_c) ω_mn θ_hw m n

theorem latcInducedPhaseShift_def
    (k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n : ℝ) :
    latcInducedPhaseShift k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n =
      inducedPhaseShift k_0 D
        (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c)
        (estimatedAzimuthAngle x_u_hat y_u_hat x_c) ω_mn θ_hw m n := by rfl

/-- **LATC-Based RIS Configuration Formula (Proposition 3)**: explicit expression for the induced
phase shift $\hat{\Phi}_{mn}$ of the $(m, n)$-th reflecting element in terms of the estimated UE
Cartesian coordinates $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ and the RIS center $(x_c, 0, z_c)$. -/
theorem proposition_3_latc_induced_phase_shift
    (k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n : ℝ) :
    latcInducedPhaseShift k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n =
      -k_0 * D *
        (m * Real.cos (Real.arctan (y_u_hat / (x_u_hat - x_c))) *
          Real.sin (Real.arctan
            ((z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2))) +
         n * Real.sin (Real.arctan (y_u_hat / (x_u_hat - x_c))) *
          Real.sin (Real.arctan
            ((z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2)))) -
        ω_mn - θ_hw := by
  rw [latcInducedPhaseShift_def, inducedPhaseShift_def,
    estimatedElevationAngle_def, estimatedAzimuthAngle_def]

/-- Geometric right-triangle derivation of Proposition 3: for any spherical direction
$(\theta_r, \varphi_r) \in (-\pi/2, \pi/2)^2$ realizing $(\hat{x}_u - x_c, \hat{y}_u,
\hat{z}_u - z_c)$ with $d_2 > 0$, `inducedPhaseShift k_0 D θ_r φ_r ω_mn θ_hw m n`
equals the explicit Cartesian arctangent formula of Proposition 3. -/
theorem inducedPhaseShift_eq_proposition_3_of_spherical_direction
    {k_0 D x_u_hat y_u_hat z_u_hat x_c z_c d_2 θ_r φ_r ω_mn θ_hw m n : ℝ}
    (hθ : θ_r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hφ : φ_r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hd2 : 0 < d_2)
    (hx : x_u_hat - x_c = d_2 * Real.cos θ_r * Real.cos φ_r)
    (hy : y_u_hat = d_2 * Real.cos θ_r * Real.sin φ_r)
    (hz : z_u_hat - z_c = d_2 * Real.sin θ_r) :
    inducedPhaseShift k_0 D θ_r φ_r ω_mn θ_hw m n =
      -k_0 * D *
        (m * Real.cos (Real.arctan (y_u_hat / (x_u_hat - x_c))) *
          Real.sin (Real.arctan
            ((z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2))) +
         n * Real.sin (Real.arctan (y_u_hat / (x_u_hat - x_c))) *
          Real.sin (Real.arctan
            ((z_u_hat - z_c) / Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2)))) -
        ω_mn - θ_hw := by
  obtain ⟨hθ_eq, hφ_eq⟩ :=
    latc_angles_unique_of_spherical_direction hθ hφ hd2 hx hy hz
  rw [hθ_eq, hφ_eq, ← latcInducedPhaseShift_def, proposition_3_latc_induced_phase_shift]

/-- When $\hat{x}_u - x_c > 0$, the trigonometric factors in `latcInducedPhaseShift` simplify via
right-triangle geometry to ratios of Cartesian coordinate differences over the horizontal projection
distance and three-dimensional Euclidean distance. -/
theorem latcInducedPhaseShift_cartesian_eq
    (k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n : ℝ) (hx : 0 < x_u_hat - x_c) :
    latcInducedPhaseShift k_0 D x_u_hat y_u_hat z_u_hat x_c z_c ω_mn θ_hw m n =
      -k_0 * D *
        ((m * (x_u_hat - x_c) + n * y_u_hat) /
          Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) *
          ((z_u_hat - z_c) /
            Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_c) ^ 2))) -
        ω_mn - θ_hw := by
  have hproj : 0 < Real.sqrt ((x_u_hat - x_c) ^ 2 + y_u_hat ^ 2) :=
    horizontalProjDist_pos_of_x_ne (sub_ne_zero.mp (ne_of_gt hx)) y_u_hat
  rw [latcInducedPhaseShift_def, inducedPhaseShift_def,
    sin_estimatedElevationAngle z_u_hat z_c hproj,
    sin_estimatedAzimuthAngle y_u_hat hx, cos_estimatedAzimuthAngle y_u_hat hx]; ring

/-- The steered far-field scattering function $F(\theta, \phi)$ of an $M \times N$ LeRIS configured
via `latcInducedPhaseShift` from estimated UE coordinates $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$. -/
noncomputable def latcFarFieldSteered (M N : ℕ) (k_0 D x_c z_c x_u_hat y_u_hat z_u_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) : ℂ :=
  farFieldSteered M N k_0 D x_c z_c
    (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c)
    (estimatedAzimuthAngle x_u_hat y_u_hat x_c) ω θ_hw θ φ

theorem latcFarFieldSteered_def (M N : ℕ) (k_0 D x_c z_c x_u_hat y_u_hat z_u_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    latcFarFieldSteered M N k_0 D x_c z_c x_u_hat y_u_hat z_u_hat ω θ_hw θ φ =
      farFieldSteered M N k_0 D x_c z_c
        (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c)
        (estimatedAzimuthAngle x_u_hat y_u_hat x_c) ω θ_hw θ φ := by rfl

/-- The RIS directional gain $G(\theta_u, \phi_u)$ at actual UE direction $(\theta_u, \phi_u)$ when
the RIS is configured via `latcInducedPhaseShift` from estimated UE coordinates
$(\hat{x}_u, \hat{y}_u, \hat{z}_u)$. -/
noncomputable def latcRisGainUE (η_eff : ℝ) (M N : ℕ)
    (k_0 D x_c z_c x_u_hat y_u_hat z_u_hat : ℝ) (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) : ℝ :=
  risGainUE η_eff M N k_0 D x_c z_c
    (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c)
    (estimatedAzimuthAngle x_u_hat y_u_hat x_c) ω θ_hw θ_u φ_u

theorem latcRisGainUE_def (η_eff : ℝ) (M N : ℕ)
    (k_0 D x_c z_c x_u_hat y_u_hat z_u_hat : ℝ) (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) :
    latcRisGainUE η_eff M N k_0 D x_c z_c x_u_hat y_u_hat z_u_hat ω θ_hw θ_u φ_u =
      risGainUE η_eff M N k_0 D x_c z_c
        (estimatedElevationAngle x_u_hat y_u_hat z_u_hat x_c z_c)
        (estimatedAzimuthAngle x_u_hat y_u_hat x_c) ω θ_hw θ_u φ_u := by rfl

/-- When the estimated UE coordinates $(\hat{x}_u, \hat{y}_u, \hat{z}_u)$ coincide with the actual
UE coordinates $(x_u, y_u, z_u)$, configuring the RIS via `latcInducedPhaseShift` with uniform
hardware phase offset $\tilde{\theta}_{\mathrm{hw}}$ aligns all element total phases in the true UE
direction $(\theta_u, \phi_u) = (\mathrm{estimatedElevationAngle}(x_u, y_u, z_u, x_c, z_c),
\mathrm{estimatedAzimuthAngle}(x_u, y_u, x_c))$ to a common value independent of $(m, n)$, achieving
maximum far-field magnitude $\lvert F(\theta_u, \phi_u)\rvert = M N$, maximum directional gain
$G(\theta_u, \phi_u)$, and maximum achievable spectral efficiency $R$. -/
theorem latcElementTotalPhase_aligned
    (M N : ℕ) (k_0 D x_c z_c x_u y_u z_u : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ)
    {l_p G_t G_r P_t A_eff σ_n_sq η_eff : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hσ : 0 ≤ σ_n_sq) (hη : 0 ≤ η_eff) :
    let θ_u := estimatedElevationAngle x_u y_u z_u x_c z_c
    let φ_u := estimatedAzimuthAngle x_u y_u x_c
    (∀ m n : ℕ,
      elementTotalPhase k_0 D x_c z_c θ_u φ_u (ω m n)
        (latcInducedPhaseShift k_0 D x_u y_u z_u x_c z_c (ω m n) θ_hw_0 (m : ℝ) (n : ℝ))
        (m : ℝ) (n : ℝ) =
      k_0 * (-(D / 2) * Real.sin θ_u * (Real.cos φ_u + Real.sin φ_u) +
        x_c * Real.sin θ_u * Real.cos φ_u + z_c * Real.cos θ_u) - θ_hw_0) ∧
    ‖latcFarFieldSteered M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ_u φ_u‖ =
      (M : ℝ) * (N : ℝ) ∧
    Complex.normSq
      (latcFarFieldSteered M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ_u φ_u) =
      ((M : ℝ) * (N : ℝ)) ^ 2 ∧
    (∀ θ φ : ℝ,
      latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ φ ≤
        latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ_u φ_u) ∧
    (∀ θ φ : ℝ,
      spectralEfficiency l_p G_t G_r P_t A_eff
        (latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ φ) σ_n_sq ≤
      spectralEfficiency l_p G_t G_r P_t A_eff
        (latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ_u φ_u)
        σ_n_sq) := by
  intro θ_u φ_u
  refine ⟨fun m n ↦ elementTotalPhase_aligned k_0 D x_c z_c θ_u φ_u (ω m n) θ_hw_0 (m : ℝ) (n : ℝ),
    norm_farFieldSteered_aligned M N k_0 D x_c z_c θ_u φ_u ω θ_hw_0,
    normSq_farFieldSteered_aligned M N k_0 D x_c z_c θ_u φ_u ω θ_hw_0,
    fun θ φ ↦ risGain_le_of_aligned hη M N k_0 D x_c z_c θ_u φ_u ω θ_hw_0 θ φ,
    fun θ φ ↦ spectralEfficiency_le_perfectAlignment hlp hGt hGr hPt hA hσ hη
      M N k_0 D x_c z_c θ_u φ_u ω θ_hw_0 θ φ⟩

/-- Under exact UE localization $(\hat{x}_u, \hat{y}_u, \hat{z}_u) = (x_u, y_u, z_u)$ and uniform
hardware phase offset, the LATC-steered far-field magnitude in the user direction equals $M N$. -/
@[simp]
theorem norm_latcFarFieldSteered_aligned (M N : ℕ) (k_0 D x_c z_c x_u y_u z_u : ℝ)
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    ‖latcFarFieldSteered M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0)
      (estimatedElevationAngle x_u y_u z_u x_c z_c)
      (estimatedAzimuthAngle x_u y_u x_c)‖ = (M : ℝ) * (N : ℝ) :=
  norm_farFieldSteered_aligned M N k_0 D x_c z_c _ _ ω θ_hw_0

/-- Under exact UE localization $(\hat{x}_u, \hat{y}_u, \hat{z}_u) = (x_u, y_u, z_u)$ and uniform
hardware phase offset, the LATC-steered far-field power in the user direction equals $(M N)^2$. -/
@[simp]
theorem normSq_latcFarFieldSteered_aligned (M N : ℕ) (k_0 D x_c z_c x_u y_u z_u : ℝ)
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    Complex.normSq (latcFarFieldSteered M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0)
      (estimatedElevationAngle x_u y_u z_u x_c z_c)
      (estimatedAzimuthAngle x_u y_u x_c)) = ((M : ℝ) * (N : ℝ)) ^ 2 :=
  normSq_farFieldSteered_aligned M N k_0 D x_c z_c _ _ ω θ_hw_0

/-- Under exact UE localization and uniform hardware phase offset, the LATC directional gain is
maximized at the true UE angles over all observation directions $(\theta, \phi)$. -/
theorem latcRisGainUE_le_aligned {η_eff : ℝ} (hη : 0 ≤ η_eff) (M N : ℕ)
    (k_0 D x_c z_c x_u y_u z_u : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ)
    (θ φ : ℝ) :
    latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ φ ≤
      latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0)
        (estimatedElevationAngle x_u y_u z_u x_c z_c)
        (estimatedAzimuthAngle x_u y_u x_c) :=
  risGain_le_of_aligned hη M N k_0 D x_c z_c _ _ ω θ_hw_0 θ φ

/-- Under exact UE localization and uniform hardware phase offset, the LATC achievable spectral
efficiency is maximized at the true UE angles over all observation directions $(\theta, \phi)$. -/
theorem latcSpectralEfficiency_le_aligned
    {l_p G_t G_r P_t A_eff σ_n_sq η_eff : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hσ : 0 ≤ σ_n_sq) (hη : 0 ≤ η_eff)
    (M N : ℕ) (k_0 D x_c z_c x_u y_u z_u : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ)
    (θ φ : ℝ) :
    spectralEfficiency l_p G_t G_r P_t A_eff
        (latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0) θ φ) σ_n_sq ≤
      spectralEfficiency l_p G_t G_r P_t A_eff
        (latcRisGainUE η_eff M N k_0 D x_c z_c x_u y_u z_u ω (fun _ _ ↦ θ_hw_0)
          (estimatedElevationAngle x_u y_u z_u x_c z_c)
          (estimatedAzimuthAngle x_u y_u x_c)) σ_n_sq :=
  spectralEfficiency_le_perfectAlignment hlp hGt hGr hPt hA hσ hη
    M N k_0 D x_c z_c _ _ ω θ_hw_0 θ φ

/-! ### Section 3: Indoor PWE Node Coordinates and Multi-Plane Spatial Diversity -/

/-- Position of Ceiling LED 1 at $(3.5, 5, 3)$ in meters. -/
noncomputable def ceilingLED1 : Point3D := point3D 3.5 5 3

theorem ceilingLED1_def : ceilingLED1 = point3D 3.5 5 3 := by rfl

/-- Position of Ceiling LED 2 at $(4.5, 5, 3)$ in meters. -/
noncomputable def ceilingLED2 : Point3D := point3D 4.5 5 3

theorem ceilingLED2_def : ceilingLED2 = point3D 4.5 5 3 := by rfl

/-- Position of Ceiling LED 3 at $(5.5, 5, 3)$ in meters. -/
noncomputable def ceilingLED3 : Point3D := point3D 5.5 5 3

theorem ceilingLED3_def : ceilingLED3 = point3D 5.5 5 3 := by rfl

/-- Position of Ceiling LED 4 at $(6.5, 5, 3)$ in meters. -/
noncomputable def ceilingLED4 : Point3D := point3D 6.5 5 3

theorem ceilingLED4_def : ceilingLED4 = point3D 6.5 5 3 := by rfl

/-- Position of the LeRIS center at $(5, 0, 1.5)$ in meters on the $xz$-plane ($y = 0$). -/
noncomputable def table1LerisCenter : Point3D := point3D 5 0 1.5

theorem table1LerisCenter_def : table1LerisCenter = point3D 5 0 1.5 := by rfl

/-- `table1LerisCenter` coincides with `risCenter 5 1.5`. -/
@[simp, grind =]
theorem table1LerisCenter_eq_risCenter : table1LerisCenter = risCenter 5 1.5 := by
  rw [table1LerisCenter_def, risCenter_def]

/-- Position of LeRIS LED 1 at $(4.1, 0, 1.5)$ in meters. -/
noncomputable def lerisLED1 : Point3D := point3D 4.1 0 1.5

theorem lerisLED1_def : lerisLED1 = point3D 4.1 0 1.5 := by rfl

/-- Position of LeRIS LED 2 at $(4.7, 0, 1.5)$ in meters. -/
noncomputable def lerisLED2 : Point3D := point3D 4.7 0 1.5

theorem lerisLED2_def : lerisLED2 = point3D 4.7 0 1.5 := by rfl

/-- Position of LeRIS LED 3 at $(5.3, 0, 1.5)$ in meters. -/
noncomputable def lerisLED3 : Point3D := point3D 5.3 0 1.5

theorem lerisLED3_def : lerisLED3 = point3D 5.3 0 1.5 := by rfl

/-- Position of LeRIS LED 4 at $(5.9, 0, 1.5)$ in meters. -/
noncomputable def lerisLED4 : Point3D := point3D 5.9 0 1.5

theorem lerisLED4_def : lerisLED4 = point3D 5.9 0 1.5 := by rfl

/-- All four LeRIS LEDs lie on the vertical wall $xz$-plane ($y = 0$) at height $z = 1.5$ m with
strictly increasing $x$-coordinates $4.1 < 4.7 < 5.3 < 5.9$. -/
theorem lerisLED_plane_and_x_order :
    (lerisLED1 1 = 0 ∧ lerisLED2 1 = 0 ∧ lerisLED3 1 = 0 ∧ lerisLED4 1 = 0) ∧
    (lerisLED1 2 = 1.5 ∧ lerisLED2 2 = 1.5 ∧ lerisLED3 2 = 1.5 ∧ lerisLED4 2 = 1.5) ∧
    (lerisLED1 0 < lerisLED2 0 ∧ lerisLED2 0 < lerisLED3 0 ∧ lerisLED3 0 < lerisLED4 0) := by
  simp only [lerisLED1_def, lerisLED2_def, lerisLED3_def, lerisLED4_def,
    point3D_apply_zero, point3D_apply_one, point3D_apply_two]
  norm_num

/-- All four ceiling LEDs lie on the horizontal ceiling plane $z = 3$ m along $y = 5$ m with
strictly increasing $x$-coordinates $3.5 < 4.5 < 5.5 < 6.5$. -/
theorem ceilingLED_plane_and_x_order :
    (ceilingLED1 2 = 3 ∧ ceilingLED2 2 = 3 ∧ ceilingLED3 2 = 3 ∧ ceilingLED4 2 = 3) ∧
    (ceilingLED1 1 = 5 ∧ ceilingLED2 1 = 5 ∧ ceilingLED3 1 = 5 ∧ ceilingLED4 1 = 5) ∧
    (ceilingLED1 0 < ceilingLED2 0 ∧ ceilingLED2 0 < ceilingLED3 0 ∧
      ceilingLED3 0 < ceilingLED4 0) := by
  simp only [ceilingLED1_def, ceilingLED2_def, ceilingLED3_def, ceilingLED4_def,
    point3D_apply_zero, point3D_apply_one, point3D_apply_two]
  norm_num

/-- Unit normal vector $(0, 0, 1)$ to the horizontal ceiling LED plane $z = 3$. -/
noncomputable def ceilingPlaneNormal : Point3D := point3D 0 0 1

theorem ceilingPlaneNormal_def : ceilingPlaneNormal = point3D 0 0 1 := by rfl

/-- Unit normal vector $(0, 1, 0)$ to the vertical LeRIS LED plane $y = 0$. -/
noncomputable def lerisPlaneNormal : Point3D := point3D 0 1 0

theorem lerisPlaneNormal_def : lerisPlaneNormal = point3D 0 1 0 := by rfl

/-- The horizontal ceiling LED plane ($z = 3$) and the vertical LeRIS wall plane ($y = 0$) are
mutually orthogonal in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem inner_ceiling_leris_normals :
    inner ℝ ceilingPlaneNormal lerisPlaneNormal = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [ceilingPlaneNormal_def, lerisPlaneNormal_def, star_trivial,
    point3D_apply_zero, point3D_apply_one, point3D_apply_two]
  norm_num

/-- **Remark 1 (Equidistant Pair Degeneracy on the Perpendicular Bisecting Plane)**: for any two
distinct LEDs $L_1 \ne L_2$ on the wall plane $y = 0$ and any positive normal distance $y_u > 0$,
the perpendicular bisecting plane of $L_1 L_2$ contains points $U$ with $U_1 = y_u > 0$ equidistant
from $L_1$ and $L_2$. Under parallel-plane LoS propagation within the photodiode field of view,
both LEDs produce identical received optical powers $P_{r,1} = P_{r,2}$ and $\alpha_1 = 1$, so the
denominator $\alpha_1 - 1$ of `estimatedYSq` vanishes identically. -/
theorem remark_1_equidistant_degeneracy
    {L_1 L_2 : Point3D} (hy1 : L_1 1 = 0) (hy2 : L_2 1 = 0) (hL_ne : L_1 ≠ L_2)
    {y_u : ℝ} (hy : 0 < y_u) :
    ∃ U : Point3D,
      U 1 = y_u ∧
      0 < U 1 ∧
      L_2 - L_1 ≠ 0 ∧
      inner ℝ (U - point3D ((L_1 0 + L_2 0) / 2) 0 ((L_1 2 + L_2 2) / 2)) (L_2 - L_1) = 0 ∧
      euclideanDist U L_1 = euclideanDist U L_2 ∧
      0 < euclideanDist U L_1 ∧
      ∀ {P_o m_l A_PD T_f n_c Ψ_max : ℝ},
        0 < P_o → 0 < m_l + 1 → 0 < A_PD → 0 < T_f →
        n_c ≠ 0 → Real.sin Ψ_max ≠ 0 →
        departureAngle (U 1) 0 (euclideanDist U L_1) ≤ Ψ_max →
        let ψ_1 := departureAngle (U 1) 0 (euclideanDist U L_1)
        let ψ_2 := departureAngle (U 1) 0 (euclideanDist U L_2)
        let P_r1 := losReceivedPower
          (losChannelGain m_l A_PD T_f (euclideanDist U L_1) ψ_1 ψ_1 n_c Ψ_max) P_o
        let P_r2 := losReceivedPower
          (losChannelGain m_l A_PD T_f (euclideanDist U L_2) ψ_2 ψ_2 n_c Ψ_max) P_o
        P_r1 = P_r2 ∧
          alphaRatio P_r1 P_r2 ψ_1 ψ_2 m_l = 1 ∧
          alphaRatio P_r1 P_r2 ψ_1 ψ_2 m_l - 1 = 0 := by
  refine ⟨point3D ((L_1 0 + L_2 0) / 2) y_u ((L_1 2 + L_2 2) / 2), ?_, ?_,
    sub_ne_zero.mpr hL_ne.symm, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [point3D_apply_one]; exact hy
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, star_trivial, point3D_apply_zero, point3D_apply_one,
      point3D_apply_two, hy1, hy2]
    ring
  · rw [euclideanDist_eq_sqrt, euclideanDist_eq_sqrt]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two, hy1, hy2]
    congr 1; ring
  · rw [euclideanDist_eq_sqrt]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two, hy1]
    apply Real.sqrt_pos.mpr
    have hy2_pos : 0 < y_u ^ 2 := sq_pos_of_pos hy
    linarith [sq_nonneg ((L_1 0 + L_2 0) / 2 - L_1 0),
      sq_nonneg ((L_1 2 + L_2 2) / 2 - L_1 2)]
  · intro P_o m_l A_PD T_f n_c Ψ_max hPo hm1 hA hTf hnc hsin hfov1
    have hyU : point3D ((L_1 0 + L_2 0) / 2) y_u ((L_1 2 + L_2 2) / 2) 1 = y_u := by simp
    have hdist : euclideanDist (point3D ((L_1 0 + L_2 0) / 2) y_u ((L_1 2 + L_2 2) / 2)) L_1 =
        euclideanDist (point3D ((L_1 0 + L_2 0) / 2) y_u ((L_1 2 + L_2 2) / 2)) L_2 := by
      rw [euclideanDist_eq_sqrt, euclideanDist_eq_sqrt]
      simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two, hy1, hy2]
      congr 1; ring
    have hd1 : 0 < euclideanDist (point3D ((L_1 0 + L_2 0) / 2) y_u ((L_1 2 + L_2 2) / 2)) L_1 := by
      rw [euclideanDist_eq_sqrt]
      simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two, hy1]
      apply Real.sqrt_pos.mpr
      have hy2_pos : 0 < y_u ^ 2 := sq_pos_of_pos hy
      linarith [sq_nonneg ((L_1 0 + L_2 0) / 2 - L_1 0),
        sq_nonneg ((L_1 2 + L_2 2) / 2 - L_1 2)]
    intro ψ_1 ψ_2 P_r1 P_r2
    have hψ_eq : ψ_2 = ψ_1 := by simp only [ψ_1, ψ_2, hdist]
    have hP_eq : P_r2 = P_r1 := by simp only [P_r1, P_r2, hdist, hψ_eq]
    have hψ1_nonneg : 0 ≤ ψ_1 := by
      dsimp [ψ_1]; rw [departureAngle_def]; exact Real.arccos_nonneg _
    have hψ1_low : -(Real.pi / 2) < ψ_1 := by linarith [Real.pi_pos]
    have hψ1_high : ψ_1 < Real.pi / 2 := by
      dsimp [ψ_1]; rw [departureAngle_def, Real.arccos_lt_pi_div_two, hyU, sub_zero]
      exact div_pos hy hd1
    have hPr1_pos : 0 < P_r1 := by
      dsimp [P_r1]; rw [losReceivedPower_def]
      have hhL := losChannelGain_pos hm1 hA hTf (ne_of_gt hd1)
        hψ1_low hψ1_high hψ1_nonneg hfov1 hψ1_high hnc hsin
      positivity
    have hcos1 : 0 < Real.cos ψ_1 := Real.cos_pos_of_mem_Ioo ⟨hψ1_low, hψ1_high⟩
    have hα : alphaRatio P_r1 P_r2 ψ_1 ψ_2 m_l = 1 := by
      rw [hP_eq, hψ_eq]
      exact alphaRatio_self (ne_of_gt hPr1_pos) (ne_of_gt hcos1) m_l
    exact ⟨hP_eq.symm, hα, by rw [hα, sub_self]⟩

/-- **Multi-Plane Spatial Diversity (Remark 2)**: no plane with a nonzero normal vector
$n \ne (0, 0, 0)$ can be simultaneously parallel to both the horizontal ceiling LED plane
($z = 3$) and the vertical LeRIS LED plane ($y = 0$). -/
theorem remark_2_no_plane_parallel_to_both_ceiling_and_leris
    (n : Point3D) (hn : n ≠ point3D 0 0 0) :
    ¬ ((∃ c : ℝ, n = c • ceilingPlaneNormal) ∧ (∃ c : ℝ, n = c • lerisPlaneNormal)) := by
  rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  apply hn
  rw [point3D_ext_iff]
  have hx : n 0 = 0 := by
    have h0 := congr_arg (fun v : Point3D ↦ v 0) hc₁
    simpa [ceilingPlaneNormal] using h0
  have hy : n 1 = 0 := by
    have h1 := congr_arg (fun v : Point3D ↦ v 1) hc₁
    simpa [ceilingPlaneNormal] using h1
  have hz : n 2 = 0 := by
    have h2 := congr_arg (fun v : Point3D ↦ v 2) hc₂
    simpa [lerisPlaneNormal] using h2
  simp [hx, hy, hz]

/-! ### Section 4: Physical Simulation Parameters and Intended-Domain Non-Vacuity -/

/-- Operating RF carrier wavelength $\lambda = 1/8$ m. -/
noncomputable def table2Wavelength : ℝ := 1 / 8

theorem table2Wavelength_def : table2Wavelength = 1 / 8 := by rfl

/-- RIS radiation efficiency $\eta_{\mathrm{eff}} = 1$ ($100\%$). -/
noncomputable def table2RisEfficiency : ℝ := 1

theorem table2RisEfficiency_def : table2RisEfficiency = 1 := by rfl

/-- Reflecting element side length $D = \lambda / 2 = 1 / 16$ m. -/
noncomputable def table2ElementSize : ℝ := 1 / 16

theorem table2ElementSize_def : table2ElementSize = 1 / 16 := by rfl

/-- The element side length equals half the operating wavelength ($D = \lambda / 2$). -/
theorem table2ElementSize_eq_half_wavelength :
    table2ElementSize = table2Wavelength / 2 := by
  rw [table2ElementSize_def, table2Wavelength_def]; norm_num

/-- Reflecting element gain $G_e = 1$. -/
noncomputable def table2ElementGain : ℝ := 1

theorem table2ElementGain_def : table2ElementGain = 1 := by rfl

/-- Reference path-loss distance $d_0 = 1$ m. -/
noncomputable def table2RefDistance : ℝ := 1

theorem table2RefDistance_def : table2RefDistance = 1 := by rfl

/-- Distance $d_1 = 20$ m between the access point and the LeRIS center. -/
noncomputable def table2ApRisDistance : ℝ := 20

theorem table2ApRisDistance_def : table2ApRisDistance = 20 := by rfl

/-- RF receiver noise power $\sigma_n^2 = 10^{-13}$ W ($-130$ dB). -/
noncomputable def table2RfNoisePower : ℝ := (10 : ℝ) ^ (-13 : ℤ)

theorem table2RfNoisePower_def : table2RfNoisePower = (10 : ℝ) ^ (-13 : ℤ) := by rfl

/-- RF transmit power $P_t = 1$ W. -/
noncomputable def table2RfTransmitPower : ℝ := 1

theorem table2RfTransmitPower_def : table2RfTransmitPower = 1 := by rfl

/-- Optical LED transmit power $P_o = 50$ mW $= 50 / 1000$ W. -/
noncomputable def table2OpticalTransmitPower : ℝ := 50 / 1000

theorem table2OpticalTransmitPower_def : table2OpticalTransmitPower = 50 / 1000 := by rfl

/-- Optical receiver noise power $P_{n,i} = 5 \times 10^{-14}$ $\mathrm{A}^2$. -/
noncomputable def table2OpticalNoisePower : ℝ := 5 * (10 : ℝ) ^ (-14 : ℤ)

theorem table2OpticalNoisePower_def :
    table2OpticalNoisePower = 5 * (10 : ℝ) ^ (-14 : ℤ) := by rfl

/-- Optical filter gain $T_f = 1$. -/
noncomputable def table2OpticalFilterGain : ℝ := 1

theorem table2OpticalFilterGain_def : table2OpticalFilterGain = 1 := by rfl

/-- Photodiode physical active area $A_{\mathrm{PD}} = 1\text{ cm}^2 = 1 / 10000\text{ m}^2$. -/
noncomputable def table2PdArea : ℝ := 1 / 10000

theorem table2PdArea_def : table2PdArea = 1 / 10000 := by rfl

/-- Photodiode optical concentrator refractive index $n_c = 1.5 = 3 / 2$. -/
noncomputable def table2PdRefractiveIndex : ℝ := 3 / 2

theorem table2PdRefractiveIndex_def : table2PdRefractiveIndex = 3 / 2 := by rfl

/-- Photodiode half field-of-view angle $\Psi_{\mathrm{max}} = 75^\circ = 75\pi / 180$ rad. -/
noncomputable def table2HalfFovAngle : ℝ := 75 * Real.pi / 180

theorem table2HalfFovAngle_def : table2HalfFovAngle = 75 * Real.pi / 180 := by rfl

/-- Default LED Lambertian emission order $m_l = 2$. -/
noncomputable def table2DefaultLambertianOrder : ℝ := 2

theorem table2DefaultLambertianOrder_def : table2DefaultLambertianOrder = 2 := by rfl

/-- Predicate characterizing user equipment coordinates $(x_u, y_u, z_u)$ within the indoor PWE
Monte Carlo evaluation box $x_u \in [0, 10]$, $y_u \in [0.5, 5]$, $z_u \in [0.5, 2.5]$. -/
def inPweServiceRegion (U : Point3D) : Prop :=
  0 ≤ U 0 ∧ U 0 ≤ 10 ∧ 1 / 2 ≤ U 1 ∧ U 1 ≤ 5 ∧ 1 / 2 ≤ U 2 ∧ U 2 ≤ 5 / 2

theorem inPweServiceRegion_def (U : Point3D) :
    inPweServiceRegion U ↔
      0 ≤ U 0 ∧ U 0 ≤ 10 ∧ 1 / 2 ≤ U 1 ∧ U 1 ≤ 5 ∧ 1 / 2 ≤ U 2 ∧ U 2 ≤ 5 / 2 := Iff.rfl

/-- Concrete benchmark user equipment position $U = (6, 2, 2)$ inside the PWE service region. -/
noncomputable def benchmarkUE : Point3D := point3D 6 2 2

theorem benchmarkUE_def : benchmarkUE = point3D 6 2 2 := by rfl

/-- The benchmark UE position $U = (6, 2, 2)$ lies strictly inside the PWE service region
$[0, 10] \times [0.5, 5] \times [0.5, 2.5]$. -/
theorem benchmarkUE_mem_serviceRegion : inPweServiceRegion benchmarkUE := by
  rw [inPweServiceRegion_def, benchmarkUE_def]
  simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
  norm_num

/-- At $\lambda = 1/8$ m, the free-space wavenumber equals $k_0 = 16\pi$ and is strictly
positive. -/
theorem wavenumber_table2Wavelength :
    wavenumber table2Wavelength = 16 * Real.pi ∧ 0 < wavenumber table2Wavelength := by
  rw [wavenumber_def, table2Wavelength_def]; refine ⟨by ring, by positivity⟩

/-- The half field-of-view angle $\Psi_{\mathrm{max}} = 75\pi / 180$ satisfies
$0 < \Psi_{\mathrm{max}} < \pi / 2$ and $\sin(\Psi_{\mathrm{max}}) > 0$. -/
theorem table2HalfFovAngle_bounds_and_sin_pos :
    0 < table2HalfFovAngle ∧ table2HalfFovAngle < Real.pi / 2 ∧
      0 < Real.sin table2HalfFovAngle := by
  rw [table2HalfFovAngle_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow : 0 < 75 * Real.pi / 180 := by positivity
  exact ⟨hlow, by linarith, Real.sin_pos_of_pos_of_lt_pi hlow (by linarith)⟩

/-- The Euclidean distances from $U = (6, 2, 2)$ to the four LeRIS LEDs satisfy
$0 < d_{l,4} < d_{l,3} < d_{l,2} < d_{l,1}$, and in particular are strictly positive and pairwise
distinct ($d_{l,1} \ne d_{l,2}$, $d_{l,1} \ne d_{l,3}$, $d_{l,2} \ne d_{l,4}$). -/
theorem benchmarkUE_lerisLED_distances_strict_order :
    let d1 := euclideanDist benchmarkUE lerisLED1
    let d2 := euclideanDist benchmarkUE lerisLED2
    let d3 := euclideanDist benchmarkUE lerisLED3
    let d4 := euclideanDist benchmarkUE lerisLED4
    0 < d4 ∧ d4 < d3 ∧ d3 < d2 ∧ d2 < d1 ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d4 := by
  intro d1 d2 d3 d4
  have hd4_pos : 0 < d4 := by
    dsimp only [d4]; rw [euclideanDist_eq_sqrt, benchmarkUE_def, lerisLED4_def]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hd43 : d4 < d3 := by
    dsimp only [d4, d3]
    rw [euclideanDist_eq_sqrt, euclideanDist_eq_sqrt, benchmarkUE_def, lerisLED4_def, lerisLED3_def]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd32 : d3 < d2 := by
    dsimp only [d3, d2]
    rw [euclideanDist_eq_sqrt, euclideanDist_eq_sqrt, benchmarkUE_def, lerisLED3_def, lerisLED2_def]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd21 : d2 < d1 := by
    dsimp only [d2, d1]
    rw [euclideanDist_eq_sqrt, euclideanDist_eq_sqrt, benchmarkUE_def, lerisLED2_def, lerisLED1_def]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hd4_pos, hd43, hd32, hd21, ne_of_gt hd21, ne_of_gt (lt_trans hd32 hd21),
    ne_of_gt (lt_trans hd43 hd32)⟩

/-- Helper lemma: for any LED point $L$ on the $xz$-plane ($L\;1 = 0$) with $L \ne (6, 0, 2)$, the
LoS optical channel gain and received LoS optical power at $U = (6, 2, 2)$ under normal arrival
($\psi_a = 0$) are strictly positive. -/
private theorem benchmarkUE_losChannelGain_and_power_pos (L : Point3D) (hLy : L 1 = 0)
    (hL_not_perp : (benchmarkUE 0 - L 0) ^ 2 + (benchmarkUE 2 - L 2) ^ 2 > 0) :
    let d_l := euclideanDist benchmarkUE L
    let ψ_d := departureAngle (benchmarkUE 1) (L 1) d_l
    let h_L := losChannelGain table2DefaultLambertianOrder table2PdArea
      table2OpticalFilterGain d_l ψ_d 0 table2PdRefractiveIndex table2HalfFovAngle
    let P_LoS := losReceivedPower h_L table2OpticalTransmitPower
    0 < d_l ∧ 0 < h_L ∧ 0 < P_LoS := by
  intro d_l ψ_d h_L P_LoS
  have hy_diff : benchmarkUE 1 - L 1 = 2 := by
    rw [hLy, benchmarkUE_def]; simp only [point3D_apply_one]; ring
  have hd_pos : 0 < d_l := by
    dsimp only [d_l]; rw [euclideanDist_eq_sqrt, hy_diff]; apply Real.sqrt_pos.mpr; linarith
  have hdiv_pos : 0 < (benchmarkUE 1 - L 1) / d_l := by rw [hy_diff]; positivity
  have hψd_nonneg : 0 ≤ ψ_d := by
    dsimp only [ψ_d]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  have hψd_low : -(Real.pi / 2) < ψ_d := by linarith [Real.pi_pos]
  have hψd_high : ψ_d < Real.pi / 2 := by
    dsimp only [ψ_d]; rw [departureAngle_def, Real.arccos_lt_pi_div_two]; exact hdiv_pos
  have hfov := table2HalfFovAngle_bounds_and_sin_pos
  have hhL_pos : 0 < h_L :=
    losChannelGain_pos (by rw [table2DefaultLambertianOrder_def]; norm_num)
      (by rw [table2PdArea_def]; norm_num) (by rw [table2OpticalFilterGain_def]; norm_num)
      (ne_of_gt hd_pos) hψd_low hψd_high le_rfl (le_of_lt hfov.1)
      (by linarith [Real.pi_pos]) (by rw [table2PdRefractiveIndex_def]; norm_num)
      (ne_of_gt hfov.2.2)
  have hPLoS_pos : 0 < P_LoS := by
    dsimp only [P_LoS]; rw [losReceivedPower_def, table2OpticalTransmitPower_def]; positivity
  exact ⟨hd_pos, hhL_pos, hPLoS_pos⟩

/-- **Joint Intended-Domain Non-Vacuity on the Indoor PWE Benchmark**: at the concrete UE location
$U = (6, 2, 2) \in [0, 10] \times [0.5, 5] \times [0.5, 2.5]$ with the LeRIS centered at
$O = (5, 0, 1.5)$ and all physical parameters fixed to their benchmark values:
1. All RF and optical constants ($k_0 = 16\pi$, $C_0$, $l_p$, $g_c(0)$, $h_{1,\mathrm{L}}$, and
   $P_{\mathrm{LoS},1}$) are strictly positive;
2. The Euclidean distances $d_{l,1}, d_{l,2}, d_{l,3}, d_{l,4}$ from $U$ to the four LeRIS LEDs are
   strictly positive and pairwise distinct ($d_{l,1} \ne d_{l,2}$, $d_{l,1} \ne d_{l,3}$,
   $d_{l,2} \ne d_{l,4}$);
3. The distance localization error $\Delta d$ at $K_{\mathrm{PWE}} = 100$ is strictly positive and
   strictly less than $d_{l,1}$, and strictly decreases as $K_{\mathrm{PWE}}$ increases from $50$ to
   $100$;
4. The LATC estimated angles $\hat{\theta}_r, \hat{\phi}_r$ lie in $(-\pi/2, \pi/2)$, and
   configuring the LeRIS via `latcInducedPhaseShift` achieves positive effective aperture area and
   exact coherent array power gain $\lvert F(\hat{\theta}_r, \hat{\phi}_r)\rvert^2 = (M N)^2$ across
   the benchmark array sizes $10 \times 10$, $25 \times 25$, and $40 \times 40$. -/
theorem pwe_intended_domain_nonvacuity (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    let d1 := euclideanDist benchmarkUE lerisLED1
    let d2 := euclideanDist benchmarkUE lerisLED2
    let d3 := euclideanDist benchmarkUE lerisLED3
    let d4 := euclideanDist benchmarkUE lerisLED4
    let d_ris := euclideanDist benchmarkUE table1LerisCenter
    let k_0 := wavenumber table2Wavelength
    let C_0 := referencePathLoss table2Wavelength table2RefDistance
    let l_p := totalPathLoss C_0 table2ApRisDistance d_ris
    let g_c0 := concentratorGain table2PdRefractiveIndex table2HalfFovAngle 0
    let h_1L := losChannelGain table2DefaultLambertianOrder table2PdArea
      table2OpticalFilterGain d1 (departureAngle (benchmarkUE 1) (lerisLED1 1) d1) 0
      table2PdRefractiveIndex table2HalfFovAngle
    let P_LoS1 := losReceivedPower h_1L table2OpticalTransmitPower
    let θ_hat := estimatedElevationAngle (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2)
      (table1LerisCenter 0) (table1LerisCenter 2)
    let φ_hat := estimatedAzimuthAngle (benchmarkUE 0) (benchmarkUE 1) (table1LerisCenter 0)
    inPweServiceRegion benchmarkUE ∧
    (k_0 = 16 * Real.pi ∧ 0 < k_0 ∧ 0 < C_0 ∧ 0 < l_p ∧ 0 < g_c0 ∧ 0 < h_1L ∧ 0 < P_LoS1) ∧
    (0 < d4 ∧ d4 < d3 ∧ d3 < d2 ∧ d2 < d1 ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d4) ∧
    (0 < distanceLocalizationError d1 100 table2OpticalNoisePower P_LoS1
        table2DefaultLambertianOrder ∧
      distanceLocalizationError d1 100 table2OpticalNoisePower P_LoS1
        table2DefaultLambertianOrder < d1 ∧
      distanceLocalizationError d1 100 table2OpticalNoisePower P_LoS1
        table2DefaultLambertianOrder <
      distanceLocalizationError d1 50 table2OpticalNoisePower P_LoS1
        table2DefaultLambertianOrder) ∧
    (θ_hat ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      φ_hat ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      0 < risEffectiveArea 10 10 table2ElementGain table2Wavelength ∧
      0 < risEffectiveArea 25 25 table2ElementGain table2Wavelength ∧
      0 < risEffectiveArea 40 40 table2ElementGain table2Wavelength ∧
      Complex.normSq (latcFarFieldSteered 10 10 k_0 table2ElementSize
        (table1LerisCenter 0) (table1LerisCenter 2)
        (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2) ω (fun _ _ ↦ θ_hw_0) θ_hat φ_hat) =
        (100 : ℝ) ^ 2 ∧
      Complex.normSq (latcFarFieldSteered 25 25 k_0 table2ElementSize
        (table1LerisCenter 0) (table1LerisCenter 2)
        (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2) ω (fun _ _ ↦ θ_hw_0) θ_hat φ_hat) =
        (625 : ℝ) ^ 2 ∧
      Complex.normSq (latcFarFieldSteered 40 40 k_0 table2ElementSize
        (table1LerisCenter 0) (table1LerisCenter 2)
        (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2) ω (fun _ _ ↦ θ_hw_0) θ_hat φ_hat) =
        (1600 : ℝ) ^ 2) := by
  intro d1 d2 d3 d4 d_ris k_0 C_0 l_p g_c0 h_1L P_LoS1 θ_hat φ_hat
  have hk0 := wavenumber_table2Wavelength
  have hC0 : 0 < C_0 := referencePathLoss_pos (by rw [table2Wavelength_def]; norm_num)
    (by rw [table2RefDistance_def]; norm_num)
  have hdris : 0 < d_ris := by
    dsimp only [d_ris]; rw [euclideanDist_eq_sqrt, benchmarkUE_def, table1LerisCenter_def]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hlp : 0 < l_p :=
    totalPathLoss_pos (ne_of_gt hC0) (by rw [table2ApRisDistance_def]; norm_num) (ne_of_gt hdris)
  have hfov := table2HalfFovAngle_bounds_and_sin_pos
  have hgc0 : 0 < g_c0 := concentratorGain_pos le_rfl (le_of_lt hfov.1)
    (by rw [table2PdRefractiveIndex_def]; norm_num) (ne_of_gt hfov.2.2)
  have hlos1 := benchmarkUE_losChannelGain_and_power_pos lerisLED1
    (by rw [lerisLED1_def]; simp)
    (by
      rw [benchmarkUE_def, lerisLED1_def]
      simp only [point3D_apply_zero, point3D_apply_two]; norm_num)
  have hPn_nonneg : 0 ≤ table2OpticalNoisePower := by rw [table2OpticalNoisePower_def]; positivity
  have hm2_pos : 0 < table2DefaultLambertianOrder + 2 := by
    rw [table2DefaultLambertianOrder_def]; norm_num
  have herr_bounds := distanceLocalizationError_bounds hlos1.1 (by norm_num : (0 : ℝ) < 100)
    hPn_nonneg hlos1.2.2 hm2_pos
  have herr_anti := distanceLocalizationError_strictAnti_K_opt hlos1.1 hPn_nonneg hlos1.2.2
    hm2_pos (by norm_num : (50 : ℝ) ∈ Set.Ioi 0) (by norm_num : (100 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (50 : ℝ) < 100)
  refine ⟨benchmarkUE_mem_serviceRegion,
    ⟨hk0.1, hk0.2, hC0, hlp, hgc0, hlos1.2.1, hlos1.2.2⟩,
    benchmarkUE_lerisLED_distances_strict_order,
    ⟨herr_bounds.1, herr_bounds.2, herr_anti⟩,
    ⟨estimatedElevationAngle_mem_Ioo _ _ _ _ _, estimatedAzimuthAngle_mem_Ioo _ _ _,
     risEffectiveArea_pos (by norm_num) (by norm_num)
       (by rw [table2ElementGain_def]; norm_num) (by rw [table2Wavelength_def]; norm_num),
     risEffectiveArea_pos (by norm_num) (by norm_num)
       (by rw [table2ElementGain_def]; norm_num) (by rw [table2Wavelength_def]; norm_num),
     risEffectiveArea_pos (by norm_num) (by norm_num)
       (by rw [table2ElementGain_def]; norm_num) (by rw [table2Wavelength_def]; norm_num),
     by dsimp [θ_hat, φ_hat]; rw [normSq_latcFarFieldSteered_aligned]; norm_num,
     by dsimp [θ_hat, φ_hat]; rw [normSq_latcFarFieldSteered_aligned]; norm_num,
     by dsimp [θ_hat, φ_hat]; rw [normSq_latcFarFieldSteered_aligned]; norm_num⟩⟩

/-- **End-to-End LATC Localization-to-Beam-Steering Optimality**: when a user equipment at
$(x_u, y_u, z_u)$ with $y_u > 0$ satisfies the planar RSS equations with four LEDs at
$(x_i, 0, z_i)$ ($i = 1, 2, 3, 4$) under the non-degeneracy conditions $\alpha_1 \ne 1$,
$\xi_2 \ne 0$, and `estZDenominator ≠ 0`, the closed-form RSS estimators
$(\hat{x}, \hat{y}, \hat{z})$ defined by `estimatedZ`, `estimatedX`, and `estimatedY` recover
$(x_u, y_u, z_u)$ and configure the RIS via `latcInducedPhaseShift` to achieve full coherent
far-field power $\lvert F(\theta_u, \phi_u)\rvert^2 = (M N)^2$, maximum RIS gain, and maximum
achievable spectral efficiency. -/
theorem latcEndToEnd_rss_to_beamSteering
    {x_u y_u z_u x_c z_c x_1 z_1 x_2 z_2 x_3 z_3 x_4 z_4 : ℝ}
    {P_o P_r1 P_r2 P_r3 P_r4 m_l A_PD T_f g_c_val ψ_a1 ψ_a2 ψ_a3 ψ_a4 : ℝ}
    (M N : ℕ) (k_0 D : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ)
    (hy : 0 < y_u) (hPo : 0 < P_o)
    (hP1 : 0 < P_r1) (hP2 : 0 < P_r2) (hP3 : 0 < P_r3) (hP4 : 0 < P_r4)
    (hm1 : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hgc : 0 < g_c_val)
    (hcos1 : 0 < Real.cos ψ_a1) (hcos2 : 0 < Real.cos ψ_a2)
    (hcos3 : 0 < Real.cos ψ_a3) (hcos4 : 0 < Real.cos ψ_a4)
    (hrss1 : rssCartesianLHS x_u y_u z_u x_1 0 z_1 m_l =
      rssCartesianRHS P_o P_r1 m_l A_PD T_f g_c_val ψ_a1)
    (hrss2 : rssCartesianLHS x_u y_u z_u x_2 0 z_2 m_l =
      rssCartesianRHS P_o P_r2 m_l A_PD T_f g_c_val ψ_a2)
    (hrss3 : rssCartesianLHS x_u y_u z_u x_3 0 z_3 m_l =
      rssCartesianRHS P_o P_r3 m_l A_PD T_f g_c_val ψ_a3)
    (hrss4 : rssCartesianLHS x_u y_u z_u x_4 0 z_4 m_l =
      rssCartesianRHS P_o P_r4 m_l A_PD T_f g_c_val ψ_a4)
    (hα1 : alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l ≠ 1)
    (hξ2 : xi2 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
      (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) x_1 x_2 x_3 ≠ 0)
    (hdenom : estZDenominator
      (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
      (alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l)
      (xi1 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
        (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) z_1 z_2 z_3)
      (xi2 (alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l)
        (alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l) x_1 x_2 x_3)
      x_1 z_1 x_2 z_2 x_4 z_4 ≠ 0) :
    let α_1 := alphaRatio P_r1 P_r2 ψ_a1 ψ_a2 m_l
    let α_2 := alphaRatio P_r1 P_r3 ψ_a1 ψ_a3 m_l
    let α_3 := alphaRatio P_r1 P_r4 ψ_a1 ψ_a4 m_l
    let ξ_1 := xi1 α_1 α_2 z_1 z_2 z_3
    let ξ_2 := xi2 α_1 α_2 x_1 x_2 x_3
    let ξ_3 := xi3 α_1 α_2 x_1 x_2 x_3 z_1 z_2 z_3
    let z_hat := estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 x_1 z_1 x_2 z_2 x_4 z_4
    let x_hat := estimatedX ξ_1 ξ_2 ξ_3 z_hat
    let y_hat := estimatedY α_1 x_hat z_hat x_1 z_1 x_2 z_2
    let θ_u := estimatedElevationAngle x_u y_u z_u x_c z_c
    let φ_u := estimatedAzimuthAngle x_u y_u x_c
    (x_hat = x_u ∧ y_hat = y_u ∧ z_hat = z_u) ∧
      Complex.normSq (latcFarFieldSteered M N k_0 D x_c z_c x_hat y_hat z_hat
        ω (fun _ _ ↦ θ_hw_0) θ_u φ_u) = ((M : ℝ) * (N : ℝ)) ^ 2 := by
  intro α_1 α_2 α_3 ξ_1 ξ_2 ξ_3 z_hat x_hat y_hat θ_u φ_u
  have hloc := lemma_1_rss_localization hy hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc
    hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4 hα1 hξ2 hdenom
  have hz : z_hat = z_u := hloc.1.symm
  have hx : x_hat = x_u := by dsimp [x_hat]; rw [hz]; exact hloc.2.1.symm
  have hy_eq : y_hat = y_u := by dsimp [y_hat]; rw [hx, hz]; exact hloc.2.2.symm
  refine ⟨⟨hx, hy_eq, hz⟩, ?_⟩
  rw [hx, hy_eq, hz]
  exact normSq_latcFarFieldSteered_aligned M N k_0 D x_c z_c x_u y_u z_u ω θ_hw_0

/-- Helper lemma verifying departure angle field-of-view containment `departureAngle 2 0 d ≤
table2HalfFovAngle` whenever `2 ≤ d` and `d ^ 2 ≤ 16`. -/
private theorem benchmark_departureAngle_le_fov {d : ℝ} (hd_ge : 2 ≤ d) (hd_sq : d ^ 2 ≤ 16) :
    departureAngle 2 0 d ≤ table2HalfFovAngle := by
  have hd_pos : 0 < d := by linarith only [hd_ge]
  have hd_le : d ≤ 4 := by nlinarith only [hd_pos, hd_sq, sq_nonneg (4 - d)]
  rw [departureAngle_def, sub_zero, table2HalfFovAngle_def]
  have hcos_le : Real.cos (75 * Real.pi / 180) ≤ 2 / d := by
    have h1 : Real.cos (75 * Real.pi / 180) ≤ Real.cos (Real.pi / 3) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h1
    have hhalf : 1 / 2 ≤ 2 / d := by rw [div_le_div_iff₀ two_pos hd_pos]; linarith only [hd_le]
    linarith only [h1, hhalf]
  calc
    Real.arccos (2 / d) ≤ Real.arccos (Real.cos (75 * Real.pi / 180)) :=
      Real.arccos_le_arccos hcos_le
    _ = 75 * Real.pi / 180 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- Helper lemma establishing the parallel-plane LoS optical channel properties at
`benchmarkUE = point3D 6 2 2` for a wall LED `L` on `y = 0` with squared distance `s ∈ [4, 16]`. -/
private theorem benchmark_wallLED_los_channel {L : Point3D} (hLy : L 1 = 0) {s : ℝ}
    (hs : (6 - L 0) ^ 2 + 4 + (2 - L 2) ^ 2 = s) (hs_lo : 4 ≤ s) (hs_hi : s ≤ 16) :
    let d := euclideanDist benchmarkUE L
    let ψ := departureAngle (benchmarkUE 1) 0 d
    let P_r := losReceivedPower
      (losChannelGain table2DefaultLambertianOrder table2PdArea
        table2OpticalFilterGain d ψ ψ table2PdRefractiveIndex table2HalfFovAngle)
      table2OpticalTransmitPower
    d ^ 2 = s ∧ 0 < d ∧ benchmarkUE 1 ≤ d ∧ ψ ≤ table2HalfFovAngle ∧
      0 < Real.cos ψ ∧ 0 < P_r ∧
      rssCartesianLHS (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2) (L 0) 0 (L 2)
        table2DefaultLambertianOrder =
      rssCartesianRHS table2OpticalTransmitPower P_r table2DefaultLambertianOrder
        table2PdArea table2OpticalFilterGain
        (table2PdRefractiveIndex ^ 2 / Real.sin table2HalfFovAngle ^ 2) ψ := by
  intro d ψ P_r
  have hyU : benchmarkUE 1 = 2 := by rw [benchmarkUE_def]; simp
  have hsq_coords : (benchmarkUE 0 - L 0) ^ 2 + benchmarkUE 1 ^ 2 + (benchmarkUE 2 - L 2) ^ 2 =
      s := by
    rw [benchmarkUE_def]
    simp only [point3D_apply_zero, point3D_apply_one, point3D_apply_two]
    rw [← hs]
    ring
  have hd_sq : d ^ 2 = s := by
    dsimp [d]; rw [sq_euclideanDist, hLy, sub_zero, hsq_coords]
  have hd_pos : 0 < d := by
    have hnn := euclideanDist_nonneg benchmarkUE L
    nlinarith only [hnn, hd_sq, hs_lo]
  have hy_le_d : benchmarkUE 1 ≤ d := by
    rw [hyU]; nlinarith only [hd_pos, hd_sq, hs_lo, sq_nonneg (d - 2)]
  have hfov : ψ ≤ table2HalfFovAngle := by
    dsimp [ψ]; rw [hyU]; exact benchmark_departureAngle_le_fov (by linarith [hyU, hy_le_d])
      (by linarith only [hd_sq, hs_hi])
  have habs : |benchmarkUE 1 - 0| ≤ d := by
    rw [sub_zero, abs_of_pos (by linarith [hyU])]; exact hy_le_d
  have hcos : 0 < Real.cos ψ := by
    dsimp [ψ]; rw [cos_departureAngle hd_pos habs, sub_zero, hyU]; exact div_pos two_pos hd_pos
  have hfov_b := table2HalfFovAngle_bounds_and_sin_pos
  have hψ_nonneg : 0 ≤ ψ := by dsimp [ψ]; rw [departureAngle_def]; exact Real.arccos_nonneg _
  have hPr_pos : 0 < P_r := by
    dsimp [P_r]; rw [losReceivedPower_def, losChannelGain_def,
      concentratorGain_of_mem_fov table2PdRefractiveIndex table2HalfFovAngle ψ hψ_nonneg hfov]
    have hm1 : 0 < table2DefaultLambertianOrder + 1 := by
      rw [table2DefaultLambertianOrder_def]; norm_num
    have hA : 0 < table2PdArea := by rw [table2PdArea_def]; norm_num
    have hTf : 0 < table2OpticalFilterGain := by rw [table2OpticalFilterGain_def]; norm_num
    have hPo : 0 < table2OpticalTransmitPower := by rw [table2OpticalTransmitPower_def]; norm_num
    have hnc : table2PdRefractiveIndex ≠ 0 := by rw [table2PdRefractiveIndex_def]; norm_num
    have hsin : Real.sin table2HalfFovAngle ≠ 0 := ne_of_gt hfov_b.2.2
    have hrpow : 0 < Real.cos ψ ^ table2DefaultLambertianOrder :=
      Real.rpow_pos_of_pos hcos table2DefaultLambertianOrder
    positivity
  have hrss := rssCartesianLHS_zero_of_losReceivedPower
    (x_u := benchmarkUE 0) (y_u := benchmarkUE 1) (z_u := benchmarkUE 2)
    (x_i := L 0) (z_i := L 2) (d_li := d)
    (P_o := table2OpticalTransmitPower) (P_ri := P_r)
    (m_l := table2DefaultLambertianOrder) (A_PD := table2PdArea)
    (T_f := table2OpticalFilterGain) (n_c := table2PdRefractiveIndex)
    (Ψ_max := table2HalfFovAngle)
    (by linarith [hyU]) (by rw [table2OpticalTransmitPower_def]; norm_num)
    (by rw [table2DefaultLambertianOrder_def]; norm_num)
    (by rw [table2DefaultLambertianOrder_def]; norm_num)
    (by rw [table2PdArea_def]; norm_num) (by rw [table2OpticalFilterGain_def]; norm_num)
    (by rw [table2PdRefractiveIndex_def]; norm_num) (ne_of_gt hfov_b.2.2)
    hd_pos hy_le_d hfov (hsq_coords.trans hd_sq.symm) rfl
  exact ⟨hd_sq, hd_pos, hy_le_d, hfov, hcos, hPr_pos, hrss⟩

/-- **Planar Four-LED RSS Localization Intended-Domain Non-Vacuity**: on the concrete benchmark user
equipment position $U = (6, 2, 2)$ inside the indoor PWE service region and four non-collinear,
non-concyclic wall-mounted LEDs at $L_1 = (4, 0, 1)$, $L_2 = (6, 0, 1)$, $L_3 = (3, 0, 2)$, and
$L_4 = (6, 0, 0)$ on $y = 0$ with Table II optical channel parameters, the actual LoS received
optical powers $P_{r,1}, \dots, P_{r,4}$ are strictly positive, yield squared distance ratios
$\alpha_1 = 9/5$, $\alpha_2 = 9/13$, and $\alpha_3 = 9/8$ satisfying all non-degeneracy
constraints ($\alpha_1 \ne 1$, $\alpha_2 \ne 1$, $\alpha_3 \ne 1$, $\alpha_1 \ne \alpha_3$,
$\xi_2 \ne 0$, and `estZDenominator ≠ 0`), and directly instantiate
`lemma_1_parallel_plane_localization`, `lemma_1_parallel_plane_geometric_recovery`,
`proposition_1_planar_localization_repaired`, and `latcEndToEnd_rss_to_beamSteering` to recover
$U = (6, 2, 2)$ and achieve full coherent array gain $\lvert F(\theta_u, \phi_u)\rvert^2 =
  (M N)^2$. -/
theorem planar_rss_localization_intended_domain_nonvacuity
    (M N : ℕ) (k_0 D : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    let L_1 : Point3D := point3D 4 0 1
    let L_2 : Point3D := point3D 6 0 1
    let L_3 : Point3D := point3D 3 0 2
    let L_4 : Point3D := point3D 6 0 0
    let d_1 := euclideanDist benchmarkUE L_1
    let d_2 := euclideanDist benchmarkUE L_2
    let d_3 := euclideanDist benchmarkUE L_3
    let d_4 := euclideanDist benchmarkUE L_4
    let ψ_1 := departureAngle (benchmarkUE 1) 0 d_1
    let ψ_2 := departureAngle (benchmarkUE 1) 0 d_2
    let ψ_3 := departureAngle (benchmarkUE 1) 0 d_3
    let ψ_4 := departureAngle (benchmarkUE 1) 0 d_4
    let P_r1 := losReceivedPower
      (losChannelGain table2DefaultLambertianOrder table2PdArea
        table2OpticalFilterGain d_1 ψ_1 ψ_1 table2PdRefractiveIndex table2HalfFovAngle)
      table2OpticalTransmitPower
    let P_r2 := losReceivedPower
      (losChannelGain table2DefaultLambertianOrder table2PdArea
        table2OpticalFilterGain d_2 ψ_2 ψ_2 table2PdRefractiveIndex table2HalfFovAngle)
      table2OpticalTransmitPower
    let P_r3 := losReceivedPower
      (losChannelGain table2DefaultLambertianOrder table2PdArea
        table2OpticalFilterGain d_3 ψ_3 ψ_3 table2PdRefractiveIndex table2HalfFovAngle)
      table2OpticalTransmitPower
    let P_r4 := losReceivedPower
      (losChannelGain table2DefaultLambertianOrder table2PdArea
        table2OpticalFilterGain d_4 ψ_4 ψ_4 table2PdRefractiveIndex table2HalfFovAngle)
      table2OpticalTransmitPower
    let α_1 := alphaRatio P_r1 P_r2 ψ_1 ψ_2 table2DefaultLambertianOrder
    let α_2 := alphaRatio P_r1 P_r3 ψ_1 ψ_3 table2DefaultLambertianOrder
    let α_3 := alphaRatio P_r1 P_r4 ψ_1 ψ_4 table2DefaultLambertianOrder
    let ξ_1 := xi1 α_1 α_2 (L_1 2) (L_2 2) (L_3 2)
    let ξ_2 := xi2 α_1 α_2 (L_1 0) (L_2 0) (L_3 0)
    let ξ_3 := xi3 α_1 α_2 (L_1 0) (L_2 0) (L_3 0) (L_1 2) (L_2 2) (L_3 2)
    let z_hat := estimatedZ α_1 α_3 ξ_1 ξ_2 ξ_3 (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_4 0) (L_4 2)
    let x_hat := estimatedX ξ_1 ξ_2 ξ_3 z_hat
    let y_hat := estimatedY α_1 x_hat z_hat (L_1 0) (L_1 2) (L_2 0) (L_2 2)
    inPweServiceRegion benchmarkUE ∧
    (0 < P_r1 ∧ 0 < P_r2 ∧ 0 < P_r3 ∧ 0 < P_r4) ∧
    (α_1 = 9 / 5 ∧ α_2 = 9 / 13 ∧ α_3 = 9 / 8) ∧
    (α_1 ≠ 1 ∧ α_2 ≠ 1 ∧ α_3 ≠ 1 ∧ α_1 ≠ α_3 ∧ ξ_2 ≠ 0 ∧
      estZDenominator α_1 α_3 ξ_1 ξ_2 (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_4 0) (L_4 2) ≠ 0) ∧
    (benchmarkUE 2 = z_hat ∧ benchmarkUE 0 = x_hat ∧ benchmarkUE 1 = y_hat) ∧
    rssRecoveredCoords
      (alphaProp1Exact P_r1 P_r2 table2DefaultLambertianOrder)
      (alphaProp1Exact P_r1 P_r3 table2DefaultLambertianOrder)
      (alphaProp1Exact P_r1 P_r4 table2DefaultLambertianOrder)
      (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_3 0) (L_3 2) (L_4 0) (L_4 2) = benchmarkUE ∧
    (α_1 = alphaProp1Exact P_r1 P_r2 table2DefaultLambertianOrder ∧
      α_2 = alphaProp1Exact P_r1 P_r3 table2DefaultLambertianOrder ∧
      α_3 = alphaProp1Exact P_r1 P_r4 table2DefaultLambertianOrder) ∧
    ((x_hat = benchmarkUE 0 ∧ y_hat = benchmarkUE 1 ∧ z_hat = benchmarkUE 2) ∧
      Complex.normSq (latcFarFieldSteered M N k_0 D
        (table1LerisCenter 0) (table1LerisCenter 2)
        x_hat y_hat z_hat ω (fun _ _ ↦ θ_hw_0)
        (estimatedElevationAngle (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2)
          (table1LerisCenter 0) (table1LerisCenter 2))
        (estimatedAzimuthAngle (benchmarkUE 0) (benchmarkUE 1) (table1LerisCenter 0))) =
        ((M : ℝ) * (N : ℝ)) ^ 2) := by
  intro L_1 L_2 L_3 L_4 d_1 d_2 d_3 d_4 ψ_1 ψ_2 ψ_3 ψ_4 P_r1 P_r2 P_r3 P_r4
    α_1 α_2 α_3 ξ_1 ξ_2 ξ_3 z_hat x_hat y_hat
  have hy1 : L_1 1 = 0 := by simp [L_1]
  have hy2 : L_2 1 = 0 := by simp [L_2]
  have hy3 : L_3 1 = 0 := by simp [L_3]
  have hy4 : L_4 1 = 0 := by simp [L_4]
  have hyU : benchmarkUE 1 = 2 := by rw [benchmarkUE_def]; simp
  obtain ⟨hd1_sq, hd1, hyle1, hfov1, hcos1, hP1, hrss1⟩ :=
    benchmark_wallLED_los_channel hy1 (s := 9) (by simp [L_1]; norm_num) (by norm_num) (by norm_num)
  obtain ⟨hd2_sq, hd2, hyle2, hfov2, hcos2, hP2, hrss2⟩ :=
    benchmark_wallLED_los_channel hy2 (s := 5) (by simp [L_2]; norm_num) (by norm_num) (by norm_num)
  obtain ⟨hd3_sq, hd3, hyle3, hfov3, hcos3, hP3, hrss3⟩ :=
    benchmark_wallLED_los_channel hy3 (s := 13)
      (by simp [L_3]; norm_num) (by norm_num) (by norm_num)
  obtain ⟨hd4_sq, hd4, hyle4, hfov4, hcos4, hP4, hrss4⟩ :=
    benchmark_wallLED_los_channel hy4 (s := 8) (by simp [L_4]; norm_num) (by norm_num) (by norm_num)
  have hfov_b := table2HalfFovAngle_bounds_and_sin_pos
  have hPo : 0 < table2OpticalTransmitPower := by rw [table2OpticalTransmitPower_def]; norm_num
  have hm1 : 0 < table2DefaultLambertianOrder + 1 := by
    rw [table2DefaultLambertianOrder_def]; norm_num
  have hm2 : table2DefaultLambertianOrder + 2 ≠ 0 := by
    rw [table2DefaultLambertianOrder_def]; norm_num
  have hA : 0 < table2PdArea := by rw [table2PdArea_def]; norm_num
  have hTf : 0 < table2OpticalFilterGain := by rw [table2OpticalFilterGain_def]; norm_num
  have hnc : table2PdRefractiveIndex ≠ 0 := by rw [table2PdRefractiveIndex_def]; norm_num
  have hsin : Real.sin table2HalfFovAngle ≠ 0 := ne_of_gt hfov_b.2.2
  have hgc : 0 < table2PdRefractiveIndex ^ 2 / Real.sin table2HalfFovAngle ^ 2 := by positivity
  have hrem12 := remark_3_parallel_plane_alpha hPo hm1 hA hTf (by linarith [hyU])
    hd1 hd2 hyle1 hyle2 hfov1 hfov2 hnc hsin
  have hrem13 := remark_3_parallel_plane_alpha hPo hm1 hA hTf (by linarith [hyU])
    hd1 hd3 hyle1 hyle3 hfov1 hfov3 hnc hsin
  have hrem14 := remark_3_parallel_plane_alpha hPo hm1 hA hTf (by linarith [hyU])
    hd1 hd4 hyle1 hyle4 hfov1 hfov4 hnc hsin
  have hα1_val : α_1 = 9 / 5 := by
    have h := hrem12.1.trans hrem12.2
    rw [div_pow, hd1_sq, hd2_sq] at h; exact h
  have hα2_val : α_2 = 9 / 13 := by
    have h := hrem13.1.trans hrem13.2
    rw [div_pow, hd1_sq, hd3_sq] at h; exact h
  have hα3_val : α_3 = 9 / 8 := by
    have h := hrem14.1.trans hrem14.2
    rw [div_pow, hd1_sq, hd4_sq] at h; exact h
  have hξ2_ne : ξ_2 ≠ 0 := by
    dsimp [ξ_2]; rw [hα1_val, hα2_val, xi2_def]; simp [L_1, L_2, L_3]; norm_num
  have hdenom_ne :
      estZDenominator α_1 α_3 ξ_1 ξ_2 (L_1 0) (L_1 2) (L_2 0) (L_2 2) (L_4 0) (L_4 2) ≠ 0 := by
    dsimp [ξ_1, ξ_2]
    rw [hα1_val, hα2_val, hα3_val, estZDenominator_def, xi1_def, xi2_def]
    simp [L_1, L_2, L_3, L_4]; norm_num
  have hdist12 : d_1 ≠ d_2 := by
    intro heq; have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) heq
    rw [hd1_sq, hd2_sq] at hsq; norm_num at hsq
  have hdet : concyclicDet (L_1 0) (L_1 2) (L_2 0) (L_2 2)
      (L_3 0) (L_3 2) (L_4 0) (L_4 2) ≠ 0 := by
    rw [concyclicDet_eq]; simp [L_1, L_2, L_3, L_4]; norm_num
  have hloc := lemma_1_parallel_plane_localization (by linarith [hyU]) hPo hm1 hm2 hA hTf hnc hsin
    hd1 hd2 hd3 hd4 hyle1 hyle2 hyle3 hyle4 hfov1 hfov2 hfov3 hfov4
    rfl rfl rfl rfl hrss1 hrss2 hrss3 hrss4 hdist12 hξ2_ne hdenom_ne
  dsimp only at hloc
  have hz_eq : benchmarkUE 2 = z_hat := hloc.1
  have hx_eq : benchmarkUE 0 = x_hat := by
    have h := hloc.2.1
    rwa [hz_eq] at h
  have hy_eq : benchmarkUE 1 = y_hat := by
    have h := hloc.2.2
    rwa [hx_eq, hz_eq] at h
  have hgeom := lemma_1_parallel_plane_geometric_recovery hy1 hy2 hy3 hy4 (by linarith [hyU])
    hPo hm1 hA hTf hnc hsin hfov1 hfov2 hfov3 hfov4 hdet hdist12
  dsimp only at hgeom
  have hcos_rat : ∀ {d : ℝ}, 0 < d → benchmarkUE 1 ≤ d →
      Real.cos ψ_1 / Real.cos (departureAngle (benchmarkUE 1) 0 d) = d / d_1 := by
    intro d hd hyle
    have habs1 : |benchmarkUE 1 - 0| ≤ d_1 := by
      rw [sub_zero, abs_of_pos (by linarith [hyU])]; exact hyle1
    have habsd : |benchmarkUE 1 - 0| ≤ d := by
      rw [sub_zero, abs_of_pos (by linarith [hyU])]; exact hyle
    dsimp [ψ_1, d_1]
    rw [cos_departureAngle hd1 habs1, cos_departureAngle hd habsd, sub_zero, hyU]
    have hd1_ne := ne_of_gt hd1; have hd_ne := ne_of_gt hd
    field_simp
  have hprop1 := proposition_1_planar_localization_repaired hy1 hy2 hy3 hy4 (by linarith [hyU])
    hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4
    (hcos_rat hd2 hyle2) (hcos_rat hd3 hyle3) (hcos_rat hd4 hyle4) hdet hdist12
  have hα1_ne : α_1 ≠ 1 := by rw [hα1_val]; norm_num
  have he2e := latcEndToEnd_rss_to_beamSteering
    (x_c := table1LerisCenter 0) (z_c := table1LerisCenter 2)
    M N k_0 D ω θ_hw_0 (by linarith [hyU]) hPo hP1 hP2 hP3 hP4 hm1 hA hTf hgc
    hcos1 hcos2 hcos3 hcos4 hrss1 hrss2 hrss3 hrss4
    hα1_ne hξ2_ne hdenom_ne
  dsimp only at he2e
  change (x_hat = benchmarkUE 0 ∧ y_hat = benchmarkUE 1 ∧ z_hat = benchmarkUE 2) ∧
    Complex.normSq (latcFarFieldSteered M N k_0 D
      (table1LerisCenter 0) (table1LerisCenter 2)
      x_hat y_hat z_hat ω (fun _ _ ↦ θ_hw_0)
      (estimatedElevationAngle (benchmarkUE 0) (benchmarkUE 1) (benchmarkUE 2)
        (table1LerisCenter 0) (table1LerisCenter 2))
      (estimatedAzimuthAngle (benchmarkUE 0) (benchmarkUE 1) (table1LerisCenter 0))) =
      ((M : ℝ) * (N : ℝ)) ^ 2 at he2e
  refine ⟨benchmarkUE_mem_serviceRegion, ⟨hP1, hP2, hP3, hP4⟩, ⟨hα1_val, hα2_val, hα3_val⟩,
    ⟨hα1_ne, by rw [hα2_val]; norm_num, by rw [hα3_val]; norm_num,
     by rw [hα1_val, hα3_val]; norm_num, hξ2_ne, hdenom_ne⟩,
    ⟨hz_eq, hx_eq, hy_eq⟩, hgeom, ⟨hprop1.1, hprop1.2.1, hprop1.2.2.1⟩, he2e⟩

end Papers.arxiv_2412_04989

end
