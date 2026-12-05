module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Alex H. Barnett, Anna-Karin
   Tornberg, "A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility
   Problems", arXiv:2409.04215, https://arxiv.org/abs/2409.04215. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Papers.arxiv_2409_04215.FundamentalSolutions
public import Papers.arxiv_2409_04215.RigidBodyProjectors

/-!
# Accumulation Radius, Error Metrics, and Multi-Ellipsoid Geometry for 3D MFS

This module formalizes, under standard Lean axioms, the spherical-harmonic and Kelvin image
reflection theory governing Method of Fundamental Solutions (MFS) convergence rates on spheres,
the two-way, boundary-integral-reference, and surface-residual relative error metrics, and the
triaxial/spheroidal ellipsoid geometry for multi-body exterior Laplace and Stokes problems in
Broms, Barnett, and Tornberg (`arXiv:2409.04215`).

## Main declarations

* `sum_finrank_sphericalHarmonics_upto`, `bieHarmonicUnknowns_twelve`, `kelvinImageStep`,
  `kelvinImageSeq`, `accRadius`, `inversion_reflect_eq_kelvinImageStep`,
  `inversion_pair_eq_kelvinImageStep`, `tendsto_kelvinImageSeq_accRadius`: spherical-harmonic
  dimension counts, Kelvin spherical-inversion reflections, and image accumulation radius.
* `mfsRateFactor`, `mfsRateFactor_regime_one`, `mfsRateFactor_regime_two`,
  `mfsRateFactor_one_tenth_proxy_invariance`, `mfsRateFactor_one_tenth_nine_tenths`: two-regime
  MFS geometric convergence rate factors and $\delta = 0.1$ benchmark evaluations.
* `twoWayRelError`, `bieRelError`, `bieRelError_le_surrogate_bound`, `surfaceRelResidual`,
  `maxSurfaceRelResidual`: two-way, BIE-reference, and pointwise/grid-maximum surface-residual
  relative error metrics.
* `ellipsoidParam`, `ellipsoidBody`, `ellipsoidSurface`, `frontier_ellipsoidBody`,
  `isDisjointBoundedBodies_ellipsoidBodies`, `typeSEllipsoidBody`, `typeTEllipsoidBody`,
  `demoTypeTCluster_joint_mfs`: Stein–Barnett ellipsoid parameterization, oriented multi-ellipsoid
  exterior geometry, Type S / Type T benchmarks, and multi-orientation MFS cluster witness.

## Source correspondence

* Section 4.1.1, Remark 8 (`\label{r:rate}`, `mfs_mobility.tex`, lines 1323–1345) and Appendix A.1
  (`\label{acc_spheres}`, line 1825): `sum_finrank_sphericalHarmonics_upto`,
  `bieHarmonicUnknowns_twelve`, `kelvinImageStep`, `kelvinImageSeq`, `accRadius`,
  `inversion_reflect_eq_kelvinImageStep`, `inversion_pair_eq_kelvinImageStep`,
  `tendsto_kelvinImageSeq_accRadius`, `accRadius_one_tenth_bounds`,
  `sqrt_accRadius_one_tenth_bounds`, `mfsRateFactor`, `mfsRateFactor_regime_one`,
  `mfsRateFactor_one_tenth_proxy_invariance`, `mfsRateFactor_regime_two`,
  `mfsRateFactor_one_tenth_nine_tenths`.
* Section 4.1.2, eqs. (56)–(57) (`\label{2way}`, lines 1353–1385):
  `twoWayRelError`, `bieRelError`, `twoWayRelError_eq_zero_iff`, `twoWayRelError_smul`,
  `bieRelError_le_surrogate_bound`.
* Section 4.2, eq. (58) (`\label{residual}`, lines 1557–1579, 1722): `surfaceRelResidual`,
  `maxSurfaceRelResidual`, `ellipsoidParam`, `ellipsoidQuad_ellipsoidParam`, `ellipsoidBody`,
  `ellipsoidSurface`, `frontier_ellipsoidBody`, `norm_sub_center_le_of_mem_closure_ellipsoidBody`,
  `isDisjointBoundedBodies_ellipsoidBodies`, `typeSEllipsoidBody`, `typeTEllipsoidBody`,
  `demoTypeTCluster`, `demoTypeTCluster_joint_mfs`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2409_04215

/-! ### Spherical harmonic dimension and Kelvin image accumulation radius -/

/-- Cumulative dimension $\sum_{l=0}^p (2l + 1) = (p + 1)^2$ of 3D spherical harmonics. -/
theorem sum_finrank_sphericalHarmonics_upto (p : ℕ) :
    ∑ l ∈ Finset.range (p + 1),
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) l) = (p + 1) ^ 2 := by
  induction p with
  | zero => simp [TauCeti.Manifold.finrank_sphericalHarmonicLpSubmodule_fin_three]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, TauCeti.Manifold.finrank_sphericalHarmonicLpSubmodule_fin_three]
    ring

/-- Vector spherical-harmonic surface unknown count $(12 + 1)(2 \cdot 12 + 1) = 325$ at $p = 12$. -/
theorem bieHarmonicUnknowns_twelve : (12 + 1) * (2 * 12 + 1) = 325 := by norm_num

/-- Single Kelvin spherical-inversion reflection step $x \mapsto (2 + \delta - x)^{-1}$. -/
def kelvinImageStep (δ x : ℝ) : ℝ := (2 + δ - x)⁻¹
/-- Unapplied definitional equality for `kelvinImageStep`. -/
theorem kelvinImageStep_def : kelvinImageStep = fun δ x ↦ (2 + δ - x)⁻¹ := by rfl
/-- Evaluation formula for `kelvinImageStep`. -/
@[simp, grind =] theorem kelvinImageStep_apply (δ x : ℝ) : kelvinImageStep δ x = (2 + δ - x)⁻¹ := by
  rfl
/-- Strict monotonicity of `kelvinImageStep δ` on $(-\infty, 2 + \delta)$. -/
theorem kelvinImageStep_lt_kelvinImageStep {δ x y : ℝ} (hxy : x < y) (hy : y < 2 + δ) :
    kelvinImageStep δ x < kelvinImageStep δ y := by
  rw [kelvinImageStep_apply, kelvinImageStep_apply]
  exact inv_strictAnti₀ (by linarith) (by linarith)

private lemma twoSphereCenter_eq_smul (δ : ℝ) : (WithLp.toLp 2 ![2 + δ, 0, 0] : Vec3) =
    (2 + δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma inversion_origin_unit_pos_smul {u : ℝ} (hu : 0 < u) :
    EuclideanGeometry.inversion (0 : Vec3) 1 (u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      u⁻¹ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  let e₁ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hdist : dist (u • e₁) (0 : Vec3) = u := by
    rw [dist_zero_right, norm_smul, show ‖e₁‖ = 1 by simp [e₁], mul_one, Real.norm_of_nonneg hu.le]
  rw [EuclideanGeometry.inversion_def]
  change (1 / dist (u • e₁) 0) ^ 2 • (u • e₁ - 0) + 0 = u⁻¹ • e₁
  rw [hdist, sub_zero, add_zero, smul_smul]; congr 1; field_simp [hu.ne']

/-- Single Euclidean inversion in $B(0, 1)$ maps $c_2 - x e_1$ to `kelvinImageStep δ x • e₁`. -/
theorem inversion_reflect_eq_kelvinImageStep {δ x : ℝ} (hx : x < 2 + δ) :
    let c₁ : Vec3 := 0; let c₂ : Vec3 := WithLp.toLp 2 ![2 + δ, 0, 0]
    let e₁ : Vec3 := EuclideanSpace.single 0 1
    EuclideanGeometry.inversion c₁ 1 (c₂ - x • e₁) = kelvinImageStep δ x • e₁ := by
  dsimp only
  have hsub : (WithLp.toLp 2 ![2 + δ, 0, 0] : Vec3) -
      x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
      (2 + δ - x) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rw [twoSphereCenter_eq_smul, sub_smul]
  rw [hsub, inversion_origin_unit_pos_smul (by linarith), kelvinImageStep_apply]

/-- Composing Euclidean spherical inversion in $B(c_2, 1)$ with inversion in $B(0, 1)$ along the
line of centers applies two Kelvin reflection steps. -/
theorem inversion_pair_eq_kelvinImageStep {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ 1) :
    let c₁ : Vec3 := 0; let c₂ : Vec3 := WithLp.toLp 2 ![2 + δ, 0, 0]
    let e₁ : Vec3 := EuclideanSpace.single 0 1
    EuclideanGeometry.inversion c₁ 1 (EuclideanGeometry.inversion c₂ 1 (x • e₁)) =
      kelvinImageStep δ (kelvinImageStep δ x) • e₁ := by
  dsimp only
  let e₁ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let c₂ : Vec3 := WithLp.toLp 2 ![2 + δ, 0, 0]
  have hpos₁ : 0 < 2 + δ - x := by linarith
  have hdiff : x • e₁ - c₂ = (-(2 + δ - x)) • e₁ := by
    dsimp only [c₂]; rw [twoSphereCenter_eq_smul, ← sub_smul]; congr 1; ring
  have hdist : dist (x • e₁) c₂ = 2 + δ - x := by
    rw [dist_eq_norm, hdiff, norm_smul, show ‖e₁‖ = 1 by simp [e₁], mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos hpos₁]
  have hscal : (1 / (2 + δ - x)) ^ 2 * -(2 + δ - x) = -kelvinImageStep δ x := by
    rw [kelvinImageStep_apply]; field_simp [hpos₁.ne']
  have hinv₂ : EuclideanGeometry.inversion c₂ 1 (x • e₁) = c₂ - kelvinImageStep δ x • e₁ := by
    rw [EuclideanGeometry.inversion_def]
    change (1 / dist (x • e₁) c₂) ^ 2 • (x • e₁ - c₂) + c₂ = c₂ - kelvinImageStep δ x • e₁
    rw [hdist, hdiff, smul_smul, hscal, neg_smul, sub_eq_add_neg, add_comm]
  rw [hinv₂]; exact inversion_reflect_eq_kelvinImageStep (by
    rw [kelvinImageStep_apply]; linarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < 2 + δ - x)])

/-- Sequence of Kelvin reflection image positions $r_0 = 0$, $r_{n+1} = (2 + \delta - r_n)^{-1}$. -/
def kelvinImageSeq (δ : ℝ) : ℕ → ℝ | 0 => 0 | n + 1 => kelvinImageStep δ (kelvinImageSeq δ n)
/-- Initial value `kelvinImageSeq δ 0 = 0`. -/
@[simp, grind =] theorem kelvinImageSeq_zero (δ : ℝ) : kelvinImageSeq δ 0 = 0 := by rfl
/-- Recurrence formula for `kelvinImageSeq` at $n + 1$. -/
@[simp, grind =] theorem kelvinImageSeq_succ (δ : ℝ) (n : ℕ) :
    kelvinImageSeq δ (n + 1) = kelvinImageStep δ (kelvinImageSeq δ n) := by rfl

/-- Accumulation radius $R_{\mathrm{acc}}(\delta) = 1 + \delta/2 - \sqrt{\delta + \delta^2/4}$. -/
def accRadius (δ : ℝ) : ℝ := 1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4)
/-- Unapplied definitional equality for `accRadius`. -/
theorem accRadius_def : accRadius = fun δ ↦ 1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4) := by rfl
/-- Evaluation formula for `accRadius`. -/
@[simp, grind =] theorem accRadius_apply (δ : ℝ) :
    accRadius δ = 1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4) := by rfl
/-- Quadratic identity $R_{\mathrm{acc}}(\delta) (2 + \delta - R_{\mathrm{acc}}(\delta)) = 1$. -/
theorem accRadius_mul_two_add_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    accRadius δ * (2 + δ - accRadius δ) = 1 := by
  have hconj : 2 + δ - accRadius δ = 1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4) := by
    rw [accRadius_apply]; ring
  rw [hconj, accRadius_apply]
  calc (1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4)) * (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4))
      = (1 + δ / 2) ^ 2 - (δ + δ ^ 2 / 4) := by
        rw [show (1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4)) * (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4)) =
          (1 + δ / 2) ^ 2 - Real.sqrt (δ + δ ^ 2 / 4) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    _ = 1 := by ring

private lemma accRadius_eq_inv_conj {δ : ℝ} (hδ : 0 ≤ δ) :
    accRadius δ = (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4))⁻¹ := by
  have hprod := accRadius_mul_two_add_sub hδ
  rw [show 2 + δ - accRadius δ = 1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4) by
    rw [accRadius_apply]; ring] at hprod
  exact eq_inv_of_mul_eq_one_left hprod

/-- For $\delta > 0$, `accRadius δ` lies strictly in $(0, 1)$. -/
theorem accRadius_mem_Ioo {δ : ℝ} (hδ : 0 < δ) : 0 < accRadius δ ∧ accRadius δ < 1 := by
  have hsqrt_pos : 0 < Real.sqrt (δ + δ ^ 2 / 4) := Real.sqrt_pos.mpr (by positivity)
  rw [accRadius_eq_inv_conj hδ.le]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
/-- For $\delta \ge 0$, `accRadius δ` is a fixed point of `kelvinImageStep δ`. -/
theorem kelvinImageStep_accRadius {δ : ℝ} (hδ : 0 ≤ δ) :
    kelvinImageStep δ (accRadius δ) = accRadius δ := by
  rw [kelvinImageStep_apply]; exact (eq_inv_of_mul_eq_one_left (accRadius_mul_two_add_sub hδ)).symm
/-- Every Kelvin reflection image satisfies $0 \le r_n < R_{\mathrm{acc}}(\delta)$. -/
theorem kelvinImageSeq_bounds {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 ≤ kelvinImageSeq δ n ∧ kelvinImageSeq δ n < accRadius δ := by
  have hacc := accRadius_mem_Ioo hδ
  induction n with
  | zero => exact ⟨le_rfl, hacc.1⟩
  | succ n ih =>
    rw [kelvinImageSeq_succ]
    have hlt := kelvinImageStep_lt_kelvinImageStep (δ := δ) ih.2 (by linarith)
    rw [kelvinImageStep_accRadius hδ.le] at hlt
    exact ⟨by rw [kelvinImageStep_apply]; exact inv_nonneg.mpr (by linarith [ih.2]), hlt⟩
/-- Composing the two Euclidean inversions advances `kelvinImageSeq` and fixes `accRadius`. -/
theorem inversion_pair_kelvinImageSeq {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    let c₁ : Vec3 := 0; let c₂ : Vec3 := WithLp.toLp 2 ![2 + δ, 0, 0]
    let e₁ : Vec3 := EuclideanSpace.single 0 1
    EuclideanGeometry.inversion c₁ 1 (EuclideanGeometry.inversion c₂ 1 (kelvinImageSeq δ n • e₁)) =
      kelvinImageSeq δ (n + 2) • e₁ ∧
    EuclideanGeometry.inversion c₁ 1 (EuclideanGeometry.inversion c₂ 1 (accRadius δ • e₁)) =
      accRadius δ • e₁ := by
  dsimp only
  have hle := ((kelvinImageSeq_bounds hδ n).2.trans (accRadius_mem_Ioo hδ).2).le
  exact ⟨by rw [inversion_pair_eq_kelvinImageStep hδ hle, ← kelvinImageSeq_succ,
    ← kelvinImageSeq_succ], by rw [inversion_pair_eq_kelvinImageStep hδ (accRadius_mem_Ioo hδ).2.le,
      kelvinImageStep_accRadius hδ.le, kelvinImageStep_accRadius hδ.le]⟩
/-- For $\delta > 0$, `kelvinImageSeq δ` is strictly increasing. -/
theorem strictMono_kelvinImageSeq {δ : ℝ} (hδ : 0 < δ) : StrictMono (kelvinImageSeq δ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero => simp [kelvinImageStep_apply]; linarith
  | succ n ih =>
    simpa only [kelvinImageSeq_succ] using kelvinImageStep_lt_kelvinImageStep (δ := δ) ih
      (by linarith [(kelvinImageSeq_bounds hδ (n + 1)).2, (accRadius_mem_Ioo hδ).2])
/-- For $\delta > 0$, `kelvinImageSeq δ` converges to `accRadius δ` as $n \to \infty$. -/
theorem tendsto_kelvinImageSeq_accRadius {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (kelvinImageSeq δ) Filter.atTop (nhds (accRadius δ)) := by
  have hbdd : BddAbove (Set.range (kelvinImageSeq δ)) :=
    ⟨accRadius δ, by rintro _ ⟨n, rfl⟩; exact (kelvinImageSeq_bounds hδ n).2.le⟩
  let L : ℝ := ⨆ n, kelvinImageSeq δ n
  have hlim : Tendsto (kelvinImageSeq δ) atTop (nhds L) :=
    tendsto_atTop_ciSup (strictMono_kelvinImageSeq hδ).monotone hbdd
  have hL_le : L ≤ accRadius δ := ciSup_le fun n ↦ (kelvinImageSeq_bounds hδ n).2.le
  have hacc := accRadius_mem_Ioo hδ
  have hdenom_ne : 2 + δ - L ≠ 0 := by linarith
  have hcont : ContinuousAt (kelvinImageStep δ) L := by
    rw [kelvinImageStep_def]; exact (continuousAt_const.sub continuousAt_id).inv₀ hdenom_ne
  have hfix : kelvinImageStep δ L = L :=
    tendsto_nhds_unique (hcont.tendsto.comp hlim) ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  have hquadL : L * (2 + δ - L) = 1 := by
    have h1 := inv_mul_cancel₀ hdenom_ne; rwa [← kelvinImageStep_apply, hfix] at h1
  have hdiff : (L - accRadius δ) * ((2 + δ) - (L + accRadius δ)) =
      L * (2 + δ - L) - accRadius δ * (2 + δ - accRadius δ) := by ring
  rw [hquadL, accRadius_mul_two_add_sub hδ.le, sub_self] at hdiff
  rwa [← sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith))]
/-- Strict decrease of `accRadius` with respect to particle gap $\delta$ on $(0, \infty)$. -/
theorem accRadius_lt_accRadius {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hlt : δ₁ < δ₂) :
    accRadius δ₂ < accRadius δ₁ := by
  have h₂ : 0 < δ₂ := hδ₁.trans hlt
  rw [accRadius_eq_inv_conj h₂.le, accRadius_eq_inv_conj hδ₁.le]
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hδ₁, abs_of_pos h₂]; exact hlt)
  have hsqrt_lt : Real.sqrt (δ₁ + δ₁ ^ 2 / 4) < Real.sqrt (δ₂ + δ₂ ^ 2 / 4) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact inv_strictAnti₀ (by linarith [Real.sqrt_nonneg (δ₁ + δ₁ ^ 2 / 4)]) (by linarith)
/-- Contact limit $\lim_{\delta \to 0^+} R_{\mathrm{acc}}(\delta) = 1$. -/
theorem tendsto_accRadius_nhdsGT_zero :
    Filter.Tendsto accRadius (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous accRadius := by
    rw [accRadius_def]; exact (continuous_const.add (continuous_id.div_const 2)).sub
      (Real.continuous_sqrt.comp (continuous_id.add ((continuous_id.pow 2).div_const 4)))
  simpa [accRadius_apply] using
    (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
/-- Numerical benchmark enclosure $0.72 < R_{\mathrm{acc}}(0.1) < 0.74$ at gap $\delta = 1/10$. -/
theorem accRadius_one_tenth_bounds :
    72 / 100 < accRadius (1 / 10) ∧ accRadius (1 / 10) < 74 / 100 := by
  have hval : accRadius (1 / 10) = 21 / 20 - Real.sqrt (41 / 400) := by
    rw [accRadius_apply]; congr 1 <;> norm_num
  have hsqrt_ub : Real.sqrt (41 / 400) < 33 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_lb : 31 / 100 < Real.sqrt (41 / 400) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [hval]; exact ⟨by linarith, by linarith⟩
/-- Benchmark enclosure $0.85 < \sqrt{R_{\mathrm{acc}}(0.1)} < 0.86$ at $\delta = 1/10$. -/
theorem sqrt_accRadius_one_tenth_bounds :
    85 / 100 < Real.sqrt (accRadius (1 / 10)) ∧ Real.sqrt (accRadius (1 / 10)) < 86 / 100 := by
  have hval : accRadius (1 / 10) = 21 / 20 - Real.sqrt (41 / 400) := by
    rw [accRadius_apply]; congr 1 <;> norm_num
  have h_ub : Real.sqrt (41 / 400) < 21 / 20 - (85 / 100 : ℝ) ^ 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h_lb : 21 / 20 - (86 / 100 : ℝ) ^ 2 < Real.sqrt (41 / 400) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

/-! ### Two-regime MFS convergence rate factor -/

/-- Two-regime MFS geometric convergence rate factor $\max(R_{\mathrm{acc}}(\delta), R_p^2)^p$. -/
def mfsRateFactor (δ Rp : ℝ) (p : ℕ) : ℝ := (max (accRadius δ) (Rp ^ 2)) ^ p
/-- Unapplied definitional equality for `mfsRateFactor`. -/
theorem mfsRateFactor_def : mfsRateFactor = fun δ Rp p ↦ (max (accRadius δ) (Rp ^ 2)) ^ p := by rfl
/-- Evaluation formula for `mfsRateFactor`. -/
@[simp, grind =] theorem mfsRateFactor_apply (δ Rp : ℝ) (p : ℕ) :
    mfsRateFactor δ Rp p = (max (accRadius δ) (Rp ^ 2)) ^ p := by rfl
/-- Singularity-dominated regime $R_p^2 < R_{\mathrm{acc}}(\delta)$: rate $R_{\mathrm{acc}}^p$. -/
theorem mfsRateFactor_regime_one {δ Rp : ℝ} (h : Rp ^ 2 < accRadius δ) (p : ℕ) :
    mfsRateFactor δ Rp p = (accRadius δ) ^ p := by rw [mfsRateFactor_apply, max_eq_left h.le]
/-- At $\delta = 1/10$, proxy radii $R_p = 7/10$ and $R_p = 8/10$ yield identical rate factors. -/
theorem mfsRateFactor_one_tenth_proxy_invariance (p : ℕ) :
    mfsRateFactor (1 / 10) (7 / 10) p = (accRadius (1 / 10)) ^ p ∧
      mfsRateFactor (1 / 10) (7 / 10) p = mfsRateFactor (1 / 10) (8 / 10) p := by
  have hacc := accRadius_one_tenth_bounds.1
  rw [mfsRateFactor_regime_one (by linarith) p, mfsRateFactor_regime_one (by linarith) p]
  exact ⟨rfl, rfl⟩
/-- Aliasing-dominated regime $R_{\mathrm{acc}}(\delta) \le R_p^2$: rate $R_p^{2p}$. -/
theorem mfsRateFactor_regime_two {δ Rp : ℝ} (h : accRadius δ ≤ Rp ^ 2) (p : ℕ) :
    mfsRateFactor δ Rp p = Rp ^ (2 * p) := by rw [mfsRateFactor_apply, max_eq_right h, pow_mul]
/-- At $\delta = 1/10$, proxy radius $R_p = 9/10$ enters the aliasing-dominated regime. -/
theorem mfsRateFactor_one_tenth_nine_tenths (p : ℕ) : accRadius (1 / 10) < (9 / 10 : ℝ) ^ 2 ∧
    mfsRateFactor (1 / 10) (9 / 10) p = (9 / 10 : ℝ) ^ (2 * p) := by
  have hlt : accRadius (1 / 10) < (9 / 10 : ℝ) ^ 2 := by linarith [accRadius_one_tenth_bounds.2]
  exact ⟨hlt, mfsRateFactor_regime_two hlt.le p⟩

/-! ### Two-way, BIE reference, and relative surface residual error metrics -/

/-- Relative $\ell^\infty$ two-way rigid-body velocity error. -/
def twoWayRelError {P : ℕ} (U U_ref : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) : ℝ := ‖U - U_ref‖ / ‖U_ref‖
/-- Unapplied definitional equality for `twoWayRelError`. -/
theorem twoWayRelError_def {P : ℕ} :
    twoWayRelError (P := P) = fun U U_ref ↦ ‖U - U_ref‖ / ‖U_ref‖ := by rfl
/-- Evaluation formula for `twoWayRelError`. -/
@[simp, grind =] theorem twoWayRelError_apply {P : ℕ} (U U_ref : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    twoWayRelError U U_ref = ‖U - U_ref‖ / ‖U_ref‖ := by rfl
/-- Relative $\ell^\infty$ BIE reference velocity error. -/
def bieRelError {P : ℕ} (U U_bie : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) : ℝ := ‖U - U_bie‖ / ‖U_bie‖
/-- Unapplied definitional equality for `bieRelError`. -/
theorem bieRelError_def {P : ℕ} :
    bieRelError (P := P) = fun U U_bie ↦ ‖U - U_bie‖ / ‖U_bie‖ := by rfl
/-- Evaluation formula for `bieRelError`. -/
@[simp, grind =] theorem bieRelError_apply {P : ℕ} (U U_bie : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    bieRelError U U_bie = ‖U - U_bie‖ / ‖U_bie‖ := by rfl
/-- Nonnegativity of `twoWayRelError`. -/
theorem twoWayRelError_nonneg {P : ℕ} (U U_ref : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    0 ≤ twoWayRelError U U_ref := by
  rw [twoWayRelError_apply]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- Guarded zero characterization of `twoWayRelError` when `U_ref ≠ 0`. -/
theorem twoWayRelError_eq_zero_iff {P : ℕ} {U U_ref : Fin P × (Fin 3 ⊕ Fin 3) → ℝ}
    (hU_ref : U_ref ≠ 0) : twoWayRelError U U_ref = 0 ↔ U = U_ref := by
  rw [twoWayRelError_apply, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hU_ref, Or.inl⟩
/-- Nonzero scalar-multiplication invariance of `twoWayRelError`. -/
theorem twoWayRelError_smul {P : ℕ} {c : ℝ} (hc : c ≠ 0)
    (U U_ref : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    twoWayRelError (c • U) (c • U_ref) = twoWayRelError U U_ref := by
  rw [twoWayRelError_apply, twoWayRelError_apply, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- Surrogate validation triangle inequality bounding `bieRelError U U_bie` via `twoWayRelError`. -/
theorem bieRelError_le_surrogate_bound {P : ℕ} {U U_ref U_bie : Fin P × (Fin 3 ⊕ Fin 3) → ℝ}
    (hU_ref : U_ref ≠ 0) (hU_bie : U_bie ≠ 0) : bieRelError U U_bie ≤
      (‖U_ref‖ / ‖U_bie‖) * twoWayRelError U U_ref + bieRelError U_ref U_bie := by
  have href_ne : ‖U_ref‖ ≠ 0 := norm_ne_zero_iff.mpr hU_ref
  have hbie_pos : 0 < ‖U_bie‖ := norm_pos_iff.mpr hU_bie
  rw [bieRelError_apply, twoWayRelError_apply, bieRelError_apply, show (‖U_ref‖ / ‖U_bie‖) *
    (‖U - U_ref‖ / ‖U_ref‖) = ‖U - U_ref‖ / ‖U_bie‖ by field_simp [href_ne, hbie_pos.ne'],
    ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub U U_ref U_bie) hbie_pos.le

/-- Pointwise relative Euclidean surface residual $\|u(x) - g(x)\|_2 / \|g(x)\|_2$. -/
def surfaceRelResidual (u g : Vec3 → Vec3) (x : Vec3) : ℝ := ‖u x - g x‖ / ‖g x‖
/-- Unapplied definitional equality for `surfaceRelResidual`. -/
theorem surfaceRelResidual_def : surfaceRelResidual = fun u g x ↦ ‖u x - g x‖ / ‖g x‖ := by rfl
/-- Evaluation formula for `surfaceRelResidual`. -/
@[simp, grind =] theorem surfaceRelResidual_apply (u g : Vec3 → Vec3) (x : Vec3) :
    surfaceRelResidual u g x = ‖u x - g x‖ / ‖g x‖ := by rfl
/-- Nonnegativity of `surfaceRelResidual`. -/
theorem surfaceRelResidual_nonneg (u g : Vec3 → Vec3) (x : Vec3) :
    0 ≤ surfaceRelResidual u g x := by
  rw [surfaceRelResidual_apply]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- Guarded zero characterization of `surfaceRelResidual` when `g x ≠ 0`. -/
theorem surfaceRelResidual_eq_zero_iff {u g : Vec3 → Vec3} {x : Vec3} (hg : g x ≠ 0) :
    surfaceRelResidual u g x = 0 ↔ u x = g x := by
  rw [surfaceRelResidual_apply, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hg, Or.inl⟩
/-- Maximum relative surface residual across a finite test grid `pts` ($0$ on $\emptyset$). -/
def maxSurfaceRelResidual (pts : Finset Vec3) (u g : Vec3 → Vec3) : ℝ :=
  if h : pts.Nonempty then pts.sup' h (surfaceRelResidual u g) else 0
/-- Unapplied definitional equality for `maxSurfaceRelResidual`. -/
theorem maxSurfaceRelResidual_def : maxSurfaceRelResidual = fun pts u g ↦
    if h : pts.Nonempty then pts.sup' h (surfaceRelResidual u g) else 0 := by rfl
/-- Evaluation of `maxSurfaceRelResidual` on a nonempty finite test grid. -/
theorem maxSurfaceRelResidual_of_nonempty {pts : Finset Vec3} (h : pts.Nonempty)
    (u g : Vec3 → Vec3) : maxSurfaceRelResidual pts u g = pts.sup' h (surfaceRelResidual u g) := by
  simp [maxSurfaceRelResidual, h]
/-- Pointwise dominance of `maxSurfaceRelResidual` over every grid point $x \in \mathrm{pts}$. -/
theorem le_maxSurfaceRelResidual {pts : Finset Vec3} {x : Vec3} (hx : x ∈ pts)
    (u g : Vec3 → Vec3) : surfaceRelResidual u g x ≤ maxSurfaceRelResidual pts u g := by
  rw [maxSurfaceRelResidual_of_nonempty ⟨x, hx⟩]; exact Finset.le_sup' (surfaceRelResidual u g) hx
/-- Guarded zero characterization of `maxSurfaceRelResidual` on a nonempty test grid. -/
theorem maxSurfaceRelResidual_eq_zero_iff {pts : Finset Vec3} (h : pts.Nonempty)
    {u g : Vec3 → Vec3} (hg : ∀ x ∈ pts, g x ≠ 0) :
    maxSurfaceRelResidual pts u g = 0 ↔ ∀ x ∈ pts, u x = g x := by
  rw [maxSurfaceRelResidual_of_nonempty h]
  refine ⟨fun h0 x hx ↦ (surfaceRelResidual_eq_zero_iff (hg x hx)).mp
    (le_antisymm ((Finset.le_sup' (surfaceRelResidual u g) hx).trans_eq h0)
      (surfaceRelResidual_nonneg u g x)), fun hall ↦ ?_⟩
  have hzero : ∀ x ∈ pts, surfaceRelResidual u g x = 0 :=
    fun x hx ↦ (surfaceRelResidual_eq_zero_iff (hg x hx)).mpr (hall x hx)
  exact le_antisymm ((Finset.sup'_le_iff h _).mpr fun x hx ↦ (hzero x hx).le)
    (by obtain ⟨x, hx⟩ := h; exact (hzero x hx) ▸ Finset.le_sup' (surfaceRelResidual u g) hx)

/-! ### Triaxial and spheroidal ellipsoid geometry -/

/-- Stein–Barnett Cartesian surface parameterization of a reference ellipsoid. -/
def ellipsoidParam (a b c s t : ℝ) : Vec3 := WithLp.toLp 2
  ![a * Real.sqrt (1 - t ^ 2) * Real.cos s, b * Real.sqrt (1 - t ^ 2) * Real.sin s, c * t]
/-- Unapplied definitional equality for `ellipsoidParam`. -/
theorem ellipsoidParam_def : ellipsoidParam = fun a b c s t ↦ WithLp.toLp 2
    ![a * Real.sqrt (1 - t ^ 2) * Real.cos s, b * Real.sqrt (1 - t ^ 2) * Real.sin s, c * t] := by
  rfl
/-- First Cartesian coordinate of `ellipsoidParam`. -/
@[simp, grind =] theorem ellipsoidParam_zero (a b c s t : ℝ) :
    ellipsoidParam a b c s t 0 = a * Real.sqrt (1 - t ^ 2) * Real.cos s := by rfl
/-- Second Cartesian coordinate of `ellipsoidParam`. -/
@[simp, grind =] theorem ellipsoidParam_one (a b c s t : ℝ) :
    ellipsoidParam a b c s t 1 = b * Real.sqrt (1 - t ^ 2) * Real.sin s := by rfl
/-- Third Cartesian coordinate of `ellipsoidParam`. -/
@[simp, grind =] theorem ellipsoidParam_two (a b c s t : ℝ) :
    ellipsoidParam a b c s t 2 = c * t := by rfl

/-- For nonzero semiaxes $(a, b, c)$ and $t \in [-1, 1]$, `ellipsoidParam` satisfies
`TauCeti.Manifold.ellipsoidQuad a b c = 1` and lies in `TauCeti.Manifold.EllipsoidSet a b c`. -/
theorem ellipsoidQuad_ellipsoidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    TauCeti.Manifold.ellipsoidQuad a b c (ellipsoidParam a b c s t) = 1 ∧
      ellipsoidParam a b c s t ∈ TauCeti.Manifold.EllipsoidSet a b c := by
  have ht2 : 0 ≤ 1 - t ^ 2 := by
    linarith [sq_le_sq.mpr (show |t| ≤ |1| by rw [abs_one]; exact abs_le.mpr ht)]
  have hquad : TauCeti.Manifold.ellipsoidQuad a b c (ellipsoidParam a b c s t) = 1 := by
    rw [TauCeti.Manifold.ellipsoidQuad_def, ellipsoidParam_zero, ellipsoidParam_one,
      ellipsoidParam_two]
    calc (a * Real.sqrt (1 - t ^ 2) * Real.cos s / a) ^ 2 +
            (b * Real.sqrt (1 - t ^ 2) * Real.sin s / b) ^ 2 + (c * t / c) ^ 2
        = Real.sqrt (1 - t ^ 2) ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) + t ^ 2 := by
          field_simp [ha, hb, hc]
      _ = 1 := by rw [Real.sq_sqrt ht2, Real.cos_sq_add_sin_sq]; ring
  exact ⟨hquad, (TauCeti.Manifold.mem_ellipsoidSet_iff a b c _).mpr hquad⟩

/-- Open interior of an oriented ellipsoid with semiaxes $(a, b, c)$, rotation $R$, and `center`. -/
def ellipsoidBody (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) : Set Vec3 :=
  {x | TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) < 1}
/-- Unfolding equality for `ellipsoidBody`. -/
theorem ellipsoidBody_def (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) :
    ellipsoidBody a b c R center = {x | TauCeti.Manifold.ellipsoidQuad a b c
      (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) < 1} := by rfl
/-- Membership characterization for `ellipsoidBody`. -/
@[simp, grind =] theorem mem_ellipsoidBody_iff {a b c : ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    {center x : Vec3} : x ∈ ellipsoidBody a b c R center ↔
      TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) < 1 := by rfl

/-- Surface of an oriented ellipsoid with semiaxes $(a, b, c)$, rotation $R$, and `center`. -/
def ellipsoidSurface (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) : Set Vec3 :=
  {x | TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) = 1}
/-- Unfolding equality for `ellipsoidSurface`. -/
theorem ellipsoidSurface_def (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) :
    ellipsoidSurface a b c R center = {x | TauCeti.Manifold.ellipsoidQuad a b c
      (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) = 1} := by rfl
/-- Membership characterization for `ellipsoidSurface`. -/
@[simp, grind =] theorem mem_ellipsoidSurface_iff {a b c : ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    {center x : Vec3} : x ∈ ellipsoidSurface a b c R center ↔
      TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) = 1 := by rfl
/-- At $R = 1$ and `center = 0`, `ellipsoidSurface` equals `TauCeti.Manifold.EllipsoidSet`. -/
@[simp] theorem ellipsoidSurface_one_zero (a b c : ℝ) :
    ellipsoidSurface a b c 1 0 = TauCeti.Manifold.EllipsoidSet a b c := by
  ext x; simp [TauCeti.Manifold.mem_ellipsoidSet_iff]

/-- Rotating by $R \in \mathrm{O}(3)$ and translating `ellipsoidParam` lands on
`ellipsoidSurface`. -/
theorem rotated_ellipsoidParam_mem_ellipsoidSurface {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (center : Vec3) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    center + WithLp.toLp 2 (R *ᵥ (ellipsoidParam a b c s t).ofLp) ∈
      ellipsoidSurface a b c R center := by
  rw [mem_ellipsoidSurface_iff, add_sub_cancel_left]
  change TauCeti.Manifold.ellipsoidQuad a b c
    (WithLp.toLp 2 (Rᵀ *ᵥ (R *ᵥ (ellipsoidParam a b c s t).ofLp))) = 1
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR, Matrix.one_mulVec]
  exact (ellipsoidQuad_ellipsoidParam ha hb hc s ht).1

private lemma continuous_ellipsoidQuad_rot (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (center : Vec3) : Continuous fun x : Vec3 ↦
      TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) := by
  have hsub : ∀ j : Fin 3, Continuous fun x : Vec3 ↦ (x - center) j :=
    fun j ↦ (PiLp.continuous_apply 2 _ j).comp (continuous_id.sub continuous_const)
  have hcoord : ∀ i : Fin 3, Continuous fun x : Vec3 ↦ (Rᵀ *ᵥ (x - center).ofLp) i := fun i ↦ by
    rw [show (fun x : Vec3 ↦ (Rᵀ *ᵥ (x - center).ofLp) i) = fun x : Vec3 ↦
      R 0 i * (x - center) 0 + R 1 i * (x - center) 1 + R 2 i * (x - center) 2 by
        ext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    exact ((continuous_const.mul (hsub 0)).add (continuous_const.mul (hsub 1))).add
      (continuous_const.mul (hsub 2))
  rw [show (fun x : Vec3 ↦
      TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp))) =
      fun x : Vec3 ↦ ((Rᵀ *ᵥ (x - center).ofLp) 0 / a) ^ 2 +
        ((Rᵀ *ᵥ (x - center).ofLp) 1 / b) ^ 2 + ((Rᵀ *ᵥ (x - center).ofLp) 2 / c) ^ 2 by
      ext x; exact TauCeti.Manifold.ellipsoidQuad_def a b c _]
  exact ((((hcoord 0).div_const a).pow 2).add (((hcoord 1).div_const b).pow 2)).add
    (((hcoord 2).div_const c).pow 2)

private lemma ellipsoidQuad_radial_scale (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (center x : Vec3) (r : ℝ) : TauCeti.Manifold.ellipsoidQuad a b c
        (WithLp.toLp 2 (Rᵀ *ᵥ ((center + r • (x - center)) - center).ofLp)) =
      r ^ 2 * TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) := by
  rw [add_sub_cancel_left]
  have hsmul : (r • (x - center)).ofLp = r • (x - center).ofLp := rfl
  rw [hsmul, Matrix.mulVec_smul, TauCeti.Manifold.ellipsoidQuad_def,
    TauCeti.Manifold.ellipsoidQuad_def]
  change (r * (Rᵀ *ᵥ (x - center).ofLp) 0 / a) ^ 2 + (r * (Rᵀ *ᵥ (x - center).ofLp) 1 / b) ^ 2 +
      (r * (Rᵀ *ᵥ (x - center).ofLp) 2 / c) ^ 2 = _; ring

/-- Every `ellipsoidBody` is open in $\mathbb{R}^3$. -/
theorem isOpen_ellipsoidBody (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) :
    IsOpen (ellipsoidBody a b c R center) := by
  rw [ellipsoidBody_def]
  exact isOpen_lt (continuous_ellipsoidQuad_rot a b c R center) continuous_const
/-- The center `center` belongs to `ellipsoidBody a b c R center`. -/
theorem center_mem_ellipsoidBody (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) :
    center ∈ ellipsoidBody a b c R center := by
  rw [mem_ellipsoidBody_iff, sub_self]
  have h0 : (0 : Vec3).ofLp = 0 := rfl
  rw [h0, Matrix.mulVec_zero, TauCeti.Manifold.ellipsoidQuad_def]
  change (0 / a) ^ 2 + (0 / b) ^ 2 + (0 / c) ^ 2 < 1; norm_num
/-- Exact closure characterization of `ellipsoidBody`. -/
theorem closure_ellipsoidBody (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) :
    closure (ellipsoidBody a b c R center) =
      {x | TauCeti.Manifold.ellipsoidQuad a b c (WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp)) ≤ 1} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx ↦ le_of_lt (mem_ellipsoidBody_iff.mp hx))
      (isClosed_le (continuous_ellipsoidQuad_rot a b c R center) continuous_const)
  · intro x hx
    let seq : ℕ → Vec3 := fun n ↦ center + (1 - ((n : ℝ) + 2)⁻¹) • (x - center)
    have hmem : ∀ n : ℕ, seq n ∈ ellipsoidBody a b c R center := fun n ↦ by
      rw [mem_ellipsoidBody_iff]; dsimp only [seq]; rw [ellipsoidQuad_radial_scale]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hr_nn : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
        linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)]
      have hr2_lt : (1 - ((n : ℝ) + 2)⁻¹) ^ 2 < 1 ^ 2 := sq_lt_sq.mpr
        (by rw [abs_of_nonneg hr_nn, abs_one]; exact sub_lt_self 1 (inv_pos.mpr hn_pos))
      linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (1 - ((n : ℝ) + 2)⁻¹))]
    have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have htend_r : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub htend_inv
    have htend_seq : Tendsto seq atTop (nhds x) := by
      have h := (tendsto_const_nhds (x := center)).add (htend_r.smul_const (x - center))
      rwa [one_smul, add_sub_cancel] at h
    exact mem_closure_of_tendsto htend_seq (Filter.Eventually.of_forall hmem)
/-- Exact frontier characterization of `ellipsoidBody` as `ellipsoidSurface`. -/
theorem frontier_ellipsoidBody (a b c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) :
    frontier (ellipsoidBody a b c R center) = ellipsoidSurface a b c R center ∧
      ellipsoidSurface a b c R center ⊆ closure (ellipsoidBody a b c R center) := by
  have hfr : frontier (ellipsoidBody a b c R center) = ellipsoidSurface a b c R center := by
    rw [frontier, closure_ellipsoidBody, (isOpen_ellipsoidBody a b c R center).interior_eq]; ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_ellipsoidBody_iff, mem_ellipsoidSurface_iff,
      not_lt]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩
  exact ⟨hfr, hfr ▸ frontier_subset_closure⟩
/-- Bounding-sphere radius inequality for `closure (ellipsoidBody a b c R center)`. -/
theorem norm_sub_center_le_of_mem_closure_ellipsoidBody {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {center x : Vec3} (hx : x ∈ closure (ellipsoidBody a b c R center)) :
    ‖x - center‖ ≤ max a (max b c) := by
  rw [closure_ellipsoidBody, mem_ofPred_eq] at hx
  let y : Vec3 := WithLp.toLp 2 (Rᵀ *ᵥ (x - center).ofLp); let M : ℝ := max a (max b c)
  have haM : a ≤ M := le_max_left a (max b c)
  have hbM : b ≤ M := (le_max_left b c).trans (le_max_right a (max b c))
  have hcM : c ≤ M := (le_max_right b c).trans (le_max_right a (max b c))
  have hM_nn : 0 ≤ M := ha.le.trans haM
  have hnorm_eq : ‖y‖ ^ 2 = ‖x - center‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    change (Rᵀ *ᵥ (x - center).ofLp) ⬝ᵥ (Rᵀ *ᵥ (x - center).ofLp) =
      (x - center).ofLp ⬝ᵥ (x - center).ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
      Matrix.vecMul_vecMul, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR, Matrix.vecMul_one]
  have hy_sq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hcoord : ∀ {u s : ℝ}, 0 < s → s ≤ M → u ^ 2 ≤ M ^ 2 * (u / s) ^ 2 := fun {u s} hs hsM ↦ by
    have hs2 : s ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hs, abs_of_nonneg hM_nn]; exact hsM)
    calc u ^ 2 = s ^ 2 * (u / s) ^ 2 := by field_simp [hs.ne']
      _ ≤ M ^ 2 * (u / s) ^ 2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
  have h0 := hcoord (u := y 0) ha haM; have h1 := hcoord (u := y 1) hb hbM
  have h2 := hcoord (u := y 2) hc hcM
  have hquad_le : (y 0 / a) ^ 2 + (y 1 / b) ^ 2 + (y 2 / c) ^ 2 ≤ 1 := by
    rwa [TauCeti.Manifold.ellipsoidQuad_def] at hx
  exact (sq_le_sq₀ (norm_nonneg _) hM_nn).mp
    (by linarith [mul_le_mul_of_nonneg_left hquad_le (sq_nonneg M)])
/-- For positive semiaxes and $R \in \mathrm{O}(3)$, `ellipsoidBody a b c R center` is bounded. -/
theorem isBounded_ellipsoidBody {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (center : Vec3) :
    Bornology.IsBounded (ellipsoidBody a b c R center) :=
  (Metric.isBounded_closedBall (x := center) (r := max a (max b c))).subset fun _ hx ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact norm_sub_center_le_of_mem_closure_ellipsoidBody ha hb hc hR (subset_closure hx)
/-- Bounding-sphere disjointness criterion for oriented multi-ellipsoid clusters. -/
theorem isDisjointBoundedBodies_ellipsoidBodies {P : ℕ} {a b c R_bound : Fin P → ℝ}
    {R : Fin P → Matrix (Fin 3) (Fin 3) ℝ} {center : Fin P → Vec3}
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k)
    (hbound : ∀ k, max (a k) (max (b k) (c k)) ≤ R_bound k)
    (hR : ∀ k, R k ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hsep : Pairwise fun k₁ k₂ ↦ R_bound k₁ + R_bound k₂ < dist (center k₁) (center k₂)) :
    IsDisjointBoundedBodies (fun k ↦ ellipsoidBody (a k) (b k) (c k) (R k) (center k)) := by
  refine ⟨fun k ↦ isOpen_ellipsoidBody (a k) (b k) (c k) (R k) (center k),
    fun k ↦ isBounded_ellipsoidBody (ha k) (hb k) (hc k) (hR k) (center k),
    fun k ↦ ⟨center k, center_mem_ellipsoidBody (a k) (b k) (c k) (R k) (center k)⟩,
    fun k₁ k₂ hk ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  have hd₁ : dist (center k₁) x ≤ R_bound k₁ := by
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_center_le_of_mem_closure_ellipsoidBody (ha k₁) (hb k₁) (hc k₁) (hR k₁)
      hx₁).trans (hbound k₁)
  have hd₂ : dist x (center k₂) ≤ R_bound k₂ := by
    rw [dist_eq_norm]
    exact (norm_sub_center_le_of_mem_closure_ellipsoidBody (ha k₂) (hb k₂) (hc k₂) (hR k₂)
      hx₂).trans (hbound k₂)
  linarith [dist_triangle (center k₁) x (center k₂), hsep hk]

/-! ### Type S and Type T benchmark ellipsoids and multi-orientation MFS cluster witness -/

/-- Type S prolate spheroid body with semiaxes $(1/2, 1/2, 1)$. -/
def typeSEllipsoidBody (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) : Set Vec3 :=
  ellipsoidBody (1 / 2) (1 / 2) 1 R center
/-- Unapplied definitional equality for `typeSEllipsoidBody`. -/
theorem typeSEllipsoidBody_def :
    typeSEllipsoidBody = fun R center ↦ ellipsoidBody (1 / 2) (1 / 2) 1 R center := by rfl
/-- Membership characterization for `typeSEllipsoidBody`. -/
@[simp, grind =] theorem mem_typeSEllipsoidBody_iff {R : Matrix (Fin 3) (Fin 3) ℝ}
    {center x : Vec3} :
    x ∈ typeSEllipsoidBody R center ↔ x ∈ ellipsoidBody (1 / 2) (1 / 2) 1 R center := by rfl
/-- Type T triaxial ellipsoid body with semiaxes $(2/5, 3/5, 1)$. -/
def typeTEllipsoidBody (R : Matrix (Fin 3) (Fin 3) ℝ) (center : Vec3) : Set Vec3 :=
  ellipsoidBody (2 / 5) (3 / 5) 1 R center
/-- Unapplied definitional equality for `typeTEllipsoidBody`. -/
theorem typeTEllipsoidBody_def :
    typeTEllipsoidBody = fun R center ↦ ellipsoidBody (2 / 5) (3 / 5) 1 R center := by rfl
/-- Membership characterization for `typeTEllipsoidBody`. -/
@[simp, grind =] theorem mem_typeTEllipsoidBody_iff {R : Matrix (Fin 3) (Fin 3) ℝ}
    {center x : Vec3} :
    x ∈ typeTEllipsoidBody R center ↔ x ∈ ellipsoidBody (2 / 5) (3 / 5) 1 R center := by rfl

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by revert k; decide
/-- Orientations `(I_3, rotX90)` for an explicit $P = 2$ differently oriented Type T cluster. -/
def demoTypeTRot : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![1, rotX90]
/-- Definitional equality for `demoTypeTRot`. -/
theorem demoTypeTRot_def : demoTypeTRot = ![1, rotX90] := by rfl
/-- Every orientation in `demoTypeTRot` belongs to $\mathrm{SO}(3)$. -/
theorem demoTypeTRot_mem_specialOrthogonalGroup (k : Fin 2) :
    demoTypeTRot k ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [demoTypeTRot_def]; rcases fin_two_cases k with rfl | rfl
  · exact Submonoid.one_mem _
  · exact rotX90_mem_specialOrthogonalGroup
/-- Centers `(0, (5/2, 0, 0))` for an explicit $P = 2$ Type T cluster with bounding gap $1/2$. -/
def demoTypeTCenter : Fin 2 → Vec3 := ![0, WithLp.toLp 2 ![5 / 2, 0, 0]]
/-- Definitional equality for `demoTypeTCenter`. -/
theorem demoTypeTCenter_def : demoTypeTCenter = ![0, WithLp.toLp 2 ![5 / 2, 0, 0]] := by rfl
/-- Explicit $P = 2$ differently oriented Type T triaxial ellipsoid cluster. -/
def demoTypeTCluster (k : Fin 2) : Set Vec3 :=
  typeTEllipsoidBody (demoTypeTRot k) (demoTypeTCenter k)
/-- Unapplied definitional equality for `demoTypeTCluster`. -/
theorem demoTypeTCluster_def :
    demoTypeTCluster = fun k ↦ typeTEllipsoidBody (demoTypeTRot k) (demoTypeTCenter k) := by rfl
/-- Evaluation formula for `demoTypeTCluster`. -/
@[simp, grind =] theorem demoTypeTCluster_apply (k : Fin 2) :
    demoTypeTCluster k = typeTEllipsoidBody (demoTypeTRot k) (demoTypeTCenter k) := by rfl
/-- Non-collinear interior proxy triads for `demoTypeTCluster` at radius $1/5 < 2/5$. -/
def demoTypeTProxy : Fin 2 → Fin 3 → Vec3 :=
  ![demoProxyXY (1 / 5), demoProxyXZ (1 / 5) (demoTypeTCenter 1)]
/-- Definitional equality for `demoTypeTProxy`. -/
theorem demoTypeTProxy_def :
    demoTypeTProxy = ![demoProxyXY (1 / 5), demoProxyXZ (1 / 5) (demoTypeTCenter 1)] := by rfl
/-- Stein–Barnett boundary collocation triads at $(s, t) \in \{(0, 0), (\pi/2, 0), (0, 1)\}$. -/
def demoTypeTColloc (k : Fin 2) (i : Fin 3) : Vec3 :=
  demoTypeTCenter k + WithLp.toLp 2 (demoTypeTRot k *ᵥ
    (ellipsoidParam (2 / 5) (3 / 5) 1 (![0, Real.pi / 2, 0] i) (![0, 0, 1] i)).ofLp)
/-- Unapplied definitional equality for `demoTypeTColloc`. -/
theorem demoTypeTColloc_def :
    demoTypeTColloc = fun k i ↦ demoTypeTCenter k + WithLp.toLp 2 (demoTypeTRot k *ᵥ
      (ellipsoidParam (2 / 5) (3 / 5) 1 (![0, Real.pi / 2, 0] i) (![0, 0, 1] i)).ofLp) := by rfl
/-- Evaluation formula for `demoTypeTColloc`. -/
@[simp, grind =] theorem demoTypeTColloc_apply (k : Fin 2) (i : Fin 3) :
    demoTypeTColloc k i = demoTypeTCenter k + WithLp.toLp 2 (demoTypeTRot k *ᵥ
      (ellipsoidParam (2 / 5) (3 / 5) 1 (![0, Real.pi / 2, 0] i) (![0, 0, 1] i)).ofLp) := by rfl

private lemma demoProxyXY_one_fifth_mem_typeT (j : Fin 3) :
    demoProxyXY (1 / 5) j ∈ typeTEllipsoidBody 1 0 := by
  rw [demoProxyXY_def, mem_typeTEllipsoidBody_iff, mem_ellipsoidBody_iff, sub_zero,
    Matrix.transpose_one, Matrix.one_mulVec, TauCeti.Manifold.ellipsoidQuad_def]
  fin_cases j <;> simp <;> norm_num
/-- Every proxy node `demoTypeTProxy k j` lies strictly inside `demoTypeTCluster k`. -/
theorem demoTypeTProxy_mem_cluster (k : Fin 2) (j : Fin 3) :
    demoTypeTProxy k j ∈ demoTypeTCluster k := by
  rw [demoTypeTProxy_def, demoTypeTCluster_apply, demoTypeTRot_def]
  rcases fin_two_cases k with rfl | rfl
  · rw [demoTypeTCenter_def]; exact demoProxyXY_one_fifth_mem_typeT j
  · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mem_typeTEllipsoidBody_iff, mem_ellipsoidBody_iff, demoProxyXZ_eq_rotated,
      add_sub_cancel_left]
    change TauCeti.Manifold.ellipsoidQuad (2 / 5) (3 / 5) 1
      (WithLp.toLp 2 (rotX90ᵀ *ᵥ (rotX90 *ᵥ (demoProxyXY (1 / 5) j).ofLp))) < 1
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      rotX90_mem_specialOrthogonalGroup.1, Matrix.one_mulVec]
    simpa [mem_typeTEllipsoidBody_iff, mem_ellipsoidBody_iff] using
      demoProxyXY_one_fifth_mem_typeT j
/-- Every Stein–Barnett collocation node `demoTypeTColloc k i` lies on `ellipsoidSurface` and
`frontier (demoTypeTCluster k)`. -/
theorem demoTypeTColloc_mem_surface (k : Fin 2) (i : Fin 3) :
    demoTypeTColloc k i ∈ ellipsoidSurface (2 / 5) (3 / 5) 1 (demoTypeTRot k) (demoTypeTCenter k) ∧
      demoTypeTColloc k i ∈ frontier (demoTypeTCluster k) := by
  have ht : (![0, 0, 1] : Fin 3 → ℝ) i ∈ Set.Icc (-1) 1 := by fin_cases i <;> simp
  have hsurf : demoTypeTColloc k i ∈
      ellipsoidSurface (2 / 5) (3 / 5) 1 (demoTypeTRot k) (demoTypeTCenter k) := by
    rw [demoTypeTColloc_apply]
    exact rotated_ellipsoidParam_mem_ellipsoidSurface (by norm_num) (by norm_num) one_ne_zero
      (demoTypeTRot_mem_specialOrthogonalGroup k).1 (demoTypeTCenter k) _ ht
  exact ⟨hsurf, by rw [demoTypeTCluster_apply, typeTEllipsoidBody_def,
    (frontier_ellipsoidBody ..).1]; exact hsurf⟩
/-- Both proxy and Stein–Barnett collocation triads of `demoTypeTCluster` are non-collinear. -/
theorem areNonCollinear_demoTypeT (k : Fin 2) :
    AreNonCollinear (demoTypeTProxy k) ∧ AreNonCollinear (demoTypeTColloc k) := by
  refine ⟨?_, ?_⟩
  · rw [demoTypeTProxy_def]; rcases fin_two_cases k with rfl | rfl
    · exact areNonCollinear_demoProxyXY (by norm_num)
    · exact areNonCollinear_demoProxyXZ (by norm_num) (demoTypeTCenter 1)
  · let refTriad : Fin 3 → Vec3 := fun i ↦
      ellipsoidParam (2 / 5) (3 / 5) 1 (![0, Real.pi / 2, 0] i) (![0, 0, 1] i)
    have href : AreNonCollinear refTriad := ⟨0, 1, 2, fun h0 ↦ by
      have hx : ((refTriad 1 - refTriad 0).ofLp ⨯₃ (refTriad 2 - refTriad 0).ofLp) 0 = 3 / 5 := by
        simp [refTriad, ellipsoidParam, cross_apply]
      rw [h0] at hx; norm_num at hx⟩
    exact (areNonCollinear_translate_iff _ (demoTypeTCenter k)).mpr
      ((areNonCollinear_rot_iff refTriad (demoTypeTRot_mem_specialOrthogonalGroup k)).mpr href)
/-- `demoTypeTCluster` satisfies `IsDisjointBoundedBodies`. -/
theorem isDisjointBoundedBodies_demoTypeTCluster :
    IsDisjointBoundedBodies demoTypeTCluster := by
  have hdist01 : dist (demoTypeTCenter 0) (demoTypeTCenter 1) = 5 / 2 := by
    rw [demoTypeTCenter_def]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dist_zero_left, show (WithLp.toLp 2 ![5 / 2, 0, 0] : Vec3) =
      (5 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) by
        ext i; fin_cases i <;> simp [EuclideanSpace.single],
      norm_smul, show ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)‖ = 1 by simp,
      mul_one, Real.norm_of_nonneg (by norm_num)]
  rw [demoTypeTCluster_def, typeTEllipsoidBody_def]
  refine isDisjointBoundedBodies_ellipsoidBodies (R_bound := fun _ ↦ 1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)
    (fun _ ↦ by norm_num) (fun k ↦ (demoTypeTRot_mem_specialOrthogonalGroup k).1) fun k₁ k₂ hk ↦ ?_
  rcases fin_two_cases k₁ with rfl | rfl <;> rcases fin_two_cases k₂ with rfl | rfl
  · exact absurd rfl hk
  · rw [hdist01]; norm_num
  · rw [dist_comm, hdist01]; norm_num
  · exact absurd rfl hk

/-- Joint non-vacuity and exterior MFS PDE theorem on the $P = 2$ differently oriented Type T
triaxial ellipsoid cluster. -/
theorem demoTypeTCluster_joint_mfs {μ : ℝ} (hμ : 0 < μ)
    (lam : Fin 2 → Fin 3 × Fin 3 → ℝ) (α : Fin 2 → Fin 3 → ℝ) :
    IsDisjointBoundedBodies demoTypeTCluster ∧
      (∀ k j, demoTypeTProxy k j ∈ demoTypeTCluster k) ∧
      (∀ k i, demoTypeTColloc k i ∈ frontier (demoTypeTCluster k)) ∧
      (∀ k, AreNonCollinear (demoTypeTProxy k) ∧ AreNonCollinear (demoTypeTColloc k)) ∧
      (∀ k, (rigidGram (demoTypeTProxy k) (demoTypeTCenter k)).PosDef) ∧
      TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt demoTypeTCluster) μ
        (stokesMfsVel μ demoTypeTProxy lam) (stokesMfsPress demoTypeTProxy lam) ∧
      InnerProductSpace.HarmonicOnNhd (laplaceMfsPotential demoTypeTProxy α)
        (multiBodyExt demoTypeTCluster) :=
  ⟨isDisjointBoundedBodies_demoTypeTCluster, demoTypeTProxy_mem_cluster,
    fun k i ↦ (demoTypeTColloc_mem_surface k i).2, areNonCollinear_demoTypeT,
    fun k ↦ posDef_rigidGram (areNonCollinear_demoTypeT k).1 (demoTypeTCenter k),
    isHomogeneousStokesOn_stokesMfs hμ demoTypeTProxy_mem_cluster lam,
    harmonicOnNhd_laplaceMfsPotential demoTypeTProxy_mem_cluster α⟩

end Papers.arxiv_2409_04215
