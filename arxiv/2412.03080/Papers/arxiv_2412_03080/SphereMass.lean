module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.BallMass

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Geodesic Spheres: Centered Masses, Mass Centers, and Obtuse Spherical Errata

Explicit intrinsic `(n - 1)`-Hausdorff measures, total masses, ambient integral vectors, centered
masses, and mass centers of unit-density geodesic spheres `Metric.sphere c r` across
$\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, including the repaired spherical centered mass
$n \omega_n \sin^{n-1} r |\cos r|$, the vanishing material vector at $r = \pi / 2$, the
antipodal mass center $-\mathbf{c}$ for $\pi / 2 < r < \pi$, and explicit counterexamples at
$n = 2$, $r = 2\pi / 3$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_sphere_euclidean`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_sphere_euclidean`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_sphere_euclidean`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_euclidean`:
  Euclidean geodesic sphere formulas.
* `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_sphere_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_sphere_spherical`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_sphere_spherical`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_spherical_of_lt_pi_div_two`,
  `Papers.arxiv_2412_03080.manifoldMassVec_sphere_spherical_pi_div_two`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_spherical_of_pi_div_two_lt`,
  `Papers.arxiv_2412_03080.spherical_sphere_centeredMass_obtuse_counterexample`,
  `Papers.arxiv_2412_03080.spherical_sphere_massCenter_obtuse_counterexample`:
  spherical geodesic sphere formulas, repaired $|\cos r|$ centered mass, antipodal obtuse mass
  center, and counterexamples at $n = 2$, $r = 2\pi / 3$.
* `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_sphere_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_sphere_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_sphere_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_sphere_hyperbolic`:
  hyperbolic geodesic sphere formulas.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  4.2.2 (lines 1441–1470).

## Formalization Notes

* In `arXiv:2412.03080v1`, Subsection 4.2.2 (lines 1442–1470), the spherical sphere centered mass
  $\frac{n \pi^{n/2}}{\Gamma(n/2 + 1)} \sin^{n-1} r \cos r$ and mass-center coincidence with
  $\mathbf{c}$ require acute radius $0 < r < \pi / 2$ (scalar centered mass extends to
  $r = \pi / 2$). For general $0 < r < \pi$ on $\mathbb{S}^n$, $m_{\mathrm{cen}}(S^{n-1}(r)) =
  \frac{n \pi^{n/2}}{\Gamma(n/2 + 1)} \sin^{n-1} r |\cos r|$; at $r = \pi / 2$ the material
  vector vanishes, and for $\pi / 2 < r < \pi$ the mass center is $-\mathbf{c}$
  (`antipodalIsometry n c`), as witnessed at $n = 2$, $r = 2\pi / 3$ by
  `spherical_sphere_centeredMass_obtuse_counterexample` and
  `spherical_sphere_massCenter_obtuse_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Euclidean Geodesic Spheres `Metric.sphere c r` -/

private lemma sphere_coeff_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < (n : ℝ) * unitBallVolConst n * x ^ (n - 1) :=
  mul_pos (mul_pos (Nat.cast_pos.mpr hn) (unitBallVolConst_pos n)) (pow_pos hx _)

private lemma sphere_measure_ennreal_eq {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    μHE[n - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) s) =
      ENNReal.ofReal ((n : ℝ) * unitBallVolConst n * s ^ (n - 1)) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin n)) hs
  rwa [finrank_euclideanSpace_fin, volume_ball_eq_unitBallVolConst hn 0 zero_le_one, one_pow,
    mul_one, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_pow hs.le,
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (unitBallVolConst_pos n).le)] at h

private lemma manifoldIntegralVec_sphere_eq_totalMass_mul_cosX {G : GeometryKind} {n : ℕ}
    (c : ModelSpace G n) (r : ℝ) (hfin : μHE[n - 1] (Metric.sphere c r) ≠ ⊤) :
    manifoldIntegralVec G (n - 1) (Metric.sphere c r) 1 =
      (manifoldTotalMass G (n - 1) (Metric.sphere c r) 1 * cosX G r) • c.val := by
  rw [manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution
    (pointInvolution_image_sphere c r) Metric.isBounded_sphere hfin]
  congr 1
  have hcongr : (∫ x in Metric.sphere c r, cosX G (dist x c) ∂μHE[n - 1]) =
      ∫ _ in Metric.sphere c r, cosX G r ∂μHE[n - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by rw [mem_sphere.mp hx]
  rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, manifoldTotalMass_def]; simp

/-- Intrinsic `(n - 1)`-Hausdorff measure of a Euclidean sphere `Metric.sphere c r`. -/
theorem euclideanHausdorffMeasure_sphere_euclidean {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .euclidean n) {r : ℝ} (hr : 0 < r) :
    μHE[n - 1] (Metric.sphere c r) =
      ENNReal.ofReal ((n : ℝ) * unitBallVolConst n * r ^ (n - 1)) := by
  obtain ⟨g, rfl⟩ := exists_isometryEquiv_basePoint_eq c
  rw [← image_sphere_isometryEquiv, g.isometry.euclideanHausdorffMeasure_image,
    ← euclideanCoordEquiv_symm_zero n, ← image_sphere_isometryEquiv,
    (euclideanCoordEquiv n).symm.isometry.euclideanHausdorffMeasure_image,
    sphere_measure_ennreal_eq hn hr]

/-- Total mass of a unit-density Euclidean sphere `Metric.sphere c r` (`1 ≤ n`, `0 < r`). -/
theorem manifoldTotalMass_sphere_euclidean {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .euclidean (n - 1) (Metric.sphere c r) 1 =
      (n : ℝ) * unitBallVolConst n * r ^ (n - 1) :=
  manifoldTotalMass_one_of_measure (sphere_coeff_pos hn hr).le
    (euclideanHausdorffMeasure_sphere_euclidean hn c hr)

/-- Ambient integral vector of a unit-density Euclidean sphere `Metric.sphere c r`. -/
theorem manifoldIntegralVec_sphere_euclidean {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 < r) :
    manifoldIntegralVec .euclidean (n - 1) (Metric.sphere c r) 1 =
      ((n : ℝ) * unitBallVolConst n * r ^ (n - 1)) • c.val := by
  rw [manifoldIntegralVec_sphere_eq_totalMass_mul_cosX c r
    (by rw [euclideanHausdorffMeasure_sphere_euclidean hn c hr]; exact ENNReal.ofReal_ne_top),
    manifoldTotalMass_sphere_euclidean hn c hr, cosX_euclidean, mul_one]

/-- Centered mass of a unit-density Euclidean sphere `Metric.sphere c r` (`1 ≤ n`, `0 < r`). -/
theorem manifoldCenteredMass_sphere_euclidean {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 < r) :
    manifoldCenteredMass .euclidean (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * unitBallVolConst n * r ^ (n - 1) :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _ (sphere_coeff_pos hn hr).le
    (manifoldIntegralVec_sphere_euclidean hn c hr)

/-- Nonvanishing of `manifoldMassVec` on a Euclidean sphere (`1 ≤ n`, `0 < r`). -/
theorem manifoldMassVec_sphere_euclidean_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .euclidean n) {r : ℝ} (hr : 0 < r) :
    manifoldMassVec .euclidean (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _ (sphere_coeff_pos hn hr)
    (manifoldIntegralVec_sphere_euclidean hn c hr)

/-- Mass center of a unit-density Euclidean sphere `Metric.sphere c r` (`1 ≤ n`, `0 < r`) is `c`. -/
theorem manifoldMassCenter_sphere_euclidean {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 < r) :
    (manifoldMassVec .euclidean (n - 1) (Metric.sphere c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace (manifoldMassVec_sphere_euclidean_ne_zero hn c hr) =
      c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _ (sphere_coeff_pos hn hr)
    (manifoldIntegralVec_sphere_euclidean hn c hr) _

/-! ### 2. Spherical Geodesic Spheres, Repaired `|cos r|`, and Obtuse Counterexamples -/

/-- Intrinsic `(n - 1)`-Hausdorff measure of `Metric.sphere c r` on $\mathbb{S}^n$ (`0 < r < π`). -/
theorem euclideanHausdorffMeasure_sphere_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    μHE[n - 1] (Metric.sphere c r) =
      ENNReal.ofReal ((n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1)) := by
  obtain ⟨g, rfl⟩ := exists_isometryEquiv_basePoint_eq c
  rw [← image_sphere_isometryEquiv, g.isometry.euclideanHausdorffMeasure_image]
  set p₀ := ModelSpace.basePoint .spherical n
  have hval_img : μHE[n - 1] (Metric.sphere p₀ r) =
      μHE[n - 1] (ModelSpace.val '' Metric.sphere p₀ r) := by
    have hcomp : ModelSpace.val '' Metric.sphere p₀ r = Subtype.val ''
        (SpaceForm.SphereSpace.toScaledSphere zero_lt_one ''
          (sphereSpaceEquiv n '' Metric.sphere p₀ r)) := by
      ext v; simp only [mem_image]
      exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, by simp⟩,
        by rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩; exact ⟨p, hp, by simp⟩⟩
    rw [hcomp, isometry_subtype_coe.euclideanHausdorffMeasure_image,
      SpaceForm.euclideanHausdorffMeasure_sphereSpace_eq zero_lt_one (n - 1),
      (sphereSpaceEquiv n).isometry.euclideanHausdorffMeasure_image]
  let ι : EuclideanSpace ℝ (Fin n) → Ambient n := fun x ↦ WithLp.toLp 2 (Fin.snoc x (Real.cos r))
  have hiso : Isometry ι := Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1; simp [ι, Fin.sum_univ_castSucc]
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have himg : ModelSpace.val '' Metric.sphere p₀ r =
      ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (Real.sin r) := by
    ext v; simp only [mem_image, mem_sphere, dist_zero_right]; constructor
    · rintro ⟨q, hqr, rfl⟩
      have hcos_q : q.val (Fin.last n) = Real.cos r := by
        have h := cosX_dist_basePoint_eq_last (by decide) q; rw [cosX_spherical, hqr] at h
        exact h.symm
      have hsum : ∑ i : Fin n, q.val i.castSucc ^ 2 = Real.sin r ^ 2 := by
        simpa [sinX_spherical] using
          pyth_nonEuclidean_coord_sq (by decide) q (d := r) (by rw [cosX_spherical, hcos_q])
      refine ⟨spatialCoords q.val, ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq]
        simp [spatialCoords_apply, Real.norm_eq_abs, sq_abs, hsum, Real.sqrt_sq hsin_pos.le]
      · ext i; exact Fin.lastCases (by simp [ι, hcos_q])
          (fun a ↦ by simp [ι, spatialCoords_apply]) i
    · rintro ⟨x, hx, rfl⟩
      have hx_sq : ∑ i : Fin n, x.ofLp i ^ 2 = Real.sin r ^ 2 := by
        have h1 := congrArg (· ^ 2) hx
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hmem : ι x ∈ modelSet .spherical n := by
        rw [mem_modelSet_spherical, ambientBilin_apply, deltaSign_spherical, one_mul]
        simp only [ι, Fin.snoc_castSucc, Fin.snoc_last, ← sq]; linarith [Real.sin_sq_add_cos_sq r]
      refine ⟨⟨ι x, hmem⟩, Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _)
        ⟨hr0.le, hrpi.le⟩ ?_, rfl⟩
      have h := cosX_dist_basePoint_eq_last (by decide) ⟨ι x, hmem⟩
      rw [cosX_spherical] at h
      exact h.trans (by simp [ι])
  rw [hval_img, himg, hiso.euclideanHausdorffMeasure_image, sphere_measure_ennreal_eq hn hsin_pos]

/-- Total mass of `Metric.sphere c r` on $\mathbb{S}^n$ (`1 ≤ n`, `0 < r < π`). -/
theorem manifoldTotalMass_sphere_spherical {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .spherical n)
    {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldTotalMass .spherical (n - 1) (Metric.sphere c r) 1 =
      (n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1) :=
  manifoldTotalMass_one_of_measure (sphere_coeff_pos hn (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi)).le
    (euclideanHausdorffMeasure_sphere_spherical hn c hr0 hrpi)

/-- Ambient integral vector of `Metric.sphere c r` on $\mathbb{S}^n$ (`1 ≤ n`, `0 < r < π`). -/
theorem manifoldIntegralVec_sphere_spherical {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .spherical n)
    {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldIntegralVec .spherical (n - 1) (Metric.sphere c r) 1 =
      ((n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1) * Real.cos r) • c.val := by
  rw [manifoldIntegralVec_sphere_eq_totalMass_mul_cosX c r
    (by rw [euclideanHausdorffMeasure_sphere_spherical hn c hr0 hrpi]; exact ENNReal.ofReal_ne_top),
    manifoldTotalMass_sphere_spherical hn c hr0 hrpi, cosX_spherical]

/-- **Repaired centered mass of a spherical $(n - 1)$-sphere** (`1 ≤ n`, `0 < r < π`):
$m_{\mathrm{cen}}(S^{n-1}(r)) = n \omega_n \sin^{n-1} r |\cos r|$. -/
theorem manifoldCenteredMass_sphere_spherical {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .spherical n)
    {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldCenteredMass .spherical (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1) * |Real.cos r| := by
  rw [manifoldCenteredMass_spherical_eq_abs_of_integralVec _
    (manifoldIntegralVec_sphere_spherical hn c hr0 hrpi), abs_mul,
    abs_of_nonneg (sphere_coeff_pos hn (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi)).le]

/-- Acute/right-radius spherical centered mass (`0 < r ≤ π / 2`): `|cos r| = cos r`. -/
theorem manifoldCenteredMass_sphere_spherical_of_le_pi_div_two {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi2 : r ≤ Real.pi / 2) :
    manifoldCenteredMass .spherical (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1) * Real.cos r := by
  rw [manifoldCenteredMass_sphere_spherical hn c hr0 (hrpi2.trans_lt (half_lt_self Real.pi_pos)),
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hrpi2⟩)]

/-- Strict acute-radius match (`0 < r < π / 2`) for `manifoldCenteredMass` on $\mathbb{S}^n$. -/
theorem manifoldCenteredMass_sphere_spherical_of_lt_pi_div_two {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi2 : r < Real.pi / 2) :
    manifoldCenteredMass .spherical (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1) * Real.cos r :=
  manifoldCenteredMass_sphere_spherical_of_le_pi_div_two hn c hr0 hrpi2.le

private lemma sphere_spherical_coeff_pos_lt_pi_div_two {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hrpi2 : r < Real.pi / 2) :
    0 < (n : ℝ) * unitBallVolConst n * Real.sin r ^ (n - 1) * Real.cos r :=
  mul_pos (sphere_coeff_pos hn (Real.sin_pos_of_pos_of_lt_pi hr0
    (hrpi2.trans (half_lt_self Real.pi_pos))))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrpi2⟩)

/-- Nonvanishing of `manifoldMassVec` on `Metric.sphere c r` for acute `0 < r < π / 2`. -/
theorem manifoldMassVec_sphere_spherical_ne_zero_of_lt_pi_div_two {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi2 : r < Real.pi / 2) :
    manifoldMassVec .spherical (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _
    (sphere_spherical_coeff_pos_lt_pi_div_two hn hr0 hrpi2)
    (manifoldIntegralVec_sphere_spherical hn c hr0 (hrpi2.trans (half_lt_self Real.pi_pos)))

/-- For acute radius `0 < r < π / 2` (`1 ≤ n`), the spherical sphere mass center equals `c`. -/
theorem manifoldMassCenter_sphere_spherical_of_lt_pi_div_two {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi2 : r < Real.pi / 2) :
    (manifoldMassVec .spherical (n - 1) (Metric.sphere c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_sphere_spherical_ne_zero_of_lt_pi_div_two hn c hr0 hrpi2) = c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _
    (sphere_spherical_coeff_pos_lt_pi_div_two hn hr0 hrpi2)
    (manifoldIntegralVec_sphere_spherical hn c hr0 (hrpi2.trans (half_lt_self Real.pi_pos))) _

/-- At `r = π / 2` (`1 ≤ n`), `Metric.sphere c (Real.pi / 2)` has zero material vector. -/
theorem manifoldMassVec_sphere_spherical_pi_div_two {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) :
    manifoldMassVec .spherical (n - 1) (Metric.sphere c (Real.pi / 2)) 1
      (fun _ _ ↦ zero_le_one) = 0 := by
  apply MaterialVec.ext
  rw [vec_manifoldMassVec, manifoldIntegralVec_sphere_spherical hn c (half_pos Real.pi_pos)
    (half_lt_self Real.pi_pos), Real.cos_pi_div_two, mul_zero, zero_smul, MaterialVec.vec_zero]

private lemma cos_neg_of_pi_div_two_lt_of_lt_pi {r : ℝ} (hr2 : Real.pi / 2 < r)
    (hrpi : r < Real.pi) : Real.cos r < 0 := by
  have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi - r) ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_pi_sub] at hpos; linarith

/-- Nonvanishing of `manifoldMassVec` on `Metric.sphere c r` for obtuse `π / 2 < r < π`. -/
theorem manifoldMassVec_sphere_spherical_ne_zero_of_pi_div_two_lt {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hrpi2 : Real.pi / 2 < r) (hrpi : r < Real.pi) :
    manifoldMassVec .spherical (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 := by
  have hr0 : 0 < r := lt_trans (half_pos Real.pi_pos) hrpi2
  rw [← MaterialVec.mass_pos_iff, ← manifoldCenteredMass_def,
    manifoldCenteredMass_sphere_spherical hn c hr0 hrpi]
  exact mul_pos (sphere_coeff_pos hn (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi))
    (abs_pos.mpr (cos_neg_of_pi_div_two_lt_of_lt_pi hrpi2 hrpi).ne)

/-- **Obtuse-radius spherical mass center**: for `π / 2 < r < π`, the mass center is `-c`. -/
theorem manifoldMassCenter_sphere_spherical_of_pi_div_two_lt {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hrpi2 : Real.pi / 2 < r) (hrpi : r < Real.pi) :
    (manifoldMassVec .spherical (n - 1) (Metric.sphere c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_sphere_spherical_ne_zero_of_pi_div_two_lt hn c hrpi2 hrpi) =
      antipodalIsometry n c :=
  toModelSpace_manifoldMassVec_spherical_eq_antipodal_of_neg _
    (mul_neg_of_pos_of_neg (sphere_coeff_pos hn
      (Real.sin_pos_of_pos_of_lt_pi (lt_trans (half_pos Real.pi_pos) hrpi2) hrpi))
      (cos_neg_of_pi_div_two_lt_of_lt_pi hrpi2 hrpi))
    (manifoldIntegralVec_sphere_spherical hn c (lt_trans (half_pos Real.pi_pos) hrpi2) hrpi) _

/-- **Counterexample (`n = 2`, `r = 2π / 3`)**: spherical centered mass ≠ `2π sin r cos r`. -/
theorem spherical_sphere_centeredMass_obtuse_counterexample :
    let c := ModelSpace.basePoint .spherical 2
    manifoldCenteredMass .spherical 1 (Metric.sphere c (2 * Real.pi / 3)) 1
        (fun _ _ ↦ zero_le_one) ≠
      2 * Real.pi * Real.sin (2 * Real.pi / 3) * Real.cos (2 * Real.pi / 3) := by
  dsimp only
  have hr0 : 0 < 2 * Real.pi / 3 := by positivity
  have hrpi : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi / 3) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt_pi (by linarith [Real.pi_pos]) hrpi
  have hsin : 0 < Real.sin (2 * Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have habs : 0 < |Real.cos (2 * Real.pi / 3)| := abs_pos.mpr hcos.ne
  rw [manifoldCenteredMass_sphere_spherical (by decide) _ hr0 hrpi, unitBallVolConst_two]
  intro heq
  have hl : 0 < ((2 : ℕ) : ℝ) * Real.pi * Real.sin (2 * Real.pi / 3) ^ (2 - 1) *
      |Real.cos (2 * Real.pi / 3)| := by positivity
  have hr : 2 * Real.pi * Real.sin (2 * Real.pi / 3) * Real.cos (2 * Real.pi / 3) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hcos
  linarith

/-- **Counterexample (`n = 2`, `r = 2π / 3`)**: spherical sphere mass center ≠ `c`. -/
theorem spherical_sphere_massCenter_obtuse_counterexample :
    let c := ModelSpace.basePoint .spherical 2
    (manifoldMassVec .spherical 1 (Metric.sphere c (2 * Real.pi / 3)) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_sphere_spherical_ne_zero_of_pi_div_two_lt (by decide) c
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) ≠ c := by
  dsimp only; rw [manifoldMassCenter_sphere_spherical_of_pi_div_two_lt (by decide) _
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; exact antipodalIsometry_ne_self _

/-! ### 3. Hyperbolic Geodesic Spheres `Metric.sphere c r` -/

private def hyperbolicSphereParam (m : ℕ) (r : ℝ) (ψ : Fin m → ℝ) :
    ModelSpace .hyperbolic (m + 1) :=
  stdParamModel .hyperbolic (m + 1) (Fin.cons r ψ)

private lemma contDiff_hyperbolicSphereParam (m : ℕ) (r : ℝ) :
    ContDiff ℝ ⊤ (fun v : Fin m → ℝ ↦ (hyperbolicSphereParam m r v).val) := by
  rw [show (fun v : Fin m → ℝ ↦ (hyperbolicSphereParam m r v).val) =
      stdParam .hyperbolic (m + 1) ∘ fun v ↦ Fin.cons r v from
    funext fun v ↦ val_stdParamModel .hyperbolic (m + 1) (Fin.cons r v)]
  exact (contDiff_stdParam .hyperbolic (m + 1)).comp
    (contDiff_pi.mpr fun i ↦ Fin.cases contDiff_const (fun j ↦ contDiff_apply ℝ _ j) i)

private lemma paramVolumeElem_hyperbolicSphereParam {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    {ψ : Fin m → ℝ} (hψ : ψ ∈ angularBox m) :
    paramVolumeElem .hyperbolic
        (jacobianMatrix (fun v ↦ (hyperbolicSphereParam m r v).val) ψ) =
      Real.sinh r ^ m * ∏ j : Fin m, Real.sin (ψ j) ^ (m - 1 - j.1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  set f := fun v : Fin (k + 1) → ℝ ↦ (hyperbolicSphereParam (k + 1) r v).val
  have hd_f := (contDiff_hyperbolicSphereParam (k + 1) r).differentiable (by simp) ψ
  have hd_s := (contDiff_stdParam .spherical (k + 1)).differentiable (by simp) ψ
  have hcast : ∀ (v : Fin (k + 1) → ℝ) (a : Fin (k + 2)),
      f v a.castSucc = Real.sinh r * stdParam .spherical (k + 1) v a := fun v a ↦ by
    simp only [f, hyperbolicSphereParam, val_stdParamModel, stdParam_def, WithLp.ofLp_toLp,
      Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ]
    exact Fin.lastCases (by simp [unitSphereParam_succ_last])
      (fun b ↦ by simp [unitSphereParam_succ_castSucc]) a
  have hJ_cast : ∀ a l, jacobianMatrix f ψ a.castSucc l =
      Real.sinh r * jacobianMatrix (stdParam .spherical (k + 1)) ψ a l := fun a l ↦
    (hasDerivAt_coord_jacobianMatrix hd_f a.castSucc l).unique (by
      rw [show (fun t : ℝ ↦ f (ψ + t • Pi.single l 1) a.castSucc) = fun t ↦
          Real.sinh r * stdParam .spherical (k + 1) (ψ + t • Pi.single l 1) a from
        funext fun t ↦ hcast _ a]
      exact (hasDerivAt_coord_jacobianMatrix hd_s a l).const_mul (Real.sinh r))
  have hJ_last : ∀ l, jacobianMatrix f ψ (Fin.last (k + 2)) l = 0 := fun l ↦
    (hasDerivAt_coord_jacobianMatrix hd_f (Fin.last (k + 2)) l).unique (by
      rw [show (fun t : ℝ ↦ f (ψ + t • Pi.single l 1) (Fin.last (k + 2))) = fun _ ↦
        Real.cosh r by ext t; simp [f, hyperbolicSphereParam, stdParam_def]]
      exact hasDerivAt_const 0 _)
  have hgram : paramGramMatrix .hyperbolic (jacobianMatrix f ψ) =
      (Real.sinh r ^ 2) • paramGramMatrix .spherical
        (jacobianMatrix (stdParam .spherical (k + 1)) ψ) := by
    ext l₁ l₂
    simp only [paramGramMatrix_apply, Matrix.smul_apply, smul_eq_mul, ambientBilin_apply,
      jacobianCol_apply, hJ_cast, hJ_last, mul_zero, add_zero, deltaSign_spherical, one_mul]
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have hs_nn : 0 ≤ Real.sinh r ^ (k + 1) := pow_nonneg (Real.sinh_pos_iff.mpr hr).le _
  rw [paramVolumeElem_def, hgram, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (pow_nonneg (sq_nonneg _) _), Real.sqrt_mul (pow_nonneg (sq_nonneg _) _),
    ← paramVolumeElem_def, show (Real.sinh r ^ 2) ^ (k + 1) = (Real.sinh r ^ (k + 1)) ^ 2 by ring,
    Real.sqrt_sq hs_nn, paramVolumeElem_stdParam_spherical_succ]
  congr 1
  rw [show Real.sin (ψ 0) ^ k * ∏ j : Fin k, Real.sin (ψ j.succ) ^ (k - 1 - j.1) =
      ∏ j : Fin (k + 1), Real.sin (ψ j) ^ ((k + 1) - 1 - j.1) by
    rw [Fin.prod_univ_succ]; simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ congrArg _ (by simp [Fin.val_succ]; omega)),
    abs_of_nonneg (prod_sin_angularBox_nonneg hψ)]

/-- Intrinsic `(n - 1)`-Hausdorff measure of a hyperbolic sphere `Metric.sphere c r` (`1 ≤ n`,
`0 < r`). -/
theorem euclideanHausdorffMeasure_sphere_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 < r) :
    μHE[n - 1] (Metric.sphere c r) =
      ENNReal.ofReal ((n : ℝ) * unitBallVolConst n * Real.sinh r ^ (n - 1)) := by
  obtain ⟨g, rfl⟩ := exists_isometryEquiv_basePoint_eq c
  rw [← image_sphere_isometryEquiv, g.isometry.euclideanHausdorffMeasure_image]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  cases m with
  | zero =>
      set p₀ := ModelSpace.basePoint .hyperbolic 1
      set p1 := stdParamModel .hyperbolic 1 (fun _ ↦ r)
      set p2 := stdParamModel .hyperbolic 1 (fun _ ↦ -r)
      have hs : Metric.sphere p₀ r = {p1} ∪ {p2} := by
        ext q; simp only [mem_sphere, singleton_union, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun hq ↦ ?_, ?_⟩
        · obtain ⟨t, ht_abs, hq_eq⟩ := exists_abs_eq_dist_stdParamModel_one_eq (by decide) q
          rcases (abs_eq hr.le).mp (ht_abs.trans hq) with h | h
          · exact Or.inl (by rw [← hq_eq, h])
          · exact Or.inr (by rw [← hq_eq, h])
        · rintro (rfl | rfl)
          · simpa [abs_of_pos hr] using
              dist_stdParamModel_one_basePoint (by decide) (φ := fun _ ↦ r) (Or.inr ⟨rfl, trivial⟩)
          · simpa [abs_of_pos hr] using
              dist_stdParamModel_one_basePoint (by decide) (φ := fun _ ↦ -r)
                (Or.inr ⟨rfl, trivial⟩)
      have hne : p1 ≠ p2 := fun heq ↦ by
        have hv := congrArg (fun p : ModelSpace .hyperbolic 1 ↦ p.val (0 : Fin 1).castSucc) heq
        simp only [p1, p2, val_stdParamModel, stdParam_def, WithLp.ofLp_toLp, Fin.snoc_castSucc,
          unitSphereParam_zero, mul_one, Real.sinh_neg] at hv
        linarith [Real.sinh_pos_iff.mpr hr]
      rw [hs, show 0 + 1 - 1 = 0 from rfl, MeasureTheory.Measure.euclideanHausdorffMeasure_zero,
        measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton p2),
        MeasureTheory.Measure.hausdorffMeasure_zero_singleton,
        MeasureTheory.Measure.hausdorffMeasure_zero_singleton, unitBallVolConst_one]
      norm_num
  | succ k =>
      set m := k + 1; have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      set p₀ := ModelSpace.basePoint .hyperbolic (m + 1)
      have hsin_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
      have hpv_ne : ∀ ψ ∈ Set.univ.pi (fun i ↦ Ioo 0 (angularUpper m i)),
          paramVolumeElem .hyperbolic
            (jacobianMatrix (fun v ↦ (hyperbolicSphereParam m r v).val) ψ) ≠ 0 :=
        fun ψ hψ ↦ by
          rw [paramVolumeElem_hyperbolicSphereParam hm hr
            (mem_angularBox.mpr fun j ↦ Ioo_subset_Icc_self (hψ j trivial))]
          exact (mul_pos (pow_pos hsin_pos m) (prod_sin_angularOpenBox_pos
            (mem_angularOpenBox.mpr fun j ↦ hψ j trivial))).ne'
      have hinj : InjOn (hyperbolicSphereParam m r)
          (Set.univ.pi fun i ↦ Ioo 0 (angularUpper m i)) := fun ψ₁ h₁ ψ₂ h₂ heq ↦
        injOn_unitSphereParam_angularOpenBox hm
          (mem_angularOpenBox.mpr fun j ↦ h₁ j trivial)
          (mem_angularOpenBox.mpr fun j ↦ h₂ j trivial) <| funext fun a ↦ by
          have ha := congrArg (fun p : ModelSpace .hyperbolic (m + 1) ↦ p.val a.castSucc) heq
          simp only [hyperbolicSphereParam, val_stdParamModel, stdParam_def, WithLp.ofLp_toLp,
            Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ] at ha
          exact mul_left_cancel₀ hsin_pos.ne' ha
      obtain ⟨hmeas_eq, hint_eq⟩ := box_measure_and_setIntegral_eq .hyperbolic (fun _ ↦ 0)
        (angularUpper m) (r := hyperbolicSphereParam m r) (contDiff_hyperbolicSphereParam m r)
        hpv_ne hinj
      have himg : hyperbolicSphereParam m r '' angularBox m = Metric.sphere p₀ r := by
        ext q; simp only [mem_image, mem_sphere]; constructor
        · rintro ⟨ψ, _, rfl⟩; simpa [hyperbolicSphereParam] using
            dist_stdParamModel_basePoint_of_ne_euclidean (by decide)
              (φ := Fin.cons r ψ) (Or.inr ⟨rfl, hr.le⟩)
        · intro hq; obtain ⟨ψ, hψ, hq_eq⟩ :=
            exists_mem_angularBox_stdParamModel_eq_of_ne_euclidean (by decide) hm q
          rw [show dist q (ModelSpace.basePoint .hyperbolic (m + 1)) = r from hq] at hq_eq
          exact ⟨ψ, hψ, hq_eq⟩
      have hD_meas : MeasurableSet (angularBox m) := by
        rw [angularBox_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hfin : μHE[m] (Metric.sphere p₀ r) ≠ ⊤ := by
        rw [← himg, angularBox_def, hmeas_eq, ← angularBox_def]
        exact setLIntegral_ofReal_ne_top_of_le (C := Real.sinh r ^ m) hD_meas
          (by rw [angularBox_def]; exact volume_pi_Icc_lt_top _ _) fun ψ hψ ↦ by
            rw [paramVolumeElem_hyperbolicSphereParam hm hr hψ]
            exact (mul_le_mul_of_nonneg_left (prod_sin_pow_le_one _ _ _)
              (pow_nonneg hsin_pos.le m)).trans_eq (mul_one _)
      have htot : (μHE[m] (Metric.sphere p₀ r)).toReal =
          ((m + 1 : ℕ) : ℝ) * unitBallVolConst (m + 1) * Real.sinh r ^ m := by
        rw [show (μHE[m] (Metric.sphere p₀ r)).toReal =
            ∫ _ in Metric.sphere p₀ r, (1 : ℝ) ∂μHE[m] by simp [Measure.real_def],
          ← himg, angularBox_def, hint_eq, ← angularBox_def,
          show (∫ ψ in angularBox m, paramVolumeElem .hyperbolic
              (jacobianMatrix (fun v ↦ (hyperbolicSphereParam m r v).val) ψ) • (1 : ℝ)) =
            Real.sinh r ^ m * ∫ ψ in angularBox m,
              ∏ j : Fin m, Real.sin (ψ j) ^ (m - 1 - j.1) by
            rw [← integral_const_mul]; exact setIntegral_congr_fun hD_meas fun ψ hψ ↦ by
              simp [paramVolumeElem_hyperbolicSphereParam hm hr hψ],
          setIntegral_angularBox_jacobian hm]
        push_cast; ring
      change μHE[m] (Metric.sphere p₀ r) =
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * unitBallVolConst (m + 1) * Real.sinh r ^ m)
      rw [← htot, ENNReal.ofReal_toReal hfin]

/-- Total mass of a unit-density hyperbolic sphere `Metric.sphere c r` (`1 ≤ n`, `0 < r`). -/
theorem manifoldTotalMass_sphere_hyperbolic {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .hyperbolic n)
    {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .hyperbolic (n - 1) (Metric.sphere c r) 1 =
      (n : ℝ) * unitBallVolConst n * Real.sinh r ^ (n - 1) :=
  manifoldTotalMass_one_of_measure (sphere_coeff_pos hn (Real.sinh_pos_iff.mpr hr)).le
    (euclideanHausdorffMeasure_sphere_hyperbolic hn c hr)

/-- Ambient integral vector of `Metric.sphere c r` in $\mathbb{H}^n$ (`1 ≤ n`, `0 < r`). -/
theorem manifoldIntegralVec_sphere_hyperbolic {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .hyperbolic n)
    {r : ℝ} (hr : 0 < r) :
    manifoldIntegralVec .hyperbolic (n - 1) (Metric.sphere c r) 1 =
      ((n : ℝ) * unitBallVolConst n * Real.sinh r ^ (n - 1) * Real.cosh r) • c.val := by
  rw [manifoldIntegralVec_sphere_eq_totalMass_mul_cosX c r
    (by rw [euclideanHausdorffMeasure_sphere_hyperbolic hn c hr]; exact ENNReal.ofReal_ne_top),
    manifoldTotalMass_sphere_hyperbolic hn c hr, cosX_hyperbolic]

/-- Centered mass of a unit-density hyperbolic sphere `Metric.sphere c r` (`1 ≤ n`, `0 < r`). -/
theorem manifoldCenteredMass_sphere_hyperbolic {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .hyperbolic n)
    {r : ℝ} (hr : 0 < r) :
    manifoldCenteredMass .hyperbolic (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * unitBallVolConst n * Real.sinh r ^ (n - 1) * Real.cosh r :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _
    (mul_nonneg (sphere_coeff_pos hn (Real.sinh_pos_iff.mpr hr)).le (Real.cosh_pos r).le)
    (manifoldIntegralVec_sphere_hyperbolic hn c hr)

/-- Nonvanishing of `manifoldMassVec` on a hyperbolic sphere (`1 ≤ n`, `0 < r`). -/
theorem manifoldMassVec_sphere_hyperbolic_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 < r) :
    manifoldMassVec .hyperbolic (n - 1) (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _
    (mul_pos (sphere_coeff_pos hn (Real.sinh_pos_iff.mpr hr)) (Real.cosh_pos r))
    (manifoldIntegralVec_sphere_hyperbolic hn c hr)

/-- Mass center of a unit-density hyperbolic sphere `Metric.sphere c r` (`1 ≤ n`, `0 < r`) is
`c`. -/
theorem manifoldMassCenter_sphere_hyperbolic {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace .hyperbolic n)
    {r : ℝ} (hr : 0 < r) :
    (manifoldMassVec .hyperbolic (n - 1) (Metric.sphere c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace (manifoldMassVec_sphere_hyperbolic_ne_zero hn c hr) =
      c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _
    (mul_pos (sphere_coeff_pos hn (Real.sinh_pos_iff.mpr hr)) (Real.cosh_pos r))
    (manifoldIntegralVec_sphere_hyperbolic hn c hr) _

end Papers.arxiv_2412_03080
