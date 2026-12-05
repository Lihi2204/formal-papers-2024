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

public import Papers.arxiv_2412_03080.SphereMass

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geodesic Spheres: Radial Shell Laws and Explicit $S^k(r)$ Formulas

Radial shell integration and differentiation laws connecting geodesic balls `Metric.closedBall c r`
and spheres `Metric.sphere c r` across $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, together with
the obtuse spherical derivative counterexample at $n = 2$, $r = 2\pi / 3$ and all low-dimensional
$S^k(r)$ table rows (`k = 0, 1, 2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.integral_sphere_totalMass_eq_closedBall_euclidean`,
  `Papers.arxiv_2412_03080.integral_sphere_centeredMass_eq_closedBall_euclidean`,
  `Papers.arxiv_2412_03080.hasDerivAt_closedBall_totalMass_euclidean`,
  `Papers.arxiv_2412_03080.hasDerivAt_closedBall_centeredMass_euclidean`,
  `Papers.arxiv_2412_03080.integral_sphere_totalMass_eq_closedBall_spherical`,
  `Papers.arxiv_2412_03080.integral_sphere_centeredMass_eq_closedBall_spherical`,
  `Papers.arxiv_2412_03080.hasDerivAt_closedBall_totalMass_spherical`,
  `Papers.arxiv_2412_03080.hasDerivAt_closedBall_centeredMass_spherical`,
  `Papers.arxiv_2412_03080.integral_sphere_totalMass_eq_closedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.integral_sphere_centeredMass_eq_closedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.hasDerivAt_closedBall_totalMass_hyperbolic`,
  `Papers.arxiv_2412_03080.hasDerivAt_closedBall_centeredMass_hyperbolic`:
  radial shell integral and derivative laws for unit-density balls and spheres.
* `Papers.arxiv_2412_03080.spherical_sphere_centeredMass_deriv_obtuse_counterexample`:
  explicit counterexample at $n = 2$, $r = 2\pi / 3$ showing the centered-mass derivative law
  requires acute radius $r < \pi / 2$ on $\mathbb{S}^n$.
* `Papers.arxiv_2412_03080.sphere_dim_zero_euclidean`,
  `Papers.arxiv_2412_03080.sphere_dim_zero_spherical`,
  `Papers.arxiv_2412_03080.sphere_dim_zero_hyperbolic`,
  `Papers.arxiv_2412_03080.sphere_dim_one_euclidean`,
  `Papers.arxiv_2412_03080.sphere_dim_one_spherical`,
  `Papers.arxiv_2412_03080.sphere_dim_one_hyperbolic`,
  `Papers.arxiv_2412_03080.sphere_dim_two_euclidean`,
  `Papers.arxiv_2412_03080.sphere_dim_two_spherical`,
  `Papers.arxiv_2412_03080.sphere_dim_two_hyperbolic`:
  explicit $S^0(r), S^1(r), S^2(r)$ table entries across the three geometries.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  4.2.2 (lines 1441–1470).

## Formalization Notes

* In `arXiv:2412.03080v1`, Subsection 4.2.2 (lines 1444–1469), the spherical radial derivative
  identity $\frac{\mathrm{d}}{\mathrm{d}r} m_{\mathrm{cen}}(B^n(r)) =
  m_{\mathrm{cen}}(S^{n-1}(r))$ holds on the acute range $0 < r < \pi / 2$ (and its shell integral
  on $0 \le r \le \pi / 2$), whereas for $\pi / 2 < r < \pi$ it fails because $m_{\mathrm{cen}}
  (S^{n-1}(r))$ carries $|\cos r|$, witnessed at $n = 2$, $r = 2\pi / 3$ by
  `spherical_sphere_centeredMass_deriv_obtuse_counterexample`. The $S^k(r)$ table rows on
  $\mathbb{S}^{k+1}$ likewise carry $|\cos r|$ for general $0 < r < \pi$ and match the paper's
  $\cos r$ formula for $0 < r \le \pi / 2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Radial Shell Integration and Differentiation Laws -/

private lemma integral_Ioo_congr_zero_r {f g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hfg : ∀ s ∈ Ioo 0 r, f s = g s) : (∫ s in (0 : ℝ)..r, f s) = ∫ s in (0 : ℝ)..r, g s := by
  rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private lemma hasDerivAt_const_mul_sinX_pow (G : GeometryKind) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun s ↦ unitBallVolConst n * sinX G s ^ n)
      ((n : ℝ) * unitBallVolConst n * sinX G r ^ (n - 1) * cosX G r) r :=
  (((hasDerivAt_sinX G r).pow n).const_mul (unitBallVolConst n)).congr_deriv (by ring)

private lemma integral_Ioo_sinX_pow_eq {G : GeometryKind} {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo 0 r, g s = (n : ℝ) * unitBallVolConst n * sinX G s ^ (n - 1) * cosX G s) :
    (∫ s in (0 : ℝ)..r, g s) = unitBallVolConst n * sinX G r ^ n := by
  have hc : Continuous fun x ↦ (n : ℝ) * unitBallVolConst n * sinX G x ^ (n - 1) * cosX G x :=
    (continuous_const.mul ((continuous_sinX G).pow _)).mul (continuous_cosX G)
  have h0 : sinX G 0 = 0 := by cases G <;> simp
  rw [integral_Ioo_congr_zero_r hr hg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_const_mul_sinX_pow G n x) (hc.intervalIntegrable 0 r), h0,
    zero_pow hn, mul_zero, sub_zero]

private lemma integral_Ioo_sinX_pow_total_eq (n : ℕ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Ioo 0 r, f s = (n : ℝ) * unitBallVolConst n * g s ^ (n - 1)) :
    (∫ s in (0 : ℝ)..r, f s) =
      unitBallVolConst n * ∫ φ in (0 : ℝ)..r, (n : ℝ) * g φ ^ (n - 1) := by
  rw [integral_Ioo_congr_zero_r hr hf, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma hasDerivAt_const_mul_pow_integral {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun s ↦ unitBallVolConst n * ∫ φ in (0 : ℝ)..s, (n : ℝ) * g φ ^ (n - 1))
      ((n : ℝ) * unitBallVolConst n * g r ^ (n - 1)) r :=
  have hf : Continuous (fun φ : ℝ ↦ (n : ℝ) * g φ ^ (n - 1)) :=
    continuous_const.mul (hg.pow (n - 1))
  ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul
    (unitBallVolConst n)).congr_deriv (by ring)

/-- Euclidean radial shell integral law for total mass (`1 ≤ n`, `0 ≤ r`). -/
theorem integral_sphere_totalMass_eq_closedBall_euclidean {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .euclidean n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, manifoldTotalMass .euclidean (n - 1) (Metric.sphere c s) 1) =
      manifoldTotalMass .euclidean n (Metric.closedBall c r) 1 := by
  rw [manifoldTotalMass_closedBall_euclidean c hr]
  simpa using integral_Ioo_sinX_pow_eq (G := .euclidean) (by omega) hr fun s hs ↦ by
    simpa using manifoldTotalMass_sphere_euclidean hn c hs.1

/-- Euclidean radial shell integral law for centered mass (`1 ≤ n`, `0 ≤ r`). -/
theorem integral_sphere_centeredMass_eq_closedBall_euclidean {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .euclidean n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, manifoldCenteredMass .euclidean (n - 1) (Metric.sphere c s) 1
        (fun _ _ ↦ zero_le_one)) =
      manifoldCenteredMass .euclidean n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) := by
  rw [manifoldCenteredMass_closedBall_euclidean c hr]
  simpa using integral_Ioo_sinX_pow_eq (G := .euclidean) (by omega) hr fun s hs ↦ by
    simpa using manifoldCenteredMass_sphere_euclidean hn c hs.1

/-- Euclidean radial derivative law for total mass (`1 ≤ n`, `0 < r`). -/
theorem hasDerivAt_closedBall_totalMass_euclidean {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .euclidean n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ manifoldTotalMass .euclidean n (Metric.closedBall c s) 1)
      (manifoldTotalMass .euclidean (n - 1) (Metric.sphere c r) 1) r := by
  rw [manifoldTotalMass_sphere_euclidean hn c hr]
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using hasDerivAt_const_mul_sinX_pow .euclidean n r)
    (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦ manifoldTotalMass_closedBall_euclidean c hs.le)

/-- Euclidean radial derivative law for centered mass (`1 ≤ n`, `0 < r`). -/
theorem hasDerivAt_closedBall_centeredMass_euclidean {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .euclidean n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ manifoldCenteredMass .euclidean n (Metric.closedBall c s) 1
        (fun _ _ ↦ zero_le_one))
      (manifoldCenteredMass .euclidean (n - 1) (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one)) r := by
  rw [manifoldCenteredMass_sphere_euclidean hn c hr]
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using hasDerivAt_const_mul_sinX_pow .euclidean n r)
    (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦
      manifoldCenteredMass_closedBall_euclidean c hs.le)

/-- Spherical radial shell integral law for total mass (`1 ≤ n`, `0 ≤ r ≤ π`). -/
theorem integral_sphere_totalMass_eq_closedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    (∫ s in (0 : ℝ)..r, manifoldTotalMass .spherical (n - 1) (Metric.sphere c s) 1) =
      manifoldTotalMass .spherical n (Metric.closedBall c r) 1 := by
  rw [manifoldTotalMass_closedBall_spherical hn c hr0 hrpi]
  exact integral_Ioo_sinX_pow_total_eq n Real.sin hr0 fun s hs ↦
    manifoldTotalMass_sphere_spherical hn c hs.1 (hs.2.trans_le hrpi)

/-- Spherical radial shell integral law for centered mass (`1 ≤ n`, `0 ≤ r ≤ π / 2`). -/
theorem integral_sphere_centeredMass_eq_closedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 ≤ r) (hrpi2 : r ≤ Real.pi / 2) :
    (∫ s in (0 : ℝ)..r, manifoldCenteredMass .spherical (n - 1) (Metric.sphere c s) 1
        (fun _ _ ↦ zero_le_one)) =
      manifoldCenteredMass .spherical n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) := by
  rw [manifoldCenteredMass_closedBall_spherical hn c hr0
    (hrpi2.trans (half_lt_self Real.pi_pos).le)]
  simpa using integral_Ioo_sinX_pow_eq (G := .spherical) (by omega) hr0 fun s hs ↦ by
    simpa using manifoldCenteredMass_sphere_spherical_of_le_pi_div_two hn c hs.1
      (hs.2.le.trans hrpi2)

/-- Spherical radial derivative law for total mass (`1 ≤ n`, `0 < r < π`). -/
theorem hasDerivAt_closedBall_totalMass_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    HasDerivAt (fun s ↦ manifoldTotalMass .spherical n (Metric.closedBall c s) 1)
      (manifoldTotalMass .spherical (n - 1) (Metric.sphere c r) 1) r := by
  rw [manifoldTotalMass_sphere_spherical hn c hr0 hrpi]
  exact (hasDerivAt_const_mul_pow_integral Real.continuous_sin n r).congr_of_eventuallyEq
    (Eventually.mono (Ioo_mem_nhds hr0 hrpi) fun s hs ↦
      manifoldTotalMass_closedBall_spherical hn c hs.1.le hs.2.le)

/-- Spherical radial derivative law for centered mass (`1 ≤ n`, `0 < r < π / 2`). -/
theorem hasDerivAt_closedBall_centeredMass_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi2 : r < Real.pi / 2) :
    HasDerivAt (fun s ↦ manifoldCenteredMass .spherical n (Metric.closedBall c s) 1
        (fun _ _ ↦ zero_le_one))
      (manifoldCenteredMass .spherical (n - 1) (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one)) r := by
  rw [manifoldCenteredMass_sphere_spherical_of_lt_pi_div_two hn c hr0 hrpi2]
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using hasDerivAt_const_mul_sinX_pow .spherical n r)
    (Eventually.mono (Ioo_mem_nhds hr0 (hrpi2.trans (half_lt_self Real.pi_pos))) fun s hs ↦
      manifoldCenteredMass_closedBall_spherical hn c hs.1.le hs.2.le)

/-- **Counterexample (`n = 2`, `r = 2π / 3`)**: spherical ball centered-mass derivative fails. -/
theorem spherical_sphere_centeredMass_deriv_obtuse_counterexample :
    let c := ModelSpace.basePoint .spherical 2
    ¬ HasDerivAt (fun s ↦ manifoldCenteredMass .spherical 2 (Metric.closedBall c s) 1
        (fun _ _ ↦ zero_le_one))
      (manifoldCenteredMass .spherical 1 (Metric.sphere c (2 * Real.pi / 3)) 1
        (fun _ _ ↦ zero_le_one)) (2 * Real.pi / 3) := by
  dsimp only; set c := ModelSpace.basePoint .spherical 2; intro hd
  have hev : (fun s ↦ manifoldCenteredMass .spherical 2 (Metric.closedBall c s) 1
      (fun _ _ ↦ zero_le_one)) =ᶠ[𝓝 (2 * Real.pi / 3)] fun s ↦ Real.pi * Real.sin s ^ 2 :=
    Eventually.mono (Ioo_mem_nhds (by positivity : 0 < 2 * Real.pi / 3)
      (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi)) fun s hs ↦
      (closedBall_dim_two_spherical c hs.1.le hs.2.le).2
  have hd_true : HasDerivAt (fun s ↦ Real.pi * Real.sin s ^ 2)
      (2 * Real.pi * Real.sin (2 * Real.pi / 3) * Real.cos (2 * Real.pi / 3))
      (2 * Real.pi / 3) :=
    (((Real.hasDerivAt_sin (2 * Real.pi / 3)).pow 2).const_mul Real.pi).congr_deriv
      (by push_cast; ring)
  exact spherical_sphere_centeredMass_obtuse_counterexample
    (hd.unique (hd_true.congr_of_eventuallyEq hev))

/-- Hyperbolic radial shell integral law for total mass (`1 ≤ n`, `0 ≤ r`). -/
theorem integral_sphere_totalMass_eq_closedBall_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, manifoldTotalMass .hyperbolic (n - 1) (Metric.sphere c s) 1) =
      manifoldTotalMass .hyperbolic n (Metric.closedBall c r) 1 := by
  rw [manifoldTotalMass_closedBall_hyperbolic hn c hr]
  exact integral_Ioo_sinX_pow_total_eq n Real.sinh hr fun s hs ↦
    manifoldTotalMass_sphere_hyperbolic hn c hs.1

/-- Hyperbolic radial shell integral law for centered mass (`1 ≤ n`, `0 ≤ r`). -/
theorem integral_sphere_centeredMass_eq_closedBall_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, manifoldCenteredMass .hyperbolic (n - 1) (Metric.sphere c s) 1
        (fun _ _ ↦ zero_le_one)) =
      manifoldCenteredMass .hyperbolic n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) := by
  rw [manifoldCenteredMass_closedBall_hyperbolic hn c hr]
  simpa using integral_Ioo_sinX_pow_eq (G := .hyperbolic) (by omega) hr fun s hs ↦ by
    simpa using manifoldCenteredMass_sphere_hyperbolic hn c hs.1

/-- Hyperbolic radial derivative law for total mass (`1 ≤ n`, `0 < r`). -/
theorem hasDerivAt_closedBall_totalMass_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ manifoldTotalMass .hyperbolic n (Metric.closedBall c s) 1)
      (manifoldTotalMass .hyperbolic (n - 1) (Metric.sphere c r) 1) r := by
  rw [manifoldTotalMass_sphere_hyperbolic hn c hr]
  exact (hasDerivAt_const_mul_pow_integral Real.continuous_sinh n r).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦
      manifoldTotalMass_closedBall_hyperbolic hn c hs.le)

/-- Hyperbolic radial derivative law for centered mass (`1 ≤ n`, `0 < r`). -/
theorem hasDerivAt_closedBall_centeredMass_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ manifoldCenteredMass .hyperbolic n (Metric.closedBall c s) 1
        (fun _ _ ↦ zero_le_one))
      (manifoldCenteredMass .hyperbolic (n - 1) (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one)) r := by
  rw [manifoldCenteredMass_sphere_hyperbolic hn c hr]
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using hasDerivAt_const_mul_sinX_pow .hyperbolic n r)
    (Eventually.mono (Ioi_mem_nhds hr) fun s hs ↦
      manifoldCenteredMass_closedBall_hyperbolic hn c hs.le)

/-! ### 2. Explicit $S^k(r)$ Table Rows (`k = 0, 1, 2`) -/

/-- Euclidean $S^0(r)$ (`0 < r` in $\mathbb{E}^1$): total and centered mass equal `2`. -/
theorem sphere_dim_zero_euclidean (c : ModelSpace .euclidean 1) {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .euclidean 0 (Metric.sphere c r) 1 = 2 ∧
      manifoldCenteredMass .euclidean 0 (Metric.sphere c r) 1 (fun _ _ ↦ zero_le_one) = 2 :=
  ⟨by simp [manifoldTotalMass_sphere_euclidean le_rfl c hr, unitBallVolConst_one],
    by simp [manifoldCenteredMass_sphere_euclidean le_rfl c hr, unitBallVolConst_one]⟩

/-- Spherical $S^0(r)$ (`0 < r < π`): total `2`, centered `2 |cos r|` (`2 cos r` on `r ≤ π/2`). -/
theorem sphere_dim_zero_spherical (c : ModelSpace .spherical 1) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldTotalMass .spherical 0 (Metric.sphere c r) 1 = 2 ∧
      manifoldCenteredMass .spherical 0 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * |Real.cos r| ∧
      (r ≤ Real.pi / 2 → manifoldCenteredMass .spherical 0 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.cos r) :=
  ⟨by simp [manifoldTotalMass_sphere_spherical le_rfl c hr0 hrpi, unitBallVolConst_one],
    by simp [manifoldCenteredMass_sphere_spherical le_rfl c hr0 hrpi, unitBallVolConst_one],
    fun h ↦ by simp [manifoldCenteredMass_sphere_spherical_of_le_pi_div_two le_rfl c hr0 h,
      unitBallVolConst_one]⟩

/-- Hyperbolic $S^0(r)$ (`0 < r` in $\mathbb{H}^1$): total mass `2` and centered `2 cosh r`. -/
theorem sphere_dim_zero_hyperbolic (c : ModelSpace .hyperbolic 1) {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .hyperbolic 0 (Metric.sphere c r) 1 = 2 ∧
      manifoldCenteredMass .hyperbolic 0 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.cosh r :=
  ⟨by simp [manifoldTotalMass_sphere_hyperbolic le_rfl c hr, unitBallVolConst_one],
    by simp [manifoldCenteredMass_sphere_hyperbolic le_rfl c hr, unitBallVolConst_one]⟩

/-- Euclidean $S^1(r)$ (`0 < r` in $\mathbb{E}^2$): total and centered mass equal `2 π r`. -/
theorem sphere_dim_one_euclidean (c : ModelSpace .euclidean 2) {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .euclidean 1 (Metric.sphere c r) 1 = 2 * Real.pi * r ∧
      manifoldCenteredMass .euclidean 1 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.pi * r :=
  ⟨by simp [manifoldTotalMass_sphere_euclidean (by decide) c hr, unitBallVolConst_two],
    by simp [manifoldCenteredMass_sphere_euclidean (by decide) c hr, unitBallVolConst_two]⟩

/-- Spherical $S^1(r)$ (`0 < r < π`): total `2 π sin r`, centered `2 π sin r |cos r|`. -/
theorem sphere_dim_one_spherical (c : ModelSpace .spherical 2) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldTotalMass .spherical 1 (Metric.sphere c r) 1 = 2 * Real.pi * Real.sin r ∧
      manifoldCenteredMass .spherical 1 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.pi * Real.sin r * |Real.cos r| ∧
      (r ≤ Real.pi / 2 → manifoldCenteredMass .spherical 1 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.pi * Real.sin r * Real.cos r) :=
  ⟨by simp [manifoldTotalMass_sphere_spherical (by decide) c hr0 hrpi, unitBallVolConst_two],
    by simp [manifoldCenteredMass_sphere_spherical (by decide) c hr0 hrpi, unitBallVolConst_two],
    fun h ↦ by simp [manifoldCenteredMass_sphere_spherical_of_le_pi_div_two (by decide) c hr0 h,
      unitBallVolConst_two]⟩

/-- Hyperbolic $S^1(r)$ (`0 < r`): total `2 π sinh r` and centered `2 π sinh r cosh r`. -/
theorem sphere_dim_one_hyperbolic (c : ModelSpace .hyperbolic 2) {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .hyperbolic 1 (Metric.sphere c r) 1 = 2 * Real.pi * Real.sinh r ∧
      manifoldCenteredMass .hyperbolic 1 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.pi * Real.sinh r * Real.cosh r :=
  ⟨by simp [manifoldTotalMass_sphere_hyperbolic (by decide) c hr, unitBallVolConst_two],
    by simp [manifoldCenteredMass_sphere_hyperbolic (by decide) c hr, unitBallVolConst_two]⟩

/-- Euclidean $S^2(r)$ (`0 < r` in $\mathbb{E}^3$): total and centered mass equal `4 π r^2`. -/
theorem sphere_dim_two_euclidean (c : ModelSpace .euclidean 3) {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .euclidean 2 (Metric.sphere c r) 1 = 4 * Real.pi * r ^ 2 ∧
      manifoldCenteredMass .euclidean 2 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi * r ^ 2 :=
  ⟨by rw [manifoldTotalMass_sphere_euclidean (by decide) c hr, unitBallVolConst_three]
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring,
    by rw [manifoldCenteredMass_sphere_euclidean (by decide) c hr, unitBallVolConst_three]
       simp only [Nat.cast_ofNat, Nat.reduceSub]; ring⟩

/-- Spherical $S^2(r)$ (`0 < r < π`): total `4 π sin r^2`, centered `4 π sin r^2 |cos r|`. -/
theorem sphere_dim_two_spherical (c : ModelSpace .spherical 3) {r : ℝ}
    (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldTotalMass .spherical 2 (Metric.sphere c r) 1 = 4 * Real.pi * Real.sin r ^ 2 ∧
      manifoldCenteredMass .spherical 2 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi * Real.sin r ^ 2 * |Real.cos r| ∧
      (r ≤ Real.pi / 2 → manifoldCenteredMass .spherical 2 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi * Real.sin r ^ 2 * Real.cos r) :=
  ⟨by rw [manifoldTotalMass_sphere_spherical (by decide) c hr0 hrpi, unitBallVolConst_three]
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring,
    by rw [manifoldCenteredMass_sphere_spherical (by decide) c hr0 hrpi, unitBallVolConst_three]
       simp only [Nat.cast_ofNat, Nat.reduceSub]; ring,
    fun h ↦ by
      rw [manifoldCenteredMass_sphere_spherical_of_le_pi_div_two (by decide) c hr0 h,
        unitBallVolConst_three]
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring⟩

/-- Hyperbolic $S^2(r)$ (`0 < r`): total `4 π sinh r^2` and centered `4 π sinh r^2 cosh r`. -/
theorem sphere_dim_two_hyperbolic (c : ModelSpace .hyperbolic 3) {r : ℝ} (hr : 0 < r) :
    manifoldTotalMass .hyperbolic 2 (Metric.sphere c r) 1 = 4 * Real.pi * Real.sinh r ^ 2 ∧
      manifoldCenteredMass .hyperbolic 2 (Metric.sphere c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi * Real.sinh r ^ 2 * Real.cosh r :=
  ⟨by rw [manifoldTotalMass_sphere_hyperbolic (by decide) c hr, unitBallVolConst_three]
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring,
    by rw [manifoldCenteredMass_sphere_hyperbolic (by decide) c hr, unitBallVolConst_three]
       simp only [Nat.cast_ofNat, Nat.reduceSub]; ring⟩

end Papers.arxiv_2412_03080
