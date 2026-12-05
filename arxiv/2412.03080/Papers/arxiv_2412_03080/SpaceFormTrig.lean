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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2412_03080.Hyperplanes
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Spherical Angular Integrals, Space-Form Right-Triangle Laws, and Polygon/Cone Integrals

Unit-ball volume constants $\omega_n = \pi^{n/2} / \Gamma(n/2 + 1)$ and spherical angular
Jacobian and coordinate integrals, genuine geodesic right-triangle trigonometry in $\mathbb{S}^n$
and $\mathbb{H}^n$ (including explicit polar realizations in $\mathbb{S}^2$ and $\mathbb{H}^2$),
and exact definite integrals for non-Euclidean regular polygons and right circular cones under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.unitBallVolConst`,
  `Papers.arxiv_2412_03080.mul_unitBallVolConst_eq_roundSphereVolume`,
  `Papers.arxiv_2412_03080.volume_ball_eq_unitBallVolConst`,
  `Papers.arxiv_2412_03080.angularBox`,
  `Papers.arxiv_2412_03080.setIntegral_angularBox_jacobian`,
  `Papers.arxiv_2412_03080.setIntegral_angularBox_unitSphereParam_eq_zero`:
  Euclidean unit-ball constant $\omega_n$, relation $n \omega_n = \mathrm{Vol}(S^{n-1})$,
  Euclidean ball/closed-ball volumes, and spherical angular Jacobian and vanishing coordinate
  integrals.
* `Papers.arxiv_2412_03080.geodesicTangentVec`,
  `Papers.arxiv_2412_03080.unitGeodesicDir`,
  `Papers.arxiv_2412_03080.geodesicAngle`,
  `Papers.arxiv_2412_03080.IsRightAngleAt`,
  `Papers.arxiv_2412_03080.spherical_right_triangle_laws`,
  `Papers.arxiv_2412_03080.hyperbolic_right_triangle_laws`,
  `Papers.arxiv_2412_03080.isRightAngleAt_polar_iff_spherical`,
  `Papers.arxiv_2412_03080.isRightAngleAt_polar_iff_hyperbolic`:
  intrinsic geodesic initial tangent vectors, interior angles, right-angle predicate, spherical
  and hyperbolic right-triangle laws, polar coordinate realizations in $\mathbb{S}^2$ and
  $\mathbb{H}^2$, and polar radius identities.
* `Papers.arxiv_2412_03080.integral_spherical_polygon_sector`,
  `Papers.arxiv_2412_03080.integral_spherical_regular_ngon`,
  `Papers.arxiv_2412_03080.integral_hyperbolic_polygon_sector_log`,
  `Papers.arxiv_2412_03080.integral_hyperbolic_regular_ngon`,
  `Papers.arxiv_2412_03080.integral_spherical_right_cone`,
  `Papers.arxiv_2412_03080.integral_hyperbolic_right_cone`:
  closed-form definite integrals for spherical and hyperbolic regular $n$-gons and right
  circular cones.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsections 4.2.1–4.2.3 (`\label{narea}`, lines 1380–1535) and Subsections 5.4.2–5.4.3
  (`\label{cone}`, lines 2317–2386).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Unit-Ball Constant $\omega_n$ and Spherical Angular Integrals -/

/-- Volume constant $\omega_n = \pi^{n/2} / \Gamma(n/2 + 1)$ of the Euclidean unit $n$-ball. -/
def unitBallVolConst (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

theorem unitBallVolConst_def (n : ℕ) :
    unitBallVolConst n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by rfl

/-- Strict positivity $\omega_n > 0$ for every $n \in \mathbb{N}$. -/
theorem unitBallVolConst_pos (n : ℕ) : 0 < unitBallVolConst n :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

theorem unitBallVolConst_ne_zero (n : ℕ) : unitBallVolConst n ≠ 0 :=
  (unitBallVolConst_pos n).ne'

@[simp, grind =] theorem unitBallVolConst_zero : unitBallVolConst 0 = 1 := by
  simp [unitBallVolConst_def]

@[simp, grind =] theorem unitBallVolConst_one : unitBallVolConst 1 = 2 := by
  rw [unitBallVolConst_def]
  push_cast
  rw [← Real.sqrt_eq_rpow, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

@[simp, grind =] theorem unitBallVolConst_two : unitBallVolConst 2 = Real.pi := by
  rw [unitBallVolConst_def]
  push_cast
  rw [div_self two_ne_zero, Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    mul_one, div_one]

@[simp, grind =] theorem unitBallVolConst_three :
    unitBallVolConst 3 = 4 * Real.pi / 3 := by
  rw [unitBallVolConst_def]
  push_cast
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi, hgam]
  field_simp [hsq]

/-- Surface-to-ball constant identity $(m + 1) \omega_{m+1} = \mathrm{Vol}(S^m)$. -/
theorem succ_mul_unitBallVolConst (m : ℕ) :
    ((m : ℝ) + 1) * unitBallVolConst (m + 1) = TauCeti.roundSphereVolume m := by
  rw [unitBallVolConst_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hexp : ((m + 1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 := by push_cast; ring
  have hne : ((m : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hgam_ne : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hexp, Real.Gamma_add_one hne]
  field_simp [hne, hgam_ne]

/-- Surface-to-ball constant identity $n \omega_n = \mathrm{Vol}(S^{n-1})$ for $1 \le n$. -/
theorem mul_unitBallVolConst_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * unitBallVolConst n = TauCeti.roundSphereVolume (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using succ_mul_unitBallVolConst m

private lemma sqrt_pi_pow_div_Gamma_eq_unitBallVolConst (n : ℕ) :
    Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) = unitBallVolConst n := by
  rw [unitBallVolConst_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le]
  congr 2; ring

/-- Volume of `Metric.ball x r` in `EuclideanSpace ℝ (Fin n)` for `1 ≤ n` and `0 ≤ r`. -/
theorem volume_ball_eq_unitBallVolConst {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (unitBallVolConst n * r ^ n) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    sqrt_pi_pow_div_Gamma_eq_unitBallVolConst, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr n), mul_comm]

/-- Volume of `Metric.ball x r` in `EuclideanSpace ℝ (Fin n)` for `0 < r` and arbitrary `n`. -/
theorem volume_ball_eq_unitBallVolConst_of_pos {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (unitBallVolConst n * r ^ n) := by
  cases n with
  | zero =>
      have hball : Metric.ball x r = Set.univ := by ext y; simp [Subsingleton.elim y x, hr]
      rw [hball, unitBallVolConst_zero, pow_zero, mul_one, ENNReal.ofReal_one,
        ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
          MeasurableSet.univ.nullMeasurableSet]
      simp [volume_pi]
  | succ m =>
      exact volume_ball_eq_unitBallVolConst (Nat.succ_le_succ (Nat.zero_le m)) x hr.le

/-- Volume of `Metric.closedBall x r` in `EuclideanSpace ℝ (Fin n)` for `0 ≤ r` and any `n`. -/
theorem volume_closedBall_eq_unitBallVolConst {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolConst n * r ^ n) := by
  cases n with
  | zero =>
      have hball : Metric.closedBall x r = Set.univ := by
        ext y; simp [Subsingleton.elim y x, hr]
      rw [hball, unitBallVolConst_zero, pow_zero, mul_one, ENNReal.ofReal_one,
        ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
          MeasurableSet.univ.nullMeasurableSet]
      simp [volume_pi]
  | succ m =>
      rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball,
        volume_ball_eq_unitBallVolConst (Nat.succ_le_succ (Nat.zero_le m)) x hr]

/-- Upper endpoint of the $j$-th spherical angle coordinate in `angularBox m`: `π` for
`0 ≤ j < m - 1` and `2 * π` for `j = m - 1`. -/
def angularUpper (m : ℕ) (j : Fin m) : ℝ :=
  if j.1 + 1 = m then 2 * Real.pi else Real.pi

theorem angularUpper_def (m : ℕ) (j : Fin m) :
    angularUpper m j = if j.1 + 1 = m then 2 * Real.pi else Real.pi := by rfl

@[simp, grind =] theorem angularUpper_last (k : ℕ) :
    angularUpper (k + 1) (Fin.last k) = 2 * Real.pi := by simp [angularUpper_def]

@[simp, grind =] theorem angularUpper_castSucc {k : ℕ} (j : Fin k) :
    angularUpper (k + 1) j.castSucc = Real.pi := by
  have hj := j.isLt
  rw [angularUpper_def]
  exact ite_eq_right_iff.mpr fun h ↦ by simp only [Fin.val_castSucc] at h; omega

private lemma angularUpper_succ_zero (k : ℕ) : angularUpper (k + 2) 0 = Real.pi := by
  rw [angularUpper_def]
  exact ite_eq_right_iff.mpr fun h ↦ by simp at h

private lemma angularUpper_succ_succ {m : ℕ} (j : Fin m) :
    angularUpper (m + 1) j.succ = angularUpper m j := by
  simp only [angularUpper_def, Fin.val_succ]
  by_cases h : j.1 + 1 = m
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h2 ↦ by omega

/-- Standard spherical angular domain $[0, \pi]^{m-1} \times [0, 2\pi] \subseteq \mathbb{R}^m$
for `m ≥ 1` (and `Set.univ` for `m = 0`). -/
def angularBox (m : ℕ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun j ↦ Icc 0 (angularUpper m j)

theorem angularBox_def (m : ℕ) :
    angularBox m = Set.univ.pi fun j ↦ Icc 0 (angularUpper m j) := by rfl

@[simp, grind =] theorem angularBox_zero : angularBox 0 = Set.univ := by
  ext ψ; simp [angularBox_def]

@[simp, grind =] theorem mem_angularBox {m : ℕ} {ψ : Fin m → ℝ} :
    ψ ∈ angularBox m ↔ ∀ j : Fin m, ψ j ∈ Icc 0 (angularUpper m j) := by
  simp only [angularBox_def, Set.mem_univ_pi]

theorem mem_angularBox_succ_iff {k : ℕ} {ψ : Fin (k + 1) → ℝ} :
    ψ ∈ angularBox (k + 1) ↔
      (∀ j : Fin k, ψ j.castSucc ∈ Icc 0 Real.pi) ∧
        ψ (Fin.last k) ∈ Icc 0 (2 * Real.pi) := by
  rw [mem_angularBox]
  exact ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last k)⟩,
    fun ⟨hi, hl⟩ j ↦ Fin.lastCases (by simpa using hl) (fun i ↦ by simpa using hi i) j⟩

/-- Beta-Gamma evaluation $\int_0^\pi \sin^k x \, \mathrm{d}x =
\sqrt{\pi} \, \Gamma((k+1)/2) / \Gamma((k+2)/2)$. -/
theorem integral_sin_pow_zero_pi_eq_sqrt_pi_mul_Gamma_div_Gamma (k : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ k) =
      Real.sqrt Real.pi * Real.Gamma (((k : ℝ) + 1) / 2) /
        Real.Gamma (((k : ℝ) + 2) / 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        Nat.cast_zero, zero_add]
      rw [Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
        Real.mul_self_sqrt Real.pi_pos.le]
    · rw [show 0 + 1 = 1 by rfl]
      simp_rw [pow_one]
      rw [integral_sin, Real.cos_zero, Real.cos_pi,
        Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
        show ((1 : ℝ) + 2) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsq]
      ring
    · rw [integral_sin_pow, ih m (by omega)]
      simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m), zero_mul,
        sub_self, zero_div, zero_add]
      have hg1 : Real.Gamma ((((m + 2 : ℕ) : ℝ) + 1) / 2) =
          (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
        rw [show ((((m + 2 : ℕ) : ℝ) + 1) / 2) = (((m : ℝ) + 1) / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      have hg2 : Real.Gamma ((((m + 2 : ℕ) : ℝ) + 2) / 2) =
          (((m : ℝ) + 2) / 2) * Real.Gamma (((m : ℝ) + 2) / 2) := by
        rw [show ((((m + 2 : ℕ) : ℝ) + 2) / 2) = (((m : ℝ) + 2) / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      have hne1 : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hne2 : Real.Gamma (((m : ℝ) + 2) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      rw [hg1, hg2]
      field_simp [hne1, hne2]

/-- Base `m = 0` evaluation of the angular Jacobian integral on `angularBox 0`. -/
theorem setIntegral_angularBox_jacobian_zero :
    (∫ ψ in angularBox 0, (∏ j : Fin 0, Real.sin (ψ j) ^ (0 - 1 - j.1))) = 1 := by
  rw [angularBox_def, volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun j (x : ℝ) ↦ Real.sin x ^ (0 - 1 - j.1))]
  simp

/-- **Spherical angular Jacobian integral**: for every `m ≥ 1`,
$\int_{\mathrm{angularBox}(m)} \prod_{j < m} \sin^{m - 1 - j}(\psi_j) \, \mathrm{d}\psi
= (m + 1) \omega_{m+1}$. -/
theorem setIntegral_angularBox_jacobian {m : ℕ} (hm : 1 ≤ m) :
    (∫ ψ in angularBox m, (∏ j : Fin m, Real.sin (ψ j) ^ (m - 1 - j.1))) =
      ((m : ℝ) + 1) * unitBallVolConst (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  rw [angularBox_def, volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun j (x : ℝ) ↦ Real.sin x ^ (k + 1 - 1 - j.1)),
    succ_mul_unitBallVolConst]
  induction k with
  | zero =>
      rw [Fin.prod_univ_one]
      change (∫ x in Icc 0 (angularUpper 1 (Fin.last 0)), Real.sin x ^ 0) =
        TauCeti.roundSphereVolume 1
      rw [angularUpper_last 0, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← succ_mul_unitBallVolConst 1]
      simp; ring
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      have h0 : (∫ x in Icc 0 (angularUpper (n + 2) 0),
          Real.sin x ^ (n + 2 - 1 - (0 : Fin (n + 2)).1)) =
          Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2) /
            Real.Gamma (((n : ℝ) + 3) / 2) := by
        rw [angularUpper_succ_zero, Fin.val_zero,
          show n + 2 - 1 - 0 = n + 1 by omega, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le,
          integral_sin_pow_zero_pi_eq_sqrt_pi_mul_Gamma_div_Gamma]
        have h1 : (((n + 1 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 2) / 2 := by push_cast; ring
        have h2 : (((n + 1 : ℕ) : ℝ) + 2) / 2 = ((n : ℝ) + 3) / 2 := by push_cast; ring
        rw [h1, h2]
      have htail : (∏ i : Fin (n + 1),
          ∫ x in Icc 0 (angularUpper (n + 2) i.succ),
            Real.sin x ^ (n + 2 - 1 - (i.succ).1)) =
          TauCeti.roundSphereVolume (n + 1) := by
        rw [← ih]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [angularUpper_succ_succ]
        have hexp : n + 2 - 1 - (i.succ).1 = n + 1 - 1 - i.1 := by simp [Fin.val_succ]
        rw [hexp]
      rw [h0, htail, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
        TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
      have hpi : Real.sqrt Real.pi * Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2) =
          Real.pi ^ ((((n + 2 : ℕ) : ℝ) + 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
        congr 1; push_cast; ring
      have hg1 : ((((n + 1 : ℕ) : ℝ) + 1) / 2) = ((n : ℝ) + 2) / 2 := by push_cast; ring
      have hg2 : ((((n + 2 : ℕ) : ℝ) + 1) / 2) = ((n : ℝ) + 3) / 2 := by push_cast; ring
      have hne1 : Real.Gamma (((n : ℝ) + 2) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hne2 : Real.Gamma (((n : ℝ) + 3) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      calc (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2) /
              Real.Gamma (((n : ℝ) + 3) / 2)) *
            (2 * Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2) /
              Real.Gamma ((((n + 1 : ℕ) : ℝ) + 1) / 2))
          = 2 * (Real.sqrt Real.pi * Real.pi ^ ((((n + 1 : ℕ) : ℝ) + 1) / 2)) /
              Real.Gamma (((n : ℝ) + 3) / 2) := by rw [hg1]; field_simp [hne1, hne2]
        _ = 2 * Real.pi ^ ((((n + 2 : ℕ) : ℝ) + 1) / 2) /
              Real.Gamma ((((n + 2 : ℕ) : ℝ) + 1) / 2) := by rw [hpi, hg2]

private def unitSphereFactor : ∀ (m : ℕ), Fin (m + 1) → Fin m → ℝ → ℝ
  | 0, _, j, _ => Fin.elim0 j
  | m + 1, i, j, x =>
      Fin.cases
        (Fin.lastCases (Real.cos x) (fun _ ↦ Real.sin x) i)
        (fun j' ↦ Fin.lastCases 1 (fun i' ↦ unitSphereFactor m i' j' x) i)
        j

private lemma prod_unitSphereFactor_eq (m : ℕ) (i : Fin (m + 1)) (ψ : Fin m → ℝ) :
    (∏ j : Fin m, unitSphereFactor m i j (ψ j)) = unitSphereParam m ψ i := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Fin.prod_univ_succ]
      refine Fin.lastCases ?_ ?_ i
      · simp [unitSphereFactor]
      · intro i'
        simp only [unitSphereFactor, Fin.cases_zero, Fin.lastCases_castSucc, Fin.cases_succ,
          unitSphereParam_succ_castSucc]
        rw [ih i' (fun j ↦ ψ j.succ)]

private lemma integral_cos_mul_sin_pow_zero_pi (k : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos x * Real.sin x ^ k) = 0 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ Real.sin t ^ (k + 1) / ((k : ℝ) + 1))
        (Real.cos x * Real.sin x ^ k) x := fun x _ ↦ by
    refine (((Real.hasDerivAt_sin x).pow (k + 1)).div_const ((k : ℝ) + 1)).congr_deriv ?_
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hint : IntervalIntegrable (fun x ↦ Real.cos x * Real.sin x ^ k) volume 0 Real.pi :=
    (Real.continuous_cos.mul (Real.continuous_sin.pow k)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [zero_pow (Nat.succ_ne_zero k)]

/-- **Vanishing of spatial spherical coordinate integrals**: for every `m ≥ 1` and every
`i : Fin (m + 1)`,
$\int_{\mathrm{angularBox}(m)} u_i(\psi) \prod_{j < m} \sin^{m - 1 - j}(\psi_j) \, \mathrm{d}\psi
= 0$. -/
theorem setIntegral_angularBox_unitSphereParam_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (m + 1)) :
    (∫ ψ in angularBox m,
      unitSphereParam m ψ i * (∏ j : Fin m, Real.sin (ψ j) ^ (m - 1 - j.1))) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  have hprod : (fun ψ : Fin (k + 1) → ℝ ↦
      unitSphereParam (k + 1) ψ i *
        (∏ j : Fin (k + 1), Real.sin (ψ j) ^ (k + 1 - 1 - j.1))) =
      fun ψ ↦ ∏ j : Fin (k + 1),
        (unitSphereFactor (k + 1) i j (ψ j) * Real.sin (ψ j) ^ (k + 1 - 1 - j.1)) := by
    ext ψ; rw [← prod_unitSphereFactor_eq (k + 1) i ψ, ← Finset.prod_mul_distrib]
  rw [hprod, angularBox_def, volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun j (x : ℝ) ↦ unitSphereFactor (k + 1) i j x * Real.sin x ^ (k + 1 - 1 - j.1))]
  clear hprod
  induction k with
  | zero =>
      rw [Fin.prod_univ_one]
      change (∫ x in Icc 0 (angularUpper 1 (Fin.last 0)),
        unitSphereFactor 1 i 0 x * Real.sin x ^ 0) = 0
      rw [angularUpper_last 0, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine Fin.lastCases ?_ ?_ i
      · simp only [unitSphereFactor, Fin.cases_zero, Fin.lastCases_last, pow_zero, mul_one]
        rw [integral_cos]; simp
      · intro i'
        fin_cases i'
        simp only [unitSphereFactor, Fin.cases_zero, Fin.lastCases_castSucc, pow_zero, mul_one]
        rw [integral_sin]; simp
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      refine Fin.lastCases ?_ ?_ i
      · have h0 : (∫ x in Icc 0 (angularUpper (n + 2) 0),
            unitSphereFactor (n + 2) (Fin.last (n + 2)) 0 x *
              Real.sin x ^ (n + 2 - 1 - (0 : Fin (n + 2)).1)) = 0 := by
          rw [angularUpper_succ_zero, Fin.val_zero,
            show n + 2 - 1 - 0 = n + 1 by omega, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le Real.pi_pos.le]
          simpa [unitSphereFactor] using integral_cos_mul_sin_pow_zero_pi (n + 1)
        rw [h0, zero_mul]
      · intro i'
        have htail : (∏ j : Fin (n + 1),
            ∫ x in Icc 0 (angularUpper (n + 2) j.succ),
              unitSphereFactor (n + 2) i'.castSucc j.succ x *
                Real.sin x ^ (n + 2 - 1 - (j.succ).1)) = 0 := by
          refine Eq.trans (Finset.prod_congr rfl fun j _ ↦ ?_) (ih i')
          rw [angularUpper_succ_succ]
          have hexp : n + 2 - 1 - (j.succ).1 = n + 1 - 1 - j.1 := by simp [Fin.val_succ]
          rw [hexp]
          simp only [unitSphereFactor, Fin.cases_succ, Fin.lastCases_castSucc]
        rw [htail, mul_zero]

/-- Unified radial integral $\int_0^r \cos_X(\varphi) \sin_X(\varphi)^m \, \mathrm{d}\varphi =
\sin_X(r)^{m+1} / (m + 1)$ across all three geometries. -/
theorem integral_cosX_mul_sinX_pow (G : GeometryKind) (m : ℕ) (r : ℝ) :
    (∫ φ in (0 : ℝ)..r, cosX G φ * sinX G φ ^ m) =
      sinX G r ^ (m + 1) / ((m : ℝ) + 1) := by
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun t ↦ sinX G t ^ (m + 1) / ((m : ℝ) + 1))
        (cosX G φ * sinX G φ ^ m) φ := fun φ _ ↦ by
    refine (((hasDerivAt_sinX G φ).pow (m + 1)).div_const ((m : ℝ) + 1)).congr_deriv ?_
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  have hint : IntervalIntegrable (fun φ ↦ cosX G φ * sinX G φ ^ m) volume 0 r :=
    ((continuous_cosX G).mul ((continuous_sinX G).pow m)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [zero_pow (Nat.succ_ne_zero m)]

/-! ### 2. Geodesic Right-Triangle Laws in $\mathbb{S}^n$ and $\mathbb{H}^n$ -/

/-- Unnormalized initial tangent vector $\mathbf{q} - \cos_X(d(\mathbf{p}, \mathbf{q})) \mathbf{p}$
at $\mathbf{p} \in \mathbb{X}^n$ directed toward $\mathbf{q}$. -/
def geodesicTangentVec {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) : Ambient n :=
  q.val - cosX G (dist p q) • p.val

theorem geodesicTangentVec_def {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    geodesicTangentVec p q = q.val - cosX G (dist p q) • p.val := by rfl

/-- For $G \neq \mathrm{.euclidean}$, `geodesicTangentVec p q` lies in `tangentSpaceAt p`. -/
theorem geodesicTangentVec_mem_tangentSpaceAt {G : GeometryKind} (hG : G ≠ .euclidean)
    {n : ℕ} (p q : ModelSpace G n) : geodesicTangentVec p q ∈ tangentSpaceAt p := by
  have hself := p.ambientBilin_val_self_of_ne_euclidean hG
  have hcos := ModelSpace.cosX_dist_of_ne_euclidean hG p q
  have horth : ambientBilin G n (geodesicTangentVec p q) p.val = 0 := by
    rw [geodesicTangentVec_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hself, hcos, ambientBilin_comm G p.val q.val]
    linear_combination -ambientBilin G n q.val p.val * deltaSign_sq G
  cases G
  · exact False.elim (hG rfl)
  · exact (mem_tangentSpaceAt_spherical p _).mpr horth
  · exact (mem_tangentSpaceAt_hyperbolic p _).mpr horth

/-- Bilinear pairing of two initial tangent vectors at `p`:
$\langle \mathbf{v}_{pq}, \mathbf{v}_{pr} \rangle =
\delta_X (\cos_X d(q, r) - \cos_X d(p, q) \cos_X d(p, r))$. -/
theorem ambientBilin_geodesicTangentVec {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (p q r : ModelSpace G n) :
    ambientBilin G n (geodesicTangentVec p q) (geodesicTangentVec p r) =
      deltaSign G * (cosX G (dist q r) - cosX G (dist p q) * cosX G (dist p r)) := by
  have horth : ambientBilin G n (geodesicTangentVec p q) p.val = 0 := by
    have hm := geodesicTangentVec_mem_tangentSpaceAt hG p q
    cases G
    · exact False.elim (hG rfl)
    · exact (mem_tangentSpaceAt_spherical p _).mp hm
    · exact (mem_tangentSpaceAt_hyperbolic p _).mp hm
  have hqr := ModelSpace.cosX_dist_of_ne_euclidean hG q r
  have hpr := ModelSpace.cosX_dist_of_ne_euclidean hG p r
  calc ambientBilin G n (geodesicTangentVec p q) (geodesicTangentVec p r)
      = ambientBilin G n (geodesicTangentVec p q) r.val -
          cosX G (dist p r) * ambientBilin G n (geodesicTangentVec p q) p.val := by
        rw [geodesicTangentVec_def p r, map_sub, map_smul, smul_eq_mul]
    _ = ambientBilin G n q.val r.val - cosX G (dist p q) * ambientBilin G n p.val r.val := by
        rw [horth, mul_zero, sub_zero, geodesicTangentVec_def p q, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = deltaSign G * (cosX G (dist q r) - cosX G (dist p q) * cosX G (dist p r)) := by
        linear_combination -deltaSign G * hqr + deltaSign G * cosX G (dist p q) * hpr -
          (ambientBilin G n q.val r.val - cosX G (dist p q) * ambientBilin G n p.val r.val) *
            deltaSign_sq G

/-- Self-pairing $\langle \mathbf{v}_{pq}, \mathbf{v}_{pq} \rangle = \sin_X(d(p, q))^2$. -/
theorem ambientBilin_geodesicTangentVec_self {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (p q : ModelSpace G n) :
    ambientBilin G n (geodesicTangentVec p q) (geodesicTangentVec p q) =
      sinX G (dist p q) ^ 2 := by
  rw [ambientBilin_geodesicTangentVec hG p q q, dist_self, cosX_zero]
  linear_combination -deltaSign G * cosX_sq_add_deltaSign_mul_sinX_sq hG (dist p q) +
    sinX G (dist p q) ^ 2 * deltaSign_sq G

/-- Unit initial tangent vector at `p` along the minimizing geodesic toward `q`. -/
def unitGeodesicDir {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) : Ambient n :=
  (sinX G (dist p q))⁻¹ • geodesicTangentVec p q

theorem unitGeodesicDir_def {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    unitGeodesicDir p q = (sinX G (dist p q))⁻¹ • geodesicTangentVec p q := by rfl

theorem unitGeodesicDir_mem_tangentSpaceAt {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (p q : ModelSpace G n) : unitGeodesicDir p q ∈ tangentSpaceAt p :=
  Submodule.smul_mem _ _ (geodesicTangentVec_mem_tangentSpaceAt hG p q)

theorem ambientBilin_unitGeodesicDir_self {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    {p q : ModelSpace G n} (hsin : sinX G (dist p q) ≠ 0) :
    ambientBilin G n (unitGeodesicDir p q) (unitGeodesicDir p q) = 1 := by
  rw [unitGeodesicDir_def, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ambientBilin_geodesicTangentVec_self hG]
  field_simp [hsin]

theorem ambientBilin_unitGeodesicDir_mem_Icc {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    {p q r : ModelSpace G n} (hq : sinX G (dist p q) ≠ 0) (hr : sinX G (dist p r) ≠ 0) :
    ambientBilin G n (unitGeodesicDir p q) (unitGeodesicDir p r) ∈ Icc (-1) 1 := by
  have hcs := ambientBilin_tangent_cauchy_schwarz p
    (unitGeodesicDir_mem_tangentSpaceAt hG p q)
    (unitGeodesicDir_mem_tangentSpaceAt hG p r)
  rw [ambientBilin_unitGeodesicDir_self hG hq, ambientBilin_unitGeodesicDir_self hG hr,
    mul_one] at hcs
  exact ⟨by nlinarith, by nlinarith⟩

/-- Intrinsic geodesic interior angle $\angle q p r \in [0, \pi]$ at vertex `p`. -/
def geodesicAngle {G : GeometryKind} {n : ℕ} (q p r : ModelSpace G n) : ℝ :=
  Real.arccos (ambientBilin G n (unitGeodesicDir p q) (unitGeodesicDir p r))

theorem geodesicAngle_def {G : GeometryKind} {n : ℕ} (q p r : ModelSpace G n) :
    geodesicAngle q p r =
      Real.arccos (ambientBilin G n (unitGeodesicDir p q) (unitGeodesicDir p r)) := by rfl

theorem geodesicAngle_comm {G : GeometryKind} {n : ℕ} (q p r : ModelSpace G n) :
    geodesicAngle q p r = geodesicAngle r p q := by
  rw [geodesicAngle_def, geodesicAngle_def, ambientBilin_comm]

theorem geodesicAngle_mem_Icc {G : GeometryKind} {n : ℕ} (q p r : ModelSpace G n) :
    geodesicAngle q p r ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Unified space-form law of cosines for `geodesicAngle q p r`. -/
theorem cos_geodesicAngle {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    {q p r : ModelSpace G n} (hq : sinX G (dist p q) ≠ 0) (hr : sinX G (dist p r) ≠ 0) :
    Real.cos (geodesicAngle q p r) =
      deltaSign G * (cosX G (dist q r) - cosX G (dist p q) * cosX G (dist p r)) /
        (sinX G (dist p q) * sinX G (dist p r)) := by
  have hIcc := ambientBilin_unitGeodesicDir_mem_Icc hG hq hr
  rw [geodesicAngle_def, Real.cos_arccos hIcc.1 hIcc.2, unitGeodesicDir_def, unitGeodesicDir_def,
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ambientBilin_geodesicTangentVec hG]
  ring

/-- Geodesic right-angle condition at vertex `C` between rays toward `A` and `B`. -/
def IsRightAngleAt {G : GeometryKind} {n : ℕ} (A C B : ModelSpace G n) : Prop :=
  ambientBilin G n (geodesicTangentVec C A) (geodesicTangentVec C B) = 0

theorem isRightAngleAt_def {G : GeometryKind} {n : ℕ} (A C B : ModelSpace G n) :
    IsRightAngleAt A C B ↔
      ambientBilin G n (geodesicTangentVec C A) (geodesicTangentVec C B) = 0 := Iff.rfl

theorem isRightAngleAt_comm {G : GeometryKind} {n : ℕ} {A C B : ModelSpace G n} :
    IsRightAngleAt A C B ↔ IsRightAngleAt B C A := by
  rw [isRightAngleAt_def, isRightAngleAt_def, ambientBilin_comm]

/-- For nondegenerate sides from `C`, `IsRightAngleAt A C B` is equivalent to
`geodesicAngle A C B = π / 2`. -/
theorem isRightAngleAt_iff_geodesicAngle_eq_pi_div_two {G : GeometryKind}
    {n : ℕ} {A C B : ModelSpace G n} (hb : sinX G (dist C A) ≠ 0)
    (ha : sinX G (dist C B) ≠ 0) :
    IsRightAngleAt A C B ↔ geodesicAngle A C B = Real.pi / 2 := by
  rw [geodesicAngle_def, Real.arccos_eq_pi_div_two, unitGeodesicDir_def, unitGeodesicDir_def,
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, isRightAngleAt_def]
  refine ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
  have hne : (sinX G (dist C A))⁻¹ * (sinX G (dist C B))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero hb) (inv_ne_zero ha)
  exact (mul_eq_zero.mp (by linear_combination h :
    ((sinX G (dist C A))⁻¹ * (sinX G (dist C B))⁻¹) *
      ambientBilin G n (geodesicTangentVec C A) (geodesicTangentVec C B) = 0)).resolve_left hne

/-- **Spherical Pythagorean theorem**: if $\triangle ABC$ in $\mathbb{S}^n$ has a right angle
at $C$, then $\cos d(A, B) = \cos d(B, C) \cos d(A, C)$. -/
theorem cos_hypotenuse_spherical {n : ℕ} {A B C : ModelSpace .spherical n}
    (hC : IsRightAngleAt A C B) :
    Real.cos (dist A B) = Real.cos (dist B C) * Real.cos (dist A C) := by
  rw [isRightAngleAt_def, ambientBilin_geodesicTangentVec (by decide) C A B] at hC
  simp only [deltaSign_spherical, cosX_spherical, one_mul, dist_comm C A, dist_comm C B] at hC
  linarith

/-- **Spherical geodesic right-triangle laws**: for $A, B, C \in \mathbb{S}^n$ with right
angle at $C$ and leg lengths $a = d(B, C) \in (0, \pi/2)$, $b = d(A, C) \in (0, \pi/2)$, the
hypotenuse $c = d(A, B)$ and interior angle $\alpha = \angle BAC$ lie in $(0, \pi/2)$ and
satisfy $\cos c = \cos a \cos b$, $\tan a = \tan \alpha \sin b$,
$\tan b = \cos \alpha \tan c$, and $(\tan \alpha)^{-1} = (\tan a)^{-1} \sin b$. -/
theorem spherical_right_triangle_laws {n : ℕ} {A B C : ModelSpace .spherical n}
    (hC : IsRightAngleAt A C B) (ha0 : 0 < dist B C) (ha_lt : dist B C < Real.pi / 2)
    (hb0 : 0 < dist A C) (hb_lt : dist A C < Real.pi / 2) :
    let a := dist B C
    let b := dist A C
    let c := dist A B
    let α := geodesicAngle B A C
    (0 < c ∧ c < Real.pi / 2) ∧
    (0 < α ∧ α < Real.pi / 2) ∧
    Real.cos c = Real.cos a * Real.cos b ∧
    Real.tan a = Real.tan α * Real.sin b ∧
    Real.tan b = Real.cos α * Real.tan c ∧
    (Real.tan α)⁻¹ = (Real.tan a)⁻¹ * Real.sin b := by
  dsimp only
  have hpyth : Real.cos (dist A B) = Real.cos (dist B C) * Real.cos (dist A C) :=
    cos_hypotenuse_spherical hC
  have hcosa_pos : 0 < Real.cos (dist B C) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt⟩
  have hcosb_pos : 0 < Real.cos (dist A C) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
  have hsina_pos : 0 < Real.sin (dist B C) := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hsinb_pos : 0 < Real.sin (dist A C) := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hcosa_lt : Real.cos (dist B C) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨ha0.le, by linarith⟩ ha0
  have hcosb_lt : Real.cos (dist A C) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨hb0.le, by linarith⟩ hb0
  have hcosc_pos : 0 < Real.cos (dist A B) := by rw [hpyth]; positivity
  have hcosc_lt : Real.cos (dist A B) < 1 := by rw [hpyth]; nlinarith
  have hc_Icc : dist A B ∈ Icc 0 Real.pi := ModelSpace.dist_spherical_mem_Icc A B
  have hc0 : 0 < dist A B := lt_of_le_of_ne hc_Icc.1 fun h0 ↦ by
    rw [← h0, Real.cos_zero] at hcosc_lt; linarith
  have hc_lt : dist A B < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hc_Icc hge
    rw [Real.cos_pi_div_two] at hle; linarith
  have hsinc_pos : 0 < Real.sin (dist A B) := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith)
  have hlaw := cos_geodesicAngle (G := .spherical) (by decide) (p := A) (q := B) (r := C)
    (by rw [sinX_spherical]; exact hsinc_pos.ne')
    (by rw [sinX_spherical]; exact hsinb_pos.ne')
  set a := dist B C
  set b := dist A C
  set c := dist A B
  set α := geodesicAngle B A C
  have hcos_α : Real.cos α = Real.cos a * Real.sin b / Real.sin c := by
    simp only [deltaSign_spherical, cosX_spherical, sinX_spherical, one_mul] at hlaw
    rw [hlaw, hpyth]
    have hnum : Real.cos a - Real.cos a * Real.cos b * Real.cos b =
        Real.cos a * Real.sin b ^ 2 := by
      linear_combination -Real.cos a * Real.sin_sq_add_cos_sq b
    rw [hnum]
    field_simp [hsinc_pos.ne', hsinb_pos.ne']
  have hsin_α : Real.sin α = Real.sin a / Real.sin c := by
    have hα_Icc : α ∈ Icc 0 Real.pi := geodesicAngle_mem_Icc B A C
    refine (sq_eq_sq₀ (Real.sin_nonneg_of_mem_Icc hα_Icc) (by positivity)).mp ?_
    have h1 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    rw [h1, hcos_α]
    have hsc : Real.sin c ^ 2 = 1 - (Real.cos a * Real.cos b) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq c, congrArg (· ^ 2) hpyth]
    field_simp [hsinc_pos.ne']
    linear_combination hsc - Real.sin_sq_add_cos_sq a -
      Real.cos a ^ 2 * Real.sin_sq_add_cos_sq b
  have hα_Icc : α ∈ Icc 0 Real.pi := geodesicAngle_mem_Icc B A C
  have hcosα_pos : 0 < Real.cos α := by rw [hcos_α]; positivity
  have hsinα_pos : 0 < Real.sin α := by rw [hsin_α]; positivity
  have hα0 : 0 < α := lt_of_le_of_ne hα_Icc.1 fun h0 ↦ by
    rw [← h0, Real.sin_zero] at hsinα_pos; linarith
  have hα_lt : α < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_Icc hge
    rw [Real.cos_pi_div_two] at hle; linarith
  have htana : Real.tan a = Real.tan α * Real.sin b := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin_α, hcos_α]
    field_simp [hcosa_pos.ne', hsinc_pos.ne', hsinb_pos.ne']
  have htanb : Real.tan b = Real.cos α * Real.tan c := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hcos_α, hpyth]
    field_simp [hcosa_pos.ne', hcosb_pos.ne', hsinc_pos.ne']
  have hcot : (Real.tan α)⁻¹ = (Real.tan a)⁻¹ * Real.sin b := by
    have htana_ne : Real.tan a ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two ha0 ha_lt).ne'
    have htanα_ne : Real.tan α ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα_lt).ne'
    field_simp [htana_ne, htanα_ne]; linarith [htana]
  exact ⟨⟨hc0, hc_lt⟩, ⟨hα0, hα_lt⟩, hpyth, htana, htanb, hcot⟩

/-- **Hyperbolic Pythagorean theorem**: if $\triangle ABC$ in $\mathbb{H}^n$ has a right angle
at $C$, then $\cosh d(A, B) = \cosh d(B, C) \cosh d(A, C)$. -/
theorem cosh_hypotenuse_hyperbolic {n : ℕ} {A B C : ModelSpace .hyperbolic n}
    (hC : IsRightAngleAt A C B) :
    Real.cosh (dist A B) = Real.cosh (dist B C) * Real.cosh (dist A C) := by
  rw [isRightAngleAt_def, ambientBilin_geodesicTangentVec (by decide) C A B] at hC
  simp only [deltaSign_hyperbolic, cosX_hyperbolic, dist_comm C A, dist_comm C B] at hC
  linarith

/-- **Hyperbolic geodesic right-triangle laws**: for $A, B, C \in \mathbb{H}^n$ with right
angle at $C$ and leg lengths $a = d(B, C) > 0$, $b = d(A, C) > 0$, the hypotenuse
$c = d(A, B) > 0$ and interior angle $\alpha = \angle BAC \in (0, \pi/2)$ satisfy
$\cosh c = \cosh a \cosh b$, $\tanh a = \tan \alpha \sinh b$,
$\tanh b = \cos \alpha \tanh c$, and $(\tan \alpha)^{-1} = (\tanh a)^{-1} \sinh b$. -/
theorem hyperbolic_right_triangle_laws {n : ℕ} {A B C : ModelSpace .hyperbolic n}
    (hC : IsRightAngleAt A C B) (ha0 : 0 < dist B C) (hb0 : 0 < dist A C) :
    let a := dist B C
    let b := dist A C
    let c := dist A B
    let α := geodesicAngle B A C
    0 < c ∧
    (0 < α ∧ α < Real.pi / 2) ∧
    Real.cosh c = Real.cosh a * Real.cosh b ∧
    Real.tanh a = Real.tan α * Real.sinh b ∧
    Real.tanh b = Real.cos α * Real.tanh c ∧
    (Real.tan α)⁻¹ = (Real.tanh a)⁻¹ * Real.sinh b := by
  dsimp only
  have hpyth : Real.cosh (dist A B) = Real.cosh (dist B C) * Real.cosh (dist A C) :=
    cosh_hypotenuse_hyperbolic hC
  have hcosha_gt : 1 < Real.cosh (dist B C) := Real.one_lt_cosh.mpr ha0.ne'
  have hcoshb_gt : 1 < Real.cosh (dist A C) := Real.one_lt_cosh.mpr hb0.ne'
  have hcosha_pos : 0 < Real.cosh (dist B C) := Real.cosh_pos _
  have hcoshb_pos : 0 < Real.cosh (dist A C) := Real.cosh_pos _
  have hsinha_pos : 0 < Real.sinh (dist B C) := Real.sinh_pos_iff.mpr ha0
  have hsinhb_pos : 0 < Real.sinh (dist A C) := Real.sinh_pos_iff.mpr hb0
  have hcoshc_gt : 1 < Real.cosh (dist A B) := by rw [hpyth]; nlinarith
  have hc0 : 0 < dist A B := lt_of_le_of_ne dist_nonneg fun h0 ↦ by
    rw [← h0, Real.cosh_zero] at hcoshc_gt; linarith
  have hsinhc_pos : 0 < Real.sinh (dist A B) := Real.sinh_pos_iff.mpr hc0
  have hlaw := cos_geodesicAngle (G := .hyperbolic) (by decide) (p := A) (q := B) (r := C)
    (by rw [sinX_hyperbolic]; exact hsinhc_pos.ne')
    (by rw [sinX_hyperbolic]; exact hsinhb_pos.ne')
  set a := dist B C
  set b := dist A C
  set c := dist A B
  set α := geodesicAngle B A C
  have hcos_α : Real.cos α = Real.cosh a * Real.sinh b / Real.sinh c := by
    simp only [deltaSign_hyperbolic, cosX_hyperbolic, sinX_hyperbolic] at hlaw
    rw [hlaw, hpyth]
    have hnum : (-1 : ℝ) * (Real.cosh a - Real.cosh a * Real.cosh b * Real.cosh b) =
        Real.cosh a * Real.sinh b ^ 2 := by
      linear_combination Real.cosh a * Real.cosh_sq_sub_sinh_sq b
    rw [hnum]
    field_simp [hsinhc_pos.ne', hsinhb_pos.ne']
  have hsin_α : Real.sin α = Real.sinh a / Real.sinh c := by
    have hα_Icc : α ∈ Icc 0 Real.pi := geodesicAngle_mem_Icc B A C
    refine (sq_eq_sq₀ (Real.sin_nonneg_of_mem_Icc hα_Icc) (by positivity)).mp ?_
    have h1 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    rw [h1, hcos_α]
    have hsc : Real.sinh c ^ 2 = (Real.cosh a * Real.cosh b) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq c, congrArg (· ^ 2) hpyth]
    field_simp [hsinhc_pos.ne']
    linear_combination hsc + Real.cosh_sq_sub_sinh_sq a +
      Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq b
  have hα_Icc : α ∈ Icc 0 Real.pi := geodesicAngle_mem_Icc B A C
  have hcosα_pos : 0 < Real.cos α := by rw [hcos_α]; positivity
  have hsinα_pos : 0 < Real.sin α := by rw [hsin_α]; positivity
  have hα0 : 0 < α := lt_of_le_of_ne hα_Icc.1 fun h0 ↦ by
    rw [← h0, Real.sin_zero] at hsinα_pos; linarith
  have hα_lt : α < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_Icc hge
    rw [Real.cos_pi_div_two] at hle; linarith
  have htanha : Real.tanh a = Real.tan α * Real.sinh b := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos, hsin_α, hcos_α]
    field_simp [hcosha_pos.ne', hsinhc_pos.ne', hsinhb_pos.ne']
  have htanhb : Real.tanh b = Real.cos α * Real.tanh c := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hcos_α, hpyth]
    field_simp [hcosha_pos.ne', hcoshb_pos.ne', hsinhc_pos.ne']
  have hcot : (Real.tan α)⁻¹ = (Real.tanh a)⁻¹ * Real.sinh b := by
    have htanha_ne : Real.tanh a ≠ 0 := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
    have htanα_ne : Real.tan α ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα_lt).ne'
    field_simp [htanha_ne, htanα_ne]; linarith [htanha]
  exact ⟨hc0, ⟨hα0, hα_lt⟩, hpyth, htanha, htanhb, hcot⟩

/-! #### Explicit Polar Coordinate Realizations in $\mathbb{S}^2$ and $\mathbb{H}^2$ -/

/-- Polar point `polarPoint G hG r φ = (sin_X r sin φ, sin_X r cos φ, cos_X r)` in
`ModelSpace G 2` for non-Euclidean geometry ($G \neq \mathrm{.euclidean}$). -/
def polarPoint (G : GeometryKind) (_hG : G ≠ .euclidean) (r φ : ℝ) : ModelSpace G 2 :=
  stdParamModel G 2 ![r, φ]

theorem polarPoint_def (G : GeometryKind) (hG : G ≠ .euclidean) (r φ : ℝ) :
    polarPoint G hG r φ = stdParamModel G 2 ![r, φ] := by rfl

private lemma val_polarPoint_coords (G : GeometryKind) (hG : G ≠ .euclidean) (r φ : ℝ) :
    (polarPoint G hG r φ).val (0 : Fin 2).castSucc = sinX G r * Real.sin φ ∧
      (polarPoint G hG r φ).val (1 : Fin 2).castSucc = sinX G r * Real.cos φ ∧
      (polarPoint G hG r φ).val (Fin.last 2) = cosX G r := by
  have h0_eq : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h1_eq : (1 : Fin 2) = Fin.last 1 := rfl
  cases G
  · exact False.elim (hG rfl)
  · simp only [polarPoint_def, val_stdParamModel, stdParam_def, Fin.snoc_castSucc, Fin.snoc_last,
      Matrix.cons_val_zero, sinX_spherical, cosX_spherical]
    rw [h0_eq, h1_eq, unitSphereParam_succ_castSucc, unitSphereParam_succ_last,
      unitSphereParam_zero]
    simp
  · simp only [polarPoint_def, val_stdParamModel, stdParam_def, Fin.snoc_castSucc, Fin.snoc_last,
      Matrix.cons_val_zero, sinX_hyperbolic, cosX_hyperbolic]
    rw [h0_eq, h1_eq, unitSphereParam_succ_castSucc, unitSphereParam_succ_last,
      unitSphereParam_zero]
    simp

@[simp, grind =] theorem polarPoint_zero (G : GeometryKind) (hG : G ≠ .euclidean) (φ : ℝ) :
    polarPoint G hG 0 φ = ModelSpace.basePoint G 2 := by
  obtain ⟨h0, h1, h2⟩ := val_polarPoint_coords G hG 0 φ
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [h2, cosX_zero, ModelSpace.val_basePoint]; simp
  · fin_cases k <;> dsimp only
    · rw [Fin.zero_eta, h0, sinX_zero, zero_mul, ModelSpace.val_basePoint]; simp
    · rw [Fin.mk_one, h1, sinX_zero, zero_mul, ModelSpace.val_basePoint]; simp

private lemma ambientBilin_polarPoint {G : GeometryKind} (hG : G ≠ .euclidean) (r₁ φ₁ r₂ φ₂ : ℝ) :
    ambientBilin G 2 (polarPoint G hG r₁ φ₁).val (polarPoint G hG r₂ φ₂).val =
      sinX G r₁ * sinX G r₂ * (Real.sin φ₁ * Real.sin φ₂ + Real.cos φ₁ * Real.cos φ₂) +
        deltaSign G * (cosX G r₁ * cosX G r₂) := by
  obtain ⟨ha0, ha1, ha2⟩ := val_polarPoint_coords G hG r₁ φ₁
  obtain ⟨hb0, hb1, hb2⟩ := val_polarPoint_coords G hG r₂ φ₂
  rw [ambientBilin_apply, Fin.sum_univ_two, ha0, ha1, ha2, hb0, hb1, hb2]
  ring

theorem dist_basePoint_polarPoint_spherical {r : ℝ} (hr : r ∈ Icc 0 Real.pi) (φ : ℝ) :
    dist (ModelSpace.basePoint .spherical 2) (polarPoint .spherical (by decide) r φ) = r := by
  rw [← polarPoint_zero .spherical (by decide) 0, ModelSpace.dist_spherical_eq,
    ambientBilin_polarPoint (by decide)]
  simp [Real.arccos_cos hr.1 hr.2]

theorem dist_basePoint_polarPoint_hyperbolic {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    dist (ModelSpace.basePoint .hyperbolic 2) (polarPoint .hyperbolic (by decide) r φ) = r := by
  rw [← polarPoint_zero .hyperbolic (by decide) 0, ModelSpace.dist_hyperbolic_eq,
    ambientBilin_polarPoint (by decide)]
  simp [Real.arcosh_cosh hr]

/-- Interior angle at `A = (0, 0, 1)` between `D = polarPoint .spherical r φ` and
`C = polarPoint .spherical b 0` equals `φ` for `φ ∈ [0, π]`. -/
theorem geodesicAngle_polarPoint_spherical {b r φ : ℝ}
    (hb : b ∈ Ioo 0 Real.pi) (hr : r ∈ Ioo 0 Real.pi) (hφ : φ ∈ Icc 0 Real.pi) :
    geodesicAngle (polarPoint .spherical (by decide) r φ) (ModelSpace.basePoint .spherical 2)
      (polarPoint .spherical (by decide) b 0) = φ := by
  have hdr := dist_basePoint_polarPoint_spherical ⟨hr.1.le, hr.2.le⟩ φ
  have hdb := dist_basePoint_polarPoint_spherical ⟨hb.1.le, hb.2.le⟩ 0
  have hsr : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  have hsb : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  have hcos := cos_geodesicAngle (G := .spherical) (by decide)
    (p := ModelSpace.basePoint .spherical 2)
    (q := polarPoint .spherical (by decide) r φ) (r := polarPoint .spherical (by decide) b 0)
    (by rw [sinX_spherical, hdr]; exact hsr)
    (by rw [sinX_spherical, hdb]; exact hsb)
  refine Real.injOn_cos (geodesicAngle_mem_Icc _ _ _) hφ ?_
  rw [hcos, deltaSign_spherical, one_mul, cosX_spherical, cosX_spherical, cosX_spherical,
    sinX_spherical, sinX_spherical, hdr, hdb, ModelSpace.cos_dist_spherical,
    ambientBilin_polarPoint (G := .spherical) (by decide)]
  simp only [sinX_spherical, cosX_spherical, deltaSign_spherical, Real.sin_zero, Real.cos_zero]
  field_simp [hsr, hsb]
  ring

/-- Interior angle at `A = (0, 0, 1)` between `D = polarPoint .hyperbolic r φ` and
`C = polarPoint .hyperbolic b 0` equals `φ` for `φ ∈ [0, π]`. -/
theorem geodesicAngle_polarPoint_hyperbolic {b r φ : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hφ : φ ∈ Icc 0 Real.pi) :
    geodesicAngle (polarPoint .hyperbolic (by decide) r φ) (ModelSpace.basePoint .hyperbolic 2)
      (polarPoint .hyperbolic (by decide) b 0) = φ := by
  have hdr := dist_basePoint_polarPoint_hyperbolic hr.le φ
  have hdb := dist_basePoint_polarPoint_hyperbolic hb.le 0
  have hsr : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have hsb : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.mpr hb).ne'
  have hcos := cos_geodesicAngle (G := .hyperbolic) (by decide)
    (p := ModelSpace.basePoint .hyperbolic 2)
    (q := polarPoint .hyperbolic (by decide) r φ) (r := polarPoint .hyperbolic (by decide) b 0)
    (by rw [sinX_hyperbolic, hdr]; exact hsr)
    (by rw [sinX_hyperbolic, hdb]; exact hsb)
  refine Real.injOn_cos (geodesicAngle_mem_Icc _ _ _) hφ ?_
  rw [hcos, deltaSign_hyperbolic, cosX_hyperbolic, cosX_hyperbolic, cosX_hyperbolic,
    sinX_hyperbolic, sinX_hyperbolic, hdr, hdb, ModelSpace.cosh_dist_hyperbolic,
    ambientBilin_polarPoint (G := .hyperbolic) (by decide)]
  simp only [sinX_hyperbolic, cosX_hyperbolic, deltaSign_hyperbolic, Real.sin_zero, Real.cos_zero]
  field_simp [hsr, hsb]
  ring

/-- Explicit polar characterization of a spherical right angle at `C = polarPoint .spherical b 0`
with vertex `A = (0, 0, 1)` and `D = polarPoint .spherical r φ`:
`IsRightAngleAt A C D ↔ Real.tan b = Real.cos φ * Real.tan r`. -/
theorem isRightAngleAt_polar_iff_spherical {b r : ℝ} (hb0 : 0 < b) (hb_lt : b < Real.pi / 2)
    (hr0 : 0 ≤ r) (hr_lt : r < Real.pi / 2) (φ : ℝ) :
    IsRightAngleAt (ModelSpace.basePoint .spherical 2) (polarPoint .spherical (by decide) b 0)
      (polarPoint .spherical (by decide) r φ) ↔ Real.tan b = Real.cos φ * Real.tan r := by
  have hdb :
      dist (polarPoint .spherical (by decide) b 0) (ModelSpace.basePoint .spherical 2) = b := by
    rw [dist_comm]; exact dist_basePoint_polarPoint_spherical ⟨hb0.le, by linarith⟩ 0
  have hdr :
      dist (ModelSpace.basePoint .spherical 2) (polarPoint .spherical (by decide) r φ) = r :=
    dist_basePoint_polarPoint_spherical ⟨hr0, by linarith⟩ φ
  rw [isRightAngleAt_def, ambientBilin_geodesicTangentVec (by decide), deltaSign_spherical,
    one_mul, cosX_spherical, cosX_spherical, cosX_spherical, hdb, hdr,
    ModelSpace.cos_dist_spherical, ambientBilin_polarPoint (by decide)]
  simp only [sinX_spherical, cosX_spherical, deltaSign_spherical, Real.sin_zero, Real.cos_zero,
    zero_mul, one_mul, zero_add]
  have hsinb_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hcosb_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb_lt⟩
  have hcosr_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hr_lt⟩
  have hfactor : Real.cos r - Real.cos b *
      (Real.sin b * Real.sin r * Real.cos φ + Real.cos b * Real.cos r) =
      Real.sin b * (Real.sin b * Real.cos r - Real.cos b * Real.sin r * Real.cos φ) := by
    linear_combination -Real.cos r * Real.sin_sq_add_cos_sq b
  rw [hfactor, mul_eq_zero, or_iff_right hsinb_pos.ne', Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [hcosb_pos.ne', hcosr_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit polar characterization of a hyperbolic right angle at `C = polarPoint .hyperbolic b 0`
with vertex `A = (0, 0, 1)` and `D = polarPoint .hyperbolic r φ`:
`IsRightAngleAt A C D ↔ Real.tanh b = Real.cos φ * Real.tanh r`. -/
theorem isRightAngleAt_polar_iff_hyperbolic {b r : ℝ} (hb0 : 0 < b) (hr0 : 0 ≤ r) (φ : ℝ) :
    IsRightAngleAt (ModelSpace.basePoint .hyperbolic 2) (polarPoint .hyperbolic (by decide) b 0)
      (polarPoint .hyperbolic (by decide) r φ) ↔ Real.tanh b = Real.cos φ * Real.tanh r := by
  have hdb :
      dist (polarPoint .hyperbolic (by decide) b 0) (ModelSpace.basePoint .hyperbolic 2) = b := by
    rw [dist_comm]; exact dist_basePoint_polarPoint_hyperbolic hb0.le 0
  have hdr :
      dist (ModelSpace.basePoint .hyperbolic 2) (polarPoint .hyperbolic (by decide) r φ) = r :=
    dist_basePoint_polarPoint_hyperbolic hr0 φ
  rw [isRightAngleAt_def, ambientBilin_geodesicTangentVec (by decide), deltaSign_hyperbolic,
    cosX_hyperbolic, cosX_hyperbolic, cosX_hyperbolic, hdb, hdr,
    ModelSpace.cosh_dist_hyperbolic, ambientBilin_polarPoint (by decide)]
  simp only [sinX_hyperbolic, cosX_hyperbolic, deltaSign_hyperbolic, Real.sin_zero, Real.cos_zero,
    zero_mul, one_mul, zero_add]
  have hsinhb_pos : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb0
  have hcoshb_pos : 0 < Real.cosh b := Real.cosh_pos b
  have hcoshr_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hfactor : (-1 : ℝ) * (Real.cosh r - Real.cosh b *
      -(Real.sinh b * Real.sinh r * Real.cos φ + (-1) * (Real.cosh b * Real.cosh r))) =
      Real.sinh b * (Real.sinh b * Real.cosh r - Real.cosh b * Real.sinh r * Real.cos φ) := by
    linear_combination Real.cosh r * Real.cosh_sq_sub_sinh_sq b
  rw [hfactor, mul_eq_zero, or_iff_right hsinhb_pos.ne', Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hcoshb_pos.ne', hcoshr_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Spherical polar radius identity: if $\tan(a/2) = \tan \theta \sin b$ and
$\tan b = \cos \varphi \tan r$, then $\cot^2 b = \alpha^2 - 1$ and
$\sin^2 r = (\sin^2 \varphi + \alpha^2 \cos^2 \varphi)^{-1}$ for
$\alpha = \tan \theta \cot(a/2)$. -/
theorem spherical_polar_radius_sin_sq {halfA θ b r φ : ℝ}
    (ha : 0 < halfA) (ha_lt : halfA < Real.pi / 2)
    (hθ : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hb : 0 < b) (hb_lt : b < Real.pi / 2)
    (hr : 0 < r) (hr_lt : r < Real.pi / 2)
    (htri1 : Real.tan halfA = Real.tan θ * Real.sin b)
    (htri2 : Real.tan b = Real.cos φ * Real.tan r) :
    let α := Real.tan θ * (Real.tan halfA)⁻¹
    (Real.tan b)⁻¹ ^ 2 = α ^ 2 - 1 ∧
      Real.sin r ^ 2 = (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹ := by
  dsimp only
  set α := Real.tan θ * (Real.tan halfA)⁻¹
  have htana_pos : 0 < Real.tan halfA := Real.tan_pos_of_pos_of_lt_pi_div_two ha ha_lt
  have htanθ_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ_lt
  have hsinb_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsinr_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith)
  have htanb_pos : 0 < Real.tan b := Real.tan_pos_of_pos_of_lt_pi_div_two hb hb_lt
  have htanr_pos : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr hr_lt
  have hα_sinb : α * Real.sin b = 1 := by
    dsimp only [α]; rw [htri1]; field_simp [htanθ_pos.ne', hsinb_pos.ne']
  have hcotb : (Real.tan b)⁻¹ ^ 2 = α ^ 2 - 1 := by
    have hsq : α ^ 2 * Real.sin b ^ 2 = 1 := by
      have h1 : (α * Real.sin b) ^ 2 = 1 := by rw [hα_sinb, one_pow]
      linarith [show (α * Real.sin b) ^ 2 = α ^ 2 * Real.sin b ^ 2 by ring]
    have hcos_sq : Real.cos b ^ 2 = (α ^ 2 - 1) * Real.sin b ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq b]
    rw [Real.tan_eq_sin_div_cos, inv_div, div_pow, hcos_sq]
    field_simp [hsinb_pos.ne']
  refine ⟨hcotb, ?_⟩
  have hcotr : (Real.tan r)⁻¹ ^ 2 = Real.cos φ ^ 2 * (α ^ 2 - 1) := by
    have h1 : (Real.tan r)⁻¹ = Real.cos φ * (Real.tan b)⁻¹ := by
      field_simp [htanb_pos.ne', htanr_pos.ne']; linarith [htri2]
    rw [h1, mul_pow, hcotb]
  have hsinr_cot : Real.sin r ^ 2 * (1 + (Real.tan r)⁻¹ ^ 2) = 1 := by
    rw [Real.tan_eq_sin_div_cos, inv_div, div_pow]
    field_simp [hsinr_pos.ne']
    exact Real.sin_sq_add_cos_sq r
  have hdenom : 1 + (Real.tan r)⁻¹ ^ 2 = Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2 := by
    rw [hcotr]
    linear_combination -Real.sin_sq_add_cos_sq φ
  rw [hdenom] at hsinr_cot
  exact eq_inv_of_mul_eq_one_left hsinr_cot

/-- Hyperbolic polar radius identity: if $\tanh(a/2) = \tan \theta \sinh b$ and
$\tanh b = \cos \varphi \tanh r$, then $\coth^2 b = \alpha^2 + 1$ and
$\sinh^2 r = (\alpha^2 \cos^2 \varphi - \sin^2 \varphi)^{-1}$ for
$\alpha = \tan \theta \coth(a/2)$. -/
theorem hyperbolic_polar_radius_sinh_sq {halfA θ b r φ : ℝ}
    (ha : 0 < halfA) (hθ : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hb : 0 < b) (hr : 0 < r)
    (htri1 : Real.tanh halfA = Real.tan θ * Real.sinh b)
    (htri2 : Real.tanh b = Real.cos φ * Real.tanh r) :
    let α := Real.tan θ * (Real.tanh halfA)⁻¹
    (Real.tanh b)⁻¹ ^ 2 = α ^ 2 + 1 ∧
      Real.sinh r ^ 2 = (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹ := by
  dsimp only
  set α := Real.tan θ * (Real.tanh halfA)⁻¹
  have htanha_pos : 0 < Real.tanh halfA := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr ha) (Real.cosh_pos _)
  have htanθ_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ_lt
  have hsinhb_pos : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsinhr_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have htanhb_ne : Real.tanh b ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact (div_pos hsinhb_pos (Real.cosh_pos b)).ne'
  have htanhr_ne : Real.tanh r ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact (div_pos hsinhr_pos (Real.cosh_pos r)).ne'
  have hα_sinhb : α * Real.sinh b = 1 := by
    dsimp only [α]
    have hne : Real.tanh halfA ≠ 0 := htanha_pos.ne'
    rw [htri1]; field_simp [htanθ_pos.ne', hsinhb_pos.ne']
  have hcothb : (Real.tanh b)⁻¹ ^ 2 = α ^ 2 + 1 := by
    have hsq : α ^ 2 * Real.sinh b ^ 2 = 1 := by
      have h1 : (α * Real.sinh b) ^ 2 = 1 := by rw [hα_sinhb, one_pow]
      linarith [show (α * Real.sinh b) ^ 2 = α ^ 2 * Real.sinh b ^ 2 by ring]
    have hcosh_sq : Real.cosh b ^ 2 = (α ^ 2 + 1) * Real.sinh b ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq b]
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_pow, hcosh_sq]
    field_simp [hsinhb_pos.ne']
  refine ⟨hcothb, ?_⟩
  have hcothr : (Real.tanh r)⁻¹ ^ 2 = Real.cos φ ^ 2 * (α ^ 2 + 1) := by
    have h1 : (Real.tanh r)⁻¹ = Real.cos φ * (Real.tanh b)⁻¹ := by
      field_simp [htanhb_ne, htanhr_ne]; linarith [htri2]
    rw [h1, mul_pow, hcothb]
  have hsinhr_coth : Real.sinh r ^ 2 * ((Real.tanh r)⁻¹ ^ 2 - 1) = 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, inv_div, div_pow]
    field_simp [hsinhr_pos.ne']
    exact Real.cosh_sq_sub_sinh_sq r
  have hdenom : (Real.tanh r)⁻¹ ^ 2 - 1 = α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    rw [hcothr]
    linear_combination Real.sin_sq_add_cos_sq φ
  rw [hdenom] at hsinhr_coth
  exact eq_inv_of_mul_eq_one_left hsinhr_coth

/-! ### 3. Definite Integrals for Regular Polygons and Right Circular Cones -/

/-- **Spherical polygon sector integral**: for $\alpha > 0$ and $0 \le \theta < \pi / 2$,
$\int_0^\theta (\sin^2 \varphi + \alpha^2 \cos^2 \varphi)^{-1} \, \mathrm{d}\varphi =
\alpha^{-1} \arctan(\alpha^{-1} \tan \theta)$. -/
theorem integral_spherical_polygon_sector {α θ : ℝ} (hα : 0 < α)
    (hθ₀ : 0 ≤ θ) (hθ : θ < Real.pi / 2) :
    (∫ φ in (0 : ℝ)..θ, (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹) =
      α⁻¹ * Real.arctan (α⁻¹ * Real.tan θ) := by
  have huIcc : uIcc (0 : ℝ) θ = Icc 0 θ := uIcc_of_le hθ₀
  have hcos_pos : ∀ φ ∈ Icc (0 : ℝ) θ, 0 < Real.cos φ := fun φ hφ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ⟩
  have hden_pos : ∀ φ ∈ Icc (0 : ℝ) θ, 0 < Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2 :=
    fun φ hφ ↦ by have hc := hcos_pos φ hφ; positivity
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (fun x ↦ α⁻¹ * Real.arctan (α⁻¹ * Real.tan x))
        (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹ φ := fun φ hφ ↦ by
    rw [huIcc] at hφ
    have hc := (hcos_pos φ hφ).ne'
    have hd := (hden_pos φ hφ).ne'
    have htan := (Real.hasDerivAt_tan hc).const_mul α⁻¹
    refine ((htan.arctan).const_mul α⁻¹).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hα.ne', hc, hd]
    ring
  have hint : IntervalIntegrable (fun φ ↦ (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹)
      volume 0 θ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact ContinuousOn.inv₀
      ((Real.continuous_sin.pow 2).add
        (continuous_const.mul (Real.continuous_cos.pow 2))).continuousOn
      fun φ hφ ↦ (hden_pos φ hφ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Spherical regular $n$-gon centered-area integral**: for $3 \le n$ and
$0 < a < 2 \pi / n$, with $\alpha = \tan(\pi / n) \cot(a / 2)$,
$n \int_0^{\pi/n} (\sin^2 \varphi + \alpha^2 \cos^2 \varphi)^{-1} \, \mathrm{d}\varphi =
\frac{n a}{2} \tan(a / 2) \cot(\pi / n)$. -/
theorem integral_spherical_regular_ngon {n : ℕ} (hn : 3 ≤ n) {a : ℝ}
    (ha₀ : 0 < a) (ha : a < 2 * Real.pi / n) :
    let α := Real.tan (Real.pi / n) * (Real.tan (a / 2))⁻¹
    (n : ℝ) * (∫ φ in (0 : ℝ)..(Real.pi / n), (Real.sin φ ^ 2 + α ^ 2 * Real.cos φ ^ 2)⁻¹) =
      (n : ℝ) * a / 2 * Real.tan (a / 2) * (Real.tan (Real.pi / n))⁻¹ := by
  dsimp only
  set α := Real.tan (Real.pi / n) * (Real.tan (a / 2))⁻¹
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hθ_lt : Real.pi / n < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by exact_mod_cast (by omega : 2 < n))
  have hhalf_pos : 0 < a / 2 := by linarith
  have hhalf_lt : a / 2 < Real.pi / 2 := by
    refine lt_trans ?_ hθ_lt
    rw [div_lt_div_iff₀ two_pos hn_pos]
    linarith [(lt_div_iff₀ hn_pos).mp ha]
  have htanθ_pos : 0 < Real.tan (Real.pi / n) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  have htana_pos : 0 < Real.tan (a / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hhalf_pos hhalf_lt
  rw [integral_spherical_polygon_sector (by positivity) hθ_pos.le hθ_lt]
  have harg : α⁻¹ * Real.tan (Real.pi / n) = Real.tan (a / 2) := by
    dsimp only [α]; field_simp [htanθ_pos.ne', htana_pos.ne']
  rw [harg, Real.arctan_tan (by linarith [Real.pi_pos]) hhalf_lt]
  dsimp only [α]; field_simp [htanθ_pos.ne', htana_pos.ne']

/-- **Hyperbolic polygon sector integral (`artanh` form)**: for $0 \le \theta < \pi / 2$ and
$\tan \theta < \alpha$,
$\int_0^\theta (\alpha^2 \cos^2 \varphi - \sin^2 \varphi)^{-1} \, \mathrm{d}\varphi =
\alpha^{-1} \mathrm{artanh}(\alpha^{-1} \tan \theta)$. -/
theorem integral_hyperbolic_polygon_sector_artanh {α θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hα : Real.tan θ < α) :
    (∫ φ in (0 : ℝ)..θ, (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹) =
      α⁻¹ * Real.artanh (α⁻¹ * Real.tan θ) := by
  have huIcc : uIcc (0 : ℝ) θ = Icc 0 θ := uIcc_of_le hθ₀
  have htanθ_nonneg : 0 ≤ Real.tan θ := by
    rcases eq_or_lt_of_le hθ₀ with rfl | hpos
    · simp
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos hθ).le
  have hα_pos : 0 < α := lt_of_le_of_lt htanθ_nonneg hα
  have hcos_pos : ∀ φ ∈ Icc (0 : ℝ) θ, 0 < Real.cos φ := fun φ hφ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ⟩
  have htan_Ioo : ∀ φ ∈ Icc (0 : ℝ) θ, α⁻¹ * Real.tan φ ∈ Ioo (-1 : ℝ) 1 := fun φ hφ ↦ by
    have htan_nonneg : 0 ≤ Real.tan φ := by
      rcases eq_or_lt_of_le hφ.1 with rfl | hpos
      · simp
      · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos (lt_of_le_of_lt hφ.2 hθ)).le
    have htan_le : Real.tan φ ≤ Real.tan θ := by
      rcases eq_or_lt_of_le hφ.2 with rfl | hlt
      · exact le_rfl
      · exact (Real.strictMonoOn_tan
          ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ⟩
          ⟨by linarith [hθ₀, Real.pi_pos], hθ⟩ hlt).le
    refine ⟨by linarith [mul_nonneg (inv_nonneg.mpr hα_pos.le) htan_nonneg], ?_⟩
    calc α⁻¹ * Real.tan φ ≤ α⁻¹ * Real.tan θ :=
          mul_le_mul_of_nonneg_left htan_le (inv_nonneg.mpr hα_pos.le)
      _ < α⁻¹ * α := mul_lt_mul_of_pos_left hα (inv_pos.mpr hα_pos)
      _ = 1 := inv_mul_cancel₀ hα_pos.ne'
  have hden_pos : ∀ φ ∈ Icc (0 : ℝ) θ, 0 < α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2 :=
    fun φ hφ ↦ by
      have hc := hcos_pos φ hφ
      have hlt : Real.sin φ / Real.cos φ < α := by
        rw [← Real.tan_eq_sin_div_cos]
        simpa [hα_pos.ne'] using mul_lt_mul_of_pos_left (htan_Ioo φ hφ).2 hα_pos
      have hsin_lt : Real.sin φ < α * Real.cos φ := (div_lt_iff₀ hc).mp hlt
      have hsin_nonneg : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_mem_Icc ⟨hφ.1, by linarith [hφ.2, hθ]⟩
      nlinarith
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (fun x ↦ α⁻¹ * Real.artanh (α⁻¹ * Real.tan x))
        (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹ φ := fun φ hφ ↦ by
    rw [huIcc] at hφ
    have hc := (hcos_pos φ hφ).ne'
    have hd := (hden_pos φ hφ).ne'
    have htan := (Real.hasDerivAt_tan hc).const_mul α⁻¹
    refine ((htan.artanh (htan_Ioo φ hφ)).const_mul α⁻¹).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hα_pos.ne', hc, hd]
  have hint : IntervalIntegrable (fun φ ↦ (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹)
      volume 0 θ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact ContinuousOn.inv₀
      ((continuous_const.mul (Real.continuous_cos.pow 2)).sub
        (Real.continuous_sin.pow 2)).continuousOn
      fun φ hφ ↦ (hden_pos φ hφ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Hyperbolic polygon sector integral (`log` form)**: for $0 \le \theta < \pi / 2$ and
$\tan \theta < \alpha$,
$\int_0^\theta (\alpha^2 \cos^2 \varphi - \sin^2 \varphi)^{-1} \, \mathrm{d}\varphi =
(2 \alpha)^{-1} \log\bigl((\alpha + \tan \theta) / (\alpha - \tan \theta)\bigr)$. -/
theorem integral_hyperbolic_polygon_sector_log {α θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < Real.pi / 2) (hα : Real.tan θ < α) :
    (∫ φ in (0 : ℝ)..θ, (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹) =
      (2 * α)⁻¹ * Real.log ((α + Real.tan θ) / (α - Real.tan θ)) := by
  have htanθ_nonneg : 0 ≤ Real.tan θ := by
    rcases eq_or_lt_of_le hθ₀ with rfl | hpos
    · simp
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos hθ).le
  have hα_pos : 0 < α := lt_of_le_of_lt htanθ_nonneg hα
  have hsub_pos : 0 < α - Real.tan θ := by linarith
  have hadd_pos : 0 < α + Real.tan θ := by linarith
  have h1_sub_ne : 1 - α⁻¹ * Real.tan θ ≠ 0 := by
    intro h0
    have hmul : α * (1 - α⁻¹ * Real.tan θ) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at hmul
    exact hsub_pos.ne' hmul
  rw [integral_hyperbolic_polygon_sector_artanh hθ₀ hθ hα, Real.artanh]
  have hfrac : (1 + α⁻¹ * Real.tan θ) / (1 - α⁻¹ * Real.tan θ) =
      (α + Real.tan θ) / (α - Real.tan θ) := by
    field_simp [hα_pos.ne', hsub_pos.ne', h1_sub_ne]
  rw [hfrac, Real.log_sqrt (div_nonneg hadd_pos.le hsub_pos.le)]
  ring

/-- **Hyperbolic regular $n$-gon centered-area integral**: for $3 \le n$ and $a > 0$, with
$\alpha = \tan(\pi / n) \coth(a / 2)$,
$n \int_0^{\pi/n} (\alpha^2 \cos^2 \varphi - \sin^2 \varphi)^{-1} \, \mathrm{d}\varphi =
\frac{n a}{2} \tanh(a / 2) \cot(\pi / n)$. -/
theorem integral_hyperbolic_regular_ngon {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    let α := Real.tan (Real.pi / n) * (Real.tanh (a / 2))⁻¹
    (n : ℝ) * (∫ φ in (0 : ℝ)..(Real.pi / n), (α ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2)⁻¹) =
      (n : ℝ) * a / 2 * Real.tanh (a / 2) * (Real.tan (Real.pi / n))⁻¹ := by
  dsimp only
  set α := Real.tan (Real.pi / n) * (Real.tanh (a / 2))⁻¹
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hθ_lt : Real.pi / n < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by exact_mod_cast (by omega : 2 < n))
  have htanθ_pos : 0 < Real.tan (Real.pi / n) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  have hhalf_pos : 0 < a / 2 := by linarith
  have htanh_pos : 0 < Real.tanh (a / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hhalf_pos) (Real.cosh_pos _)
  have hinv_gt_one : 1 < (Real.tanh (a / 2))⁻¹ :=
    (one_lt_inv₀ htanh_pos).mpr (Real.tanh_lt_one (a / 2))
  have htan_lt_α : Real.tan (Real.pi / n) < α := by dsimp only [α]; nlinarith
  rw [integral_hyperbolic_polygon_sector_artanh hθ_pos.le hθ_lt htan_lt_α]
  have harg : α⁻¹ * Real.tan (Real.pi / n) = Real.tanh (a / 2) := by
    dsimp only [α]; field_simp [htanθ_pos.ne', htanh_pos.ne']
  rw [harg, Real.artanh_tanh]
  dsimp only [α]; field_simp [htanθ_pos.ne', htanh_pos.ne']

/-- Pointwise cosecant rewrite $\sin^2 t / (\sin^2 t + a^2) = (1 + a^2 \csc^2 t)^{-1}$ for
$t \in (0, h)$ with $h \le \pi$. -/
theorem sin_sq_div_sin_sq_add_sq_eq_inv {a h t : ℝ} (hh : h ≤ Real.pi) (ht : t ∈ Ioo 0 h) :
    Real.sin t ^ 2 / (Real.sin t ^ 2 + a ^ 2) = (1 + a ^ 2 * (Real.sin t)⁻¹ ^ 2)⁻¹ := by
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_lt_of_le ht.2 hh)
  have hden_pos : 0 < Real.sin t ^ 2 + a ^ 2 := by positivity
  field_simp [hsin_pos.ne', hden_pos.ne']

/-- Spherical cone definite integral for general parameter $a > 0$. -/
theorem integral_sin_sq_div_sin_sq_add_sq {a h : ℝ} (ha : 0 < a)
    (hh₀ : 0 ≤ h) (hh : h < Real.pi / 2) :
    (∫ t in (0 : ℝ)..h, Real.sin t ^ 2 / (Real.sin t ^ 2 + a ^ 2)) =
      h - a / Real.sqrt (1 + a ^ 2) *
        Real.arctan (Real.sqrt (1 + a ^ 2) / a * Real.tan h) := by
  set s := Real.sqrt (1 + a ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have huIcc : uIcc (0 : ℝ) h = Icc 0 h := uIcc_of_le hh₀
  have hcos_pos : ∀ t ∈ Icc (0 : ℝ) h, 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hh⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun x ↦ x - a / s * Real.arctan (s / a * Real.tan x))
        (Real.sin t ^ 2 / (Real.sin t ^ 2 + a ^ 2)) t := fun t ht ↦ by
    rw [huIcc] at ht
    have hc := (hcos_pos t ht).ne'
    have hden_pos : 0 < Real.sin t ^ 2 + a ^ 2 := by positivity
    have htan := (Real.hasDerivAt_tan hc).const_mul (s / a)
    refine (((hasDerivAt_id t).sub ((htan.arctan).const_mul (a / s)))).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have hden2 : a ^ 2 * Real.cos t ^ 2 + s ^ 2 * Real.sin t ^ 2 = Real.sin t ^ 2 + a ^ 2 := by
      linear_combination Real.sin t ^ 2 * hs_sq + a ^ 2 * Real.sin_sq_add_cos_sq t
    field_simp [ha.ne', hs_pos.ne', hc, hden_pos.ne']
    linear_combination a ^ 2 * hden2
  have hint : IntervalIntegrable (fun t ↦ Real.sin t ^ 2 / (Real.sin t ^ 2 + a ^ 2))
      volume 0 h :=
    ContinuousOn.intervalIntegrable <| ((Real.continuous_sin.pow 2).continuousOn).div
      (((Real.continuous_sin.pow 2).add continuous_const).continuousOn)
      fun t _ ↦ (by positivity : (0 : ℝ) < Real.sin t ^ 2 + a ^ 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Spherical right circular cone volume integral**: for $0 < r < \pi / 2$
and $0 < h < \pi / 2$, with $a = \cot r \sin h$,
$\pi \int_0^h \frac{\sin^2 t}{\sin^2 t + a^2} \, \mathrm{d}t =
\pi \bigl(h - \frac{\sin h}{\sqrt{\tan^2 r + \sin^2 h}}
\arctan(\frac{\sqrt{\tan^2 r + \sin^2 h}}{\cos h})\bigr)$. -/
theorem integral_spherical_right_cone {r h : ℝ}
    (hr₀ : 0 < r) (hr : r < Real.pi / 2) (hh₀ : 0 < h) (hh : h < Real.pi / 2) :
    let a := (Real.tan r)⁻¹ * Real.sin h
    Real.pi * (∫ t in (0 : ℝ)..h, Real.sin t ^ 2 / (Real.sin t ^ 2 + a ^ 2)) =
      Real.pi * (h - Real.sin h / Real.sqrt (Real.tan r ^ 2 + Real.sin h ^ 2) *
        Real.arctan (Real.sqrt (Real.tan r ^ 2 + Real.sin h ^ 2) / Real.cos h)) := by
  dsimp only
  set a := (Real.tan r)⁻¹ * Real.sin h
  have htanr_pos : 0 < Real.tan r := Real.tan_pos_of_pos_of_lt_pi_div_two hr₀ hr
  have hsinh_pos : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh₀ (by linarith)
  have hcosh_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh⟩
  rw [integral_sin_sq_div_sin_sq_add_sq (by positivity) hh₀.le hh]
  set R := Real.sqrt (Real.tan r ^ 2 + Real.sin h ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (1 + a ^ 2) = R / Real.tan r := by
    have h1 : 1 + a ^ 2 = (Real.tan r ^ 2 + Real.sin h ^ 2) / Real.tan r ^ 2 := by
      dsimp only [a]; field_simp [htanr_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq htanr_pos.le]
  rw [hsqrt]
  have hcoef : a / (R / Real.tan r) = Real.sin h / R := by
    dsimp only [a]; field_simp [htanr_pos.ne', hR_pos.ne']
  have harg : R / Real.tan r / a * Real.tan h = R / Real.cos h := by
    dsimp only [a]; rw [Real.tan_eq_sin_div_cos h]
    field_simp [htanr_pos.ne', hsinh_pos.ne', hcosh_pos.ne']
  rw [hcoef, harg]

/-- Pointwise hyperbolic cosecant rewrite
$\sinh^2 t / (a^2 - \sinh^2 t) = (a^2 \, \mathrm{csch}^2 t - 1)^{-1}$ for $t \in (0, h)$. -/
theorem sinh_sq_div_sq_sub_sinh_sq_eq_inv {a h t : ℝ} (ha : Real.sinh h < a)
    (ht : t ∈ Ioo 0 h) :
    Real.sinh t ^ 2 / (a ^ 2 - Real.sinh t ^ 2) = (a ^ 2 * (Real.sinh t)⁻¹ ^ 2 - 1)⁻¹ := by
  have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht.1
  have hsinh_lt : Real.sinh t < a := lt_trans (Real.sinh_lt_sinh.mpr ht.2) ha
  have hden_pos : 0 < a ^ 2 - Real.sinh t ^ 2 := by nlinarith
  field_simp [hsinh_pos.ne', hden_pos.ne']

/-- Hyperbolic cone definite integral for general parameter $a > \sinh h$. -/
theorem integral_sinh_sq_div_sq_sub_sinh_sq {a h : ℝ} (hh₀ : 0 ≤ h) (ha : Real.sinh h < a) :
    (∫ t in (0 : ℝ)..h, Real.sinh t ^ 2 / (a ^ 2 - Real.sinh t ^ 2)) =
      -h + a / Real.sqrt (1 + a ^ 2) *
        Real.artanh (Real.sqrt (1 + a ^ 2) / a * Real.tanh h) := by
  have ha_pos : 0 < a := lt_of_le_of_lt (Real.sinh_nonneg_iff.mpr hh₀) ha
  set s := Real.sqrt (1 + a ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have huIcc : uIcc (0 : ℝ) h = Icc 0 h := uIcc_of_le hh₀
  have hden_pos : ∀ t ∈ Icc (0 : ℝ) h, 0 < a ^ 2 - Real.sinh t ^ 2 := fun t ht ↦ by
    have h1 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.1
    have h2 : Real.sinh t ≤ Real.sinh h := Real.sinh_le_sinh.mpr ht.2
    nlinarith
  have harg_Ioo : ∀ t ∈ Icc (0 : ℝ) h, s / a * Real.tanh t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    have htanh_nonneg : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr ht.1) (Real.cosh_pos t).le
    refine ⟨by linarith [mul_nonneg (div_nonneg hs_pos.le ha_pos.le) htanh_nonneg], ?_⟩
    have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hdp := hden_pos t ht
    have hsq_lt : (s * Real.sinh t) ^ 2 < (a * Real.cosh t) ^ 2 := by
      have hdiff : (a * Real.cosh t) ^ 2 - (s * Real.sinh t) ^ 2 = a ^ 2 - Real.sinh t ^ 2 := by
        linear_combination a ^ 2 * Real.cosh_sq_sub_sinh_sq t - Real.sinh t ^ 2 * hs_sq
      linarith
    have hlt : s * Real.sinh t < a * Real.cosh t := by
      by_contra hge; push Not at hge
      have h1 : 0 ≤ a * Real.cosh t := by positivity
      nlinarith
    rw [Real.tanh_eq_sinh_div_cosh]
    simpa [div_mul_div_comm] using (div_lt_one (by positivity)).mpr hlt
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun x ↦ -x + a / s * Real.artanh (s / a * Real.tanh x))
        (Real.sinh t ^ 2 / (a ^ 2 - Real.sinh t ^ 2)) t := fun t ht ↦ by
    rw [huIcc] at ht
    have hc := (Real.cosh_pos t).ne'
    have hd := (hden_pos t ht).ne'
    have htanh := (Real.hasDerivAt_tanh t).const_mul (s / a)
    have hartanh := (htanh.artanh (harg_Ioo t ht)).const_mul (a / s)
    refine ((hasDerivAt_id t).neg.add hartanh).congr_deriv ?_
    have hden2 : a ^ 2 * Real.cosh t ^ 2 - s ^ 2 * Real.sinh t ^ 2 =
        a ^ 2 - Real.sinh t ^ 2 := by
      linear_combination a ^ 2 * Real.cosh_sq_sub_sinh_sq t - Real.sinh t ^ 2 * hs_sq
    have h1_sub : 1 - (s / a * Real.tanh t) ^ 2 =
        (a ^ 2 - Real.sinh t ^ 2) / (a ^ 2 * Real.cosh t ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [ha_pos.ne', hc]
      exact hden2
    rw [h1_sub]
    field_simp [ha_pos.ne', hs_pos.ne', hc, hd]
    ring
  have hint : IntervalIntegrable (fun t ↦ Real.sinh t ^ 2 / (a ^ 2 - Real.sinh t ^ 2))
      volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact ((Real.continuous_sinh.pow 2).continuousOn).div
      ((continuous_const.sub (Real.continuous_sinh.pow 2)).continuousOn)
      fun t ht ↦ (hden_pos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Hyperbolic right circular cone volume integral**: for $r > 0$ and $h > 0$, with
$a = \coth r \sinh h$,
$\pi \int_0^h \frac{\sinh^2 t}{a^2 - \sinh^2 t} \, \mathrm{d}t =
\pi \bigl(-h + \frac{\sinh h}{\sqrt{\tanh^2 r + \sinh^2 h}}
\mathrm{artanh}(\frac{\sqrt{\tanh^2 r + \sinh^2 h}}{\cosh h})\bigr)$. -/
theorem integral_hyperbolic_right_cone {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    let a := (Real.tanh r)⁻¹ * Real.sinh h
    Real.pi * (∫ t in (0 : ℝ)..h, Real.sinh t ^ 2 / (a ^ 2 - Real.sinh t ^ 2)) =
      Real.pi * (-h + Real.sinh h / Real.sqrt (Real.tanh r ^ 2 + Real.sinh h ^ 2) *
        Real.artanh (Real.sqrt (Real.tanh r ^ 2 + Real.sinh h ^ 2) / Real.cosh h)) := by
  dsimp only
  set a := (Real.tanh r)⁻¹ * Real.sinh h
  have htanhr_pos : 0 < Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos r)
  have hinv_gt : 1 < (Real.tanh r)⁻¹ := (one_lt_inv₀ htanhr_pos).mpr (Real.tanh_lt_one r)
  have hsinh_pos : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hcosh_pos : 0 < Real.cosh h := Real.cosh_pos h
  have ha_gt : Real.sinh h < a := by dsimp only [a]; nlinarith
  rw [integral_sinh_sq_div_sq_sub_sinh_sq hh.le ha_gt]
  set R := Real.sqrt (Real.tanh r ^ 2 + Real.sinh h ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (1 + a ^ 2) = R / Real.tanh r := by
    have h1 : 1 + a ^ 2 = (Real.tanh r ^ 2 + Real.sinh h ^ 2) / Real.tanh r ^ 2 := by
      dsimp only [a]; field_simp [htanhr_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq htanhr_pos.le]
  rw [hsqrt]
  have hcoef : a / (R / Real.tanh r) = Real.sinh h / R := by
    dsimp only [a]; field_simp [htanhr_pos.ne', hR_pos.ne']
  have harg : R / Real.tanh r / a * Real.tanh h = R / Real.cosh h := by
    dsimp only [a]; rw [Real.tanh_eq_sinh_div_cosh h]
    field_simp [htanhr_pos.ne', hsinh_pos.ne', hcosh_pos.ne']
  rw [hcoef, harg]

end Papers.arxiv_2412_03080
