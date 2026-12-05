module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.CircularHelix

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Three-Dimensional Spherical Ellipsoid Benchmark Curves

Analytical properties, exact quarter-period `SO(3)` registrations, starting-point shift necessity,
discrete dynamic-programming and FFT-accelerated Kabsch–Umeyama (`KU2`, `itop = 1`) zero-energy
recovery, and curve direction-reversal behavior for three-dimensional spherical ellipsoids in
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

1. **Three-dimensional spherical ellipsoids (`z`-axis and `x`-axis)**: `1`-periodic `[0, 1]`
   parametrizations `sphericalEllipsoidZ` and `sphericalEllipsoidX` for `0 < a < r` and
   `0 < b < r`, strict radicand positivity, radius-`r` open-hemisphere sphere-lying identities,
   `C^∞` smoothness, `1`-periodicity, `IsClosedACCurve`, simple closed curve injectivity on
   `[0, 1)`, strictly positive speed and arc length, and unit-length normalized closed curves
   `unitSphericalEllipsoidZ` and `unitSphericalEllipsoidX`.
2. **Quarter-period `SO(3)` registration, FFT recovery, and direction reversal**: exact
   quarter-period (`t₀ = 1 / 4`) `SO(3)` registration via `ellipsoidAlignRot` for `(r, a, b)` vs
   `(r, b, a)` (specializing to `(2, 13 / 10, 1)` vs `(2, 1, 13 / 10)`), strict positivity of
   unshifted (`t₀ = 0`, `γ = id`) mismatch energy across all `R ∈ SO(3)` whenever `a ≠ b`, exact
   zero discrete (`discrMismatchEnergy₂`, `optDiffeom`, `discrShiftedRotEnergy`, and
   `kabschUmeyamaFFT` with `itop = 1`) alignment on `4(k + 1)`-panel uniform partitions
   (specializing to `k = 249` with `N = 1001 = max 1001 901` and `k = 11499` with
   `N = 46001 = max 46001 45001`), strict positivity of reversed `SO(3)` energy at
   `(t₀ = 1 / 4, γ = id)` when `a ≠ b`, and exact zero `unorientedMismatchInf₂` under curve
   direction reversal `reverseCurve`.

## Main declarations

* **Three-dimensional spherical ellipsoids and unit-length closed curves**:
  `sphericalEllipsoidZ`, `sphericalEllipsoidZ_def`, `sphericalEllipsoidX`,
  `sphericalEllipsoidX_def`, `sphericalEllipsoid_radicand_pos`,
  `toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ`, `norm_sphericalEllipsoidZ`,
  `norm_sphericalEllipsoidX`, `sphericalEllipsoidZ_coord_two_pos`,
  `sphericalEllipsoidX_coord_zero_pos`, `contDiff_sphericalEllipsoidZ`,
  `contDiff_sphericalEllipsoidX`, `periodic_sphericalEllipsoidZ`, `periodic_sphericalEllipsoidX`,
  `isClosedACCurve_sphericalEllipsoidZ`, `isClosedACCurve_sphericalEllipsoidX`,
  `injOn_sphericalEllipsoidZ`, `injOn_sphericalEllipsoidX`, `norm_deriv_sphericalEllipsoidZ_pos`,
  `norm_deriv_sphericalEllipsoidX_pos`, `curveLength_sphericalEllipsoidX_eq`,
  `curveLength_sphericalEllipsoidZ_pos`, `curveLength_sphericalEllipsoidX_pos`,
  `unitSphericalEllipsoidZ`, `unitSphericalEllipsoidZ_def`, `unitSphericalEllipsoidZ_apply`,
  `unitSphericalEllipsoidX`, `unitSphericalEllipsoidX_def`, `unitSphericalEllipsoidX_apply`,
  `contDiff_unitSphericalEllipsoidZ`, `contDiff_unitSphericalEllipsoidX`,
  `periodic_unitSphericalEllipsoidZ`, `periodic_unitSphericalEllipsoidX`,
  `periodic_srvf_unitSphericalEllipsoidZ`, `periodic_srvf_unitSphericalEllipsoidX`,
  `isClosedACCurve_unitSphericalEllipsoidZ`, `isClosedACCurve_unitSphericalEllipsoidX`,
  `injOn_unitSphericalEllipsoidZ`, `injOn_unitSphericalEllipsoidX`,
  `isUnitLengthACCurve_unitSphericalEllipsoidZ`, `isUnitLengthACCurve_unitSphericalEllipsoidX`.
* **Quarter-period `SO(3)` alignment, `kabschUmeyamaFFT` recovery, and direction reversal**:
  `ellipsoidAlignRot`, `ellipsoidAlignRot_def`, `ellipsoidAlignRot_mem_specialOrthogonalGroup`,
  `toEuclideanLin_ellipsoidAlignRot_sphericalEllipsoidZ`,
  `curveLength_sphericalEllipsoidZ_eq_sphericalEllipsoidX_swap`,
  `toEuclideanLin_ellipsoidAlignRot_unitSphericalEllipsoidZ`,
  `toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ`,
  `mismatchEnergy₁_unitSphericalEllipsoid_quarter_eq_zero`,
  `mismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero`,
  `sInf_mismatchEnergy₂_unitSphericalEllipsoid_eq_zero`,
  `mismatchEnergy₁_benchmarkEllipsoid_quarter_eq_zero`,
  `mismatchEnergy₂_benchmarkEllipsoid_quarter_eq_zero`,
  `sInf_mismatchEnergy₂_benchmarkEllipsoid_eq_zero`,
  `mismatchEnergy₂_unitSphericalEllipsoid_zero_id_pos_of_ne`,
  `mismatchEnergy₂_benchmarkEllipsoid_zero_id_pos`,
  `discrMismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero`,
  `optDiffeom_unitSphericalEllipsoid_quarter_eq_pts`,
  `discrMismatchEnergy₂_optDiffeom_unitSphericalEllipsoid_quarter_eq_zero`,
  `discrShiftedRotEnergy_unitSphericalEllipsoid_quarter_eq_zero`,
  `kabschUmeyamaFFT_unitSphericalEllipsoid_eq_zero`,
  `kabschUmeyamaFFT_benchmarkEllipsoid_eq_zero`,
  `kabschUmeyamaFFT_benchmarkEllipsoid_1001_eq_zero`,
  `kabschUmeyamaFFT_benchmarkEllipsoid_46001_eq_zero`,
  `mismatchEnergy₂_reverseCurve_unitSphericalEllipsoid_quarter_id_pos_of_ne`,
  `mismatchEnergy₂_reverseCurve_benchmarkEllipsoid_quarter_id_pos`,
  `unorientedMismatchInf₂_reverseCurve_unitSphericalEllipsoid_eq_zero`,
  `unorientedMismatchInf₂_reverseCurve_benchmarkEllipsoid_eq_zero`.

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 6, lines 1520–1527 and 1621–1695 (`\ref{F:ellips0}`): parametrization of spherical
    ellipsoids (`r > a > 0`, `r > b > 0`), closed-curve property, benchmark parameters
    `(r, a, b) = (2.0, 1.3, 1.0)` vs `(2.0, 1.0, 1.3)`, starting-point shift registration with and
    without FFT (`KU2`, `itop = 1`) on common uniform partitions of sizes `1001 = max 1001 901` and
    `46001 = max 46001 45001`, nonzero single-direction distance under curve reversal, and exact
    zero distance recovery when minimizing across both orientations.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2409_19380

/-! ### 0. File-Local Euclidean 3-Space and Interval-Integral Helpers -/

private lemma norm_sq_vec3 (x y z : ℝ) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_vec3_of_sq {x y z c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 + y ^ 2 + z ^ 2 = c ^ 2) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = c := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = c ^ 2 :=
    (norm_sq_vec3 x y z).trans h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private lemma contDiff_vec3 {n : WithTop ℕ∞} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun t ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) := by
  refine contDiff_piLp' (p := 2) fun k ↦ ?_
  fin_cases k
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f₀', f₁', f₂']) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hpi : HasDerivAt (fun s : ℝ ↦ (![f₀ s, f₁ s, f₂ s] : Fin 3 → ℝ)) ![f₀', f₁', f₂'] t := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using h₀
    · simpa using h₁
    · simpa using h₂
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

private lemma norm_toEuclideanLin_orth {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin R v‖ = ‖v‖ := by
  have hRtR : Rᵀ * R = 1 := hR.1
  have hsq : ‖Matrix.toEuclideanLin R v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := fun w ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hnorm, hnorm]
    change dotProduct (R *ᵥ v.ofLp) (R *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRtR, Matrix.vecMul_one]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin R v), norm_nonneg v]

private noncomputable def orthEuclideanCLE {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { Matrix.toEuclideanLin R with
      invFun := Matrix.toEuclideanLin Rᵀ
      left_inv := fun v ↦ by
        have hRtR : Rᵀ * R = 1 := hR.1
        ext k; change (Rᵀ *ᵥ (R *ᵥ v.ofLp)) k = v.ofLp k
        rw [Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        have hRRt : R * Rᵀ = 1 := hR.2
        ext k; change (R *ᵥ (Rᵀ *ᵥ v.ofLp)) k = v.ofLp k
        rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec] }

private lemma deriv_toEuclideanLin_orth {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s ↦ Matrix.toEuclideanLin R (f s)) t = Matrix.toEuclideanLin R (deriv f t) := by
  let L := orthEuclideanCLE hR
  by_cases hf : DifferentiableAt ℝ f t
  · exact (L.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hLf : ¬ DifferentiableAt ℝ (fun s ↦ L (f s)) t := fun h ↦
      hf (by simpa [Function.comp_def] using L.symm.differentiableAt.comp t h)
    change deriv (fun s ↦ L (f s)) t = L (deriv f t)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hLf, map_zero]

private lemma integral_pos_of_continuousOn_Icc {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_nonneg : ∀ t ∈ Icc 0 1, 0 ≤ g t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 1) (hpos : 0 < g t₀) :
    0 < ∫ t in (0 : ℝ)..1, g t := by
  have hcw : ContinuousWithinAt g (Icc 0 1) t₀ := hg_cont t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hclose⟩ := hcw (g t₀ / 2) (half_pos hpos)
  obtain ⟨a, b, ha0, hab, hb1, hsub⟩ :
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ t ∈ Icc a b, g t₀ / 2 ≤ g t := by
    by_cases ht : t₀ ≤ 1 / 2
    · refine ⟨t₀, min 1 (t₀ + δ / 2), ht₀.1, lt_min (by linarith) (by linarith),
        min_le_left _ _, fun t hmem ↦ ?_⟩
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans hmem.1, hmem.2.trans (min_le_left _ _)⟩
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
        have hle : t ≤ t₀ + δ / 2 := hmem.2.trans (min_le_right _ _)
        linarith
      have hgt := hclose ht_Icc hdist
      rw [Real.dist_eq] at hgt
      linarith [abs_lt.mp hgt]
    · refine ⟨max 0 (t₀ - δ / 2), t₀, le_max_left _ _, max_lt (by linarith) (by linarith),
        ht₀.2, fun t hmem ↦ ?_⟩
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hmem.1, hmem.2.trans ht₀.2⟩
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmem.2)]
        have hge : t₀ - δ / 2 ≤ t := (le_max_right _ _).trans hmem.1
        linarith
      have hgt := hclose ht_Icc hdist
      rw [Real.dist_eq] at hgt
      linarith [abs_lt.mp hgt]
  have hint0a : IntervalIntegrable g volume 0 a :=
    (hg_cont.mono (by rw [uIcc_of_le ha0]; exact Icc_subset_Icc le_rfl (hab.le.trans hb1))
      ).intervalIntegrable
  have hintab : IntervalIntegrable g volume a b :=
    (hg_cont.mono (by rw [uIcc_of_le hab.le]; exact Icc_subset_Icc ha0 hb1)).intervalIntegrable
  have hintb1 : IntervalIntegrable g volume b 1 :=
    (hg_cont.mono (by rw [uIcc_of_le hb1]; exact Icc_subset_Icc (ha0.trans hab.le) le_rfl)
      ).intervalIntegrable
  have hsplit : (∫ t in (0 : ℝ)..1, g t) =
      ((∫ t in (0 : ℝ)..a, g t) + ∫ t in a..b, g t) + ∫ t in b..1, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0a hintab,
      intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1]
  have hnonneg0a : 0 ≤ ∫ t in (0 : ℝ)..a, g t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦
      hg_nonneg t ⟨ht.1, ht.2.trans (hab.le.trans hb1)⟩
  have hnonnegb1 : 0 ≤ ∫ t in b..1, g t :=
    intervalIntegral.integral_nonneg hb1 fun t ht ↦
      hg_nonneg t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
  have hab_pos : 0 < ∫ t in a..b, g t := by
    have hlow : (∫ _ in a..b, g t₀ / 2) ≤ ∫ t in a..b, g t :=
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hintab hsub
    have hconst : (∫ _ in a..b, g t₀ / 2) = (b - a) * (g t₀ / 2) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at hlow
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (half_pos hpos)) hlow
  linarith

/-! ### 1. Three-Dimensional Spherical Ellipsoids and Unit-Length Closed Curves -/

/-- `1`-periodic spherical ellipsoid on `[0, 1]` in `ℝ³` with axis of rotation the positive
`z`-axis, reparametrized from `u = 2π t ∈ [0, 2π]`. -/
@[expose] noncomputable def sphericalEllipsoidZ (r a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a * Real.cos (2 * Real.pi * t), b * Real.sin (2 * Real.pi * t),
    Real.sqrt (r ^ 2 - (a * Real.cos (2 * Real.pi * t)) ^ 2 -
      (b * Real.sin (2 * Real.pi * t)) ^ 2)]

/-- Definitional unfolding of `sphericalEllipsoidZ`. -/
theorem sphericalEllipsoidZ_def (r a b t : ℝ) :
    sphericalEllipsoidZ r a b t =
      WithLp.toLp 2 ![a * Real.cos (2 * Real.pi * t), b * Real.sin (2 * Real.pi * t),
        Real.sqrt (r ^ 2 - (a * Real.cos (2 * Real.pi * t)) ^ 2 -
          (b * Real.sin (2 * Real.pi * t)) ^ 2)] := rfl

/-- `1`-periodic spherical ellipsoid on `[0, 1]` in `ℝ³` with axis of rotation the positive
`x`-axis, reparametrized from `u = 2π t ∈ [0, 2π]`. -/
@[expose] noncomputable def sphericalEllipsoidX (r a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (r ^ 2 - (a * Real.cos (2 * Real.pi * t)) ^ 2 -
      (b * Real.sin (2 * Real.pi * t)) ^ 2),
    a * Real.cos (2 * Real.pi * t), b * Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `sphericalEllipsoidX`. -/
theorem sphericalEllipsoidX_def (r a b t : ℝ) :
    sphericalEllipsoidX r a b t =
      WithLp.toLp 2 ![Real.sqrt (r ^ 2 - (a * Real.cos (2 * Real.pi * t)) ^ 2 -
          (b * Real.sin (2 * Real.pi * t)) ^ 2),
        a * Real.cos (2 * Real.pi * t), b * Real.sin (2 * Real.pi * t)] := rfl

/-- Strict positivity of the spherical-ellipsoid radicand `r^2 - (a cos θ)^2 - (b sin θ)^2` for all
`θ : ℝ` whenever `0 < a < r` and `0 < b < r`. -/
theorem sphericalEllipsoid_radicand_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (θ : ℝ) :
    0 < r ^ 2 - (a * Real.cos θ) ^ 2 - (b * Real.sin θ) ^ 2 := by
  let m := max a b
  have hm_pos : 0 < m := lt_of_lt_of_le ha (le_max_left a b)
  have hm_lt : m < r := max_lt har hbr
  have hm_sq : m ^ 2 < r ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hm_pos, abs_of_pos (ha.trans har)]; exact hm_lt)
  have ha_sq : a ^ 2 ≤ m ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos ha, abs_of_pos hm_pos]; exact le_max_left a b)
  have hb_sq : b ^ 2 ≤ m ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hb, abs_of_pos hm_pos]; exact le_max_right a b)
  have h1 : (a * Real.cos θ) ^ 2 ≤ m ^ 2 * Real.cos θ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
  have h2 : (b * Real.sin θ) ^ 2 ≤ m ^ 2 * Real.sin θ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hb_sq (sq_nonneg _)
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- `helixCyclicRot` maps `sphericalEllipsoidZ r a b t` onto `sphericalEllipsoidX r a b t`. -/
@[simp, grind =]
theorem toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ (r a b t : ℝ) :
    Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r a b t) =
      sphericalEllipsoidX r a b t := by
  ext i
  fin_cases i <;>
    simp [sphericalEllipsoidZ_def, sphericalEllipsoidX_def, helixCyclicRot_def,
      Matrix.toEuclideanLin]

/-- Every point of `sphericalEllipsoidZ r a b` lies on the sphere of radius `r` centered at `0`. -/
@[simp, grind =]
theorem norm_sphericalEllipsoidZ {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    ‖sphericalEllipsoidZ r a b t‖ = r := by
  rw [sphericalEllipsoidZ_def]
  refine norm_vec3_of_sq (ha.trans har).le ?_
  have hrad := sphericalEllipsoid_radicand_pos ha har hb hbr (2 * Real.pi * t)
  rw [Real.sq_sqrt hrad.le]
  ring

/-- Every point of `sphericalEllipsoidX r a b` lies on the sphere of radius `r` centered at `0`. -/
@[simp, grind =]
theorem norm_sphericalEllipsoidX {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    ‖sphericalEllipsoidX r a b t‖ = r := by
  rw [← toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ,
    norm_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_sphericalEllipsoidZ ha har hb hbr t]

/-- `sphericalEllipsoidZ r a b` lies strictly in the open upper hemisphere `z > 0`. -/
theorem sphericalEllipsoidZ_coord_two_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    0 < sphericalEllipsoidZ r a b t 2 := by
  simpa [sphericalEllipsoidZ_def] using
    Real.sqrt_pos.mpr (sphericalEllipsoid_radicand_pos ha har hb hbr (2 * Real.pi * t))

/-- `sphericalEllipsoidX r a b` lies strictly in the open hemisphere `x > 0`. -/
theorem sphericalEllipsoidX_coord_zero_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    0 < sphericalEllipsoidX r a b t 0 := by
  simpa [sphericalEllipsoidX_def] using
    Real.sqrt_pos.mpr (sphericalEllipsoid_radicand_pos ha har hb hbr (2 * Real.pi * t))

/-- `C^∞` smoothness of `sphericalEllipsoidZ r a b` when `0 < a < r` and `0 < b < r`. -/
theorem contDiff_sphericalEllipsoidZ {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    ContDiff ℝ (⊤ : ℕ∞) (sphericalEllipsoidZ r a b) := by
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ a * Real.cos (2 * Real.pi * t)) :=
    contDiff_const.mul (Real.contDiff_cos.comp hθ)
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ b * Real.sin (2 * Real.pi * t)) :=
    contDiff_const.mul (Real.contDiff_sin.comp hθ)
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
      r ^ 2 - (a * Real.cos (2 * Real.pi * t)) ^ 2 - (b * Real.sin (2 * Real.pi * t)) ^ 2) :=
    (contDiff_const.sub (hx.pow 2)).sub (hy.pow 2)
  exact contDiff_vec3 hx hy (hrad.sqrt fun t ↦
    (sphericalEllipsoid_radicand_pos ha har hb hbr (2 * Real.pi * t)).ne')

/-- `C^∞` smoothness of `sphericalEllipsoidX r a b` when `0 < a < r` and `0 < b < r`. -/
theorem contDiff_sphericalEllipsoidX {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    ContDiff ℝ (⊤ : ℕ∞) (sphericalEllipsoidX r a b) := by
  have hfun : sphericalEllipsoidX r a b =
      fun t ↦ Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r a b t) :=
    funext fun t ↦ (toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ r a b t).symm
  rw [hfun]
  exact (orthEuclideanCLE helixCyclicRot_mem_specialOrthogonalGroup.1).contDiff.comp
    (contDiff_sphericalEllipsoidZ ha har hb hbr)

/-- `1`-periodicity of `sphericalEllipsoidZ r a b`. -/
theorem periodic_sphericalEllipsoidZ (r a b : ℝ) :
    Function.Periodic (sphericalEllipsoidZ r a b) 1 := by
  intro t
  have h2pi : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [sphericalEllipsoidZ_def, sphericalEllipsoidZ_def, h2pi, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- `1`-periodicity of `sphericalEllipsoidX r a b`. -/
theorem periodic_sphericalEllipsoidX (r a b : ℝ) :
    Function.Periodic (sphericalEllipsoidX r a b) 1 := by
  intro t
  rw [← toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ,
    ← toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ, periodic_sphericalEllipsoidZ r a b t]

/-- Closed-curve boundary condition `IsClosedACCurve (sphericalEllipsoidZ r a b)`. -/
theorem isClosedACCurve_sphericalEllipsoidZ (r a b : ℝ) :
    IsClosedACCurve (sphericalEllipsoidZ r a b) :=
  IsClosedACCurve.of_periodic (periodic_sphericalEllipsoidZ r a b)

/-- Closed-curve boundary condition `IsClosedACCurve (sphericalEllipsoidX r a b)`. -/
theorem isClosedACCurve_sphericalEllipsoidX (r a b : ℝ) :
    IsClosedACCurve (sphericalEllipsoidX r a b) :=
  IsClosedACCurve.of_periodic (periodic_sphericalEllipsoidX r a b)

/-- Simple closed curve injectivity of `sphericalEllipsoidZ r a b` on `[0, 1)` for `0 < a` and
`0 < b`. -/
theorem injOn_sphericalEllipsoidZ (r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.InjOn (sphericalEllipsoidZ r a b) (Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  have hc : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) := by
    have h0 : a * Real.cos (2 * Real.pi * t₁) = a * Real.cos (2 * Real.pi * t₂) := by
      simpa [sphericalEllipsoidZ_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    exact mul_left_cancel₀ ha.ne' h0
  have hs : Real.sin (2 * Real.pi * t₁) = Real.sin (2 * Real.pi * t₂) := by
    have h1 : b * Real.sin (2 * Real.pi * t₁) = b * Real.sin (2 * Real.pi * t₂) := by
      simpa [sphericalEllipsoidZ_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    exact mul_left_cancel₀ hb.ne' h1
  have hcos_sub : Real.cos (2 * Real.pi * t₁ - 2 * Real.pi * t₂) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq (2 * Real.pi * t₂)
  have hlt₁ : -(2 * Real.pi) < 2 * Real.pi * t₁ - 2 * Real.pi * t₂ := by
    nlinarith [Real.pi_pos, ht₁.1, ht₂.2]
  have hlt₂ : 2 * Real.pi * t₁ - 2 * Real.pi * t₂ < 2 * Real.pi := by
    nlinarith [Real.pi_pos, ht₁.2, ht₂.1]
  have hsub_zero : 2 * Real.pi * t₁ - 2 * Real.pi * t₂ = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt hlt₁ hlt₂).mp hcos_sub
  nlinarith [Real.pi_pos]

/-- Simple closed curve injectivity of `sphericalEllipsoidX r a b` on `[0, 1)` for `0 < a` and
`0 < b`. -/
theorem injOn_sphericalEllipsoidX (r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.InjOn (sphericalEllipsoidX r a b) (Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  apply injOn_sphericalEllipsoidZ r ha hb ht₁ ht₂
  apply (orthEuclideanCLE helixCyclicRot_mem_specialOrthogonalGroup.1).injective
  change Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r a b t₁) =
    Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r a b t₂)
  rwa [toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ,
    toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ]

private lemma hasDerivAt_sphericalEllipsoidZ {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    HasDerivAt (sphericalEllipsoidZ r a b)
      (WithLp.toLp 2 ![-2 * Real.pi * a * Real.sin (2 * Real.pi * t),
        2 * Real.pi * b * Real.cos (2 * Real.pi * t),
        2 * Real.pi * (a ^ 2 - b ^ 2) * Real.sin (2 * Real.pi * t) *
          Real.cos (2 * Real.pi * t) /
          Real.sqrt (r ^ 2 - (a * Real.cos (2 * Real.pi * t)) ^ 2 -
            (b * Real.sin (2 * Real.pi * t)) ^ 2)]) t := by
  let θ := 2 * Real.pi * t
  let z := Real.sqrt (r ^ 2 - (a * Real.cos θ) ^ 2 - (b * Real.sin θ) ^ 2)
  have hθ : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hx : HasDerivAt (fun s : ℝ ↦ a * Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * a * Real.sin θ) t := by
    convert (hθ.cos).const_mul a using 1
    dsimp [θ]; ring
  have hy : HasDerivAt (fun s : ℝ ↦ b * Real.sin (2 * Real.pi * s))
      (2 * Real.pi * b * Real.cos θ) t := by
    convert (hθ.sin).const_mul b using 1
    dsimp [θ]; ring
  have hrad_deriv : HasDerivAt
      (fun s : ℝ ↦
        r ^ 2 - (a * Real.cos (2 * Real.pi * s)) ^ 2 - (b * Real.sin (2 * Real.pi * s)) ^ 2)
      (4 * Real.pi * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ) t := by
    convert ((hasDerivAt_const t (r ^ 2)).sub (hx.pow 2)).sub (hy.pow 2) using 1
    dsimp [θ]; ring
  have hrad_pos := sphericalEllipsoid_radicand_pos ha har hb hbr θ
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hrad_pos
  have hz : HasDerivAt
      (fun s : ℝ ↦ Real.sqrt
        (r ^ 2 - (a * Real.cos (2 * Real.pi * s)) ^ 2 - (b * Real.sin (2 * Real.pi * s)) ^ 2))
      (2 * Real.pi * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ / z) t := by
    convert hrad_deriv.sqrt hrad_pos.ne' using 1
    change _ = (4 * Real.pi * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ) / (2 * z)
    field_simp [hz_pos.ne']
    ring
  exact hasDerivAt_vec3 hx hy hz

/-- Strictly positive speed `0 < ‖deriv (sphericalEllipsoidZ r a b) t‖` everywhere on `ℝ` when
`0 < a < r` and `0 < b < r`. -/
theorem norm_deriv_sphericalEllipsoidZ_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    0 < ‖deriv (sphericalEllipsoidZ r a b) t‖ := by
  rw [norm_pos_iff]
  intro h0
  rw [(hasDerivAt_sphericalEllipsoidZ ha har hb hbr t).deriv] at h0
  have hpi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hs0 : Real.sin (2 * Real.pi * t) = 0 := by
    have hc0 : -2 * Real.pi * a * Real.sin (2 * Real.pi * t) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    have hmul : (-2 * Real.pi * a) * Real.sin (2 * Real.pi * t) = 0 := hc0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by linarith [Real.pi_pos]) ha.ne')
  have hc0 : Real.cos (2 * Real.pi * t) = 0 := by
    have hc1 : 2 * Real.pi * b * Real.cos (2 * Real.pi * t) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    exact (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero hpi hb.ne')
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs0, hc0] at hcs
  norm_num at hcs

/-- Strictly positive speed `0 < ‖deriv (sphericalEllipsoidX r a b) t‖` everywhere on `ℝ` when
`0 < a < r` and `0 < b < r`. -/
theorem norm_deriv_sphericalEllipsoidX_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (t : ℝ) :
    0 < ‖deriv (sphericalEllipsoidX r a b) t‖ := by
  have hfun : sphericalEllipsoidX r a b =
      fun s ↦ Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r a b s) :=
    funext fun s ↦ (toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ r a b s).symm
  rw [hfun, deriv_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1]
  exact norm_deriv_sphericalEllipsoidZ_pos ha har hb hbr t

/-- Exact arc-length equality
`curveLength (sphericalEllipsoidX r a b) = curveLength (sphericalEllipsoidZ r a b)` induced by the
cyclic `SO(3)` rotation `helixCyclicRot`. -/
@[simp, grind =]
theorem curveLength_sphericalEllipsoidX_eq (r a b : ℝ) :
    curveLength (sphericalEllipsoidX r a b) = curveLength (sphericalEllipsoidZ r a b) := by
  have hfun : sphericalEllipsoidX r a b =
      fun s ↦ Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r a b s) :=
    funext fun s ↦ (toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ r a b s).symm
  simp only [curveLength_def, hfun,
    deriv_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1]

/-- Strictly positive arc length `0 < curveLength (sphericalEllipsoidZ r a b)` on `[0, 1]`. -/
theorem curveLength_sphericalEllipsoidZ_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    0 < curveLength (sphericalEllipsoidZ r a b) := by
  rw [curveLength_def]
  have hcont : Continuous (fun t ↦ ‖deriv (sphericalEllipsoidZ r a b) t‖) :=
    ((contDiff_sphericalEllipsoidZ ha har hb hbr).continuous_deriv (by simp)).norm
  exact integral_pos_of_continuousOn_Icc hcont.continuousOn (fun _ _ ↦ norm_nonneg _)
    ⟨le_rfl, zero_le_one⟩ (norm_deriv_sphericalEllipsoidZ_pos ha har hb hbr 0)

/-- Strictly positive arc length `0 < curveLength (sphericalEllipsoidX r a b)` on `[0, 1]`. -/
theorem curveLength_sphericalEllipsoidX_pos {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    0 < curveLength (sphericalEllipsoidX r a b) := by
  rw [curveLength_sphericalEllipsoidX_eq]
  exact curveLength_sphericalEllipsoidZ_pos ha har hb hbr

/-- Unit-arc-length normalized `1`-periodic spherical ellipsoid with positive `z`-axis of
rotation. -/
@[expose] noncomputable def unitSphericalEllipsoidZ (r a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (curveLength (sphericalEllipsoidZ r a b))⁻¹ • sphericalEllipsoidZ r a b t

/-- Definitional unfolding of `unitSphericalEllipsoidZ` as a curve on `ℝ`. -/
theorem unitSphericalEllipsoidZ_def (r a b : ℝ) :
    unitSphericalEllipsoidZ r a b =
      fun t ↦ (curveLength (sphericalEllipsoidZ r a b))⁻¹ • sphericalEllipsoidZ r a b t := rfl

/-- Pointwise evaluation of `unitSphericalEllipsoidZ`. -/
theorem unitSphericalEllipsoidZ_apply (r a b t : ℝ) :
    unitSphericalEllipsoidZ r a b t =
      (curveLength (sphericalEllipsoidZ r a b))⁻¹ • sphericalEllipsoidZ r a b t := rfl

/-- Unit-arc-length normalized `1`-periodic spherical ellipsoid with positive `x`-axis of
rotation. -/
@[expose] noncomputable def unitSphericalEllipsoidX (r a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (curveLength (sphericalEllipsoidX r a b))⁻¹ • sphericalEllipsoidX r a b t

/-- Definitional unfolding of `unitSphericalEllipsoidX` as a curve on `ℝ`. -/
theorem unitSphericalEllipsoidX_def (r a b : ℝ) :
    unitSphericalEllipsoidX r a b =
      fun t ↦ (curveLength (sphericalEllipsoidX r a b))⁻¹ • sphericalEllipsoidX r a b t := rfl

/-- Pointwise evaluation of `unitSphericalEllipsoidX`. -/
theorem unitSphericalEllipsoidX_apply (r a b t : ℝ) :
    unitSphericalEllipsoidX r a b t =
      (curveLength (sphericalEllipsoidX r a b))⁻¹ • sphericalEllipsoidX r a b t := rfl

/-- `C^∞` smoothness of `unitSphericalEllipsoidZ r a b` when `0 < a < r` and `0 < b < r`. -/
theorem contDiff_unitSphericalEllipsoidZ {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    ContDiff ℝ (⊤ : ℕ∞) (unitSphericalEllipsoidZ r a b) :=
  (contDiff_sphericalEllipsoidZ ha har hb hbr).const_smul
    (curveLength (sphericalEllipsoidZ r a b))⁻¹

/-- `C^∞` smoothness of `unitSphericalEllipsoidX r a b` when `0 < a < r` and `0 < b < r`. -/
theorem contDiff_unitSphericalEllipsoidX {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    ContDiff ℝ (⊤ : ℕ∞) (unitSphericalEllipsoidX r a b) :=
  (contDiff_sphericalEllipsoidX ha har hb hbr).const_smul
    (curveLength (sphericalEllipsoidX r a b))⁻¹

/-- `1`-periodicity of `unitSphericalEllipsoidZ r a b`. -/
theorem periodic_unitSphericalEllipsoidZ (r a b : ℝ) :
    Function.Periodic (unitSphericalEllipsoidZ r a b) 1 := fun t ↦ by
  rw [unitSphericalEllipsoidZ_apply, periodic_sphericalEllipsoidZ r a b t,
    ← unitSphericalEllipsoidZ_apply]

/-- `1`-periodicity of `unitSphericalEllipsoidX r a b`. -/
theorem periodic_unitSphericalEllipsoidX (r a b : ℝ) :
    Function.Periodic (unitSphericalEllipsoidX r a b) 1 := fun t ↦ by
  rw [unitSphericalEllipsoidX_apply, periodic_sphericalEllipsoidX r a b t,
    ← unitSphericalEllipsoidX_apply]

/-- `1`-periodicity of `srvf (unitSphericalEllipsoidZ r a b)`. -/
theorem periodic_srvf_unitSphericalEllipsoidZ (r a b : ℝ) :
    Function.Periodic (srvf (unitSphericalEllipsoidZ r a b)) 1 :=
  periodic_srvf_of_periodic (periodic_unitSphericalEllipsoidZ r a b)

/-- `1`-periodicity of `srvf (unitSphericalEllipsoidX r a b)`. -/
theorem periodic_srvf_unitSphericalEllipsoidX (r a b : ℝ) :
    Function.Periodic (srvf (unitSphericalEllipsoidX r a b)) 1 :=
  periodic_srvf_of_periodic (periodic_unitSphericalEllipsoidX r a b)

/-- Closed-curve boundary condition `IsClosedACCurve (unitSphericalEllipsoidZ r a b)`. -/
theorem isClosedACCurve_unitSphericalEllipsoidZ (r a b : ℝ) :
    IsClosedACCurve (unitSphericalEllipsoidZ r a b) :=
  IsClosedACCurve.of_periodic (periodic_unitSphericalEllipsoidZ r a b)

/-- Closed-curve boundary condition `IsClosedACCurve (unitSphericalEllipsoidX r a b)`. -/
theorem isClosedACCurve_unitSphericalEllipsoidX (r a b : ℝ) :
    IsClosedACCurve (unitSphericalEllipsoidX r a b) :=
  IsClosedACCurve.of_periodic (periodic_unitSphericalEllipsoidX r a b)

/-- Simple closed curve injectivity of `unitSphericalEllipsoidZ r a b` on `[0, 1)`. -/
theorem injOn_unitSphericalEllipsoidZ {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    Set.InjOn (unitSphericalEllipsoidZ r a b) (Ico 0 1) := by
  have hL : (curveLength (sphericalEllipsoidZ r a b))⁻¹ ≠ 0 :=
    inv_ne_zero (curveLength_sphericalEllipsoidZ_pos ha har hb hbr).ne'
  intro t₁ ht₁ t₂ ht₂ h
  exact injOn_sphericalEllipsoidZ r ha hb ht₁ ht₂ (smul_right_injective _ hL h)

/-- Simple closed curve injectivity of `unitSphericalEllipsoidX r a b` on `[0, 1)`. -/
theorem injOn_unitSphericalEllipsoidX {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    Set.InjOn (unitSphericalEllipsoidX r a b) (Ico 0 1) := by
  have hL : (curveLength (sphericalEllipsoidX r a b))⁻¹ ≠ 0 :=
    inv_ne_zero (curveLength_sphericalEllipsoidX_pos ha har hb hbr).ne'
  intro t₁ ht₁ t₂ ht₂ h
  exact injOn_sphericalEllipsoidX r ha hb ht₁ ht₂ (smul_right_injective _ hL h)

/-- `unitSphericalEllipsoidZ r a b` is a unit-length absolutely continuous curve on `[0, 1]`
whenever `0 < a < r` and `0 < b < r`. -/
theorem isUnitLengthACCurve_unitSphericalEllipsoidZ {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    IsUnitLengthACCurve (unitSphericalEllipsoidZ r a b) := by
  have hL := curveLength_sphericalEllipsoidZ_pos ha har hb hbr
  have hc : ContDiffOn ℝ 1 (unitSphericalEllipsoidZ r a b) (uIcc 0 1) :=
    ((contDiff_unitSphericalEllipsoidZ ha har hb hbr).of_le (by simp)).contDiffOn
  refine ⟨hc.absolutelyContinuousOnInterval, ?_⟩
  have hderiv : ∀ t : ℝ,
      ‖deriv (unitSphericalEllipsoidZ r a b) t‖ =
        (curveLength (sphericalEllipsoidZ r a b))⁻¹ * ‖deriv (sphericalEllipsoidZ r a b) t‖ := by
    intro t
    have hd : HasDerivAt (unitSphericalEllipsoidZ r a b)
        ((curveLength (sphericalEllipsoidZ r a b))⁻¹ • deriv (sphericalEllipsoidZ r a b) t) t :=
      (((contDiff_sphericalEllipsoidZ ha har hb hbr).differentiable (by simp) t
        ).hasDerivAt.const_smul (curveLength (sphericalEllipsoidZ r a b))⁻¹)
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  simp only [curveLength_def, hderiv, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hL.ne'

/-- `unitSphericalEllipsoidX r a b` is a unit-length absolutely continuous curve on `[0, 1]`
whenever `0 < a < r` and `0 < b < r`. -/
theorem isUnitLengthACCurve_unitSphericalEllipsoidX {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    IsUnitLengthACCurve (unitSphericalEllipsoidX r a b) := by
  have hL := curveLength_sphericalEllipsoidX_pos ha har hb hbr
  have hc : ContDiffOn ℝ 1 (unitSphericalEllipsoidX r a b) (uIcc 0 1) :=
    ((contDiff_unitSphericalEllipsoidX ha har hb hbr).of_le (by simp)).contDiffOn
  refine ⟨hc.absolutelyContinuousOnInterval, ?_⟩
  have hderiv : ∀ t : ℝ,
      ‖deriv (unitSphericalEllipsoidX r a b) t‖ =
        (curveLength (sphericalEllipsoidX r a b))⁻¹ * ‖deriv (sphericalEllipsoidX r a b) t‖ := by
    intro t
    have hd : HasDerivAt (unitSphericalEllipsoidX r a b)
        ((curveLength (sphericalEllipsoidX r a b))⁻¹ • deriv (sphericalEllipsoidX r a b) t) t :=
      (((contDiff_sphericalEllipsoidX ha har hb hbr).differentiable (by simp) t
        ).hasDerivAt.const_smul (curveLength (sphericalEllipsoidX r a b))⁻¹)
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  simp only [curveLength_def, hderiv, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hL.ne'

/-! ### 2. Quarter-Period `SO(3)` Registration, FFT Recovery, and Direction Reversal -/

/-- Orientation-preserving rotation matrix `((0, 0, 1), (0, 1, 0), (-1, 0, 0))` in `SO(3)`
registering the quarter-period shifted `z`-axis spherical ellipsoid `(r, a, b)` onto the `x`-axis
spherical ellipsoid `(r, b, a)`. -/
@[expose] def ellipsoidAlignRot : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]

/-- Definitional unfolding of `ellipsoidAlignRot`. -/
theorem ellipsoidAlignRot_def :
    ellipsoidAlignRot = Matrix.of ![![(0 : ℝ), 0, 1], ![0, 1, 0], ![-1, 0, 0]] := rfl

/-- `ellipsoidAlignRot` belongs to the special orthogonal group `SO(3)`. -/
theorem ellipsoidAlignRot_mem_specialOrthogonalGroup :
    ellipsoidAlignRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, by simp [ellipsoidAlignRot_def, Matrix.det_fin_three]⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipsoidAlignRot_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Quarter-period (`t₀ = 1 / 4`) `SO(3)` registration identity mapping
`sphericalEllipsoidZ r a b (1 / 4 + t)` identically onto `sphericalEllipsoidX r b a t`. -/
@[grind =]
theorem toEuclideanLin_ellipsoidAlignRot_sphericalEllipsoidZ (r a b t : ℝ) :
    Matrix.toEuclideanLin ellipsoidAlignRot (sphericalEllipsoidZ r a b (1 / 4 + t)) =
      sphericalEllipsoidX r b a t := by
  have hangle : 2 * Real.pi * (1 / 4 + t) = 2 * Real.pi * t + Real.pi / 2 := by ring
  have hrad : r ^ 2 - (a * (-Real.sin (2 * Real.pi * t))) ^ 2 -
      (b * Real.cos (2 * Real.pi * t)) ^ 2 =
      r ^ 2 - (b * Real.cos (2 * Real.pi * t)) ^ 2 -
      (a * Real.sin (2 * Real.pi * t)) ^ 2 := by ring
  rw [sphericalEllipsoidZ_def, sphericalEllipsoidX_def, hangle,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hrad]
  ext i
  fin_cases i <;>
    simp [ellipsoidAlignRot_def, Matrix.toEuclideanLin]

/-- Arc-length equality
`curveLength (sphericalEllipsoidZ r a b) = curveLength (sphericalEllipsoidX r b a)`
induced by quarter-period `SO(3)` congruence and `1`-periodicity. -/
theorem curveLength_sphericalEllipsoidZ_eq_sphericalEllipsoidX_swap (r a b : ℝ) :
    curveLength (sphericalEllipsoidZ r a b) = curveLength (sphericalEllipsoidX r b a) := by
  let g : ℝ → ℝ := fun t ↦ ‖deriv (sphericalEllipsoidZ r a b) t‖
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    have hfun : (fun s ↦ sphericalEllipsoidZ r a b (s + 1)) = sphericalEllipsoidZ r a b :=
      funext (periodic_sphericalEllipsoidZ r a b)
    dsimp only [g]
    rw [← deriv_comp_add_const (sphericalEllipsoidZ r a b) 1 t, hfun]
  have hnorm_eq : ∀ t : ℝ, ‖deriv (sphericalEllipsoidX r b a) t‖ = g (t + 1 / 4) := by
    intro t
    have hfun : sphericalEllipsoidX r b a =
        fun s ↦ Matrix.toEuclideanLin ellipsoidAlignRot
          (sphericalEllipsoidZ r a b (s + 1 / 4)) := by
      funext s
      simpa [add_comm] using (toEuclideanLin_ellipsoidAlignRot_sphericalEllipsoidZ r a b s).symm
    rw [hfun, deriv_toEuclideanLin_orth ellipsoidAlignRot_mem_specialOrthogonalGroup.1,
      norm_toEuclideanLin_orth ellipsoidAlignRot_mem_specialOrthogonalGroup.1,
      deriv_comp_add_const]
  rw [curveLength_def, curveLength_def]
  simp_rw [hnorm_eq]
  rw [intervalIntegral.integral_comp_add_right g (1 / 4), zero_add, add_comm (1 : ℝ) (1 / 4),
    hg_per.intervalIntegral_add_eq (1 / 4) 0, zero_add]

/-- Quarter-period `SO(3)` registration on the unit-length normalized ellipsoids:
`Matrix.toEuclideanLin ellipsoidAlignRot (unitSphericalEllipsoidZ r a b (1 / 4 + t)) =
  unitSphericalEllipsoidX r b a t`. -/
@[grind =]
theorem toEuclideanLin_ellipsoidAlignRot_unitSphericalEllipsoidZ (r a b t : ℝ) :
    Matrix.toEuclideanLin ellipsoidAlignRot (unitSphericalEllipsoidZ r a b (1 / 4 + t)) =
      unitSphericalEllipsoidX r b a t := by
  rw [unitSphericalEllipsoidZ_apply, map_smul,
    toEuclideanLin_ellipsoidAlignRot_sphericalEllipsoidZ,
    curveLength_sphericalEllipsoidZ_eq_sphericalEllipsoidX_swap, unitSphericalEllipsoidX_apply]

/-- Quarter-period `SO(3)` registration on the square-root velocity functions:
`Matrix.toEuclideanLin ellipsoidAlignRot (srvf (unitSphericalEllipsoidZ r a b) (1 / 4 + t)) =
  srvf (unitSphericalEllipsoidX r b a) t`. -/
@[grind =]
theorem toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ (r a b t : ℝ) :
    Matrix.toEuclideanLin ellipsoidAlignRot
      (srvf (unitSphericalEllipsoidZ r a b) (1 / 4 + t)) =
      srvf (unitSphericalEllipsoidX r b a) t := by
  have hfun : unitSphericalEllipsoidX r b a =
      fun s ↦ Matrix.toEuclideanLin ellipsoidAlignRot
        (unitSphericalEllipsoidZ r a b (s + 1 / 4)) := by
    funext s
    simpa [add_comm] using
      (toEuclideanLin_ellipsoidAlignRot_unitSphericalEllipsoidZ r a b s).symm
  have hd : deriv (unitSphericalEllipsoidX r b a) t =
      Matrix.toEuclideanLin ellipsoidAlignRot
        (deriv (unitSphericalEllipsoidZ r a b) (1 / 4 + t)) := by
    rw [hfun, deriv_toEuclideanLin_orth ellipsoidAlignRot_mem_specialOrthogonalGroup.1,
      deriv_comp_add_const, add_comm]
  rw [srvf_apply, srvf_apply, hd,
    srvfVec_orthogonal ellipsoidAlignRot_mem_specialOrthogonalGroup.1]

/-- Exact zero first continuous mismatch energy for `(r, a, b)` vs `(r, b, a)` spherical ellipsoids
at `(t₀ = 1 / 4, R = ellipsoidAlignRot, γ = id)`. -/
theorem mismatchEnergy₁_unitSphericalEllipsoid_quarter_eq_zero (r a b : ℝ) :
    mismatchEnergy₁ (srvf (unitSphericalEllipsoidZ r a b))
      (srvf (unitSphericalEllipsoidX r b a)) (1 / 4) ellipsoidAlignRot id = 0 := by
  rw [mismatchEnergy₁_def]
  simp_rw [id_eq, toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ]
  simp

/-- Exact zero second continuous mismatch energy for `(r, a, b)` vs `(r, b, a)` spherical
ellipsoids at `(t₀ = 1 / 4, R = ellipsoidAlignRot, γ = id)`. -/
theorem mismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero (r a b : ℝ) :
    mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ r a b))
      (srvf (unitSphericalEllipsoidX r b a)) (1 / 4) ellipsoidAlignRot id = 0 := by
  rw [mismatchEnergy₂_def]
  simp_rw [id_eq, toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ]
  simp

/-- Whenever `1 / 4 ∈ K`, the global continuous mismatch infimum over
`K × SO(3) × {γ | IsUnitDiffeo γ}` between `unitSphericalEllipsoidZ r a b` and
`unitSphericalEllipsoidX r b a` equals `0`. -/
theorem sInf_mismatchEnergy₂_unitSphericalEllipsoid_eq_zero (r a b : ℝ)
    {K : Set ℝ} (hK : (1 / 4 : ℝ) ∈ K) :
    let S : Set (ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ)) :=
      K ×ˢ (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    sInf ((fun p ↦ mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ r a b))
      (srvf (unitSphericalEllipsoidX r b a)) p.1 p.2.1 p.2.2) '' S) = 0 := by
  intro S
  have hmem : ((1 / 4 : ℝ), ellipsoidAlignRot, (id : ℝ → ℝ)) ∈ S :=
    ⟨hK, ellipsoidAlignRot_mem_specialOrthogonalGroup, isUnitDiffeo_id⟩
  have himg : (0 : ℝ) ∈ (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ) ↦
      mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ r a b))
        (srvf (unitSphericalEllipsoidX r b a)) p.1 p.2.1 p.2.2) '' S :=
    ⟨((1 / 4 : ℝ), ellipsoidAlignRot, (id : ℝ → ℝ)), hmem,
      mismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero r a b⟩
  have hbdd : ∀ y ∈ (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ) ↦
      mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ r a b))
        (srvf (unitSphericalEllipsoidX r b a)) p.1 p.2.1 p.2.2) '' S, 0 ≤ y := by
    rintro _ ⟨⟨t₀, R, γ⟩, -, rfl⟩
    exact mismatchEnergy₂_nonneg _ _ t₀ R γ
  exact le_antisymm (csInf_le ⟨0, hbdd⟩ himg) (le_csInf ⟨0, himg⟩ hbdd)

/-- Specialization to the benchmark spherical ellipsoids `(r, a, b) = (2, 13 / 10, 1)` and
`(2, 1, 13 / 10)`: `mismatchEnergy₁` vanishes at `(1 / 4, ellipsoidAlignRot, id)`. -/
theorem mismatchEnergy₁_benchmarkEllipsoid_quarter_eq_zero :
    mismatchEnergy₁ (srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (srvf (unitSphericalEllipsoidX 2 1 (13 / 10))) (1 / 4) ellipsoidAlignRot id = 0 :=
  mismatchEnergy₁_unitSphericalEllipsoid_quarter_eq_zero 2 (13 / 10) 1

/-- Specialization to the benchmark spherical ellipsoids `(r, a, b) = (2, 13 / 10, 1)` and
`(2, 1, 13 / 10)`: `mismatchEnergy₂` vanishes at `(1 / 4, ellipsoidAlignRot, id)`. -/
theorem mismatchEnergy₂_benchmarkEllipsoid_quarter_eq_zero :
    mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (srvf (unitSphericalEllipsoidX 2 1 (13 / 10))) (1 / 4) ellipsoidAlignRot id = 0 :=
  mismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero 2 (13 / 10) 1

/-- Specialization to the benchmark spherical ellipsoids `(2, 13 / 10, 1)` and `(2, 1, 13 / 10)`:
whenever `1 / 4 ∈ K`, the global `mismatchEnergy₂` infimum equals `0`. -/
theorem sInf_mismatchEnergy₂_benchmarkEllipsoid_eq_zero {K : Set ℝ} (hK : (1 / 4 : ℝ) ∈ K) :
    let S : Set (ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ)) :=
      K ×ˢ (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    sInf ((fun p ↦ mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (srvf (unitSphericalEllipsoidX 2 1 (13 / 10))) p.1 p.2.1 p.2.2) '' S) = 0 :=
  sInf_mismatchEnergy₂_unitSphericalEllipsoid_eq_zero 2 (13 / 10) 1 hK

private lemma norm_sq_srvf_unitSphericalEllipsoidZ_zero {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    ‖srvf (unitSphericalEllipsoidZ r a b) 0‖ ^ 2 =
      (curveLength (sphericalEllipsoidZ r a b))⁻¹ * (2 * Real.pi * b) := by
  have hL := curveLength_sphericalEllipsoidZ_pos ha har hb hbr
  have hd0 : deriv (sphericalEllipsoidZ r a b) 0 = WithLp.toLp 2 ![0, 2 * Real.pi * b, 0] := by
    rw [(hasDerivAt_sphericalEllipsoidZ ha har hb hbr 0).deriv]
    ext i
    fin_cases i <;> simp
  have hd_unit : deriv (unitSphericalEllipsoidZ r a b) 0 =
      (curveLength (sphericalEllipsoidZ r a b))⁻¹ • deriv (sphericalEllipsoidZ r a b) 0 := by
    have hd : HasDerivAt (unitSphericalEllipsoidZ r a b)
        ((curveLength (sphericalEllipsoidZ r a b))⁻¹ • deriv (sphericalEllipsoidZ r a b) 0) 0 :=
      (((contDiff_sphericalEllipsoidZ ha har hb hbr).differentiable (by simp) 0
        ).hasDerivAt.const_smul (curveLength (sphericalEllipsoidZ r a b))⁻¹)
    exact hd.deriv
  rw [srvf_apply, norm_srvfVec_sq, hd_unit, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL), hd0]
  congr 1
  refine norm_vec3_of_sq (mul_pos (mul_pos two_pos Real.pi_pos) hb).le ?_
  ring

private lemma norm_sq_srvf_unitSphericalEllipsoidX_zero {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) :
    ‖srvf (unitSphericalEllipsoidX r b a) 0‖ ^ 2 =
      (curveLength (sphericalEllipsoidZ r a b))⁻¹ * (2 * Real.pi * a) := by
  have hcurve : unitSphericalEllipsoidX r b a =
      fun s ↦ Matrix.toEuclideanLin helixCyclicRot (unitSphericalEllipsoidZ r b a s) := by
    funext s
    rw [unitSphericalEllipsoidX_apply, unitSphericalEllipsoidZ_apply, map_smul,
      toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ, curveLength_sphericalEllipsoidX_eq]
  have hlen_swap : curveLength (sphericalEllipsoidZ r b a) =
      curveLength (sphericalEllipsoidZ r a b) := by
    rw [curveLength_sphericalEllipsoidZ_eq_sphericalEllipsoidX_swap r b a,
      curveLength_sphericalEllipsoidX_eq]
  have hsrvf : srvf (unitSphericalEllipsoidX r b a) 0 =
      Matrix.toEuclideanLin helixCyclicRot (srvf (unitSphericalEllipsoidZ r b a) 0) := by
    rw [hcurve, srvf_comp_orthogonal helixCyclicRot_mem_specialOrthogonalGroup.1]
  rw [hsrvf, norm_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_sq_srvf_unitSphericalEllipsoidZ_zero hb hbr ha har, hlen_swap]

/-- **Necessity of Starting-Point Shift (`t₀ ≠ 0`) for Closed Spherical Ellipsoids**: whenever
`0 < a < r`, `0 < b < r`, and `a ≠ b`, at `t₀ = 0` and `γ = id`, every rotation `R ∈ SO(3)` yields
strictly positive `mismatchEnergy₂` between `unitSphericalEllipsoidZ r a b` and
`unitSphericalEllipsoidX r b a`. -/
theorem mismatchEnergy₂_unitSphericalEllipsoid_zero_id_pos_of_ne {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (hab : a ≠ b)
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 < mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ r a b))
      (srvf (unitSphericalEllipsoidX r b a)) 0 R id := by
  let q₁ := srvf (unitSphericalEllipsoidZ r a b)
  let q₂ := srvf (unitSphericalEllipsoidX r b a)
  have hq₁_cont : Continuous q₁ :=
    continuous_srvfVec.comp
      ((contDiff_unitSphericalEllipsoidZ ha har hb hbr).continuous_deriv (by simp))
  have hq₂_cont : Continuous q₂ :=
    continuous_srvfVec.comp
      ((contDiff_unitSphericalEllipsoidX hb hbr ha har).continuous_deriv (by simp))
  let g : ℝ → ℝ := fun t ↦ ‖Matrix.toEuclideanLin R (q₁ t) - q₂ t‖ ^ 2
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((((orthEuclideanCLE hR.1).continuous.comp hq₁_cont).sub hq₂_cont).norm.pow 2).continuousOn
  have heq : mismatchEnergy₂ q₁ q₂ 0 R id = ∫ t in (0 : ℝ)..1, g t := by
    simp [mismatchEnergy₂_def, g]
  rw [heq]
  have hg0 : 0 < g 0 := by
    dsimp only [g]
    rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]
    intro h0
    have hsq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) h0
    rw [norm_toEuclideanLin_orth hR.1,
      norm_sq_srvf_unitSphericalEllipsoidZ_zero ha har hb hbr,
      norm_sq_srvf_unitSphericalEllipsoidX_zero ha har hb hbr] at hsq
    have hL_ne : (curveLength (sphericalEllipsoidZ r a b))⁻¹ ≠ 0 :=
      inv_ne_zero (curveLength_sphericalEllipsoidZ_pos ha har hb hbr).ne'
    have hpi_ne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    exact hab (mul_left_cancel₀ hpi_ne (mul_left_cancel₀ hL_ne hsq)).symm
  exact integral_pos_of_continuousOn_Icc hg_cont (fun _ _ ↦ sq_nonneg _)
    ⟨le_rfl, zero_le_one⟩ hg0

/-- Specialization to the benchmark spherical ellipsoids `(2, 13 / 10, 1)` vs `(2, 1, 13 / 10)`:
at unshifted starting point `t₀ = 0` and `γ = id`, `0 < mismatchEnergy₂` for every `R ∈ SO(3)`. -/
theorem mismatchEnergy₂_benchmarkEllipsoid_zero_id_pos
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 < mismatchEnergy₂ (srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (srvf (unitSphericalEllipsoidX 2 1 (13 / 10))) 0 R id :=
  mismatchEnergy₂_unitSphericalEllipsoid_zero_id_pos_of_ne
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR

/-- Exact zero discrete mismatch energy `discrMismatchEnergy₂` on any partition
`P : UnitPartition N` for `(r, a, b)` vs cubic-spline interpolated `(r, b, a)` spherical ellipsoids
at `(t₀ = 1 / 4, R = ellipsoidAlignRot, γ = P.pts)`. -/
theorem discrMismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero {N : ℕ}
    (P : UnitPartition N) (r a b : ℝ) :
    discrMismatchEnergy₂ P (srvf (unitSphericalEllipsoidZ r a b))
      (cubicSplineInterp P (fun l ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts l)))
      (1 / 4) ellipsoidAlignRot P.pts = 0 := by
  rw [discrMismatchEnergy₂_def]
  simp_rw [toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ]
  simp

/-- On any partition `P : UnitPartition N` and valid grid set `R` containing the diagonal
(`1 ≤ ω`), the dynamic-programming optimizer `optDiffeom` recovers `P.pts` for the quarter-period
`ellipsoidAlignRot`-registered spherical ellipsoid pair. -/
theorem optDiffeom_unitSphericalEllipsoid_quarter_eq_pts {N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin N, (m, m) ∈ R)
    (r a b : ℝ) (m : Fin N) :
    optDiffeom P P R ω
      (fun l ↦ Matrix.toEuclideanLin ellipsoidAlignRot
        (srvf (unitSphericalEllipsoidZ r a b) (1 / 4 + P.pts l)))
      (cubicSplineInterp P (fun l ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts l))) m =
      P.pts m := by
  refine optDiffeom_diag_self P R hω hR hdiag (fun l ↦ ?_) m
  rw [toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ, cubicSplineInterp_pts]

/-- On any partition `P : UnitPartition N` and valid grid set `R` containing the diagonal
(`1 ≤ ω`), `optDiffeom` achieves exact `0` `discrMismatchEnergy₂` at
`(t₀ = 1 / 4, R = ellipsoidAlignRot)`. -/
theorem discrMismatchEnergy₂_optDiffeom_unitSphericalEllipsoid_quarter_eq_zero {N : ℕ}
    (P : UnitPartition N) (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin N, (m, m) ∈ R) (r a b : ℝ) :
    let q₂Interp := cubicSplineInterp P (fun l ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts l))
    let γOpt := optDiffeom P P R ω
      (fun l ↦ Matrix.toEuclideanLin ellipsoidAlignRot
        (srvf (unitSphericalEllipsoidZ r a b) (1 / 4 + P.pts l))) q₂Interp
    discrMismatchEnergy₂ P (srvf (unitSphericalEllipsoidZ r a b)) q₂Interp
      (1 / 4) ellipsoidAlignRot γOpt = 0 := by
  intro q₂Interp γOpt
  have hγ : γOpt = P.pts :=
    funext (optDiffeom_unitSphericalEllipsoid_quarter_eq_pts P R hω hR hdiag r a b)
  rw [hγ]
  exact discrMismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero P r a b

/-- On any uniform `(4(k + 1) + 1)`-node partition (`4(k + 1)` panels, so `t_{k+1} = 1 / 4`),
the closed-curve shifted rotational energy `discrShiftedRotEnergy` between the sampled SRVFs of
`unitSphericalEllipsoidX r b a` and `unitSphericalEllipsoidZ r a b` vanishes at shift `m = k + 1`
and rotation `ellipsoidAlignRot`. -/
theorem discrShiftedRotEnergy_unitSphericalEllipsoid_quarter_eq_zero (k : ℕ) (r a b : ℝ) :
    let P := uniformUnitPartition (N := 4 * (k + 1) + 1) (by omega)
    let qX : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts j)
    let qZ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ srvf (unitSphericalEllipsoidZ r a b) (P.pts j)
    discrShiftedRotEnergy qX qZ ⟨k + 1, by omega⟩ ellipsoidAlignRot = 0 := by
  intro P qX qZ
  rw [discrShiftedRotEnergy_def]
  suffices hsum : (∑ l : Fin (4 * (k + 1)),
      ‖qX ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
        Matrix.toEuclideanLin ellipsoidAlignRot
          (shiftedClosedNodes qZ ⟨k + 1, by omega⟩ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hshift := shiftedClosedNodes_eq_periodic_sample (L := 4 * (k + 1)) (by omega)
    (periodic_srvf_unitSphericalEllipsoidZ r a b) (fun _ ↦ rfl : ∀ j, qZ j = _)
    ⟨k + 1, by omega⟩ ⟨l.1, Nat.lt_succ_of_lt l.2⟩
  have hpt : P.pts ⟨k + 1, by omega⟩ = 1 / 4 := by
    simp only [P, uniformUnitPartition_pts, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  rw [hshift, hpt, toEuclideanLin_ellipsoidAlignRot_srvf_unitSphericalEllipsoidZ, sub_self,
    norm_zero, sq, mul_zero]

/-- **Exact FFT Alignment (`kabschUmeyamaFFT`, `itop = 1`) of Spherical Ellipsoids**: on any
uniform `(4(k + 1) + 1)`-node partition, the leading shift-rotation pair returned by
`kabschUmeyamaFFT Finset.univ 1` on the sampled SRVFs of `unitSphericalEllipsoidX r b a` and
`unitSphericalEllipsoidZ r a b` lies in `SO(3)` and achieves exact `0` `discrShiftedRotEnergy`. -/
theorem kabschUmeyamaFFT_unitSphericalEllipsoid_eq_zero (k : ℕ) (r a b : ℝ) :
    let P := uniformUnitPartition (N := 4 * (k + 1) + 1) (by omega)
    let qX : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ srvf (unitSphericalEllipsoidX r b a) (P.pts j)
    let qZ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ srvf (unitSphericalEllipsoidZ r a b) (P.pts j)
    let hK : (Finset.univ : Finset (Fin (4 * (k + 1)))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hne := kabschUmeyamaFFT_ne_nil hK (le_rfl : 1 ≤ 1) qX qZ
    let top := (kabschUmeyamaFFT Finset.univ 1 qX qZ).head hne
    top.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      discrShiftedRotEnergy qX qZ top.1 top.2 = 0 := by
  intro P qX qZ hK hne top
  have hqX_closed :
      qX ⟨4 * (k + 1), Nat.lt_succ_self _⟩ = qX ⟨0, Nat.zero_lt_succ _⟩ := by
    change srvf (unitSphericalEllipsoidX r b a) (P.pts ⟨4 * (k + 1), _⟩) =
      srvf (unitSphericalEllipsoidX r b a) (P.pts ⟨0, _⟩)
    have hpL : P.pts ⟨4 * (k + 1), Nat.lt_succ_self _⟩ = 1 := P.pts_last
    have hp0 : P.pts ⟨0, Nat.zero_lt_succ _⟩ = 0 := P.pts_zero
    rw [hpL, hp0]
    simpa using periodic_srvf_unitSphericalEllipsoidX r b a 0
  obtain ⟨-, hso3, hmin⟩ :=
    kabschUmeyamaFFT_head_minimizes_discrShiftedRotEnergy hK (le_rfl : 1 ≤ 1) hqX_closed qZ
  refine ⟨hso3, le_antisymm ?_ (discrShiftedRotEnergy_nonneg qX qZ top.1 top.2)⟩
  exact (hmin ⟨k + 1, by omega⟩ (Finset.mem_univ _) ellipsoidAlignRot
    ellipsoidAlignRot_mem_specialOrthogonalGroup).trans_eq
    (discrShiftedRotEnergy_unitSphericalEllipsoid_quarter_eq_zero k r a b)

/-- Specialization of `kabschUmeyamaFFT_unitSphericalEllipsoid_eq_zero` to the benchmark spherical
ellipsoids `(2, 13 / 10, 1)` and `(2, 1, 13 / 10)` with `itop = 1`. -/
theorem kabschUmeyamaFFT_benchmarkEllipsoid_eq_zero (k : ℕ) :
    let P := uniformUnitPartition (N := 4 * (k + 1) + 1) (by omega)
    let qX : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j)
    let qZ : Fin (4 * (k + 1) + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun j ↦ srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1) (P.pts j)
    let hK : (Finset.univ : Finset (Fin (4 * (k + 1)))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hne := kabschUmeyamaFFT_ne_nil hK (le_rfl : 1 ≤ 1) qX qZ
    let top := (kabschUmeyamaFFT Finset.univ 1 qX qZ).head hne
    top.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      discrShiftedRotEnergy qX qZ top.1 top.2 = 0 :=
  kabschUmeyamaFFT_unitSphericalEllipsoid_eq_zero k 2 (13 / 10) 1

/-- Specialization of `kabschUmeyamaFFT_benchmarkEllipsoid_eq_zero` to `k = 249` corresponding to
the `N = 1001 = max 1001 901` (`1000`-panel) common uniform partition of `[0, 1]` with
`itop = 1`. -/
theorem kabschUmeyamaFFT_benchmarkEllipsoid_1001_eq_zero :
    max 1001 901 = 1001 ∧ 4 * (249 + 1) + 1 = 1001 ∧
    (let P := uniformUnitPartition (N := max 1001 901) (by omega)
     let qX : Fin (max 1001 901) → EuclideanSpace ℝ (Fin 3) :=
       fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j)
     let qZ : Fin (max 1001 901) → EuclideanSpace ℝ (Fin 3) :=
       fun j ↦ srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1) (P.pts j)
     let hK : (Finset.univ : Finset (Fin 1000)).Nonempty :=
       ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
     let hne := kabschUmeyamaFFT_ne_nil hK (le_rfl : 1 ≤ 1) qX qZ
     let top := (kabschUmeyamaFFT Finset.univ 1 qX qZ).head hne
     top.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
       discrShiftedRotEnergy qX qZ top.1 top.2 = 0) :=
  ⟨by omega, by omega, kabschUmeyamaFFT_benchmarkEllipsoid_eq_zero 249⟩

/-- Specialization of `kabschUmeyamaFFT_benchmarkEllipsoid_eq_zero` to `k = 11499` corresponding to
the `N = 46001 = max 46001 45001` (`46000`-panel) common uniform partition of `[0, 1]` with
`itop = 1`. -/
theorem kabschUmeyamaFFT_benchmarkEllipsoid_46001_eq_zero :
    max 46001 45001 = 46001 ∧ 4 * (11499 + 1) + 1 = 46001 ∧
    (let P := uniformUnitPartition (N := max 46001 45001) (by omega)
     let qX : Fin (max 46001 45001) → EuclideanSpace ℝ (Fin 3) :=
       fun j ↦ srvf (unitSphericalEllipsoidX 2 1 (13 / 10)) (P.pts j)
     let qZ : Fin (max 46001 45001) → EuclideanSpace ℝ (Fin 3) :=
       fun j ↦ srvf (unitSphericalEllipsoidZ 2 (13 / 10) 1) (P.pts j)
     let hK : (Finset.univ : Finset (Fin 46000)).Nonempty :=
       ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
     let hne := kabschUmeyamaFFT_ne_nil hK (le_rfl : 1 ≤ 1) qX qZ
     let top := (kabschUmeyamaFFT Finset.univ 1 qX qZ).head hne
     top.2 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
       discrShiftedRotEnergy qX qZ top.1 top.2 = 0) :=
  ⟨by omega, by omega, kabschUmeyamaFFT_benchmarkEllipsoid_eq_zero 11499⟩

private def ellipsoidRevReflect : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]]

private lemma ellipsoidRevReflect_orth_and_det :
    ellipsoidRevReflect ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ ellipsoidRevReflect.det = -1 := by
  refine ⟨?_, by simp [ellipsoidRevReflect, Matrix.det_fin_three]⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipsoidRevReflect, Matrix.mul_apply, Fin.sum_univ_three]

private lemma reverseCurve_unitSphericalEllipsoidZ_quarter_eq (r a b t : ℝ) :
    reverseCurve (unitSphericalEllipsoidZ r a b) (1 / 4 + t) =
      Matrix.toEuclideanLin ellipsoidRevReflect (unitSphericalEllipsoidX r b a t) := by
  have hraw : sphericalEllipsoidZ r a b (1 - (1 / 4 + t)) =
      Matrix.toEuclideanLin ellipsoidRevReflect (sphericalEllipsoidX r b a t) := by
    have hangle : 2 * Real.pi * (1 - (1 / 4 + t)) =
        (Real.pi - 2 * Real.pi * t) + Real.pi / 2 := by ring
    have hc : Real.cos ((Real.pi - 2 * Real.pi * t) + Real.pi / 2) =
        -Real.sin (2 * Real.pi * t) := by
      rw [Real.cos_add_pi_div_two, Real.sin_pi_sub]
    have hs : Real.sin ((Real.pi - 2 * Real.pi * t) + Real.pi / 2) =
        -Real.cos (2 * Real.pi * t) := by
      rw [Real.sin_add_pi_div_two, Real.cos_pi_sub]
    have hrad : r ^ 2 - (a * (-Real.sin (2 * Real.pi * t))) ^ 2 -
        (b * (-Real.cos (2 * Real.pi * t))) ^ 2 =
        r ^ 2 - (b * Real.cos (2 * Real.pi * t)) ^ 2 -
        (a * Real.sin (2 * Real.pi * t)) ^ 2 := by ring
    rw [sphericalEllipsoidZ_def, sphericalEllipsoidX_def, hangle, hc, hs, hrad]
    ext i
    fin_cases i <;>
      simp [ellipsoidRevReflect, Matrix.toEuclideanLin]
  rw [reverseCurve_apply, unitSphericalEllipsoidZ_apply, hraw,
    curveLength_sphericalEllipsoidZ_eq_sphericalEllipsoidX_swap, ← map_smul,
    ← unitSphericalEllipsoidX_apply]

/-- **Strict Positivity of Reversed Spherical-Ellipsoid `SO(3)` Energy at `(t₀ = 1/4, γ = id)`**:
for `0 < a < r`, `0 < b < r` with `a ≠ b`, reversing the direction of
`unitSphericalEllipsoidZ r a b` flips its 3D orientation (realized only by an improper orthogonal
matrix of determinant `-1`), so every proper rotation `R ∈ SO(3)` yields strictly positive
`mismatchEnergy₂` at `(1 / 4, R, id)`. -/
theorem mismatchEnergy₂_reverseCurve_unitSphericalEllipsoid_quarter_id_pos_of_ne {r a b : ℝ}
    (ha : 0 < a) (har : a < r) (hb : 0 < b) (hbr : b < r) (hab : a ≠ b)
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 < mismatchEnergy₂ (srvf (reverseCurve (unitSphericalEllipsoidZ r a b)))
      (srvf (unitSphericalEllipsoidX r b a)) (1 / 4) R id := by
  let q₁ := srvf (reverseCurve (unitSphericalEllipsoidZ r a b))
  let q₂ := srvf (unitSphericalEllipsoidX r b a)
  have hsrvf_eq : ∀ t : ℝ, q₁ (1 / 4 + t) = Matrix.toEuclideanLin ellipsoidRevReflect (q₂ t) := by
    intro t
    have hfun : (fun s ↦ reverseCurve (unitSphericalEllipsoidZ r a b) (s + 1 / 4)) =
        fun s ↦ Matrix.toEuclideanLin ellipsoidRevReflect (unitSphericalEllipsoidX r b a s) := by
      funext s
      simpa [add_comm] using reverseCurve_unitSphericalEllipsoidZ_quarter_eq r a b s
    have hd : deriv (reverseCurve (unitSphericalEllipsoidZ r a b)) (1 / 4 + t) =
        Matrix.toEuclideanLin ellipsoidRevReflect (deriv (unitSphericalEllipsoidX r b a) t) := by
      rw [add_comm, ← deriv_comp_add_const, hfun,
        deriv_toEuclideanLin_orth ellipsoidRevReflect_orth_and_det.1]
    dsimp only [q₁, q₂]
    rw [srvf_apply, srvf_apply, hd, srvfVec_orthogonal ellipsoidRevReflect_orth_and_det.1]
  have hq₂_cont : Continuous q₂ :=
    continuous_srvfVec.comp
      ((contDiff_unitSphericalEllipsoidX hb hbr ha har).continuous_deriv (by simp))
  let M : Matrix (Fin 3) (Fin 3) ℝ := R * ellipsoidRevReflect
  let g : ℝ → ℝ := fun t ↦ ‖Matrix.toEuclideanLin M (q₂ t) - q₂ t‖ ^ 2
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hR.1 ellipsoidRevReflect_orth_and_det.1
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((((orthEuclideanCLE hM_orth).continuous.comp hq₂_cont).sub hq₂_cont).norm.pow 2).continuousOn
  have heq : mismatchEnergy₂ q₁ q₂ (1 / 4) R id = ∫ t in (0 : ℝ)..1, g t := by
    rw [mismatchEnergy₂_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hmul : Matrix.toEuclideanLin R (Matrix.toEuclideanLin ellipsoidRevReflect (q₂ t)) =
        Matrix.toEuclideanLin M (q₂ t) := by
      ext i
      change (R *ᵥ (ellipsoidRevReflect *ᵥ (q₂ t).ofLp)) i = (M *ᵥ (q₂ t).ofLp) i
      rw [Matrix.mulVec_mulVec]
    dsimp only [g, id]
    rw [hsrvf_eq t, hmul]
    simp
  rw [heq]
  by_contra hnotpos
  have hall_zero : ∀ t ∈ Icc (0 : ℝ) 1, g t = 0 := by
    intro t ht
    by_contra hne
    exact hnotpos (integral_pos_of_continuousOn_Icc hg_cont (fun _ _ ↦ sq_nonneg _) ht
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)))
  have hfix_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      Matrix.toEuclideanLin M (deriv (sphericalEllipsoidX r b a) t) =
        deriv (sphericalEllipsoidX r b a) t := by
    intro t ht
    have hq_fix : Matrix.toEuclideanLin M (q₂ t) = q₂ t :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero t ht)))
    have hinv := congrArg srvfVecInv hq_fix
    have hcomm : srvfVecInv (Matrix.toEuclideanLin M (q₂ t)) =
        Matrix.toEuclideanLin M (srvfVecInv (q₂ t)) := by
      simp [srvfVecInv_def, norm_toEuclideanLin_orth hM_orth]
    rw [hcomm] at hinv
    dsimp only [q₂] at hinv
    rw [srvf_apply, srvfVecInv_srvfVec] at hinv
    have hd_unit : deriv (unitSphericalEllipsoidX r b a) t =
        (curveLength (sphericalEllipsoidX r b a))⁻¹ • deriv (sphericalEllipsoidX r b a) t := by
      have hd : HasDerivAt (unitSphericalEllipsoidX r b a)
          ((curveLength (sphericalEllipsoidX r b a))⁻¹ • deriv (sphericalEllipsoidX r b a) t) t :=
        (((contDiff_sphericalEllipsoidX hb hbr ha har).differentiable (by simp) t
          ).hasDerivAt.const_smul (curveLength (sphericalEllipsoidX r b a))⁻¹)
      exact hd.deriv
    rw [hd_unit, map_smul] at hinv
    have hL_ne : (curveLength (sphericalEllipsoidX r b a))⁻¹ ≠ 0 :=
      inv_ne_zero (curveLength_sphericalEllipsoidX_pos hb hbr ha har).ne'
    exact smul_right_injective _ hL_ne hinv
  have hdX : ∀ t : ℝ, deriv (sphericalEllipsoidX r b a) t =
      Matrix.toEuclideanLin helixCyclicRot (deriv (sphericalEllipsoidZ r b a) t) := fun t ↦ by
    have hfun : sphericalEllipsoidX r b a =
        fun s ↦ Matrix.toEuclideanLin helixCyclicRot (sphericalEllipsoidZ r b a s) :=
      funext fun s ↦ (toEuclideanLin_helixCyclicRot_sphericalEllipsoidZ r b a s).symm
    rw [hfun, deriv_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1]
  have hpi_ne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hfe2 : Matrix.toEuclideanLin M (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![0, 0, 1] := by
    have ht0 := hfix_deriv 0 ⟨le_rfl, zero_le_one⟩
    have hv0 : deriv (sphericalEllipsoidX r b a) 0 =
        (2 * Real.pi * a) • WithLp.toLp 2 ![0, 0, 1] := by
      rw [hdX 0, (hasDerivAt_sphericalEllipsoidZ hb hbr ha har 0).deriv]
      ext i; fin_cases i <;>
        simp [helixCyclicRot_def, Matrix.toEuclideanLin]
    rw [hv0, map_smul] at ht0
    exact smul_right_injective _ (mul_ne_zero hpi_ne ha.ne') ht0
  have hfe1 : Matrix.toEuclideanLin M (WithLp.toLp 2 ![0, 1, 0]) = WithLp.toLp 2 ![0, 1, 0] := by
    have ht14 := hfix_deriv (1 / 4) ⟨by norm_num, by norm_num⟩
    have hv14 : deriv (sphericalEllipsoidX r b a) (1 / 4) =
        (-2 * Real.pi * b) • WithLp.toLp 2 ![0, 1, 0] := by
      have hangle : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [hdX (1 / 4), (hasDerivAt_sphericalEllipsoidZ hb hbr ha har (1 / 4)).deriv, hangle,
        Real.sin_pi_div_two, Real.cos_pi_div_two]
      ext i; fin_cases i <;>
        simp [helixCyclicRot_def, Matrix.toEuclideanLin]
    rw [hv14, map_smul] at ht14
    exact smul_right_injective _ (mul_ne_zero (by linarith [Real.pi_pos]) hb.ne') ht14
  have hfe0 : Matrix.toEuclideanLin M (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![1, 0, 0] := by
    have ht18 := hfix_deriv (1 / 8) ⟨by norm_num, by norm_num⟩
    let w := deriv (sphericalEllipsoidX r b a) (1 / 8)
    have hw_decomp : w = w 0 • WithLp.toLp 2 ![1, 0, 0] +
        w 1 • WithLp.toLp 2 ![0, 1, 0] + w 2 • WithLp.toLp 2 ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    have hw_fix : Matrix.toEuclideanLin M w = w := ht18
    rw [hw_decomp, map_add, map_add, map_smul, map_smul, map_smul, hfe1, hfe2] at hw_fix
    have hc0_eq : w 0 • Matrix.toEuclideanLin M (WithLp.toLp 2 ![1, 0, 0]) =
        w 0 • WithLp.toLp 2 ![1, 0, 0] := by
      have hsub := congrArg (fun v ↦ v - (w 1 • WithLp.toLp 2 ![0, 1, 0] +
        w 2 • WithLp.toLp 2 ![0, 0, 1])) hw_fix
      dsimp only at hsub
      calc w 0 • Matrix.toEuclideanLin M (WithLp.toLp 2 ![1, 0, 0])
          = (w 0 • Matrix.toEuclideanLin M (WithLp.toLp 2 ![1, 0, 0]) +
              w 1 • WithLp.toLp 2 ![0, 1, 0] + w 2 • WithLp.toLp 2 ![0, 0, 1]) -
              (w 1 • WithLp.toLp 2 ![0, 1, 0] + w 2 • WithLp.toLp 2 ![0, 0, 1]) := by abel
        _ = (w 0 • WithLp.toLp 2 ![1, 0, 0] +
              w 1 • WithLp.toLp 2 ![0, 1, 0] + w 2 • WithLp.toLp 2 ![0, 0, 1]) -
              (w 1 • WithLp.toLp 2 ![0, 1, 0] + w 2 • WithLp.toLp 2 ![0, 0, 1]) := hsub
        _ = w 0 • WithLp.toLp 2 ![1, 0, 0] := by abel
    have hw0_ne : w 0 ≠ 0 := by
      have hangle : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
      have hw0_val : w 0 = 2 * Real.pi * (b ^ 2 - a ^ 2) * Real.sin (Real.pi / 4) *
          Real.cos (Real.pi / 4) /
          Real.sqrt (r ^ 2 - (b * Real.cos (Real.pi / 4)) ^ 2 -
            (a * Real.sin (Real.pi / 4)) ^ 2) := by
        dsimp only [w]
        rw [hdX (1 / 8), (hasDerivAt_sphericalEllipsoidZ hb hbr ha har (1 / 8)).deriv, hangle]
        simp [helixCyclicRot_def, Matrix.toEuclideanLin]
      rw [hw0_val]
      have hba_ne : b ^ 2 - a ^ 2 ≠ 0 := by
        intro hsq
        exact hab ((sq_eq_sq₀ hb.le ha.le).mp (sub_eq_zero.mp hsq)).symm
      have hs_ne : Real.sin (Real.pi / 4) ≠ 0 := by
        rw [Real.sin_pi_div_four]
        exact div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero
      have hc_ne : Real.cos (Real.pi / 4) ≠ 0 := by
        rw [Real.cos_pi_div_four]
        exact div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero
      have hz_ne : Real.sqrt (r ^ 2 - (b * Real.cos (Real.pi / 4)) ^ 2 -
          (a * Real.sin (Real.pi / 4)) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr
          (sphericalEllipsoid_radicand_pos hb hbr ha har (Real.pi / 4))).ne'
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hpi_ne hba_ne) hs_ne) hc_ne) hz_ne
    exact smul_right_injective _ hw0_ne hc0_eq
  have hM_eq_one : M = 1 := by
    ext i j
    fin_cases j
    · have hi : (M *ᵥ ![1, 0, 0]) i = (![1, 0, 0] : Fin 3 → ℝ) i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hfe0
      have he : (![1, 0, 0] : Fin 3 → ℝ) = Pi.single 0 1 := by ext k; fin_cases k <;> rfl
      rw [he, Matrix.mulVec_single_one] at hi
      fin_cases i <;> simpa [Matrix.col_apply] using hi
    · have hi : (M *ᵥ ![0, 1, 0]) i = (![0, 1, 0] : Fin 3 → ℝ) i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hfe1
      have he : (![0, 1, 0] : Fin 3 → ℝ) = Pi.single 1 1 := by ext k; fin_cases k <;> rfl
      rw [he, Matrix.mulVec_single_one] at hi
      fin_cases i <;> simpa [Matrix.col_apply] using hi
    · have hi : (M *ᵥ ![0, 0, 1]) i = (![0, 0, 1] : Fin 3 → ℝ) i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hfe2
      have he : (![0, 0, 1] : Fin 3 → ℝ) = Pi.single 2 1 := by ext k; fin_cases k <;> rfl
      rw [he, Matrix.mulVec_single_one] at hi
      fin_cases i <;> simpa [Matrix.col_apply] using hi
  have hR_det : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have hdet : (R * ellipsoidRevReflect).det = (1 : Matrix (Fin 3) (Fin 3) ℝ).det :=
    congrArg Matrix.det hM_eq_one
  rw [Matrix.det_mul, hR_det, ellipsoidRevReflect_orth_and_det.2, Matrix.det_one] at hdet
  norm_num at hdet

/-- Specialization to the benchmark spherical ellipsoids `(2, 13 / 10, 1)` vs `(2, 1, 13 / 10)`:
reversing the first ellipsoid yields strictly positive `mismatchEnergy₂` at `(1 / 4, R, id)` for
every `R ∈ SO(3)`. -/
theorem mismatchEnergy₂_reverseCurve_benchmarkEllipsoid_quarter_id_pos
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 < mismatchEnergy₂ (srvf (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1)))
      (srvf (unitSphericalEllipsoidX 2 1 (13 / 10))) (1 / 4) R id :=
  mismatchEnergy₂_reverseCurve_unitSphericalEllipsoid_quarter_id_pos_of_ne
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR

/-- **Direction Reversal Recovery for Spherical Ellipsoids**: whenever `1 / 4 ∈ K`, the unoriented
mismatch infimum `unorientedMismatchInf₂` of the direction-reversed ellipsoid
`reverseCurve (unitSphericalEllipsoidZ r a b)` against `unitSphericalEllipsoidX r b a` equals
`0`. -/
theorem unorientedMismatchInf₂_reverseCurve_unitSphericalEllipsoid_eq_zero (r a b : ℝ)
    {K : Set ℝ} (hK : (1 / 4 : ℝ) ∈ K) :
    unorientedMismatchInf₂ (reverseCurve (unitSphericalEllipsoidZ r a b))
      (unitSphericalEllipsoidX r b a) K = 0 := by
  rw [unorientedMismatchInf₂_reverseCurve_left]
  refine le_antisymm ?_ (unorientedMismatchInf₂_nonneg _ _ ⟨1 / 4, hK⟩)
  exact (unorientedMismatchInf₂_le_mismatchEnergy₂_forward _ _ hK
    ellipsoidAlignRot_mem_specialOrthogonalGroup isUnitDiffeo_id).trans_eq
    (mismatchEnergy₂_unitSphericalEllipsoid_quarter_eq_zero r a b)

/-- Specialization to the benchmark spherical ellipsoids `(2, 13 / 10, 1)` and `(2, 1, 13 / 10)`:
`unorientedMismatchInf₂ (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1))
  (unitSphericalEllipsoidX 2 1 (13 / 10)) {1 / 4} = 0`. -/
theorem unorientedMismatchInf₂_reverseCurve_benchmarkEllipsoid_eq_zero :
    unorientedMismatchInf₂ (reverseCurve (unitSphericalEllipsoidZ 2 (13 / 10) 1))
      (unitSphericalEllipsoidX 2 1 (13 / 10)) {1 / 4} = 0 :=
  unorientedMismatchInf₂_reverseCurve_unitSphericalEllipsoid_eq_zero 2 (13 / 10) 1 rfl

end Papers.arxiv_2409_19380
