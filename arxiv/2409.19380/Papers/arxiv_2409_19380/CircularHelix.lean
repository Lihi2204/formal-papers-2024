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

public import Papers.arxiv_2409_19380.AdaptiveDP
public import Papers.arxiv_2409_19380.FFTAlignment

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Three-Dimensional Circular Helix Benchmark Curves

Analytical properties, exact continuous and discrete elastic registrations, dynamic-programming
diagonal diffeomorphism recovery, and distinct-loop non-congruence separation results for
three-dimensional circular helices in `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

1. **Three-dimensional circular helices (`z`-axis and `x`-axis)**: raw curves `circularHelixZ` and
   `circularHelixX`, the cyclic rotation matrix `helixCyclicRot ∈ SO(3)`, global `C^∞` smoothness,
   global injectivity, open-curve endpoint distinctness for `0 < T`, constant speed `√2`,
   unit-interval unit-arc-length normalized curves `unitHelixZ` and `unitHelixX`
   (`IsUnitLengthACCurve`, injectivity on `[0, 1]`, `¬ IsClosedACCurve`), and explicit unit-norm
   square-root velocity function formulas.
2. **Equal-loop `SO(3)` registration and distinct-loop separation**: exact zero continuous
   (`mismatchEnergy₁`, `mismatchEnergy₂`, global `sInf`) and discrete (`discrMismatchEnergy₂`,
   `optDiffeom` diagonal recovery) elastic mismatch energies for equal-loop pairs (specializing to
   the 3-loop `6π` pair and `451`-node discretizations), and strict positivity of `mismatchEnergy₂`
   and `mismatchEnergy₁` across all `R ∈ SO(3)` and `IsUnitDiffeo γ` whenever `T₁ ≠ T₂`
   (specializing to the `(6π, 8π)` and `(6π, 10π)` benchmark pairs).

## Main declarations

* **Three-dimensional circular helices and normalized unit-length curves**:
  `circularHelixZ`, `circularHelixZ_def`, `circularHelixX`, `circularHelixX_def`,
  `helixCyclicRot`, `helixCyclicRot_def`, `helixCyclicRot_mem_specialOrthogonalGroup`,
  `toEuclideanLin_helixCyclicRot_circularHelixZ`, `contDiff_circularHelixZ`,
  `contDiff_circularHelixX`, `injOn_circularHelixZ`, `injOn_circularHelixX`,
  `circularHelixZ_zero_ne`, `circularHelixX_zero_ne`, `deriv_circularHelixZ`,
  `deriv_circularHelixX`, `norm_deriv_circularHelixZ`, `norm_deriv_circularHelixX`,
  `unitHelixZ`, `unitHelixZ_def`, `unitHelixZ_apply`, `unitHelixX`, `unitHelixX_def`,
  `unitHelixX_apply`, `toEuclideanLin_helixCyclicRot_unitHelixZ`,
  `toEuclideanLin_helixCyclicRot_srvf_unitHelixZ`, `contDiff_unitHelixZ`,
  `contDiff_unitHelixX`, `deriv_unitHelixZ`, `deriv_unitHelixX`, `norm_deriv_unitHelixZ`,
  `norm_deriv_unitHelixX`, `isUnitLengthACCurve_unitHelixZ`, `isUnitLengthACCurve_unitHelixX`,
  `injOn_unitHelixZ`, `injOn_unitHelixX`, `not_isClosedACCurve_unitHelixZ`,
  `not_isClosedACCurve_unitHelixX`, `srvf_unitHelixZ`, `srvf_unitHelixX`,
  `norm_srvf_unitHelixZ`, `norm_srvf_unitHelixX`.
* **Equal-loop `SO(3)` registration and distinct-loop separation**:
  `mismatchEnergy₁_unitHelix_same_eq_zero`, `mismatchEnergy₂_unitHelix_same_eq_zero`,
  `sInf_mismatchEnergy₂_unitHelix_same_eq_zero`, `sInf_mismatchEnergy₁_unitHelix_same_eq_zero`,
  `sInf_mismatchEnergy₂_threeLoopHelix_eq_zero`, `discrMismatchEnergy₂_unitHelix_same_eq_zero`,
  `optDiffeom_unitHelix_same_eq_pts`, `discrMismatchEnergy₂_optDiffeom_unitHelix_same_eq_zero`,
  `discrMismatchEnergy₂_optDiffeom_threeLoopHelix_451_eq_zero`,
  `mismatchEnergy₂_unitHelix_pos_of_ne`, `mismatchEnergy₁_unitHelix_pos_of_ne`,
  `mismatchEnergy₂_threeLoop_fourLoop_pos`, `mismatchEnergy₂_threeLoop_fiveLoop_pos`,
  `mismatchEnergy₁_threeLoop_fourLoop_pos`, `mismatchEnergy₁_threeLoop_fiveLoop_pos`.

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 1, lines 98–116 (`\ref{F:curves0}`): two views of identical-shape 3D circular helices
    with positive `z`-axis and positive `x`-axis of rotation and zero elastic shape distance.
  - Section 6, lines 1514–1620 (`\ref{F:curves}`, `\ref{F:gammas}`, `\ref{F:f123best}`):
    parametrization of radius-`1` circular helices (`T > 0`), open-curve property, unit-length
    rescaling, cyclic optimal rotation matrix `((0, 0, 1), (1, 0, 0), (0, 1, 0))`, zero distance
    for `(6π, 6π)` (including `451`-point common partitions), and strictly positive distances for
    `(6π, 8π)` and `(6π, 10π)`.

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

/-! ### 1. Three-Dimensional Circular Helices and Normalized Unit-Length Helices -/

/-- Radius-`1` circular helix `(cos u, sin u, u)` in `ℝ³` with axis of rotation the positive
`z`-axis. -/
@[expose] noncomputable def circularHelixZ (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos u, Real.sin u, u]

/-- Definitional unfolding of `circularHelixZ`. -/
theorem circularHelixZ_def (u : ℝ) :
    circularHelixZ u = WithLp.toLp 2 ![Real.cos u, Real.sin u, u] := rfl

/-- Radius-`1` circular helix `(u, cos u, sin u)` in `ℝ³` with axis of rotation the positive
`x`-axis. -/
@[expose] noncomputable def circularHelixX (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u, Real.cos u, Real.sin u]

/-- Definitional unfolding of `circularHelixX`. -/
theorem circularHelixX_def (u : ℝ) :
    circularHelixX u = WithLp.toLp 2 ![u, Real.cos u, Real.sin u] := rfl

/-- Cyclic coordinate-permutation rotation matrix `((0, 0, 1), (1, 0, 0), (0, 1, 0))` in `ℝ³`
mapping the positive `z`-axis circular helix onto the positive `x`-axis circular helix. -/
@[expose] def helixCyclicRot : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- Definitional unfolding of `helixCyclicRot`. -/
theorem helixCyclicRot_def :
    helixCyclicRot = Matrix.of ![![(0 : ℝ), 0, 1], ![1, 0, 0], ![0, 1, 0]] := rfl

/-- `helixCyclicRot` belongs to the special orthogonal group `SO(3)`. -/
theorem helixCyclicRot_mem_specialOrthogonalGroup :
    helixCyclicRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, by simp [helixCyclicRot_def, Matrix.det_fin_three]⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [helixCyclicRot_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- `helixCyclicRot` maps `circularHelixZ u` identically onto `circularHelixX u`. -/
@[simp, grind =]
theorem toEuclideanLin_helixCyclicRot_circularHelixZ (u : ℝ) :
    Matrix.toEuclideanLin helixCyclicRot (circularHelixZ u) = circularHelixX u := by
  ext i
  fin_cases i <;>
    simp [circularHelixZ_def, circularHelixX_def, helixCyclicRot_def, Matrix.toEuclideanLin]

/-- `circularHelixZ` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_circularHelixZ : ContDiff ℝ (⊤ : ℕ∞) circularHelixZ :=
  contDiff_vec3 Real.contDiff_cos Real.contDiff_sin contDiff_id

/-- `circularHelixX` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_circularHelixX : ContDiff ℝ (⊤ : ℕ∞) circularHelixX :=
  contDiff_vec3 contDiff_id Real.contDiff_cos Real.contDiff_sin

/-- Global injectivity of `circularHelixZ` on `ℝ`, witnessing that it is a simple curve. -/
theorem injOn_circularHelixZ : Set.InjOn circularHelixZ univ := by
  intro u₁ _ u₂ _ h
  simpa [circularHelixZ_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h

/-- Global injectivity of `circularHelixX` on `ℝ`, witnessing that it is a simple curve. -/
theorem injOn_circularHelixX : Set.InjOn circularHelixX univ := by
  intro u₁ _ u₂ _ h
  simpa [circularHelixX_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h

/-- Open-curve endpoint distinctness of `circularHelixZ` on `[0, T]` for every `0 < T`. -/
theorem circularHelixZ_zero_ne {T : ℝ} (hT : 0 < T) :
    circularHelixZ 0 ≠ circularHelixZ T := fun h ↦
  hT.ne (injOn_circularHelixZ trivial trivial h)

/-- Open-curve endpoint distinctness of `circularHelixX` on `[0, T]` for every `0 < T`. -/
theorem circularHelixX_zero_ne {T : ℝ} (hT : 0 < T) :
    circularHelixX 0 ≠ circularHelixX T := fun h ↦
  hT.ne (injOn_circularHelixX trivial trivial h)

/-- Pointwise derivative `(-sin u, cos u, 1)` of `circularHelixZ`. -/
theorem deriv_circularHelixZ (u : ℝ) :
    deriv circularHelixZ u = WithLp.toLp 2 ![-Real.sin u, Real.cos u, 1] :=
  (hasDerivAt_vec3 (Real.hasDerivAt_cos u) (Real.hasDerivAt_sin u) (hasDerivAt_id u)).deriv

/-- Pointwise derivative `(1, -sin u, cos u)` of `circularHelixX`. -/
theorem deriv_circularHelixX (u : ℝ) :
    deriv circularHelixX u = WithLp.toLp 2 ![1, -Real.sin u, Real.cos u] :=
  (hasDerivAt_vec3 (hasDerivAt_id u) (Real.hasDerivAt_cos u) (Real.hasDerivAt_sin u)).deriv

/-- Constant speed `‖deriv circularHelixZ u‖ = √2` everywhere on `ℝ`. -/
@[simp, grind =]
theorem norm_deriv_circularHelixZ (u : ℝ) :
    ‖deriv circularHelixZ u‖ = Real.sqrt 2 := by
  rw [deriv_circularHelixZ]
  refine norm_vec3_of_sq (Real.sqrt_nonneg 2) ?_
  rw [Real.sq_sqrt (by norm_num)]
  have hcs := Real.sin_sq_add_cos_sq u
  linarith

/-- Constant speed `‖deriv circularHelixX u‖ = √2` everywhere on `ℝ`. -/
@[simp, grind =]
theorem norm_deriv_circularHelixX (u : ℝ) :
    ‖deriv circularHelixX u‖ = Real.sqrt 2 := by
  rw [deriv_circularHelixX]
  refine norm_vec3_of_sq (Real.sqrt_nonneg 2) ?_
  rw [Real.sq_sqrt (by norm_num)]
  have hcs := Real.sin_sq_add_cos_sq u
  linarith

/-- Unit-interval `[0, 1]`, unit-arc-length normalized circular helix with positive `z`-axis of
rotation obtained by rescaling `circularHelixZ` on `[0, T]`. -/
@[expose] noncomputable def unitHelixZ (T : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (T * Real.sqrt 2)⁻¹ • circularHelixZ (T * t)

/-- Definitional unfolding of `unitHelixZ` as a curve on `ℝ`. -/
theorem unitHelixZ_def (T : ℝ) :
    unitHelixZ T = fun t ↦ (T * Real.sqrt 2)⁻¹ • circularHelixZ (T * t) := rfl

/-- Pointwise evaluation of `unitHelixZ`. -/
theorem unitHelixZ_apply (T t : ℝ) :
    unitHelixZ T t = (T * Real.sqrt 2)⁻¹ • circularHelixZ (T * t) := rfl

/-- Unit-interval `[0, 1]`, unit-arc-length normalized circular helix with positive `x`-axis of
rotation obtained by rescaling `circularHelixX` on `[0, T]`. -/
@[expose] noncomputable def unitHelixX (T : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (T * Real.sqrt 2)⁻¹ • circularHelixX (T * t)

/-- Definitional unfolding of `unitHelixX` as a curve on `ℝ`. -/
theorem unitHelixX_def (T : ℝ) :
    unitHelixX T = fun t ↦ (T * Real.sqrt 2)⁻¹ • circularHelixX (T * t) := rfl

/-- Pointwise evaluation of `unitHelixX`. -/
theorem unitHelixX_apply (T t : ℝ) :
    unitHelixX T t = (T * Real.sqrt 2)⁻¹ • circularHelixX (T * t) := rfl

/-- `helixCyclicRot` maps `unitHelixZ T t` onto `unitHelixX T t` for all `T, t : ℝ`. -/
@[simp, grind =]
theorem toEuclideanLin_helixCyclicRot_unitHelixZ (T t : ℝ) :
    Matrix.toEuclideanLin helixCyclicRot (unitHelixZ T t) = unitHelixX T t := by
  rw [unitHelixZ_apply, map_smul, toEuclideanLin_helixCyclicRot_circularHelixZ, unitHelixX_apply]

/-- `helixCyclicRot` maps `srvf (unitHelixZ T) t` onto `srvf (unitHelixX T) t` for all
`T, t : ℝ`. -/
@[simp, grind =]
theorem toEuclideanLin_helixCyclicRot_srvf_unitHelixZ (T t : ℝ) :
    Matrix.toEuclideanLin helixCyclicRot (srvf (unitHelixZ T) t) = srvf (unitHelixX T) t := by
  have hfun : (fun s ↦ Matrix.toEuclideanLin helixCyclicRot (unitHelixZ T s)) = unitHelixX T :=
    funext (toEuclideanLin_helixCyclicRot_unitHelixZ T)
  rw [← srvf_comp_orthogonal helixCyclicRot_mem_specialOrthogonalGroup.1 (unitHelixZ T) t, hfun]

/-- `unitHelixZ T` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_unitHelixZ (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (unitHelixZ T) :=
  (contDiff_circularHelixZ.comp (contDiff_const.mul contDiff_id)).const_smul (T * Real.sqrt 2)⁻¹

/-- `unitHelixX T` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_unitHelixX (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (unitHelixX T) :=
  (contDiff_circularHelixX.comp (contDiff_const.mul contDiff_id)).const_smul (T * Real.sqrt 2)⁻¹

/-- Explicit derivative of `unitHelixZ T` for `0 < T`. -/
theorem deriv_unitHelixZ {T : ℝ} (hT : 0 < T) (t : ℝ) :
    deriv (unitHelixZ T) t =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-Real.sin (T * t), Real.cos (T * t), 1] := by
  have hmul : HasDerivAt (fun s : ℝ ↦ T * s) T t := by
    simpa using (hasDerivAt_id t).const_mul T
  have hcomp : HasDerivAt (fun s ↦ circularHelixZ (T * s))
      (T • WithLp.toLp 2 ![-Real.sin (T * t), Real.cos (T * t), 1]) t := by
    have hd : HasDerivAt circularHelixZ
        (WithLp.toLp 2 ![-Real.sin (T * t), Real.cos (T * t), 1]) (T * t) := by
      rw [← deriv_circularHelixZ (T * t)]
      exact (contDiff_circularHelixZ.differentiable (by simp) (T * t)).hasDerivAt
    exact hd.scomp t hmul
  have hsmul : HasDerivAt (unitHelixZ T)
      ((T * Real.sqrt 2)⁻¹ • T • WithLp.toLp 2 ![-Real.sin (T * t), Real.cos (T * t), 1]) t :=
    hcomp.const_smul (T * Real.sqrt 2)⁻¹
  rw [hsmul.deriv, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hT.ne', one_mul]

/-- Explicit derivative of `unitHelixX T` for `0 < T`. -/
theorem deriv_unitHelixX {T : ℝ} (hT : 0 < T) (t : ℝ) :
    deriv (unitHelixX T) t =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, -Real.sin (T * t), Real.cos (T * t)] := by
  have hfun : unitHelixX T = fun s ↦ Matrix.toEuclideanLin helixCyclicRot (unitHelixZ T s) :=
    funext fun s ↦ (toEuclideanLin_helixCyclicRot_unitHelixZ T s).symm
  rw [hfun, deriv_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    deriv_unitHelixZ hT t, map_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp [helixCyclicRot_def, Matrix.toEuclideanLin]

/-- Unit-speed identity `‖deriv (unitHelixZ T) t‖ = 1` for `0 < T`. -/
@[simp, grind =]
theorem norm_deriv_unitHelixZ {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖deriv (unitHelixZ T) t‖ = 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [deriv_unitHelixZ hT t, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2),
    ← deriv_circularHelixZ (T * t), norm_deriv_circularHelixZ, inv_mul_cancel₀ hs2.ne']

/-- Unit-speed identity `‖deriv (unitHelixX T) t‖ = 1` for `0 < T`. -/
@[simp, grind =]
theorem norm_deriv_unitHelixX {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖deriv (unitHelixX T) t‖ = 1 := by
  have hfun : unitHelixX T = fun s ↦ Matrix.toEuclideanLin helixCyclicRot (unitHelixZ T s) :=
    funext fun s ↦ (toEuclideanLin_helixCyclicRot_unitHelixZ T s).symm
  rw [hfun, deriv_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_deriv_unitHelixZ hT t]

/-- For every `0 < T`, `unitHelixZ T` is an absolutely continuous curve of unit arc length on
`[0, 1]`. -/
theorem isUnitLengthACCurve_unitHelixZ {T : ℝ} (hT : 0 < T) :
    IsUnitLengthACCurve (unitHelixZ T) := by
  have hc : ContDiffOn ℝ 1 (unitHelixZ T) (uIcc 0 1) :=
    ((contDiff_unitHelixZ T).of_le (by simp)).contDiffOn
  refine ⟨hc.absolutelyContinuousOnInterval, ?_⟩
  simp [curveLength_def, norm_deriv_unitHelixZ hT]

/-- For every `0 < T`, `unitHelixX T` is an absolutely continuous curve of unit arc length on
`[0, 1]`. -/
theorem isUnitLengthACCurve_unitHelixX {T : ℝ} (hT : 0 < T) :
    IsUnitLengthACCurve (unitHelixX T) := by
  have hc : ContDiffOn ℝ 1 (unitHelixX T) (uIcc 0 1) :=
    ((contDiff_unitHelixX T).of_le (by simp)).contDiffOn
  refine ⟨hc.absolutelyContinuousOnInterval, ?_⟩
  simp [curveLength_def, norm_deriv_unitHelixX hT]

/-- Simple-curve injectivity of `unitHelixZ T` on `[0, 1]` for `0 < T`. -/
theorem injOn_unitHelixZ {T : ℝ} (hT : 0 < T) :
    Set.InjOn (unitHelixZ T) (Icc 0 1) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hc_ne : (T * Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hT.ne' hs2)
  intro t₁ _ t₂ _ h
  have hcirc : circularHelixZ (T * t₁) = circularHelixZ (T * t₂) :=
    smul_right_injective _ hc_ne h
  exact mul_left_cancel₀ hT.ne' (injOn_circularHelixZ trivial trivial hcirc)

/-- Simple-curve injectivity of `unitHelixX T` on `[0, 1]` for `0 < T`. -/
theorem injOn_unitHelixX {T : ℝ} (hT : 0 < T) :
    Set.InjOn (unitHelixX T) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  apply injOn_unitHelixZ hT ht₁ ht₂
  have hinj := (orthEuclideanCLE helixCyclicRot_mem_specialOrthogonalGroup.1).injective
  apply hinj
  change Matrix.toEuclideanLin helixCyclicRot (unitHelixZ T t₁) =
    Matrix.toEuclideanLin helixCyclicRot (unitHelixZ T t₂)
  rwa [toEuclideanLin_helixCyclicRot_unitHelixZ, toEuclideanLin_helixCyclicRot_unitHelixZ]

/-- Open-curve property: `unitHelixZ T` is not closed on `[0, 1]` for any `0 < T`. -/
theorem not_isClosedACCurve_unitHelixZ {T : ℝ} (hT : 0 < T) :
    ¬ IsClosedACCurve (unitHelixZ T) := by
  rintro ⟨h01, -⟩
  exact zero_ne_one (injOn_unitHelixZ hT ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h01)

/-- Open-curve property: `unitHelixX T` is not closed on `[0, 1]` for any `0 < T`. -/
theorem not_isClosedACCurve_unitHelixX {T : ℝ} (hT : 0 < T) :
    ¬ IsClosedACCurve (unitHelixX T) := by
  rintro ⟨h01, -⟩
  exact zero_ne_one (injOn_unitHelixX hT ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h01)

/-- Explicit square-root velocity function of `unitHelixZ T` for `0 < T`. -/
theorem srvf_unitHelixZ {T : ℝ} (hT : 0 < T) (t : ℝ) :
    srvf (unitHelixZ T) t =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-Real.sin (T * t), Real.cos (T * t), 1] := by
  rw [srvf_apply, srvfVec_def, norm_deriv_unitHelixZ hT t, Real.sqrt_one, inv_one, one_smul,
    deriv_unitHelixZ hT t]

/-- Explicit square-root velocity function of `unitHelixX T` for `0 < T`. -/
theorem srvf_unitHelixX {T : ℝ} (hT : 0 < T) (t : ℝ) :
    srvf (unitHelixX T) t =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, -Real.sin (T * t), Real.cos (T * t)] := by
  rw [srvf_apply, srvfVec_def, norm_deriv_unitHelixX hT t, Real.sqrt_one, inv_one, one_smul,
    deriv_unitHelixX hT t]

/-- Unit-norm property `‖srvf (unitHelixZ T) t‖ = 1` for `0 < T` and every `t : ℝ`. -/
@[simp, grind =]
theorem norm_srvf_unitHelixZ {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖srvf (unitHelixZ T) t‖ = 1 := by
  rw [srvf_apply, norm_srvfVec, norm_deriv_unitHelixZ hT t, Real.sqrt_one]

/-- Unit-norm property `‖srvf (unitHelixX T) t‖ = 1` for `0 < T` and every `t : ℝ`. -/
@[simp, grind =]
theorem norm_srvf_unitHelixX {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖srvf (unitHelixX T) t‖ = 1 := by
  rw [srvf_apply, norm_srvfVec, norm_deriv_unitHelixX hT t, Real.sqrt_one]

/-! ### 2. Exact Registration of Equal-Loop Helices and Separation of Distinct-Loop Helices -/

/-- Exact zero first continuous mismatch energy between `unitHelixZ T` and `unitHelixX T` at
`(t₀ = 0, R = helixCyclicRot, γ = id)`. -/
theorem mismatchEnergy₁_unitHelix_same_eq_zero (T : ℝ) :
    mismatchEnergy₁ (srvf (unitHelixZ T)) (srvf (unitHelixX T)) 0 helixCyclicRot id = 0 := by
  simp [mismatchEnergy₁_def]

/-- Exact zero second continuous mismatch energy between `unitHelixZ T` and `unitHelixX T` at
`(t₀ = 0, R = helixCyclicRot, γ = id)`. -/
theorem mismatchEnergy₂_unitHelix_same_eq_zero (T : ℝ) :
    mismatchEnergy₂ (srvf (unitHelixZ T)) (srvf (unitHelixX T)) 0 helixCyclicRot id = 0 := by
  simp [mismatchEnergy₂_def]

/-- Global infimum of `mismatchEnergy₂` over `{0} × SO(3) × {γ | IsUnitDiffeo γ}` for same-loop
helices `unitHelixZ T` and `unitHelixX T` equals `0`. -/
theorem sInf_mismatchEnergy₂_unitHelix_same_eq_zero (T : ℝ) :
    let S : Set (ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ)) :=
      ({0} : Set ℝ) ×ˢ
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    sInf ((fun p ↦ mismatchEnergy₂ (srvf (unitHelixZ T)) (srvf (unitHelixX T))
      p.1 p.2.1 p.2.2) '' S) = 0 := by
  intro S
  have hmem : ((0 : ℝ), helixCyclicRot, (id : ℝ → ℝ)) ∈ S :=
    ⟨rfl, helixCyclicRot_mem_specialOrthogonalGroup, isUnitDiffeo_id⟩
  have himg : (0 : ℝ) ∈ (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ) ↦
      mismatchEnergy₂ (srvf (unitHelixZ T)) (srvf (unitHelixX T)) p.1 p.2.1 p.2.2) '' S :=
    ⟨((0 : ℝ), helixCyclicRot, (id : ℝ → ℝ)), hmem, mismatchEnergy₂_unitHelix_same_eq_zero T⟩
  have hbdd : ∀ y ∈ (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ) ↦
      mismatchEnergy₂ (srvf (unitHelixZ T)) (srvf (unitHelixX T)) p.1 p.2.1 p.2.2) '' S,
      0 ≤ y := by
    rintro _ ⟨⟨t₀, R, γ⟩, -, rfl⟩
    exact mismatchEnergy₂_nonneg _ _ t₀ R γ
  exact le_antisymm (csInf_le ⟨0, hbdd⟩ himg) (le_csInf ⟨0, himg⟩ hbdd)

/-- Global infimum of `mismatchEnergy₁` over `{0} × SO(3) × {γ | IsUnitDiffeo γ}` for same-loop
helices `unitHelixZ T` and `unitHelixX T` equals `0`. -/
theorem sInf_mismatchEnergy₁_unitHelix_same_eq_zero (T : ℝ) :
    let S : Set (ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ)) :=
      ({0} : Set ℝ) ×ˢ
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    sInf ((fun p ↦ mismatchEnergy₁ (srvf (unitHelixZ T)) (srvf (unitHelixX T))
      p.1 p.2.1 p.2.2) '' S) = 0 := by
  intro S
  have hmem : ((0 : ℝ), helixCyclicRot, (id : ℝ → ℝ)) ∈ S :=
    ⟨rfl, helixCyclicRot_mem_specialOrthogonalGroup, isUnitDiffeo_id⟩
  have himg : (0 : ℝ) ∈ (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ) ↦
      mismatchEnergy₁ (srvf (unitHelixZ T)) (srvf (unitHelixX T)) p.1 p.2.1 p.2.2) '' S :=
    ⟨((0 : ℝ), helixCyclicRot, (id : ℝ → ℝ)), hmem, mismatchEnergy₁_unitHelix_same_eq_zero T⟩
  have hbdd : ∀ y ∈ (fun p : ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ) ↦
      mismatchEnergy₁ (srvf (unitHelixZ T)) (srvf (unitHelixX T)) p.1 p.2.1 p.2.2) '' S,
      0 ≤ y := by
    rintro _ ⟨p, -, rfl⟩
    dsimp only
    rw [mismatchEnergy₁_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  exact le_antisymm (csInf_le ⟨0, hbdd⟩ himg) (le_csInf ⟨0, himg⟩ hbdd)

/-- Specialization to the 3-loop circular helix benchmark pair (`T = 6π`): the global continuous
elastic mismatch infimum over `{0} × SO(3) × {γ | IsUnitDiffeo γ}` equals `0`. -/
theorem sInf_mismatchEnergy₂_threeLoopHelix_eq_zero :
    let S : Set (ℝ × Matrix (Fin 3) (Fin 3) ℝ × (ℝ → ℝ)) :=
      ({0} : Set ℝ) ×ˢ
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    sInf ((fun p ↦ mismatchEnergy₂ (srvf (unitHelixZ (6 * Real.pi)))
      (srvf (unitHelixX (6 * Real.pi))) p.1 p.2.1 p.2.2) '' S) = 0 :=
  sInf_mismatchEnergy₂_unitHelix_same_eq_zero (6 * Real.pi)

/-- Exact zero discrete mismatch energy `discrMismatchEnergy₂` on any partition
`P : UnitPartition N` for equal-loop helices `unitHelixZ T` and cubic-spline interpolated
`unitHelixX T` at `(t₀ = 0, R = helixCyclicRot, γ = P.pts)`. -/
theorem discrMismatchEnergy₂_unitHelix_same_eq_zero {N : ℕ} (P : UnitPartition N) (T : ℝ) :
    discrMismatchEnergy₂ P (srvf (unitHelixZ T))
      (cubicSplineInterp P (fun l ↦ srvf (unitHelixX T) (P.pts l)))
      0 helixCyclicRot P.pts = 0 := by
  simp [discrMismatchEnergy₂_def]

/-- On any partition `P : UnitPartition N` and valid grid set `R` containing the diagonal
(`1 ≤ ω`), the dynamic-programming optimizer `optDiffeom` recovers the identity partition nodes
`P.pts` for `helixCyclicRot`-rotated `unitHelixZ T` against cubic-spline interpolated
`unitHelixX T`. -/
theorem optDiffeom_unitHelix_same_eq_pts {N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin N, (m, m) ∈ R)
    (T : ℝ) (m : Fin N) :
    optDiffeom P P R ω
      (fun l ↦ Matrix.toEuclideanLin helixCyclicRot (srvf (unitHelixZ T) (P.pts l)))
      (cubicSplineInterp P (fun l ↦ srvf (unitHelixX T) (P.pts l))) m = P.pts m := by
  refine optDiffeom_diag_self P R hω hR hdiag (fun l ↦ ?_) m
  rw [toEuclideanLin_helixCyclicRot_srvf_unitHelixZ, cubicSplineInterp_pts]

/-- On any partition `P : UnitPartition N` and valid grid set `R` containing the diagonal
(`1 ≤ ω`), the discretized diffeomorphism produced by `optDiffeom` achieves exact `0`
`discrMismatchEnergy₂` for equal-loop helices `unitHelixZ T` and `unitHelixX T`. -/
theorem discrMismatchEnergy₂_optDiffeom_unitHelix_same_eq_zero {N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N)) {ω : ℕ} (hω : 1 ≤ ω)
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin N, (m, m) ∈ R) (T : ℝ) :
    let q₂Interp := cubicSplineInterp P (fun l ↦ srvf (unitHelixX T) (P.pts l))
    let γOpt := optDiffeom P P R ω
      (fun l ↦ Matrix.toEuclideanLin helixCyclicRot (srvf (unitHelixZ T) (P.pts l))) q₂Interp
    discrMismatchEnergy₂ P (srvf (unitHelixZ T)) q₂Interp 0 helixCyclicRot γOpt = 0 := by
  intro q₂Interp γOpt
  have hγ : γOpt = P.pts := funext (optDiffeom_unitHelix_same_eq_pts P R hω hR hdiag T)
  rw [hγ]
  exact discrMismatchEnergy₂_unitHelix_same_eq_zero P T

/-- Specialization to a `451`-node common partition `P : UnitPartition 451` on the 3-loop (`6π`)
circular helix benchmark pair: `optDiffeom` achieves exact `0` `discrMismatchEnergy₂` at
`(t₀ = 0, R = helixCyclicRot)`. -/
theorem discrMismatchEnergy₂_optDiffeom_threeLoopHelix_451_eq_zero
    (P : UnitPartition 451) (R : Finset (Fin 451 × Fin 451)) {ω : ℕ} (hω : 1 ≤ ω)
    (hR : IsValidGridSet P.hN P.hN R) (hdiag : ∀ m : Fin 451, (m, m) ∈ R) :
    let q₂Interp := cubicSplineInterp P (fun l ↦ srvf (unitHelixX (6 * Real.pi)) (P.pts l))
    let γOpt := optDiffeom P P R ω
      (fun l ↦ Matrix.toEuclideanLin helixCyclicRot
        (srvf (unitHelixZ (6 * Real.pi)) (P.pts l))) q₂Interp
    discrMismatchEnergy₂ P (srvf (unitHelixZ (6 * Real.pi))) q₂Interp
      0 helixCyclicRot γOpt = 0 :=
  discrMismatchEnergy₂_optDiffeom_unitHelix_same_eq_zero P R hω hR hdiag (6 * Real.pi)

private lemma norm_deriv_srvf_unitHelixZ {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖deriv (srvf (unitHelixZ T)) t‖ = T / Real.sqrt 2 := by
  have hfun : srvf (unitHelixZ T) =
      fun s ↦ (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-Real.sin (T * s), Real.cos (T * s), 1] :=
    funext (srvf_unitHelixZ hT)
  have hmul : HasDerivAt (fun s : ℝ ↦ T * s) T t := by
    simpa using (hasDerivAt_id t).const_mul T
  have h0 : HasDerivAt (fun s : ℝ ↦ -Real.sin (T * s)) (-T * Real.cos (T * t)) t := by
    convert (hmul.sin).neg using 1
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (T * s)) (-T * Real.sin (T * t)) t := by
    convert hmul.cos using 1
    ring
  have hd : HasDerivAt (srvf (unitHelixZ T))
      ((Real.sqrt 2)⁻¹ •
        WithLp.toLp 2 ![-T * Real.cos (T * t), -T * Real.sin (T * t), 0]) t := by
    rw [hfun]
    exact (hasDerivAt_vec3 h0 h1 (hasDerivAt_const t (1 : ℝ))).const_smul (Real.sqrt 2)⁻¹
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [hd.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2)]
  have hvec : ‖(WithLp.toLp 2 ![-T * Real.cos (T * t), -T * Real.sin (T * t), 0] :
      EuclideanSpace ℝ (Fin 3))‖ = T := by
    refine norm_vec3_of_sq hT.le ?_
    have hcs := Real.sin_sq_add_cos_sq (T * t)
    nlinarith
  rw [hvec, div_eq_inv_mul]

private lemma norm_deriv_srvf_unitHelixX {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ‖deriv (srvf (unitHelixX T)) t‖ = T / Real.sqrt 2 := by
  have hfun : srvf (unitHelixX T) =
      fun s ↦ Matrix.toEuclideanLin helixCyclicRot (srvf (unitHelixZ T) s) :=
    funext fun s ↦ (toEuclideanLin_helixCyclicRot_srvf_unitHelixZ T s).symm
  rw [hfun, deriv_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_toEuclideanLin_orth helixCyclicRot_mem_specialOrthogonalGroup.1,
    norm_deriv_srvf_unitHelixZ hT t]

/-- **Strict Positivity / Non-Congruence of Distinct-Loop Helices**: for any `0 < T₁` and `0 < T₂`
with `T₁ ≠ T₂`, every rotation `R ∈ SO(3)` and every unit-interval diffeomorphism `γ` yields a
strictly positive continuous elastic mismatch energy
`0 < mismatchEnergy₂ (srvf (unitHelixZ T₁)) (srvf (unitHelixX T₂)) 0 R γ`. -/
theorem mismatchEnergy₂_unitHelix_pos_of_ne {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hne : T₁ ≠ T₂) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    0 < mismatchEnergy₂ (srvf (unitHelixZ T₁)) (srvf (unitHelixX T₂)) 0 R γ := by
  let q₁ := srvf (unitHelixZ T₁)
  let q₂ := srvf (unitHelixX T₂)
  have hq₁_cont : Continuous q₁ :=
    continuous_srvfVec.comp ((contDiff_unitHelixZ T₁).continuous_deriv (by simp))
  have hq₂_cont : Continuous q₂ :=
    continuous_srvfVec.comp ((contDiff_unitHelixX T₂).continuous_deriv (by simp))
  let G : ℝ → ℝ := fun t ↦
    ‖Matrix.toEuclideanLin R (q₁ t) -
      Real.sqrt (derivWithin γ (Icc 0 1) t) • q₂ (γ t)‖ ^ 2
  have hdw_cont : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    hγ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ Matrix.toEuclideanLin R (q₁ t)) (Icc 0 1) :=
      ((orthEuclideanCLE hR.1).continuous.comp hq₁_cont).continuousOn
    have h2 : ContinuousOn (fun t ↦ Real.sqrt (derivWithin γ (Icc 0 1) t) • q₂ (γ t)) (Icc 0 1) :=
      (Real.continuous_sqrt.comp_continuousOn hdw_cont).smul
        (hq₂_cont.comp_continuousOn hγ.continuousOn)
    exact ((h1.sub h2).norm).pow 2
  have hint_eq : mismatchEnergy₂ q₁ q₂ 0 R γ = ∫ t in (0 : ℝ)..1, G t := by
    rw [mismatchEnergy₂_def]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with t ht0 ht1 htmem
    have hIcc : t ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc htmem
    have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hIcc.1 ht0.symm, lt_of_le_of_ne hIcc.2 ht1⟩
    simp only [G, zero_add, hγ.deriv_eq_derivWithin_Ioo hIoo]
  rw [hint_eq]
  by_contra hnotpos
  have hall_zero : ∀ t ∈ Ioo (0 : ℝ) 1, G t = 0 := by
    intro t ht
    by_contra hGt_ne
    have hGt_pos : 0 < G t := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hGt_ne)
    exact hnotpos (integral_pos_of_continuousOn_Icc hG_cont (fun _ _ ↦ sq_nonneg _)
      ⟨ht.1.le, ht.2.le⟩ hGt_pos)
  have hvec_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      Matrix.toEuclideanLin R (q₁ t) = Real.sqrt (deriv γ t) • q₂ (γ t) := by
    intro t ht
    have h0 := hall_zero t ht
    dsimp only [G] at h0
    rw [← hγ.deriv_eq_derivWithin_Ioo ht] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hderiv_one : ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t = 1 := by
    intro t ht
    have hv := congrArg norm (hvec_eq t ht)
    rw [norm_toEuclideanLin_orth hR.1, norm_srvf_unitHelixZ hT₁ t, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_srvf_unitHelixX hT₂ (γ t), mul_one] at hv
    have hsq := congrArg (· ^ 2) hv.symm
    rwa [Real.sq_sqrt (hγ.deriv_pos_Ioo ht).le, one_pow] at hsq
  have hγ_id : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = t := by
    intro t ht
    let φ : ℝ → ℝ := fun s ↦ γ s - s
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (hγ.continuousOn.sub continuousOn_id).mono (Icc_subset_Icc le_rfl ht.2.le)
    have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt φ 0 s := by
      intro s hs
      have hsIoo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hdγ : HasDerivAt γ (deriv γ s) s :=
        ((hγ.contDiffOn.differentiableOn one_ne_zero s ⟨hsIoo.1.le, hsIoo.2.le⟩).differentiableAt
          (Icc_mem_nhds hsIoo.1 hsIoo.2)).hasDerivAt
      rw [hderiv_one s hsIoo] at hdγ
      have hsub : HasDerivAt φ (1 - 1) s := hdγ.sub (hasDerivAt_id s)
      rwa [sub_self] at hsub
    obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht.1 hφ_cont hφ_deriv
    have hdiff : φ t - φ 0 = 0 := by
      have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht.1.ne'
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    have hφ0 : φ 0 = 0 := by simp [φ, hγ.map_zero]
    linarith [show γ t - t = φ t from rfl]
  have hRq_eq : (fun t ↦ Matrix.toEuclideanLin R (q₁ t)) =ᶠ[𝓝 (1 / 2 : ℝ)] q₂ := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    rw [hvec_eq t ht, hderiv_one t ht, Real.sqrt_one, one_smul, hγ_id t ht]
  have hderiv_half :
      deriv (fun t ↦ Matrix.toEuclideanLin R (q₁ t)) (1 / 2) = deriv q₂ (1 / 2) :=
    hRq_eq.deriv_eq
  have hnorm_half := congrArg norm hderiv_half
  rw [deriv_toEuclideanLin_orth hR.1, norm_toEuclideanLin_orth hR.1,
    norm_deriv_srvf_unitHelixZ hT₁ (1 / 2), norm_deriv_srvf_unitHelixX hT₂ (1 / 2)] at hnorm_half
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  exact hne ((div_left_inj₀ hs2_ne).mp hnorm_half)

/-- First-energy counterpart of `mismatchEnergy₂_unitHelix_pos_of_ne`: for `0 < T₁`, `0 < T₂` with
`T₁ ≠ T₂`, every `R ∈ SO(3)` and `IsUnitDiffeo γ` yields
`0 < mismatchEnergy₁ (srvf (unitHelixZ T₁)) (srvf (unitHelixX T₂)) 0 R γ`. -/
theorem mismatchEnergy₁_unitHelix_pos_of_ne {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hne : T₁ ≠ T₂) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    0 < mismatchEnergy₁ (srvf (unitHelixZ T₁)) (srvf (unitHelixX T₂)) 0 R γ := by
  have hq₁ : MemLp (fun s ↦ srvf (unitHelixZ T₁) (0 + s)) 2 (volume.restrict (Icc 0 1)) := by
    simpa using memLp_srvf (isUnitLengthACCurve_unitHelixZ hT₁).1
  have hq₂ : MemLp (srvf (unitHelixX T₂)) 2 (volume.restrict (Icc 0 1)) :=
    memLp_srvf (isUnitLengthACCurve_unitHelixX hT₂).1
  rw [mismatchEnergy₁_eq_mismatchEnergy₂_inv hq₁ hq₂ hR.1 hγ]
  exact mismatchEnergy₂_unitHelix_pos_of_ne hT₁ hT₂ hne hR hγ.invUnitDiffeo

/-- Specialization to the 3-loop (`6π`) vs 4-loop (`8π`) circular helix benchmark pair:
`0 < mismatchEnergy₂` for all `R ∈ SO(3)` and `IsUnitDiffeo γ`. -/
theorem mismatchEnergy₂_threeLoop_fourLoop_pos
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    0 < mismatchEnergy₂ (srvf (unitHelixZ (6 * Real.pi)))
      (srvf (unitHelixX (8 * Real.pi))) 0 R γ :=
  mismatchEnergy₂_unitHelix_pos_of_ne
    (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) Real.pi_pos)
    (fun h ↦ by linarith [Real.pi_pos]) hR hγ

/-- Specialization to the 3-loop (`6π`) vs 5-loop (`10π`) circular helix benchmark pair:
`0 < mismatchEnergy₂` for all `R ∈ SO(3)` and `IsUnitDiffeo γ`. -/
theorem mismatchEnergy₂_threeLoop_fiveLoop_pos
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    0 < mismatchEnergy₂ (srvf (unitHelixZ (6 * Real.pi)))
      (srvf (unitHelixX (10 * Real.pi))) 0 R γ :=
  mismatchEnergy₂_unitHelix_pos_of_ne
    (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) Real.pi_pos)
    (fun h ↦ by linarith [Real.pi_pos]) hR hγ

/-- Specialization of `mismatchEnergy₁_unitHelix_pos_of_ne` to the 3-loop (`6π`) vs 4-loop (`8π`)
circular helix benchmark pair. -/
theorem mismatchEnergy₁_threeLoop_fourLoop_pos
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    0 < mismatchEnergy₁ (srvf (unitHelixZ (6 * Real.pi)))
      (srvf (unitHelixX (8 * Real.pi))) 0 R γ :=
  mismatchEnergy₁_unitHelix_pos_of_ne
    (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) Real.pi_pos)
    (fun h ↦ by linarith [Real.pi_pos]) hR hγ

/-- Specialization of `mismatchEnergy₁_unitHelix_pos_of_ne` to the 3-loop (`6π`) vs 5-loop (`10π`)
circular helix benchmark pair. -/
theorem mismatchEnergy₁_threeLoop_fiveLoop_pos
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    0 < mismatchEnergy₁ (srvf (unitHelixZ (6 * Real.pi)))
      (srvf (unitHelixX (10 * Real.pi))) 0 R γ :=
  mismatchEnergy₁_unitHelix_pos_of_ne
    (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) Real.pi_pos)
    (fun h ↦ by linarith [Real.pi_pos]) hR hγ

end Papers.arxiv_2409_19380
