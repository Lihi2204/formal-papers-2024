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

public import Papers.arxiv_2412_03080.BallSphereSymmetry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Geodesic Balls: Total Masses, Centered Masses, Mass Centers, and $B^k(r)$ Table

Explicit intrinsic Hausdorff measures, total masses, ambient integral vectors, centered masses,
and mass centers of unit-density geodesic balls `Metric.closedBall c r` across $\mathbb{E}^n$,
$\mathbb{S}^n$, and $\mathbb{H}^n$, including the zero-vector degeneracy for `r ≥ π` on
$\mathbb{S}^n$ (refuting the $\pi < r < 2\pi$ odd-$n$ remark) and all $B^1(r), B^2(r), B^3(r)$
table rows, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_closedBall_euclidean`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_closedBall_euclidean`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_closedBall_euclidean`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_closedBall_euclidean`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_closedBall_euclidean`:
  Euclidean unit-density ball formulas.
* `Papers.arxiv_2412_03080.manifoldTotalMass_closedBall_spherical`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_closedBall_spherical`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_closedBall_spherical`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_closedBall_spherical`,
  `Papers.arxiv_2412_03080.manifoldMassVec_closedBall_spherical_pi`,
  `Papers.arxiv_2412_03080.closedBall_spherical_eq_univ_of_pi_le`,
  `Papers.arxiv_2412_03080.manifoldMassVec_closedBall_spherical_of_pi_le`,
  `Papers.arxiv_2412_03080.spherical_closedBall_obtuse_pi_counterexample`:
  spherical geodesic ball formulas, zero-vector degeneracy for `r ≥ π`, and the
  odd-dimension `π < r < 2π` counterexample (`r = 3π / 2` in $\mathbb{S}^3$).
* `Papers.arxiv_2412_03080.manifoldTotalMass_closedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_closedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_closedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.manifoldMassCenter_closedBall_hyperbolic`,
  `Papers.arxiv_2412_03080.closedBall_dim_one_euclidean`,
  `Papers.arxiv_2412_03080.closedBall_dim_two_spherical`,
  `Papers.arxiv_2412_03080.closedBall_dim_three_hyperbolic`:
  hyperbolic geodesic ball formulas and explicit $B^1(r), B^2(r), B^3(r)$ table rows.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  4.2.1 (`\label{narea}`, lines 1379–1438).

## Formalization Notes

* `Mass_Center_and_Pappus.tex:1413` asserts that for $\pi < r < 2\pi$ and positive odd $n$, the
  spherical ball $B^n(r)$ has minus mass center (`-c`), extrapolating $\sin^n r$ beyond `[0, π]`.
  In fact, geodesic distance on $\mathbb{S}^n$ is bounded by `π`, so for every `r ≥ π` the
  intrinsic ball `Metric.closedBall c r` equals all of $\mathbb{S}^n$ (`Set.univ`), its material
  vector and centered mass vanish, and it has no mass center (witnessed at `n = 3`, `r = 3π/2`
  in `spherical_closedBall_obtuse_pi_counterexample`). See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Euclidean Geodesic Balls `Metric.closedBall c r` -/

/-- Intrinsic Hausdorff measure of a Euclidean geodesic closed ball `Metric.closedBall c r`. -/
theorem euclideanHausdorffMeasure_closedBall_euclidean {n : ℕ} (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 ≤ r) :
    μHE[n] (Metric.closedBall c r) = ENNReal.ofReal (unitBallVolConst n * r ^ n) := by
  obtain ⟨g, rfl⟩ := exists_isometryEquiv_basePoint_eq c
  rw [← image_closedBall_isometryEquiv, g.isometry.euclideanHausdorffMeasure_image,
    ← euclideanCoordEquiv_symm_zero n, ← image_closedBall_isometryEquiv,
    (euclideanCoordEquiv n).symm.isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, volume_closedBall_eq_unitBallVolConst 0 hr]

/-- Total mass of a unit-density Euclidean $n$-ball `Metric.closedBall c r` (`0 ≤ r`). -/
theorem manifoldTotalMass_closedBall_euclidean {n : ℕ} (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .euclidean n (Metric.closedBall c r) 1 = unitBallVolConst n * r ^ n :=
  manifoldTotalMass_one_of_measure (mul_nonneg (unitBallVolConst_pos n).le (pow_nonneg hr n))
    (euclideanHausdorffMeasure_closedBall_euclidean c hr)

/-- Ambient integral vector of a unit-density Euclidean $n$-ball `Metric.closedBall c r`. -/
theorem manifoldIntegralVec_closedBall_euclidean {n : ℕ} (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 ≤ r) :
    manifoldIntegralVec .euclidean n (Metric.closedBall c r) 1 =
      (unitBallVolConst n * r ^ n) • c.val := by
  rw [manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution
    (pointInvolution_image_closedBall c r) Metric.isBounded_closedBall
    (by rw [euclideanHausdorffMeasure_closedBall_euclidean c hr]; exact ENNReal.ofReal_ne_top)]
  simp only [cosX_euclidean]
  have htot := manifoldTotalMass_closedBall_euclidean c hr; rw [manifoldTotalMass_def] at htot
  simpa only [Pi.one_apply] using congrArg (· • c.val) htot

/-- Centered mass of a unit-density Euclidean $n$-ball `Metric.closedBall c r` (`0 ≤ r`). -/
theorem manifoldCenteredMass_closedBall_euclidean {n : ℕ} (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 ≤ r) :
    manifoldCenteredMass .euclidean n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) =
      unitBallVolConst n * r ^ n :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _
    (mul_nonneg (unitBallVolConst_pos n).le (pow_nonneg hr n))
    (manifoldIntegralVec_closedBall_euclidean c hr)

/-- Nonvanishing of `manifoldMassVec` on a Euclidean $n$-ball (`0 < r`). -/
theorem manifoldMassVec_closedBall_euclidean_ne_zero {n : ℕ} (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 < r) :
    manifoldMassVec .euclidean n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _ (mul_pos (unitBallVolConst_pos n) (pow_pos hr n))
    (manifoldIntegralVec_closedBall_euclidean c hr.le)

/-- Mass center of a unit-density Euclidean $n$-ball `Metric.closedBall c r` (`0 < r`) is `c`. -/
theorem manifoldMassCenter_closedBall_euclidean {n : ℕ} (c : ModelSpace .euclidean n)
    {r : ℝ} (hr : 0 < r) :
    (manifoldMassVec .euclidean n (Metric.closedBall c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_closedBall_euclidean_ne_zero c hr) = c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _
    (mul_pos (unitBallVolConst_pos n) (pow_pos hr n))
    (manifoldIntegralVec_closedBall_euclidean c hr.le) _

/-! ### 2. Non-Euclidean Geodesic Balls `Metric.closedBall c r` -/

private lemma basePoint_closedBall_one_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    {r : ℝ} (hr : (G = .spherical ∧ r ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ r)) :
    let p₀ := ModelSpace.basePoint G 1
    μHE[1] (Metric.closedBall p₀ r) ≠ ⊤ ∧
      manifoldTotalMass G 1 (Metric.closedBall p₀ r) 1 = 2 * r ∧
      (∫ q in Metric.closedBall p₀ r, cosX G (dist q p₀) ∂μHE[1]) = 2 * sinX G r := by
  dsimp only; set p₀ := ModelSpace.basePoint G 1
  have hr0 : 0 ≤ r := hr.elim (fun h ↦ h.2.1) (fun h ↦ h.2)
  set D : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Icc (-r) r
  have hval_eq : (fun v : Fin 1 → ℝ ↦ (stdParamModel G 1 v).val) = stdParam G 1 :=
    funext (val_stdParamModel G 1)
  have hpv_one : ∀ u : Fin 1 → ℝ, paramVolumeElem G (jacobianMatrix (stdParam G 1) u) = 1 :=
    fun u ↦ by
      cases G <;> [exact False.elim (hG rfl);
        simpa using paramVolumeElem_stdParam_spherical_succ 0 u;
        simpa using paramVolumeElem_stdParam_hyperbolic_succ 0 u]
  have hinj : InjOn (stdParamModel G 1) (Set.univ.pi fun _ ↦ Ioo (-r) r) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hv := congrArg ModelSpace.val heq; rw [val_stdParamModel, val_stdParamModel] at hv
    rcases hr with ⟨rfl, hrI⟩ | ⟨rfl, _⟩
    · have h₁ : u₁ 0 ∈ Ioo (-r) r := hu₁ 0 trivial; have h₂ : u₂ 0 ∈ Ioo (-r) r := hu₂ 0 trivial
      have hsin : Real.sin (u₁ 0) = Real.sin (u₂ 0) := by
        simpa [stdParam_def] using congrArg (fun v : Ambient 1 ↦ v (0 : Fin 1).castSucc) hv
      have hcos : Real.cos (u₁ 0) = Real.cos (u₂ 0) := by
        simpa only [stdParam_def, WithLp.ofLp_toLp, Fin.snoc_last] using
          congrArg (fun v : Ambient 1 ↦ v (Fin.last 1)) hv
      have habs := Real.injOn_cos ⟨abs_nonneg _, (abs_lt.mpr h₁).le.trans hrI.2⟩
        ⟨abs_nonneg _, (abs_lt.mpr h₂).le.trans hrI.2⟩ (by rw [Real.cos_abs, Real.cos_abs, hcos])
      have h0 : u₁ 0 = u₂ 0 := by
        rcases abs_eq_abs.mp habs with h | h
        · exact h
        · rw [h, Real.sin_neg] at hsin
          have hsin0 : Real.sin (u₂ 0) = 0 := by linarith
          have hsin_abs : Real.sin |u₂ 0| = 0 := by
            rcases abs_cases (u₂ 0) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha, hsin0]
          by_contra hne
          have hsp := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr fun hu ↦ hne (by linarith))
            ((abs_lt.mpr h₂).trans_le hrI.2)
          linarith
      ext j; fin_cases j; exact h0
    · ext j; fin_cases j; exact Real.sinh_injective
        (by simpa [stdParam_def] using congrArg (fun v : Ambient 1 ↦ v (0 : Fin 1).castSucc) hv)
  obtain ⟨hmeas_eq, hint_eq⟩ := box_measure_and_setIntegral_eq G (fun _ ↦ -r) (fun _ ↦ r)
    (r := stdParamModel G 1) (hval_eq ▸ contDiff_stdParam G 1)
    (fun u _ ↦ by rw [hval_eq, hpv_one]; exact one_ne_zero) hinj
  have hu_hyp : ∀ u ∈ D, (G = .spherical ∧ |u 0| ≤ Real.pi) ∨ (G = .hyperbolic ∧ True) :=
    fun u hu ↦ hr.elim (fun ⟨h1, _, h3⟩ ↦ Or.inl ⟨h1, (abs_le.mpr (hu 0 trivial)).trans h3⟩)
      (fun ⟨h1, _⟩ ↦ Or.inr ⟨h1, trivial⟩)
  have himg : stdParamModel G 1 '' D = Metric.closedBall p₀ r := by
    ext q; simp only [mem_image, mem_closedBall]
    exact ⟨by rintro ⟨u, hu, rfl⟩; rw [dist_stdParamModel_one_basePoint hG (hu_hyp u hu)]
              exact abs_le.mpr (hu 0 trivial),
      fun hq ↦ let ⟨t, ht_abs, hq_eq⟩ := exists_abs_eq_dist_stdParamModel_one_eq hG q
        ⟨fun _ ↦ t, fun _ _ ↦ abs_le.mp (ht_abs.trans_le hq), hq_eq⟩⟩
  have hmeas_ball : μHE[1] (Metric.closedBall p₀ r) = ENNReal.ofReal (2 * r) := by
    rw [← himg, hmeas_eq, show (∫⁻ u in D, ENNReal.ofReal (paramVolumeElem G
      (jacobianMatrix (fun v ↦ (stdParamModel G 1 v).val) u))) = volume D by simp [hpv_one],
      volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc, sub_neg_eq_add, two_mul]
  refine ⟨by rw [hmeas_ball]; exact ENNReal.ofReal_ne_top,
    manifoldTotalMass_one_of_measure (by positivity) hmeas_ball, ?_⟩
  rw [← himg, hint_eq,
    show (∫ u in D, paramVolumeElem G (jacobianMatrix (fun v ↦ (stdParamModel G 1 v).val) u) •
        cosX G (dist (stdParamModel G 1 u) p₀)) = ∫ u in D, (∏ i : Fin 1, cosX G (u i)) from
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u hu ↦ by
        rw [hval_eq, hpv_one, one_smul, dist_stdParamModel_one_basePoint hG (hu_hyp u hu),
          cosX_abs, Fin.prod_univ_one],
    volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun _ (t : ℝ) ↦ cosX G t),
    Fin.prod_univ_one, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_sinX G x) ((continuous_cosX G).intervalIntegrable (-r) r),
    sinX_neg]
  ring

private def polarBallUpper (m : ℕ) (r : ℝ) : Fin (m + 1) → ℝ := Fin.cases r (angularUpper m)

private lemma basePoint_closedBall_succ_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : (G = .spherical ∧ r ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ r)) :
    let p₀ := ModelSpace.basePoint G (m + 1)
    μHE[m + 1] (Metric.closedBall p₀ r) ≠ ⊤ ∧
      manifoldTotalMass G (m + 1) (Metric.closedBall p₀ r) 1 =
        unitBallVolConst (m + 1) * ∫ φ in (0 : ℝ)..r, ((m + 1 : ℕ) : ℝ) * sinX G φ ^ m ∧
      (∫ q in Metric.closedBall p₀ r, cosX G (dist q p₀) ∂μHE[m + 1]) =
        unitBallVolConst (m + 1) * sinX G r ^ (m + 1) := by
  dsimp only; set p₀ := ModelSpace.basePoint G (m + 1)
  have hr0 : 0 ≤ r := hr.elim (fun h ↦ h.2.1) (fun h ↦ h.2)
  set D : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun i ↦ Icc 0 (polarBallUpper m r i)
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hval_eq : (fun v : Fin (m + 1) → ℝ ↦ (stdParamModel G (m + 1) v).val) =
      stdParam G (m + 1) := funext (val_stdParamModel G (m + 1))
  have hpv_on_D : ∀ u ∈ D, paramVolumeElem G (jacobianMatrix (stdParam G (m + 1)) u) =
      sinX G (u 0) ^ m * ∏ j : Fin m, Real.sin (u j.succ) ^ (m - 1 - j.1) := by
    intro u hu; have hu0 : u 0 ∈ Icc 0 r := hu 0 trivial
    have hjs : ∀ j : Fin m, m - 1 - j.1 ≠ 0 → u j.succ ∈ Icc 0 Real.pi := fun j hj ↦ by
      have hmem : u j.succ ∈ Icc 0 (angularUpper m j) := hu j.succ trivial
      rwa [angularUpper_def, ite_eq_right_iff.mpr fun h ↦ by omega] at hmem
    rcases hr with ⟨rfl, hrI⟩ | ⟨rfl, _⟩
    · rw [sinX_spherical]
      exact paramVolumeElem_stdParam_spherical_of_mem_Icc ⟨hu0.1, hu0.2.trans hrI.2⟩ hjs
    · rw [sinX_hyperbolic]
      exact paramVolumeElem_stdParam_hyperbolic_of_nonneg_mem_Icc hu0.1 hjs
  have hsin0_pos : ∀ t ∈ Ioo 0 r, 0 < sinX G t := fun t ht ↦ by
    rcases hr with ⟨rfl, hrI⟩ | ⟨rfl, _⟩
    · rw [sinX_spherical]; exact Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hrI.2)
    · rw [sinX_hyperbolic]; exact Real.sinh_pos_iff.mpr ht.1
  have hpv_ne : ∀ u ∈ Set.univ.pi (fun i ↦ Ioo 0 (polarBallUpper m r i)),
      paramVolumeElem G (jacobianMatrix (fun v ↦ (stdParamModel G (m + 1) v).val) u) ≠ 0 :=
    fun u hu ↦ by
      rw [hval_eq, hpv_on_D u (Set.pi_mono (fun _ _ ↦ Ioo_subset_Icc_self) hu)]
      exact (mul_pos (pow_pos (hsin0_pos _ (hu 0 trivial)) m)
        (prod_sin_angularOpenBox_pos (mem_angularOpenBox.mpr fun j ↦ hu j.succ trivial))).ne'
  have hinj : InjOn (stdParamModel G (m + 1))
      (Set.univ.pi fun i ↦ Ioo 0 (polarBallUpper m r i)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hv := congrArg ModelSpace.val heq; rw [val_stdParamModel, val_stdParamModel] at hv
    have hu₁0 : u₁ 0 ∈ Ioo 0 r := hu₁ 0 trivial; have hu₂0 : u₂ 0 ∈ Ioo 0 r := hu₂ 0 trivial
    have hcos : cosX G (u₁ 0) = cosX G (u₂ 0) := by
      have hl := congrArg (fun v : Ambient (m + 1) ↦ v (Fin.last (m + 1))) hv
      rwa [stdParam_ne_euclidean_last hG, stdParam_ne_euclidean_last hG] at hl
    have h0 : u₁ 0 = u₂ 0 := by
      rcases hr with ⟨rfl, hrI⟩ | ⟨rfl, _⟩
      · exact Real.injOn_cos ⟨hu₁0.1.le, hu₁0.2.le.trans hrI.2⟩
          ⟨hu₂0.1.le, hu₂0.2.le.trans hrI.2⟩ (by simpa using hcos)
      · simp only [cosX_hyperbolic] at hcos
        rw [← Real.arcosh_cosh hu₁0.1.le, hcos, Real.arcosh_cosh hu₂0.1.le]
    have htail := injOn_unitSphereParam_angularOpenBox hm
      (mem_angularOpenBox.mpr fun j ↦ hu₁ j.succ trivial)
      (mem_angularOpenBox.mpr fun j ↦ hu₂ j.succ trivial) <| funext fun i ↦
        mul_left_cancel₀ (hsin0_pos _ hu₁0).ne' (by
          have hi := congrArg (fun v : Ambient (m + 1) ↦ v i.castSucc) hv
          rwa [stdParam_ne_euclidean_castSucc hG, stdParam_ne_euclidean_castSucc hG, ← h0] at hi)
    ext i; exact Fin.cases h0 (fun j ↦ congrFun htail j) i
  obtain ⟨hmeas_eq, hint_eq⟩ := box_measure_and_setIntegral_eq G (fun _ ↦ 0) (polarBallUpper m r)
    (r := stdParamModel G (m + 1)) (hval_eq ▸ contDiff_stdParam G (m + 1)) hpv_ne hinj
  have hu0_hyp : ∀ u ∈ D, (G = .spherical ∧ u 0 ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ u 0) :=
    fun u hu ↦ hr.elim (fun ⟨h1, _, h3⟩ ↦ Or.inl ⟨h1, (hu 0 trivial).1, (hu 0 trivial).2.trans h3⟩)
      (fun ⟨h1, _⟩ ↦ Or.inr ⟨h1, (hu 0 trivial).1⟩)
  have himg : stdParamModel G (m + 1) '' D = Metric.closedBall p₀ r := by
    ext q; simp only [mem_image, mem_closedBall]
    exact ⟨by rintro ⟨u, hu, rfl⟩
              rw [dist_stdParamModel_basePoint_of_ne_euclidean hG (hu0_hyp u hu)]
              exact (hu 0 trivial).2,
      fun hq ↦ let ⟨ψ, hψ, hq_eq⟩ := exists_mem_angularBox_stdParamModel_eq_of_ne_euclidean hG hm q
        ⟨Fin.cons (dist q p₀) ψ,
          fun k _ ↦ Fin.cases ⟨dist_nonneg, hq⟩ (fun j ↦ mem_angularBox.mp hψ j) k, hq_eq⟩⟩
  have hfin_ball : μHE[m + 1] (Metric.closedBall p₀ r) ≠ ⊤ := by
    rw [← himg, hmeas_eq]
    refine setLIntegral_ofReal_ne_top_of_le (C := max 1 (sinX G r) ^ m) hD_meas
      (volume_pi_Icc_lt_top _ _) fun u hu ↦ ?_
    rw [hval_eq, hpv_on_D u hu]
    have hu0 : u 0 ∈ Icc 0 r := hu 0 trivial
    have hs0 : sinX G (u 0) ≤ max 1 (sinX G r) := by
      rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [sinX_spherical]; exact (Real.sin_le_one _).trans (le_max_left _ _)
      · rw [sinX_hyperbolic, sinX_hyperbolic]
        exact (Real.sinh_le_sinh.mpr hu0.2).trans (le_max_right _ _)
    have hs0_nn : 0 ≤ sinX G (u 0) := by
      rcases hr with ⟨rfl, hrI⟩ | ⟨rfl, _⟩
      · rw [sinX_spherical]; exact Real.sin_nonneg_of_mem_Icc ⟨hu0.1, hu0.2.trans hrI.2⟩
      · rw [sinX_hyperbolic]; exact Real.sinh_nonneg_iff.mpr hu0.1
    exact (mul_le_mul_of_nonneg_left (prod_sin_pow_le_one _ _ _)
      (pow_nonneg hs0_nn m)).trans ((mul_one _).le.trans (pow_le_pow_left₀ hs0_nn hs0 m))
  have hprod_eval : ∀ g₀ : ℝ → ℝ,
      (∫ u in D, g₀ (u 0) * ∏ j : Fin m, Real.sin (u j.succ) ^ (m - 1 - j.1)) =
        (∫ φ in (0 : ℝ)..r, g₀ φ) * (((m : ℝ) + 1) * unitBallVolConst (m + 1)) := fun g₀ ↦ by
    let fac : Fin (m + 1) → ℝ → ℝ := Fin.cases g₀ (fun j x ↦ Real.sin x ^ (m - 1 - j.1))
    have hang := setIntegral_angularBox_jacobian hm
    rw [angularBox_def, volume_pi, Measure.restrict_pi_pi,
      MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun j (x : ℝ) ↦ Real.sin x ^ (m - 1 - j.1))] at hang
    rw [show (fun u : Fin (m + 1) → ℝ ↦
        g₀ (u 0) * ∏ j : Fin m, Real.sin (u j.succ) ^ (m - 1 - j.1)) =
        fun u ↦ ∏ k : Fin (m + 1), fac k (u k) by ext u; rw [Fin.prod_univ_succ]; rfl,
      show D = Set.univ.pi fun i ↦ Icc 0 (polarBallUpper m r i) from rfl,
      volume_pi, Measure.restrict_pi_pi,
      MeasureTheory.integral_fin_nat_prod_eq_prod fac, Fin.prod_univ_succ]
    simp only [fac, polarBallUpper, Fin.cases_zero, Fin.cases_succ]
    rw [hang, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr0]
  refine ⟨hfin_ball, ?_, ?_⟩
  · rw [manifoldTotalMass_def, ← himg, hint_eq,
      show (∫ u in D, paramVolumeElem G
          (jacobianMatrix (fun v ↦ (stdParamModel G (m + 1) v).val) u) •
          (1 : ModelSpace G (m + 1) → ℝ) (stdParamModel G (m + 1) u)) =
          ∫ u in D, sinX G (u 0) ^ m * ∏ j : Fin m, Real.sin (u j.succ) ^ (m - 1 - j.1) from
        setIntegral_congr_fun hD_meas fun u hu ↦ by simp [hpv_on_D u hu],
      hprod_eval (fun φ ↦ sinX G φ ^ m), intervalIntegral.integral_const_mul]
    push_cast; ring
  · rw [← himg, hint_eq,
      show (∫ u in D, paramVolumeElem G
          (jacobianMatrix (fun v ↦ (stdParamModel G (m + 1) v).val) u) •
          cosX G (dist (stdParamModel G (m + 1) u) p₀)) =
          ∫ u in D, (cosX G (u 0) * sinX G (u 0) ^ m) *
            ∏ j : Fin m, Real.sin (u j.succ) ^ (m - 1 - j.1) from
        setIntegral_congr_fun hD_meas fun u hu ↦ by
          rw [hval_eq, hpv_on_D u hu,
            dist_stdParamModel_basePoint_of_ne_euclidean hG (hu0_hyp u hu), smul_eq_mul]; ring,
      hprod_eval (fun φ ↦ cosX G φ * sinX G φ ^ m), integral_cosX_mul_sinX_pow]
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]

private lemma closedBall_nonEuclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    {n : ℕ} (hn : 1 ≤ n) (c : ModelSpace G n) {r : ℝ}
    (hr : (G = .spherical ∧ r ∈ Icc 0 Real.pi) ∨ (G = .hyperbolic ∧ 0 ≤ r)) :
    manifoldTotalMass G n (Metric.closedBall c r) 1 =
        unitBallVolConst n * ∫ φ in (0 : ℝ)..r, (n : ℝ) * sinX G φ ^ (n - 1) ∧
      manifoldIntegralVec G n (Metric.closedBall c r) 1 =
        (unitBallVolConst n * sinX G r ^ n) • c.val := by
  obtain ⟨g, rfl⟩ := exists_isometryEquiv_basePoint_eq c
  rw [← image_closedBall_isometryEquiv, manifoldTotalMass_image_isometryEquiv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbase : μHE[m + 1] (Metric.closedBall (ModelSpace.basePoint G (m + 1)) r) ≠ ⊤ ∧
      manifoldTotalMass G (m + 1) (Metric.closedBall (ModelSpace.basePoint G (m + 1)) r) 1 =
        unitBallVolConst (m + 1) * ∫ φ in (0 : ℝ)..r, ((m + 1 : ℕ) : ℝ) * sinX G φ ^ m ∧
      (∫ q in Metric.closedBall (ModelSpace.basePoint G (m + 1)) r,
          cosX G (dist q (ModelSpace.basePoint G (m + 1))) ∂μHE[m + 1]) =
        unitBallVolConst (m + 1) * sinX G r ^ (m + 1) := by
    cases m with
    | zero =>
        obtain ⟨hfin, htot, hcos⟩ := basePoint_closedBall_one_nonEuclidean hG hr
        refine ⟨hfin, ?_, ?_⟩
        · rw [htot]; simp [unitBallVolConst_one]
        · rw [hcos]; simp [unitBallVolConst_one]
    | succ k =>
        exact basePoint_closedBall_succ_nonEuclidean hG (Nat.succ_le_succ (Nat.zero_le k)) hr
  refine ⟨?_, manifoldIntegralVec_image_isometryEquiv_eq_smul g ?_⟩
  · rw [Nat.add_sub_cancel, show (fun x ↦ (1 : ModelSpace G (m + 1) → ℝ) (g x)) = 1 from rfl,
      hbase.2.1]
  · rw [show (fun x ↦ (1 : ModelSpace G (m + 1) → ℝ) (g x)) = 1 from rfl,
      manifoldIntegralVec_eq_integral_cosX_smul_of_pointInvolution
        (pointInvolution_image_closedBall _ r) Metric.isBounded_closedBall hbase.1, hbase.2.2]

/-- Total mass of a unit-density spherical $n$-ball `Metric.closedBall c r` (`0 ≤ r ≤ π`). -/
theorem manifoldTotalMass_closedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    manifoldTotalMass .spherical n (Metric.closedBall c r) 1 =
      unitBallVolConst n * ∫ φ in (0 : ℝ)..r, (n : ℝ) * Real.sin φ ^ (n - 1) := by
  simpa only [sinX_spherical] using
    (closedBall_nonEuclidean (by decide) hn c (Or.inl ⟨rfl, hr0, hrpi⟩)).1

/-- Ambient integral vector of `Metric.closedBall c r` on $\mathbb{S}^n$ (`0 ≤ r ≤ π`). -/
theorem manifoldIntegralVec_closedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    manifoldIntegralVec .spherical n (Metric.closedBall c r) 1 =
      (unitBallVolConst n * Real.sin r ^ n) • c.val := by
  simpa only [sinX_spherical] using
    (closedBall_nonEuclidean (by decide) hn c (Or.inl ⟨rfl, hr0, hrpi⟩)).2

/-- Centered mass of `Metric.closedBall c r` on $\mathbb{S}^n$ (`1 ≤ n`, `0 ≤ r ≤ π`). -/
theorem manifoldCenteredMass_closedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    manifoldCenteredMass .spherical n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) =
      unitBallVolConst n * Real.sin r ^ n :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _
    (mul_nonneg (unitBallVolConst_pos n).le
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hr0, hrpi⟩) n))
    (manifoldIntegralVec_closedBall_spherical hn c hr0 hrpi)

/-- Nonvanishing of `manifoldMassVec` on a spherical $n$-ball (`0 < r < π`). -/
theorem manifoldMassVec_closedBall_spherical_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    manifoldMassVec .spherical n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _
    (mul_pos (unitBallVolConst_pos n) (pow_pos (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi) n))
    (manifoldIntegralVec_closedBall_spherical hn c hr0.le hrpi.le)

/-- Mass center of `Metric.closedBall c r` on $\mathbb{S}^n$ (`0 < r < π`) equals `c`. -/
theorem manifoldMassCenter_closedBall_spherical {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi) :
    (manifoldMassVec .spherical n (Metric.closedBall c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_closedBall_spherical_ne_zero hn c hr0 hrpi) = c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _
    (mul_pos (unitBallVolConst_pos n) (pow_pos (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi) n))
    (manifoldIntegralVec_closedBall_spherical hn c hr0.le hrpi.le) _

/-- At `r = π`, `Metric.closedBall c Real.pi` on $\mathbb{S}^n$ has zero material vector. -/
theorem manifoldMassVec_closedBall_spherical_pi {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) :
    manifoldMassVec .spherical n (Metric.closedBall c Real.pi) 1 (fun _ _ ↦ zero_le_one) = 0 := by
  apply MaterialVec.ext
  rw [vec_manifoldMassVec, manifoldIntegralVec_closedBall_spherical hn c Real.pi_pos.le le_rfl,
    Real.sin_pi, zero_pow (by omega), mul_zero, zero_smul, MaterialVec.vec_zero]

/-- At `r = π`, the centered mass of `Metric.closedBall c Real.pi` vanishes. -/
theorem manifoldCenteredMass_closedBall_spherical_pi {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) :
    manifoldCenteredMass .spherical n (Metric.closedBall c Real.pi) 1
      (fun _ _ ↦ zero_le_one) = 0 := by
  rw [manifoldCenteredMass_closedBall_spherical hn c Real.pi_pos.le le_rfl, Real.sin_pi,
    zero_pow (by omega), mul_zero]

/-- Every geodesic closed ball of radius `r ≥ π` on $\mathbb{S}^n$ equals `Set.univ`. -/
theorem closedBall_spherical_eq_univ_of_pi_le {n : ℕ} (c : ModelSpace .spherical n) {r : ℝ}
    (hr : Real.pi ≤ r) : Metric.closedBall c r = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun q ↦
    Metric.mem_closedBall.mpr ((ModelSpace.dist_spherical_mem_Icc q c).2.trans hr)

/-- Every spherical ball of radius `r ≥ π` coincides with `Metric.closedBall c Real.pi`. -/
theorem closedBall_spherical_eq_closedBall_pi_of_pi_le {n : ℕ} (c : ModelSpace .spherical n)
    {r : ℝ} (hr : Real.pi ≤ r) : Metric.closedBall c r = Metric.closedBall c Real.pi := by
  rw [closedBall_spherical_eq_univ_of_pi_le c hr, closedBall_spherical_eq_univ_of_pi_le c le_rfl]

/-- For every `r ≥ π`, the spherical geodesic ball `Metric.closedBall c r` has zero material
vector (so it has no mass center, refuting `π < r < 2π` odd-`n` minus-center remarks). -/
theorem manifoldMassVec_closedBall_spherical_of_pi_le {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr : Real.pi ≤ r) :
    manifoldMassVec .spherical n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) = 0 := by
  have hvec := congrArg MaterialVec.vec (manifoldMassVec_closedBall_spherical_pi hn c)
  rw [vec_manifoldMassVec, MaterialVec.vec_zero] at hvec
  apply MaterialVec.ext
  rw [vec_manifoldMassVec, closedBall_spherical_eq_closedBall_pi_of_pi_le c hr, hvec,
    MaterialVec.vec_zero]

/-- For every `r ≥ π`, the centered mass of `Metric.closedBall c r` on $\mathbb{S}^n$ is `0`. -/
theorem manifoldCenteredMass_closedBall_spherical_of_pi_le {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .spherical n) {r : ℝ} (hr : Real.pi ≤ r) :
    manifoldCenteredMass .spherical n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) = 0 := by
  rw [manifoldCenteredMass_def, manifoldMassVec_closedBall_spherical_of_pi_le hn c hr,
    MaterialVec.mass_zero]

/-- **Counterexample (`n = 3`, `r = 3π / 2`)**: for `π < r < 2π` and odd `n`, the spherical
ball covers $\mathbb{S}^3$, has zero material vector and centered mass, and has no mass center. -/
theorem spherical_closedBall_obtuse_pi_counterexample :
    let c := ModelSpace.basePoint .spherical 3
    let r := 3 * Real.pi / 2
    Real.pi < r ∧ r < 2 * Real.pi ∧ Odd (3 : ℕ) ∧
      Metric.closedBall c r = Set.univ ∧
      manifoldMassVec .spherical 3 (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) = 0 ∧
      manifoldCenteredMass .spherical 3 (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) = 0 ∧
      ¬ ∃ (hne : manifoldMassVec .spherical 3 (Metric.closedBall c r) 1
            (fun _ _ ↦ zero_le_one) ≠ 0),
          (manifoldMassVec .spherical 3 (Metric.closedBall c r) 1
            (fun _ _ ↦ zero_le_one)).toModelSpace hne = antipodalIsometry 3 c := by
  dsimp only
  have hpi : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hv0 := manifoldMassVec_closedBall_spherical_of_pi_le (by decide)
    (ModelSpace.basePoint .spherical 3) hpi
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ⟨1, rfl⟩,
    closedBall_spherical_eq_univ_of_pi_le _ hpi, hv0,
    manifoldCenteredMass_closedBall_spherical_of_pi_le (by decide) _ hpi, ?_⟩
  rintro ⟨hne, -⟩
  exact hne hv0

/-- Total mass of a unit-density hyperbolic $n$-ball `Metric.closedBall c r` (`0 ≤ r`). -/
theorem manifoldTotalMass_closedBall_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .hyperbolic n (Metric.closedBall c r) 1 =
      unitBallVolConst n * ∫ φ in (0 : ℝ)..r, (n : ℝ) * Real.sinh φ ^ (n - 1) := by
  simpa only [sinX_hyperbolic] using
    (closedBall_nonEuclidean (by decide) hn c (Or.inr ⟨rfl, hr⟩)).1

/-- Ambient integral vector of `Metric.closedBall c r` in $\mathbb{H}^n$ (`0 ≤ r`). -/
theorem manifoldIntegralVec_closedBall_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 ≤ r) :
    manifoldIntegralVec .hyperbolic n (Metric.closedBall c r) 1 =
      (unitBallVolConst n * Real.sinh r ^ n) • c.val := by
  simpa only [sinX_hyperbolic] using
    (closedBall_nonEuclidean (by decide) hn c (Or.inr ⟨rfl, hr⟩)).2

/-- Centered mass of `Metric.closedBall c r` in $\mathbb{H}^n$ (`1 ≤ n`, `0 ≤ r`). -/
theorem manifoldCenteredMass_closedBall_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 ≤ r) :
    manifoldCenteredMass .hyperbolic n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) =
      unitBallVolConst n * Real.sinh r ^ n :=
  manifoldCenteredMass_eq_of_integralVec_nonneg _
    (mul_nonneg (unitBallVolConst_pos n).le (pow_nonneg (Real.sinh_nonneg_iff.mpr hr) n))
    (manifoldIntegralVec_closedBall_hyperbolic hn c hr)

/-- Nonvanishing of `manifoldMassVec` on a hyperbolic $n$-ball (`0 < r`). -/
theorem manifoldMassVec_closedBall_hyperbolic_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 < r) :
    manifoldMassVec .hyperbolic n (Metric.closedBall c r) 1 (fun _ _ ↦ zero_le_one) ≠ 0 :=
  manifoldMassVec_ne_zero_of_integralVec_pos _
    (mul_pos (unitBallVolConst_pos n) (pow_pos (Real.sinh_pos_iff.mpr hr) n))
    (manifoldIntegralVec_closedBall_hyperbolic hn c hr.le)

/-- Mass center of `Metric.closedBall c r` in $\mathbb{H}^n$ (`0 < r`) equals `c`. -/
theorem manifoldMassCenter_closedBall_hyperbolic {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace .hyperbolic n) {r : ℝ} (hr : 0 < r) :
    (manifoldMassVec .hyperbolic n (Metric.closedBall c r) 1
      (fun _ _ ↦ zero_le_one)).toModelSpace
      (manifoldMassVec_closedBall_hyperbolic_ne_zero hn c hr) = c :=
  toModelSpace_manifoldMassVec_eq_of_integralVec_pos _
    (mul_pos (unitBallVolConst_pos n) (pow_pos (Real.sinh_pos_iff.mpr hr) n))
    (manifoldIntegralVec_closedBall_hyperbolic hn c hr.le) _

/-! ### 3. Explicit $B^k(r)$ Table Rows (`k = 1, 2, 3`) -/

/-- Euclidean $B^1(r)$ total and centered mass equal `2 * r`. -/
theorem closedBall_dim_one_euclidean (c : ModelSpace .euclidean 1) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .euclidean 1 (Metric.closedBall c r) 1 = 2 * r ∧
      manifoldCenteredMass .euclidean 1 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * r := by
  simp [manifoldTotalMass_closedBall_euclidean c hr, manifoldCenteredMass_closedBall_euclidean c hr]

/-- Spherical $B^1(r)$ (`0 ≤ r ≤ π`): total mass `2 * r` and centered mass `2 * sin r`. -/
theorem closedBall_dim_one_spherical (c : ModelSpace .spherical 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    manifoldTotalMass .spherical 1 (Metric.closedBall c r) 1 = 2 * r ∧
      manifoldCenteredMass .spherical 1 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.sin r := by
  simp [manifoldTotalMass_closedBall_spherical le_rfl c hr0 hrpi,
    manifoldCenteredMass_closedBall_spherical le_rfl c hr0 hrpi]

/-- Hyperbolic $B^1(r)$ (`0 ≤ r`): total mass `2 * r` and centered mass `2 * sinh r`. -/
theorem closedBall_dim_one_hyperbolic (c : ModelSpace .hyperbolic 1) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .hyperbolic 1 (Metric.closedBall c r) 1 = 2 * r ∧
      manifoldCenteredMass .hyperbolic 1 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = 2 * Real.sinh r := by
  simp [manifoldTotalMass_closedBall_hyperbolic le_rfl c hr,
    manifoldCenteredMass_closedBall_hyperbolic le_rfl c hr]

/-- Euclidean $B^2(r)$ total and centered mass equal `π * r ^ 2`. -/
theorem closedBall_dim_two_euclidean (c : ModelSpace .euclidean 2) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .euclidean 2 (Metric.closedBall c r) 1 = Real.pi * r ^ 2 ∧
      manifoldCenteredMass .euclidean 2 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = Real.pi * r ^ 2 := by
  simp [manifoldTotalMass_closedBall_euclidean c hr, manifoldCenteredMass_closedBall_euclidean c hr]

/-- Spherical $B^2(r)$ (`0 ≤ r ≤ π`): total `4 π sin(r / 2)^2`, centered `π sin r^2`. -/
theorem closedBall_dim_two_spherical (c : ModelSpace .spherical 2) {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    manifoldTotalMass .spherical 2 (Metric.closedBall c r) 1 =
        4 * Real.pi * Real.sin (r / 2) ^ 2 ∧
      manifoldCenteredMass .spherical 2 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = Real.pi * Real.sin r ^ 2 := by
  refine ⟨?_, by simp [manifoldCenteredMass_closedBall_spherical (by decide) c hr0 hrpi]⟩
  rw [manifoldTotalMass_closedBall_spherical (by decide) c hr0 hrpi, unitBallVolConst_two]
  have hhalf : 1 - Real.cos r = 2 * Real.sin (r / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (r / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
    linarith [Real.sin_sq_add_cos_sq (r / 2)]
  rw [show (∫ φ in (0 : ℝ)..r, ((2 : ℕ) : ℝ) * Real.sin φ ^ (2 - 1)) = 2 * (1 - Real.cos r) by
    simp [integral_sin], hhalf]; ring

/-- Hyperbolic $B^2(r)$ (`0 ≤ r`): total `4 π sinh(r / 2)^2`, centered `π sinh r^2`. -/
theorem closedBall_dim_two_hyperbolic (c : ModelSpace .hyperbolic 2) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .hyperbolic 2 (Metric.closedBall c r) 1 =
        4 * Real.pi * Real.sinh (r / 2) ^ 2 ∧
      manifoldCenteredMass .hyperbolic 2 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = Real.pi * Real.sinh r ^ 2 := by
  refine ⟨?_, by simp [manifoldCenteredMass_closedBall_hyperbolic (by decide) c hr]⟩
  rw [manifoldTotalMass_closedBall_hyperbolic (by decide) c hr, unitBallVolConst_two]
  have hint : (∫ φ in (0 : ℝ)..r, ((2 : ℕ) : ℝ) * Real.sinh φ ^ (2 - 1)) =
      2 * (Real.cosh r - 1) := by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_cosh x)
      (Real.continuous_sinh.intervalIntegrable 0 r), Real.cosh_zero]
  have hhalf : Real.cosh r - 1 = 2 * Real.sinh (r / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (r / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
  rw [hint, hhalf]; ring

/-- Euclidean $B^3(r)$ total and centered mass equal `(4 * π / 3) * r ^ 3`. -/
theorem closedBall_dim_three_euclidean (c : ModelSpace .euclidean 3) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .euclidean 3 (Metric.closedBall c r) 1 = 4 * Real.pi / 3 * r ^ 3 ∧
      manifoldCenteredMass .euclidean 3 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi / 3 * r ^ 3 := by
  simp [manifoldTotalMass_closedBall_euclidean c hr, manifoldCenteredMass_closedBall_euclidean c hr]

/-- Spherical $B^3(r)$ (`0 ≤ r ≤ π`): total `2 π (r - sin r cos r)`, centered `4π/3 sin r^3`. -/
theorem closedBall_dim_three_spherical (c : ModelSpace .spherical 3) {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    manifoldTotalMass .spherical 3 (Metric.closedBall c r) 1 =
        2 * Real.pi * (r - Real.sin r * Real.cos r) ∧
      manifoldCenteredMass .spherical 3 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi / 3 * Real.sin r ^ 3 := by
  refine ⟨?_, by simp [manifoldCenteredMass_closedBall_spherical (by decide) c hr0 hrpi]⟩
  rw [manifoldTotalMass_closedBall_spherical (by decide) c hr0 hrpi, unitBallVolConst_three,
    show (3 - 1 : ℕ) = 2 from rfl, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ ↦ (3 : ℝ) / 2 * (φ - Real.sin φ * Real.cos φ))
      (fun x _ ↦ (((hasDerivAt_id x).sub
        ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))).const_mul ((3 : ℝ) / 2)).congr_deriv
        (by push_cast; linear_combination -((3 : ℝ) / 2) * Real.sin_sq_add_cos_sq x))
      ((by continuity : Continuous fun φ : ℝ ↦ ((3 : ℕ) : ℝ) *
        Real.sin φ ^ 2).intervalIntegrable 0 r)]
  simp only [Real.sin_zero, zero_mul, sub_zero, mul_zero]; ring

/-- Hyperbolic $B^3(r)$ (`0 ≤ r`): total `2 π (sinh r cosh r - r)`, centered `4π/3 sinh r^3`. -/
theorem closedBall_dim_three_hyperbolic (c : ModelSpace .hyperbolic 3) {r : ℝ} (hr : 0 ≤ r) :
    manifoldTotalMass .hyperbolic 3 (Metric.closedBall c r) 1 =
        2 * Real.pi * (Real.sinh r * Real.cosh r - r) ∧
      manifoldCenteredMass .hyperbolic 3 (Metric.closedBall c r) 1
        (fun _ _ ↦ zero_le_one) = 4 * Real.pi / 3 * Real.sinh r ^ 3 := by
  refine ⟨?_, by simp [manifoldCenteredMass_closedBall_hyperbolic (by decide) c hr]⟩
  rw [manifoldTotalMass_closedBall_hyperbolic (by decide) c hr, unitBallVolConst_three,
    show (3 - 1 : ℕ) = 2 from rfl, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ ↦ (3 : ℝ) / 2 * (Real.sinh φ * Real.cosh φ - φ))
      (fun x _ ↦ ((((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).sub
        (hasDerivAt_id x)).const_mul ((3 : ℝ) / 2)).congr_deriv
        (by push_cast; linear_combination ((3 : ℝ) / 2) * Real.cosh_sq_sub_sinh_sq x))
      ((by continuity : Continuous fun φ : ℝ ↦ ((3 : ℕ) : ℝ) *
        Real.sinh φ ^ 2).intervalIntegrable 0 r)]
  simp only [Real.sinh_zero, zero_mul, sub_zero, mul_zero]; ring

end Papers.arxiv_2412_03080
