module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Li, Yannan Liu, Jian Lu,
   "Existence of solutions to the generalized dual Minkowski problem", arXiv:2404.01962,
   https://arxiv.org/abs/2404.01962. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01962.Basic
public import Papers.arxiv_2404_01962.NegativeQ
public import Papers.arxiv_2404_01962.PositiveQ
public import Papers.arxiv_2404_01962.ZeroQ

import PaperLib.Geometry.Convex.OrthogonalGroup
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Unconditional Intended-Domain Non-Vacuity Witnesses (`arXiv:2404.01962`)

This module proves unconditional, non-degenerate joint-hypothesis witness theorems on `ℝ^2`
(`EuclideanSpace ℝ (Fin 2)`) for all four main existence theorems (`thm1`, `thm2`, `thm3`, `thm4`)
of `arXiv:2404.01962`: *Existence of solutions to the generalized dual Minkowski problem* by
Mingyang Li, Yannan Liu, and Jian Lu.

## Main declarations

- `Papers.arxiv_2404_01962.nonvacuity_thm1_existence_one_lt_q_lt_n`
- `Papers.arxiv_2404_01962.nonvacuity_thm2_iff_zero_lt_q_le_one`
- `Papers.arxiv_2404_01962.nonvacuity_thm3_iff_zeroQ`
- `Papers.arxiv_2404_01962.nonvacuity_thm4_iff_negQ`
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

section NonvacuityWitnesses

private lemma isStarBody_unitBall_fin2 :
    Convex.IsStarBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Convex.isStarBody_of_isCompact_convex (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one))

private lemma isOriginSymmetricSet_unitBall_fin2 :
    IsOriginSymmetricSet (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isOriginSymmetricSet_iff]
  intro x hx
  simpa using hx

private lemma isEvenSphereMeasure_toSphere_fin2 :
    ConvexBody.IsEvenSphereMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  let negL : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have hmap := LinearIsometryEquiv.map_toSphere negL
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  rw [negL.measurePreserving.map_eq] at hmap
  have hsph : (Subtype.map negL
      fun x (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦ by simpa using hx) =
      (Neg.neg : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext u
    rfl
  rw [hsph] at hmap
  exact ConvexBody.isEvenSphereMeasure_iff.mpr hmap

private lemma toSphere_real_ball_pos_fin2
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {ε : ℝ} (hε : 0 < ε) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real (ball x ε) := by
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (ball 0 1) := by
    refine ENNReal.toReal_pos ?_ (measure_ball_lt_top).ne
    exact isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)
  have hbd_pos : 0 < (Measure.toSphereBallBound
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ε : ℝ) :=
    NNReal.coe_pos.mpr (Measure.toSphereBallBound_pos _ ε)
  have hle := Measure.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hε x
  exact (mul_pos hbd_pos hball_pos).trans_le hle

private lemma notConcentratedClosedHemisphere_toSphere_fin2 :
    NotConcentratedClosedHemisphere
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  rw [notConcentratedClosedHemisphere_def]
  intro v hzero
  have hv_mem : v ∈ Metric.openHemisphere v.1 := by
    rw [Metric.mem_openHemisphere, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
    exact zero_lt_one
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (Metric.isOpen_openHemisphere v.1) v hv_mem
  have hpos := toSphere_real_ball_pos_fin2 v hε
  have hle : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real (ball v ε) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real
        (Metric.openHemisphere v.1) :=
    measureReal_mono hball
  have h0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real
      (Metric.openHemisphere v.1) = 0 := by
    simp [Measure.real, hzero]
  linarith

private lemma satisfiesSubspaceMass_toSphere_fin2 :
    SatisfiesSubspaceMass (3 / 2 : ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hgreat : NotConcentratedGreatSubsphere σ :=
    notConcentratedClosedHemisphere_toSphere_fin2.notConcentratedGreatSubsphere
  rw [satisfiesSubspaceMass_def]
  refine ⟨hgreat.measureReal_univ_pos, fun W hbot htop ↦ ?_⟩
  have hW_null : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (W : Set _) = 0 :=
    Measure.addHaar_submodule volume W htop
  have hae_vol : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x ∉ (W : Set _) :=
    ae_iff.mpr (by simpa using hW_null)
  have hae_ray := Measure.ae_toSphere_ae_Ioi_of_ae
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) hae_vol
  have hae_sph : ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂σ, u.1 ∉ W := by
    filter_upwards [hae_ray] with u hu huW
    have hfalse : ∀ᵐ t : ℝ ∂volume, t ∉ Ioi (0 : ℝ) := by
      filter_upwards [hu] with t ht ht_pos
      exact ht ht_pos (W.smul_mem t huW)
    have hvol_zero : (volume : Measure ℝ) (Ioi (0 : ℝ)) = 0 := by
      have hset : Ioi (0 : ℝ) = {t : ℝ | ¬ t ∉ Ioi (0 : ℝ)} := by ext t; simp
      rw [hset]
      exact ae_iff.mp hfalse
    have hvol_pos : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
    exact hvol_pos.ne' hvol_zero
  have hzero_W : σ {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | u.1 ∈ W} = 0 := by
    have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | u.1 ∈ W} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | ¬ u.1 ∉ W} := by
      ext u; simp
    rw [hset]
    exact ae_iff.mp hae_sph
  have hreal_W : σ.real {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | u.1 ∈ W} = 0 := by
    simp [Measure.real, hzero_W]
  rw [hreal_W, zero_div]
  have hnt : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr hbot
  have hrank : 0 < Module.finrank ℝ W := Module.finrank_pos
  have hrank_real : (0 : ℝ) < (Module.finrank ℝ W : ℝ) := Nat.cast_pos.mpr hrank
  exact lt_min (by positivity) zero_lt_one

/-- Unconditional non-degenerate intended-domain witness on `ℝ^2` for Theorem 1.1 (`thm1`):
the unit ball `Q` and spherical surface measure `σ` with `q = 3 / 2` jointly satisfy all
hypotheses and yield an origin-symmetric convex body solution `K`. -/
theorem nonvacuity_thm1_existence_one_lt_q_lt_n :
    ∃ (q : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      1 < q ∧ q < (2 : ℝ) ∧ Convex.IsStarBody Q ∧ IsOriginSymmetricSet Q ∧
      IsFiniteMeasure μ ∧ ConvexBody.IsEvenSphereMeasure μ ∧
      SatisfiesSubspaceMass q μ ∧
      (∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        K.IsOriginSymmetric ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Convex.dualCurvatureMeasure q K Q = μ) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hq1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hq2 : (3 / 2 : ℝ) < (2 : ℝ) := by norm_num
  have hQ : Convex.IsStarBody Q := isStarBody_unitBall_fin2
  have hQ_symm : IsOriginSymmetricSet Q := isOriginSymmetricSet_unitBall_fin2
  have hμ_even : ConvexBody.IsEvenSphereMeasure μ := isEvenSphereMeasure_toSphere_fin2
  have hmass : SatisfiesSubspaceMass (3 / 2 : ℝ) μ := satisfiesSubspaceMass_toSphere_fin2
  exact ⟨3 / 2, Q, μ, hq1, hq2, hQ, hQ_symm, inferInstance, hμ_even, hmass,
    thm1_existence_one_lt_q_lt_n hq1 hq2 hQ hQ_symm hμ_even hmass⟩

/-- Unconditional non-degenerate intended-domain witness on `ℝ^2` for Theorem 1.2 (`thm2`):
the unit ball `Q` and spherical surface measure `σ` with `q = 1 / 2` jointly satisfy all
hypotheses and yield an origin-symmetric convex body solution `K`. -/
theorem nonvacuity_thm2_iff_zero_lt_q_le_one :
    ∃ (q : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      0 < q ∧ q ≤ 1 ∧ Convex.IsStarBody Q ∧ IsOriginSymmetricSet Q ∧
      IsFiniteMeasure μ ∧ ConvexBody.IsEvenSphereMeasure μ ∧
      NotConcentratedGreatSubsphere μ ∧
      (∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        K.IsOriginSymmetric ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Convex.dualCurvatureMeasure q K Q = μ) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hQ : Convex.IsStarBody Q := isStarBody_unitBall_fin2
  have hQ_symm : IsOriginSymmetricSet Q := isOriginSymmetricSet_unitBall_fin2
  have hμ_even : ConvexBody.IsEvenSphereMeasure μ := isEvenSphereMeasure_toSphere_fin2
  have hgreat : NotConcentratedGreatSubsphere μ :=
    notConcentratedClosedHemisphere_toSphere_fin2.notConcentratedGreatSubsphere
  exact ⟨1 / 2, Q, μ, hq0, hq1, hQ, hQ_symm, inferInstance, hμ_even, hgreat,
    (thm2_iff_zero_lt_q_le_one hq0 hq1 hQ hQ_symm hμ_even).mpr hgreat⟩

/-- Unconditional non-degenerate intended-domain witness on `ℝ^2` for Theorem 1.3 (`thm3`):
the unit ball `Q` and rescaled spherical surface measure `μ` with `μ(S^1) = vol(Q)` jointly satisfy
all hypotheses and yield an origin-symmetric convex body solution `K` for `q = 0`. -/
theorem nonvacuity_thm3_iff_zeroQ :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      Convex.IsStarBody Q ∧ IsOriginSymmetricSet Q ∧
      IsFiniteMeasure μ ∧ ConvexBody.IsEvenSphereMeasure μ ∧
      NotConcentratedGreatSubsphere μ ∧ μ.real univ = volume.real Q ∧
      (∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        K.IsOriginSymmetric ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Convex.dualCurvatureMeasure 0 K Q = μ) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hQ : Convex.IsStarBody Q := isStarBody_unitBall_fin2
  have hQ_symm : IsOriginSymmetricSet Q := isOriginSymmetricSet_unitBall_fin2
  have hσ_even : ConvexBody.IsEvenSphereMeasure σ := isEvenSphereMeasure_toSphere_fin2
  have hσ_great : NotConcentratedGreatSubsphere σ :=
    notConcentratedClosedHemisphere_toSphere_fin2.notConcentratedGreatSubsphere
  have hσ_pos : 0 < σ.real univ := hσ_great.measureReal_univ_pos
  have hvolQ_pos : 0 < volume.real Q := by
    refine ENNReal.toReal_pos ?_ (measure_closedBall_lt_top).ne
    exact ne_bot_of_gt (lt_of_lt_of_le
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one))
      (measure_mono ball_subset_closedBall))
  set c : ℝ := volume.real Q / σ.real univ
  have hc_pos : 0 < c := div_pos hvolQ_pos hσ_pos
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ENNReal.ofReal c • σ
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ univ)
  have hμ_even : ConvexBody.IsEvenSphereMeasure μ := hσ_even.smul (ENNReal.ofReal c)
  have hμ_great : NotConcentratedGreatSubsphere μ := by
    rw [notConcentratedGreatSubsphere_def] at hσ_great ⊢
    intro W hW hzero
    simp only [μ, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at hzero
    rcases hzero with hc_le | hσ_zero
    · linarith
    · exact hσ_great W hW hσ_zero
  have hvol_eq : μ.real univ = volume.real Q := by
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le]
    exact div_mul_cancel₀ (volume.real Q) hσ_pos.ne'
  exact ⟨Q, μ, hQ, hQ_symm, hμ_fin, hμ_even, hμ_great, hvol_eq,
    (thm3_iff_zeroQ hQ hQ_symm μ hμ_even).mpr ⟨hμ_great, hvol_eq⟩⟩

/-- Unconditional non-degenerate intended-domain witness on `ℝ^2` for Theorem 1.4 (`thm4`):
the unit ball `Q` and spherical surface measure `σ` with `q = -1` jointly satisfy all hypotheses
and yield a centered convex body solution `K`. -/
theorem nonvacuity_thm4_iff_negQ :
    ∃ (q : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      q < 0 ∧ Convex.IsStarBody Q ∧
      IsFiniteMeasure μ ∧ NotConcentratedClosedHemisphere μ ∧
      (∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Convex.dualCurvatureMeasure q K Q = μ) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  have hq : (-1 : ℝ) < 0 := by norm_num
  have hQ : Convex.IsStarBody Q := isStarBody_unitBall_fin2
  have hhem : NotConcentratedClosedHemisphere μ := notConcentratedClosedHemisphere_toSphere_fin2
  exact ⟨-1, Q, μ, hq, hQ, inferInstance, hhem,
    (thm4_iff_negQ hq hQ μ).mpr hhem⟩

end NonvacuityWitnesses

end Papers.arxiv_2404_01962
