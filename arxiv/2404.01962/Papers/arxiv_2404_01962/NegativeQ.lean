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
public import Papers.arxiv_2404_01962.Variational

import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.OrthogonalGroup
import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Case `q < 0` for the Generalized Dual Minkowski Problem (`arXiv:2404.01962`)

This module formalizes Section 5 and Theorem 1.4 of
`arXiv:2404.01962`: *Existence of solutions to the generalized dual Minkowski problem* by
Mingyang Li, Yannan Liu, and Jian Lu. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01962.lemEnt1_nonsymm_entropy_lower_bound_of_sInf_eq_one`
- `Papers.arxiv_2404_01962.lemEnt1_nonsymm_entropy_lower_bound`
- `Papers.arxiv_2404_01962.lem318_dualMixedVolume_negQ_asymp`
- `Papers.arxiv_2404_01962.lem319_exists_minimizer_negQ`
- `Papers.arxiv_2404_01962.hasDerivAt_integral_log_linearPerturb`
- `Papers.arxiv_2404_01962.notConcentratedClosedHemisphere_dualCurvatureMeasure`
- `Papers.arxiv_2404_01962.thm4_iff_negQ`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section `\label{sec5}`
  (Lemmas `\label{lemEnt1}`, and equations `\eqref{minP1}`,
  `\eqref{eq:95}`–`\eqref{eq:105}`) and Section 1 Theorem `\label{thm4}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Auxiliary convex-body, support-function, and spherical-measure lemmas -/

section Helpers

private lemma ne_zero_unitSphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma innerSupportFun_pos_of_zero_mem_interior {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < K.innerSupportFun u.1 := by
  have hK : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
  simpa [Convex.supportFun_eq_innerSupportFun] using hK.supportFun_pos (ne_zero_unitSphere u)

private lemma innerSupportFun_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  obtain ⟨z, hz, hz_eq⟩ := K.exists_mem_inner_eq_innerSupportFun u
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, hw_eq⟩ := (c • K).exists_mem_inner_eq_innerSupportFun u
    rw [← hw_eq]
    have hw' : w ∈ c • (K : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← ConvexBody.coe_smul]
      exact hw
    obtain ⟨y, hy, rfl⟩ := hw'
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun u hy) hc.le
  · have hmem : c • z ∈ c • K := by
      change c • z ∈ (↑(c • K) : Set (EuclideanSpace ℝ (Fin n)))
      rw [ConvexBody.coe_smul]
      exact smul_mem_smul_set hz
    calc c * K.innerSupportFun u = c * ⟪z, u⟫ := by rw [hz_eq]
      _ = ⟪c • z, u⟫ := (real_inner_smul_left z u c).symm
      _ ≤ (c • K).innerSupportFun u := (c • K).inner_le_innerSupportFun u hmem

private lemma zero_mem_interior_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior ((c • K : ConvexBody _) : Set _) := by
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff]
  refine ⟨c * r, mul_pos hc hr, ?_⟩
  intro x hx
  rw [ConvexBody.coe_smul]
  refine ⟨c⁻¹ • x, hrK ?_, smul_inv_smul₀ hc.ne' x⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  have hx' : ‖x‖ ≤ c * r := mem_closedBall_zero_iff.mp hx
  calc c⁻¹ * ‖x‖ ≤ c⁻¹ * (c * r) := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hc.le)
    _ = r := inv_mul_cancel_left₀ hc.ne' r

private lemma sSup_range_innerSupportFun_attained {n : ℕ} [NeZero n]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun x.1 =
        sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          K.innerSupportFun u.1) ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.1 ≤ K.innerSupportFun x.1 := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨x, -, hx_max⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    (Convex.continuous_innerSupportFun_sphere K).continuousOn
  have hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun u.1 ≤ K.innerSupportFun x.1 := fun u ↦ hx_max (mem_univ u)
  have hbdd : BddAbove (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1) := ⟨K.innerSupportFun x.1, by rintro _ ⟨u, rfl⟩; exact hle u⟩
  have heq : K.innerSupportFun x.1 =
      sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        K.innerSupportFun u.1) := by
    refine le_antisymm (le_csSup hbdd (mem_range_self x)) ?_
    refine csSup_le ⟨K.innerSupportFun e₀.1, mem_range_self e₀⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hle u
  exact ⟨x, heq, hle⟩

private lemma sInf_range_innerSupportFun_attained {n : ℕ} [NeZero n]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun x.1 =
        sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          K.innerSupportFun u.1) ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun x.1 ≤ K.innerSupportFun u.1 := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨x, -, hx_min⟩ := isCompact_univ.exists_isMinOn ⟨e₀, mem_univ e₀⟩
    (Convex.continuous_innerSupportFun_sphere K).continuousOn
  have hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun x.1 ≤ K.innerSupportFun u.1 := fun u ↦ hx_min (mem_univ u)
  have hbdd : BddBelow (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1) := ⟨K.innerSupportFun x.1, by rintro _ ⟨u, rfl⟩; exact hle u⟩
  have heq : K.innerSupportFun x.1 =
      sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        K.innerSupportFun u.1) := by
    refine le_antisymm ?_ (csInf_le hbdd (mem_range_self x))
    refine le_csInf ⟨K.innerSupportFun e₀.1, mem_range_self e₀⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hle u
  exact ⟨x, heq, hle⟩

/-- If `x ∈ S^{n-1}` maximizes `K.innerSupportFun` with maximum value `R = K.innerSupportFun x ≥ 0`,
then `R • x ∈ K`. -/
private lemma max_innerSupportFun_smul_mem {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hmax : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun u.1 ≤ K.innerSupportFun x.1)
    (hR : 0 ≤ K.innerSupportFun x.1) :
    K.innerSupportFun x.1 • x.1 ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
  set R := K.innerSupportFun x.1
  obtain ⟨z, hz, hz_eq⟩ := K.exists_mem_inner_eq_innerSupportFun x.1
  have hz_norm : ‖z‖ ≤ R := by
    by_cases hz0 : z = 0
    · simpa [hz0] using hR
    · let u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖z‖⁻¹ • z, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]⟩
      have hin := K.inner_le_innerSupportFun u.1 hz
      have hcalc : ⟪z, u.1⟫ = ‖z‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hz0]
      rw [hcalc] at hin
      exact hin.trans (hmax u)
  have hsq : ‖z - R • x.1‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR, norm_eq_of_mem_sphere x, mul_one,
      real_inner_smul_right, hz_eq]
    nlinarith [norm_nonneg z]
  have hzero : ‖z - R • x.1‖ = 0 := by nlinarith [sq_nonneg ‖z - R • x.1‖]
  have heq : z = R • x.1 := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact heq ▸ hz

private lemma toSphere_real_ball_pos {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {ε : ℝ} (hε : 0 < ε) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real (ball x ε) := by
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) := by
    refine ENNReal.toReal_pos ?_ (measure_ball_lt_top).ne
    exact (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
  have hbd_pos : 0 < (Measure.toSphereBallBound
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ε : ℝ) :=
    NNReal.coe_pos.mpr (Measure.toSphereBallBound_pos _ ε)
  have hle := Measure.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hε x
  exact (mul_pos hbd_pos hball_pos).trans_le hle

private lemma measurePreserving_toHomeomorphSphere {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (Convex.toHomeomorphSphere e)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  refine ⟨(Convex.toHomeomorphSphere e).measurable, ?_⟩
  have hfn : (Convex.toHomeomorphSphere e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Subtype.map e (fun x hx ↦ by simpa using hx) := by
    ext u
    simp [Convex.toHomeomorphSphere_apply]
  rw [hfn, LinearIsometryEquiv.map_toSphere e (volume : Measure (EuclideanSpace ℝ (Fin n))),
    e.measurePreserving.map_eq]

private lemma abs_log_sub_log_le_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  have hle_case : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → Real.log b - Real.log a ≤ b - a := by
    intro a b ha hab
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      _ = (b - a) / a := by field_simp [ha_pos.ne']
      _ ≤ (b - a) / 1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) zero_lt_one ha
      _ = b - a := div_one _
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle_case hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_case hy hyx

end Helpers

/-! ### Section 2: Lemma 5.1 (`lemEnt1`) — Non-symmetric entropy lower bound -/

section LemEnt1

/-- Entropy lower bound for a sequence of centered convex bodies normalized so that
`min_{S^{n-1}} h_{K_k} = 1`, under a finite Borel measure not concentrated in any closed
hemisphere. -/
theorem lemEnt1_nonsymm_entropy_lower_bound_of_sInf_eq_one {n : ℕ} [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedClosedHemisphere μ)
    (K : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K k : Set (EuclideanSpace ℝ (Fin n))))
    (hmin : ∀ k, sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K k).innerSupportFun u.1) = 1) :
    ∃ (φ : ℕ → ℕ) (ε₀ δ₀ : ℝ) (k₀ : ℕ),
      StrictMono φ ∧ ε₀ ∈ Ioo (0 : ℝ) 1 ∧ δ₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k ≥ k₀,
        Real.log ((δ₀ / 2) *
          (sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (K (φ k)).innerSupportFun u.1)) ^ ε₀) ≤
        (μ.real univ)⁻¹ * ∫ u, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have h1_le : ∀ k (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      1 ≤ (K k).innerSupportFun u.1 := fun k u ↦ by
    obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained (K k)
    linarith [hy_le u, hy_eq, hmin k]
  choose x hx_eq hx_max using fun k ↦ sSup_range_innerSupportFun_attained (K k)
  obtain ⟨x₀, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (x k))
  have hunion : (⋃ m : ℕ, Metric.openSphericalCap x₀.1 ((m + 2 : ℝ)⁻¹)) =
      Metric.openHemisphere x₀.1 := by
    ext u
    simp only [mem_iUnion, Metric.mem_openSphericalCap, Metric.mem_openHemisphere]
    constructor
    · rintro ⟨m, hm⟩
      exact lt_trans (by positivity) hm
    · intro hu
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hu
      refine ⟨m, lt_trans ?_ hm⟩
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) (by linarith)
  have hex_cap : ∃ m : ℕ, μ (Metric.openSphericalCap x₀.1 ((m + 2 : ℝ)⁻¹)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : μ (Metric.openHemisphere x₀.1) = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall
    exact (notConcentratedClosedHemisphere_def μ).mp hμ x₀ hzero
  obtain ⟨m₀, hm₀⟩ := hex_cap
  set δ₀ : ℝ := (m₀ + 2 : ℝ)⁻¹
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < 1 := by
    dsimp [δ₀]
    rw [inv_lt_one_iff₀]
    right
    linarith
  set Ω : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Metric.openSphericalCap x₀.1 δ₀
  have hΩ_meas : MeasurableSet Ω := (Metric.isOpen_openSphericalCap x₀.1 δ₀).measurableSet
  have hμ_univ_pos : 0 < μ.real univ := hμ.measureReal_univ_pos
  have hμΩ_pos : 0 < μ.real Ω := ENNReal.toReal_pos hm₀ (measure_lt_top μ Ω).ne
  set mval : ℝ := μ.real Ω / μ.real univ
  have hmval_pos : 0 < mval := div_pos hμΩ_pos hμ_univ_pos
  have hmval_le : mval ≤ 1 := by
    rw [div_le_one hμ_univ_pos]
    exact measureReal_mono (subset_univ Ω)
  set ε₀ : ℝ := mval / 2
  have hε₀_pos : 0 < ε₀ := half_pos hmval_pos
  have hε₀_lt : ε₀ < 1 := by dsimp [ε₀]; linarith
  have hε₀_le_m : ε₀ ≤ mval := by dsimp [ε₀]; linarith
  have hdist_ev : ∀ᶠ k in atTop, dist (x (φ k)) x₀ < δ₀ / 2 :=
    (Metric.tendsto_nhds.mp hφ_tend) (δ₀ / 2) (half_pos hδ₀_pos)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hdist_ev
  refine ⟨φ, ε₀, δ₀, k₀, hφ_mono, ⟨hε₀_pos, hε₀_lt⟩, ⟨hδ₀_pos, hδ₀_lt⟩, fun k hk ↦ ?_⟩
  set R := sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    (K (φ k)).innerSupportFun u.1)
  have hR_eq : (K (φ k)).innerSupportFun (x (φ k)).1 = R := hx_eq (φ k)
  have h1_le_R : 1 ≤ R := by rw [← hR_eq]; exact h1_le (φ k) (x (φ k))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one h1_le_R
  have hmem_K : R • (x (φ k)).1 ∈ (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← hR_eq]
    exact max_innerSupportFun_smul_mem (K (φ k)) (hx_max (φ k)) (by linarith [hR_eq])
  have hlower_on_Ω : ∀ u ∈ Ω, (δ₀ / 2) * R ≤ (K (φ k)).innerSupportFun u.1 := by
    intro u hu
    have hu_gt : δ₀ < ⟪u.1, x₀.1⟫ := Metric.mem_openSphericalCap.mp hu
    have hnorm_diff : ‖(x (φ k)).1 - x₀.1‖ < δ₀ / 2 := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hk₀ k hk
    have hinner_diff : |⟪u.1, (x (φ k)).1 - x₀.1⟫| < δ₀ / 2 := by
      calc |⟪u.1, (x (φ k)).1 - x₀.1⟫|
          ≤ ‖u.1‖ * ‖(x (φ k)).1 - x₀.1‖ := abs_real_inner_le_norm _ _
        _ = ‖(x (φ k)).1 - x₀.1‖ := by rw [norm_eq_of_mem_sphere u, one_mul]
        _ < δ₀ / 2 := hnorm_diff
    have hdot_gt : δ₀ / 2 < ⟪(x (φ k)).1, u.1⟫ := by
      rw [real_inner_comm]
      have hsub : ⟪u.1, (x (φ k)).1⟫ = ⟪u.1, x₀.1⟫ + ⟪u.1, (x (φ k)).1 - x₀.1⟫ := by
        rw [inner_sub_right]; ring
      have hneg := neg_le_of_abs_le hinner_diff.le
      linarith
    calc (δ₀ / 2) * R ≤ ⟪(x (φ k)).1, u.1⟫ * R :=
          mul_le_mul_of_nonneg_right hdot_gt.le hR_pos.le
      _ = ⟪R • (x (φ k)).1, u.1⟫ := by rw [real_inner_smul_left]; ring
      _ ≤ (K (φ k)).innerSupportFun u.1 := (K (φ k)).inner_le_innerSupportFun u.1 hmem_K
  have hlog_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log ((K (φ k)).innerSupportFun u.1)) μ :=
    ((Convex.continuous_innerSupportFun_sphere (K (φ k))).log
      fun u ↦ (innerSupportFun_pos_of_zero_mem_interior (K (φ k)) (h0 (φ k)) u).ne'
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlog_nn : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ Real.log ((K (φ k)).innerSupportFun u.1) :=
    fun u ↦ Real.log_nonneg (h1_le (φ k) u)
  have hsplit : ∫ u in Ω, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ ≤
      ∫ u, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ :=
    setIntegral_le_integral hlog_int (ae_of_all _ hlog_nn)
  have hconst_le : μ.real Ω * Real.log ((δ₀ / 2) * R) ≤
      ∫ u in Ω, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ := by
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Ω))
      hlog_int.integrableOn hΩ_meas fun u hu ↦
        Real.log_le_log (by positivity) (hlower_on_Ω u hu)
    simpa [setIntegral_const, smul_eq_mul] using hmono
  have hstep1 : mval * Real.log ((δ₀ / 2) * R) ≤
      (μ.real univ)⁻¹ * ∫ u, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left (hconst_le.trans hsplit)
      (inv_nonneg.mpr hμ_univ_pos.le)
    simpa [mval, div_eq_inv_mul, mul_assoc] using hmul
  have hlog_δ_neg : Real.log (δ₀ / 2) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have hlog_R_nn : 0 ≤ Real.log R := Real.log_nonneg h1_le_R
  have hstep2 : Real.log ((δ₀ / 2) * R ^ ε₀) ≤ mval * Real.log ((δ₀ / 2) * R) := by
    rw [Real.log_mul (by positivity) (rpow_pos_of_pos hR_pos ε₀).ne', Real.log_rpow hR_pos,
      Real.log_mul (by positivity) hR_pos.ne', mul_add]
    have h1 : Real.log (δ₀ / 2) ≤ mval * Real.log (δ₀ / 2) := by nlinarith
    have h2 : ε₀ * Real.log R ≤ mval * Real.log R :=
      mul_le_mul_of_nonneg_right hε₀_le_m hlog_R_nn
    linarith
  exact hstep2.trans hstep1

/-- Entropy lower bound for a general sequence of centered convex bodies:
if `μ` is a finite Borel measure on `S^{n-1}` not concentrated in any closed hemisphere, then for
any sequence of centered convex bodies `K k`, there exist a subsequence `φ`, constants
`ε₀, δ₀ ∈ (0, 1)`, and `k₀` such that for all `k ≥ k₀`,
`(μ.real univ)⁻¹ * ∫ log h_{K_{φ k}} dμ` is at least
`log ((δ₀ / 2) * (max h_{K_{φ k}})^{ε₀} * (min h_{K_{φ k}})^{1 - ε₀})`. -/
theorem lemEnt1_nonsymm_entropy_lower_bound {n : ℕ} [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedClosedHemisphere μ)
    (K : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K k : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (φ : ℕ → ℕ) (ε₀ δ₀ : ℝ) (k₀ : ℕ),
      StrictMono φ ∧ ε₀ ∈ Ioo (0 : ℝ) 1 ∧ δ₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k ≥ k₀,
        Real.log ((δ₀ / 2) *
          (sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (K (φ k)).innerSupportFun u.1)) ^ ε₀ *
          (sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (K (φ k)).innerSupportFun u.1)) ^ (1 - ε₀)) ≤
        (μ.real univ)⁻¹ * ∫ u, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let r : ℕ → ℝ := fun k ↦
    sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (K k).innerSupportFun u.1)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    obtain ⟨x, hx_eq, -⟩ := sInf_range_innerSupportFun_attained (K k)
    rw [show r k = (K k).innerSupportFun x.1 from hx_eq.symm]
    exact innerSupportFun_pos_of_zero_mem_interior (K k) (h0 k) x
  let K' : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun k ↦ (r k)⁻¹ • K k
  have h0' : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (K' k : Set (EuclideanSpace ℝ (Fin n))) :=
    fun k ↦ zero_mem_interior_smul (inv_pos.mpr (hr_pos k)) (K k) (h0 k)
  have hsupp' : ∀ k (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (K' k).innerSupportFun u.1 = (r k)⁻¹ * (K k).innerSupportFun u.1 :=
    fun k u ↦ innerSupportFun_smul_pos (inv_pos.mpr (hr_pos k)) (K k) u.1
  have hmin' : ∀ k, sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K' k).innerSupportFun u.1) = 1 := fun k ↦ by
    obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained (K k)
    obtain ⟨z, hz_eq, hz_le⟩ := sInf_range_innerSupportFun_attained (K' k)
    rw [← hz_eq]
    refine le_antisymm ?_ ?_
    · calc (K' k).innerSupportFun z.1 ≤ (K' k).innerSupportFun y.1 := hz_le y
        _ = (r k)⁻¹ * (K k).innerSupportFun y.1 := hsupp' k y
        _ = (r k)⁻¹ * r k := by rw [hy_eq]
        _ = 1 := inv_mul_cancel₀ (hr_pos k).ne'
    · rw [hsupp' k z]
      have h1 : r k ≤ (K k).innerSupportFun z.1 := by linarith [hy_eq, hy_le z]
      calc (1 : ℝ) = (r k)⁻¹ * r k := (inv_mul_cancel₀ (hr_pos k).ne').symm
        _ ≤ (r k)⁻¹ * (K k).innerSupportFun z.1 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hr_pos k).le)
  obtain ⟨φ, ε₀, δ₀, k₀, hφ, hε₀, hδ₀, hbound⟩ :=
    lemEnt1_nonsymm_entropy_lower_bound_of_sInf_eq_one hμ K' h0' hmin'
  have hδ₀_pos : 0 < δ₀ := hδ₀.1
  refine ⟨φ, ε₀, δ₀, k₀, hφ, hε₀, hδ₀, fun k hk ↦ ?_⟩
  have hbk := hbound k hk
  set Rk := sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    (K (φ k)).innerSupportFun u.1)
  have hRk_pos : 0 < Rk := by
    obtain ⟨x, hx_eq, -⟩ := sSup_range_innerSupportFun_attained (K (φ k))
    rw [show Rk = (K (φ k)).innerSupportFun x.1 from hx_eq.symm]
    exact innerSupportFun_pos_of_zero_mem_interior (K (φ k)) (h0 (φ k)) x
  have hsup' : sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K' (φ k)).innerSupportFun u.1) = (r (φ k))⁻¹ * Rk := by
    obtain ⟨x, hx_eq, hx_le⟩ := sSup_range_innerSupportFun_attained (K (φ k))
    obtain ⟨z, hz_eq, hz_le⟩ := sSup_range_innerSupportFun_attained (K' (φ k))
    rw [← hz_eq]
    refine le_antisymm ?_ ?_
    · rw [hsupp' (φ k) z]
      have hle_Rk : (K (φ k)).innerSupportFun z.1 ≤ Rk := by linarith [hx_eq, hx_le z]
      exact mul_le_mul_of_nonneg_left hle_Rk (inv_nonneg.mpr (hr_pos (φ k)).le)
    · calc (r (φ k))⁻¹ * Rk = (r (φ k))⁻¹ * (K (φ k)).innerSupportFun x.1 := by rw [hx_eq]
        _ = (K' (φ k)).innerSupportFun x.1 := (hsupp' (φ k) x).symm
        _ ≤ (K' (φ k)).innerSupportFun z.1 := hz_le x
  have hint_eq : (μ.real univ)⁻¹ * ∫ u, Real.log ((K' (φ k)).innerSupportFun u.1) ∂μ =
      -Real.log (r (φ k)) + (μ.real univ)⁻¹ * ∫ u, Real.log ((K (φ k)).innerSupportFun u.1) ∂μ := by
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log ((K' (φ k)).innerSupportFun u.1)) =
        fun u ↦ -Real.log (r (φ k)) + Real.log ((K (φ k)).innerSupportFun u.1) := by
      ext u
      rw [hsupp' (φ k) u, Real.log_mul (inv_ne_zero (hr_pos (φ k)).ne')
        (innerSupportFun_pos_of_zero_mem_interior (K (φ k)) (h0 (φ k)) u).ne', Real.log_inv]
    have hlog_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log ((K (φ k)).innerSupportFun u.1)) μ :=
      ((Convex.continuous_innerSupportFun_sphere (K (φ k))).log
        fun u ↦ (innerSupportFun_pos_of_zero_mem_interior (K (φ k)) (h0 (φ k)) u).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hfun, integral_add (integrable_const _) hlog_int, integral_const, smul_eq_mul, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hμ.measureReal_univ_pos.ne', one_mul]
  rw [hsup', hint_eq] at hbk
  have hlog_lhs : Real.log ((δ₀ / 2) * Rk ^ ε₀ * (r (φ k)) ^ (1 - ε₀)) =
      Real.log ((δ₀ / 2) * ((r (φ k))⁻¹ * Rk) ^ ε₀) + Real.log (r (φ k)) := by
    have hprod : (δ₀ / 2) * Rk ^ ε₀ * (r (φ k)) ^ (1 - ε₀) =
        ((δ₀ / 2) * ((r (φ k))⁻¹ * Rk) ^ ε₀) * r (φ k) := by
      rw [Real.mul_rpow (inv_nonneg.mpr (hr_pos (φ k)).le) hRk_pos.le,
        Real.inv_rpow (hr_pos (φ k)).le, Real.rpow_sub (hr_pos (φ k)), Real.rpow_one]
      field_simp [(rpow_pos_of_pos (hr_pos (φ k)) ε₀).ne']
    have hpos_factor : 0 < (δ₀ / 2) * ((r (φ k))⁻¹ * Rk) ^ ε₀ :=
      mul_pos (half_pos hδ₀_pos) (rpow_pos_of_pos (mul_pos (inv_pos.mpr (hr_pos (φ k))) hRk_pos) _)
    rw [hprod, Real.log_mul hpos_factor.ne' (hr_pos (φ k)).ne']
  change Real.log ((δ₀ / 2) * Rk ^ ε₀ * (r (φ k)) ^ (1 - ε₀)) ≤ _
  rw [hlog_lhs]
  linarith

end LemEnt1

/-! ### Section 3: Lemma 5.2 (`lem318`) — Sharp asymptotic of `Ṽ_q(K, Q)` for `q < 0` -/

section Lem318

/-- Sharp asymptotic of the `q`-th dual mixed volume for `q < 0`:
for `q < 0` and any star body `Q`, there exist constants `0 < c ≤ C` depending only on
`n`, `q`, and `Q` such that for every convex body `K` containing `0` in its interior,
`c * (min ρ_K) ^ q ≤ Ṽ_q(K, Q) ≤ C * (min ρ_K) ^ q`. -/
theorem lem318_dualMixedVolume_negQ_asymp {n : ℕ} [NeZero n]
    {q : ℝ} (hq : q < 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin n))),
        (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) →
        let r := sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)
        c * r ^ q ≤ Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q ∧
        Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q ≤ C * r ^ q := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  obtain ⟨uQmin, -, huQmin⟩ := isCompact_univ.exists_isMinOn ⟨e₀, mem_univ e₀⟩
    hQ.continuous_radialFun.continuousOn
  obtain ⟨uQmax, -, huQmax⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    hQ.continuous_radialFun.continuousOn
  set rQ := Convex.radialFun Q uQmin.1
  set RQ := Convex.radialFun Q uQmax.1
  have hrQ_pos : 0 < rQ := hQ.radialFun_pos (ne_zero_unitSphere uQmin)
  have hrQ_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, rQ ≤ Convex.radialFun Q u.1 :=
    fun u ↦ huQmin (mem_univ u)
  have hRQ_ge : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Convex.radialFun Q u.1 ≤ RQ :=
    fun u ↦ huQmax (mem_univ u)
  have hrQ_le_RQ : rQ ≤ RQ := hrQ_le uQmax
  have hnq_pos : 0 < (n : ℝ) - q := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    linarith
  set cQ := rQ ^ ((n : ℝ) - q)
  set CQ := RQ ^ ((n : ℝ) - q)
  have hcQ_pos : 0 < cQ := rpow_pos_of_pos hrQ_pos _
  have hcQ_le_CQ : cQ ≤ CQ := rpow_le_rpow hrQ_pos.le hrQ_le_RQ hnq_pos.le
  have hQ_pow_bounds : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      cQ ≤ Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∧
      Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ≤ CQ := fun u ↦
    ⟨rpow_le_rpow hrQ_pos.le (hrQ_le u) hnq_pos.le,
     rpow_le_rpow (Convex.radialFun_nonneg Q u.1) (hRQ_ge u) hnq_pos.le⟩
  set Cnq : ℝ := ∫ u in Metric.openHemisphere e₀.1, ⟪u.1, e₀.1⟫ ^ (-q) ∂σ
  have hint_hem_e0 : IntegrableOn (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪u.1, e₀.1⟫ ^ (-q)) (Metric.openHemisphere e₀.1) σ := by
    have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (max (0 : ℝ) ⟪u.1, e₀.1⟫) ^ (-q)) :=
      (continuous_const.max (continuous_subtype_val.inner continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith)
    refine (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn.congr_fun
      (fun u hu ↦ ?_) (Metric.isOpen_openHemisphere e₀.1).measurableSet
    have hpos : 0 < ⟪u.1, e₀.1⟫ := Metric.mem_openHemisphere.mp hu
    simp [max_eq_right hpos.le]
  have hCnq_pos : 0 < Cnq := by
    have hcap_sub : Metric.openSphericalCap e₀.1 (1 / 2) ⊆ Metric.openHemisphere e₀.1 := by
      rw [Metric.openHemisphere_def]
      exact Metric.openSphericalCap_anti e₀.1 (by norm_num)
    have hcap_eq : Metric.openSphericalCap e₀.1 (1 / 2) = ball e₀ 1 := by
      have h := Metric.openSphericalCap_eq_ball e₀ (t := (1 : ℝ) / 2) (by norm_num)
      rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.sqrt_one] at h
      exact h
    have hcap_meas : MeasurableSet (Metric.openSphericalCap e₀.1 (1 / 2)) :=
      (Metric.isOpen_openSphericalCap e₀.1 (1 / 2)).measurableSet
    have hmono1 : ∫ u in Metric.openSphericalCap e₀.1 (1 / 2), ⟪u.1, e₀.1⟫ ^ (-q) ∂σ ≤ Cnq :=
      setIntegral_mono_set hint_hem_e0
        (ae_restrict_of_forall_mem (Metric.isOpen_openHemisphere e₀.1).measurableSet fun u hu ↦
          rpow_nonneg (Metric.mem_openHemisphere.mp hu).le _)
        hcap_sub.eventuallySubset
    have hmono2 : ∫ u in Metric.openSphericalCap e₀.1 (1 / 2), ((1 : ℝ) / 2) ^ (-q) ∂σ ≤
        ∫ u in Metric.openSphericalCap e₀.1 (1 / 2), ⟪u.1, e₀.1⟫ ^ (-q) ∂σ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top σ _))
        (hint_hem_e0.mono_set hcap_sub) hcap_meas fun u hu ↦ ?_
      have hu_gt : (1 : ℝ) / 2 < ⟪u.1, e₀.1⟫ := Metric.mem_openSphericalCap.mp hu
      exact rpow_le_rpow (by norm_num) hu_gt.le (by linarith)
    have hconst_pos : 0 < ((1 : ℝ) / 2) ^ (-q) * σ.real (ball e₀ 1) :=
      mul_pos (rpow_pos_of_pos (by norm_num) _) (toSphere_real_ball_pos e₀ zero_lt_one)
    calc 0 < ((1 : ℝ) / 2) ^ (-q) * σ.real (ball e₀ 1) := hconst_pos
      _ = ∫ u in Metric.openSphericalCap e₀.1 (1 / 2), ((1 : ℝ) / 2) ^ (-q) ∂σ := by
          rw [setIntegral_const, smul_eq_mul, hcap_eq, mul_comm]
      _ ≤ Cnq := hmono2.trans hmono1
  set ω := σ.real univ
  have hCnq_le_ω : Cnq ≤ ω := by
    have hle1 : Cnq ≤ ∫ u in Metric.openHemisphere e₀.1, (1 : ℝ) ∂σ := by
      refine setIntegral_mono_on hint_hem_e0 (integrableOn_const (hs := measure_ne_top σ _))
        (Metric.isOpen_openHemisphere e₀.1).measurableSet fun u hu ↦ ?_
      have hpos : 0 < ⟪u.1, e₀.1⟫ := Metric.mem_openHemisphere.mp hu
      have hle : ⟪u.1, e₀.1⟫ ≤ 1 := by
        calc ⟪u.1, e₀.1⟫ ≤ ‖u.1‖ * ‖e₀.1‖ := real_inner_le_norm _ _
          _ = 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere e₀, mul_one]
      calc ⟪u.1, e₀.1⟫ ^ (-q) ≤ (1 : ℝ) ^ (-q) := rpow_le_rpow hpos.le hle (by linarith)
        _ = 1 := one_rpow _
    calc Cnq ≤ σ.real (Metric.openHemisphere e₀.1) * 1 := by
          simpa [setIntegral_const, smul_eq_mul] using hle1
      _ ≤ ω := by rw [mul_one]; exact measureReal_mono (subset_univ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set c := (n : ℝ)⁻¹ * cQ * Cnq
  set C := (n : ℝ)⁻¹ * CQ * ω
  have hc_pos : 0 < c := by positivity
  have hc_le_C : c ≤ C := by
    dsimp [c, C]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hcQ_le_CQ hCnq_le_ω hCnq_pos.le (hcQ_pos.le.trans hcQ_le_CQ))
      (inv_nonneg.mpr hn_pos.le)
  refine ⟨c, C, hc_pos, hc_le_C, fun K h0 ↦ ?_⟩
  dsimp only
  have hK_star : Convex.IsStarBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0
  obtain ⟨u₀, hu₀_min, hsupp_eq, -⟩ := exists_isMinOn_radialFun_eq_innerSupportFun K h0
  set r := Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u₀.1
  have hr_pos : 0 < r := hK_star.radialFun_pos (ne_zero_unitSphere u₀)
  have hr_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      r ≤ Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 :=
    fun u ↦ hu₀_min (mem_univ u)
  have hr_sInf : sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) = r := by
    refine le_antisymm (csInf_le ⟨r, by rintro _ ⟨u, rfl⟩; exact hr_le u⟩ (mem_range_self u₀)) ?_
    refine le_csInf ⟨r, mem_range_self u₀⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hr_le u
  rw [hr_sInf]
  have hint_V : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q)) σ := by
    simpa [finrank_euclideanSpace_fin] using Convex.integrable_radialFun_rpow_mul hK_star hQ q
  have hint_ρK : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q) σ :=
    (Convex.continuous_radialFun_rpow hK_star q).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  constructor
  · obtain ⟨e, he⟩ :=
      LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) u₀.2 e₀.2
    let T := Convex.toHomeomorphSphere e
    have hT_mp : MeasurePreserving T σ σ := measurePreserving_toHomeomorphSphere e
    have hT_inner : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪(T u).1, e₀.1⟫ = ⟪u.1, u₀.1⟫ := fun u ↦ by
      rw [Convex.toHomeomorphSphere_apply, ← he, e.inner_map_map]
    have hT_pre : T ⁻¹' Metric.openHemisphere e₀.1 = Metric.openHemisphere u₀.1 := by
      ext u
      simp only [mem_preimage, Metric.mem_openHemisphere, hT_inner]
    have hrot : ∫ u in Metric.openHemisphere u₀.1, ⟪u.1, u₀.1⟫ ^ (-q) ∂σ = Cnq := by
      rw [← hT_pre]
      have hchange := hT_mp.setIntegral_preimage_emb T.measurableEmbedding
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪v.1, e₀.1⟫ ^ (-q))
        (Metric.openHemisphere e₀.1)
      simpa [hT_inner, Cnq] using hchange
    have hint_hem_u₀ : IntegrableOn (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪u.1, u₀.1⟫ ^ (-q)) (Metric.openHemisphere u₀.1) σ := by
      have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (max (0 : ℝ) ⟪u.1, u₀.1⟫) ^ (-q)) :=
        (continuous_const.max (continuous_subtype_val.inner continuous_const)).rpow_const
          fun _ ↦ Or.inr (by linarith)
      refine (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn.congr_fun
        (fun u hu ↦ ?_) (Metric.isOpen_openHemisphere u₀.1).measurableSet
      have hpos : 0 < ⟪u.1, u₀.1⟫ := Metric.mem_openHemisphere.mp hu
      simp [max_eq_right hpos.le]
    have hpoint : ∀ u ∈ Metric.openHemisphere u₀.1,
        r ^ q * ⟪u.1, u₀.1⟫ ^ (-q) ≤
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q := by
      intro u hu
      have hdot_pos : 0 < ⟪u.1, u₀.1⟫ := Metric.mem_openHemisphere.mp hu
      have hρ_pos : 0 < Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 :=
        hK_star.radialFun_pos (ne_zero_unitSphere u)
      have hinv := inner_div_innerSupportFun_le_inv_radialFun K h0 u u₀
      rw [hsupp_eq] at hinv
      have hpow : (⟪u.1, u₀.1⟫ / r) ^ (-q) ≤
          (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ ^ (-q) :=
        rpow_le_rpow (div_pos hdot_pos hr_pos).le hinv (by linarith)
      have hlhs : (⟪u.1, u₀.1⟫ / r) ^ (-q) = r ^ q * ⟪u.1, u₀.1⟫ ^ (-q) := by
        rw [Real.div_rpow hdot_pos.le hr_pos.le, Real.rpow_neg hr_pos.le, div_inv_eq_mul, mul_comm]
      have hrhs : (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ ^ (-q) =
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q := by
        rw [Real.inv_rpow hρ_pos.le, Real.rpow_neg hρ_pos.le, inv_inv]
      linarith
    have hI1 : r ^ q * Cnq ≤ ∫ u in Metric.openHemisphere u₀.1,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q ∂σ := by
      rw [← hrot, ← integral_const_mul]
      exact setIntegral_mono_on (hint_hem_u₀.const_mul (r ^ q)) hint_ρK.integrableOn
        (Metric.isOpen_openHemisphere u₀.1).measurableSet hpoint
    have hI2 : ∫ u in Metric.openHemisphere u₀.1,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q ∂σ ≤
        ∫ u, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q ∂σ :=
      setIntegral_le_integral hint_ρK (ae_of_all _ fun u ↦
        rpow_nonneg (Convex.radialFun_nonneg _ _) _)
    have hI3 : cQ * ∫ u, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q ∂σ ≤
        ∫ u, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ := by
      rw [← integral_const_mul]
      refine integral_mono (hint_ρK.const_mul cQ) hint_V fun u ↦ ?_
      rw [mul_comm cQ]
      exact mul_le_mul_of_nonneg_left (hQ_pow_bounds u).1
        (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
    rw [Convex.dualMixedVolume_def]
    simp only [finrank_euclideanSpace_fin]
    calc c * r ^ q = (n : ℝ)⁻¹ * (cQ * (r ^ q * Cnq)) := by dsimp [c]; ring
      _ ≤ (n : ℝ)⁻¹ * (cQ * ∫ u,
            Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q ∂σ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hI1.trans hI2) hcQ_pos.le) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∫ u, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
            Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ :=
          mul_le_mul_of_nonneg_left hI3 (inv_nonneg.mpr hn_pos.le)
  · rw [Convex.dualMixedVolume_def]
    simp only [finrank_euclideanSpace_fin]
    have hI : ∫ u, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ ≤ (r ^ q * CQ) * ω := by
      have hmono := integral_mono hint_V (integrable_const (r ^ q * CQ)) fun u ↦
        mul_le_mul (rpow_le_rpow_of_nonpos hr_pos (hr_le u) hq.le) (hQ_pow_bounds u).2
          (rpow_nonneg (Convex.radialFun_nonneg Q _) _) (rpow_nonneg hr_pos.le _)
      simpa [integral_const, smul_eq_mul, mul_comm] using hmono
    calc (n : ℝ)⁻¹ * ∫ u, Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ
        ≤ (n : ℝ)⁻¹ * ((r ^ q * CQ) * ω) :=
          mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hn_pos.le)
      _ = C * r ^ q := by dsimp [C]; ring

end Lem318

/-! ### Section 4: Lemma 5.3 (`lem319`) — Existence of a minimizer of `J` for `q < 0` -/

section Lem319

private lemma dualMixedFunJ_subseq_lower_bound {n : ℕ} [NeZero n]
    {q : ℝ} (hq : q < 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedClosedHemisphere μ)
    (K : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K k : Set (EuclideanSpace ℝ (Fin n))))
    (hmin : ∀ k, sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K k).innerSupportFun u.1) = 1) :
    ∃ (φ : ℕ → ℕ) (ε₀ δ₀ C₀ : ℝ) (k₀ : ℕ),
      StrictMono φ ∧ ε₀ ∈ Ioo (0 : ℝ) 1 ∧ δ₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k ≥ k₀,
        Real.log ((δ₀ / 2) *
          (sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (K (φ k)).innerSupportFun u.1)) ^ ε₀) - C₀ ≤
        dualMixedFunJ q μ Q (fun u ↦ (K (φ k)).innerSupportFun u.1) := by
  obtain ⟨c, C, hc, -, hasymp⟩ := lem318_dualMixedVolume_negQ_asymp hq hQ
  obtain ⟨φ, ε₀, δ₀, k₀, hφ, hε₀, hδ₀, hent⟩ :=
    lemEnt1_nonsymm_entropy_lower_bound_of_sInf_eq_one hμ K h0 hmin
  refine ⟨φ, ε₀, δ₀, q⁻¹ * Real.log c, k₀, hφ, hε₀, hδ₀, fun k hk ↦ ?_⟩
  have hmin_rad : sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) u.1) = 1 := by
    obtain ⟨u₀, hu₀_min, hsupp_eq, hle_supp⟩ :=
      exists_isMinOn_radialFun_eq_innerSupportFun (K (φ k)) (h0 (φ k))
    have hrad_sInf : sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Convex.radialFun (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) u.1) =
        Convex.radialFun (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) u₀.1 := by
      refine le_antisymm
        (csInf_le ⟨_, by rintro _ ⟨u, rfl⟩; exact hu₀_min (mem_univ u)⟩ (mem_range_self u₀))
        (le_csInf ⟨_, mem_range_self u₀⟩ ?_)
      rintro _ ⟨u, rfl⟩
      exact hu₀_min (mem_univ u)
    have hsupp_sInf : sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (K (φ k)).innerSupportFun u.1) =
        Convex.radialFun (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) u₀.1 := by
      refine le_antisymm
        (csInf_le ⟨_, by rintro _ ⟨u, rfl⟩; exact hle_supp u⟩ ⟨u₀, hsupp_eq⟩)
        (le_csInf ⟨_, mem_range_self u₀⟩ ?_)
      rintro _ ⟨u, rfl⟩
      exact hle_supp u
    rw [hrad_sInf, ← hsupp_sInf, hmin (φ k)]
  have hV_lb : c ≤ Convex.dualMixedVolume q (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) Q := by
    have h := (hasymp (K (φ k)) (h0 (φ k))).1
    simpa [hmin_rad] using h
  have hlogV : Real.log c ≤
      Real.log (Convex.dualMixedVolume q (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) Q) :=
    Real.log_le_log hc hV_lb
  have hqinv_neg : q⁻¹ < 0 := inv_lt_zero.mpr hq
  have hqterm : q⁻¹ * Real.log (Convex.dualMixedVolume q
      (Convex.wulffShape fun u ↦ (K (φ k)).innerSupportFun u.1) Q) ≤ q⁻¹ * Real.log c := by
    rw [Convex.wulffShape_innerSupportFun_eq (K (φ k))]
    exact mul_le_mul_of_nonpos_left hlogV hqinv_neg.le
  rw [dualMixedFunJ_def]
  linarith [hent k hk]

private lemma normalize_body_from_continuous {n : ℕ} [NeZero n]
    {q : ℝ} (hq : q ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (hg : ∀ u, 0 < g u) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        K.innerSupportFun u.1) = 1 ∧
      dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualMixedFunJ q μ Q g := by
  let K₀ := Convex.wulffShapeBody g hg
  have h0₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody g hg
  obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained K₀
  set r := sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K₀.innerSupportFun u.1)
  have hr_pos : 0 < r := by
    rw [← hy_eq]
    exact innerSupportFun_pos_of_zero_mem_interior K₀ h0₀ y
  let K := r⁻¹ • K₀
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
    zero_mem_interior_smul (inv_pos.mpr hr_pos) K₀ h0₀
  have hsupp : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun u.1 = r⁻¹ * K₀.innerSupportFun u.1 :=
    fun u ↦ innerSupportFun_smul_pos (inv_pos.mpr hr_pos) K₀ u.1
  have hmin : sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1) = 1 := by
    obtain ⟨z, hz_eq, hz_le⟩ := sInf_range_innerSupportFun_attained K
    rw [← hz_eq]
    refine le_antisymm ?_ ?_
    · calc K.innerSupportFun z.1 ≤ K.innerSupportFun y.1 := hz_le y
        _ = r⁻¹ * K₀.innerSupportFun y.1 := hsupp y
        _ = r⁻¹ * r := by rw [hy_eq]
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    · rw [hsupp z]
      calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr_pos.ne').symm
        _ ≤ r⁻¹ * K₀.innerSupportFun z.1 :=
          mul_le_mul_of_nonneg_left (hy_eq ▸ hy_le z) (inv_nonneg.mpr hr_pos.le)
  have hJ_eq : dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) =
      dualMixedFunJ q μ Q (fun u ↦ K₀.innerSupportFun u.1) := by
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K.innerSupportFun u.1) =
        fun u ↦ r⁻¹ * K₀.innerSupportFun u.1 := funext hsupp
    rw [hfun]
    exact dualMixedFunJ_smul hq hμ hQ (Convex.continuous_innerSupportFun_sphere K₀)
      (fun u ↦ innerSupportFun_pos_of_zero_mem_interior K₀ h0₀ u) (inv_pos.mpr hr_pos)
  refine ⟨K, h0, hmin, ?_⟩
  rw [hJ_eq]
  exact dualMixedFunJ_innerSupportFun_le Q hg

/-- Lemma 5.3:
For `q < 0`, any star body `Q`, and any finite Borel measure `μ` on `S^{n-1}` not concentrated in
any closed hemisphere, the minimizing problem `\eqref{minP1}` has a minimizer `h = h_K` which is
the support function of a convex body `K` containing the origin in its interior. -/
theorem lem319_exists_minimizer_negQ {n : ℕ} [NeZero n]
    {q : ℝ} (hq : q < 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedClosedHemisphere μ) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ), (∀ u, 0 < g u) →
        dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualMixedFunJ q μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let S : Set ℝ := {v | ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
    (∀ u, 0 < g u) ∧ dualMixedFunJ q μ Q g = v}
  have hS_ne : S.Nonempty := ⟨dualMixedFunJ q μ Q (ContinuousMap.const _ 1),
    ⟨ContinuousMap.const _ 1, fun _ ↦ zero_lt_one, rfl⟩⟩
  have hS_bdd : BddBelow S := by
    by_contra hnbdd
    have hex : ∀ k : ℕ, ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
        (∀ u, 0 < g u) ∧ dualMixedFunJ q μ Q g ≤ -(k : ℝ) := fun k ↦ by
      by_contra h
      push Not at h
      apply hnbdd
      refine ⟨-(k : ℝ), ?_⟩
      rintro v ⟨g, hg, rfl⟩
      exact (h g hg).le
    choose g hg hg_le using hex
    choose K h0 hmin hJK using fun k ↦
      normalize_body_from_continuous hq.ne hQ hμ.ne_zero (g k) (hg k)
    obtain ⟨φ, ε₀, δ₀, C₀, k₀, hφ, hε₀, hδ₀, hlb⟩ :=
      dualMixedFunJ_subseq_lower_bound hq hQ hμ K h0 hmin
    obtain ⟨N, hN⟩ := exists_nat_gt (C₀ - Real.log (δ₀ / 2))
    let k := max k₀ N
    have hk_ge : k ≥ k₀ := le_max_left _ _
    have hR_ge_one : 1 ≤ sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (K (φ k)).innerSupportFun u.1) := by
      obtain ⟨x, hx_eq, -⟩ := sSup_range_innerSupportFun_attained (K (φ k))
      obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained (K (φ k))
      linarith [hx_eq, hy_eq, hy_le x, hmin (φ k)]
    have hpow_ge : 1 ≤ (sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (K (φ k)).innerSupportFun u.1)) ^ ε₀ := Real.one_le_rpow hR_ge_one hε₀.1.le
    have hlog_ge : Real.log (δ₀ / 2) ≤ Real.log ((δ₀ / 2) *
        (sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (K (φ k)).innerSupportFun u.1)) ^ ε₀) :=
      Real.log_le_log (half_pos hδ₀.1) (by nlinarith [hδ₀.1])
    have hphi_ge : (N : ℝ) ≤ (φ k : ℝ) := by
      exact_mod_cast (le_max_right k₀ N).trans (hφ.id_le k)
    linarith [hlog_ge, hlb k hk_ge, hJK (φ k), hg_le (φ k), hN, hphi_ge]
  set infJ := sInf S
  have hex_min : ∀ k : ℕ, ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
      (∀ u, 0 < g u) ∧ dualMixedFunJ q μ Q g < infJ + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hlt : infJ < infJ + ((k : ℝ) + 1)⁻¹ := by
      linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
    obtain ⟨v, ⟨g, hg, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨g, hg, hv⟩
  choose g hg hg_lt using hex_min
  choose K h0 hmin hJK using fun k ↦
    normalize_body_from_continuous hq.ne hQ hμ.ne_zero (g k) (hg k)
  obtain ⟨φ, ε₀, δ₀, C₀, k₀, hφ, hε₀, hδ₀, hlb⟩ :=
    dualMixedFunJ_subseq_lower_bound hq hQ hμ K h0 hmin
  have hε₀_pos : 0 < ε₀ := hε₀.1
  have hδ₀_pos : 0 < δ₀ := hδ₀.1
  let K₁ : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun k ↦ K (φ (k + k₀))
  set M : ℝ := ((2 / δ₀) * Real.exp (infJ + 1 + C₀)) ^ (ε₀⁻¹)
  have hM_pos : 0 < M := by positivity
  have hK₁_bdd : ∀ k (x : EuclideanSpace ℝ (Fin n)), x ∈ K₁ k → ‖x‖ ≤ M := by
    intro k x hx
    have hk_ge : k + k₀ ≥ k₀ := Nat.le_add_left k₀ k
    set R := sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K₁ k).innerSupportFun u.1)
    have hR_pos : 0 < R := by
      obtain ⟨z, hz_eq, -⟩ := sSup_range_innerSupportFun_attained (K₁ k)
      rw [show R = (K₁ k).innerSupportFun z.1 from hz_eq.symm]
      exact innerSupportFun_pos_of_zero_mem_interior (K₁ k) (h0 _) z
    have hinv_le_one : ((φ (k + k₀) : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (φ (k + k₀))]
    have hJ_ub : dualMixedFunJ q μ Q (fun u ↦ (K₁ k).innerSupportFun u.1) ≤ infJ + 1 :=
      (hJK _).trans ((hg_lt _).le.trans (by linarith))
    have hlog_ub : Real.log ((δ₀ / 2) * R ^ ε₀) ≤ infJ + 1 + C₀ := by
      linarith [hlb (k + k₀) hk_ge, hJ_ub]
    have hexp_ub : (δ₀ / 2) * R ^ ε₀ ≤ Real.exp (infJ + 1 + C₀) := by
      rw [← Real.exp_log (show 0 < (δ₀ / 2) * R ^ ε₀ by positivity)]
      exact Real.exp_le_exp.mpr hlog_ub
    have hR_pow_ub : R ^ ε₀ ≤ (2 / δ₀) * Real.exp (infJ + 1 + C₀) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ub (show 0 ≤ 2 / δ₀ by positivity)
      have hcancel : (2 / δ₀) * ((δ₀ / 2) * R ^ ε₀) = R ^ ε₀ := by field_simp [hδ₀_pos.ne']
      linarith
    have hR_le_M : R ≤ M := by
      have h := Real.rpow_le_rpow (rpow_nonneg hR_pos.le _) hR_pow_ub (inv_nonneg.mpr hε₀_pos.le)
      rwa [← Real.rpow_mul hR_pos.le, mul_inv_cancel₀ hε₀_pos.ne', Real.rpow_one] at h
    by_cases hx0 : x = 0
    · simpa [hx0] using hM_pos.le
    · let u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      have hin := (K₁ k).inner_le_innerSupportFun u.1 hx
      have hcalc : ⟪x, u.1⟫ = ‖x‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hx0]
      obtain ⟨z, hz_eq, hz_le⟩ := sSup_range_innerSupportFun_attained (K₁ k)
      have hle_R : (K₁ k).innerSupportFun u.1 ≤ R := by linarith [hz_eq, hz_le u]
      linarith
  obtain ⟨Klim, ψ, hψ_mono, hψ_tend⟩ :=
    ConvexBody.blaschke_selection_of_exists_norm_le ⟨M, hM_pos.le, hK₁_bdd⟩
  have hsupp_unif : TendstoUniformly
      (fun m (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦ (K₁ (ψ m)).innerSupportFun u.1)
      (fun u ↦ Klim.innerSupportFun u.1) atTop := by
    simpa [Convex.supportFun_eq_innerSupportFun] using
      Convex.tendstoUniformly_supportFun_of_tendsto hψ_tend
  have hone_le_K₁ : ∀ m (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      1 ≤ (K₁ m).innerSupportFun u.1 := fun m u ↦ by
    obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained (K₁ m)
    linarith [hmin (φ (m + k₀)), hy_eq, hy_le u]
  have hone_le_lim : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 ≤ Klim.innerSupportFun u.1 := fun u ↦
    ge_of_tendsto (hsupp_unif.tendsto_at u) (Eventually.of_forall fun m ↦ hone_le_K₁ (ψ m) u)
  have h0_lim : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (Klim : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff]
    refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    rw [← Convex.wulffShape_innerSupportFun_eq Klim, Convex.mem_wulffShape_iff]
    intro u
    calc ⟪x, u.1⟫ ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.mp hx)
          (le_of_eq (norm_eq_of_mem_sphere u)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ Klim.innerSupportFun u.1 := hone_le_lim u
  have hlog_unif : TendstoUniformly
      (fun m (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        Real.log ((K₁ (ψ m)).innerSupportFun u.1))
      (fun u ↦ Real.log (Klim.innerSupportFun u.1)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hsupp_unif ⊢
    intro ε hε
    filter_upwards [hsupp_unif ε hε] with m hm u
    rw [Real.dist_eq, abs_sub_comm]
    calc |Real.log ((K₁ (ψ m)).innerSupportFun u.1) - Real.log (Klim.innerSupportFun u.1)|
        ≤ |(K₁ (ψ m)).innerSupportFun u.1 - Klim.innerSupportFun u.1| :=
          abs_log_sub_log_le_of_one_le (hone_le_K₁ (ψ m) u) (hone_le_lim u)
      _ < ε := by simpa [Real.dist_eq, abs_sub_comm] using hm u
  have hint_tend : Tendsto (fun m ↦ ∫ u, Real.log ((K₁ (ψ m)).innerSupportFun u.1) ∂μ) atTop
      (𝓝 (∫ u, Real.log (Klim.innerSupportFun u.1) ∂μ)) := by
    have hlog_int_m : ∀ m, Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log ((K₁ (ψ m)).innerSupportFun u.1)) μ := fun m ↦
      ((Convex.continuous_innerSupportFun_sphere (K₁ (ψ m))).log
        fun u ↦ (lt_of_lt_of_le zero_lt_one (hone_le_K₁ (ψ m) u)).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hlog_int_lim : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log (Klim.innerSupportFun u.1)) μ :=
      ((Convex.continuous_innerSupportFun_sphere Klim).log
        fun u ↦ (lt_of_lt_of_le zero_lt_one (hone_le_lim u)).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hμ_pos : 0 < μ.real univ := hμ.measureReal_univ_pos
    filter_upwards [Metric.tendstoUniformly_iff.mp hlog_unif (ε / (2 * μ.real univ))
      (by positivity)] with m hm
    rw [Real.dist_eq, ← integral_sub (hlog_int_m m) hlog_int_lim]
    have hle1 : |∫ u, (Real.log ((K₁ (ψ m)).innerSupportFun u.1) -
        Real.log (Klim.innerSupportFun u.1)) ∂μ| ≤
        ∫ u, |Real.log ((K₁ (ψ m)).innerSupportFun u.1) -
          Real.log (Klim.innerSupportFun u.1)| ∂μ :=
      abs_integral_le_integral_abs
    have hle2 : ∫ u, |Real.log ((K₁ (ψ m)).innerSupportFun u.1) -
          Real.log (Klim.innerSupportFun u.1)| ∂μ ≤
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ε / (2 * μ.real univ) ∂μ := by
      refine integral_mono ((hlog_int_m m).sub hlog_int_lim).abs (integrable_const _) fun u ↦ ?_
      have hmu := hm u
      rw [Real.dist_eq, abs_sub_comm] at hmu
      exact hmu.le
    have hconst : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ε / (2 * μ.real univ) ∂μ =
        ε / 2 := by
      rw [integral_const, smul_eq_mul]
      field_simp [hμ_pos.ne']
    linarith
  have hV_tend : Tendsto (fun m ↦ Convex.dualMixedVolume q
      (K₁ (ψ m) : Set (EuclideanSpace ℝ (Fin n))) Q) atTop
      (𝓝 (Convex.dualMixedVolume q (Klim : Set (EuclideanSpace ℝ (Fin n))) Q)) :=
    Convex.tendsto_dualMixedVolume_of_tendsto hψ_tend h0_lim hQ q
  have hV_lim_pos : 0 < Convex.dualMixedVolume q (Klim : Set (EuclideanSpace ℝ (Fin n))) Q :=
    Convex.dualMixedVolume_pos q
      ((Convex.isOriginConvexBody_toConvexBody_iff Klim).mpr h0_lim).isStarBody hQ
  have hJ_tend : Tendsto (fun m ↦ dualMixedFunJ q μ Q
      (fun u ↦ (K₁ (ψ m)).innerSupportFun u.1)) atTop
      (𝓝 (dualMixedFunJ q μ Q (fun u ↦ Klim.innerSupportFun u.1))) := by
    simp only [dualMixedFunJ_def, Convex.wulffShape_innerSupportFun_eq]
    exact (hint_tend.const_mul (μ.real univ)⁻¹).sub
      ((hV_tend.log hV_lim_pos.ne').const_mul q⁻¹)
  have hJ_tend_inf : Tendsto (fun m ↦ dualMixedFunJ q μ Q
      (fun u ↦ (K₁ (ψ m)).innerSupportFun u.1)) atTop (𝓝 infJ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun m : ℕ ↦ infJ + ((m : ℝ) + 1)⁻¹) atTop (𝓝 infJ) by
        simpa [one_div] using
          (tendsto_const_nhds (x := infJ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun m ↦ csInf_le hS_bdd ⟨⟨fun u ↦ (K₁ (ψ m)).innerSupportFun u.1,
        Convex.continuous_innerSupportFun_sphere _⟩,
        fun u ↦ lt_of_lt_of_le zero_lt_one (hone_le_K₁ (ψ m) u), rfl⟩)
      (fun m ↦ ?_)
    have hm_le : (m : ℝ) ≤ (φ (ψ m + k₀) : ℝ) := by
      exact_mod_cast (hψ_mono.id_le m).trans
        ((Nat.le_add_right (ψ m) k₀).trans (hφ.id_le (ψ m + k₀)))
    have hinv_le : ((φ (ψ m + k₀) : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    exact (hJK _).trans ((hg_lt _).le.trans (by linarith))
  have hJ_eq_inf : dualMixedFunJ q μ Q (fun u ↦ Klim.innerSupportFun u.1) = infJ :=
    tendsto_nhds_unique hJ_tend hJ_tend_inf
  refine ⟨Klim, h0_lim, fun g hg ↦ ?_⟩
  rw [hJ_eq_inf]
  exact csInf_le hS_bdd ⟨g, hg, rfl⟩

end Lem319

/-! ### Section 5: Theorem 1.4 (`thm4`) — Necessary and sufficient condition for `q < 0` -/

section Thm4

/-- Derivative at `t = 0` of the logarithmic support-function integral
`t ↦ ∫ u, log (h_K(u) + t * φ(u)) ∂μ` for a convex body `K` containing the origin in its interior,
a finite Borel measure `μ` on `S^{n-1}`, and a continuous perturbation `φ`. -/
theorem hasDerivAt_integral_log_linearPerturb {n : ℕ} [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ∫ u, Real.log (K.innerSupportFun u.1 + t * φ u) ∂μ)
      (∫ u, φ u / K.innerSupportFun u.1 ∂μ) 0 := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained K
  set r₀ := K.innerSupportFun y.1
  have hr₀_pos : 0 < r₀ := innerSupportFun_pos_of_zero_mem_interior K h0 y
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨z, -, hz_max⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    (φ.continuous.abs).continuousOn
  set M₀ := |φ z|
  have hM₀_nn : 0 ≤ M₀ := abs_nonneg _
  have hφ_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |φ u| ≤ M₀ :=
    fun u ↦ hz_max (mem_univ u)
  set δ := r₀ / (2 * (M₀ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hpos_on_ball : ∀ t ∈ ball (0 : ℝ) δ, ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      r₀ / 2 ≤ K.innerSupportFun u.1 + t * φ u := by
    intro t ht u
    have ht_lt : |t| < δ := by simpa [Real.dist_eq] using ht
    have hprod : |t * φ u| ≤ r₀ / 2 := by
      rw [abs_mul]
      calc |t| * |φ u| ≤ δ * M₀ := mul_le_mul ht_lt.le (hφ_le u) (abs_nonneg _) hδ_pos.le
        _ ≤ δ * (M₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ = r₀ / 2 := by dsimp [δ]; field_simp [show (M₀ + 1 : ℝ) ≠ 0 by linarith]
    have hneg := neg_le_of_abs_le hprod
    linarith [hy_le u]
  let F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun t u ↦ Real.log (K.innerSupportFun u.1 + t * φ u)
  let F' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun t u ↦ φ u / (K.innerSupportFun u.1 + t * φ u)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    refine ((Convex.continuous_innerSupportFun_sphere K).add
      (continuous_const.mul φ.continuous)).log (fun u ↦ ?_) |>.aestronglyMeasurable
    exact (lt_of_lt_of_le (half_pos hr₀_pos) (hpos_on_ball t ht u)).ne'
  have hF_int : Integrable (F 0) μ := by
    have hcont : Continuous (F 0) := by
      simpa [F] using (Convex.continuous_innerSupportFun_sphere K).log
        fun u ↦ (innerSupportFun_pos_of_zero_mem_interior K h0 u).ne'
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hcont : Continuous (F' 0) := by
      have h : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          φ u / K.innerSupportFun u.1) :=
        φ.continuous.div (Convex.continuous_innerSupportFun_sphere K)
          fun u ↦ (innerSupportFun_pos_of_zero_mem_interior K h0 u).ne'
      simpa [F'] using h
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ u ∂μ, ∀ t ∈ ball (0 : ℝ) δ, ‖F' t u‖ ≤ M₀ / (r₀ / 2) := by
    refine ae_of_all _ fun u t ht ↦ ?_
    have hden_pos : 0 < K.innerSupportFun u.1 + t * φ u :=
      lt_of_lt_of_le (half_pos hr₀_pos) (hpos_on_ball t ht u)
    rw [Real.norm_eq_abs]
    dsimp [F']
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_div₀ hM₀_nn (hφ_le u) (half_pos hr₀_pos) (hpos_on_ball t ht u)
  have hderiv : ∀ᵐ u ∂μ, ∀ t ∈ ball (0 : ℝ) δ, HasDerivAt (fun s ↦ F s u) (F' t u) t := by
    refine ae_of_all _ fun u t ht ↦ ?_
    have hden_pos : 0 < K.innerSupportFun u.1 + t * φ u :=
      lt_of_lt_of_le (half_pos hr₀_pos) (hpos_on_ball t ht u)
    have hlin : HasDerivAt (fun s : ℝ ↦ K.innerSupportFun u.1 + s * φ u) (φ u) t := by
      simpa using (hasDerivAt_id t |>.mul_const (φ u)).const_add (K.innerSupportFun u.1)
    exact hlin.log hden_pos.ne'
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF_int hF'_meas hbound
    (integrable_const (M₀ / (r₀ / 2))) hderiv).2
  simpa [F, F'] using hmain

/-- For `q < 0`, a convex body `K` containing the origin in its interior, and a star body `Q`,
the `q`-th dual curvature measure `C̃_q(K, Q)` is not concentrated in any closed hemisphere of
`S^{n-1}`. -/
theorem notConcentratedClosedHemisphere_dualCurvatureMeasure {n : ℕ} [NeZero n]
    (q : ℝ) (hq : q < 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    NotConcentratedClosedHemisphere (Convex.dualCurvatureMeasure q K Q) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_orig : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
  have hK_star : Convex.IsStarBody (K : Set (EuclideanSpace ℝ (Fin n))) := hK_orig.isStarBody
  obtain ⟨r, hr, R, hR_ge, hrK, hKR⟩ := hK_orig.exists_closedBall_subset_and_subset_closedBall
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR_ge
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨uQmin, -, huQmin⟩ := isCompact_univ.exists_isMinOn ⟨e₀, mem_univ e₀⟩
    hQ.continuous_radialFun.continuousOn
  set rQ := Convex.radialFun Q uQmin.1
  have hrQ_pos : 0 < rQ := hQ.radialFun_pos (ne_zero_unitSphere uQmin)
  have hnq_pos : 0 < (n : ℝ) - q := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    linarith
  set c₀ := R ^ q * rQ ^ ((n : ℝ) - q)
  have hc₀_pos : 0 < c₀ := mul_pos (rpow_pos_of_pos hR_pos q) (rpow_pos_of_pos hrQ_pos _)
  have hρK_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ≤ R := fun u ↦ by
    have hmem := Convex.radialFun_smul_mem K.isCompact (interior_subset h0) (ne_zero_unitSphere u)
    have hnorm := mem_closedBall_zero_iff.mp (hKR hmem)
    rw [norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _), norm_eq_of_mem_sphere u,
      mul_one] at hnorm
    exact hnorm
  have hint_lb : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      c₀ ≤ Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q) := fun u ↦
    mul_le_mul
      (rpow_le_rpow_of_nonpos (hK_star.radialFun_pos (ne_zero_unitSphere u)) (hρK_le u) hq.le)
      (rpow_le_rpow hrQ_pos.le (huQmin (mem_univ u)) hnq_pos.le)
      (rpow_nonneg hrQ_pos.le _) (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
  rw [notConcentratedClosedHemisphere_def]
  intro v hzero
  set ε := r / (2 * R)
  have hε_pos : 0 < ε := by positivity
  have hball_sub : ball v ε ⊆ Convex.reverseRadialGaussImage K (Metric.openHemisphere v.1) := by
    intro u hu
    rw [Convex.mem_reverseRadialGaussImage_iff]
    let w := Convex.radialGaussMap K u
    refine ⟨w, ?_, Convex.isOuterNormal_radialGaussMap K h0 u⟩
    rw [Metric.mem_openHemisphere]
    have hw := Convex.isOuterNormal_radialGaussMap K h0 u
    have hmem_rw : r • w.1 ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere w, mul_one]
    have hle_in := hw.inner_le hmem_rw
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w, one_pow,
      mul_one, Convex.radialBoundaryMap_def, real_inner_smul_right] at hle_in
    have hρ_pos : 0 < Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 :=
      hK_star.radialFun_pos (ne_zero_unitSphere u)
    have hwu_ge : r / R ≤ ⟪w.1, u.1⟫ := by
      have h1 : r / Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ≤ ⟪w.1, u.1⟫ :=
        (div_le_iff₀ hρ_pos).mpr (by linarith)
      exact (div_le_div_of_nonneg_left hr.le hρ_pos (hρK_le u)).trans h1
    have hdist_lt : ‖u.1 - v.1‖ < ε := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hu
    have hdiff_lt : |⟪w.1, u.1 - v.1⟫| < ε := by
      calc |⟪w.1, u.1 - v.1⟫| ≤ ‖w.1‖ * ‖u.1 - v.1‖ := abs_real_inner_le_norm _ _
        _ = ‖u.1 - v.1‖ := by rw [norm_eq_of_mem_sphere w, one_mul]
        _ < ε := hdist_lt
    have hsub : ⟪w.1, v.1⟫ = ⟪w.1, u.1⟫ - ⟪w.1, u.1 - v.1⟫ := by
      rw [inner_sub_right]; ring
    have hle_abs := le_abs_self ⟪w.1, u.1 - v.1⟫
    have heps_eq : r / R - ε = r / (2 * R) := by dsimp [ε]; ring
    linarith
  have hreal_eq : (Convex.dualCurvatureMeasure q K Q).real (Metric.openHemisphere v.1) = 0 := by
    simp [Measure.real, hzero]
  have hreal_pos : 0 < (Convex.dualCurvatureMeasure q K Q).real (Metric.openHemisphere v.1) := by
    rw [Convex.dualCurvatureMeasure_real_apply q K h0 hQ
      (Metric.isOpen_openHemisphere v.1).measurableSet]
    simp only [finrank_euclideanSpace_fin]
    have hint_V : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - q))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      simpa [finrank_euclideanSpace_fin] using Convex.integrable_radialFun_rpow_mul hK_star hQ q
    have h1 : c₀ * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real (ball v ε) ≤
        ∫ u in ball v ε,
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
            Convex.radialFun Q u.1 ^ ((n : ℝ) - q)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      have hmono := setIntegral_mono_on (s := ball v ε)
        (integrableOn_const (hs := measure_ne_top _ (ball v ε)))
        hint_V.integrableOn isOpen_ball.measurableSet fun u _ ↦ hint_lb u
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
    have h2 : ∫ u in ball v ε,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - q)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
        ∫ u in Convex.reverseRadialGaussImage K (Metric.openHemisphere v.1),
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
            Convex.radialFun Q u.1 ^ ((n : ℝ) - q)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      setIntegral_mono_set hint_V.integrableOn
        (ae_of_all _ fun u ↦ mul_nonneg (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
          (rpow_nonneg (Convex.radialFun_nonneg _ _) _))
        hball_sub.eventuallySubset
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hball_pos := toSphere_real_ball_pos v hε_pos
    exact mul_pos (inv_pos.mpr hn_pos) ((mul_pos hc₀_pos hball_pos).trans_le (h1.trans h2))
  linarith

/-- Theorem 1.4:
For `q < 0`, a star body `Q` in `ℝ^n`, and a finite Borel measure `μ` on `S^{n-1}`, there exists a
convex body `K` containing the origin in its interior such that `C̃_q(K, Q) = μ` if and only if
`μ` is not concentrated in any closed hemisphere of `S^{n-1}`. -/
theorem thm4_iff_negQ {n : ℕ} [NeZero n]
    {q : ℝ} (hq : q < 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ] :
    (∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex.dualCurvatureMeasure q K Q = μ) ↔
    NotConcentratedClosedHemisphere μ := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  constructor
  · rintro ⟨K, h0, rfl⟩
    exact notConcentratedClosedHemisphere_dualCurvatureMeasure q hq K h0 hQ
  · intro hμ
    obtain ⟨K, h0, hmin⟩ := lem319_exists_minimizer_negQ hq hQ hμ
    have hK_orig : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
      (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
    have hV_pos : 0 < Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q :=
      Convex.dualMixedVolume_pos q hK_orig.isStarBody hQ
    have hμ_pos : 0 < μ.real univ := hμ.measureReal_univ_pos
    have hvar : ∀ φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
        (μ.real univ)⁻¹ * ∫ u, φ u / K.innerSupportFun u.1 ∂μ =
          (Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q)⁻¹ *
            ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure q K Q) := by
      intro φ
      let F : ℝ → ℝ := fun t ↦ dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1 + t * φ u)
      have hloc_min : IsLocalMin F 0 := by
        obtain ⟨y, -, hy_le⟩ := sInf_range_innerSupportFun_attained K
        set r₀ := K.innerSupportFun y.1
        have hr₀_pos : 0 < r₀ := innerSupportFun_pos_of_zero_mem_interior K h0 y
        let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
        obtain ⟨z, -, hz_max⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
          (φ.continuous.abs).continuousOn
        set M₀ := |φ z|
        set δ := r₀ / (2 * (M₀ + 1))
        have hδ_pos : 0 < δ := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
        have hgt_pos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            0 < K.innerSupportFun u.1 + t * φ u := fun u ↦ by
          have ht_lt : |t| < δ := by simpa [Real.dist_eq] using ht
          have hprod : |t * φ u| ≤ r₀ / 2 := by
            rw [abs_mul]
            calc |t| * |φ u| ≤ δ * M₀ :=
                  mul_le_mul ht_lt.le (hz_max (mem_univ u)) (abs_nonneg _) hδ_pos.le
              _ ≤ δ * (M₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
              _ = r₀ / 2 := by
                dsimp [δ]
                field_simp [show (M₀ + 1 : ℝ) ≠ 0 by linarith [abs_nonneg (φ z)]]
          have hneg := neg_le_of_abs_le hprod
          linarith [hy_le u]
        let gt : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
          ⟨fun u ↦ K.innerSupportFun u.1 + t * φ u,
            (Convex.continuous_innerSupportFun_sphere K).add (continuous_const.mul φ.continuous)⟩
        have hF0 : F 0 = dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) := by
          simp [F]
        rw [hF0]
        exact hmin gt hgt_pos
      have hderiv1 : HasDerivAt
          (fun t ↦ (μ.real univ)⁻¹ * ∫ u, Real.log (K.innerSupportFun u.1 + t * φ u) ∂μ)
          ((μ.real univ)⁻¹ * ∫ u, φ u / K.innerSupportFun u.1 ∂μ) 0 :=
        (hasDerivAt_integral_log_linearPerturb K h0 φ).const_mul (μ.real univ)⁻¹
      have hV0_eq : Convex.dualMixedVolume q
          (Convex.wulffShape fun u ↦ K.innerSupportFun u.1 + (0 : ℝ) * φ u) Q =
          Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q := by
        simp [Convex.wulffShape_innerSupportFun_eq]
      have hderiv2 : HasDerivAt
          (fun t ↦ q⁻¹ * Real.log (Convex.dualMixedVolume q
            (Convex.wulffShape fun u ↦ K.innerSupportFun u.1 + t * φ u) Q))
          ((Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q)⁻¹ *
            ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure q K Q)) 0 := by
        have hV := hasDerivAt_dualMixedVolume_linearPerturb K h0 hQ φ.continuous q
        have hlog := hV.log (by rw [hV0_eq]; exact hV_pos.ne')
        refine (hlog.const_mul q⁻¹).congr_deriv ?_
        rw [hV0_eq]
        field_simp [hq.ne, hV_pos.ne']
      have hderivF : HasDerivAt F
          ((μ.real univ)⁻¹ * ∫ u, φ u / K.innerSupportFun u.1 ∂μ -
            (Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q)⁻¹ *
              ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure q K Q)) 0 := by
        refine (hderiv1.sub hderiv2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        simp [F, dualMixedFunJ_def]
      exact sub_eq_zero.mp (hloc_min.hasDerivAt_eq_zero hderivF)
    let μ₁ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.ofReal (μ.real univ)⁻¹ • μ
    let μ₂ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.ofReal (Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q)⁻¹ •
        Convex.dualCurvatureMeasure q K Q
    have : IsFiniteMeasure (Convex.dualCurvatureMeasure q K Q) :=
      Convex.isFiniteMeasure_dualCurvatureMeasure q K hQ
    have : IsFiniteMeasure μ₁ := by
      refine ⟨?_⟩
      simp only [μ₁, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    have : IsFiniteMeasure μ₂ := by
      refine ⟨?_⟩
      simp only [μ₂, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_lt_top (Convex.dualCurvatureMeasure q K Q) univ)
    have hμ_eq : μ₁ = μ₂ := by
      refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
      let φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
        ⟨fun u ↦ ψ u * K.innerSupportFun u.1,
          ψ.continuous.mul (Convex.continuous_innerSupportFun_sphere K)⟩
      have hdiv : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          φ u / K.innerSupportFun u.1 = ψ u := fun u ↦ by
        dsimp [φ]
        exact mul_div_cancel_right₀ (ψ u)
          (innerSupportFun_pos_of_zero_mem_interior K h0 u).ne'
      have hvar_ψ := hvar φ
      simp_rw [hdiv] at hvar_ψ
      simp only [μ₁, μ₂, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hμ_pos.le),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hV_pos.le)]
      exact hvar_ψ
    set c : ℝ := (μ.real univ /
      Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q) ^ (q⁻¹)
    have hc_pos : 0 < c := rpow_pos_of_pos (div_pos hμ_pos hV_pos) _
    refine ⟨c • K, zero_mem_interior_smul hc_pos K h0, ?_⟩
    rw [dualCurvatureMeasure_smul_left q K h0 Q hc_pos]
    have hcq : c ^ q = μ.real univ /
        Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q := by
      dsimp [c]
      rw [← Real.rpow_mul (div_pos hμ_pos hV_pos).le, inv_mul_cancel₀ hq.ne, Real.rpow_one]
    rw [hcq]
    have hscale := congrArg (fun ν ↦ ENNReal.ofReal (μ.real univ) • ν) hμ_eq
    dsimp only [μ₁, μ₂] at hscale
    rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul hμ_pos.le,
      ← ENNReal.ofReal_mul hμ_pos.le, mul_inv_cancel₀ hμ_pos.ne', ENNReal.ofReal_one,
      one_smul, ← div_eq_mul_inv] at hscale
    exact hscale.symm

end Thm4

end Papers.arxiv_2404_01962
