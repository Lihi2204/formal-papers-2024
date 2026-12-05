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
public import Papers.arxiv_2404_01962.NegativeQ

import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.OrthogonalGroup
import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Case `q = 0` for the Generalized Dual Minkowski Problem (`arXiv:2404.01962`)

This module formalizes Section 6 and Theorem 1.3 of
`arXiv:2404.01962`: *Existence of solutions to the generalized dual Minkowski problem* by
Mingyang Li, Yannan Liu, and Jian Lu. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01962.lem320_dualMixedEntropy_upper_bound`
- `Papers.arxiv_2404_01962.lem321_exists_minimizer_zeroQ`
- `Papers.arxiv_2404_01962.lem324_existence_zeroQ`
- `Papers.arxiv_2404_01962.thm3_iff_zeroQ`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section `\label{sec6}`
  (Lemmas `\label{lem320}`, and equations `\eqref{minP2}`,
  `\eqref{eq:108}`–`\eqref{eq:112}`) and Section 1 Theorem `\label{thm3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Auxiliary convex-body, symmetry, and spherical-integrability lemmas -/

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

private lemma innerSupportFun_neg_of_isOriginSymmetric {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsOriginSymmetric)
    (u : EuclideanSpace ℝ (Fin n)) :
    K.innerSupportFun (-u) = K.innerSupportFun u := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hz_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
    rw [← hz_eq, inner_neg_right, ← inner_neg_left]
    exact K.inner_le_innerSupportFun u (hK.neg_mem hz)
  · obtain ⟨z, hz, hz_eq⟩ := K.exists_mem_inner_eq_innerSupportFun u
    rw [← hz_eq]
    have hneg : ⟪-z, -u⟫ = ⟪z, u⟫ := by rw [inner_neg_left, inner_neg_right, neg_neg]
    rw [← hneg]
    exact K.inner_le_innerSupportFun (-u) (hK.neg_mem hz)

private lemma isOriginSymmetric_smul {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsOriginSymmetric) (c : ℝ) :
    (c • K).IsOriginSymmetric := by
  rw [ConvexBody.isOriginSymmetric_iff]
  intro x hx
  have hx' : x ∈ c • (K : Set (EuclideanSpace ℝ (Fin n))) := by
    rwa [← ConvexBody.coe_smul]
  obtain ⟨y, hy, rfl⟩ := hx'
  change -(c • y) ∈ ((c • K : ConvexBody _) : Set _)
  rw [ConvexBody.coe_smul, ← smul_neg]
  exact smul_mem_smul_set (hK.neg_mem hy)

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

private lemma toSphere_real_ball_pos {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {ε : ℝ} (hε : 0 < ε) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real (ball x ε) := by
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) := by
    refine ENNReal.toReal_pos ?_ (measure_ball_lt_top).ne
    exact isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)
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

private lemma volumeReal_pos_of_isStarBody {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    0 < volume.real Q := by
  rw [← Convex.dualMixedVolume_zero_eq_volumeReal Q hQ]
  exact Convex.dualMixedVolume_pos 0 hQ hQ

private lemma ae_coord_zero_ne_zero_toSphere {n : ℕ} [NeZero n] :
    ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere, u.1.ofLp 0 ≠ 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (ℝ ∙ (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))ᗮ
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ W := htop ▸ Submodule.mem_top
    have h0 : ⟪EuclideanSpace.single (0 : Fin n) (1 : ℝ),
        EuclideanSpace.single (0 : Fin n) (1 : ℝ)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    simp at h0
  have hW_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) (W : Set _) = 0 :=
    Measure.addHaar_submodule volume W hW_ne_top
  have hae_vol : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x.ofLp 0 ≠ 0 := by
    have hcompl : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∉ (W : Set _) :=
      ae_iff.mpr (by simpa using hW_null)
    filter_upwards [hcompl] with x hx hx0
    apply hx
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simpa [EuclideanSpace.inner_single_right] using hx0
  have hae_ray := Measure.ae_toSphere_ae_Ioi_of_ae (volume : Measure (EuclideanSpace ℝ (Fin n)))
    hae_vol
  filter_upwards [hae_ray] with u hu hu0
  have hfalse : ∀ᵐ t : ℝ ∂volume, t ∉ Ioi (0 : ℝ) := by
    filter_upwards [hu] with t ht ht_pos
    apply ht ht_pos
    simp [hu0]
  have hvol_zero : (volume : Measure ℝ) (Ioi (0 : ℝ)) = 0 := by
    have hset : Ioi (0 : ℝ) = {t : ℝ | ¬ t ∉ Ioi (0 : ℝ)} := by ext t; simp
    rw [hset]
    exact ae_iff.mp hfalse
  have hvol_pos : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
  exact hvol_pos.ne' hvol_zero

private lemma lintegral_abs_rpow_neg_half_Icc_lt_top :
    ∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ := by
  have hint_pos : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h1
    refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hint_neg : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) (Ico (-1) 0) volume := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
    have hpre : Neg.neg ⁻¹' Ioc (0 : ℝ) 1 = Ico (-1 : ℝ) 0 := by
      ext t
      simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Ioc (0 : ℝ) 1) (f := fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ)))).mpr hint_pos
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Ico
    simp
  have hunion : Icc (-1 : ℝ) 1 = Ico (-1 : ℝ) 0 ∪ ({0} ∪ Ioc (0 : ℝ) 1) := by
    ext t
    simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, h2⟩)
    · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hint_zero : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) ({0} : Set ℝ) volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact integrable_zero_measure
  have hint_all : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ))) (Icc (-1 : ℝ) 1) volume := by
    rw [hunion]
    exact hint_neg.union (hint_zero.union hint_pos)
  have hfin := hint_all.2
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hfin
  rw [Real.eNorm_eq_ofReal (rpow_nonneg (abs_nonneg t) _)]

private lemma integrable_log_inv_abs_coord_zero_toSphere {n : ℕ} [NeZero n] :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log (|u.1.ofLp 0|⁻¹))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let box : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ : Fin (m + 1) ↦ Icc (-1 : ℝ) 1)
  let box' : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Icc (-1 : ℝ) 1)
  have hbox_lint : ∫⁻ x in box, ENNReal.ofReal (|x 0| ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hpre : e ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ box') = box := by
      ext x
      simp only [mem_preimage, mem_prod, mem_univ_pi, box, box', e,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      constructor
      · intro ⟨h0, hrest⟩ i
        refine Fin.cases h0 (fun j ↦ ?_) i
        simpa [Fin.tail] using hrest j
      · intro hx
        exact ⟨hx 0, fun j ↦ hx (Fin.succ j)⟩
    have heq := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal (|p.1| ^ (-(1 / 2 : ℝ))))
      (Icc (-1 : ℝ) 1 ×ˢ box')
    rw [hpre] at heq
    have hmeas_g : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        ENNReal.ofReal (|p.1| ^ (-(1 / 2 : ℝ)))) :=
      ((continuous_abs.comp continuous_fst).measurable.pow_const _).ennreal_ofReal
    have hmeas_1d : Measurable (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) :=
      (continuous_abs.measurable.pow_const _).ennreal_ofReal
    have hprod_eq : ∫⁻ p in Icc (-1 : ℝ) 1 ×ˢ box',
        ENNReal.ofReal (|p.1| ^ (-(1 / 2 : ℝ))) ∂(volume.prod volume) =
        (∫⁻ t in Icc (-1 : ℝ) 1, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) ∂volume) *
          volume box' := by
      rw [← Measure.prod_restrict, lintegral_prod _ hmeas_g.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      exact lintegral_mul_const _ hmeas_1d
    have hbox'_lt : (volume : Measure (Fin m → ℝ)) box' < ⊤ := by
      rw [volume_pi_pi]
      refine ENNReal.prod_lt_top fun _ _ ↦ ?_
      simp
    have hlhs_eq : ∫⁻ x in box, ENNReal.ofReal (|x 0| ^ (-(1 / 2 : ℝ))) ∂volume =
        ∫⁻ x in box, ENNReal.ofReal (|(e x).1| ^ (-(1 / 2 : ℝ))) ∂volume := by
      congr 1
    rw [hlhs_eq, heq, hprod_eq]
    exact ENNReal.mul_lt_top lintegral_abs_rpow_neg_half_Icc_lt_top hbox'_lt
  have hball_lint : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ENNReal.ofReal (|x.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆
        (WithLp.ofLp (p := 2) (V := Fin (m + 1) → ℝ)) ⁻¹' box := by
      intro x hx i _
      have hnorm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hcoord : |x.ofLp i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact ⟨by linarith [neg_abs_le (x.ofLp i)],
        (le_abs_self (x.ofLp i)).trans (hcoord.trans hnorm.le)⟩
    have hmp := PiLp.volume_preserving_ofLp (Fin (m + 1))
    have hemb : MeasurableEmbedding (WithLp.ofLp (p := 2) (V := Fin (m + 1) → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.measurableEmbedding
    have heq := hmp.setLIntegral_comp_preimage_emb hemb
      (fun y : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (|y 0| ^ (-(1 / 2 : ℝ)))) box
    refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
    calc ∫⁻ x in (WithLp.ofLp (p := 2) (V := Fin (m + 1) → ℝ)) ⁻¹' box,
          ENNReal.ofReal (|x.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂volume
        = ∫⁻ y in box, ENNReal.ofReal (|y 0| ^ (-(1 / 2 : ℝ))) ∂volume := heq
      _ < ⊤ := hbox_lint
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
    (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).indicator
      (fun x ↦ ENNReal.ofReal (|x.ofLp 0| ^ (-(1 / 2 : ℝ))))
  have hf_meas : Measurable f := by
    refine Measurable.indicator ?_ measurableSet_ball
    have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x.ofLp 0) :=
      (continuous_apply (0 : Fin (m + 1))).comp (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) ↦ ℝ))
    exact ((continuous_abs.comp hcoord).measurable.pow_const (-(1 / 2 : ℝ))).ennreal_ofReal
  have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))) hf_meas
  have hfin_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1 = m := by
    simp
  rw [hfin_rank, lintegral_indicator measurableSet_ball] at hpolar
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume (Ioo (1 / 2 : ℝ) 1)
  have hc_pos : 0 < c := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc_ne_top : c ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hrad_lb : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      c * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * f (r • u.1) ∂volume := by
    intro u
    have hsub_Ioo : Ioo (1 / 2 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_trans (by norm_num) hr.1
    calc c * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ)))
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) *
            volume (Ioo (1 / 2 : ℝ) 1) := by dsimp [c]; ring
      _ = ∫⁻ _ in Ioo (1 / 2 : ℝ) 1,
            ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ)))
            ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ m) * f (r • u.1) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
            have hr_pos : 0 < r := lt_trans (by norm_num) hr.1
            have hmem : r • u.1 ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
                norm_eq_of_mem_sphere u, mul_one]
              exact hr.2
            have hf_val : f (r • u.1) =
                ENNReal.ofReal (r ^ (-(1 / 2 : ℝ)) * |u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) := by
              dsimp [f]
              rw [indicator_of_mem hmem]
              congr 1
              have hcoord : (r • u.1).ofLp 0 = r * u.1.ofLp 0 := rfl
              rw [hcoord, abs_mul, abs_of_pos hr_pos, Real.mul_rpow hr_pos.le (abs_nonneg _)]
            rw [hf_val, ENNReal.ofReal_mul (rpow_nonneg hr_pos.le _), ← mul_assoc]
            have hpow_ge : (1 / 2 : ℝ) ^ m ≤ r ^ m := pow_le_pow_left₀ (by norm_num) hr.1.le m
            have hrpow_ge : 1 ≤ r ^ (-(1 / 2 : ℝ)) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr.2.le (by norm_num)
            have hmul_le : ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ≤
                ENNReal.ofReal (r ^ m) * ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) := by
              rw [← ENNReal.ofReal_mul (pow_nonneg hr_pos.le m)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * 1 := (mul_one _).symm
                _ ≤ r ^ m * r ^ (-(1 / 2 : ℝ)) :=
                  mul_le_mul hpow_ge hrpow_ge zero_le_one (pow_nonneg hr_pos.le m)
            gcongr
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * f (r • u.1) ∂volume :=
            lintegral_mono_set hsub_Ioo
  have hsph_rpow_lt :
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂σ < ⊤ := by
    have hmul_lt : c * ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂σ < ⊤ := by
      calc c * ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂σ
          = ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
              c * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂σ :=
            (lintegral_const_mul' c _ hc_ne_top).symm
        _ ≤ ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
              (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * f (r • u.1) ∂volume) ∂σ :=
            lintegral_mono hrad_lb
        _ = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
              ENNReal.ofReal (|x.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂volume := hpolar.symm
        _ < ⊤ := hball_lint
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hmeas_log : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      Real.log (|u.1.ofLp 0|⁻¹)) := by
    have hcoord : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        u.1.ofLp 0) :=
      (continuous_apply (0 : Fin (m + 1))).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp continuous_subtype_val)
    exact Real.measurable_log.comp (continuous_abs.comp hcoord).measurable.inv
  refine ⟨hmeas_log.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ‖Real.log (|u.1.ofLp 0|⁻¹)‖ₑ ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) := by
    intro u
    by_cases hu0 : u.1.ofLp 0 = 0
    · simp [hu0]
    · have ht_pos : 0 < |u.1.ofLp 0| := abs_pos.mpr hu0
      have ht_le : |u.1.ofLp 0| ≤ 1 := by
        calc |u.1.ofLp 0| ≤ ‖u.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u.1 0
          _ = 1 := norm_eq_of_mem_sphere u
      have hlog_nn : 0 ≤ Real.log (|u.1.ofLp 0|⁻¹) :=
        Real.log_nonneg (one_le_inv₀ ht_pos |>.mpr ht_le)
      have hlog_le : Real.log (|u.1.ofLp 0|⁻¹) ≤ 2 * |u.1.ofLp 0| ^ (-(1 / 2 : ℝ)) := by
        have hident : Real.log (|u.1.ofLp 0|⁻¹) =
            2 * Real.log (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_inv, Real.log_rpow ht_pos]
          ring
        have hsub1 : Real.log (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ≤
            |u.1.ofLp 0| ^ (-(1 / 2 : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (rpow_pos_of_pos ht_pos _)
        linarith
      rw [Real.eNorm_eq_ofReal hlog_nn, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hlog_le
  calc ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ‖Real.log (|u.1.ofLp 0|⁻¹)‖ₑ ∂σ
      ≤ ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ENNReal.ofReal 2 * ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂σ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal 2 * ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ENNReal.ofReal (|u.1.ofLp 0| ^ (-(1 / 2 : ℝ))) ∂σ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsph_rpow_lt

end Helpers

/-! ### Section 2: Lemma 6.1 (`lem320`) — Upper bound for the dual mixed entropy -/

section Lem320

/-- Upper bound for the dual mixed entropy: for any star body `Q` in `ℝ^n`, there exists a positive
constant `C_Q` depending only on `n` and `Q` such that for every origin-symmetric convex body `K`
containing the origin in its interior, `Ẽ(K, Q) ≤ vol(Q) * log (min ρ_K) + C_Q`. -/
theorem lem320_dualMixedEntropy_upper_bound {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    ∃ C_Q : ℝ, 0 < C_Q ∧
      ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin n))),
        K.IsOriginSymmetric →
        (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) →
        Convex.dualMixedEntropy (K : Set (EuclideanSpace ℝ (Fin n))) Q ≤
          volume.real Q * Real.log (sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)) + C_Q := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨uQmax, -, huQmax⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    hQ.continuous_radialFun.continuousOn
  set RQ := Convex.radialFun Q uQmax.1
  have hRQ_ge : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Convex.radialFun Q u.1 ≤ RQ :=
    fun u ↦ huQmax (mem_univ u)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hint_log_e0 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log (|u.1.ofLp 0|⁻¹)) σ := integrable_log_inv_abs_coord_zero_toSphere
  set I₀ : ℝ := ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Real.log (|u.1.ofLp 0|⁻¹) ∂σ
  set J_Q : ℝ := (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Real.log (Convex.radialFun Q u.1) * Convex.radialFun Q u.1 ^ n ∂σ
  set C_Q : ℝ := max 1 ((n : ℝ)⁻¹ * RQ ^ n * I₀ - J_Q + 1)
  have hC_Q_pos : 0 < C_Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_Q, hC_Q_pos, fun K hK_symm h0 ↦ ?_⟩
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
  have hsupp_neg : K.innerSupportFun (-u₀.1) = r := by
    rw [innerSupportFun_neg_of_isOriginSymmetric hK_symm, hsupp_eq]
  have habs_inv : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |⟪u.1, u₀.1⟫| / r ≤ (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ := by
    intro u
    have h1 := inner_div_innerSupportFun_le_inv_radialFun K h0 u u₀
    rw [hsupp_eq] at h1
    have h2 := inner_div_innerSupportFun_le_inv_radialFun K h0 u (-u₀)
    have h2' : -⟪u.1, u₀.1⟫ / r ≤
        (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ := by
      simpa [coe_neg_sphere, inner_neg_right, hsupp_neg] using h2
    rcases le_total 0 ⟪u.1, u₀.1⟫ with hpos | hneg
    · rwa [abs_of_nonneg hpos]
    · rwa [abs_of_nonpos hneg]
  have hlog_pt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪u.1, u₀.1⟫ ≠ 0 →
      Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) ≤
        Real.log r + Real.log (|⟪u.1, u₀.1⟫|⁻¹) := by
    intro u hne
    have hρ_pos : 0 < Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 :=
      hK_star.radialFun_pos (ne_zero_unitSphere u)
    have habs_pos : 0 < |⟪u.1, u₀.1⟫| := abs_pos.mpr hne
    have hρ_le : Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ≤
        r * |⟪u.1, u₀.1⟫|⁻¹ := by
      have h1 : |⟪u.1, u₀.1⟫| / r ≤
          (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ := habs_inv u
      have h2 : Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 *
          (|⟪u.1, u₀.1⟫| / r) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        rwa [mul_inv_cancel₀ hρ_pos.ne'] at hm
      have h3 : Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 * |⟪u.1, u₀.1⟫| ≤ r := by
        have hm := mul_le_mul_of_nonneg_right h2 hr_pos.le
        have hEq : Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 *
            (|⟪u.1, u₀.1⟫| / r) * r =
            Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 * |⟪u.1, u₀.1⟫| := by
          field_simp [hr_pos.ne']
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ habs_pos]
      exact h3
    calc Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)
        ≤ Real.log (r * |⟪u.1, u₀.1⟫|⁻¹) := Real.log_le_log hρ_pos hρ_le
      _ = Real.log r + Real.log (|⟪u.1, u₀.1⟫|⁻¹) :=
        Real.log_mul hr_pos.ne' (inv_ne_zero habs_pos.ne')
  obtain ⟨e, he⟩ :=
    LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) u₀.2 e₀.2
  let T := Convex.toHomeomorphSphere e
  have hT_mp : MeasurePreserving T σ σ := measurePreserving_toHomeomorphSphere e
  have hT_coord : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (T u).1.ofLp 0 = ⟪u.1, u₀.1⟫ := fun u ↦ by
    have h1 : ⟪(T u).1, e₀.1⟫ = ⟪u.1, u₀.1⟫ := by
      rw [Convex.toHomeomorphSphere_apply, ← he, e.inner_map_map]
    simpa [e₀, EuclideanSpace.inner_single_right] using h1
  have hae_ne : ∀ᵐ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂σ, ⟪u.1, u₀.1⟫ ≠ 0 := by
    have hae_comp := hT_mp.quasiMeasurePreserving.ae ae_coord_zero_ne_zero_toSphere
    filter_upwards [hae_comp] with u hu
    rwa [hT_coord u] at hu
  have hint_log_u0 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log (|⟪u.1, u₀.1⟫|⁻¹)) σ := by
    have hcomp := (hT_mp.integrable_comp_emb T.measurableEmbedding).mpr hint_log_e0
    simpa [Function.comp_def, hT_coord] using hcomp
  have hrot_int : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.log (|⟪u.1, u₀.1⟫|⁻¹) ∂σ = I₀ := by
    have hchange := hT_mp.integral_comp T.measurableEmbedding
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ Real.log (|v.1.ofLp 0|⁻¹))
    simpa [hT_coord, I₀] using hchange
  have hint_logK_Q : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
        Convex.radialFun Q u.1 ^ n) σ :=
    (((hK_star.continuous_radialFun.log fun u ↦
      (hK_star.radialFun_pos (ne_zero_unitSphere u)).ne').mul
      (hQ.continuous_radialFun.pow n))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_logQ_Q : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.log (Convex.radialFun Q u.1) * Convex.radialFun Q u.1 ^ n) σ :=
    (((hQ.continuous_radialFun.log fun u ↦
      (hQ.radialFun_pos (ne_zero_unitSphere u)).ne').mul
      (hQ.continuous_radialFun.pow n))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_Qn : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun Q u.1 ^ n) σ :=
    (hQ.continuous_radialFun.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hent_split : Convex.dualMixedEntropy (K : Set (EuclideanSpace ℝ (Fin n))) Q =
      (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
          Convex.radialFun Q u.1 ^ n ∂σ - J_Q := by
    rw [Convex.dualMixedEntropy_def]
    simp only [finrank_euclideanSpace_fin]
    have hfn : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 /
          Convex.radialFun Q u.1) * Convex.radialFun Q u.1 ^ n) =
        fun u ↦ Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
          Convex.radialFun Q u.1 ^ n -
          Real.log (Convex.radialFun Q u.1) * Convex.radialFun Q u.1 ^ n := by
      ext u
      rw [Real.log_div (hK_star.radialFun_pos (ne_zero_unitSphere u)).ne'
        (hQ.radialFun_pos (ne_zero_unitSphere u)).ne', sub_mul]
    rw [hfn, integral_sub hint_logK_Q hint_logQ_Q, mul_sub]
  have hvolQ_eq : (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun Q u.1 ^ n ∂σ = volume.real Q := by
    have h0V := Convex.dualMixedVolume_zero_eq_volumeReal Q hQ
    rw [Convex.dualMixedVolume_def] at h0V
    simpa [finrank_euclideanSpace_fin] using h0V
  have hmono_int : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
        Convex.radialFun Q u.1 ^ n ∂σ ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Real.log r * Convex.radialFun Q u.1 ^ n +
          RQ ^ n * Real.log (|⟪u.1, u₀.1⟫|⁻¹)) ∂σ := by
    refine integral_mono_ae hint_logK_Q
      ((hint_Qn.const_mul (Real.log r)).add (hint_log_u0.const_mul (RQ ^ n))) ?_
    filter_upwards [hae_ne] with u hu
    have hQ_nn : 0 ≤ Convex.radialFun Q u.1 := Convex.radialFun_nonneg Q u.1
    have hQn_le : Convex.radialFun Q u.1 ^ n ≤ RQ ^ n := pow_le_pow_left₀ hQ_nn (hRQ_ge u) n
    have habs_le : |⟪u.1, u₀.1⟫| ≤ 1 := by
      calc |⟪u.1, u₀.1⟫| ≤ ‖u.1‖ * ‖u₀.1‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere u₀, mul_one]
    have hlog_nn : 0 ≤ Real.log (|⟪u.1, u₀.1⟫|⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ (abs_pos.mpr hu)).mpr habs_le)
    calc Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
          Convex.radialFun Q u.1 ^ n
        ≤ (Real.log r + Real.log (|⟪u.1, u₀.1⟫|⁻¹)) * Convex.radialFun Q u.1 ^ n :=
          mul_le_mul_of_nonneg_right (hlog_pt u hu) (pow_nonneg hQ_nn n)
      _ = Real.log r * Convex.radialFun Q u.1 ^ n +
          Convex.radialFun Q u.1 ^ n * Real.log (|⟪u.1, u₀.1⟫|⁻¹) := by ring
      _ ≤ Real.log r * Convex.radialFun Q u.1 ^ n +
          RQ ^ n * Real.log (|⟪u.1, u₀.1⟫|⁻¹) := by
          gcongr
  have hrhs_eval : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Real.log r * Convex.radialFun Q u.1 ^ n +
        RQ ^ n * Real.log (|⟪u.1, u₀.1⟫|⁻¹)) ∂σ =
      Real.log r * (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun Q u.1 ^ n ∂σ) + RQ ^ n * I₀ := by
    rw [integral_add (hint_Qn.const_mul _) (hint_log_u0.const_mul _),
      integral_const_mul, integral_const_mul, hrot_int]
  rw [hrhs_eval] at hmono_int
  have hscaled : (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
        Convex.radialFun Q u.1 ^ n ∂σ ≤
      volume.real Q * Real.log r + (n : ℝ)⁻¹ * RQ ^ n * I₀ := by
    have hm := mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr hn_pos.le)
    calc (n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Real.log (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) *
            Convex.radialFun Q u.1 ^ n ∂σ
        ≤ (n : ℝ)⁻¹ * (Real.log r * (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Convex.radialFun Q u.1 ^ n ∂σ) + RQ ^ n * I₀) := hm
      _ = ((n : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            Convex.radialFun Q u.1 ^ n ∂σ) * Real.log r + (n : ℝ)⁻¹ * RQ ^ n * I₀ := by ring
      _ = volume.real Q * Real.log r + (n : ℝ)⁻¹ * RQ ^ n * I₀ := by rw [hvolQ_eq]
  have hC_ge : (n : ℝ)⁻¹ * RQ ^ n * I₀ - J_Q ≤ C_Q := by
    have hle := le_max_right (1 : ℝ) ((n : ℝ)⁻¹ * RQ ^ n * I₀ - J_Q + 1)
    linarith
  linarith [hent_split, hscaled, hC_ge]

end Lem320

/-! ### Section 3: Lemma 6.2 (`lem321`) — Existence of a minimizer of `J̃` for `q = 0` -/

section Lem321

private lemma dualEntropyFunJ_subseq_lower_bound {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedClosedHemisphere μ)
    (K : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK_symm : ∀ k, (K k).IsOriginSymmetric)
    (h0 : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K k : Set (EuclideanSpace ℝ (Fin n))))
    (hmin : ∀ k, sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K k).innerSupportFun u.1) = 1) :
    ∃ (φ : ℕ → ℕ) (ε₀ δ₀ C₀ : ℝ) (k₀ : ℕ),
      StrictMono φ ∧ ε₀ ∈ Ioo (0 : ℝ) 1 ∧ δ₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k ≥ k₀,
        Real.log ((δ₀ / 2) *
          (sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (K (φ k)).innerSupportFun u.1)) ^ ε₀) - C₀ ≤
        dualEntropyFunJ μ Q (fun u ↦ (K (φ k)).innerSupportFun u.1) := by
  obtain ⟨C_Q, _, hEnt_ub⟩ := lem320_dualMixedEntropy_upper_bound hQ
  obtain ⟨φ, ε₀, δ₀, k₀, hφ, hε₀, hδ₀, hent⟩ :=
    lemEnt1_nonsymm_entropy_lower_bound_of_sInf_eq_one hμ K h0 hmin
  have hvolQ_pos : 0 < volume.real Q := volumeReal_pos_of_isStarBody hQ
  refine ⟨φ, ε₀, δ₀, (volume.real Q)⁻¹ * C_Q, k₀, hφ, hε₀, hδ₀, fun k hk ↦ ?_⟩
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
  have hE_ub : Convex.dualMixedEntropy (K (φ k) : Set (EuclideanSpace ℝ (Fin n))) Q ≤ C_Q := by
    have h := hEnt_ub (K (φ k)) (hK_symm (φ k)) (h0 (φ k))
    simpa [hmin_rad] using h
  have hE_term : (volume.real Q)⁻¹ * Convex.dualMixedEntropy
      (Convex.wulffShape fun u ↦ (K (φ k)).innerSupportFun u.1) Q ≤
      (volume.real Q)⁻¹ * C_Q := by
    rw [Convex.wulffShape_innerSupportFun_eq (K (φ k))]
    exact mul_le_mul_of_nonneg_left hE_ub (inv_nonneg.mpr hvolQ_pos.le)
  rw [dualEntropyFunJ_def]
  linarith [hent k hk]

private lemma normalize_symm_body_from_continuous_zeroQ {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (hg : ∀ u, 0 < g u)
    (heven : ∀ u, g (-u) = g u) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        K.innerSupportFun u.1) = 1 ∧
      dualEntropyFunJ μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualEntropyFunJ μ Q g := by
  let K₀ := Convex.wulffShapeBody g hg
  have hK₀_symm : K₀.IsOriginSymmetric := isOriginSymmetric_wulffShapeBody hg heven
  have h0₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody g hg
  obtain ⟨y, hy_eq, hy_le⟩ := sInf_range_innerSupportFun_attained K₀
  set r := sInf (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K₀.innerSupportFun u.1)
  have hr_pos : 0 < r := by
    rw [← hy_eq]
    exact innerSupportFun_pos_of_zero_mem_interior K₀ h0₀ y
  let K := r⁻¹ • K₀
  have hK_symm : K.IsOriginSymmetric := isOriginSymmetric_smul hK₀_symm r⁻¹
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
  have hJ_eq : dualEntropyFunJ μ Q (fun u ↦ K.innerSupportFun u.1) =
      dualEntropyFunJ μ Q (fun u ↦ K₀.innerSupportFun u.1) := by
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K.innerSupportFun u.1) =
        fun u ↦ r⁻¹ * K₀.innerSupportFun u.1 := funext hsupp
    rw [hfun]
    exact dualEntropyFunJ_smul hμ hQ (Convex.continuous_innerSupportFun_sphere K₀)
      (fun u ↦ innerSupportFun_pos_of_zero_mem_interior K₀ h0₀ u) (inv_pos.mpr hr_pos)
  refine ⟨K, hK_symm, h0, hmin, ?_⟩
  rw [hJ_eq]
  exact dualEntropyFunJ_innerSupportFun_le Q hg

/-- Existence of an origin-symmetric minimizer for the `q = 0` dual-entropy variational functional:
for any star body `Q` in `ℝ^n` and any finite even Borel measure `μ` on `S^{n-1}` not concentrated
on any great subsphere, `dualEntropyFunJ μ Q` attains its minimum over positive even continuous
functions on `S^{n-1}` at the support function `h_K` of an origin-symmetric convex body `K`
containing the origin in its interior. -/
theorem lem321_exists_minimizer_zeroQ {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ)
    (hμ : NotConcentratedGreatSubsphere μ) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
        (∀ u, 0 < g u) → (∀ u, g (-u) = g u) →
        dualEntropyFunJ μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualEntropyFunJ μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hμ_hem : NotConcentratedClosedHemisphere μ :=
    notConcentratedClosedHemisphere_of_even hμ_even hμ
  let S : Set ℝ := {v | ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
    (∀ u, 0 < g u) ∧ (∀ u, g (-u) = g u) ∧ dualEntropyFunJ μ Q g = v}
  have hS_ne : S.Nonempty := ⟨dualEntropyFunJ μ Q (ContinuousMap.const _ 1),
    ⟨ContinuousMap.const _ 1, fun _ ↦ zero_lt_one, fun _ ↦ rfl, rfl⟩⟩
  have hS_bdd : BddBelow S := by
    by_contra hnbdd
    have hex : ∀ k : ℕ, ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
        (∀ u, 0 < g u) ∧ (∀ u, g (-u) = g u) ∧ dualEntropyFunJ μ Q g ≤ -(k : ℝ) := fun k ↦ by
      by_contra h
      push Not at h
      apply hnbdd
      refine ⟨-(k : ℝ), ?_⟩
      rintro v ⟨g, hg, heven, rfl⟩
      exact (h g hg heven).le
    choose g hg heven hg_le using hex
    choose K hK_symm h0 hmin hJK using fun k ↦
      normalize_symm_body_from_continuous_zeroQ hQ hμ.ne_zero (g k) (hg k) (heven k)
    obtain ⟨φ, ε₀, δ₀, C₀, k₀, hφ, hε₀, hδ₀, hlb⟩ :=
      dualEntropyFunJ_subseq_lower_bound hQ hμ_hem K hK_symm h0 hmin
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
      (∀ u, 0 < g u) ∧ (∀ u, g (-u) = g u) ∧
      dualEntropyFunJ μ Q g < infJ + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hlt : infJ < infJ + ((k : ℝ) + 1)⁻¹ := by
      linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
    obtain ⟨v, ⟨g, hg, heven, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨g, hg, heven, hv⟩
  choose g hg heven hg_lt using hex_min
  choose K hK_symm h0 hmin hJK using fun k ↦
    normalize_symm_body_from_continuous_zeroQ hQ hμ.ne_zero (g k) (hg k) (heven k)
  obtain ⟨φ, ε₀, δ₀, C₀, k₀, hφ, hε₀, hδ₀, hlb⟩ :=
    dualEntropyFunJ_subseq_lower_bound hQ hμ_hem K hK_symm h0 hmin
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
    have hJ_ub : dualEntropyFunJ μ Q (fun u ↦ (K₁ k).innerSupportFun u.1) ≤ infJ + 1 :=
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
  have hKlim_even : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Klim.innerSupportFun (-u).1 = Klim.innerSupportFun u.1 := by
    intro u
    have h1 := hsupp_unif.tendsto_at (-u)
    have h2 := hsupp_unif.tendsto_at u
    have heq_seq : (fun m ↦ (K₁ (ψ m)).innerSupportFun (-u).1) =
        fun m ↦ (K₁ (ψ m)).innerSupportFun u.1 := by
      ext m
      exact innerSupportFun_neg_of_isOriginSymmetric (hK_symm _) u.1
    rw [heq_seq] at h1
    exact tendsto_nhds_unique h1 h2
  have hKlim_symm : Klim.IsOriginSymmetric := by
    rw [ConvexBody.isOriginSymmetric_iff]
    intro x hx
    change -x ∈ (Klim : Set (EuclideanSpace ℝ (Fin n)))
    have hx' : x ∈ (Klim : Set (EuclideanSpace ℝ (Fin n))) := hx
    rw [← Convex.wulffShape_innerSupportFun_eq Klim] at hx' ⊢
    exact (isOriginSymmetric_wulffShape (f := fun u ↦ Klim.innerSupportFun u.1) hKlim_even).neg_mem
      hx'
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
  have hE_tend : Tendsto (fun m ↦ Convex.dualMixedEntropy
      (K₁ (ψ m) : Set (EuclideanSpace ℝ (Fin n))) Q) atTop
      (𝓝 (Convex.dualMixedEntropy (Klim : Set (EuclideanSpace ℝ (Fin n))) Q)) :=
    Convex.tendsto_dualMixedEntropy_of_tendsto hψ_tend h0_lim hQ
  have hJ_tend : Tendsto (fun m ↦ dualEntropyFunJ μ Q
      (fun u ↦ (K₁ (ψ m)).innerSupportFun u.1)) atTop
      (𝓝 (dualEntropyFunJ μ Q (fun u ↦ Klim.innerSupportFun u.1))) := by
    simp only [dualEntropyFunJ_def, Convex.wulffShape_innerSupportFun_eq]
    exact (hint_tend.const_mul (μ.real univ)⁻¹).sub (hE_tend.const_mul (volume.real Q)⁻¹)
  have hJ_tend_inf : Tendsto (fun m ↦ dualEntropyFunJ μ Q
      (fun u ↦ (K₁ (ψ m)).innerSupportFun u.1)) atTop (𝓝 infJ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun m : ℕ ↦ infJ + ((m : ℝ) + 1)⁻¹) atTop (𝓝 infJ) by
        simpa [one_div] using
          (tendsto_const_nhds (x := infJ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun m ↦ csInf_le hS_bdd ⟨⟨fun u ↦ (K₁ (ψ m)).innerSupportFun u.1,
        Convex.continuous_innerSupportFun_sphere _⟩,
        fun u ↦ lt_of_lt_of_le zero_lt_one (hone_le_K₁ (ψ m) u),
        fun u ↦ innerSupportFun_neg_of_isOriginSymmetric (hK_symm _) u.1, rfl⟩)
      (fun m ↦ ?_)
    have hm_le : (m : ℝ) ≤ (φ (ψ m + k₀) : ℝ) := by
      exact_mod_cast (hψ_mono.id_le m).trans
        ((Nat.le_add_right (ψ m) k₀).trans (hφ.id_le (ψ m + k₀)))
    have hinv_le : ((φ (ψ m + k₀) : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    exact (hJK _).trans ((hg_lt _).le.trans (by linarith))
  have hJ_eq_inf : dualEntropyFunJ μ Q (fun u ↦ Klim.innerSupportFun u.1) = infJ :=
    tendsto_nhds_unique hJ_tend hJ_tend_inf
  refine ⟨Klim, hKlim_symm, h0_lim, fun g hg heven ↦ ?_⟩
  rw [hJ_eq_inf]
  exact csInf_le hS_bdd ⟨g, hg, heven, rfl⟩

end Lem321

/-! ### Section 4: Lemma 6.3 (`lem324`) and Theorem 1.3 (`thm3`) — Characterization for `q = 0` -/

section Thm3

private lemma integral_symmetrize_of_isEvenSphereMeasure {n : ℕ}
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure ν]
    (hν : ConvexBody.IsEvenSphereMeasure ν)
    (ψ : BoundedContinuousFunction (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ℝ) :
    ∫ u, ((ψ u + ψ (-u)) / 2) ∂ν = ∫ u, ψ u ∂ν := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint1 : Integrable (fun u ↦ ψ u) ν :=
    ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun u ↦ ψ (-u)) ν :=
    (ψ.continuous.comp continuous_neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hneg : ∫ u, ψ (-u) ∂ν = ∫ u, ψ u ∂ν :=
    (ConvexBody.isEvenSphereMeasure_iff_forall_boundedContinuous.mp hν) ψ
  have hfn : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (ψ u + ψ (-u)) / 2) =
      fun u ↦ (1 / 2 : ℝ) * (ψ u + ψ (-u)) := by ext u; ring
  rw [hfn, integral_const_mul, integral_add hint1 hint2, hneg]
  ring

/-- Lemma 6.3:
Sufficiency part of Theorem 1.3: if `Q` is an origin-symmetric star body in `ℝ^n` and `μ` is a
finite even Borel measure on `S^{n-1}` not concentrated on any great subsphere with
`μ(S^{n-1}) = vol(Q)`, then there exists an origin-symmetric convex body `K` containing the origin
in its interior such that `C̃_0(K, Q) = μ`. -/
theorem lem324_existence_zeroQ {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (hQ_symm : IsOriginSymmetricSet Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ)
    (hμ : NotConcentratedGreatSubsphere μ)
    (hvol : μ.real univ = volume.real Q) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex.dualCurvatureMeasure 0 K Q = μ := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨K, hK_symm, h0, hmin⟩ := lem321_exists_minimizer_zeroQ hQ hμ_even hμ
  have hμ_pos : 0 < μ.real univ := hμ.measureReal_univ_pos
  have hvar : ∀ φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
      (∀ u, φ (-u) = φ u) →
      ∫ u, φ u / K.innerSupportFun u.1 ∂μ =
        ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure 0 K Q) := by
    intro φ hφ_even
    let F : ℝ → ℝ := fun t ↦ dualEntropyFunJ μ Q (fun u ↦ K.innerSupportFun u.1 + t * φ u)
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
      have hgt_even : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun (-u).1 + t * φ (-u) = K.innerSupportFun u.1 + t * φ u := fun u ↦ by
        rw [coe_neg_sphere, innerSupportFun_neg_of_isOriginSymmetric hK_symm, hφ_even u]
      let gt : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
        ⟨fun u ↦ K.innerSupportFun u.1 + t * φ u,
          (Convex.continuous_innerSupportFun_sphere K).add (continuous_const.mul φ.continuous)⟩
      have hF0 : F 0 = dualEntropyFunJ μ Q (fun u ↦ K.innerSupportFun u.1) := by
        simp [F]
      rw [hF0]
      exact hmin gt hgt_pos hgt_even
    have hderiv1 : HasDerivAt
        (fun t ↦ (μ.real univ)⁻¹ * ∫ u, Real.log (K.innerSupportFun u.1 + t * φ u) ∂μ)
        ((μ.real univ)⁻¹ * ∫ u, φ u / K.innerSupportFun u.1 ∂μ) 0 :=
      (hasDerivAt_integral_log_linearPerturb K h0 φ).const_mul (μ.real univ)⁻¹
    have hderiv2 : HasDerivAt
        (fun t ↦ (volume.real Q)⁻¹ * Convex.dualMixedEntropy
          (Convex.wulffShape fun u ↦ K.innerSupportFun u.1 + t * φ u) Q)
        ((volume.real Q)⁻¹ *
          ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure 0 K Q)) 0 :=
      (hasDerivAt_dualMixedEntropy_linearPerturb K h0 hQ φ.continuous).const_mul (volume.real Q)⁻¹
    have hderivF : HasDerivAt F
        ((μ.real univ)⁻¹ * ∫ u, φ u / K.innerSupportFun u.1 ∂μ -
          (volume.real Q)⁻¹ *
            ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure 0 K Q)) 0 := by
      refine (hderiv1.sub hderiv2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [F, dualEntropyFunJ_def]
    have hzero := sub_eq_zero.mp (hloc_min.hasDerivAt_eq_zero hderivF)
    rw [← hvol] at hzero
    exact mul_left_cancel₀ (inv_ne_zero hμ_pos.ne') hzero
  have : IsFiniteMeasure (Convex.dualCurvatureMeasure 0 K Q) :=
    Convex.isFiniteMeasure_dualCurvatureMeasure 0 K hQ
  have hC0_even : ConvexBody.IsEvenSphereMeasure (Convex.dualCurvatureMeasure 0 K Q) :=
    isEvenSphereMeasure_dualCurvatureMeasure 0 K hK_symm hQ_symm
  refine ⟨K, hK_symm, h0, ?_⟩
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  let φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    ⟨fun u ↦ ((ψ u + ψ (-u)) / 2) * K.innerSupportFun u.1,
      ((ψ.continuous.add (ψ.continuous.comp continuous_neg)).div_const 2).mul
        (Convex.continuous_innerSupportFun_sphere K)⟩
  have hφ_even : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, φ (-u) = φ u := fun u ↦ by
    dsimp [φ]
    rw [neg_neg, add_comm (ψ (-u)) (ψ u), innerSupportFun_neg_of_isOriginSymmetric hK_symm]
  have hdiv : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ u / K.innerSupportFun u.1 = (ψ u + ψ (-u)) / 2 := fun u ↦ by
    dsimp [φ]
    exact mul_div_cancel_right₀ _ (innerSupportFun_pos_of_zero_mem_interior K h0 u).ne'
  have hvar_ψ := hvar φ hφ_even
  simp_rw [hdiv] at hvar_ψ
  rw [← integral_symmetrize_of_isEvenSphereMeasure hC0_even ψ,
    ← integral_symmetrize_of_isEvenSphereMeasure hμ_even ψ]
  exact hvar_ψ.symm

private lemma notConcentratedClosedHemisphere_dualCurvatureMeasure_zero {n : ℕ} [NeZero n]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    NotConcentratedClosedHemisphere (Convex.dualCurvatureMeasure 0 K Q) := by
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
  set c₀ := rQ ^ (n : ℝ)
  have hc₀_pos : 0 < c₀ := rpow_pos_of_pos hrQ_pos _
  have hρK_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ≤ R := fun u ↦ by
    have hmem := Convex.radialFun_smul_mem K.isCompact (interior_subset h0) (ne_zero_unitSphere u)
    have hnorm := mem_closedBall_zero_iff.mp (hKR hmem)
    rw [norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _), norm_eq_of_mem_sphere u,
      mul_one] at hnorm
    exact hnorm
  have hint_lb : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      c₀ ≤ Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ (0 : ℝ) *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - 0) := fun u ↦ by
    simp only [Real.rpow_zero, one_mul, sub_zero]
    exact rpow_le_rpow hrQ_pos.le (huQmin (mem_univ u)) (Nat.cast_nonneg n)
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
  have hreal_eq : (Convex.dualCurvatureMeasure 0 K Q).real (Metric.openHemisphere v.1) = 0 := by
    simp [Measure.real, hzero]
  have hreal_pos : 0 < (Convex.dualCurvatureMeasure 0 K Q).real (Metric.openHemisphere v.1) := by
    rw [Convex.dualCurvatureMeasure_real_apply 0 K h0 hQ
      (Metric.isOpen_openHemisphere v.1).measurableSet]
    simp only [finrank_euclideanSpace_fin]
    have hint_V : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ (0 : ℝ) *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - 0))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      simpa [finrank_euclideanSpace_fin] using Convex.integrable_radialFun_rpow_mul hK_star hQ 0
    have h1 : c₀ * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real (ball v ε) ≤
        ∫ u in ball v ε,
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ (0 : ℝ) *
            Convex.radialFun Q u.1 ^ ((n : ℝ) - 0)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      have hmono := setIntegral_mono_on (s := ball v ε)
        (integrableOn_const (hs := measure_ne_top _ (ball v ε)))
        hint_V.integrableOn isOpen_ball.measurableSet fun u _ ↦ hint_lb u
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
    have h2 : ∫ u in ball v ε,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ (0 : ℝ) *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - 0)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
        ∫ u in Convex.reverseRadialGaussImage K (Metric.openHemisphere v.1),
          Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ (0 : ℝ) *
            Convex.radialFun Q u.1 ^ ((n : ℝ) - 0)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      setIntegral_mono_set hint_V.integrableOn
        (ae_of_all _ fun u ↦ mul_nonneg (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
          (rpow_nonneg (Convex.radialFun_nonneg _ _) _))
        hball_sub.eventuallySubset
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hball_pos := toSphere_real_ball_pos v hε_pos
    exact mul_pos (inv_pos.mpr hn_pos) ((mul_pos hc₀_pos hball_pos).trans_le (h1.trans h2))
  linarith

/-- Theorem 1.3:
For an origin-symmetric star body `Q` in `ℝ^n` and a finite even Borel measure `μ` on `S^{n-1}`,
there exists an origin-symmetric convex body `K` containing the origin in its interior such that
`C̃_0(K, Q) = μ` if and only if `μ` is not concentrated on any great subsphere of `S^{n-1}` and
`μ(S^{n-1}) = vol(Q)`. -/
theorem thm3_iff_zeroQ {n : ℕ} [NeZero n]
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (hQ_symm : IsOriginSymmetricSet Q)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ) :
    (∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex.dualCurvatureMeasure 0 K Q = μ) ↔
    NotConcentratedGreatSubsphere μ ∧ μ.real univ = volume.real Q := by
  constructor
  · rintro ⟨K, _, h0, rfl⟩
    exact ⟨(notConcentratedClosedHemisphere_dualCurvatureMeasure_zero K h0 hQ)
        |>.notConcentratedGreatSubsphere,
      Convex.dualCurvatureMeasure_zero_univ K h0 hQ⟩
  · rintro ⟨hμ, hvol⟩
    exact lem324_existence_zeroQ hQ hQ_symm hμ_even hμ hvol

end Thm3

end Papers.arxiv_2404_01962
