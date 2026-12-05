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
public import Papers.arxiv_2404_01962.SphereIntegrals
public import Papers.arxiv_2404_01962.SubspaceEntropy
public import Papers.arxiv_2404_01962.Variational

import PaperLib.Geometry.Convex.Blaschke
import PaperLib.Geometry.Convex.OrthogonalGroup
import PaperLib.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Papers.arxiv_2404_01962.NegativeQ
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Case `0 < q < n` and Theorems 1.1–1.2 (`arXiv:2404.01962`)

This module formalizes Section 4.2–4.4 and Theorems 1.1–1.2 of `arXiv:2404.01962`:
*Existence of solutions to the generalized dual Minkowski problem* by Mingyang Li, Yannan Liu,
and Jian Lu. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01962.lemIntTarget_inv_of_le`
- `Papers.arxiv_2404_01962.lemIntTarget_inv_of_not_nat`
- `Papers.arxiv_2404_01962.lemIntTarget_inv_of_natCast`
- `Papers.arxiv_2404_01962.lem314_dualMixedVolume_ellipsoid_asymp`
- `Papers.arxiv_2404_01962.lem300_exists_minimizer_posQ`
- `Papers.arxiv_2404_01962.lem317_minimizer_solves_gdMP`
- `Papers.arxiv_2404_01962.lemq0n_existence_posQ`
- `Papers.arxiv_2404_01962.thm1_existence_one_lt_q_lt_n`
- `Papers.arxiv_2404_01962.thm2_iff_zero_lt_q_le_one`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section 1 Theorems `\label{thm1}`
  and `\label{thm2}`, Section `\label{sec4}` Lemma `\label{lemq0n}`, Section 4.2 Lemma
  `\label{lem314}` (`\eqref{eq:89}`), Section 4.3 Lemma `\label{lem300}`, and Section 4.4 Lemma
  `\label{lem317}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Auxiliary convex-body, symmetry, and spherical-measure helpers -/

section Helpers

private lemma ne_zero_unitSphere_pos {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma innerSupportFun_pos_of_zero_mem_interior_pos {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < K.innerSupportFun u.1 := by
  have hK : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
  simpa [Convex.supportFun_eq_innerSupportFun] using hK.supportFun_pos (ne_zero_unitSphere_pos u)

private lemma innerSupportFun_smul_pos_aux {n : ℕ} {c : ℝ} (hc : 0 < c)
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

private lemma zero_mem_interior_smul_aux {n : ℕ} {c : ℝ} (hc : 0 < c)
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

private lemma isOriginSymmetric_smul {n : ℕ} {c : ℝ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (hK : K.IsOriginSymmetric) :
    (c • K).IsOriginSymmetric := by
  rw [ConvexBody.isOriginSymmetric_iff]
  intro x hx
  change x ∈ (↑(c • K) : Set (EuclideanSpace ℝ (Fin n))) at hx
  change -x ∈ (↑(c • K) : Set (EuclideanSpace ℝ (Fin n)))
  rw [ConvexBody.coe_smul] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨-y, hK.neg_mem hy, smul_neg c y⟩

private lemma innerSupportFun_neg_of_isOriginSymmetric {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (hK : K.IsOriginSymmetric)
    (u : EuclideanSpace ℝ (Fin n)) :
    K.innerSupportFun (-u) = K.innerSupportFun u := by
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro x hx
    rw [inner_neg_right, ← inner_neg_left]
    exact K.inner_le_innerSupportFun u (hK.neg_mem hx)
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro x hx
    have h := K.inner_le_innerSupportFun (-u) (hK.neg_mem hx)
    simpa [inner_neg_left, inner_neg_right] using h

private lemma sSup_range_innerSupportFun_attained_pos {n : ℕ} [NeZero n]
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

private lemma sInf_range_innerSupportFun_attained_pos {n : ℕ} [NeZero n]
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

private lemma measurePreserving_toHomeomorphSphere_pos {n : ℕ}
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

private lemma toSphere_real_ball_pos_aux {n : ℕ}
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

private lemma abs_log_sub_log_le_of_le {r x y : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |Real.log x - Real.log y| ≤ r⁻¹ * |x - y| := by
  have hle_case : ∀ {a b : ℝ}, r ≤ a → a ≤ b → Real.log b - Real.log a ≤ r⁻¹ * (b - a) := by
    intro a b ha hab
    have ha_pos : 0 < a := lt_of_lt_of_le hr ha
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      _ = (b - a) / a := by field_simp [ha_pos.ne']
      _ ≤ (b - a) / r := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hr ha
      _ = r⁻¹ * (b - a) := by rw [div_eq_inv_mul]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hr hx) hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle_case hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hr hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_case hy hyx

private lemma one_add_log_le_rpow {t α : ℝ} (ht : 1 ≤ t) (hα : 0 < α) :
    1 + Real.log t ≤ (1 + α⁻¹) * t ^ α := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpow_ge_one : 1 ≤ t ^ α := Real.one_le_rpow ht hα.le
  have hlog_pow : α * Real.log t ≤ t ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (rpow_pos_of_pos ht_pos α)
    rw [Real.log_rpow ht_pos] at h1
    linarith
  have hlog_le : Real.log t ≤ α⁻¹ * t ^ α := by
    have hmul := mul_le_mul_of_nonneg_left hlog_pow (inv_nonneg.mpr hα.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
  linarith

private lemma rpow_mem_min_max {r R x α : ℝ} (hr : 0 < r) (hrx : r ≤ x) (hxR : x ≤ R) :
    min (r ^ α) (R ^ α) ≤ x ^ α ∧ x ^ α ≤ max (r ^ α) (R ^ α) := by
  have hx : 0 < x := lt_of_lt_of_le hr hrx
  rcases le_total 0 α with hα | hα
  · exact ⟨(min_le_left _ _).trans (rpow_le_rpow hr.le hrx hα),
      (rpow_le_rpow hx.le hxR hα).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (rpow_le_rpow_of_nonpos hx hxR hα),
      (rpow_le_rpow_of_nonpos hr hrx hα).trans (le_max_left _ _)⟩

private lemma integral_even_symmetrize {n : ℕ}
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure ν]
    (hν : ConvexBody.IsEvenSphereMeasure ν)
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →ᵇ ℝ) :
    ∫ u, (ψ u + ψ (-u)) / 2 ∂ν = ∫ u, ψ u ∂ν := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hneg : ∫ u, ψ (-u) ∂ν = ∫ u, ψ u ∂ν :=
    (ConvexBody.isEvenSphereMeasure_iff_forall_boundedContinuous.mp hν) ψ
  have hint1 : Integrable (fun u ↦ ψ u) ν :=
    ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun u ↦ ψ (-u)) ν :=
    (ψ.continuous.comp continuous_neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiv : ∫ u, (ψ u + ψ (-u)) / 2 ∂ν = (∫ u, (ψ u + ψ (-u)) ∂ν) / 2 :=
    integral_div 2 _
  rw [hdiv, integral_add hint1 hint2, hneg]
  ring

end Helpers

/-! ### Section 2: Lemma 4.3 (`lem314`) — Sharp asymptotic of `Ṽ_q(E, Q)` for ellipsoids -/

section Lem314

/-- Evaluation of `lemIntTarget` at inverse semi-axes `b_i⁻¹` in the regime `q ≥ n`. -/
theorem lemIntTarget_inv_of_le (n : ℕ) [NeZero n] (b : Fin n → ℝ) (hb : ∀ i, 0 < b i)
    {q : ℝ} (hq : (n : ℝ) ≤ q) :
    lemIntTarget n (fun i ↦ (b i)⁻¹) q =
      (∏ i : Fin n, b i) *
        b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ (q - (n : ℝ)) := by
  rw [lemIntTarget_of_le n (fun i ↦ (b i)⁻¹) hq]
  have hprod : (∏ i : Fin n, (b i)⁻¹)⁻¹ = ∏ i : Fin n, b i := by
    rw [Finset.prod_inv_distrib, inv_inv]
  have hpow : (b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)⁻¹ ^ ((n : ℝ) - q) =
      b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ (q - (n : ℝ)) := by
    rw [Real.inv_rpow (hb _).le, ← Real.rpow_neg (hb _).le, neg_sub]
  rw [hprod, hpow]

/-- Evaluation of `lemIntTarget` at inverse semi-axes `b_i⁻¹` for non-integer `q ∈ (0, n)`. -/
theorem lemIntTarget_inv_of_not_nat (n : ℕ) [NeZero n] (b : Fin n → ℝ) (hb : ∀ i, 0 < b i)
    {q : ℝ} (hq0 : 0 < q) (hqn : q < (n : ℝ)) (hnot : ∀ k : ℕ, (k : ℝ) ≠ q) :
    lemIntTarget n (fun i ↦ (b i)⁻¹) q =
      (∏ i : Fin n, if i.1 < Nat.ceil q then b i else 1) *
        b ⟨Nat.ceil q - 1, by
          have h1 : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq0).ne'
          have h2 : Nat.ceil q ≤ n := Nat.ceil_le.mpr hqn.le
          omega⟩ ^ (q - (Nat.ceil q : ℝ)) := by
  rw [lemIntTarget_of_not_nat n (fun i ↦ (b i)⁻¹) hq0 hqn hnot]
  have hprod : (∏ i : Fin n, if i.1 < Nat.ceil q then (b i)⁻¹ else 1)⁻¹ =
      ∏ i : Fin n, if i.1 < Nat.ceil q then b i else 1 := by
    have hite : (fun i : Fin n ↦ if i.1 < Nat.ceil q then (b i)⁻¹ else 1) =
        fun i : Fin n ↦ (if i.1 < Nat.ceil q then b i else 1)⁻¹ := by
      ext i; split_ifs <;> simp
    rw [hite, Finset.prod_inv_distrib, inv_inv]
  have hpow : (b ⟨Nat.ceil q - 1, by
        have h1 : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq0).ne'
        have h2 : Nat.ceil q ≤ n := Nat.ceil_le.mpr hqn.le
        omega⟩)⁻¹ ^ ((Nat.ceil q : ℝ) - q) =
      b ⟨Nat.ceil q - 1, by
        have h1 : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq0).ne'
        have h2 : Nat.ceil q ≤ n := Nat.ceil_le.mpr hqn.le
        omega⟩ ^ (q - (Nat.ceil q : ℝ)) := by
    rw [Real.inv_rpow (hb _).le, ← Real.rpow_neg (hb _).le, neg_sub]
  rw [hprod, hpow]

/-- Evaluation of `lemIntTarget` at inverse semi-axes `b_i⁻¹` for integer `q = k ∈ (0, n)`. -/
theorem lemIntTarget_inv_of_natCast (n : ℕ) [NeZero n] (b : Fin n → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    lemIntTarget n (fun i ↦ (b i)⁻¹) (k : ℝ) =
      (∏ i : Fin n, if i.1 < k then b i else 1) *
        (1 + Real.log (b ⟨k, hkn⟩ / b ⟨k - 1, by omega⟩)) := by
  rw [lemIntTarget_of_natCast n (fun i ↦ (b i)⁻¹) hk1 hkn]
  have hprod : (∏ i : Fin n, if i.1 < k then (b i)⁻¹ else 1)⁻¹ =
      ∏ i : Fin n, if i.1 < k then b i else 1 := by
    have hite : (fun i : Fin n ↦ if i.1 < k then (b i)⁻¹ else 1) =
        fun i : Fin n ↦ (if i.1 < k then b i else 1)⁻¹ := by
      ext i; split_ifs <;> simp
    rw [hite, Finset.prod_inv_distrib, inv_inv]
  rw [hprod, inv_div_inv]

/-- Sharp asymptotic of the `q`-th dual mixed volume of origin-centered ellipsoids:
for `q > 0` and any star body `Q` in `ℝ^n`, there exist positive constants `0 < c ≤ C` depending
only on `n`, `q`, and `Q` such that for every origin-centered ellipsoid `ellipsoidSet P b` with
ordered semi-axes `0 < b 0 ≤ ... ≤ b (n - 1)`,
`c * lemIntTarget n (fun i ↦ (b i)⁻¹) q ≤ Ṽ_q(E, Q) ≤ C * lemIntTarget n (fun i ↦ (b i)⁻¹) q`. -/
theorem lem314_dualMixedVolume_ellipsoid_asymp {n : ℕ} [NeZero n]
    {q : ℝ} (hq : 0 < q)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ (P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : Fin n → ℝ),
        (∀ i, 0 < b i) → Monotone b →
        c * lemIntTarget n (fun i ↦ (b i)⁻¹) q ≤
          Convex.dualMixedVolume q (ellipsoidSet P b) Q ∧
        Convex.dualMixedVolume q (ellipsoidSet P b) Q ≤
          C * lemIntTarget n (fun i ↦ (b i)⁻¹) q := by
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
  have hrQ_pos : 0 < rQ := hQ.radialFun_pos (ne_zero_unitSphere_pos uQmin)
  have hRQ_pos : 0 < RQ := hQ.radialFun_pos (ne_zero_unitSphere_pos uQmax)
  set cQ := min (rQ ^ ((n : ℝ) - q)) (RQ ^ ((n : ℝ) - q))
  set CQ := max (rQ ^ ((n : ℝ) - q)) (RQ ^ ((n : ℝ) - q))
  have hcQ_pos : 0 < cQ := lt_min (rpow_pos_of_pos hrQ_pos _) (rpow_pos_of_pos hRQ_pos _)
  have hcQ_le_CQ : cQ ≤ CQ := (min_le_left _ _).trans (le_max_left _ _)
  have hQ_pow_bounds : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      cQ ≤ Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∧
      Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ≤ CQ := fun u ↦
    rpow_mem_min_max hrQ_pos (huQmin (mem_univ u)) (huQmax (mem_univ u))
  obtain ⟨c₁, C₁, hc₁_pos, hc₁_le, hint_est⟩ := lemInt_diag_sphere_estimate n hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set c := (n : ℝ)⁻¹ * cQ * c₁
  set C := (n : ℝ)⁻¹ * CQ * C₁
  have hc_pos : 0 < c := by positivity
  have hc_le_C : c ≤ C := by
    dsimp [c, C]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hcQ_le_CQ hc₁_le hc₁_pos.le (hcQ_pos.le.trans hcQ_le_CQ))
      (inv_nonneg.mpr hn_pos.le)
  refine ⟨c, C, hc_pos, hc_le_C, fun P b hb hb_mono ↦ ?_⟩
  let s : Fin n → ℝ := fun i ↦ (b i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i ↦ inv_pos.mpr (hb i)
  have hs_anti : Antitone s := fun _ _ hij ↦ inv_anti₀ (hb _) (hb_mono hij)
  have hE_star : Convex.IsStarBody (ellipsoidSet P b) := isStarBody_ellipsoidSet P b hb
  have hint_V : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun (ellipsoidSet P b) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q)) σ := by
    simpa [finrank_euclideanSpace_fin] using Convex.integrable_radialFun_rpow_mul hE_star hQ q
  have hint_ρE : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Convex.radialFun (ellipsoidSet P b) u.1 ^ q) σ :=
    (Convex.continuous_radialFun_rpow hE_star q).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hρE_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun (ellipsoidSet P b) u.1 ^ q =
        ‖WithLp.toLp 2 (fun i ↦ s i * (P u.1) i)‖ ^ (-q) := fun u ↦ by
    rw [radialFun_ellipsoidSet P b hb u]
    have hvec : WithLp.toLp 2 (fun i : Fin n ↦ (P u.1) i / b i) =
        WithLp.toLp 2 (fun i : Fin n ↦ s i * (P u.1) i) := by
      ext i
      simp [s, div_eq_inv_mul]
    rw [hvec, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  have hrot : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun (ellipsoidSet P b) u.1 ^ q ∂σ =
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖WithLp.toLp 2 (fun i ↦ s i * v.1 i)‖ ^ (-q) ∂σ := by
    let T := Convex.toHomeomorphSphere P
    have hT_mp : MeasurePreserving T σ σ := measurePreserving_toHomeomorphSphere_pos P
    have hcomp := hT_mp.integral_comp T.measurableEmbedding
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖WithLp.toLp 2 (fun i ↦ s i * v.1 i)‖ ^ (-q))
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [hρE_eq u]
    simp [T, Convex.toHomeomorphSphere_apply]
  have hdiag := hint_est s hs_pos hs_anti
  have hI_lo : cQ * ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q ∂σ ≤
      ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_ρE.const_mul cQ) hint_V fun u ↦ ?_
    rw [mul_comm cQ]
    exact mul_le_mul_of_nonneg_left (hQ_pow_bounds u).1
      (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
  have hI_hi : ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ ≤
      CQ * ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono hint_V (hint_ρE.const_mul CQ) fun u ↦ ?_
    rw [mul_comm CQ]
    exact mul_le_mul_of_nonneg_left (hQ_pow_bounds u).2
      (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
  rw [Convex.dualMixedVolume_def]
  simp only [finrank_euclideanSpace_fin]
  constructor
  · calc c * lemIntTarget n s q
        = (n : ℝ)⁻¹ * (cQ * (c₁ * lemIntTarget n s q)) := by dsimp [c]; ring
      _ ≤ (n : ℝ)⁻¹ * (cQ * ∫ v, ‖WithLp.toLp 2 (fun i ↦ s i * v.1 i)‖ ^ (-q) ∂σ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiag.1 hcQ_pos.le)
            (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (cQ * ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q ∂σ) := by
          rw [hrot]
      _ ≤ (n : ℝ)⁻¹ * ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q *
            Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ :=
          mul_le_mul_of_nonneg_left hI_lo (inv_nonneg.mpr hn_pos.le)
  · calc (n : ℝ)⁻¹ * ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q *
          Convex.radialFun Q u.1 ^ ((n : ℝ) - q) ∂σ
        ≤ (n : ℝ)⁻¹ * (CQ * ∫ u, Convex.radialFun (ellipsoidSet P b) u.1 ^ q ∂σ) :=
          mul_le_mul_of_nonneg_left hI_hi (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (CQ * ∫ v, ‖WithLp.toLp 2 (fun i ↦ s i * v.1 i)‖ ^ (-q) ∂σ) := by
          rw [hrot]
      _ ≤ (n : ℝ)⁻¹ * (CQ * (C₁ * lemIntTarget n s q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiag.2 (hcQ_pos.le.trans hcQ_le_CQ))
            (inv_nonneg.mpr hn_pos.le)
      _ = C * lemIntTarget n s q := by dsimp [C]; ring

end Lem314

/-! ### Section 3: Lemma 4.3 (`lem300`) — Existence of a minimizer of `J` for `0 < q < n` -/

section Lem300

private lemma normalize_symm_body_from_continuous {n : ℕ} [NeZero n]
    {q : ℝ} (hq : q ≠ 0)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
    (hg : ∀ u, 0 < g u) (heven : ∀ u, g (-u) = g u) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        K.innerSupportFun u.1) = Real.sqrt (n : ℝ) ∧
      dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualMixedFunJ q μ Q g := by
  let K₀ := Convex.wulffShapeBody g hg
  have hsym₀ : K₀.IsOriginSymmetric := isOriginSymmetric_wulffShapeBody hg heven
  have h0₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.zero_mem_interior_wulffShapeBody g hg
  obtain ⟨x, hx_eq, hx_le⟩ := sSup_range_innerSupportFun_attained_pos K₀
  set R := sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K₀.innerSupportFun u.1)
  have hR_pos : 0 < R := by
    rw [← hx_eq]
    exact innerSupportFun_pos_of_zero_mem_interior_pos K₀ h0₀ x
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  set c := Real.sqrt (n : ℝ) / R
  have hc_pos : 0 < c := div_pos hsqn_pos hR_pos
  let K := c • K₀
  have hsym : K.IsOriginSymmetric := isOriginSymmetric_smul K₀ hsym₀
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) :=
    zero_mem_interior_smul_aux hc_pos K₀ h0₀
  have hsupp : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun u.1 = c * K₀.innerSupportFun u.1 :=
    fun u ↦ innerSupportFun_smul_pos_aux hc_pos K₀ u.1
  have hmax : sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1) = Real.sqrt (n : ℝ) := by
    obtain ⟨z, hz_eq, hz_le⟩ := sSup_range_innerSupportFun_attained_pos K
    rw [← hz_eq]
    refine le_antisymm ?_ ?_
    · rw [hsupp z]
      have hle_R : K₀.innerSupportFun z.1 ≤ R := by linarith [hx_eq, hx_le z]
      calc c * K₀.innerSupportFun z.1 ≤ c * R := mul_le_mul_of_nonneg_left hle_R hc_pos.le
        _ = Real.sqrt (n : ℝ) := div_mul_cancel₀ _ hR_pos.ne'
    · calc Real.sqrt (n : ℝ) = c * R := (div_mul_cancel₀ _ hR_pos.ne').symm
        _ = c * K₀.innerSupportFun x.1 := by rw [hx_eq]
        _ = K.innerSupportFun x.1 := (hsupp x).symm
        _ ≤ K.innerSupportFun z.1 := hz_le x
  have hJ_eq : dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) =
      dualMixedFunJ q μ Q (fun u ↦ K₀.innerSupportFun u.1) := by
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K.innerSupportFun u.1) =
        fun u ↦ c * K₀.innerSupportFun u.1 := funext hsupp
    rw [hfun]
    exact dualMixedFunJ_smul hq hμ hQ (Convex.continuous_innerSupportFun_sphere K₀)
      (fun u ↦ innerSupportFun_pos_of_zero_mem_interior_pos K₀ h0₀ u) hc_pos
  refine ⟨K, hsym, h0, hmax, ?_⟩
  rw [hJ_eq]
  exact dualMixedFunJ_innerSupportFun_le Q hg

private lemma dualMixedFunJ_posQ_subseq_lower_bound {n : ℕ} [NeZero n]
    {q : ℝ} (hq0 : 0 < q) (hqn : q < (n : ℝ))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hmass : SatisfiesSubspaceMass q μ)
    (K : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hsym : ∀ k, (K k).IsOriginSymmetric)
    (h0 : ∀ k, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K k : Set (EuclideanSpace ℝ (Fin n))))
    (hmax : ∀ k, sSup (range fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (K k).innerSupportFun u.1) = Real.sqrt (n : ℝ)) :
    ∃ (φ : ℕ → ℕ) (η C₀ : ℝ) (k₀ : ℕ) (b₀ : ℕ → ℝ),
      StrictMono φ ∧ 0 < η ∧ (∀ k, 0 < b₀ k) ∧
      (∀ k, ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        b₀ k ≤ (K (φ k)).innerSupportFun u.1) ∧
      (∀ k, b₀ k ≤ Real.sqrt (n : ℝ)) ∧
      (∀ k ≥ k₀,
        η * Real.log ((b₀ k)⁻¹) - C₀ ≤
          dualMixedFunJ q μ Q (fun u ↦ (K (φ k)).innerSupportFun u.1) ∧
        -C₀ ≤ dualMixedFunJ q μ Q (fun u ↦ (K (φ k)).innerSupportFun u.1)) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hn_pos : 0 < n := NeZero.pos n
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  choose P b hb hb_mono hE_sub_K hK_sub_E hsupp_E using
    fun k ↦ exists_john_ellipsoid_convexBody (K k) (h0 k) (hsym k)
  let E : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun k ↦ ellipsoidBody (P k) (b k) (hb k)
  have hb_last_bounds : ∀ k, 1 ≤ b k last ∧ b k last ≤ Real.sqrt (n : ℝ) := fun k ↦ by
    constructor
    · obtain ⟨x, hx_eq, -⟩ := sSup_range_innerSupportFun_attained_pos (K k)
      have hkx : (K k).innerSupportFun x.1 = Real.sqrt (n : ℝ) := hx_eq.trans (hmax k)
      have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * (E k).innerSupportFun x.1 :=
        hkx.symm.trans_le (hsupp_E k x.1).2
      have h2 : (E k).innerSupportFun x.1 ≤ b k last :=
        innerSupportFun_ellipsoidBody_le_max_axes (P k) (b k) (hb k) (hb_mono k) x
      nlinarith
    · let u_last : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨(P k).symm (EuclideanSpace.single last 1), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, PiLp.norm_single,
            norm_one]⟩
      have haxis : (E k).innerSupportFun u_last.1 = b k last :=
        innerSupportFun_ellipsoidBody_axis (P k) (b k) (hb k) last
      obtain ⟨x, hx_eq, hx_le⟩ := sSup_range_innerSupportFun_attained_pos (K k)
      calc b k last = (E k).innerSupportFun u_last.1 := haxis.symm
        _ ≤ (K k).innerSupportFun u_last.1 := (hsupp_E k u_last.1).1
        _ ≤ (K k).innerSupportFun x.1 := hx_le u_last
        _ = Real.sqrt (n : ℝ) := hx_eq.trans (hmax k)
  have hJ_ge_E : ∀ k,
      (μ.real univ)⁻¹ * ∫ u, Real.log ((E k).innerSupportFun u.1) ∂μ -
        q⁻¹ * Real.log (Convex.dualMixedVolume q (ellipsoidSet (P k) (b k)) Q) -
        Real.log (Real.sqrt (n : ℝ)) ≤
      dualMixedFunJ q μ Q (fun u ↦ (K k).innerSupportFun u.1) := fun k ↦ by
    have hμ_pos : 0 < μ.real univ := ((satisfiesSubspaceMass_def q μ).mp hmass).1
    have hint_E : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log ((E k).innerSupportFun u.1)) μ :=
      ((Convex.continuous_innerSupportFun_sphere (E k)).log fun u ↦
        (innerSupportFun_pos_of_zero_mem_interior_pos (E k)
          (zero_mem_interior_ellipsoidBody (P k) (b k) (hb k)) u).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_K : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log ((K k).innerSupportFun u.1)) μ :=
      ((Convex.continuous_innerSupportFun_sphere (K k)).log fun u ↦
        (innerSupportFun_pos_of_zero_mem_interior_pos (K k) (h0 k) u).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_le : ∫ u, Real.log ((E k).innerSupportFun u.1) ∂μ ≤
        ∫ u, Real.log ((K k).innerSupportFun u.1) ∂μ :=
      integral_mono hint_E hint_K fun u ↦
        Real.log_le_log
          (innerSupportFun_pos_of_zero_mem_interior_pos (E k)
            (zero_mem_interior_ellipsoidBody (P k) (b k) (hb k)) u)
          (hsupp_E k u.1).1
    have hK_star : Convex.IsStarBody (K k : Set (EuclideanSpace ℝ (Fin n))) :=
      Convex.isStarBody_of_isCompact_convex (K k).isCompact (K k).convex (h0 k)
    have hE_star : Convex.IsStarBody (ellipsoidSet (P k) (b k)) :=
      isStarBody_ellipsoidSet (P k) (b k) (hb k)
    have hsqE_star : Convex.IsStarBody (Real.sqrt (n : ℝ) • ellipsoidSet (P k) (b k)) := by
      rw [smul_ellipsoidSet_pos (P k) (b k) hsqn_pos]
      exact isStarBody_ellipsoidSet (P k) (fun i ↦ Real.sqrt (n : ℝ) * b k i)
        (fun i ↦ mul_pos hsqn_pos (hb k i))
    have hVK_pos : 0 < Convex.dualMixedVolume q (K k : Set (EuclideanSpace ℝ (Fin n))) Q :=
      Convex.dualMixedVolume_pos q hK_star hQ
    have hVE_pos : 0 < Convex.dualMixedVolume q (ellipsoidSet (P k) (b k)) Q :=
      Convex.dualMixedVolume_pos q hE_star hQ
    have hV_mono : Convex.dualMixedVolume q (K k : Set (EuclideanSpace ℝ (Fin n))) Q ≤
        Real.sqrt (n : ℝ) ^ q * Convex.dualMixedVolume q (ellipsoidSet (P k) (b k)) Q := by
      rw [← Convex.dualMixedVolume_smul_left q (ellipsoidSet (P k) (b k)) Q hsqn_pos]
      exact (dualMixedVolume_mono_left hK_star hsqE_star hQ (hK_sub_E k)).1 hq0.le
    have hlogV_le : q⁻¹ * Real.log (Convex.dualMixedVolume q
          (K k : Set (EuclideanSpace ℝ (Fin n))) Q) ≤
        q⁻¹ * Real.log (Convex.dualMixedVolume q (ellipsoidSet (P k) (b k)) Q) +
          Real.log (Real.sqrt (n : ℝ)) := by
      have hlog := Real.log_le_log hVK_pos hV_mono
      rw [Real.log_mul (rpow_pos_of_pos hsqn_pos q).ne' hVE_pos.ne',
        Real.log_rpow hsqn_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hq0.le)
      have hrew : q⁻¹ * (q * Real.log (Real.sqrt (n : ℝ)) +
            Real.log (Convex.dualMixedVolume q (ellipsoidSet (P k) (b k)) Q)) =
          q⁻¹ * Real.log (Convex.dualMixedVolume q (ellipsoidSet (P k) (b k)) Q) +
            Real.log (Real.sqrt (n : ℝ)) := by
        field_simp [hq0.ne']
        ring
      linarith
    rw [dualMixedFunJ_def, Convex.wulffShape_innerSupportFun_eq (K k)]
    have hterm1 : (μ.real univ)⁻¹ * ∫ u, Real.log ((E k).innerSupportFun u.1) ∂μ ≤
        (μ.real univ)⁻¹ * ∫ u, Real.log ((K k).innerSupportFun u.1) ∂μ :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hμ_pos.le)
    linarith
  obtain ⟨φ, ε₀, δ₀, k₀, hφ, hε₀_pos, hδ₀_mem, hent⟩ :=
    lemEnt_ellipsoid_entropy_lower_bound hq0 hqn hmass P b hb hb_mono
  obtain ⟨c₁, C₁, hc₁_pos, hc₁_le, hasymp⟩ := lem314_dualMixedVolume_ellipsoid_asymp hq0 hQ
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hc₁_pos hc₁_le
  have hδ₀_pos : 0 < δ₀ := hδ₀_mem.1
  let cIdx : Fin n := ⟨Nat.ceil q - 1, Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.ceil_pos.mpr hq0) Nat.one_pos) (Nat.ceil_le.mpr hqn.le)⟩
  have hent_expand : ∀ k ≥ k₀,
      Real.log (δ₀ / 2) + ε₀ * Real.log (b (φ k) last / b (φ k) 0) +
        q⁻¹ * ((q - (Nat.ceil q : ℝ)) * Real.log (b (φ k) cIdx) +
          ∑ i : Fin n, if i.1 < Nat.ceil q then Real.log (b (φ k) i) else 0) ≤
      (μ.real univ)⁻¹ * ∫ u, Real.log ((E (φ k)).innerSupportFun u.1) ∂μ := fun k hk ↦ by
    have hbase := hent k hk
    have hprod_ne : ∀ i : Fin n,
        (if i.1 < Nat.ceil q then (b (φ k) i) ^ (1 / q) else 1) ≠ 0 := fun i ↦ by
      split_ifs
      · exact (rpow_pos_of_pos (hb (φ k) i) _).ne'
      · exact one_ne_zero
    have hP_ne : (∏ i : Fin n, if i.1 < Nat.ceil q then (b (φ k) i) ^ (1 / q) else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hprod_ne i
    have h1_ne : (δ₀ / 2) ≠ 0 := (half_pos hδ₀_pos).ne'
    have h2_ne : (b (φ k) last) ^ ε₀ ≠ 0 := (rpow_pos_of_pos (hb (φ k) last) _).ne'
    have h3_ne : (b (φ k) 0) ^ (-ε₀) ≠ 0 := (rpow_pos_of_pos (hb (φ k) 0) _).ne'
    have h4_ne : (b (φ k) cIdx) ^ ((q - (Nat.ceil q : ℝ)) / q) ≠ 0 :=
      (rpow_pos_of_pos (hb (φ k) cIdx) _).ne'
    have hlog_eq :
        Real.log ((δ₀ / 2) * (b (φ k) last) ^ ε₀ * (b (φ k) 0) ^ (-ε₀) *
          (b (φ k) cIdx) ^ ((q - (Nat.ceil q : ℝ)) / q) *
          ∏ i : Fin n, if i.1 < Nat.ceil q then (b (φ k) i) ^ (1 / q) else 1) =
        Real.log (δ₀ / 2) + ε₀ * Real.log (b (φ k) last / b (φ k) 0) +
          q⁻¹ * ((q - (Nat.ceil q : ℝ)) * Real.log (b (φ k) cIdx) +
            ∑ i : Fin n, if i.1 < Nat.ceil q then Real.log (b (φ k) i) else 0) := by
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1_ne h2_ne) h3_ne) h4_ne) hP_ne,
        Real.log_mul (mul_ne_zero (mul_ne_zero h1_ne h2_ne) h3_ne) h4_ne,
        Real.log_mul (mul_ne_zero h1_ne h2_ne) h3_ne,
        Real.log_mul h1_ne h2_ne,
        Real.log_rpow (hb (φ k) last), Real.log_rpow (hb (φ k) 0),
        Real.log_rpow (hb (φ k) cIdx),
        Real.log_prod (fun i _ ↦ hprod_ne i),
        Real.log_div (hb (φ k) last).ne' (hb (φ k) 0).ne']
      have hsum : ∑ i : Fin n,
            Real.log (if i.1 < Nat.ceil q then (b (φ k) i) ^ (1 / q) else 1) =
          q⁻¹ * ∑ i : Fin n, if i.1 < Nat.ceil q then Real.log (b (φ k) i) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · rw [Real.log_rpow (hb (φ k) i), one_div]
        · simp
      rw [hsum]
      ring
    linarith
  have hmain_ratio : ∃ C₀ : ℝ, ∀ k ≥ k₀,
      (ε₀ / 2) * Real.log (b (φ k) last / b (φ k) 0) - C₀ ≤
        dualMixedFunJ q μ Q (fun u ↦ (K (φ k)).innerSupportFun u.1) := by
    by_cases hnat : ∃ m : ℕ, (m : ℝ) = q
    · obtain ⟨m, rfl⟩ := hnat
      have hm1 : 1 ≤ m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
      have hmn : m < n := by exact_mod_cast hqn
      set α := (m : ℝ) * ε₀ / 2
      have hα_pos : 0 < α := by positivity
      refine ⟨(m : ℝ)⁻¹ * Real.log C₁ + (m : ℝ)⁻¹ * Real.log (1 + α⁻¹) +
          Real.log (Real.sqrt (n : ℝ)) - Real.log (δ₀ / 2), fun k hk ↦ ?_⟩
      have hVE_pos : 0 < Convex.dualMixedVolume (m : ℝ) (ellipsoidSet (P (φ k)) (b (φ k))) Q :=
        Convex.dualMixedVolume_pos (m : ℝ)
          (isStarBody_ellipsoidSet (P (φ k)) (b (φ k)) (hb (φ k))) hQ
      have hV_ub := (hasymp (P (φ k)) (b (φ k)) (hb (φ k)) (hb_mono (φ k))).2
      rw [lemIntTarget_inv_of_natCast n (b (φ k)) hm1 hmn] at hV_ub
      set tk := b (φ k) last / b (φ k) 0
      have htk_ge : 1 ≤ tk := (one_le_div (hb (φ k) 0)).mpr (hb_mono (φ k) (Fin.zero_le last))
      have hratio_le : b (φ k) ⟨m, hmn⟩ / b (φ k) ⟨m - 1, by omega⟩ ≤ tk := by
        refine div_le_div₀ (hb (φ k) _).le ?_ (hb (φ k) 0) ?_
        · exact hb_mono (φ k) (Nat.le_sub_one_of_lt hmn)
        · exact hb_mono (φ k) (Fin.zero_le _)
      have hlog_step : 1 + Real.log (b (φ k) ⟨m, hmn⟩ / b (φ k) ⟨m - 1, by omega⟩) ≤
          (1 + α⁻¹) * tk ^ α := by
        have h1 : 1 + Real.log (b (φ k) ⟨m, hmn⟩ / b (φ k) ⟨m - 1, by omega⟩) ≤
            1 + Real.log tk := by
          gcongr
          exact div_pos (hb (φ k) _) (hb (φ k) _)
        exact h1.trans (one_add_log_le_rpow htk_ge hα_pos)
      have hprod_pos : 0 < ∏ i : Fin n, if i.1 < m then b (φ k) i else 1 :=
        Finset.prod_pos fun i _ ↦ by split_ifs <;> [exact hb (φ k) i; exact zero_lt_one]
      have hV_ub2 : Convex.dualMixedVolume (m : ℝ) (ellipsoidSet (P (φ k)) (b (φ k))) Q ≤
          C₁ * ((∏ i : Fin n, if i.1 < m then b (φ k) i else 1) * ((1 + α⁻¹) * tk ^ α)) :=
        hV_ub.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlog_step hprod_pos.le) hC₁_pos.le)
      have hlogV_ub : Real.log (Convex.dualMixedVolume (m : ℝ)
            (ellipsoidSet (P (φ k)) (b (φ k))) Q) ≤
          Real.log C₁ + (∑ i : Fin n, if i.1 < m then Real.log (b (φ k) i) else 0) +
            Real.log (1 + α⁻¹) + α * Real.log tk := by
        have h1 := Real.log_le_log hVE_pos hV_ub2
        have htk_pos : 0 < tk := lt_of_lt_of_le zero_lt_one htk_ge
        have h2 : Real.log (C₁ * ((∏ i : Fin n, if i.1 < m then b (φ k) i else 1) *
              ((1 + α⁻¹) * tk ^ α))) =
            Real.log C₁ + (∑ i : Fin n, if i.1 < m then Real.log (b (φ k) i) else 0) +
              Real.log (1 + α⁻¹) + α * Real.log tk := by
          rw [Real.log_mul hC₁_pos.ne' (by positivity),
            Real.log_mul hprod_pos.ne' (by positivity),
            Real.log_mul (by positivity) (rpow_pos_of_pos htk_pos α).ne',
            Real.log_rpow htk_pos,
            Real.log_prod (fun i _ ↦ by split_ifs <;> [exact (hb (φ k) i).ne'; exact one_ne_zero])]
          have hsum_eq : ∑ i : Fin n, Real.log (if i.1 < m then b (φ k) i else 1) =
              ∑ i : Fin n, if i.1 < m then Real.log (b (φ k) i) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hsum_eq]
          ring
        linarith
      have hmul_logV := mul_le_mul_of_nonneg_left hlogV_ub (inv_nonneg.mpr hq0.le)
      have hceil_m : Nat.ceil (m : ℝ) = m := Nat.ceil_natCast m
      have hent_k := hent_expand k hk
      simp only [hceil_m, sub_self, zero_mul, zero_add] at hent_k
      have hJ_k := hJ_ge_E (φ k)
      have hα_cancel : (m : ℝ)⁻¹ * (α * Real.log tk) = (ε₀ / 2) * Real.log tk := by
        dsimp [α]
        field_simp [hq0.ne']
      have hdist : (m : ℝ)⁻¹ * (Real.log C₁ +
            (∑ i : Fin n, if i.1 < m then Real.log (b (φ k) i) else 0) +
            Real.log (1 + α⁻¹) + α * Real.log tk) =
          (m : ℝ)⁻¹ * Real.log C₁ +
            (m : ℝ)⁻¹ * (∑ i : Fin n, if i.1 < m then Real.log (b (φ k) i) else 0) +
            (m : ℝ)⁻¹ * Real.log (1 + α⁻¹) + (ε₀ / 2) * Real.log tk := by
        rw [mul_add, mul_add, mul_add, hα_cancel]
      linarith
    · push Not at hnat
      refine ⟨q⁻¹ * Real.log C₁ + Real.log (Real.sqrt (n : ℝ)) - Real.log (δ₀ / 2), fun k hk ↦ ?_⟩
      have hVE_pos : 0 < Convex.dualMixedVolume q (ellipsoidSet (P (φ k)) (b (φ k))) Q :=
        Convex.dualMixedVolume_pos q (isStarBody_ellipsoidSet (P (φ k)) (b (φ k)) (hb (φ k))) hQ
      have hV_ub := (hasymp (P (φ k)) (b (φ k)) (hb (φ k)) (hb_mono (φ k))).2
      rw [lemIntTarget_inv_of_not_nat n (b (φ k)) (hb (φ k)) hq0 hqn hnat] at hV_ub
      have hprod_pos : 0 < ∏ i : Fin n, if i.1 < Nat.ceil q then b (φ k) i else 1 :=
        Finset.prod_pos fun i _ ↦ by split_ifs <;> [exact hb (φ k) i; exact zero_lt_one]
      have hlogV_ub : Real.log (Convex.dualMixedVolume q (ellipsoidSet (P (φ k)) (b (φ k))) Q) ≤
          Real.log C₁ + (∑ i : Fin n, if i.1 < Nat.ceil q then Real.log (b (φ k) i) else 0) +
            (q - (Nat.ceil q : ℝ)) * Real.log (b (φ k) cIdx) := by
        have h1 := Real.log_le_log hVE_pos hV_ub
        have h2 : Real.log (C₁ * ((∏ i : Fin n, if i.1 < Nat.ceil q then b (φ k) i else 1) *
              b (φ k) cIdx ^ (q - (Nat.ceil q : ℝ)))) =
            Real.log C₁ + (∑ i : Fin n, if i.1 < Nat.ceil q then Real.log (b (φ k) i) else 0) +
              (q - (Nat.ceil q : ℝ)) * Real.log (b (φ k) cIdx) := by
          rw [Real.log_mul hC₁_pos.ne' (mul_pos hprod_pos (rpow_pos_of_pos (hb (φ k) cIdx) _)).ne',
            Real.log_mul hprod_pos.ne' (rpow_pos_of_pos (hb (φ k) cIdx) _).ne',
            Real.log_rpow (hb (φ k) cIdx),
            Real.log_prod (fun i _ ↦ by split_ifs <;> [exact (hb (φ k) i).ne'; exact one_ne_zero])]
          have hsum_eq : ∑ i : Fin n, Real.log (if i.1 < Nat.ceil q then b (φ k) i else 1) =
              ∑ i : Fin n, if i.1 < Nat.ceil q then Real.log (b (φ k) i) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hsum_eq]
          ring
        linarith
      have hmul_logV := mul_le_mul_of_nonneg_left hlogV_ub (inv_nonneg.mpr hq0.le)
      have hent_k := hent_expand k hk
      have hJ_k := hJ_ge_E (φ k)
      have htk_ge : 1 ≤ b (φ k) last / b (φ k) 0 :=
        (one_le_div (hb (φ k) 0)).mpr (hb_mono (φ k) (Fin.zero_le last))
      have hlog_nn : 0 ≤ Real.log (b (φ k) last / b (φ k) 0) := Real.log_nonneg htk_ge
      nlinarith
  obtain ⟨C₀, hC₀⟩ := hmain_ratio
  refine ⟨φ, ε₀ / 2, C₀, k₀, fun k ↦ b (φ k) 0, hφ, half_pos hε₀_pos, fun k ↦ hb (φ k) 0,
    fun k u ↦ (innerSupportFun_ellipsoidBody_ge_min_axes (P (φ k)) (b (φ k)) (hb (φ k))
      (hb_mono (φ k)) u).trans (hsupp_E (φ k) u.1).1,
    fun k ↦ (hb_mono (φ k) (Fin.zero_le last)).trans (hb_last_bounds (φ k)).2,
    fun k hk ↦ ?_⟩
  have h1 := hC₀ k hk
  have htk_ge_inv : (b (φ k) 0)⁻¹ ≤ b (φ k) last / b (φ k) 0 := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr (hb (φ k) 0).le) (hb_last_bounds (φ k)).1
  have htk_ge_one : 1 ≤ b (φ k) last / b (φ k) 0 :=
    (one_le_div (hb (φ k) 0)).mpr (hb_mono (φ k) (Fin.zero_le last))
  constructor
  · have hlog_mono : Real.log (b (φ k) 0)⁻¹ ≤ Real.log (b (φ k) last / b (φ k) 0) :=
      Real.log_le_log (inv_pos.mpr (hb (φ k) 0)) htk_ge_inv
    nlinarith [half_pos hε₀_pos]
  · have hlog_nn : 0 ≤ Real.log (b (φ k) last / b (φ k) 0) := Real.log_nonneg htk_ge_one
    nlinarith [half_pos hε₀_pos]

/-- Lemma 4.3:
For `0 < q < n`, an origin-symmetric star body `Q`, and a finite even Borel measure `μ` on
`S^{n-1}` satisfying the `q`-th subspace mass inequality, the even variational problem
`\eqref{minP}` has a minimizer `h = h_K` which is the support function of an origin-symmetric
convex body `K` containing the origin in its interior. -/
theorem lem300_exists_minimizer_posQ {n : ℕ} [NeZero n]
    {q : ℝ} (hq0 : 0 < q) (hqn : q < (n : ℝ))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hmass : SatisfiesSubspaceMass q μ) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
        (∀ u, 0 < g u) → (∀ u, g (-u) = g u) →
        dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualMixedFunJ q μ Q g := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hμ_pos : 0 < μ.real univ := ((satisfiesSubspaceMass_def q μ).mp hmass).1
  have hμ_ne : μ ≠ 0 := by
    intro h0
    simp [Measure.real, h0] at hμ_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  let S : Set ℝ := {v | ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
    (∀ u, 0 < g u) ∧ (∀ u, g (-u) = g u) ∧ dualMixedFunJ q μ Q g = v}
  have hS_ne : S.Nonempty := ⟨dualMixedFunJ q μ Q (ContinuousMap.const _ 1),
    ⟨ContinuousMap.const _ 1, fun _ ↦ zero_lt_one, fun _ ↦ rfl, rfl⟩⟩
  have hS_bdd : BddBelow S := by
    by_contra hnbdd
    have hex : ∀ k : ℕ, ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
        (∀ u, 0 < g u) ∧ (∀ u, g (-u) = g u) ∧ dualMixedFunJ q μ Q g ≤ -(k : ℝ) := fun k ↦ by
      by_contra h
      push Not at h
      apply hnbdd
      refine ⟨-(k : ℝ), ?_⟩
      rintro v ⟨g, hg, heven, rfl⟩
      exact (h g hg heven).le
    choose g hg heven hg_le using hex
    choose K hsym h0 hmax hJK using fun k ↦
      normalize_symm_body_from_continuous hq0.ne' hQ hμ_ne (g k) (hg k) (heven k)
    obtain ⟨φ, η, C₀, k₀, b₀, hφ, -, -, -, -, hlb⟩ :=
      dualMixedFunJ_posQ_subseq_lower_bound hq0 hqn hQ hmass K hsym h0 hmax
    obtain ⟨N, hN⟩ := exists_nat_gt C₀
    let k := max k₀ N
    have hk_ge : k ≥ k₀ := le_max_left _ _
    have hphi_ge : (N : ℝ) ≤ (φ k : ℝ) := by
      exact_mod_cast (le_max_right k₀ N).trans (hφ.id_le k)
    linarith [(hlb k hk_ge).2, hJK (φ k), hg_le (φ k), hN, hphi_ge]
  set infJ := sInf S
  have hex_min : ∀ k : ℕ, ∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
      (∀ u, 0 < g u) ∧ (∀ u, g (-u) = g u) ∧
      dualMixedFunJ q μ Q g < infJ + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hlt : infJ < infJ + ((k : ℝ) + 1)⁻¹ := by
      linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
    obtain ⟨v, ⟨g, hg, heven, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨g, hg, heven, hv⟩
  choose g hg heven hg_lt using hex_min
  choose K hsym h0 hmax hJK using fun k ↦
    normalize_symm_body_from_continuous hq0.ne' hQ hμ_ne (g k) (hg k) (heven k)
  obtain ⟨φ, η, C₀, k₀, b₀, hφ, hη_pos, hb₀_pos, hb₀_le_supp, -, hlb⟩ :=
    dualMixedFunJ_posQ_subseq_lower_bound hq0 hqn hQ hmass K hsym h0 hmax
  let K₁ : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)) := fun k ↦ K (φ (k + k₀))
  have hK₁_bdd : ∀ k (x : EuclideanSpace ℝ (Fin n)), x ∈ K₁ k → ‖x‖ ≤ Real.sqrt (n : ℝ) := by
    intro k x hx
    by_cases hx0 : x = 0
    · simp [hx0, hsqn_pos.le]
    · let u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      have hin := (K₁ k).inner_le_innerSupportFun u.1 hx
      have hcalc : ⟪x, u.1⟫ = ‖x‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hx0]
      obtain ⟨z, hz_eq, hz_le⟩ := sSup_range_innerSupportFun_attained_pos (K₁ k)
      have hle_sq : (K₁ k).innerSupportFun u.1 ≤ Real.sqrt (n : ℝ) := by
        linarith [hz_eq, hz_le u, hmax (φ (k + k₀))]
      linarith
  set rmin : ℝ := (Real.exp ((infJ + 1 + C₀) / η))⁻¹
  have hrmin_pos : 0 < rmin := by positivity
  have hrmin_le_K₁ : ∀ k (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      rmin ≤ (K₁ k).innerSupportFun u.1 := by
    intro k u
    have hk_ge : k + k₀ ≥ k₀ := Nat.le_add_left k₀ k
    have hinv_le_one : ((φ (k + k₀) : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (φ (k + k₀))]
    have hJ_ub : dualMixedFunJ q μ Q (fun v ↦ (K₁ k).innerSupportFun v.1) ≤ infJ + 1 :=
      (hJK _).trans ((hg_lt _).le.trans (by linarith))
    have hlog_ub : Real.log (b₀ (k + k₀))⁻¹ ≤ (infJ + 1 + C₀) / η := by
      rw [le_div_iff₀ hη_pos]
      linarith [(hlb (k + k₀) hk_ge).1, hJ_ub]
    have hinv_ub : (b₀ (k + k₀))⁻¹ ≤ Real.exp ((infJ + 1 + C₀) / η) := by
      rw [← Real.exp_log (inv_pos.mpr (hb₀_pos (k + k₀)))]
      exact Real.exp_le_exp.mpr hlog_ub
    have hrmin_le_b0 : rmin ≤ b₀ (k + k₀) := by
      dsimp [rmin]
      have h := inv_anti₀ (inv_pos.mpr (hb₀_pos (k + k₀))) hinv_ub
      rwa [inv_inv] at h
    exact hrmin_le_b0.trans (hb₀_le_supp (k + k₀) u)
  obtain ⟨Klim, ψ, hψ_mono, hψ_tend⟩ :=
    ConvexBody.blaschke_selection_of_exists_norm_le ⟨Real.sqrt (n : ℝ), hsqn_pos.le, hK₁_bdd⟩
  have hsupp_unif : TendstoUniformly
      (fun m (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦ (K₁ (ψ m)).innerSupportFun u.1)
      (fun u ↦ Klim.innerSupportFun u.1) atTop := by
    simpa [Convex.supportFun_eq_innerSupportFun] using
      Convex.tendstoUniformly_supportFun_of_tendsto hψ_tend
  have hKlim_even : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Klim.innerSupportFun (-u).1 = Klim.innerSupportFun u.1 := fun u ↦ by
    have h1 := hsupp_unif.tendsto_at (-u)
    have h2 := hsupp_unif.tendsto_at u
    have heq_seq : (fun m ↦ (K₁ (ψ m)).innerSupportFun (-u).1) =
        fun m ↦ (K₁ (ψ m)).innerSupportFun u.1 := by
      ext m
      exact innerSupportFun_neg_of_isOriginSymmetric (K₁ (ψ m)) (hsym _) u.1
    rw [heq_seq] at h1
    exact tendsto_nhds_unique h1 h2
  have hKlim_symm : Klim.IsOriginSymmetric := by
    rw [ConvexBody.isOriginSymmetric_iff]
    intro x hx
    change x ∈ (Klim : Set (EuclideanSpace ℝ (Fin n))) at hx
    change -x ∈ (Klim : Set (EuclideanSpace ℝ (Fin n)))
    rw [← Convex.wulffShape_innerSupportFun_eq Klim] at hx ⊢
    exact (isOriginSymmetric_wulffShape (f := fun u ↦ Klim.innerSupportFun u.1) hKlim_even).neg_mem
      hx
  have hrmin_le_lim : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rmin ≤ Klim.innerSupportFun u.1 := fun u ↦
    ge_of_tendsto (hsupp_unif.tendsto_at u) (Eventually.of_forall fun m ↦ hrmin_le_K₁ (ψ m) u)
  have h0_lim : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (Klim : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff]
    refine ⟨rmin, hrmin_pos, ?_⟩
    intro x hx
    rw [← Convex.wulffShape_innerSupportFun_eq Klim, Convex.mem_wulffShape_iff]
    intro u
    calc ⟪x, u.1⟫ ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm _ _
      _ ≤ rmin * 1 := mul_le_mul (mem_closedBall_zero_iff.mp hx)
          (le_of_eq (norm_eq_of_mem_sphere u)) (norm_nonneg _) hrmin_pos.le
      _ = rmin := mul_one rmin
      _ ≤ Klim.innerSupportFun u.1 := hrmin_le_lim u
  have hlog_unif : TendstoUniformly
      (fun m (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        Real.log ((K₁ (ψ m)).innerSupportFun u.1))
      (fun u ↦ Real.log (Klim.innerSupportFun u.1)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hsupp_unif ⊢
    intro ε hε
    filter_upwards [hsupp_unif (ε * rmin) (mul_pos hε hrmin_pos)] with m hm u
    rw [Real.dist_eq, abs_sub_comm]
    calc |Real.log ((K₁ (ψ m)).innerSupportFun u.1) - Real.log (Klim.innerSupportFun u.1)|
        ≤ rmin⁻¹ * |(K₁ (ψ m)).innerSupportFun u.1 - Klim.innerSupportFun u.1| :=
          abs_log_sub_log_le_of_le hrmin_pos (hrmin_le_K₁ (ψ m) u) (hrmin_le_lim u)
      _ < rmin⁻¹ * (ε * rmin) := by
          refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hrmin_pos)
          simpa [Real.dist_eq, abs_sub_comm] using hm u
      _ = ε := by field_simp [hrmin_pos.ne']
  have hint_tend : Tendsto (fun m ↦ ∫ u, Real.log ((K₁ (ψ m)).innerSupportFun u.1) ∂μ) atTop
      (𝓝 (∫ u, Real.log (Klim.innerSupportFun u.1) ∂μ)) := by
    have hlog_int_m : ∀ m, Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log ((K₁ (ψ m)).innerSupportFun u.1)) μ := fun m ↦
      ((Convex.continuous_innerSupportFun_sphere (K₁ (ψ m))).log
        fun u ↦ (lt_of_lt_of_le hrmin_pos (hrmin_le_K₁ (ψ m) u)).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hlog_int_lim : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Real.log (Klim.innerSupportFun u.1)) μ :=
      ((Convex.continuous_innerSupportFun_sphere Klim).log
        fun u ↦ (lt_of_lt_of_le hrmin_pos (hrmin_le_lim u)).ne'
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [Metric.tendsto_nhds]
    intro ε hε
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
        fun u ↦ lt_of_lt_of_le hrmin_pos (hrmin_le_K₁ (ψ m) u),
        fun u ↦ innerSupportFun_neg_of_isOriginSymmetric (K₁ (ψ m)) (hsym _) u.1, rfl⟩)
      (fun m ↦ ?_)
    have hm_le : (m : ℝ) ≤ (φ (ψ m + k₀) : ℝ) := by
      exact_mod_cast (hψ_mono.id_le m).trans
        ((Nat.le_add_right (ψ m) k₀).trans (hφ.id_le (ψ m + k₀)))
    have hinv_le : ((φ (ψ m + k₀) : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    exact (hJK _).trans ((hg_lt _).le.trans (by linarith))
  have hJ_eq_inf : dualMixedFunJ q μ Q (fun u ↦ Klim.innerSupportFun u.1) = infJ :=
    tendsto_nhds_unique hJ_tend hJ_tend_inf
  refine ⟨Klim, hKlim_symm, h0_lim, fun g hg heven ↦ ?_⟩
  rw [hJ_eq_inf]
  exact csInf_le hS_bdd ⟨g, hg, heven, rfl⟩

end Lem300

/-! ### Section 4: Lemmas 4.4 (`lem317`), 4.1 (`lemq0n`), and Theorems 1.1–1.2 -/

section MainTheorems

/-- Lemma 4.4:
If `K` is an origin-symmetric convex body containing the origin in its interior whose support
function minimizes `dualMixedFunJ q μ Q` over all positive even continuous functions on `S^{n-1}`,
then a positive dilation `c • K` solves `C̃_q(c • K, Q) = μ`. -/
theorem lem317_minimizer_solves_gdMP {n : ℕ} [NeZero n]
    {q : ℝ} (hq0 : 0 < q)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (hQ_symm : IsOriginSymmetricSet Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ)
    (hmass : SatisfiesSubspaceMass q μ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK_symm : K.IsOriginSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hmin : ∀ g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ),
      (∀ u, 0 < g u) → (∀ u, g (-u) = g u) →
      dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) ≤ dualMixedFunJ q μ Q g) :
    ∃ c : ℝ, 0 < c ∧ Convex.dualCurvatureMeasure q (c • K) Q = μ := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_orig : Convex.IsOriginConvexBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isOriginConvexBody_toConvexBody_iff K).mpr h0
  have hV_pos : 0 < Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q :=
    Convex.dualMixedVolume_pos q hK_orig.isStarBody hQ
  have hμ_pos : 0 < μ.real univ := ((satisfiesSubspaceMass_def q μ).mp hmass).1
  have hvar : ∀ φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ), (∀ u, φ (-u) = φ u) →
      (μ.real univ)⁻¹ * ∫ u, φ u / K.innerSupportFun u.1 ∂μ =
        (Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q)⁻¹ *
          ∫ u, φ u / K.innerSupportFun u.1 ∂(Convex.dualCurvatureMeasure q K Q) := by
    intro φ hφ_even
    let F : ℝ → ℝ := fun t ↦ dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1 + t * φ u)
    have hloc_min : IsLocalMin F 0 := by
      obtain ⟨y, -, hy_le⟩ := sInf_range_innerSupportFun_attained_pos K
      set r₀ := K.innerSupportFun y.1
      have hr₀_pos : 0 < r₀ := innerSupportFun_pos_of_zero_mem_interior_pos K h0 y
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
        rw [coe_neg_sphere, innerSupportFun_neg_of_isOriginSymmetric K hK_symm u.1, hφ_even u]
      let gt : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
        ⟨fun u ↦ K.innerSupportFun u.1 + t * φ u,
          (Convex.continuous_innerSupportFun_sphere K).add (continuous_const.mul φ.continuous)⟩
      have hF0 : F 0 = dualMixedFunJ q μ Q (fun u ↦ K.innerSupportFun u.1) := by
        simp [F]
      rw [hF0]
      exact hmin gt hgt_pos hgt_even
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
      field_simp [hq0.ne', hV_pos.ne']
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
  have hC_even : ConvexBody.IsEvenSphereMeasure (Convex.dualCurvatureMeasure q K Q) :=
    isEvenSphereMeasure_dualCurvatureMeasure q K hK_symm hQ_symm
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
    let ψe : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
      ⟨fun u ↦ (ψ u + ψ (-u)) / 2,
        (ψ.continuous.add (ψ.continuous.comp continuous_neg)).div_const 2⟩
    have hψe_even : ∀ u, ψe (-u) = ψe u := fun u ↦ by
      simp [ψe, add_comm]
    let φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
      ⟨fun u ↦ ψe u * K.innerSupportFun u.1,
        ψe.continuous.mul (Convex.continuous_innerSupportFun_sphere K)⟩
    have hφ_even : ∀ u, φ (-u) = φ u := fun u ↦ by
      dsimp [φ]
      rw [hψe_even u, innerSupportFun_neg_of_isOriginSymmetric K hK_symm u.1]
    have hdiv : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ u / K.innerSupportFun u.1 = (ψ u + ψ (-u)) / 2 := fun u ↦ by
      dsimp [φ, ψe]
      exact mul_div_cancel_right₀ _
        (innerSupportFun_pos_of_zero_mem_interior_pos K h0 u).ne'
    have hvar_ψ := hvar φ hφ_even
    simp_rw [hdiv] at hvar_ψ
    rw [integral_even_symmetrize hμ_even ψ, integral_even_symmetrize hC_even ψ] at hvar_ψ
    simp only [μ₁, μ₂, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hμ_pos.le),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hV_pos.le)]
    exact hvar_ψ
  set c : ℝ := (μ.real univ /
    Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q) ^ (q⁻¹)
  have hc_pos : 0 < c := rpow_pos_of_pos (div_pos hμ_pos hV_pos) _
  refine ⟨c, hc_pos, ?_⟩
  rw [dualCurvatureMeasure_smul_left q K h0 Q hc_pos]
  have hcq : c ^ q = μ.real univ /
      Convex.dualMixedVolume q (K : Set (EuclideanSpace ℝ (Fin n))) Q := by
    dsimp [c]
    rw [← Real.rpow_mul (div_pos hμ_pos hV_pos).le, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  rw [hcq]
  have hscale := congrArg (fun ν ↦ ENNReal.ofReal (μ.real univ) • ν) hμ_eq
  dsimp only [μ₁, μ₂] at hscale
  rw [smul_smul, smul_smul, ← ENNReal.ofReal_mul hμ_pos.le,
    ← ENNReal.ofReal_mul hμ_pos.le, mul_inv_cancel₀ hμ_pos.ne', ENNReal.ofReal_one,
    one_smul, ← div_eq_mul_inv] at hscale
  exact hscale.symm

/-- Lemma 4.1:
For `0 < q < n`, an origin-symmetric star body `Q` in `ℝ^n`, and a finite even Borel measure `μ`
on `S^{n-1}` satisfying the `q`-th subspace mass inequality, there exists an origin-symmetric
convex body `K` containing the origin in its interior such that `C̃_q(K, Q) = μ`. -/
theorem lemq0n_existence_posQ {n : ℕ} [NeZero n]
    {q : ℝ} (hq0 : 0 < q) (hqn : q < (n : ℝ))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (hQ_symm : IsOriginSymmetricSet Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ)
    (hmass : SatisfiesSubspaceMass q μ) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex.dualCurvatureMeasure q K Q = μ := by
  obtain ⟨K, hK_symm, h0, hmin⟩ :=
    lem300_exists_minimizer_posQ hq0 hqn hQ hmass
  obtain ⟨c, hc_pos, hc_eq⟩ :=
    lem317_minimizer_solves_gdMP hq0 hQ hQ_symm hμ_even hmass K hK_symm h0 hmin
  exact ⟨c • K, isOriginSymmetric_smul K hK_symm, zero_mem_interior_smul_aux hc_pos K h0, hc_eq⟩

/-- Theorem 1.1:
For `1 < q < n`, an origin-symmetric star body `Q` in `ℝ^n`, and a finite even Borel measure `μ`
on `S^{n-1}` satisfying the `q`-th subspace mass inequality, there exists an origin-symmetric
convex body `K` containing the origin in its interior such that `C̃_q(K, Q) = μ`. -/
theorem thm1_existence_one_lt_q_lt_n {n : ℕ} [NeZero n]
    {q : ℝ} (hq1 : 1 < q) (hqn : q < (n : ℝ))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (hQ_symm : IsOriginSymmetricSet Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ)
    (hmass : SatisfiesSubspaceMass q μ) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex.dualCurvatureMeasure q K Q = μ :=
  lemq0n_existence_posQ (zero_lt_one.trans hq1) hqn hQ hQ_symm hμ_even hmass

private lemma notConcentratedClosedHemisphere_dualCurvatureMeasure_any {n : ℕ} [NeZero n]
    (q : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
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
  obtain ⟨uQmax, -, huQmax⟩ := isCompact_univ.exists_isMaxOn ⟨e₀, mem_univ e₀⟩
    hQ.continuous_radialFun.continuousOn
  set rQ := Convex.radialFun Q uQmin.1
  set RQ := Convex.radialFun Q uQmax.1
  have hrQ_pos : 0 < rQ := hQ.radialFun_pos (ne_zero_unitSphere_pos uQmin)
  have hRQ_pos : 0 < RQ := hQ.radialFun_pos (ne_zero_unitSphere_pos uQmax)
  set cK := min (r ^ q) (R ^ q)
  set cQ := min (rQ ^ ((n : ℝ) - q)) (RQ ^ ((n : ℝ) - q))
  have hcK_pos : 0 < cK := lt_min (rpow_pos_of_pos hr q) (rpow_pos_of_pos hR_pos q)
  have hcQ_pos : 0 < cQ := lt_min (rpow_pos_of_pos hrQ_pos _) (rpow_pos_of_pos hRQ_pos _)
  set c₀ := cK * cQ
  have hc₀_pos : 0 < c₀ := mul_pos hcK_pos hcQ_pos
  have hρK_bounds : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      r ≤ Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ∧
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ≤ R := fun u ↦ by
    constructor
    · refine le_csSup (Convex.bddAbove_radialSet K.isCompact (ne_zero_unitSphere_pos u)) ⟨hr.le, ?_⟩
      exact hrK (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
          norm_eq_of_mem_sphere u, mul_one])
    · have hmem :=
        Convex.radialFun_smul_mem K.isCompact (interior_subset h0) (ne_zero_unitSphere_pos u)
      have hnorm := mem_closedBall_zero_iff.mp (hKR hmem)
      rw [norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _), norm_eq_of_mem_sphere u,
        mul_one] at hnorm
      exact hnorm
  have hint_lb : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      c₀ ≤ Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ^ q *
        Convex.radialFun Q u.1 ^ ((n : ℝ) - q) := fun u ↦
    mul_le_mul
      (rpow_mem_min_max hr (hρK_bounds u).1 (hρK_bounds u).2).1
      (rpow_mem_min_max hrQ_pos (huQmin (mem_univ u)) (huQmax (mem_univ u))).1
      hcQ_pos.le (rpow_nonneg (Convex.radialFun_nonneg _ _) _)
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
      hK_star.radialFun_pos (ne_zero_unitSphere_pos u)
    have hwu_ge : r / R ≤ ⟪w.1, u.1⟫ := by
      have h1 : r / Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 ≤ ⟪w.1, u.1⟫ :=
        (div_le_iff₀ hρ_pos).mpr (by linarith)
      exact (div_le_div_of_nonneg_left hr.le hρ_pos (hρK_bounds u).2).trans h1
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
    have hball_pos := toSphere_real_ball_pos_aux v hε_pos
    exact mul_pos (inv_pos.mpr hn_pos) ((mul_pos hc₀_pos hball_pos).trans_le (h1.trans h2))
  linarith

private lemma eq_of_isEvenSphereMeasure_fin_one
    {μ₁ μ₂ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : ConvexBody.IsEvenSphereMeasure μ₁) (h₂ : ConvexBody.IsEvenSphereMeasure μ₂)
    (hmass : μ₁.real univ = μ₂.real univ) :
    μ₁ = μ₂ := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcases : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u = e₀ ∨ u = -e₀ := fun u ↦ by
    have hsq := EuclideanSpace.norm_sq_eq u.1
    rw [norm_eq_of_mem_sphere u, one_pow, Fin.sum_univ_one] at hsq
    have hu0 : (u.1 0) ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
    rcases sq_eq_one_iff.mp hu0 with hpos | hneg
    · left
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [e₀, hpos]
    · right
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [e₀, hneg]
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (ψ u + ψ (-u)) / 2 = (ψ e₀ + ψ (-e₀)) / 2 := fun u ↦ by
    rcases hcases u with rfl | rfl
    · rfl
    · simp [add_comm]
  rw [← integral_even_symmetrize h₁ ψ, ← integral_even_symmetrize h₂ ψ]
  simp_rw [hconst, integral_const, smul_eq_mul, hmass]

/-- Theorem 1.2:
For `0 < q ≤ 1`, an origin-symmetric star body `Q` in `ℝ^n`, and a finite even Borel measure `μ`
on `S^{n-1}`, there exists an origin-symmetric convex body `K` containing the origin in its
interior such that `C̃_q(K, Q) = μ` if and only if `μ` is not concentrated on any great subsphere
of `S^{n-1}`. -/
theorem thm2_iff_zero_lt_q_le_one {n : ℕ} [NeZero n]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex.IsStarBody Q)
    (hQ_symm : IsOriginSymmetricSet Q)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ_even : ConvexBody.IsEvenSphereMeasure μ) :
    (∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex.dualCurvatureMeasure q K Q = μ) ↔
    NotConcentratedGreatSubsphere μ := by
  constructor
  · rintro ⟨K, -, h0, rfl⟩
    exact (notConcentratedClosedHemisphere_dualCurvatureMeasure_any
      q K h0 hQ).notConcentratedGreatSubsphere
  · intro hgreat
    by_cases hqn : q < (n : ℝ)
    · have hmass := satisfiesSubspaceMass_of_zero_lt_q_le_one hq0 hq1 hgreat
      exact lemq0n_existence_posQ hq0 hqn hQ hQ_symm hμ_even hmass
    · push Not at hqn
      have hn1 : n = 1 := by
        have hn_pos : 1 ≤ n := NeZero.one_le
        have hle : (n : ℝ) ≤ 1 := hqn.trans hq1
        have hle_nat : n ≤ 1 := by exact_mod_cast hle
        omega
      have hq_eq : q = 1 := by
        subst hn1
        simp only [Nat.cast_one] at hqn
        linarith
      subst hn1 hq_eq
      let B : ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
        ellipsoidBody (LinearIsometryEquiv.refl ℝ _) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      have hB_symm : B.IsOriginSymmetric :=
        isOriginSymmetric_ellipsoidBody (LinearIsometryEquiv.refl ℝ _) (fun _ ↦ 1)
          (fun _ ↦ zero_lt_one)
      have hB0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
          interior (B : Set (EuclideanSpace ℝ (Fin 1))) :=
        zero_mem_interior_ellipsoidBody (LinearIsometryEquiv.refl ℝ _) (fun _ ↦ 1)
          (fun _ ↦ zero_lt_one)
      let ν := Convex.dualCurvatureMeasure 1 B Q
      have : IsFiniteMeasure ν := Convex.isFiniteMeasure_dualCurvatureMeasure 1 B hQ
      have hν_even : ConvexBody.IsEvenSphereMeasure ν :=
        isEvenSphereMeasure_dualCurvatureMeasure 1 B hB_symm hQ_symm
      have hν_pos : 0 < ν.real univ :=
        (notConcentratedClosedHemisphere_dualCurvatureMeasure_any 1 B hB0 hQ).measureReal_univ_pos
      have hμ_pos : 0 < μ.real univ := hgreat.measureReal_univ_pos
      set c := μ.real univ / ν.real univ
      have hc_pos : 0 < c := div_pos hμ_pos hν_pos
      refine ⟨c • B, isOriginSymmetric_smul B hB_symm, zero_mem_interior_smul_aux hc_pos B hB0, ?_⟩
      rw [dualCurvatureMeasure_smul_left 1 B hB0 Q hc_pos, Real.rpow_one]
      have : IsFiniteMeasure (ENNReal.ofReal c • ν) := by
        refine ⟨?_⟩
        simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
      refine eq_of_isEvenSphereMeasure_fin_one (hν_even.smul (ENNReal.ofReal c)) hμ_even ?_
      rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hc_pos.le]
      exact div_mul_cancel₀ (μ.real univ) hν_pos.ne'

end MainTheorems

end Papers.arxiv_2404_01962
