/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import Papers.arxiv_2409_11181.Applications
public import Papers.arxiv_2409_11181.ManifoldWitnesses

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Intended-Domain Manifold Witnesses for `IRGD`, `IRGDr`, `RSAM`, and `REG`

Constructs genuine, non-stationary, strictly descending intended-domain witnesses invoking all
headline theorems of `IRGD`, `IRGDr`, `RSAM`, and `REG` on flat Euclidean space
(`E2 := EuclideanSpace ℝ (Fin 2)` with `euclidQuadObj`, `euclidRetr`, `euclidTrans`) and the
curved round unit 2-sphere (`S2 := Metric.sphere (0 : E3) 1` with `sphereHeight`,
`sphereRadialRetr`, `sphereSchildTrans`).

## Main declarations

* Euclidean space (`E2`, `euclidQuadObj`): smoothness, descent, Lipschitz gradient, `HasRKLAt`,
  `SatisfiesRKLOn`, `RSAM`/`IRGD` witness (`euclidRSAM_x`, `euclidRSAM_witness`), and `REG`/`IRGDr`
  witness (`euclidREG_x`, `euclidREG_witness`).
* Unit 2-sphere (`E3`, `S2`, `southPole`, `sphereHeight`): smoothness, descent, Lipschitz gradient,
  `HasRKLAt`, `SatisfiesRKLOn`, `REG`/`IRGDr` witness (`sphereREG_x`, `sphereREG_witness`), and
  `RSAM`/`IRGD` witness (`sphereRSAM_x`, `sphereRSAM_witness`).

## Source correspondence

Joint intended-domain non-vacuity verification for `IRGD`, `IRGDr`, `RSAM`, and `REG` of
`arXiv:2409.11181`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Shared series and desingularizer helpers -/

section SharedHelpers

private lemma one_le_sqrt_one_add_sq (c : ℝ) : 1 ≤ Real.sqrt (1 + c ^ 2) :=
  (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).1
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg c])

private lemma not_summable_const_seq {c : ℝ} (hc : c ≠ 0) : ¬ Summable (fun _ : ℕ ↦ c) :=
  fun hs ↦ hc (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

private lemma not_summable_inv_add (m : ℕ) : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + m)) :=
  fun hs ↦ Real.not_summable_natCast_inv ((summable_nat_add_iff m).1
    (hs.congr fun k ↦ by simp [add_comm]))

private lemma summable_inv_add_pow_two (m : ℕ) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + m) ^ 2) :=
  ((summable_nat_add_iff m).2 (Real.summable_nat_rpow_inv.2 one_lt_two)).congr fun k ↦ by
    rw [Nat.cast_add, Real.rpow_two, one_div]

private lemma summable_inv_add_pow_four (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + m) ^ 4) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (summable_inv_add_pow_two m)
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (k : ℝ) + m := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq1 : 1 ≤ ((k : ℝ) + m) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma tendsto_inv_add_zero (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + m)) atTop (𝓝 0) := by
  refine ((tendsto_add_atTop_iff_nat (m - 1)).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun k ↦ ?_
  have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [Nat.cast_add, add_assoc, hm_eq]

private lemma tendsto_inv_add_pow_three_zero (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + m) ^ 3) atTop (𝓝 0) := by
  have h := (tendsto_inv_add_zero m hm).pow 3; rw [zero_pow (by norm_num : 3 ≠ 0)] at h
  exact h.congr fun k ↦ by field_simp

private lemma isBoundedUnder_inv_add_pow_three (m : ℕ) (hm : 1 ≤ m) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ 1 / ((k : ℝ) + m) ^ 3) :=
  ⟨1, eventually_map.2 (Eventually.of_forall fun k : ℕ ↦ by
    dsimp only; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hk : (1 : ℝ) ≤ (k : ℝ) + m := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : 1 ≤ ((k : ℝ) + m) ^ 2 := by nlinarith
    rw [div_le_one (by positivity)]; nlinarith)⟩

private lemma tailSum_const_div_add_pow_four_le (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hm : 1 ≤ m)
    (k : ℕ) :
    tailSum (fun i : ℕ ↦ c / ((i : ℝ) + (m + 1)) ^ 4) k ≤ c / ((k : ℝ) + m) ^ 2 := by
  let u : ℕ → ℝ := fun i ↦ c / ((i : ℝ) + (m + 1)) ^ 4
  have hu : Summable u := ((summable_inv_add_pow_four (m + 1) (by omega)).mul_left c).congr
    fun i ↦ by dsimp only [u]; push_cast; ring
  refine le_of_tendsto (by simpa only [add_comm k] using
      (summable_nat_add_iff k).2 hu : Summable (fun j ↦ u (k + j))).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ ?_)
  let g : ℕ → ℝ := fun n ↦ c / ((n : ℝ) + m) ^ 2
  have hstep : ∀ i : ℕ, u i ≤ g i - g (i + 1) := fun i ↦ by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have him : (0 : ℝ) < (i : ℝ) + m := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have him1 : (0 : ℝ) < (i : ℝ) + (m + 1) := by linarith
    have hsq : ((i : ℝ) + m) ^ 2 ≤ (2 * (i : ℝ) + 2 * m + 1) * ((i : ℝ) + (m + 1)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hmul : c * (((i : ℝ) + m) ^ 2 * ((i : ℝ) + (m + 1)) ^ 2) ≤
        c * (2 * (i : ℝ) + 2 * m + 1) * ((i : ℝ) + (m + 1)) ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsq (sq_nonneg ((i : ℝ) + (m + 1)))) hc]
    have hdiv := (div_le_div_iff₀ (by positivity) (by positivity)).2 hmul
    rwa [show c * (2 * (i : ℝ) + 2 * m + 1) / (((i : ℝ) + m) ^ 2 * ((i : ℝ) + (m + 1)) ^ 2) =
        g i - g (i + 1) by dsimp only [g]; push_cast; field_simp [him.ne', him1.ne']; ring] at hdiv
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (g (k + j) - g (k + j + 1)) = g k - g (k + n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.add_assoc]; ring
  linarith [(Finset.sum_le_sum fun j _ ↦ hstep (k + j)).trans_eq (htele N),
    (by dsimp only [g]; positivity : 0 ≤ g (k + N))]

private lemma one_le_deriv_half_power_mul {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g) (hrg : r ≤ g ^ 2) :
    1 ≤ deriv (fun t : ℝ ↦ (1 / (1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) r * g := by
  rw [deriv_power (by norm_num) hr, one_mul]
  have hpow : (r ^ ((1 / 2 : ℝ) - 1)) ^ 2 = r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num; exact Real.rpow_neg_one r
  exact (sq_le_sq₀ zero_le_one (mul_nonneg (Real.rpow_pos_of_pos hr _).le hg)).1 <| by
    calc (1 : ℝ) ^ 2 = r⁻¹ * r := by rw [one_pow, inv_mul_cancel₀ hr.ne']
      _ ≤ r⁻¹ * g ^ 2 := mul_le_mul_of_nonneg_left hrg (inv_pos.2 hr).le
      _ = (r ^ ((1 / 2 : ℝ) - 1) * g) ^ 2 := by rw [mul_pow, hpow]

private lemma summable_desing_half_of_const_div {c : ℝ} (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m)
    {a : ℝ} (ha : a = (m : ℝ) + 1) :
    Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + a)) *
      (deriv (fun r : ℝ ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ))
        (tailSum (fun i : ℕ ↦ (1 / ((i : ℝ) + a)) * (c * (1 / ((i : ℝ) + a) ^ 3))) k))⁻¹) := by
  rw [ha]; let u : ℕ → ℝ := fun i ↦
    (1 / ((i : ℝ) + ((m : ℝ) + 1))) * (c * (1 / ((i : ℝ) + ((m : ℝ) + 1)) ^ 3))
  have hu_eq : u = fun i : ℕ ↦ c / ((i : ℝ) + (m + 1)) ^ 4 := by ext i; dsimp only [u]; field_simp
  have hu_sum : Summable u := by
    rw [hu_eq]; exact ((summable_inv_add_pow_four (m + 1) (by omega)).mul_left c).congr
      fun i ↦ by push_cast; ring
  have hu_pos : ∀ i : ℕ, 0 < u i := fun i ↦ by dsimp only [u]; positivity
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_inv_add_pow_two m).mul_left (Real.sqrt c))
  · have hw := tailSum_pos hu_sum hu_pos k; rw [deriv_power (by norm_num) hw, one_mul]; positivity
  · have hw_pos := tailSum_pos hu_sum hu_pos k
    have hkm : 0 < (k : ℝ) + m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hw_le : tailSum u k ≤ c / ((k : ℝ) + m) ^ 2 := by
      rw [hu_eq]; exact tailSum_const_div_add_pow_four_le c hc.le m hm k
    have hsqrt_le : Real.sqrt (tailSum u k) ≤ Real.sqrt c / ((k : ℝ) + m) := by
      have h1 := Real.sqrt_le_sqrt hw_le; rwa [Real.sqrt_div hc.le, Real.sqrt_sq hkm.le] at h1
    change (1 / ((k : ℝ) + (m + 1))) *
        (deriv (fun r : ℝ ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) (tailSum u k))⁻¹ ≤
      Real.sqrt c * (1 / ((k : ℝ) + m) ^ 2)
    rw [deriv_power (by norm_num) hw_pos, one_mul,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hw_pos.le, inv_inv,
      ← Real.sqrt_eq_rpow]
    calc (1 / ((k : ℝ) + (m + 1))) * Real.sqrt (tailSum u k)
        ≤ (1 / ((k : ℝ) + m)) * (Real.sqrt c / ((k : ℝ) + m)) :=
          mul_le_mul (one_div_le_one_div_of_le hkm (by linarith : (k : ℝ) + m ≤ (k : ℝ) + (m + 1)))
            hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt c * (1 / ((k : ℝ) + m) ^ 2) := by field_simp

private lemma hqa_half : HasQuasiAdditiveDesingularizer (1 : ℝ) (1 : ℝ)
    (fun r : ℝ ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) :=
  hasQuasiAdditiveDesingularizer_power one_pos ⟨by norm_num, by norm_num⟩

end SharedHelpers

/-! ### 2. Flat Euclidean Witness (`E2 := EuclideanSpace ℝ (Fin 2)`) -/

section EuclideanWitness

/-- Two-dimensional flat Euclidean space for the Euclidean witness. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Convex quadratic objective `f(x) = (1/2) ‖x‖²` on `E2`. -/
def euclidQuadObj (x : E2) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Smoothness of `euclidQuadObj`. -/
theorem contMDiff_euclidQuadObj : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) 1 euclidQuadObj := by
  have heq : (fun x : E2 ↦ (1 / 2 : ℝ) * inner ℝ x x) = euclidQuadObj := by
    ext x; dsimp only [euclidQuadObj]; rw [real_inner_self_eq_norm_sq]
  rw [contMDiff_iff_contDiff, ← heq]
  exact (contDiff_const.mul ((contDiff_inner (𝕜 := ℝ) (E := E2) (n := ω)).comp
    (contDiff_id.prodMk contDiff_id))).of_le le_top

/-- Under the standard vector-space metric on `E2`, `grad euclidQuadObj x = x`. -/
theorem mgradient_euclidQuadObj (x : E2) : mgradient 𝓘(ℝ, E2) euclidQuadObj x = x := by
  have hfun : euclidQuadObj = (1 / 2 : ℝ) • (fun y : E2 ↦ ‖y‖ ^ 2) := rfl
  rw [hfun, mgradient_smul, Pi.smul_apply, mgradient_norm_sq_model_space]
  change (1 / 2 : ℝ) • ((2 : ℕ) • x) = x; rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, smul_smul]; norm_num

private lemma mgradient_euclidQuadObj_eq (x : E2) :
    mgradient 𝓘(ℝ, E2) euclidQuadObj x = (tangentSpaceCastModel 𝓘(ℝ, E2) x).symm x :=
  mgradient_euclidQuadObj x

/-- `euclidQuadObj` satisfies `HasRetractionDescent` with `L = 1` along `euclidRetr`. -/
theorem hasRetractionDescent_euclidQuadObj :
    HasRetractionDescent 𝓘(ℝ, E2) euclidQuadObj (euclidRetr E2) 1 := by
  rw [hasRetractionDescent_iff]; refine ⟨one_pos, fun x η ↦ ?_⟩
  let v : E2 := tangentSpaceCastModel 𝓘(ℝ, E2) x η
  rw [euclidRetr_def, mgradient_euclidQuadObj_eq x]
  change (1 / 2 : ℝ) * ‖x + v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 +
    inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, E2) x).symm x) η + (1 / 2 : ℝ) * ‖η‖ ^ 2
  rw [inner_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
  have hc1 : NormedSpace.fromTangentSpace x ((tangentSpaceCastModel 𝓘(ℝ, E2) x).symm x) = x :=
    (tangentSpaceCastModel 𝓘(ℝ, E2) x).apply_symm_apply x
  rw [hc1]; change (1 / 2 : ℝ) * ‖x + v‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖x‖ ^ 2 + inner ℝ x v + (1 / 2 : ℝ) * ‖v‖ ^ 2
  rw [norm_add_sq_real]; linarith

/-- `euclidQuadObj` satisfies `HasRetractionLipschitzGrad` with `L = 1` along
`(euclidRetr, euclidTrans)`. -/
theorem hasRetractionLipschitzGrad_euclidQuadObj :
    HasRetractionLipschitzGrad 𝓘(ℝ, E2) euclidQuadObj (euclidRetr E2) (euclidTrans E2) 1 := by
  rw [hasRetractionLipschitzGrad_iff]; refine ⟨one_pos, fun x η ↦ ?_⟩
  rw [mgradient_euclidQuadObj_eq (euclidRetr E2 x η), mgradient_euclidQuadObj_eq x,
    euclidTrans_apply, euclidRetr_def, norm_tangentSpace_vectorSpace,
    norm_tangentSpace_vectorSpace, one_mul,
    show NormedSpace.fromTangentSpace (x + tangentSpaceCastModel 𝓘(ℝ, E2) x η)
        ((tangentSpaceCastModel 𝓘(ℝ, E2) (x + tangentSpaceCastModel 𝓘(ℝ, E2) x η)).symm
            (x + tangentSpaceCastModel 𝓘(ℝ, E2) x η) -
          tangentSpaceCast 𝓘(ℝ, E2) x (x + tangentSpaceCastModel 𝓘(ℝ, E2) x η)
            ((tangentSpaceCastModel 𝓘(ℝ, E2) x).symm x)) =
        NormedSpace.fromTangentSpace x η by
      change (x + tangentSpaceCastModel 𝓘(ℝ, E2) x η) - x = tangentSpaceCastModel 𝓘(ℝ, E2) x η
      abel]

/-- `euclidQuadObj` satisfies the Łojasiewicz inequality `HasRKLAt` at `0` with exponent `1 / 2`. -/
theorem hasRKLAt_euclidQuadObj :
    HasRKLAt 𝓘(ℝ, E2) euclidQuadObj 0 Set.univ 1
      (fun r ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) := by
  rw [hasRKLAt_iff]
  refine ⟨Filter.univ_mem, isDesingularizingOn_power one_pos one_pos ⟨by norm_num, by norm_num⟩,
    fun x _ hlo _ ↦ ?_⟩
  have h0 : euclidQuadObj 0 = 0 := by simp [euclidQuadObj]
  rw [h0] at hlo; rw [h0, sub_zero, mgradient_euclidQuadObj_eq x, norm_tangentSpace_vectorSpace,
    show NormedSpace.fromTangentSpace x ((tangentSpaceCastModel 𝓘(ℝ, E2) x).symm x) = x from
      (tangentSpaceCastModel 𝓘(ℝ, E2) x).apply_symm_apply x]
  exact one_le_deriv_half_power_mul hlo (norm_nonneg x)
    (by dsimp only [euclidQuadObj]; nlinarith [sq_nonneg ‖x‖])

/-- `euclidQuadObj` satisfies `SatisfiesRKLOn` globally on `Set.univ`. -/
theorem satisfiesRKLOn_euclidQuadObj : SatisfiesRKLOn 𝓘(ℝ, E2) euclidQuadObj Set.univ := by
  rw [satisfiesRKLOn_iff]; intro xbar _
  by_cases hx0 : xbar = 0
  · subst hx0
    exact ⟨Set.univ, 1, fun r ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ), hasRKLAt_euclidQuadObj⟩
  · have hnx_pos : 0 < ‖xbar‖ := norm_pos_iff.2 hx0
    refine ⟨Metric.ball xbar (‖xbar‖ / 2), 1, fun r ↦ ((2 / ‖xbar‖) / 1) * r ^ (1 : ℝ), ?_⟩
    rw [hasRKLAt_iff]
    refine ⟨Metric.ball_mem_nhds xbar (half_pos hnx_pos),
      isDesingularizingOn_power one_pos (by positivity) ⟨zero_lt_one, le_rfl⟩,
      fun y hy hlo _ ↦ ?_⟩
    rw [deriv_power one_ne_zero (sub_pos.2 hlo), sub_self, Real.rpow_zero, mul_one,
      mgradient_euclidQuadObj_eq y, norm_tangentSpace_vectorSpace,
      show NormedSpace.fromTangentSpace y ((tangentSpaceCastModel 𝓘(ℝ, E2) y).symm y) = y from
        (tangentSpaceCastModel 𝓘(ℝ, E2) y).apply_symm_apply y]
    have hy_norm : ‖xbar‖ / 2 ≤ ‖y‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have htri : ‖xbar‖ ≤ ‖xbar - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (xbar - y) y
      rw [norm_sub_rev] at htri; linarith
    have hmul := mul_le_mul_of_nonneg_left hy_norm (by positivity : 0 ≤ 2 / ‖xbar‖)
    rw [show (2 / ‖xbar‖) * (‖xbar‖ / 2) = 1 by field_simp [hnx_pos.ne']] at hmul; linarith

private lemma euclid_linearIsometryEquiv_symm_cast
    (hT : IsIsometricVectorTransport 𝓘(ℝ, E2) E2 (euclidRetr E2) (euclidTrans E2))
    (x : E2) (η : TangentSpace 𝓘(ℝ, E2) x) (w : E2) :
    (hT.linearIsometryEquiv x η).symm
        ((tangentSpaceCastModel 𝓘(ℝ, E2) (euclidRetr E2 x η)).symm w) =
      (tangentSpaceCastModel 𝓘(ℝ, E2) x).symm w := by
  apply (hT.linearIsometryEquiv x η).injective
  rw [(hT.linearIsometryEquiv x η).apply_symm_apply, hT.linearIsometryEquiv_apply,
    euclidTrans_apply]; rfl

/-- Unit first coordinate vector in `E2`. -/
def euclidE0 : E2 := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_euclidE0 : ‖euclidE0‖ = 1 := by
  have hsq : ‖euclidE0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [euclidE0]
    rw [EuclideanSpace.inner_single_left]; simp
  exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg euclidE0])

/-- Diminishing stepsizes `t_k = 1 / (k + 4)` for the Euclidean `RSAM`/`IRGD` witness. -/
def euclidRSAM_t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4)

/-- Perturbation radii `ρ_k = 1 / (k + 4)³` for the Euclidean `RSAM`/`IRGD` witness. -/
def euclidRSAM_ρ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4) ^ 3

/-- Scalar coordinate sequence generated by the exact Euclidean `RSAM` update from `1`. -/
def euclidRSAM_c : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - euclidRSAM_t k) * euclidRSAM_c k - euclidRSAM_t k * euclidRSAM_ρ k

/-- Euclidean `RSAM`/`IRGD` iterate sequence `x_k = c_k • e₀`. -/
def euclidRSAM_x (k : ℕ) : E2 := euclidRSAM_c k • euclidE0

private lemma euclidRSAM_c_bounds (k : ℕ) :
    (3 / ((k : ℝ) + 3)) * (1 / 2 + 1 / ((k : ℝ) + 3)) ≤ euclidRSAM_c k ∧
      euclidRSAM_c k ≤ 3 / ((k : ℝ) + 3) := by
  induction k with
  | zero => dsimp only [euclidRSAM_c]; norm_num
  | succ k ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih; rw [euclidRSAM_c]
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have h1t : 1 - euclidRSAM_t k = ((k : ℝ) + 3) / ((k : ℝ) + 4) := by
      dsimp only [euclidRSAM_t]; field_simp [hk4.ne']; ring
    have hlo : (3 / ((k : ℝ) + 1 + 3)) * (1 / 2 + 1 / ((k : ℝ) + 1 + 3)) ≤
        (1 - euclidRSAM_t k) * euclidRSAM_c k - euclidRSAM_t k * euclidRSAM_ρ k := by
      rw [h1t]; have hmul := mul_le_mul_of_nonneg_left ih_lo (div_nonneg hk3.le hk4.le)
      have hdiff : 0 ≤ ((k : ℝ) + 3) / ((k : ℝ) + 4) *
            ((3 / ((k : ℝ) + 3)) * (1 / 2 + 1 / ((k : ℝ) + 3))) -
          euclidRSAM_t k * euclidRSAM_ρ k -
          (3 / ((k : ℝ) + 1 + 3)) * (1 / 2 + 1 / ((k : ℝ) + 1 + 3)) := by
        dsimp only [euclidRSAM_t, euclidRSAM_ρ]
        rw [show ((k : ℝ) + 3) / ((k : ℝ) + 4) *
              ((3 / ((k : ℝ) + 3)) * (1 / 2 + 1 / ((k : ℝ) + 3))) -
            1 / ((k : ℝ) + 4) * (1 / ((k : ℝ) + 4) ^ 3) -
            (3 / ((k : ℝ) + 1 + 3)) * (1 / 2 + 1 / ((k : ℝ) + 1 + 3)) =
            (3 * ((k : ℝ) + 4) ^ 2 - ((k : ℝ) + 3)) / (((k : ℝ) + 3) * ((k : ℝ) + 4) ^ 4) by
          field_simp [hk3.ne', hk4.ne']; ring]
        exact div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith
    have hhi : (1 - euclidRSAM_t k) * euclidRSAM_c k - euclidRSAM_t k * euclidRSAM_ρ k ≤
        3 / ((k : ℝ) + 1 + 3) := by
      rw [h1t]; have hmul := mul_le_mul_of_nonneg_left ih_hi (div_nonneg hk3.le hk4.le)
      rw [show ((k : ℝ) + 3) / ((k : ℝ) + 4) * (3 / ((k : ℝ) + 3)) = 3 / ((k : ℝ) + 1 + 3) by
        field_simp [hk3.ne', hk4.ne']; ring] at hmul
      linarith [(by dsimp only [euclidRSAM_t, euclidRSAM_ρ]; positivity :
        0 ≤ euclidRSAM_t k * euclidRSAM_ρ k)]
    push_cast; exact ⟨hlo, hhi⟩

/-- Positivity of `euclidRSAM_c` for all `k`. -/
theorem euclidRSAM_c_pos (k : ℕ) : 0 < euclidRSAM_c k :=
  (show (0 : ℝ) < (3 / ((k : ℝ) + 3)) * (1 / 2 + 1 / ((k : ℝ) + 3)) by positivity).trans_le
    (euclidRSAM_c_bounds k).1

/-- Strict monotonicity (decreasing) of `euclidRSAM_c`. -/
theorem euclidRSAM_c_strictAnti : StrictAnti euclidRSAM_c := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_; rw [euclidRSAM_c]
  have ht : 0 < euclidRSAM_t k := by dsimp only [euclidRSAM_t]; positivity
  have hρ : 0 < euclidRSAM_ρ k := by dsimp only [euclidRSAM_ρ]; positivity
  nlinarith [euclidRSAM_c_pos k, mul_pos ht hρ]

/-- Objective value at `euclidRSAM_x k` strictly exceeds the global minimum `0` for all `k`. -/
theorem euclidQuadObj_zero_lt_euclidRSAM (k : ℕ) :
    euclidQuadObj 0 < euclidQuadObj (euclidRSAM_x k) := by
  have h0 : euclidQuadObj 0 = 0 := by simp [euclidQuadObj]
  have hnorm : ‖euclidRSAM_x k‖ = euclidRSAM_c k := by
    dsimp only [euclidRSAM_x]
    rw [norm_smul, Real.norm_of_nonneg (euclidRSAM_c_pos k).le, norm_euclidE0, mul_one]
  rw [h0]; dsimp only [euclidQuadObj]; rw [hnorm]
  exact mul_pos (by norm_num) (sq_pos_of_pos (euclidRSAM_c_pos k))

/-- Convergence of the Euclidean `RSAM`/`IRGD` iterates to `0`. -/
theorem tendsto_euclidRSAM_x : Tendsto euclidRSAM_x atTop (𝓝 0) := by
  have hc_tend : Tendsto euclidRSAM_c atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (euclidRSAM_c_pos k).le) (fun k ↦ (euclidRSAM_c_bounds k).2) ?_
    have h := (tendsto_inv_add_zero 3 (by omega)).const_mul (3 : ℝ)
    rw [mul_zero] at h; exact h.congr fun k ↦ by ring
  change Tendsto (fun k ↦ euclidRSAM_c k • euclidE0) atTop (𝓝 0)
  simpa only [zero_smul] using hc_tend.smul_const euclidE0

/-- `euclidRSAM_x` is a genuine `IsRSAMSeq` trajectory on `E2`. -/
theorem isRSAMSeq_euclidRSAM :
    IsRSAMSeq 𝓘(ℝ, E2) euclidQuadObj (euclidRetr E2)
      (isIsometricVectorTransport_euclid E2 rfl) euclidRSAM_x euclidRSAM_t euclidRSAM_ρ := by
  let hT := isIsometricVectorTransport_euclid E2 rfl; rw [isRSAMSeq_iff]
  refine ⟨fun k ↦ by dsimp only [euclidRSAM_ρ]; positivity,
    fun k ↦ by dsimp only [euclidRSAM_t]; positivity, fun k ↦ ?_⟩
  have hnorm_x : ‖(tangentSpaceCastModel 𝓘(ℝ, E2) (euclidRSAM_x k)).symm (euclidRSAM_x k)‖ =
      euclidRSAM_c k := by
    rw [norm_tangentSpace_vectorSpace,
      show NormedSpace.fromTangentSpace (euclidRSAM_x k)
          ((tangentSpaceCastModel 𝓘(ℝ, E2) (euclidRSAM_x k)).symm (euclidRSAM_x k)) =
          euclidRSAM_x k from (tangentSpaceCastModel 𝓘(ℝ, E2) (euclidRSAM_x k)).apply_symm_apply _]
    dsimp only [euclidRSAM_x]
    rw [norm_smul, Real.norm_of_nonneg (euclidRSAM_c_pos k).le, norm_euclidE0, mul_one]
  have hrsam_dir : rsamDir (mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidRSAM_x k)) =
      (tangentSpaceCastModel 𝓘(ℝ, E2) (euclidRSAM_x k)).symm euclidE0 := by
    rw [rsamDir_def, mgradient_euclidQuadObj_eq (euclidRSAM_x k), hnorm_x, ← map_smul]; congr 1
    dsimp only [euclidRSAM_x]; rw [smul_smul, inv_mul_cancel₀ (euclidRSAM_c_pos k).ne', one_smul]
  rw [hrsam_dir, mgradient_euclidQuadObj_eq, euclid_linearIsometryEquiv_symm_cast hT,
    show euclidRetr E2 (euclidRSAM_x k) (euclidRSAM_ρ k •
        (tangentSpaceCastModel 𝓘(ℝ, E2) (euclidRSAM_x k)).symm euclidE0) =
        (euclidRSAM_c k + euclidRSAM_ρ k) • euclidE0 by
      rw [euclidRetr_def, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      dsimp only [euclidRSAM_x]; rw [add_smul],
    euclidRetr_def, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [euclidRSAM_x]; rw [euclidRSAM_c, smul_smul, ← add_smul]; congr 1; ring

/-- Joint Euclidean witness invoking all `IRGD` and `RSAM` headline theorems on `euclidRSAM_x`. -/
theorem euclidRSAM_witness :
    (∃ c₁ > (0 : ℝ), ∃ c₂ ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
      euclidQuadObj (euclidRSAM_x (k + 1)) ≤
        euclidQuadObj (euclidRSAM_x k) -
          c₁ * euclidRSAM_t k * ‖mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidRSAM_x k)‖ ^ 2 +
          c₂ * euclidRSAM_t k * euclidRSAM_ρ k) ∧
    Tendsto (fun k ↦ ‖mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidRSAM_x k)‖) atTop (𝓝 0) ∧
    mgradient 𝓘(ℝ, E2) euclidQuadObj 0 = 0 ∧
    Tendsto (fun k ↦ euclidQuadObj (euclidRSAM_x k)) atTop (𝓝 (euclidQuadObj 0)) ∧
    Tendsto euclidRSAM_x atTop (𝓝 0) := by
  let _ : IsContinuousRiemannianBundle E2 (fun y : E2 ↦ TangentSpace 𝓘(ℝ, E2) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := ω)
  let hT := isIsometricVectorTransport_euclid E2 rfl
  let hdist := hasRetractionDistBound_euclid E2 rfl; let hf := contMDiff_euclidQuadObj
  let hdesc := hasRetractionDescent_euclidQuadObj
  let hlip := hasRetractionLipschitzGrad_euclidQuadObj
  let hrsam := isRSAMSeq_euclidRSAM; let hirgd := hrsam.isIRGDSeq hlip
  have hbdd : BddBelow (Set.range (fun k ↦ euclidQuadObj (euclidRSAM_x k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp only [euclidQuadObj]; positivity⟩
  have ht_div : ¬ Summable euclidRSAM_t := fun hs ↦
    not_summable_inv_add 4 (hs.congr fun k ↦ by dsimp only [euclidRSAM_t]; push_cast; rfl)
  have ht_tend : Tendsto euclidRSAM_t atTop (𝓝 0) :=
    (tendsto_inv_add_zero 4 (by omega)).congr fun k ↦ by dsimp only [euclidRSAM_t]; push_cast; rfl
  have hρ_tend : Tendsto euclidRSAM_ρ atTop (𝓝 0) :=
    (tendsto_inv_add_pow_three_zero 4 (by omega)).congr fun k ↦ by
      dsimp only [euclidRSAM_ρ]; push_cast; rfl
  have hρ_bdd : IsBoundedUnder (· ≤ ·) atTop euclidRSAM_ρ :=
    let ⟨b, hb⟩ := isBoundedUnder_inv_add_pow_three 4 (by omega)
    ⟨b, eventually_map.2 ((eventually_map.1 hb).mono fun _ hk ↦ by
      dsimp only [euclidRSAM_ρ] at hk ⊢; push_cast at hk; exact hk)⟩
  have hρ_lim : Filter.limsup euclidRSAM_ρ atTop < 2 / (1 : ℝ) := by
    rw [hρ_tend.limsup_eq]; norm_num
  have htρ_sum : Summable (fun k ↦ euclidRSAM_t k * euclidRSAM_ρ k) :=
    (summable_inv_add_pow_four 4 (by omega)).congr fun k ↦ by
      dsimp only [euclidRSAM_t, euclidRSAM_ρ]; push_cast; field_simp
  have htε_sum : Summable (fun k ↦ euclidRSAM_t k * (1 * euclidRSAM_ρ k)) := by
    simpa only [one_mul] using htρ_sum
  have hε_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ (1 : ℝ) * euclidRSAM_ρ k) := by
    simpa only [one_mul] using hρ_bdd
  have hε_lim : Filter.limsup (fun k ↦ (1 : ℝ) * euclidRSAM_ρ k) atTop < 2 := by
    simpa only [one_mul, div_one] using hρ_lim
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hdesc_k⟩ := irgd_descent_lemma hdesc hirgd ht_tend hε_bdd hε_lim
  have hcl : MapClusterPt (0 : E2) atTop euclidRSAM_x := ClusterPt.of_le_nhds tendsto_euclidRSAM_x
  have hconv_irgd := irgd_convergence hf hdesc hbdd hT hlip hirgd ht_div ht_tend
    htε_sum hε_bdd hε_lim
  have hconv_rsam := rsam_convergence hf hdesc hbdd hT hlip hrsam ht_div ht_tend
    htρ_sum hρ_bdd hρ_lim
  have hdesing : Summable (fun k ↦ euclidRSAM_t k *
      (deriv (fun r : ℝ ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ))
        (tailSum (fun i ↦ euclidRSAM_t i * (1 * euclidRSAM_ρ i)) k))⁻¹) := by
    dsimp only [euclidRSAM_t, euclidRSAM_ρ]
    exact summable_desing_half_of_const_div one_pos 3 (by omega) (by norm_num)
  have hgt : ∀ᶠ k in atTop, euclidQuadObj 0 < euclidQuadObj (euclidRSAM_x k) :=
    Eventually.of_forall euclidQuadObj_zero_lt_euclidRSAM
  have hmin : ∀ y : E2, euclidQuadObj 0 ≤ euclidQuadObj y :=
    fun y ↦ by simp [euclidQuadObj]
  have hit_irgd := irgd_convergence_iterates hf hdesc hbdd hT hlip hdist hirgd ht_div ht_tend
    htε_sum hε_bdd hε_lim hcl hasRKLAt_euclidQuadObj hqa_half hdesing hgt
  have _ := irgd_convergence_iterates_globalMin hf hdesc hbdd hT hlip hdist hirgd
    ht_div ht_tend htε_sum hε_bdd hε_lim hcl hasRKLAt_euclidQuadObj hqa_half hdesing hmin
  have _ := rsam_convergence_iterates hf hdesc hbdd hT hlip hdist hrsam ht_div ht_tend
    htρ_sum hρ_bdd hρ_lim hcl hasRKLAt_euclidQuadObj hqa_half hdesing hgt
  have _ := rsam_convergence_iterates_globalMin hf hdesc hbdd hT hlip hdist hrsam
    ht_div ht_tend htρ_sum hρ_bdd hρ_lim hcl hasRKLAt_euclidQuadObj hqa_half hdesing hmin
  refine ⟨⟨c₁, hc₁, c₂, hc₂, K, fun k hk ↦ ?_⟩, hconv_rsam.1.1, hconv_irgd.1.2 0 hcl,
    hconv_rsam.2 0 hcl, hit_irgd⟩
  have hk_step := hdesc_k k hk; rw [← hirgd.step_eq k] at hk_step
  simpa only [one_mul] using hk_step

/-- Constant stepsizes `t_k = 1 / 4` for the Euclidean `REG`/`IRGDr` witness. -/
def euclidREG_t (_ : ℕ) : ℝ := 1 / 4

/-- Constant look-ahead radii `ρ_k = 1 / 4` for the Euclidean `REG`/`IRGDr` witness. -/
def euclidREG_ρ (_ : ℕ) : ℝ := 1 / 4

/-- Euclidean `REG`/`IRGDr` iterate sequence `x_k = (13 / 16) ^ k • e₀`. -/
def euclidREG_x (k : ℕ) : E2 := ((13 / 16 : ℝ) ^ k) • euclidE0

/-- Objective value at `euclidREG_x k` strictly exceeds `0` for all `k`. -/
theorem euclidQuadObj_zero_lt_euclidREG (k : ℕ) :
    euclidQuadObj 0 < euclidQuadObj (euclidREG_x k) := by
  have h0 : euclidQuadObj 0 = 0 := by simp [euclidQuadObj]
  have hnorm : ‖euclidREG_x k‖ = (13 / 16 : ℝ) ^ k := by
    dsimp only [euclidREG_x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_euclidE0, mul_one]
  rw [h0]; dsimp only [euclidQuadObj]; rw [hnorm]; positivity

/-- Convergence of `euclidREG_x` to `0`. -/
theorem tendsto_euclidREG_x : Tendsto euclidREG_x atTop (𝓝 0) := by
  have hpow :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (13 / 16 : ℝ)) (by norm_num) (by norm_num)
  change Tendsto (fun k : ℕ ↦ ((13 / 16 : ℝ) ^ k) • euclidE0) atTop (𝓝 0)
  simpa only [zero_smul] using hpow.smul_const euclidE0

/-- `euclidREG_x` is a genuine `IsREGSeq` trajectory on `E2`. -/
theorem isREGSeq_euclidREG :
    IsREGSeq 𝓘(ℝ, E2) euclidQuadObj (euclidRetr E2)
      (isIsometricVectorTransport_euclid E2 rfl) euclidREG_x euclidREG_t euclidREG_ρ := by
  let hT := isIsometricVectorTransport_euclid E2 rfl; rw [isREGSeq_iff]
  refine ⟨fun _ ↦ by dsimp only [euclidREG_ρ]; norm_num,
    fun _ ↦ by dsimp only [euclidREG_t]; norm_num, fun k ↦ ?_⟩
  rw [mgradient_euclidQuadObj_eq (euclidREG_x k), mgradient_euclidQuadObj_eq,
    euclid_linearIsometryEquiv_symm_cast hT,
    show euclidRetr E2 (euclidREG_x k) (-euclidREG_ρ k •
        (tangentSpaceCastModel 𝓘(ℝ, E2) (euclidREG_x k)).symm (euclidREG_x k)) =
        ((3 / 4 : ℝ) * (13 / 16 : ℝ) ^ k) • euclidE0 by
      rw [euclidRetr_def, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      dsimp only [euclidREG_x, euclidREG_ρ]
      rw [smul_smul, ← one_smul ℝ (((13 / 16 : ℝ) ^ k) • euclidE0), smul_smul, ← add_smul]
      congr 1; ring,
    euclidRetr_def, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [euclidREG_x, euclidREG_t]; rw [smul_smul, ← add_smul, pow_succ]; congr 1; ring

/-- Joint Euclidean witness invoking all `IRGDr` and `REG` headline theorems on `euclidREG_x`. -/
theorem euclidREG_witness :
    (∀ k, (3 / 4 : ℝ) * ‖mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidREG_x k)‖ ≤
        ‖(3 / 4 : ℝ) • mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidREG_x k)‖) ∧
    (∃ N : ℕ, ∀ k ≥ N,
      euclidQuadObj (euclidREG_x (k + 1)) ≤
        euclidQuadObj (euclidREG_x k) -
          (1 / 4 : ℝ) * euclidREG_t k * ‖mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidREG_x k)‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖mgradient 𝓘(ℝ, E2) euclidQuadObj (euclidREG_x k)‖) atTop (𝓝 0) ∧
    Tendsto euclidREG_x atTop (𝓝 0) ∧
    (∃ C_r > (0 : ℝ), ∃ Q ∈ Ico (0 : ℝ) 1, ∀ k : ℕ, dist (euclidREG_x k) 0 < C_r * Q ^ k) := by
  let _ : IsContinuousRiemannianBundle E2 (fun y : E2 ↦ TangentSpace 𝓘(ℝ, E2) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := ω)
  let hT := isIsometricVectorTransport_euclid E2 rfl
  let hdist := hasRetractionDistBound_euclid E2 rfl; let hf := contMDiff_euclidQuadObj
  let hdesc := hasRetractionDescent_euclidQuadObj
  let hlip := hasRetractionLipschitzGrad_euclidQuadObj; let hreg := isREGSeq_euclidREG
  have hν : (1 / 4 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ_le : ∀ k, euclidREG_ρ k ≤ (1 / 4 : ℝ) / 1 := fun _ ↦ by
    dsimp only [euclidREG_ρ]; norm_num
  let hirgdr := hreg.isIRGDrSeq hlip hν.1 hρ_le
  have ht_ub : ∀ᶠ k in atTop,
      euclidREG_t k ≤ (2 - 2 * (1 / 4 : ℝ) - 1 / 2) / (1 * (1 + 1 / 4 : ℝ) ^ 2) :=
    Eventually.of_forall fun _ ↦ by dsimp only [euclidREG_t]; norm_num
  have ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ euclidREG_t k :=
    ⟨1 / 4, by norm_num, Eventually.of_forall fun _ ↦ by dsimp only [euclidREG_t]; norm_num⟩
  have ht_div : ¬ Summable euclidREG_t := not_summable_const_seq (c := 1 / 4) (by norm_num)
  have hbdd : BddBelow (Set.range (fun k ↦ euclidQuadObj (euclidREG_x k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; dsimp only [euclidQuadObj]; positivity⟩
  have hcl : MapClusterPt (0 : E2) atTop euclidREG_x := ClusterPt.of_le_nhds tendsto_euclidREG_x
  have _ := irgdr_norm_bounds hirgdr; have hdes := irgdr_descent hdesc hirgdr hν ht_ub
  have _ := irgdr_convergence hf hdesc hdist hirgdr hν hδ ht_div ht_ub
  have _ := irgdr_convergence_of_bddBelow hf hdesc hdist hirgdr hν hδ hbdd ht_div ht_ub
  have _ := irgdr_kl_convergence hf hdesc hT hlip hdist hirgdr hν hδ ht_ub ht_lb hcl
    hasRKLAt_euclidQuadObj
  have _ := irgdr_kl_rates hf hdesc hT hlip hdist hirgdr hν hδ ht_ub ht_lb one_pos
    ⟨by norm_num, by norm_num⟩ hcl hasRKLAt_euclidQuadObj
  have _ := reg_convergence hf hdesc hT hlip hdist hreg hν hδ hρ_le ht_div ht_ub
  have hreg2 := reg_convergence_of_bddBelow hf hdesc hT hlip hdist hreg hν hδ hρ_le hbdd
    ht_div ht_ub
  have hreg_kl := reg_convergence_kl hf hdesc hT hlip hdist hreg hν hδ hρ_le ht_ub ht_lb hcl
    hasRKLAt_euclidQuadObj
  have hreg_rates := reg_convergence_kl_rates hf hdesc hT hlip hdist hreg hν hδ hρ_le ht_ub ht_lb
    one_pos ⟨by norm_num, by norm_num⟩ hcl hasRKLAt_euclidQuadObj
  refine ⟨fun k ↦ ?_, ?_, hreg2.2.2, hreg_kl, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  · obtain ⟨N, hN⟩ := hdes
    exact ⟨N, fun k hk ↦ by have hk' := hN k hk; norm_num at hk'; exact hk'⟩
  · rcases hreg_rates with ⟨k₁, hk₁, -⟩ | ⟨-, hlin, -, -⟩
    · have hlt := euclidQuadObj_zero_lt_euclidREG (k₁ + 1)
      rw [hk₁ (k₁ + 1) (Nat.lt_succ_self k₁)] at hlt; exact absurd hlt (lt_irrefl _)
    exact hlin ⟨le_rfl, by norm_num⟩

end EuclideanWitness

/-! ### 3. Curved Unit 2-Sphere Witness (`E3 := EuclideanSpace ℝ (Fin 3)`) -/

section SphereWitness

/-- Ambient three-dimensional Euclidean space containing the unit 2-sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The round unit 2-sphere in `E3`. -/
abbrev S2 := Metric.sphere (0 : E3) 1

/-- Dimension witness `dim E3 = 2 + 1` for the unit 2-sphere ambient space. -/
theorem finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- North-pole unit axis vector in `E3`. -/
def sphereAxis : E3 := EuclideanSpace.single 0 (1 : ℝ)

/-- Orthogonal equatorial unit vector in `E3`. -/
def sphereEq : E3 := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_sphereAxis : ‖sphereAxis‖ = 1 := by
  have hsq : ‖sphereAxis‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [sphereAxis]
    rw [EuclideanSpace.inner_single_left]; simp
  exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg sphereAxis])

private lemma norm_sphereEq : ‖sphereEq‖ = 1 :=
  (sq_eq_one_iff.1 (by rw [← real_inner_self_eq_norm_sq]; simp [sphereEq])).resolve_right
    (by linarith [norm_nonneg sphereEq])

private lemma inner_sphereAxis_self : inner ℝ sphereAxis sphereAxis = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphereAxis, one_pow]

private lemma inner_sphereEq_self : inner ℝ sphereEq sphereEq = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphereEq, one_pow]

private lemma inner_sphereAxis_sphereEq : inner ℝ sphereAxis sphereEq = 0 := by
  dsimp only [sphereAxis, sphereEq]; rw [EuclideanSpace.inner_single_left]; simp

private lemma inner_sphereEq_sphereAxis : inner ℝ sphereEq sphereAxis = 0 := by
  rw [real_inner_comm, inner_sphereAxis_sphereEq]

/-- Global minimizer (`southPole = -sphereAxis`) on `S2`. -/
def southPole : S2 :=
  ⟨-sphereAxis, by exact mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_sphereAxis])⟩

/-- Global maximizer (`northPole = sphereAxis`) on `S2`. -/
def northPole : S2 := ⟨sphereAxis, by exact mem_sphere_zero_iff_norm.2 norm_sphereAxis⟩

/-- Equatorial starting point (`equatorPt = sphereEq`) on `S2`. -/
def equatorPt : S2 := ⟨sphereEq, by exact mem_sphere_zero_iff_norm.2 norm_sphereEq⟩

/-- Height objective `f(q) = ⟪sphereAxis, q⟫` on `S2`. -/
def sphereHeight (q : S2) : ℝ := inner ℝ sphereAxis (q : E3)

private lemma sphereHeight_southPole : sphereHeight southPole = -1 := by
  dsimp only [sphereHeight, southPole]; rw [inner_neg_right, inner_sphereAxis_self]

private lemma sphereHeight_ge_neg_one (q : S2) : -1 ≤ sphereHeight q := by
  have habs := abs_real_inner_le_norm sphereAxis (q : E3)
  rw [norm_sphereAxis, norm_eq_of_mem_sphere q, mul_one] at habs; exact (abs_le.1 habs).1

private lemma sphereHeight_bddBelow (x : ℕ → S2) :
    BddBelow (Set.range (fun k ↦ sphereHeight (x k))) :=
  ⟨-1, by rintro _ ⟨k, rfl⟩; exact sphereHeight_ge_neg_one _⟩

/-- Smoothness of `sphereHeight` on `S2`. -/
theorem contMDiff_sphereHeight :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    ContMDiff (𝓡 2) 𝓘(ℝ) 1 sphereHeight := by
  have := finrank_E3
  have hfun : sphereHeight = fun q : S2 ↦ (innerSL ℝ sphereAxis) (q : E3) := by
    ext q; simp [sphereHeight]
  rw [hfun]
  exact ((innerSL ℝ sphereAxis).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

/-- `sphereHeight` satisfies `HasRetractionDescent` with `L = 4` along `sphereRadialRetr E3`. -/
theorem hasRetractionDescent_sphereHeight :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    HasRetractionDescent (𝓡 2) sphereHeight (sphereRadialRetr E3) 4 := by
  have := finrank_E3
  suffices h1 : HasRetractionDescent (𝓡 2) sphereHeight (sphereRadialRetr E3) 1 from
    h1.mono (by norm_num)
  rw [hasRetractionDescent_iff]; refine ⟨one_pos, fun p v ↦ ?_⟩
  let w : E3 := mvfderiv (𝓡 2) ((↑) : S2 → E3) p v; let r : ℝ := ‖(p : E3) + w‖
  have hr_sq : r ^ 2 = 1 + ‖w‖ ^ 2 := by
    dsimp only [r, w]; rw [norm_add_sq_real, norm_eq_of_mem_sphere p, one_pow,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero]
  have hr_ge1 : 1 ≤ r := (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by linarith [sq_nonneg ‖w‖])
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hgrad_inner : inner ℝ (mgradient (𝓡 2) sphereHeight p) v = inner ℝ sphereAxis w := by
    rw [TauCeti.Manifold.inner_mgradient]; exact TauCeti.mvfderiv_inner_coe_sphere sphereAxis p v
  have hdiff : sphereHeight (sphereRadialRetr E3 p v) - sphereHeight p -
      inner ℝ (mgradient (𝓡 2) sphereHeight p) v =
      (r⁻¹ - 1) * inner ℝ sphereAxis ((p : E3) + w) := by
    dsimp only [sphereHeight]; rw [coe_sphereRadialRetr, hgrad_inner, real_inner_smul_right,
      inner_add_right]; ring
  have hcs : -r ≤ inner ℝ sphereAxis ((p : E3) + w) :=
    (abs_le.1 (by simpa [norm_sphereAxis] using abs_real_inner_le_norm sphereAxis ((p : E3) + w))).1
  have hstep1 := mul_le_mul_of_nonpos_left hcs
    (by linarith [inv_le_one_of_one_le₀ hr_ge1] : r⁻¹ - 1 ≤ 0)
  have hneg : (r⁻¹ - 1) * (-r) = r - 1 := by field_simp [hr_pos.ne']; ring
  have hstep2 : r - 1 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [TauCeti.norm_tangentSpace_sphere p v,
      show r - 1 = ‖w‖ ^ 2 / (r + 1) by field_simp [(by linarith : r + 1 ≠ 0)]; linarith,
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ zero_lt_two (by linarith))
      (sq_nonneg _)
  linarith

private lemma inner_sphereRadialRetr_pos (p : S2)
    (v : have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
      TangentSpace (𝓡 2) p) :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    0 < inner ℝ (p : E3) (sphereRadialRetr E3 p v : E3) := by
  have := finrank_E3
  rw [coe_sphereRadialRetr, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere p, one_pow, inner_coe_mvfderiv_subtypeVal_sphere, add_zero, mul_one]
  refine inv_pos.2 (norm_pos_iff.2 fun h0 ↦ ?_)
  have hsq : ‖(p : E3) + mvfderiv (𝓡 2) ((↑) : S2 → E3) p v‖ ^ 2 =
      1 + ‖mvfderiv (𝓡 2) ((↑) : S2 → E3) p v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere p, one_pow,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero]
  rw [h0, norm_zero, sq, mul_zero] at hsq
  linarith [sq_nonneg ‖mvfderiv (𝓡 2) ((↑) : S2 → E3) p v‖]

/-- `sphereHeight` satisfies `HasRetractionLipschitzGrad` with `L = 4` along
`(sphereRadialRetr E3, sphereSchildTrans E3)`. -/
theorem hasRetractionLipschitzGrad_sphereHeight :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    HasRetractionLipschitzGrad (𝓡 2) sphereHeight
      (sphereRadialRetr E3) (sphereSchildTrans E3) 4 := by
  have := finrank_E3; rw [hasRetractionLipschitzGrad_iff]; refine ⟨by norm_num, fun p v ↦ ?_⟩
  let q : S2 := sphereRadialRetr E3 p v
  let gp : E3 := mvfderiv (𝓡 2) ((↑) : S2 → E3) p (mgradient (𝓡 2) sphereHeight p)
  let gq : E3 := mvfderiv (𝓡 2) ((↑) : S2 → E3) q (mgradient (𝓡 2) sphereHeight q)
  rw [TauCeti.norm_tangentSpace_sphere, map_sub]
  have hsplit : gq - mvfderiv (𝓡 2) ((↑) : S2 → E3) q
      (sphereSchildTrans E3 p v (mgradient (𝓡 2) sphereHeight p)) =
      (inner ℝ sphereAxis (p : E3) • (p : E3) - inner ℝ sphereAxis (q : E3) • (q : E3)) +
        (inner ℝ (q : E3) gp / (1 + inner ℝ (p : E3) (q : E3))) • ((p : E3) + (q : E3)) := by
    dsimp only [gp, gq]; rw [mvfderiv_coe_sphereSchildTrans,
      show sphereHeight = fun r : S2 ↦ inner ℝ sphereAxis (r : E3) from rfl,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]; abel
  have hdist : ‖(q : E3) - (p : E3)‖ ≤ ‖v‖ := by
    have h1 := ((hasRetractionDistBound_iff (I := 𝓡 2) (M := S2)).1
      (hasRetractionDistBound_sphereRadial E3 2)).2 p v
    rwa [one_mul, Subtype.dist_eq, dist_eq_norm] at h1
  have hterm1 : ‖inner ℝ sphereAxis (p : E3) • (p : E3) -
      inner ℝ sphereAxis (q : E3) • (q : E3)‖ ≤ 2 * ‖v‖ := by
    rw [show inner ℝ sphereAxis (p : E3) • (p : E3) - inner ℝ sphereAxis (q : E3) • (q : E3) =
        inner ℝ sphereAxis ((p : E3) - (q : E3)) • (p : E3) +
          inner ℝ sphereAxis (q : E3) • ((p : E3) - (q : E3)) by rw [inner_sub_right]; module]
    have htri := norm_add_le (inner ℝ sphereAxis ((p : E3) - (q : E3)) • (p : E3))
      (inner ℝ sphereAxis (q : E3) • ((p : E3) - (q : E3)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere p,
      mul_one] at htri
    have hcs1 : |inner ℝ sphereAxis ((p : E3) - (q : E3))| ≤ ‖(p : E3) - (q : E3)‖ := by
      simpa [norm_sphereAxis] using abs_real_inner_le_norm sphereAxis ((p : E3) - (q : E3))
    have hcs2 : |inner ℝ sphereAxis (q : E3)| ≤ 1 := by
      simpa [norm_sphereAxis, norm_eq_of_mem_sphere q] using
        abs_real_inner_le_norm sphereAxis (q : E3)
    have hqp : ‖(p : E3) - (q : E3)‖ ≤ ‖v‖ := by rwa [norm_sub_rev]
    linarith [mul_le_mul hcs2 hqp (norm_nonneg _) zero_le_one]
  have hterm2 : ‖(inner ℝ (q : E3) gp / (1 + inner ℝ (p : E3) (q : E3))) •
      ((p : E3) + (q : E3))‖ ≤ 2 * ‖v‖ := by
    have hgp_norm : ‖gp‖ ≤ 1 := by
      have hg_sq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) sphereAxis p
      rw [TauCeti.norm_tangentSpace_sphere, norm_sphereAxis] at hg_sq
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by
        change ‖gp‖ ^ 2 = 1 ^ 2 - inner ℝ sphereAxis (p : E3) ^ 2 at hg_sq
        linarith [sq_nonneg (inner ℝ sphereAxis (p : E3))])
    have hnum : |inner ℝ (q : E3) gp| ≤ ‖v‖ := by
      rw [show inner ℝ (q : E3) gp = inner ℝ ((q : E3) - (p : E3)) gp by
        rw [inner_sub_left, inner_coe_mvfderiv_subtypeVal_sphere, sub_zero]]
      linarith [abs_real_inner_le_norm ((q : E3) - (p : E3)) gp,
        mul_le_mul hdist hgp_norm (norm_nonneg _) (norm_nonneg _)]
    have hpq_pos := inner_sphereRadialRetr_pos p v
    have hcoef : |inner ℝ (q : E3) gp / (1 + inner ℝ (p : E3) (q : E3))| ≤ ‖v‖ := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + inner ℝ (p : E3) (q : E3))]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans hnum
    have hpq_norm : ‖(p : E3) + (q : E3)‖ ≤ 2 := by
      linarith [norm_add_le (p : E3) (q : E3), norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hcoef hpq_norm (norm_nonneg _) (norm_nonneg v)).trans_eq (by ring)
  rw [hsplit]; exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- `sphereHeight` satisfies `HasRKLAt` at `southPole` with exponent `1 / 2`. -/
theorem hasRKLAt_sphereHeight_southPole :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    HasRKLAt (𝓡 2) sphereHeight southPole {q : S2 | sphereHeight q < 0} 1
      (fun r ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) := by
  have := finrank_E3; rw [hasRKLAt_iff]
  refine ⟨IsOpen.mem_nhds (isOpen_lt contMDiff_sphereHeight.continuous continuous_const)
      (by change sphereHeight southPole < 0; rw [sphereHeight_southPole]; norm_num),
    isDesingularizingOn_power one_pos one_pos ⟨by norm_num, by norm_num⟩,
    fun q hq hlo _ ↦ ?_⟩
  rw [sphereHeight_southPole] at hlo ⊢
  have hnorm_sq : ‖mgradient (𝓡 2) sphereHeight q‖ ^ 2 =
      (1 + sphereHeight q) * (1 - sphereHeight q) := by
    have h := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) sphereAxis q
    rw [norm_sphereAxis, one_pow] at h
    change ‖mgradient (𝓡 2) sphereHeight q‖ ^ 2 = 1 - sphereHeight q ^ 2 at h; linarith
  exact one_le_deriv_half_power_mul (sub_pos.2 hlo) (norm_nonneg _)
    (by rw [hnorm_sq]; nlinarith [show sphereHeight q < 0 from hq])

private lemma eq_southPole_of_mgradient_zero_of_height_le_zero {xbar : S2}
    (hgrad : have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
      mgradient (𝓡 2) sphereHeight xbar = 0)
    (hle0 : sphereHeight xbar ≤ 0) : xbar = southPole := by
  have := finrank_E3
  have hsq : sphereHeight xbar ^ 2 = 1 := by
    have h := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) sphereAxis xbar
    change ‖mgradient (𝓡 2) sphereHeight xbar‖ ^ 2 = ‖sphereAxis‖ ^ 2 - sphereHeight xbar ^ 2 at h
    rw [hgrad, norm_zero, zero_pow two_ne_zero, norm_sphereAxis, one_pow] at h; linarith
  have hm1 : sphereHeight xbar = -1 := (sq_eq_one_iff.1 hsq).resolve_left (by linarith)
  have hneg1 : inner ℝ sphereAxis ((-xbar : S2) : E3) = 1 := by
    rw [coe_neg_sphere, inner_neg_right]; change -sphereHeight xbar = 1; linarith
  have hxneg : ((-xbar : S2) : E3) = sphereAxis :=
    ((inner_eq_one_iff_of_norm_eq_one norm_sphereAxis (norm_eq_of_mem_sphere (-xbar))).1 hneg1).symm
  rw [coe_neg_sphere] at hxneg; ext1; exact neg_eq_iff_eq_neg.1 hxneg

/-- `sphereHeight` satisfies `SatisfiesRKLOn` globally on `S2`. -/
theorem satisfiesRKLOn_sphereHeight :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    SatisfiesRKLOn (𝓡 2) sphereHeight Set.univ := by
  have := finrank_E3; rw [satisfiesRKLOn_iff]; intro q _
  by_cases hsp : q = southPole
  · subst hsp; exact ⟨{y : S2 | sphereHeight y < 0}, 1,
      fun r ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ), hasRKLAt_sphereHeight_southPole⟩
  · by_cases hnp : q = northPole
    · subst hnp; refine ⟨Set.univ, 1, fun r ↦ (1 / (1 : ℝ)) * r ^ (1 : ℝ), ?_⟩; rw [hasRKLAt_iff]
      refine ⟨Filter.univ_mem, isDesingularizingOn_power one_pos one_pos ⟨zero_lt_one, le_rfl⟩,
        fun y _ hlo _ ↦ ?_⟩
      have h1 : sphereHeight northPole = 1 := inner_sphereAxis_self
      have h2 := abs_real_inner_le_norm sphereAxis (y : E3)
      rw [norm_sphereAxis, norm_eq_of_mem_sphere y, mul_one] at h2
      have h2' : sphereHeight y ≤ 1 := (abs_le.1 h2).2; linarith
    · have hnorm_pos : 0 < ‖mgradient (𝓡 2) sphereHeight q‖ := by
        rw [norm_pos_iff]; intro h0
        have hsq := TauCeti.norm_mgradient_inner_coe_sphere_sq (n := 2) sphereAxis q
        change ‖mgradient (𝓡 2) sphereHeight q‖ ^ 2 =
          ‖sphereAxis‖ ^ 2 - inner ℝ sphereAxis (q : E3) ^ 2 at hsq
        rw [h0, norm_zero, zero_pow two_ne_zero, norm_sphereAxis, one_pow] at hsq
        rcases sq_eq_one_iff.1 (by linarith : inner ℝ sphereAxis (q : E3) ^ 2 = 1) with h1 | hm1
        · exact hnp (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one norm_sphereAxis
            (norm_eq_of_mem_sphere q)).1 h1).symm)
        · exact hsp (eq_southPole_of_mgradient_zero_of_height_le_zero h0
            (by change inner ℝ sphereAxis (q : E3) ≤ 0; linarith))
      let c₀ : ℝ := ‖mgradient (𝓡 2) sphereHeight q‖ / 2; have hc₀ : 0 < c₀ := half_pos hnorm_pos
      refine ⟨{y : S2 | c₀ < ‖mgradient (𝓡 2) sphereHeight y‖}, 1,
        fun r ↦ (c₀⁻¹ / 1) * r ^ (1 : ℝ), ?_⟩
      rw [hasRKLAt_iff]
      refine ⟨IsOpen.mem_nhds (isOpen_lt continuous_const
          (TauCeti.Manifold.continuous_norm_mgradient contMDiff_sphereHeight))
          (by change c₀ < ‖mgradient (𝓡 2) sphereHeight q‖; dsimp only [c₀]; linarith),
        isDesingularizingOn_power one_pos (inv_pos.2 hc₀) ⟨zero_lt_one, le_rfl⟩,
        fun y hy hlo _ ↦ ?_⟩
      rw [deriv_power one_ne_zero (sub_pos.2 hlo), sub_self, Real.rpow_zero, mul_one]
      have hmul := mul_le_mul_of_nonneg_left (hy : c₀ < ‖mgradient (𝓡 2) sphereHeight y‖).le
        (inv_pos.2 hc₀).le
      rwa [inv_mul_cancel₀ hc₀.ne'] at hmul

/-! #### Meridian invariance helpers -/

private def meridianPt (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) : S2 :=
  ⟨α • sphereAxis + β • sphereEq, mem_sphere_zero_iff_norm.2 <|
    (sq_eq_one_iff.1 (by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_sphereAxis, norm_sphereEq, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, inner_sphereAxis_sphereEq,
        mul_zero, mul_zero, mul_zero, add_zero, h])).resolve_right
      (by linarith [norm_nonneg (α • sphereAxis + β • sphereEq)])⟩

private lemma coe_meridianPt (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    (meridianPt α β h : E3) = α • sphereAxis + β • sphereEq := rfl

private lemma sphereHeight_meridianPt (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    sphereHeight (meridianPt α β h) = α := by
  dsimp only [sphereHeight]; rw [coe_meridianPt, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_sphereAxis_self, inner_sphereAxis_sphereEq]; ring

private lemma meridian_orth (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    β • sphereAxis - α • sphereEq ∈ (ℝ ∙ (meridianPt α β h : E3))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, coe_meridianPt]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_sphereAxis_self, inner_sphereEq_self, inner_sphereAxis_sphereEq,
    inner_sphereEq_sphereAxis]; ring

private def meridianUnitTan (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    TangentSpace (𝓡 2) (meridianPt α β h) :=
  have := finrank_E3; (sphereTangentEquiv (meridianPt α β h)).symm
    ⟨β • sphereAxis - α • sphereEq, by exact meridian_orth α β h⟩

private lemma mvfderiv_coe_meridianUnitTan (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    mvfderiv (𝓡 2) ((↑) : S2 → E3) (meridianPt α β h) (meridianUnitTan α β h) =
      β • sphereAxis - α • sphereEq := by
  have := finrank_E3; rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply]
  exact congrArg Subtype.val ((sphereTangentEquiv (meridianPt α β h)).apply_symm_apply _)

private lemma norm_meridianUnitTan (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    ‖meridianUnitTan α β h‖ = 1 := by
  have := finrank_E3; rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_coe_meridianUnitTan]
  exact (sq_eq_one_iff.1 (by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_sphereAxis, norm_sphereEq, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, inner_sphereAxis_sphereEq,
      mul_zero, mul_zero, mul_zero, sub_zero, add_comm, h])).resolve_right
    (by linarith [norm_nonneg (β • sphereAxis - α • sphereEq)])

private lemma mgradient_meridianPt (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    mgradient (𝓡 2) sphereHeight (meridianPt α β h) = β • meridianUnitTan α β h := by
  have := finrank_E3; apply injective_mvfderiv_subtypeVal_sphere (meridianPt α β h)
  change mvfderiv (𝓡 2) ((↑) : S2 → E3) (meridianPt α β h)
      (mgradient (𝓡 2) (fun q : S2 ↦ inner ℝ sphereAxis (q : E3)) (meridianPt α β h)) = _
  rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, map_smul, mvfderiv_coe_meridianUnitTan,
    coe_meridianPt, show inner ℝ sphereAxis (α • sphereAxis + β • sphereEq) = α by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_sphereAxis_self, inner_sphereAxis_sphereEq]; ring,
    show sphereAxis - α • (α • sphereAxis + β • sphereEq) =
      (1 - α ^ 2) • sphereAxis - (α * β) • sphereEq by module,
    show (1 - α ^ 2 : ℝ) = β ^ 2 by linarith]; module

private lemma meridian_step_sq (α β c : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    ((α + c * β) / Real.sqrt (1 + c ^ 2)) ^ 2 +
      ((β - c * α) / Real.sqrt (1 + c ^ 2)) ^ 2 = 1 := by
  have hr2 : 0 < 1 + c ^ 2 := by positivity
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hr2.le, div_eq_one_iff_eq hr2.ne']
  linear_combination (1 + c ^ 2) * h

private lemma sphereRadialRetr_meridianPt (α β c : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    sphereRadialRetr E3 (meridianPt α β h) (c • meridianUnitTan α β h) =
      meridianPt ((α + c * β) / Real.sqrt (1 + c ^ 2))
        ((β - c * α) / Real.sqrt (1 + c ^ 2)) (meridian_step_sq α β c h) := by
  have := finrank_E3; ext1; rw [coe_sphereRadialRetr, map_smul, mvfderiv_coe_meridianUnitTan]
  have hnorm : ‖(meridianPt α β h : E3) + c • (β • sphereAxis - α • sphereEq)‖ =
      Real.sqrt (1 + c ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_eq_of_mem_sphere, one_pow,
      real_inner_smul_right, ← mvfderiv_coe_meridianUnitTan α β h,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, ← TauCeti.norm_tangentSpace_sphere, norm_meridianUnitTan,
      one_pow, mul_one]
  rw [hnorm, coe_meridianPt, coe_meridianPt]; simp only [div_eq_inv_mul]; module

private lemma linearIsometryEquiv_symm_mgradient_meridianPt
    {α β α' β' : ℝ} (h : α ^ 2 + β ^ 2 = 1) (h' : α' ^ 2 + β' ^ 2 = 1)
    {η : have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
      TangentSpace (𝓡 2) (meridianPt α β h)}
    (hq : have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
      sphereRadialRetr E3 (meridianPt α β h) η = meridianPt α' β' h') :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    ((isIsometricVectorTransport_sphereSchild E3 2).linearIsometryEquiv
      (meridianPt α β h) η).symm
      (mgradient (𝓡 2) sphereHeight (sphereRadialRetr E3 (meridianPt α β h) η)) =
    β' • meridianUnitTan α β h := by
  have := finrank_E3; let hT := isIsometricVectorTransport_sphereSchild E3 2
  apply (hT.linearIsometryEquiv (meridianPt α β h) η).injective
  rw [(hT.linearIsometryEquiv (meridianPt α β h) η).apply_symm_apply, hT.linearIsometryEquiv_apply,
    map_smul]
  apply injective_mvfderiv_subtypeVal_sphere (sphereRadialRetr E3 (meridianPt α β h) η)
  rw [map_smul, mvfderiv_coe_sphereSchildTrans, mvfderiv_coe_meridianUnitTan]
  have hpq_pos := inner_sphereRadialRetr_pos (meridianPt α β h) η
  rw [hq, coe_meridianPt, coe_meridianPt] at hpq_pos
  rw [hq, mgradient_meridianPt α' β' h', map_smul, mvfderiv_coe_meridianUnitTan,
    coe_meridianPt, coe_meridianPt]
  have hin1 : inner ℝ (α • sphereAxis + β • sphereEq) (α' • sphereAxis + β' • sphereEq) =
      α * α' + β * β' := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sphereAxis_self, inner_sphereEq_self, inner_sphereAxis_sphereEq,
      inner_sphereEq_sphereAxis]; ring
  have hin2 : inner ℝ (α' • sphereAxis + β' • sphereEq) (β • sphereAxis - α • sphereEq) =
      α' * β - β' * α := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_sphereAxis_self, inner_sphereEq_self, inner_sphereAxis_sphereEq,
      inner_sphereEq_sphereAxis]; ring
  rw [hin1, hin2]; rw [hin1] at hpq_pos
  set d : ℝ := 1 + (α * α' + β * β'); have hd_ne : d ≠ 0 := by linarith
  have hcA : β - (α' * β - β' * α) / d * (α + α') = β' := by
    field_simp [hd_ne]; dsimp only [d]; linear_combination -β * h' + β' * h
  have hcE : -α - (α' * β - β' * α) / d * (β + β') = -α' := by
    field_simp [hd_ne]; dsimp only [d]; linear_combination α * h' - α' * h
  rw [show (β • sphereAxis - α • sphereEq) - ((α' * β - β' * α) / d) •
      ((α • sphereAxis + β • sphereEq) + (α' • sphereAxis + β' • sphereEq)) =
      (β - (α' * β - β' * α) / d * (α + α')) • sphereAxis +
        (-α - (α' * β - β' * α) / d * (β + β')) • sphereEq by module, hcA, hcE]; module

/-! #### Curved Sphere REG / IRGDr Witness -/

/-- Constant stepsizes `t_k = 1 / 8` for the sphere `REG`/`IRGDr` witness. -/
def sphereREG_t (_ : ℕ) : ℝ := 1 / 8

/-- Constant look-ahead radii `ρ_k = 1 / 16` for the sphere `REG`/`IRGDr` witness. -/
def sphereREG_ρ (_ : ℕ) : ℝ := 1 / 16

/-- Exact `REG` iterate sequence on `S2` starting from `equatorPt`. -/
def sphereREG_x : ℕ → S2
  | 0 => equatorPt
  | k + 1 =>
    have := finrank_E3
    let p := sphereREG_x k; let η := -(1 / 16 : ℝ) • mgradient (𝓡 2) sphereHeight p
    let g := ((isIsometricVectorTransport_sphereSchild E3 2).linearIsometryEquiv
      p η).symm (mgradient (𝓡 2) sphereHeight (sphereRadialRetr E3 p η))
    sphereRadialRetr E3 p (-(1 / 8 : ℝ) • g)

private def sphereREG_ab : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let α := (sphereREG_ab k).1; let β := (sphereREG_ab k).2
    let βAdv := (β - (-(β / 16)) * α) / Real.sqrt (1 + (-(β / 16)) ^ 2)
    let cStep := -(βAdv / 8); let rStep := Real.sqrt (1 + cStep ^ 2)
    ((α + cStep * β) / rStep, (β - cStep * α) / rStep)

private lemma sphereREG_ab_sq (j : ℕ) : (sphereREG_ab j).1 ^ 2 + (sphereREG_ab j).2 ^ 2 = 1 := by
  induction j with
  | zero => simp [sphereREG_ab]
  | succ j ih => dsimp only [sphereREG_ab]; exact meridian_step_sq _ _ _ ih

private lemma sphereREG_ab_inv (k : ℕ) :
    (sphereREG_ab k).1 ≤ 0 ∧ 0 < (sphereREG_ab k).2 ∧
      sphereREG_x k = meridianPt (sphereREG_ab k).1 (sphereREG_ab k).2 (sphereREG_ab_sq k) := by
  induction k with
  | zero =>
    refine ⟨by simp [sphereREG_ab], by simp [sphereREG_ab], ?_⟩
    ext1; simp [sphereREG_x, equatorPt, sphereREG_ab, coe_meridianPt]
  | succ k ih =>
    obtain ⟨hα_le, hβ_pos, hx_eq⟩ := ih; have hsq_k := sphereREG_ab_sq k
    set α := (sphereREG_ab k).1; set β := (sphereREG_ab k).2
    have hα_ge : -1 < α := by nlinarith [sq_pos_of_pos hβ_pos]
    let cAdv := -(β / 16); let rAdv := Real.sqrt (1 + cAdv ^ 2); let βAdv := (β - cAdv * α) / rAdv
    have hrAdv_ge1 := one_le_sqrt_one_add_sq cAdv
    have hβAdv_pos : 0 < βAdv := div_pos
      (by rw [show β - cAdv * α = β * (1 + α / 16) by dsimp only [cAdv]; ring]
          exact mul_pos hβ_pos (by linarith)) (zero_lt_one.trans_le hrAdv_ge1)
    let cStep := -(βAdv / 8); let rStep := Real.sqrt (1 + cStep ^ 2)
    have hrStep_pos : 0 < rStep := Real.sqrt_pos.2 (by positivity)
    have hcStep : cStep ≤ 0 := by dsimp only [cStep]; linarith
    have hα1_le : (α + cStep * β) / rStep ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hβ_pos.le]) hrStep_pos.le
    have hβ1_pos : 0 < (β - cStep * α) / rStep := by
      have h1 : βAdv ≤ β := by
        dsimp only [βAdv, cAdv]; rw [div_le_iff₀ (zero_lt_one.trans_le hrAdv_ge1)]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ_pos.le hα_le]
      have h3 : -(β / 8) < βAdv * α / 8 := by nlinarith [mul_le_mul_of_nonpos_right h1 hα_le]
      exact div_pos (by dsimp only [cStep]; linarith) hrStep_pos
    refine ⟨hα1_le, hβ1_pos, ?_⟩
    have := finrank_E3; dsimp only [sphereREG_x]; rw [hx_eq, mgradient_meridianPt α β hsq_k,
      show -(1 / 16 : ℝ) • (β • meridianUnitTan α β hsq_k) = cAdv • meridianUnitTan α β hsq_k
        by rw [smul_smul]; congr 1; dsimp only [cAdv]; ring,
      linearIsometryEquiv_symm_mgradient_meridianPt hsq_k (meridian_step_sq α β cAdv hsq_k)
        (sphereRadialRetr_meridianPt α β cAdv hsq_k), smul_smul,
      show (-(1 / 8 : ℝ) * βAdv) • meridianUnitTan α β hsq_k = cStep • meridianUnitTan α β hsq_k
        by congr 1; dsimp only [cStep]; ring, sphereRadialRetr_meridianPt]; rfl

/-- `sphereHeight` at `sphereREG_x k` strictly exceeds the minimum `sphereHeight southPole`
for every `k`. -/
theorem sphereHeight_southPole_lt_sphereREG (k : ℕ) :
    sphereHeight southPole < sphereHeight (sphereREG_x k) := by
  obtain ⟨-, hβ, hx⟩ := sphereREG_ab_inv k; have hsq := sphereREG_ab_sq k
  rw [sphereHeight_southPole, hx, sphereHeight_meridianPt]; nlinarith [sq_pos_of_pos hβ]

/-- `sphereREG_x` is a genuine `IsREGSeq` trajectory on `S2`. -/
theorem isREGSeq_sphereREG :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    IsREGSeq (𝓡 2) sphereHeight (sphereRadialRetr E3)
      (isIsometricVectorTransport_sphereSchild E3 2)
      sphereREG_x sphereREG_t sphereREG_ρ := by
  have := finrank_E3; rw [isREGSeq_iff]
  exact ⟨fun _ ↦ by dsimp only [sphereREG_ρ]; norm_num,
    fun _ ↦ by dsimp only [sphereREG_t]; norm_num, fun _ ↦ rfl⟩

/-- `sphereHeight (sphereREG_x k)` is strictly decreasing for all `k`. -/
theorem sphereHeight_sphereREG_strictAnti : StrictAnti (fun k ↦ sphereHeight (sphereREG_x k)) := by
  have := finrank_E3; refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hirgdr := isREGSeq_sphereREG.isIRGDrSeq hasRetractionLipschitzGrad_sphereHeight
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun _ ↦ by dsimp only [sphereREG_ρ]; norm_num)
  have hdesc := (hasRetractionDescent_iff (I := 𝓡 2) (f := sphereHeight)
    (R := sphereRadialRetr E3) (L := 4)).1 hasRetractionDescent_sphereHeight
  obtain ⟨-, hβ, hx⟩ := sphereREG_ab_inv k
  have hgrad_pos : 0 < ‖mgradient (𝓡 2) sphereHeight (sphereREG_x k)‖ := by
    rw [hx, mgradient_meridianPt _ _ (sphereREG_ab_sq k), norm_smul, Real.norm_of_nonneg hβ.le,
      norm_meridianUnitTan, mul_one]; exact hβ
  let p := sphereREG_x k; let η := -(1 / 16 : ℝ) • mgradient (𝓡 2) sphereHeight p
  let g := ((isIsometricVectorTransport_sphereSchild E3 2).linearIsometryEquiv
    p η).symm (mgradient (𝓡 2) sphereHeight (sphereRadialRetr E3 p η))
  have hstep_le := hdesc.2 p (-(1 / 8 : ℝ) • g)
  have hinner_ge : (3 / 4 : ℝ) * ‖mgradient (𝓡 2) sphereHeight p‖ ^ 2 ≤
      inner ℝ (mgradient (𝓡 2) sphereHeight p) g := by
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (mgradient (𝓡 2) sphereHeight p)
      (g - mgradient (𝓡 2) sphereHeight p))
    have hmul := mul_le_mul_of_nonneg_left (hirgdr.error_le k)
      (norm_nonneg (mgradient (𝓡 2) sphereHeight p))
    change ‖mgradient (𝓡 2) sphereHeight p‖ * ‖g - mgradient (𝓡 2) sphereHeight p‖ ≤
      ‖mgradient (𝓡 2) sphereHeight p‖ * ((1 / 4 : ℝ) * ‖mgradient (𝓡 2) sphereHeight p‖) at hmul
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hcs; linarith
  have hgsq : ‖g‖ ^ 2 ≤ ((1 + 1 / 4 : ℝ) * ‖mgradient (𝓡 2) sphereHeight p‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (irgdr_norm_bounds hirgdr k).2 2
  rw [inner_smul_right, norm_smul, Real.norm_eq_abs] at hstep_le
  change sphereHeight (sphereREG_x (k + 1)) ≤ sphereHeight p +
      (-(1 / 8 : ℝ)) * inner ℝ (mgradient (𝓡 2) sphereHeight p) g +
      4 / 2 * (|-(1 / 8 : ℝ)| * ‖g‖) ^ 2 at hstep_le
  rw [show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num] at hstep_le
  nlinarith [sq_pos_of_pos hgrad_pos]

private lemma sphereREG_ht_ub : ∀ᶠ k in atTop,
    sphereREG_t k ≤ (2 - 2 * (1 / 4 : ℝ) - 1 / 2) / (4 * (1 + 1 / 4 : ℝ) ^ 2) :=
  Eventually.of_forall fun _ ↦ by dsimp only [sphereREG_t]; norm_num

private lemma sphereREG_hρ_le (k : ℕ) : sphereREG_ρ k ≤ (1 / 4 : ℝ) / 4 := by
  dsimp only [sphereREG_ρ]; norm_num

private lemma sphereREG_ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ sphereREG_t k :=
  ⟨1 / 8, by norm_num, Eventually.of_forall fun _ ↦ by dsimp only [sphereREG_t]; norm_num⟩

/-- `southPole` is a cluster point of `sphereREG_x`. -/
theorem mapClusterPt_southPole_sphereREG : MapClusterPt southPole atTop sphereREG_x := by
  have := finrank_E3; have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨xbar, -, hxbar⟩ := isCompact_univ.exists_clusterPt (f := Filter.map sphereREG_x atTop)
    (by simp)
  have hconv := reg_convergence_of_bddBelow contMDiff_sphereHeight
    hasRetractionDescent_sphereHeight (isIsometricVectorTransport_sphereSchild E3 2)
    hasRetractionLipschitzGrad_sphereHeight (hasRetractionDistBound_sphereRadial E3 2)
    isREGSeq_sphereREG ⟨by norm_num, by norm_num⟩ (by norm_num) sphereREG_hρ_le
    (sphereHeight_bddBelow _) (not_summable_const_seq (c := 1 / 8) (by norm_num)) sphereREG_ht_ub
  have hle0 : sphereHeight xbar ≤ 0 :=
    le_of_tendsto (hconv.2.1 xbar hxbar).2 (Eventually.of_forall fun k ↦ by
      obtain ⟨hα, -, hx⟩ := sphereREG_ab_inv k; rw [hx, sphereHeight_meridianPt]; exact hα)
  rwa [← eq_southPole_of_mgradient_zero_of_height_le_zero (hconv.1 xbar hxbar) hle0]

/-- Whole-sequence convergence of `sphereREG_x` to `southPole`. -/
theorem tendsto_sphereREG_x : Tendsto sphereREG_x atTop (𝓝 southPole) := by
  have := finrank_E3
  exact reg_convergence_kl contMDiff_sphereHeight hasRetractionDescent_sphereHeight
    (isIsometricVectorTransport_sphereSchild E3 2)
    hasRetractionLipschitzGrad_sphereHeight (hasRetractionDistBound_sphereRadial E3 2)
    isREGSeq_sphereREG ⟨by norm_num, by norm_num⟩ (by norm_num) sphereREG_hρ_le
    sphereREG_ht_ub sphereREG_ht_lb mapClusterPt_southPole_sphereREG hasRKLAt_sphereHeight_southPole

/-- Joint curved-sphere witness invoking all `IRGDr` and `REG` headline theorems on
`sphereREG_x`. -/
theorem sphereREG_witness :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    (∀ k, (3 / 4 : ℝ) * ‖mgradient (𝓡 2) sphereHeight (sphereREG_x k)‖ ≤
        ‖((isIsometricVectorTransport_sphereSchild E3 2).linearIsometryEquiv
          (sphereREG_x k)
          (-sphereREG_ρ k • mgradient (𝓡 2) sphereHeight (sphereREG_x k))).symm
          (mgradient (𝓡 2) sphereHeight (sphereRadialRetr E3 (sphereREG_x k)
            (-sphereREG_ρ k • mgradient (𝓡 2) sphereHeight (sphereREG_x k))))‖) ∧
    (∃ N : ℕ, ∀ k ≥ N,
      sphereHeight (sphereREG_x (k + 1)) ≤
        sphereHeight (sphereREG_x k) -
          (1 / 4 : ℝ) * sphereREG_t k * ‖mgradient (𝓡 2) sphereHeight (sphereREG_x k)‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖mgradient (𝓡 2) sphereHeight (sphereREG_x k)‖) atTop (𝓝 0) ∧
    Tendsto sphereREG_x atTop (𝓝 southPole) ∧
    (∃ C_r > (0 : ℝ), ∃ Q ∈ Ico (0 : ℝ) 1,
      ∀ k : ℕ, dist (sphereREG_x k) southPole < C_r * Q ^ k) := by
  have := finrank_E3; let hT := isIsometricVectorTransport_sphereSchild E3 2
  let hdist := hasRetractionDistBound_sphereRadial E3 2
  let hf := contMDiff_sphereHeight; let hdesc := hasRetractionDescent_sphereHeight
  let hlip := hasRetractionLipschitzGrad_sphereHeight; let hreg := isREGSeq_sphereREG
  have hν : (1 / 4 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  let hirgdr := hreg.isIRGDrSeq hlip hν.1 sphereREG_hρ_le
  have ht_div : ¬ Summable sphereREG_t := not_summable_const_seq (c := 1 / 8) (by norm_num)
  have hbdd := sphereHeight_bddBelow sphereREG_x; have hcl := mapClusterPt_southPole_sphereREG
  have hnb := irgdr_norm_bounds hirgdr; have hdes := irgdr_descent hdesc hirgdr hν sphereREG_ht_ub
  have _ := irgdr_convergence hf hdesc hdist hirgdr hν hδ ht_div sphereREG_ht_ub
  have _ := irgdr_convergence_of_bddBelow hf hdesc hdist hirgdr hν hδ hbdd ht_div sphereREG_ht_ub
  have _ := irgdr_kl_convergence hf hdesc hT hlip hdist hirgdr hν hδ sphereREG_ht_ub
    sphereREG_ht_lb hcl hasRKLAt_sphereHeight_southPole
  have _ := irgdr_kl_rates hf hdesc hT hlip hdist hirgdr hν hδ sphereREG_ht_ub
    sphereREG_ht_lb one_pos ⟨by norm_num, by norm_num⟩ hcl hasRKLAt_sphereHeight_southPole
  have _ := reg_convergence hf hdesc hT hlip hdist hreg hν hδ sphereREG_hρ_le ht_div
    sphereREG_ht_ub
  have hreg2 := reg_convergence_of_bddBelow hf hdesc hT hlip hdist hreg hν hδ sphereREG_hρ_le
    hbdd ht_div sphereREG_ht_ub
  have hreg_kl := reg_convergence_kl hf hdesc hT hlip hdist hreg hν hδ sphereREG_hρ_le
    sphereREG_ht_ub sphereREG_ht_lb hcl hasRKLAt_sphereHeight_southPole
  have hreg_rates := reg_convergence_kl_rates hf hdesc hT hlip hdist hreg hν hδ sphereREG_hρ_le
    sphereREG_ht_ub sphereREG_ht_lb one_pos ⟨by norm_num, by norm_num⟩ hcl
    hasRKLAt_sphereHeight_southPole
  refine ⟨fun k ↦ ?_, ?_, hreg2.2.2, hreg_kl, ?_⟩
  · convert (hnb k).1 using 2; norm_num
  · obtain ⟨N, hN⟩ := hdes
    exact ⟨N, fun k hk ↦ by have hk' := hN k hk; norm_num at hk' ⊢; exact hk'⟩
  · rcases hreg_rates with ⟨k₁, hk₁, -⟩ | ⟨-, hlin, -, -⟩
    · have hlt := sphereHeight_southPole_lt_sphereREG (k₁ + 1)
      rw [hk₁ (k₁ + 1) (Nat.lt_succ_self k₁)] at hlt; exact absurd hlt (lt_irrefl _)
    exact hlin ⟨le_rfl, by norm_num⟩

/-! #### Curved Sphere RSAM / IRGD Witness -/

/-- Diminishing stepsizes `t_k = 1 / (k + 10)` for the sphere `RSAM`/`IRGD` witness. -/
def sphereRSAM_t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 10)

/-- Perturbation radii `ρ_k = 1 / (k + 10)³` for the sphere `RSAM`/`IRGD` witness. -/
def sphereRSAM_ρ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 10) ^ 3

/-- Exact `RSAM` iterate sequence on `S2` starting from `equatorPt`. -/
def sphereRSAM_x : ℕ → S2
  | 0 => equatorPt
  | k + 1 =>
    have := finrank_E3
    let p := sphereRSAM_x k; let η := sphereRSAM_ρ k • rsamDir (mgradient (𝓡 2) sphereHeight p)
    let g := ((isIsometricVectorTransport_sphereSchild E3 2).linearIsometryEquiv
      p η).symm (mgradient (𝓡 2) sphereHeight (sphereRadialRetr E3 p η))
    sphereRadialRetr E3 p (-sphereRSAM_t k • g)

private def sphereRSAM_ab : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let α := (sphereRSAM_ab k).1; let β := (sphereRSAM_ab k).2; let cAdv := sphereRSAM_ρ k
    let βAdv := (β - cAdv * α) / Real.sqrt (1 + cAdv ^ 2)
    let cStep := -(sphereRSAM_t k * βAdv); let rStep := Real.sqrt (1 + cStep ^ 2)
    ((α + cStep * β) / rStep, (β - cStep * α) / rStep)

private lemma sphereRSAM_ab_sq (j : ℕ) : (sphereRSAM_ab j).1 ^ 2 + (sphereRSAM_ab j).2 ^ 2 = 1 := by
  induction j with
  | zero => simp [sphereRSAM_ab]
  | succ j ih => dsimp only [sphereRSAM_ab]; exact meridian_step_sq _ _ _ ih

private lemma sphereRSAM_ab_inv (k : ℕ) :
    (sphereRSAM_ab k).1 ≤ 0 ∧
      (9 / ((k : ℝ) + 9)) * (1 / 2 + 3 / ((k : ℝ) + 9)) ≤ (sphereRSAM_ab k).2 ∧
      sphereRSAM_x k = meridianPt (sphereRSAM_ab k).1 (sphereRSAM_ab k).2 (sphereRSAM_ab_sq k) := by
  induction k with
  | zero =>
    refine ⟨by simp [sphereRSAM_ab], by simp [sphereRSAM_ab]; norm_num, ?_⟩
    ext1; simp [sphereRSAM_x, equatorPt, sphereRSAM_ab, coe_meridianPt]
  | succ k ih =>
    obtain ⟨hα_le, hβ_lo, hx_eq⟩ := ih; have hsq_k := sphereRSAM_ab_sq k
    set α := (sphereRSAM_ab k).1; set β := (sphereRSAM_ab k).2
    have hβ_pos : 0 < β :=
      (show (0 : ℝ) < (9 / ((k : ℝ) + 9)) * (1 / 2 + 3 / ((k : ℝ) + 9)) by positivity).trans_le
        hβ_lo
    have hα_ge : -1 ≤ α := by nlinarith [sq_nonneg β]
    let cAdv := sphereRSAM_ρ k; let rAdv := Real.sqrt (1 + cAdv ^ 2)
    let αAdv := (α + cAdv * β) / rAdv; let βAdv := (β - cAdv * α) / rAdv
    have hcAdv_pos : 0 < cAdv := by dsimp only [cAdv, sphereRSAM_ρ]; positivity
    have hrAdv_ge1 := one_le_sqrt_one_add_sq cAdv
    have hβAdv_pos : 0 < βAdv := div_pos
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hcAdv_pos.le hα_le])
      (zero_lt_one.trans_le hrAdv_ge1)
    have hβAdv_le1 : βAdv ≤ 1 := (sq_le_sq₀ hβAdv_pos.le zero_le_one).1
      (by nlinarith [meridian_step_sq α β cAdv hsq_k, sq_nonneg αAdv])
    have hβAdv_le_sum : βAdv ≤ β + cAdv :=
      (div_le_div₀ (by positivity) (by nlinarith : β - cAdv * α ≤ β + cAdv)
        zero_lt_one hrAdv_ge1).trans_eq (div_one _)
    let t_k := sphereRSAM_t k; let cStep := -(t_k * βAdv); let rStep := Real.sqrt (1 + cStep ^ 2)
    have ht_pos : 0 < t_k := by dsimp only [t_k, sphereRSAM_t]; positivity
    have hrStep_pos : 0 < rStep := Real.sqrt_pos.2 (by positivity)
    have hcStep : cStep ≤ 0 := by dsimp only [cStep]; nlinarith
    have hα1_le : (α + cStep * β) / rStep ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hβ_pos.le]) hrStep_pos.le
    have hβ1_lo : (9 / ((k : ℝ) + 1 + 9)) * (1 / 2 + 3 / ((k : ℝ) + 1 + 9)) ≤
        (β - cStep * α) / rStep := by
      have hn9 : (0 : ℝ) < (k : ℝ) + 9 := by positivity
      have hn10 : (0 : ℝ) < (k : ℝ) + 10 := by positivity
      have hrStep_ub : rStep ≤ 1 + 1 / (2 * ((k : ℝ) + 10) ^ 2) := by
        have hcsq : cStep ^ 2 ≤ 1 / ((k : ℝ) + 10) ^ 2 := by
          dsimp only [cStep, t_k, sphereRSAM_t]
          have : (1 / ((k : ℝ) + 10)) ^ 2 = 1 / ((k : ℝ) + 10) ^ 2 := by field_simp
          nlinarith [sq_nonneg (1 / ((k : ℝ) + 10)), (by nlinarith : βAdv ^ 2 ≤ 1)]
        have hsq : 1 + cStep ^ 2 ≤ (1 + 1 / (2 * ((k : ℝ) + 10) ^ 2)) ^ 2 := by
          rw [show (1 + 1 / (2 * ((k : ℝ) + 10) ^ 2)) ^ 2 =
              1 + 1 / ((k : ℝ) + 10) ^ 2 + 1 / (4 * ((k : ℝ) + 10) ^ 4) by
            field_simp [hn10.ne']; ring]
          linarith [show (0 : ℝ) ≤ 1 / (4 * ((k : ℝ) + 10) ^ 4) by positivity]
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
          (by rw [Real.sq_sqrt (by positivity)]; exact hsq)
      have hnum_ge : (1 - t_k) * β - t_k * cAdv ≤ β - cStep * α := by
        have h1' : -(β + cAdv) ≤ βAdv * α := by
          nlinarith [mul_le_mul_of_nonpos_right hβAdv_le_sum hα_le, add_pos hβ_pos hcAdv_pos]
        have h1 := mul_le_mul_of_nonneg_left h1' ht_pos.le
        dsimp only [cStep]; linarith
      let L_next := (9 / ((k : ℝ) + 1 + 9)) * (1 / 2 + 3 / ((k : ℝ) + 1 + 9))
      have halg : rStep * L_next ≤ (1 - t_k) * β - t_k * cAdv := by
        have h1 := mul_le_mul_of_nonneg_right hrStep_ub
          (by dsimp only [L_next]; positivity : 0 ≤ L_next)
        have h1t_nn : 0 ≤ 1 - t_k := by
          dsimp only [t_k, sphereRSAM_t]; rw [sub_nonneg, div_le_one hn10]; linarith
        have h2 := mul_le_mul_of_nonneg_left hβ_lo h1t_nn
        have hsurplus : 0 ≤ (1 - t_k) * ((9 / ((k : ℝ) + 9)) * (1 / 2 + 3 / ((k : ℝ) + 9))) -
            t_k * cAdv - (1 + 1 / (2 * ((k : ℝ) + 10) ^ 2)) * L_next := by
          dsimp only [L_next, t_k, cAdv, sphereRSAM_t, sphereRSAM_ρ]; let n : ℝ := (k : ℝ) + 9
          rw [show (1 - 1 / ((k : ℝ) + 10)) *
                ((9 / ((k : ℝ) + 9)) * (1 / 2 + 3 / ((k : ℝ) + 9))) -
              1 / ((k : ℝ) + 10) * (1 / ((k : ℝ) + 10) ^ 3) -
              (1 + 1 / (2 * ((k : ℝ) + 10) ^ 2)) *
                ((9 / ((k : ℝ) + 1 + 9)) * (1 / 2 + 3 / ((k : ℝ) + 1 + 9))) =
              (99 * n ^ 2 + 149 * n + 108) / (4 * ((k : ℝ) + 9) * ((k : ℝ) + 10) ^ 4) by
            dsimp only [n]; field_simp [hn9.ne', hn10.ne']; ring]
          exact div_nonneg (by have : 0 ≤ n := hn9.le; positivity) (by positivity)
        linarith
      change L_next ≤ (β - cStep * α) / rStep; rw [le_div_iff₀ hrStep_pos]; linarith
    refine ⟨hα1_le, by push_cast; exact hβ1_lo, ?_⟩
    have := finrank_E3; dsimp only [sphereRSAM_x]; rw [hx_eq, mgradient_meridianPt α β hsq_k]
    have hnorm_g : ‖β • meridianUnitTan α β hsq_k‖ = β := by
      rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, norm_meridianUnitTan, mul_one]
    rw [show rsamDir (β • meridianUnitTan α β hsq_k) = meridianUnitTan α β hsq_k by
        rw [rsamDir_def, hnorm_g, smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul],
      linearIsometryEquiv_symm_mgradient_meridianPt hsq_k (meridian_step_sq α β cAdv hsq_k)
        (sphereRadialRetr_meridianPt α β cAdv hsq_k), smul_smul,
      show (-t_k * βAdv) • meridianUnitTan α β hsq_k = cStep • meridianUnitTan α β hsq_k by
        congr 1; dsimp only [cStep]; ring, sphereRadialRetr_meridianPt]; rfl

private lemma sphereRSAM_ab_pos (k : ℕ) : 0 < (sphereRSAM_ab k).2 :=
  (show (0 : ℝ) < (9 / ((k : ℝ) + 9)) * (1 / 2 + 3 / ((k : ℝ) + 9)) by positivity).trans_le
    (sphereRSAM_ab_inv k).2.1

/-- `sphereHeight` at `sphereRSAM_x k` strictly exceeds `sphereHeight southPole` for all `k`. -/
theorem sphereHeight_southPole_lt_sphereRSAM (k : ℕ) :
    sphereHeight southPole < sphereHeight (sphereRSAM_x k) := by
  have hx := (sphereRSAM_ab_inv k).2.2; have hsq := sphereRSAM_ab_sq k
  rw [sphereHeight_southPole, hx, sphereHeight_meridianPt]
  nlinarith [sq_pos_of_pos (sphereRSAM_ab_pos k)]

/-- `sphereHeight (sphereRSAM_x k)` is strictly decreasing for all `k`. -/
theorem sphereHeight_sphereRSAM_strictAnti :
    StrictAnti (fun k ↦ sphereHeight (sphereRSAM_x k)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  obtain ⟨hα_le, hβ_lo, hx⟩ := sphereRSAM_ab_inv k; obtain ⟨-, -, hx1⟩ := sphereRSAM_ab_inv (k + 1)
  have hsq := sphereRSAM_ab_sq k; rw [hx, sphereHeight_meridianPt, hx1, sphereHeight_meridianPt]
  dsimp only [sphereRSAM_ab]; set α := (sphereRSAM_ab k).1; set β := (sphereRSAM_ab k).2
  set cAdv := sphereRSAM_ρ k; set rAdv := Real.sqrt (1 + cAdv ^ 2)
  set βAdv := (β - cAdv * α) / rAdv; set t_k := sphereRSAM_t k
  set cStep := -(t_k * βAdv); set rStep := Real.sqrt (1 + cStep ^ 2)
  have hβ_pos : 0 < β := sphereRSAM_ab_pos k
  have hcAdv_pos : 0 < cAdv := by dsimp only [cAdv, sphereRSAM_ρ]; positivity
  have ht_pos : 0 < t_k := by dsimp only [t_k, sphereRSAM_t]; positivity
  have hrAdv_ge1 := one_le_sqrt_one_add_sq cAdv
  have hβAdv_pos : 0 < βAdv := div_pos
    (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hcAdv_pos.le hα_le])
    (zero_lt_one.trans_le hrAdv_ge1)
  have hrStep_ge1 := one_le_sqrt_one_add_sq cStep
  have hrStep_pos : 0 < rStep := zero_lt_one.trans_le hrStep_ge1
  have hrStep_diff : rStep - 1 ≤ cStep ^ 2 / 2 := by
    have h1 : rStep ^ 2 - 1 = cStep ^ 2 := by
      dsimp only [rStep]; rw [Real.sq_sqrt (by positivity)]; ring
    rw [show rStep - 1 = cStep ^ 2 / (rStep + 1) by
        field_simp [(by linarith : rStep + 1 ≠ 0)]; linarith, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two (by linarith)) (sq_nonneg _)
  have hcAdv_le_β : cAdv ≤ β := by
    have hk9 : (0 : ℝ) < (k : ℝ) + 9 := by positivity
    have hk10 : (10 : ℝ) ≤ (k : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : (100 : ℝ) ≤ ((k : ℝ) + 10) ^ 2 := by nlinarith
    have hk3 : (1000 : ℝ) ≤ ((k : ℝ) + 10) ^ 3 := by nlinarith
    have h2 : 1 / ((k : ℝ) + 10) ^ 3 ≤ (9 / 2) / ((k : ℝ) + 9) := by
      rw [div_le_div_iff₀ (by positivity) hk9]; nlinarith
    dsimp only [cAdv, sphereRSAM_ρ]
    linarith [show (9 / 2) / ((k : ℝ) + 9) = (9 / ((k : ℝ) + 9)) * (1 / 2) by ring,
      (by positivity : 0 ≤ (9 / ((k : ℝ) + 9)) * (3 / ((k : ℝ) + 9)))]
  have hα_ge : -1 ≤ α := by nlinarith [sq_nonneg β]
  have hβAdv_le : βAdv ≤ 2 * β :=
    ((div_le_div₀ (by positivity) (by nlinarith : β - cAdv * α ≤ β + cAdv)
      zero_lt_one hrAdv_ge1).trans_eq (div_one _)).trans (by linarith)
  have ht_le : t_k ≤ 1 / 10 := by
    dsimp only [t_k, sphereRSAM_t]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod : t_k * βAdv / 2 < β := by
    calc t_k * βAdv / 2 ≤ (1 / 10) * (2 * β) / 2 := by nlinarith
      _ = β / 10 := by ring
      _ < β := by linarith
  have h1 : α * (1 - rStep) ≤ cStep ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : -α ≤ 1) (sub_nonneg.2 hrStep_ge1)]
  have h2 : cStep ^ 2 / 2 < -(cStep * β) := by
    have hmul := mul_lt_mul_of_pos_left hprod (mul_pos ht_pos hβAdv_pos)
    calc cStep ^ 2 / 2 = (t_k * βAdv) * (t_k * βAdv / 2) := by dsimp only [cStep]; ring
      _ < (t_k * βAdv) * β := hmul
      _ = -(cStep * β) := by dsimp only [cStep]; ring
  exact (div_lt_iff₀ hrStep_pos).2 (by linarith)

/-- `sphereRSAM_x` is a genuine `IsRSAMSeq` trajectory on `S2`. -/
theorem isRSAMSeq_sphereRSAM :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    IsRSAMSeq (𝓡 2) sphereHeight (sphereRadialRetr E3)
      (isIsometricVectorTransport_sphereSchild E3 2)
      sphereRSAM_x sphereRSAM_t sphereRSAM_ρ := by
  have := finrank_E3; rw [isRSAMSeq_iff]
  exact ⟨fun k ↦ by dsimp only [sphereRSAM_ρ]; positivity,
    fun k ↦ by dsimp only [sphereRSAM_t]; positivity, fun _ ↦ rfl⟩

private lemma sphereRSAM_ht_tend : Tendsto sphereRSAM_t atTop (𝓝 0) :=
  (tendsto_inv_add_zero 10 (by omega)).congr fun k ↦ by dsimp only [sphereRSAM_t]; push_cast; rfl

private lemma sphereRSAM_hρ_tend : Tendsto sphereRSAM_ρ atTop (𝓝 0) :=
  (tendsto_inv_add_pow_three_zero 10 (by omega)).congr fun k ↦ by
    dsimp only [sphereRSAM_ρ]; push_cast; rfl

private lemma sphereRSAM_hρ_bdd : IsBoundedUnder (· ≤ ·) atTop sphereRSAM_ρ :=
  let ⟨b, hb⟩ := isBoundedUnder_inv_add_pow_three 10 (by omega)
  ⟨b, eventually_map.2 ((eventually_map.1 hb).mono fun _ hk ↦ by
    dsimp only [sphereRSAM_ρ] at hk ⊢; push_cast at hk; exact hk)⟩

private lemma sphereRSAM_htρ_sum : Summable (fun k ↦ sphereRSAM_t k * sphereRSAM_ρ k) :=
  (summable_inv_add_pow_four 10 (by omega)).congr fun k ↦ by
    dsimp only [sphereRSAM_t, sphereRSAM_ρ]; push_cast; field_simp

private lemma sphereRSAM_hρ_lim : Filter.limsup sphereRSAM_ρ atTop < 2 / (4 : ℝ) := by
  rw [sphereRSAM_hρ_tend.limsup_eq]; norm_num

private lemma sphereRSAM_hdesing :
    Summable (fun k ↦ sphereRSAM_t k *
      (deriv (fun r : ℝ ↦ (1 / (1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ))
        (tailSum (fun i ↦ sphereRSAM_t i * (4 * sphereRSAM_ρ i)) k))⁻¹) := by
  dsimp only [sphereRSAM_t, sphereRSAM_ρ]
  exact summable_desing_half_of_const_div (by norm_num) 9 (by omega) (by norm_num)

/-- `southPole` is a cluster point of `sphereRSAM_x`. -/
theorem mapClusterPt_southPole_sphereRSAM : MapClusterPt southPole atTop sphereRSAM_x := by
  have := finrank_E3; have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨xbar, -, hxbar⟩ := isCompact_univ.exists_clusterPt (f := Filter.map sphereRSAM_x atTop)
    (by simp)
  have hconv := rsam_convergence contMDiff_sphereHeight hasRetractionDescent_sphereHeight
    (sphereHeight_bddBelow _) (isIsometricVectorTransport_sphereSchild E3 2)
    hasRetractionLipschitzGrad_sphereHeight isRSAMSeq_sphereRSAM (not_summable_inv_add 10)
    sphereRSAM_ht_tend sphereRSAM_htρ_sum sphereRSAM_hρ_bdd sphereRSAM_hρ_lim
  have hle0 : sphereHeight xbar ≤ 0 :=
    le_of_tendsto (hconv.2 xbar hxbar) (Eventually.of_forall fun k ↦ by
      obtain ⟨hα, -, hx⟩ := sphereRSAM_ab_inv k; rw [hx, sphereHeight_meridianPt]; exact hα)
  rwa [← eq_southPole_of_mgradient_zero_of_height_le_zero (hconv.1.2 xbar hxbar) hle0]

/-- Whole-sequence convergence of `sphereRSAM_x` to `southPole`. -/
theorem tendsto_sphereRSAM_x : Tendsto sphereRSAM_x atTop (𝓝 southPole) := by
  have := finrank_E3
  exact rsam_convergence_iterates contMDiff_sphereHeight hasRetractionDescent_sphereHeight
    (sphereHeight_bddBelow _) (isIsometricVectorTransport_sphereSchild E3 2)
    hasRetractionLipschitzGrad_sphereHeight (hasRetractionDistBound_sphereRadial E3 2)
    isRSAMSeq_sphereRSAM (not_summable_inv_add 10) sphereRSAM_ht_tend sphereRSAM_htρ_sum
    sphereRSAM_hρ_bdd sphereRSAM_hρ_lim mapClusterPt_southPole_sphereRSAM
    hasRKLAt_sphereHeight_southPole hqa_half sphereRSAM_hdesing
    (Eventually.of_forall sphereHeight_southPole_lt_sphereRSAM)

/-- Joint curved-sphere witness invoking all `IRGD` and `RSAM` headline theorems on
`sphereRSAM_x`. -/
theorem sphereRSAM_witness :
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := finrank_E3
    (∃ c₁ > (0 : ℝ), ∃ c₂ ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
      sphereHeight (sphereRSAM_x (k + 1)) ≤
        sphereHeight (sphereRSAM_x k) -
          c₁ * sphereRSAM_t k * ‖mgradient (𝓡 2) sphereHeight (sphereRSAM_x k)‖ ^ 2 +
          c₂ * sphereRSAM_t k * (4 * sphereRSAM_ρ k)) ∧
    Tendsto (fun k ↦ ‖mgradient (𝓡 2) sphereHeight (sphereRSAM_x k)‖) atTop (𝓝 0) ∧
    mgradient (𝓡 2) sphereHeight southPole = 0 ∧
    Tendsto (fun k ↦ sphereHeight (sphereRSAM_x k)) atTop (𝓝 (sphereHeight southPole)) ∧
    Tendsto sphereRSAM_x atTop (𝓝 southPole) := by
  have := finrank_E3; let hT := isIsometricVectorTransport_sphereSchild E3 2
  let hdist := hasRetractionDistBound_sphereRadial E3 2
  let hf := contMDiff_sphereHeight; let hdesc := hasRetractionDescent_sphereHeight
  let hlip := hasRetractionLipschitzGrad_sphereHeight
  let hrsam := isRSAMSeq_sphereRSAM; let hirgd := hrsam.isIRGDSeq hlip
  have hbdd := sphereHeight_bddBelow sphereRSAM_x; have ht_div := not_summable_inv_add 10
  have ht_tend := sphereRSAM_ht_tend; have hρ_bdd := sphereRSAM_hρ_bdd
  have hρ_lim := sphereRSAM_hρ_lim; have htρ_sum := sphereRSAM_htρ_sum
  have hcl := mapClusterPt_southPole_sphereRSAM
  have htε_sum : Summable (fun k ↦ sphereRSAM_t k * (4 * sphereRSAM_ρ k)) :=
    (htρ_sum.mul_left 4).congr fun k ↦ by ring
  have hε_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ 4 * sphereRSAM_ρ k) :=
    let ⟨b, hb⟩ := hρ_bdd
    ⟨4 * b, eventually_map.2
      ((eventually_map.1 hb).mono fun _ hk ↦ by dsimp only at hk ⊢; linarith)⟩
  have hε_lim : Filter.limsup (fun k ↦ 4 * sphereRSAM_ρ k) atTop < 2 := by
    rw [(by simpa only [mul_zero] using sphereRSAM_hρ_tend.const_mul 4 :
      Tendsto (fun k ↦ 4 * sphereRSAM_ρ k) atTop (𝓝 0)).limsup_eq]; norm_num
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hdesc_k⟩ := irgd_descent_lemma hdesc hirgd ht_tend hε_bdd hε_lim
  have hconv_irgd := irgd_convergence hf hdesc hbdd hT hlip hirgd ht_div ht_tend
    htε_sum hε_bdd hε_lim
  have hconv_rsam := rsam_convergence hf hdesc hbdd hT hlip hrsam ht_div ht_tend
    htρ_sum hρ_bdd hρ_lim
  have hgt : ∀ᶠ k in atTop, sphereHeight southPole < sphereHeight (sphereRSAM_x k) :=
    Eventually.of_forall sphereHeight_southPole_lt_sphereRSAM
  have hmin : ∀ y : S2, sphereHeight southPole ≤ sphereHeight y := fun y ↦ by
    rw [sphereHeight_southPole]; exact sphereHeight_ge_neg_one y
  have hit_irgd := irgd_convergence_iterates hf hdesc hbdd hT hlip hdist hirgd ht_div ht_tend
    htε_sum hε_bdd hε_lim hcl hasRKLAt_sphereHeight_southPole hqa_half sphereRSAM_hdesing hgt
  have _ := irgd_convergence_iterates_globalMin hf hdesc hbdd hT hlip hdist hirgd
    ht_div ht_tend htε_sum hε_bdd hε_lim hcl hasRKLAt_sphereHeight_southPole hqa_half
    sphereRSAM_hdesing hmin
  have _ := rsam_convergence_iterates hf hdesc hbdd hT hlip hdist hrsam ht_div ht_tend htρ_sum
    hρ_bdd hρ_lim hcl hasRKLAt_sphereHeight_southPole hqa_half sphereRSAM_hdesing hgt
  have _ := rsam_convergence_iterates_globalMin hf hdesc hbdd hT hlip hdist hrsam
    ht_div ht_tend htρ_sum hρ_bdd hρ_lim hcl hasRKLAt_sphereHeight_southPole hqa_half
    sphereRSAM_hdesing hmin
  refine ⟨⟨c₁, hc₁, c₂, hc₂, K, fun k hk ↦ ?_⟩, hconv_rsam.1.1,
    hconv_irgd.1.2 southPole hcl, hconv_rsam.2 southPole hcl, hit_irgd⟩
  have hk_step := hdesc_k k hk; rwa [← hirgd.step_eq k] at hk_step

end SphereWitness

end Papers.arxiv_2409_11181
end
