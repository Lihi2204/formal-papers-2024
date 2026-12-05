module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.Stationarity
public import Papers.arxiv_2409_01413.TwoStageBernoulliSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Degenerate Stochastic Instantiation of PIHT Convergence

This module constructs a concrete, non-degenerate, genuinely stochastic `K = 1` subspace-clipped
PIHT instance on `EuclideanSpace ℝ (Fin 2)` over the canonical two-stage Bernoulli probability
space `(ℕ → Bool, twoStageCoinMeasure p p, twoStageFiltration)` using only standard Lean axioms.

## Main result

- `Papers.arxiv_2409_01413.stochastic_piht_joint_instantiation`: exhibits a smooth bounded
  objective `f`, a probability parameter `p ∈ [driftThreshold, 1)`, and an adapted stochastic
  `1`-sparse PIHT trajectory starting at a non-stationary nonzero point with `‖X 0 ω‖₀ = 1`
  that jointly satisfies `IsAdaptedSubspacePIHT`, `HasBoundedSmoothTrajectory`,
  `HasProbabilisticFirstOrderAccuracy`, `HasProbabilisticSubspaceAccuracy`, and the almost-sure
  conclusions of Theorem 3 (`\label{thm:4.11_equivalent}`, `Summable (fun k ↦ (Δ k ω) ^ 2)`),
  repaired Theorem 4 Part 1 (`\eqref{eq:limconv}`,
  `‖subspaceProj (I k ω) (gradient f (X k ω))‖ → 0`), and Theorem 4 Part 2 (every cluster point
  is feasible, Basic Feasible, and `LBar`-stationary for some `LBar > 0`).
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal Papers.arxiv_2409_01413

/-! ### 1. Smooth bounded non-degenerate objective on `ℝ²` -/

section Objective

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma vec2_ofLp_zero (a b : ℝ) : (vec2 a b).ofLp 0 = a := rfl
private lemma vec2_ofLp_one (a b : ℝ) : (vec2 a b).ofLp 1 = b := rfl

private lemma inner_vec2 (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪vec2 a b, v⟫_ℝ = a * v.ofLp 0 + b * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2_ofLp_zero, vec2_ofLp_one, mul_comm]

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [vec2_ofLp_zero, vec2_ofLp_one, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_sum_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def instObj (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos (u.ofLp 0)) + (1 / 4 : ℝ) * (1 - Real.cos (u.ofLp 1))

private lemma hasGradientAt_instObj (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt instObj
      (vec2 ((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) ((1 / 4 : ℝ) * Real.sin (x.ofLp 1))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hproj1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hcos0 := (Real.hasDerivAt_cos (x.ofLp 0)).comp_hasFDerivAt x hproj0
  have hcos1 := (Real.hasDerivAt_cos (x.ofLp 1)).comp_hasFDerivAt x hproj1
  have h0 : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (1 - Real.cos (u.ofLp 0)))
      (((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    have h := ((hasFDerivAt_const (1 : ℝ) x).sub hcos0).const_mul (1 / 2 : ℝ)
    have hderiv :
        (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
          (-Real.sin (x.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) =
        ((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
      ext v
      simp
      ring
    rwa [hderiv] at h
  have h1 : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (1 - Real.cos (u.ofLp 1)))
      (((1 / 4 : ℝ) * Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
    have h := ((hasFDerivAt_const (1 : ℝ) x).sub hcos1).const_mul (1 / 4 : ℝ)
    have hderiv :
        (1 / 4 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
          (-Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) =
        ((1 / 4 : ℝ) * Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
      ext v
      simp
      ring
    rwa [hderiv] at h
  have hsum : HasFDerivAt instObj
      (((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((1 / 4 : ℝ) * Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    h0.add h1
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
          (vec2 ((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) ((1 / 4 : ℝ) * Real.sin (x.ofLp 1))) =
        ((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          ((1 / 4 : ℝ) * Real.sin (x.ofLp 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext v
    simp [inner_vec2]
  rwa [hdual]

private lemma gradient_instObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient instObj x =
      vec2 ((1 / 2 : ℝ) * Real.sin (x.ofLp 0)) ((1 / 4 : ℝ) * Real.sin (x.ofLp 1)) :=
  (hasGradientAt_instObj x).gradient

private lemma scalar_one_sub_cos_taylor_aux (a b s : ℝ) (hs : |s| ≤ 1) :
    s * ((1 - Real.cos b) - (1 - Real.cos a) - Real.sin a * (b - a)) ≤
      (1 / 2 : ℝ) * (b - a) ^ 2 := by
  let φ : ℝ → ℝ :=
    fun t ↦ s * ((1 - Real.cos t) - (1 - Real.cos a) - Real.sin a * (t - a)) -
      (1 / 2 : ℝ) * (t - a) ^ 2
  have hsin : ∀ t : ℝ, |s * (Real.sin t - Real.sin a)| ≤ |t - a| := fun t ↦ by
    have hl := Real.lipschitzWith_sin.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hl
    rw [abs_mul]
    calc |s| * |Real.sin t - Real.sin a|
        ≤ 1 * |Real.sin t - Real.sin a| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ |t - a| := by linarith
  have hd : ∀ t : ℝ, HasDerivAt φ (s * (Real.sin t - Real.sin a) - (t - a)) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cos t).const_sub 1).sub_const (1 - Real.cos a)
    have h2 := ((hasDerivAt_id' t).sub_const a).const_mul (Real.sin a)
    have h3 := (((hasDerivAt_id' t).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    have h4 := ((h1.fun_sub h2).const_mul s).fun_sub h3
    convert h4 using 1
    ring
  have hCont : Continuous φ := by continuity
  have hφa : φ a = 0 := by simp [φ]
  suffices φ b ≤ φ a by dsimp [φ] at this; linarith
  rcases le_total a b with hab | hba
  · refine antitoneOn_of_deriv_nonpos (convex_Ici a) hCont.continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      le_rfl hab hab
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have hst := (abs_le.mp (hsin t)).2
    rw [abs_of_pos (sub_pos.mpr ht)] at hst
    linarith
  · refine monotoneOn_of_deriv_nonneg (convex_Iic a) hCont.continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      hba le_rfl hba
    rw [interior_Iic] at ht
    rw [(hd t).deriv]
    have hst := (abs_le.mp (hsin t)).1
    rw [abs_of_neg (sub_neg.mpr ht)] at hst
    linarith

private lemma scalar_one_sub_cos_taylor (a b : ℝ) :
    |(1 - Real.cos b) - (1 - Real.cos a) - Real.sin a * (b - a)| ≤
      (1 / 2 : ℝ) * (b - a) ^ 2 := by
  rw [abs_le]
  exact ⟨by linarith [scalar_one_sub_cos_taylor_aux a b (-1) (by norm_num)],
    by linarith [scalar_one_sub_cos_taylor_aux a b 1 (by norm_num)]⟩

private lemma instObj_taylor_bound (x y : EuclideanSpace ℝ (Fin 2)) :
    |instObj y - instObj x - ⟪gradient instObj x, y - x⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [gradient_instObj, inner_vec2]
  have hsplit :
      instObj y - instObj x -
          ((1 / 2 : ℝ) * Real.sin (x.ofLp 0) * (y - x).ofLp 0 +
            (1 / 4 : ℝ) * Real.sin (x.ofLp 1) * (y - x).ofLp 1) =
        (1 / 2 : ℝ) * ((1 - Real.cos (y.ofLp 0)) - (1 - Real.cos (x.ofLp 0)) -
            Real.sin (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0)) +
          (1 / 4 : ℝ) * ((1 - Real.cos (y.ofLp 1)) - (1 - Real.cos (x.ofLp 1)) -
            Real.sin (x.ofLp 1) * (y.ofLp 1 - x.ofLp 1)) := by
    simp only [instObj, PiLp.sub_apply]
    ring
  rw [hsplit]
  have h0 := scalar_one_sub_cos_taylor (x.ofLp 0) (y.ofLp 0)
  have h1 := scalar_one_sub_cos_taylor (x.ofLp 1) (y.ofLp 1)
  have hnorm : ‖y - x‖ ^ 2 = (y.ofLp 0 - x.ofLp 0) ^ 2 + (y.ofLp 1 - x.ofLp 1) ^ 2 := by
    simpa [PiLp.sub_apply] using norm_sq_eq_sum_two (y - x)
  calc
    |(1 / 2 : ℝ) * ((1 - Real.cos (y.ofLp 0)) - (1 - Real.cos (x.ofLp 0)) -
          Real.sin (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0)) +
        (1 / 4 : ℝ) * ((1 - Real.cos (y.ofLp 1)) - (1 - Real.cos (x.ofLp 1)) -
          Real.sin (x.ofLp 1) * (y.ofLp 1 - x.ofLp 1))|
      ≤ |(1 / 2 : ℝ) * ((1 - Real.cos (y.ofLp 0)) - (1 - Real.cos (x.ofLp 0)) -
            Real.sin (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0))| +
          |(1 / 4 : ℝ) * ((1 - Real.cos (y.ofLp 1)) - (1 - Real.cos (x.ofLp 1)) -
            Real.sin (x.ofLp 1) * (y.ofLp 1 - x.ofLp 1))| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |(1 - Real.cos (y.ofLp 0)) - (1 - Real.cos (x.ofLp 0)) -
            Real.sin (x.ofLp 0) * (y.ofLp 0 - x.ofLp 0)| +
          (1 / 4 : ℝ) * |(1 - Real.cos (y.ofLp 1)) - (1 - Real.cos (x.ofLp 1)) -
            Real.sin (x.ofLp 1) * (y.ofLp 1 - x.ofLp 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (y.ofLp 0 - x.ofLp 0) ^ 2) +
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (y.ofLp 1 - x.ofLp 1) ^ 2) := by
          nlinarith
    _ ≤ (1 / 4 : ℝ) * ((y.ofLp 0 - x.ofLp 0) ^ 2 + (y.ofLp 1 - x.ofLp 1) ^ 2) := by
          nlinarith [sq_nonneg (y.ofLp 1 - x.ofLp 1)]
    _ = (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by rw [hnorm]

private lemma norm_grad_instObj_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient instObj y - gradient instObj x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ := by
  have hdiff : gradient instObj y - gradient instObj x =
      vec2 ((1 / 2 : ℝ) * (Real.sin (y.ofLp 0) - Real.sin (x.ofLp 0)))
        ((1 / 4 : ℝ) * (Real.sin (y.ofLp 1) - Real.sin (x.ofLp 1))) := by
    ext i
    fin_cases i <;> simp [gradient_instObj, vec2_ofLp_zero, vec2_ofLp_one] <;> ring
  have hl0 : |Real.sin (y.ofLp 0) - Real.sin (x.ofLp 0)| ≤ |y.ofLp 0 - x.ofLp 0| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (y.ofLp 0) (x.ofLp 0)
  have hl1 : |Real.sin (y.ofLp 1) - Real.sin (x.ofLp 1)| ≤ |y.ofLp 1 - x.ofLp 1| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (y.ofLp 1) (x.ofLp 1)
  have hsq0 : (Real.sin (y.ofLp 0) - Real.sin (x.ofLp 0)) ^ 2 ≤ (y.ofLp 0 - x.ofLp 0) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hl0
  have hsq1 : (Real.sin (y.ofLp 1) - Real.sin (x.ofLp 1)) ^ 2 ≤ (y.ofLp 1 - x.ofLp 1) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hl1
  have hnorm : ‖y - x‖ ^ 2 = (y.ofLp 0 - x.ofLp 0) ^ 2 + (y.ofLp 1 - x.ofLp 1) ^ 2 := by
    simpa [PiLp.sub_apply] using norm_sq_eq_sum_two (y - x)
  have hsq : ‖gradient instObj y - gradient instObj x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y - x‖) ^ 2 := by
    have hrhs : ((1 / 2 : ℝ) * ‖y - x‖) ^ 2 = (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by ring
    rw [hdiff, norm_sq_vec2, hrhs, hnorm]
    nlinarith [sq_nonneg (y.ofLp 1 - x.ofLp 1)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma isFirstOrderAccurate_instObj_grad (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsFirstOrderAccurate (1 / 2 : ℝ) 1 δ instObj x (gradient instObj x) := by
  rw [isFirstOrderAccurate_iff]
  intro y hy
  refine ⟨by linarith [norm_grad_instObj_sub_le x y], ?_⟩
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ * (2 * δ) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  linarith [instObj_taylor_bound x y]

private lemma hasBoundedSmoothTrajectory_instObj {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) :
    HasBoundedSmoothTrajectory 1 instObj X 1 := by
  rw [hasBoundedSmoothTrajectory_def]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (1 - Real.cos (u.ofLp 0))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))
    have hc1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) * (1 - Real.cos (u.ofLp 1))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    exact hc0.add hc1
  · have hgrad : gradient instObj =
        fun u ↦ vec2 ((1 / 2 : ℝ) * Real.sin (u.ofLp 0)) ((1 / 4 : ℝ) * Real.sin (u.ofLp 1)) := by
      ext u i
      fin_cases i <;> simp [gradient_instObj, vec2_ofLp_zero, vec2_ofLp_one]
    rw [hgrad]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul (Real.continuous_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    · exact continuous_const.mul (Real.continuous_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  · refine ⟨3 / 2, fun x _ ↦ ?_⟩
    have hc0 := Real.abs_cos_le_one (x.ofLp 0)
    have hc1 := Real.abs_cos_le_one (x.ofLp 1)
    rw [abs_le] at hc0 hc1 ⊢
    dsimp only [instObj]
    constructor <;> linarith
  · intro y _
    rw [gradient_instObj]
    exact hasGradientAt_instObj y
  · have hLip : LipschitzWith (1 : ℝ≥0) instObj := by
      refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      have hl0 : |Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)| ≤ |y.ofLp 0 - x.ofLp 0| := by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
          Real.lipschitzWith_cos.dist_le_mul (y.ofLp 0) (x.ofLp 0)
      have hl1 : |Real.cos (y.ofLp 1) - Real.cos (x.ofLp 1)| ≤ |y.ofLp 1 - x.ofLp 1| := by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
          Real.lipschitzWith_cos.dist_le_mul (y.ofLp 1) (x.ofLp 1)
      have h0 : |y.ofLp 0 - x.ofLp 0| ≤ dist y x := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
      have h1 : |y.ofLp 1 - x.ofLp 1| ≤ dist y x := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1
      have hdiff : instObj y - instObj x =
          -((1 / 2 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0))) +
            -((1 / 4 : ℝ) * (Real.cos (y.ofLp 1) - Real.cos (x.ofLp 1))) := by
        dsimp only [instObj]
        ring
      rw [hdiff]
      calc |-((1 / 2 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0))) +
              -((1 / 4 : ℝ) * (Real.cos (y.ofLp 1) - Real.cos (x.ofLp 1)))|
          ≤ |-((1 / 2 : ℝ) * (Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)))| +
              |-((1 / 4 : ℝ) * (Real.cos (y.ofLp 1) - Real.cos (x.ofLp 1)))| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |Real.cos (y.ofLp 0) - Real.cos (x.ofLp 0)| +
              (1 / 4 : ℝ) * |Real.cos (y.ofLp 1) - Real.cos (x.ofLp 1)| := by
            rw [abs_neg, abs_neg, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
        _ ≤ (1 / 2 : ℝ) * dist y x + (1 / 4 : ℝ) * dist y x := by linarith
        _ ≤ dist y x := by linarith [dist_nonneg (x := y) (y := x)]
    simpa [Real.toNNReal_one] using hLip.lipschitzOnWith (s := iterateNeighborhood X 1)
  · have hLipG : LipschitzWith (1 : ℝ≥0) (gradient instObj) := by
      refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      linarith [norm_grad_instObj_sub_le x y, norm_nonneg (y - x)]
    simpa [Real.toNNReal_one] using hLipG.lipschitzOnWith (s := iterateNeighborhood X 1)

private noncomputable def instX0 : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 2) 0

private lemma instX0_ne_zero : instX0 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  norm_num [instX0, vec2_ofLp_zero] at h0

private lemma inactiveSet_instX0 : inactiveSet instX0 = {0} := by
  ext i
  fin_cases i <;> simp [mem_inactiveSet_iff, instX0, vec2_ofLp_zero, vec2_ofLp_one]

private lemma instX0_l0Norm : instX0.l0Norm = 1 := by
  rw [← card_inactiveSet_eq_l0Norm, inactiveSet_instX0]
  simp

private lemma instX0_mem_sparseSet : instX0 ∈ sparseSet 2 1 := by
  rw [mem_sparseSet_iff, instX0_l0Norm]

private lemma norm_subspaceProj_grad_instX0_pos :
    0 < ‖subspaceProj {0} (gradient instObj instX0)‖ := by
  have hproj : subspaceProj {0} (gradient instObj instX0) =
      vec2 ((1 / 2 : ℝ) * Real.sin (1 / 2)) 0 := by
    ext i
    fin_cases i <;>
      simp [subspaceProj_apply, gradient_instObj, instX0, vec2_ofLp_zero, vec2_ofLp_one]
  rw [hproj]
  have hsin : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsq :
      ‖vec2 ((1 / 2 : ℝ) * Real.sin (1 / 2)) 0‖ ^ 2 = ((1 / 2 : ℝ) * Real.sin (1 / 2)) ^ 2 := by
    rw [norm_sq_vec2]; ring
  have hne : ‖vec2 ((1 / 2 : ℝ) * Real.sin (1 / 2)) 0‖ ≠ 0 := by
    intro h0
    rw [h0] at hsq
    nlinarith
  exact lt_of_le_of_ne (norm_nonneg _) hne.symm

end Objective

/-! ### 2. Genuinely stochastic adapted PIHT process on `ℕ → Bool` -/

section StochasticProcess

private def instI (_k : ℕ) (_ω : ℕ → Bool) : Finset (Fin 2) := {0}

private noncomputable def instGradAt (k : ℕ) (ω : ℕ → Bool)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ω (2 * k) = true then gradient instObj x else vec2 10 0

private noncomputable def instF0At (k : ℕ) (ω : ℕ → Bool)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ω (2 * k + 1) = true then instObj x else instObj x + 10

private noncomputable def instFsAt (_k : ℕ) (_ω : ℕ → Bool)
    (xHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  instObj xHat

private noncomputable def instAccAt (d : ℝ) (S : Finset (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2)) (f0 fs : ℝ) : Bool :=
  @decide (IsAcceptedLiteral (3 / 4) 1 d S g f0 fs) (Classical.propDecidable _)

private lemma instAccAt_eq_true_iff (d : ℝ) (S : Finset (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2)) (f0 fs : ℝ) :
    instAccAt d S g f0 fs = true ↔ IsAcceptedLiteral (3 / 4) 1 d S g f0 fs :=
  @decide_eq_true_iff (IsAcceptedLiteral (3 / 4) 1 d S g f0 fs) (Classical.propDecidable _)

private noncomputable def instStep (k : ℕ) (ω : ℕ → Bool)
    (st : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  let g := instGradAt k ω st.1
  let xHat := subspaceClippedTrialPoint (1 / 2) st.2 {0} st.1 g
  let f0 := instF0At k ω st.1
  let fs := instFsAt k ω xHat
  let acc := instAccAt st.2 {0} g f0 fs
  (nextIterate st.1 xHat acc, nextRadius 2 1 st.2 acc)

private noncomputable def instState :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0, _ => (instX0, 1 / 2)
  | k + 1, ω => instStep k ω (instState k ω)

private noncomputable def instX (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  (instState k ω).1

private noncomputable def instDelta (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  (instState k ω).2

private noncomputable def instG (k : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  instGradAt k ω (instX k ω)

private noncomputable def instF0 (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  instF0At k ω (instX k ω)

private noncomputable def instFs (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  instFsAt k ω (subspaceClippedTrialPoint (1 / 2) (instDelta k ω) (instI k ω)
    (instX k ω) (instG k ω))

private noncomputable def instAcc (k : ℕ) (ω : ℕ → Bool) : Bool :=
  instAccAt (instDelta k ω) (instI k ω) (instG k ω) (instF0 k ω) (instFs k ω)

private lemma instX_succ (k : ℕ) (ω : ℕ → Bool) :
    instX (k + 1) ω = nextIterate (instX k ω)
      (subspaceClippedTrialPoint (1 / 2) (instDelta k ω) (instI k ω) (instX k ω) (instG k ω))
      (instAcc k ω) := rfl

private lemma instDelta_succ (k : ℕ) (ω : ℕ → Bool) :
    instDelta (k + 1) ω = nextRadius 2 1 (instDelta k ω) (instAcc k ω) := rfl

private lemma instState_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) :
    instState k ω₁ = instState k ω₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun j hj ↦ h j (by omega)
    have h2k : ω₁ (2 * k) = ω₂ (2 * k) := h (2 * k) (by omega)
    have h2k1 : ω₁ (2 * k + 1) = ω₂ (2 * k + 1) := h (2 * k + 1) (by omega)
    dsimp only [instState, instStep]
    rw [hk]
    have hg : instGradAt k ω₁ (instState k ω₂).1 = instGradAt k ω₂ (instState k ω₂).1 := by
      simp only [instGradAt, h2k]
    have hf0 : instF0At k ω₁ (instState k ω₂).1 = instF0At k ω₂ (instState k ω₂).1 := by
      simp only [instF0At, h2k1]
    simp only [hg, hf0, instFsAt]

private lemma instX_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) : instX k ω₁ = instX k ω₂ :=
  congrArg Prod.fst (instState_dependsOnLt k ω₁ ω₂ h)

private lemma instDelta_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k, ω₁ j = ω₂ j) : instDelta k ω₁ = instDelta k ω₂ :=
  congrArg Prod.snd (instState_dependsOnLt k ω₁ ω₂ h)

private lemma instI_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (_h : ∀ j < 2 * k, ω₁ j = ω₂ j) : instI k ω₁ = instI k ω₂ := rfl

private lemma instG_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * k + 1, ω₁ j = ω₂ j) : instG k ω₁ = instG k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [instG, instGradAt, instX_dependsOnLt k ω₁ ω₂ hk, h (2 * k) (by omega)]

private lemma instF0_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * (k + 1), ω₁ j = ω₂ j) : instF0 k ω₁ = instF0 k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [instF0, instF0At, instX_dependsOnLt k ω₁ ω₂ hk, h (2 * k + 1) (by omega)]

private lemma instFs_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * (k + 1), ω₁ j = ω₂ j) : instFs k ω₁ = instFs k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  have hk1 : ∀ j < 2 * k + 1, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [instFs, instFsAt, instI, instDelta_dependsOnLt k ω₁ ω₂ hk,
    instX_dependsOnLt k ω₁ ω₂ hk, instG_dependsOnLt k ω₁ ω₂ hk1]

private lemma instAcc_dependsOnLt (k : ℕ) (ω₁ ω₂ : ℕ → Bool)
    (h : ∀ j < 2 * (k + 1), ω₁ j = ω₂ j) : instAcc k ω₁ = instAcc k ω₂ := by
  have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  have hk1 : ∀ j < 2 * k + 1, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
  simp only [instAcc, instI, instDelta_dependsOnLt k ω₁ ω₂ hk,
    instG_dependsOnLt k ω₁ ω₂ hk1, instF0_dependsOnLt k ω₁ ω₂ h, instFs_dependsOnLt k ω₁ ω₂ h]

private lemma instX_ofLp_one_and_delta (k : ℕ) (ω : ℕ → Bool) :
    (instX k ω).ofLp 1 = 0 ∧ 0 < instDelta k ω ∧ instDelta k ω ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_⟩ <;> norm_num [instDelta, instState]
  | succ k ih =>
    rcases ih with ⟨hx1, hdpos, hdle⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [instX_succ]
      cases hacc : instAcc k ω
      · simp [nextIterate_false, hx1]
      · simp [nextIterate_true, subspaceClippedTrialPoint_apply, instI]
    · rw [instDelta_succ]
      exact nextRadius_pos (by norm_num : (1 : ℝ) < 2) hdpos hdle _
    · rw [instDelta_succ]
      exact nextRadius_le_max (by norm_num : (1 : ℝ) < 2) hdpos hdle _

private lemma inactiveSet_instX_subset (k : ℕ) (ω : ℕ → Bool) :
    inactiveSet (instX k ω) ⊆ instI k ω := by
  intro i hi
  rw [mem_inactiveSet_iff] at hi
  fin_cases i
  · simp [instI]
  · exact absurd (instX_ofLp_one_and_delta k ω).1 hi

private lemma isAdaptedSubspacePIHT_inst :
    IsAdaptedSubspacePIHT 1 twoStageFiltration instX instG instDelta instF0 instFs instI instAcc
      (1 / 2) 2 1 (3 / 4) 1 := by
  rw [isAdaptedSubspacePIHT_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [twoStageFiltration_start_apply]
    exact stronglyMeasurable_of_dependsOnLt (instX_dependsOnLt k)
  · intro k; rw [twoStageFiltration_mid_apply]
    exact stronglyMeasurable_of_dependsOnLt (instG_dependsOnLt k)
  · intro k; rw [twoStageFiltration_start_apply]
    exact stronglyMeasurable_of_dependsOnLt (instDelta_dependsOnLt k)
  · intro k; rw [twoStageFiltration_start_apply]
    exact measurable_of_dependsOnLt (instI_dependsOnLt k)
  · intro k; rw [twoStageFiltration_start_apply]
    exact stronglyMeasurable_of_dependsOnLt (instF0_dependsOnLt k)
  · intro k; rw [twoStageFiltration_start_apply]
    exact stronglyMeasurable_of_dependsOnLt (instFs_dependsOnLt k)
  · intro k; rw [twoStageFiltration_start_apply]
    exact measurable_of_dependsOnLt (instAcc_dependsOnLt k)
  · intro _; exact instX0_mem_sparseSet
  · intro k ω; simp [instI]
  · exact inactiveSet_instX_subset
  · intro k ω; exact (instX_ofLp_one_and_delta k ω).2
  · intro k ω; exact instAccAt_eq_true_iff _ _ _ _ _
  · exact fun k ω ↦ instX_succ k ω
  · exact fun k ω ↦ instDelta_succ k ω

private lemma hasProbabilisticFirstOrderAccuracy_inst (p : unitInterval) :
    HasProbabilisticFirstOrderAccuracy (twoStageCoinMeasure p p) twoStageFiltration
      instObj instX instG instDelta instI instF0 instFs (1 / 2) p p 0 (1 / 2) 1 := by
  rw [hasProbabilisticFirstOrderAccuracy_def]
  intro k
  let A : Set (ℕ → Bool) :=
    {ω | IsFirstOrderAccurate (1 / 2) 1 (instDelta k ω) instObj (instX k ω) (instG k ω)}
  let B : Set (ℕ → Bool) :=
    {ω | IsFuncEstimateAccurate 0 (instDelta k ω) instObj (instX k ω)
      (subspaceClippedTrialPoint (1 / 2) (instDelta k ω) (instI k ω) (instX k ω) (instG k ω))
      (instF0 k ω) (instFs k ω)}
  have hAm : @MeasurableSet _ (twoStageFiltration.mid k) A := by
    rw [twoStageFiltration_mid_apply]
    refine measurableSet_of_dependsOnLt (m := 2 * k + 1) fun ω₁ ω₂ h ↦ ?_
    have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    simp only [A, Set.mem_ofPred_eq, instDelta_dependsOnLt k ω₁ ω₂ hk,
      instX_dependsOnLt k ω₁ ω₂ hk, instG_dependsOnLt k ω₁ ω₂ h]
  have hBm : @MeasurableSet _ (twoStageFiltration.start (k + 1)) B := by
    rw [twoStageFiltration_start_apply]
    refine measurableSet_of_dependsOnLt (m := 2 * (k + 1)) fun ω₁ ω₂ h ↦ ?_
    have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    have hk1 : ∀ j < 2 * k + 1, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    simp only [B, Set.mem_ofPred_eq, instDelta_dependsOnLt k ω₁ ω₂ hk,
      instI_dependsOnLt k ω₁ ω₂ hk, instX_dependsOnLt k ω₁ ω₂ hk,
      instG_dependsOnLt k ω₁ ω₂ hk1, instF0_dependsOnLt k ω₁ ω₂ h,
      instFs_dependsOnLt k ω₁ ω₂ h]
  have hAsub : {ω | ω (2 * k) = true} ⊆ A := by
    intro ω hω
    change ω (2 * k) = true at hω
    change IsFirstOrderAccurate (1 / 2) 1 (instDelta k ω) instObj (instX k ω) (instG k ω)
    have hG : instG k ω = gradient instObj (instX k ω) := by
      simp [instG, instGradAt, hω]
    rw [hG]
    exact isFirstOrderAccurate_instObj_grad (instDelta k ω) (instX k ω)
  have hBsub : {ω | ω (2 * k + 1) = true} ⊆ B := by
    intro ω hω
    change ω (2 * k + 1) = true at hω
    change IsFuncEstimateAccurate 0 (instDelta k ω) instObj (instX k ω) _
      (instF0 k ω) (instFs k ω)
    rw [isFuncEstimateAccurate_iff]
    simp [instF0, instF0At, instFs, instFsAt, hω]
  exact ⟨hAm, hBm,
    condExp_indicator_ge_of_coin_even_subset p p k hAm hAsub,
    condExp_indicator_ge_of_coin_odd_subset p p k hBm hBsub⟩

private lemma hasProbabilisticSubspaceAccuracy_inst (p : unitInterval) :
    HasProbabilisticSubspaceAccuracy (twoStageCoinMeasure p p) twoStageFiltration
      instObj instX instG instDelta instI instF0 instFs (1 / 2) p p 0 (1 / 2) 1 := by
  have hFO := hasProbabilisticFirstOrderAccuracy_inst p
  rw [hasProbabilisticFirstOrderAccuracy_def] at hFO
  rw [hasProbabilisticSubspaceAccuracy_def]
  intro k
  rcases hFO k with ⟨hAm, hBm, hEven, hOdd⟩
  let A : Set (ℕ → Bool) :=
    {ω | IsFirstOrderAccurate (1 / 2) 1 (instDelta k ω) instObj (instX k ω) (instG k ω)}
  let As : Set (ℕ → Bool) :=
    {ω | IsSubspaceFirstOrderAccurate (1 / 2) 1 (instDelta k ω) (instI k ω) instObj
      (instX k ω) (instG k ω)}
  have hAsm : @MeasurableSet _ (twoStageFiltration.mid k) As := by
    rw [twoStageFiltration_mid_apply]
    refine measurableSet_of_dependsOnLt (m := 2 * k + 1) fun ω₁ ω₂ h ↦ ?_
    have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    simp only [As, Set.mem_ofPred_eq, instDelta_dependsOnLt k ω₁ ω₂ hk,
      instI_dependsOnLt k ω₁ ω₂ hk, instX_dependsOnLt k ω₁ ω₂ hk,
      instG_dependsOnLt k ω₁ ω₂ h]
  have hAm_pi : MeasurableSet A := by
    rw [twoStageFiltration_mid_apply] at hAm
    exact prefixSigma_le _ A hAm
  have hAsm_pi : MeasurableSet As := by
    rw [twoStageFiltration_mid_apply] at hAsm
    exact prefixSigma_le _ As hAsm
  have hsub : A ⊆ As := fun ω hω ↦
    isSubspaceFirstOrderAccurate_of_isFirstOrderAccurate
      (instX_ofLp_one_and_delta k ω).2.1.le hω
  have hcond : (twoStageCoinMeasure p p)[A.indicator fun _ ↦ (1 : ℝ) |
      (twoStageFiltration.start k : MeasurableSpace (ℕ → Bool))] ≤ᵐ[twoStageCoinMeasure p p]
      (twoStageCoinMeasure p p)[As.indicator fun _ ↦ (1 : ℝ) |
      (twoStageFiltration.start k : MeasurableSpace (ℕ → Bool))] :=
    condExp_mono (Integrable.indicator (integrable_const 1) hAm_pi)
      (Integrable.indicator (integrable_const 1) hAsm_pi)
      (Eventually.of_forall (Set.indicator_le_indicator_of_subset hsub fun _ ↦ zero_le_one))
  exact ⟨hAsm, hBm, hEven.trans hcond, hOdd⟩

end StochasticProcess

/-! ### 3. Joint instantiation of Theorems 3 and 4 -/

section MainInstantiation

/-- Joint non-degenerate stochastic instantiation of subspace-clipped PIHT convergence on
`EuclideanSpace ℝ (Fin 2)` with `K = 1` over the canonical two-stage Bernoulli space
`(ℕ → Bool, twoStageCoinMeasure p p, twoStageFiltration)`: all adapted PIHT, bounded-smoothness,
probabilistic first-order and subspace accuracy, and threshold hypotheses hold simultaneously with
`p < 1` at a nonzero non-stationary initial point `X 0 ω`, yielding almost-sure squared-radius
summability, projected-gradient convergence to `0`, and Basic Feasibility plus `LBar`-stationarity
of every cluster point. -/
theorem stochastic_piht_joint_instantiation :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : unitInterval)
      (X G : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2))
      (Δ F0 Fs : ℕ → (ℕ → Bool) → ℝ) (I : ℕ → (ℕ → Bool) → Finset (Fin 2))
      (Acc : ℕ → (ℕ → Bool) → Bool),
      driftThreshold 1 (1 / 2) 2 (3 / 4) 1 0 (1 / 2) 1 ≤ (p : ℝ) ∧ (p : ℝ) < 1 ∧
      (∀ ω, X 0 ω ≠ 0 ∧ (X 0 ω).l0Norm = 1 ∧
        0 < ‖subspaceProj (I 0 ω) (gradient f (X 0 ω))‖) ∧
      IsAdaptedSubspacePIHT 1 twoStageFiltration X G Δ F0 Fs I Acc (1 / 2) 2 1 (3 / 4) 1 ∧
      HasBoundedSmoothTrajectory 1 f X 1 ∧
      HasProbabilisticFirstOrderAccuracy (twoStageCoinMeasure p p) twoStageFiltration
        f X G Δ I F0 Fs (1 / 2) p p 0 (1 / 2) 1 ∧
      HasProbabilisticSubspaceAccuracy (twoStageCoinMeasure p p) twoStageFiltration
        f X G Δ I F0 Fs (1 / 2) p p 0 (1 / 2) 1 ∧
      (∀ᵐ ω ∂(twoStageCoinMeasure p p),
        Summable (fun k ↦ (Δ k ω) ^ 2) ∧
        Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop (𝓝 0) ∧
        ∀ xStar : EuclideanSpace ℝ (Fin 2),
          MapClusterPt xStar atTop (fun k ↦ X k ω) →
            xStar ∈ sparseSet 2 1 ∧
            IsBasicFeasible 1 f xStar ∧
            ∃ LBar > 0, IsLStationary 1 LBar f xStar) := by
  obtain ⟨θ₀, ⟨hθ0_pos, hθ0_lt⟩, hθ0_eq, -⟩ :=
    exists_prob_thresholds (L := 1) (α := 1 / 2) (γ := 2) (η₁ := 3 / 4) (η₂ := 1)
      (εf := 0) (κf' := 1 / 2) (κg := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  let p : unitInterval := ⟨(θ₀ + 1) / 2, by constructor <;> linarith⟩
  have hp_ge : driftThreshold 1 (1 / 2) 2 (3 / 4) 1 0 (1 / 2) 1 ≤ (p : ℝ) := by
    rw [← hθ0_eq]; dsimp [p]; linarith
  have hp_lt : (p : ℝ) < 1 := by dsimp [p]; linarith
  have hp_le : (p : ℝ) ≤ 1 := hp_lt.le
  have hAlg := isAdaptedSubspacePIHT_inst
  have hSmooth := hasBoundedSmoothTrajectory_instObj instX
  have hFO := hasProbabilisticFirstOrderAccuracy_inst p
  have hSub := hasProbabilisticSubspaceAccuracy_inst p
  have hSupp : ∀ᵐ ω ∂(twoStageCoinMeasure p p),
      ∃ K_I : ℕ, ∀ k ≥ K_I, instI (k + 1) ω ⊆ instI k ω :=
    Eventually.of_forall fun _ ↦ ⟨0, fun _ _ ↦ Finset.Subset.refl _⟩
  have hSum : ∀ᵐ ω ∂(twoStageCoinMeasure p p), Summable (fun k ↦ (instDelta k ω) ^ 2) :=
    (ae_summable_sq_radius_of_firstOrderAccuracy twoStageFiltration hAlg hSmooth hFO
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hp_ge hp_le hp_ge hp_le).1
  have hGrad : ∀ᵐ ω ∂(twoStageCoinMeasure p p),
      Tendsto (fun k ↦ ‖subspaceProj (instI k ω) (gradient instObj (instX k ω))‖)
        atTop (𝓝 0) :=
    ae_tendsto_norm_subspaceProj_gradient_zero_of_firstOrderAccuracy twoStageFiltration
      hAlg hSmooth hFO (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hp_ge hp_le hp_ge hp_le hSupp
  have hCluster :=
    ae_clusterPt_isBasicFeasible_and_isLStationary_of_firstOrderAccuracy
      (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 2) twoStageFiltration
      hAlg hSmooth hFO (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hp_ge hp_le hp_ge hp_le hSupp
  refine ⟨instObj, p, instX, instG, instDelta, instF0, instFs, instI, instAcc,
    hp_ge, hp_lt, ?_, hAlg, hSmooth, hFO, hSub, ?_⟩
  · intro _
    exact ⟨instX0_ne_zero, instX0_l0Norm, norm_subspaceProj_grad_instX0_pos⟩
  · filter_upwards [hSum, hGrad, hCluster] with ω hSumω hGradω ⟨S, ⟨K_S, hKS⟩, hClω⟩
    have hS : S = {0} := (hKS K_S le_rfl).symm
    refine ⟨hSumω, hGradω, fun xStar hCl ↦ ?_⟩
    obtain ⟨hfeas, hinact, -, hGuardImp⟩ := hClω xStar hCl
    have hoff : ∀ i ∉ S, gradient instObj xStar i = 0 := by
      intro i hi
      rw [hS] at hi hinact
      have hi1 : i = 1 := by
        fin_cases i
        · simp at hi
        · rfl
      subst hi1
      have hx1 : xStar.ofLp 1 = 0 := by
        by_contra hne
        exact hi (hinact (mem_inactiveSet_iff.mpr hne))
      simp [gradient_instObj, vec2_ofLp_one, hx1]
    obtain ⟨hBF, hLStat⟩ := hGuardImp (Or.inr hoff)
    exact ⟨hfeas, hBF, hLStat⟩

end MainInstantiation

end Papers.arxiv_2409_01413
