module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho,
   "Terminal Soft Landing Guidance Law Using Analytic Gravity Turn Trajectory", arXiv:2409.01465
   (v1), https://arxiv.org/abs/2409.01465, DOI: https://doi.org/10.2514/1.G007903. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2409_01465.Defs
public import Papers.arxiv_2409_01465.TrackingControlLaw

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Closed-Loop Velocity Tracking Convergence, Bounds, and Parameter Rates

Formalization of Sections 4.3 and 4.4 of `main.tex`
(`arXiv:2409.01465v1`), including Propositions 3–5, exact Cauchy–Euler error bounds,
sharp terminal acceleration convergence, time-varying thrust-to-weight differentiation,
and counterexample witnesses for edge cases, all proved under standard Lean axioms.

## Main declarations

- Closed-loop error dynamics and Proposition 3: `closedLoop_error_deriv_eq`,
  `cauchyEuler_error_hom_sol`, `tendsto_cauchyEuler_error_hom_zero`,
  `counterexample_prop3_k_zero`.
- Feedforward bounds and Proposition 4: `norm_gtJacVelInv_mulVec_le`,
  `norm_gtJacVelInv_mul_gtJacPos_add_omega_le`, `feedforward_bound_of_gtRes`,
  `norm_gtJacVelInv_mulVec_gtJacBeta_le`, `counterexample_feedforward_unbounded`,
  `tendsto_trackingAccelG_last`, `tendsto_trackingAccelG_last_of_gtRes`.
- Disturbance rejection and Proposition 5: `cauchyEuler_error_forced_eq`,
  `cauchyEuler_error_forced_bound`, `tendsto_cauchyEuler_error_forced_zero`,
  `cauchyEuler_error_forced_feedback_bound`, `counterexample_prop5_feedback_bias`.
- Time-varying thrust-to-weight rate (Sec. 4.4):
  `hasDerivAt_timeVaryingBeta_of_hasDerivAt`, `hasDerivAt_timeVaryingBeta`.

## Source correspondence

`main.tex` (`arXiv:2409.01465v1`):
- Propositions 3–5 (`\eqref{error_sol}`–`\eqref{error_decouples}`, Sec. 4.3).
- `\eqref{beta_cmd}`–`\eqref{beta_dot_cmd}` (Sec. 4.4).

## Formalization Notes

See `README.md#formalization-notes`:
- Proposition 3 fails at `k = 0` (`counterexample_prop3_k_zero`) and writes `t_f` instead of
  `t_f - t_0` in the denominator of `\eqref{error_sol}`.
- L456 claims `-F_{v_d}^\dagger F_{r_{\mathrm{go}}} + \Omega` is bounded for the entire region,
  whereas it diverges as `O(1 / v^*)` (`counterexample_feedforward_unbounded`); convergence of
  the terminal command nevertheless holds when `k > 1` and `c (t_f - t) ≤ v*(t)`.
-/

public section

namespace Papers.arxiv_2409_01465

open Matrix Filter Topology

private lemma speed_sq_eq (vx vz : ℝ) :
    Real.sqrt (vx ^ 2 + vz ^ 2) ^ 2 = vx ^ 2 + vz ^ 2 := Real.sq_sqrt (by positivity)

private lemma speed_pos_of_ne {vx vz : ℝ} (hv : (vx, vz) ≠ (0, 0)) :
    0 < Real.sqrt (vx ^ 2 + vz ^ 2) := by
  rw [Real.sqrt_pos]
  by_contra hle; push Not at hle
  have h0 : vx ^ 2 + vz ^ 2 = 0 := le_antisymm hle (by positivity)
  have h1 : vx ^ 2 = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vz]
  have h2 : vz ^ 2 = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vz]
  exact hv (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

private lemma polar_sq_eq (v γ : ℝ) : (v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2 = v ^ 2 := by
  calc (v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2
      = v ^ 2 * (Real.cos γ ^ 2 + Real.sin γ ^ 2) := by ring
    _ = v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma polar_sqrt_eq {v : ℝ} (hv : 0 ≤ v) (γ : ℝ) :
    Real.sqrt ((v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2) = v := by
  rw [polar_sq_eq, Real.sqrt_sq hv]

private lemma polar_ne_zero {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    (v * Real.cos γ, v * Real.sin γ) ≠ (0, 0) := by
  intro h
  have h0 : (v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2 = 0 := by rw [Prod.mk.injEq] at h; simp [h]
  linarith [polar_sq_eq v γ, sq_pos_of_pos hv]

private lemma rpow_sub_one_eq {x k : ℝ} (hx : 0 < x) : x ^ (k - 1) = x ^ k / x := by
  rw [sub_eq_add_neg k 1, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv]

private lemma sq_le_sq_of_nonneg {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by nlinarith

private lemma norm_coord_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |v i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt <| by
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

private lemma continuousOn_tgo_rpow {t₀ t_f t p : ℝ} (ht : t < t_f) :
    ContinuousOn (fun τ ↦ (t_f - τ) ^ p) (Set.Icc t₀ t) := fun _ hτ ↦
  ((continuous_const.sub continuous_id).continuousAt.rpow_const
    (Or.inl (sub_pos.mpr (lt_of_le_of_lt hτ.2 ht)).ne')).continuousWithinAt

private lemma tendsto_tgo_zero (t_f : ℝ) : Tendsto (fun t ↦ t_f - t) (𝓝[<] t_f) (𝓝 0) := by
  have h : Tendsto (fun t ↦ t_f - t) (𝓝 t_f) (𝓝 (t_f - t_f)) :=
    tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

/-! ### 4. Closed-Loop Convergence, Bounds, and Counterexamples (Sections 4.3–4.4) -/

section StabilityAndConvergence

/-- Substituting `u^G = a_{\mathrm{trk}}^G` into the error dynamics yields
`-(k / t̂_go) e^G - d^G`. -/
theorem closedLoop_error_deriv_eq (β βDot g k tHat xGo zGo vx vz : ℝ)
    (vG dG : EuclideanSpace ℝ (Fin 3)) :
    let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
    let vDotG := WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ vG.ofLp)) -
      βDot • WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)
    let coriolis := WithLp.toLp 2 (crossProduct (guidanceAngVelG xGo (vG 1)).ofLp vdG.ofLp)
    (vDotG + coriolis - (trackingAccelG β βDot g k tHat xGo zGo vx vz vG + landerGravity g + dG)) =
      -((k / tHat) • (vdG - vG) + dG) := by
  ext i; simp only [trackingAccelG_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Closed-form solution `e(t) = ((t_f - t) / (t_f - t₀))^k e(t₀)` of `\dot{e} = -(k / (t_f - t)) e`
on `[t₀, t_f)`. -/
theorem cauchyEuler_error_hom_sol {t₀ t_f k : ℝ} (ht₀f : t₀ < t_f)
    {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ t ∈ Set.Ico t₀ t_f, HasDerivWithinAt e (-(k / (t_f - t)) • e t) (Set.Ico t₀ t_f) t) :
    ∀ t ∈ Set.Ico t₀ t_f, e t = ((t_f - t) / (t_f - t₀)) ^ k • e t₀ := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (t_f - t) ^ (-k) • e t
  have hg : ∀ t ∈ Set.Ico t₀ t_f, HasDerivWithinAt g 0 (Set.Ico t₀ t_f) t := by
    intro t ht; have htpos : 0 < t_f - t := sub_pos.mpr ht.2
    have hpow : HasDerivAt (fun τ ↦ (t_f - τ) ^ (-k)) (k * (t_f - t) ^ (-k - 1)) t := by
      have hd1 : HasDerivAt (fun τ ↦ (t_f - τ) ^ (-k)) ((-1) * (-k) * (t_f - t) ^ (-k - 1)) t :=
        ((hasDerivAt_id t).const_sub t_f).rpow_const (Or.inl htpos.ne')
      convert hd1 using 1; ring
    convert hpow.hasDerivWithinAt.smul (he t ht) using 1
    rw [rpow_sub_one_eq htpos, smul_smul, ← add_smul]
    convert (zero_smul ℝ (e t)).symm using 2
    have ht0 : t_f - t ≠ 0 := htpos.ne'; field_simp; ring
  intro t ht
  have hle := (convex_Ico t₀ t_f).norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (fun _ _ ↦ le_rfl) (Set.left_mem_Ico.mpr ht₀f) ht
  simp only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have htpos : 0 < t_f - t := sub_pos.mpr ht.2; have ht₀pos : 0 < t_f - t₀ := sub_pos.mpr ht₀f
  have hdiv : ((t_f - t) / (t_f - t₀)) ^ k = (t_f - t) ^ k * (t_f - t₀) ^ (-k) := by
    rw [Real.div_rpow htpos.le ht₀pos.le, Real.rpow_neg ht₀pos.le, div_eq_mul_inv]
  have hmul := congrArg ((t_f - t) ^ k • ·) hle; simp only [g, smul_smul] at hmul
  rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, one_smul, ← hdiv] at hmul
  exact hmul

/-- Convergence `e(t) → 0` as `t → t_f⁻` for the homogeneous Cauchy–Euler ODE when `k > 0`. -/
theorem tendsto_cauchyEuler_error_hom_zero {t₀ t_f k : ℝ} (ht₀f : t₀ < t_f) (hk : 0 < k)
    {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ t ∈ Set.Ico t₀ t_f, HasDerivWithinAt e (-(k / (t_f - t)) • e t) (Set.Ico t₀ t_f) t) :
    Tendsto e (𝓝[<] t_f) (𝓝 0) := by
  rw [tendsto_congr' (by
    filter_upwards [Ico_mem_nhdsLT ht₀f] with t ht
    exact cauchyEuler_error_hom_sol ht₀f he t ht)]
  have hdiv : Tendsto (fun t ↦ (t_f - t) / (t_f - t₀)) (𝓝[<] t_f) (𝓝 0) := by
    simpa using (tendsto_tgo_zero t_f).div_const (t_f - t₀)
  simpa using (hdiv.rpow_const_nhds_zero hk).smul_const (e t₀)

/-- Erratum counterexample for `k = 0`: `e(t) = [1, 0, 0]^T` solves `\dot{e} = -(k / (t_f - t)) e`
with `k = 0 ≥ 0`, yet fails to converge to `0`. -/
theorem counterexample_prop3_k_zero :
    let t₀ : ℝ := 0; let t_f : ℝ := 1; let k : ℝ := 0
    let e : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    (0 ≤ k) ∧
    (∀ t ∈ Set.Ico t₀ t_f, HasDerivWithinAt e (-(k / (t_f - t)) • e t) (Set.Ico t₀ t_f) t) ∧
    ¬ Tendsto e (𝓝[<] t_f) (𝓝 0) := by
  refine ⟨le_rfl, fun t _ ↦ ?_, fun hlim ↦ ?_⟩
  · simpa using hasDerivWithinAt_const t (Set.Ico (0 : ℝ) 1)
      (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (tendsto_const_nhds_iff.mp hlim)
    norm_num at h0

/-- Norm bound `‖F_{v_d}^\dagger w‖ ≤ (4 / ((β - 1) v*)) ‖w‖` for `β > 1` and
`(v_x*, v_z*) ≠ (0, 0)`. -/
theorem norm_gtJacVelInv_mulVec_le {β vx vz : ℝ} (hβ : 1 < β) (hv : (vx, vz) ≠ (0, 0))
    (w : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ w.ofLp)‖ ≤
      (4 / ((β - 1) * Real.sqrt (vx ^ 2 + vz ^ 2))) * ‖w‖ := by
  set v := Real.sqrt (vx ^ 2 + vz ^ 2)
  have hvpos : 0 < v := speed_pos_of_ne hv
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hv2sq : v ^ 2 = vx ^ 2 + vz ^ 2 := speed_sq_eq vx vz
  have hdet_lb : 2 * (β ^ 2 - 1) * v ^ 2 ≤ gtJacVelDet β vx vz := by
    rw [gtJacVelDet_eq β hv]
    have : 0 ≤ 6 * (β * v - vz) ^ 2 := by positivity
    nlinarith [hv2sq]
  have hdet_pos : 0 < gtJacVelDet β vx vz := gtJacVelDet_pos hβ hv
  have hvx_le : |vx| ≤ v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg vz])
  have hvz_le : |vz| ≤ v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg vx])
  have hinv_le : ∀ a : ℝ, |a| ≤ (4 * β + 4) * v →
      |gtJacVelDet β vx vz|⁻¹ * |a| ≤ 2 / ((β - 1) * v) := by
    intro a ha; rw [abs_of_pos hdet_pos]
    have h2pos : 0 < 2 * (β ^ 2 - 1) * v ^ 2 := by
      have : 0 < β ^ 2 - 1 := by nlinarith
      positivity
    calc (gtJacVelDet β vx vz)⁻¹ * |a|
        ≤ (2 * (β ^ 2 - 1) * v ^ 2)⁻¹ * ((4 * β + 4) * v) := by gcongr
      _ = 2 / ((β - 1) * v) := by
          have h1 : β - 1 ≠ 0 := by linarith
          have h2 : β ^ 2 - 1 ≠ 0 := by nlinarith
          have hv0 : v ≠ 0 := hvpos.ne'; field_simp [h1, h2, hv0]; ring
  have hnum : ∀ P Q : ℝ, |P| ≤ 4 * β * v ^ 2 → |Q| ≤ 4 * v ^ 2 →
      |(P - Q) / v| ≤ (4 * β + 4) * v := by
    intro P Q hP hQ; rw [abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
    have := abs_sub P Q; nlinarith
  have hmat : ∀ i j : Fin 3, |gtJacVelInv β vx vz i j| ≤ 2 / ((β - 1) * v) := by
    have hprod : 2 * β * |vx| * |vz| ≤ 4 * β * v ^ 2 := by
      have : |vx| * |vz| ≤ v * v := mul_le_mul hvx_le hvz_le (abs_nonneg vz) hvpos.le
      nlinarith
    intro i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, gtJacVelInv_apply, gtJacVel_apply, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, cons_val, cons_val_one, Matrix.smul_apply,
        smul_eq_mul, abs_mul, abs_inv]
      apply hinv_le
      refine hnum (2 * β * vz ^ 2 + 2 * β * v ^ 2) (4 * v * vz) ?_ ?_
      · rw [abs_of_nonneg (by positivity)]; nlinarith [sq_abs vz, abs_nonneg vz]
      · rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
    · simpa [gtJacVelInv_apply] using (by positivity : (0 : ℝ) ≤ 2 / ((β - 1) * v))
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, gtJacVelInv_apply, gtJacVel_apply,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val, cons_val_one,
        Matrix.smul_apply, smul_eq_mul, mul_neg, abs_neg, abs_mul, abs_inv]
      apply hinv_le
      refine hnum (2 * β * vx * vz) (v * vx) ?_ ?_
      · rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      · rw [abs_mul, abs_of_nonneg hvpos.le]; nlinarith
    · simpa [gtJacVelInv_apply] using (by positivity : (0 : ℝ) ≤ 2 / ((β - 1) * v))
    · simpa [gtJacVelInv_apply] using (by positivity : (0 : ℝ) ≤ 2 / ((β - 1) * v))
    · simpa [gtJacVelInv_apply] using (by positivity : (0 : ℝ) ≤ 2 / ((β - 1) * v))
    · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, gtJacVelInv_apply, gtJacVel_apply,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val, cons_val_one,
        Matrix.smul_apply, smul_eq_mul, mul_neg, abs_neg, abs_mul, abs_inv]
      apply hinv_le
      refine hnum (2 * β * vx * vz) (2 * v * vx) ?_ ?_
      · rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      · rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith
    · simpa [gtJacVelInv_apply] using (by positivity : (0 : ℝ) ≤ 2 / ((β - 1) * v))
    · simp only [Fin.reduceFinMk, gtJacVelInv_apply, Fin.isValue, gtJacVel_apply, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, cons_val, cons_val_one, Matrix.smul_apply,
        smul_eq_mul, abs_mul, abs_inv]
      apply hinv_le
      refine hnum (2 * β * vx ^ 2 + 2 * β * v ^ 2) (v * vz) ?_ ?_
      · rw [abs_of_nonneg (by positivity)]; nlinarith [sq_abs vx, abs_nonneg vx]
      · rw [abs_mul, abs_of_nonneg hvpos.le]; nlinarith
  set y := WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ w.ofLp); set c := 2 / ((β - 1) * v)
  have hc0 : 0 ≤ c := by positivity
  have hrow : ∀ r : Fin 3, gtJacVelInv β vx vz r 1 = 0 → |y r| ≤ c * (|w 0| + |w 2|) := by
    intro r hr1
    have heq : y r = gtJacVelInv β vx vz r 0 * w 0 + gtJacVelInv β vx vz r 2 * w 2 := by
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hr1, zero_mul, add_zero]
    rw [heq]; have ha := abs_add_le (gtJacVelInv β vx vz r 0 * w 0) (gtJacVelInv β vx vz r 2 * w 2)
    rw [abs_mul, abs_mul] at ha
    have hr0 := hmat r 0; have hr2 := hmat r 2; nlinarith [abs_nonneg (w 0), abs_nonneg (w 2)]
  have hy0 := hrow 0 (by simp [gtJacVelInv_apply])
  have hy1 : y 1 = 0 := by
    simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, gtJacVelInv_apply]
  have hy2 := hrow 2 (by simp [gtJacVelInv_apply])
  have hsq : ‖y‖ ^ 2 ≤ (2 * c * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three, hy1]
    have h0sq : y 0 ^ 2 ≤ (c * (|w 0| + |w 2|)) ^ 2 := by nlinarith [abs_nonneg (y 0), sq_abs (y 0)]
    have h2sq : y 2 ^ 2 ≤ (c * (|w 0| + |w 2|)) ^ 2 := by nlinarith [abs_nonneg (y 2), sq_abs (y 2)]
    have hsum : (|w 0| + |w 2|) ^ 2 ≤ 2 * (w 0 ^ 2 + w 2 ^ 2) := by
      nlinarith [sq_nonneg (|w 0| - |w 2|), sq_abs (w 0), sq_abs (w 2)]
    calc y 0 ^ 2 + 0 ^ 2 + y 2 ^ 2 ≤ 2 * c ^ 2 * (|w 0| + |w 2|) ^ 2 := by linarith
      _ ≤ 2 * c ^ 2 * (2 * (w 0 ^ 2 + w 2 ^ 2)) := by gcongr
      _ ≤ (2 * c) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by nlinarith [sq_nonneg (w 1), sq_nonneg c]
  have hnorm := sq_le_sq_of_nonneg (norm_nonneg y) (by positivity) hsq
  calc ‖WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ w.ofLp)‖ = ‖y‖ := rfl
    _ ≤ 2 * c * ‖w‖ := hnorm
    _ = (4 / ((β - 1) * v)) * ‖w‖ := by simp only [c]; ring

/-- Sharp `O(1 / v*)` bound on `-F_{v_d}^\dagger F_{r_{\mathrm{go}}} + \Omega` when
`|v_x* / x_{\mathrm{go}}| ≤ C_\omega / v*`. -/
theorem norm_gtJacVelInv_mul_gtJacPos_add_omega_le {β g xGo vx vz Cω : ℝ}
    (hβ : 1 < β) (hg : 0 ≤ g) (hv : (vx, vz) ≠ (0, 0))
    (hω : |vx / xGo| ≤ Cω / Real.sqrt (vx ^ 2 + vz ^ 2)) (e : EuclideanSpace ℝ (Fin 3)) :
    ‖-WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ e.ofLp)) +
        WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp)‖ ≤
      ((4 * (4 * β ^ 2 - 1) * g / (β - 1) + Cω) / Real.sqrt (vx ^ 2 + vz ^ 2)) * ‖e‖ := by
  have hpos_norm : ‖WithLp.toLp 2 (gtJacPos β g *ᵥ e.ofLp)‖ ≤ (4 * β ^ 2 - 1) * g * ‖e‖ := by
    have h4 : 0 ≤ (4 * β ^ 2 - 1) * g * ‖e‖ := by
      have : 0 ≤ 4 * β ^ 2 - 1 := by nlinarith
      positivity
    have hsq : ‖WithLp.toLp 2 (gtJacPos β g *ᵥ e.ofLp)‖ ^ 2 ≤ ((4 * β ^ 2 - 1) * g * ‖e‖) ^ 2 := by
      rw [mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      suffices h : (-(4 * β ^ 2 - 1) * g * e 0) ^ 2 + (0 * e 1) ^ 2 +
          (-(4 * β ^ 2 - 4) * g * e 2) ^ 2 ≤
          (4 * β ^ 2 - 1) ^ 2 * g ^ 2 * (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2) by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      have : (4 * β ^ 2 - 4) ^ 2 ≤ (4 * β ^ 2 - 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (g * e 1), sq_nonneg (g * e 2)]
    exact sq_le_sq_of_nonneg (norm_nonneg _) h4 hsq
  have hvel := norm_gtJacVelInv_mulVec_le hβ hv (WithLp.toLp 2 (gtJacPos β g *ᵥ e.ofLp))
  have hω_norm : ‖WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp)‖ ≤
      (Cω / Real.sqrt (vx ^ 2 + vz ^ 2)) * ‖e‖ := by
    have hsq : ‖WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp)‖ = |vx / xGo| * |e 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sqrt_sq_eq_abs, abs_mul, abs_div]
    rw [hsq]
    have hC0 : 0 ≤ Cω / Real.sqrt (vx ^ 2 + vz ^ 2) := (abs_nonneg (vx / xGo)).trans hω
    calc |vx / xGo| * |e 1| ≤ (Cω / Real.sqrt (vx ^ 2 + vz ^ 2)) * |e 1| := by gcongr
      _ ≤ (Cω / Real.sqrt (vx ^ 2 + vz ^ 2)) * ‖e‖ := by gcongr; exact norm_coord_le e 1
  have hvpos : 0 < Real.sqrt (vx ^ 2 + vz ^ 2) := speed_pos_of_ne hv
  calc ‖-WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ e.ofLp)) +
          WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp)‖
      ≤ ‖WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ e.ofLp))‖ +
          ‖WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp)‖ := by
          simpa [norm_neg] using norm_add_le
            (-WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ e.ofLp)))
            (WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp))
    _ ≤ (4 / ((β - 1) * Real.sqrt (vx ^ 2 + vz ^ 2))) * ((4 * β ^ 2 - 1) * g * ‖e‖) +
          (Cω / Real.sqrt (vx ^ 2 + vz ^ 2)) * ‖e‖ :=
        add_le_add (hvel.trans (mul_le_mul_of_nonneg_left hpos_norm (by positivity))) hω_norm
    _ = ((4 * (4 * β ^ 2 - 1) * g / (β - 1) + Cω) / Real.sqrt (vx ^ 2 + vz ^ 2)) * ‖e‖ := by
          have hv0 : Real.sqrt (vx ^ 2 + vz ^ 2) ≠ 0 := hvpos.ne'
          have hβ0 : β - 1 ≠ 0 := by linarith
          field_simp

/-- Bounds on `|v_x* / x_go|`, `|x_go|`, and `|z_go|` along `f_x = 0, f_z = 0`. -/
theorem feedforward_bound_of_gtRes {β g xGo zGo vx vz : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo) (hv : (vx, vz) ≠ (0, 0))
    (hfx : gtFxResCart β g xGo vx vz = 0) (hfz : gtFzResCart β g zGo vx vz = 0) :
    |vx / xGo| ≤ (2 * β + 1) * g / Real.sqrt (vx ^ 2 + vz ^ 2) ∧
      g * |xGo| ≤ (vx ^ 2 + vz ^ 2) / (2 * β - 1) ∧
      g * |zGo| ≤ (vx ^ 2 + vz ^ 2) / (2 * (β - 1)) := by
  set v := Real.sqrt (vx ^ 2 + vz ^ 2)
  have hvpos : 0 < v := speed_pos_of_ne hv
  have hv2sq : v ^ 2 = vx ^ 2 + vz ^ 2 := speed_sq_eq vx vz
  have hvx_le : |vx| ≤ v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg vz])
  have hvz_le : |vz| ≤ v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg vx])
  have hfx' : (4 * β ^ 2 - 1) * g * xGo = (2 * β * v - vz) * vx := by
    simp only [gtFxResCart_apply] at hfx; linarith
  have hfz' : (4 * β ^ 2 - 4) * g * zGo = 2 * β * v * vz - vz ^ 2 - (vx ^ 2 + vz ^ 2) := by
    simp only [gtFzResCart_apply] at hfz; linarith
  have h4pos : 0 < 4 * β ^ 2 - 1 := by nlinarith
  have h2β : 0 < 2 * β - 1 := by linarith
  have hden : (2 * β - 1) * v ≤ 2 * β * v - vz := by nlinarith [le_abs_self vz]
  have hden_pos : 0 < 2 * β * v - vz := by nlinarith
  have hnum_le : 2 * β * v - vz ≤ (2 * β + 1) * v := by nlinarith [neg_le_abs vz]
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : vx / xGo = (4 * β ^ 2 - 1) * g / (2 * β * v - vz) := by
      rw [div_eq_div_iff hx.ne' hden_pos.ne']; linear_combination -hfx'
    rw [hdiv, abs_div, abs_of_pos (mul_pos h4pos hg), abs_of_pos hden_pos]
    calc (4 * β ^ 2 - 1) * g / (2 * β * v - vz)
        ≤ (4 * β ^ 2 - 1) * g / ((2 * β - 1) * v) :=
          div_le_div_of_nonneg_left (mul_pos h4pos hg).le (mul_pos h2β hvpos) hden
      _ = (2 * β + 1) * g / v := by
          rw [div_eq_div_iff (mul_pos h2β hvpos).ne' hvpos.ne']; ring
  · have h1 : (4 * β ^ 2 - 1) * g * |xGo| = |2 * β * v - vz| * |vx| := by
      calc (4 * β ^ 2 - 1) * g * |xGo|
          = |(4 * β ^ 2 - 1) * g * xGo| := by
            rw [abs_mul, abs_mul, abs_of_pos h4pos, abs_of_pos hg, abs_of_pos hx]
        _ = |(2 * β * v - vz) * vx| := by rw [hfx']
        _ = |2 * β * v - vz| * |vx| := abs_mul _ _
    rw [abs_of_pos hden_pos] at h1
    have h3 : (4 * β ^ 2 - 1) * (g * |xGo|) ≤ (2 * β + 1) * v * v := by nlinarith
    rw [← hv2sq, le_div_iff₀ h2β]; nlinarith
  · have h1 : (4 * β ^ 2 - 4) * (g * |zGo|) = |2 * β * v * vz - vz ^ 2 - v ^ 2| := by
      have h4pos' : 0 ≤ 4 * β ^ 2 - 4 := by nlinarith
      calc (4 * β ^ 2 - 4) * (g * |zGo|) = |(4 * β ^ 2 - 4) * g * zGo| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h4pos', abs_of_nonneg hg.le, mul_assoc]
        _ = |2 * β * v * vz - vz ^ 2 - v ^ 2| := by rw [hfz', hv2sq]
    have ha1 := abs_sub (2 * β * v * vz - vz ^ 2) (v ^ 2)
    have ha2 := abs_sub (2 * β * v * vz) (vz ^ 2)
    have ha3 : |2 * β * v * vz| = 2 * β * v * |vz| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hvpos.le]
    have ha4 : |vz ^ 2| = vz ^ 2 := abs_of_nonneg (sq_nonneg vz)
    have ha5 : |v ^ 2| = v ^ 2 := abs_of_nonneg (sq_nonneg v)
    have ha6 : vz ^ 2 ≤ v ^ 2 := by nlinarith [abs_nonneg vz]
    have ha7 : 2 * β * v * |vz| ≤ 2 * β * v * v := mul_le_mul_of_nonneg_left hvz_le (by positivity)
    have hsum : (4 * β ^ 2 - 4) * (g * |zGo|) ≤ (2 * β + 2) * v ^ 2 := by
      linarith [h1, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    rw [← hv2sq, le_div_iff₀ (by linarith)]
    nlinarith [hsum]

/-- Explicit bound on `‖F_{v_d}^\dagger F_\beta‖` in terms of `|v_x*|`, `|v_z*|`, `|x_go|/v*`,
and `|z_go|/v*`. -/
theorem norm_gtJacVelInv_mulVec_gtJacBeta_le {β g xGo zGo vx vz : ℝ}
    (hβ : 1 < β) (hg : 0 ≤ g) (hv : (vx, vz) ≠ (0, 0)) :
    let v := Real.sqrt (vx ^ 2 + vz ^ 2)
    ‖WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)‖ ≤
      (4 / (β - 1)) * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v)) := by
  set v := Real.sqrt (vx ^ 2 + vz ^ 2)
  have hvpos : 0 < v := speed_pos_of_ne hv
  have hb : ‖gtJacBeta β g xGo zGo vx vz‖ ≤
      v * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v)) := by
    have h0 : |2 * v * vx - 8 * β * g * xGo| ≤ 2 * v * |vx| + 8 * β * g * |xGo| := by
      have ha := abs_sub (2 * v * vx) (8 * β * g * xGo)
      have hb1 : |2 * v * vx| = 2 * v * |vx| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hvpos.le]
      have hc1 : |8 * β * g * xGo| = 8 * β * g * |xGo| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), abs_of_nonneg hg]
      linarith
    have h2 : |2 * v * vz - 8 * β * g * zGo| ≤ 2 * v * |vz| + 8 * β * g * |zGo| := by
      have ha := abs_sub (2 * v * vz) (8 * β * g * zGo)
      have hb1 : |2 * v * vz| = 2 * v * |vz| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hvpos.le]
      have hc1 : |8 * β * g * zGo| = 8 * β * g * |zGo| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), abs_of_nonneg hg]
      linarith
    have hrhs : (2 * v * |vx| + 8 * β * g * |xGo|) + (2 * v * |vz| + 8 * β * g * |zGo|) =
        v * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v)) := by
      field_simp [hvpos.ne']; ring
    have hsq : ‖gtJacBeta β g xGo zGo vx vz‖ ^ 2 ≤
        (v * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v))) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [gtJacBeta_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hsum := add_le_add h0 h2; rw [hrhs] at hsum
      have hpos_sum : 0 ≤ |2 * v * vx - 8 * β * g * xGo| + |2 * v * vz - 8 * β * g * zGo| := by
        positivity
      calc (2 * v * vx - 8 * β * g * xGo) ^ 2 + 0 + (2 * v * vz - 8 * β * g * zGo) ^ 2
          ≤ (|2 * v * vx - 8 * β * g * xGo| + |2 * v * vz - 8 * β * g * zGo|) ^ 2 := by
            nlinarith [abs_nonneg (2 * v * vx - 8 * β * g * xGo),
              abs_nonneg (2 * v * vz - 8 * β * g * zGo),
              sq_abs (2 * v * vx - 8 * β * g * xGo), sq_abs (2 * v * vz - 8 * β * g * zGo)]
        _ ≤ (v * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v))) ^ 2 := by nlinarith
    exact sq_le_sq_of_nonneg (norm_nonneg _) (by positivity) hsq
  calc ‖WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacBeta β g xGo zGo vx vz).ofLp)‖
      ≤ (4 / ((β - 1) * v)) * ‖gtJacBeta β g xGo zGo vx vz‖ :=
        norm_gtJacVelInv_mulVec_le hβ hv (gtJacBeta β g xGo zGo vx vz)
    _ ≤ (4 / ((β - 1) * v)) *
          (v * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v))) := by gcongr
    _ = (4 / (β - 1)) * (2 * |vx| + 2 * |vz| + 8 * β * g * (|xGo| / v + |zGo| / v)) := by
        field_simp [hvpos.ne']

/-- Erratum counterexample to the boundedness claim at L456: for any `β > 1` and `g > 0`,
`-F_{v_d}^\dagger F_{r_{\mathrm{go}}} + \Omega` is unbounded as `v* → 0`, even along exact
solutions of `f_x = 0`. -/
theorem counterexample_feedforward_unbounded {β g : ℝ} (hβ : 1 < β) (hg : 0 < g) :
    ∀ M : ℝ, ∃ xGo vx vz : ℝ, 0 < xGo ∧ (vx, vz) ≠ (0, 0) ∧
      gtFxResCart β g xGo vx vz = 0 ∧
      ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧
        M * ‖e‖ < ‖-WithLp.toLp 2 (gtJacVelInv β vx vz *ᵥ (gtJacPos β g *ᵥ e.ofLp)) +
          WithLp.toLp 2 (feedforwardOmega vx xGo *ᵥ e.ofLp)‖ := by
  intro M
  have h4pos : 0 < 4 * β ^ 2 - 1 := by nlinarith
  have hdenpos : 0 < 2 * β + 4 / 5 := by linarith
  set v : ℝ := ((4 * β ^ 2 - 1) * g) / ((2 * β + 4 / 5) * (max M 0 + 1))
  have hvpos : 0 < v := by positivity
  set vx : ℝ := (3 / 5 : ℝ) * v; set vz : ℝ := -(4 / 5 : ℝ) * v
  have hsqrt : Real.sqrt (vx ^ 2 + vz ^ 2) = v := by
    have : vx ^ 2 + vz ^ 2 = v ^ 2 := by simp only [vx, vz]; ring
    rw [this, Real.sqrt_sq hvpos.le]
  set xVal : ℝ := (2 * β * v - vz) * vx / ((4 * β ^ 2 - 1) * g)
  have hxpos : 0 < xVal := by
    have : 0 < 2 * β * v - vz := by simp only [vz]; nlinarith
    positivity
  have hne : (vx, vz) ≠ (0, 0) := fun h ↦ by
    have h1 := congrArg Prod.fst h; simp only [vx] at h1; linarith
  have hfx : gtFxResCart β g xVal vx vz = 0 := by
    have h4 : (4 * β ^ 2 - 1) * g ≠ 0 := by positivity
    simp only [gtFxResCart_apply, hsqrt, xVal]; rw [mul_div_cancel₀ _ h4, sub_self]
  refine ⟨xVal, vx, vz, hxpos, hne, hfx, WithLp.toLp 2 ![0, 1, 0], ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  · have hnorm_e : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
    rw [hnorm_e, mul_one]
    have hzero : gtJacPos β g *ᵥ
        (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)).ofLp = 0 := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hzero, Matrix.mulVec_zero]
    have hff : -WithLp.toLp 2 (0 : Fin 3 → ℝ) +
        WithLp.toLp 2 (feedforwardOmega vx xVal *ᵥ
          (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)).ofLp) =
        WithLp.toLp 2 ![0, vx / xVal, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hval : vx / xVal = max M 0 + 1 := by
      have hvx0 : vx ≠ 0 := by positivity
      have hden : 2 * β * v - vz = (2 * β + 4 / 5) * v := by simp only [vz]; ring
      have h0 : β ^ 2 * 4 - 1 ≠ 0 := by nlinarith
      have h1 : g ≠ 0 := hg.ne'
      have h2 : 2 * β + 4 / 5 ≠ 0 := hdenpos.ne'
      have h3 : max M 0 + 1 ≠ 0 := by positivity
      have hv0 : v ≠ 0 := hvpos.ne'
      simp only [xVal, hden, v]; field_simp [hvx0, h0, h1, h2, h3, hv0]
    have hnorm2 : ‖(WithLp.toLp 2 ![0, max M 0 + 1, 0] : EuclideanSpace ℝ (Fin 3))‖ =
        max M 0 + 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity : 0 ≤ max M 0 + 1)]
    rw [hval] at hff; rw [hff, hnorm2]; linarith [le_max_left M 0]

/-- Terminal convergence of `trackingAccelGDecomp` to `[0, 0, β_f g]^T` as `t → t_f⁻` when
`k > 1`, `c (t_f - t) ≤ v*(t)`, `β(t) → β_f > 1`, `γ*(t) → -π/2`, `v*(t) → 0`, `β̇(t)` is
bounded, `|v_x* / x_go| ≤ C_ω / v*`, and `x_go / v*, z_go / v* → 0`. -/
theorem tendsto_trackingAccelG_last
    {β βDot γStar vStar xGoFn zGoFn : ℝ → ℝ} {vG : ℝ → EuclideanSpace ℝ (Fin 3)}
    {e₀ : EuclideanSpace ℝ (Fin 3)} {t₀ t_f g k β_f c Mβ Cω : ℝ}
    (ht₀f : t₀ < t_f) (hk : 1 < k) (hβ_f : 1 < β_f) (hg : 0 < g) (hc : 0 < c)
    (hβ_lim : Tendsto β (𝓝[<] t_f) (𝓝 β_f)) (hβDot_bdd : ∀ᶠ t in 𝓝[<] t_f, |βDot t| ≤ Mβ)
    (hγ_lim : Tendsto γStar (𝓝[<] t_f) (𝓝 (-(Real.pi / 2))))
    (hv_lim : Tendsto vStar (𝓝[<] t_f) (𝓝 0))
    (hv_lower : ∀ᶠ t in 𝓝[<] t_f, c * (t_f - t) ≤ vStar t)
    (he_eq : ∀ᶠ t in 𝓝[<] t_f,
      desiredVelG (vStar t) (γStar t) - vG t = ((t_f - t) / (t_f - t₀)) ^ k • e₀)
    (hω_bdd : ∀ᶠ t in 𝓝[<] t_f, |vStar t * Real.cos (γStar t) / xGoFn t| ≤ Cω / vStar t)
    (hx_lim : Tendsto (fun t ↦ xGoFn t / vStar t) (𝓝[<] t_f) (𝓝 0))
    (hz_lim : Tendsto (fun t ↦ zGoFn t / vStar t) (𝓝[<] t_f) (𝓝 0)) :
    Tendsto (fun t ↦ trackingAccelGDecomp (β t) (βDot t) g k (t_f - t)
      (xGoFn t) (zGoFn t) (vStar t * Real.cos (γStar t)) (vStar t * Real.sin (γStar t)) (vG t))
      (𝓝[<] t_f) (𝓝 (WithLp.toLp 2 ![0, 0, β_f * g])) := by
  let vx : ℝ → ℝ := fun t ↦ vStar t * Real.cos (γStar t)
  let vz : ℝ → ℝ := fun t ↦ vStar t * Real.sin (γStar t)
  set β_min : ℝ := (1 + β_f) / 2
  have hβ_min1 : 1 < β_min := by grind
  have hβ_ev : ∀ᶠ t in 𝓝[<] t_f, β_min ≤ β t ∧ β t ≤ β_f + 1 :=
    hβ_lim.eventually (Icc_mem_nhds (by grind) (by grind))
  have ht_ev : ∀ᶠ t in 𝓝[<] t_f, t < t_f := eventually_mem_nhdsWithin
  have ht₀pos : 0 < t_f - t₀ := sub_pos.mpr ht₀f
  have hpow_k1 : Tendsto (fun t ↦ (t_f - t) ^ (k - 1)) (𝓝[<] t_f) (𝓝 0) :=
    (tendsto_tgo_zero t_f).rpow_const_nhds_zero (sub_pos.mpr hk)
  have hgt_lim : Tendsto (fun t ↦ (-(β t * g / Real.sqrt (vx t ^ 2 + vz t ^ 2))) •
      desiredVelG (vStar t) (γStar t)) (𝓝[<] t_f) (𝓝 (WithLp.toLp 2 ![0, 0, β_f * g])) := by
    have heq : ∀ᶠ t in 𝓝[<] t_f,
        (-(β t * g / Real.sqrt (vx t ^ 2 + vz t ^ 2))) • desiredVelG (vStar t) (γStar t) =
        WithLp.toLp 2 ![-(β t * g * Real.cos (γStar t)), 0, -(β t * g * Real.sin (γStar t))] := by
      filter_upwards [ht_ev, hv_lower] with t ht hvl
      have hvpos : 0 < vStar t := lt_of_lt_of_le (mul_pos hc (sub_pos.mpr ht)) hvl
      have hrt := polar_sqrt_eq hvpos.le (γStar t)
      have hv0 : vStar t ≠ 0 := hvpos.ne'
      ext i; fin_cases i
      · simp [vx, vz, hrt]; field_simp [hv0]
      · simp
      · simp [vx, vz, hrt]; field_simp [hv0]
    rw [tendsto_congr' heq]
    have hpi : Tendsto (fun t (i : Fin 3) ↦
        ![-(β t * g * Real.cos (γStar t)), 0, -(β t * g * Real.sin (γStar t))] i)
        (𝓝[<] t_f) (𝓝 ![0, 0, β_f * g]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa [Real.cos_neg, Real.cos_pi_div_two] using
          ((hβ_lim.mul_const g).mul (Real.continuous_cos.continuousAt.tendsto.comp hγ_lim)).neg
      · simp
      · simpa [Real.sin_neg, Real.sin_pi_div_two] using
          ((hβ_lim.mul_const g).mul (Real.continuous_sin.continuousAt.tendsto.comp hγ_lim)).neg
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hpi
  have hbeta_lim : Tendsto (fun t ↦ βDot t • WithLp.toLp 2
      (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
        (gtJacBeta (β t) g (xGoFn t) (zGoFn t) (vx t) (vz t)).ofLp)) (𝓝[<] t_f) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let bound : ℝ → ℝ := fun t ↦ Mβ * (4 / (β_min - 1)) *
      (4 * vStar t + 8 * (β_f + 1) * g * (|xGoFn t / vStar t| + |zGoFn t / vStar t|))
    have hle : ∀ᶠ t in 𝓝[<] t_f, ‖βDot t • WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
        (gtJacBeta (β t) g (xGoFn t) (zGoFn t) (vx t) (vz t)).ofLp)‖ ≤ bound t := by
      filter_upwards [ht_ev, hv_lower, hβ_ev, hβDot_bdd] with t ht hvl ⟨hβl, hβu⟩ hbd
      have hvpos : 0 < vStar t := lt_of_lt_of_le (mul_pos hc (sub_pos.mpr ht)) hvl
      have hrt := polar_sqrt_eq hvpos.le (γStar t)
      have hnb := norm_gtJacVelInv_mulVec_gtJacBeta_le (xGo := xGoFn t) (zGo := zGoFn t)
        (lt_of_lt_of_le hβ_min1 hβl) hg.le (polar_ne_zero hvpos (γStar t))
      dsimp only [vx, vz] at hnb ⊢; rw [hrt] at hnb
      have hvx_le : |vStar t * Real.cos (γStar t)| ≤ vStar t := by
        rw [abs_mul, abs_of_pos hvpos]
        exact mul_le_of_le_one_right hvpos.le (Real.abs_cos_le_one _)
      have hvz_le : |vStar t * Real.sin (γStar t)| ≤ vStar t := by
        rw [abs_mul, abs_of_pos hvpos]
        exact mul_le_of_le_one_right hvpos.le (Real.abs_sin_le_one _)
      have hdivx : |xGoFn t| / vStar t = |xGoFn t / vStar t| := by rw [abs_div, abs_of_pos hvpos]
      have hdivz : |zGoFn t| / vStar t = |zGoFn t / vStar t| := by rw [abs_div, abs_of_pos hvpos]
      have hM0 : 0 ≤ Mβ := (abs_nonneg (βDot t)).trans hbd
      have hβpos : 0 ≤ β t := by linarith
      have hinner0 : 0 ≤ 2 * |vStar t * Real.cos (γStar t)| + 2 * |vStar t * Real.sin (γStar t)| +
          8 * β t * g * (|xGoFn t| / vStar t + |zGoFn t| / vStar t) := by positivity
      have hβinv : 4 / (β t - 1) ≤ 4 / (β_min - 1) := by gcongr
      rw [norm_smul, Real.norm_eq_abs]
      let vec := WithLp.toLp 2 (gtJacVelInv (β t) (vStar t * Real.cos (γStar t))
        (vStar t * Real.sin (γStar t)) *ᵥ (gtJacBeta (β t) g (xGoFn t) (zGoFn t)
          (vStar t * Real.cos (γStar t)) (vStar t * Real.sin (γStar t))).ofLp)
      calc |βDot t| * ‖vec‖
          ≤ Mβ * ((4 / (β t - 1)) * (2 * |vStar t * Real.cos (γStar t)| +
              2 * |vStar t * Real.sin (γStar t)| +
              8 * β t * g * (|xGoFn t| / vStar t + |zGoFn t| / vStar t))) := by gcongr
        _ ≤ Mβ * ((4 / (β_min - 1)) * (4 * vStar t +
              8 * (β_f + 1) * g * (|xGoFn t / vStar t| + |zGoFn t / vStar t|))) := by
            rw [hdivx, hdivz] at hinner0 ⊢; gcongr; linarith
        _ = bound t := by ring
    have hbound0 : Tendsto bound (𝓝[<] t_f) (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ 4 * vStar t + 8 * (β_f + 1) * g *
          (|xGoFn t / vStar t| + |zGoFn t / vStar t|)) (𝓝[<] t_f) (𝓝 0) := by
        simpa using (hv_lim.const_mul 4).add
          ((hx_lim.abs.add hz_lim.abs).const_mul (8 * (β_f + 1) * g))
      simpa [bound] using h1.const_mul (Mβ * (4 / (β_min - 1)))
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle hbound0
  have hfb_lim : Tendsto (fun t ↦ (k / (t_f - t)) •
      (desiredVelG (vStar t) (γStar t) - vG t)) (𝓝[<] t_f) (𝓝 0) := by
    have heq : ∀ᶠ t in 𝓝[<] t_f, (k / (t_f - t)) • (desiredVelG (vStar t) (γStar t) - vG t) =
        ((k / (t_f - t₀) ^ k) * (t_f - t) ^ (k - 1)) • e₀ := by
      filter_upwards [ht_ev, he_eq] with t ht he
      have htpos : 0 < t_f - t := sub_pos.mpr ht
      rw [he, smul_smul]; congr 1
      rw [Real.div_rpow htpos.le ht₀pos.le, rpow_sub_one_eq htpos]; ring
    rw [tendsto_congr' heq]
    simpa using (hpow_k1.const_mul (k / (t_f - t₀) ^ k)).smul_const e₀
  have hff_lim : Tendsto (fun t ↦
      -WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
        (gtJacPos (β t) g *ᵥ (desiredVelG (vStar t) (γStar t) - vG t).ofLp)) +
      WithLp.toLp 2 (feedforwardOmega (vx t) (xGoFn t) *ᵥ
        (desiredVelG (vStar t) (γStar t) - vG t).ofLp)) (𝓝[<] t_f) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let Cff : ℝ := 4 * (4 * (β_f + 1) ^ 2 - 1) * g / (β_min - 1) + Cω
    let ffFn : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      -WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
        (gtJacPos (β t) g *ᵥ (desiredVelG (vStar t) (γStar t) - vG t).ofLp)) +
      WithLp.toLp 2 (feedforwardOmega (vx t) (xGoFn t) *ᵥ
        (desiredVelG (vStar t) (γStar t) - vG t).ofLp)
    have hle : ∀ᶠ t in 𝓝[<] t_f,
        ‖ffFn t‖ ≤ (Cff / (c * (t_f - t₀) ^ k) * ‖e₀‖) * (t_f - t) ^ (k - 1) := by
      filter_upwards [ht_ev, hv_lower, hβ_ev, he_eq, hω_bdd] with t ht hvl ⟨hβl, hβu⟩ he hω
      have htpos : 0 < t_f - t := sub_pos.mpr ht
      have hvpos : 0 < vStar t := lt_of_lt_of_le (mul_pos hc htpos) hvl
      have hrt := polar_sqrt_eq hvpos.le (γStar t)
      have hnb : ‖ffFn t‖ ≤ ((4 * (4 * β t ^ 2 - 1) * g / (β t - 1) + Cω) / vStar t) *
          ‖desiredVelG (vStar t) (γStar t) - vG t‖ := by
        have h1 := norm_gtJacVelInv_mul_gtJacPos_add_omega_le (lt_of_lt_of_le hβ_min1 hβl)
          hg.le (polar_ne_zero hvpos _) (by rw [hrt]; exact hω)
          (desiredVelG (vStar t) (γStar t) - vG t)
        rw [hrt] at h1; exact h1
      have he_norm : ‖desiredVelG (vStar t) (γStar t) - vG t‖ =
          ((t_f - t) / (t_f - t₀)) ^ k * ‖e₀‖ := by
        rw [he, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (div_nonneg htpos.le ht₀pos.le) _)]
      rw [he_norm] at hnb
      have hCω0 : 0 ≤ Cω := by
        have h0 : 0 ≤ Cω / vStar t := (abs_nonneg _).trans hω
        rw [le_div_iff₀ hvpos] at h0; simpa using h0
      have hnum_le : 4 * (4 * β t ^ 2 - 1) * g ≤ 4 * (4 * (β_f + 1) ^ 2 - 1) * g :=
        mul_le_mul_of_nonneg_right (by nlinarith [hβl, hβu, hβ_min1]) hg.le
      have hnum0 : 0 ≤ 4 * (4 * β t ^ 2 - 1) * g :=
        mul_nonneg (by nlinarith [hβl, hβ_min1]) hg.le
      have hCff_le : 4 * (4 * β t ^ 2 - 1) * g / (β t - 1) + Cω ≤ Cff := by
        dsimp only [Cff]; gcongr; linarith
      have hdiv_le : (4 * (4 * β t ^ 2 - 1) * g / (β t - 1) + Cω) / vStar t ≤
          Cff / (c * (t_f - t)) := by
        have hCff_pos : 0 ≤ Cff := by
          have : 0 ≤ β t - 1 := by linarith
          have : 0 ≤ 4 * (4 * β t ^ 2 - 1) * g / (β t - 1) + Cω := by positivity
          linarith
        exact (div_le_div_of_nonneg_right hCff_le hvpos.le).trans
          (div_le_div_of_nonneg_left hCff_pos (mul_pos hc htpos) hvl)
      have hnonneg_rhs : 0 ≤ ((t_f - t) / (t_f - t₀)) ^ k * ‖e₀‖ :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg htpos.le ht₀pos.le) _) (norm_nonneg e₀)
      calc ‖ffFn t‖
          ≤ ((4 * (4 * β t ^ 2 - 1) * g / (β t - 1) + Cω) / vStar t) *
              (((t_f - t) / (t_f - t₀)) ^ k * ‖e₀‖) := hnb
        _ ≤ (Cff / (c * (t_f - t))) * (((t_f - t) / (t_f - t₀)) ^ k * ‖e₀‖) :=
            mul_le_mul_of_nonneg_right hdiv_le hnonneg_rhs
        _ = (Cff / (c * (t_f - t₀) ^ k) * ‖e₀‖) * (t_f - t) ^ (k - 1) := by
            rw [Real.div_rpow htpos.le ht₀pos.le, rpow_sub_one_eq htpos]
            have hc0 : c ≠ 0 := hc.ne'; have ht0 : t_f - t ≠ 0 := htpos.ne'
            have ht₀0 : (t_f - t₀) ^ k ≠ 0 := (Real.rpow_pos_of_pos ht₀pos k).ne'
            field_simp
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle
      (by simpa using hpow_k1.const_mul (Cff / (c * (t_f - t₀) ^ k) * ‖e₀‖))
  have hdecomp : (fun t ↦ trackingAccelGDecomp (β t) (βDot t) g k (t_f - t) (xGoFn t) (zGoFn t)
      (vx t) (vz t) (vG t)) = fun t ↦
      ((-(β t * g / Real.sqrt (vx t ^ 2 + vz t ^ 2))) • desiredVelG (vStar t) (γStar t) -
        βDot t • WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
          (gtJacBeta (β t) g (xGoFn t) (zGoFn t) (vx t) (vz t)).ofLp)) +
      (k / (t_f - t)) • (desiredVelG (vStar t) (γStar t) - vG t) +
      (-WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
          (gtJacPos (β t) g *ᵥ (desiredVelG (vStar t) (γStar t) - vG t).ofLp)) +
        WithLp.toLp 2 (feedforwardOmega (vx t) (xGoFn t) *ᵥ
          (desiredVelG (vStar t) (γStar t) - vG t).ofLp)) := by
    ext t i
    have hvd : (WithLp.toLp 2 ![vx t, 0, vz t] : EuclideanSpace ℝ (Fin 3)) =
        desiredVelG (vStar t) (γStar t) := by ext j; simp [desiredVelG_apply, vx, vz]
    simp only [trackingAccelGDecomp_apply, hvd, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply]
  rw [hdecomp]
  simpa using ((hgt_lim.sub hbeta_lim).add hfb_lim).add hff_lim

/-- Corollary of `tendsto_trackingAccelG_last` when `(x_go, z_go, v_x*, v_z*)` satisfies the
gravity-turn residual equations `f_x = 0, f_z = 0` with `x_go > 0`. -/
theorem tendsto_trackingAccelG_last_of_gtRes
    {β βDot γStar vStar xGoFn zGoFn : ℝ → ℝ} {vG : ℝ → EuclideanSpace ℝ (Fin 3)}
    {e₀ : EuclideanSpace ℝ (Fin 3)} {t₀ t_f g k β_f c Mβ : ℝ}
    (ht₀f : t₀ < t_f) (hk : 1 < k) (hβ_f : 1 < β_f) (hg : 0 < g) (hc : 0 < c)
    (hβ_lim : Tendsto β (𝓝[<] t_f) (𝓝 β_f)) (hβDot_bdd : ∀ᶠ t in 𝓝[<] t_f, |βDot t| ≤ Mβ)
    (hγ_lim : Tendsto γStar (𝓝[<] t_f) (𝓝 (-(Real.pi / 2))))
    (hv_lim : Tendsto vStar (𝓝[<] t_f) (𝓝 0))
    (hv_lower : ∀ᶠ t in 𝓝[<] t_f, c * (t_f - t) ≤ vStar t)
    (he_eq : ∀ᶠ t in 𝓝[<] t_f,
      desiredVelG (vStar t) (γStar t) - vG t = ((t_f - t) / (t_f - t₀)) ^ k • e₀)
    (hres : ∀ᶠ t in 𝓝[<] t_f, 0 < xGoFn t ∧
      gtFxResCart (β t) g (xGoFn t)
        (vStar t * Real.cos (γStar t)) (vStar t * Real.sin (γStar t)) = 0 ∧
      gtFzResCart (β t) g (zGoFn t)
        (vStar t * Real.cos (γStar t)) (vStar t * Real.sin (γStar t)) = 0) :
    Tendsto (fun t ↦ trackingAccelGDecomp (β t) (βDot t) g k (t_f - t)
      (xGoFn t) (zGoFn t) (vStar t * Real.cos (γStar t)) (vStar t * Real.sin (γStar t)) (vG t))
      (𝓝[<] t_f) (𝓝 (WithLp.toLp 2 ![0, 0, β_f * g])) := by
  set β_min : ℝ := (1 + β_f) / 2
  have hβ_min1 : 1 < β_min := by grind
  have hβ_ev : ∀ᶠ t in 𝓝[<] t_f, β_min ≤ β t ∧ β t ≤ β_f + 1 :=
    hβ_lim.eventually (Icc_mem_nhds (by grind) (by grind))
  have ht_ev : ∀ᶠ t in 𝓝[<] t_f, t < t_f := eventually_mem_nhdsWithin
  have hden1 : 0 < (2 * β_min - 1) * g := mul_pos (by linarith) hg
  have hden2 : 0 < 2 * (β_min - 1) * g := mul_pos (by linarith) hg
  have hbounds : ∀ᶠ t in 𝓝[<] t_f,
      |vStar t * Real.cos (γStar t) / xGoFn t| ≤ (2 * (β_f + 1) + 1) * g / vStar t ∧
      ‖xGoFn t / vStar t‖ ≤ vStar t / ((2 * β_min - 1) * g) ∧
      ‖zGoFn t / vStar t‖ ≤ vStar t / (2 * (β_min - 1) * g) := by
    filter_upwards [ht_ev, hv_lower, hβ_ev, hres] with t ht hvl ⟨hβl, hβu⟩ ⟨hx, hfx, hfz⟩
    have hvpos : 0 < vStar t := lt_of_lt_of_le (mul_pos hc (sub_pos.mpr ht)) hvl
    have hsq := polar_sq_eq (vStar t) (γStar t); have hrt := polar_sqrt_eq hvpos.le (γStar t)
    obtain ⟨hω, hxb, hzb⟩ := feedforward_bound_of_gtRes (lt_of_lt_of_le hβ_min1 hβl) hg hx
      (polar_ne_zero hvpos _) hfx hfz
    rw [hrt] at hω; rw [hsq] at hxb hzb
    rw [le_div_iff₀ (by linarith)] at hxb hzb
    refine ⟨?_, ?_, ?_⟩
    · exact hω.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg.le)
        hvpos.le)
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
      have hx1 : |xGoFn t| ≤ vStar t ^ 2 / ((2 * β t - 1) * g) := by
        rw [le_div_iff₀ (mul_pos (by linarith) hg)]; nlinarith
      calc |xGoFn t| ≤ vStar t ^ 2 / ((2 * β t - 1) * g) := hx1
        _ ≤ vStar t ^ 2 / ((2 * β_min - 1) * g) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden1 (by nlinarith)
        _ = vStar t / ((2 * β_min - 1) * g) * vStar t := by ring
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
      have hz1 : |zGoFn t| ≤ vStar t ^ 2 / (2 * (β t - 1) * g) := by
        rw [le_div_iff₀ (mul_pos (by linarith) hg)]; nlinarith
      calc |zGoFn t| ≤ vStar t ^ 2 / (2 * (β t - 1) * g) := hz1
        _ ≤ vStar t ^ 2 / (2 * (β_min - 1) * g) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden2 (by nlinarith)
        _ = vStar t / (2 * (β_min - 1) * g) * vStar t := by ring
  refine tendsto_trackingAccelG_last ht₀f hk hβ_f hg hc hβ_lim hβDot_bdd hγ_lim hv_lim hv_lower
    he_eq (hbounds.mono fun _ h ↦ h.1) ?_ ?_
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbounds.mono fun _ h ↦ h.2.1)
      (by simpa using hv_lim.div_const ((2 * β_min - 1) * g))
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbounds.mono fun _ h ↦ h.2.2)
      (by simpa using hv_lim.div_const (2 * (β_min - 1) * g))

/-- Explicit integral formula for each axis of the disturbed Cauchy–Euler error dynamics
`\dot{e}_i + (k / (t_f - t)) e_i = d_i`. -/
theorem cauchyEuler_error_forced_eq {t₀ t_f k : ℝ} (ht₀f : t₀ < t_f) {e_i d_i : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico t₀ t_f,
      HasDerivWithinAt e_i (-(k / (t_f - t)) * e_i t + d_i t) (Set.Ico t₀ t_f) t)
    (hd : ContinuousOn d_i (Set.Ico t₀ t_f)) :
    ∀ t ∈ Set.Ico t₀ t_f,
      e_i t = ((t_f - t) / (t_f - t₀)) ^ k * e_i t₀ +
        (t_f - t) ^ k * ∫ τ in t₀..t, d_i τ / (t_f - τ) ^ k := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht₀t
  · simp [div_self (sub_pos.mpr ht₀f).ne']
  · have hsub : Set.Icc t₀ t ⊆ Set.Ico t₀ t_f := fun τ hτ ↦ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hg_cont : ContinuousOn (fun τ ↦ (t_f - τ) ^ (-k) * e_i τ) (Set.Icc t₀ t) :=
      (continuousOn_tgo_rpow ht.2).mul (fun τ hτ ↦ (he τ (hsub hτ)).continuousWithinAt.mono hsub)
    have hg_deriv : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun s ↦ (t_f - s) ^ (-k) * e_i s)
        (d_i τ / (t_f - τ) ^ k) τ := by
      intro τ hτ; have hτpos : 0 < t_f - τ := sub_pos.mpr (lt_trans hτ.2 ht.2)
      have heτ := (he τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 (lt_trans hτ.2 ht.2)) Set.Ioo_subset_Ico_self)
      have hpτ : HasDerivAt (fun s ↦ (t_f - s) ^ (-k)) (k * (t_f - τ) ^ (-k - 1)) τ := by
        have hd1 : HasDerivAt (fun s ↦ (t_f - s) ^ (-k)) ((-1) * (-k) * (t_f - τ) ^ (-k - 1)) τ :=
          ((hasDerivAt_id τ).const_sub t_f).rpow_const (Or.inl hτpos.ne')
        convert hd1 using 1; ring
      convert hpτ.mul heτ using 1
      rw [rpow_sub_one_eq hτpos, Real.rpow_neg hτpos.le]
      have hτ0 : t_f - τ ≠ 0 := hτpos.ne'
      have hτk0 : (t_f - τ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hτpos k).ne'
      field_simp; ring
    have hint : IntervalIntegrable (fun τ ↦ d_i τ / (t_f - τ) ^ k) MeasureTheory.volume t₀ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht₀t.le <| (hd.mono hsub).div
        (continuousOn_tgo_rpow ht.2) fun τ hτ ↦
          (Real.rpow_pos_of_pos (sub_pos.mpr (hsub hτ).2) k).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀t.le hg_cont hg_deriv hint
    have htpos : 0 < t_f - t := sub_pos.mpr ht.2; have ht₀pos : 0 < t_f - t₀ := sub_pos.mpr ht₀f
    have hmul := congrArg ((t_f - t) ^ k * ·) hftc
    have h1 : (t_f - t) ^ k * ((t_f - t) ^ (-k) * e_i t) = e_i t := by
      rw [← mul_assoc, ← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, one_mul]
    have h2 : (t_f - t) ^ k * ((t_f - t₀) ^ (-k) * e_i t₀) =
        ((t_f - t) / (t_f - t₀)) ^ k * e_i t₀ := by
      rw [← mul_assoc, Real.rpow_neg ht₀pos.le, Real.div_rpow htpos.le ht₀pos.le, div_eq_mul_inv]
    linarith

/-- Uniform disturbance bound `|e_i(t)| ≤ ((t_f - t)/(t_f - t₀))^k |e_i(t₀)| +
((t_f - t)/(k - 1)) d_max` for `k > 1`. -/
theorem cauchyEuler_error_forced_bound {t₀ t_f k dMax : ℝ} (ht₀f : t₀ < t_f) (hk : 1 < k)
    {e_i d_i : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico t₀ t_f,
      HasDerivWithinAt e_i (-(k / (t_f - t)) * e_i t + d_i t) (Set.Ico t₀ t_f) t)
    (hd : ContinuousOn d_i (Set.Ico t₀ t_f)) (hbdd : ∀ t ∈ Set.Ico t₀ t_f, |d_i t| ≤ dMax) :
    ∀ t ∈ Set.Ico t₀ t_f,
      |e_i t| ≤ ((t_f - t) / (t_f - t₀)) ^ k * |e_i t₀| + ((t_f - t) / (k - 1)) * dMax := by
  have hdMax0 : 0 ≤ dMax := (abs_nonneg (d_i t₀)).trans (hbdd t₀ (Set.left_mem_Ico.mpr ht₀f))
  intro t ht; rw [cauchyEuler_error_forced_eq ht₀f he hd t ht]
  have htpos : 0 < t_f - t := sub_pos.mpr ht.2; have ht₀pos : 0 < t_f - t₀ := sub_pos.mpr ht₀f
  have h1 : |((t_f - t) / (t_f - t₀)) ^ k * e_i t₀| = ((t_f - t) / (t_f - t₀)) ^ k * |e_i t₀| := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg htpos.le ht₀pos.le) _)]
  have h2 : |(t_f - t) ^ k * ∫ τ in t₀..t, d_i τ / (t_f - τ) ^ k| ≤
      ((t_f - t) / (k - 1)) * dMax := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg htpos.le _)]
    have hsub : Set.Icc t₀ t ⊆ Set.Ico t₀ t_f := fun τ hτ ↦ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (f := fun τ ↦ d_i τ / (t_f - τ) ^ k) (μ := MeasureTheory.volume) ht.1
    rw [Real.norm_eq_abs] at hnorm
    have hint1 : IntervalIntegrable (fun τ ↦ ‖d_i τ / (t_f - τ) ^ k‖) MeasureTheory.volume t₀ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 <| ((hd.mono hsub).div
        (continuousOn_tgo_rpow ht.2) fun τ hτ ↦
          (Real.rpow_pos_of_pos (sub_pos.mpr (hsub hτ).2) k).ne').norm
    have hint2 : IntervalIntegrable (fun τ ↦ dMax * (t_f - τ) ^ (-k)) MeasureTheory.volume t₀ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (continuousOn_const.mul (continuousOn_tgo_rpow ht.2))
    have hmono := intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun τ hτ ↦ by
      have hτpos : 0 < t_f - τ := sub_pos.mpr (hsub hτ).2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτpos k),
        Real.rpow_neg hτpos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hbdd τ (hsub hτ))
        (inv_nonneg.mpr (Real.rpow_nonneg hτpos.le _))
    have hint_pow : ∫ τ in t₀..t, dMax * (t_f - τ) ^ (-k) =
        dMax * ((t_f - t) ^ (1 - k) / (k - 1) - (t_f - t₀) ^ (1 - k) / (k - 1)) := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      have hdrv : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt (fun s ↦ (t_f - s) ^ (1 - k) / (k - 1))
          ((t_f - τ) ^ (-k)) τ := by
        intro τ hτ; have hτpos : 0 < t_f - τ := sub_pos.mpr (lt_trans hτ.2 ht.2)
        have hd1 : HasDerivAt (fun s ↦ (t_f - s) ^ (1 - k))
            ((-1 : ℝ) * (1 - k) * (t_f - τ) ^ ((1 - k) - 1)) τ :=
          ((hasDerivAt_id τ).const_sub t_f).rpow_const (Or.inl hτpos.ne')
        convert hd1.div_const (k - 1) using 1
        have hk1 : k - 1 ≠ 0 := by linarith
        have hexp : (1 - k) - 1 = -k := by ring
        rw [hexp]; field_simp; ring
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((continuousOn_tgo_rpow ht.2).div_const _) hdrv
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (continuousOn_tgo_rpow ht.2))
    have hsub_le : (t_f - t) ^ (1 - k) / (k - 1) - (t_f - t₀) ^ (1 - k) / (k - 1) ≤
        (t_f - t) ^ (1 - k) / (k - 1) := by
      have : 0 ≤ (t_f - t₀) ^ (1 - k) / (k - 1) :=
        div_nonneg (Real.rpow_nonneg ht₀pos.le _) (by linarith)
      linarith
    have hfin : (t_f - t) ^ k * (dMax * ((t_f - t) ^ (1 - k) / (k - 1))) =
        ((t_f - t) / (k - 1)) * dMax := by
      have hsum : (t_f - t) ^ k * (t_f - t) ^ (1 - k) = t_f - t := by
        rw [← Real.rpow_add htpos]; simp [add_sub_cancel, Real.rpow_one]
      calc (t_f - t) ^ k * (dMax * ((t_f - t) ^ (1 - k) / (k - 1)))
          = ((t_f - t) ^ k * (t_f - t) ^ (1 - k)) / (k - 1) * dMax := by ring
        _ = ((t_f - t) / (k - 1)) * dMax := by rw [hsum]
    calc (t_f - t) ^ k * |∫ τ in t₀..t, d_i τ / (t_f - τ) ^ k|
        ≤ (t_f - t) ^ k * ∫ τ in t₀..t, ‖d_i τ / (t_f - τ) ^ k‖ :=
          mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg htpos.le _)
      _ ≤ (t_f - t) ^ k * ∫ τ in t₀..t, dMax * (t_f - τ) ^ (-k) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg htpos.le _)
      _ = (t_f - t) ^ k * (dMax * ((t_f - t) ^ (1 - k) / (k - 1) -
            (t_f - t₀) ^ (1 - k) / (k - 1))) := by rw [hint_pow]
      _ ≤ (t_f - t) ^ k * (dMax * ((t_f - t) ^ (1 - k) / (k - 1))) := by gcongr
      _ = ((t_f - t) / (k - 1)) * dMax := hfin
  have ha := abs_add_le (((t_f - t) / (t_f - t₀)) ^ k * e_i t₀)
    ((t_f - t) ^ k * ∫ τ in t₀..t, d_i τ / (t_f - τ) ^ k)
  linarith [ha, h1, h2]

/-- Convergence `e_i(t) → 0` as `t → t_f⁻` under bounded disturbances when `k > 1`. -/
theorem tendsto_cauchyEuler_error_forced_zero {t₀ t_f k dMax : ℝ} (ht₀f : t₀ < t_f) (hk : 1 < k)
    {e_i d_i : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico t₀ t_f,
      HasDerivWithinAt e_i (-(k / (t_f - t)) * e_i t + d_i t) (Set.Ico t₀ t_f) t)
    (hd : ContinuousOn d_i (Set.Ico t₀ t_f)) (hbdd : ∀ t ∈ Set.Ico t₀ t_f, |d_i t| ≤ dMax) :
    Tendsto e_i (𝓝[<] t_f) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsub := tendsto_tgo_zero t_f
  have hdiv : Tendsto (fun t ↦ (t_f - t) / (t_f - t₀)) (𝓝[<] t_f) (𝓝 0) := by
    simpa using hsub.div_const (t_f - t₀)
  have h1 : Tendsto (fun t ↦ ((t_f - t) / (t_f - t₀)) ^ k * |e_i t₀|) (𝓝[<] t_f) (𝓝 0) := by
    simpa using (hdiv.rpow_const_nhds_zero (by linarith)).mul_const |e_i t₀|
  have h2 : Tendsto (fun t ↦ ((t_f - t) / (k - 1)) * dMax) (𝓝[<] t_f) (𝓝 0) := by
    simpa using (hsub.div_const (k - 1)).mul_const dMax
  have hle : ∀ᶠ t in 𝓝[<] t_f, ‖e_i t‖ ≤
      ((t_f - t) / (t_f - t₀)) ^ k * |e_i t₀| + ((t_f - t) / (k - 1)) * dMax := by
    filter_upwards [Ico_mem_nhdsLT ht₀f] with t ht
    rw [Real.norm_eq_abs]; exact cauchyEuler_error_forced_bound ht₀f hk he hd hbdd t ht
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle
    (by simpa using h1.add h2)

/-- Residual bound on the feedback term `(k / (t_f - t)) |e_i(t)|` under bounded disturbances. -/
theorem cauchyEuler_error_forced_feedback_bound {t₀ t_f k dMax : ℝ} (ht₀f : t₀ < t_f)
    (hk : 1 < k) {e_i d_i : ℝ → ℝ}
    (he : ∀ t ∈ Set.Ico t₀ t_f,
      HasDerivWithinAt e_i (-(k / (t_f - t)) * e_i t + d_i t) (Set.Ico t₀ t_f) t)
    (hd : ContinuousOn d_i (Set.Ico t₀ t_f)) (hbdd : ∀ t ∈ Set.Ico t₀ t_f, |d_i t| ≤ dMax) :
    ∀ t ∈ Set.Ico t₀ t_f,
      (k / (t_f - t)) * |e_i t| ≤
        k * (t_f - t) ^ (k - 1) / (t_f - t₀) ^ k * |e_i t₀| + (k / (k - 1)) * dMax := by
  intro t ht
  have htpos : 0 < t_f - t := sub_pos.mpr ht.2; have ht₀pos : 0 < t_f - t₀ := sub_pos.mpr ht₀f
  calc (k / (t_f - t)) * |e_i t|
      ≤ (k / (t_f - t)) *
          (((t_f - t) / (t_f - t₀)) ^ k * |e_i t₀| + ((t_f - t) / (k - 1)) * dMax) :=
        mul_le_mul_of_nonneg_left (cauchyEuler_error_forced_bound ht₀f hk he hd hbdd t ht)
          (by positivity)
    _ = k * (t_f - t) ^ (k - 1) / (t_f - t₀) ^ k * |e_i t₀| + (k / (k - 1)) * dMax := by
        rw [Real.div_rpow htpos.le ht₀pos.le, rpow_sub_one_eq htpos]
        have ht0 : t_f - t ≠ 0 := htpos.ne'; field_simp

/-- Exact nonzero feedback bias `(k / (k - 1)) d₀` under a constant disturbance `d₀ ≠ 0`. -/
theorem counterexample_prop5_feedback_bias {t₀ t_f k d₀ : ℝ} (ht₀f : t₀ < t_f) (hk : 1 < k)
    (hd₀ : d₀ ≠ 0) :
    let e_i : ℝ → ℝ := fun t ↦ ((t_f - t) / (k - 1)) * d₀
    (∀ t ∈ Set.Ico t₀ t_f,
      HasDerivWithinAt e_i (-(k / (t_f - t)) * e_i t + d₀) (Set.Ico t₀ t_f) t) ∧
    Tendsto e_i (𝓝[<] t_f) (𝓝 0) ∧
    ¬ Tendsto (fun t ↦ (k / (t_f - t)) * e_i t) (𝓝[<] t_f) (𝓝 0) := by
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · have htpos : t_f - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hk1 : k - 1 ≠ 0 := by linarith
    convert (((hasDerivAt_id t).const_sub t_f).div_const (k - 1)).mul_const d₀ |>.hasDerivWithinAt
      using 1
    · ext s; simp [id]
    · field_simp; ring
  · simpa using ((tendsto_tgo_zero t_f).div_const (k - 1)).mul_const d₀
  · have hev : ∀ᶠ t in 𝓝[<] t_f, (k / (t_f - t)) * (((t_f - t) / (k - 1)) * d₀) =
        (k / (k - 1)) * d₀ := by
      filter_upwards [Ico_mem_nhdsLT ht₀f] with t ht
      have htpos : t_f - t ≠ 0 := (sub_pos.mpr ht.2).ne'; field_simp
    rw [tendsto_congr' hev, tendsto_const_nhds_iff]
    have hk0 : k ≠ 0 := by linarith
    have hk1 : k - 1 ≠ 0 := by linarith
    simp [div_eq_zero_iff, hk0, hk1, hd₀]

/-- Exact derivative of the time-varying thrust-to-weight profile `β(t) = C_β T_max / (m(t) g)`
in terms of `ṁ(t)`. -/
theorem hasDerivAt_timeVaryingBeta_of_hasDerivAt {m : ℝ → ℝ} {cBeta tMax m' g t : ℝ}
    (hm : HasDerivAt m m' t) (hm_ne : m t ≠ 0) (hg_ne : g ≠ 0) :
    HasDerivAt (fun τ ↦ timeVaryingBeta cBeta tMax (m τ) g)
      (-(cBeta * tMax / (m t ^ 2 * g)) * m') t := by
  have hinv := (hm.mul_const g).inv (mul_ne_zero hm_ne hg_ne)
  convert hinv.const_mul (cBeta * tMax) using 1
  · ext τ; simp [timeVaryingBeta_apply, div_eq_mul_inv]
  · field_simp

/-- Approximate rate `β̇ ≈ β² g / c` along the gravity-turn mass-depletion law
`ṁ = -β m g / c`. -/
theorem hasDerivAt_timeVaryingBeta {m : ℝ → ℝ} {cBeta tMax g c t : ℝ}
    (hm_pos : 0 < m t) (hg_pos : 0 < g) (hc_pos : 0 < c)
    (hm : HasDerivAt m (-(timeVaryingBeta cBeta tMax (m t) g * m t * g / c)) t) :
    HasDerivAt (fun τ ↦ timeVaryingBeta cBeta tMax (m τ) g)
      (timeVaryingBetaDotApprox (timeVaryingBeta cBeta tMax (m t) g) g c) t := by
  convert hasDerivAt_timeVaryingBeta_of_hasDerivAt hm hm_pos.ne' hg_pos.ne' using 1
  simp only [timeVaryingBeta_apply, timeVaryingBetaDotApprox_apply]
  field_simp [hm_pos.ne', hg_pos.ne', hc_pos.ne']

end StabilityAndConvergence

end Papers.arxiv_2409_01465
