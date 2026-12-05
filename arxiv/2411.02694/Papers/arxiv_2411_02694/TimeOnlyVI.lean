module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v1),
   https://arxiv.org/abs/2411.02694v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.TimeOnlyModel
public import PaperLib.Optimization.FirstOrder.StochasticVI
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Stochastic Variational Inequality Estimation and Sublinear Convergence Under Time Uncertainty

Formalization of the monotone variational inequality (VI) stochastic estimation scheme, strong
monotonicity, second-moment bounds, sublinear $O(1/k)$ mean-squared error convergence, continuity
limit scaling, and infinite-horizon i.i.d. trajectory witness for discrete-time point processes
under unit-time uncertainty (Section 4.3 and Appendix B.1 of Cheng, Gong, and Xie,
`arXiv:2411.02694v1`):

1. **Conceptual $L^2$ loss and monotone VI vector fields**: per-trajectory conceptual $L^2$ loss
   `timeOnlyVIL2Loss`, empirical loss `timeOnlyAvgVIL2Loss`, single-trajectory VI operator
   `timeOnlyVIField`, empirical batch VI operator `timeOnlyAvgVIField`, population VI operator
   `timeOnlyPopVIField`, and exact root identity `timeOnlyPopVIField_zStar_eq_zero` at `zStar`.
2. **Strong monotonicity of the population VI operator**: modulus `viMonotoneKappa` and proof that
   `timeOnlyPopVIField` is `viMonotoneKappa`-strongly monotone on `Θ_K`
   (`isStronglyMonotoneOperatorOn_timeOnlyPopVIField`).
3. **First- and second-moment bounds on the per-trajectory VI operator**: bound constant
   `viBoundC`, auxiliary positive part `timeOnlyG1`, norm bound `norm_timeOnlyG1_le`, per-sample
   second-moment bound `integral_norm_sq_timeOnlyVIField_le`, and population norm bound
   `norm_timeOnlyPopVIField_le_two_mul`.
4. **Sublinear $O(1/k)$ convergence on i.i.d. trajectories**: finite-support trajectory
   independence decoupling (`stochasticProjectedVI_iid_fintype_mse_le`), concrete stochastic VI
   iterates (`stochasticVIIterates`, `timeOnlyVIIterates`), and sublinear $O(1/k)$ parameter
   recovery (`timeOnlyVIConvergence`) on any probability space carrying i.i.d. trajectories.
5. **Continuity-limit scaling and GD denominator comparison**: small-step simplification
   `viBoundC_of_small_step`, $O(h^2)$ scaling limits `tendsto_viMonotoneKappa_div_sq` and
   `tendsto_gdStrongConvexKappa_div_sq`, $O(h^{-2})$ sample-complexity ratio
   `tendsto_viScalingRatio`, and extra GD denominator factor bounds `one_div_lt_gdExtraFactor` and
   `tendsto_gdExtraFactor`.
6. **Non-vacuity witness**: genuine infinite-horizon i.i.d. Bernoulli trajectory space via
   `Measure.infinitePi` (`exists_timeOnlyVIConvergence_witness`) jointly satisfying all hypotheses
   of expected MLE strong convexity, VI strong monotonicity, and $O(1/k)$ convergence.

## Main declarations

- **VI losses & fields**: `timeOnlyVIL2Loss`, `timeOnlyAvgVIL2Loss`, `timeOnlyVIField`,
  `timeOnlyAvgVIField`, `timeOnlyPopVIField`, `timeOnlyPopVIField_zStar_eq_zero`.
- **Strong monotonicity**: `exp_neg_mul_sq_le_glmLink_sub_mul`, `viMonotoneKappa`,
  `viMonotoneKappa_pos`, `isStronglyMonotoneOperatorOn_timeOnlyPopVIField`.
- **Moment bounds**: `viBoundC`, `viBoundC_nonneg`, `timeOnlyG1`, `norm_timeOnlyG1_le`,
  `integral_norm_sq_timeOnlyVIField_le`, `norm_timeOnlyPopVIField_le_two_mul`.
- **Stochastic VI convergence**: `stochasticVIIterates`,
  `stochasticProjectedVI_iid_fintype_mse_le`, `timeOnlyVIIterates`, `timeOnlyVIConvergence`.
- **Continuity-limit scaling**: `viBoundC_of_small_step`, `viMonotoneKappaCont`,
  `gdStrongConvexKappaCont`, `tendsto_viMonotoneKappa_div_sq`,
  `tendsto_gdStrongConvexKappa_div_sq`, `tendsto_viScalingRatio`, `one_div_lt_gdExtraFactor`,
  `tendsto_gdExtraFactor`.
- **Witness**: `exists_timeOnlyVIConvergence_witness`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
- Section 4.3, `\label{eq:G(zstar)=0}`:
  `timeOnlyVIL2Loss`, `timeOnlyAvgVIL2Loss`, `timeOnlyVIField`, `timeOnlyAvgVIField`,
  `timeOnlyPopVIField`, `timeOnlyPopVIField_zStar_eq_zero`, `timeOnlyVIIterates`.
- Section 4.3 & Appendix B.1, `\label{eq:def-kappa-VI}`:
  `viMonotoneKappa`, `isStronglyMonotoneOperatorOn_timeOnlyPopVIField`.
- Appendix B.1, `\label{eq:claim-bound-Eyi-proof(i)}`:
  `viBoundC`, `timeOnlyG1`, `norm_timeOnlyG1_le`, `integral_norm_sq_timeOnlyVIField_le`,
  `norm_timeOnlyPopVIField_le_two_mul`.
- Section 4.3 & Appendix B.1, `\label{thm:VI-convergence}`:
  `stochasticProjectedVI_iid_fintype_mse_le`, `timeOnlyVIConvergence`.
- Section 4.3, `\label{rk:cont-limit-scaling}`: `viBoundC_of_small_step`,
  `tendsto_viMonotoneKappa_div_sq`, `tendsto_gdStrongConvexKappa_div_sq`,
  `tendsto_viScalingRatio`, `one_div_lt_gdExtraFactor`, `tendsto_gdExtraFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02694

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### 1. Conceptual $L^2$ Loss, Monotone VI Fields, and Population Root Identity -/

section VIFieldsAndRoot

/-- Conceptual single-trajectory $L^2$ loss
`ℓ_{VI}(z) = (1 / (2 * h)) * ∑_{t < N} (φ(h Λ_t(z)) - y_t) ^ 2`. -/
noncomputable def timeOnlyVIL2Loss {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  (1 / (2 * h)) * ∑ t : Fin N,
    (glmLink (h * timeOnlyParamIntensity μ y z t) - boolToReal (y (horizonIdx t))) ^ 2

/-- Definitional unfolding of `timeOnlyVIL2Loss`. -/
lemma timeOnlyVIL2Loss_def {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyVIL2Loss h μ y z = (1 / (2 * h)) * ∑ t : Fin N,
      (glmLink (h * timeOnlyParamIntensity μ y z t) - boolToReal (y (horizonIdx t))) ^ 2 := by
  unfold timeOnlyVIL2Loss; rfl

/-- Multi-trajectory empirical conceptual $L^2$ loss
`L_{VI}(z) = (1 / M) * ∑_{m < M} ℓ_{VI}^{(m)}(z)`. -/
noncomputable def timeOnlyAvgVIL2Loss {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, timeOnlyVIL2Loss h μ (ys m) z

/-- Definitional unfolding of `timeOnlyAvgVIL2Loss`. -/
lemma timeOnlyAvgVIL2Loss_def {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyAvgVIL2Loss h μ ys z =
      (1 / (M : ℝ)) * ∑ m : Fin M, timeOnlyVIL2Loss h μ (ys m) z := by
  unfold timeOnlyAvgVIL2Loss; rfl

/-- Single-trajectory monotone variational inequality vector field
`Ĝ(z) = ∑_{t < N} (φ(h Λ_t(z)) - y_t) • η_t`. -/
noncomputable def timeOnlyVIField {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  ∑ t : Fin N,
    (glmLink (h * timeOnlyParamIntensity μ y z t) - boolToReal (y (horizonIdx t))) •
      timeOnlyEta t y

/-- Definitional unfolding of `timeOnlyVIField`. -/
lemma timeOnlyVIField_def {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyVIField h μ y z = ∑ t : Fin N,
      (glmLink (h * timeOnlyParamIntensity μ y z t) - boolToReal (y (horizonIdx t))) •
        timeOnlyEta t y := by
  unfold timeOnlyVIField; rfl

/-- Multi-trajectory empirical VI vector field `Ĝ(z) = (1 / M) • ∑_{m < M} Ĝ^{(m)}(z)`. -/
noncomputable def timeOnlyAvgVIField {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  (1 / (M : ℝ)) • ∑ m : Fin M, timeOnlyVIField h μ (ys m) z

/-- Definitional unfolding of `timeOnlyAvgVIField`. -/
lemma timeOnlyAvgVIField_def {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyAvgVIField h μ ys z = (1 / (M : ℝ)) • ∑ m : Fin M, timeOnlyVIField h μ (ys m) z := by
  unfold timeOnlyAvgVIField; rfl

/-- Population VI vector field `G(z) = 𝔼[Ĝ(z)]` under the true Bernoulli trajectory measure. -/
noncomputable def timeOnlyPopVIField {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  ∫ y, timeOnlyVIField h μ y z ∂H.measure

/-- Definitional unfolding of `timeOnlyPopVIField`. -/
lemma timeOnlyPopVIField_def {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyPopVIField H z = ∫ y, timeOnlyVIField h μ y z ∂H.measure := by
  unfold timeOnlyPopVIField; rfl

/-- At the true kernel parameter `zStar`, the population VI operator vanishes: `G(zStar) = 0`. -/
theorem timeOnlyPopVIField_zStar_eq_zero {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar) :
    timeOnlyPopVIField H.toPhysicalTrueIntensity zStar = 0 := by
  rw [timeOnlyPopVIField_def]
  simp_rw [timeOnlyVIField_def]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hsub : (fun y ↦
      (glmLink (h * timeOnlyParamIntensity μ y zStar t) - boolToReal (y (horizonIdx t))) •
        timeOnlyEta t y) =
      fun y ↦ glmLink (h * ΛStar (horizonIdx t) y) • timeOnlyEta t y -
        boolToReal (y (horizonIdx t)) • timeOnlyEta t y := by
    ext y p; simp [sub_smul, H.horizon_eq_zStar t y]
  rw [hsub, integral_sub Integrable.of_finite Integrable.of_finite,
    H.toPhysicalTrueIntensity.measure_def,
    integral_boolToReal_smul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg (horizonIdx t)
      (fun y ↦ timeOnlyEta t y) (fun _ _ hy ↦ timeOnlyEta_causal t hy), sub_self]

end VIFieldsAndRoot

/-! ### 2. Strong Monotonicity of the Population VI Operator -/

section VIStrongMonotonicity

/-- Mean-value lower bound `exp(-β) * (x - x') ^ 2 ≤ (glmLink x - glmLink x') * (x - x')` for any
`x, x' ≤ β`. -/
lemma exp_neg_mul_sq_le_glmLink_sub_mul {β x x' : ℝ} (hx : x ≤ β) (hx' : x' ≤ β) :
    Real.exp (-β) * (x - x') ^ 2 ≤ (glmLink x - glmLink x') * (x - x') := by
  have hderiv : ∀ u : ℝ, HasDerivAt glmLink (Real.exp (-u)) u := fun u ↦ by
    have he : HasDerivAt (fun v ↦ Real.exp (-v)) (-Real.exp (-u)) u :=
      (hasDerivAt_id u).neg.exp.congr_deriv (by dsimp; ring)
    exact ((hasDerivAt_const u (1 : ℝ)).sub he).congr_deriv (by ring)
  have hordered : ∀ a b : ℝ, a < b → b ≤ β →
      Real.exp (-β) * (b - a) ^ 2 ≤ (glmLink b - glmLink a) * (b - a) := by
    intro a b hab hb
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope glmLink (fun u ↦ Real.exp (-u)) hab
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hderiv u)
    have hexp_le : Real.exp (-β) ≤ Real.exp (-c) :=
      Real.exp_le_exp.mpr (by linarith [hc.2, hb])
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [hslope] at hexp_le
    have hmul := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg (b - a))
    have hdiv : (glmLink b - glmLink a) / (b - a) * (b - a) ^ 2 =
        (glmLink b - glmLink a) * (b - a) := by field_simp [hba.ne']
    linarith
  rcases lt_trichotomy x' x with hlt | rfl | hgt
  · exact hordered x' x hlt hx
  · simp
  · have hswap := hordered x x' hgt hx'
    linarith [show (x' - x) ^ 2 = (x - x') ^ 2 by ring,
      show (glmLink x' - glmLink x) * (x' - x) = (glmLink x - glmLink x') * (x - x') by ring]

/-- Strong monotonicity modulus `κ = exp(-h * b) * b * h ^ 2 * exp(-B * (h * N'))` of the
population VI operator `G` on `Θ_K`. -/
noncomputable def viMonotoneKappa (h b B : ℝ) (N' : ℕ) : ℝ :=
  Real.exp (-h * b) * b * h ^ 2 * Real.exp (-B * (h * (N' : ℝ)))

/-- Definitional unfolding of `viMonotoneKappa`. -/
lemma viMonotoneKappa_def (h b B : ℝ) (N' : ℕ) :
    viMonotoneKappa h b B N' =
      Real.exp (-h * b) * b * h ^ 2 * Real.exp (-B * (h * (N' : ℝ))) := by
  unfold viMonotoneKappa; rfl

/-- Strict positivity of `viMonotoneKappa` whenever `0 < h` and `0 < b`. -/
lemma viMonotoneKappa_pos {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (B : ℝ) (N' : ℕ) :
    0 < viMonotoneKappa h b B N' := by
  rw [viMonotoneKappa_def]; positivity

private lemma viMonotoneKappa_le_exp_mul_rho {h : ℝ} (hh : 0 < h) (b B : ℝ) (N' : ℕ) :
    viMonotoneKappa h b B N' ≤ Real.exp (-h * B) * h * etaPositivityRho h b B N' := by
  rw [viMonotoneKappa_def, etaPositivityRho_def]
  have hexp_prod : Real.exp (-h * B) * Real.exp (-h * B * ((N' : ℝ) - 1)) =
      Real.exp (-B * (h * (N' : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  have hlink_ge : h * b * Real.exp (-h * b) ≤ 1 - Real.exp (-h * b) := by
    have hm := mul_exp_neg_le_glmLink (h * b)
    rwa [glmLink_apply, show -(h * b) = -h * b by ring] at hm
  calc Real.exp (-h * b) * b * h ^ 2 * Real.exp (-B * (h * (N' : ℝ)))
      = h * (h * b * Real.exp (-h * b)) * Real.exp (-B * (h * (N' : ℝ))) := by ring
    _ ≤ h * (1 - Real.exp (-h * b)) * Real.exp (-B * (h * (N' : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlink_ge hh.le) (Real.exp_pos _).le
    _ = Real.exp (-h * B) * h *
          ((1 - Real.exp (-h * b)) * Real.exp (-h * B * ((N' : ℝ) - 1))) := by
        rw [← hexp_prod]; ring

/-- Inner-product representation of `(G z - G z')` against `w` as a trajectory expectation. -/
lemma inner_sub_timeOnlyPopVIField_eq {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (z z' w : EuclideanSpace ℝ (Fin N × Fin N')) :
    inner ℝ (timeOnlyPopVIField H z - timeOnlyPopVIField H z') w =
      ∫ y, (∑ t : Fin N,
        (glmLink (h * timeOnlyParamIntensity μ y z t) -
          glmLink (h * timeOnlyParamIntensity μ y z' t)) *
          inner ℝ (timeOnlyEta t y) w) ∂H.measure := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N × Fin N')) w
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin N × Fin N'), inner ℝ u w = L u :=
    fun u ↦ real_inner_comm w u
  rw [hL_apply, map_sub, timeOnlyPopVIField_def, timeOnlyPopVIField_def,
    ← L.integral_comp_comm Integrable.of_finite, ← L.integral_comp_comm Integrable.of_finite,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← map_sub, ← hL_apply, timeOnlyVIField_def, timeOnlyVIField_def, ← Finset.sum_sub_distrib,
    sum_inner]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← sub_smul, real_inner_smul_left]; ring

/-- Under `PhysicalIntensityAssumption`, `timeOnlyPopVIField` is `viMonotoneKappa h b B N'`-strongly
monotone on `Θ_K`. -/
theorem isStronglyMonotoneOperatorOn_timeOnlyPopVIField {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar) :
    GameTheory.IsStronglyMonotoneOperatorOn Θ_K (viMonotoneKappa h b B N')
      (timeOnlyPopVIField H.toPhysicalTrueIntensity) := by
  intro z hz z' hz'
  rw [inner_sub_timeOnlyPopVIField_eq]
  have hpt : ∀ y : Fin (N' + N) → Bool,
      Real.exp (-h * B) * h * (∑ t : Fin N, (inner ℝ (timeOnlyEta t y) (z - z')) ^ 2) ≤
        ∑ t : Fin N, (glmLink (h * timeOnlyParamIntensity μ y z t) -
          glmLink (h * timeOnlyParamIntensity μ y z' t)) *
          inner ℝ (timeOnlyEta t y) (z - z') := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hz_le : h * timeOnlyParamIntensity μ y z t ≤ h * B :=
      mul_le_mul_of_nonneg_left (H.paramIntensity_mem_Icc hz t y).2 H.h_pos.le
    have hz'_le : h * timeOnlyParamIntensity μ y z' t ≤ h * B :=
      mul_le_mul_of_nonneg_left (H.paramIntensity_mem_Icc hz' t y).2 H.h_pos.le
    have hmvt := exp_neg_mul_sq_le_glmLink_sub_mul (β := h * B) hz_le hz'_le
    have hdiff : h * timeOnlyParamIntensity μ y z t - h * timeOnlyParamIntensity μ y z' t =
        h * inner ℝ (timeOnlyEta t y) (z - z') := by
      rw [← mul_sub, timeOnlyParamIntensity_sub]
    rw [hdiff] at hmvt
    have hmul := mul_le_mul_of_nonneg_right hmvt (inv_nonneg.mpr H.h_pos.le)
    have hid1 : Real.exp (-(h * B)) * (h * inner ℝ (timeOnlyEta t y) (z - z')) ^ 2 * h⁻¹ =
        Real.exp (-h * B) * h * (inner ℝ (timeOnlyEta t y) (z - z')) ^ 2 := by
      rw [show -(h * B) = -h * B by ring]; field_simp [H.h_pos.ne']
    have hid2 : (glmLink (h * timeOnlyParamIntensity μ y z t) -
          glmLink (h * timeOnlyParamIntensity μ y z' t)) *
        (h * inner ℝ (timeOnlyEta t y) (z - z')) * h⁻¹ =
        (glmLink (h * timeOnlyParamIntensity μ y z t) -
          glmLink (h * timeOnlyParamIntensity μ y z' t)) *
          inner ℝ (timeOnlyEta t y) (z - z') := by field_simp [H.h_pos.ne']
    linarith
  have hint := integral_mono (μ := H.toPhysicalTrueIntensity.measure)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul] at hint
  have heta := etaPositivityRho_mul_norm_sq_le_integral H.toPhysicalTrueIntensity (z - z')
  have hκ := viMonotoneKappa_le_exp_mul_rho H.h_pos b B N'
  calc viMonotoneKappa h b B N' * ‖z - z'‖ ^ 2
      ≤ (Real.exp (-h * B) * h * etaPositivityRho h b B N') * ‖z - z'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hκ (sq_nonneg _)
    _ = (Real.exp (-h * B) * h) * (etaPositivityRho h b B N' * ‖z - z'‖ ^ 2) := by ring
    _ ≤ (Real.exp (-h * B) * h) *
          ∫ y, (∑ t : Fin N, (inner ℝ (timeOnlyEta t y) (z - z')) ^ 2)
            ∂H.toPhysicalTrueIntensity.measure :=
        mul_le_mul_of_nonneg_left heta (mul_nonneg (Real.exp_pos _).le H.h_pos.le)
    _ ≤ _ := hint

end VIStrongMonotonicity

/-! ### 3. Norm and Second-Moment Bounds on the VI Operator -/

section VIBoundedness

/-- Second-moment and coercivity bound constant
`C = min (B * (h * N + h * N')) (N + N')` (`= min (h * B) 1 * (N + N')`). -/
noncomputable def viBoundC (h B : ℝ) (N N' : ℕ) : ℝ :=
  min (B * (h * (N : ℝ) + h * (N' : ℝ))) ((N : ℝ) + (N' : ℝ))

/-- Definitional unfolding of `viBoundC`. -/
lemma viBoundC_def (h B : ℝ) (N N' : ℕ) :
    viBoundC h B N N' = min (B * (h * (N : ℝ) + h * (N' : ℝ))) ((N : ℝ) + (N' : ℝ)) := by
  unfold viBoundC; rfl

/-- Factorization `viBoundC h B N N' = min (h * B) 1 * (N + N')`. -/
lemma viBoundC_eq_min_mul (h B : ℝ) (N N' : ℕ) :
    viBoundC h B N N' = min (h * B) 1 * ((N : ℝ) + (N' : ℝ)) := by
  rw [viBoundC_def, min_mul_of_nonneg _ _ (by positivity)]
  congr 1 <;> ring

/-- Nonnegativity of `viBoundC` whenever `0 ≤ h` and `0 ≤ B`. -/
lemma viBoundC_nonneg {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (N N' : ℕ) :
    0 ≤ viBoundC h B N N' := by
  rw [viBoundC_eq_min_mul]; positivity

private lemma norm_sum_sq_eq_sum_norm_sq_of_orth {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (v : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (v i)
  · exact fun j hj hji ↦ horth i hi j hj hji.symm
  · exact fun hni ↦ absurd hi hni

/-- Expected indicator upper bound `𝔼[y_s] ≤ min (h * B) 1` at every grid index `s`. -/
lemma integral_boolToReal_le_min {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (s : Fin (N' + N)) :
    (∫ y, boolToReal (y s) ∂H.measure) ≤ min (h * B) 1 := by
  have heq : (∫ y, boolToReal (y s) ∂H.measure) =
      ∫ y, glmLink (h * ΛStar s y) ∂H.measure := by
    have h1 := integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg s
      (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
    simpa [H.measure_def] using h1
  rw [heq]
  have hpt : ∀ y, glmLink (h * ΛStar s y) ≤ min (h * B) 1 := fun y ↦
    (monotone_glmLink (mul_le_mul_of_nonneg_left (H.mem_Icc_everywhere s y).2 H.h_pos.le)).trans
      (glmLink_le_min_one (h * B))
  exact (integral_mono Integrable.of_finite (integrable_const _) hpt).trans (by simp)

/-- Expected sum of lag indicators `𝔼[∑_{t < N} ∑_{l < N'} y_{t - (l + 1)}] ≤ N * N' * min (h B) 1`.
-/
lemma integral_sum_lag_boolToReal_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) :
    (∫ y, (∑ t : Fin N, ∑ l : Fin N', boolToReal (y (lagSourceIdx t l))) ∂H.measure) ≤
      (N : ℝ) * (N' : ℝ) * min (h * B) 1 := by
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hstep : (∑ t : Fin N, ∫ y, (∑ l : Fin N', boolToReal (y (lagSourceIdx t l))) ∂H.measure) ≤
      ∑ _t : Fin N, ∑ _l : Fin N', min (h * B) 1 := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    exact Finset.sum_le_sum fun l _ ↦ integral_boolToReal_le_min H (lagSourceIdx t l)
  refine hstep.trans ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring_nf; rfl

/-- Positive link part `G_1(z) = 𝔼[∑_{t < N} φ(h Λ_t(z)) • η_t]` of `timeOnlyPopVIField`. -/
noncomputable def timeOnlyG1 {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  ∫ y, (∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y) ∂H.measure

/-- Definitional unfolding of `timeOnlyG1`. -/
lemma timeOnlyG1_def {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyG1 H z = ∫ y,
      (∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y) ∂H.measure := by
  unfold timeOnlyG1; rfl

private lemma integral_sum_glmLink_sq_norm_eta_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    {z : EuclideanSpace ℝ (Fin N × Fin N')} (hz : z ∈ Θ_K) :
    (∫ y, (∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) ^ 2 *
        ‖timeOnlyEta t y‖ ^ 2) ∂H.toPhysicalTrueIntensity.measure) ≤
      (viBoundC h B N N') ^ 2 := by
  set m := min (h * B) 1
  have hm_nn : 0 ≤ m := le_min (mul_nonneg H.h_pos.le H.toPhysicalTrueIntensity.B_pos.le)
    zero_le_one
  have hm_le_one : m ≤ 1 := min_le_right _ _
  have hpt : ∀ y : Fin (N' + N) → Bool,
      (∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) ^ 2 * ‖timeOnlyEta t y‖ ^ 2) ≤
        m ^ 2 * (∑ t : Fin N, ∑ l : Fin N', boolToReal (y (lagSourceIdx t l))) := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hbB := H.paramIntensity_mem_Icc hz t y
    have hφ_nn : 0 ≤ glmLink (h * timeOnlyParamIntensity μ y z t) :=
      glmLink_nonneg_of_nonneg (mul_nonneg H.h_pos.le (H.b_pos.le.trans hbB.1))
    have hφ_le : glmLink (h * timeOnlyParamIntensity μ y z t) ≤ m :=
      (monotone_glmLink (mul_le_mul_of_nonneg_left hbB.2 H.h_pos.le)).trans
        (glmLink_le_min_one (h * B))
    rw [norm_sq_timeOnlyEta]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφ_nn hφ_le 2)
      (Finset.sum_nonneg fun l _ ↦ boolToReal_nonneg _)
  have hint := integral_mono (μ := H.toPhysicalTrueIntensity.measure)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul] at hint
  have hlag := integral_sum_lag_boolToReal_le H.toPhysicalTrueIntensity
  have hm_cube : m ^ 2 * ((N : ℝ) * (N' : ℝ) * m) ≤ (viBoundC h B N N') ^ 2 := by
    rw [viBoundC_eq_min_mul]
    change m ^ 2 * ((N : ℝ) * (N' : ℝ) * m) ≤ (m * ((N : ℝ) + (N' : ℝ))) ^ 2
    have h1 : m ≤ 1 := hm_le_one
    have hnn_prod : (N : ℝ) * (N' : ℝ) ≤ ((N : ℝ) + (N' : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) N']
    calc m ^ 2 * ((N : ℝ) * (N' : ℝ) * m)
        = m ^ 2 * (m * ((N : ℝ) * (N' : ℝ))) := by ring
      _ ≤ m ^ 2 * (1 * ((N : ℝ) + (N' : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg m)
          exact mul_le_mul h1 hnn_prod (by positivity) zero_le_one
      _ = (m * ((N : ℝ) + (N' : ℝ))) ^ 2 := by ring
  exact hint.trans ((mul_le_mul_of_nonneg_left hlag (sq_nonneg m)).trans hm_cube)

/-- Norm bound `‖timeOnlyG1 H z‖ ≤ viBoundC h B N N'` for all `z ∈ Θ_K`. -/
theorem norm_timeOnlyG1_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    {z : EuclideanSpace ℝ (Fin N × Fin N')} (hz : z ∈ Θ_K) :
    ‖timeOnlyG1 H.toPhysicalTrueIntensity z‖ ≤ viBoundC h B N N' := by
  have hC_nn := viBoundC_nonneg H.h_pos.le H.toPhysicalTrueIntensity.B_pos.le N N'
  suffices hsq : ‖timeOnlyG1 H.toPhysicalTrueIntensity z‖ ^ 2 ≤ (viBoundC h B N N') ^ 2 by
    nlinarith [norm_nonneg (timeOnlyG1 H.toPhysicalTrueIntensity z)]
  rw [timeOnlyG1_def]
  have hjensen : ‖∫ y, (∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y)
      ∂H.toPhysicalTrueIntensity.measure‖ ^ 2 ≤
      ∫ y, ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ ^ 2
        ∂H.toPhysicalTrueIntensity.measure := by
    have hnorm := norm_integral_le_integral_norm
      (μ := H.toPhysicalTrueIntensity.measure)
      (fun y ↦ ∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y)
    have hcs : (∫ y, ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖
        ∂H.toPhysicalTrueIntensity.measure) ^ 2 ≤
        ∫ y, ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ ^ 2
          ∂H.toPhysicalTrueIntensity.measure := by
      set M_avg := ∫ y,
        ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖
        ∂H.toPhysicalTrueIntensity.measure
      have h0 : 0 ≤ ∫ y,
          (‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ -
            M_avg) ^ 2 ∂H.toPhysicalTrueIntensity.measure :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun y ↦
          (‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ -
            M_avg) ^ 2) = fun y ↦
          ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ ^ 2 -
            2 * M_avg *
              ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ +
            M_avg ^ 2 := by ext y; ring
      rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
  have horth_eq : ∀ y : Fin (N' + N) → Bool,
      ‖∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) • timeOnlyEta t y‖ ^ 2 =
        ∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) ^ 2 * ‖timeOnlyEta t y‖ ^ 2 := by
    intro y
    rw [norm_sum_sq_eq_sum_norm_sq_of_orth]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · intro t₁ _ t₂ _ hne
      rw [real_inner_smul_left, real_inner_smul_right, inner_timeOnlyEta_of_ne hne, mul_zero,
        mul_zero]
  simp_rw [horth_eq] at hjensen
  exact hjensen.trans (integral_sum_glmLink_sq_norm_eta_le H hz)

/-- Per-trajectory second-moment bound
`∫ y, ‖timeOnlyVIField h μ y z‖ ^ 2 ∂P_star ≤ 4 * (viBoundC h B N N') ^ 2` for all `z ∈ Θ_K`. -/
theorem integral_norm_sq_timeOnlyVIField_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    {z : EuclideanSpace ℝ (Fin N × Fin N')} (hz : z ∈ Θ_K) :
    (∫ y, ‖timeOnlyVIField h μ y z‖ ^ 2 ∂H.toPhysicalTrueIntensity.measure) ≤
      4 * (viBoundC h B N N') ^ 2 := by
  set P_star := H.toPhysicalTrueIntensity.measure
  have horth : ∀ y : Fin (N' + N) → Bool,
      ‖timeOnlyVIField h μ y z‖ ^ 2 ≤
        2 * (∑ t : Fin N, glmLink (h * timeOnlyParamIntensity μ y z t) ^ 2 *
          ‖timeOnlyEta t y‖ ^ 2) +
        2 * (∑ t : Fin N, boolToReal (y (horizonIdx t)) * ‖timeOnlyEta t y‖ ^ 2) := by
    intro y
    rw [timeOnlyVIField_def, norm_sum_sq_eq_sum_norm_sq_of_orth]
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h2ab : (glmLink (h * timeOnlyParamIntensity μ y z t) -
          boolToReal (y (horizonIdx t))) ^ 2 ≤
          2 * glmLink (h * timeOnlyParamIntensity μ y z t) ^ 2 +
            2 * boolToReal (y (horizonIdx t)) ^ 2 := by
        nlinarith [sq_nonneg (glmLink (h * timeOnlyParamIntensity μ y z t) +
          boolToReal (y (horizonIdx t)))]
      rw [boolToReal_sq] at h2ab
      have hmul := mul_le_mul_of_nonneg_right h2ab (sq_nonneg ‖timeOnlyEta t y‖)
      linarith
    · intro t₁ _ t₂ _ hne
      rw [real_inner_smul_left, real_inner_smul_right, inner_timeOnlyEta_of_ne hne, mul_zero,
        mul_zero]
  have hint_split := integral_mono (μ := P_star) Integrable.of_finite Integrable.of_finite horth
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul] at hint_split
  have hpart1 := integral_sum_glmLink_sq_norm_eta_le H hz
  have hpart2 : (∫ y, (∑ t : Fin N, boolToReal (y (horizonIdx t)) * ‖timeOnlyEta t y‖ ^ 2)
      ∂P_star) ≤ (viBoundC h B N N') ^ 2 := by
    set m := min (h * B) 1
    have hm_nn : 0 ≤ m := le_min (mul_nonneg H.h_pos.le H.toPhysicalTrueIntensity.B_pos.le)
      zero_le_one
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have hcond : (∑ t : Fin N, ∫ y, boolToReal (y (horizonIdx t)) * ‖timeOnlyEta t y‖ ^ 2
        ∂P_star) ≤ m * ∫ y, (∑ t : Fin N, ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)))
          ∂P_star := by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hdep : ∀ (y y' : Fin (N' + N) → Bool),
          (∀ i < horizonIdx (N' := N') t, y i = y' i) →
          ‖timeOnlyEta t y‖ ^ 2 = ‖timeOnlyEta t y'‖ ^ 2 :=
        fun y y' hy ↦ by rw [timeOnlyEta_causal t hy]
      dsimp only [P_star]
      rw [H.toPhysicalTrueIntensity.measure_def,
        integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg (horizonIdx t)
          _ hdep, ← H.toPhysicalTrueIntensity.measure_def, ← integral_const_mul]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ ?_
      rw [norm_sq_timeOnlyEta]
      have hlink_le : glmLink (h * ΛStar (horizonIdx t) y) ≤ m :=
        (monotone_glmLink (mul_le_mul_of_nonneg_left
          (H.toPhysicalTrueIntensity.mem_Icc_everywhere (horizonIdx t) y).2 H.h_pos.le)).trans
          (glmLink_le_min_one (h * B))
      exact mul_le_mul_of_nonneg_right hlink_le (Finset.sum_nonneg fun l _ ↦ boolToReal_nonneg _)
    have hlag := integral_sum_lag_boolToReal_le H.toPhysicalTrueIntensity
    have hm_sq : m * ((N : ℝ) * (N' : ℝ) * m) ≤ (viBoundC h B N N') ^ 2 := by
      rw [viBoundC_eq_min_mul]
      change m * ((N : ℝ) * (N' : ℝ) * m) ≤ (m * ((N : ℝ) + (N' : ℝ))) ^ 2
      have hnn_prod : (N : ℝ) * (N' : ℝ) ≤ ((N : ℝ) + (N' : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) N']
      calc m * ((N : ℝ) * (N' : ℝ) * m)
          = m ^ 2 * ((N : ℝ) * (N' : ℝ)) := by ring
        _ ≤ m ^ 2 * ((N : ℝ) + (N' : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hnn_prod (sq_nonneg m)
        _ = (m * ((N : ℝ) + (N' : ℝ))) ^ 2 := by ring
    exact hcond.trans ((mul_le_mul_of_nonneg_left hlag hm_nn).trans hm_sq)
  linarith

/-- Population VI norm bound `‖timeOnlyPopVIField H z‖ ≤ 2 * viBoundC h B N N'` for all `z ∈ Θ_K`.
-/
theorem norm_timeOnlyPopVIField_le_two_mul {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    {z : EuclideanSpace ℝ (Fin N × Fin N')} (hz : z ∈ Θ_K) :
    ‖timeOnlyPopVIField H.toPhysicalTrueIntensity z‖ ≤ 2 * viBoundC h B N N' := by
  have hsub : timeOnlyPopVIField H.toPhysicalTrueIntensity z =
      timeOnlyG1 H.toPhysicalTrueIntensity z - timeOnlyG1 H.toPhysicalTrueIntensity zStar := by
    have h0 := timeOnlyPopVIField_zStar_eq_zero H
    have hdiff : timeOnlyPopVIField H.toPhysicalTrueIntensity z -
        timeOnlyPopVIField H.toPhysicalTrueIntensity zStar =
        timeOnlyG1 H.toPhysicalTrueIntensity z - timeOnlyG1 H.toPhysicalTrueIntensity zStar := by
      rw [timeOnlyPopVIField_def, timeOnlyPopVIField_def, timeOnlyG1_def, timeOnlyG1_def,
        ← integral_sub Integrable.of_finite Integrable.of_finite,
        ← integral_sub Integrable.of_finite Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.sub_apply]
      simp only [timeOnlyVIField_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sub_smul, ← sub_smul]; congr 1; ring
    rwa [h0, sub_zero] at hdiff
  rw [hsub]
  linarith [norm_sub_le (timeOnlyG1 H.toPhysicalTrueIntensity z)
    (timeOnlyG1 H.toPhysicalTrueIntensity zStar),
    norm_timeOnlyG1_le H hz, norm_timeOnlyG1_le H H.zStar_mem]

end VIBoundedness

/-! ### 4. Sublinear $O(1/k)$ Convergence of Stochastic Projected VI on i.i.d. Trajectories -/

section StochasticVIConvergence

/-- Recursive projected stochastic VI sequence driven by an observation sequence
`traj : ℕ → Ω → Traj` with diminishing step size `γ_k = 1 / (κ * (k + 2))`. -/
noncomputable def stochasticVIIterates {Ω Traj E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (κ : ℝ) (gHat : Traj → E → E) (traj : ℕ → Ω → Traj) (z₀ : E) :
    ℕ → Ω → E
  | 0 => fun _ ↦ z₀
  | k + 1 => fun ω ↦
      Optimization.stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2)))
        (stochasticVIIterates K hne hcomp hconv κ gHat traj z₀ k ω)
        (gHat (traj k ω) (stochasticVIIterates K hne hcomp hconv κ gHat traj z₀ k ω))

@[simp]
lemma stochasticVIIterates_zero {Ω Traj E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (κ : ℝ)
    (gHat : Traj → E → E) (traj : ℕ → Ω → Traj) (z₀ : E) (ω : Ω) :
    stochasticVIIterates K hne hcomp hconv κ gHat traj z₀ 0 ω = z₀ := by
  unfold stochasticVIIterates; rfl

@[simp]
lemma stochasticVIIterates_succ {Ω Traj E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (κ : ℝ)
    (gHat : Traj → E → E) (traj : ℕ → Ω → Traj) (z₀ : E) (k : ℕ) (ω : Ω) :
    stochasticVIIterates K hne hcomp hconv κ gHat traj z₀ (k + 1) ω =
      Optimization.stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2)))
        (stochasticVIIterates K hne hcomp hconv κ gHat traj z₀ k ω)
        (gHat (traj k ω) (stochasticVIIterates K hne hcomp hconv κ gHat traj z₀ k ω)) := by
  rw [stochasticVIIterates]

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {X : Ω → α} (hX : Measurable X) (φ : α → ℝ) :
    Integrable (fun ω ↦ φ (X ω)) P := by
  classical
  cases nonempty_fintype α
  have hsum : (fun ω ↦ φ (X ω)) =
      fun ω ↦ ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ φ a) ω := by
    ext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro a _ ha
      have hnot : ω ∉ X ⁻¹' {a} := by simp [Set.mem_preimage, ha.symm]
      simp [hnot]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [hsum]
  exact integrable_finsetSum _ fun a _ ↦
    (integrable_const (φ a)).indicator (hX MeasurableSet.of_discrete)

private lemma integral_comp_fintype_eq_sum {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {X : Ω → α} (hX : Measurable X) (φ : α → ℝ) :
    ∫ ω, φ (X ω) ∂P = ∑ a : α, P.real (X ⁻¹' {a}) * φ a := by
  classical
  have hsum : (fun ω ↦ φ (X ω)) =
      fun ω ↦ ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ φ a) ω := by
    ext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro a _ ha
      have hnot : ω ∉ X ⁻¹' {a} := by simp [Set.mem_preimage, ha.symm]
      simp [hnot]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [hsum, integral_finsetSum _ fun a _ ↦
    (integrable_const (φ a)).indicator (hX MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator_const _ (hX MeasurableSet.of_discrete), smul_eq_mul]

private lemma integral_indep_finite_decouple {Ω U Traj : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite U] [MeasurableSpace U]
    [DiscreteMeasurableSpace U] [Finite Traj] [MeasurableSpace Traj]
    [DiscreteMeasurableSpace Traj] {P_star : Measure Traj} [IsProbabilityMeasure P_star]
    {pref : Ω → U} {cur : Ω → Traj} (hpref : Measurable pref) (hcur : Measurable cur)
    (hindep : IndepFun pref cur P) (hident : Measure.map cur P = P_star)
    (ψ : U → Traj → ℝ) :
    ∫ ω, ψ (pref ω) (cur ω) ∂P = ∫ ω, (∫ y, ψ (pref ω) y ∂P_star) ∂P := by
  classical
  cases nonempty_fintype U
  cases nonempty_fintype Traj
  let pair : Ω → U × Traj := fun ω ↦ (pref ω, cur ω)
  have hpair_meas : Measurable pair := hpref.prodMk hcur
  have hlhs := integral_comp_fintype_eq_sum P hpair_meas (fun p ↦ ψ p.1 p.2)
  change ∫ ω, ψ (pair ω).1 (pair ω).2 ∂P = _ at hlhs
  rw [hlhs, Fintype.sum_prod_type,
    integral_comp_fintype_eq_sum P hpref (fun u ↦ ∫ y, ψ u y ∂P_star)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hstar_sum : (∫ y, ψ u y ∂P_star) = ∑ y : Traj, P_star.real {y} * ψ u y := by
    have hid := integral_comp_fintype_eq_sum P_star (X := id) measurable_id (ψ u)
    simpa [Set.preimage_id] using hid
  rw [hstar_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpre : pair ⁻¹' {(u, y)} = pref ⁻¹' {u} ∩ cur ⁻¹' {y} := by
    ext ω; simp [pair, Prod.ext_iff]
  have hind_mul : P (pref ⁻¹' {u} ∩ cur ⁻¹' {y}) = P (pref ⁻¹' {u}) * P (cur ⁻¹' {y}) :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp hindep {u} {y}
      MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hcur_eq : P (cur ⁻¹' {y}) = P_star {y} := by
    rw [← hident, Measure.map_apply hcur MeasurableSet.of_discrete]
  have hreal : P.real (pair ⁻¹' {(u, y)}) = P.real (pref ⁻¹' {u}) * P_star.real {y} := by
    simp only [Measure.real, hpre, hind_mul, hcur_eq, ENNReal.toReal_mul]
  rw [hreal, mul_assoc]

/-- General $O(1/k)$ mean-squared error convergence for stochastic projected variational
inequalities driven by i.i.d. finite-support observations `traj : ℕ → Ω → Traj`. -/
theorem stochasticProjectedVI_iid_fintype_mse_le {Ω Traj E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Finite Traj]
    [MeasurableSpace Traj] [DiscreteMeasurableSpace Traj] (P_star : Measure Traj)
    [IsProbabilityMeasure P_star] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {G : E → E} {gHat : Traj → E → E} {κ C : ℝ}
    (hG_eq : ∀ z ∈ K, G z = ∫ y, gHat y z ∂P_star)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ 2 * C)
    (hsecond_star : ∀ z ∈ K, ∫ y, ‖gHat y z‖ ^ 2 ∂P_star ≤ 4 * C ^ 2)
    (traj : ℕ → Ω → Traj) (htraj_meas : ∀ k, Measurable (traj k))
    (htraj_indep : iIndepFun traj P)
    (htraj_ident : ∀ k, Measure.map (traj k) P = P_star)
    {z₀ : E} (hz₀ : z₀ ∈ K) (z : ℕ → Ω → E)
    (hz_zero : ∀ ω, z 0 ω = z₀)
    (hz_step : ∀ k ω, z (k + 1) ω =
      Optimization.stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2)))
        (z k ω) (gHat (traj k ω) (z k ω))) :
    ∀ k : ℕ, ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P ≤ 4 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1)) := by
  let pref : (k : ℕ) → Ω → (Finset.range k → Traj) := fun k ω i ↦ traj i.1 ω
  have hpref_meas : ∀ k, Measurable (pref k) :=
    fun k ↦ measurable_pi_iff.mpr fun i ↦ htraj_meas i.1
  have hindep_step : ∀ k, IndepFun (pref k) (traj k) P := by
    intro k
    have hfin := htraj_indep.indepFun_finset (Finset.range k) {k} (by simp) htraj_meas
    let idx_k : ({k} : Finset ℕ) := ⟨k, Finset.mem_singleton_self k⟩
    exact hfin.comp measurable_id (measurable_pi_apply idx_k)
  let zMap : (k : ℕ) → (Finset.range k → Traj) → E :=
    Nat.rec (fun _ ↦ z₀) fun k prev u ↦
      Optimization.stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2)))
        (prev fun i ↦ u ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)
        (gHat (u ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
          (prev fun i ↦ u ⟨i.1, Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩))
  have hz_eq : ∀ k ω, z k ω = zMap k (pref k ω) := by
    intro k
    induction k with
    | zero => exact hz_zero
    | succ k ih =>
      intro ω
      rw [hz_step k ω, ih ω]
  have hzMap_mem : ∀ k u, zMap k u ∈ K := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hz₀
    | succ k _ => exact fun _ ↦ Optimization.stochasticVIStep_mem K hne hcomp hconv _ _ _
  let g : ℕ → Ω → E := fun k ω ↦ gHat (traj k ω) (z k ω)
  have hint_z : ∀ k, Integrable (fun ω ↦ ‖z k ω - zStar‖ ^ 2) P := by
    intro k
    simp_rw [hz_eq k]
    exact integrable_comp_finite P (hpref_meas k) (fun u ↦ ‖zMap k u - zStar‖ ^ 2)
  have hint_g : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P := by
    intro k
    have h1 := integrable_comp_finite P ((hpref_meas k).prodMk (htraj_meas k))
      (fun p : (Finset.range k → Traj) × Traj ↦ ‖gHat p.2 (zMap k p.1)‖ ^ 2)
    exact h1.congr (Eventually.of_forall fun ω ↦ by simp [g, hz_eq k])
  have hint_inner : ∀ k, Integrable (fun ω ↦ inner ℝ (g k ω) (z k ω - zStar)) P := by
    intro k
    have h1 := integrable_comp_finite P ((hpref_meas k).prodMk (htraj_meas k))
      (fun p : (Finset.range k → Traj) × Traj ↦
        inner ℝ (gHat p.2 (zMap k p.1)) (zMap k p.1 - zStar))
    exact h1.congr (Eventually.of_forall fun ω ↦ by simp [g, hz_eq k])
  have hint_G : ∀ k, Integrable (fun ω ↦ inner ℝ (G (z k ω)) (z k ω - zStar)) P := by
    intro k
    simp_rw [hz_eq k]
    exact integrable_comp_finite P (hpref_meas k)
      (fun u ↦ inner ℝ (G (zMap k u)) (zMap k u - zStar))
  have hunbiased : ∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂P =
      ∫ ω, inner ℝ (G (z k ω)) (z k ω - zStar) ∂P := by
    intro k
    have hrew1 : (fun ω ↦ inner ℝ (g k ω) (z k ω - zStar)) =
        fun ω ↦ inner ℝ (gHat (traj k ω) (zMap k (pref k ω))) (zMap k (pref k ω) - zStar) := by
      ext ω; simp [g, hz_eq k]
    rw [hrew1, integral_indep_finite_decouple (hpref_meas k) (htraj_meas k) (hindep_step k)
      (htraj_ident k) (fun u y ↦ inner ℝ (gHat y (zMap k u)) (zMap k u - zStar))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← hz_eq k ω]
    let L := InnerProductSpace.toDual ℝ E (z k ω - zStar)
    have hcomm : (∫ y, inner ℝ (gHat y (z k ω)) (z k ω - zStar) ∂P_star) =
        L (∫ y, gHat y (z k ω) ∂P_star) := by
      have hfn : (fun y ↦ inner ℝ (gHat y (z k ω)) (z k ω - zStar)) =
          fun y ↦ L (gHat y (z k ω)) := funext fun y ↦ real_inner_comm _ _
      rw [hfn]
      have hint_star : Integrable (fun y ↦ gHat y (z k ω)) P_star := by
        cases nonempty_fintype Traj
        exact Integrable.of_finite
      exact L.integral_comp_comm hint_star
    have hz_mem : z k ω ∈ K := by rw [hz_eq k ω]; exact hzMap_mem k _
    rw [hcomm, ← hG_eq (z k ω) hz_mem]
    exact (real_inner_comm (z k ω - zStar) (G (z k ω))).symm
  have hsecond : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ 4 * C ^ 2 := by
    intro k
    have hrew1 : (fun ω ↦ ‖g k ω‖ ^ 2) =
        fun ω ↦ ‖gHat (traj k ω) (zMap k (pref k ω))‖ ^ 2 := by ext ω; simp [g, hz_eq k]
    rw [hrew1, integral_indep_finite_decouple (hpref_meas k) (htraj_meas k) (hindep_step k)
      (htraj_ident k) (fun u y ↦ ‖gHat y (zMap k u)‖ ^ 2)]
    have hpt : ∀ ω, (∫ y, ‖gHat y (zMap k (pref k ω))‖ ^ 2 ∂P_star) ≤ 4 * C ^ 2 :=
      fun ω ↦ hsecond_star _ (hzMap_mem k _)
    have hint_inner_norm : Integrable
        (fun ω ↦ ∫ y, ‖gHat y (zMap k (pref k ω))‖ ^ 2 ∂P_star) P :=
      integrable_comp_finite P (hpref_meas k) (fun u ↦ ∫ y, ‖gHat y (zMap k u)‖ ^ 2 ∂P_star)
    exact (integral_mono hint_inner_norm (integrable_const _) hpt).trans (by simp)
  exact Optimization.stochasticProjectedVI_mse_le P hne hcomp hconv hstrong hκ hzStar hG0 hC hbound
    z g (fun ω ↦ by rw [hz_zero ω]; exact hz₀) hz_step hint_z hint_g hint_inner hint_G hunbiased
    hsecond

/-- Concrete stochastic projected VI sequence `z_k` for time-only kernel estimation. -/
noncomputable def timeOnlyVIIterates {Ω : Type*} {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    (traj : ℕ → Ω → (Fin (N' + N) → Bool))
    (z₀ : EuclideanSpace ℝ (Fin N × Fin N')) :
    ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin N') :=
  stochasticVIIterates Θ_K H.domain_nonempty H.domain_compact.isComplete H.domain_convex
    (viMonotoneKappa h b B N') (timeOnlyVIField h μ) traj z₀

/-- Definitional unfolding of `timeOnlyVIIterates`. -/
lemma timeOnlyVIIterates_def {Ω : Type*} {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    (traj : ℕ → Ω → (Fin (N' + N) → Bool))
    (z₀ : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyVIIterates H traj z₀ =
      stochasticVIIterates Θ_K H.domain_nonempty H.domain_compact.isComplete H.domain_convex
        (viMonotoneKappa h b B N') (timeOnlyVIField h μ) traj z₀ := by
  unfold timeOnlyVIIterates; rfl

/-- Kernel recovery guarantee by stochastic projected VI: on any probability space `(Ω, P)` with
i.i.d. trajectories `traj k` distributed according to `H.toPhysicalTrueIntensity.measure` and
initial iterate `z₀ ∈ Θ_K`, the stochastic VI iterates with step size
`γ_k = 1 / (κ * (k + 2))` (`1 / (κ * (k + 1))` in 1-indexed notation) satisfy
`𝔼[‖z k - zStar‖ ^ 2] ≤ (4 * C ^ 2 / κ ^ 2) * (1 / (k + 1))` for all `k : ℕ`. -/
theorem timeOnlyVIConvergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_K : Set (EuclideanSpace ℝ (Fin N × Fin N'))}
    {zStar : EuclideanSpace ℝ (Fin N × Fin N')}
    (H : PhysicalIntensityAssumption N N' h μ b B ΛStar Θ_K zStar)
    (traj : ℕ → Ω → (Fin (N' + N) → Bool))
    (htraj_meas : ∀ k, Measurable (traj k))
    (htraj_indep : iIndepFun traj P)
    (htraj_ident : ∀ k, Measure.map (traj k) P = H.toPhysicalTrueIntensity.measure)
    {z₀ : EuclideanSpace ℝ (Fin N × Fin N')} (hz₀ : z₀ ∈ Θ_K)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin N × Fin N'))
    (hz_zero : ∀ ω, z 0 ω = z₀)
    (hz_step : ∀ k ω, z (k + 1) ω =
      Optimization.stochasticVIStep Θ_K H.domain_nonempty H.domain_compact.isComplete
        H.domain_convex (1 / (viMonotoneKappa h b B N' * ((k : ℝ) + 2)))
        (z k ω) (timeOnlyVIField h μ (traj k ω) (z k ω))) :
    ∀ k : ℕ, ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P ≤
      (4 * (viBoundC h B N N') ^ 2 / (viMonotoneKappa h b B N') ^ 2) *
        (1 / ((k : ℝ) + 1)) := by
  intro k
  have hmse := stochasticProjectedVI_iid_fintype_mse_le P H.toPhysicalTrueIntensity.measure
    H.domain_nonempty H.domain_compact.isComplete H.domain_convex
    (fun z' _ ↦ timeOnlyPopVIField_def H.toPhysicalTrueIntensity z')
    (isStronglyMonotoneOperatorOn_timeOnlyPopVIField H)
    (viMonotoneKappa_pos H.h_pos H.b_pos B N') H.zStar_mem
    (timeOnlyPopVIField_zStar_eq_zero H)
    (viBoundC_nonneg H.h_pos.le H.toPhysicalTrueIntensity.B_pos.le N N')
    (fun _ hz ↦ norm_timeOnlyPopVIField_le_two_mul H hz)
    (fun _ hz ↦ integral_norm_sq_timeOnlyVIField_le H hz)
    traj htraj_meas htraj_indep htraj_ident hz₀ z hz_zero hz_step k
  have hrew : 4 * (viBoundC h B N N') ^ 2 / ((viMonotoneKappa h b B N') ^ 2 * ((k : ℝ) + 1)) =
      (4 * (viBoundC h B N N') ^ 2 / (viMonotoneKappa h b B N') ^ 2) * (1 / ((k : ℝ) + 1)) := by
    rw [div_mul_eq_div_div, div_eq_mul_one_div]
  rwa [← hrew]

end StochasticVIConvergence

/-! ### 5. Continuity-Limit Scaling and GD Denominator Fluctuation Factor -/

section ContinuityLimitScaling

/-- When `0 < h` and `h * B ≤ 1`, `viBoundC h B N N'` simplifies to `B * (h * N + h * N')`
(`= B * (T + τ_max)`), which never exceeds `(T + τ_max) / h`. -/
theorem viBoundC_of_small_step {h B : ℝ} (hh : 0 < h) (hhB : h * B ≤ 1) (N N' : ℕ) :
    viBoundC h B N N' = B * (h * (N : ℝ) + h * (N' : ℝ)) ∧
      B * (h * (N : ℝ) + h * (N' : ℝ)) ≤ (h * (N : ℝ) + h * (N' : ℝ)) / h := by
  have hle : B * (h * (N : ℝ) + h * (N' : ℝ)) ≤ (N : ℝ) + (N' : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hhB (show 0 ≤ (N : ℝ) + (N' : ℝ) by positivity)
    linarith [show (h * B) * ((N : ℝ) + (N' : ℝ)) = B * (h * (N : ℝ) + h * (N' : ℝ)) by ring]
  refine ⟨by rw [viBoundC_def, min_eq_left hle], ?_⟩
  have hdiv : (h * (N : ℝ) + h * (N' : ℝ)) / h = (N : ℝ) + (N' : ℝ) := by
    field_simp [hh.ne']
  rwa [hdiv]

/-- Continuous-horizon parametrization of the VI strong monotonicity modulus with fixed
`τ_max = h * N'`. -/
noncomputable def viMonotoneKappaCont (b B τ_max h : ℝ) : ℝ :=
  Real.exp (-h * b) * b * h ^ 2 * Real.exp (-B * τ_max)

/-- Definitional unfolding of `viMonotoneKappaCont`. -/
lemma viMonotoneKappaCont_def (b B τ_max h : ℝ) :
    viMonotoneKappaCont b B τ_max h = Real.exp (-h * b) * b * h ^ 2 * Real.exp (-B * τ_max) := by
  unfold viMonotoneKappaCont; rfl

/-- Exact agreement `viMonotoneKappaCont b B (h * N') h = viMonotoneKappa h b B N'`. -/
@[simp]
lemma viMonotoneKappaCont_eq (h b B : ℝ) (N' : ℕ) :
    viMonotoneKappaCont b B (h * (N' : ℝ)) h = viMonotoneKappa h b B N' := by
  rw [viMonotoneKappaCont_def, viMonotoneKappa_def]

/-- Continuous-horizon parametrization of the expected negative MLE strong-convexity modulus with
fixed `τ_max = h * N'`. -/
noncomputable def gdStrongConvexKappaCont (b B τ_max h : ℝ) : ℝ :=
  Real.exp (-2 * h * b) * (b / B) ^ 2 * h ^ 2 * Real.exp (-B * τ_max)

/-- Definitional unfolding of `gdStrongConvexKappaCont`. -/
lemma gdStrongConvexKappaCont_def (b B τ_max h : ℝ) :
    gdStrongConvexKappaCont b B τ_max h =
      Real.exp (-2 * h * b) * (b / B) ^ 2 * h ^ 2 * Real.exp (-B * τ_max) := by
  unfold gdStrongConvexKappaCont; rfl

/-- Exact agreement `gdStrongConvexKappaCont b B (h * N') h = gdStrongConvexKappa h b B N'`. -/
@[simp]
lemma gdStrongConvexKappaCont_eq (h b B : ℝ) (N' : ℕ) :
    gdStrongConvexKappaCont b B (h * (N' : ℝ)) h = gdStrongConvexKappa h b B N' := by
  rw [gdStrongConvexKappaCont_def, gdStrongConvexKappa_def]

/-- Continuity-limit $O(h^2)$ scaling of the VI monotonicity modulus:
`viMonotoneKappaCont b B τ_max h / h ^ 2 → b * exp(-B * τ_max)` as `h → 0^+`. -/
theorem tendsto_viMonotoneKappa_div_sq (b B τ_max : ℝ) :
    Tendsto (fun h ↦ viMonotoneKappaCont b B τ_max h / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (b * Real.exp (-B * τ_max))) := by
  have hev : (fun h ↦ viMonotoneKappaCont b B τ_max h / h ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h ↦ Real.exp (-h * b) * (b * Real.exp (-B * τ_max)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [viMonotoneKappaCont_def]; field_simp [hh.ne']
  have hcont : Continuous fun h : ℝ ↦ Real.exp (-h * b) * (b * Real.exp (-B * τ_max)) := by
    fun_prop
  have hlim := hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  simpa using hlim.congr' hev.symm

/-- Continuity-limit $O(h^2)$ scaling of the expected negative MLE strong-convexity modulus:
`gdStrongConvexKappaCont b B τ_max h / h ^ 2 → (b / B) ^ 2 * exp(-B * τ_max)` as `h → 0^+`. -/
theorem tendsto_gdStrongConvexKappa_div_sq (b B τ_max : ℝ) :
    Tendsto (fun h ↦ gdStrongConvexKappaCont b B τ_max h / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((b / B) ^ 2 * Real.exp (-B * τ_max))) := by
  have hev : (fun h ↦ gdStrongConvexKappaCont b B τ_max h / h ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h ↦ Real.exp (-2 * h * b) * ((b / B) ^ 2 * Real.exp (-B * τ_max)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [gdStrongConvexKappaCont_def]; field_simp [hh.ne']
  have hcont : Continuous
      fun h : ℝ ↦ Real.exp (-2 * h * b) * ((b / B) ^ 2 * Real.exp (-B * τ_max)) := by
    fun_prop
  have hlim := hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  simpa using hlim.congr' hev.symm

/-- Continuity-limit $O(h^{-2})$ scaling of the VI error ratio `C / κ`: for `0 < b`,
`(B * (T + τ_max) / viMonotoneKappaCont b B τ_max h) * h ^ 2` converges to
`(B * (T + τ_max) / b) * exp(B * τ_max)` as `h → 0^+`. -/
theorem tendsto_viScalingRatio {b : ℝ} (hb : 0 < b) (B T τ_max : ℝ) :
    Tendsto (fun h ↦ (B * (T + τ_max) / viMonotoneKappaCont b B τ_max h) * h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((B * (T + τ_max) / b) * Real.exp (B * τ_max))) := by
  have hev : (fun h ↦ (B * (T + τ_max) / viMonotoneKappaCont b B τ_max h) * h ^ 2)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h ↦ Real.exp (h * b) * ((B * (T + τ_max) / b) * Real.exp (B * τ_max)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [viMonotoneKappaCont_def]
    have he1 : Real.exp (-h * b) = (Real.exp (h * b))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have he2 : Real.exp (-B * τ_max) = (Real.exp (B * τ_max))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [he1, he2]
    field_simp [hh.ne', hb.ne', (Real.exp_pos (h * b)).ne', (Real.exp_pos (B * τ_max)).ne']
  have hcont : Continuous
      fun h : ℝ ↦ Real.exp (h * b) * ((B * (T + τ_max) / b) * Real.exp (B * τ_max)) := by
    fun_prop
  have hlim := hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  simpa using hlim.congr' hev.symm

/-- For every `0 < h` and `0 < Λ`, the extra multiplicative factor `h / φ(h * Λ)` in the GD vector
field strictly exceeds its deterministic continuity limit `1 / Λ`. -/
theorem one_div_lt_gdExtraFactor {h Λ : ℝ} (hh : 0 < h) (hΛ : 0 < Λ) :
    1 / Λ < h / glmLink (h * Λ) := by
  have hhΛ : 0 < h * Λ := mul_pos hh hΛ
  have hφ_pos : 0 < glmLink (h * Λ) := glmLink_pos_of_pos hhΛ
  have hφ_lt : glmLink (h * Λ) < h * Λ := by
    rw [glmLink_apply]
    linarith [Real.add_one_lt_exp (show -(h * Λ) ≠ 0 by linarith)]
  rw [div_lt_div_iff₀ hΛ hφ_pos]
  linarith

/-- Continuity-limit convergence `h / φ(h * Λ) → 1 / Λ` as `h → 0^+` for any `0 < Λ`. -/
theorem tendsto_gdExtraFactor {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun h ↦ h / glmLink (h * Λ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Λ)) := by
  have hd : HasDerivAt (fun x ↦ glmLink (x * Λ)) Λ 0 := by
    have hlin : HasDerivAt (fun x ↦ -(x * Λ)) (-Λ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const Λ).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x ↦ Real.exp (-(x * Λ))) (-Λ) 0 :=
      hlin.exp.congr_deriv (by simp)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).congr_deriv (by ring)
  have hslope := hd.tendsto_slope_zero_right
  have hslope_eq : (fun h : ℝ ↦ h⁻¹ • (glmLink ((0 + h) * Λ) - glmLink (0 * Λ))) =
      fun h ↦ glmLink (h * Λ) / h := by
    ext h; simp [glmLink_apply, div_eq_inv_mul]
  rw [hslope_eq] at hslope
  have hinv := hslope.inv₀ hΛ.ne'
  have hev : (fun h : ℝ ↦ (glmLink (h * Λ) / h)⁻¹) = fun h ↦ h / glmLink (h * Λ) := by
    ext h; rw [inv_div]
  simpa [hev, one_div] using hinv

end ContinuityLimitScaling

/-! ### 6. Infinite-Horizon i.i.d. Non-Vacuity Witness -/

section Witness

/-- Genuine infinite-horizon i.i.d. Bernoulli trajectory witness (`N = 2`, `N' = 1`, `h = 1`,
`μ = 1 / 2`, `b = 1 / 4`, `B = 1`, `Θ_K = Metric.closedBall 0 (1 / 8)`, nonzero `zStar ∈ Θ_K`, and
`P = Measure.infinitePi (fun _ : ℕ ↦ P_star)`) jointly instantiating expected negative MLE strong
convexity, population VI strong monotonicity, and $O(1/k)$ stochastic VI convergence. -/
theorem exists_timeOnlyVIConvergence_witness :
    ∃ (ΛStar : (s : Fin (1 + 2)) → (Fin (1 + 2) → Bool) → ℝ)
      (Θ_K : Set (EuclideanSpace ℝ (Fin 2 × Fin 1)))
      (zStar z₀ : EuclideanSpace ℝ (Fin 2 × Fin 1))
      (H : PhysicalIntensityAssumption 2 1 1 (1 / 2) (1 / 4) 1 ΛStar Θ_K zStar)
      (P : Measure (ℕ → (Fin (1 + 2) → Bool)))
      (_ : IsProbabilityMeasure P)
      (traj : ℕ → (ℕ → (Fin (1 + 2) → Bool)) → (Fin (1 + 2) → Bool)),
      zStar ≠ 0 ∧ z₀ ∈ Θ_K ∧ z₀ ≠ zStar ∧
      iIndepFun traj P ∧
      (∀ k, Measure.map (traj k) P = H.toPhysicalTrueIntensity.measure) ∧
      StrongConvexOn Θ_K (gdStrongConvexKappa 1 (1 / 4) 1 1)
        (fun z ↦ -∫ y, timeOnlyTrajLogLikelihood 1 (1 / 2) y z
          ∂H.toPhysicalTrueIntensity.measure) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Θ_K (viMonotoneKappa 1 (1 / 4) 1 1)
        (timeOnlyPopVIField H.toPhysicalTrueIntensity) ∧
      (∀ k : ℕ, ∫ ω, ‖timeOnlyVIIterates H traj z₀ k ω - zStar‖ ^ 2 ∂P ≤
        (4 * (viBoundC 1 1 2 1) ^ 2 / (viMonotoneKappa 1 (1 / 4) 1 1) ^ 2) *
          (1 / ((k : ℝ) + 1))) := by
  let zStar : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 16 : ℝ)
  let Θ_K : Set (EuclideanSpace ℝ (Fin 2 × Fin 1)) := Metric.closedBall 0 (1 / 8)
  let ΛStar : (s : Fin (1 + 2)) → (Fin (1 + 2) → Bool) → ℝ := fun s y ↦
    if hs : s.1 = 0 then (1 / 2 : ℝ)
    else timeOnlyParamIntensity (1 / 2) y zStar ⟨s.1 - 1, by omega⟩
  have hzStar_ne : zStar ≠ 0 := by
    intro h0
    have hev : zStar (0, 0) = 0 := by rw [h0]; rfl
    change (1 / 16 : ℝ) = 0 at hev
    norm_num at hev
  have hzStar_mem : zStar ∈ Θ_K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖zStar‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      norm_num [zStar, Fintype.sum_prod_type]
    nlinarith [norm_nonneg zStar]
  have hparam_bB : ∀ {z : EuclideanSpace ℝ (Fin 2 × Fin 1)}, z ∈ Θ_K →
      ∀ (t : Fin 2) (y : Fin (1 + 2) → Bool),
        (1 / 4 : ℝ) ≤ timeOnlyParamIntensity (1 / 2) y z t ∧
          timeOnlyParamIntensity (1 / 2) y z t ≤ 1 := by
    intro z hz t y
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have heta_norm : ‖timeOnlyEta t y‖ ≤ 1 := by
      have hsq : ‖timeOnlyEta t y‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sq_timeOnlyEta, Fin.sum_univ_one]
        linarith [boolToReal_le_one (y (lagSourceIdx t 0))]
      nlinarith [norm_nonneg (timeOnlyEta t y)]
    have habs : |inner ℝ (timeOnlyEta t y) z| ≤ 1 / 8 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul heta_norm hz (norm_nonneg _) zero_le_one).trans (by norm_num))
    rw [abs_le] at habs
    rw [timeOnlyParamIntensity_def]
    constructor <;> linarith
  have hΛ_bB : ∀ s y, (1 / 4 : ℝ) ≤ ΛStar s y ∧ ΛStar s y ≤ 1 := by
    intro s y
    dsimp only [ΛStar]
    split_ifs with hs
    · constructor <;> norm_num
    · exact hparam_bB hzStar_mem ⟨s.1 - 1, by omega⟩ y
  have hcausal : ∀ s y y', (∀ i < s, y i = y' i) → ΛStar s y = ΛStar s y' := by
    intro s y y' hy
    dsimp only [ΛStar]
    split_ifs with hs
    · rfl
    · refine timeOnlyParamIntensity_causal (1 / 2) zStar ⟨s.1 - 1, by omega⟩ fun i hi ↦ hy i ?_
      rw [Fin.lt_def] at hi ⊢
      rw [horizonIdx_val] at hi
      dsimp only at hi; omega
  have H : PhysicalIntensityAssumption 2 1 1 (1 / 2) (1 / 4) 1 ΛStar Θ_K zStar :=
    { h_pos := one_pos
      b_pos := by norm_num
      b_le_B := by norm_num
      causal := hcausal
      nonneg := fun s y ↦ by linarith [(hΛ_bB s y).1]
      init_eq_mu := fun _ _ ↦ by simp [ΛStar]
      ae_mem_Icc := fun s ↦ Eventually.of_forall (hΛ_bB s)
      domain_nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      domain_compact := isCompact_closedBall 0 (1 / 8)
      domain_convex := convex_closedBall 0 (1 / 8)
      zStar_mem := hzStar_mem
      horizon_eq_zStar := fun t y ↦ by
        dsimp only [ΛStar]
        have hne : (horizonIdx (N' := 1) t).1 ≠ 0 := by simp [horizonIdx_val]
        have hidx : (⟨(horizonIdx (N' := 1) t).1 - 1, by omega⟩ : Fin 2) = t :=
          Fin.ext (by simp [horizonIdx_val])
        simp only [hne, ↓reduceDIte, hidx]
      ae_param_mem_Icc := fun _ hz t ↦ Eventually.of_forall (hparam_bB hz t) }
  let P_star := H.toPhysicalTrueIntensity.measure
  let P : Measure (ℕ → (Fin (1 + 2) → Bool)) := Measure.infinitePi fun _ : ℕ ↦ P_star
  let traj : ℕ → (ℕ → (Fin (1 + 2) → Bool)) → (Fin (1 + 2) → Bool) := fun k ω ↦ ω k
  have htraj_meas : ∀ k, Measurable (traj k) := fun k ↦ measurable_pi_apply k
  have htraj_indep : iIndepFun traj P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_star) (X := fun _ y ↦ y) (fun _ ↦ measurable_id)
  have htraj_ident : ∀ k, Measure.map (traj k) P = P_star :=
    fun k ↦ Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P_star) k
  let z₀ : EuclideanSpace ℝ (Fin 2 × Fin 1) := 0
  have hz₀_mem : z₀ ∈ Θ_K := Metric.mem_closedBall_self (by norm_num)
  have hconv := timeOnlyVIConvergence P H traj htraj_meas htraj_indep htraj_ident hz₀_mem
    (timeOnlyVIIterates H traj z₀)
    (fun ω ↦ by rw [timeOnlyVIIterates_def, stochasticVIIterates_zero])
    (fun k ω ↦ by simp only [timeOnlyVIIterates_def, stochasticVIIterates_succ])
  exact ⟨ΛStar, Θ_K, zStar, z₀, H, P, inferInstance, traj, hzStar_ne, hz₀_mem, hzStar_ne.symm,
    htraj_indep, htraj_ident, strongConvexOn_neg_expected_logLikelihood H,
    isStronglyMonotoneOperatorOn_timeOnlyPopVIField H, hconv⟩

end Witness

end Papers.arxiv_2411_02694
