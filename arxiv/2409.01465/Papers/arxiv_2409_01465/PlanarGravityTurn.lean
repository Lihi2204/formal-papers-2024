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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2409_01465.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Planar Gravity-Turn Trajectory and Convergence Analysis

Formalizes Section 2 of `arXiv:2409.01465v1` on standard Lean axioms: equivalence between the
time-parameterized and flight-path-angle-parameterized planar gravity-turn equations of motion,
verification and uniqueness of the closed-form analytic trajectory, Proposition 1 (Lyapunov
monotonicity, finite-time convergence for `\beta > 1`, and global asymptotic convergence for
`0 \le \beta \le 1`), Proposition 2 (asymptotic bounds, squeeze limits, and terminal state
formulas as `\gamma \to (-\pi/2)^+` and `t \to t_f^-`), and a concrete non-vacuity witness.

## Main declarations

- Change of variables: `strictAntiOn_angle_of_isPlanarGravityTurnTimeSol`,
  `isPlanarGravityTurnAngleSol_of_timeSol`, `strictAntiOn_time_of_isPlanarGravityTurnAngleSol`,
  `isPlanarGravityTurnTimeSol_of_angleSol`.
- Analytic solution verification and uniqueness: `hasDerivAt_gtVelocity`, `hasDerivAt_gtFt`,
  `hasDerivAt_gtFx`, `hasDerivAt_gtFz`, `isPlanarGravityTurnAngleSol_analytic`,
  `eq_gtVelocity_of_isPlanarGravityTurnAngleSol`, `eq_analytic_of_isPlanarGravityTurnAngleSol`.
- Limits and terminal values: `sec_pow_mul_sec_add_tan_rpow`,
  `tendsto_cos_rpow_div_one_sub_sin_rpow`, `abs_gtFt_le`, `abs_gtFx_le`, `abs_gtFz_le`,
  `tendsto_gtVelocity_nhdsGT`, `tendsto_gtFt_nhdsGT`, `tendsto_gtFx_nhdsGT`,
  `tendsto_gtFz_nhdsGT`, `tendsto_gtTime_nhdsGT`, `tendsto_gtDownrange_nhdsGT`,
  `tendsto_gtAltitude_nhdsGT`.
- Time-domain trajectory and Lyapunov convergence: `gtAngleOfTime`,
  `isPlanarGravityTurnTimeSol_analytic`, `tendsto_gtAngleOfTime_nhdsLT`,
  `tendsto_gtVelocity_comp_gtAngleOfTime`, `tendsto_gtDownrange_comp_gtAngleOfTime`,
  `tendsto_gtAltitude_comp_gtAngleOfTime`, `gtLyapunov`,
  `hasDerivWithinAt_lyapunov_of_timeSol`, `tendsto_angle_atTop_of_isPlanarGravityTurnTimeSol`,
  `gtTime_diverges_of_nonneg_lt_one`, `exists_global_timeSol_of_nonneg_le_one`,
  `planarGravityTurn_witness`.

## Source correspondence

`main.tex` (`arXiv:2409.01465v1`, Section 2):
- `\eqref{eom_planar}` ↔ `\eqref{mod_grav_eom}`: `isPlanarGravityTurnAngleSol_of_timeSol`,
  `isPlanarGravityTurnTimeSol_of_angleSol`.
- `\eqref{anal_sol}`–`\eqref{anal_int}`: `hasDerivAt_gtVelocity` through
  `eq_analytic_of_isPlanarGravityTurnAngleSol`.
- Proposition 1 (`\eqref{anal_prop1}`): `gtLyapunov`, `hasDerivWithinAt_lyapunov_of_timeSol`,
  `tendsto_gtAngleOfTime_nhdsLT`, `tendsto_angle_atTop_of_isPlanarGravityTurnTimeSol`,
  `exists_global_timeSol_of_nonneg_le_one`.
- Proposition 2 (`\eqref{anal_prop2_1}`–`\eqref{anal_intsol}`): `sec_pow_mul_sec_add_tan_rpow`
  through `tendsto_gtAltitude_comp_gtAngleOfTime`.

## Formalization Notes

None in Section 2 (`arXiv:2409.01465v1`); see `README.md#formalization-notes` for
discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2409_01465

open scoped Topology
open Filter Set

/-! ### 1. Trigonometric Identities and Monotone-Inverse Calculus Helpers -/

section Helpers

private lemma sin_sq_lt_one {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin γ ^ 2 < 1 := by
  nlinarith [sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hγ), Real.cos_sq_add_sin_sq γ]

private lemma one_sub_sin_pos {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 - Real.sin γ := by nlinarith [sin_sq_lt_one hγ, Real.sin_le_one γ]

private lemma one_add_sin_pos {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 + Real.sin γ := by nlinarith [sin_sq_lt_one hγ, Real.neg_one_le_sin γ]

/-- On `(-π/2, π/2)`, `1 / cos γ + tan γ` equals `cos γ / (1 - sin γ)`. -/
theorem sec_add_tan_eq_cos_div_one_sub_sin {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    1 / Real.cos γ + Real.tan γ = Real.cos γ / (1 - Real.sin γ) := by
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have hs : 1 - Real.sin γ ≠ 0 := (one_sub_sin_pos hγ).ne'
  rw [Real.tan_eq_sin_div_cos, ← add_div, div_eq_div_iff hc hs]
  nlinarith [Real.cos_sq_add_sin_sq γ]

/-- On `(-π/2, π/2)`, `1 / cos γ + tan γ > 0`. -/
theorem sec_add_tan_pos {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 / Real.cos γ + Real.tan γ := by
  rw [sec_add_tan_eq_cos_div_one_sub_sin hγ]
  exact div_pos (Real.cos_pos_of_mem_Ioo hγ) (one_sub_sin_pos hγ)

private lemma sec_add_tan_mul_sec_sub_tan {γ : ℝ} (hc : Real.cos γ ≠ 0) :
    (1 / Real.cos γ + Real.tan γ) * (1 / Real.cos γ - Real.tan γ) = 1 := by
  rw [Real.tan_eq_sin_div_cos]; have := Real.cos_sq_add_sin_sq γ; field_simp [hc]; linarith

private lemma abs_tan_le_sec {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.tan γ| ≤ 1 / Real.cos γ := by
  have hc := Real.cos_pos_of_mem_Ioo hγ
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one γ) hc.le

private lemma strictAntiOn_convex {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (hf' : ∀ x ∈ D, f' x < 0) :
    StrictAntiOn f D := fun x hx y hy hxy ↦ by
  have hsub := hD.ordConnected.out hx hy
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x y)
    (fun z hz ↦ ((hf z (hsub hz)).mono hsub).continuousWithinAt)
    (fun z hz ↦ (hf z (hsub (interior_subset hz))).mono (interior_subset.trans hsub))
    (fun z hz ↦ hf' z (hsub (interior_subset hz)))
    (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

private lemma antitoneOn_convex {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (hf' : ∀ x ∈ D, f' x ≤ 0) :
    AntitoneOn f D := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsub := hD.ordConnected.out hx hy
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
      (fun z hz ↦ ((hf z (hsub hz)).mono hsub).continuousWithinAt)
      (fun z hz ↦ (hf z (hsub (interior_subset hz))).mono (interior_subset.trans hsub))
      (fun z hz ↦ hf' z (hsub (interior_subset hz)))
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

private lemma isConst_convex {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivWithinAt f 0 D x) : ∀ x ∈ D, ∀ y ∈ D, f y = f x := by
  have h1 := antitoneOn_convex hD hf fun _ _ ↦ le_rfl
  have h2 := antitoneOn_convex hD (f' := fun _ ↦ 0)
    (fun z hz ↦ by convert (hf z hz).neg using 1; ring) fun _ _ ↦ le_rfl
  intro x hx y hy; rcases le_total x y with h | h
  · exact le_antisymm (h1 hx hy h) (neg_le_neg_iff.mp (h2 hx hy h))
  · exact le_antisymm (neg_le_neg_iff.mp (h2 hy hx h)) (h1 hy hx h)

private lemma continuousOn_rightInv {D S : Set ℝ} (hD : Convex ℝ D) {f g : ℝ → ℝ}
    (hf : StrictAntiOn f D) (hmap : MapsTo g S D) (hinv : ∀ y ∈ S, f (g y) = y) :
    ContinuousOn g S := fun a ha ↦ by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  set x₀ := g a; have hx₀ : x₀ ∈ D := hmap ha
  have hleft : ∀ᶠ y in 𝓝[S] a, x₀ - ε < g y := by
    by_cases hmin : ∀ x ∈ D, x₀ ≤ x
    · exact eventually_mem_nhdsWithin.mono fun y hy ↦ by linarith [hmin (g y) (hmap hy)]
    · push Not at hmin; rcases hmin with ⟨x', hx', hx'lt⟩
      let x₁ := max x' (x₀ - ε / 2)
      have hx₁ : x₁ ∈ D :=
        hD.ordConnected.out hx' hx₀ ⟨le_max_left _ _, max_le hx'lt.le (by linarith)⟩
      have hfa : a < f x₁ := by
        have h := hf hx₁ hx₀ (max_lt hx'lt (by linarith))
        rwa [show f x₀ = a from hinv a ha] at h
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hfa), eventually_mem_nhdsWithin] with
        y hyf hyS
      have hgy : x₁ < g y := by
        by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← hinv y hyS, heq] at hyf; exact lt_irrefl _ hyf
        · have := hf (hmap hyS) hx₁ hlt; linarith [hinv y hyS, hyf.out]
      linarith [le_max_right x' (x₀ - ε / 2)]
  have hright : ∀ᶠ y in 𝓝[S] a, g y < x₀ + ε := by
    by_cases hmax : ∀ x ∈ D, x ≤ x₀
    · exact eventually_mem_nhdsWithin.mono fun y hy ↦ by linarith [hmax (g y) (hmap hy)]
    · push Not at hmax; rcases hmax with ⟨x'', hx'', hx''gt⟩
      let x₂ := min x'' (x₀ + ε / 2)
      have hx₂ : x₂ ∈ D :=
        hD.ordConnected.out hx₀ hx'' ⟨le_min hx''gt.le (by linarith), min_le_left _ _⟩
      have hfa : f x₂ < a := by
        have h := hf hx₀ hx₂ (lt_min hx''gt (by linarith))
        rwa [show f x₀ = a from hinv a ha] at h
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hfa), eventually_mem_nhdsWithin] with
        y hyf hyS
      have hgy : g y < x₂ := by
        by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← hinv y hyS, ← heq] at hyf; exact lt_irrefl _ hyf
        · have := hf hx₂ (hmap hyS) hlt; linarith [hinv y hyS, hyf.out]
      linarith [min_le_right x'' (x₀ + ε / 2)]
  filter_upwards [hleft, hright] with y hl hr
  simpa [Real.dist_eq, abs_lt] using ⟨by linarith, by linarith⟩

private lemma hasDerivWithinAt_rightInv {D S : Set ℝ} (hD : Convex ℝ D) {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (hf' : ∀ x ∈ D, f' x < 0)
    (hmap : MapsTo g S D) (hinv : ∀ y ∈ S, f (g y) = y) :
    ∀ y ∈ S, HasDerivWithinAt g (f' (g y))⁻¹ S y := by
  have hg_cont := continuousOn_rightInv hD (strictAntiOn_convex hD hf hf') hmap hinv
  intro y hy; have hgy : g y ∈ D := hmap hy
  let L : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (f' (g y)) (hf' (g y) hgy).ne)
  have hL : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (f' (g y)) := by
    apply ContinuousLinearMap.ext; intro z; simp [L, ContinuousLinearEquiv.unitsEquivAut]
  have hinv_fd := (hL ▸ (hf (g y) hgy).hasFDerivWithinAt).of_local_left_inverse
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hg_cont y hy)
      (eventually_mem_nhdsWithin.mono fun _ hz ↦ hmap hz))
    hy (eventually_mem_nhdsWithin.mono fun z hz ↦ hinv z hz)
  convert hinv_fd.hasDerivWithinAt using 1; simp [L, ContinuousLinearEquiv.unitsEquivAut]

end Helpers

/-! ### 2. Change of Variables Between Time and Flight-Path Angle Equations -/

section ChangeOfVariables

/-- Along a planar gravity-turn trajectory with `g > 0`, `v > 0`, and `γ ∈ (-π/2, π/2)`, the
flight-path angle `γ` is strictly decreasing on any convex time interval `S`. -/
theorem strictAntiOn_angle_of_isPlanarGravityTurnTimeSol {β g : ℝ} {S : Set ℝ}
    {v γ x z : ℝ → ℝ} (hS : Convex ℝ S) (hg : 0 < g)
    (hsol : IsPlanarGravityTurnTimeSol β g S v γ x z) (hv : ∀ t ∈ S, 0 < v t)
    (hγ : ∀ t ∈ S, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : StrictAntiOn γ S := by
  rw [isPlanarGravityTurnTimeSol_iff] at hsol
  refine strictAntiOn_convex hS (fun t ht ↦ (hsol t ht).2.1) fun t ht ↦ ?_
  have := Real.cos_pos_of_mem_Ioo (hγ t ht); have := div_pos hg (hv t ht); nlinarith

/-- Change of independent variable from time `t` to flight-path angle `γ` along a planar
gravity-turn trajectory. -/
theorem isPlanarGravityTurnAngleSol_of_timeSol {β g : ℝ} {S Γ : Set ℝ}
    {v γ x z tOfGamma : ℝ → ℝ} (hS : Convex ℝ S) (hg : 0 < g)
    (hsol : IsPlanarGravityTurnTimeSol β g S v γ x z) (hv : ∀ t ∈ S, 0 < v t)
    (hγ : ∀ t ∈ S, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hmap : MapsTo tOfGamma Γ S) (hinv : ∀ φ ∈ Γ, γ (tOfGamma φ) = φ) :
    IsPlanarGravityTurnAngleSol β g Γ (v ∘ tOfGamma) tOfGamma (x ∘ tOfGamma) (z ∘ tOfGamma) := by
  rw [isPlanarGravityTurnTimeSol_iff] at hsol
  have ht_der := hasDerivWithinAt_rightInv hS (fun t ht ↦ (hsol t ht).2.1)
    (fun t ht ↦ by
      have := Real.cos_pos_of_mem_Ioo (hγ t ht); have := div_pos hg (hv t ht); nlinarith)
    hmap hinv
  rw [isPlanarGravityTurnAngleSol_iff]; intro φ hφ
  have htS := hmap hφ; have hφ_eq := hinv φ hφ
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo (hφ_eq ▸ hγ (tOfGamma φ) htS)).ne'
  have hv_ne : v (tOfGamma φ) ≠ 0 := (hv (tOfGamma φ) htS).ne'
  have ht_φ : HasDerivWithinAt tOfGamma (-(v (tOfGamma φ) / g) / Real.cos φ) Γ φ := by
    convert ht_der φ hφ using 1; rw [hφ_eq]; field_simp [hcos, hv_ne, hg.ne']
  refine ⟨?_, ht_φ, ?_, ?_⟩
  · convert ((hsol (tOfGamma φ) htS).1).comp φ ht_φ hmap using 1
    simp only [Function.comp_apply, hφ_eq, Real.tan_eq_sin_div_cos]
    field_simp [hcos, hg.ne']; ring
  · convert ((hsol (tOfGamma φ) htS).2.2.1).comp φ ht_φ hmap using 1
    simp only [Function.comp_apply, hφ_eq]; field_simp [hcos, hg.ne']
  · convert ((hsol (tOfGamma φ) htS).2.2.2).comp φ ht_φ hmap using 1
    simp only [Function.comp_apply, hφ_eq, Real.tan_eq_sin_div_cos]; field_simp [hcos, hg.ne']

/-- Along an angle-parameterized planar gravity-turn trajectory on `Γ ⊆ (-π/2, π/2)` with
`g > 0` and `v > 0`, elapsed time `t(γ)` is strictly decreasing on any convex `Γ`. -/
theorem strictAntiOn_time_of_isPlanarGravityTurnAngleSol {β g : ℝ} {Γ : Set ℝ}
    {v t x z : ℝ → ℝ} (hΓ : Convex ℝ Γ) (hΓ_sub : Γ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hg : 0 < g) (hsol : IsPlanarGravityTurnAngleSol β g Γ v t x z)
    (hv : ∀ φ ∈ Γ, 0 < v φ) : StrictAntiOn t Γ := by
  rw [isPlanarGravityTurnAngleSol_iff] at hsol
  refine strictAntiOn_convex hΓ (fun φ hφ ↦ (hsol φ hφ).2.1) fun φ hφ ↦ ?_
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (hv φ hφ) hg))
    (Real.cos_pos_of_mem_Ioo (hΓ_sub hφ))

/-- Inverse change of independent variable from flight-path angle `γ` back to time `t` along an
angle-parameterized planar gravity-turn trajectory. -/
theorem isPlanarGravityTurnTimeSol_of_angleSol {β g : ℝ} {Γ S : Set ℝ}
    {v t x z gammaOfT : ℝ → ℝ} (hΓ : Convex ℝ Γ)
    (hΓ_sub : Γ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hg : 0 < g)
    (hsol : IsPlanarGravityTurnAngleSol β g Γ v t x z) (hv : ∀ φ ∈ Γ, 0 < v φ)
    (hmap : MapsTo gammaOfT S Γ) (hinv : ∀ τ ∈ S, t (gammaOfT τ) = τ) :
    IsPlanarGravityTurnTimeSol β g S (v ∘ gammaOfT) gammaOfT (x ∘ gammaOfT) (z ∘ gammaOfT) := by
  rw [isPlanarGravityTurnAngleSol_iff] at hsol
  have hγ_der := hasDerivWithinAt_rightInv hΓ (fun φ hφ ↦ (hsol φ hφ).2.1)
    (fun φ hφ ↦ div_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (hv φ hφ) hg))
      (Real.cos_pos_of_mem_Ioo (hΓ_sub hφ))) hmap hinv
  rw [isPlanarGravityTurnTimeSol_iff]; intro τ hτ
  have hφ := hmap hτ
  have hcos : Real.cos (gammaOfT τ) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hΓ_sub hφ)).ne'
  have hv_ne : v (gammaOfT τ) ≠ 0 := (hv (gammaOfT τ) hφ).ne'
  have hγ_τ :
      HasDerivWithinAt gammaOfT (-(g / v (gammaOfT τ)) * Real.cos (gammaOfT τ)) S τ := by
    convert hγ_der τ hτ using 1; field_simp [hcos, hv_ne, hg.ne']
  refine ⟨?_, hγ_τ, ?_, ?_⟩
  · convert ((hsol (gammaOfT τ) hφ).1).comp τ hγ_τ hmap using 1
    simp only [Real.tan_eq_sin_div_cos]; field_simp [hcos, hv_ne, hg.ne']; ring
  · convert ((hsol (gammaOfT τ) hφ).2.2.1).comp τ hγ_τ hmap using 1
    simp only [Function.comp_apply]; field_simp [hv_ne, hg.ne']
  · convert ((hsol (gammaOfT τ) hφ).2.2.2).comp τ hγ_τ hmap using 1
    simp only [Function.comp_apply, Real.tan_eq_sin_div_cos]; field_simp [hcos, hv_ne, hg.ne']

end ChangeOfVariables

/-! ### 3. Analytic Solution Derivatives, Verification, and Uniqueness -/

section AnalyticVerification

private lemma hasDerivAt_one_div_cos {γ : ℝ} (hc : Real.cos γ ≠ 0) :
    HasDerivAt (fun φ ↦ 1 / Real.cos φ) (Real.sin γ / Real.cos γ ^ 2) γ := by
  convert (Real.hasDerivAt_cos γ).inv hc using 1
  · ext φ; exact one_div (Real.cos φ)
  · ring

/-- Derivative of `sec γ + tan γ` on `(-π/2, π/2)`. -/
theorem hasDerivAt_sec_add_tan {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun φ ↦ 1 / Real.cos φ + Real.tan φ)
      ((1 / Real.cos γ) * (1 / Real.cos γ + Real.tan γ)) γ := by
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  convert (hasDerivAt_one_div_cos hc).add (Real.hasDerivAt_tan_of_mem_Ioo hγ) using 1
  rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; ring

private lemma hasDerivAt_sec_add_tan_rpow (β : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun φ ↦ (1 / Real.cos φ + Real.tan φ) ^ β)
      ((β / Real.cos γ) * (1 / Real.cos γ + Real.tan γ) ^ β) γ := by
  have hpos := sec_add_tan_pos hγ
  convert (hasDerivAt_sec_add_tan hγ).rpow_const (p := β) (Or.inl hpos.ne') using 1
  have hsub : (1 / Real.cos γ + Real.tan γ) ^ (β - 1) * (1 / Real.cos γ + Real.tan γ) =
      (1 / Real.cos γ + Real.tan γ) ^ β := by
    conv_lhs => rhs; rw [← Real.rpow_one (1 / Real.cos γ + Real.tan γ)]
    rw [← Real.rpow_add hpos]; congr 1; ring
  calc (β / Real.cos γ) * (1 / Real.cos γ + Real.tan γ) ^ β
    _ = (β / Real.cos γ) *
          ((1 / Real.cos γ + Real.tan γ) ^ (β - 1) *
            (1 / Real.cos γ + Real.tan γ)) := by rw [hsub]
    _ = _ := by ring

/-- Derivative of the analytic gravity-turn speed `gtVelocity β C` on `(-π/2, π/2)`. -/
theorem hasDerivAt_gtVelocity (β C : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (gtVelocity β C)
      (gtVelocity β C γ * Real.tan γ + β * gtVelocity β C γ / Real.cos γ) γ := by
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  convert ((hasDerivAt_one_div_cos hc).const_mul C).mul (hasDerivAt_sec_add_tan_rpow β hγ) using 1
  · ext φ; simp [gtVelocity_apply]
  · simp only [gtVelocity_apply, Real.tan_eq_sin_div_cos]; field_simp [hc]

/-- Derivative of the auxiliary time integral `gtFt β` on `(-π/2, π/2)` whenever `β² ≠ 1`. -/
theorem hasDerivAt_gtFt {β : ℝ} (hβ : β ^ 2 - 1 ≠ 0) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (gtFt β) ((1 / Real.cos γ) ^ 2 * (1 / Real.cos γ + Real.tan γ) ^ β) γ := by
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have hlin : HasDerivAt (fun φ ↦ β / Real.cos φ - Real.tan φ)
      (β * (Real.sin γ / Real.cos γ ^ 2) - 1 / Real.cos γ ^ 2) γ := by
    convert ((hasDerivAt_one_div_cos hc).const_mul β).sub (Real.hasDerivAt_tan_of_mem_Ioo hγ)
      using 1
    ext φ; simp [div_eq_mul_inv]
  convert (hlin.const_mul (1 / (β ^ 2 - 1))).mul (hasDerivAt_sec_add_tan_rpow β hγ) using 1
  · ext φ; simp [gtFt_apply, mul_assoc]
  · rw [Real.tan_eq_sin_div_cos]; field_simp [hc, hβ]; ring

/-- Derivative of the auxiliary downrange integral `gtFx β` on `(-π/2, π/2)` whenever
`4β² ≠ 1`. -/
theorem hasDerivAt_gtFx {β : ℝ} (hβ : 4 * β ^ 2 - 1 ≠ 0) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (gtFx β) ((1 / Real.cos γ) ^ 2 * (1 / Real.cos γ + Real.tan γ) ^ (2 * β)) γ := by
  convert hasDerivAt_gtFt (by convert hβ using 1; ring : (2 * β) ^ 2 - 1 ≠ 0) hγ using 1
  ext φ; simp only [gtFx_apply, gtFt_apply]; ring_nf

/-- Derivative of the auxiliary altitude integral `gtFz β` on `(-π/2, π/2)` whenever
`4β² ≠ 4`. -/
theorem hasDerivAt_gtFz {β : ℝ} (hβ : 4 * β ^ 2 - 4 ≠ 0) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (gtFz β)
      ((1 / Real.cos γ) ^ 2 * Real.tan γ * (1 / Real.cos γ + Real.tan γ) ^ (2 * β)) γ := by
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have htan := Real.hasDerivAt_tan_of_mem_Ioo hγ
  have hterm1 : HasDerivAt (fun φ ↦ 2 * β / Real.cos φ * Real.tan φ)
      ((2 * β * (Real.sin γ / Real.cos γ ^ 2)) * Real.tan γ +
        (2 * β / Real.cos γ) * (1 / Real.cos γ ^ 2)) γ := by
    convert ((hasDerivAt_one_div_cos hc).const_mul (2 * β)).mul htan using 1
    · ext φ; simp [div_eq_mul_inv]
    · ring
  have hfac : HasDerivAt (fun φ ↦ 2 * β / Real.cos φ * Real.tan φ - 2 * Real.tan φ ^ 2 - 1)
      ((2 * β * (Real.sin γ / Real.cos γ ^ 2)) * Real.tan γ +
        (2 * β / Real.cos γ) * (1 / Real.cos γ ^ 2) -
        2 * (2 * Real.tan γ ^ 1 * (1 / Real.cos γ ^ 2))) γ := by
    convert hterm1.sub (((htan.pow 2).const_mul 2).add_const 1) using 1
    ext φ; simp only [Pi.sub_apply, Pi.pow_apply]; ring
  convert (hfac.const_mul (1 / (4 * β ^ 2 - 4))).mul (hasDerivAt_sec_add_tan_rpow (2 * β) hγ)
    using 1
  · ext φ; simp [gtFz_apply, mul_assoc]
  · set u := (1 / Real.cos γ + Real.tan γ) ^ (2 * β)
    have hβ1 : β ^ 2 - 1 ≠ 0 := fun h0 ↦ hβ (by linear_combination 4 * h0)
    have hcoeff : 1 / (4 * β ^ 2 - 4) * (2 * β * (Real.sin γ / Real.cos γ ^ 2) * Real.tan γ +
        2 * β / Real.cos γ * (1 / Real.cos γ ^ 2) -
        2 * (2 * Real.tan γ ^ 1 * (1 / Real.cos γ ^ 2))) +
        1 / (4 * β ^ 2 - 4) * (2 * β / Real.cos γ * Real.tan γ - 2 * Real.tan γ ^ 2 - 1) *
        (2 * β / Real.cos γ) = (1 / Real.cos γ) ^ 2 * Real.tan γ := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hc, hβ, hβ1]
      rw [show Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 by linarith [Real.cos_sq_add_sin_sq γ]]; ring
    calc (1 / Real.cos γ) ^ 2 * Real.tan γ * u = _ := by rw [← hcoeff]; ring

/-- For `β > 1` and `g ≠ 0`, `(gtVelocity, gtTime, gtDownrange, gtAltitude)` solves the
angle-parameterized planar gravity-turn equations on `(-π/2, π/2)`. -/
theorem isPlanarGravityTurnAngleSol_analytic {β g : ℝ} (hβ : 1 < β) (hg : g ≠ 0)
    (C t₀ x₀ z₀ γ₀ : ℝ) :
    IsPlanarGravityTurnAngleSol β g (Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (gtVelocity β C) (gtTime β g C t₀ γ₀) (gtDownrange β g C x₀ γ₀)
      (gtAltitude β g C z₀ γ₀) := by
  have hβ1 : β ^ 2 - 1 ≠ 0 := by nlinarith
  have hβx : 4 * β ^ 2 - 1 ≠ 0 := by nlinarith
  have hβz : 4 * β ^ 2 - 4 ≠ 0 := by nlinarith
  rw [isPlanarGravityTurnAngleSol_iff]; intro γ hγ
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have hrpow_sq :
      ((1 / Real.cos γ + Real.tan γ) ^ β) ^ 2 = (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sec_add_tan_pos hγ).le]; ring_nf
  refine ⟨(hasDerivAt_gtVelocity β C hγ).hasDerivWithinAt, ?_, ?_, ?_⟩
  · convert (((hasDerivAt_gtFt hβ1 hγ).sub_const (gtFt β γ₀)).const_mul
        (-(C / g))).const_add t₀ |>.hasDerivWithinAt using 1
    · ext φ; simp [gtTime_apply]; ring
    · simp only [gtVelocity_apply]; field_simp [hc, hg]
  · convert (((hasDerivAt_gtFx hβx hγ).sub_const (gtFx β γ₀)).const_mul
        (-(C ^ 2 / g))).const_add x₀ |>.hasDerivWithinAt using 1
    · ext φ; simp [gtDownrange_apply]; ring
    · simp only [gtVelocity_apply, mul_pow, ← hrpow_sq]; field_simp [hc, hg]
  · convert (((hasDerivAt_gtFz hβz hγ).sub_const (gtFz β γ₀)).const_mul
        (-(C ^ 2 / g))).const_add z₀ |>.hasDerivWithinAt using 1
    · ext φ; simp [gtAltitude_apply]; ring
    · simp only [gtVelocity_apply, mul_pow, ← hrpow_sq]; field_simp [hc, hg]

/-- Positivity of `gtIntegrationConst β v₀ γ₀` when `v₀ > 0` and `γ₀ ∈ (-π/2, π/2)`. -/
theorem gtIntegrationConst_pos {β v₀ γ₀ : ℝ} (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < gtIntegrationConst β v₀ γ₀ := by
  rw [gtIntegrationConst_apply]
  exact div_pos hv₀ (mul_pos (one_div_pos.mpr (Real.cos_pos_of_mem_Ioo hγ₀))
    (Real.rpow_pos_of_pos (sec_add_tan_pos hγ₀) _))

/-- Positivity of `gtVelocity β C γ` when `C > 0` and `γ ∈ (-π/2, π/2)`. -/
theorem gtVelocity_pos {β C γ : ℝ} (hC : 0 < C)
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < gtVelocity β C γ := by
  rw [gtVelocity_apply]
  exact mul_pos (mul_pos hC (one_div_pos.mpr (Real.cos_pos_of_mem_Ioo hγ)))
    (Real.rpow_pos_of_pos (sec_add_tan_pos hγ) _)

/-- Initial speed matching `gtVelocity β (gtIntegrationConst β v₀ γ₀) γ₀ = v₀`. -/
theorem gtVelocity_gtIntegrationConst_self {β v₀ γ₀ : ℝ}
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gtVelocity β (gtIntegrationConst β v₀ γ₀) γ₀ = v₀ := by
  have hden : (1 / Real.cos γ₀) * (1 / Real.cos γ₀ + Real.tan γ₀) ^ β ≠ 0 :=
    (mul_pos (one_div_pos.mpr (Real.cos_pos_of_mem_Ioo hγ₀))
      (Real.rpow_pos_of_pos (sec_add_tan_pos hγ₀) _)).ne'
  rw [gtVelocity_apply, gtIntegrationConst_apply, mul_assoc, div_mul_cancel₀ _ hden]

/-- Uniqueness of the speed function solving the angle-parameterized gravity-turn ODE on a
convex subset `Γ ⊆ (-π/2, π/2)`. -/
theorem eq_gtVelocity_of_isPlanarGravityTurnAngleSol {β g v₀ γ₀ : ℝ} {Γ : Set ℝ}
    {v t x z : ℝ → ℝ} (hΓ : Convex ℝ Γ) (hΓ_sub : Γ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hγ₀ : γ₀ ∈ Γ) (hsol : IsPlanarGravityTurnAngleSol β g Γ v t x z) (hv₀ : v γ₀ = v₀) :
    ∀ γ ∈ Γ, v γ = gtVelocity β (gtIntegrationConst β v₀ γ₀) γ := by
  rw [isPlanarGravityTurnAngleSol_iff] at hsol
  let φ : ℝ → ℝ := gtVelocity β 1
  have hφ_pos : ∀ γ ∈ Γ, 0 < φ γ := fun γ hγ ↦ gtVelocity_pos one_pos (hΓ_sub hγ)
  have hconst := isConst_convex hΓ (fun γ hγ ↦ by
    convert (hsol γ hγ).1.div ((hasDerivAt_gtVelocity β 1 (hΓ_sub hγ)).hasDerivWithinAt)
      (hφ_pos γ hγ).ne' using 1; ring) γ₀ hγ₀
  intro γ hγ
  have hrat : v γ / φ γ = gtIntegrationConst β v₀ γ₀ := by
    have hc := hconst γ hγ; simp only [Pi.div_apply, hv₀] at hc; dsimp [φ]
    rw [hc]; simp [gtVelocity_apply, gtIntegrationConst_apply]
  simpa [φ, gtVelocity_apply, mul_comm, mul_left_comm, mul_assoc] using
    (div_eq_iff (hφ_pos γ hγ).ne').mp hrat

private lemma eq_of_derivWithin_eq {Γ : Set ℝ} (hΓ : Convex ℝ Γ) {γ₀ : ℝ} (hγ₀ : γ₀ ∈ Γ)
    {f g : ℝ → ℝ} (hder : ∀ γ ∈ Γ, HasDerivWithinAt (fun s ↦ f s - g s) 0 Γ γ)
    (hinit : f γ₀ = g γ₀) : ∀ γ ∈ Γ, f γ = g γ := fun γ hγ ↦ by
  linarith [isConst_convex hΓ hder γ₀ hγ₀ γ hγ]

/-- Uniqueness of the full analytic gravity-turn solution `(v, t, x, z)` on a convex subset
`Γ ⊆ (-π/2, π/2)` when `β > 1` and `g ≠ 0`. -/
theorem eq_analytic_of_isPlanarGravityTurnAngleSol {β g v₀ t₀ x₀ z₀ γ₀ : ℝ}
    {Γ : Set ℝ} {v t x z : ℝ → ℝ} (hβ : 1 < β) (hg : g ≠ 0) (hΓ : Convex ℝ Γ)
    (hΓ_sub : Γ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hγ₀ : γ₀ ∈ Γ)
    (hsol : IsPlanarGravityTurnAngleSol β g Γ v t x z)
    (hv₀ : v γ₀ = v₀) (ht₀ : t γ₀ = t₀) (hx₀ : x γ₀ = x₀) (hz₀ : z γ₀ = z₀) :
    ∀ γ ∈ Γ, v γ = gtVelocity β (gtIntegrationConst β v₀ γ₀) γ ∧
      t γ = gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀ γ ∧
      x γ = gtDownrange β g (gtIntegrationConst β v₀ γ₀) x₀ γ₀ γ ∧
      z γ = gtAltitude β g (gtIntegrationConst β v₀ γ₀) z₀ γ₀ γ := by
  have hv_eq := eq_gtVelocity_of_isPlanarGravityTurnAngleSol hΓ hΓ_sub hγ₀ hsol hv₀
  have hana := isPlanarGravityTurnAngleSol_analytic hβ hg (gtIntegrationConst β v₀ γ₀) t₀ x₀ z₀ γ₀
  rw [isPlanarGravityTurnAngleSol_iff] at hsol hana
  refine fun γ hγ ↦ ⟨hv_eq γ hγ, ?_, ?_, ?_⟩
  · refine eq_of_derivWithin_eq hΓ hγ₀ (fun s hs ↦ ?_) (by simp [ht₀, gtTime_apply]) γ hγ
    convert (hsol s hs).2.1.sub (((hana s (hΓ_sub hs)).2.1).mono hΓ_sub) using 1
    rw [hv_eq s hs, sub_self]
  · refine eq_of_derivWithin_eq hΓ hγ₀ (fun s hs ↦ ?_) (by simp [hx₀, gtDownrange_apply]) γ hγ
    convert (hsol s hs).2.2.1.sub (((hana s (hΓ_sub hs)).2.2.1).mono hΓ_sub) using 1
    rw [hv_eq s hs, sub_self]
  · refine eq_of_derivWithin_eq hΓ hγ₀ (fun s hs ↦ ?_) (by simp [hz₀, gtAltitude_apply]) γ hγ
    convert (hsol s hs).2.2.2.sub (((hana s (hΓ_sub hs)).2.2.2).mono hΓ_sub) using 1
    rw [hv_eq s hs, sub_self]

end AnalyticVerification

/-! ### 4. Proposition 2: Asymptotic Bounds, Squeeze Limits, and Terminal Values -/

section PropositionTwo

/-- Identity `sec^a γ (sec γ + tan γ)^b = cos^(b - a) γ / (1 - sin γ)^b` on `(-π/2, π/2)`. -/
theorem sec_pow_mul_sec_add_tan_rpow {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (a b : ℝ) :
    (1 / Real.cos γ) ^ a * (1 / Real.cos γ + Real.tan γ) ^ b =
      Real.cos γ ^ (b - a) / (1 - Real.sin γ) ^ b := by
  have hc := Real.cos_pos_of_mem_Ioo hγ; have hs := one_sub_sin_pos hγ
  rw [sec_add_tan_eq_cos_div_one_sub_sin hγ, one_div, Real.inv_rpow hc.le,
    Real.div_rpow hc.le hs.le, ← Real.rpow_neg hc.le, mul_div_assoc', ← Real.rpow_add hc]; ring_nf

/-- For `a < b`, `cos^(b - a) γ / (1 - sin γ)^b → 0` as `γ → (-π/2)^+`. -/
theorem tendsto_cos_rpow_div_one_sub_sin_rpow {a b : ℝ} (hab : a < b) :
    Tendsto (fun γ ↦ Real.cos γ ^ (b - a) / (1 - Real.sin γ) ^ b)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
  have hcos : Tendsto Real.cos (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
    have h0 : Real.cos (-(Real.pi / 2)) = 0 := by simp
    exact h0 ▸ Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun γ ↦ 1 - Real.sin γ) (𝓝[>] (-(Real.pi / 2))) (𝓝 2) := by
    convert (continuous_const.sub Real.continuous_sin).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds using 2
    norm_num [Real.sin_neg, Real.sin_pi_div_two]
  simpa [Pi.div_def, zero_div] using (hcos.rpow_const_nhds_zero (sub_pos.mpr hab)).div
    (hsin.rpow_const (p := b) (Or.inl two_ne_zero)) (Real.rpow_pos_of_pos two_pos b).ne'

/-- For `a < b`, `(1 / cos γ)^a * (1 / cos γ + tan γ)^b → 0` as `γ → (-π/2)^+`. -/
theorem tendsto_sec_pow_mul_sec_add_tan_rpow {a b : ℝ} (hab : a < b) :
    Tendsto (fun γ ↦ (1 / Real.cos γ) ^ a * (1 / Real.cos γ + Real.tan γ) ^ b)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
  refine (tendsto_cos_rpow_div_one_sub_sin_rpow hab).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
    with γ hγ
  exact (sec_pow_mul_sec_add_tan_rpow hγ a b).symm

private lemma abs_lin_sec_sub_tan_le {c : ℝ} (hc0 : 0 < c) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |c / Real.cos γ - Real.tan γ| ≤ c / Real.cos γ + 1 / Real.cos γ := by
  have hc := Real.cos_pos_of_mem_Ioo hγ
  calc |c / Real.cos γ - Real.tan γ|
    _ ≤ |c / Real.cos γ| + |Real.tan γ| := abs_sub _ _
    _ ≤ c / Real.cos γ + 1 / Real.cos γ := by
        rw [abs_of_pos (div_pos hc0 hc)]; exact add_le_add le_rfl (abs_tan_le_sec hγ)

/-- Upper bound on `|gtFt β γ|` on `(-π/2, π/2)` for `β > 1`. -/
theorem abs_gtFt_le {β : ℝ} (hβ : 1 < β) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |gtFt β γ| ≤
      (1 / (β ^ 2 - 1)) * (β / Real.cos γ + 1 / Real.cos γ) *
        (1 / Real.cos γ + Real.tan γ) ^ β := by
  have hden : 0 < β ^ 2 - 1 := by nlinarith
  have hu : 0 ≤ (1 / Real.cos γ + Real.tan γ) ^ β :=
    (Real.rpow_pos_of_pos (sec_add_tan_pos hγ) _).le
  rw [gtFt_apply, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hden), abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_lin_sec_sub_tan_le (by linarith) hγ)
      (one_div_pos.mpr hden).le) hu

/-- Upper bound on `|gtFx β γ|` on `(-π/2, π/2)` for `β > 1`. -/
theorem abs_gtFx_le {β : ℝ} (hβ : 1 < β) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |gtFx β γ| ≤
      (1 / (4 * β ^ 2 - 1)) * (2 * β / Real.cos γ + 1 / Real.cos γ) *
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by
  have hden : 0 < 4 * β ^ 2 - 1 := by nlinarith
  have hu : 0 ≤ (1 / Real.cos γ + Real.tan γ) ^ (2 * β) :=
    (Real.rpow_pos_of_pos (sec_add_tan_pos hγ) _).le
  rw [gtFx_apply, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hden), abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_lin_sec_sub_tan_le (by linarith) hγ)
      (one_div_pos.mpr hden).le) hu

/-- Upper bound on `|gtFz β γ|` on `(-π/2, π/2)` for `β > 1`. -/
theorem abs_gtFz_le {β : ℝ} (hβ : 1 < β) {γ : ℝ}
    (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |gtFz β γ| ≤
      (1 / (4 * β ^ 2 - 4)) *
        (2 * β * (1 / Real.cos γ) ^ 2 + 2 * (1 / Real.cos γ) ^ 2 + 1) *
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by
  have hc := Real.cos_pos_of_mem_Ioo hγ; have hden : 0 < 4 * β ^ 2 - 4 := by nlinarith
  have hu : 0 ≤ (1 / Real.cos γ + Real.tan γ) ^ (2 * β) :=
    (Real.rpow_pos_of_pos (sec_add_tan_pos hγ) _).le
  have htan := abs_tan_le_sec hγ
  rw [gtFz_apply, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hden), abs_of_nonneg hu]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hden).le) hu
  have h1 : |2 * β / Real.cos γ * Real.tan γ| ≤ 2 * β * (1 / Real.cos γ) ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos (by linarith) hc)]
    calc 2 * β / Real.cos γ * |Real.tan γ|
      _ ≤ 2 * β / Real.cos γ * (1 / Real.cos γ) := by gcongr
      _ = 2 * β * (1 / Real.cos γ) ^ 2 := by ring
  have h2 : |2 * Real.tan γ ^ 2| ≤ 2 * (1 / Real.cos γ) ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos, abs_pow]; gcongr
  calc |2 * β / Real.cos γ * Real.tan γ - 2 * Real.tan γ ^ 2 - 1|
    _ ≤ |2 * β / Real.cos γ * Real.tan γ - 2 * Real.tan γ ^ 2| + |1| := abs_sub _ _
    _ ≤ |2 * β / Real.cos γ * Real.tan γ| + |2 * Real.tan γ ^ 2| + 1 := by grw [abs_sub, abs_one]
    _ ≤ 2 * β * (1 / Real.cos γ) ^ 2 + 2 * (1 / Real.cos γ) ^ 2 + 1 := by linarith

/-- Along `γ → (-π/2)^+` with `β > 1`, the analytic speed `gtVelocity β C γ → 0`. -/
theorem tendsto_gtVelocity_nhdsGT {β : ℝ} (hβ : 1 < β) (C : ℝ) :
    Tendsto (gtVelocity β C) (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
  simpa [gtVelocity_def, Real.rpow_one, mul_assoc] using
    (tendsto_sec_pow_mul_sec_add_tan_rpow hβ).const_mul C

private lemma tendsto_zero_of_abs_le {f g : ℝ → ℝ} {l : Filter ℝ}
    (hle : ∀ᶠ x in l, |f x| ≤ g x) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun x ↦ norm_nonneg (f x))
      (hle.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)

/-- Along `γ → (-π/2)^+` with `β > 1`, `gtFt β γ → 0`. -/
theorem tendsto_gtFt_nhdsGT {β : ℝ} (hβ : 1 < β) :
    Tendsto (gtFt β) (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
  have hlim : Tendsto (fun γ ↦ ((β + 1) / (β ^ 2 - 1)) *
      ((1 / Real.cos γ) ^ (1 : ℝ) * (1 / Real.cos γ + Real.tan γ) ^ β))
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
    simpa using (tendsto_sec_pow_mul_sec_add_tan_rpow hβ).const_mul ((β + 1) / (β ^ 2 - 1))
  refine tendsto_zero_of_abs_le ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
    with γ hγ
  calc |gtFt β γ|
    _ ≤ (1 / (β ^ 2 - 1)) * (β / Real.cos γ + 1 / Real.cos γ) *
          (1 / Real.cos γ + Real.tan γ) ^ β := abs_gtFt_le hβ hγ
    _ = ((β + 1) / (β ^ 2 - 1)) *
          ((1 / Real.cos γ) ^ (1 : ℝ) * (1 / Real.cos γ + Real.tan γ) ^ β) := by
        rw [Real.rpow_one]; ring

/-- Along `γ → (-π/2)^+` with `β > 1`, `gtFx β γ → 0`. -/
theorem tendsto_gtFx_nhdsGT {β : ℝ} (hβ : 1 < β) :
    Tendsto (gtFx β) (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
  have hlim : Tendsto (fun γ ↦ ((2 * β + 1) / (4 * β ^ 2 - 1)) *
      ((1 / Real.cos γ) ^ (1 : ℝ) * (1 / Real.cos γ + Real.tan γ) ^ (2 * β)))
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
    simpa using
      (tendsto_sec_pow_mul_sec_add_tan_rpow (show (1 : ℝ) < 2 * β by linarith)).const_mul
        ((2 * β + 1) / (4 * β ^ 2 - 1))
  refine tendsto_zero_of_abs_le ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
    with γ hγ
  calc |gtFx β γ|
    _ ≤ (1 / (4 * β ^ 2 - 1)) * (2 * β / Real.cos γ + 1 / Real.cos γ) *
          (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := abs_gtFx_le hβ hγ
    _ = ((2 * β + 1) / (4 * β ^ 2 - 1)) *
          ((1 / Real.cos γ) ^ (1 : ℝ) * (1 / Real.cos γ + Real.tan γ) ^ (2 * β)) := by
        rw [Real.rpow_one]; ring

/-- Along `γ → (-π/2)^+` with `β > 1`, `gtFz β γ → 0`. -/
theorem tendsto_gtFz_nhdsGT {β : ℝ} (hβ : 1 < β) :
    Tendsto (gtFz β) (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
  have h1 := (tendsto_sec_pow_mul_sec_add_tan_rpow (show (2 : ℝ) < 2 * β by linarith)).const_mul
    ((2 * β + 2) / (4 * β ^ 2 - 4))
  have h2 := (tendsto_sec_pow_mul_sec_add_tan_rpow (show (0 : ℝ) < 2 * β by linarith)).const_mul
    (1 / (4 * β ^ 2 - 4))
  have hlim : Tendsto (fun γ ↦ ((2 * β + 2) / (4 * β ^ 2 - 4)) *
        ((1 / Real.cos γ) ^ (2 : ℝ) * (1 / Real.cos γ + Real.tan γ) ^ (2 * β)) +
      (1 / (4 * β ^ 2 - 4)) *
        ((1 / Real.cos γ) ^ (0 : ℝ) * (1 / Real.cos γ + Real.tan γ) ^ (2 * β)))
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by simpa using h1.add h2
  refine tendsto_zero_of_abs_le ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
    with γ hγ
  calc |gtFz β γ|
    _ ≤ (1 / (4 * β ^ 2 - 4)) *
          (2 * β * (1 / Real.cos γ) ^ 2 + 2 * (1 / Real.cos γ) ^ 2 + 1) *
          (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := abs_gtFz_le hβ hγ
    _ = _ := by rw [Real.rpow_zero, Real.rpow_two]; ring

/-- Terminal time limit `gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀ γ → gtFinalTime` as
`γ → (-π/2)^+` for `β > 1`. -/
theorem tendsto_gtTime_nhdsGT {β g t₀ v₀ γ₀ : ℝ} (hβ : 1 < β) (hg : g ≠ 0)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (gtFinalTime β g t₀ v₀ γ₀)) := by
  let C := gtIntegrationConst β v₀ γ₀
  have hlim : Tendsto (gtTime β g C t₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (t₀ - (C / g) * (0 - gtFt β γ₀))) := by
    simpa [gtTime_def] using tendsto_const_nhds.sub
      (((tendsto_gtFt_nhdsGT hβ).sub tendsto_const_nhds).const_mul (C / g))
  have hc : Real.cos γ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ₀).ne'
  have hu : (1 / Real.cos γ₀ + Real.tan γ₀) ^ β ≠ 0 :=
    (Real.rpow_pos_of_pos (sec_add_tan_pos hγ₀) _).ne'
  have hβ1 : β ^ 2 - 1 ≠ 0 := by nlinarith
  have heq : t₀ - (C / g) * (0 - gtFt β γ₀) = gtFinalTime β g t₀ v₀ γ₀ := by
    dsimp only [C]; rw [gtIntegrationConst_apply, gtFt_apply, gtFinalTime_apply]
    set u := (1 / Real.cos γ₀ + Real.tan γ₀) ^ β
    field_simp [hc, hu, hg, hβ1]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; ring
  rwa [heq] at hlim

/-- Terminal downrange limit `gtDownrange β g (gtIntegrationConst β v₀ γ₀) x₀ γ₀ γ →
gtFinalDownrange` as `γ → (-π/2)^+` for `β > 1`. -/
theorem tendsto_gtDownrange_nhdsGT {β g x₀ v₀ γ₀ : ℝ} (hβ : 1 < β) (hg : g ≠ 0)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtDownrange β g (gtIntegrationConst β v₀ γ₀) x₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (gtFinalDownrange β g x₀ v₀ γ₀)) := by
  let C := gtIntegrationConst β v₀ γ₀
  have hlim : Tendsto (gtDownrange β g C x₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (x₀ - (C ^ 2 / g) * (0 - gtFx β γ₀))) := by
    simpa [gtDownrange_def] using tendsto_const_nhds.sub
      (((tendsto_gtFx_nhdsGT hβ).sub tendsto_const_nhds).const_mul (C ^ 2 / g))
  have hc : Real.cos γ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ₀).ne'
  have hu_pos := sec_add_tan_pos hγ₀
  have hu2 : ((1 / Real.cos γ₀ + Real.tan γ₀) ^ β) ^ 2 =
      (1 / Real.cos γ₀ + Real.tan γ₀) ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; ring_nf
  have hu : (1 / Real.cos γ₀ + Real.tan γ₀) ^ (2 * β) ≠ 0 :=
    (Real.rpow_pos_of_pos hu_pos _).ne'
  have hβx : 4 * β ^ 2 - 1 ≠ 0 := by nlinarith
  have heq : x₀ - (C ^ 2 / g) * (0 - gtFx β γ₀) = gtFinalDownrange β g x₀ v₀ γ₀ := by
    dsimp only [C]; rw [gtIntegrationConst_apply, gtFx_apply, gtFinalDownrange_apply]
    simp only [div_pow, mul_pow, hu2]; set u := (1 / Real.cos γ₀ + Real.tan γ₀) ^ (2 * β)
    field_simp [hc, hu, hg, hβx]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; ring
  rwa [heq] at hlim

/-- Terminal altitude limit `gtAltitude β g (gtIntegrationConst β v₀ γ₀) z₀ γ₀ γ →
gtFinalAltitude` as `γ → (-π/2)^+` for `β > 1`. -/
theorem tendsto_gtAltitude_nhdsGT {β g z₀ v₀ γ₀ : ℝ} (hβ : 1 < β) (hg : g ≠ 0)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtAltitude β g (gtIntegrationConst β v₀ γ₀) z₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (gtFinalAltitude β g z₀ v₀ γ₀)) := by
  let C := gtIntegrationConst β v₀ γ₀
  have hlim : Tendsto (gtAltitude β g C z₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (z₀ - (C ^ 2 / g) * (0 - gtFz β γ₀))) := by
    simpa [gtAltitude_def] using tendsto_const_nhds.sub
      (((tendsto_gtFz_nhdsGT hβ).sub tendsto_const_nhds).const_mul (C ^ 2 / g))
  have hc : Real.cos γ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ₀).ne'
  have hu_pos := sec_add_tan_pos hγ₀
  have hu2 : ((1 / Real.cos γ₀ + Real.tan γ₀) ^ β) ^ 2 =
      (1 / Real.cos γ₀ + Real.tan γ₀) ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; ring_nf
  have hu : (1 / Real.cos γ₀ + Real.tan γ₀) ^ (2 * β) ≠ 0 :=
    (Real.rpow_pos_of_pos hu_pos _).ne'
  have hβz : 4 * β ^ 2 - 4 ≠ 0 := by nlinarith
  have heq : z₀ - (C ^ 2 / g) * (0 - gtFz β γ₀) = gtFinalAltitude β g z₀ v₀ γ₀ := by
    dsimp only [C]; rw [gtIntegrationConst_apply, gtFz_apply, gtFinalAltitude_apply]
    simp only [div_pow, mul_pow, hu2]; set u := (1 / Real.cos γ₀ + Real.tan γ₀) ^ (2 * β)
    field_simp [hc, hu, hg, hβz]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
    rw [show Real.cos γ₀ ^ 2 = 1 - Real.sin γ₀ ^ 2 by linarith [Real.cos_sq_add_sin_sq γ₀]]; ring
  rwa [heq] at hlim

end PropositionTwo

/-! ### 5. Time-Domain Analytic Trajectory and Proposition 1 (Lyapunov Convergence) -/

section TimeTrajectoryAndPropositionOne

/-- Flight-path angle `γ(t)` along the analytic gravity turn, obtained by inverting `gtTime` on
`(-π/2, γ₀]`. -/
noncomputable def gtAngleOfTime (β g t₀ v₀ γ₀ t : ℝ) : ℝ :=
  Function.invFunOn (gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀)
    (Ioc (-(Real.pi / 2)) γ₀) t

/-- Definitional rewrite for `gtAngleOfTime`. -/
theorem gtAngleOfTime_def (β g t₀ v₀ γ₀ : ℝ) :
    gtAngleOfTime β g t₀ v₀ γ₀ =
      Function.invFunOn (gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀)
        (Ioc (-(Real.pi / 2)) γ₀) := by rfl

/-- Pointwise evaluation rewrite for `gtAngleOfTime`. -/
@[simp]
theorem gtAngleOfTime_apply (β g t₀ v₀ γ₀ t : ℝ) :
    gtAngleOfTime β g t₀ v₀ γ₀ t =
      Function.invFunOn (gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀)
        (Ioc (-(Real.pi / 2)) γ₀) t := by rfl

/-- For `β > 1`, `g > 0`, and `v₀ > 0`, the final time satisfies
`t₀ < gtFinalTime β g t₀ v₀ γ₀`. -/
theorem lt_gtFinalTime {β g t₀ v₀ γ₀ : ℝ} (hβ : 1 < β) (hg : 0 < g) (hv₀ : 0 < v₀) :
    t₀ < gtFinalTime β g t₀ v₀ γ₀ := by
  rw [gtFinalTime_apply]
  have h1 : 0 < β ^ 2 - 1 := by nlinarith
  have h2 : 0 < β - Real.sin γ₀ := by linarith [Real.sin_le_one γ₀]
  linarith [mul_pos (div_pos hv₀ (mul_pos h1 hg)) h2]

private lemma image_Ioc_of_tendsto_gt {T : ℝ → ℝ} {γ₀ t₀ t : ℝ}
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hcont : ContinuousOn T (Ioo (-(Real.pi / 2)) (Real.pi / 2))) (hT₀ : T γ₀ = t₀)
    (ht : t₀ ≤ t) (hev : ∀ᶠ φ in 𝓝[>] (-(Real.pi / 2)), t < T φ) :
    t ∈ T '' Ioc (-(Real.pi / 2)) γ₀ := by
  rcases eq_or_lt_of_le ht with rfl | _
  · exact ⟨γ₀, ⟨hγ₀.1, le_rfl⟩, hT₀⟩
  · rcases (hev.and (Ioo_mem_nhdsGT hγ₀.1)).exists with ⟨γ₁, hTγ₁, hγ₁⟩
    rcases intermediate_value_Icc' hγ₁.2.le
        (hcont.mono (Icc_subset_Ioo hγ₁.1 hγ₀.2)) ⟨hT₀ ▸ ht, hTγ₁.le⟩ with ⟨γ, hγ_cc, hTγ⟩
    exact ⟨γ, ⟨lt_of_lt_of_le hγ₁.1 hγ_cc.1, hγ_cc.2⟩, hTγ⟩

private lemma timeSol_of_angleSol_Ioc {β g t₀ v₀ γ₀ : ℝ} {S : Set ℝ} {T X Z : ℝ → ℝ}
    (hg : 0 < g) (hv₀ : 0 < v₀) (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hana : IsPlanarGravityTurnAngleSol β g (Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (gtVelocity β (gtIntegrationConst β v₀ γ₀)) T X Z)
    (hT₀ : T γ₀ = t₀) (him : S ⊆ T '' Ioc (-(Real.pi / 2)) γ₀) :
    let γ := Function.invFunOn T (Ioc (-(Real.pi / 2)) γ₀)
    let C := gtIntegrationConst β v₀ γ₀
    IsPlanarGravityTurnTimeSol β g S (gtVelocity β C ∘ γ) γ (X ∘ γ) (Z ∘ γ) ∧
      StrictAntiOn T (Ioc (-(Real.pi / 2)) γ₀) ∧ (t₀ ∈ S → γ t₀ = γ₀) ∧
      (∀ t ∈ S, 0 < (gtVelocity β C ∘ γ) t ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  let C := gtIntegrationConst β v₀ γ₀; let Γ := Ioc (-(Real.pi / 2)) γ₀
  let γ := Function.invFunOn T Γ
  have hΓ_sub : Γ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun _ h ↦
    ⟨h.1, lt_of_le_of_lt h.2 hγ₀.2⟩
  have hC := gtIntegrationConst_pos (β := β) hv₀ hγ₀; rw [isPlanarGravityTurnAngleSol_iff] at hana
  have hana_Γ : IsPlanarGravityTurnAngleSol β g Γ (gtVelocity β C) T X Z := by
    rw [isPlanarGravityTurnAngleSol_iff]; intro φ hφ; have h := hana φ (hΓ_sub hφ)
    exact ⟨h.1.mono hΓ_sub, h.2.1.mono hΓ_sub, h.2.2.1.mono hΓ_sub, h.2.2.2.mono hΓ_sub⟩
  have hmap : MapsTo γ S Γ := fun t ht ↦ Function.invFunOn_mem (him ht)
  have hinv : ∀ t ∈ S, T (γ t) = t := fun t ht ↦ Function.invFunOn_eq (him ht)
  have hsol := isPlanarGravityTurnTimeSol_of_angleSol (convex_Ioc _ _) hΓ_sub hg hana_Γ
    (fun φ hφ ↦ gtVelocity_pos hC (hΓ_sub hφ)) hmap hinv
  have hT_anti := strictAntiOn_time_of_isPlanarGravityTurnAngleSol (convex_Ioc _ _) hΓ_sub hg
    hana_Γ (fun φ hφ ↦ gtVelocity_pos hC (hΓ_sub hφ))
  refine ⟨hsol, hT_anti, fun ht₀ ↦ ?_, fun t ht ↦
    ⟨gtVelocity_pos hC (hΓ_sub (hmap ht)), hΓ_sub (hmap ht)⟩⟩
  exact hT_anti.injOn (hmap ht₀) ⟨hγ₀.1, le_rfl⟩ (by rw [hinv t₀ ht₀, hT₀])

private lemma gtTime_image_Ioc {β g t₀ v₀ γ₀ : ℝ} (hβ : 1 < β) (hg : 0 < g)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Ico t₀ (gtFinalTime β g t₀ v₀ γ₀) ⊆
      gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀ '' Ioc (-(Real.pi / 2)) γ₀ := by
  have hana := (isPlanarGravityTurnAngleSol_iff _ _ _ _ _ _ _).mp
    (isPlanarGravityTurnAngleSol_analytic hβ hg.ne' (gtIntegrationConst β v₀ γ₀) t₀ 0 0 γ₀)
  exact fun t ht ↦ image_Ioc_of_tendsto_gt hγ₀ (fun γ hγ ↦ (hana γ hγ).2.1.continuousWithinAt)
    (by rw [gtTime_apply]; ring) ht.1
    ((tendsto_gtTime_nhdsGT hβ hg.ne' hγ₀).eventually (Ioi_mem_nhds ht.2))

/-- For `β > 1`, `g > 0`, `v₀ > 0`, and `γ₀ ∈ (-π/2, π/2)`, the analytic trajectory
parameterized by time on `[t₀, t_f)` solves the planar gravity-turn equations of motion and
satisfies the initial conditions at `t₀`. -/
theorem isPlanarGravityTurnTimeSol_analytic {β g t₀ v₀ γ₀ x₀ z₀ : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let C := gtIntegrationConst β v₀ γ₀
    let γ := gtAngleOfTime β g t₀ v₀ γ₀
    let t_f := gtFinalTime β g t₀ v₀ γ₀
    IsPlanarGravityTurnTimeSol β g (Ico t₀ t_f)
      (gtVelocity β C ∘ γ) γ (gtDownrange β g C x₀ γ₀ ∘ γ) (gtAltitude β g C z₀ γ₀ ∘ γ) ∧
      gtVelocity β C (γ t₀) = v₀ ∧ γ t₀ = γ₀ ∧
      gtDownrange β g C x₀ γ₀ (γ t₀) = x₀ ∧ gtAltitude β g C z₀ γ₀ (γ t₀) = z₀ := by
  let C := gtIntegrationConst β v₀ γ₀
  have hres := timeSol_of_angleSol_Ioc (t₀ := t₀) hg hv₀ hγ₀
    (isPlanarGravityTurnAngleSol_analytic hβ hg.ne' C t₀ x₀ z₀ γ₀)
    (by rw [gtTime_apply]; ring) (gtTime_image_Ioc hβ hg hγ₀)
  have hγ₀_eq : gtAngleOfTime β g t₀ v₀ γ₀ t₀ = γ₀ :=
    hres.2.2.1 ⟨le_rfl, lt_gtFinalTime hβ hg hv₀⟩
  refine ⟨hres.1, ?_, hγ₀_eq, ?_, ?_⟩
  · change gtVelocity β C (gtAngleOfTime β g t₀ v₀ γ₀ t₀) = v₀
    rw [hγ₀_eq]; exact gtVelocity_gtIntegrationConst_self hγ₀
  · change gtDownrange β g C x₀ γ₀ (gtAngleOfTime β g t₀ v₀ γ₀ t₀) = x₀
    rw [hγ₀_eq]; simp [gtDownrange_apply]
  · change gtAltitude β g C z₀ γ₀ (gtAngleOfTime β g t₀ v₀ γ₀ t₀) = z₀
    rw [hγ₀_eq]; simp [gtAltitude_apply]

/-- Finite-time convergence of the flight-path angle `γ(t) → (-π/2)^+` as `t → t_f^-` for
`β > 1`. -/
theorem tendsto_gtAngleOfTime_nhdsLT {β g t₀ v₀ γ₀ : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtAngleOfTime β g t₀ v₀ γ₀)
      (𝓝[<] (gtFinalTime β g t₀ v₀ γ₀)) (𝓝[>] (-(Real.pi / 2))) := by
  let C := gtIntegrationConst β v₀ γ₀; let T := gtTime β g C t₀ γ₀
  let t_f := gtFinalTime β g t₀ v₀ γ₀; let Γ := Ioc (-(Real.pi / 2)) γ₀
  have him := gtTime_image_Ioc (t₀ := t₀) (v₀ := v₀) hβ hg hγ₀
  have hT_anti := (timeSol_of_angleSol_Ioc (t₀ := t₀) hg hv₀ hγ₀
    (isPlanarGravityTurnAngleSol_analytic hβ hg.ne' C t₀ 0 0 γ₀)
    (by rw [gtTime_apply]; ring) him).2.1
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    (Filter.eventually_mem_set.mpr (Ico_mem_nhdsLT (lt_gtFinalTime hβ hg hv₀))).mono fun t ht ↦
      (Function.invFunOn_mem (him ht)).1⟩
  let γ₁ := min γ₀ (-(Real.pi / 2) + ε / 2)
  have hγ₁_mem : γ₁ ∈ Γ := ⟨lt_min hγ₀.1 (by linarith), min_le_left _ _⟩
  let γ₂ := (-(Real.pi / 2) + γ₁) / 2
  have hγ₂_mem : γ₂ ∈ Γ := by
    dsimp only [γ₂]; exact ⟨by linarith [hγ₁_mem.1], by linarith [hγ₁_mem.1, hγ₁_mem.2]⟩
  have hT_le : T γ₂ ≤ t_f :=
    ge_of_tendsto (tendsto_gtTime_nhdsGT (t₀ := t₀) (v₀ := v₀) hβ hg.ne' hγ₀)
      ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hγ₂_mem.1)).mono fun φ hφ ↦
        (hT_anti ⟨hφ.1, le_trans hφ.2.le hγ₂_mem.2⟩ hγ₂_mem hφ.2).le)
  have ht₁_lt : T γ₁ < t_f := by
    have hlt12 : γ₂ < γ₁ := by dsimp only [γ₂]; linarith [hγ₁_mem.1]
    exact lt_of_lt_of_le (hT_anti hγ₂_mem hγ₁_mem hlt12) hT_le
  filter_upwards [Ico_mem_nhdsLT (lt_gtFinalTime hβ hg hv₀),
    nhdsWithin_le_nhds (Ioi_mem_nhds ht₁_lt)] with t ht ht_gt
  have hγ_mem : gtAngleOfTime β g t₀ v₀ γ₀ t ∈ Γ := Function.invFunOn_mem (him ht)
  have hγ_lt : gtAngleOfTime β g t₀ v₀ γ₀ t < γ₁ := by
    by_contra hle; push Not at hle
    have hT_eq : T (gtAngleOfTime β g t₀ v₀ γ₀ t) = t := Function.invFunOn_eq (him ht)
    have hT_le' : T (gtAngleOfTime β g t₀ v₀ γ₀ t) ≤ T γ₁ := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (hT_anti hγ₁_mem hγ_mem hlt).le
    linarith [ht_gt.out]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hγ_mem.1], by linarith [min_le_right γ₀ (-(Real.pi / 2) + ε / 2)]⟩

/-- Finite-time convergence of speed `v(t) → 0` as `t → t_f^-` for `β > 1`. -/
theorem tendsto_gtVelocity_comp_gtAngleOfTime {β g t₀ v₀ γ₀ : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtVelocity β (gtIntegrationConst β v₀ γ₀) ∘ gtAngleOfTime β g t₀ v₀ γ₀)
      (𝓝[<] (gtFinalTime β g t₀ v₀ γ₀)) (𝓝 0) :=
  (tendsto_gtVelocity_nhdsGT hβ _).comp (tendsto_gtAngleOfTime_nhdsLT hβ hg hv₀ hγ₀)

/-- Finite-time convergence of downrange `x(t) → gtFinalDownrange` as `t → t_f^-` for `β > 1`. -/
theorem tendsto_gtDownrange_comp_gtAngleOfTime {β g t₀ v₀ γ₀ x₀ : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtDownrange β g (gtIntegrationConst β v₀ γ₀) x₀ γ₀ ∘ gtAngleOfTime β g t₀ v₀ γ₀)
      (𝓝[<] (gtFinalTime β g t₀ v₀ γ₀)) (𝓝 (gtFinalDownrange β g x₀ v₀ γ₀)) :=
  (tendsto_gtDownrange_nhdsGT hβ hg.ne' hγ₀).comp (tendsto_gtAngleOfTime_nhdsLT hβ hg hv₀ hγ₀)

/-- Finite-time convergence of altitude `z(t) → gtFinalAltitude` as `t → t_f^-` for `β > 1`. -/
theorem tendsto_gtAltitude_comp_gtAngleOfTime {β g t₀ v₀ γ₀ z₀ : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtAltitude β g (gtIntegrationConst β v₀ γ₀) z₀ γ₀ ∘ gtAngleOfTime β g t₀ v₀ γ₀)
      (𝓝[<] (gtFinalTime β g t₀ v₀ γ₀)) (𝓝 (gtFinalAltitude β g z₀ v₀ γ₀)) :=
  (tendsto_gtAltitude_nhdsGT hβ hg.ne' hγ₀).comp (tendsto_gtAngleOfTime_nhdsLT hβ hg hv₀ hγ₀)

/-- Candidate Lyapunov function `V(γ) = (γ + π/2)^2` for Proposition 1. -/
noncomputable def gtLyapunov (γ : ℝ) : ℝ :=
  (γ + Real.pi / 2) ^ 2

/-- Definitional rewrite for `gtLyapunov`. -/
theorem gtLyapunov_def : gtLyapunov = fun γ ↦ (γ + Real.pi / 2) ^ 2 := by rfl

/-- Pointwise evaluation rewrite for `gtLyapunov`. -/
@[simp]
theorem gtLyapunov_apply (γ : ℝ) : gtLyapunov γ = (γ + Real.pi / 2) ^ 2 := by rfl

/-- Nonnegativity of `gtLyapunov γ`, strict positivity for `γ ≠ -π/2`, and
`gtLyapunov (-π/2) = 0`. -/
theorem gtLyapunov_properties (γ : ℝ) :
    0 ≤ gtLyapunov γ ∧ (γ ≠ -(Real.pi / 2) → 0 < gtLyapunov γ) ∧
      gtLyapunov (-(Real.pi / 2)) = 0 := by
  refine ⟨sq_nonneg _, fun hne ↦ sq_pos_of_ne_zero ?_, by simp⟩
  intro h0; apply hne; linarith

/-- Lyapunov derivative identity and strict negativity along any planar gravity-turn trajectory
with `g > 0`, `v t > 0`, and `γ t ∈ (-π/2, π/2)`. -/
theorem hasDerivWithinAt_lyapunov_of_timeSol {β g : ℝ} {S : Set ℝ} {v γ x z : ℝ → ℝ}
    (hg : 0 < g) (hsol : IsPlanarGravityTurnTimeSol β g S v γ x z)
    {t : ℝ} (ht : t ∈ S) (hv : 0 < v t)
    (hγ : γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivWithinAt (gtLyapunov ∘ γ)
      (-2 * (γ t + Real.pi / 2) * (g / v t) * Real.cos (γ t)) S t ∧
      -2 * (γ t + Real.pi / 2) * (g / v t) * Real.cos (γ t) < 0 := by
  rw [isPlanarGravityTurnTimeSol_iff] at hsol
  have hder : HasDerivWithinAt (gtLyapunov ∘ γ)
      (-2 * (γ t + Real.pi / 2) * (g / v t) * Real.cos (γ t)) S t := by
    convert ((hsol t ht).2.1.add_const (Real.pi / 2)).pow 2 using 1
    · rfl
    · norm_num; ring
  have hprod : 0 < (γ t + Real.pi / 2) * (g / v t) * Real.cos (γ t) :=
    mul_pos (mul_pos (by linarith [hγ.1]) (div_pos hg hv)) (Real.cos_pos_of_mem_Ioo hγ)
  exact ⟨hder, by linarith⟩

/-- Global-time asymptotic convergence `γ(t) → -π/2` as `t → ∞` for any planar gravity-turn
trajectory with `β ≥ 0` remaining on `[t₀, ∞)` with `v > 0` and `γ ∈ (-π/2, π/2)`. -/
theorem tendsto_angle_atTop_of_isPlanarGravityTurnTimeSol {β g t₀ : ℝ} {v γ x z : ℝ → ℝ}
    (hβ : 0 ≤ β) (hg : 0 < g) (hsol : IsPlanarGravityTurnTimeSol β g (Ici t₀) v γ x z)
    (hdom : ∀ t ∈ Ici t₀, 0 < v t ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto γ atTop (𝓝 (-(Real.pi / 2))) := by
  rw [isPlanarGravityTurnTimeSol_iff] at hsol
  let u : ℝ → ℝ := fun t ↦ 1 / Real.cos (γ t) + Real.tan (γ t)
  have hu_pos : ∀ t ∈ Ici t₀, 0 < u t := fun t ht ↦ sec_add_tan_pos (hdom t ht).2
  have hv_bound : ∀ t ∈ Ici t₀, v t ≤ v t₀ + g * (t - t₀) := by
    have hw_anti := antitoneOn_convex (convex_Ici t₀)
      (f := fun t ↦ v t - g * (t - t₀)) (f' := fun t ↦ -g * (β + Real.sin (γ t)) - g)
      (fun t ht ↦ (hsol t ht).1.sub (by
        convert (((hasDerivAt_id t).sub_const t₀).const_mul g).hasDerivWithinAt using 1
        · ext s; simp
        · ring))
      (fun t _ ↦ by
        have : 0 ≤ β + Real.sin (γ t) + 1 := by linarith [Real.neg_one_le_sin (γ t)]
        nlinarith)
    intro t ht; have h := hw_anti self_mem_Ici ht ht
    simp only [sub_self, mul_zero, sub_zero] at h; linarith
  have hlin_pos : ∀ t ∈ Ici t₀, 0 < v t₀ + g * (t - t₀) := fun t ht ↦ by
    nlinarith [(hdom t₀ self_mem_Ici).1, sub_nonneg.mpr ht]
  have hu_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt u (-(g / v t) * u t) (Ici t₀) t := fun t ht ↦ by
    convert (hasDerivAt_sec_add_tan (hdom t ht).2).hasDerivWithinAt.comp t
      (hsol t ht).2.1 (fun _ _ ↦ mem_univ _) using 1
    · rfl
    · have hc : Real.cos (γ t) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hdom t ht).2).ne'
      dsimp [u]; field_simp [hc]
  let M : ℝ → ℝ := fun t ↦ Real.log (u t) + Real.log (v t₀ + g * (t - t₀))
  have hM_anti : AntitoneOn M (Ici t₀) := by
    refine antitoneOn_convex (convex_Ici t₀)
      (f' := fun t ↦ -(g / v t) + g / (v t₀ + g * (t - t₀))) (fun t ht ↦ ?_)
      (fun t ht ↦ by
        linarith [div_le_div_of_nonneg_left hg.le (hdom t ht).1 (hv_bound t ht)])
    have h1 : HasDerivWithinAt (fun s ↦ Real.log (u s)) (-(g / v t)) (Ici t₀) t := by
      convert (hu_deriv t ht).log (hu_pos t ht).ne' using 1; field_simp [(hu_pos t ht).ne']
    have hlin : HasDerivWithinAt (fun s ↦ v t₀ + g * (s - t₀)) g (Ici t₀) t := by
      convert ((((hasDerivAt_id t).sub_const t₀).const_mul g).const_add (v t₀)).hasDerivWithinAt
        using 1
      · ext s; simp
      · ring
    exact h1.add (hlin.log (hlin_pos t ht).ne')
  have hu_le : ∀ t ∈ Ici t₀, u t ≤ (u t₀ * v t₀) / (v t₀ + g * (t - t₀)) := fun t ht ↦ by
    have hlog_le : Real.log (u t * (v t₀ + g * (t - t₀))) ≤ Real.log (u t₀ * v t₀) := by
      rw [Real.log_mul (hu_pos t ht).ne' (hlin_pos t ht).ne',
        Real.log_mul (hu_pos t₀ self_mem_Ici).ne' (hdom t₀ self_mem_Ici).1.ne']
      simpa [M] using hM_anti self_mem_Ici ht ht
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (mul_pos (hu_pos t ht) (hlin_pos t ht)),
      Real.exp_log (mul_pos (hu_pos t₀ self_mem_Ici) (hdom t₀ self_mem_Ici).1)] at hexp
    exact (le_div_iff₀ (hlin_pos t ht)).mpr hexp
  have hden_top : Tendsto (fun t ↦ v t₀ + g * (t - t₀)) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (t₀ + (B - v t₀) / g)).mono fun t ht ↦ by
      have : (B - v t₀) / g ≤ t - t₀ := by linarith
      have hmul : B - v t₀ ≤ g * (t - t₀) := by
        calc B - v t₀ = g * ((B - v t₀) / g) := by field_simp [hg.ne']
          _ ≤ g * (t - t₀) := mul_le_mul_of_nonneg_left this hg.le
      linarith
  have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_nhds.div_atTop hden_top)
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hu_pos t ht).le)
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hu_le t ht)
  have h1sin_lim : Tendsto (fun t ↦ 1 + Real.sin (γ t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (one_add_sin_pos (hdom t ht).2).le)
      (eventually_ge_atTop t₀ |>.mono fun t ht ↦ ?_)
    have hc : Real.cos (γ t) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hdom t ht).2).ne'
    have hcs : u t * Real.cos (γ t) = 1 + Real.sin (γ t) := by
      dsimp [u]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
    exact hcs ▸ mul_le_of_le_one_right (hu_pos t ht).le (Real.cos_le_one (γ t))
  have harcsin_lim :
      Tendsto (fun t ↦ Real.arcsin (Real.sin (γ t))) atTop (𝓝 (-(Real.pi / 2))) := by
    have hsin_lim : Tendsto (fun t ↦ Real.sin (γ t)) atTop (𝓝 (-1)) := by
      simpa using (h1sin_lim.const_sub 1).neg
    simpa [Real.arcsin_neg_one] using hsin_lim.arcsin
  refine harcsin_lim.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact Real.arcsin_sin (hdom t ht).2.1.le (hdom t ht).2.2.le

private lemma tendsto_const_sub_mul_sub_atBot {a b c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ a - c * (x - b)) atBot atTop := by
  rw [tendsto_atTop]; intro M; rw [eventually_atBot]
  refine ⟨b - (M - a) / c, fun x hx ↦ ?_⟩
  have : c * (x - b) ≤ -(M - a) := by
    calc c * (x - b) ≤ c * (-((M - a) / c)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = -(M - a) := by field_simp [hc.ne']
  linarith

private lemma tendsto_sec_add_tan_nhdsGT_zero :
    Tendsto (fun γ ↦ 1 / Real.cos γ + Real.tan γ) (𝓝[>] (-(Real.pi / 2))) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨?_,
    (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hlt)).mono fun _ hγ ↦ sec_add_tan_pos hγ⟩
  have hlim : Tendsto (fun γ ↦ Real.cos γ / (1 - Real.sin γ))
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
    simpa [Real.rpow_one] using
      tendsto_cos_rpow_div_one_sub_sin_rpow (show (0 : ℝ) < 1 by norm_num)
  refine hlim.congr' ?_
  exact (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hlt)).mono fun _ hγ ↦
    (sec_add_tan_eq_cos_div_one_sub_sin hγ).symm

/-- For `0 ≤ β < 1`, `g > 0`, `v₀ > 0`, and `γ₀ ∈ (-π/2, π/2)`, `gtTime` diverges to `+∞` as
`γ → (-π/2)^+`. -/
theorem gtTime_diverges_of_nonneg_lt_one {β g t₀ v₀ γ₀ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (gtTime β g (gtIntegrationConst β v₀ γ₀) t₀ γ₀)
      (𝓝[>] (-(Real.pi / 2))) atTop := by
  have hβ_sq : β ^ 2 - 1 ≠ 0 := by nlinarith
  have hC := gtIntegrationConst_pos (β := β) hv₀ hγ₀
  have hFt_eq : ∀ γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      gtFt β γ = ((1 / Real.cos γ + Real.tan γ) ^ (β + 1) / (β + 1) +
        (1 / Real.cos γ + Real.tan γ) ^ (β - 1) / (β - 1)) / 2 := fun γ hγ ↦ by
    set u := 1 / Real.cos γ + Real.tan γ; have hu := sec_add_tan_pos hγ
    have hinv : u⁻¹ = 1 / Real.cos γ - Real.tan γ :=
      inv_eq_of_mul_eq_one_right (sec_add_tan_mul_sec_sub_tan (Real.cos_pos_of_mem_Ioo hγ).ne')
    have hsec : 1 / Real.cos γ = (u + u⁻¹) / 2 := by linarith
    have htan : Real.tan γ = (u - u⁻¹) / 2 := by linarith
    have hup : u ^ (β + 1) = u ^ β * u := by rw [Real.rpow_add hu, Real.rpow_one]
    have hum : u ^ (β - 1) = u ^ β * u⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_neg_one]
    have hβp : β + 1 ≠ 0 := by linarith
    have hβm : β - 1 ≠ 0 := by linarith
    calc gtFt β γ
      _ = (1 / (β ^ 2 - 1)) * (β * (1 / Real.cos γ) - Real.tan γ) * u ^ β := by
          rw [gtFt_apply, div_eq_mul_inv (a := β), ← one_div]
      _ = (1 / (β ^ 2 - 1)) * (β * ((u + u⁻¹) / 2) - (u - u⁻¹) / 2) * u ^ β := by
          rw [hsec, htan]
      _ = ((u ^ β * u) / (β + 1) + (u ^ β * u⁻¹) / (β - 1)) / 2 := by
          field_simp [hβ_sq, hβp, hβm, hu.ne']; ring
      _ = _ := by rw [← hup, ← hum]
  have hu := tendsto_sec_add_tan_nhdsGT_zero
  have h1 : Tendsto (fun γ ↦ (1 / Real.cos γ + Real.tan γ) ^ (β + 1) / (β + 1))
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (β + 1)) (𝓝[>] 0) (𝓝 0) :=
      Tendsto.rpow_const_nhds_zero (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.continuousAt.tendsto : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)))
        (show (0 : ℝ) < β + 1 by linarith)
    simpa [zero_div] using (hpow.comp hu).div_const (β + 1)
  have h2 : Tendsto (fun γ ↦ (1 / Real.cos γ + Real.tan γ) ^ (β - 1) / (β - 1))
      (𝓝[>] (-(Real.pi / 2))) atBot := by
    have hmul := ((tendsto_rpow_neg_nhdsGT_zero (by linarith : β - 1 < 0)).comp hu
      ).const_mul_atTop_of_neg (inv_lt_zero.mpr (by linarith : β - 1 < 0))
    simpa [div_eq_mul_inv, mul_comm] using hmul
  have hFt_bot : Tendsto (gtFt β) (𝓝[>] (-(Real.pi / 2))) atBot := by
    have hsum : Tendsto (fun γ ↦ ((1 / Real.cos γ + Real.tan γ) ^ (β + 1) / (β + 1) +
        (1 / Real.cos γ + Real.tan γ) ^ (β - 1) / (β - 1)) / 2)
        (𝓝[>] (-(Real.pi / 2))) atBot := by
      simpa [div_eq_mul_inv] using
        (h1.add_atBot h2).atBot_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
    have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
    exact hsum.congr' ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hlt)).mono fun _ hγ ↦
      (hFt_eq _ hγ).symm)
  simp only [gtTime_def]
  exact (tendsto_const_sub_mul_sub_atBot (div_pos hC hg)).comp hFt_bot

private noncomputable def gtFOne (γ : ℝ) : ℝ :=
  ((1 / Real.cos γ + Real.tan γ) ^ 2 / 2 + Real.log (1 / Real.cos γ + Real.tan γ)) / 2

private lemma hasDerivAt_gtFOne {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt gtFOne ((1 / Real.cos γ) ^ 2 * (1 / Real.cos γ + Real.tan γ)) γ := by
  have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have hu_pos := sec_add_tan_pos hγ
  have h1s : 1 + Real.sin γ ≠ 0 := (one_add_sin_pos hγ).ne'
  have hu := hasDerivAt_sec_add_tan hγ
  convert (((hu.pow 2).div_const 2).add (hu.log hu_pos.ne')).div_const 2 using 1
  · ext φ; simp [gtFOne]
  · simp only [Nat.add_one_sub_one, pow_one]
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc, hu_pos.ne', h1s]
    rw [show Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 by linarith [Real.cos_sq_add_sin_sq γ]]; ring

private lemma hasDerivAt_neg_mul_integral {c x₀ γ₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {γ : ℝ} (hγ : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun φ ↦ x₀ - c * ∫ s in γ₀..φ, f s) (-c * f γ) γ := by
  have hint : IntervalIntegrable f MeasureTheory.volume γ₀ γ :=
    (hf.mono (convex_Ioo _ _ |>.ordConnected.uIcc_subset hγ₀ hγ)).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter f (𝓝 γ) := hf.stronglyMeasurableAtFilter isOpen_Ioo γ hγ
  simpa using ((intervalIntegral.integral_hasDerivAt_right hint hsm
    (hf.continuousAt (isOpen_Ioo.mem_nhds hγ))).const_mul c).const_sub x₀

/-- For `0 ≤ β ≤ 1`, `g > 0`, `v₀ > 0`, and `γ₀ ∈ (-π/2, π/2)`, there exists a global
time-parameterized planar gravity-turn trajectory on `[t₀, ∞)` matching `(v₀, γ₀, x₀, z₀)`
at `t₀` and converging asymptotically to `-π/2` as `t → ∞`. -/
theorem exists_global_timeSol_of_nonneg_le_one {β g t₀ v₀ γ₀ x₀ z₀ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hg : 0 < g) (hv₀ : 0 < v₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ v γ x z : ℝ → ℝ, IsPlanarGravityTurnTimeSol β g (Ici t₀) v γ x z ∧
      v t₀ = v₀ ∧ γ t₀ = γ₀ ∧ x t₀ = x₀ ∧ z t₀ = z₀ ∧
      (∀ t ∈ Ici t₀, 0 < v t ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Tendsto γ atTop (𝓝 (-(Real.pi / 2))) := by
  let C := gtIntegrationConst β v₀ γ₀; have hC := gtIntegrationConst_pos (β := β) hv₀ hγ₀
  let fx : ℝ → ℝ := fun φ ↦ (1 / Real.cos φ) ^ 2 * (1 / Real.cos φ + Real.tan φ) ^ (2 * β)
  let fz : ℝ → ℝ := fun φ ↦
    (1 / Real.cos φ) ^ 2 * Real.tan φ * (1 / Real.cos φ + Real.tan φ) ^ (2 * β)
  have hsec : ContinuousOn (fun φ ↦ 1 / Real.cos φ) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    continuousOn_const.div Real.continuous_cos.continuousOn
      fun φ hφ ↦ (Real.cos_pos_of_mem_Ioo hφ).ne'
  have htan : ContinuousOn Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun φ hφ ↦
    (Real.hasDerivAt_tan_of_mem_Ioo hφ).continuousAt.continuousWithinAt
  have hu2b : ContinuousOn (fun φ ↦ (1 / Real.cos φ + Real.tan φ) ^ (2 * β))
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (hsec.add htan).rpow_const fun φ hφ ↦ Or.inl (sec_add_tan_pos hφ).ne'
  let X : ℝ → ℝ := fun γ ↦ x₀ - (C ^ 2 / g) * ∫ φ in γ₀..γ, fx φ
  let Z : ℝ → ℝ := fun γ ↦ z₀ - (C ^ 2 / g) * ∫ φ in γ₀..γ, fz φ
  have hT_ex : ∃ T : ℝ → ℝ, (∀ γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt T (-(gtVelocity β C γ / g) / Real.cos γ) γ) ∧
      T γ₀ = t₀ ∧ Tendsto T (𝓝[>] (-(Real.pi / 2))) atTop := by
    rcases eq_or_lt_of_le hβ1 with rfl | hlt
    · refine ⟨fun γ ↦ t₀ - (C / g) * (gtFOne γ - gtFOne γ₀), fun γ hγ ↦ ?_, by simp, ?_⟩
      · have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
        convert (((hasDerivAt_gtFOne hγ).sub_const (gtFOne γ₀)).const_mul (-(C / g))).const_add t₀
          using 1
        · ext φ; ring
        · simp only [gtVelocity_apply, Real.rpow_one]; field_simp [hc, hg.ne']
      · have hu := tendsto_sec_add_tan_nhdsGT_zero
        have hsq : Tendsto (fun γ ↦ (1 / Real.cos γ + Real.tan γ) ^ 2 / 2)
            (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
          have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
          have h0 : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
            simpa using (hid.pow 2).div_const (2 : ℝ)
          exact h0.comp hu
        have hF : Tendsto (fun γ ↦ gtFOne γ) (𝓝[>] (-(Real.pi / 2))) atBot := by
          have hsum := (hsq.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hu)).atBot_mul_const
            (by norm_num : (0 : ℝ) < 1 / 2)
          simpa [gtFOne, div_eq_mul_inv] using hsum
        exact (tendsto_const_sub_mul_sub_atBot (div_pos hC hg)).comp hF
    · have hβ_sq : β ^ 2 - 1 ≠ 0 := by nlinarith
      refine ⟨gtTime β g C t₀ γ₀, fun γ hγ ↦ ?_, by simp [gtTime_apply],
        gtTime_diverges_of_nonneg_lt_one hβ0 hlt hg hv₀ hγ₀⟩
      have hc : Real.cos γ ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
      convert (((hasDerivAt_gtFt hβ_sq hγ).sub_const (gtFt β γ₀)).const_mul
        (-(C / g))).const_add t₀ using 1
      · ext φ; simp [gtTime_apply]; ring
      · simp only [gtVelocity_apply]; field_simp [hc, hg.ne']
  rcases hT_ex with ⟨T, hT_der, hT₀, hT_top⟩
  have hana : IsPlanarGravityTurnAngleSol β g (Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (gtVelocity β C) T X Z := by
    rw [isPlanarGravityTurnAngleSol_iff]; intro γ hγ
    have hu2 : ((1 / Real.cos γ + Real.tan γ) ^ β) ^ 2 =
        (1 / Real.cos γ + Real.tan γ) ^ (2 * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sec_add_tan_pos hγ).le]; ring_nf
    refine ⟨(hasDerivAt_gtVelocity β C hγ).hasDerivWithinAt,
      (hT_der γ hγ).hasDerivWithinAt, ?_, ?_⟩
    · convert (hasDerivAt_neg_mul_integral ((hsec.pow 2).mul hu2b) hγ₀ hγ).hasDerivWithinAt
        using 1
      simp only [gtVelocity_apply, Pi.mul_apply, Pi.pow_apply, mul_pow, hu2]; ring
    · convert (hasDerivAt_neg_mul_integral (((hsec.pow 2).mul htan).mul hu2b)
        hγ₀ hγ).hasDerivWithinAt using 1
      simp only [gtVelocity_apply, Pi.mul_apply, Pi.pow_apply, mul_pow, hu2]; ring
  have him : Ici t₀ ⊆ T '' Ioc (-(Real.pi / 2)) γ₀ := fun t ht ↦ image_Ioc_of_tendsto_gt hγ₀
    (fun φ hφ ↦ (hT_der φ hφ).continuousAt.continuousWithinAt) hT₀ ht
    (hT_top.eventually (Ioi_mem_atTop t))
  have hres := timeSol_of_angleSol_Ioc hg hv₀ hγ₀ hana hT₀ him
  let γ := Function.invFunOn T (Ioc (-(Real.pi / 2)) γ₀)
  have hγ_init : γ t₀ = γ₀ := hres.2.2.1 self_mem_Ici
  refine ⟨gtVelocity β C ∘ γ, γ, X ∘ γ, Z ∘ γ, hres.1, ?_, hγ_init, ?_, ?_, hres.2.2.2,
    tendsto_angle_atTop_of_isPlanarGravityTurnTimeSol hβ0 hg hres.1 hres.2.2.2⟩
  · change gtVelocity β C (γ t₀) = v₀; rw [hγ_init]; exact gtVelocity_gtIntegrationConst_self hγ₀
  · change X (γ t₀) = x₀; simp [X, hγ_init]
  · change Z (γ t₀) = z₀; simp [Z, hγ_init]

end TimeTrajectoryAndPropositionOne

/-! ### 6. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness with `β = 2`, `g = 4`, `v₀ = 10`, `γ₀ = 0`, `x₀ = 0`,
`z₀ = 100`, and `t₀ = 0`: verifies the analytic trajectory on `[0, 5/3)`, exact terminal values
`t_f = 5/3`, `x_f = 20/3`, `z_f = 1175/12`, and convergence `γ(t) → -π/2` and `v(t) → 0`. -/
theorem planarGravityTurn_witness :
    let β : ℝ := 2; let g : ℝ := 4; let v₀ : ℝ := 10; let γ₀ : ℝ := 0
    let x₀ : ℝ := 0; let z₀ : ℝ := 100; let t₀ : ℝ := 0
    let C := gtIntegrationConst β v₀ γ₀
    let γ := gtAngleOfTime β g t₀ v₀ γ₀
    let t_f := gtFinalTime β g t₀ v₀ γ₀
    C = 10 ∧ t_f = 5 / 3 ∧ gtFinalDownrange β g x₀ v₀ γ₀ = 20 / 3 ∧
      gtFinalAltitude β g z₀ v₀ γ₀ = 1175 / 12 ∧
      IsPlanarGravityTurnTimeSol β g (Ico t₀ t_f)
        (gtVelocity β C ∘ γ) γ (gtDownrange β g C x₀ γ₀ ∘ γ)
        (gtAltitude β g C z₀ γ₀ ∘ γ) ∧
      Tendsto γ (𝓝[<] t_f) (𝓝[>] (-(Real.pi / 2))) ∧
      Tendsto (gtVelocity β C ∘ γ) (𝓝[<] t_f) (𝓝 0) := by
  have hγ₀ : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsol := isPlanarGravityTurnTimeSol_analytic (t₀ := 0) (x₀ := 0) (z₀ := 100)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 10) hγ₀
  refine ⟨by simp [gtIntegrationConst_apply], by simp [gtFinalTime_apply]; norm_num,
    by simp [gtFinalDownrange_apply]; norm_num, by simp [gtFinalAltitude_apply]; norm_num, hsol.1,
    tendsto_gtAngleOfTime_nhdsLT (by norm_num) (by norm_num) (by norm_num) hγ₀,
    tendsto_gtVelocity_comp_gtAngleOfTime (by norm_num) (by norm_num) (by norm_num) hγ₀⟩

end Witness

end Papers.arxiv_2409_01465
