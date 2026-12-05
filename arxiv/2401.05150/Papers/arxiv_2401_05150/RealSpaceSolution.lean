module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menahem Krief, "Piston driven shock waves
   in non-homogeneous planar media", arXiv:2401.05150 (v1), https://arxiv.org/abs/2401.05150,
   DOI: https://doi.org/10.1063/5.0145896. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_05150.SimilarityAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Space Eulerian Trajectories, Piston Motion, and Shock Propagation

Formalizes Section 6 (and the test-case shock-exponent formulas of Section 8) of Menahem Krief,
*Piston driven shock waves in non-homogeneous planar media* (`arXiv:2401.05150v1`): the Lagrangian
to Eulerian spatial integral transformation, closed-form evaluation of $\int_0^\xi V(\xi')\,d\xi'$
via the similarity mass ODE, the piston trajectory $x_p(t)$, the piecewise real-space trajectory
$x(m, t)$, continuity across the shock trajectory $x_s(t)$, and the shock acceleration/deceleration
exponent classification $\frac{2+\tau}{2-\omega}$.

## Main declarations

- `posScale`, `posScale_pos`, `integral_selfSimilarVol_eq`
- `integral_simVol_eq_closedForm`
- `pistonPos`, `pistonPos_zero`, `hasDerivAt_pistonPos`
- `shockedEulerianPos`, `eulerianPos`, `shockedEulerianPos_eq_pistonPos_add_integral`
- `shockPos`, `shockedEulerianPos_at_shock`, `initEulerianPos_at_shock`,
  `eulerianPos_eq_shockPos_at_shock`, `shockPos_zero_omega`
- `posTimeExp`, `hasDerivAt_shockPos`,
  `posTimeExp_eq_one_iff`, `posTimeExp_gt_one_iff`, `posTimeExp_lt_one_iff`,
  `posTimeExp_erratum_counterexample`, `testCase2_posTimeExp`, `testCase3_posTimeExp_erratum`

## Source correspondence

- `manuscript_tex.tex` (`arXiv:2401.05150v1`, Section 6 &
  Section 8):
  - Eqs. (64)–(65): `posScale`, `integral_selfSimilarVol_eq`.
  - Eq. (66): `integral_simVol_eq_closedForm`.
  - Eq. (67): `pistonPos`, `pistonPos_zero`, `hasDerivAt_pistonPos`.
  - Eq. (68): `shockedEulerianPos`, `eulerianPos`,
    `shockedEulerianPos_eq_pistonPos_add_integral`.
  - Eq. (69): `shockPos`, `shockedEulerianPos_at_shock`,
    `initEulerianPos_at_shock`, `eulerianPos_eq_shockPos_at_shock`, `shockPos_zero_omega`.
  - Line 645 & Fig. 8 (`\label{fig:xpow}`, line 683), Section 8 items 2–3 (lines 958, 971):
    `posTimeExp`, `hasDerivAt_shockPos`, `posTimeExp_eq_one_iff`, `posTimeExp_gt_one_iff`,
    `posTimeExp_lt_one_iff`, `posTimeExp_erratum_counterexample`, `testCase2_posTimeExp`,
    `testCase3_posTimeExp_erratum`.

## Formalization Notes

- Section 6, line 645 of `manuscript_tex.tex` (`arXiv:2401.05150v1`): the prose states that
  $\frac{2+\tau}{2-\omega} = 0$ represents constant shock velocity, whereas Fig. 8 (line 683) and
  $\dot{x}_s(t) \propto t^{\frac{\tau+\omega}{2-\omega}}$ show that constant shock speed is
  $\frac{2+\tau}{2-\omega} = 1$ ($\tau + \omega = 0$). Formalized in
  `posTimeExp_eq_one_iff` and `posTimeExp_erratum_counterexample`.
- Section 8, item 3 (line 971 of `manuscript_tex.tex`): for $\tau = 0.5, \omega = 0.5$, the shock
  position exponent is printed as $5/2$, whereas $\frac{2 + 0.5}{2 - 0.5} = 5/3$. Formalized in
  `testCase3_posTimeExp_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2401_05150

open Filter MeasureTheory Topology

section RealSpaceIntegralTransformation

/-- Real-space length scaling prefactor $(v_0 p_0 t^{2+\tau})^{\frac{1}{2-\omega}}$ (Eq. 65). -/
noncomputable def posScale (ω τ v₀ p₀ t : ℝ) : ℝ :=
  (v₀ * p₀ * t ^ (2 + τ)) ^ (2 - ω)⁻¹

/-- Definitional unfolding of `posScale`. -/
theorem posScale_def (ω τ v₀ p₀ t : ℝ) :
    posScale ω τ v₀ p₀ t = (v₀ * p₀ * t ^ (2 + τ)) ^ (2 - ω)⁻¹ := rfl

/-- Pointwise evaluation of `posScale`. -/
@[simp, grind =]
theorem posScale_apply (ω τ v₀ p₀ t : ℝ) :
    posScale ω τ v₀ p₀ t = (v₀ * p₀ * t ^ (2 + τ)) ^ (2 - ω)⁻¹ := rfl

/-- Positivity of `posScale` for $v_0, p_0, t > 0$. -/
theorem posScale_pos (ω τ : ℝ) {v₀ p₀ t : ℝ} (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    0 < posScale ω τ v₀ p₀ t :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos hv₀ hp₀) (Real.rpow_pos_of_pos ht _)) _

/-- Change-of-variables identity (Eq. 65): for $v_0, p_0, t > 0$ and $\omega < 1$, integrating
the self-similar specific volume $v(m', t)$ over $m' \in [0, m]$ yields
$(v_0 p_0 t^{2+\tau})^{\frac{1}{2-\omega}} \int_0^{\xi(m, t)} V(\xi')\,d\xi'$. -/
theorem integral_selfSimilarVol_eq (V : ℝ → ℝ) {ω τ v₀ p₀ m t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    (∫ m' in (0 : ℝ)..m, selfSimilarVol V ω τ v₀ p₀ m' t) =
      posScale ω τ v₀ p₀ t * ∫ ξ' in (0 : ℝ)..(simVar ω τ v₀ p₀ m t), V ξ' := by
  have h2ω : 0 < 2 - ω := by linarith
  set c := v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω))
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
      (Real.rpow_pos_of_pos ht _)
  have hvar : ∀ y : ℝ, simVar ω τ v₀ p₀ y t = y * c := fun y ↦ by
    simp only [simVar_apply, c]; ring
  have hfn : (fun m' ↦ selfSimilarVol V ω τ v₀ p₀ m' t) =
      fun m' ↦ V (m' * c) * simVolScale ω τ v₀ p₀ t := by
    ext m'; simp only [selfSimilarVol_apply, hvar]
  rw [hfn, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_right V hc_pos.ne', zero_mul, ← hvar m, smul_eq_mul]
  have hpre : c⁻¹ * simVolScale ω τ v₀ p₀ t = posScale ω τ v₀ p₀ t := by
    simp only [c, simVolScale_apply, posScale_apply]
    rw [mul_inv, mul_inv, ← Real.rpow_neg hv₀.le, ← Real.rpow_neg hp₀.le, ← Real.rpow_neg ht.le]
    have hv : v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 / (2 - ω)) = v₀ ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add hv₀]; congr 1; field_simp [h2ω.ne']; ring
    have hp : p₀ ^ (-((ω - 1) / (2 - ω))) * p₀ ^ (ω / (2 - ω)) = p₀ ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add hp₀]; congr 1; field_simp [h2ω.ne']; ring
    have htt : t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) * t ^ ((2 + τ) * ω / (2 - ω)) =
        (t ^ (2 + τ)) ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add ht, ← Real.rpow_mul ht.le]
      congr 1; field_simp [h2ω.ne']; ring
    rw [Real.mul_rpow (mul_nonneg hv₀.le hp₀.le) (Real.rpow_nonneg ht.le _),
      Real.mul_rpow hv₀.le hp₀.le]
    calc v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ (-((ω - 1) / (2 - ω))) *
          t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) *
          (v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)))
        = (v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 / (2 - ω))) *
            (p₀ ^ (-((ω - 1) / (2 - ω))) * p₀ ^ (ω / (2 - ω))) *
            (t ^ (-((2 + τ) * (ω - 1) / (2 - ω))) * t ^ ((2 + τ) * ω / (2 - ω))) := by ring
      _ = v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * (t ^ (2 + τ)) ^ (2 - ω)⁻¹ := by rw [hv, hp, htt]
  calc c⁻¹ * (∫ ξ' in (0 : ℝ)..(simVar ω τ v₀ p₀ m t), V ξ') * simVolScale ω τ v₀ p₀ t
      = (c⁻¹ * simVolScale ω τ v₀ p₀ t) * ∫ ξ' in (0 : ℝ)..(simVar ω τ v₀ p₀ m t), V ξ' := by ring
    _ = posScale ω τ v₀ p₀ t * ∫ ξ' in (0 : ℝ)..(simVar ω τ v₀ p₀ m t), V ξ' := by rw [hpre]

/-- Closed-form analytical evaluation of the similarity volume integral (Eq. 66):
for $\omega < 1$, $\tau > -2$, and $\xi > 0$, if $V, U$ are differentiable on $(0, \xi]$ and
satisfy the similarity mass ODE (Eq. 19) on $(0, \xi)$ with $\lim_{\xi' \to 0^+} \xi' V(\xi') = 0$,
$U$ continuous at $0$ from the right, and $V$ integrable on $[0, \xi]$, then
$\int_0^\xi V(\xi')\,d\xi' = (1-\omega)\xi V(\xi) + \frac{2-\omega}{2+\tau}(U(\xi) - U(0))$. -/
theorem integral_simVol_eq_closedForm {V U : ℝ → ℝ} {ω τ ξ : ℝ}
    (hω : ω < 1) (hτ : -2 < τ) (hξ : 0 < ξ)
    (hξV : Tendsto (fun ξ' ↦ ξ' * V ξ') (𝓝[>] 0) (𝓝 0))
    (hU0 : ContinuousWithinAt U (Set.Ici 0) 0)
    (hV_int : IntervalIntegrable V volume 0 ξ)
    (hV_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 ξ, DifferentiableAt ℝ U x)
    (hmass : ∀ x ∈ Set.Ioo 0 ξ, SatisfiesMassSimODE ω τ x (V x) (deriv V x) (deriv U x)) :
    (∫ ξ' in (0 : ℝ)..ξ, V ξ') =
      (1 - ω) * ξ * V ξ + ((2 - ω) / (2 + τ)) * (U ξ - U 0) := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  have h2τ : 2 + τ ≠ 0 := by linarith
  let G : ℝ → ℝ := fun x ↦
    if x = 0 then 0 else (1 - ω) * x * V x + ((2 - ω) / (2 + τ)) * (U x - U 0)
  have hG_eq : ∀ {x : ℝ}, x ≠ 0 →
      G x = (1 - ω) * x * V x + ((2 - ω) / (2 + τ)) * (U x - U 0) := fun hx ↦ by
    dsimp [G]; split_ifs with h <;> [exact absurd h hx; rfl]
  have hG0 : G 0 = 0 := by dsimp [G]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hG_cont : ContinuousOn G (Set.Icc 0 ξ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [ContinuousWithinAt, hG0]
      have h_zero : Tendsto (fun y : ℝ ↦
          (1 - ω) * (y * V y) + ((2 - ω) / (2 + τ)) * (U y - U 0)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun y ↦ (1 - ω) * (y * V y)) (𝓝[>] 0) (𝓝 ((1 - ω) * 0)) :=
          tendsto_const_nhds.mul hξV
        have hU_gt : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
          hU0.tendsto.mono_left (nhdsWithin_mono 0 (fun _ hy ↦ le_of_lt hy))
        have h2 : Tendsto (fun y ↦ ((2 - ω) / (2 + τ)) * (U y - U 0)) (𝓝[>] 0)
            (𝓝 (((2 - ω) / (2 + τ)) * (U 0 - U 0))) :=
          tendsto_const_nhds.mul (hU_gt.sub tendsto_const_nhds)
        simpa using h1.add h2
      have h_set : insert (0 : ℝ) (Set.Ioc 0 ξ) = Set.Icc 0 ξ := by
        ext y
        constructor
        · rintro (rfl | hy)
          · exact Set.left_mem_Icc.mpr hξ.le
          · exact Set.Ioc_subset_Icc_self hy
        · rintro ⟨h0, h1⟩
          rcases eq_or_lt_of_le h0 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h1⟩
      rw [← h_set, nhdsWithin_insert, tendsto_sup]
      refine ⟨by simpa [hG0] using tendsto_pure_nhds G 0, ?_⟩
      rw [nhdsWithin_Ioc_eq_nhdsGT hξ]
      refine h_zero.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with y (hy : 0 < y)
      rw [hG_eq hy.ne']
      ring
    · have h_open : ContinuousAt G x := by
        have h1 : ContinuousAt (fun y ↦ (1 - ω) * y * V y +
            ((2 - ω) / (2 + τ)) * (U y - U 0)) x :=
          ((continuousAt_const.mul continuousAt_id).mul (hV_diff x ⟨hx_pos, hx.2⟩).continuousAt).add
            (continuousAt_const.mul ((hU_diff x ⟨hx_pos, hx.2⟩).continuousAt.sub
              continuousAt_const))
        refine h1.congr ?_
        filter_upwards [eventually_ne_nhds hx_pos.ne'] with y hy
        exact (hG_eq hy).symm
      exact h_open.continuousWithinAt
  have hG_deriv : ∀ x ∈ Set.Ioo 0 ξ, HasDerivAt G (V x) x := by
    intro x hx
    have hV_ha : HasDerivAt V (deriv V x) x := (hV_diff x ⟨hx.1, hx.2.le⟩).hasDerivAt
    have hU_ha : HasDerivAt U (deriv U x) x := (hU_diff x ⟨hx.1, hx.2.le⟩).hasDerivAt
    have hxV_ha : HasDerivAt (fun y ↦ (1 - ω) * y * V y)
        (((1 - ω) * 1) * V x + ((1 - ω) * x) * deriv V x) x :=
      ((hasDerivAt_id' x).const_mul (1 - ω)).mul hV_ha
    have hU_part : HasDerivAt (fun y ↦ ((2 - ω) / (2 + τ)) * (U y - U 0))
        (((2 - ω) / (2 + τ)) * deriv U x) x :=
      (hU_ha.sub_const (U 0)).const_mul _
    have hsum := hxV_ha.add hU_part
    have hm := hmass x hx
    rw [satisfiesMassSimODE_def] at hm
    have hval : (((1 - ω) * 1) * V x + ((1 - ω) * x) * deriv V x) +
        ((2 - ω) / (2 + τ)) * deriv U x = V x := by
      field_simp [h2ω, h2τ] at hm ⊢
      linarith
    rw [hval] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx.1.ne'] with y hy
    exact hG_eq hy
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.le hG_cont hG_deriv hV_int
  rw [hftc, hG_eq hξ.ne', hG0, sub_zero]

end RealSpaceIntegralTransformation

section PistonAndEulerianTrajectories

/-- Piston trajectory $x_p(t) = (v_0 p_0 t^{2+\tau})^{\frac{1}{2-\omega}}
\left(\frac{2-\omega}{2+\tau}\right) U(0)$ (Eq. 67). -/
noncomputable def pistonPos (ω τ v₀ p₀ U₀ t : ℝ) : ℝ :=
  posScale ω τ v₀ p₀ t * ((2 - ω) / (2 + τ)) * U₀

/-- Definitional unfolding of `pistonPos`. -/
theorem pistonPos_def (ω τ v₀ p₀ U₀ t : ℝ) :
    pistonPos ω τ v₀ p₀ U₀ t = posScale ω τ v₀ p₀ t * ((2 - ω) / (2 + τ)) * U₀ := rfl

/-- Pointwise evaluation of `pistonPos`. -/
@[simp, grind =]
theorem pistonPos_apply (ω τ v₀ p₀ U₀ t : ℝ) :
    pistonPos ω τ v₀ p₀ U₀ t = posScale ω τ v₀ p₀ t * ((2 - ω) / (2 + τ)) * U₀ := rfl

/-- At $t = 0$, the piston starts at the origin $x_p(0) = 0$ for $\omega < 1$ and $\tau > -2$. -/
theorem pistonPos_zero {ω τ : ℝ} (v₀ p₀ U₀ : ℝ) (hω : ω < 1) (hτ : -2 < τ) :
    pistonPos ω τ v₀ p₀ U₀ 0 = 0 := by
  have h2τ : 2 + τ ≠ 0 := by linarith
  have h2ω : (2 - ω)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  simp [pistonPos_apply, posScale_apply, Real.zero_rpow h2τ, Real.zero_rpow h2ω]

/-- Time derivative of the piston position equals the piston fluid velocity
$\frac{d}{dt} x_p(t) = u(m = 0, t)$ for $v_0, p_0, t > 0$, $\omega < 1$, and $\tau > -2$. -/
theorem hasDerivAt_pistonPos (U : ℝ → ℝ) {ω τ v₀ p₀ t : ℝ}
    (hω : ω < 1) (hτ : -2 < τ) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    HasDerivAt (pistonPos ω τ v₀ p₀ (U 0)) (selfSimilarVel U ω τ v₀ p₀ 0 t) t := by
  have h2ω : 0 < 2 - ω := by linarith
  have h2τ : 0 < 2 + τ := by linarith
  set α := (2 + τ) / (2 - ω)
  set C := (v₀ * p₀) ^ (2 - ω)⁻¹ * ((2 - ω) / (2 + τ)) * U 0
  have hrp : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hmul : HasDerivAt (fun s : ℝ ↦ C * s ^ α) (C * (α * t ^ (α - 1))) t := hrp.const_mul C
  have hev : pistonPos ω τ v₀ p₀ (U 0) =ᶠ[𝓝 t] fun s ↦ C * s ^ α := by
    filter_upwards [eventually_gt_nhds ht] with s (hs : 0 < s)
    simp only [pistonPos_apply, posScale_apply, C, α]
    rw [Real.mul_rpow (mul_nonneg hv₀.le hp₀.le) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul hs.le, ← div_eq_mul_inv]
    ring
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [selfSimilarVel_apply, simVar_zero_mass, simVelScale_apply, C, α]
  have htpow : t ^ (α - 1) = t ^ ((ω + τ) / (2 - ω)) := by
    congr 1; simp only [α]; field_simp [h2ω.ne']; ring
  rw [htpow, Real.mul_rpow hv₀.le hp₀.le]
  field_simp [h2ω.ne', h2τ.ne']

/-- Shocked-region Eulerian position formula for $m \le m_s(t)$ (Eq. 68, second branch):
$x_{\mathrm{shocked}}(m, t) = (v_0 p_0 t^{2+\tau})^{\frac{1}{2-\omega}}
\left[(1 - \omega)\xi V(\xi) + \frac{2-\omega}{2+\tau} U(\xi)\right]$. -/
noncomputable def shockedEulerianPos (V U : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) : ℝ :=
  posScale ω τ v₀ p₀ t *
    ((1 - ω) * simVar ω τ v₀ p₀ m t * V (simVar ω τ v₀ p₀ m t) +
      ((2 - ω) / (2 + τ)) * U (simVar ω τ v₀ p₀ m t))

/-- Definitional unfolding of `shockedEulerianPos`. -/
theorem shockedEulerianPos_def (V U : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    shockedEulerianPos V U ω τ v₀ p₀ m t =
      posScale ω τ v₀ p₀ t *
        ((1 - ω) * simVar ω τ v₀ p₀ m t * V (simVar ω τ v₀ p₀ m t) +
          ((2 - ω) / (2 + τ)) * U (simVar ω τ v₀ p₀ m t)) := rfl

/-- Pointwise evaluation of `shockedEulerianPos`. -/
@[simp, grind =]
theorem shockedEulerianPos_apply (V U : ℝ → ℝ) (ω τ v₀ p₀ m t : ℝ) :
    shockedEulerianPos V U ω τ v₀ p₀ m t =
      posScale ω τ v₀ p₀ t *
        ((1 - ω) * simVar ω τ v₀ p₀ m t * V (simVar ω τ v₀ p₀ m t) +
          ((2 - ω) / (2 + τ)) * U (simVar ω τ v₀ p₀ m t)) := rfl

/-- Piecewise real-space Lagrangian trajectory $x(m, t)$ (Eq. 68): unshocked initial position
$[v_0(1-\omega)m]^{\frac{1}{1-\omega}}$ for $m > m_s(t)$, and `shockedEulerianPos` for
$m \le m_s(t)$. -/
noncomputable def eulerianPos (V U : ℝ → ℝ) (ω τ v₀ p₀ ξs m t : ℝ) : ℝ :=
  if shockedMass ω τ v₀ p₀ ξs t < m then
    initEulerianPos v₀ ω m
  else
    shockedEulerianPos V U ω τ v₀ p₀ m t

/-- Definitional unfolding of `eulerianPos`. -/
theorem eulerianPos_def (V U : ℝ → ℝ) (ω τ v₀ p₀ ξs m t : ℝ) :
    eulerianPos V U ω τ v₀ p₀ ξs m t =
      if shockedMass ω τ v₀ p₀ ξs t < m then initEulerianPos v₀ ω m
      else shockedEulerianPos V U ω τ v₀ p₀ m t := rfl

/-- Pointwise evaluation of `eulerianPos`. -/
@[simp, grind =]
theorem eulerianPos_apply (V U : ℝ → ℝ) (ω τ v₀ p₀ ξs m t : ℝ) :
    eulerianPos V U ω τ v₀ p₀ ξs m t =
      if shockedMass ω τ v₀ p₀ ξs t < m then initEulerianPos v₀ ω m
      else shockedEulerianPos V U ω τ v₀ p₀ m t := rfl

/-- Combination of Eqs. (64)–(67): for a shocked mass element $0 < m$,
$x_{\mathrm{shocked}}(m, t) = x_p(t) + \int_0^m v(m', t)\,dm'$. -/
theorem shockedEulerianPos_eq_pistonPos_add_integral {V U : ℝ → ℝ}
    {ω τ v₀ p₀ m t : ℝ} (hω : ω < 1) (hτ : -2 < τ) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀)
    (hm : 0 < m) (ht : 0 < t)
    (hξV : Tendsto (fun ξ' ↦ ξ' * V ξ') (𝓝[>] 0) (𝓝 0))
    (hU0 : ContinuousWithinAt U (Set.Ici 0) 0)
    (hV_int : IntervalIntegrable V volume 0 (simVar ω τ v₀ p₀ m t))
    (hV_diff : ∀ x ∈ Set.Ioc 0 (simVar ω τ v₀ p₀ m t), DifferentiableAt ℝ V x)
    (hU_diff : ∀ x ∈ Set.Ioc 0 (simVar ω τ v₀ p₀ m t), DifferentiableAt ℝ U x)
    (hmass : ∀ x ∈ Set.Ioo 0 (simVar ω τ v₀ p₀ m t),
      SatisfiesMassSimODE ω τ x (V x) (deriv V x) (deriv U x)) :
    shockedEulerianPos V U ω τ v₀ p₀ m t =
      pistonPos ω τ v₀ p₀ (U 0) t + ∫ m' in (0 : ℝ)..m, selfSimilarVol V ω τ v₀ p₀ m' t := by
  have hξ_pos : 0 < simVar ω τ v₀ p₀ m t := simVar_pos ω τ hv₀ hp₀ hm ht
  rw [integral_selfSimilarVol_eq V hω hv₀ hp₀ ht,
    integral_simVol_eq_closedForm hω hτ hξ_pos hξV hU0 hV_int hV_diff hU_diff hmass,
    shockedEulerianPos_apply, pistonPos_apply]
  ring

end PistonAndEulerianTrajectories

section ShockFrontAndExponentClassification

/-- Real-space shock front trajectory
$x_s(t) = (v_0 p_0 t^{2+\tau})^{\frac{1}{2-\omega}} ((1 - \omega)\xi_s)^{\frac{1}{1-\omega}}$
(Eq. 69). -/
noncomputable def shockPos (ω τ v₀ p₀ ξs t : ℝ) : ℝ :=
  posScale ω τ v₀ p₀ t * ((1 - ω) * ξs) ^ (1 - ω)⁻¹

/-- Definitional unfolding of `shockPos`. -/
theorem shockPos_def (ω τ v₀ p₀ ξs t : ℝ) :
    shockPos ω τ v₀ p₀ ξs t = posScale ω τ v₀ p₀ t * ((1 - ω) * ξs) ^ (1 - ω)⁻¹ := rfl

/-- Pointwise evaluation of `shockPos`. -/
@[simp, grind =]
theorem shockPos_apply (ω τ v₀ p₀ ξs t : ℝ) :
    shockPos ω τ v₀ p₀ ξs t = posScale ω τ v₀ p₀ t * ((1 - ω) * ξs) ^ (1 - ω)⁻¹ := rfl

/-- Evaluating the shocked-region Eulerian trajectory at $m = m_s(t)$ via the Rankine–Hugoniot
shock values (Eqs. 44–45) yields $x_s(t)$ (Eq. 69). -/
theorem shockedEulerianPos_at_shock {V U : ℝ → ℝ} {r ω τ v₀ p₀ ξs t : ℝ}
    (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hξs : 0 < ξs)
    (ht : 0 < t)
    (hVs : V ξs = shockSimVol r ω ξs) (hUs : U ξs = shockSimVel r ω τ ξs) :
    shockedEulerianPos V U ω τ v₀ p₀ (shockedMass ω τ v₀ p₀ ξs t) t =
      shockPos ω τ v₀ p₀ ξs t := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h2ω : 0 < 2 - ω := by linarith
  have h2τ : 0 < 2 + τ := by linarith
  have hr2 : r + 2 ≠ 0 := by linarith
  rw [shockedEulerianPos_apply, simVar_shockedMass ω τ ξs hv₀ hp₀ ht, hVs, hUs,
    shockSimVel_apply, shockSimVol_apply, shockPos_apply]
  congr 1
  have hcoeff : (1 - ω) * ξs * ((r / (r + 2)) * ((1 - ω) * ξs) ^ (ω / (1 - ω))) +
      ((2 - ω) / (2 + τ)) * ((2 / r) * (2 + τ) * ((1 - ω) / (2 - ω)) * ξs *
        ((r / (r + 2)) * ((1 - ω) * ξs) ^ (ω / (1 - ω)))) =
      ((1 - ω) * ξs) * ((1 - ω) * ξs) ^ (ω / (1 - ω)) := by
    field_simp [hr.ne', hr2, h2ω.ne', h2τ.ne']
  rw [hcoeff, ← Real.rpow_one_add' (mul_nonneg h1ω.le hξs.le) (by
    have hs : 1 + ω / (1 - ω) = (1 - ω)⁻¹ := by field_simp [h1ω.ne']; ring
    rw [hs]; exact inv_ne_zero h1ω.ne')]
  congr 2; field_simp [h1ω.ne']; ring

/-- Evaluating the unshocked initial Eulerian position at $m = m_s(t)$ also yields $x_s(t)$
(Eq. 69). -/
theorem initEulerianPos_at_shock {ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hξs : 0 < ξs) (ht : 0 < t) :
    initEulerianPos v₀ ω (shockedMass ω τ v₀ p₀ ξs t) = shockPos ω τ v₀ p₀ ξs t := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h2ω : 0 < 2 - ω := by linarith
  have hv1 : 0 ≤ v₀ ^ (-(2 - ω)⁻¹) := Real.rpow_nonneg hv₀.le _
  have hp1 : 0 ≤ p₀ ^ ((1 - ω) / (2 - ω)) := Real.rpow_nonneg hp₀.le _
  have ht1 : 0 ≤ t ^ ((2 + τ) * (1 - ω) / (2 - ω)) := Real.rpow_nonneg ht.le _
  rw [initEulerianPos_apply, shockedMass_apply, shockPos_apply, posScale_apply]
  have hgrp : v₀ * (1 - ω) * (v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
      t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs) =
      (((v₀ * v₀ ^ (-(2 - ω)⁻¹)) * p₀ ^ ((1 - ω) / (2 - ω))) *
        t ^ ((2 + τ) * (1 - ω) / (2 - ω))) * ((1 - ω) * ξs) := by ring
  rw [hgrp, Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg hv₀.le hv1) hp1) ht1)
      (mul_nonneg h1ω.le hξs.le),
    Real.mul_rpow (mul_nonneg (mul_nonneg hv₀.le hv1) hp1) ht1,
    Real.mul_rpow (mul_nonneg hv₀.le hv1) hp1,
    Real.mul_rpow hv₀.le hv1,
    ← Real.rpow_mul hv₀.le, ← Real.rpow_mul hp₀.le, ← Real.rpow_mul ht.le,
    Real.mul_rpow (mul_nonneg hv₀.le hp₀.le) (Real.rpow_nonneg ht.le _),
    Real.mul_rpow hv₀.le hp₀.le, ← Real.rpow_mul ht.le]
  have hv : v₀ ^ (1 - ω)⁻¹ * v₀ ^ (-(2 - ω)⁻¹ * (1 - ω)⁻¹) = v₀ ^ (2 - ω)⁻¹ := by
    rw [← Real.rpow_add hv₀]; congr 1; field_simp [h1ω.ne', h2ω.ne']; ring
  have hp : p₀ ^ (((1 - ω) / (2 - ω)) * (1 - ω)⁻¹) = p₀ ^ (2 - ω)⁻¹ := by
    congr 1; field_simp [h1ω.ne', h2ω.ne']
  have htt : t ^ (((2 + τ) * (1 - ω) / (2 - ω)) * (1 - ω)⁻¹) = t ^ ((2 + τ) * (2 - ω)⁻¹) := by
    congr 1; field_simp [h1ω.ne', h2ω.ne']
  rw [hv, hp, htt]

/-- Continuity of $x(m, t)$ across the shock front $m = m_s(t)$:
$x(m_s(t), t) = x_s(t)$. -/
theorem eulerianPos_eq_shockPos_at_shock {V U : ℝ → ℝ} {r ω τ v₀ p₀ ξs t : ℝ}
    (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hξs : 0 < ξs)
    (ht : 0 < t)
    (hVs : V ξs = shockSimVol r ω ξs) (hUs : U ξs = shockSimVel r ω τ ξs) :
    eulerianPos V U ω τ v₀ p₀ ξs (shockedMass ω τ v₀ p₀ ξs t) t =
      shockPos ω τ v₀ p₀ ξs t := by
  rw [eulerianPos_apply]
  split_ifs with h
  · exact absurd h (lt_irrefl _)
  · exact shockedEulerianPos_at_shock hr hω hτ hv₀ hp₀ hξs ht hVs hUs

/-- Homogeneous medium specialization ($\omega = 0$) of the shock trajectory:
$x_s(t) = (v_0 p_0 t^{2+\tau})^{1/2} \xi_s$. -/
theorem shockPos_zero_omega (τ v₀ p₀ ξs t : ℝ) :
    shockPos 0 τ v₀ p₀ ξs t = (v₀ * p₀ * t ^ (2 + τ)) ^ ((2 : ℝ)⁻¹) * ξs := by
  simp [shockPos_apply, posScale_apply]

/-- Position temporal similarity exponent $\alpha_x(\omega, \tau) = \frac{2+\tau}{2-\omega}$
governing $x_s(t)$ and $x_p(t)$ (Section 6 & Fig. 8). -/
noncomputable def posTimeExp (ω τ : ℝ) : ℝ := (2 + τ) / (2 - ω)

/-- Definitional unfolding of `posTimeExp`. -/
theorem posTimeExp_def (ω τ : ℝ) : posTimeExp ω τ = (2 + τ) / (2 - ω) := rfl

/-- Pointwise evaluation of `posTimeExp`. -/
@[simp, grind =]
theorem posTimeExp_apply (ω τ : ℝ) : posTimeExp ω τ = (2 + τ) / (2 - ω) := rfl

/-- Constant shock velocity criterion (Fig. 8, line 683): for $\omega < 1$,
$\frac{2+\tau}{2-\omega} = 1$ if and only if $\tau + \omega = 0$. -/
theorem posTimeExp_eq_one_iff {ω τ : ℝ} (hω : ω < 1) :
    posTimeExp ω τ = 1 ↔ τ + ω = 0 := by
  have h2ω : 2 - ω ≠ 0 := by linarith
  rw [posTimeExp_apply, div_eq_one_iff_eq h2ω]
  constructor <;> intro h <;> linarith

/-- Accelerating shock criterion (Fig. 8, line 685): for $\omega < 1$,
$\frac{2+\tau}{2-\omega} > 1$ if and only if $\tau + \omega > 0$. -/
theorem posTimeExp_gt_one_iff {ω τ : ℝ} (hω : ω < 1) :
    1 < posTimeExp ω τ ↔ 0 < τ + ω := by
  have h2ω : 0 < 2 - ω := by linarith
  rw [posTimeExp_apply, one_lt_div h2ω]
  constructor <;> intro h <;> linarith

/-- Decelerating shock criterion (Fig. 8, line 686): for $\omega < 1$,
$\frac{2+\tau}{2-\omega} < 1$ if and only if $\tau + \omega < 0$. -/
theorem posTimeExp_lt_one_iff {ω τ : ℝ} (hω : ω < 1) :
    posTimeExp ω τ < 1 ↔ τ + ω < 0 := by
  have h2ω : 0 < 2 - ω := by linarith
  rw [posTimeExp_apply, div_lt_one h2ω]
  constructor <;> intro h <;> linarith

/-- Shock velocity derivative identity $\dot{x}_s(t) = \frac{2+\tau}{2-\omega} \frac{x_s(t)}{t}$
for $v_0, p_0, t > 0$ and $\omega < 1$. -/
theorem hasDerivAt_shockPos {ω τ v₀ p₀ ξs t : ℝ}
    (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (ht : 0 < t) :
    HasDerivAt (shockPos ω τ v₀ p₀ ξs) (posTimeExp ω τ * (shockPos ω τ v₀ p₀ ξs t / t)) t := by
  have h2ω : 0 < 2 - ω := by linarith
  set α := posTimeExp ω τ
  set C := (v₀ * p₀) ^ (2 - ω)⁻¹ * ((1 - ω) * ξs) ^ (1 - ω)⁻¹
  have hrp : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hmul : HasDerivAt (fun s : ℝ ↦ C * s ^ α) (C * (α * t ^ (α - 1))) t := hrp.const_mul C
  have hval : ∀ s : ℝ, 0 < s → shockPos ω τ v₀ p₀ ξs s = C * s ^ α := by
    intro s hs
    simp only [shockPos_apply, posScale_apply, C, α, posTimeExp_apply]
    rw [Real.mul_rpow (mul_nonneg hv₀.le hp₀.le) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul hs.le, ← div_eq_mul_inv]
    ring
  have hev : shockPos ω τ v₀ p₀ ξs =ᶠ[𝓝 t] fun s ↦ C * s ^ α := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact hval s hs
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  have htpow : t ^ (α - 1) = t ^ α / t := Real.rpow_sub_one ht.ne' α
  rw [hval t ht, htpow, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Counterexample refuting the line 645 statement that $\frac{2+\tau}{2-\omega} = 0$ characterizes
constant shock speed: at the admissible uniform constant-pressure state
($r = 1, \omega = 0, \tau = 0, v_0 = 1, p_0 = 1$), the shock propagates at constant positive
speed $\sqrt{3/2}$, while $\frac{2+\tau}{2-\omega} = 1 \ne 0$. -/
theorem posTimeExp_erratum_counterexample :
    ∃ r ω τ v₀ p₀ : ℝ, IsAdmissibleMedium r ω τ v₀ p₀ ∧
      posTimeExp ω τ = 1 ∧ posTimeExp ω τ ≠ 0 ∧
      ∀ t : ℝ, 0 < t →
        deriv (shockPos ω τ v₀ p₀ (trivialShockSimVar r)) t =
          trivialShockSimVar r := by
  refine ⟨1, 0, 0, 1, 1, by norm_num [isAdmissibleMedium_def], ?_, ?_, ?_⟩
  · norm_num [posTimeExp_apply]
  · norm_num [posTimeExp_apply]
  · intro t ht
    have hd := (hasDerivAt_shockPos (ω := 0) (τ := 0) (v₀ := 1) (p₀ := 1)
      (ξs := trivialShockSimVar 1) zero_lt_one one_pos one_pos ht).deriv
    rw [hd, shockPos_zero_omega]
    have hpow : ((1 : ℝ) * 1 * t ^ ((2 : ℝ) + 0)) ^ ((2 : ℝ)⁻¹) = t := by
      have h2 : (2 : ℝ) + 0 = (2 : ℝ) := by norm_num
      rw [one_mul, one_mul, h2, ← Real.rpow_mul ht.le]
      norm_num
    rw [hpow, posTimeExp_apply]
    field_simp [ht.ne']
    norm_num

/-- Test case 2 (Section 8, line 958): for $\tau = -1/2$ and $\omega = -1/2$, the position
temporal exponent is $\frac{2 + (-1/2)}{2 - (-1/2)} = 3/5 = 0.6$. -/
theorem testCase2_posTimeExp : posTimeExp (-1 / 2) (-1 / 2) = 3 / 5 := by
  norm_num [posTimeExp_apply]

/-- Counterexample to Section 8, item 3 (line 971): for $\tau = 1/2$ and $\omega = 1/2$, the
position temporal exponent is $\frac{2 + 1/2}{2 - 1/2} = 5/3$, not $5/2$. -/
theorem testCase3_posTimeExp_erratum :
    posTimeExp (1 / 2) (1 / 2) = 5 / 3 ∧ posTimeExp (1 / 2) (1 / 2) ≠ 5 / 2 := by
  norm_num [posTimeExp_apply]

end ShockFrontAndExponentClassification

end Papers.arxiv_2401_05150
