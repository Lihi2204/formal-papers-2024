module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, "Exact solution of the
   propagation of ON-OFF signals by dispersive waves", arXiv:2405.00271,
   https://arxiv.org/abs/2405.00271v1, DOI: https://doi.org/10.1088/1402-4896/ad478b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00271.QuadraticWave

import PaperLib.Analysis.SpecialFunctions.FresnelSineTransform

/-!
# Group-Velocity Ray Asymptotics and Approximate Envelope for $\omega(k) = D k^2$

This module formalizes in Lean with standard Lean axioms the phase and group velocity relations
in Section 4.1 and the signal-propagation and approximate-envelope analysis in Section 4.2 of Ken
Yamamoto, *Exact solution of the propagation of ON--OFF signals by dispersive waves*, Physica
Scripta 99, 065234 (2024), `arXiv:2405.00271v1` (`manuscript.tex`).

## Main declarations

* `phaseVelocity_quadratic`, `groupVelocity_quadratic`,
  `groupVelocity_eq_two_mul_phaseVelocity_quadratic`:
  exact phase velocity $v_{\mathrm{p}} = D k$ (for $k \ne 0$), group velocity
  $v_{\mathrm{g}} = 2 D k$, and velocity ratio $v_{\mathrm{g}} = 2 v_{\mathrm{p}}$ for
  $\omega(k) = D k^2$.
* `quadraticWave_groupVelocity_ray`,
  `quadraticWave_groupVelocity_ray_asymptotic_remainder`,
  `tendsto_quadraticWave_groupVelocity_ray_sub_half_sin_atTop`:
  exact single-variable Fresnel evaluation of $u(2 D K t, t)$ along the group-velocity ray
  $x = v_{\mathrm{g}} t$, explicit $O(t^{-3/2})$ large-time asymptotic remainder bound, and
  convergence $u(2 D K t, t) + \frac{A}{2} \sin(\Omega t) \to 0$ as $t \to +\infty$.
* `groupVelocityRayApproxAmplitude`, `groupVelocityRayApproxAmplitude_def`,
  `groupVelocityRayApproxAmplitude_asymptotic`:
  finite-time ray amplitude and its $O((\Omega t)^{-1})$ asymptotic expansion
  $\frac{A}{2} \bigl(1 - \frac{3}{2\sqrt{2\pi\Omega t}}\bigr)$.
* `approxEnvelope`, `approxEnvelope_def`, `approxEnvelope_of_nonpos`, `approxEnvelope_of_pos`,
  `approxEnvelope_eq_norm_form`, `approxPhase`, `approxPhase_def`, `approxPhase_of_nonpos`,
  `leadingWave_eq_approxEnvelope_mul_sin`:
  approximate envelope $\tilde{A}(x, t)$, equivalent Cornu-spiral norm form, approximate phase
  $\tilde{\phi}(x, t)$, and amplitude--phase identity near the group-velocity front.
* `approxEnvelope_groupVelocity_ray`, `hasDerivAt_approxEnvelope_groupVelocity_ray`,
  `deriv_approxEnvelope_groupVelocity_ray`, `manuscript_approxEnvelope_slope_ne_true_slope`,
  `approxEnvelope_selfSimilar`:
  midpoint identity $\tilde{A}(2 D K t, t) = A / 2$, exact spatial slope
  $\partial_x \tilde{A}(2 D K t, t) = -A / (2\sqrt{2\pi D t})$ (correcting a factor of $1/2$ in
  `manuscript.tex` line 373), and self-similar scaling in $(x - 2 D K t) / \sqrt{t}$.

## Source correspondence

* `manuscript.tex` (`arXiv:2405.00271v1`):
  - Section 4.1 (lines 201--203): `phaseVelocity_quadratic`, `groupVelocity_quadratic`,
    `groupVelocity_eq_two_mul_phaseVelocity_quadratic`.
  - Section 4.2 (`\label{eq:oscillate_vg}`, lines 276--282): `quadraticWave_groupVelocity_ray`.
  - Section 4.2 (`\label{eq:asymptotic}`, lines 284--293):
    `quadraticWave_groupVelocity_ray_asymptotic_remainder`,
    `tendsto_quadraticWave_groupVelocity_ray_sub_half_sin_atTop`.
  - Section 4.2 (`\label{eq:approx_amplitude}`, lines 299--303):
    `groupVelocityRayApproxAmplitude`, `groupVelocityRayApproxAmplitude_def`,
    `groupVelocityRayApproxAmplitude_asymptotic`.
  - Section 4.2 (`\label{eq:approximate_envelope}`, lines 322--334): `approxEnvelope`,
    `approxEnvelope_def`, `approxEnvelope_of_nonpos`, `approxEnvelope_of_pos`,
    `approxEnvelope_eq_norm_form`, `approxPhase`, `approxPhase_def`, `approxPhase_of_nonpos`,
    `leadingWave_eq_approxEnvelope_mul_sin`.
  - Section 4.2 (lines 337, 373, 378): `approxEnvelope_groupVelocity_ray`,
    `hasDerivAt_approxEnvelope_groupVelocity_ray`, `deriv_approxEnvelope_groupVelocity_ray`,
    `manuscript_approxEnvelope_slope_ne_true_slope`, `approxEnvelope_selfSimilar`.

## Formalization Notes

* `manuscript.tex` (`arXiv:2405.00271v1`), Section 4.2, line 373:
  the spatial derivative of $\tilde{A}(x, t)$ along $x = v_{\mathrm{g}} t = 2 D K t$ is printed as
  $-A / \sqrt{2 \pi D t}$, omitting a factor of $1/2$. Differentiating `approxEnvelope` yields
  $-A / (2 \sqrt{2 \pi D t})$ (`hasDerivAt_approxEnvelope_groupVelocity_ray`,
  `deriv_approxEnvelope_groupVelocity_ray`), verified distinct at $(A, D, K, t) = (1, 1, 1, 1)$ in
  `manuscript_approxEnvelope_slope_ne_true_slope`.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2405_00271

/-! ### Phase and Group Velocities for Quadratic Dispersion -/

/-- Phase velocity $v_{\mathrm{p}}(k) = \omega(k) / k = D k$ for quadratic dispersion
$\omega(k) = D k^2$ at nonzero wavenumber $k \ne 0$. -/
theorem phaseVelocity_quadratic (D : ℝ) {k : ℝ} (hk : k ≠ 0) :
    phaseVelocity (fun k : ℝ ↦ D * k ^ 2) k = D * k := by
  rw [phaseVelocity_def]
  field_simp [hk]

/-- Group velocity $v_{\mathrm{g}}(k) = d\omega / dk = 2 D k$ for quadratic dispersion
$\omega(k) = D k^2$. -/
theorem groupVelocity_quadratic (D k : ℝ) :
    groupVelocity (fun k : ℝ ↦ D * k ^ 2) k = 2 * D * k := by
  rw [groupVelocity_def]
  have hd : HasDerivAt (fun k : ℝ ↦ D * k ^ 2) (2 * D * k) k := by
    refine ((hasDerivAt_pow 2 k).const_mul D).congr_deriv ?_
    ring
  exact hd.deriv

/-- Relation $v_{\mathrm{g}}(k) = 2 v_{\mathrm{p}}(k)$ for quadratic dispersion
$\omega(k) = D k^2$ at nonzero wavenumber $k \ne 0$. -/
theorem groupVelocity_eq_two_mul_phaseVelocity_quadratic (D : ℝ) {k : ℝ} (hk : k ≠ 0) :
    groupVelocity (fun k : ℝ ↦ D * k ^ 2) k =
      2 * phaseVelocity (fun k : ℝ ↦ D * k ^ 2) k := by
  rw [groupVelocity_quadratic, phaseVelocity_quadratic D hk]
  ring

/-! ### Exact Profile and Large-Time Asymptotics Along the Group-Velocity Ray -/

/-- **Exact wave profile along the group-velocity ray $x = v_{\mathrm{g}} t = 2 D K t$**:
for `0 < D`, `0 < K`, `Ω = D * K ^ 2`, `A : ℝ`, and `0 < t`,
`quadraticWave A D Ω K (2 * D * K * t) t` reduces to a single-variable Fresnel expression in
`√(2 * Ω * t / π)`. -/
theorem quadraticWave_groupVelocity_ray {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    let w := √(2 * Ω * t / π)
    quadraticWave A D Ω K (2 * D * K * t) t =
      -A / 2 * Real.sin (Ω * t) +
        A * (Real.fresnelC w - Real.fresnelS w) +
        A / 2 * (1 - Real.fresnelC (2 * w) - Real.fresnelS (2 * w)) * Real.sin (3 * Ω * t) -
        A / 2 * (Real.fresnelC (2 * w) - Real.fresnelS (2 * w)) * Real.cos (3 * Ω * t) := by
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  dsimp only
  rw [quadraticWave_of_pos ht]
  dsimp only
  set s : ℝ := √(2 * π * D * t)
  set w : ℝ := √(2 * Ω * t / π)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hz0 : 2 * D * K * t / s = w := by
    rw [div_eq_iff hs_pos.ne']
    have hsq : (2 * D * K * t) ^ 2 = (w * s) ^ 2 := by
      rw [mul_pow w s]
      dsimp only [w, s]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hΩ]
      field_simp [Real.pi_ne_zero]
    exact (sq_eq_sq₀ (by positivity) (mul_nonneg hw_pos.le hs_pos.le)).mp hsq
  have hzp : (2 * D * K * t + 2 * D * K * t) / s = 2 * w := by
    calc
      (2 * D * K * t + 2 * D * K * t) / s = 2 * (2 * D * K * t / s) := by ring
      _ = 2 * w := by rw [hz0]
  have hθm : Ω * t - K * (2 * D * K * t) = -(Ω * t) := by rw [hΩ]; ring
  have hθp : Ω * t + K * (2 * D * K * t) = 3 * Ω * t := by rw [hΩ]; ring
  rw [sub_self, zero_div, Real.fresnelC_zero, Real.fresnelS_zero, hzp, hz0, hθm, hθp,
    Real.sin_neg]
  ring

/-- **Explicit $O(t^{-3/2})$ large-time asymptotic remainder along the group-velocity ray**:
for `0 < D`, `0 < K`, `Ω = D * K ^ 2`, `A : ℝ`, and `0 < t`, the deviation of
`quadraticWave A D Ω K (2 * D * K * t) t` from its two-term Fresnel asymptotic expansion
`-A / 2 * Real.sin (Ω * t) + 3 * A / (4 * √(2 * π * Ω * t)) * (Real.sin (Ω * t) + Real.cos (Ω * t))`
is bounded by `9 * |A| / (4 * √(2 * π * Ω * t) * (Ω * t))`. -/
theorem quadraticWave_groupVelocity_ray_asymptotic_remainder {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) {t : ℝ} (ht : 0 < t) :
    |quadraticWave A D Ω K (2 * D * K * t) t -
        (-A / 2 * Real.sin (Ω * t) +
          3 * A / (4 * √(2 * π * Ω * t)) * (Real.sin (Ω * t) + Real.cos (Ω * t)))| ≤
      9 * |A| / (4 * √(2 * π * Ω * t) * (Ω * t)) := by
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  rw [quadraticWave_groupVelocity_ray hD hK hΩ A ht]
  set w : ℝ := √(2 * Ω * t / π)
  set r : ℝ := √(2 * π * Ω * t)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hw_sq : w ^ 2 = 2 * Ω * t / π := Real.sq_sqrt (by positivity)
  have hr_sq : r ^ 2 = 2 * π * Ω * t := Real.sq_sqrt (by positivity)
  have hpi_w : π * w = r := by
    have hsq : (π * w) ^ 2 = r ^ 2 := by
      rw [mul_pow, hw_sq, hr_sq]
      field_simp [Real.pi_ne_zero]
    exact (sq_eq_sq₀ (by positivity) hr_pos.le).mp hsq
  have harg1 : π / 2 * w ^ 2 = Ω * t := by
    rw [hw_sq]
    field_simp [Real.pi_ne_zero]
  have harg2 : π / 2 * (2 * w) ^ 2 = 4 * (Ω * t) := by
    calc
      π / 2 * (2 * w) ^ 2 = 4 * (π / 2 * w ^ 2) := by ring
      _ = 4 * (Ω * t) := by rw [harg1]
  set rc1 : ℝ := Real.fresnelC w - (1 / 2 + Real.sin (Ω * t) / r)
  set rs1 : ℝ := Real.fresnelS w - (1 / 2 - Real.cos (Ω * t) / r)
  set rc2 : ℝ := Real.fresnelC (2 * w) - (1 / 2 + Real.sin (4 * (Ω * t)) / (2 * r))
  set rs2 : ℝ := Real.fresnelS (2 * w) - (1 / 2 - Real.cos (4 * (Ω * t)) / (2 * r))
  have hrc1_le : |rc1| ≤ 2 / (π ^ 2 * w ^ 3) := by
    have h := Real.abs_fresnelC_sub_asymptotic_le hw_pos
    rwa [harg1, hpi_w] at h
  have hrs1_le : |rs1| ≤ 2 / (π ^ 2 * w ^ 3) := by
    have h := Real.abs_fresnelS_sub_asymptotic_le hw_pos
    rwa [harg1, hpi_w] at h
  have hrc2_le : |rc2| ≤ 2 / (π ^ 2 * (2 * w) ^ 3) := by
    have h := Real.abs_fresnelC_sub_asymptotic_le (mul_pos zero_lt_two hw_pos)
    rwa [harg2, show π * (2 * w) = 2 * r by linarith [hpi_w]] at h
  have hrs2_le : |rs2| ≤ 2 / (π ^ 2 * (2 * w) ^ 3) := by
    have h := Real.abs_fresnelS_sub_asymptotic_le (mul_pos zero_lt_two hw_pos)
    rwa [harg2, show π * (2 * w) = 2 * r by linarith [hpi_w]] at h
  have hc1 : Real.fresnelC w = 1 / 2 + Real.sin (Ω * t) / r + rc1 := by dsimp only [rc1]; ring
  have hs1 : Real.fresnelS w = 1 / 2 - Real.cos (Ω * t) / r + rs1 := by dsimp only [rs1]; ring
  have hc2 : Real.fresnelC (2 * w) = 1 / 2 + Real.sin (4 * (Ω * t)) / (2 * r) + rc2 := by
    dsimp only [rc2]; ring
  have hs2 : Real.fresnelS (2 * w) = 1 / 2 - Real.cos (4 * (Ω * t)) / (2 * r) + rs2 := by
    dsimp only [rs2]; ring
  have htrig :
      (Real.cos (4 * (Ω * t)) - Real.sin (4 * (Ω * t))) * Real.sin (3 * Ω * t) -
        (Real.sin (4 * (Ω * t)) + Real.cos (4 * (Ω * t))) * Real.cos (3 * Ω * t) =
      -(Real.sin (Ω * t) + Real.cos (Ω * t)) := by
    have hsin : Real.sin (Ω * t) = Real.sin (4 * (Ω * t) - 3 * Ω * t) := by congr 1; ring
    have hcos : Real.cos (Ω * t) = Real.cos (4 * (Ω * t) - 3 * Ω * t) := by congr 1; ring
    rw [hsin, hcos, Real.sin_sub, Real.cos_sub]
    ring
  have hdecomp :
      (-A / 2 * Real.sin (Ω * t) +
          A * (Real.fresnelC w - Real.fresnelS w) +
          A / 2 * (1 - Real.fresnelC (2 * w) - Real.fresnelS (2 * w)) * Real.sin (3 * Ω * t) -
          A / 2 * (Real.fresnelC (2 * w) - Real.fresnelS (2 * w)) * Real.cos (3 * Ω * t)) -
        (-A / 2 * Real.sin (Ω * t) +
          3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t))) =
      A * (rc1 - rs1) - A / 2 * (rc2 + rs2) * Real.sin (3 * Ω * t) -
        A / 2 * (rc2 - rs2) * Real.cos (3 * Ω * t) := by
    rw [hc1, hs1, hc2, hs2]
    have hlead :
        A * ((1 / 2 + Real.sin (Ω * t) / r) - (1 / 2 - Real.cos (Ω * t) / r)) +
          A / 2 * (1 - (1 / 2 + Real.sin (4 * (Ω * t)) / (2 * r)) -
            (1 / 2 - Real.cos (4 * (Ω * t)) / (2 * r))) * Real.sin (3 * Ω * t) -
          A / 2 * ((1 / 2 + Real.sin (4 * (Ω * t)) / (2 * r)) -
            (1 / 2 - Real.cos (4 * (Ω * t)) / (2 * r))) * Real.cos (3 * Ω * t) =
        3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t)) := by
      have h1 :
          A * ((1 / 2 + Real.sin (Ω * t) / r) - (1 / 2 - Real.cos (Ω * t) / r)) +
            A / 2 * (1 - (1 / 2 + Real.sin (4 * (Ω * t)) / (2 * r)) -
              (1 / 2 - Real.cos (4 * (Ω * t)) / (2 * r))) * Real.sin (3 * Ω * t) -
            A / 2 * ((1 / 2 + Real.sin (4 * (Ω * t)) / (2 * r)) -
              (1 / 2 - Real.cos (4 * (Ω * t)) / (2 * r))) * Real.cos (3 * Ω * t) =
          A / (4 * r) * (4 * (Real.sin (Ω * t) + Real.cos (Ω * t)) +
            ((Real.cos (4 * (Ω * t)) - Real.sin (4 * (Ω * t))) * Real.sin (3 * Ω * t) -
              (Real.sin (4 * (Ω * t)) + Real.cos (4 * (Ω * t))) * Real.cos (3 * Ω * t))) := by
        field_simp [hr_pos.ne']
        ring
      rw [h1, htrig]
      ring
    linear_combination hlead
  rw [hdecomp]
  have hpi_w3 : π ^ 2 * w ^ 3 = 2 * r * (Ω * t) := by
    calc
      π ^ 2 * w ^ 3 = (π * w) * (π * w ^ 2) := by ring
      _ = r * (π * (2 * Ω * t / π)) := by rw [hpi_w, hw_sq]
      _ = 2 * r * (Ω * t) := by field_simp [Real.pi_ne_zero]
  calc
    |A * (rc1 - rs1) - A / 2 * (rc2 + rs2) * Real.sin (3 * Ω * t) -
        A / 2 * (rc2 - rs2) * Real.cos (3 * Ω * t)|
      ≤ |A * (rc1 - rs1) - A / 2 * (rc2 + rs2) * Real.sin (3 * Ω * t)| +
          |A / 2 * (rc2 - rs2) * Real.cos (3 * Ω * t)| := abs_sub _ _
    _ ≤ |A * (rc1 - rs1)| + |A / 2 * (rc2 + rs2) * Real.sin (3 * Ω * t)| +
          |A / 2 * (rc2 - rs2) * Real.cos (3 * Ω * t)| := by
        gcongr
        exact abs_sub _ _
    _ ≤ |A| * (|rc1| + |rs1|) + |A| / 2 * (|rc2| + |rs2|) * 1 +
          |A| / 2 * (|rc2| + |rs2|) * 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          show |A / 2| = |A| / 2 by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]]
        gcongr
        · exact abs_sub _ _
        · exact abs_add_le _ _
        · exact Real.abs_sin_le_one _
        · exact abs_sub _ _
        · exact Real.abs_cos_le_one _
    _ ≤ |A| * (2 / (π ^ 2 * w ^ 3) + 2 / (π ^ 2 * w ^ 3)) +
          |A| / 2 * (2 / (π ^ 2 * (2 * w) ^ 3) + 2 / (π ^ 2 * (2 * w) ^ 3)) * 1 +
          |A| / 2 * (2 / (π ^ 2 * (2 * w) ^ 3) + 2 / (π ^ 2 * (2 * w) ^ 3)) * 1 := by
        gcongr
    _ = 9 * |A| / (2 * (π ^ 2 * w ^ 3)) := by ring
    _ = 9 * |A| / (4 * r * (Ω * t)) := by rw [hpi_w3]; ring

/-- **Half-amplitude asymptotic oscillation along the group-velocity ray**: for `0 < D`, `0 < K`,
`Ω = D * K ^ 2`, and `A : ℝ`, `quadraticWave A D Ω K (2 * D * K * t) t + A / 2 * Real.sin (Ω * t)`
converges to `0` as `t → +∞`. -/
theorem tendsto_quadraticWave_groupVelocity_ray_sub_half_sin_atTop {D K Ω : ℝ} (hD : 0 < D)
    (hK : 0 < K) (hΩ : Ω = D * K ^ 2) (A : ℝ) :
    Tendsto (fun t : ℝ ↦ quadraticWave A D Ω K (2 * D * K * t) t + A / 2 * Real.sin (Ω * t))
      atTop (𝓝 0) := by
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun t ht ↦
      (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm ▸ Real.sqrt_le_sqrt ht)⟩
  have hΩt_top : Tendsto (fun t : ℝ ↦ Ω * t) atTop atTop :=
    tendsto_id.const_mul_atTop hΩ_pos
  have hr_top : Tendsto (fun t : ℝ ↦ √(2 * π * Ω * t)) atTop atTop :=
    hsqrt_top.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π * Ω))
  have ht1 : Tendsto (fun t : ℝ ↦ 9 * |A| / (4 * √(2 * π * Ω * t) * (Ω * t))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((hr_top.const_mul_atTop (by positivity : (0 : ℝ) < 4)).atTop_mul_atTop₀ hΩt_top)
  have ht2 : Tendsto (fun t : ℝ ↦ 3 * |A| / (4 * √(2 * π * Ω * t)) * 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (hr_top.const_mul_atTop (by positivity : (0 : ℝ) < 4))).mul_const (2 : ℝ)
  have hsum : Tendsto (fun t : ℝ ↦ 9 * |A| / (4 * √(2 * π * Ω * t) * (Ω * t)) +
      3 * |A| / (4 * √(2 * π * Ω * t)) * 2) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  set r : ℝ := √(2 * π * Ω * t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrem := quadraticWave_groupVelocity_ray_asymptotic_remainder hD hK hΩ A ht
  have hid :
      quadraticWave A D Ω K (2 * D * K * t) t + A / 2 * Real.sin (Ω * t) =
        (quadraticWave A D Ω K (2 * D * K * t) t -
          (-A / 2 * Real.sin (Ω * t) +
            3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t)))) +
        3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t)) := by ring
  rw [hid]
  calc
    |(quadraticWave A D Ω K (2 * D * K * t) t -
        (-A / 2 * Real.sin (Ω * t) +
          3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t)))) +
      3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t))|
      ≤ |quadraticWave A D Ω K (2 * D * K * t) t -
          (-A / 2 * Real.sin (Ω * t) +
            3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t)))| +
        |3 * A / (4 * r) * (Real.sin (Ω * t) + Real.cos (Ω * t))| := abs_add_le _ _
    _ ≤ 9 * |A| / (4 * r * (Ω * t)) +
          3 * |A| / (4 * r) * (|Real.sin (Ω * t)| + |Real.cos (Ω * t)|) := by
        gcongr
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3),
          abs_of_pos (by positivity : (0 : ℝ) < 4 * r)]
        gcongr
        exact abs_add_le _ _
    _ ≤ 9 * |A| / (4 * r * (Ω * t)) + 3 * |A| / (4 * r) * (1 + 1) := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
    _ = 9 * |A| / (4 * r * (Ω * t)) + 3 * |A| / (4 * r) * 2 := by ring

/-! ### Finite-Time Ray Amplitude and Approximate Envelope -/

/-- Asymptotic oscillation amplitude along the group-velocity ray $x = v_{\mathrm{g}} t$. -/
def groupVelocityRayApproxAmplitude (A Ω t : ℝ) : ℝ :=
  A / 2 * √((1 - 3 / (2 * √(2 * π * Ω * t))) ^ 2 + (3 / (2 * √(2 * π * Ω * t))) ^ 2)

/-- Defining formula for `groupVelocityRayApproxAmplitude`. -/
theorem groupVelocityRayApproxAmplitude_def (A Ω t : ℝ) :
    groupVelocityRayApproxAmplitude A Ω t =
      A / 2 * √((1 - 3 / (2 * √(2 * π * Ω * t))) ^ 2 +
        (3 / (2 * √(2 * π * Ω * t))) ^ 2) := by rfl

/-- Asymptotic $O((\Omega t)^{-1})$ approximation of `groupVelocityRayApproxAmplitude` by
$\frac{A}{2} \bigl(1 - \frac{3}{2\sqrt{2\pi\Omega t}}\bigr)$ for `0 ≤ A`, `0 < Ω`, and `0 < t`. -/
theorem groupVelocityRayApproxAmplitude_asymptotic {A Ω t : ℝ} (hA : 0 ≤ A)
    (hΩ : 0 < Ω) (ht : 0 < t) :
    |groupVelocityRayApproxAmplitude A Ω t -
        A / 2 * (1 - 3 / (2 * √(2 * π * Ω * t)))| ≤
      9 * A / (8 * π) * (Ω * t)⁻¹ := by
  rw [groupVelocityRayApproxAmplitude_def]
  set ε : ℝ := 3 / (2 * √(2 * π * Ω * t))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hlower : 1 - ε ≤ √((1 - ε) ^ 2 + ε ^ 2) := by
    calc
      1 - ε ≤ |1 - ε| := le_abs_self _
      _ = √((1 - ε) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((1 - ε) ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hupper : √((1 - ε) ^ 2 + ε ^ 2) ≤ 1 - ε + 2 * ε ^ 2 := by
    have hpos : 0 ≤ 1 - ε + 2 * ε ^ 2 := by nlinarith [sq_nonneg (ε - 1 / 4)]
    have hsq : (1 - ε) ^ 2 + ε ^ 2 ≤ (1 - ε + 2 * ε ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (ε * (2 * ε - 1)), sq_nonneg ε]
    exact Real.sqrt_le_iff.mpr ⟨hpos, hsq⟩
  have hdiff_nonneg : 0 ≤ A / 2 * √((1 - ε) ^ 2 + ε ^ 2) - A / 2 * (1 - ε) := by
    have : 0 ≤ √((1 - ε) ^ 2 + ε ^ 2) - (1 - ε) := sub_nonneg.mpr hlower
    nlinarith
  rw [abs_of_nonneg hdiff_nonneg]
  have hε_sq : ε ^ 2 = 9 / (8 * π) * (Ω * t)⁻¹ := by
    dsimp only [ε]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero, hΩ.ne', ht.ne']
    ring
  calc
    A / 2 * √((1 - ε) ^ 2 + ε ^ 2) - A / 2 * (1 - ε)
      = A / 2 * (√((1 - ε) ^ 2 + ε ^ 2) - (1 - ε)) := by ring
    _ ≤ A / 2 * (2 * ε ^ 2) := by gcongr; linarith
    _ = 9 * A / (8 * π) * (Ω * t)⁻¹ := by rw [hε_sq]; ring

/-- Approximate envelope $\tilde{A}(x, t)$ near the group-velocity front $x = 2 D K t$, returning
$0$ for $t \le 0$. -/
def approxEnvelope (A D K x t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
    A / 2 * √((1 + Real.fresnelC zMinus + Real.fresnelS zMinus) ^ 2 +
      (Real.fresnelC zMinus - Real.fresnelS zMinus) ^ 2)

/-- Defining formula for `approxEnvelope`. -/
theorem approxEnvelope_def (A D K x t : ℝ) :
    approxEnvelope A D K x t =
      if t ≤ 0 then 0
      else
        let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
        A / 2 * √((1 + Real.fresnelC zMinus + Real.fresnelS zMinus) ^ 2 +
          (Real.fresnelC zMinus - Real.fresnelS zMinus) ^ 2) := by rfl

/-- `approxEnvelope` vanishes for non-positive time `t ≤ 0`. -/
theorem approxEnvelope_of_nonpos {A D K x t : ℝ} (ht : t ≤ 0) :
    approxEnvelope A D K x t = 0 := by
  rw [approxEnvelope_def]
  split_ifs
  rfl

/-- Explicit Euler--Fresnel formula for `approxEnvelope` for `0 < t`. -/
theorem approxEnvelope_of_pos {A D K x t : ℝ} (ht : 0 < t) :
    approxEnvelope A D K x t =
      let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
      A / 2 * √((1 + Real.fresnelC zMinus + Real.fresnelS zMinus) ^ 2 +
        (Real.fresnelC zMinus - Real.fresnelS zMinus) ^ 2) := by
  rw [approxEnvelope_def]
  split_ifs with h
  · linarith
  · rfl

/-- Equivalent Cornu-spiral distance form of `approxEnvelope` for `0 < t`. -/
theorem approxEnvelope_eq_norm_form (A D K x : ℝ) {t : ℝ} (ht : 0 < t) :
    let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
    approxEnvelope A D K x t =
      A / √2 * √((Real.fresnelC zMinus + 1 / 2) ^ 2 +
        (Real.fresnelS zMinus + 1 / 2) ^ 2) := by
  dsimp only
  rw [approxEnvelope_of_pos ht]
  dsimp only
  set zMinus : ℝ := (2 * D * K * t - x) / √(2 * π * D * t)
  have hsq_id :
      (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) ^ 2 +
        (Real.fresnelC zMinus - Real.fresnelS zMinus) ^ 2 =
      2 * ((Real.fresnelC zMinus + 1 / 2) ^ 2 + (Real.fresnelS zMinus + 1 / 2) ^ 2) := by ring
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  rw [hsq_id, Real.sqrt_mul zero_le_two]
  field_simp [hs2.ne']
  rw [Real.sq_sqrt zero_le_two]

/-- Approximate phase modulation $\tilde{\phi}(x, t)$ near the group-velocity front
$x = 2 D K t$, returning $0$ for $t \le 0$. -/
def approxPhase (D K x t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
    Real.arctan ((Real.fresnelC zMinus - Real.fresnelS zMinus) /
      (1 + Real.fresnelC zMinus + Real.fresnelS zMinus))

/-- Defining formula for `approxPhase`. -/
theorem approxPhase_def (D K x t : ℝ) :
    approxPhase D K x t =
      if t ≤ 0 then 0
      else
        let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
        Real.arctan ((Real.fresnelC zMinus - Real.fresnelS zMinus) /
          (1 + Real.fresnelC zMinus + Real.fresnelS zMinus)) := by rfl

/-- `approxPhase` vanishes for non-positive time `t ≤ 0`. -/
theorem approxPhase_of_nonpos {D K x t : ℝ} (ht : t ≤ 0) :
    approxPhase D K x t = 0 := by
  rw [approxPhase_def]
  split_ifs
  rfl

/-- Explicit arctangent formula for `approxPhase` for `0 < t`. -/
theorem approxPhase_of_pos {D K x t : ℝ} (ht : 0 < t) :
    approxPhase D K x t =
      let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
      Real.arctan ((Real.fresnelC zMinus - Real.fresnelS zMinus) /
        (1 + Real.fresnelC zMinus + Real.fresnelS zMinus)) := by
  rw [approxPhase_def]
  split_ifs with h
  · linarith
  · rfl

/-- Amplitude--phase representation of the leading right-moving wave packet near the
group-velocity front: for `0 < t` and `|(2 * D * K * t - x) / √(2 * π * D * t)| ≤ 1 / 2`, the
leading wave equals `approxEnvelope A D K x t * Real.sin (Ω * t - K * x + approxPhase D K x t)`. -/
theorem leadingWave_eq_approxEnvelope_mul_sin (A D Ω K x : ℝ) {t : ℝ} (ht : 0 < t)
    (hz : |(2 * D * K * t - x) / √(2 * π * D * t)| ≤ 1 / 2) :
    let zMinus := (2 * D * K * t - x) / √(2 * π * D * t)
    A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
      A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) =
      approxEnvelope A D K x t * Real.sin (Ω * t - K * x + approxPhase D K x t) := by
  dsimp only
  rw [approxEnvelope_of_pos ht, approxPhase_of_pos ht]
  dsimp only
  set zMinus : ℝ := (2 * D * K * t - x) / √(2 * π * D * t)
  set a : ℝ := 1 + Real.fresnelC zMinus + Real.fresnelS zMinus
  set b : ℝ := Real.fresnelC zMinus - Real.fresnelS zMinus
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num)
    (Real.quarter_le_one_add_fresnelC_add_fresnelS hz)
  have hnorm_pos : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrad : √(1 + (b / a) ^ 2) = √(a ^ 2 + b ^ 2) / a := by
    have h1 : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
      field_simp [ha_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha_pos.le]
  rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan, hrad]
  field_simp [ha_pos.ne', hnorm_pos.ne']

/-! ### Midpoint Value, Spatial Slope, and Self-Similarity of `approxEnvelope` -/

/-- Midpoint property of the approximate envelope along the group-velocity ray
$x = v_{\mathrm{g}} t = 2 D K t$: `approxEnvelope A D K (2 * D * K * t) t = A / 2` for `0 < t`. -/
theorem approxEnvelope_groupVelocity_ray (A D K : ℝ) {t : ℝ} (ht : 0 < t) :
    approxEnvelope A D K (2 * D * K * t) t = A / 2 := by
  rw [approxEnvelope_of_pos ht]
  dsimp only
  rw [sub_self, zero_div, Real.fresnelC_zero, Real.fresnelS_zero]
  norm_num

/-- Exact spatial derivative of `approxEnvelope` along the group-velocity ray
$x = v_{\mathrm{g}} t = 2 D K t$: for `0 < D`, `0 < t`, and `A, K : ℝ`,
`HasDerivAt (fun x ↦ approxEnvelope A D K x t) (-A / (2 * √(2 * π * D * t))) (2 * D * K * t)`. -/
theorem hasDerivAt_approxEnvelope_groupVelocity_ray {D : ℝ} (hD : 0 < D) (A K : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ approxEnvelope A D K x t)
      (-A / (2 * √(2 * π * D * t))) (2 * D * K * t) := by
  set s : ℝ := √(2 * π * D * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let z : ℝ → ℝ := fun x ↦ (2 * D * K * t - x) / s
  have hz : HasDerivAt z (-1 / s) (2 * D * K * t) :=
    (((hasDerivAt_const (2 * D * K * t) (2 * D * K * t)).sub
      (hasDerivAt_id (2 * D * K * t))).div_const s).congr_deriv (by ring)
  have hz0 : z (2 * D * K * t) = 0 := by
    dsimp only [z]
    rw [sub_self, zero_div]
  have hC : HasDerivAt (fun x ↦ Real.fresnelC (z x)) (-1 / s) (2 * D * K * t) :=
    ((Real.hasDerivAt_fresnelC (z (2 * D * K * t))).comp (2 * D * K * t) hz).congr_deriv
      (by rw [hz0]; norm_num)
  have hS : HasDerivAt (fun x ↦ Real.fresnelS (z x)) 0 (2 * D * K * t) :=
    ((Real.hasDerivAt_fresnelS (z (2 * D * K * t))).comp (2 * D * K * t) hz).congr_deriv
      (by rw [hz0]; norm_num)
  let u : ℝ → ℝ := fun x ↦ 1 + Real.fresnelC (z x) + Real.fresnelS (z x)
  let v : ℝ → ℝ := fun x ↦ Real.fresnelC (z x) - Real.fresnelS (z x)
  have hu0 : u (2 * D * K * t) = 1 := by
    dsimp only [u]
    rw [hz0, Real.fresnelC_zero, Real.fresnelS_zero]
    ring
  have hv0 : v (2 * D * K * t) = 0 := by
    dsimp only [v]
    rw [hz0, Real.fresnelC_zero, Real.fresnelS_zero]
    ring
  have hu : HasDerivAt u (-1 / s) (2 * D * K * t) :=
    (((hasDerivAt_const (2 * D * K * t) (1 : ℝ)).add hC).add hS).congr_deriv (by ring)
  have hv : HasDerivAt v (-1 / s) (2 * D * K * t) :=
    (hC.sub hS).congr_deriv (by ring)
  let g : ℝ → ℝ := fun x ↦ u x ^ 2 + v x ^ 2
  have hg0 : g (2 * D * K * t) = 1 := by
    dsimp only [g]
    rw [hu0, hv0]
    norm_num
  have hg : HasDerivAt g (2 * (-1 / s)) (2 * D * K * t) :=
    ((hu.pow 2).add (hv.pow 2)).congr_deriv (by rw [hu0, hv0]; ring)
  have hfn : (fun x ↦ approxEnvelope A D K x t) = fun x ↦ A / 2 * √(g x) :=
    funext fun _ ↦ approxEnvelope_of_pos ht
  rw [hfn]
  refine ((hg.sqrt (by rw [hg0]; norm_num)).const_mul (A / 2)).congr_deriv ?_
  rw [hg0, Real.sqrt_one]
  ring

/-- `deriv` form of the spatial slope of `approxEnvelope` along $x = 2 D K t$. -/
theorem deriv_approxEnvelope_groupVelocity_ray {D : ℝ} (hD : 0 < D) (A K : ℝ)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun x ↦ approxEnvelope A D K x t) (2 * D * K * t) =
      -A / (2 * √(2 * π * D * t)) :=
  (hasDerivAt_approxEnvelope_groupVelocity_ray hD A K ht).deriv

/-- At $(A, D, K, t) = (1, 1, 1, 1)$, the true spatial slope
$\partial_x \tilde{A}(v_{\mathrm{g}} t, t) = -1 / (2 \sqrt{2 \pi})$ differs from the expression
$-1 / \sqrt{2 \pi}$ printed in `manuscript.tex` line 373. -/
theorem manuscript_approxEnvelope_slope_ne_true_slope :
    deriv (fun x ↦ approxEnvelope 1 1 1 x 1) (2 * 1 * 1 * 1) ≠ -1 / √(2 * π) := by
  rw [deriv_approxEnvelope_groupVelocity_ray zero_lt_one 1 1 zero_lt_one]
  have hs : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  intro h
  rw [show 2 * π * 1 * 1 = 2 * π by ring] at h
  have hmul := congrArg (fun y : ℝ ↦ y * (2 * √(2 * π))) h
  field_simp [hs.ne'] at hmul
  linarith

/-- Self-similar scaling of `approxEnvelope` in the co-moving coordinate
$x = 2 D K t + \xi \sqrt{t}$: for `0 < D` and `0 < t`,
`approxEnvelope A D K (2 * D * K * t + ξ * √t) t` depends only on the similarity variable
$\eta = \xi / \sqrt{2 \pi D}$. -/
theorem approxEnvelope_selfSimilar (A : ℝ) {D : ℝ} (hD : 0 < D) (K ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    let η := ξ / √(2 * π * D)
    approxEnvelope A D K (2 * D * K * t + ξ * √t) t =
      A / 2 * √((1 + Real.fresnelC (-η) + Real.fresnelS (-η)) ^ 2 +
        (Real.fresnelC (-η) - Real.fresnelS (-η)) ^ 2) := by
  dsimp only
  rw [approxEnvelope_of_pos ht]
  dsimp only
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have hsD : 0 < √(2 * π * D) := Real.sqrt_pos.mpr (by positivity)
  have hz : (2 * D * K * t - (2 * D * K * t + ξ * √t)) / √(2 * π * D * t) =
      -(ξ / √(2 * π * D)) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π * D) t]
    field_simp [hsD.ne', hst.ne']
    ring
  rw [hz]

end Papers.arxiv_2405_00271

end

end
