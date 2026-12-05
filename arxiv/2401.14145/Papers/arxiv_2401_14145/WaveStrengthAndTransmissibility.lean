module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Patel, Henri Huijberts, Kaspar
   Althoefer, Ketao Zhang, "Mathematical Tri-State Model for Bee Shimmering Propagation
   Dynamics", arXiv:2401.14145 (v1), https://arxiv.org/abs/2401.14145. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2401_14145.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Wave Strength Function and Directional Transmissibility in Bee Shimmering

Formalization of Sections 2.6, 2.7, 3.3, 3.4, and Appendix `\label{22}`–`\label{29}` of
`arXiv:2401.14145v1` (*Mathematical Tri-State Model for Bee Shimmering Propagation Dynamics*):
bounds and monotonicity of the wave strength function $M(t)$, angular neighbour probability
$P(\theta) = N_{\mathrm{rel}} \sin^2 \theta$, the exponential waiting-time integral derivation
of transmissibility $\lambda = (P(\theta)/r_2) / (1 + P(\theta)/r_2)$, and the `< 5%`
directed-trigger bound along the wave propagation axis.

## Main declarations

* `Papers.«arxiv-2401.14145».waveStrength_nonneg`, `Papers.«arxiv-2401.14145».waveStrength_le_two`,
  `Papers.«arxiv-2401.14145».waveStrength_lt_two`, `Papers.«arxiv-2401.14145».waveStrength_pos`,
  `Papers.«arxiv-2401.14145».waveStrength_mono_active`,
  `Papers.«arxiv-2401.14145».waveStrength_mono_transmissibility`: bounds, strict positivity, and
  monotone dependence of the wave strength function $M(a)$ on active density $a$ and
  transmissibility $\lambda$.
* `Papers.«arxiv-2401.14145».directionalProbability_nonneg`,
  `Papers.«arxiv-2401.14145».directionalProbability_le`,
  `Papers.«arxiv-2401.14145».directionalProbability_add_pi`,
  `Papers.«arxiv-2401.14145».directionalProbability_le_pi_div_two`: angular bounds, periodicity,
  and axial zeros / transverse maxima of $P(\theta) = ((k_B + k_G) a) \sin^2 \theta$.
* `Papers.«arxiv-2401.14145».tendsto_one_sub_div_pow_exp`,
  `Papers.«arxiv-2401.14145».tendsto_one_sub_mul_rpow_exp`,
  `Papers.«arxiv-2401.14145».hasDerivAt_relapseCDF`,
  `Papers.«arxiv-2401.14145».integral_transmissibility_eq`: continuous-time exponential waiting
  time derivation of $\lambda = (P / r_2) / (1 + P / r_2)$.
* `Papers.«arxiv-2401.14145».directionalWaveStrength_le_pi_div_two`,
  `Papers.«arxiv-2401.14145».directionalWaveStrength_le_three_pi_div_two`,
  `Papers.«arxiv-2401.14145».directionalWaveStrength_axis_le`,
  `Papers.«arxiv-2401.14145».directionalWaveStrength_lt_five_percent_of_fig5_params`,
  `Papers.«arxiv-2401.14145».directionalWaveStrength_ratio_lt_five_percent_of_fig5_params`:
  transverse dominance and `< 5%` absolute and relative directed-trigger bounds.

## Source correspondence

- `Manuscript.tex` Section 2.6 (`\label{5}`): wave strength $M(t) = r_1(t) + r_4(t)$.
- `Manuscript.tex` Section 2.7 & Appendix (`\label{6}`, `\label{22}`): directional active
  neighbour probability $P(\theta) = ((k_B + k_G) a) \sin^2 \theta$.
- `Manuscript.tex` Section 2.7 & Appendix (`\label{7}`, `\label{23}`–`\label{29}`): waiting-time
  limits, relapse density $r_2 e^{-r_2 \tau}$, improper integral $\int_0^\infty P(\tau)
  \lambda_\tau \, d\tau$, and $\lambda = (P(\theta)/r_2)/(1 + P(\theta)/r_2)$.
- `Manuscript.tex` Sections 2.7, 3.3, and 3.4: directional wave strength with tolerance $\epsilon$
  and `< 5%` bound for the Fig. 5 parameter regime.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2401_14145

/-! ### 1. Wave Strength Function Bounds and Monotonicity -/

section WaveStrengthBounds

private lemma rpow_le_rpow_of_le_one_of_exponent_ge {x c₁ c₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc1 : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    x ^ c₂ ≤ x ^ c₁ := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rcases eq_or_lt_of_le hc1 with rfl | hc1pos
    · simp only [Real.rpow_zero]
      rcases eq_or_lt_of_le hc with rfl | hc2pos
      · simp
      · rw [Real.zero_rpow hc2pos.ne']
        exact zero_le_one
    · have hc2pos : 0 < c₂ := lt_of_lt_of_le hc1pos hc
      rw [Real.zero_rpow hc1pos.ne', Real.zero_rpow hc2pos.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hc

/-- Wave strength `M(a)` is nonnegative whenever `0 ≤ λ ≤ 1` and `α, β, k_B, k_G, a ≥ 0`
(`\label{5}`, `Manuscript.tex` Section 2.6). -/
theorem waveStrength_nonneg {lam α β kB kG a : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) (ha : 0 ≤ a) :
    0 ≤ waveStrength lam α β kB kG a := by
  rw [waveStrength_eq_two_sub]
  have h1 : (1 - lam) ^ (α * kB * a) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hlam1) (sub_le_self 1 hlam0)
      (mul_nonneg (mul_nonneg hα hkB) ha)
  have h2 : (1 - lam) ^ (β * kG * a) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hlam1) (sub_le_self 1 hlam0)
      (mul_nonneg (mul_nonneg hβ hkG) ha)
  linarith

/-- Wave strength `M(a)` is bounded above by `2` whenever `λ ≤ 1`
(`\label{5}`, `Manuscript.tex` Section 2.6). -/
theorem waveStrength_le_two {lam : ℝ} (hlam1 : lam ≤ 1) (α β kB kG a : ℝ) :
    waveStrength lam α β kB kG a ≤ 2 := by
  rw [waveStrength_eq_two_sub]
  have h1 : 0 ≤ (1 - lam) ^ (α * kB * a) :=
    Real.rpow_nonneg (sub_nonneg.mpr hlam1) (α * kB * a)
  have h2 : 0 ≤ (1 - lam) ^ (β * kG * a) :=
    Real.rpow_nonneg (sub_nonneg.mpr hlam1) (β * kG * a)
  linarith

/-- Wave strength `M(a)` is strictly less than `2` whenever `λ < 1` (`\label{5}`). -/
theorem waveStrength_lt_two {lam : ℝ} (hlam1 : lam < 1) (α β kB kG a : ℝ) :
    waveStrength lam α β kB kG a < 2 := by
  rw [waveStrength_eq_two_sub]
  have h1 : 0 < (1 - lam) ^ (α * kB * a) := Real.rpow_pos_of_pos (sub_pos.mpr hlam1) _
  have h2 : 0 < (1 - lam) ^ (β * kG * a) := Real.rpow_pos_of_pos (sub_pos.mpr hlam1) _
  linarith

/-- Wave strength `M(a)` is strictly positive when `0 < λ < 1`, `a > 0`, parameters are
nonnegative, and `α * k_B + β * k_G > 0` (`\label{5}`). -/
theorem waveStrength_pos {lam α β kB kG a : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG)
    (ha : 0 < a) (hpos_rate : 0 < α * kB + β * kG) :
    0 < waveStrength lam α β kB kG a := by
  rw [waveStrength_eq_two_sub]
  have hx0 : 0 < 1 - lam := sub_pos.mpr hlam1
  have hx1 : 1 - lam < 1 := by linarith
  have h1_le : (1 - lam) ^ (α * kB * a) ≤ 1 :=
    Real.rpow_le_one hx0.le hx1.le (mul_nonneg (mul_nonneg hα hkB) ha.le)
  have h2_le : (1 - lam) ^ (β * kG * a) ≤ 1 :=
    Real.rpow_le_one hx0.le hx1.le (mul_nonneg (mul_nonneg hβ hkG) ha.le)
  rcases lt_or_ge 0 (α * kB) with hB | hB
  · have h1_lt : (1 - lam) ^ (α * kB * a) < 1 :=
      Real.rpow_lt_one hx0.le hx1 (mul_pos hB ha)
    linarith
  · have hG : 0 < β * kG := by linarith
    have h2_lt : (1 - lam) ^ (β * kG * a) < 1 :=
      Real.rpow_lt_one hx0.le hx1 (mul_pos hG ha)
    linarith

/-- For fixed `0 ≤ λ ≤ 1` and nonnegative parameters, `M(a)` is monotone increasing in the
active agent proportion `a ∈ [0, ∞)` (`\label{5}`). -/
theorem waveStrength_mono_active {lam α β kB kG : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) :
    MonotoneOn (waveStrength lam α β kB kG) (Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ ha₁₂
  rw [waveStrength_eq_two_sub, waveStrength_eq_two_sub]
  have hx0 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hx1 : 1 - lam ≤ 1 := sub_le_self 1 hlam0
  have hB0 : 0 ≤ α * kB := mul_nonneg hα hkB
  have hG0 : 0 ≤ β * kG := mul_nonneg hβ hkG
  have h1 : (1 - lam) ^ (α * kB * a₂) ≤ (1 - lam) ^ (α * kB * a₁) :=
    rpow_le_rpow_of_le_one_of_exponent_ge hx0 hx1 (mul_nonneg hB0 ha₁)
      (mul_le_mul_of_nonneg_left ha₁₂ hB0)
  have h2 : (1 - lam) ^ (β * kG * a₂) ≤ (1 - lam) ^ (β * kG * a₁) :=
    rpow_le_rpow_of_le_one_of_exponent_ge hx0 hx1 (mul_nonneg hG0 ha₁)
      (mul_le_mul_of_nonneg_left ha₁₂ hG0)
  linarith

/-- For fixed nonnegative `α, β, k_B, k_G, a`, `M` is monotone increasing in transmissibility
`λ ∈ [0, 1]` (`\label{5}`). -/
theorem waveStrength_mono_transmissibility {α β kB kG a : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) (ha : 0 ≤ a) :
    MonotoneOn (fun lam ↦ waveStrength lam α β kB kG a) (Icc 0 1) := by
  intro lam₁ _ lam₂ hlam₂ hlam₁₂
  dsimp only
  rw [waveStrength_eq_two_sub, waveStrength_eq_two_sub]
  have hx0 : 0 ≤ 1 - lam₂ := sub_nonneg.mpr hlam₂.2
  have hle : 1 - lam₂ ≤ 1 - lam₁ := sub_le_sub_left hlam₁₂ 1
  have h1 : (1 - lam₂) ^ (α * kB * a) ≤ (1 - lam₁) ^ (α * kB * a) :=
    Real.rpow_le_rpow hx0 hle (mul_nonneg (mul_nonneg hα hkB) ha)
  have h2 : (1 - lam₂) ^ (β * kG * a) ≤ (1 - lam₁) ^ (β * kG * a) :=
    Real.rpow_le_rpow hx0 hle (mul_nonneg (mul_nonneg hβ hkG) ha)
  linarith

end WaveStrengthBounds

/-! ### 2. Directional Active Neighbour Probability `P(θ)` -/

section DirectionalProbability

/-- Angular probability `P(θ) = ((k_B + k_G) * a) * sin²(θ)` is nonnegative when `k_B + k_G ≥ 0`
and `a ≥ 0` (`\label{6}` / `\label{22}`). -/
theorem directionalProbability_nonneg {kB kG a : ℝ}
    (hk : 0 ≤ kB + kG) (ha : 0 ≤ a) (θ : ℝ) :
    0 ≤ directionalProbability kB kG a θ := by
  rw [directionalProbability_def]
  exact mul_nonneg (mul_nonneg hk ha) (sq_nonneg _)

/-- Angular probability `P(θ)` is bounded above by `(k_B + k_G) * a`
(`\label{6}` / `\label{22}`). -/
theorem directionalProbability_le {kB kG a : ℝ}
    (hk : 0 ≤ kB + kG) (ha : 0 ≤ a) (θ : ℝ) :
    directionalProbability kB kG a θ ≤ (kB + kG) * a := by
  rw [directionalProbability_def]
  exact mul_le_of_le_one_right (mul_nonneg hk ha) (Real.sin_sq_le_one θ)

/-- Half-turn periodicity `P(θ + π) = P(θ)` (`Manuscript.tex` Section 2.7). -/
@[simp]
theorem directionalProbability_add_pi (kB kG a θ : ℝ) :
    directionalProbability kB kG a (θ + Real.pi) = directionalProbability kB kG a θ := by
  simp [directionalProbability_def, Real.sin_add_pi]

/-- Full-turn periodicity `P(θ + 2π) = P(θ)` (`Manuscript.tex` Section 2.7). -/
@[simp]
theorem directionalProbability_add_two_pi (kB kG a θ : ℝ) :
    directionalProbability kB kG a (θ + 2 * Real.pi) = directionalProbability kB kG a θ := by
  simp [directionalProbability_def, Real.sin_add_two_pi]

/-- Reflection symmetry `P(-θ) = P(θ)` (`Manuscript.tex` Section 2.7). -/
@[simp]
theorem directionalProbability_neg (kB kG a θ : ℝ) :
    directionalProbability kB kG a (-θ) = directionalProbability kB kG a θ := by
  simp [directionalProbability_def, Real.sin_neg]

/-- Zero directional probability at `θ = 0` along the propagation axis (`Manuscript.tex` 3.4). -/
@[simp]
theorem directionalProbability_zero (kB kG a : ℝ) :
    directionalProbability kB kG a 0 = 0 := by
  simp [directionalProbability_def]

/-- Zero directional probability at `θ = π` along the propagation axis (`Manuscript.tex` 3.4). -/
@[simp]
theorem directionalProbability_pi (kB kG a : ℝ) :
    directionalProbability kB kG a Real.pi = 0 := by
  simp [directionalProbability_def]

/-- Zero directional probability at `θ = 2π` along the propagation axis (`Manuscript.tex` 3.4). -/
@[simp]
theorem directionalProbability_two_pi (kB kG a : ℝ) :
    directionalProbability kB kG a (2 * Real.pi) = 0 := by
  simp [directionalProbability_def]

/-- Maximum directional probability `(k_B + k_G) * a` at `θ = π / 2` perpendicular to the wave
propagation axis (`Manuscript.tex` Section 3.4). -/
@[simp]
theorem directionalProbability_pi_div_two (kB kG a : ℝ) :
    directionalProbability kB kG a (Real.pi / 2) = (kB + kG) * a := by
  simp [directionalProbability_def]

/-- Maximum directional probability `(k_B + k_G) * a` at `θ = 3π / 2` perpendicular to the wave
propagation axis (`Manuscript.tex` Section 3.4). -/
@[simp]
theorem directionalProbability_three_pi_div_two (kB kG a : ℝ) :
    directionalProbability kB kG a (3 * Real.pi / 2) = (kB + kG) * a := by
  have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [h, directionalProbability_add_pi, directionalProbability_pi_div_two]

/-- For `k_B + k_G ≥ 0` and `a ≥ 0`, `P(θ)` achieves its global maximum at `θ = π / 2`. -/
theorem directionalProbability_le_pi_div_two {kB kG a : ℝ}
    (hk : 0 ≤ kB + kG) (ha : 0 ≤ a) (θ : ℝ) :
    directionalProbability kB kG a θ ≤ directionalProbability kB kG a (Real.pi / 2) := by
  rw [directionalProbability_pi_div_two]
  exact directionalProbability_le hk ha θ

end DirectionalProbability

/-! ### 3. Exponential Waiting-Time Derivation of Transmissibility `λ` -/

section TransmissibilityDerivation

/-- Continuous subinterval limit `lim_{δτ → 0} (1 - c * δτ)^(τ / δτ) = exp(-c * τ)` used in
`\label{23}` (with `c = r₂`) and `\label{27}` (with `c = P(θ)`). -/
theorem tendsto_one_sub_mul_rpow_exp (c τ : ℝ) :
    Tendsto (fun dτ : ℝ ↦ (1 - c * dτ) ^ (τ / dτ)) (𝓝[≠] 0) (𝓝 (Real.exp (-c * τ))) := by
  have hlog_deriv : HasDerivAt (fun dτ : ℝ ↦ Real.log (1 - c * dτ)) (-c) 0 := by
    have h1 : HasDerivAt (fun dτ : ℝ ↦ 1 - c * dτ) (-c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub (1 : ℝ)
    have hcomp := (Real.hasDerivAt_log (by norm_num : 1 - c * 0 ≠ 0)).comp (0 : ℝ) h1
    exact hcomp.congr_deriv (by norm_num)
  have hslope : Tendsto (fun dτ : ℝ ↦ Real.log (1 - c * dτ) / dτ) (𝓝[≠] 0) (𝓝 (-c)) := by
    simpa [div_eq_inv_mul] using hlog_deriv.tendsto_slope_zero
  have hexp : Tendsto (fun dτ : ℝ ↦ Real.exp (τ * (Real.log (1 - c * dτ) / dτ)))
      (𝓝[≠] 0) (𝓝 (Real.exp (-c * τ))) := by
    have hmul : Tendsto (fun dτ : ℝ ↦ τ * (Real.log (1 - c * dτ) / dτ))
        (𝓝[≠] 0) (𝓝 (-c * τ)) := by
      simpa [mul_comm] using hslope.const_mul τ
    exact (Real.continuous_exp.tendsto _).comp hmul
  refine hexp.congr' ?_
  have hcont : ContinuousAt (fun dτ : ℝ ↦ 1 - c * dτ) 0 := by fun_prop
  have hpos_nhds : ∀ᶠ dτ in 𝓝 (0 : ℝ), 0 < 1 - c * dτ :=
    hcont.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [nhdsWithin_le_nhds hpos_nhds] with dτ hdτ
  rw [Real.rpow_def_of_pos hdτ]
  congr 1
  ring

/-- Discrete `n`-subinterval limit `lim_{n → ∞} (1 - c * τ / n)^n = exp(-c * τ)` (`\label{23}`,
`\label{27}`, `Manuscript.tex` Appendix line 672). -/
theorem tendsto_one_sub_div_pow_exp (c τ : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - c * τ / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c * τ))) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · have hu0 : Tendsto (fun n : ℕ ↦ τ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu_ne : ∀ᶠ n : ℕ in atTop, τ / (n : ℝ) ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_ne_zero hτ (Nat.cast_ne_zero.mpr hn.ne')
    have hu : Tendsto (fun n : ℕ ↦ τ / (n : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu0, hu_ne⟩
    refine ((tendsto_one_sub_mul_rpow_exp c τ).comp hu).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [Function.comp_apply]
    have hdiv : τ / (τ / (n : ℝ)) = (n : ℝ) := by field_simp [hτ, hn0]
    rw [hdiv, Real.rpow_natCast]
    ring_nf

/-- Derivative of the relapse waiting-time cumulative distribution `1 - exp(-r₂ * τ)` is the
exponential density `r₂ * exp(-r₂ * τ)` (`\label{24}`–`\label{25}`). -/
theorem hasDerivAt_relapseCDF (r₂ τ : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.exp (-r₂ * t)) (r₂ * Real.exp (-r₂ * τ)) τ := by
  have h1 : HasDerivAt (fun t ↦ -r₂ * t) (-r₂) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-r₂)
  have h2 := ((Real.hasDerivAt_exp (-r₂ * τ)).comp τ h1).const_sub (1 : ℝ)
  exact h2.congr_deriv (by ring)

/-- Algebraic identity `λ(P) = P / (r₂ + P)` for `transmissibilityOfProb` (`\label{7}`,
`\label{29}`). -/
theorem transmissibilityOfProb_eq_div {r₂ P : ℝ} (hr₂ : r₂ ≠ 0) (hr₂P : r₂ + P ≠ 0) :
    transmissibilityOfProb r₂ P = P / (r₂ + P) := by
  rw [transmissibilityOfProb_def]
  field_simp [hr₂, hr₂P]

/-- Complement identity `1 - λ(P) = r₂ / (r₂ + P)` (`\label{7}`). -/
theorem one_sub_transmissibilityOfProb {r₂ P : ℝ} (hr₂ : r₂ ≠ 0) (hr₂P : r₂ + P ≠ 0) :
    1 - transmissibilityOfProb r₂ P = r₂ / (r₂ + P) := by
  rw [transmissibilityOfProb_eq_div hr₂ hr₂P]
  field_simp [hr₂P]
  ring

/-- Inverse form `1 - λ(P) = (1 + P / r₂)⁻¹` (`\label{7}`). -/
theorem one_sub_transmissibilityOfProb_eq_inv {r₂ P : ℝ} (hr₂ : r₂ ≠ 0) (hr₂P : r₂ + P ≠ 0) :
    1 - transmissibilityOfProb r₂ P = (1 + P / r₂)⁻¹ := by
  rw [one_sub_transmissibilityOfProb hr₂ hr₂P]
  field_simp [hr₂, hr₂P]

/-- Nonnegativity of `transmissibilityOfProb r₂ P` for `r₂ > 0` and `P ≥ 0`. -/
theorem transmissibilityOfProb_nonneg {r₂ P : ℝ} (hr₂ : 0 < r₂) (hP : 0 ≤ P) :
    0 ≤ transmissibilityOfProb r₂ P := by
  rw [transmissibilityOfProb_def]
  exact div_nonneg (div_nonneg hP hr₂.le) (by positivity)

/-- Strict upper bound `transmissibilityOfProb r₂ P < 1` for `r₂ > 0` and `P ≥ 0`. -/
theorem transmissibilityOfProb_lt_one {r₂ P : ℝ} (hr₂ : 0 < r₂) (hP : 0 ≤ P) :
    transmissibilityOfProb r₂ P < 1 := by
  rw [transmissibilityOfProb_eq_div hr₂.ne' (by linarith)]
  rw [div_lt_one (by linarith)]
  linarith

/-- Monotonicity of `transmissibilityOfProb r₂` in `P ∈ [0, ∞)` for `r₂ > 0`. -/
theorem transmissibilityOfProb_mono_prob {r₂ : ℝ} (hr₂ : 0 < r₂) :
    MonotoneOn (transmissibilityOfProb r₂) (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hP₁₂
  rw [mem_Ici] at hP₁ hP₂
  rw [transmissibilityOfProb_eq_div hr₂.ne' (by linarith),
    transmissibilityOfProb_eq_div hr₂.ne' (by linarith)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Improper integral derivation `\label{29}` -> `\label{7}`: integrating the product of the
relapse waiting-time density `r₂ * exp(-r₂ * τ)` and the spread probability `1 - exp(-P * τ)`
over `(0, ∞)` yields `transmissibilityOfProb r₂ P = (P / r₂) / (1 + P / r₂)`. -/
theorem integral_transmissibility_eq {r₂ P : ℝ} (hr₂ : 0 < r₂) (hP : 0 ≤ P) :
    ∫ τ in Ioi (0 : ℝ), (r₂ * Real.exp (-r₂ * τ)) * (1 - Real.exp (-P * τ)) =
      transmissibilityOfProb r₂ P := by
  have hr₂P : 0 < r₂ + P := by linarith
  let F : ℝ → ℝ := fun τ ↦
    -Real.exp (-r₂ * τ) + (r₂ / (r₂ + P)) * Real.exp (-(r₂ + P) * τ)
  let f' : ℝ → ℝ := fun τ ↦
    (r₂ * Real.exp (-r₂ * τ)) * (1 - Real.exp (-P * τ))
  have hderiv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt F (f' τ) τ := by
    intro τ _
    have hd1 : HasDerivAt (fun t ↦ -Real.exp (-r₂ * t)) (r₂ * Real.exp (-r₂ * τ)) τ := by
      have h := ((Real.hasDerivAt_exp (-r₂ * τ)).comp τ
        ((hasDerivAt_id τ).const_mul (-r₂))).neg
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ (r₂ / (r₂ + P)) * Real.exp (-(r₂ + P) * t))
        (-r₂ * Real.exp (-(r₂ + P) * τ)) τ := by
      have h := (((Real.hasDerivAt_exp (-(r₂ + P) * τ)).comp τ
        ((hasDerivAt_id τ).const_mul (-(r₂ + P))))).const_mul (r₂ / (r₂ + P))
      refine h.congr_deriv ?_
      have hne : r₂ + P ≠ 0 := hr₂P.ne'
      field_simp [hne]
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [f']
    have hexp_eq : Real.exp (-r₂ * τ) * Real.exp (-P * τ) = Real.exp (-(r₂ + P) * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith [mul_sub (r₂ * Real.exp (-r₂ * τ)) 1 (Real.exp (-P * τ)),
      show r₂ * Real.exp (-r₂ * τ) * Real.exp (-P * τ) = r₂ * Real.exp (-(r₂ + P) * τ) by
        rw [mul_assoc, hexp_eq]]
  have hf'_eq : f' = fun τ ↦ r₂ * Real.exp (-r₂ * τ) - r₂ * Real.exp (-(r₂ + P) * τ) := by
    ext τ
    dsimp only [f']
    have hexp_eq : Real.exp (-r₂ * τ) * Real.exp (-P * τ) = Real.exp (-(r₂ + P) * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (r₂ * Real.exp (-r₂ * τ)) * (1 - Real.exp (-P * τ)) =
          r₂ * Real.exp (-r₂ * τ) - r₂ * (Real.exp (-r₂ * τ) * Real.exp (-P * τ)) := by ring
      _ = r₂ * Real.exp (-r₂ * τ) - r₂ * Real.exp (-(r₂ + P) * τ) := by rw [hexp_eq]
  have hint : IntegrableOn f' (Ioi (0 : ℝ)) := by
    rw [hf'_eq]
    exact ((exp_neg_integrableOn_Ioi (0 : ℝ) hr₂).const_mul r₂).sub
      ((exp_neg_integrableOn_Ioi (0 : ℝ) hr₂P).const_mul r₂)
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun τ : ℝ ↦ -Real.exp (-r₂ * τ)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun τ : ℝ ↦ -r₂ * τ) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr₂) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hmul).neg
    have ht2 : Tendsto (fun τ : ℝ ↦ (r₂ / (r₂ + P)) * Real.exp (-(r₂ + P) * τ))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun τ : ℝ ↦ -(r₂ + P) * τ) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr₂P) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (r₂ / (r₂ + P))
    convert ht1.add ht2 using 2
    ring_nf
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  have hF0 : F 0 = -1 + r₂ / (r₂ + P) := by
    dsimp only [F]
    simp
  rw [hF0, transmissibilityOfProb_eq_div hr₂.ne' hr₂P.ne']
  field_simp [hr₂P.ne']
  ring

end TransmissibilityDerivation

/-! ### 4. Directional Wave Strength and the `< 5%` Directed-Trigger Bound -/

section DirectionalWaveStrengthBounds

/-- Half-turn periodicity of directional wave strength in `θ` (`Manuscript.tex` Section 2.7). -/
@[simp]
theorem directionalWaveStrength_add_pi (r₂ α β kB kG a θ eps : ℝ) :
    directionalWaveStrength r₂ α β kB kG a (θ + Real.pi) eps =
      directionalWaveStrength r₂ α β kB kG a θ eps := by
  have h : θ + Real.pi + eps = (θ + eps) + Real.pi := by ring
  rw [directionalWaveStrength_def, directionalWaveStrength_def, h,
    directionalProbability_add_pi]

/-- Full-turn periodicity of directional wave strength in `θ` (`Manuscript.tex` Section 2.7). -/
@[simp]
theorem directionalWaveStrength_add_two_pi (r₂ α β kB kG a θ eps : ℝ) :
    directionalWaveStrength r₂ α β kB kG a (θ + 2 * Real.pi) eps =
      directionalWaveStrength r₂ α β kB kG a θ eps := by
  have h : θ + 2 * Real.pi + eps = (θ + eps) + 2 * Real.pi := by ring
  rw [directionalWaveStrength_def, directionalWaveStrength_def, h,
    directionalProbability_add_two_pi]

/-- At zero angular tolerance (`ε = 0`), directional wave strength attains its maximum
perpendicular to the wave direction at `θ = π / 2` (`Manuscript.tex` Section 3.4). -/
theorem directionalWaveStrength_le_pi_div_two {r₂ α β kB kG a : ℝ}
    (hr₂ : 0 < r₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) (ha : 0 ≤ a)
    (θ : ℝ) :
    directionalWaveStrength r₂ α β kB kG a θ 0 ≤
      directionalWaveStrength r₂ α β kB kG a (Real.pi / 2) 0 := by
  rw [directionalWaveStrength_def, directionalWaveStrength_def, add_zero, add_zero]
  have hk : 0 ≤ kB + kG := by linarith
  have hP0 : 0 ≤ directionalProbability kB kG a θ :=
    directionalProbability_nonneg hk ha θ
  have hPpi2 : 0 ≤ directionalProbability kB kG a (Real.pi / 2) :=
    directionalProbability_nonneg hk ha (Real.pi / 2)
  have hPle : directionalProbability kB kG a θ ≤ directionalProbability kB kG a (Real.pi / 2) :=
    directionalProbability_le_pi_div_two hk ha θ
  have hlam : transmissibilityOfProb r₂ (directionalProbability kB kG a θ) ≤
      transmissibilityOfProb r₂ (directionalProbability kB kG a (Real.pi / 2)) :=
    transmissibilityOfProb_mono_prob hr₂ hP0 hPpi2 hPle
  have hlam0 : 0 ≤ transmissibilityOfProb r₂ (directionalProbability kB kG a θ) :=
    transmissibilityOfProb_nonneg hr₂ hP0
  have hlam1 : transmissibilityOfProb r₂ (directionalProbability kB kG a (Real.pi / 2)) ≤ 1 :=
    (transmissibilityOfProb_lt_one hr₂ hPpi2).le
  exact waveStrength_mono_transmissibility hα hβ hkB hkG ha
    ⟨hlam0, (transmissibilityOfProb_lt_one hr₂ hP0).le⟩
    ⟨transmissibilityOfProb_nonneg hr₂ hPpi2, hlam1⟩ hlam

/-- At zero angular tolerance (`ε = 0`), directional wave strength also attains its maximum
perpendicular to the wave direction at `θ = 3π / 2` (`Manuscript.tex` Section 3.4). -/
theorem directionalWaveStrength_le_three_pi_div_two {r₂ α β kB kG a : ℝ}
    (hr₂ : 0 < r₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) (ha : 0 ≤ a)
    (θ : ℝ) :
    directionalWaveStrength r₂ α β kB kG a θ 0 ≤
      directionalWaveStrength r₂ α β kB kG a (3 * Real.pi / 2) 0 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    directionalWaveStrength_add_pi]
  exact directionalWaveStrength_le_pi_div_two hr₂ hα hβ hkB hkG ha θ

/-- Linearized upper bound `1 - (1 - λ(P))^c ≤ c * (P / r₂)` for `r₂ > 0`, `P ≥ 0`, `c ≥ 0`. -/
theorem one_sub_rpow_le_mul_log_inv {r₂ P c : ℝ}
    (hr₂ : 0 < r₂) (hP : 0 ≤ P) (hc : 0 ≤ c) :
    1 - (1 - transmissibilityOfProb r₂ P) ^ c ≤ c * (P / r₂) := by
  have hq_ge : 1 ≤ 1 + P / r₂ := by
    have : 0 ≤ P / r₂ := div_nonneg hP hr₂.le
    linarith
  have hq_pos : 0 < 1 + P / r₂ := by linarith
  rw [one_sub_transmissibilityOfProb_eq_inv hr₂.ne' (by linarith)]
  rw [Real.rpow_def_of_pos (inv_pos.mpr hq_pos), Real.log_inv]
  have hexp : -c * Real.log (1 + P / r₂) + 1 ≤
      Real.exp (-Real.log (1 + P / r₂) * c) := by
    have h := Real.add_one_le_exp (-Real.log (1 + P / r₂) * c)
    linarith [show -Real.log (1 + P / r₂) * c = -c * Real.log (1 + P / r₂) by ring]
  have hlog : Real.log (1 + P / r₂) ≤ P / r₂ := by
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hmul : c * Real.log (1 + P / r₂) ≤ c * (P / r₂) :=
    mul_le_mul_of_nonneg_left hlog hc
  linarith

/-- Universal small-tolerance bound along the wave propagation direction `θ ∈ {0, π, 2π}`:
`directionalWaveStrength r₂ α β kB kG a θ ε ≤ ((α k_B + β k_G)(k_B + k_G) a² / r₂) ε²`
(`Manuscript.tex` Sections 2.7 and 3.4). -/
theorem directionalWaveStrength_axis_le {r₂ α β kB kG a θ eps : ℝ}
    (hθ : θ ∈ ({0, Real.pi, 2 * Real.pi} : Set ℝ))
    (hr₂ : 0 < r₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) (ha : 0 ≤ a) :
    directionalWaveStrength r₂ α β kB kG a θ eps ≤
      ((α * kB + β * kG) * (kB + kG) * a ^ 2 / r₂) * eps ^ 2 := by
  have hsin_eq : Real.sin (θ + eps) ^ 2 = Real.sin eps ^ 2 := by
    rcases hθ with rfl | rfl | rfl
    · simp
    · rw [add_comm Real.pi eps, Real.sin_add_pi]
      ring
    · rw [add_comm (2 * Real.pi) eps, Real.sin_add_two_pi]
  have hP_eq : directionalProbability kB kG a (θ + eps) = ((kB + kG) * a) * Real.sin eps ^ 2 := by
    rw [directionalProbability_def, hsin_eq]
  have hk : 0 ≤ kB + kG := by linarith
  have hP_nonneg : 0 ≤ directionalProbability kB kG a (θ + eps) :=
    directionalProbability_nonneg hk ha (θ + eps)
  have hsin_sq_le : Real.sin eps ^ 2 ≤ eps ^ 2 := by
    have habs : |Real.sin eps| ≤ |eps| := Real.abs_sin_le_abs
    have hsq := sq_le_sq.mpr (by simpa using habs)
    simpa using hsq
  have hP_le : directionalProbability kB kG a (θ + eps) ≤ ((kB + kG) * a) * eps ^ 2 := by
    rw [hP_eq]
    exact mul_le_mul_of_nonneg_left hsin_sq_le (mul_nonneg hk ha)
  let P := directionalProbability kB kG a (θ + eps)
  have hB : 1 - (1 - transmissibilityOfProb r₂ P) ^ (α * kB * a) ≤ (α * kB * a) * (P / r₂) :=
    one_sub_rpow_le_mul_log_inv hr₂ hP_nonneg (mul_nonneg (mul_nonneg hα hkB) ha)
  have hG : 1 - (1 - transmissibilityOfProb r₂ P) ^ (β * kG * a) ≤ (β * kG * a) * (P / r₂) :=
    one_sub_rpow_le_mul_log_inv hr₂ hP_nonneg (mul_nonneg (mul_nonneg hβ hkG) ha)
  have hM : directionalWaveStrength r₂ α β kB kG a θ eps ≤
      ((α * kB + β * kG) * a / r₂) * P := by
    rw [directionalWaveStrength_def, waveStrength_def, bucketBridgerRate_def, generatorRate_def]
    calc
      (1 - (1 - transmissibilityOfProb r₂ P) ^ (α * kB * a)) +
          (1 - (1 - transmissibilityOfProb r₂ P) ^ (β * kG * a)) ≤
        (α * kB * a) * (P / r₂) + (β * kG * a) * (P / r₂) := add_le_add hB hG
      _ = ((α * kB + β * kG) * a / r₂) * P := by ring
  have hcoeff : 0 ≤ (α * kB + β * kG) * a / r₂ :=
    div_nonneg (mul_nonneg (by positivity) ha) hr₂.le
  calc
    directionalWaveStrength r₂ α β kB kG a θ eps ≤
        ((α * kB + β * kG) * a / r₂) * P := hM
    _ ≤ ((α * kB + β * kG) * a / r₂) * (((kB + kG) * a) * eps ^ 2) :=
        mul_le_mul_of_nonneg_left hP_le hcoeff
    _ = ((α * kB + β * kG) * (kB + kG) * a ^ 2 / r₂) * eps ^ 2 := by ring

/-- Concrete `< 5%` (`< 1 / 20`) directed-trigger bound for the Fig. 5 parameter regime
(`r₂ = 0.05`, `k_B = 10`, `k_G = 4`, `α = 0.9`, `β = 0.03`, `ε = 0.01`, `0 ≤ a ≤ 0.44`) along
the wave propagation direction `θ ∈ {0, π, 2π}` (`Manuscript.tex` Fig. 5 & Section 3.4). -/
theorem directionalWaveStrength_lt_five_percent_of_fig5_params
    {a θ : ℝ} (ha0 : 0 ≤ a) (ha_upper : a ≤ 0.44)
    (hθ : θ ∈ ({0, Real.pi, 2 * Real.pi} : Set ℝ)) :
    directionalWaveStrength 0.05 0.9 0.03 10 4 a θ 0.01 < 1 / 20 := by
  have hbound := directionalWaveStrength_axis_le (eps := 0.01) hθ
    (by norm_num : (0 : ℝ) < 0.05)
    (by norm_num : (0 : ℝ) ≤ 0.9)
    (by norm_num : (0 : ℝ) ≤ 0.03)
    (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) ≤ 4) ha0
  have ha_sq : a ^ 2 ≤ (0.44 : ℝ) ^ 2 := by nlinarith
  have hnum : ((0.9 * 10 + 0.03 * 4) * (10 + 4) * a ^ 2 / 0.05) * (0.01 : ℝ) ^ 2 < 1 / 20 := by
    calc
      ((0.9 * 10 + 0.03 * 4) * (10 + 4) * a ^ 2 / 0.05) * (0.01 : ℝ) ^ 2 ≤
          ((0.9 * 10 + 0.03 * 4) * (10 + 4) * (0.44 : ℝ) ^ 2 / 0.05) * (0.01 : ℝ) ^ 2 := by
        gcongr
      _ < 1 / 20 := by norm_num
  linarith

private lemma rpow_one_sub_le_one_sub_mul {u p : ℝ}
    (hu1 : u ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - u) ^ p ≤ 1 - p * u := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (sub_nonneg.mpr hp1)
    (sub_nonneg.mpr hu1) zero_le_one (add_sub_cancel p 1)
  calc
    (1 - u) ^ p = (1 - u) ^ p * (1 : ℝ) ^ (1 - p) := by rw [Real.one_rpow, mul_one]
    _ ≤ p * (1 - u) + (1 - p) * 1 := h
    _ = 1 - p * u := by ring

private lemma directionalWaveStrength_mono_active {r₂ α β kB kG θ eps : ℝ}
    (hr₂ : 0 < r₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hkB : 0 ≤ kB) (hkG : 0 ≤ kG) :
    MonotoneOn (fun a ↦ directionalWaveStrength r₂ α β kB kG a θ eps) (Ici 0) := by
  intro a₁ ha₁ a₂ ha₂ ha₁₂
  rw [mem_Ici] at ha₁ ha₂
  dsimp only
  rw [directionalWaveStrength_def, directionalWaveStrength_def]
  have hk : 0 ≤ kB + kG := by linarith
  have hP₁ : 0 ≤ directionalProbability kB kG a₁ (θ + eps) :=
    directionalProbability_nonneg hk ha₁ (θ + eps)
  have hP₂ : 0 ≤ directionalProbability kB kG a₂ (θ + eps) :=
    directionalProbability_nonneg hk ha₂ (θ + eps)
  have hPle : directionalProbability kB kG a₁ (θ + eps) ≤
      directionalProbability kB kG a₂ (θ + eps) := by
    rw [directionalProbability_def, directionalProbability_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₁₂ hk) (sq_nonneg _)
  have hlam : transmissibilityOfProb r₂ (directionalProbability kB kG a₁ (θ + eps)) ≤
      transmissibilityOfProb r₂ (directionalProbability kB kG a₂ (θ + eps)) :=
    transmissibilityOfProb_mono_prob hr₂ hP₁ hP₂ hPle
  have hlam₁0 : 0 ≤ transmissibilityOfProb r₂ (directionalProbability kB kG a₁ (θ + eps)) :=
    transmissibilityOfProb_nonneg hr₂ hP₁
  have hlam₂0 : 0 ≤ transmissibilityOfProb r₂ (directionalProbability kB kG a₂ (θ + eps)) :=
    transmissibilityOfProb_nonneg hr₂ hP₂
  have hlam₁1 : transmissibilityOfProb r₂ (directionalProbability kB kG a₁ (θ + eps)) ≤ 1 :=
    (transmissibilityOfProb_lt_one hr₂ hP₁).le
  have hlam₂1 : transmissibilityOfProb r₂ (directionalProbability kB kG a₂ (θ + eps)) ≤ 1 :=
    (transmissibilityOfProb_lt_one hr₂ hP₂).le
  calc
    waveStrength (transmissibilityOfProb r₂ (directionalProbability kB kG a₁ (θ + eps)))
        α β kB kG a₁
      ≤ waveStrength (transmissibilityOfProb r₂ (directionalProbability kB kG a₂ (θ + eps)))
          α β kB kG a₁ :=
        waveStrength_mono_transmissibility hα hβ hkB hkG ha₁
          ⟨hlam₁0, hlam₁1⟩ ⟨hlam₂0, hlam₂1⟩ hlam
    _ ≤ waveStrength (transmissibilityOfProb r₂ (directionalProbability kB kG a₂ (θ + eps)))
          α β kB kG a₂ :=
        waveStrength_mono_active hlam₂0 hlam₂1 hα hβ hkB hkG ha₁ ha₂ ha₁₂

private lemma one_lt_directionalWaveStrength_fig5_pi_div_two {a : ℝ} (ha : 1 / 9 ≤ a) :
    1 < directionalWaveStrength 0.05 0.9 0.03 10 4 a (Real.pi / 2) 0 := by
  have hmono := directionalWaveStrength_mono_active (θ := Real.pi / 2) (eps := 0)
    (by norm_num : (0 : ℝ) < 0.05)
    (by norm_num : (0 : ℝ) ≤ 0.9)
    (by norm_num : (0 : ℝ) ≤ 0.03)
    (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) ≤ 4)
  have hat_one_ninth :
      1 < directionalWaveStrength 0.05 0.9 0.03 10 4 (1 / 9) (Real.pi / 2) 0 := by
    rw [directionalWaveStrength_def, add_zero, directionalProbability_pi_div_two,
      waveStrength_eq_two_sub, transmissibilityOfProb_def]
    have hbase : 1 - ((10 + 4 : ℝ) * (1 / 9) / 0.05) / (1 + (10 + 4 : ℝ) * (1 / 9) / 0.05) =
        9 / 289 := by
      norm_num
    have hexp1 : (0.9 : ℝ) * 10 * (1 / 9) = 1 := by norm_num
    have hexp2 : (0.03 : ℝ) * 4 * (1 / 9) = 1 / 75 := by norm_num
    rw [hbase, hexp1, hexp2, Real.rpow_one]
    have hrpow1 : (9 / 289 : ℝ) ^ (1 / 75 : ℝ) ≤ ((1 / 2 : ℝ) ^ (5 : ℝ)) ^ (1 / 75 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hrpow2 : ((1 / 2 : ℝ) ^ (5 : ℝ)) ^ (1 / 75 : ℝ) = (1 / 2 : ℝ) ^ (1 / 15 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hrpow3 : (1 / 2 : ℝ) ^ (1 / 15 : ℝ) ≤ 24 / 25 := by
      have h15 : (1 / 2 : ℝ) ≤ (24 / 25 : ℝ) ^ (15 : ℝ) := by
        rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      calc
        (1 / 2 : ℝ) ^ (1 / 15 : ℝ) ≤ ((24 / 25 : ℝ) ^ (15 : ℝ)) ^ (1 / 15 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h15 (by norm_num)
        _ = 24 / 25 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
    linarith
  have hle : directionalWaveStrength 0.05 0.9 0.03 10 4 (1 / 9) (Real.pi / 2) 0 ≤
      directionalWaveStrength 0.05 0.9 0.03 10 4 a (Real.pi / 2) 0 :=
    hmono (by norm_num) (le_trans (by norm_num) ha) ha
  linarith

/-- Relative `< 5%` (`< 1 / 20`) directed-trigger bound for the Fig. 5 parameter regime
(`r₂ = 0.05`, `k_B = 10`, `k_G = 4`, `α = 0.9`, `β = 0.03`, `ε = 0.01`, `0 < a ≤ 0.44`) comparing
the propagation direction `θ ∈ {0, π, 2π}` against the transverse maximum at `θ = π / 2`
(`Manuscript.tex` Fig. 5 & Section 3.4). -/
theorem directionalWaveStrength_ratio_lt_five_percent_of_fig5_params
    {a θ : ℝ} (ha0 : 0 < a) (ha_upper : a ≤ 0.44)
    (hθ : θ ∈ ({0, Real.pi, 2 * Real.pi} : Set ℝ)) :
    directionalWaveStrength 0.05 0.9 0.03 10 4 a θ 0.01 <
      (1 / 20) * directionalWaveStrength 0.05 0.9 0.03 10 4 a (Real.pi / 2) 0 := by
  rcases le_or_gt a (1 / 9) with ha_le | ha_gt
  · have hlhs_axis := directionalWaveStrength_axis_le (eps := 0.01) hθ
      (by norm_num : (0 : ℝ) < 0.05)
      (by norm_num : (0 : ℝ) ≤ 0.9)
      (by norm_num : (0 : ℝ) ≤ 0.03)
      (by norm_num : (0 : ℝ) ≤ 10)
      (by norm_num : (0 : ℝ) ≤ 4) ha0.le
    have hlhs : directionalWaveStrength 0.05 0.9 0.03 10 4 a θ 0.01 ≤
        (9.12 * 14 * a ^ 2) / 500 := by
      have hEq : ((0.9 * 10 + 0.03 * 4) * (10 + 4) * a ^ 2 / 0.05) * (0.01 : ℝ) ^ 2 =
          (9.12 * 14 * a ^ 2) / 500 := by
        ring
      linarith
    let P : ℝ := (10 + 4) * a
    let lam : ℝ := transmissibilityOfProb 0.05 P
    have hP0 : 0 ≤ P := by positivity
    have hlam_lt : lam < 1 := transmissibilityOfProb_lt_one (by norm_num) hP0
    have hlam_ge : 0 ≤ lam := transmissibilityOfProb_nonneg (by norm_num) hP0
    have hB : (1 - lam) ^ (0.9 * 10 * a) ≤ 1 - (0.9 * 10 * a) * lam :=
      rpow_one_sub_le_one_sub_mul hlam_lt.le (by positivity) (by linarith)
    have hG : (1 - lam) ^ (0.03 * 4 * a) ≤ 1 - (0.03 * 4 * a) * lam :=
      rpow_one_sub_le_one_sub_mul hlam_lt.le (by positivity) (by linarith)
    have hsum : (1 - lam) ^ (0.9 * 10 * a) + (1 - lam) ^ (0.03 * 4 * a) ≤
        2 - 9.12 * a * lam := by
      calc
        (1 - lam) ^ (0.9 * 10 * a) + (1 - lam) ^ (0.03 * 4 * a)
          ≤ (1 - (0.9 * 10 * a) * lam) + (1 - (0.03 * 4 * a) * lam) := add_le_add hB hG
        _ = 2 - 9.12 * a * lam := by ring
    have hrhs_ge : (1 / 20) * (9.12 * a * lam) ≤
        (1 / 20) * directionalWaveStrength 0.05 0.9 0.03 10 4 a (Real.pi / 2) 0 := by
      rw [directionalWaveStrength_def, add_zero, directionalProbability_pi_div_two,
        waveStrength_eq_two_sub]
      change (1 / 20) * (9.12 * a * lam) ≤
        (1 / 20) * (2 - ((1 - lam) ^ (0.9 * 10 * a) + (1 - lam) ^ (0.03 * 4 * a)))
      linarith
    have hlam_eq : lam = (280 * a) / (1 + 280 * a) := by
      dsimp only [lam, P]
      rw [transmissibilityOfProb_eq_div (by norm_num) (by linarith)]
      have hden : 0.05 + (10 + 4) * a ≠ 0 := by linarith
      have hden2 : 1 + 280 * a ≠ 0 := by linarith
      field_simp [hden, hden2]
      ring
    have hrhs_rat : (1 / 20) * (9.12 * a * lam) = (9.12 * 14 * a ^ 2) / (1 + 280 * a) := by
      rw [hlam_eq]
      have hden2 : 1 + 280 * a ≠ 0 := by linarith
      field_simp [hden2]
      ring
    have hfrac : (9.12 * 14 * a ^ 2) / 500 < (9.12 * 14 * a ^ 2) / (1 + 280 * a) :=
      div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
    linarith
  · have hlhs : directionalWaveStrength 0.05 0.9 0.03 10 4 a θ 0.01 < 1 / 20 :=
      directionalWaveStrength_lt_five_percent_of_fig5_params ha0.le ha_upper hθ
    have hrhs : 1 < directionalWaveStrength 0.05 0.9 0.03 10 4 a (Real.pi / 2) 0 :=
      one_lt_directionalWaveStrength_fig5_pi_div_two ha_gt.le
    linarith

end DirectionalWaveStrengthBounds

end Papers.arxiv_2401_14145
