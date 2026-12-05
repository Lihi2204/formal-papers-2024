module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyue Zheng, Mingyao Cui, Zidong Wu,
   Linglong Dai, "Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split",
   arXiv:2406.07989 (v1), https://arxiv.org/abs/2406.07989. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07989.Defs
public import Papers.arxiv_2406_07989.BeamSplit
public import Papers.arxiv_2406_07989.FresnelTaylor
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wideband Channel Model, Exhaustive Beam Training, and Asymptotic Fresnel Limits

This module completes the formalization of `rainbow.tex`
(`arXiv:2406.07989v1`) under standard Lean axioms, covering the multi-path Saleh–Valenzuela
channel model, polar-domain exhaustive beam training optimality, distance-independent versus
distance-dependent multi-frequency focusing properties, fixed time-delay switch quantization,
the Riemann-sum convergence of the distance-ring array gain to the Euler–Fresnel integral
modulus, existence of the 3 dB Fresnel root, and fourth-order multiplicative separability of
the two-dimensional array gain.

## Main declarations

* `Papers.arxiv_2406_07989.receivedSignal`, `Papers.arxiv_2406_07989.multipathChannel`,
  `Papers.arxiv_2406_07989.multipathChannel_one_eq_losChannel`:
  baseband received signal model, multi-path Saleh–Valenzuela channel vector, and single-path
  specialization to the line-of-sight channel `losChannel`.
* `Papers.arxiv_2406_07989.fresnelLoSChannel`, `Papers.arxiv_2406_07989.exhaustiveObjective`,
  `Papers.arxiv_2406_07989.exhaustiveObjective_noiseless_le`,
  `Papers.arxiv_2406_07989.exhaustiveObjective_noiseless_fresnelLoS_max`:
  Fresnel-approximated LoS channel and global optimality of matched polar-codebook alignment in
  noiseless exhaustive beam training.
* `Papers.arxiv_2406_07989.tdpsFocusAngle_zero_int`,
  `Papers.arxiv_2406_07989.tdpsFocusRing_zero_int`,
  `Papers.arxiv_2406_07989.tdpsFocusRing_distance_independent`,
  `Papers.arxiv_2406_07989.multi_freq_same_angle_distinct_ring`:
  unwrapped focusing formulas, distance-independent focusing when `α_p' = 0` and `q = 0`, and
  separation of focused distance rings across distinct frequencies sharing a physical angle.
* `Papers.arxiv_2406_07989.abs_tdpsFocusAngle_sub`,
  `Papers.arxiv_2406_07989.wrap_int_le_of_tdpsFocusAngle_le_one`,
  `Papers.arxiv_2406_07989.designStartInt_le_pM`,
  `Papers.arxiv_2406_07989.linearized_strip_distance_gap`,
  `Papers.arxiv_2406_07989.exact_strip_distance_gap`,
  `Papers.arxiv_2406_07989.distanceThreeDBWidth_antitone`,
  `Papers.arxiv_2406_07989.fixedTDSwitchBits_card_le`:
  strip angular differences, wrap-integer bounds, linearized and exact inter-strip distance gaps,
  monotonicity of the distance-domain 3 dB beamwidth, and `⌈log₂ K⌉` switch bit sufficiency.
* `Papers.arxiv_2406_07989.abs_arrayGain_zero_left_sub_fresnelGain_le`,
  `Papers.arxiv_2406_07989.tendsto_arrayGain_zero_left_fresnelGain`,
  `Papers.arxiv_2406_07989.continuous_fresnelGain`,
  `Papers.arxiv_2406_07989.tendsto_fresnelGain_atTop`,
  `Papers.arxiv_2406_07989.exists_pos_fresnelGain_eq_inv_sqrt_two`,
  `Papers.arxiv_2406_07989.arrayGain_sub_mul_axes_isBigO`:
  quantitative `O(1 / N_t)` Riemann-sum convergence of `G(0, ·)` to `F(β)`, continuity and decay
  of `F(β)`, existence of a positive 3 dB root `F(β) = 1 / √2`, and `O(‖(x, y)‖⁴)` multiplicative
  separability `G(x, y) - G(x, 0) G(0, y) = O(‖(x, y)‖⁴)`.

## Source correspondence

* `rainbow.tex` (`arXiv:2406.07989v1`):
  - Section II-A (`rainbow.tex:178, 182–188`): `\eqref{eq-signal}`, `\eqref{eq_channel}`,
    `\eqref{eq_los}`.
  - Section II-B (`rainbow.tex:220–231`): polar-domain exhaustive beam training objective.
  - Section II-C & Section III-A (`rainbow.tex:298–309, 383–385, 425–488`): `\eqref{eq_l1}`,
    `\eqref{eq_l2}`, Remark 2, and distance-dependent versus distance-independent beam split.
  - Section III-B2 & Section III-C (`rainbow.tex:535, 557, 618–645, 773–778`): `\eqref{eq:dif}`,
    wrap-index ordering, `\eqref{eq:delta_theta}`–`\eqref{eq:delta_alpha}`, `\eqref{eq_num}`, and
    fixed-TD switch bit count.
  - Appendices B & C (`rainbow.tex:1100–1136`): `\eqref{gain_alpha}`, 3 dB Fresnel threshold, and
    `\eqref{eq_g2}`.

## Formalization Notes

* In `\eqref{gain_alpha}` (`rainbow.tex:1100–1111`), `G(0, k(α - αbar))` is written with exact
  equality to `F(β)` and with an extra `/ 2` inside the square root defining `β`; for finite odd
  `N_t = 2N + 1`, `G(0, 2 π β² / (N_t² d²))` is a midpoint Riemann sum approximating `F(β)` up to
  `2 π β² / N_t` (`abs_arrayGain_zero_left_sub_fresnelGain_le`) and converging to `F(β)` as
  `N → ∞` (`tendsto_arrayGain_zero_left_fresnelGain`).
-/

public section

noncomputable section

open Complex Real Finset Filter
open scoped Topology

namespace Papers.arxiv_2406_07989

/-! ### Received Signal and Multi-Path Saleh–Valenzuela Channel -/

/-- Downlink received baseband scalar signal from transmit power `Pt`, channel vector `h`,
beamforming vector `w`, transmitted symbol `s`, and additive noise `n`. -/
def receivedSignal {N : ℕ} (Pt : ℝ) (h w : EuclideanSpace ℂ (Fin (2 * N + 1))) (s n : ℂ) : ℂ :=
  ((Real.sqrt Pt : ℝ) : ℂ) * inner ℂ h w * s + n

/-- Definitional equality for `receivedSignal`. -/
theorem receivedSignal_def {N : ℕ} (Pt : ℝ) (h w : EuclideanSpace ℂ (Fin (2 * N + 1)))
    (s n : ℂ) :
    receivedSignal Pt h w s n = ((Real.sqrt Pt : ℝ) : ℂ) * inner ℂ h w * s + n := by rfl

/-- Multi-path Saleh–Valenzuela near-field wideband channel vector over `L` propagation paths. -/
def multipathChannel (N L : ℕ) (d k f : ℝ) (β τ r θ : Fin L → ℝ) :
    EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  ((Real.sqrt ((antennaCount N : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
    ∑ l : Fin L,
      (((β l : ℝ) : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * f * τ l : ℝ) : ℂ))) •
        sphericalArrayResponse N d k (r l) (θ l)

/-- Definitional equality for `multipathChannel`. -/
theorem multipathChannel_def (N L : ℕ) (d k f : ℝ) (β τ r θ : Fin L → ℝ) :
    multipathChannel N L d k f β τ r θ =
      ((Real.sqrt ((antennaCount N : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        ∑ l : Fin L,
          (((β l : ℝ) : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * f * τ l : ℝ) : ℂ))) •
            sphericalArrayResponse N d k (r l) (θ l) := by rfl

/-- For a single propagation path `L = 1` with path gain `pathGain c f r₀` and propagation delay
`τ = r₀ / c`, `multipathChannel` reduces to `losChannel`. -/
theorem multipathChannel_one_eq_losChannel (N : ℕ) {c : ℝ} (hc : c ≠ 0) (f d r₀ θ₀ : ℝ) :
    multipathChannel N 1 d (wavenumber c f) f
        (fun _ ↦ pathGain c f r₀) (fun _ ↦ r₀ / c) (fun _ ↦ r₀) (fun _ ↦ θ₀) =
      losChannel N c f d r₀ θ₀ := by
  rw [multipathChannel_def, losChannel_def, Fin.sum_univ_one, Nat.cast_one, div_one, smul_smul]
  congr 1
  have hphase : 2 * Real.pi * f * (r₀ / c) = wavenumber c f * r₀ := by
    rw [wavenumber_def]
    field_simp [hc]
  rw [hphase]
  push_cast
  ring

/-! ### Polar Codebook and Exhaustive Beam Training Optimality -/

/-- Fresnel-approximated near-field line-of-sight channel vector at carrier/subcarrier frequency
`f`, distance `r`, angle `θ`, and distance-ring parameter `α`. -/
def fresnelLoSChannel (N : ℕ) (c f d r θ α : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  (((Real.sqrt (antennaCount N : ℝ) * pathGain c f r : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((wavenumber c f * r : ℝ) : ℂ))) •
      fresnelArrayResponse N d (wavenumber c f) θ α

/-- Definitional equality for `fresnelLoSChannel`. -/
theorem fresnelLoSChannel_def (N : ℕ) (c f d r θ α : ℝ) :
    fresnelLoSChannel N c f d r θ α =
      (((Real.sqrt (antennaCount N : ℝ) * pathGain c f r : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((wavenumber c f * r : ℝ) : ℂ))) •
          fresnelArrayResponse N d (wavenumber c f) θ α := by rfl

/-- Euclidean norm of `fresnelLoSChannel` in terms of `|pathGain c f r|`. -/
theorem norm_fresnelLoSChannel (N : ℕ) (c f d r θ α : ℝ) :
    ‖fresnelLoSChannel N c f d r θ α‖ =
      Real.sqrt (antennaCount N : ℝ) * |pathGain c f r| := by
  rw [fresnelLoSChannel_def, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show -Complex.I * ((wavenumber c f * r : ℝ) : ℂ) =
      ((-(wavenumber c f * r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_fresnelArrayResponse, mul_one,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Euclidean norm of `fresnelLoSChannel` when `0 ≤ pathGain c f r`. -/
theorem norm_fresnelLoSChannel_of_nonneg (N : ℕ) {c f d r θ α : ℝ}
    (hβ : 0 ≤ pathGain c f r) :
    ‖fresnelLoSChannel N c f d r θ α‖ =
      Real.sqrt (antennaCount N : ℝ) * pathGain c f r := by
  rw [norm_fresnelLoSChannel, abs_of_nonneg hβ]

/-- Multi-subcarrier received-power objective of exhaustive polar-codebook beam training at
candidate location `(θ, α)` with unit pilot symbol `s = 1`. -/
def exhaustiveObjective (N M : ℕ) (d Pt : ℝ)
    (h : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) (k : Fin M → ℝ) (noise : Fin M → ℂ)
    (θ α : ℝ) : ℝ :=
  ∑ m : Fin M,
    ‖receivedSignal Pt (h m) (fresnelArrayResponse N d (k m) θ α) 1 (noise m)‖ ^ 2

/-- Definitional equality for `exhaustiveObjective`. -/
theorem exhaustiveObjective_def (N M : ℕ) (d Pt : ℝ)
    (h : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) (k : Fin M → ℝ) (noise : Fin M → ℂ)
    (θ α : ℝ) :
    exhaustiveObjective N M d Pt h k noise θ α =
      ∑ m : Fin M,
        ‖receivedSignal Pt (h m) (fresnelArrayResponse N d (k m) θ α) 1 (noise m)‖ ^ 2 := by
  rfl

/-- Cauchy–Schwarz upper bound for the noiseless polar-codebook exhaustive beam training
objective across all `M` subcarriers. -/
theorem exhaustiveObjective_noiseless_le {N M : ℕ} {d Pt : ℝ} (hPt : 0 ≤ Pt)
    (h : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) (k : Fin M → ℝ) (θ α : ℝ) :
    exhaustiveObjective N M d Pt h k 0 θ α ≤ ∑ m : Fin M, Pt * ‖h m‖ ^ 2 := by
  rw [exhaustiveObjective_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Pi.zero_apply, receivedSignal_def, mul_one, add_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg Pt), mul_pow, Real.sq_sqrt hPt]
  refine mul_le_mul_of_nonneg_left ?_ hPt
  have hcs : ‖inner ℂ (h m) (fresnelArrayResponse N d (k m) θ α)‖ ≤ ‖h m‖ := by
    calc ‖inner ℂ (h m) (fresnelArrayResponse N d (k m) θ α)‖
        ≤ ‖h m‖ * ‖fresnelArrayResponse N d (k m) θ α‖ := norm_inner_le_norm _ _
      _ = ‖h m‖ := by rw [norm_fresnelArrayResponse, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Under the noiseless Fresnel line-of-sight channel model at true location `(θ₀, α₀)`,
exhaustive polar-codebook beam training attains its global maximum at `(θ₀, α₀)` with explicit
maximum received power `∑ m, Pt * N_t * β_m²`. -/
theorem exhaustiveObjective_noiseless_fresnelLoS_max {N M : ℕ} {c d Pt r θ₀ α₀ : ℝ}
    (hPt : 0 ≤ Pt) (f : Fin M → ℝ) (θ α : ℝ) :
    let h : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1)) :=
      fun m ↦ fresnelLoSChannel N c (f m) d r θ₀ α₀
    let k : Fin M → ℝ := fun m ↦ wavenumber c (f m)
    exhaustiveObjective N M d Pt h k 0 θ α ≤ exhaustiveObjective N M d Pt h k 0 θ₀ α₀ ∧
      exhaustiveObjective N M d Pt h k 0 θ₀ α₀ =
        ∑ m : Fin M, Pt * (antennaCount N : ℝ) * pathGain c (f m) r ^ 2 := by
  intro h k
  have hmax_val : exhaustiveObjective N M d Pt h k 0 θ₀ α₀ =
      ∑ m : Fin M, Pt * (antennaCount N : ℝ) * pathGain c (f m) r ^ 2 := by
    rw [exhaustiveObjective_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [h, k]
    set b := fresnelArrayResponse N d (wavenumber c (f m)) θ₀ α₀
    set z : ℂ := ((Real.sqrt (antennaCount N : ℝ) * pathGain c (f m) r : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((wavenumber c (f m) * r : ℝ) : ℂ))
    have hb_norm : ‖b‖ = 1 := norm_fresnelArrayResponse N d (wavenumber c (f m)) θ₀ α₀
    have hbb : ‖inner ℂ b b‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hb_norm]
      simp
    have hz_norm : ‖z‖ = Real.sqrt (antennaCount N : ℝ) * |pathGain c (f m) r| := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -Complex.I * ((wavenumber c (f m) * r : ℝ) : ℂ) =
          ((-(wavenumber c (f m) * r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Pi.zero_apply, receivedSignal_def, fresnelLoSChannel_def]
    change ‖((Real.sqrt Pt : ℝ) : ℂ) * inner ℂ (z • b) b * 1 + 0‖ ^ 2 =
      Pt * (antennaCount N : ℝ) * pathGain c (f m) r ^ 2
    rw [mul_one, add_zero, inner_smul_left, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg Pt), Complex.norm_conj, hz_norm, hbb,
      mul_one, mul_pow, mul_pow, Real.sq_sqrt hPt,
      Real.sq_sqrt (antennaCount_cast_pos N).le, sq_abs, mul_assoc]
  refine ⟨?_, hmax_val⟩
  rw [hmax_val]
  refine (exhaustiveObjective_noiseless_le hPt h k θ α).trans_eq ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [h]
  rw [norm_fresnelLoSChannel, mul_pow, Real.sq_sqrt (antennaCount_cast_pos N).le, sq_abs,
    mul_assoc]

/-! ### Unwrapped Focusing, Distance Independence, and Multi-Frequency Separation -/

/-- Unwrapped angular focusing equation at wrap index `p = 0`. -/
@[simp, grind =] theorem tdpsFocusAngle_zero_int (fc f θt θp : ℝ) :
    tdpsFocusAngle fc f θt θp 0 = θt + (fc / f) * θp := by
  rw [tdpsFocusAngle_def, Int.cast_zero, mul_zero, add_zero]

/-- Unwrapped distance-ring focusing equation at wrap index `q = 0`. -/
@[simp, grind =] theorem tdpsFocusRing_zero_int (fc f d αt αp : ℝ) :
    tdpsFocusRing fc f d αt αp 0 = αt + (fc / f) * αp := by
  rw [tdpsFocusRing_def, Int.cast_zero, mul_zero, zero_div, add_zero]

/-- Distance-independent focusing: when `αp = 0` and `q = 0`, all frequencies focus on the same
distance ring `αt`. -/
theorem tdpsFocusRing_distance_independent (fc f d αt : ℝ) :
    tdpsFocusRing fc f d αt 0 0 = αt := by
  rw [tdpsFocusRing_zero_int, mul_zero, add_zero]

/-- Under distance-dependent beam split (`αp + 2 q / d ≠ 0`), two distinct positive frequencies
that focus on the same spatial direction necessarily focus on distinct distance rings and (when
`θp + 2 p₁ ≠ 0`) arise from distinct angular wrap indices `p₁ ≠ p₂`. -/
theorem multi_freq_same_angle_distinct_ring {fc f₁ f₂ d θt θp αt αp : ℝ} {p₁ p₂ q : ℤ}
    (hfc : 0 < fc) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hne : f₁ ≠ f₂)
    (hangle : tdpsFocusAngle fc f₁ θt θp p₁ = tdpsFocusAngle fc f₂ θt θp p₂)
    (hα : αp + 2 * (q : ℝ) / d ≠ 0) :
    tdpsFocusRing fc f₁ d αt αp q ≠ tdpsFocusRing fc f₂ d αt αp q ∧
      (θp + 2 * (p₁ : ℝ) ≠ 0 → p₁ ≠ p₂) := by
  have hfreq_ratio_ne : fc / f₁ ≠ fc / f₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (div_lt_div_of_pos_left hfc hf₁ hlt).ne'
    · exact (div_lt_div_of_pos_left hfc hf₂ hgt).ne
  refine ⟨?_, ?_⟩
  · intro hring
    rw [tdpsFocusRing_def, tdpsFocusRing_def] at hring
    have hmul : (fc / f₁) * (αp + 2 * (q : ℝ) / d) = (fc / f₂) * (αp + 2 * (q : ℝ) / d) := by
      linarith
    exact hfreq_ratio_ne (mul_right_cancel₀ hα hmul)
  · intro hθ₁ hp_eq
    rw [hp_eq] at hangle hθ₁
    rw [tdpsFocusAngle_def, tdpsFocusAngle_def] at hangle
    have hmul : (fc / f₁) * (θp + 2 * (p₂ : ℝ)) = (fc / f₂) * (θp + 2 * (p₂ : ℝ)) := by
      linarith
    exact hfreq_ratio_ne (mul_right_cancel₀ hθ₁ hmul)

/-! ### Strip Angular Differences, Wrap Bounds, Distance Gaps, and Switch Quantization -/

/-- Magnitude of the focused-angle difference between two frequencies sharing wrap index `p`. -/
theorem abs_tdpsFocusAngle_sub {fc f₁ f₂ θt θp : ℝ} (p : ℤ) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    |tdpsFocusAngle fc f₂ θt θp p - tdpsFocusAngle fc f₁ θt θp p| =
      |fc * (θp + 2 * (p : ℝ)) * (1 / f₂ - 1 / f₁)| := by
  congr 1
  rw [tdpsFocusAngle_def, tdpsFocusAngle_def]
  field_simp [hf₁, hf₂]
  ring

/-- Monotonicity of the active angular wrap index: under `designAngleTD`, any frequency
`0 < f ≤ fM` whose focused angle satisfies `tdpsFocusAngle ≤ 1` has wrap index `p ≤ pM`. -/
theorem wrap_int_le_of_tdpsFocusAngle_le_one {fc f fM θp : ℝ} {p pM : ℤ}
    (hfc : 0 < fc) (hf : 0 < f) (hfM : f ≤ fM) (hθM : 0 ≤ θp + 2 * (pM : ℝ))
    (hle : tdpsFocusAngle fc f (designAngleTD fc fM θp pM) θp p ≤ 1) :
    p ≤ pM := by
  rw [tdpsFocusAngle_def, designAngleTD_def] at hle
  have h1 : (fc / f) * (θp + 2 * (p : ℝ)) ≤ (fc / fM) * (θp + 2 * (pM : ℝ)) := by linarith
  have hdiv : fc / fM ≤ fc / f := div_le_div_of_nonneg_left hfc.le hf hfM
  have h2 : (fc / fM) * (θp + 2 * (pM : ℝ)) ≤ (fc / f) * (θp + 2 * (pM : ℝ)) :=
    mul_le_mul_of_nonneg_right hdiv hθM
  have hcf_pos : 0 < fc / f := div_pos hfc hf
  have h3 : θp + 2 * (p : ℝ) ≤ θp + 2 * (pM : ℝ) :=
    le_of_mul_le_mul_left (h1.trans h2) hcf_pos
  have hp_cast : (p : ℝ) ≤ (pM : ℝ) := by linarith
  exact Int.cast_le.mp hp_cast

/-- The rounded starting wrap index `designStartInt` at `fL` never exceeds `pM` when
`0 < fL ≤ fM` and `0 ≤ θp + 2 * pM`. -/
theorem designStartInt_le_pM {fc fL fM θp : ℝ} {pM : ℤ}
    (hfc : 0 < fc) (hfL : 0 < fL) (hfM : fL ≤ fM) (hθM : 0 ≤ θp + 2 * (pM : ℝ)) :
    designStartInt fc fL (designAngleTD fc fM θp pM) θp ≤ pM := by
  have hfM_pos : 0 < fM := lt_of_lt_of_le hfL hfM
  set x : ℝ := (-designAngleTD fc fM θp pM * (fL / fc) - θp) / 2
  have hx_eq : x = (pM : ℝ) - fL / (2 * fc) -
      (1 - fL / fM) * (θp + 2 * (pM : ℝ)) / 2 := by
    dsimp only [x]
    rw [designAngleTD_def]
    field_simp [hfc.ne', hfM_pos.ne']
    ring
  have hterm1 : 0 < fL / (2 * fc) := div_pos hfL (mul_pos two_pos hfc)
  have hterm2 : 0 ≤ (1 - fL / fM) * (θp + 2 * (pM : ℝ)) / 2 := by
    have h1 : 0 ≤ 1 - fL / fM := sub_nonneg.mpr ((div_le_one hfM_pos).mpr hfM)
    exact div_nonneg (mul_nonneg h1 hθM) two_pos.le
  have hx_le : x ≤ (pM : ℝ) := by
    rw [hx_eq]
    linarith
  rw [designStartInt_def]
  change round x ≤ pM
  have hround_sub : (round x : ℝ) - x ≤ 1 / 2 := by
    have h := (abs_le.mp (abs_sub_round x)).1
    linarith
  have hlt : (round x : ℝ) < ((pM + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlt_int : round x < pM + 1 := Int.cast_lt.mp hlt
  omega

/-- Under the linearized frequency slope formulas, an angular full-period jump of `2` across
frequency difference `Δf` induces the distance-ring gap `stripDistanceGap αp d θp q p`. -/
theorem linearized_strip_distance_gap {fc Δf αp d θp : ℝ} {q p : ℤ}
    (hfc : fc ≠ 0) (hθ : θp + 2 * (p : ℝ) ≠ 0)
    (hΔ : ((θp + 2 * (p : ℝ)) / fc) * Δf = 2) :
    ((αp + 2 * (q : ℝ) / d) / fc) * Δf = stripDistanceGap αp d θp q p := by
  set a : ℝ := αp + 2 * (q : ℝ) / d
  set b : ℝ := θp + 2 * (p : ℝ)
  have hbΔ : b * Δf = 2 * fc := by
    have hΔ' : (b / fc) * Δf = 2 := hΔ
    field_simp [hfc] at hΔ'
    linarith
  rw [stripDistanceGap_def]
  change (a / fc) * Δf = 2 * a / b
  field_simp [hfc, hθ]
  linear_combination a * hbΔ

/-- Exact nonlinear counterpart of `linearized_strip_distance_gap`: without any Taylor
approximation, whenever `tdpsFocusAngle` jumps by `2` between `f₁` and `f₂` at wrap index `p`,
`tdpsFocusRing` jumps by `stripDistanceGap αp d θp q p`. -/
theorem exact_strip_distance_gap {fc f₁ f₂ d θt θp αt αp : ℝ} {q p : ℤ}
    (hθ : θp + 2 * (p : ℝ) ≠ 0)
    (hΔ : tdpsFocusAngle fc f₁ θt θp p - tdpsFocusAngle fc f₂ θt θp p = 2) :
    tdpsFocusRing fc f₁ d αt αp q - tdpsFocusRing fc f₂ d αt αp q =
      stripDistanceGap αp d θp q p := by
  rw [tdpsFocusAngle_def, tdpsFocusAngle_def] at hΔ
  have hratio : fc / f₁ - fc / f₂ = 2 / (θp + 2 * (p : ℝ)) := by
    have hmul : (fc / f₁ - fc / f₂) * (θp + 2 * (p : ℝ)) = 2 := by linarith
    exact eq_div_of_mul_eq hθ hmul
  rw [tdpsFocusRing_def, tdpsFocusRing_def, stripDistanceGap_def]
  calc αt + fc / f₁ * (αp + 2 * (q : ℝ) / d) - (αt + fc / f₂ * (αp + 2 * (q : ℝ) / d))
      = (fc / f₁ - fc / f₂) * (αp + 2 * (q : ℝ) / d) := by ring
    _ = (2 / (θp + 2 * (p : ℝ))) * (αp + 2 * (q : ℝ) / d) := by rw [hratio]
    _ = 2 * (αp + 2 * (q : ℝ) / d) / (θp + 2 * (p : ℝ)) := by ring

/-- The distance-domain 3 dB beamwidth `distanceThreeDBWidth N β fc c f` is antitone in positive
frequency `f`. -/
theorem distanceThreeDBWidth_antitone (N : ℕ) (β fc : ℝ) {c f₁ f₂ : ℝ}
    (hc : 0 < c) (hf₁ : 0 < f₁) (hle : f₁ ≤ f₂) :
    distanceThreeDBWidth N β fc c f₂ ≤ distanceThreeDBWidth N β fc c f₁ := by
  rw [distanceThreeDBWidth_def, distanceThreeDBWidth_def]
  have hNt2 : (0 : ℝ) < (antennaCount N : ℝ) ^ 2 := sq_pos_of_pos (antennaCount_cast_pos N)
  have hden1 : 0 < (antennaCount N : ℝ) ^ 2 * c * f₁ := mul_pos (mul_pos hNt2 hc) hf₁
  have hden_le : (antennaCount N : ℝ) ^ 2 * c * f₁ ≤ (antennaCount N : ℝ) ^ 2 * c * f₂ :=
    mul_le_mul_of_nonneg_left hle (mul_pos hNt2 hc).le
  exact div_le_div_of_nonneg_left (by positivity) hden1 hden_le

/-- Quantization cardinality bound `K ≤ 2 ^ Nat.clog 2 K` showing that `Nat.clog 2 K` binary
switch-control bits suffice to index `K` fixed time-delay lines. -/
theorem fixedTDSwitchBits_card_le (K : ℕ) : K ≤ 2 ^ Nat.clog 2 K :=
  Nat.le_pow_clog (by decide : 1 < 2) K

/-- Canonical switch-control index embedding `Fin K → Fin (2 ^ Nat.clog 2 K)` for `K` fixed
time-delay units. -/
def fixedTDSwitchIndex (K : ℕ) : Fin K → Fin (2 ^ Nat.clog 2 K) :=
  Fin.castLE (fixedTDSwitchBits_card_le K)

/-- Coordinate evaluation of `fixedTDSwitchIndex`. -/
@[simp, grind =] theorem fixedTDSwitchIndex_val (K : ℕ) (i : Fin K) :
    (fixedTDSwitchIndex K i : ℕ) = (i : ℕ) := by rfl

/-- Injectivity of `fixedTDSwitchIndex`, confirming collision-free `⌈log₂ K⌉`-bit addressing of
the `K` fixed time-delay units. -/
theorem fixedTDSwitchIndex_injective (K : ℕ) :
    Function.Injective (fixedTDSwitchIndex K) := by
  intro i j hij
  exact Fin.ext (by simpa only [fixedTDSwitchIndex_val] using congrArg Fin.val hij)

/-! ### Riemann-Sum Fresnel Limit, 3 dB Root, and Multiplicative Separability -/

private lemma abs_midpoint_riemann_sub_integral_le (N : ℕ) (φ : ℝ → ℝ) {K : ℝ}
    (hφ_cont : Continuous φ) (hφ_even : ∀ u, φ (-u) = φ u) (hK : 0 ≤ K)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ K * |u ^ 2 - v ^ 2|) :
    |(1 / (antennaCount N : ℝ)) *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (2 * (n : ℝ) / (antennaCount N : ℝ))) -
        ∫ u in (0 : ℝ)..1, φ u| ≤
      2 * K / (antennaCount N : ℝ) := by
  set Nt : ℝ := (antennaCount N : ℝ)
  have hNt : 0 < Nt := antennaCount_cast_pos N
  have hNt_def : Nt = 2 * (N : ℝ) + 1 := by
    dsimp only [Nt]; rw [antennaCount_def]; push_cast; ring
  let b : ℕ → ℝ := fun k ↦ (2 * ((k : ℝ) - (N : ℝ)) - 1) / Nt
  let m : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) - (N : ℝ)) / Nt
  have hb0 : b 0 = -1 := by
    dsimp only [b]; rw [Nat.cast_zero, hNt_def]; field_simp [hNt.ne']; ring
  have hb_end : b (2 * N + 1) = 1 := by
    dsimp only [b]; push_cast; rw [hNt_def]; field_simp [hNt.ne']; ring
  have hint_symm : (∫ u in (-1 : ℝ)..1, φ u) = 2 * ∫ u in (0 : ℝ)..1, φ u := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
      (hφ_cont.intervalIntegrable (-1) 0) (hφ_cont.intervalIntegrable 0 1)
    have hneg : (∫ u in (-1 : ℝ)..0, φ u) = ∫ u in (0 : ℝ)..1, φ u := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) (f := φ)
      simp only [neg_zero, hφ_even] at hc
      exact hc.symm
    rw [← hadj, hneg, two_mul]
  have hpart : (∑ k ∈ Finset.range (2 * N + 1), ∫ u in b k..b (k + 1), φ u) =
      ∫ u in (-1 : ℝ)..1, φ u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hφ_cont.intervalIntegrable (b k) (b (k + 1))), hb0, hb_end]
  have hsum_conv : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (2 * (n : ℝ) / Nt)) =
      ∑ k ∈ Finset.range (2 * N + 1), φ (m k) := by
    rw [← sum_fin_eq_sum_Icc N (fun n : ℤ ↦ φ (2 * (n : ℝ) / Nt)),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ φ (m k)) (2 * N + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [m]
    rw [ulaIndex_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hcell : ∀ k ∈ Finset.range (2 * N + 1),
      |(2 / Nt) * φ (m k) - ∫ u in b k..b (k + 1), φ u| ≤ 4 * K / Nt ^ 2 := by
    intro k hk
    have hk_lt : k < 2 * N + 1 := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk_lt
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hbk_eq : b k = m k - 1 / Nt := by dsimp only [b, m]; ring
    have hbk1_eq : b (k + 1) = m k + 1 / Nt := by
      dsimp only [b, m]; push_cast; ring
    have hlen : b (k + 1) - b k = 2 / Nt := by rw [hbk1_eq, hbk_eq]; ring
    have hble : b k ≤ b (k + 1) := by linarith [div_pos two_pos hNt]
    have hconst_int : (2 / Nt) * φ (m k) = ∫ _u in b k..b (k + 1), φ (m k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hφ_cont.intervalIntegrable (b k) (b (k + 1))), ← Real.norm_eq_abs]
    have hbd : ∀ u ∈ Set.uIoc (b k) (b (k + 1)), ‖φ (m k) - φ u‖ ≤ 2 * K / Nt := by
      intro u hu
      rw [Set.uIoc_of_le hble] at hu
      have hu_lo : m k - 1 / Nt ≤ u := by rw [← hbk_eq]; exact hu.1.le
      have hu_hi : u ≤ m k + 1 / Nt := by rw [← hbk1_eq]; exact hu.2
      have hm_abs : |m k| ≤ 1 := by
        dsimp only [m]
        rw [abs_div, abs_of_pos hNt, div_le_one hNt, hNt_def, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hbk_lo : -1 ≤ b k := by
        dsimp only [b]
        rw [le_div_iff₀ hNt, hNt_def]
        linarith
      have hbk1_hi : b (k + 1) ≤ 1 := by
        dsimp only [b]
        push_cast
        rw [div_le_one hNt, hNt_def]
        linarith
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hbk_lo.trans hu.1.le, hu.2.trans hbk1_hi⟩
      have hdiff_abs : |m k - u| ≤ 1 / Nt := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum_abs : |m k + u| ≤ 2 :=
        (abs_add_le (m k) u).trans (by linarith)
      have hsq_diff : |(m k) ^ 2 - u ^ 2| ≤ 2 / Nt := by
        calc |(m k) ^ 2 - u ^ 2| = |m k - u| * |m k + u| := by
              rw [← abs_mul]; congr 1; ring
          _ ≤ (1 / Nt) * 2 :=
              mul_le_mul hdiff_abs hsum_abs (abs_nonneg _) (one_div_nonneg.mpr hNt.le)
          _ = 2 / Nt := by ring
      rw [Real.norm_eq_abs]
      calc |φ (m k) - φ u| ≤ K * |(m k) ^ 2 - u ^ 2| := hφ_lip (m k) u
        _ ≤ K * (2 / Nt) := mul_le_mul_of_nonneg_left hsq_diff hK
        _ = 2 * K / Nt := by ring
    calc ‖∫ u in b k..b (k + 1), (φ (m k) - φ u)‖
        ≤ (2 * K / Nt) * |b (k + 1) - b k| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = (2 * K / Nt) * (2 / Nt) := by
          rw [hlen, abs_of_pos (div_pos two_pos hNt)]
      _ = 4 * K / Nt ^ 2 := by ring
  have htot : |(2 / Nt) * (∑ k ∈ Finset.range (2 * N + 1), φ (m k)) -
      ∫ u in (-1 : ℝ)..1, φ u| ≤ 4 * K / Nt := by
    rw [Finset.mul_sum, ← hpart, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range (2 * N + 1), ((2 / Nt) * φ (m k) - ∫ u in b k..b (k + 1), φ u)|
        ≤ ∑ k ∈ Finset.range (2 * N + 1),
            |(2 / Nt) * φ (m k) - ∫ u in b k..b (k + 1), φ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (2 * N + 1), (4 * K / Nt ^ 2) := Finset.sum_le_sum hcell
      _ = ((2 * N + 1 : ℕ) : ℝ) * (4 * K / Nt ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = Nt * (4 * K / Nt ^ 2) := by rw [← antennaCount_def]
      _ = 4 * K / Nt := by field_simp [hNt.ne']
  have hrewrite : (1 / Nt) * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (2 * (n : ℝ) / Nt)) -
      (∫ u in (0 : ℝ)..1, φ u) =
      (1 / 2) * ((2 / Nt) * (∑ k ∈ Finset.range (2 * N + 1), φ (m k)) -
        ∫ u in (-1 : ℝ)..1, φ u) := by
    rw [hsum_conv, hint_symm]
    ring
  rw [hrewrite, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |(2 / Nt) * (∑ k ∈ Finset.range (2 * N + 1), φ (m k)) -
        ∫ u in (-1 : ℝ)..1, φ u|
      ≤ (1 / 2) * (4 * K / Nt) := mul_le_mul_of_nonneg_left htot (by norm_num)
    _ = 2 * K / Nt := by ring

/-- Quantitative midpoint Riemann-sum bound between the distance-ring array gain
`G(0, 2 π β² / (N_t² d²))` and the Euler–Fresnel integral modulus `fresnelGain β`. -/
theorem abs_arrayGain_zero_left_sub_fresnelGain_le (N : ℕ) {d : ℝ} (hd : d ≠ 0) (β : ℝ) :
    |arrayGain N d 0 (2 * Real.pi * β ^ 2 / ((antennaCount N : ℝ) ^ 2 * d ^ 2)) -
        fresnelGain β| ≤
      2 * Real.pi * β ^ 2 / (antennaCount N : ℝ) := by
  set Nt : ℝ := (antennaCount N : ℝ)
  have hNt : 0 < Nt := antennaCount_cast_pos N
  set K : ℝ := Real.pi / 2 * β ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let z : ℂ := ((1 / Nt : ℝ) : ℂ) *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (((K * (2 * (n : ℝ) / Nt) ^ 2 : ℝ) : ℂ)))
  let w : ℂ := (fresnelCosRatio β : ℂ) + Complex.I * (fresnelSinRatio β : ℂ)
  have hG_eq : arrayGain N d 0 (2 * Real.pi * β ^ 2 / (Nt ^ 2 * d ^ 2)) = ‖z‖ := by
    rw [arrayGain_def]
    have hconj : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I *
          (((n : ℝ) * d * 0 -
            (n : ℝ) ^ 2 * d ^ 2 * (2 * Real.pi * β ^ 2 / (Nt ^ 2 * d ^ 2)) : ℝ) : ℂ)) =
        starRingEnd ℂ (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (((K * (2 * (n : ℝ) / Nt) ^ 2 : ℝ) : ℂ)))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      dsimp only [K]
      push_cast
      field_simp [hd, hNt.ne']
      ring
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hNt.le)]
    change (1 / Nt) * ‖_‖ = (1 / Nt) * ‖_‖
    rw [hconj, Complex.norm_conj]
  have hw_eq : fresnelGain β = ‖w‖ := by
    dsimp only [w]
    rw [fresnelGain_def, Complex.norm_eq_sqrt_sq_add_sq]
    simp
  have hz_re : z.re = (1 / Nt) *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos (K * (2 * (n : ℝ) / Nt) ^ 2) := by
    dsimp only [z]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = (1 / Nt) *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.sin (K * (2 * (n : ℝ) / Nt) ^ 2) := by
    dsimp only [z]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hw_re : w.re = ∫ u in (0 : ℝ)..1, Real.cos (K * u ^ 2) := by
    dsimp only [w, K]
    rw [← fresnelCosRatio_def]
    simp
  have hw_im : w.im = ∫ u in (0 : ℝ)..1, Real.sin (K * u ^ 2) := by
    dsimp only [w, K]
    rw [← fresnelSinRatio_def]
    simp
  have hre_bd : |z.re - w.re| ≤ 2 * K / Nt := by
    rw [hz_re, hw_re]
    exact abs_midpoint_riemann_sub_integral_le N (fun u : ℝ ↦ Real.cos (K * u ^ 2)) (by fun_prop)
      (fun u ↦ by rw [neg_sq]) hK fun u v ↦ by
        refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg hK]
  have him_bd : |z.im - w.im| ≤ 2 * K / Nt := by
    rw [hz_im, hw_im]
    exact abs_midpoint_riemann_sub_integral_le N (fun u : ℝ ↦ Real.sin (K * u ^ 2)) (by fun_prop)
      (fun u ↦ by rw [neg_sq]) hK fun u v ↦ by
        refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg hK]
  have hnorm_le_l1 : ‖z - w‖ ≤ |z.re - w.re| + |z.im - w.im| := by
    have hsplit : z - w = (((z - w).re : ℝ) : ℂ) + (((z - w).im : ℝ) : ℂ) * Complex.I :=
      (Complex.re_add_im (z - w)).symm
    calc ‖z - w‖ = ‖(((z - w).re : ℝ) : ℂ) + (((z - w).im : ℝ) : ℂ) * Complex.I‖ := by
          rw [← hsplit]
      _ ≤ ‖(((z - w).re : ℝ) : ℂ)‖ + ‖(((z - w).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re - w.re| + |z.im - w.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Complex.sub_re, Complex.sub_im]
  rw [hG_eq, hw_eq]
  calc |‖z‖ - ‖w‖| ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    _ ≤ |z.re - w.re| + |z.im - w.im| := hnorm_le_l1
    _ ≤ 2 * K / Nt + 2 * K / Nt := add_le_add hre_bd him_bd
    _ = 2 * Real.pi * β ^ 2 / Nt := by dsimp only [K]; ring

/-- Large-array limit: as `N → ∞`, the distance-ring array gain
`G(0, 2 π β² / (N_t² d²))` converges to `fresnelGain β`. -/
theorem tendsto_arrayGain_zero_left_fresnelGain {d : ℝ} (hd : d ≠ 0) (β : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        arrayGain N d 0 (2 * Real.pi * β ^ 2 / ((antennaCount N : ℝ) ^ 2 * d ^ 2)))
      Filter.atTop (nhds (fresnelGain β)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hNt_top : Tendsto (fun N : ℕ ↦ (antennaCount N : ℝ)) atTop atTop := by
    have hrew : (fun N : ℕ ↦ (antennaCount N : ℝ)) = fun N : ℕ ↦ 2 * (N : ℝ) + 1 := by
      funext N; rw [antennaCount_def]; push_cast; ring
    rw [hrew]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  have hrhs : Tendsto (fun N : ℕ ↦ 2 * Real.pi * β ^ 2 / (antennaCount N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNt_top
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrhs
  rw [Real.norm_eq_abs]
  exact abs_arrayGain_zero_left_sub_fresnelGain_le N hd β

/-- Continuity of the Euler–Fresnel beam-gain modulus `fresnelGain`. -/
theorem continuous_fresnelGain : Continuous fresnelGain := by
  have hcos : Continuous fresnelCosRatio := by
    have hrew : fresnelCosRatio =
        fun β : ℝ ↦ ∫ u in (0 : ℝ)..1, Real.cos (Real.pi / 2 * β ^ 2 * u ^ 2) :=
      funext fresnelCosRatio_def
    rw [hrew]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β u : ℝ ↦ Real.cos (Real.pi / 2 * β ^ 2 * u ^ 2)) (by fun_prop) 0 1
  have hsin : Continuous fresnelSinRatio := by
    have hrew : fresnelSinRatio =
        fun β : ℝ ↦ ∫ u in (0 : ℝ)..1, Real.sin (Real.pi / 2 * β ^ 2 * u ^ 2) :=
      funext fresnelSinRatio_def
    rw [hrew]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β u : ℝ ↦ Real.sin (Real.pi / 2 * β ^ 2 * u ^ 2)) (by fun_prop) 0 1
  have hfg : fresnelGain =
      fun β : ℝ ↦ Real.sqrt (fresnelCosRatio β ^ 2 + fresnelSinRatio β ^ 2) :=
    funext fresnelGain_def
  rw [hfg]
  exact Real.continuous_sqrt.comp ((hcos.pow 2).add (hsin.pow 2))

/-- Decay at infinity `fresnelGain β → 0` as `β → ∞`. -/
theorem tendsto_fresnelGain_atTop : Filter.Tendsto fresnelGain Filter.atTop (nhds 0) := by
  have hnum : Tendsto (fun β : ℝ ↦ ‖(Real.fresnelC β : ℂ) + Complex.I * (Real.fresnelS β : ℂ)‖)
      atTop (𝓝 ‖((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)‖) := by
    have hC : Tendsto (fun β : ℝ ↦ (Real.fresnelC β : ℂ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_fresnelC_atTop
    have hS : Tendsto (fun β : ℝ ↦ (Real.fresnelS β : ℂ)) atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_fresnelS_atTop
    exact (hC.add (tendsto_const_nhds.mul hS)).norm
  have hquot : Tendsto
      (fun β : ℝ ↦ ‖(Real.fresnelC β : ℂ) + Complex.I * (Real.fresnelS β : ℂ)‖ / β)
      atTop (𝓝 0) :=
    hnum.div_atTop tendsto_id
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [fresnelGain_eq_norm_div_abs hβ.ne', abs_of_pos hβ]

/-- Existence of a strictly positive 3 dB Fresnel threshold `β > 0` solving
`fresnelGain β = 1 / √2`. -/
theorem exists_pos_fresnelGain_eq_inv_sqrt_two :
    ∃ β > 0, fresnelGain β = 1 / Real.sqrt 2 := by
  have htarget_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have htarget_lt_one : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr two_pos)]
    exact Real.one_lt_sqrt_two
  have hev : ∀ᶠ β : ℝ in atTop, fresnelGain β < 1 / Real.sqrt 2 :=
    tendsto_fresnelGain_atTop.eventually (gt_mem_nhds htarget_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨B₀, hB₀⟩ := hev
  let B : ℝ := max 1 B₀
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B₀)
  have hfB : fresnelGain B < 1 / Real.sqrt 2 := hB₀ B (le_max_right 1 B₀)
  have hmem : 1 / Real.sqrt 2 ∈ Set.Icc (fresnelGain B) (fresnelGain 0) := by
    rw [fresnelGain_zero]
    exact ⟨hfB.le, htarget_lt_one.le⟩
  obtain ⟨β, hβ_Icc, hβ_eq⟩ :=
    intermediate_value_Icc' hB_pos.le continuous_fresnelGain.continuousOn hmem
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, fresnelGain_zero] at hβ_eq
    exact htarget_lt_one.ne' hβ_eq
  exact ⟨β, lt_of_le_of_ne hβ_Icc.1 hβ_ne.symm, hβ_eq⟩

/-- Fourth-order multiplicative separability of the 2D near-field array gain at `(0, 0)`:
`G(x, y) - G(x, 0) * G(0, y) = O(‖(x, y)‖⁴)`. -/
theorem arrayGain_sub_mul_axes_isBigO (N : ℕ) (d : ℝ) :
    (fun p : ℝ × ℝ ↦
      arrayGain N d p.1 p.2 - arrayGain N d p.1 0 * arrayGain N d 0 p.2) =O[nhds (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
  let c₁ : ℝ := (((antennaCount N : ℝ) ^ 2 - 1) / 24) * d ^ 2
  let c₂ : ℝ := (((antennaCount N : ℝ) ^ 2 - 1) * ((antennaCount N : ℝ) ^ 2 - 4) / 360) * d ^ 4
  have hxy : (fun p : ℝ × ℝ ↦ arrayGain N d p.1 p.2 - (1 - c₁ * p.1 ^ 2 - c₂ * p.2 ^ 2)) =O[
      𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 :=
    arrayGain_taylor N d
  let proj₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 0)
  let proj₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (0, p.2)
  have hproj₁_t : Tendsto proj₁ (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [proj₁] using (continuous_fst.prodMk continuous_const).tendsto ((0 : ℝ), (0 : ℝ))
  have hproj₂_t : Tendsto proj₂ (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [proj₂] using (continuous_const.prodMk continuous_snd).tendsto ((0 : ℝ), (0 : ℝ))
  have hnorm₁ : (fun p : ℝ × ℝ ↦ ‖proj₁ p‖ ^ 4) =O[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
      abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    have hle : ‖proj₁ p‖ ≤ ‖p‖ := by
      rw [Prod.norm_def]
      simpa only [proj₁, norm_zero] using max_le (norm_fst_le p) (norm_nonneg p)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 4
  have hnorm₂ : (fun p : ℝ × ℝ ↦ ‖proj₂ p‖ ^ 4) =O[𝓝 (0, 0)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) 4),
      abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    have hle : ‖proj₂ p‖ ≤ ‖p‖ := by
      rw [Prod.norm_def]
      simpa only [proj₂, norm_zero] using max_le (norm_nonneg p) (norm_snd_le p)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 4
  have hx : (fun p : ℝ × ℝ ↦ arrayGain N d p.1 0 - (1 - c₁ * p.1 ^ 2)) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
    refine ((hxy.comp_tendsto hproj₁_t).trans hnorm₁).congr (fun p ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Function.comp_apply, proj₁]
    ring
  have hy : (fun p : ℝ × ℝ ↦ arrayGain N d 0 p.2 - (1 - c₂ * p.2 ^ 2)) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
    refine ((hxy.comp_tendsto hproj₂_t).trans hnorm₂).congr (fun p ↦ ?_) (fun _ ↦ rfl)
    dsimp only [Function.comp_apply, proj₂]
    ring
  have hGy_O1 : (fun p : ℝ × ℝ ↦ arrayGain N d 0 p.2) =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
        abs_of_nonneg (arrayGain_nonneg N d 0 p.2)]
      exact arrayGain_le_one N d 0 p.2)
  have hqx_O1 : (fun p : ℝ × ℝ ↦ 1 - c₁ * p.1 ^ 2) =O[𝓝 (0, 0)] fun _ ↦ (1 : ℝ) :=
    ((continuous_const.sub (continuous_const.mul (continuous_fst.pow 2))).tendsto
      ((0 : ℝ), (0 : ℝ))).isBigO_one ℝ
  have hcross : (fun p : ℝ × ℝ ↦ (c₁ * c₂) * (p.1 ^ 2 * p.2 ^ 2)) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 := by
    have hf : (fun p : ℝ × ℝ ↦ p.1) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
      Asymptotics.isBigO_of_le _ fun p ↦ by simpa only [norm_norm] using norm_fst_le p
    have hs : (fun p : ℝ × ℝ ↦ p.2) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
      Asymptotics.isBigO_of_le _ fun p ↦ by simpa only [norm_norm] using norm_snd_le p
    exact (((hf.pow 2).mul (hs.pow 2)).const_mul_left (c₁ * c₂)).congr
      (fun _ ↦ rfl) fun p ↦ by ring
  have hterm1 : (fun p : ℝ × ℝ ↦
      (arrayGain N d p.1 0 - (1 - c₁ * p.1 ^ 2)) * arrayGain N d 0 p.2) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 :=
    (hx.mul hGy_O1).congr (fun _ ↦ rfl) fun _ ↦ mul_one _
  have hterm2 : (fun p : ℝ × ℝ ↦
      (1 - c₁ * p.1 ^ 2) * (arrayGain N d 0 p.2 - (1 - c₂ * p.2 ^ 2))) =O[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ ‖p‖ ^ 4 :=
    (hqx_O1.mul hy).congr (fun _ ↦ rfl) fun _ ↦ one_mul _
  exact (((hxy.sub hterm1).sub hterm2).sub hcross).congr (fun p ↦ by ring) (fun _ ↦ rfl)

end Papers.arxiv_2406_07989
