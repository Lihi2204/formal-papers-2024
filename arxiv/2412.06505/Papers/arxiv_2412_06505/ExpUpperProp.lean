module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Viscosity
public import Papers.arxiv_2412_06505.ExpUpperSupersol

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Exponential Acceleration Upper-Bound Proposition & Viscosity Bridge (Prop `\ref{epubpk}`)

Formalizes Section 4.1.3 (Proposition `\ref{epubpk}` and its two-zone PDE super-solution proof) and
the classical-to-viscosity super-solution bridge and initial-data domination helper for the
exponential-acceleration upper-bound barrier `psiTrunc` from
`main-arxiv.tex` (`arXiv:2412.06505v1`, lines 2102–2189) under
standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».ExpUpper`:

* `gamma1ExpUpper`, `kappaBar`: explicit `κ`-independent time-derivative coefficient `γ₁` and
  amplitude threshold `κ̄ = max(e, 2 C₅ / γ₁)`.
* `exists_tBar_psiTrunc_supersol`: Proposition `\ref{epubpk}` classical PDE super-solution
  inequality `∂_t Ψ - D[Ψ] - f(Ψ) ≥ 0` on `t ≥ t̄, x > x₁(t)` for admissible `(p, q, κ)` with
  `p ≥ 1 / (α + 1)`, `q ≥ 2α + 1`, and `κ ≥ 2 C₅ / γ₁`.
* `exists_tBar_psiTrunc_supersol_kappaBar`: canonical specialization to `p = 1 / (α + 1)`,
  `q = 2α + 1`, and `κ = kappaBar α r s L J₀`.
* `continuousOn_psiTrunc`, `contDiffOn_psi_x`: joint continuity of `Ψ` on `[t⋆, ∞) × ℝ` and
  spatial `C²` regularity of `ψ` on `(x₁(t), ∞)`.
* `isClosed_sdiff_psiTrunc_domain`, `isNonlocalViscositySupersolOn_psiTrunc_shift`: closedness of
  the parabolic complement and classical-to-viscosity super-solution bridge for
  `(t, x) ↦ Ψ(t + t̄, x)`.
* `psiTrunc_ge_initial_of_le_L`, `psiTrunc_shift_ge_initial`: initial-data domination `u₀ ≤ Ψ` for
  front-like initial data `IsFrontInitialData u₀ a`.

## Source correspondence

* Proposition `\ref{epubpk}` (`lines 2103–2174`): `gamma1ExpUpper`, `kappaBar`,
  `exists_tBar_psiTrunc_supersol`, `exists_tBar_psiTrunc_supersol_kappaBar`.
* Upper-bound comparison setup in Section 4.1.4 (`lines 2176–2188`):
  `isClosed_sdiff_psiTrunc_domain`, `isNonlocalViscositySupersolOn_psiTrunc_shift`,
  `psiTrunc_ge_initial_of_le_L`, `psiTrunc_shift_ge_initial`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped Topology

namespace Papers.arxiv_2412_06505.ExpUpper

private lemma one_mem_Ioc_two : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
private lemma half_mem_Ioc_two : (1 / 2 : ℝ) ∈ Ioc 0 2 := ⟨by norm_num, by norm_num⟩

/-! ### Section 1: Amplitude threshold `κ̄` and Proposition `\ref{epubpk}` -/

/-- Explicit `κ`-independent coefficient `γ₁ = (1 / (2 (α + 1))) (r (α + 1))^(α / (α + 1))` from
the temporal derivative lower bound at `p = 1 / (α + 1)`. -/
def gamma1ExpUpper (α r : ℝ) : ℝ :=
  (1 / (2 * (α + 1))) * (r * (α + 1)) ^ (α / (α + 1))

theorem gamma1ExpUpper_def (α r : ℝ) :
    gamma1ExpUpper α r = (1 / (2 * (α + 1))) * (r * (α + 1)) ^ (α / (α + 1)) := by rfl

/-- Positivity of `gamma1ExpUpper` for `α > 0` and `r > 0`. -/
theorem gamma1ExpUpper_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    0 < gamma1ExpUpper α r := by
  rw [gamma1ExpUpper_def]; positivity

/-- Amplitude threshold `κ̄ = max(e, 2 C₅ / γ₁)` in Proposition `\ref{epubpk}` at `p = 1 / (α + 1)`
and `q = 2α + 1`. -/
def kappaBar (α r s L J₀ : ℝ) : ℝ :=
  max (Real.exp 1) (2 * c5ExpUpper s (2 * α + 1) L J₀ / gamma1ExpUpper α r)

theorem kappaBar_def (α r s L J₀ : ℝ) :
    kappaBar α r s L J₀ =
      max (Real.exp 1) (2 * c5ExpUpper s (2 * α + 1) L J₀ / gamma1ExpUpper α r) := by rfl

/-- Lower bound `e ≤ kappaBar`. -/
theorem exp_one_le_kappaBar (α r s L J₀ : ℝ) : Real.exp 1 ≤ kappaBar α r s L J₀ := by
  rw [kappaBar_def]; exact le_max_left _ _

/-- Admissibility of the canonical Proposition `\ref{epubpk}` parameter tuple
`(p, q, κ) = (1 / (α + 1), 2α + 1, kappaBar α r s L J₀)`. -/
theorem isExpUpperAdmissible_kappaBar {α r s L J₀ : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * (2 * α + 1) ≤ s * Real.log L) :
    IsExpUpperAdmissible α r s (1 / (α + 1)) (2 * α + 1) (kappaBar α r s L J₀) L := by
  rw [isExpUpperAdmissible_iff]
  refine ⟨hα, hr, hs, by positivity, by positivity, exp_one_le_kappaBar α r s L J₀, hL, hqL⟩

private lemma eventually_log_xLevel_one_le {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ∀ᶠ t : ℝ in atTop,
      Real.log (xLevel α r s p q κ L 1 t) ^ α / t ≤
        ((1 / s) * (r * (α + 1)) ^ (1 / (α + 1))) ^ α * t ^ (-1 / (α + 1)) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have ha1 : 0 < α + 1 := by linarith
  obtain ⟨Cx, hCx, hX⟩ := xLevel_asymp h one_mem_Ioc_two
  set a := (1 / (2 * s)) * (p + q / (α + 1))
  set c := (1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : Tendsto (fun t : ℝ ↦ (Real.log Cx⁻¹ + a * Real.log t) / t ^ (1 / (α + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log Cx⁻¹ / t ^ (1 / (α + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have h2 : Tendsto (fun t : ℝ ↦ a * (Real.log t ^ (1 : ℝ) / t ^ (1 / (α + 1))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_log_rpow_div_rpow_atTop 1 (by positivity : 0 < 1 / (α + 1))).const_mul a
    have h12 : Tendsto (fun t : ℝ ↦ Real.log Cx⁻¹ / t ^ (1 / (α + 1)) +
        a * (Real.log t ^ (1 : ℝ) / t ^ (1 / (α + 1)))) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Real.rpow_one]; ring
  filter_upwards [eventually_ge_atTop (max (tStar α r) 1),
    hlim.eventually (Iio_mem_nhds hc)] with t ht hlt
  have htStar : tStar α r ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hx₁0 : 0 < xLevel α r s p q κ L 1 t := h.L_pos.trans (xLevel_gt_L h one_mem_Ioc_two htStar)
  have hlogx₁_nn : 0 ≤ Real.log (xLevel α r s p q κ L 1 t) :=
    (h.log_L_pos.trans_le (Real.log_le_log h.L_pos (xLevel_gt_L h one_mem_Ioc_two htStar).le)).le
  have hub := (hX t htStar).2
  have hlog_ub : Real.log (xLevel α r s p q κ L 1 t) ≤
      2 * c * t ^ (1 / (α + 1)) := by
    have h1 := Real.log_le_log hx₁0 hub
    rw [Real.log_mul (inv_ne_zero hCx.ne')
        (mul_pos (Real.rpow_pos_of_pos ht0 a) (Real.exp_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos ht0 a).ne' (Real.exp_pos _).ne',
      Real.log_rpow ht0, Real.log_exp] at h1
    have hcr : (1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)) = c * t ^ (1 / (α + 1)) := by
      dsimp [c]; rw [Real.mul_rpow (by positivity) ht0.le]; ring
    have hm := (div_lt_iff₀ (Real.rpow_pos_of_pos ht0 (1 / (α + 1)))).mp hlt
    linarith
  have hpow : Real.log (xLevel α r s p q κ L 1 t) ^ α ≤
      (2 * c) ^ α * t ^ (α / (α + 1)) := by
    calc Real.log (xLevel α r s p q κ L 1 t) ^ α
        ≤ (2 * c * t ^ (1 / (α + 1))) ^ α := Real.rpow_le_rpow hlogx₁_nn hlog_ub hα.le
      _ = (2 * c) ^ α * t ^ (α / (α + 1)) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le _),
            ← Real.rpow_mul ht0.le, one_div_mul_eq_div]
  have h2c : 2 * c = (1 / s) * (r * (α + 1)) ^ (1 / (α + 1)) := by dsimp [c]; ring
  have htexp : t ^ (α / (α + 1)) / t = t ^ (-1 / (α + 1)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
    congr 1; field_simp; ring
  calc Real.log (xLevel α r s p q κ L 1 t) ^ α / t
      ≤ ((2 * c) ^ α * t ^ (α / (α + 1))) / t := div_le_div_of_nonneg_right hpow ht0.le
    _ = (2 * c) ^ α * (t ^ (α / (α + 1)) / t) := by ring
    _ = ((1 / s) * (r * (α + 1)) ^ (1 / (α + 1))) ^ α * t ^ (-1 / (α + 1)) := by rw [h2c, htexp]

private lemma eventually_xLevel_add_le_half {α r s p q κ L γ₃ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hγ₃ : 0 < γ₃) :
    ∀ᶠ t : ℝ in atTop,
      xLevel α r s p q κ L 1 t + γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t ≤
        xLevel α r s p q κ L (1 / 2) t := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have ha1 : 0 < α + 1 := by linarith
  obtain ⟨Cx, hCx, hX⟩ := xLevel_asymp h one_mem_Ioc_two
  obtain ⟨Cs, hCs, hSub⟩ :=
    xLevel_sub_xLevel_asymp h (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 2)
  have hlim : Tendsto (fun t : ℝ ↦ (Cs * Cx) * t ^ (1 / (α + 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).const_mul_atTop (mul_pos hCs hCx)
  filter_upwards [eventually_ge_atTop (max (tStar α r) 1),
    hlim.eventually (eventually_ge_atTop γ₃)] with t ht hge
  have htStar : tStar α r ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have hlo := (hSub t htStar).1
  have hhi := (hX t htStar).2
  set E := Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))
  have hE0 : 0 < E := Real.exp_pos _
  set a := (1 / (2 * s)) * (p + q / (α + 1))
  have hta : t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) =
      t ^ (1 / (α + 1)) * (t⁻¹ * t ^ a) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1; dsimp [a]; field_simp; ring
  have hmul : γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t ≤
      xLevel α r s p q κ L (1 / 2) t - xLevel α r s p q κ L 1 t := by
    calc γ₃ * t⁻¹ * xLevel α r s p q κ L 1 t
        ≤ γ₃ * t⁻¹ * (Cx⁻¹ * (t ^ a * E)) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (γ₃ * Cx⁻¹) * (t⁻¹ * t ^ a * E) := by ring
      _ ≤ ((Cs * Cx * t ^ (1 / (α + 1))) * Cx⁻¹) * (t⁻¹ * t ^ a * E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hCx.le))
            (by positivity)
      _ = Cs * (t ^ (1 / (α + 1)) * (t⁻¹ * t ^ a) * E) := by
          field_simp [hCx.ne']
      _ = Cs * (t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) * E) := by rw [← hta]
      _ ≤ xLevel α r s p q κ L (1 / 2) t - xLevel α r s p q κ L 1 t := hlo
  linarith

private lemma eventually_rpow_mul_xLevel_rpow_neg_le {α r s p q κ L b c ε : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, c * xLevel α r s p q κ L 1 t ^ (-b) ≤ ε * t ^ (-1 / (α + 1)) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have ha1 : 0 < α + 1 := by linarith
  obtain ⟨Cx, hCx, hX⟩ := xLevel_asymp h one_mem_Ioc_two
  set rate := b * ((1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1)))
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hlim : Tendsto (fun t : ℝ ↦
      (c * Cx ^ (-b)) * (t ^ (1 / (α + 1)) * Real.exp (-rate * t ^ (1 / (α + 1)))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_zero (a := 1 / (α + 1)) hrate
      (by positivity : 0 < 1 / (α + 1))).const_mul (c * Cx ^ (-b))
  filter_upwards [eventually_ge_atTop (max (tStar α r) 1),
    hlim.eventually (Iio_mem_nhds hε)] with t ht hlt
  have htStar : tStar α r ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hpow1 : 1 ≤ t ^ ((1 / (2 * s)) * (p + q / (α + 1))) :=
    Real.one_le_rpow ht1 (by have := h.p_pos; have := h.q_pos; positivity)
  have hx_lo : Cx * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
      xLevel α r s p q κ L 1 t :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hpow1) hCx.le).trans
      (hX t htStar).1
  have hxb : xLevel α r s p q κ L 1 t ^ (-b) ≤
      Cx ^ (-b) * Real.exp (-rate * t ^ (1 / (α + 1))) := by
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos hCx (Real.exp_pos _)) hx_lo (by linarith)).trans_eq
      ?_
    rw [Real.mul_rpow hCx.le (Real.exp_pos _).le, ← Real.exp_mul, Real.mul_rpow (by positivity)
      ht0.le]
    congr 2; dsimp [rate]; ring
  have hstep : t ^ (1 / (α + 1)) * (c * xLevel α r s p q κ L 1 t ^ (-b)) ≤ ε := by
    calc t ^ (1 / (α + 1)) * (c * xLevel α r s p q κ L 1 t ^ (-b))
        ≤ t ^ (1 / (α + 1)) * (c * (Cx ^ (-b) * Real.exp (-rate * t ^ (1 / (α + 1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxb hc.le) (by positivity)
      _ = (c * Cx ^ (-b)) * (t ^ (1 / (α + 1)) * Real.exp (-rate * t ^ (1 / (α + 1)))) := by ring
      _ ≤ ε := hlt.le
  have hinv : t ^ (-1 / (α + 1)) = (t ^ (1 / (α + 1)))⁻¹ := by
    rw [neg_div, Real.rpow_neg ht0.le]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
  linarith

/-- Proposition `\ref{epubpk}` (general admissible `(p, q, κ)` form): whenever `p ≥ 1 / (α + 1)`,
`q ≥ 2α + 1`, and `κ ≥ 2 C₅ / γ₁`, there exists `tBar > t⋆` such that the truncated profile
`Psi(t, x) = psiTrunc α r s p q κ L t x` satisfies the classical PDE super-solution inequality
`∂_t Ψ - D[Ψ] - f(Ψ) ≥ 0` for all `t ≥ tBar` and `x > x₁(t)`. -/
theorem exists_tBar_psiTrunc_supersol {α r s p q κ L K ξ₀ J₀ J₁ R₀ : ℝ} {f J : ℝ → ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (h : IsExpUpperAdmissible α r s p q κ L)
    (hp : 1 / (α + 1) ≤ p) (hq : 2 * α + 1 ≤ q)
    (hκ : 2 * c5ExpUpper s q L J₀ / (p / 2 * (r * (α + 1)) ^ (α / (α + 1))) ≤ κ) :
    ∃ tBar > tStar α r, ∀ t ≥ tBar, ∀ x > xLevel α r s p q κ L 1 t,
      0 ≤ deriv (fun τ ↦ psiTrunc α r s p q κ L τ x) t -
        nonlocalPVOp J (psiTrunc α r s p q κ L t) x -
        f (psiTrunc α r s p q κ L t x) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have ha1 : 0 < α + 1 := by linarith
  have hJ₀ := hK.J₀_pos
  set γ₁ := p / 2 * (r * (α + 1)) ^ (α / (α + 1))
  have hγ₁ : 0 < γ₁ := by have := h.p_pos; dsimp [γ₁]; positivity
  set J₃ := ∫ z in Ioi (1 : ℝ), J z
  have hJ₃_nn : 0 ≤ J₃ := setIntegral_nonneg measurableSet_Ioi fun z _ ↦ hK.nonneg_J z
  set M₁ := 2 * s * ((1 + |Real.log (cL s q L)|) / 2 + 2 * s) ^ α
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  set C_log := ((1 / s) * (r * (α + 1)) ^ (1 / (α + 1))) ^ α
  have hC_log : 0 < C_log := by dsimp [C_log]; positivity
  have h1log2 : 0 < 1 + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  set γ₃ := (γ₁ / (4 * (1 + Real.log 2) ^ α)) / ((J₃ + 1) * M₁ * C_log)
  have hγ₃ : 0 < γ₃ := by dsimp [γ₃]; positivity
  -- Invoke Lemma `\ref{epubed}` Parts I & II with the chosen `γ₃ > 0`
  obtain ⟨t₁, _, C₁, hC₁, hZ1⟩ := exists_nonlocalPVOp_psiTrunc_zone1 h hK hγ₃
  obtain ⟨t₂, ht₂_gt, C₃, hC₃, C₄, hC₄, C₆, hC₆, hZ2⟩ :=
    exists_nonlocalPVOp_psiTrunc_zone2 h hK hγ₃
  -- Collect asymptotic thresholds for Zone 1 and Zone 2
  set c_exp := (1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1))
  have hc_exp : 0 < c_exp := by dsimp [c_exp]; positivity
  have h_exp_ev : ∀ C > 0, ∀ ε > 0, ∀ᶠ t : ℝ in atTop,
      C * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
        ε * t ^ (-1 / (α + 1)) := fun C hC ε hε ↦ by
    have hlim : Tendsto (fun t : ℝ ↦
        C * (t ^ (1 / (α + 1)) * Real.exp (-c_exp * t ^ (1 / (α + 1))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_zero (a := 1 / (α + 1)) hc_exp (by positivity)).const_mul C
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds hε)] with t ht0 hlt
    have hexp_eq : -(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)) =
        -c_exp * t ^ (1 / (α + 1)) := by
      dsimp [c_exp]; rw [Real.mul_rpow (by positivity) ht0.le]; ring
    rw [hexp_eq, neg_div, Real.rpow_neg ht0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    linarith
  have hz1_exp := h_exp_ev C₁ hC₁ (γ₁ / 2) (by positivity)
  have hz1_log := eventually_log_xLevel_one_le h
  have hz1_half := eventually_xLevel_add_le_half h hγ₃
  set b₁ := min (2 * s) 1
  have hb₁ : 0 < b₁ := lt_min (by positivity) one_pos
  set m₂ := max (qBar α s q) 1
  have hm₂ : 0 < m₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hz2_t1 := eventually_rpow_mul_xLevel_rpow_neg_le h (b := b₁ / 2)
    (c := C₃ * ((α + 1) / (b₁ / 2)) ^ (α + 1)) (ε := γ₁ / 6) (by positivity) (by positivity)
    (by positivity)
  have hz2_t2 := eventually_rpow_mul_xLevel_rpow_neg_le h (b := s / 2)
    (c := C₄ * (m₂ / (s / 2)) ^ m₂) (ε := γ₁ / 6) (by positivity) (by positivity) (by positivity)
  have hz2_t4 := h_exp_ev C₆ hC₆ (γ₁ / 6) (by positivity)
  obtain ⟨t_ev, ht_ev⟩ := eventually_atTop.mp
    (((hz1_exp.and hz1_log).and hz1_half).and ((hz2_t1.and hz2_t2).and hz2_t4))
  set tBar := max (max t₁ t₂) (max (max (tStar α r + 1) 1) t_ev)
  have htBar_gt : tStar α r < tBar :=
    (lt_add_one _).trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨tBar, htBar_gt, fun t ht x hx_gt ↦ ?_⟩
  have ht₁' : t₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht₂' : t₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have htStar : tStar α r ≤ t := (htBar_gt.trans_le ht).le
  have ht1 : 1 ≤ t := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
    ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have ht_max1 : max (tStar α r) 1 ≤ t := max_le htStar ht1
  obtain ⟨⟨⟨he_z1, hlog_z1⟩, hhalf_z1⟩, ⟨⟨he_z2a, he_z2b⟩, he_z2c⟩⟩ :=
    ht_ev t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  set x₁ := xLevel α r s p q κ L 1 t
  set R := γ₃ * t⁻¹ * x₁
  set ψ := psi α r s p q κ L t x
  set S := 1 - Real.log ψ
  have hS_ge1 : 1 ≤ S := by
    simpa [S, ψ, Real.log_one] using one_sub_log_psi_ge_of_xLevel_le h one_mem_Ioc_two htStar
      hx_gt.le
  have hS0 : 0 < S := zero_lt_one.trans_le hS_ge1
  set pref := ψ / S ^ α
  have hpref0 : 0 < pref := div_pos psi_pos_of_xLevel_le (Real.rpow_pos_of_pos hS0 α)
  -- Common lower bound on `∂_t Ψ - f(Ψ)` for all `x > x₁(t)`
  have hdt_eq : deriv (fun τ ↦ psiTrunc α r s p q κ L τ x) t =
      deriv (fun τ ↦ psi α r s p q κ L τ x) t := (hasDerivAt_psiTrunc_t_of_gt h htStar hx_gt).deriv
  have hdt_ge : (γ₁ * t ^ (-1 / (α + 1)) + r) * pref ≤
      deriv (fun τ ↦ psiTrunc α r s p q κ L τ x) t := by
    rw [hdt_eq]; exact deriv_psi_t_ge h one_mem_Ioc_two ht_max1 hx_gt.le
  have hf_le : f (psiTrunc α r s p q κ L t x) ≤ r * pref := by
    rw [psiTrunc_of_ge hx_gt.le]
    have hψ_mem : ψ ∈ Ioc 0 1 :=
      ⟨psi_pos_of_xLevel_le, psi_le_of_xLevel_le h one_mem_Ioc_two htStar hx_gt.le⟩
    exact (hf.upper_bound_one_sub_log hψ_mem).trans_eq (by dsimp [pref]; ring)
  -- Split into Zone 1 (`x < x₁ + R`) and Zone 2 (`x ≥ x₁ + R`)
  rcases lt_or_ge x (x₁ + R) with hx_z1 | hx_z2
  · -- Zone 1: `x ∈ (x₁(t), x₁(t) + R(t))`
    have hD_z1 := hZ1 t ht₁' x ⟨hx_gt.le, hx_z1⟩
    have hdx_x1 : -deriv (fun z ↦ psi α r s p q κ L t z) x₁ ≤ M₁ * (Real.log x₁ ^ α / x₁) := by
      have h1 := (deriv_psi_x_bounds h one_mem_Ioc_two htStar le_rfl).1
      rw [psi_xLevel_eq h one_mem_Ioc_two htStar, Real.log_one, sub_zero, Real.one_rpow,
        div_one, mul_one] at h1
      dsimp [M₁]; linarith
    have hx₁0 : 0 < x₁ := h.L_pos.trans (xLevel_gt_L h one_mem_Ioc_two htStar)
    have hgrad_le : -(J₃ * R * deriv (fun z ↦ psi α r s p q κ L t z) x₁) ≤
        (γ₁ / (4 * (1 + Real.log 2) ^ α)) * t ^ (-1 / (α + 1)) := by
      have hR_nn : 0 ≤ R := by dsimp [R]; positivity
      have hstep1 : -(J₃ * R * deriv (fun z ↦ psi α r s p q κ L t z) x₁) ≤
          J₃ * R * (M₁ * (Real.log x₁ ^ α / x₁)) := by
        have hm := mul_le_mul_of_nonneg_left hdx_x1 (mul_nonneg hJ₃_nn hR_nn)
        linarith
      have hstep2 : J₃ * R * (M₁ * (Real.log x₁ ^ α / x₁)) =
          (J₃ * M₁ * γ₃) * (Real.log x₁ ^ α / t) := by
        dsimp [R]; field_simp [hx₁0.ne', ht0.ne']
      have hstep3 : (J₃ * M₁ * γ₃) * (Real.log x₁ ^ α / t) ≤
          (J₃ * M₁ * γ₃ * C_log) * t ^ (-1 / (α + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hlog_z1 (by positivity : 0 ≤ J₃ * M₁ * γ₃)
        exact hm.trans_eq (by ring)
      have hcoeff : J₃ * M₁ * γ₃ * C_log ≤ γ₁ / (4 * (1 + Real.log 2) ^ α) := by
        have hJ_le : J₃ ≤ J₃ + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hJ_le (by positivity : 0 ≤ M₁ * γ₃ * C_log)
        have heq : (J₃ + 1) * (M₁ * γ₃ * C_log) = γ₁ / (4 * (1 + Real.log 2) ^ α) := by
          dsimp [γ₃]
          have hJ1 : J₃ + 1 ≠ 0 := by linarith
          field_simp [hJ1, hM₁.ne', hC_log.ne']
        linarith
      exact hstep1.trans ((hstep2 ▸ hstep3).trans
        (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg ht0.le _)))
    have hpref_ge : 1 / (2 * (1 + Real.log 2) ^ α) ≤ pref := by
      have hψ_ge : 1 / 2 ≤ ψ := by
        rw [← psi_xLevel_eq h half_mem_Ioc_two htStar]
        have hx₁_le_xh : x₁ ≤ xLevel α r s p q κ L (1 / 2) t := by
          have : 0 < R := by dsimp [R]; positivity
          linarith
        exact antitoneOn_psi_x h one_mem_Ioc_two htStar hx_gt.le hx₁_le_xh (hx_z1.le.trans hhalf_z1)
      have hψ_le1 : ψ ≤ 1 := psi_le_of_xLevel_le h one_mem_Ioc_two htStar hx_gt.le
      have hmono := (strictMonoOn_div_one_sub_log_rpow hα).monotoneOn
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioc 0 1) ⟨psi_pos_of_xLevel_le, hψ_le1⟩ hψ_ge
      refine (le_of_eq ?_).trans hmono
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, sub_neg_eq_add]; ring
    have hterm_b : (γ₁ / (4 * (1 + Real.log 2) ^ α)) * t ^ (-1 / (α + 1)) ≤
        (γ₁ / 2) * t ^ (-1 / (α + 1)) * pref := by
      have hm := mul_le_mul_of_nonneg_left hpref_ge
        (mul_nonneg (by positivity : 0 ≤ γ₁ / 2) (Real.rpow_nonneg ht0.le (-1 / (α + 1))))
      refine (le_of_eq ?_).trans hm
      ring
    have hterm_a : C₁ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) * pref ≤
        (γ₁ / 2) * t ^ (-1 / (α + 1)) * pref :=
      mul_le_mul_of_nonneg_right he_z1 hpref0.le
    linarith
  · -- Zone 2: `x ≥ x₁(t) + R(t)`
    have hD_z2 := hZ2 t ht₂' x hx_z2
    have hxL : L < x := (xLevel_gt_L h one_mem_Ioc_two htStar).trans_le hx_gt.le
    have hx0 : 0 < x := h.L_pos.trans hxL
    have hx1 : 1 ≤ x := h.one_lt_L.le.trans hxL.le
    have hx₁0 : 0 < x₁ := h.L_pos.trans (xLevel_gt_L h one_mem_Ioc_two htStar)
    have hlogx2 : 2 ≤ Real.log x := h.two_le_log_L.trans (Real.log_le_log h.L_pos hxL.le)
    have hlogx0 : 0 < Real.log x := two_pos.trans_le hlogx2
    -- Term 1: `C₃ * (ln x)^(α+1) / x^b₁ ≤ (γ₁ / 6) * t^(-1/(α+1))`
    have ht1_le : C₃ * (Real.log x ^ (α + 1) / x ^ b₁) ≤ (γ₁ / 6) * t ^ (-1 / (α + 1)) := by
      have hsplit : x ^ b₁ = x ^ (b₁ / 2) * x ^ (b₁ / 2) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hlog_bd := rpow_log_div_rpow_le (m := α + 1) (b := b₁ / 2) (x := x) ha1
        (by positivity) hx1
      have hxb_le : x ^ (-(b₁ / 2)) ≤ x₁ ^ (-(b₁ / 2)) :=
        Real.rpow_le_rpow_of_nonpos hx₁0 hx_gt.le (by linarith)
      calc C₃ * (Real.log x ^ (α + 1) / x ^ b₁)
          = C₃ * ((Real.log x ^ (α + 1) / x ^ (b₁ / 2)) * x ^ (-(b₁ / 2))) := by
            rw [hsplit, Real.rpow_neg hx0.le]; ring
        _ ≤ C₃ * (((α + 1) / (b₁ / 2)) ^ (α + 1) * x₁ ^ (-(b₁ / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hlog_bd hxb_le (Real.rpow_nonneg hx0.le _)
              (by positivity)) hC₃.le
        _ = C₃ * ((α + 1) / (b₁ / 2)) ^ (α + 1) * x₁ ^ (-(b₁ / 2)) := by ring
        _ ≤ (γ₁ / 6) * t ^ (-1 / (α + 1)) := he_z2a
    -- Term 2: `C₄ * (ln x)^(qBar) / x^s ≤ (γ₁ / 6) * t^(-1/(α+1))`
    have ht2_le : C₄ * (Real.log x ^ qBar α s q / x ^ s) ≤ (γ₁ / 6) * t ^ (-1 / (α + 1)) := by
      have hsplit : x ^ s = x ^ (s / 2) * x ^ (s / 2) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hq_le : Real.log x ^ qBar α s q ≤ Real.log x ^ m₂ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      have hlog_bd := rpow_log_div_rpow_le (m := m₂) (b := s / 2) (x := x) hm₂ (by positivity) hx1
      have hxs_le : x ^ (-(s / 2)) ≤ x₁ ^ (-(s / 2)) :=
        Real.rpow_le_rpow_of_nonpos hx₁0 hx_gt.le (by linarith)
      calc C₄ * (Real.log x ^ qBar α s q / x ^ s)
          ≤ C₄ * (Real.log x ^ m₂ / x ^ s) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_le (by positivity)) hC₄.le
        _ = C₄ * ((Real.log x ^ m₂ / x ^ (s / 2)) * x ^ (-(s / 2))) := by
            rw [hsplit, Real.rpow_neg hx0.le]; ring
        _ ≤ C₄ * ((m₂ / (s / 2)) ^ m₂ * x₁ ^ (-(s / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hlog_bd hxs_le (Real.rpow_nonneg hx0.le _)
              (by positivity)) hC₄.le
        _ = C₄ * (m₂ / (s / 2)) ^ m₂ * x₁ ^ (-(s / 2)) := by ring
        _ ≤ (γ₁ / 6) * t ^ (-1 / (α + 1)) := he_z2b
    -- Term 3: `C₅ * (κ⁻¹ * t^(-p) * S^(2α - q + 1)) ≤ (γ₁ / 2) * t^(-1/(α+1))`
    have ht3_le : c5ExpUpper s q L J₀ * (κ⁻¹ * t ^ (-p) * S ^ (2 * α - q + 1)) ≤
        (γ₁ / 2) * t ^ (-1 / (α + 1)) := by
      have hc5_le : c5ExpUpper s q L J₀ * κ⁻¹ ≤ γ₁ / 2 := by
        have h1 : 2 * c5ExpUpper s q L J₀ ≤ κ * γ₁ := (div_le_iff₀ hγ₁).mp hκ
        rw [← div_eq_mul_inv, div_le_iff₀ h.kappa_pos]; linarith
      have htp_le : t ^ (-p) ≤ t ^ (-1 / (α + 1)) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [neg_div (α + 1) (1 : ℝ)])
      have hS_le : S ^ (2 * α - q + 1) ≤ 1 := by
        calc S ^ (2 * α - q + 1) ≤ S ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hS_ge1 (by linarith)
          _ = 1 := Real.rpow_zero S
      have hc5_nn : 0 ≤ c5ExpUpper s q L J₀ := (c5ExpUpper_pos hs h.one_lt_L hJ₀).le
      calc c5ExpUpper s q L J₀ * (κ⁻¹ * t ^ (-p) * S ^ (2 * α - q + 1))
          = (c5ExpUpper s q L J₀ * κ⁻¹) * (t ^ (-p) * S ^ (2 * α - q + 1)) := by ring
        _ ≤ (γ₁ / 2) * (t ^ (-1 / (α + 1)) * 1) :=
            mul_le_mul hc5_le (mul_le_mul htp_le hS_le (Real.rpow_nonneg hS0.le _)
              (Real.rpow_nonneg ht0.le _)) (by positivity) (by positivity)
        _ = (γ₁ / 2) * t ^ (-1 / (α + 1)) := by ring
    have hbrack :
        C₃ * (Real.log x ^ (α + 1) / x ^ min (2 * s) 1) +
        C₄ * (Real.log x ^ qBar α s q / x ^ s) +
        c5ExpUpper s q L J₀ * (κ⁻¹ * t ^ (-p) * S ^ (2 * α - q + 1)) +
        C₆ * Real.exp (-(1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
        γ₁ * t ^ (-1 / (α + 1)) := by
      dsimp [b₁] at ht1_le; linarith
    have hD_le : nonlocalPVOp J (psiTrunc α r s p q κ L t) x ≤
        γ₁ * t ^ (-1 / (α + 1)) * pref :=
      hD_z2.trans (mul_le_mul_of_nonneg_right hbrack hpref0.le)
    linarith

/-- Canonical specialization of Proposition `\ref{epubpk}` to `p = 1 / (α + 1)`, `q = 2α + 1`,
and `κ = kappaBar α r s L J₀`. -/
theorem exists_tBar_psiTrunc_supersol_kappaBar {α r s L K ξ₀ J₀ J₁ R₀ : ℝ} {f J : ℝ → ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀) (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * (2 * α + 1) ≤ s * Real.log L) :
    ∃ tBar > tStar α r, ∀ t ≥ tBar,
      ∀ x > xLevel α r s (1 / (α + 1)) (2 * α + 1) (kappaBar α r s L J₀) L 1 t,
      0 ≤ deriv (fun τ ↦ psiTrunc α r s (1 / (α + 1)) (2 * α + 1)
          (kappaBar α r s L J₀) L τ x) t -
        nonlocalPVOp J (psiTrunc α r s (1 / (α + 1)) (2 * α + 1)
          (kappaBar α r s L J₀) L t) x -
        f (psiTrunc α r s (1 / (α + 1)) (2 * α + 1) (kappaBar α r s L J₀) L t x) := by
  have hAdm := isExpUpperAdmissible_kappaBar (J₀ := J₀) hf.α_pos hf.r_pos hs hL hqL
  have hκ : 2 * c5ExpUpper s (2 * α + 1) L J₀ /
      (1 / (α + 1) / 2 * (r * (α + 1)) ^ (α / (α + 1))) ≤ kappaBar α r s L J₀ := by
    have hα1 : α + 1 ≠ 0 := by linarith [hf.α_pos]
    rw [kappaBar_def, gamma1ExpUpper_def,
      show (1 / (α + 1) / 2 : ℝ) = 1 / (2 * (α + 1)) by field_simp]
    exact le_max_right _ _
  exact exists_tBar_psiTrunc_supersol hf hK hAdm le_rfl le_rfl hκ

/-! ### Section 2: Joint Continuity, Spatial `C²` Regularity, and Viscosity Bridge -/

/-- Joint continuity of `(t, x) ↦ psiTrunc α r s p q κ L t x` on `[t⋆, ∞) × ℝ`. -/
theorem continuousOn_psiTrunc {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ContinuousOn (Function.uncurry (psiTrunc α r s p q κ L)) (Ici (tStar α r) ×ˢ univ) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hκ := h.kappa_pos
  have ha1 : 0 < α + 1 := by linarith
  have h1a1 : 0 < 1 / (α + 1) := by positivity
  -- First, `(t, x) ↦ psi α r s p q κ L t x` is jointly continuous on `[t⋆, ∞) × ℝ`
  have hpsi_cont : ContinuousOn (Function.uncurry (psi α r s p q κ L))
      (Ici (tStar α r) ×ˢ univ) := by
    have h_v0 : ContinuousOn (fun w : ℝ × ℝ ↦ v0 s q L w.2) (Ici (tStar α r) ×ˢ univ) :=
      ((continuous_v0 h.one_lt_L).comp continuous_snd).continuousOn
    have h_kt : ContinuousOn (fun w : ℝ × ℝ ↦ 1 + κ * w.1 ^ p) (Ici (tStar α r) ×ˢ univ) :=
      continuousOn_const.add (continuousOn_const.mul
        (continuousOn_fst.rpow_const fun w hw ↦ Or.inl ((tStar_pos hα hr).trans_le hw.1).ne'))
    have h_prod : ContinuousOn (fun w : ℝ × ℝ ↦ (1 + κ * w.1 ^ p) * v0 s q L w.2)
        (Ici (tStar α r) ×ˢ univ) := h_kt.mul h_v0
    have h_log : ContinuousOn (fun w : ℝ × ℝ ↦
        1 - Real.log ((1 + κ * w.1 ^ p) * v0 s q L w.2)) (Ici (tStar α r) ×ˢ univ) :=
      continuousOn_const.sub (h_prod.log fun w hw ↦ (mul_v0_pos_of_xLevel_le h hw.1).ne')
    have h_rad : ContinuousOn (fun w : ℝ × ℝ ↦
        (1 - Real.log ((1 + κ * w.1 ^ p) * v0 s q L w.2)) ^ (α + 1) - r * (α + 1) * w.1)
        (Ici (tStar α r) ×ˢ univ) :=
      (h_log.rpow_const fun _ _ ↦ Or.inr ha1.le).sub (continuousOn_const.mul continuousOn_fst)
    have h_inner : ContinuousOn (fun w : ℝ × ℝ ↦
        1 - ((1 - Real.log ((1 + κ * w.1 ^ p) * v0 s q L w.2)) ^ (α + 1) -
          r * (α + 1) * w.1) ^ (1 / (α + 1))) (Ici (tStar α r) ×ˢ univ) :=
      continuousOn_const.sub (h_rad.rpow_const fun _ _ ↦ Or.inr h1a1.le)
    exact (Real.continuous_exp.comp_continuousOn h_inner).congr fun w _ ↦ psi_def ..
  -- Compose `psi` with `(t, x) ↦ (t, max (x₁ t) x)`, which agrees with `psiTrunc` on `[t⋆, ∞) × ℝ`
  have hx1_cont : ContinuousOn (fun w : ℝ × ℝ ↦ xLevel α r s p q κ L 1 w.1)
      (Ici (tStar α r) ×ˢ univ) := fun w hw ↦
    ((continuousAt_xLevel_t h one_mem_Ioc_two hw.1).comp
      continuous_fst.continuousAt).continuousWithinAt
  have hmap : ContinuousOn (fun w : ℝ × ℝ ↦ (w.1, max (xLevel α r s p q κ L 1 w.1) w.2))
      (Ici (tStar α r) ×ˢ univ) :=
    continuousOn_fst.prodMk
      ((continuous_fst.max continuous_snd).comp_continuousOn (hx1_cont.prodMk continuousOn_snd))
  refine (hpsi_cont.comp hmap fun w hw ↦ ⟨hw.1, trivial⟩).congr fun w hw ↦ ?_
  change psiTrunc α r s p q κ L w.1 w.2 =
    psi α r s p q κ L w.1 (max (xLevel α r s p q κ L 1 w.1) w.2)
  rcases lt_or_ge w.2 (xLevel α r s p q κ L 1 w.1) with hlt | hge
  · rw [psiTrunc_of_lt hlt, max_eq_left hlt.le, psi_xLevel_eq h one_mem_Ioc_two hw.1]
  · rw [psiTrunc_of_ge hge, max_eq_right hge]

/-- Spatial `C²` regularity of `x ↦ psi α r s p q κ L t x` on `(x₁(t), ∞)` for `t ≥ t⋆`. -/
theorem contDiffOn_psi_x {α r s p q κ L t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    ContDiffOn ℝ 2 (fun z ↦ psi α r s p q κ L t z) (Ioi (xLevel α r s p q κ L 1 t)) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hκ := h.kappa_pos
  have ht0 : 0 < t := (tStar_pos hα hr).trans_le ht
  intro x hx
  have hx₁_lt : xLevel α r s p q κ L 1 t < x := hx
  have hxL : L < x := (xLevel_gt_L h one_mem_Ioc_two ht).trans hx₁_lt
  have hx0 : 0 < x := h.L_pos.trans hxL
  have hlogx : 0 < Real.log x := h.log_L_pos.trans_le (Real.log_le_log h.L_pos hxL.le)
  have hv0_cd : ContDiffAt ℝ 2 (v0 s q L) x := by
    have hformula : ContDiffAt ℝ 2
        (fun z : ℝ ↦ cL s q L * Real.log z ^ q / z ^ (2 * s)) x := by
      have hlog : ContDiffAt ℝ 2 Real.log x := Real.contDiffAt_log.mpr hx0.ne'
      exact (contDiffAt_const.mul (hlog.rpow_const_of_ne hlogx.ne')).div
        (contDiffAt_id.rpow_const_of_ne hx0.ne') (Real.rpow_pos_of_pos hx0 _).ne'
    refine hformula.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxL] with z hz
    exact v0_of_ge (le_of_lt hz)
  have hmul_cd : ContDiffAt ℝ 2 (fun z ↦ (1 + κ * t ^ p) * v0 s q L z) x :=
    contDiffAt_const.mul hv0_cd
  have hrad := psiRadicand_pos_of_xLevel_le h one_mem_Ioc_two ht hx₁_lt.le
  have hP_cd : ContDiffAt ℝ 2 (fun z ↦ 1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) x :=
    contDiffAt_const.sub (hmul_cd.log (mul_v0_pos_of_xLevel_le h ht).ne')
  have hrad_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t :=
    zero_lt_one.trans_le (by simpa [Real.log_one] using hrad.2)
  have hrad_cd : ContDiffAt ℝ 2 (fun z ↦
      (1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ (α + 1) - r * (α + 1) * t) x :=
    (hP_cd.rpow_const_of_ne hrad.1.ne').sub contDiffAt_const
  have hpsi_cd : ContDiffAt ℝ 2 (fun z ↦ psi α r s p q κ L t z) x := by
    have h1 : ContDiffAt ℝ 2 (fun z ↦ Real.exp (1 -
        ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L z)) ^ (α + 1) -
          r * (α + 1) * t) ^ (1 / (α + 1)))) x :=
      Real.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.sub (hrad_cd.rpow_const_of_ne hrad_pos.ne'))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ psi_def ..)
  exact hpsi_cd.contDiffWithinAt

/-- Closedness of the parabolic complement `([0, T] × ℝ) \ Ω` for the exponential-acceleration
super-solution domain `Ω = {(t, x) | t ∈ (0, T] ∧ x₁(t + t̄) < x}`. -/
theorem isClosed_sdiff_psiTrunc_domain {α r s p q κ L tBar T : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (htBar : tStar α r ≤ tBar) (hT : 0 < T) :
    IsClosed ((Icc 0 T ×ˢ (univ : Set ℝ)) \
      {w : ℝ × ℝ | w.1 ∈ Ioc 0 T ∧ xLevel α r s p q κ L 1 (w.1 + tBar) < w.2}) := by
  let g : ℝ → ℝ := fun t ↦ xLevel α r s p q κ L 1 (max 0 t + tBar)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro t
    exact (continuousAt_xLevel_t h one_mem_Ioc_two (by linarith [le_max_left (0 : ℝ) t])).comp
      ((continuous_const.max continuous_id).add continuous_const).continuousAt
  have heq : (Icc 0 T ×ˢ (univ : Set ℝ)) \
      {w : ℝ × ℝ | w.1 ∈ Ioc 0 T ∧ xLevel α r s p q κ L 1 (w.1 + tBar) < w.2} =
      ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) ∪
        ((Icc 0 T ×ˢ (univ : Set ℝ)) ∩ {w : ℝ × ℝ | w.2 ≤ g w.1}) := by
    ext ⟨t, x⟩
    simp only [Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioc, mem_univ, and_true,
      mem_union, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hnot⟩
      by_cases ht0 : 0 < t
      · right
        refine ⟨ht, ?_⟩
        dsimp [g]; rw [max_eq_right ht.1]
        by_contra hlt; exact hnot ⟨⟨ht0, ht.2⟩, not_le.mp hlt⟩
      · left; exact le_antisymm (not_lt.mp ht0) ht.1
    · rintro (rfl | ⟨ht, hle⟩)
      · exact ⟨⟨le_rfl, hT.le⟩, fun h ↦ lt_irrefl 0 h.1.1⟩
      · dsimp [g] at hle; rw [max_eq_right ht.1] at hle
        exact ⟨ht, fun h ↦ not_lt_of_ge hle h.2⟩
  rw [heq]
  exact (isClosed_singleton.prod isClosed_univ).union
    ((isClosed_Icc.prod isClosed_univ).inter
      (isClosed_le continuous_snd (hg_cont.comp continuous_fst)))

/-- Classical-to-viscosity super-solution bridge for time-shifted `psiTrunc`: on
`Ω = {(t, x) | t ∈ (0, T] ∧ x₁(t + t̄) < x}`, the function
`(t, x) ↦ psiTrunc α r s p q κ L (t + t̄) x` is a viscosity super-solution whenever the classical
super-solution PDE inequality holds for all `t ≥ t̄` and `x > x₁(t)`. -/
theorem isNonlocalViscositySupersolOn_psiTrunc_shift
    {J f : ℝ → ℝ} {α r s p q κ L tBar T : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (h : IsExpUpperAdmissible α r s p q κ L)
    (htBar : tStar α r ≤ tBar)
    (hpde : ∀ t ≥ tBar, ∀ x > xLevel α r s p q κ L 1 t,
      0 ≤ deriv (fun τ ↦ psiTrunc α r s p q κ L τ x) t -
        nonlocalPVOp J (psiTrunc α r s p q κ L t) x -
        f (psiTrunc α r s p q κ L t x)) :
    IsNonlocalViscositySupersolOn J f T
      {w : ℝ × ℝ | w.1 ∈ Ioc 0 T ∧ xLevel α r s p q κ L 1 (w.1 + tBar) < w.2}
      (fun t x ↦ psiTrunc α r s p q κ L (t + tBar) x) := by
  have hshift_cont : Continuous (fun w : ℝ × ℝ ↦ (w.1 + tBar, w.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hlsc : LowerSemicontinuousOn
      (Function.uncurry fun t x ↦ psiTrunc α r s p q κ L (t + tBar) x)
      (Icc 0 T ×ˢ univ) :=
    ((continuousOn_psiTrunc h).comp hshift_cont.continuousOn fun w hw ↦
      ⟨by change tStar α r ≤ w.1 + tBar; linarith [hw.1.1], trivial⟩).lowerSemicontinuousOn
  refine isNonlocalViscositySupersolOn_of_classical hJ (fun _ hw ↦ ⟨hw.1, trivial⟩) hlsc
    ⟨1, fun t ht x ↦ by
      have ht' : tStar α r ≤ t + tBar := by linarith [ht.1]
      rw [abs_of_pos (psiTrunc_pos α r s p q κ L (t + tBar) x)]
      exact psiTrunc_le_one h ht' x⟩
    (fun t ht ↦ (continuous_psiTrunc_x h (by linarith [ht.1])).aestronglyMeasurable)
    (fun t₀ x₀ hmem ↦ by
      have ht' : tStar α r ≤ t₀ + tBar := by linarith [hmem.1.1]
      have hd := hasDerivAt_psiTrunc_t_of_gt h ht' hmem.2
      exact (hd.comp t₀ ((hasDerivAt_id t₀).add_const tBar)).differentiableAt)
    (fun t₀ x₀ hmem ↦ by
      have ht' : tStar α r ≤ t₀ + tBar := by linarith [hmem.1.1]
      let η : ℝ := (x₀ - xLevel α r s p q κ L 1 (t₀ + tBar)) / 2
      have hη : 0 < η := half_pos (sub_pos.mpr hmem.2)
      refine ⟨η, hη, ?_⟩
      have hsub : Icc (x₀ - η) (x₀ + η) ⊆ Ioi (xLevel α r s p q κ L 1 (t₀ + tBar)) := fun z hz ↦ by
        change xLevel α r s p q κ L 1 (t₀ + tBar) < z; dsimp [η] at hz; linarith [hz.1, hmem.2]
      exact ((contDiffOn_psi_x h ht').mono hsub).congr fun z hz ↦ psiTrunc_of_ge (hsub hz).le)
    (fun t₀ x₀ hmem ↦ by
      have ht' : tStar α r ≤ t₀ + tBar := by linarith [hmem.1.1]
      have hdt : deriv (fun τ ↦ psiTrunc α r s p q κ L (τ + tBar) x₀) t₀ =
          deriv (fun τ ↦ psiTrunc α r s p q κ L τ x₀) (t₀ + tBar) :=
        deriv_comp_add_const (fun τ ↦ psiTrunc α r s p q κ L τ x₀) tBar t₀
      have hmem01 : psiTrunc α r s p q κ L (t₀ + tBar) x₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨(psiTrunc_pos α r s p q κ L (t₀ + tBar) x₀).le, psiTrunc_le_one h ht' x₀⟩
      rw [hdt, reactionExt_of_mem_Icc f hmem01]
      exact hpde (t₀ + tBar) (by linarith [hmem.1.1]) x₀ hmem.2)

/-! ### Section 3: Initial-Data Domination Helpers -/

/-- When the cutoff satisfies `a ≤ L`, any front-like initial datum `u₀` vanishing on `[a, ∞)` is
dominated pointwise by `psiTrunc α r s p q κ L t` for every `t ≥ t⋆`. -/
theorem psiTrunc_ge_initial_of_le_L {u₀ : ℝ → ℝ} {α r s p q κ L t a : ℝ}
    (hu₀ : IsFrontInitialData u₀ a) (h : IsExpUpperAdmissible α r s p q κ L)
    (ht : tStar α r ≤ t) (haL : a ≤ L) (x : ℝ) :
    u₀ x ≤ psiTrunc α r s p q κ L t x := by
  by_cases hx : x < a
  · have hlt : x < xLevel α r s p q κ L 1 t :=
      (hx.trans_le haL).trans (xLevel_gt_L h one_mem_Ioc_two ht)
    rw [psiTrunc_of_lt hlt]
    exact hu₀.le_one x
  · rw [hu₀.eq_zero_of_le (not_lt.mp hx)]
    exact (psiTrunc_pos α r s p q κ L t x).le

/-- Spatial-shift domination helper: for any front-like initial datum `u₀` vanishing on `[a, ∞)` and
any shift `h₀ ≥ a - L`, `u₀ x ≤ psiTrunc α r s p q κ L t (x - h₀)` for all `x ∈ ℝ`. -/
theorem psiTrunc_shift_ge_initial {u₀ : ℝ → ℝ} {α r s p q κ L t a h₀ : ℝ}
    (hu₀ : IsFrontInitialData u₀ a) (h : IsExpUpperAdmissible α r s p q κ L)
    (ht : tStar α r ≤ t) (hh₀ : a - L ≤ h₀) (x : ℝ) :
    u₀ x ≤ psiTrunc α r s p q κ L t (x - h₀) := by
  by_cases hx : x < a
  · have hlt : x - h₀ < xLevel α r s p q κ L 1 t :=
      (by linarith : x - h₀ < L).trans (xLevel_gt_L h one_mem_Ioc_two ht)
    rw [psiTrunc_of_lt hlt]
    exact hu₀.le_one x
  · rw [hu₀.eq_zero_of_le (not_lt.mp hx)]
    exact (psiTrunc_pos α r s p q κ L t (x - h₀)).le

end Papers.arxiv_2412_06505.ExpUpper
end
