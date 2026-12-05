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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Acceleration Upper-Bound ODE Profile

Formalizes the admissible parameter regime, initial algebraic-logarithmic profile `v₀`, spatial
inverse `v₀⁻¹`, ODE profile `ψ`, moving level curves `x_Λ(t)`, truncated super-solution `Ψ`,
asymptotic estimates for `v₀⁻¹`, `v₀' ∘ v₀⁻¹`, and `x_Λ(t)`, and basic positivity and monotonicity
properties of `ψ` from Section 4.1.1 (lines 1764–1810, 1842–1854) and Appendix B.1 (lines
3182–3241, 3261–3270) of `main-arxiv.tex` (`arXiv:2412.06505v1`).

Derivative formulas, spatial convexity and log-convexity, derivative bounds, and multiplicative
shift estimates for `ψ` are proved in `Papers.«arxiv-2412.06505».ExpUpperEstimates`.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».ExpUpper`:

* `IsExpUpperAdmissible`, `cL`, `v0`, `v0Inv`, `tStar`, `psi`, `xLevel`, `cAlpha`, `psiTrunc`:
  admissible parameter regime, normalization constant `C_L`, initial profile `v₀`, spatial inverse
  `v₀⁻¹`, starting time `t⋆`, ODE profile `ψ`, moving level curve `x_Λ`, shift constant `C_α`, and
  truncated profile `Ψ`.
* `v0Inv_asymp`, `deriv_v0_comp_v0Inv_asymp_Ioo`, `deriv_v0_comp_v0Inv_asymp_Ioc_half`,
  `not_exists_deriv_v0_comp_v0Inv_asymp_Ioo`: asymptotic estimates for `v₀⁻¹` and `v₀' ∘ v₀⁻¹` and
  counterexample to the literal `(0, 1)` lower bound.
* `psi_xLevel_eq`, `xLevel_asymp`, `xLevel_sub_xLevel_asymp`: level-curve identity, growth rate,
  and separation rate.
* `psi_ge_mul_v0`, `psi_ge_v0`, `monotoneOn_psi_t`, `antitoneOn_psi_x`: comparison with `v₀` and
  monotonicity of `ψ` in `t` and `x`.

## Source correspondence

* Section 4.1.1 (`lines 1764–1781, 1793–1796, 1842–1854`): `IsExpUpperAdmissible`,
  `exists_L_isExpUpperAdmissible`, `cL`, `v0`, `v0Inv`, `tStar`, `psi`, `xLevel`, `cAlpha`,
  `psiTrunc` (`\eqref{um2}`).
* Lemma `\ref{epubl1}` Part I (`lines 1783–1791`; proof in Appendix B.1, `lines 3188–3205`):
  `v0Inv_bounds`, `v0Inv_asymp` (`\eqref{xysim}`), `deriv_v0_comp_v0Inv_asymp_Ioo`,
  `deriv_v0_comp_v0Inv_asymp_Ioc_half`, `not_exists_deriv_v0_comp_v0Inv_asymp_Ioo`
  (`\eqref{esubv'vi}`).
* Lemma `\ref{epubl1}` Part II (`lines 1792–1805`; proof in Appendix B.1, `lines 3209–3231`):
  `xLevel_gt_L`, `psi_xLevel_eq`, `strictAntiOn_xLevel_level`, `strictMonoOn_xLevel_t`,
  `xLevel_asymp` (`\eqref{esubxte}`), `xLevel_sub_xLevel_asymp` (`\eqref{esubfl}`).
* Lemma `\ref{esuble1}` well-posedness and monotonicity (`lines 1808–1809`; Appendix B.1,
  `lines 3236–3270`): `psiRadicand_pos_of_xLevel_le`, `psi_le_of_xLevel_le`, `psi_ge_mul_v0`,
  `psi_ge_v0`, `monotoneOn_psi_t`, `antitoneOn_psi_x`.

## Formalization notes

1. `\label{epubl1}` Part I (`\eqref{esubv'vi}`, lines 1790 and 3203):
   `(v_0' ∘ v_0⁻¹)(y) ≍ - y^{1 + 1/(2s)} (ln y⁻¹)^{-q/(2s)}` is stated on `(0, 1)`, but
   `(ln y⁻¹)^{-q/(2s)} → +∞` as `y → 1⁻` while `-(v_0' ∘ v_0⁻¹)(y) ≤ 2s / L`
   (`not_exists_deriv_v0_comp_v0Inv_asymp_Ioo`). Retaining `ln L - (1/(2s)) ln y` holds uniformly
   on `(0, 1)` (`deriv_v0_comp_v0Inv_asymp_Ioo`), and the `ln y⁻¹` form holds on `(0, 1/2]`
   (`deriv_v0_comp_v0Inv_asymp_Ioc_half`).
-/

public section

namespace Papers.arxiv_2412_06505.ExpUpper

open Set Filter
open scoped Topology

/-! ### Section 1: Parameter regime and profile definitions -/

/-- Admissible parameter regime for the exponential-acceleration upper-bound ODE profile:
`α, r, s, p, q > 0`, `e ≤ κ`, `e² ≤ L`, and `2 q ≤ s ln L`. -/
def IsExpUpperAdmissible (α r s p q κ L : ℝ) : Prop :=
  0 < α ∧ 0 < r ∧ 0 < s ∧ 0 < p ∧ 0 < q ∧
    Real.exp 1 ≤ κ ∧ Real.exp 2 ≤ L ∧ 2 * q ≤ s * Real.log L

theorem isExpUpperAdmissible_def (α r s p q κ L : ℝ) :
    IsExpUpperAdmissible α r s p q κ L ↔
      0 < α ∧ 0 < r ∧ 0 < s ∧ 0 < p ∧ 0 < q ∧
        Real.exp 1 ≤ κ ∧ Real.exp 2 ≤ L ∧ 2 * q ≤ s * Real.log L := by rfl

@[simp, grind =]
theorem isExpUpperAdmissible_iff {α r s p q κ L : ℝ} :
    IsExpUpperAdmissible α r s p q κ L ↔
      0 < α ∧ 0 < r ∧ 0 < s ∧ 0 < p ∧ 0 < q ∧
        Real.exp 1 ≤ κ ∧ Real.exp 2 ≤ L ∧ 2 * q ≤ s * Real.log L := by rfl

namespace IsExpUpperAdmissible
variable {α r s p q κ L : ℝ}
theorem alpha_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < α := h.1
theorem r_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < r := h.2.1
theorem s_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < s := h.2.2.1
theorem p_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < p := h.2.2.2.1
theorem q_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < q := h.2.2.2.2.1
theorem exp_one_le_kappa (h : IsExpUpperAdmissible α r s p q κ L) : Real.exp 1 ≤ κ :=
  h.2.2.2.2.2.1
theorem exp_two_le_L (h : IsExpUpperAdmissible α r s p q κ L) : Real.exp 2 ≤ L :=
  h.2.2.2.2.2.2.1
theorem two_mul_q_le (h : IsExpUpperAdmissible α r s p q κ L) : 2 * q ≤ s * Real.log L :=
  h.2.2.2.2.2.2.2
theorem kappa_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < κ :=
  (Real.exp_pos 1).trans_le h.exp_one_le_kappa
theorem one_lt_L (h : IsExpUpperAdmissible α r s p q κ L) : 1 < L :=
  (Real.one_lt_exp_iff.mpr two_pos).trans_le h.exp_two_le_L
theorem L_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < L := zero_lt_one.trans h.one_lt_L
theorem two_le_log_L (h : IsExpUpperAdmissible α r s p q κ L) : 2 ≤ Real.log L := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h.exp_two_le_L
theorem log_L_pos (h : IsExpUpperAdmissible α r s p q κ L) : 0 < Real.log L :=
  two_pos.trans_le h.two_le_log_L
/-- Increasing the amplitude `κ` preserves `IsExpUpperAdmissible`. -/
theorem of_kappa_le {κ' : ℝ} (h : IsExpUpperAdmissible α r s p q κ L) (hκ : κ ≤ κ') :
    IsExpUpperAdmissible α r s p q κ' L :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.exp_one_le_kappa.trans hκ, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩
end IsExpUpperAdmissible

/-- Existence of an admissible cutoff `L ≥ a` for any positive parameters `α, r, s, p, q > 0`
and `κ ≥ e`. -/
theorem exists_L_isExpUpperAdmissible {α r s p q κ : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (hκ : Real.exp 1 ≤ κ) (a : ℝ) :
    ∃ L, a ≤ L ∧ IsExpUpperAdmissible α r s p q κ L := by
  refine ⟨max a (Real.exp (max 2 (2 * q / s))), le_max_left _ _, hα, hr, hs, hp, hq, hκ, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (le_max_left _ _)).trans (le_max_right _ _)
  · have hLogGe : max 2 (2 * q / s) ≤ Real.log (max a (Real.exp (max 2 (2 * q / s)))) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hLogGe) hs.le
    rwa [mul_div_cancel₀ _ hs.ne'] at hmul

/-- Normalization factor `C_L = L^(2s) / (ln L)^q` making `v₀(L) = 1`. -/
noncomputable def cL (s q L : ℝ) : ℝ := L ^ (2 * s) / Real.log L ^ q
theorem cL_def (s q L : ℝ) : cL s q L = L ^ (2 * s) / Real.log L ^ q := by rfl

/-- Initial algebraic-logarithmic profile `v₀(x)` equal to `1` for `x < L` and
`C_L (ln x)^q / x^(2s)` for `x ≥ L`. -/
noncomputable def v0 (s q L x : ℝ) : ℝ :=
  if x < L then 1 else cL s q L * Real.log x ^ q / x ^ (2 * s)
theorem v0_def (s q L x : ℝ) :
    v0 s q L x = if x < L then 1 else cL s q L * Real.log x ^ q / x ^ (2 * s) := by rfl

/-- Evaluation `v₀(x) = 1` below the cutoff `L`. -/
theorem v0_of_lt {s q L x : ℝ} (hx : x < L) : v0 s q L x = 1 := by unfold v0; split_ifs; · rfl

/-- Evaluation `v₀(x) = C_L (ln x)^q / x^(2s)` at or above the cutoff `L`. -/
theorem v0_of_ge {s q L x : ℝ} (hx : L ≤ x) :
    v0 s q L x = cL s q L * Real.log x ^ q / x ^ (2 * s) := by
  unfold v0; split_ifs with hlt
  · exact absurd hx (not_le.mpr hlt)
  · rfl

@[simp, grind =] theorem v0_self {s q L : ℝ} (hL : 1 < L) : v0 s q L L = 1 := by
  rw [v0_of_ge le_rfl, cL_def]
  have h1 : L ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans hL) _).ne'
  have h2 : Real.log L ^ q ≠ 0 := (Real.rpow_pos_of_pos (Real.log_pos hL) _).ne'
  field_simp

/-- Spatial inverse `v₀⁻¹ : ℝ → ℝ` of `v₀` on `[L, ∞)`. -/
noncomputable def v0Inv (s q L : ℝ) : ℝ → ℝ := Function.invFunOn (v0 s q L) (Ici L)
theorem v0Inv_def (s q L y : ℝ) : v0Inv s q L y = Function.invFunOn (v0 s q L) (Ici L) y := by rfl

/-- Starting time `t⋆ = 1 / (r (α + 1))` of the exponential upper-bound profile. -/
noncomputable def tStar (α r : ℝ) : ℝ := 1 / (r * (α + 1))
theorem tStar_def (α r : ℝ) : tStar α r = 1 / (r * (α + 1)) := by rfl

/-- Exponential-acceleration upper-bound ODE profile `ψ(t, x)`. -/
noncomputable def psi (α r s p q κ L t x : ℝ) : ℝ :=
  Real.exp (1 - ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
    r * (α + 1) * t) ^ (1 / (α + 1)))
theorem psi_def (α r s p q κ L t x : ℝ) :
    psi α r s p q κ L t x =
      Real.exp (1 - ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
        r * (α + 1) * t) ^ (1 / (α + 1))) := by rfl

/-- Moving level-set position `x_Λ(t)` solving `ψ(t, x_Λ(t)) = Λ`. -/
noncomputable def xLevel (α r s p q κ L Λ t : ℝ) : ℝ :=
  v0Inv s q L ((1 + κ * t ^ p)⁻¹ *
    Real.exp (1 - (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))))
theorem xLevel_def (α r s p q κ L Λ t : ℝ) :
    xLevel α r s p q κ L Λ t =
      v0Inv s q L ((1 + κ * t ^ p)⁻¹ *
        Real.exp (1 - (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)))) := by rfl

/-- Constant `C_α = 4 α (α + 1) (2s)^(2α + 2)` in the multiplicative shift bound for `ψ`. -/
noncomputable def cAlpha (α s : ℝ) : ℝ := 4 * α * (α + 1) * (2 * s) ^ (2 * α + 2)
theorem cAlpha_def (α s : ℝ) : cAlpha α s = 4 * α * (α + 1) * (2 * s) ^ (2 * α + 2) := by rfl

/-- Truncated global super-solution profile `Ψ(t, x) = 1` for `x < x₁(t)` and `ψ(t, x)` for
`x ≥ x₁(t)`. -/
noncomputable def psiTrunc (α r s p q κ L t x : ℝ) : ℝ :=
  if x < xLevel α r s p q κ L 1 t then 1 else psi α r s p q κ L t x
theorem psiTrunc_def (α r s p q κ L t x : ℝ) :
    psiTrunc α r s p q κ L t x =
      if x < xLevel α r s p q κ L 1 t then 1 else psi α r s p q κ L t x := by rfl

/-- Evaluation `Ψ(t, x) = 1` to the left of the level curve `x₁(t)`. -/
theorem psiTrunc_of_lt {α r s p q κ L t x : ℝ} (hx : x < xLevel α r s p q κ L 1 t) :
    psiTrunc α r s p q κ L t x = 1 := by unfold psiTrunc; split_ifs; · rfl

/-- Evaluation `Ψ(t, x) = ψ(t, x)` at or to the right of the level curve `x₁(t)`. -/
theorem psiTrunc_of_ge {α r s p q κ L t x : ℝ} (hx : xLevel α r s p q κ L 1 t ≤ x) :
    psiTrunc α r s p q κ L t x = psi α r s p q κ L t x := by
  unfold psiTrunc; split_ifs with hlt
  · exact absurd hx (not_le.mpr hlt)
  · rfl

/-! ### Section 2: Elementary analytic helpers -/

private lemma one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have hlt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  have hlog : Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos hlt
  rw [Real.log_exp] at hlog; linarith

private lemma one_sub_log_pos_of_le_two {Λ : ℝ} (h0 : 0 < Λ) (h2 : Λ ≤ 2) :
    0 < 1 - Real.log Λ := by linarith [Real.log_le_log h0 h2, one_sub_log_two_pos]

private lemma rpow_log_div_self_le {m x : ℝ} (hm : 0 < m) (hx : 1 ≤ x) :
    Real.log x ^ m / x ≤ m ^ m := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog_le : Real.log x ≤ m * x ^ (1 / m) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / m))
    rw [Real.log_rpow hx0] at h1
    have h2 : 1 / m * Real.log x ≤ x ^ (1 / m) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hm.le
    rwa [← mul_assoc, mul_one_div_cancel hm.ne', one_mul] at h3
  have hrpow_le := Real.rpow_le_rpow (Real.log_nonneg hx) hlog_le hm.le
  rw [Real.mul_rpow hm.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
    one_div_mul_cancel hm.ne', Real.rpow_one] at hrpow_le
  exact (div_le_iff₀ hx0).mpr hrpow_le

private lemma exists_asymp_const_of_bounds {ι : Type*} {S : Set ι} {f g : ι → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hg : ∀ a ∈ S, 0 ≤ g a)
    (hbounds : ∀ a ∈ S, c₁ * g a ≤ f a ∧ f a ≤ c₂ * g a) :
    ∃ C > 0, ∀ a ∈ S, C * g a ≤ f a ∧ f a ≤ C⁻¹ * g a := by
  refine ⟨min c₁ c₂⁻¹, lt_min hc₁ (inv_pos.mpr hc₂), fun a ha ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg a ha)).trans (hbounds a ha).1
  · have hinv : c₂ ≤ (min c₁ c₂⁻¹)⁻¹ :=
      (le_inv_comm₀ hc₂ (lt_min hc₁ (inv_pos.mpr hc₂))).mpr (min_le_right _ _)
    exact (hbounds a ha).2.trans (mul_le_mul_of_nonneg_right hinv (hg a ha))

/-! ### Section 3: Initial profile `v₀` and spatial inverse `v₀⁻¹` -/

/-- Positivity of `C_L` for `L > 1`. -/
theorem cL_pos {s q L : ℝ} (hL : 1 < L) : 0 < cL s q L := by
  rw [cL_def]; exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hL) _)
    (Real.rpow_pos_of_pos (Real.log_pos hL) _)

/-- Positivity of the starting time `t⋆` for `α > 0` and `r > 0`. -/
theorem tStar_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) : 0 < tStar α r := by
  rw [tStar_def]; positivity

/-- Positivity of the shift constant `C_α` for `α > 0` and `s > 0`. -/
theorem cAlpha_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) : 0 < cAlpha α s := by
  rw [cAlpha_def]; positivity

private lemma continuousAt_v0Right {s q L x : ℝ} (hx : 1 < x) :
    ContinuousAt (fun z ↦ cL s q L * Real.log z ^ q / z ^ (2 * s)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  refine ContinuousAt.div (ContinuousAt.mul continuousAt_const ?_) ?_
    (Real.rpow_pos_of_pos hx0 _).ne'
  · exact (Real.continuousAt_log hx0.ne').rpow_const (Or.inl (Real.log_pos hx).ne')
  · exact continuousAt_id.rpow_const (Or.inl hx0.ne')

/-- Continuity of `v₀` on all of `ℝ` when `1 < L`. -/
theorem continuous_v0 {s q L : ℝ} (hL : 1 < L) : Continuous (v0 s q L) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x L with hx | heq | hx
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with z hz using (v0_of_lt hz).symm
  · subst x; rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr (fun z hz ↦ ?_) (v0_self hL),
      (continuousAt_v0Right (s := s) (q := q) (L := L) hL).continuousWithinAt.congr
        (fun z hz ↦ v0_of_ge hz) (v0_of_ge le_rfl)⟩
    rcases lt_or_eq_of_le hz with hlt | rfl
    · exact v0_of_lt hlt
    · exact v0_self hL
  · refine (continuousAt_v0Right (s := s) (q := q) (L := L) (hL.trans hx)).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz using (v0_of_ge hz.le).symm

private lemma hasDerivAt_v0Right {s q L x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun z ↦ cL s q L * Real.log z ^ q / z ^ (2 * s))
      (cL s q L * (-2 * s + q / Real.log x) * Real.log x ^ q / x ^ (2 * s + 1)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx; have hlog : 0 < Real.log x := Real.log_pos hx
  have hd_log : HasDerivAt (fun z ↦ Real.log z ^ q) (q * Real.log x ^ (q - 1) * x⁻¹) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_log hx0.ne').rpow_const (p := q) (Or.inl hlog.ne')
  have hd_den : HasDerivAt (fun z ↦ z ^ (2 * s)) (2 * s * x ^ (2 * s - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := 2 * s) (Or.inl hx0.ne')
  refine ((hd_log.const_mul (cL s q L)).div hd_den
    (Real.rpow_pos_of_pos hx0 _).ne').congr_deriv ?_
  rw [Real.rpow_sub hlog q 1, Real.rpow_sub hx0 (2 * s) 1, Real.rpow_add hx0 (2 * s) 1, sq]
  repeat rw [Real.rpow_one]
  have hx_ne : x ≠ 0 := hx0.ne'; have hlog_ne : Real.log x ≠ 0 := hlog.ne'
  have hx2s_ne : x ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  field_simp; ring

/-- Exact derivative of `v₀` on `(L, ∞)`. -/
theorem hasDerivAt_v0 {s q L x : ℝ} (hL : 1 < L) (hx : L < x) :
    HasDerivAt (v0 s q L)
      (cL s q L * (-2 * s + q / Real.log x) * Real.log x ^ q / x ^ (2 * s + 1)) x := by
  refine (hasDerivAt_v0Right (hL.trans hx)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz using v0_of_ge hz.le

/-- Formula for `deriv (v0 s q L) x` on `(L, ∞)`. -/
theorem deriv_v0_of_gt {s q L x : ℝ} (hL : 1 < L) (hx : L < x) :
    deriv (v0 s q L) x =
      cL s q L * (-2 * s + q / Real.log x) * Real.log x ^ q / x ^ (2 * s + 1) :=
  (hasDerivAt_v0 hL hx).deriv

/-- Logarithmic derivative `v₀'(x) / v₀(x) = (-2s + q / ln x) / x` on `(L, ∞)`. -/
theorem deriv_v0_div_v0 {s q L x : ℝ} (hL : 1 < L) (hx : L < x) :
    deriv (v0 s q L) x / v0 s q L x = (-2 * s + q / Real.log x) / x := by
  have hx1 : 1 < x := hL.trans hx; have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [deriv_v0_of_gt hL hx, v0_of_ge hx.le, Real.rpow_add hx0 (2 * s) 1, Real.rpow_one]
  have hcL : cL s q L ≠ 0 := (cL_pos hL).ne'
  have hlogq : Real.log x ^ q ≠ 0 := (Real.rpow_pos_of_pos (Real.log_pos hx1) _).ne'
  have hx2s : x ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'; have hxne : x ≠ 0 := hx0.ne'
  field_simp

private lemma neg_two_s_add_q_div_log_bounds {s q L x : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hx : L ≤ x) :
    -2 * s < -2 * s + q / Real.log x ∧ -2 * s + q / Real.log x ≤ -s := by
  have hlogL : 2 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hL
  have hlogx : Real.log L ≤ Real.log x := Real.log_le_log ((Real.exp_pos 2).trans_le hL) hx
  have hlogx_pos : 0 < Real.log x := two_pos.trans_le (hlogL.trans hlogx)
  refine ⟨by linarith [div_pos hq hlogx_pos], ?_⟩
  have hdiv : q / Real.log x ≤ s / 2 := by
    rw [div_le_div_iff₀ hlogx_pos two_pos]
    calc q * 2 = 2 * q := by ring
      _ ≤ s * Real.log L := hqL
      _ ≤ s * Real.log x := mul_le_mul_of_nonneg_left hlogx hs.le
  linarith

/-- Two-sided logarithmic-derivative bounds `-2s / x < v₀'(x) / v₀(x) ≤ -s / x` on `(L, ∞)`. -/
theorem deriv_v0_div_v0_bounds {s q L x : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hx : L < x) :
    -2 * s / x < deriv (v0 s q L) x / v0 s q L x ∧
      deriv (v0 s q L) x / v0 s q L x ≤ -s / x := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  have hx0 : 0 < x := (zero_lt_one.trans hL1).trans hx
  have hb := neg_two_s_add_q_div_log_bounds hs hq hL hqL hx.le
  rw [deriv_v0_div_v0 hL1 hx]
  exact ⟨div_lt_div_of_pos_right hb.1 hx0, div_le_div_of_nonneg_right hb.2 hx0.le⟩

/-- Strict antitonicity of `v₀` on `[L, ∞)`. -/
theorem strictAntiOn_v0 {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) :
    StrictAntiOn (v0 s q L) (Ici L) := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  refine strictAntiOn_of_deriv_neg (convex_Ici L) (continuous_v0 hL1).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx; rw [deriv_v0_of_gt hL1 hx]
  have hx1 : 1 < x := hL1.trans hx
  have hcoef : -2 * s + q / Real.log x < 0 := by
    linarith [(neg_two_s_add_q_div_log_bounds hs hq hL hqL hx.le).2]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (cL_pos hL1) hcoef)
    (Real.rpow_pos_of_pos (Real.log_pos hx1) _)) (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _)

/-- Global antitonicity of `v₀` on `ℝ`. -/
theorem antitone_v0 {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) : Antitone (v0 s q L) := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  have hanti := (strictAntiOn_v0 hs hq hL hqL).antitoneOn
  intro x y hxy; rcases lt_or_ge x L with hx | hx
  · rw [v0_of_lt hx]; rcases lt_or_ge y L with hy | hy
    · rw [v0_of_lt hy]
    · rw [← v0_self (s := s) (q := q) hL1]; exact hanti self_mem_Ici hy hy
  · exact hanti hx (hx.trans hxy) hxy

/-- Global positivity `0 < v₀(x)` on `ℝ` when `1 < L`. -/
theorem v0_pos {s q L : ℝ} (hL : 1 < L) (x : ℝ) : 0 < v0 s q L x := by
  rcases lt_or_ge x L with hx | hx
  · rw [v0_of_lt hx]; exact one_pos
  · rw [v0_of_ge hx]; have hx1 : 1 < x := hL.trans_le hx
    exact div_pos (mul_pos (cL_pos hL) (Real.rpow_pos_of_pos (Real.log_pos hx1) _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _)

/-- Global upper bound `v₀(x) ≤ 1` on `ℝ`. -/
theorem v0_le_one {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (x : ℝ) : v0 s q L x ≤ 1 := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  rcases lt_or_ge x L with hx | hx
  · rw [v0_of_lt hx]
  · rw [← v0_self (s := s) (q := q) hL1]; exact antitone_v0 hs hq hL hqL hx

/-- Strict upper bound `v₀(x) < 1` for `x > L`. -/
theorem v0_lt_one_of_gt {s q L x : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hx : L < x) : v0 s q L x < 1 := by
  rw [← v0_self (s := s) (q := q) ((Real.one_lt_exp_iff.mpr two_pos).trans_le hL)]
  exact strictAntiOn_v0 hs hq hL hqL self_mem_Ici hx.le hx

/-- Spatial decay `v₀(x) → 0` as `x → +∞`. -/
theorem tendsto_v0_atTop {s q L : ℝ} (hs : 0 < s) (hq : 0 < q) (hL : 1 < L) :
    Tendsto (v0 s q L) atTop (𝓝 0) := by
  have hzero : Tendsto (fun x : ℝ ↦ cL s q L * (q / s) ^ q * x ^ (-s)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hs).const_mul (cL s q L * (q / s) ^ q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun x ↦ (v0_pos hL x).le) ?_
  filter_upwards [eventually_ge_atTop L] with x hx; rw [v0_of_ge hx]
  have hx1 : 1 ≤ x := hL.le.trans hx; have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxs_pos : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
  have hlog_bound := rpow_log_div_self_le hq (Real.one_le_rpow hx1 hs.le)
  rw [Real.log_rpow hx0, Real.mul_rpow hs.le (Real.log_nonneg hx1)] at hlog_bound
  have hlogq_le : Real.log x ^ q ≤ (q / s) ^ q * x ^ s := by
    rw [Real.div_rpow hq.le hs.le, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hs q)]
    linarith [(div_le_iff₀ hxs_pos).mp hlog_bound]
  have hx2s : x ^ (2 * s) = x ^ s * x ^ s := by rw [← Real.rpow_add hx0]; ring_nf
  calc cL s q L * Real.log x ^ q / x ^ (2 * s)
      ≤ cL s q L * ((q / s) ^ q * x ^ s) / (x ^ s * x ^ s) := by
        rw [hx2s]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogq_le (cL_pos hL).le) (by positivity)
    _ = cL s q L * (q / s) ^ q * x ^ (-s) := by
        rw [Real.rpow_neg hx0.le]; have : x ^ s ≠ 0 := hxs_pos.ne'; field_simp

/-- `v₀` maps `[L, ∞)` bijectively onto `(0, 1]`. -/
theorem bijOn_v0 {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) :
    BijOn (v0 s q L) (Ici L) (Ioc 0 1) := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  refine ⟨fun x _ ↦ ⟨v0_pos hL1 x, v0_le_one hs hq hL hqL x⟩,
    (strictAntiOn_v0 hs hq hL hqL).injOn, fun y ⟨hy0, hy1⟩ ↦ ?_⟩
  rcases (((tendsto_v0_atTop hs hq hL1).eventually (gt_mem_nhds hy0)).and
    (eventually_ge_atTop L)).exists with ⟨M, hMy, hML⟩
  have hmem : y ∈ Icc (v0 s q L M) (v0 s q L L) := by rw [v0_self hL1]; exact ⟨hMy.le, hy1⟩
  rcases intermediate_value_Icc' hML (continuous_v0 hL1).continuousOn hmem with ⟨x, hx, hxy⟩
  exact ⟨x, hx.1, hxy⟩

/-- `v₀` maps `(L, ∞)` bijectively onto `(0, 1)`. -/
theorem bijOn_v0_Ioi {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) :
    BijOn (v0 s q L) (Ioi L) (Ioo 0 1) := by
  have hbij := bijOn_v0 hs hq hL hqL
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  refine ⟨fun x hx ↦ ⟨v0_pos hL1 x, v0_lt_one_of_gt hs hq hL hqL hx⟩,
    hbij.injOn.mono Ioi_subset_Ici_self, fun y ⟨hy0, hy1⟩ ↦ ?_⟩
  rcases hbij.surjOn ⟨hy0, hy1.le⟩ with ⟨x, hx, rfl⟩
  refine ⟨x, lt_of_le_of_ne hx ?_, rfl⟩
  rintro rfl; rw [v0_self hL1] at hy1; exact lt_irrefl _ hy1

/-- Left-inverse identity `v₀⁻¹(v₀(x)) = x` on `[L, ∞)`. -/
theorem v0Inv_v0 {s q L x : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hx : L ≤ x) :
    v0Inv s q L (v0 s q L x) = x := (bijOn_v0 hs hq hL hqL).invOn_invFunOn.1 hx

/-- Right-inverse identity `v₀(v₀⁻¹(y)) = y` on `(0, 1]`. -/
theorem v0_v0Inv {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioc 0 1) :
    v0 s q L (v0Inv s q L y) = y := (bijOn_v0 hs hq hL hqL).invOn_invFunOn.2 hy

/-- Lower bound `L ≤ v₀⁻¹(y)` for `y ∈ (0, 1]`. -/
theorem v0Inv_ge_L {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioc 0 1) :
    L ≤ v0Inv s q L y := (bijOn_v0 hs hq hL hqL).surjOn.mapsTo_invFunOn hy

/-- Endpoint evaluation `v₀⁻¹(1) = L`. -/
theorem v0Inv_one {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) : v0Inv s q L 1 = L := by
  simpa [v0_self ((Real.one_lt_exp_iff.mpr two_pos).trans_le hL)] using
    v0Inv_v0 hs hq hL hqL le_rfl

/-- Strict lower bound `L < v₀⁻¹(y)` for `y ∈ (0, 1)`. -/
theorem v0Inv_gt_L {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioo 0 1) :
    L < v0Inv s q L y := by
  refine lt_of_le_of_ne (v0Inv_ge_L hs hq hL hqL ⟨hy.1, hy.2.le⟩) fun heq ↦ ?_
  have hv := v0_v0Inv hs hq hL hqL ⟨hy.1, hy.2.le⟩
  rw [← heq, v0_self ((Real.one_lt_exp_iff.mpr two_pos).trans_le hL)] at hv
  linarith [hy.2]

/-- Strict antitonicity of `v₀⁻¹` on `(0, 1]`. -/
theorem strictAntiOn_v0Inv {s q L : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) :
    StrictAntiOn (v0Inv s q L) (Ioc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂; by_contra! hle
  have hv := (strictAntiOn_v0 hs hq hL hqL).antitoneOn
    (v0Inv_ge_L hs hq hL hqL hy₁) (v0Inv_ge_L hs hq hL hqL hy₂) hle
  rw [v0_v0Inv hs hq hL hqL hy₁, v0_v0Inv hs hq hL hqL hy₂] at hv; linarith

/-- Continuity of `v₀⁻¹` at every `y ∈ (0, 1)`. -/
theorem continuousAt_v0Inv {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioo 0 1) :
    ContinuousAt (v0Inv s q L) y := by
  have hmono : StrictMonoOn (fun z ↦ -v0Inv s q L z) (Ioo 0 1) :=
    ((strictAntiOn_v0Inv hs hq hL hqL).mono Ioo_subset_Ioc_self).neg
  have himg : (fun z ↦ -v0Inv s q L z) '' Ioo 0 1 = Iio (-L) := by
    ext z; simp only [mem_image, mem_Iio]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ neg_lt_neg (v0Inv_gt_L hs hq hL hqL hw), fun hz ↦ ?_⟩
    have hgt : L < -z := by linarith
    exact ⟨v0 s q L (-z), (bijOn_v0_Ioi hs hq hL hqL).mapsTo hgt,
      by rw [v0Inv_v0 hs hq hL hqL hgt.le, neg_neg]⟩
  have hcont_neg : ContinuousAt (fun z ↦ -v0Inv s q L z) y := by
    refine hmono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hy.1 hy.2) ?_
    rw [himg]; exact Iio_mem_nhds (neg_lt_neg (v0Inv_gt_L hs hq hL hqL hy))
  simpa using hcont_neg.neg

private lemma neg_deriv_v0_v0Inv {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioo 0 1) :
    -deriv (v0 s q L) (v0Inv s q L y) =
      (2 * s - q / Real.log (v0Inv s q L y)) * y / v0Inv s q L y := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  have hdiv := deriv_v0_div_v0 (s := s) (q := q) hL1 (v0Inv_gt_L hs hq hL hqL hy)
  rw [v0_v0Inv hs hq hL hqL ⟨hy.1, hy.2.le⟩, div_eq_iff hy.1.ne'] at hdiv
  linarith [show -(((-2 * s + q / Real.log (v0Inv s q L y)) / v0Inv s q L y) * y) =
    (2 * s - q / Real.log (v0Inv s q L y)) * y / v0Inv s q L y by ring]

/-- Inverse-function derivative `(v₀⁻¹)'(y) = (v₀'(v₀⁻¹(y)))⁻¹` on `(0, 1)`. -/
theorem hasDerivAt_v0Inv {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (v0Inv s q L) (deriv (v0 s q L) (v0Inv s q L y))⁻¹ y := by
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  have hgt : L < v0Inv s q L y := v0Inv_gt_L hs hq hL hqL hy
  have hpos_neg : 0 < -deriv (v0 s q L) (v0Inv s q L y) := by
    rw [neg_deriv_v0_v0Inv hs hq hL hqL hy]
    have hcoef : s ≤ 2 * s - q / Real.log (v0Inv s q L y) := by
      linarith [(neg_two_s_add_q_div_log_bounds hs hq hL hqL hgt.le).2]
    exact div_pos (mul_pos (hs.trans_le hcoef) hy.1) ((zero_lt_one.trans hL1).trans hgt)
  refine HasDerivAt.of_local_left_inverse (continuousAt_v0Inv hs hq hL hqL hy)
    ((hasDerivAt_v0 hL1 hgt).deriv ▸ hasDerivAt_v0 hL1 hgt) (neg_pos.mp hpos_neg).ne ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using v0_v0Inv hs hq hL hqL ⟨hz.1, hz.2.le⟩

/-- Explicit two-sided bounds for `v₀⁻¹(y)` on `(0, 1]`. -/
theorem v0Inv_bounds {s q L y : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hL : Real.exp 2 ≤ L) (hqL : 2 * q ≤ s * Real.log L) (hy : y ∈ Ioc 0 1) :
    cL s q L ^ (1 / (2 * s)) *
        ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) ≤
      v0Inv s q L y ∧
    v0Inv s q L y ≤
      (4 / 3 : ℝ) ^ (q / (2 * s)) * cL s q L ^ (1 / (2 * s)) *
        ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) := by
  set x := v0Inv s q L y; have hxL : L ≤ x := v0Inv_ge_L hs hq hL hqL hy
  have hL1 : 1 < L := (Real.one_lt_exp_iff.mpr two_pos).trans_le hL
  have hL0 : 0 < L := zero_lt_one.trans hL1; have hx0 : 0 < x := hL0.trans_le hxL
  have hlogL : 2 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hL
  have hlogL_pos : 0 < Real.log L := two_pos.trans_le hlogL
  have hlogx_ge : Real.log L ≤ Real.log x := Real.log_le_log hL0 hxL
  have hlogx_pos : 0 < Real.log x := hlogL_pos.trans_le hlogx_ge
  have hy_eq : y = cL s q L * Real.log x ^ q / x ^ (2 * s) := by
    rw [← v0_v0Inv hs hq hL hqL hy, v0_of_ge hxL]
  have hcL_pos : 0 < cL s q L := cL_pos hL1
  set θ := q / (2 * s) * (Real.log (Real.log x / Real.log L) / Real.log x)
  have hlog_y : Real.log L - 1 / (2 * s) * Real.log y = Real.log x * (1 - θ) := by
    dsimp [θ]; rw [hy_eq, cL_def]
    have h1 : L ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
    have h2 : Real.log L ^ q ≠ 0 := (Real.rpow_pos_of_pos hlogL_pos _).ne'
    have h3 : Real.log x ^ q ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
    have h4 : x ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    rw [Real.log_div (mul_ne_zero (div_ne_zero h1 h2) h3) h4,
      Real.log_mul (div_ne_zero h1 h2) h3, Real.log_div h1 h2, Real.log_rpow hL0,
      Real.log_rpow hlogL_pos, Real.log_rpow hlogx_pos, Real.log_rpow hx0,
      Real.log_div hlogx_pos.ne' hlogL_pos.ne']
    have hs_ne : s ≠ 0 := hs.ne'; have hlogx_ne : Real.log x ≠ 0 := hlogx_pos.ne'
    field_simp; ring
  have hθ_nonneg : 0 ≤ θ := mul_nonneg (by positivity)
    (div_nonneg (Real.log_nonneg ((one_le_div hlogL_pos).mpr hlogx_ge)) hlogx_pos.le)
  have hθ_le : θ ≤ 1 / 4 := by
    have hln_le : Real.log (Real.log x / Real.log L) ≤ Real.log x / Real.log L := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hlogx_pos hlogL_pos)]
    have hfrac_le : Real.log (Real.log x / Real.log L) / Real.log x ≤ 1 / Real.log L := by
      rw [div_le_div_iff₀ hlogx_pos hlogL_pos, one_mul]; exact (le_div_iff₀ hlogL_pos).mp hln_le
    calc θ ≤ q / (2 * s) * (1 / Real.log L) := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = q / (2 * s * Real.log L) := by ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hy_rpow : y ^ (1 / (2 * s)) =
      cL s q L ^ (1 / (2 * s)) * Real.log x ^ (q / (2 * s)) / x := by
    rw [hy_eq, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hcL_pos.le (by positivity), ← Real.rpow_mul hlogx_pos.le,
      ← Real.rpow_mul hx0.le, mul_one_div_cancel (by positivity), Real.rpow_one]; ring_nf
  have hbase_eq : cL s q L ^ (1 / (2 * s)) *
      ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) =
      x * (1 - θ) ^ (q / (2 * s)) := by
    rw [hlog_y, Real.mul_rpow hlogx_pos.le (by linarith), hy_rpow]
    have hc1 : cL s q L ^ (1 / (2 * s)) ≠ 0 := (Real.rpow_pos_of_pos hcL_pos _).ne'
    have hc2 : Real.log x ^ (q / (2 * s)) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
    have hxne : x ≠ 0 := hx0.ne'
    field_simp
  have hqs_pos : 0 ≤ q / (2 * s) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hbase_eq]
    have hle1 : (1 - θ) ^ (q / (2 * s)) ≤ 1 := by
      simpa using Real.rpow_le_rpow (by linarith) (by linarith : 1 - θ ≤ 1) hqs_pos
    nlinarith
  · rw [mul_assoc, hbase_eq]
    have hge : (3 / 4 : ℝ) ^ (q / (2 * s)) ≤ (1 - θ) ^ (q / (2 * s)) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hqs_pos
    have hprod : 1 ≤ (4 / 3 : ℝ) ^ (q / (2 * s)) * (1 - θ) ^ (q / (2 * s)) := by
      calc (1 : ℝ) = ((4 / 3 : ℝ) * (3 / 4)) ^ (q / (2 * s)) := by norm_num
        _ = (4 / 3 : ℝ) ^ (q / (2 * s)) * (3 / 4 : ℝ) ^ (q / (2 * s)) :=
            Real.mul_rpow (by norm_num) (by norm_num)
        _ ≤ (4 / 3 : ℝ) ^ (q / (2 * s)) * (1 - θ) ^ (q / (2 * s)) :=
            mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg (by norm_num) _)
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * ((4 / 3 : ℝ) ^ (q / (2 * s)) * (1 - θ) ^ (q / (2 * s))) :=
          mul_le_mul_of_nonneg_left hprod hx0.le
      _ = (4 / 3 : ℝ) ^ (q / (2 * s)) * (x * (1 - θ) ^ (q / (2 * s))) := by ring

private lemma log_L_sub_log_y_pos {s L y : ℝ} (hs : 0 < s) (hlogL : 0 < Real.log L)
    (hy : y ∈ Ioo 0 1) : 0 < Real.log L - 1 / (2 * s) * Real.log y := by
  have : 0 < -(1 / (2 * s) * Real.log y) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hy.1 hy.2))
  linarith

/-- Asymptotic equivalence `v₀⁻¹(y) ≍ (ln L - (1/(2s)) ln y)^(q/(2s)) / y^(1/(2s))` on
`y ∈ (0, 1)`. -/
theorem v0Inv_asymp {α r s p q κ L : ℝ} (h : IsExpUpperAdmissible α r s p q κ L) :
    ∃ C > 0, ∀ y ∈ Ioo 0 1,
      C * ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) ≤
        v0Inv s q L y ∧
      v0Inv s q L y ≤
        C⁻¹ * ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) := by
  have hcL : 0 < cL s q L ^ (1 / (2 * s)) := Real.rpow_pos_of_pos (cL_pos h.one_lt_L) _
  have hc43 : 0 < (4 / 3 : ℝ) ^ (q / (2 * s)) := Real.rpow_pos_of_pos (by norm_num) _
  refine exists_asymp_const_of_bounds hcL (mul_pos hc43 hcL) (fun y hy ↦ div_nonneg
    (Real.rpow_nonneg (log_L_sub_log_y_pos h.s_pos h.log_L_pos hy).le _)
    (Real.rpow_nonneg hy.1.le _)) fun y hy ↦
    v0Inv_bounds h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le ⟨hy.1, hy.2.le⟩

/-- Uniform two-sided asymptotic equivalence for `-(v₀' ∘ v₀⁻¹)(y)` across all `y ∈ (0, 1)`
retaining `ln L - (1/(2s)) ln y`. -/
theorem deriv_v0_comp_v0Inv_asymp_Ioo {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ∃ C > 0, ∀ y ∈ Ioo 0 1,
      C * (y ^ (1 + 1 / (2 * s)) *
          (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s))) ≤
        -deriv (v0 s q L) (v0Inv s q L y) ∧
      -deriv (v0 s q L) (v0Inv s q L y) ≤
        C⁻¹ * (y ^ (1 + 1 / (2 * s)) *
          (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s))) := by
  have hs := h.s_pos
  have hcL : 0 < cL s q L ^ (1 / (2 * s)) := Real.rpow_pos_of_pos (cL_pos h.one_lt_L) _
  have hc43 : 0 < (4 / 3 : ℝ) ^ (q / (2 * s)) := Real.rpow_pos_of_pos (by norm_num) _
  refine exists_asymp_const_of_bounds
    (div_pos hs (mul_pos hc43 hcL)) (div_pos (mul_pos two_pos hs) hcL)
    (fun y hy ↦ mul_nonneg (Real.rpow_nonneg hy.1.le _)
      (Real.rpow_nonneg (log_L_sub_log_y_pos hs h.log_L_pos hy).le _)) fun y ⟨hy0, hy1⟩ ↦ ?_
  rw [neg_deriv_v0_v0Inv hs h.q_pos h.exp_two_le_L h.two_mul_q_le ⟨hy0, hy1⟩]
  have hgt := v0Inv_gt_L hs h.q_pos h.exp_two_le_L h.two_mul_q_le ⟨hy0, hy1⟩
  have hcb := neg_two_s_add_q_div_log_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le hgt.le
  have hinvb := v0Inv_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le ⟨hy0, hy1.le⟩
  have hbase_pos := log_L_sub_log_y_pos hs h.log_L_pos ⟨hy0, hy1⟩
  have hrpow_id : y ^ (1 + 1 / (2 * s)) *
      (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s)) =
      y / ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) := by
    rw [Real.rpow_add hy0 1 (1 / (2 * s)), Real.rpow_one,
      show -q / (2 * s) = -(q / (2 * s)) by ring, Real.rpow_neg hbase_pos.le]
    have : y ^ (1 / (2 * s)) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have : (Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) ≠ 0 :=
      (Real.rpow_pos_of_pos hbase_pos _).ne'
    field_simp
  refine ⟨?_, ?_⟩
  · calc s / ((4 / 3 : ℝ) ^ (q / (2 * s)) * cL s q L ^ (1 / (2 * s))) *
          (y ^ (1 + 1 / (2 * s)) * (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s)))
        = s * y / ((4 / 3 : ℝ) ^ (q / (2 * s)) * cL s q L ^ (1 / (2 * s)) *
            ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s)))) := by
          rw [hrpow_id]; ring
      _ ≤ (2 * s - q / Real.log (v0Inv s q L y)) * y / v0Inv s q L y :=
          div_le_div₀ (by nlinarith) (mul_le_mul_of_nonneg_right (by linarith [hcb.2]) hy0.le)
            (h.L_pos.trans hgt) hinvb.2
  · have hlo_pos : 0 < cL s q L ^ (1 / (2 * s)) *
        ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) :=
      mul_pos hcL (div_pos (Real.rpow_pos_of_pos hbase_pos _) (Real.rpow_pos_of_pos hy0 _))
    calc (2 * s - q / Real.log (v0Inv s q L y)) * y / v0Inv s q L y
        ≤ 2 * s * y / (cL s q L ^ (1 / (2 * s)) *
            ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s)))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith [hcb.1]) hy0.le)
            hlo_pos hinvb.1
      _ = 2 * s / cL s q L ^ (1 / (2 * s)) *
            (y ^ (1 + 1 / (2 * s)) *
              (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s))) := by
          rw [hrpow_id]; ring

/-- Asymptotic equivalence `-(v₀' ∘ v₀⁻¹)(y) ≍ y^(1 + 1/(2s)) (ln y⁻¹)^(-q/(2s))` on
`y ∈ (0, 1/2]`. -/
theorem deriv_v0_comp_v0Inv_asymp_Ioc_half {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ∃ C > 0, ∀ y ∈ Ioc 0 (1 / 2),
      C * (y ^ (1 + 1 / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s))) ≤
        -deriv (v0 s q L) (v0Inv s q L y) ∧
      -deriv (v0 s q L) (v0Inv s q L y) ≤
        C⁻¹ * (y ^ (1 + 1 / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s))) := by
  rcases deriv_v0_comp_v0Inv_asymp_Ioo h with ⟨C₀, hC₀, hAsymp⟩
  have hs := h.s_pos; have hq := h.q_pos; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ : ℝ := 1 / (2 * s); set K₂ : ℝ := Real.log L / Real.log 2 + 1 / (2 * s)
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := add_pos (div_pos h.log_L_pos hlog2) hK₁
  have hc1 : 0 < C₀ * K₂ ^ (-q / (2 * s)) := mul_pos hC₀ (Real.rpow_pos_of_pos hK₂ _)
  have hc2 : 0 < C₀⁻¹ * K₁ ^ (-q / (2 * s)) :=
    mul_pos (inv_pos.mpr hC₀) (Real.rpow_pos_of_pos hK₁ _)
  refine exists_asymp_const_of_bounds hc1 hc2 (fun y ⟨hy0, hyhalf⟩ ↦ ?_) fun y ⟨hy0, hyhalf⟩ ↦ ?_
  · have hy_inv : 2 ≤ y⁻¹ := by rw [le_inv_comm₀ two_pos hy0]; norm_num; exact hyhalf
    exact mul_nonneg (Real.rpow_nonneg hy0.le _)
      (Real.rpow_nonneg (hlog2.trans_le (Real.log_le_log two_pos hy_inv)).le _)
  · have hy_ioo : y ∈ Ioo 0 1 := ⟨hy0, hyhalf.trans_lt (by norm_num)⟩
    have hy_inv : 2 ≤ y⁻¹ := by rw [le_inv_comm₀ two_pos hy0]; norm_num; exact hyhalf
    have hlog_ge : Real.log 2 ≤ Real.log y⁻¹ := Real.log_le_log two_pos hy_inv
    have hlog_pos : 0 < Real.log y⁻¹ := hlog2.trans_le hlog_ge
    have hbase_pos := log_L_sub_log_y_pos hs h.log_L_pos hy_ioo
    have hbase_le : Real.log L - 1 / (2 * s) * Real.log y ≤ K₂ * Real.log y⁻¹ := by
      rw [Real.log_inv] at hlog_ge ⊢
      have hL_le : Real.log L ≤ Real.log L / Real.log 2 * (-Real.log y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlog_ge h.log_L_pos.le
      dsimp [K₂]; linarith
    have hbase_ge : K₁ * Real.log y⁻¹ ≤ Real.log L - 1 / (2 * s) * Real.log y := by
      rw [Real.log_inv]; dsimp [K₁]; linarith [h.log_L_pos]
    have hrpow_ge : K₂ ^ (-q / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s)) ≤
        (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s)) := by
      rw [← Real.mul_rpow hK₂.le hlog_pos.le, show -q / (2 * s) = -(q / (2 * s)) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg hbase_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos _)
        (Real.rpow_le_rpow hbase_pos.le hbase_le (by positivity))
    have hrpow_le : (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s)) ≤
        K₁ ^ (-q / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s)) := by
      rw [← Real.mul_rpow hK₁.le hlog_pos.le, show -q / (2 * s) = -(q / (2 * s)) by ring,
        Real.rpow_neg hbase_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hK₁ hlog_pos) _)
        (Real.rpow_le_rpow (by positivity) hbase_ge (by positivity))
    have hy_pow_nonneg : 0 ≤ y ^ (1 + 1 / (2 * s)) := Real.rpow_nonneg hy0.le _
    refine ⟨?_, ?_⟩
    · calc C₀ * K₂ ^ (-q / (2 * s)) * (y ^ (1 + 1 / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s)))
          = C₀ * (y ^ (1 + 1 / (2 * s)) *
              (K₂ ^ (-q / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s)))) := by ring
        _ ≤ C₀ * (y ^ (1 + 1 / (2 * s)) *
              (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_ge hy_pow_nonneg) hC₀.le
        _ ≤ -deriv (v0 s q L) (v0Inv s q L y) := (hAsymp y hy_ioo).1
    · calc -deriv (v0 s q L) (v0Inv s q L y)
          ≤ C₀⁻¹ * (y ^ (1 + 1 / (2 * s)) *
              (Real.log L - 1 / (2 * s) * Real.log y) ^ (-q / (2 * s))) := (hAsymp y hy_ioo).2
        _ ≤ C₀⁻¹ * (y ^ (1 + 1 / (2 * s)) *
              (K₁ ^ (-q / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_le hy_pow_nonneg) (inv_nonneg.mpr hC₀.le)
        _ = C₀⁻¹ * K₁ ^ (-q / (2 * s)) *
              (y ^ (1 + 1 / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s))) := by ring

/-- Counterexample on `(0, 1)`: the literal lower bound
`C * y^(1 + 1/(2s)) * (ln y⁻¹)^(-q/(2s)) ≤ -(v₀' ∘ v₀⁻¹)(y)` fails as `y → 1⁻` for every
admissible parameter tuple `IsExpUpperAdmissible`. -/
theorem not_exists_deriv_v0_comp_v0Inv_asymp_Ioo {α r s p q κ L : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) :
    ¬∃ C > 0, ∀ y ∈ Ioo 0 1,
      C * (y ^ (1 + 1 / (2 * s)) * Real.log y⁻¹ ^ (-q / (2 * s))) ≤
        -deriv (v0 s q L) (v0Inv s q L y) := by
  rintro ⟨C, hC, hBound⟩
  have hs := h.s_pos; have hq := h.q_pos; have hL := h.L_pos
  set B : ℝ := 2 * s * Real.exp 1 / (L * C); have hB_pos : 0 < B := by positivity
  set m : ℝ := 1 + 1 / (2 * s); have hm_pos : 0 < m := by positivity
  set ε : ℝ := min (1 / (2 * m)) ((B + 1) ^ (-(2 * s / q)))
  have hε_pos : 0 < ε := lt_min (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  set y : ℝ := Real.exp (-ε)
  have hy0 : 0 < y := Real.exp_pos _; have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgt := v0Inv_gt_L hs hq h.exp_two_le_L h.two_mul_q_le ⟨hy0, hy1⟩
  have hderiv_ub : -deriv (v0 s q L) (v0Inv s q L y) ≤ 2 * s / L := by
    rw [neg_deriv_v0_v0Inv hs hq h.exp_two_le_L h.two_mul_q_le ⟨hy0, hy1⟩]
    have hcoef : 2 * s - q / Real.log (v0Inv s q L y) ≤ 2 * s := by
      linarith [(neg_two_s_add_q_div_log_bounds hs hq h.exp_two_le_L h.two_mul_q_le hgt.le).1]
    have hnum_le : (2 * s - q / Real.log (v0Inv s q L y)) * y ≤ 2 * s := by
      calc (2 * s - q / Real.log (v0Inv s q L y)) * y ≤ 2 * s * y :=
            mul_le_mul_of_nonneg_right hcoef hy0.le
        _ ≤ 2 * s := by nlinarith
    exact div_le_div₀ (by positivity) hnum_le hL hgt.le
  have hy_pow_ge : Real.exp (-1) ≤ y ^ m := by
    dsimp [y]; rw [← Real.exp_mul]; refine Real.exp_le_exp.mpr ?_
    have hεm : ε * m ≤ 1 / 2 := by
      calc ε * m ≤ 1 / (2 * m) * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le
        _ = 1 / 2 := by have : m ≠ 0 := hm_pos.ne'; field_simp
    linarith
  have hlog_pow_ge : B + 1 ≤ Real.log y⁻¹ ^ (-q / (2 * s)) := by
    have hlog_inv : Real.log y⁻¹ = ε := by dsimp [y]; rw [← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog_inv, show -q / (2 * s) = -(q / (2 * s)) by ring, Real.rpow_neg hε_pos.le]
    have hr := Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by positivity : 0 ≤ q / (2 * s))
    rw [← Real.rpow_mul (by linarith), show -(2 * s / q) * (q / (2 * s)) = -1 by field_simp,
      Real.rpow_neg_one] at hr
    simpa using inv_anti₀ (Real.rpow_pos_of_pos hε_pos _) hr
  have hlhs_gt : 2 * s / L < C * (y ^ m * Real.log y⁻¹ ^ (-q / (2 * s))) := by
    calc 2 * s / L = C * (Real.exp (-1) * B) := by
          dsimp [B]; rw [Real.exp_neg, inv_mul_eq_div]
          have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          have : C ≠ 0 := hC.ne'; have : L ≠ 0 := hL.ne'; field_simp
      _ < C * (Real.exp (-1) * (B + 1)) := by nlinarith [Real.exp_pos (-1)]
      _ ≤ C * (y ^ m * Real.log y⁻¹ ^ (-q / (2 * s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hy_pow_ge hlog_pow_ge (by linarith) (Real.rpow_nonneg hy0.le _)) hC.le
  linarith [hBound y ⟨hy0, hy1⟩]

/-! ### Section 4: Moving level curve `x_Λ(t)` -/

private noncomputable def xLevelArg (α r p κ Λ t : ℝ) : ℝ :=
  (1 + κ * t ^ p)⁻¹ *
    Real.exp (1 - (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)))

/-- Lower bound `1 ≤ r (α + 1) t` for `t ≥ t⋆`. -/
theorem one_le_r_mul_t {α r t : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : tStar α r ≤ t) :
    1 ≤ r * (α + 1) * t := by
  rw [tStar_def] at ht; have hpos : 0 < r * (α + 1) := by positivity
  calc (1 : ℝ) = r * (α + 1) * (1 / (r * (α + 1))) := by field_simp
    _ ≤ r * (α + 1) * t := mul_le_mul_of_nonneg_left ht hpos.le

private lemma xLevelArg_mem_Ioo {α r p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hκ : 0 < κ) (hΛe : 0 < 1 - Real.log Λ) (ht : tStar α r ≤ t) :
    xLevelArg α r p κ Λ t ∈ Ioo 0 1 := by
  have ht_pos : 0 < t := (tStar_pos hα hr).trans_le ht
  have h1kt : 1 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht_pos p)]
  have hbase_gt : 1 < r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [one_le_r_mul_t hα hr ht, Real.rpow_pos_of_pos hΛe (α + 1)]
  have hrpow_gt : 1 < (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) :=
    Real.one_lt_rpow hbase_gt (div_pos one_pos (by linarith))
  have hexp_lt : Real.exp (1 - (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))) <
      1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hrpow_gt)
  refine ⟨by dsimp [xLevelArg]; positivity, ?_⟩
  dsimp [xLevelArg]
  calc (1 + κ * t ^ p)⁻¹ *
        Real.exp (1 - (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)))
      < 1 * 1 := mul_lt_mul'' (inv_lt_one_of_one_lt₀ h1kt) hexp_lt
        (by positivity) (Real.exp_pos _).le
    _ = 1 := one_mul 1

/-- Every level position `x_Λ(t)` for `Λ ∈ (0, 2]` and `t ≥ t⋆` lies strictly above `L`. -/
theorem xLevel_gt_L {α r s p q κ L Λ t : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (hΛ : Λ ∈ Ioc 0 2) (ht : tStar α r ≤ t) : L < xLevel α r s p q κ L Λ t := by
  rw [xLevel_def]
  exact v0Inv_gt_L h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le
    (xLevelArg_mem_Ioo h.alpha_pos h.r_pos h.kappa_pos (one_sub_log_pos_of_le_two hΛ.1 hΛ.2) ht)

private lemma one_sub_log_mul_v0_xLevel {α r s p q κ L Λ t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛe : 0 < 1 - Real.log Λ)
    (ht : tStar α r ≤ t) :
    1 - Real.log ((1 + κ * t ^ p) * v0 s q L (xLevel α r s p q κ L Λ t)) =
      (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) := by
  have hy := xLevelArg_mem_Ioo h.alpha_pos h.r_pos h.kappa_pos hΛe ht (p := p)
  have ht_pos : 0 < t := (tStar_pos h.alpha_pos h.r_pos).trans_le ht
  have h1kt_ne : 1 + κ * t ^ p ≠ 0 := by
    have := mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p); positivity
  have hv : v0 s q L (xLevel α r s p q κ L Λ t) = xLevelArg α r p κ Λ t := by
    rw [xLevel_def]; exact v0_v0Inv h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le ⟨hy.1, hy.2.le⟩
  rw [hv]; dsimp [xLevelArg]
  rw [← mul_assoc, mul_inv_cancel₀ h1kt_ne, one_mul, Real.log_exp]; ring

/-- Exact level-curve identity `ψ(t, x_Λ(t)) = Λ` for `Λ ∈ (0, 2]` and `t ≥ t⋆`. -/
theorem psi_xLevel_eq {α r s p q κ L Λ t : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (hΛ : Λ ∈ Ioc 0 2) (ht : tStar α r ≤ t) :
    psi α r s p q κ L t (xLevel α r s p q κ L Λ t) = Λ := by
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2; have hα1 : α + 1 ≠ 0 := by linarith [h.alpha_pos]
  have hbase_pos : 0 < r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [one_le_r_mul_t h.alpha_pos h.r_pos ht, Real.rpow_pos_of_pos hΛe (α + 1)]
  rw [psi_def, one_sub_log_mul_v0_xLevel h hΛe ht, ← Real.rpow_mul hbase_pos.le,
    one_div_mul_cancel hα1, Real.rpow_one, add_sub_cancel_left, ← Real.rpow_mul hΛe.le,
    mul_one_div_cancel hα1, Real.rpow_one, sub_sub_cancel, Real.exp_log hΛ.1]

/-- At fixed time `t ≥ t⋆`, `Λ ↦ x_Λ(t)` is strictly decreasing on `(0, 2]`. -/
theorem strictAntiOn_xLevel_level {α r s p q κ L t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    StrictAntiOn (fun Λ ↦ xLevel α r s p q κ L Λ t) (Ioc 0 2) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt
  have hα := h.alpha_pos; have ht_pos : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
  have hΛ₂e := one_sub_log_pos_of_le_two hΛ₂.1 hΛ₂.2
  have hy₁ := xLevelArg_mem_Ioo hα h.r_pos h.kappa_pos (one_sub_log_pos_of_le_two hΛ₁.1 hΛ₁.2)
    ht (p := p)
  have hy₂ := xLevelArg_mem_Ioo hα h.r_pos h.kappa_pos hΛ₂e ht (p := p)
  have hrpow1 : (1 - Real.log Λ₂) ^ (α + 1) < (1 - Real.log Λ₁) ^ (α + 1) :=
    Real.rpow_lt_rpow hΛ₂e.le (sub_lt_sub_left (Real.log_lt_log hΛ₁.1 hlt) 1) (by positivity)
  have hbase2 : 0 ≤ r * (α + 1) * t + (1 - Real.log Λ₂) ^ (α + 1) := by
    linarith [one_le_r_mul_t hα h.r_pos ht, Real.rpow_pos_of_pos hΛ₂e (α + 1)]
  have hrpow2 : (r * (α + 1) * t + (1 - Real.log Λ₂) ^ (α + 1)) ^ (1 / (α + 1)) <
      (r * (α + 1) * t + (1 - Real.log Λ₁) ^ (α + 1)) ^ (1 / (α + 1)) :=
    Real.rpow_lt_rpow hbase2 (by linarith) (div_pos one_pos (by linarith))
  have harg_lt : xLevelArg α r p κ Λ₁ t < xLevelArg α r p κ Λ₂ t := by
    dsimp [xLevelArg]
    have hinv_pos : 0 < (1 + κ * t ^ p)⁻¹ := by
      have := mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p); positivity
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hinv_pos
  dsimp only; rw [xLevel_def, xLevel_def]
  exact strictAntiOn_v0Inv h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le
    ⟨hy₁.1, hy₁.2.le⟩ ⟨hy₂.1, hy₂.2.le⟩ harg_lt

/-- At fixed height `Λ ∈ (0, 2]`, `t ↦ x_Λ(t)` is strictly increasing on `[t⋆, ∞)`. -/
theorem strictMonoOn_xLevel_t {α r s p q κ L Λ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) :
    StrictMonoOn (xLevel α r s p q κ L Λ) (Ici (tStar α r)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hα := h.alpha_pos; have ht₁_pos : 0 < t₁ := (tStar_pos hα h.r_pos).trans_le ht₁
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans hlt; have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hy₁ := xLevelArg_mem_Ioo hα h.r_pos h.kappa_pos hΛe ht₁ (p := p)
  have hy₂ := xLevelArg_mem_Ioo hα h.r_pos h.kappa_pos hΛe ht₂ (p := p)
  have hinv_lt : (1 + κ * t₂ ^ p)⁻¹ < (1 + κ * t₁ ^ p)⁻¹ := by
    refine inv_strictAnti₀ (by linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht₁_pos p)]) ?_
    linarith [mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht₁_pos.le hlt h.p_pos) h.kappa_pos]
  have hrt_lt : r * (α + 1) * t₁ < r * (α + 1) * t₂ :=
    mul_lt_mul_of_pos_left hlt (mul_pos h.r_pos (by linarith))
  have hbase1 : 0 ≤ r * (α + 1) * t₁ + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [one_le_r_mul_t hα h.r_pos ht₁, Real.rpow_pos_of_pos hΛe (α + 1)]
  have hexp_lt :
      Real.exp (1 - (r * (α + 1) * t₂ + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))) <
        Real.exp (1 - (r * (α + 1) * t₁ + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))) :=
    Real.exp_lt_exp.mpr (sub_lt_sub_left
      (Real.rpow_lt_rpow hbase1 (by linarith) (div_pos one_pos (by linarith))) 1)
  have harg_lt : xLevelArg α r p κ Λ t₂ < xLevelArg α r p κ Λ t₁ := by
    dsimp [xLevelArg]; refine mul_lt_mul'' hinv_lt hexp_lt ?_ (Real.exp_pos _).le
    have := mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht₂_pos p); positivity
  rw [xLevel_def, xLevel_def]
  exact strictAntiOn_v0Inv h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le
    ⟨hy₂.1, hy₂.2.le⟩ ⟨hy₁.1, hy₁.2.le⟩ harg_lt

private lemma xLevelArg_neg_log {α r p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hκ : 0 < κ)
    (ht : tStar α r ≤ t) :
    -Real.log (xLevelArg α r p κ Λ t) =
      Real.log (1 + κ * t ^ p) + (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) -
        1 := by
  have ht_pos : 0 < t := (tStar_pos hα hr).trans_le ht
  have h1kt_pos : 0 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht_pos p)]
  dsimp [xLevelArg]
  rw [Real.log_mul (inv_ne_zero h1kt_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

private lemma xLevelArg_inv_rpow {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hκ : 0 < κ) (hΛe : 0 < 1 - Real.log Λ) (ht : tStar α r ≤ t) :
    (xLevelArg α r p κ Λ t ^ (1 / (2 * s)))⁻¹ =
      (1 + κ * t ^ p) ^ (1 / (2 * s)) *
        Real.exp ((1 / (2 * s)) *
          ((r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) - 1)) := by
  have hy := xLevelArg_mem_Ioo hα hr hκ hΛe ht (p := p)
  have ht_pos : 0 < t := (tStar_pos hα hr).trans_le ht
  have h1kt_pos : 0 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht_pos p)]
  rw [← Real.inv_rpow hy.1.le]
  have hy_inv : (xLevelArg α r p κ Λ t)⁻¹ = (1 + κ * t ^ p) *
      Real.exp ((r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) - 1) := by
    dsimp [xLevelArg]; rw [mul_inv, inv_inv, ← Real.exp_neg, neg_sub]
  rw [hy_inv, Real.mul_rpow h1kt_pos.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf

/-- Growth rate `x_Λ(t) ≍_Λ t^((1/(2s)) (p + q/(α+1))) exp((1/(2s)) (r (α+1) t)^(1/(α+1)))`
for all `t ≥ t⋆` and `Λ ∈ (0, 2]`. -/
theorem xLevel_asymp {α r s p q κ L Λ : ℝ} (h : IsExpUpperAdmissible α r s p q κ L)
    (hΛ : Λ ∈ Ioc 0 2) :
    ∃ C > 0, ∀ t, tStar α r ≤ t →
      C * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) ≤
        xLevel α r s p q κ L Λ t ∧
      xLevel α r s p q κ L Λ t ≤
        C⁻¹ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos; have hp := h.p_pos
  have hq := h.q_pos; have hκ := h.kappa_pos; have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have htStar_pos := tStar_pos hα hr; rcases v0Inv_asymp h with ⟨C₀, hC₀, hInv⟩
  set a0 : ℝ := r * (α + 1); have ha0_pos : 0 < a0 := by positivity
  set K₀ : ℝ := 1 + κ / a0 ^ p
  have hK₀_gt1 : 1 < K₀ := by linarith [div_pos hκ (Real.rpow_pos_of_pos ha0_pos p)]
  set B₁ : ℝ := min 1 (1 / (4 * s)) * a0 ^ (1 / (α + 1))
  set B₂ : ℝ := (Real.log L + 1 / (2 * s) *
    (Real.log K₀ + p * (α + 1) + 1 + |Real.log Λ|)) * a0 ^ (1 / (α + 1))
  have hB₁_pos : 0 < B₁ :=
    mul_pos (lt_min one_pos (by positivity)) (Real.rpow_pos_of_pos ha0_pos _)
  have hB₂_pos : 0 < B₂ := by
    have := Real.log_pos hK₀_gt1
    exact mul_pos (add_pos h.log_L_pos (mul_pos (by positivity) (by positivity)))
      (Real.rpow_pos_of_pos ha0_pos _)
  set M₁ : ℝ := C₀ * B₁ ^ (q / (2 * s)) * κ ^ (1 / (2 * s)) * Real.exp (-1 / (2 * s))
  set M₂ : ℝ := C₀⁻¹ * B₂ ^ (q / (2 * s)) * ((tStar α r) ^ (-p) + κ) ^ (1 / (2 * s)) *
    Real.exp (-Real.log Λ / (2 * s))
  have hM₁_pos : 0 < M₁ := mul_pos (mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hB₁_pos _))
    (Real.rpow_pos_of_pos hκ _)) (Real.exp_pos _)
  have hM₂_pos : 0 < M₂ := mul_pos (mul_pos (mul_pos (inv_pos.mpr hC₀)
    (Real.rpow_pos_of_pos hB₂_pos _))
    (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos htStar_pos _) hκ) _)) (Real.exp_pos _)
  refine exists_asymp_const_of_bounds (S := Ici (tStar α r)) hM₁_pos hM₂_pos
      (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (htStar_pos.trans_le ht).le _) (Real.exp_pos _).le)
      fun t ht ↦ ?_
  have ht_pos : 0 < t := htStar_pos.trans_le ht
  set y := xLevelArg α r p κ Λ t; have hy : y ∈ Ioo 0 1 := xLevelArg_mem_Ioo hα hr hκ hΛe ht
  set u := (a0 * t) ^ (1 / (α + 1))
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow (one_le_r_mul_t hα hr ht) (by positivity)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  have hu_eq : u = a0 ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) := Real.mul_rpow ha0_pos.le ht_pos.le
  set v := (a0 * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1))
  have hu_le_v : u ≤ v := Real.rpow_le_rpow (by positivity)
    (by linarith [Real.rpow_pos_of_pos hΛe (α + 1)]) (by positivity)
  have hv_le : v ≤ u + (1 - Real.log Λ) := by
    have hsub := Real.rpow_add_le_add_rpow (p := 1 / (α + 1)) (a := a0 * t)
      (b := (1 - Real.log Λ) ^ (α + 1)) (by positivity) (by positivity) (by positivity)
      (by rw [div_le_one (by linarith)]; linarith)
    rwa [← Real.rpow_mul hΛe.le, mul_one_div_cancel (by linarith), Real.rpow_one] at hsub
  have hlogy := xLevelArg_neg_log hα hr hκ ht (p := p) (Λ := Λ)
  have hy_inv_eq := xLevelArg_inv_rpow hα hr hκ hΛe ht (p := p) (s := s)
  have h1kt_pos : 0 < 1 + κ * t ^ p := by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht_pos p)]
  have hbase_pos := log_L_sub_log_y_pos hs h.log_L_pos hy
  have ht_comb : t ^ (q / (2 * s * (α + 1))) * t ^ (p / (2 * s)) =
      t ^ ((1 / (2 * s)) * (p + q / (α + 1))) := by
    rw [← Real.rpow_add ht_pos]; congr 1; field_simp; ring
  have hbase_ge : B₁ * t ^ (1 / (α + 1)) ≤ Real.log L - 1 / (2 * s) * Real.log y := by
    rw [show B₁ * t ^ (1 / (α + 1)) = min 1 (1 / (4 * s)) * u by dsimp [B₁]; rw [hu_eq]; ring]
    rcases le_or_gt u 2 with hu2 | hu2
    · have : 0 < -(1 / (2 * s) * Real.log y) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hy.1 hy.2))
      calc min 1 (1 / (4 * s)) * u ≤ 1 * u :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ Real.log L := (one_mul u).symm ▸ hu2.trans h.two_le_log_L
        _ ≤ Real.log L - 1 / (2 * s) * Real.log y := by linarith
    · have hlog1kt : 0 ≤ Real.log (1 + κ * t ^ p) :=
        Real.log_nonneg (by linarith [mul_pos hκ (Real.rpow_pos_of_pos ht_pos p)])
      calc min 1 (1 / (4 * s)) * u ≤ 1 / (4 * s) * u :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = 1 / (2 * s) * (u / 2) := by ring
        _ ≤ 1 / (2 * s) * (-Real.log y) :=
            mul_le_mul_of_nonneg_left (by linarith : u / 2 ≤ -Real.log y) (by positivity)
        _ ≤ Real.log L - 1 / (2 * s) * Real.log y := by linarith [h.log_L_pos]
  have hyinv_ge : κ ^ (1 / (2 * s)) * Real.exp (-1 / (2 * s)) * t ^ (p / (2 * s)) *
      Real.exp ((1 / (2 * s)) * u) ≤ (y ^ (1 / (2 * s)))⁻¹ := by
    rw [hy_inv_eq]
    have hkt_le : κ ^ (1 / (2 * s)) * t ^ (p / (2 * s)) ≤ (1 + κ * t ^ p) ^ (1 / (2 * s)) := by
      calc κ ^ (1 / (2 * s)) * t ^ (p / (2 * s)) = (κ * t ^ p) ^ (1 / (2 * s)) := by
            rw [Real.mul_rpow hκ.le (Real.rpow_nonneg ht_pos.le p), ← Real.rpow_mul ht_pos.le,
              show p * (1 / (2 * s)) = p / (2 * s) by ring]
        _ ≤ (1 + κ * t ^ p) ^ (1 / (2 * s)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hexp_le : Real.exp (-1 / (2 * s)) * Real.exp ((1 / (2 * s)) * u) ≤
        Real.exp ((1 / (2 * s)) * (v - 1)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [show -1 / (2 * s) + 1 / (2 * s) * u = 1 / (2 * s) * (u - 1) by ring]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hu_le_v 1) (by positivity)
    calc κ ^ (1 / (2 * s)) * Real.exp (-1 / (2 * s)) * t ^ (p / (2 * s)) *
          Real.exp ((1 / (2 * s)) * u)
        = (κ ^ (1 / (2 * s)) * t ^ (p / (2 * s))) *
            (Real.exp (-1 / (2 * s)) * Real.exp ((1 / (2 * s)) * u)) := by ring
      _ ≤ (1 + κ * t ^ p) ^ (1 / (2 * s)) * Real.exp ((1 / (2 * s)) * (v - 1)) :=
          mul_le_mul hkt_le hexp_le (by positivity) (by positivity)
  have hlog1kt_le : Real.log (1 + κ * t ^ p) ≤ (Real.log K₀ + p * (α + 1)) * u := by
    have htp_eq : t ^ p = u ^ (p * (α + 1)) / a0 ^ p := by
      have hut : u ^ (α + 1) = a0 * t := by
        dsimp [u]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
      rw [show t = u ^ (α + 1) / a0 by rw [hut, mul_div_cancel_left₀ _ ha0_pos.ne'],
        Real.div_rpow (by positivity) ha0_pos.le, ← Real.rpow_mul hu_pos.le, mul_comm (α + 1) p]
    have hup_ge1 : 1 ≤ u ^ (p * (α + 1)) := Real.one_le_rpow hu_ge1 (by positivity)
    have h1kt_le : 1 + κ * t ^ p ≤ K₀ * u ^ (p * (α + 1)) := by
      rw [htp_eq]; dsimp [K₀]
      calc 1 + κ * (u ^ (p * (α + 1)) / a0 ^ p)
          ≤ u ^ (p * (α + 1)) + (κ / a0 ^ p) * u ^ (p * (α + 1)) := by
            have : κ * (u ^ (p * (α + 1)) / a0 ^ p) = (κ / a0 ^ p) * u ^ (p * (α + 1)) := by ring
            linarith
        _ = (1 + κ / a0 ^ p) * u ^ (p * (α + 1)) := by ring
    have hlog_le := Real.log_le_log h1kt_pos h1kt_le
    rw [Real.log_mul (zero_lt_one.trans hK₀_gt1).ne' (by positivity),
      Real.log_rpow hu_pos] at hlog_le
    calc Real.log (1 + κ * t ^ p) ≤ Real.log K₀ + p * (α + 1) * Real.log u := hlog_le
      _ ≤ Real.log K₀ * u + p * (α + 1) * u := add_le_add
          (le_mul_of_one_le_right (Real.log_pos hK₀_gt1).le hu_ge1)
          (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hu_pos])
            (by positivity))
      _ = (Real.log K₀ + p * (α + 1)) * u := by ring
  have hbase_le : Real.log L - 1 / (2 * s) * Real.log y ≤ B₂ * t ^ (1 / (α + 1)) := by
    have hv1_le : v - 1 ≤ (1 + |Real.log Λ|) * u := by
      have habs : -Real.log Λ ≤ |Real.log Λ| := neg_le_abs _
      calc v - 1 ≤ u - Real.log Λ := by linarith
        _ ≤ u + |Real.log Λ| := by linarith
        _ ≤ u + |Real.log Λ| * u := by
            linarith [le_mul_of_one_le_right (abs_nonneg (Real.log Λ)) hu_ge1]
        _ = (1 + |Real.log Λ|) * u := by ring
    have hneg_le : -Real.log y ≤ (Real.log K₀ + p * (α + 1) + 1 + |Real.log Λ|) * u := by linarith
    rw [show B₂ * t ^ (1 / (α + 1)) =
      (Real.log L + 1 / (2 * s) * (Real.log K₀ + p * (α + 1) + 1 + |Real.log Λ|)) * u by
      dsimp [B₂]; rw [hu_eq]; ring]
    calc Real.log L - 1 / (2 * s) * Real.log y
        = Real.log L + 1 / (2 * s) * (-Real.log y) := by ring
      _ ≤ Real.log L * u +
            1 / (2 * s) * ((Real.log K₀ + p * (α + 1) + 1 + |Real.log Λ|) * u) :=
          add_le_add (le_mul_of_one_le_right h.log_L_pos.le hu_ge1)
            (mul_le_mul_of_nonneg_left hneg_le (by positivity))
      _ = _ := by ring
  have hyinv_le : (y ^ (1 / (2 * s)))⁻¹ ≤
      ((tStar α r) ^ (-p) + κ) ^ (1 / (2 * s)) * Real.exp (-Real.log Λ / (2 * s)) *
        t ^ (p / (2 * s)) * Real.exp ((1 / (2 * s)) * u) := by
    rw [hy_inv_eq]
    have h1_le_tp : 1 ≤ (tStar α r) ^ (-p) * t ^ p := by
      calc (1 : ℝ) = (tStar α r) ^ (-p) * (tStar α r) ^ p := by
            rw [← Real.rpow_add htStar_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ (tStar α r) ^ (-p) * t ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htStar_pos.le ht hp.le) (by positivity)
    have hkt_ub : (1 + κ * t ^ p) ^ (1 / (2 * s)) ≤
        ((tStar α r) ^ (-p) + κ) ^ (1 / (2 * s)) * t ^ (p / (2 * s)) := by
      calc (1 + κ * t ^ p) ^ (1 / (2 * s))
          ≤ (((tStar α r) ^ (-p) + κ) * t ^ p) ^ (1 / (2 * s)) :=
            Real.rpow_le_rpow h1kt_pos.le (by linarith) (by positivity)
        _ = ((tStar α r) ^ (-p) + κ) ^ (1 / (2 * s)) * t ^ (p / (2 * s)) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le p),
              ← Real.rpow_mul ht_pos.le, show p * (1 / (2 * s)) = p / (2 * s) by ring]
    have hexp_ub : Real.exp ((1 / (2 * s)) * (v - 1)) ≤
        Real.exp (-Real.log Λ / (2 * s)) * Real.exp ((1 / (2 * s)) * u) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (show v - 1 ≤ u - Real.log Λ by linarith)
        (by positivity : 0 ≤ 1 / (2 * s))
      have hring : 1 / (2 * s) * (u - Real.log Λ) = -Real.log Λ / (2 * s) + 1 / (2 * s) * u := by
        ring
      linarith
    calc (1 + κ * t ^ p) ^ (1 / (2 * s)) * Real.exp ((1 / (2 * s)) * (v - 1))
        ≤ (((tStar α r) ^ (-p) + κ) ^ (1 / (2 * s)) * t ^ (p / (2 * s))) *
            (Real.exp (-Real.log Λ / (2 * s)) * Real.exp ((1 / (2 * s)) * u)) :=
          mul_le_mul hkt_ub hexp_ub (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hpow_ge : B₁ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1))) ≤
        (Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) := by
      rw [← show (B₁ * t ^ (1 / (α + 1))) ^ (q / (2 * s)) =
          B₁ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1))) by
        rw [Real.mul_rpow hB₁_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
        congr 1; field_simp]
      exact Real.rpow_le_rpow (by positivity) hbase_ge (by positivity)
    rw [xLevel_def]
    calc M₁ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) * Real.exp ((1 / (2 * s)) * u))
        = C₀ * ((B₁ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1)))) *
            (κ ^ (1 / (2 * s)) * Real.exp (-1 / (2 * s)) * t ^ (p / (2 * s)) *
              Real.exp ((1 / (2 * s)) * u))) := by dsimp [M₁]; rw [← ht_comb]; ring
      _ ≤ C₀ * ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) *
            (y ^ (1 / (2 * s)))⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_ge hyinv_ge (by positivity) (by positivity)) hC₀.le
      _ = C₀ *
            ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) := by
          simp only [div_eq_mul_inv]
      _ ≤ v0Inv s q L y := (hInv y hy).1
  · have hpow_le : (Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) ≤
        B₂ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1))) := by
      rw [← show (B₂ * t ^ (1 / (α + 1))) ^ (q / (2 * s)) =
          B₂ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1))) by
        rw [Real.mul_rpow hB₂_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
        congr 1; field_simp]
      exact Real.rpow_le_rpow hbase_pos.le hbase_le (by positivity)
    rw [xLevel_def]
    calc v0Inv s q L y
        ≤ C₀⁻¹ *
            ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) / y ^ (1 / (2 * s))) :=
          (hInv y hy).2
      _ = C₀⁻¹ * ((Real.log L - 1 / (2 * s) * Real.log y) ^ (q / (2 * s)) *
            (y ^ (1 / (2 * s)))⁻¹) := by simp only [div_eq_mul_inv]
      _ ≤ C₀⁻¹ * ((B₂ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1)))) *
            (((tStar α r) ^ (-p) + κ) ^ (1 / (2 * s)) * Real.exp (-Real.log Λ / (2 * s)) *
              t ^ (p / (2 * s)) * Real.exp ((1 / (2 * s)) * u))) := by
          have hyinv_nonneg : 0 ≤ (y ^ (1 / (2 * s)))⁻¹ :=
            inv_nonneg.mpr (Real.rpow_nonneg hy.1.le _)
          have hpow_nonneg : 0 ≤ B₂ ^ (q / (2 * s)) * t ^ (q / (2 * s * (α + 1))) :=
            mul_nonneg (Real.rpow_nonneg hB₂_pos.le _) (Real.rpow_nonneg ht_pos.le _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le hyinv_le hyinv_nonneg hpow_nonneg) (inv_nonneg.mpr hC₀.le)
      _ = M₂ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) * Real.exp ((1 / (2 * s)) * u)) := by
          dsimp [M₂]; rw [← ht_comb]; ring

private lemma hasDerivAt_xLevel_level {α r s p q κ L ξ t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t)
    (hξ0 : 0 < ξ) (hξe : 0 < 1 - Real.log ξ) :
    HasDerivAt (fun Λ ↦ xLevel α r s p q κ L Λ t)
      (-((1 - Real.log ξ) ^ α / (ξ * (2 * s - q / Real.log (xLevel α r s p q κ L ξ t))) *
        (r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)) ^ (-α / (α + 1)) *
        xLevel α r s p q κ L ξ t)) ξ := by
  have hα := h.alpha_pos; have hy := xLevelArg_mem_Ioo hα h.r_pos h.kappa_pos hξe ht (p := p)
  have hd_pow1 : HasDerivAt (fun Λ ↦ (1 - Real.log Λ) ^ (α + 1))
      ((α + 1) * (1 - Real.log ξ) ^ α * (-ξ⁻¹)) ξ := by
    simpa [add_sub_cancel_right, mul_comm, mul_left_comm, mul_assoc] using
      ((Real.hasDerivAt_log hξ0.ne').const_sub 1).rpow_const (p := α + 1) (Or.inl hξe.ne')
  set B := r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)
  have hB_pos : 0 < B := by
    dsimp [B]; linarith [one_le_r_mul_t hα h.r_pos ht, Real.rpow_pos_of_pos hξe (α + 1)]
  have hd_rpow : HasDerivAt
      (fun Λ ↦ (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)))
      (-(1 - Real.log ξ) ^ α / ξ * B ^ (-α / (α + 1))) ξ := by
    refine ((hd_pow1.const_add _).rpow_const
      (p := 1 / (α + 1)) (Or.inl hB_pos.ne')).congr_deriv ?_
    have hα1_ne : α + 1 ≠ 0 := by linarith
    have hexp_eq : 1 / (α + 1) - 1 = -α / (α + 1) := by field_simp; ring
    rw [hexp_eq]; dsimp [B]; field_simp
  have hd_arg : HasDerivAt (fun Λ ↦ xLevelArg α r p κ Λ t)
      (xLevelArg α r p κ ξ t * ((1 - Real.log ξ) ^ α / ξ * B ^ (-α / (α + 1)))) ξ := by
    refine ((hd_rpow.const_sub 1).exp.const_mul (1 + κ * t ^ p)⁻¹).congr_deriv ?_
    dsimp [xLevelArg, B]; ring
  have hfn : (fun Λ ↦ xLevel α r s p q κ L Λ t) = v0Inv s q L ∘ fun Λ ↦ xLevelArg α r p κ Λ t :=
    rfl
  rw [hfn]
  refine ((hasDerivAt_v0Inv h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le hy).comp ξ
    hd_arg).congr_deriv ?_
  have hneg := neg_deriv_v0_v0Inv h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le hy
  have hx_eq : v0Inv s q L (xLevelArg α r p κ ξ t) = xLevel α r s p q κ L ξ t := by
    simp only [xLevel_def, xLevelArg]
  rw [hx_eq] at hneg
  have hxgt : L < xLevel α r s p q κ L ξ t :=
    hx_eq ▸ v0Inv_gt_L h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le hy
  have hcoef_pos : 0 < 2 * s - q / Real.log (xLevel α r s p q κ L ξ t) := by
    linarith [(neg_two_s_add_q_div_log_bounds h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le
      hxgt.le).2, h.s_pos]
  rw [show deriv (v0 s q L) (v0Inv s q L (xLevelArg α r p κ ξ t)) =
      -((2 * s - q / Real.log (xLevel α r s p q κ L ξ t)) * xLevelArg α r p κ ξ t /
        xLevel α r s p q κ L ξ t) by rw [hx_eq]; linarith]
  have hy_ne : xLevelArg α r p κ ξ t ≠ 0 := hy.1.ne'
  have hx_ne : xLevel α r s p q κ L ξ t ≠ 0 := (h.L_pos.trans hxgt).ne'
  have hc_ne : 2 * s - q / Real.log (xLevel α r s p q κ L ξ t) ≠ 0 := hcoef_pos.ne'
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  dsimp [B]; field_simp

/-- Level-curve separation estimate `x_{Λ₁}(t) - x_{Λ₂}(t)` of order
`t^(-α/(α+1) + (1/(2s))(q/(α+1) + p)) exp((1/(2s))(r(α+1)t)^(1/(α+1)))` for `0 < Λ₁ < Λ₂ ≤ 2`
and `t ≥ t⋆`. -/
theorem xLevel_sub_xLevel_asymp {α r s p q κ L Λ₁ Λ₂ : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L)
    (hΛ₁ : 0 < Λ₁) (hΛ₁₂ : Λ₁ < Λ₂) (hΛ₂ : Λ₂ ≤ 2) :
    ∃ C > 0, ∀ t, tStar α r ≤ t →
      C * (t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) ≤
        xLevel α r s p q κ L Λ₁ t - xLevel α r s p q κ L Λ₂ t ∧
      xLevel α r s p q κ L Λ₁ t - xLevel α r s p q κ L Λ₂ t ≤
        C⁻¹ * (t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) := by
  have hα := h.alpha_pos; have hr := h.r_pos; have hs := h.s_pos
  have htStar_pos := tStar_pos hα hr
  rcases xLevel_asymp h ⟨hΛ₁, hΛ₁₂.le.trans hΛ₂⟩ with ⟨C₁, hC₁, hX₁⟩
  rcases xLevel_asymp h ⟨hΛ₁.trans hΛ₁₂, hΛ₂⟩ with ⟨C₂, hC₂, hX₂⟩
  have hlog2_pos := one_sub_log_two_pos
  have hlog1_pos := one_sub_log_pos_of_le_two hΛ₁ (hΛ₁₂.le.trans hΛ₂)
  set A_lo : ℝ := (Λ₂ - Λ₁) * ((1 - Real.log 2) ^ α / (2 * (2 * s))) *
    ((1 + (1 - Real.log Λ₁) ^ (α + 1)) * (r * (α + 1))) ^ (-α / (α + 1)) * C₂
  set A_hi : ℝ := (Λ₂ - Λ₁) * ((1 - Real.log Λ₁) ^ α / (Λ₁ * s)) *
    (r * (α + 1)) ^ (-α / (α + 1)) * C₁⁻¹
  have hA_lo_pos : 0 < A_lo := by
    have : 0 < Λ₂ - Λ₁ := sub_pos.mpr hΛ₁₂
    have : 0 < (1 + (1 - Real.log Λ₁) ^ (α + 1)) * (r * (α + 1)) := by positivity
    dsimp [A_lo]; positivity
  have hA_hi_pos : 0 < A_hi := by
    have : 0 < Λ₂ - Λ₁ := sub_pos.mpr hΛ₁₂; dsimp [A_hi]; positivity
  refine exists_asymp_const_of_bounds (S := Ici (tStar α r)) hA_lo_pos hA_hi_pos
      (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (htStar_pos.trans_le ht).le _) (Real.exp_pos _).le)
      fun t ht ↦ ?_
  have ht_pos : 0 < t := htStar_pos.trans_le ht
  have hdiff : ∀ ξ ∈ Icc Λ₁ Λ₂, DifferentiableAt ℝ (fun Λ ↦ xLevel α r s p q κ L Λ t) ξ :=
    fun ξ hξ ↦ (hasDerivAt_xLevel_level h ht (hΛ₁.trans_le hξ.1)
      (one_sub_log_pos_of_le_two (hΛ₁.trans_le hξ.1) (hξ.2.trans hΛ₂))).differentiableAt
  rcases exists_deriv_eq_slope (fun Λ ↦ xLevel α r s p q κ L Λ t) hΛ₁₂
      (fun ξ hξ ↦ (hdiff ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ ↦ (hdiff ξ ⟨hξ.1.le, hξ.2.le⟩).differentiableWithinAt) with
    ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩
  have hξ0 : 0 < ξ := hΛ₁.trans hξ1; have hξe := one_sub_log_pos_of_le_two hξ0 (hξ2.le.trans hΛ₂)
  have hmvt : xLevel α r s p q κ L Λ₁ t - xLevel α r s p q κ L Λ₂ t =
      (Λ₂ - Λ₁) *
        ((1 - Real.log ξ) ^ α / (ξ * (2 * s - q / Real.log (xLevel α r s p q κ L ξ t))) *
          (r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)) ^ (-α / (α + 1)) *
          xLevel α r s p q κ L ξ t) := by
    rw [eq_div_iff (sub_pos.mpr hΛ₁₂).ne', (hasDerivAt_xLevel_level h ht hξ0 hξe).deriv] at hslope
    linarith
  rw [hmvt]
  have hxgt := xLevel_gt_L h ⟨hξ0, hξ2.le.trans hΛ₂⟩ ht
  have hx_pos : 0 < xLevel α r s p q κ L ξ t := h.L_pos.trans hxgt
  have hcb := neg_two_s_add_q_div_log_bounds hs h.q_pos h.exp_two_le_L h.two_mul_q_le hxgt.le
  have hcoef_pos : 0 < 2 * s - q / Real.log (xLevel α r s p q κ L ξ t) := by linarith [hcb.2]
  have hbase_pos : 0 < r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1) := by
    linarith [one_le_r_mul_t hα hr ht, Real.rpow_pos_of_pos hξe (α + 1)]
  have ht_comb : t ^ (-α / (α + 1)) * t ^ ((1 / (2 * s)) * (p + q / (α + 1))) =
      t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  refine ⟨?_, ?_⟩
  · have hfac1 : (1 - Real.log 2) ^ α / (2 * (2 * s)) ≤
        (1 - Real.log ξ) ^ α / (ξ * (2 * s - q / Real.log (xLevel α r s p q κ L ξ t))) :=
      div_le_div₀ (Real.rpow_nonneg hξe.le _) (Real.rpow_le_rpow hlog2_pos.le
        (sub_le_sub_left (Real.log_le_log hξ0 (hξ2.le.trans hΛ₂)) 1) hα.le)
        (mul_pos hξ0 hcoef_pos) (mul_le_mul (hξ2.le.trans hΛ₂) (by linarith [hcb.1])
          hcoef_pos.le two_pos.le)
    have hfac2 : ((1 + (1 - Real.log Λ₁) ^ (α + 1)) * (r * (α + 1))) ^ (-α / (α + 1)) *
        t ^ (-α / (α + 1)) ≤
        (r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)) ^ (-α / (α + 1)) := by
      have hpow_le : (1 - Real.log ξ) ^ (α + 1) ≤
          (1 - Real.log Λ₁) ^ (α + 1) * (r * (α + 1) * t) :=
        (Real.rpow_le_rpow hξe.le (sub_le_sub_left (Real.log_le_log hΛ₁ hξ1.le) 1)
          (by positivity)).trans (le_mul_of_one_le_right (by positivity) (one_le_r_mul_t hα hr ht))
      have hrp : (((1 + (1 - Real.log Λ₁) ^ (α + 1)) * (r * (α + 1))) * t) ^ (-α / (α + 1)) ≤
          (r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)) ^ (-α / (α + 1)) := by
        rw [show -α / (α + 1) = -(α / (α + 1)) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg hbase_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos _)
          (Real.rpow_le_rpow hbase_pos.le (by linarith) (by positivity))
      rwa [Real.mul_rpow (by positivity) ht_pos.le] at hrp
    have hx_ge : C₂ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
        Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) ≤
        xLevel α r s p q κ L ξ t :=
      (hX₂ t ht).1.trans ((strictAntiOn_xLevel_level h ht).antitoneOn
        ⟨hξ0, hξ2.le.trans hΛ₂⟩ ⟨hΛ₁.trans hΛ₁₂, hΛ₂⟩ hξ2.le)
    have hprod := mul_le_mul (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) hx_ge
      (by positivity) (by positivity)
    calc A_lo * (t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))
        = (Λ₂ - Λ₁) * (((1 - Real.log 2) ^ α / (2 * (2 * s)) *
            (((1 + (1 - Real.log Λ₁) ^ (α + 1)) * (r * (α + 1))) ^ (-α / (α + 1)) *
              t ^ (-α / (α + 1)))) *
            (C₂ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
              Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))))) := by
          dsimp [A_lo]; rw [← ht_comb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hΛ₁₂.le)
  · have hfac1 :
        (1 - Real.log ξ) ^ α / (ξ * (2 * s - q / Real.log (xLevel α r s p q κ L ξ t))) ≤
          (1 - Real.log Λ₁) ^ α / (Λ₁ * s) :=
      div_le_div₀ (Real.rpow_nonneg hlog1_pos.le _)
        (Real.rpow_le_rpow hξe.le (sub_le_sub_left (Real.log_le_log hΛ₁ hξ1.le) 1) hα.le)
        (mul_pos hΛ₁ hs) (mul_le_mul hξ1.le (by linarith [hcb.2]) hs.le hξ0.le)
    have hfac2 : (r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)) ^ (-α / (α + 1)) ≤
        (r * (α + 1)) ^ (-α / (α + 1)) * t ^ (-α / (α + 1)) := by
      rw [← Real.mul_rpow (by positivity) ht_pos.le, show -α / (α + 1) = -(α / (α + 1)) by ring,
        Real.rpow_neg hbase_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity)
          (by linarith [Real.rpow_pos_of_pos hξe (α + 1)]) (by positivity))
    have hx_le : xLevel α r s p q κ L ξ t ≤
        C₁⁻¹ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) :=
      ((strictAntiOn_xLevel_level h ht).antitoneOn
        ⟨hΛ₁, hΛ₁₂.le.trans hΛ₂⟩ ⟨hξ0, hξ2.le.trans hΛ₂⟩ hξ1.le).trans (hX₁ t ht).2
    have hprod := mul_le_mul (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) hx_le
      hx_pos.le (by positivity)
    calc (Λ₂ - Λ₁) *
          ((1 - Real.log ξ) ^ α / (ξ * (2 * s - q / Real.log (xLevel α r s p q κ L ξ t))) *
            (r * (α + 1) * t + (1 - Real.log ξ) ^ (α + 1)) ^ (-α / (α + 1)) *
            xLevel α r s p q κ L ξ t)
        ≤ (Λ₂ - Λ₁) * (((1 - Real.log Λ₁) ^ α / (Λ₁ * s) *
            ((r * (α + 1)) ^ (-α / (α + 1)) * t ^ (-α / (α + 1)))) *
            (C₁⁻¹ * (t ^ ((1 / (2 * s)) * (p + q / (α + 1))) *
              Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))))) :=
          mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hΛ₁₂.le)
      _ = A_hi * (t ^ (-α / (α + 1) + (1 / (2 * s)) * (q / (α + 1) + p)) *
            Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) := by
          dsimp [A_hi]; rw [← ht_comb]; ring

/-! ### Section 5: Well-posedness, comparison, and monotonicity of `ψ` -/

/-- Positivity of `(1 + κ t^p) v₀(x)` for `t ≥ t⋆`. -/
theorem mul_v0_pos_of_xLevel_le {α r s p q κ L t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (ht : tStar α r ≤ t) :
    0 < (1 + κ * t ^ p) * v0 s q L x := by
  have ht_pos : 0 < t := (tStar_pos h.alpha_pos h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  exact mul_pos h1kt (v0_pos h.one_lt_L x)

/-- Lower bound `(r (α + 1) t + (1 - ln Λ)^(α + 1))^(1 / (α + 1)) ≤ 1 - ln((1 + κ t^p) v₀(x))`
for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem one_sub_log_mul_v0_ge_of_xLevel_le {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    (r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) ≤
      1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) := by
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2; rw [← one_sub_log_mul_v0_xLevel h hΛe ht]
  have ht_pos : 0 < t := (tStar_pos h.alpha_pos h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by
    linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  have hmul_le := mul_le_mul_of_nonneg_left
    (antitone_v0 h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le hx) h1kt.le
  linarith [Real.log_le_log (mul_v0_pos_of_xLevel_le h ht) hmul_le]

/-- Positivity of `1 - ln((1 + κ t^p) v₀(x))` and uniform lower bound `(1 - ln Λ)^(α + 1)` on the
radicand of `ψ` for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem psiRadicand_pos_of_xLevel_le {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    0 < 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) ∧
      (1 - Real.log Λ) ^ (α + 1) ≤
        (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) - r * (α + 1) * t := by
  have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hbase_pos : 0 < r * (α + 1) * t + (1 - Real.log Λ) ^ (α + 1) := by
    linarith [one_le_r_mul_t h.alpha_pos h.r_pos ht, Real.rpow_pos_of_pos hΛe (α + 1)]
  have hphi_ge := one_sub_log_mul_v0_ge_of_xLevel_le h hΛ ht hx
  have hphi_pos : 0 < 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) :=
    (Real.rpow_pos_of_pos hbase_pos _).trans_le hphi_ge
  have hrp := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase_pos _).le hphi_ge
    (by linarith [h.alpha_pos] : 0 ≤ α + 1)
  rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (by linarith [h.alpha_pos]),
    Real.rpow_one] at hrp
  exact ⟨hphi_pos, by linarith⟩

/-- Positivity of `ψ(t, x)` for all real arguments. -/
theorem psi_pos_of_xLevel_le {α r s p q κ L t x : ℝ} : 0 < psi α r s p q κ L t x := by
  rw [psi_def]; exact Real.exp_pos _

/-- Algebraic identity for `1 - ln ψ(t, x)`. -/
theorem one_sub_log_psi_eq {α r s p q κ L t x : ℝ} :
    1 - Real.log (psi α r s p q κ L t x) =
      ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) -
        r * (α + 1) * t) ^ (1 / (α + 1)) := by
  rw [psi_def, Real.log_exp]; ring

/-- Lower bound `1 - ln Λ ≤ 1 - ln ψ(t, x)` for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem one_sub_log_psi_ge_of_xLevel_le {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    1 - Real.log Λ ≤ 1 - Real.log (psi α r s p q κ L t x) := by
  have hα := h.alpha_pos; have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hrad := (psiRadicand_pos_of_xLevel_le h hΛ ht hx).2
  rw [one_sub_log_psi_eq]
  have hrp := Real.rpow_le_rpow (Real.rpow_pos_of_pos hΛe _).le hrad
    (by positivity : (0 : ℝ) ≤ 1 / (α + 1))
  rwa [← Real.rpow_mul hΛe.le, mul_one_div_cancel (by linarith), Real.rpow_one] at hrp

/-- Upper bound `ψ(t, x) ≤ Λ` for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem psi_le_of_xLevel_le {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) : psi α r s p q κ L t x ≤ Λ := by
  have hlog := one_sub_log_psi_ge_of_xLevel_le h hΛ ht hx
  rw [← Real.exp_log psi_pos_of_xLevel_le, ← Real.exp_log hΛ.1]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Lower bound `(1 + κ t^p) v₀(x) ≤ ψ(t, x)` for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem psi_ge_mul_v0 {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    (1 + κ * t ^ p) * v0 s q L x ≤ psi α r s p q κ L t x := by
  have hα := h.alpha_pos; have hΛe := one_sub_log_pos_of_le_two hΛ.1 hΛ.2
  have hrad := psiRadicand_pos_of_xLevel_le h hΛ ht hx
  have hrad_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) - r * (α + 1) * t :=
    (Real.rpow_pos_of_pos hΛe _).trans_le hrad.2
  have hrt_pos : 0 < r * (α + 1) * t :=
    mul_pos (mul_pos h.r_pos (by linarith)) ((tStar_pos hα h.r_pos).trans_le ht)
  have hsc_le : ((1 - Real.log ((1 + κ * t ^ p) * v0 s q L x)) ^ (α + 1) - r * (α + 1) * t) ^
      (1 / (α + 1)) ≤ 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x) := by
    have hrp := Real.rpow_le_rpow hrad_pos.le (sub_le_self _ hrt_pos.le)
      (by positivity : (0 : ℝ) ≤ 1 / (α + 1))
    rwa [← Real.rpow_mul hrad.1.le, mul_one_div_cancel (by linarith), Real.rpow_one] at hrp
  calc (1 + κ * t ^ p) * v0 s q L x = Real.exp (Real.log ((1 + κ * t ^ p) * v0 s q L x)) :=
        (Real.exp_log (mul_v0_pos_of_xLevel_le h ht)).symm
    _ ≤ psi α r s p q κ L t x := by rw [psi_def]; exact Real.exp_le_exp.mpr (by linarith)

/-- Comparison `v₀(x) ≤ ψ(t, x)` for `Λ ∈ (0, 2]`, `t ≥ t⋆`, and `x ≥ x_Λ(t)`. -/
theorem psi_ge_v0 {α r s p q κ L Λ t x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2)
    (ht : tStar α r ≤ t) (hx : xLevel α r s p q κ L Λ t ≤ x) :
    v0 s q L x ≤ psi α r s p q κ L t x := by
  have ht_pos : 0 < t := (tStar_pos h.alpha_pos h.r_pos).trans_le ht
  have h1kt : 1 ≤ 1 + κ * t ^ p := by linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  exact (le_mul_of_one_le_left (v0_pos h.one_lt_L x).le h1kt).trans (psi_ge_mul_v0 h hΛ ht hx)

/-- Temporal monotonicity of `t ↦ ψ(t, x)` on `{t | t⋆ ≤ t ∧ x_Λ(t) ≤ x}` for `Λ ∈ (0, 2]`. -/
theorem monotoneOn_psi_t {α r s p q κ L Λ x : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) :
    MonotoneOn (fun t ↦ psi α r s p q κ L t x)
      {t | tStar α r ≤ t ∧ xLevel α r s p q κ L Λ t ≤ x} := by
  intro t₁ ht₁ t₂ ht₂ hle; rcases eq_or_lt_of_le hle with rfl | _
  · exact le_rfl
  have hα := h.alpha_pos; have ht₁_pos : 0 < t₁ := (tStar_pos hα h.r_pos).trans_le ht₁.1
  have h1kt : 1 + κ * t₁ ^ p ≤ 1 + κ * t₂ ^ p := by
    have hpow := Real.rpow_le_rpow ht₁_pos.le hle h.p_pos.le
    linarith [mul_le_mul_of_nonneg_left hpow h.kappa_pos.le]
  have hphi_le : 1 - Real.log ((1 + κ * t₂ ^ p) * v0 s q L x) ≤
      1 - Real.log ((1 + κ * t₁ ^ p) * v0 s q L x) := by
    linarith [Real.log_le_log (mul_v0_pos_of_xLevel_le h ht₁.1)
      (mul_le_mul_of_nonneg_right h1kt (v0_pos (s := s) (q := q) h.one_lt_L x).le)]
  have hphi2 := psiRadicand_pos_of_xLevel_le h hΛ ht₂.1 ht₂.2
  have hrad2_pos : 0 < (1 - Real.log ((1 + κ * t₂ ^ p) * v0 s q L x)) ^ (α + 1) -
      r * (α + 1) * t₂ :=
    (Real.rpow_pos_of_pos (one_sub_log_pos_of_le_two hΛ.1 hΛ.2) _).trans_le hphi2.2
  have hpow_le := Real.rpow_le_rpow hphi2.1.le hphi_le (by positivity : (0 : ℝ) ≤ α + 1)
  have hrt := mul_le_mul_of_nonneg_left hle (mul_pos h.r_pos (by positivity : 0 < α + 1)).le
  have hsc_le := Real.rpow_le_rpow hrad2_pos.le (sub_le_sub hpow_le hrt)
    (by positivity : (0 : ℝ) ≤ 1 / (α + 1))
  dsimp only; rw [psi_def, psi_def]; exact Real.exp_le_exp.mpr (by linarith)

/-- Spatial antitonicity of `x ↦ ψ(t, x)` on `[x_Λ(t), ∞)` for `Λ ∈ (0, 2]` and `t ≥ t⋆`. -/
theorem antitoneOn_psi_x {α r s p q κ L Λ t : ℝ}
    (h : IsExpUpperAdmissible α r s p q κ L) (hΛ : Λ ∈ Ioc 0 2) (ht : tStar α r ≤ t) :
    AntitoneOn (fun x ↦ psi α r s p q κ L t x) (Ici (xLevel α r s p q κ L Λ t)) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hα := h.alpha_pos; have ht_pos : 0 < t := (tStar_pos hα h.r_pos).trans_le ht
  have h1kt : 0 < 1 + κ * t ^ p := by linarith [mul_pos h.kappa_pos (Real.rpow_pos_of_pos ht_pos p)]
  have hphi_le : 1 - Real.log ((1 + κ * t ^ p) * v0 s q L x₁) ≤
      1 - Real.log ((1 + κ * t ^ p) * v0 s q L x₂) := by
    linarith [Real.log_le_log (mul_v0_pos_of_xLevel_le h ht) (mul_le_mul_of_nonneg_left
      (antitone_v0 h.s_pos h.q_pos h.exp_two_le_L h.two_mul_q_le hle) h1kt.le)]
  have hphi1 := psiRadicand_pos_of_xLevel_le h hΛ ht hx₁
  have hrad1_pos : 0 < (1 - Real.log ((1 + κ * t ^ p) * v0 s q L x₁)) ^ (α + 1) -
      r * (α + 1) * t :=
    (Real.rpow_pos_of_pos (one_sub_log_pos_of_le_two hΛ.1 hΛ.2) _).trans_le hphi1.2
  have hpow_le := Real.rpow_le_rpow hphi1.1.le hphi_le (by positivity : (0 : ℝ) ≤ α + 1)
  have hsc_le := Real.rpow_le_rpow hrad1_pos.le (sub_le_sub_right hpow_le _)
    (by positivity : (0 : ℝ) ≤ 1 / (α + 1))
  dsimp only; rw [psi_def, psi_def]; exact Real.exp_le_exp.mpr (by linarith)

end Papers.arxiv_2412_06505.ExpUpper

end
